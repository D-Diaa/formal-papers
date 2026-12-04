module

public import PaperLib.Analysis.PDE.GrushinOperator.Poincare

import PaperLib.Analysis.PDE.GrushinOperator.GreenIdentity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sobolev Inequalities for the Grushin Operator

On `EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)` with degeneracy parameter `0 ≤ s` and
homogeneous dimension `N_s = N₁ + (1 + s) * N₂ > 2`, the Grushin Sobolev exponent is
`2 * λ_s = 2 * N_s / (N_s - 2)` with half-exponent `λ_s = N_s / (N_s - 2)`.

Combining the `(1, 1)`-Poincaré inequality on shifted Grushin boxes `z₀ + Q_s(r)` with dyadic
telescoping at scales `ρ / 2^k` and `2^k * ρ`, Hedberg optimization in `ρ > 0`, and the `L²`
boundedness of the centered Grushin box maximal operator yields the global Grushin Sobolev
inequality for `C¹_c` functions. Multiplying a `C¹` function by the anisotropic box cutoff
`φ_R` supported in `Q_s(2 * R)` with `φ_R ≡ 1` on `Q_s(R)` and `|∇_s φ_R|² ≤ C / R²` yields the
localized box Grushin Sobolev inequality.

## Main definitions

* `PaperLib.PDE.grushinSobolevHalfExponent`, `PaperLib.PDE.grushinSobolevExponent`: the Grushin
  Sobolev half-exponent `λ_s = N_s / (N_s - 2)` and full exponent `2 * λ_s = 2 * N_s / (N_s - 2)`.

## Main results

* `PaperLib.PDE.one_lt_grushinSobolevHalfExponent`, `PaperLib.PDE.two_lt_grushinSobolevExponent`,
  `PaperLib.PDE.one_div_grushinSobolevHalfExponent`, `PaperLib.PDE.grushinSobolevExponent_eq`:
  algebraic identities for the Sobolev exponents when `2 < N_s`.
* `PaperLib.PDE.exists_grushinSobolev_const`: global Grushin Sobolev inequality
  `(∫ z, |ψ z| ^ (2 * λ_s)) ^ (1 / λ_s) ≤ C * ∫ z, grushinGradSq s ψ z` for `C¹_c` functions
  when `0 ≤ s`, `s = 0 ∨ 1 ≤ N₁`, and `2 < N_s`.
* `PaperLib.PDE.exists_grushinBox_sobolev_const`: localized box Grushin Sobolev inequality on
  `grushinBox N₁ N₂ s R` with gradient and `L²` terms on `grushinBox N₁ N₂ s (2 * R)`.

## References

* B. Franchi, C. E. Gutiérrez, and R. L. Wheeden, *Weighted Sobolev-Poincaré inequalities for
  Grushin type operators*, Comm. Partial Differential Equations 19 (1994), DOI:
  `10.1080/03605309408821025`.
* R. Monti and D. Morbidelli, *Kelvin transform for Grushin operators and critical semilinear
  equations*, Duke Math. J. 131 (2006), DOI: `10.1215/s0012-7094-05-13115-5`.
* L. D'Ambrosio, *Hardy inequalities related to Grushin type operators*, Proc. Amer. Math. Soc. 132
  (2004), DOI: `10.1090/s0002-9939-03-07232-0`.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes 5, Amer. Math. Soc., 2000, DOI: `10.1090/cln/005`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

/-! ### Grushin Sobolev exponents -/

section Exponents

/-- The Grushin Sobolev half-exponent `λ_s = N_s / (N_s - 2)` associated with the homogeneous
dimension `N_s = grushinHomogeneousDim N₁ N₂ s`. -/
@[expose] def grushinSobolevHalfExponent (N₁ N₂ : ℕ) (s : ℝ) : ℝ :=
  grushinHomogeneousDim N₁ N₂ s / (grushinHomogeneousDim N₁ N₂ s - 2)

/-- Definitional unfolding of `grushinSobolevHalfExponent`. -/
theorem grushinSobolevHalfExponent_def (N₁ N₂ : ℕ) (s : ℝ) :
    grushinSobolevHalfExponent N₁ N₂ s =
      grushinHomogeneousDim N₁ N₂ s / (grushinHomogeneousDim N₁ N₂ s - 2) := rfl

/-- The Grushin Sobolev exponent `2 * λ_s = 2 * (N_s / (N_s - 2))` associated with the homogeneous
dimension `N_s = grushinHomogeneousDim N₁ N₂ s`. -/
@[expose] def grushinSobolevExponent (N₁ N₂ : ℕ) (s : ℝ) : ℝ :=
  2 * grushinSobolevHalfExponent N₁ N₂ s

/-- Definitional unfolding of `grushinSobolevExponent`. -/
theorem grushinSobolevExponent_def (N₁ N₂ : ℕ) (s : ℝ) :
    grushinSobolevExponent N₁ N₂ s = 2 * grushinSobolevHalfExponent N₁ N₂ s := rfl

/-- When `2 < grushinHomogeneousDim N₁ N₂ s`, `1 < grushinSobolevHalfExponent N₁ N₂ s`. -/
theorem one_lt_grushinSobolevHalfExponent {N₁ N₂ : ℕ} {s : ℝ}
    (hN : 2 < grushinHomogeneousDim N₁ N₂ s) :
    1 < grushinSobolevHalfExponent N₁ N₂ s := by
  rw [grushinSobolevHalfExponent_def, one_lt_div (sub_pos.mpr hN)]
  linarith

/-- When `2 < grushinHomogeneousDim N₁ N₂ s`, `0 < grushinSobolevHalfExponent N₁ N₂ s`. -/
theorem grushinSobolevHalfExponent_pos {N₁ N₂ : ℕ} {s : ℝ}
    (hN : 2 < grushinHomogeneousDim N₁ N₂ s) :
    0 < grushinSobolevHalfExponent N₁ N₂ s :=
  zero_lt_one.trans (one_lt_grushinSobolevHalfExponent hN)

/-- When `2 < grushinHomogeneousDim N₁ N₂ s`, `2 < grushinSobolevExponent N₁ N₂ s`. -/
theorem two_lt_grushinSobolevExponent {N₁ N₂ : ℕ} {s : ℝ}
    (hN : 2 < grushinHomogeneousDim N₁ N₂ s) :
    2 < grushinSobolevExponent N₁ N₂ s := by
  rw [grushinSobolevExponent_def]
  linarith [one_lt_grushinSobolevHalfExponent hN]

/-- When `2 < grushinHomogeneousDim N₁ N₂ s`, `0 < grushinSobolevExponent N₁ N₂ s`. -/
theorem grushinSobolevExponent_pos {N₁ N₂ : ℕ} {s : ℝ}
    (hN : 2 < grushinHomogeneousDim N₁ N₂ s) :
    0 < grushinSobolevExponent N₁ N₂ s :=
  zero_lt_two.trans (two_lt_grushinSobolevExponent hN)

/-- Reciprocal of the Grushin Sobolev half-exponent:
`1 / grushinSobolevHalfExponent N₁ N₂ s = (N_s - 2) / N_s` when `2 < N_s`. -/
theorem one_div_grushinSobolevHalfExponent {N₁ N₂ : ℕ} {s : ℝ}
    (hN : 2 < grushinHomogeneousDim N₁ N₂ s) :
    1 / grushinSobolevHalfExponent N₁ N₂ s =
      (grushinHomogeneousDim N₁ N₂ s - 2) / grushinHomogeneousDim N₁ N₂ s := by
  have hNs : grushinHomogeneousDim N₁ N₂ s ≠ 0 := (zero_lt_two.trans hN).ne'
  have hNs2 : grushinHomogeneousDim N₁ N₂ s - 2 ≠ 0 := (sub_pos.mpr hN).ne'
  rw [grushinSobolevHalfExponent_def]
  field_simp [hNs, hNs2]

/-- Complement of the reciprocal half-exponent:
`1 - 1 / grushinSobolevHalfExponent N₁ N₂ s = 2 / N_s` when `2 < N_s`. -/
theorem one_sub_one_div_grushinSobolevHalfExponent {N₁ N₂ : ℕ} {s : ℝ}
    (hN : 2 < grushinHomogeneousDim N₁ N₂ s) :
    1 - 1 / grushinSobolevHalfExponent N₁ N₂ s = 2 / grushinHomogeneousDim N₁ N₂ s := by
  have hNs : grushinHomogeneousDim N₁ N₂ s ≠ 0 := (zero_lt_two.trans hN).ne'
  rw [one_div_grushinSobolevHalfExponent hN]
  field_simp [hNs]
  ring

/-- Explicit rational formula for `grushinSobolevExponent` when `2 < N_s`. -/
theorem grushinSobolevExponent_eq {N₁ N₂ : ℕ} {s : ℝ}
    (hN : 2 < grushinHomogeneousDim N₁ N₂ s) :
    grushinSobolevExponent N₁ N₂ s =
      2 * grushinHomogeneousDim N₁ N₂ s / (grushinHomogeneousDim N₁ N₂ s - 2) := by
  have hNs2 : grushinHomogeneousDim N₁ N₂ s - 2 ≠ 0 := (sub_pos.mpr hN).ne'
  rw [grushinSobolevExponent_def, grushinSobolevHalfExponent_def]
  field_simp [hNs2]

@[simp, grind =]
theorem grushinSobolevExponent_zero (N₁ N₂ : ℕ) :
    grushinSobolevExponent N₁ N₂ 0 =
      2 * ((N₁ : ℝ) + (N₂ : ℝ)) / ((N₁ : ℝ) + (N₂ : ℝ) - 2) := by
  rw [grushinSobolevExponent_def, grushinSobolevHalfExponent_def, grushinHomogeneousDim_zero]
  ring

end Exponents

/-! ### Dyadic telescoping and Hedberg optimization for the global Grushin Sobolev inequality -/

section SobolevHelpers

private def shiftedGrushinBox {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :=
  (fun z ↦ (z₀.1 + z.1, z₀.2 + z.2)) '' grushinBox N₁ N₂ s r

private def grushinBoxAvg {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) : ℝ :=
  (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z in shiftedGrushinBox s z₀ r, u z

private theorem shiftedGrushinBox_eq_prod {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) :
    shiftedGrushinBox s z₀ r = Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s)) := by
  ext z
  simp only [shiftedGrushinBox, mem_image, mem_grushinBox, mem_prod, Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    simpa [add_sub_cancel_left] using ⟨hw1, hw2⟩
  · rintro ⟨hz1, hz2⟩
    refine ⟨(z.1 - z₀.1, z.2 - z₀.2), ⟨hz1, hz2⟩, ?_⟩
    ext <;> simp

private theorem measurableSet_shiftedGrushinBox {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) :
    MeasurableSet (shiftedGrushinBox s z₀ r) := by
  rw [shiftedGrushinBox_eq_prod]
  exact measurableSet_ball.prod measurableSet_ball

private theorem shiftedGrushinBox_volume_real {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) :
    volume.real (shiftedGrushinBox s z₀ r) = volume.real (grushinBox N₁ N₂ s r) := by
  rw [Measure.real, Measure.real, shiftedGrushinBox_eq_prod, grushinBox_def,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
  congr 2 <;> exact Measure.addHaar_ball_center _ _ _

private theorem shiftedGrushinBox_half_subset {N₁ N₂ : ℕ} {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    shiftedGrushinBox s z₀ (r / 2) ⊆ shiftedGrushinBox s z₀ r := by
  rw [shiftedGrushinBox_eq_prod, shiftedGrushinBox_eq_prod]
  refine Set.prod_mono (Metric.ball_subset_ball (by linarith)) (Metric.ball_subset_ball ?_)
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

private theorem shiftedGrushinBox_measure_lt_top {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) :
    volume (shiftedGrushinBox s z₀ r) < ⊤ := by
  rw [shiftedGrushinBox_eq_prod, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

private theorem integrableOn_shiftedGrushinBox_of_continuous {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ)
    {f : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hf : Continuous f) :
    IntegrableOn f (shiftedGrushinBox s z₀ r) := by
  rw [shiftedGrushinBox_eq_prod]
  exact (hf.locallyIntegrable.integrableOn_isCompact
    ((isCompact_closedBall (x := z₀.1) (r := r)).prod
      (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + s))))).mono_set
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)

private theorem grushinBoxAvg_sub_half_le {N₁ N₂ : ℕ} {s r C_P : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 1 u)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂))
    (hP : ∫ z₁ in shiftedGrushinBox s z₀ r, |u z₁ - grushinBoxAvg s u z₀ r| ≤
      C_P * r * ∫ z in shiftedGrushinBox s z₀ r, Real.sqrt (grushinGradSq s u z)) :
    |grushinBoxAvg s u z₀ r - grushinBoxAvg s u z₀ (r / 2)| ≤
      C_P * (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * r *
        ((volume.real (grushinBox N₁ N₂ s r))⁻¹ *
          ∫ z in shiftedGrushinBox s z₀ r, Real.sqrt (grushinGradSq s u z)) := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hvol2_pos : 0 < volume.real (grushinBox N₁ N₂ s (r / 2)) := volume_real_grushinBox_pos hr2
  have hu_int2 : IntegrableOn u (shiftedGrushinBox s z₀ (r / 2)) :=
    integrableOn_shiftedGrushinBox_of_continuous s z₀ (r / 2) hu.continuous
  have hdiff : grushinBoxAvg s u z₀ r - grushinBoxAvg s u z₀ (r / 2) =
      (volume.real (grushinBox N₁ N₂ s (r / 2)))⁻¹ *
        ∫ z₁ in shiftedGrushinBox s z₀ (r / 2), (grushinBoxAvg s u z₀ r - u z₁) := by
    have hconst : grushinBoxAvg s u z₀ r =
        (volume.real (grushinBox N₁ N₂ s (r / 2)))⁻¹ *
          ∫ _z₁ in shiftedGrushinBox s z₀ (r / 2), grushinBoxAvg s u z₀ r := by
      rw [setIntegral_const, smul_eq_mul, shiftedGrushinBox_volume_real, ← mul_assoc,
        inv_mul_cancel₀ hvol2_pos.ne', one_mul]
    have havg2 : grushinBoxAvg s u z₀ (r / 2) =
        (volume.real (grushinBox N₁ N₂ s (r / 2)))⁻¹ *
          ∫ z₁ in shiftedGrushinBox s z₀ (r / 2), u z₁ := rfl
    conv_lhs => rw [hconst, havg2]
    rw [← mul_sub,
      ← integral_sub
        (integrableOn_const (shiftedGrushinBox_measure_lt_top s z₀ (r / 2)).ne) hu_int2]
  have habs_int : |grushinBoxAvg s u z₀ r - grushinBoxAvg s u z₀ (r / 2)| ≤
      (volume.real (grushinBox N₁ N₂ s (r / 2)))⁻¹ *
        ∫ z₁ in shiftedGrushinBox s z₀ r, |u z₁ - grushinBoxAvg s u z₀ r| := by
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hvol2_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol2_pos.le)
    have h1 : |∫ z₁ in shiftedGrushinBox s z₀ (r / 2), (grushinBoxAvg s u z₀ r - u z₁)| ≤
        ∫ z₁ in shiftedGrushinBox s z₀ (r / 2), |u z₁ - grushinBoxAvg s u z₀ r| := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq
        (setIntegral_congr_fun (measurableSet_shiftedGrushinBox s z₀ (r / 2))
          fun z₁ _ ↦ abs_sub_comm _ _)
    have h2 : ∫ z₁ in shiftedGrushinBox s z₀ (r / 2), |u z₁ - grushinBoxAvg s u z₀ r| ≤
        ∫ z₁ in shiftedGrushinBox s z₀ r, |u z₁ - grushinBoxAvg s u z₀ r| :=
      setIntegral_mono_set
        (((integrableOn_shiftedGrushinBox_of_continuous s z₀ r hu.continuous).sub
          (integrableOn_const (shiftedGrushinBox_measure_lt_top s z₀ r).ne)).norm)
        (.of_forall fun _ ↦ abs_nonneg _)
        (ae_of_all _ (shiftedGrushinBox_half_subset hs hr z₀))
    exact h1.trans h2
  have hvol_ratio : (volume.real (grushinBox N₁ N₂ s (r / 2)))⁻¹ =
      (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * (volume.real (grushinBox N₁ N₂ s r))⁻¹ := by
    have hvr : volume.real (grushinBox N₁ N₂ s r) =
        (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * volume.real (grushinBox N₁ N₂ s (r / 2)) := by
      have h2r : 2 * (r / 2) = r := by ring
      calc volume.real (grushinBox N₁ N₂ s r)
        _ = volume.real (grushinBox N₁ N₂ s (2 * (r / 2))) := by rw [h2r]
        _ = volume.real (grushinBox N₁ N₂ s 1) * (2 * (r / 2)) ^ grushinHomogeneousDim N₁ N₂ s :=
          volume_real_grushinBox_eq (by positivity)
        _ = (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s *
              (volume.real (grushinBox N₁ N₂ s 1) * (r / 2) ^ grushinHomogeneousDim N₁ N₂ s) := by
          rw [Real.mul_rpow zero_le_two hr2.le]
          ring
        _ = (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * volume.real (grushinBox N₁ N₂ s (r / 2)) := by
          rw [← volume_real_grushinBox_eq hr2]
    rw [hvr, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc |grushinBoxAvg s u z₀ r - grushinBoxAvg s u z₀ (r / 2)|
    _ ≤ (volume.real (grushinBox N₁ N₂ s (r / 2)))⁻¹ *
          ∫ z₁ in shiftedGrushinBox s z₀ r, |u z₁ - grushinBoxAvg s u z₀ r| := habs_int
    _ ≤ (volume.real (grushinBox N₁ N₂ s (r / 2)))⁻¹ *
          (C_P * r * ∫ z in shiftedGrushinBox s z₀ r, Real.sqrt (grushinGradSq s u z)) :=
      mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hvol2_pos.le)
    _ = C_P * (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * r *
          ((volume.real (grushinBox N₁ N₂ s r))⁻¹ *
            ∫ z in shiftedGrushinBox s z₀ r, Real.sqrt (grushinGradSq s u z)) := by
      rw [hvol_ratio]
      ring

private theorem tendsto_grushinBoxAvg_zero {N₁ N₂ : ℕ} {s ρ : ℝ}
    (hs : 0 ≤ s) (hρ : 0 < ρ)
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : Continuous u)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    Tendsto (fun k : ℕ ↦ grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ k)) atTop (nhds (u z₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (hu.continuousAt (x := z₀)) (ε / 2) (half_pos hε)
  have h1s : (0 : ℝ) < 1 + s := by linarith
  let η := min δ (δ ^ (1 / (1 + s)))
  have hη : 0 < η := lt_min hδ (Real.rpow_pos_of_pos hδ _)
  have ht0 : Tendsto (fun k : ℕ ↦ ρ / (2 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht0 η hη
  refine ⟨K, fun k hk ↦ ?_⟩
  let r := ρ / (2 : ℝ) ^ k
  have hr : 0 < r := div_pos hρ (pow_pos zero_lt_two k)
  have hr_lt : r < η := by
    have hk' := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hk'
    exact hk'
  have hvol_pos : 0 < volume.real (grushinBox N₁ N₂ s r) := volume_real_grushinBox_pos hr
  have hu_int : IntegrableOn u (shiftedGrushinBox s z₀ r) :=
    integrableOn_shiftedGrushinBox_of_continuous s z₀ r hu
  have hconst : u z₀ = (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
      ∫ _z in shiftedGrushinBox s z₀ r, u z₀ := by
    rw [setIntegral_const, smul_eq_mul, shiftedGrushinBox_volume_real, ← mul_assoc,
      inv_mul_cancel₀ hvol_pos.ne', one_mul]
  have hsub : grushinBoxAvg s u z₀ r - u z₀ =
      (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z in shiftedGrushinBox s z₀ r, (u z - u z₀) := by
    conv_lhs => rw [hconst]
    rw [grushinBoxAvg, ← mul_sub,
      ← integral_sub hu_int (integrableOn_const (shiftedGrushinBox_measure_lt_top s z₀ r).ne)]
  rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
  have hpt : ∀ z ∈ shiftedGrushinBox s z₀ r, ‖u z - u z₀‖ ≤ ε / 2 := by
    intro z hz
    rw [shiftedGrushinBox_eq_prod, mem_prod, Metric.mem_ball, Metric.mem_ball] at hz
    have hz1 : dist z.1 z₀.1 < δ := hz.1.trans (hr_lt.trans_le (min_le_left _ _))
    have hz2 : dist z.2 z₀.2 < δ := by
      have hr2 : r < δ ^ (1 / (1 + s)) := hr_lt.trans_le (min_le_right _ _)
      have hp := Real.rpow_lt_rpow hr.le hr2 h1s
      rw [← Real.rpow_mul hδ.le, one_div_mul_cancel h1s.ne', Real.rpow_one] at hp
      exact hz.2.trans hp
    rw [← dist_eq_norm]
    have hprod_lt : dist z z₀ < δ := by rw [Prod.dist_eq]; exact max_lt hz1 hz2
    exact (hcont hprod_lt).le
  calc (volume.real (grushinBox N₁ N₂ s r))⁻¹ * |∫ z in shiftedGrushinBox s z₀ r, (u z - u z₀)|
    _ ≤ (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
          ((ε / 2) * volume.real (shiftedGrushinBox s z₀ r)) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
      rw [← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const (shiftedGrushinBox_measure_lt_top s z₀ r) hpt
    _ = ε / 2 := by
      rw [shiftedGrushinBox_volume_real, ← mul_assoc, mul_comm _ (ε / 2), mul_assoc,
        inv_mul_cancel₀ hvol_pos.ne', mul_one]
    _ < ε := half_lt_self hε

private theorem inner_grushinBoxAvg_sub_le {N₁ N₂ : ℕ} {s ρ C_P : ℝ}
    (hs : 0 ≤ s) (hρ : 0 < ρ) (hCP : 0 < C_P)
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂))
    (hP : ∀ {r : ℝ}, 0 < r →
      ∫ z₁ in shiftedGrushinBox s z₀ r, |u z₁ - grushinBoxAvg s u z₀ r| ≤
        C_P * r * ∫ z in shiftedGrushinBox s z₀ r, Real.sqrt (grushinGradSq s u z)) :
    |u z₀ - grushinBoxAvg s u z₀ ρ| ≤
      2 * C_P * (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * ρ *
        grushinBoxMaximal s (fun w ↦ Real.sqrt (grushinGradSq s u w)) z₀ := by
  let g := fun w ↦ Real.sqrt (grushinGradSq s u w)
  have hg_cont : Continuous g := (continuous_grushinGradSq hs hu).sqrt
  have hg_supp : HasCompactSupport g :=
    (hasCompactSupport_grushinGradSq s huc).comp_left Real.sqrt_zero
  let A₁ := C_P * (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * ρ * grushinBoxMaximal s g z₀
  have hA₁_nonneg : 0 ≤ A₁ := by
    have hM_nonneg : 0 ≤ grushinBoxMaximal s g z₀ := ENNReal.toReal_nonneg
    positivity
  have hstep : ∀ k : ℕ,
      |grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ k) - grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ (k + 1))| ≤
        A₁ * (1 / 2 : ℝ) ^ k := by
    intro k
    have hrk : 0 < ρ / (2 : ℝ) ^ k := div_pos hρ (pow_pos zero_lt_two k)
    have hhalf_eq : (ρ / (2 : ℝ) ^ k) / 2 = ρ / (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      ring
    rw [← hhalf_eq]
    have h1 := grushinBoxAvg_sub_half_le hs hrk hu z₀ (hP hrk)
    have h2 := setAverage_abs_le_grushinBoxMaximal (s := s) hrk hg_cont hg_supp z₀
    have habs_g : ∀ w, |g w| = g w := fun w ↦ abs_of_nonneg (Real.sqrt_nonneg _)
    simp_rw [habs_g] at h2
    calc |grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ k) - grushinBoxAvg s u z₀ ((ρ / (2 : ℝ) ^ k) / 2)|
      _ ≤ C_P * (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * (ρ / (2 : ℝ) ^ k) *
            ((volume.real (grushinBox N₁ N₂ s (ρ / (2 : ℝ) ^ k)))⁻¹ *
              ∫ z in shiftedGrushinBox s z₀ (ρ / (2 : ℝ) ^ k), g z) := h1
      _ ≤ C_P * (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * (ρ / (2 : ℝ) ^ k) *
            grushinBoxMaximal s g z₀ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A₁ * (1 / 2 : ℝ) ^ k := by
        dsimp [A₁]
        rw [div_eq_mul_inv, one_div, inv_pow]
        ring
  have hpartial : ∀ n : ℕ,
      |grushinBoxAvg s u z₀ ρ - grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ n)| ≤ 2 * A₁ := by
    intro n
    have htele : grushinBoxAvg s u z₀ ρ - grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ n) =
        ∑ k ∈ Finset.range n,
          (grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ k) -
            grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ (k + 1))) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        ring
    rw [htele]
    calc |∑ k ∈ Finset.range n,
            (grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ k) -
              grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ (k + 1)))|
      _ ≤ ∑ k ∈ Finset.range n,
            |grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ k) -
              grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, A₁ * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ ↦ hstep k
      _ = A₁ * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ A₁ * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hA₁_nonneg
      _ = 2 * A₁ := by ring
  have hlim : Tendsto (fun n : ℕ ↦
      |grushinBoxAvg s u z₀ ρ - grushinBoxAvg s u z₀ (ρ / (2 : ℝ) ^ n)|) atTop
      (nhds |grushinBoxAvg s u z₀ ρ - u z₀|) :=
    (tendsto_const_nhds.sub (tendsto_grushinBoxAvg_zero hs hρ hu.continuous z₀)).abs
  have hbound := le_of_tendsto hlim (Eventually.of_forall hpartial)
  rw [abs_sub_comm] at hbound
  calc |u z₀ - grushinBoxAvg s u z₀ ρ|
    _ ≤ 2 * A₁ := hbound
    _ = 2 * C_P * (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s * ρ * grushinBoxMaximal s g z₀ := by
      dsimp [A₁]
      ring

private theorem tendsto_grushinBoxAvg_atTop_zero {N₁ N₂ : ℕ} {s ρ : ℝ}
    (hρ : 0 < ρ) (hN_pos : 0 < grushinHomogeneousDim N₁ N₂ s)
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hu : Continuous u) (huc : HasCompactSupport u)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    Tendsto (fun k : ℕ ↦ grushinBoxAvg s u z₀ ((2 : ℝ) ^ k * ρ)) atTop (nhds 0) := by
  let Ns := grushinHomogeneousDim N₁ N₂ s
  let I_u := ∫ w, |u w|
  have hu_abs_int : Integrable (fun w ↦ |u w|) := hu.abs.integrable_of_hasCompactSupport huc.abs
  let C₀ := (volume.real (grushinBox N₁ N₂ s 1) * ρ ^ Ns)⁻¹ * I_u
  have hbound : ∀ k : ℕ, ‖grushinBoxAvg s u z₀ ((2 : ℝ) ^ k * ρ)‖ ≤
      C₀ * ((2 : ℝ) ^ (-Ns)) ^ k := by
    intro k
    let rk := (2 : ℝ) ^ k * ρ
    have hrk : 0 < rk := mul_pos (pow_pos zero_lt_two k) hρ
    have hvolk_pos : 0 < volume.real (grushinBox N₁ N₂ s rk) := volume_real_grushinBox_pos hrk
    rw [Real.norm_eq_abs, grushinBoxAvg, abs_mul, abs_of_pos (inv_pos.mpr hvolk_pos)]
    have hint_le : |∫ z in shiftedGrushinBox s z₀ rk, u z| ≤ I_u := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hu_abs_int (.of_forall fun _ ↦ abs_nonneg _))
    have hvolk_eq : (volume.real (grushinBox N₁ N₂ s rk))⁻¹ =
        (volume.real (grushinBox N₁ N₂ s 1) * ρ ^ Ns)⁻¹ * ((2 : ℝ) ^ (-Ns)) ^ k := by
      have hvr : volume.real (grushinBox N₁ N₂ s rk) =
          volume.real (grushinBox N₁ N₂ s 1) * ρ ^ Ns * ((2 : ℝ) ^ Ns) ^ k := by
        rw [volume_real_grushinBox_eq hrk, Real.mul_rpow (pow_nonneg zero_le_two k) hρ.le,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
          mul_comm (k : ℝ) Ns, Real.rpow_mul zero_le_two, Real.rpow_natCast]
        ring
      rw [hvr, mul_inv, ← inv_pow, ← Real.rpow_neg zero_le_two]
    calc (volume.real (grushinBox N₁ N₂ s rk))⁻¹ * |∫ z in shiftedGrushinBox s z₀ rk, u z|
      _ ≤ (volume.real (grushinBox N₁ N₂ s rk))⁻¹ * I_u :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvolk_pos.le)
      _ = C₀ * ((2 : ℝ) ^ (-Ns)) ^ k := by
        rw [hvolk_eq]
        dsimp [C₀]
        ring
  have hq_lt : (2 : ℝ) ^ (-Ns) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have ht_geom : Tendsto (fun k : ℕ ↦ C₀ * ((2 : ℝ) ^ (-Ns)) ^ k) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _) hq_lt)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_geom
      (fun _ ↦ norm_nonneg _) hbound)

private theorem box_average_sqrt_grushinGradSq_le {N₁ N₂ : ℕ} {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
      ∫ z in shiftedGrushinBox s z₀ r, Real.sqrt (grushinGradSq s u z) ≤
      (volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) *
        r ^ (-grushinHomogeneousDim N₁ N₂ s / 2) *
        Real.sqrt (∫ w, grushinGradSq s u w) := by
  let Q := shiftedGrushinBox s z₀ r
  let g := fun z ↦ Real.sqrt (grushinGradSq s u z)
  have hQ_meas : MeasurableSet Q := measurableSet_shiftedGrushinBox s z₀ r
  have hg_cont : Continuous g := (continuous_grushinGradSq hs hu).sqrt
  have hg_int_Q : IntegrableOn g Q := integrableOn_shiftedGrushinBox_of_continuous s z₀ r hg_cont
  have hg2_cont : Continuous (grushinGradSq s u) := continuous_grushinGradSq hs hu
  have hg2_int_Q : IntegrableOn (grushinGradSq s u) Q :=
    integrableOn_shiftedGrushinBox_of_continuous s z₀ r hg2_cont
  have hg2_int : Integrable (grushinGradSq s u) :=
    hg2_cont.integrable_of_hasCompactSupport (hasCompactSupport_grushinGradSq s huc)
  have hvol_pos : 0 < volume.real (grushinBox N₁ N₂ s r) := volume_real_grushinBox_pos hr
  have hvolQ_eq : volume.real Q = volume.real (grushinBox N₁ N₂ s r) :=
    shiftedGrushinBox_volume_real s z₀ r
  let a := (volume.real Q)⁻¹ * ∫ z in Q, g z
  have hcs_var : 0 ≤ ∫ z in Q, (g z - a) ^ 2 :=
    setIntegral_nonneg hQ_meas fun _ _ ↦ sq_nonneg _
  have hexpand : ∫ z in Q, (g z - a) ^ 2 =
      (∫ z in Q, grushinGradSq s u z) - (volume.real Q)⁻¹ * (∫ z in Q, g z) ^ 2 := by
    have hfun : (fun z ↦ (g z - a) ^ 2) =
        fun z ↦ (grushinGradSq s u z - 2 * a * g z) + a ^ 2 := by
      funext z
      dsimp [g]
      rw [sub_sq, Real.sq_sqrt (grushinGradSq_nonneg s u z)]
      ring
    calc ∫ z in Q, (g z - a) ^ 2
      _ = ∫ z in Q, ((grushinGradSq s u z - 2 * a * g z) + a ^ 2) := by simp only [hfun]
      _ = (∫ z in Q, (grushinGradSq s u z - 2 * a * g z)) + ∫ _z in Q, a ^ 2 :=
        integral_add (hg2_int_Q.sub (hg_int_Q.const_mul _))
          (integrableOn_const (shiftedGrushinBox_measure_lt_top s z₀ r).ne)
      _ = (∫ z in Q, grushinGradSq s u z) - 2 * a * (∫ z in Q, g z) + volume.real Q * (a ^ 2) := by
        rw [integral_sub hg2_int_Q (hg_int_Q.const_mul _), integral_const_mul,
          setIntegral_const, smul_eq_mul]
      _ = (∫ z in Q, grushinGradSq s u z) - (volume.real Q)⁻¹ * (∫ z in Q, g z) ^ 2 := by
        dsimp [a]
        field_simp [hvol_pos.ne', hvolQ_eq]
        ring
  rw [hexpand, sub_nonneg] at hcs_var
  have hsq_le : (∫ z in Q, g z) ^ 2 ≤ volume.real Q * ∫ w, grushinGradSq s u w := by
    have hvolQ_nonneg : 0 ≤ volume.real Q := by
      rw [hvolQ_eq]
      exact hvol_pos.le
    have h1 : (∫ z in Q, g z) ^ 2 ≤ volume.real Q * ∫ z in Q, grushinGradSq s u z := by
      have hm := mul_le_mul_of_nonneg_left hcs_var hvolQ_nonneg
      rwa [← mul_assoc, mul_inv_cancel₀ (by rw [hvolQ_eq]; exact hvol_pos.ne'), one_mul] at hm
    have h2 : ∫ z in Q, grushinGradSq s u z ≤ ∫ w, grushinGradSq s u w :=
      setIntegral_le_integral hg2_int (.of_forall (grushinGradSq_nonneg s u))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hvolQ_nonneg)
  have hsqrt_le : ∫ z in Q, g z ≤
      Real.sqrt (volume.real (grushinBox N₁ N₂ s r)) * Real.sqrt (∫ w, grushinGradSq s u w) := by
    calc ∫ z in Q, g z
      _ = Real.sqrt ((∫ z in Q, g z) ^ 2) :=
        (Real.sqrt_sq (setIntegral_nonneg hQ_meas fun _ _ ↦ Real.sqrt_nonneg _)).symm
      _ ≤ Real.sqrt (volume.real Q * ∫ w, grushinGradSq s u w) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (volume.real (grushinBox N₁ N₂ s r)) *
            Real.sqrt (∫ w, grushinGradSq s u w) := by
        rw [hvolQ_eq, Real.sqrt_mul hvol_pos.le]
  have hvol_rpow : (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
      Real.sqrt (volume.real (grushinBox N₁ N₂ s r)) =
      (volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) *
        r ^ (-grushinHomogeneousDim N₁ N₂ s / 2) := by
    have hvr := volume_real_grushinBox_eq (N₁ := N₁) (N₂ := N₂) (s := s) hr
    have hvol1_pos : 0 < volume.real (grushinBox N₁ N₂ s 1) :=
      volume_real_grushinBox_pos zero_lt_one
    rw [Real.sqrt_eq_rpow]
    have hinv : (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
        (volume.real (grushinBox N₁ N₂ s r)) ^ (1 / 2 : ℝ) =
        (volume.real (grushinBox N₁ N₂ s r)) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hvol_pos]
      congr 1
      norm_num
    rw [hinv, hvr, Real.mul_rpow hvol1_pos.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    congr 2
    ring
  calc (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z in Q, g z
    _ ≤ (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
          (Real.sqrt (volume.real (grushinBox N₁ N₂ s r)) *
            Real.sqrt (∫ w, grushinGradSq s u w)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (inv_nonneg.mpr hvol_pos.le)
    _ = ((volume.real (grushinBox N₁ N₂ s r))⁻¹ *
          Real.sqrt (volume.real (grushinBox N₁ N₂ s r))) *
        Real.sqrt (∫ w, grushinGradSq s u w) := by
      ring
    _ = (volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) *
          r ^ (-grushinHomogeneousDim N₁ N₂ s / 2) * Real.sqrt (∫ w, grushinGradSq s u w) := by
      rw [hvol_rpow]

private theorem outer_grushinBoxAvg_le {N₁ N₂ : ℕ} {s ρ C_P : ℝ}
    (hs : 0 ≤ s) (hN : 2 < grushinHomogeneousDim N₁ N₂ s) (hρ : 0 < ρ) (hCP : 0 < C_P)
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂))
    (hP : ∀ {r : ℝ}, 0 < r →
      ∫ z₁ in shiftedGrushinBox s z₀ r, |u z₁ - grushinBoxAvg s u z₀ r| ≤
        C_P * r * ∫ z in shiftedGrushinBox s z₀ r, Real.sqrt (grushinGradSq s u z)) :
    |grushinBoxAvg s u z₀ ρ| ≤
      (C_P * (2 : ℝ) ^ grushinHomogeneousDim N₁ N₂ s *
        (volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) *
        (1 - (2 : ℝ) ^ (-(grushinHomogeneousDim N₁ N₂ s - 2) / 2))⁻¹) *
        ρ ^ (-(grushinHomogeneousDim N₁ N₂ s - 2) / 2) *
        Real.sqrt (∫ w, grushinGradSq s u w) := by
  let Ns := grushinHomogeneousDim N₁ N₂ s
  let q : ℝ := (2 : ℝ) ^ (-(Ns - 2) / 2)
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let B₀ := C_P * (2 : ℝ) ^ Ns * (volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) *
    ρ ^ (-(Ns - 2) / 2) * Real.sqrt (∫ w, grushinGradSq s u w)
  have hB₀_nonneg : 0 ≤ B₀ := by positivity
  have hstep : ∀ k : ℕ,
      |grushinBoxAvg s u z₀ ((2 : ℝ) ^ (k + 1) * ρ) - grushinBoxAvg s u z₀ ((2 : ℝ) ^ k * ρ)| ≤
        B₀ * q ^ k := by
    intro k
    let rk := (2 : ℝ) ^ (k + 1) * ρ
    have hrk : 0 < rk := mul_pos (pow_pos zero_lt_two (k + 1)) hρ
    have hhalf_eq : rk / 2 = (2 : ℝ) ^ k * ρ := by
      dsimp [rk]
      rw [pow_succ']
      ring
    rw [← hhalf_eq]
    have h1 := grushinBoxAvg_sub_half_le hs hrk hu z₀ (hP hrk)
    have h2 := box_average_sqrt_grushinGradSq_le hs hrk hu huc z₀
    have hexp_rk : rk * rk ^ (-Ns / 2) ≤ ρ ^ (-(Ns - 2) / 2) * q ^ k := by
      have h1_rk : rk * rk ^ (-Ns / 2) = rk ^ (-(Ns - 2) / 2) := by
        calc rk * rk ^ (-Ns / 2) = rk ^ (1 : ℝ) * rk ^ (-Ns / 2) := by rw [Real.rpow_one]
          _ = rk ^ (1 + -Ns / 2) := (Real.rpow_add hrk 1 (-Ns / 2)).symm
          _ = rk ^ (-(Ns - 2) / 2) := by congr 1; ring
      have heq_q : rk ^ (-(Ns - 2) / 2) = ρ ^ (-(Ns - 2) / 2) * q ^ (k + 1) := by
        dsimp [rk, q]
        rw [Real.mul_rpow (pow_nonneg zero_le_two _) hρ.le,
          ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two,
          mul_comm ((k + 1 : ℕ) : ℝ) (-(Ns - 2) / 2), Real.rpow_mul zero_le_two,
          Real.rpow_natCast, mul_comm]
      rw [h1_rk, heq_q]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_nonneg hq_lt.le (Nat.le_succ k))
        (Real.rpow_nonneg hρ.le _)
    calc |grushinBoxAvg s u z₀ rk - grushinBoxAvg s u z₀ (rk / 2)|
      _ ≤ C_P * (2 : ℝ) ^ Ns * rk *
            ((volume.real (grushinBox N₁ N₂ s rk))⁻¹ *
              ∫ z in shiftedGrushinBox s z₀ rk, Real.sqrt (grushinGradSq s u z)) := h1
      _ ≤ C_P * (2 : ℝ) ^ Ns * rk *
            ((volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) * rk ^ (-Ns / 2) *
              Real.sqrt (∫ w, grushinGradSq s u w)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_P * (2 : ℝ) ^ Ns * (volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) *
            (rk * rk ^ (-Ns / 2)) * Real.sqrt (∫ w, grushinGradSq s u w) := by ring
      _ ≤ C_P * (2 : ℝ) ^ Ns * (volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) *
            (ρ ^ (-(Ns - 2) / 2) * q ^ k) * Real.sqrt (∫ w, grushinGradSq s u w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_rk (by positivity))
          (Real.sqrt_nonneg _)
      _ = B₀ * q ^ k := by
        dsimp [B₀]
        ring
  have hpartial : ∀ n : ℕ,
      |grushinBoxAvg s u z₀ ((2 : ℝ) ^ n * ρ) - grushinBoxAvg s u z₀ ρ| ≤
        B₀ * (1 - q)⁻¹ := by
    intro n
    have htele : grushinBoxAvg s u z₀ ((2 : ℝ) ^ n * ρ) - grushinBoxAvg s u z₀ ρ =
        ∑ k ∈ Finset.range n,
          (grushinBoxAvg s u z₀ ((2 : ℝ) ^ (k + 1) * ρ) -
            grushinBoxAvg s u z₀ ((2 : ℝ) ^ k * ρ)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        ring
    rw [htele]
    calc |∑ k ∈ Finset.range n,
            (grushinBoxAvg s u z₀ ((2 : ℝ) ^ (k + 1) * ρ) -
              grushinBoxAvg s u z₀ ((2 : ℝ) ^ k * ρ))|
      _ ≤ ∑ k ∈ Finset.range n,
            |grushinBoxAvg s u z₀ ((2 : ℝ) ^ (k + 1) * ρ) -
              grushinBoxAvg s u z₀ ((2 : ℝ) ^ k * ρ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, B₀ * q ^ k := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = B₀ * ∑ k ∈ Finset.range n, q ^ k := by rw [← Finset.mul_sum]
      _ ≤ B₀ * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_left
          ((Summable.sum_le_tsum (Finset.range n) (fun k _ ↦ pow_nonneg hq_nonneg k)
            (summable_geometric_of_lt_one hq_nonneg hq_lt)).trans_eq
            (tsum_geometric_of_lt_one hq_nonneg hq_lt)) hB₀_nonneg
  have hlim : Tendsto (fun n : ℕ ↦
      |grushinBoxAvg s u z₀ ((2 : ℝ) ^ n * ρ) - grushinBoxAvg s u z₀ ρ|) atTop
      (nhds |0 - grushinBoxAvg s u z₀ ρ|) :=
    ((tendsto_grushinBoxAvg_atTop_zero hρ (zero_lt_two.trans hN) hu.continuous huc z₀).sub
      tendsto_const_nhds).abs
  have hbound := le_of_tendsto hlim (Eventually.of_forall hpartial)
  rw [zero_sub, abs_neg] at hbound
  calc |grushinBoxAvg s u z₀ ρ|
    _ ≤ B₀ * (1 - q)⁻¹ := hbound
    _ = (C_P * (2 : ℝ) ^ Ns * (volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) *
          (1 - q)⁻¹) * ρ ^ (-(Ns - 2) / 2) * Real.sqrt (∫ w, grushinGradSq s u w) := by
      dsimp [B₀]
      ring

private theorem hedberg_pointwise_le {A₁ A₂ Ns x G₂ M : ℝ}
    (hN : 2 < Ns) (hx : 0 ≤ x) (hG : 0 ≤ G₂) (hM : 0 ≤ M)
    (h : ∀ ρ : ℝ, 0 < ρ → x ≤ A₁ * ρ * M + A₂ * ρ ^ (-(Ns - 2) / 2) * Real.sqrt G₂) :
    x ≤ (A₁ + A₂) * G₂ ^ (1 / Ns) * M ^ ((Ns - 2) / Ns) := by
  have hNs_pos : 0 < Ns := zero_lt_two.trans hN
  rcases hG.eq_or_lt with rfl | hG_pos
  · have h1 := h 1 zero_lt_one
    simp only [Real.sqrt_zero, mul_zero, add_zero, mul_one] at h1
    rcases hM.eq_or_lt with rfl | _hM_pos
    · have hx0 : x = 0 := le_antisymm (by simpa using h1) hx
      have hG0 : (0 : ℝ) ^ Ns⁻¹ = 0 := Real.zero_rpow (inv_ne_zero hNs_pos.ne')
      simp [hx0, hG0]
    · have h2 : ∀ n : ℕ, A₁ * (1 / ((n : ℝ) + 1)) * M ≥ x := fun n ↦ by
        simpa using h (1 / ((n : ℝ) + 1)) (by positivity)
      have ht : Tendsto (fun n : ℕ ↦ A₁ * (1 / ((n : ℝ) + 1)) * M) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const M
      have hx0 : x = 0 := le_antisymm (ge_of_tendsto ht (Eventually.of_forall h2)) hx
      have hG0 : (0 : ℝ) ^ Ns⁻¹ = 0 := Real.zero_rpow (inv_ne_zero hNs_pos.ne')
      simp [hx0, hG0]
  · rcases hM.eq_or_lt with rfl | hM_pos
    · have h2 : ∀ n : ℕ, A₂ * ((n : ℝ) + 1) ^ (-(Ns - 2) / 2) * Real.sqrt G₂ ≥ x := fun n ↦ by
        simpa using h ((n : ℝ) + 1) (by positivity)
      have hneg : -((Ns - 2) / 2) = -(Ns - 2) / 2 := by ring
      have ht : Tendsto (fun n : ℕ ↦ A₂ * ((n : ℝ) + 1) ^ (-(Ns - 2) / 2) * Real.sqrt G₂)
          atTop (nhds 0) := by
        have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(Ns - 2) / 2)) atTop (nhds 0) := by
          simp_rw [← hneg]
          exact (tendsto_rpow_neg_atTop (by linarith : 0 < (Ns - 2) / 2)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds.mul ht1).mul_const (Real.sqrt G₂)
      have hx0 : x = 0 := le_antisymm (ge_of_tendsto ht (Eventually.of_forall h2)) hx
      have hM0 : (0 : ℝ) ^ ((Ns - 2) / Ns) = 0 :=
        Real.zero_rpow (div_ne_zero (sub_pos.mpr hN).ne' hNs_pos.ne')
      simp [hx0, hM0]
    · let ρ := (Real.sqrt G₂ / M) ^ (2 / Ns)
      have hρ : 0 < ρ := Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.mpr hG_pos) hM_pos) _
      have hterm1 : ρ * M = G₂ ^ (1 / Ns) * M ^ ((Ns - 2) / Ns) := by
        dsimp [ρ]
        rw [Real.sqrt_eq_rpow, Real.div_rpow (Real.rpow_nonneg hG_pos.le _) hM_pos.le,
          ← Real.rpow_mul hG_pos.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hM_pos.le]
        have hM_comb : M ^ (-(2 / Ns)) * M = M ^ ((Ns - 2) / Ns) := by
          calc M ^ (-(2 / Ns)) * M = M ^ (-(2 / Ns)) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = M ^ (-(2 / Ns) + 1) := (Real.rpow_add hM_pos _ _).symm
            _ = M ^ ((Ns - 2) / Ns) := by congr 1; field_simp [hNs_pos.ne']; ring
        rw [hM_comb]
        congr 2
        field_simp [hNs_pos.ne']
      have hterm2 : ρ ^ (-(Ns - 2) / 2) * Real.sqrt G₂ = G₂ ^ (1 / Ns) * M ^ ((Ns - 2) / Ns) := by
        dsimp [ρ]
        rw [Real.sqrt_eq_rpow,
          ← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hG_pos.le _) hM_pos.le),
          Real.div_rpow (Real.rpow_nonneg hG_pos.le _) hM_pos.le,
          ← Real.rpow_mul hG_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]
        have hG_comb : G₂ ^ ((1 / 2 : ℝ) * (2 / Ns) * (-(Ns - 2) / 2)) * G₂ ^ (1 / 2 : ℝ) =
            G₂ ^ (1 / Ns) := by
          rw [← Real.rpow_add hG_pos]
          congr 1
          field_simp [hNs_pos.ne']
          ring
        have hM_exp : -(2 / Ns * (-(Ns - 2) / 2)) = (Ns - 2) / Ns := by
          field_simp [hNs_pos.ne']
        rw [hM_exp, mul_right_comm (G₂ ^ _), ← mul_assoc, hG_comb]
      calc x ≤ A₁ * (ρ * M) + A₂ * (ρ ^ (-(Ns - 2) / 2) * Real.sqrt G₂) := by linarith [h ρ hρ]
        _ = (A₁ + A₂) * G₂ ^ (1 / Ns) * M ^ ((Ns - 2) / Ns) := by
          rw [hterm1, hterm2]
          ring

/-- Global Grushin Sobolev inequality: when `0 ≤ s`, `s = 0 ∨ 1 ≤ N₁`, and
`2 < grushinHomogeneousDim N₁ N₂ s`, there exists `C > 0` such that every `C¹_c` function `ψ`
satisfies
`(∫ z, |ψ z| ^ (2 * λ_s)) ^ (1 / λ_s) ≤ C * ∫ z, grushinGradSq s ψ z`
where `λ_s = grushinSobolevHalfExponent N₁ N₂ s`. -/
theorem exists_grushinSobolev_const {N₁ N₂ : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hdeg : s = 0 ∨ 1 ≤ N₁) (hN : 2 < grushinHomogeneousDim N₁ N₂ s) :
    ∃ C > 0, ∀ {ψ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
      (_hψ : ContDiff ℝ 1 ψ) (_hψc : HasCompactSupport ψ),
      (∫ z, |ψ z| ^ (2 * grushinSobolevHalfExponent N₁ N₂ s)) ^
        (1 / grushinSobolevHalfExponent N₁ N₂ s) ≤
      C * ∫ z, grushinGradSq s ψ z := by
  obtain ⟨C_P, hCP, hP⟩ := exists_grushinBox_poincare_const (N₁ := N₁) (N₂ := N₂) hs hdeg
  obtain ⟨C_M, hCM, hM⟩ := exists_grushinBoxMaximal_l2_const (N₁ := N₁) (N₂ := N₂) hs
  let Ns := grushinHomogeneousDim N₁ N₂ s
  let lam := grushinSobolevHalfExponent N₁ N₂ s
  have hNs_pos : 0 < Ns := zero_lt_two.trans hN
  have hlam_pos : 0 < lam := grushinSobolevHalfExponent_pos hN
  have hvol1_pos : 0 < volume.real (grushinBox N₁ N₂ s 1) := volume_real_grushinBox_pos zero_lt_one
  let q : ℝ := (2 : ℝ) ^ (-(Ns - 2) / 2)
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let A₁ := 2 * C_P * (2 : ℝ) ^ Ns
  let A₂ := C_P * (2 : ℝ) ^ Ns * (volume.real (grushinBox N₁ N₂ s 1)) ^ (-(1 / 2 : ℝ)) *
    (1 - q)⁻¹
  have _hA₁ : 0 < A₁ := by positivity
  have _hA₂ : 0 < A₂ := by
    have : 0 < 1 - q := sub_pos.mpr hq_lt
    positivity
  refine ⟨((A₁ + A₂) ^ (2 * lam) * C_M) ^ (1 / lam), by positivity, fun {ψ} hψ hψc ↦ ?_⟩
  let g := fun w ↦ Real.sqrt (grushinGradSq s ψ w)
  let G₂ := ∫ w, grushinGradSq s ψ w
  let M := grushinBoxMaximal s g
  have hG₂_nonneg : 0 ≤ G₂ := integral_nonneg (grushinGradSq_nonneg s ψ)
  have hg_cont : Continuous g := (continuous_grushinGradSq hs hψ).sqrt
  have hg_supp : HasCompactSupport g :=
    (hasCompactSupport_grushinGradSq s hψc).comp_left Real.sqrt_zero
  obtain ⟨hM2_int, hM2_le⟩ := hM g hg_cont hg_supp
  have hM2_eq : ∫ z, (M z) ^ 2 ≤ C_M * G₂ := by
    have hg2 : ∀ z, (g z) ^ 2 = grushinGradSq s ψ z := fun z ↦
      Real.sq_sqrt (grushinGradSq_nonneg s ψ z)
    simpa [M, G₂, hg2] using hM2_le
  have hpt_hed : ∀ z, |ψ z| ≤ (A₁ + A₂) * G₂ ^ (1 / Ns) * (M z) ^ ((Ns - 2) / Ns) := by
    intro z
    refine hedberg_pointwise_le hN (abs_nonneg _) hG₂_nonneg ENNReal.toReal_nonneg
      fun ρ hρ ↦ ?_
    have hin := inner_grushinBoxAvg_sub_le hs hρ hCP hψ hψc z (fun hr ↦ hP z hr hψ)
    have hout := outer_grushinBoxAvg_le hs hN hρ hCP hψ hψc z (fun hr ↦ hP z hr hψ)
    have htri : |ψ z| ≤ |ψ z - grushinBoxAvg s ψ z ρ| + |grushinBoxAvg s ψ z ρ| := by
      simpa [sub_add_cancel] using abs_add_le (ψ z - grushinBoxAvg s ψ z ρ) (grushinBoxAvg s ψ z ρ)
    linarith
  have hpt_pow : ∀ z, |ψ z| ^ (2 * lam) ≤
      ((A₁ + A₂) ^ (2 * lam) * G₂ ^ (2 * lam / Ns)) * (M z) ^ 2 := by
    intro z
    have h2lam : 0 ≤ 2 * lam := by positivity
    have hMz : 0 ≤ M z := ENNReal.toReal_nonneg
    have h1 := Real.rpow_le_rpow (abs_nonneg _) (hpt_hed z) h2lam
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hMz _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hG₂_nonneg _),
      ← Real.rpow_mul hG₂_nonneg, ← Real.rpow_mul hMz] at h1
    have hexp1 : 1 / Ns * (2 * lam) = 2 * lam / Ns := by ring
    have hexp2 : (Ns - 2) / Ns * (2 * lam) = 2 := by
      dsimp [lam]
      rw [grushinSobolevHalfExponent_def]
      field_simp [hNs_pos.ne', (sub_pos.mpr hN).ne']
      ring
    rw [hexp1, hexp2, Real.rpow_two] at h1
    exact h1
  have hlhs_int : Integrable (fun z ↦ |ψ z| ^ (2 * lam)) :=
    ((hψ.continuous.abs.rpow_const fun _ ↦ Or.inr (by positivity))).integrable_of_hasCompactSupport
      (hψc.abs.rpow_const (by positivity))
  have hint_pow : ∫ z, |ψ z| ^ (2 * lam) ≤
      ((A₁ + A₂) ^ (2 * lam) * C_M) * G₂ ^ lam := by
    calc ∫ z, |ψ z| ^ (2 * lam)
      _ ≤ ∫ z, ((A₁ + A₂) ^ (2 * lam) * G₂ ^ (2 * lam / Ns)) * (M z) ^ 2 :=
        integral_mono hlhs_int (hM2_int.const_mul _) hpt_pow
      _ = ((A₁ + A₂) ^ (2 * lam) * G₂ ^ (2 * lam / Ns)) * ∫ z, (M z) ^ 2 :=
        integral_const_mul _ _
      _ ≤ ((A₁ + A₂) ^ (2 * lam) * G₂ ^ (2 * lam / Ns)) * (C_M * G₂) :=
        mul_le_mul_of_nonneg_left hM2_eq (by positivity)
      _ = ((A₁ + A₂) ^ (2 * lam) * C_M) * (G₂ ^ (2 * lam / Ns) * G₂) := by ring
      _ = ((A₁ + A₂) ^ (2 * lam) * C_M) * G₂ ^ lam := by
        congr 1
        calc G₂ ^ (2 * lam / Ns) * G₂
          _ = G₂ ^ (2 * lam / Ns) * G₂ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = G₂ ^ (2 * lam / Ns + 1) := (Real.rpow_add' hG₂_nonneg (by positivity)).symm
          _ = G₂ ^ lam := by
            congr 1
            dsimp [lam]
            rw [grushinSobolevHalfExponent_def]
            field_simp [hNs_pos.ne', (sub_pos.mpr hN).ne']
            ring
  have hlhs_nonneg : 0 ≤ ∫ z, |ψ z| ^ (2 * lam) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc (∫ z, |ψ z| ^ (2 * lam)) ^ (1 / lam)
    _ ≤ (((A₁ + A₂) ^ (2 * lam) * C_M) * G₂ ^ lam) ^ (1 / lam) :=
      Real.rpow_le_rpow hlhs_nonneg hint_pow (by positivity)
    _ = ((A₁ + A₂) ^ (2 * lam) * C_M) ^ (1 / lam) * (G₂ ^ lam) ^ (1 / lam) :=
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hG₂_nonneg _)
    _ = ((A₁ + A₂) ^ (2 * lam) * C_M) ^ (1 / lam) * G₂ := by
      rw [← Real.rpow_mul hG₂_nonneg, mul_one_div_cancel hlam_pos.ne', Real.rpow_one]

/-- Localized box Grushin Sobolev inequality on `grushinBox N₁ N₂ s R` with gradient and `L²`
terms on `grushinBox N₁ N₂ s (2 * R)` when `0 ≤ s`, `s = 0 ∨ 1 ≤ N₁`, and
`2 < grushinHomogeneousDim N₁ N₂ s`. -/
theorem exists_grushinBox_sobolev_const {N₁ N₂ : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hdeg : s = 0 ∨ 1 ≤ N₁) (hN : 2 < grushinHomogeneousDim N₁ N₂ s) :
    ∃ C > 0, ∀ {R : ℝ} (_hR : 0 < R)
      {w : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
      (_hw : ContDiff ℝ 1 w),
      (∫ z in grushinBox N₁ N₂ s R,
        |w z| ^ (2 * grushinSobolevHalfExponent N₁ N₂ s)) ^
          (1 / grushinSobolevHalfExponent N₁ N₂ s) ≤
      C * R ^ (grushinHomogeneousDim N₁ N₂ s *
          (1 / grushinSobolevHalfExponent N₁ N₂ s - 1) + 2) *
        (∫ z in grushinBox N₁ N₂ s (2 * R), grushinGradSq s w z) +
      C * R ^ (grushinHomogeneousDim N₁ N₂ s *
          (1 / grushinSobolevHalfExponent N₁ N₂ s - 1)) *
        ∫ z in grushinBox N₁ N₂ s (2 * R), (w z) ^ 2 := by
  obtain ⟨C_S, hCS, hSob⟩ := exists_grushinSobolev_const (N₁ := N₁) (N₂ := N₂) hs hdeg hN
  obtain ⟨ψ, C_cut, _hCcut, _, _, _, _, _, hcutR⟩ :=
    exists_grushinBox_cutoff (N₁ := N₁) (N₂ := N₂) hs
  let Ns := grushinHomogeneousDim N₁ N₂ s
  let lam := grushinSobolevHalfExponent N₁ N₂ s
  have hNs_pos : 0 < Ns := zero_lt_two.trans hN
  have hlam_pos : 0 < lam := grushinSobolevHalfExponent_pos hN
  refine ⟨2 * C_S * max 1 C_cut, by positivity, fun {R} hR {w} hw ↦ ?_⟩
  obtain ⟨hφ_smooth, hφ_supp, hφ_range, hφ_one, hφ_out, hφ_grad, _, _⟩ := hcutR R hR
  let φ := fun z ↦ ψ (grushinDilate s R⁻¹ z)
  let u := fun z ↦ w z * φ z
  have hφ1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by exact_mod_cast le_top)
  have hu : ContDiff ℝ 1 u := hw.mul hφ1
  have huc : HasCompactSupport u := hφ_supp.mul_left
  have hlhs_le : (∫ z in grushinBox N₁ N₂ s R, |w z| ^ (2 * lam)) ^ (1 / lam) ≤
      C_S * ∫ z, grushinGradSq s u z := by
    have hbox_eq : ∫ z in grushinBox N₁ N₂ s R, |w z| ^ (2 * lam) =
        ∫ z in grushinBox N₁ N₂ s R, |u z| ^ (2 * lam) := by
      refine setIntegral_congr_fun (isOpen_grushinBox N₁ N₂ s R).measurableSet fun z hz ↦ ?_
      have h1 := hφ_one z hz
      dsimp only at h1
      dsimp [u, φ]
      rw [h1, mul_one]
    have hu_int : Integrable (fun z ↦ |u z| ^ (2 * lam)) :=
      (hu.continuous.abs.rpow_const fun _ ↦ Or.inr (by positivity)).integrable_of_hasCompactSupport
        (huc.abs.rpow_const (by positivity))
    have hint_le : ∫ z in grushinBox N₁ N₂ s R, |u z| ^ (2 * lam) ≤
        ∫ z, |u z| ^ (2 * lam) :=
      setIntegral_le_integral hu_int (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hnonneg : 0 ≤ ∫ z in grushinBox N₁ N₂ s R, |u z| ^ (2 * lam) :=
      setIntegral_nonneg (isOpen_grushinBox N₁ N₂ s R).measurableSet
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [hbox_eq]
    exact (Real.rpow_le_rpow hnonneg hint_le (by positivity)).trans (hSob hu huc)
  have hgrad_pt : ∀ z, grushinGradSq s u z ≤
      (grushinBox N₁ N₂ s (2 * R)).indicator
        (fun z ↦ 2 * grushinGradSq s w z + 2 * (C_cut / R ^ 2) * (w z) ^ 2) z := by
    intro z
    by_cases hz : z ∈ grushinBox N₁ N₂ s (2 * R)
    · rw [Set.indicator_of_mem hz]
      have hprod := grushinGradSq_mul (s := s) (hw.differentiable one_ne_zero z)
        (hφ1.differentiable one_ne_zero z)
      have hcross : 2 * w z * φ z * grushinInner s w φ z ≤
          (φ z) ^ 2 * grushinGradSq s w z + (w z) ^ 2 * grushinGradSq s φ z := by
        rw [grushinInner_def, grushinGradSq_def, grushinGradSq_def]
        have hx_cs : |⟪∇ (fun x ↦ w (x, z.2)) z.1, ∇ (fun x ↦ φ (x, z.2)) z.1⟫_ℝ| ≤
            ‖∇ (fun x ↦ w (x, z.2)) z.1‖ * ‖∇ (fun x ↦ φ (x, z.2)) z.1‖ :=
          abs_real_inner_le_norm _ _
        have hy_cs : |⟪∇ (fun y ↦ w (z.1, y)) z.2, ∇ (fun y ↦ φ (z.1, y)) z.2⟫_ℝ| ≤
            ‖∇ (fun y ↦ w (z.1, y)) z.2‖ * ‖∇ (fun y ↦ φ (z.1, y)) z.2‖ :=
          abs_real_inner_le_norm _ _
        have hx_amgm : 2 * (|φ z| * ‖∇ (fun x ↦ w (x, z.2)) z.1‖) *
            (|w z| * ‖∇ (fun x ↦ φ (x, z.2)) z.1‖) ≤
            (φ z) ^ 2 * ‖∇ (fun x ↦ w (x, z.2)) z.1‖ ^ 2 +
              (w z) ^ 2 * ‖∇ (fun x ↦ φ (x, z.2)) z.1‖ ^ 2 := by
          nlinarith [sq_nonneg (|φ z| * ‖∇ (fun x ↦ w (x, z.2)) z.1‖ -
            |w z| * ‖∇ (fun x ↦ φ (x, z.2)) z.1‖), sq_abs (φ z), sq_abs (w z)]
        have hy_amgm : 2 * (|φ z| * ‖∇ (fun y ↦ w (z.1, y)) z.2‖) *
            (|w z| * ‖∇ (fun y ↦ φ (z.1, y)) z.2‖) ≤
            (φ z) ^ 2 * ‖∇ (fun y ↦ w (z.1, y)) z.2‖ ^ 2 +
              (w z) ^ 2 * ‖∇ (fun y ↦ φ (z.1, y)) z.2‖ ^ 2 := by
          nlinarith [sq_nonneg (|φ z| * ‖∇ (fun y ↦ w (z.1, y)) z.2‖ -
            |w z| * ‖∇ (fun y ↦ φ (z.1, y)) z.2‖), sq_abs (φ z), sq_abs (w z)]
        have hx_term : 2 * w z * φ z *
            ⟪∇ (fun x ↦ w (x, z.2)) z.1, ∇ (fun x ↦ φ (x, z.2)) z.1⟫_ℝ ≤
            2 * (|φ z| * ‖∇ (fun x ↦ w (x, z.2)) z.1‖) *
              (|w z| * ‖∇ (fun x ↦ φ (x, z.2)) z.1‖) := by
          calc 2 * w z * φ z *
                ⟪∇ (fun x ↦ w (x, z.2)) z.1, ∇ (fun x ↦ φ (x, z.2)) z.1⟫_ℝ
            _ ≤ |2 * w z * φ z *
                  ⟪∇ (fun x ↦ w (x, z.2)) z.1, ∇ (fun x ↦ φ (x, z.2)) z.1⟫_ℝ| := le_abs_self _
            _ = 2 * |w z| * |φ z| *
                  |⟪∇ (fun x ↦ w (x, z.2)) z.1, ∇ (fun x ↦ φ (x, z.2)) z.1⟫_ℝ| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
            _ ≤ 2 * |w z| * |φ z| *
                  (‖∇ (fun x ↦ w (x, z.2)) z.1‖ * ‖∇ (fun x ↦ φ (x, z.2)) z.1‖) :=
              mul_le_mul_of_nonneg_left hx_cs (by positivity)
            _ = 2 * (|φ z| * ‖∇ (fun x ↦ w (x, z.2)) z.1‖) *
                  (|w z| * ‖∇ (fun x ↦ φ (x, z.2)) z.1‖) := by ring
        have hy_term : 2 * w z * φ z *
            ⟪∇ (fun y ↦ w (z.1, y)) z.2, ∇ (fun y ↦ φ (z.1, y)) z.2⟫_ℝ ≤
            2 * (|φ z| * ‖∇ (fun y ↦ w (z.1, y)) z.2‖) *
              (|w z| * ‖∇ (fun y ↦ φ (z.1, y)) z.2‖) := by
          calc 2 * w z * φ z *
                ⟪∇ (fun y ↦ w (z.1, y)) z.2, ∇ (fun y ↦ φ (z.1, y)) z.2⟫_ℝ
            _ ≤ |2 * w z * φ z *
                  ⟪∇ (fun y ↦ w (z.1, y)) z.2, ∇ (fun y ↦ φ (z.1, y)) z.2⟫_ℝ| := le_abs_self _
            _ = 2 * |w z| * |φ z| *
                  |⟪∇ (fun y ↦ w (z.1, y)) z.2, ∇ (fun y ↦ φ (z.1, y)) z.2⟫_ℝ| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
            _ ≤ 2 * |w z| * |φ z| *
                  (‖∇ (fun y ↦ w (z.1, y)) z.2‖ * ‖∇ (fun y ↦ φ (z.1, y)) z.2‖) :=
              mul_le_mul_of_nonneg_left hy_cs (by positivity)
            _ = 2 * (|φ z| * ‖∇ (fun y ↦ w (z.1, y)) z.2‖) *
                  (|w z| * ‖∇ (fun y ↦ φ (z.1, y)) z.2‖) := by ring
        have hws : 0 ≤ ‖z.1‖ ^ (2 * s) := Real.rpow_nonneg (norm_nonneg _) _
        nlinarith
      have hφ_sq_le : (φ z) ^ 2 ≤ 1 := by
        nlinarith [(hφ_range z).1, (hφ_range z).2]
      have hφ_g_le : grushinGradSq s φ z ≤ C_cut / R ^ 2 := hφ_grad z
      change grushinGradSq s (fun p ↦ w p * φ p) z ≤ _
      rw [hprod]
      nlinarith [grushinGradSq_nonneg s w z, sq_nonneg (w z)]
    · rw [Set.indicator_of_notMem hz]
      have hφ_z : φ z = 0 := by
        by_contra hne
        exact hz (hφ_out hne)
      have hmin : IsLocalMin φ z :=
        Filter.Eventually.of_forall fun p ↦ by rw [hφ_z]; exact (hφ_range p).1
      have hf0 : fderiv ℝ φ z = 0 := IsLocalMin.fderiv_eq_zero hmin
      have hφd : HasFDerivAt φ (fderiv ℝ φ z) (z.1, z.2) :=
        (hφ1.differentiable one_ne_zero z).hasFDerivAt
      have hφ_grad0 : grushinGradSq s φ z = 0 := by
        rw [grushinGradSq_def]
        have hx0 : ∇ (fun x ↦ φ (x, z.2)) z.1 = 0 := by
          have hc : HasFDerivAt (fun x ↦ φ (x, z.2))
              ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ _ _)) z.1 :=
            HasFDerivAt.comp z.1 (g := φ) (f := fun x ↦ (x, z.2)) hφd
              (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
          rw [gradient, hc.fderiv, hf0, ContinuousLinearMap.zero_comp, map_zero]
        have hy0 : ∇ (fun y ↦ φ (z.1, y)) z.2 = 0 := by
          have hc : HasFDerivAt (fun y ↦ φ (z.1, y))
              ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ _ _)) z.2 :=
            HasFDerivAt.comp z.2 (g := φ) (f := fun y ↦ (z.1, y)) hφd
              (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
          rw [gradient, hc.fderiv, hf0, ContinuousLinearMap.zero_comp, map_zero]
        simp [hx0, hy0]
      have hprod := grushinGradSq_mul (s := s) (hw.differentiable one_ne_zero z)
        (hφ1.differentiable one_ne_zero z)
      change grushinGradSq s (fun p ↦ w p * φ p) z ≤ 0
      rw [hprod, hφ_z, hφ_grad0]
      ring_nf
      exact le_rfl
  have hB2_comp : IsCompact
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N₁)) (2 * R) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin N₂)) ((2 * R) ^ (1 + s))) :=
    (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin N₁))) (r := 2 * R)).prod
      (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin N₂))) (r := (2 * R) ^ (1 + s)))
  have hB2_sub : grushinBox N₁ N₂ s (2 * R) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin N₁)) (2 * R) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin N₂)) ((2 * R) ^ (1 + s)) := by
    rw [grushinBox_def]
    exact Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hw_grad_int : IntegrableOn (grushinGradSq s w) (grushinBox N₁ N₂ s (2 * R)) :=
    ((continuous_grushinGradSq hs hw).locallyIntegrable.integrableOn_isCompact hB2_comp).mono_set
      hB2_sub
  have hw_sq_int : IntegrableOn (fun z ↦ (w z) ^ 2) (grushinBox N₁ N₂ s (2 * R)) :=
    (((hw.continuous.pow 2)).locallyIntegrable.integrableOn_isCompact hB2_comp).mono_set hB2_sub
  have hrhs_int_box : IntegrableOn
      (fun z ↦ 2 * grushinGradSq s w z + 2 * (C_cut / R ^ 2) * (w z) ^ 2)
      (grushinBox N₁ N₂ s (2 * R)) :=
    (hw_grad_int.const_mul 2).add (hw_sq_int.const_mul _)
  have hu_grad_int : Integrable (grushinGradSq s u) :=
    (continuous_grushinGradSq hs hu).integrable_of_hasCompactSupport
      (hasCompactSupport_grushinGradSq s huc)
  set I₁ : ℝ := ∫ z in grushinBox N₁ N₂ s (2 * R), grushinGradSq s w z
  set I₂ : ℝ := ∫ z in grushinBox N₁ N₂ s (2 * R), (w z) ^ 2
  have hint_u : ∫ z, grushinGradSq s u z ≤ 2 * I₁ + 2 * C_cut * R ^ (-2 : ℝ) * I₂ := by
    have h1 : ∫ z, grushinGradSq s u z ≤
        ∫ z in grushinBox N₁ N₂ s (2 * R),
          (2 * grushinGradSq s w z + 2 * (C_cut / R ^ 2) * (w z) ^ 2) :=
      (integral_mono hu_grad_int
        (hrhs_int_box.integrable_indicator
          (isOpen_grushinBox N₁ N₂ s (2 * R)).measurableSet) hgrad_pt).trans_eq
        (integral_indicator (isOpen_grushinBox N₁ N₂ s (2 * R)).measurableSet)
    rw [integral_add (hw_grad_int.const_mul 2) (hw_sq_int.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    have hR2 : C_cut / R ^ 2 = C_cut * R ^ (-2 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast R 2, ← Real.rpow_neg hR.le]
      norm_num
    rw [hR2] at h1
    have h1' : ∫ z, grushinGradSq s u z ≤ 2 * I₁ + 2 * (C_cut * R ^ (-2 : ℝ)) * I₂ := h1
    linarith [h1', show 2 * (C_cut * R ^ (-2 : ℝ)) * I₂ = 2 * C_cut * R ^ (-2 : ℝ) * I₂ by ring]
  have hexp_grad : Ns * (1 / lam - 1) + 2 = 0 := by
    dsimp [Ns, lam]
    rw [one_div_grushinSobolevHalfExponent hN]
    have hNs0 : grushinHomogeneousDim N₁ N₂ s ≠ 0 := hNs_pos.ne'
    field_simp [hNs0]
    ring
  have hexp_l2 : Ns * (1 / lam - 1) = -2 := by linarith
  have hw_grad_nonneg : 0 ≤ I₁ :=
    setIntegral_nonneg (isOpen_grushinBox N₁ N₂ s (2 * R)).measurableSet
      fun _ _ ↦ grushinGradSq_nonneg s w _
  have hw_sq_nonneg : 0 ≤ I₂ :=
    setIntegral_nonneg (isOpen_grushinBox N₁ N₂ s (2 * R)).measurableSet fun _ _ ↦ sq_nonneg _
  have h1_le_max : (1 : ℝ) ≤ max 1 C_cut := le_max_left 1 C_cut
  have hCcut_le_max : C_cut ≤ max 1 C_cut := le_max_right 1 C_cut
  calc (∫ z in grushinBox N₁ N₂ s R, |w z| ^ (2 * grushinSobolevHalfExponent N₁ N₂ s)) ^
          (1 / grushinSobolevHalfExponent N₁ N₂ s)
    _ ≤ C_S * ∫ z, grushinGradSq s u z := hlhs_le
    _ ≤ C_S * (2 * I₁ + 2 * C_cut * R ^ (-2 : ℝ) * I₂) :=
      mul_le_mul_of_nonneg_left hint_u hCS.le
    _ ≤ (2 * C_S * max 1 C_cut *
          R ^ (grushinHomogeneousDim N₁ N₂ s *
            (1 / grushinSobolevHalfExponent N₁ N₂ s - 1) + 2)) *
          (∫ z in grushinBox N₁ N₂ s (2 * R), grushinGradSq s w z) +
        (2 * C_S * max 1 C_cut *
          R ^ (grushinHomogeneousDim N₁ N₂ s *
            (1 / grushinSobolevHalfExponent N₁ N₂ s - 1))) *
          ∫ z in grushinBox N₁ N₂ s (2 * R), (w z) ^ 2 := by
      have hI₁ : ∫ z in grushinBox N₁ N₂ s (2 * R), grushinGradSq s w z = I₁ := rfl
      have hI₂ : ∫ z in grushinBox N₁ N₂ s (2 * R), (w z) ^ 2 = I₂ := rfl
      have hNs : grushinHomogeneousDim N₁ N₂ s = Ns := rfl
      have hlam : grushinSobolevHalfExponent N₁ N₂ s = lam := rfl
      rw [hI₁, hI₂, hNs, hlam]
      rw [hexp_grad, hexp_l2, Real.rpow_zero, mul_one]
      have _hdist : C_S * (2 * I₁ + 2 * C_cut * R ^ (-2 : ℝ) * I₂) =
          C_S * (2 * I₁) + C_S * (2 * C_cut * R ^ (-2 : ℝ) * I₂) := by ring
      have hterm1 : C_S * (2 * I₁) ≤ (2 * C_S * max 1 C_cut) * I₁ := by
        calc C_S * (2 * I₁) = (2 * C_S * 1) * I₁ := by ring
          _ ≤ (2 * C_S * max 1 C_cut) * I₁ :=
            mul_le_mul_of_nonneg_right (by nlinarith) hw_grad_nonneg
      have hterm2 : C_S * (2 * C_cut * R ^ (-2 : ℝ) * I₂) ≤
          (2 * C_S * max 1 C_cut * R ^ (-2 : ℝ)) * I₂ := by
        have hR2_nonneg : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg hR.le _
        have hc_le : C_S * (2 * C_cut * R ^ (-2 : ℝ)) ≤ 2 * C_S * max 1 C_cut * R ^ (-2 : ℝ) := by
          calc C_S * (2 * C_cut * R ^ (-2 : ℝ)) = (2 * C_S * C_cut) * R ^ (-2 : ℝ) := by ring
            _ ≤ (2 * C_S * max 1 C_cut) * R ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right (by nlinarith) hR2_nonneg
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc_le hw_sq_nonneg
      linarith

end SobolevHelpers

end PaperLib.PDE
