/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.NearestNeighbor.Stereographic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Geometry.Sphere.CapMeasure
import PaperLib.Geometry.Sphere.ZonalIntegral

/-!
# Spherical Measure Estimate and the K-Ply Ball Separator Theorem

This module proves the great-sphere cap-hitting probability estimate and the Miller–Teng–Thurston–
Vavasis geometric separator theorem for finite `K`-ply open-ball systems in Euclidean space `ℝ^d`
(`d ≥ 1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Spherical great-sphere hitting bound
   (`PaperLib.SimpleGraph.greatSphere_inter_openSphericalCap_measure_le`)**:
   for `d ≥ 2`, the uniform sphere probability that a random great `(d - 1)`-sphere hits an open
   cap `B̃` is at most `√(2 π d) * d ^ (1 / d) * σ_d(B̃) ^ (1 / d)`.
2. **Main ball-system separator (`PaperLib.SimpleGraph.exists_ball_separator_of_hasBallPly`)**:
   partition `I = I⁺ ⊔ I⁻ ⊔ S` with `|I⁺|, |I⁻| ≤ ((d + 1) / (d + 2)) |I|`,
   `|S| ≤ C_ball(K, d) |I|^(1 - 1/d)`, and strict pairwise separation
   `max (r i) (r j) < ‖f i - f j‖` for `i ∈ I⁺`, `j ∈ I⁻`.

## Main declarations

* `PaperLib.SimpleGraph.greatSphere_inter_openSphericalCap_measure_le`: great-sphere cap-hitting
  measure bound for `d ≥ 2`.
* `PaperLib.SimpleGraph.ballSeparatorConst`, `PaperLib.SimpleGraph.ballSeparatorConst_def`,
  `PaperLib.SimpleGraph.ballSeparatorConst_pos`: explicit separator constant `C_ball(K, d)`.
* `PaperLib.SimpleGraph.exists_ball_separator_of_hasBallPly`: `K`-ply ball separator theorem.

## References

* G. L. Miller, S.-H. Teng, W. P. Thurston, and S. A. Vavasis, "Separators for sphere-packings
  and nearest neighbor graphs", *Journal of the ACM* **44** (1997), no. 1, 1–29,
  `doi:10.1145/256292.256294`.
-/

public section

open scoped BigOperators Finset InnerProductSpace

namespace PaperLib.SimpleGraph

/-! ### Spherical Measure Estimate and the K-Ply Ball Separator Theorem -/

section SphericalMeasureAndBallSeparator

private lemma norm_sq_euclideanSpace {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_euclideanSpace {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma sphericalZonalDensityConst_ge_half {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℝ) ≤ Metric.sphericalZonalDensityConst d := by
  have hd1 : 1 ≤ d := le_trans (by decide) hd
  have h1 := Metric.sphericalCapMeasure_eq_integral hd1 (t := -1) (by norm_num)
  rw [Metric.sphericalCapMeasure_neg_one hd1] at h1
  have hd_half : (0 : ℝ) ≤ (d : ℝ) / 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hint_le : ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) ≤ 2 := by
    have hint1 : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1))
        MeasureTheory.volume (-1) 1 := by
      have ha : 0 < (d : ℝ) / 2 := by positivity
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
        (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume (-1) 1 :=
      intervalIntegrable_const
    have hle : ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) ≤
        ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun τ hτ ↦ ?_
      have h0 : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
      have h1_le : 1 - τ ^ 2 ≤ 1 := by nlinarith [sq_nonneg τ]
      exact Real.rpow_le_one h0 h1_le hd_half
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    linarith
  have hpos_const : 0 < Metric.sphericalZonalDensityConst d :=
    Metric.sphericalZonalDensityConst_pos hd1
  nlinarith

private lemma integral_one_sub_rpow_eq {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht1 : t < 1) :
    ∫ τ in t..1, (1 - τ) ^ ((d : ℝ) / 2 - 1) = (2 / (d : ℝ)) * (1 - t) ^ ((d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_half_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hd_sub_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let F : ℝ → ℝ := fun τ ↦ -(2 / (d : ℝ)) * (1 - τ) ^ ((d : ℝ) / 2)
  have hF_cont : ContinuousOn F (Set.Icc t 1) := by
    refine Continuous.continuousOn ?_
    refine continuous_const.mul (Continuous.rpow_const (continuous_const.sub continuous_id) ?_)
    intro x
    exact Or.inr hd_half_pos.le
  have hF_deriv : ∀ τ ∈ Set.Ioo t 1, HasDerivAt F ((1 - τ) ^ ((d : ℝ) / 2 - 1)) τ := by
    intro τ hτ
    have hpos : 0 < 1 - τ := sub_pos.mpr hτ.2
    have h1 : HasDerivAt (fun x ↦ 1 - x) (-1) τ := (hasDerivAt_id τ).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x ↦ (1 - x) ^ ((d : ℝ) / 2))
        ((1 - τ) ^ ((d : ℝ) / 2 - 1) * ((d : ℝ) / 2) * (-1)) τ :=
      (h1.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)
    have h3 : HasDerivAt F (-(2 / (d : ℝ)) * ((1 - τ) ^ ((d : ℝ) / 2 - 1) *
        ((d : ℝ) / 2) * (-1))) τ := h2.const_mul (-(2 / (d : ℝ)))
    refine h3.congr_deriv ?_
    field_simp [hd_pos.ne']
  have hint : IntervalIntegrable (fun τ ↦ (1 - τ) ^ ((d : ℝ) / 2 - 1))
      MeasureTheory.volume t 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht1.le]
    intro τ _
    by_cases hpow : (d : ℝ) / 2 - 1 = 0
    · simp only [hpow, Real.rpow_zero]
      exact continuousWithinAt_const
    · have hpos_pow : 0 < (d : ℝ) / 2 - 1 := lt_of_le_of_ne hd_sub_nonneg (Ne.symm hpow)
      exact (continuous_const.sub continuous_id).continuousWithinAt.rpow_const
        (Or.inr hpos_pow.le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1.le hF_cont hF_deriv hint
  rw [hftc]
  simp only [F, sub_self, Real.zero_rpow hd_half_pos.ne', mul_zero, neg_mul]
  ring

private lemma exists_unit_mem_sphereEquator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E)
    (w : Metric.sphere (0 : E) 1) :
    ∃ z : Metric.sphere (0 : E) 1, z ∈ TauCeti.sphereEquator (w : E) := by
  have hw_ne : (w : E) ≠ 0 := by
    intro h0
    have hn : ‖(w : E)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hspan_le : Module.finrank ℝ (Submodule.span ℝ {(w : E)}) ≤ 1 :=
    (finrank_span_singleton hw_ne).le
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {(w : E)})
  have horth_pos : 0 < Module.finrank ℝ (Submodule.span ℝ {(w : E)})ᗮ := by omega
  have : Nontrivial (Submodule.span ℝ {(w : E)})ᗮ := Module.finrank_pos_iff.mp horth_pos
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : (Submodule.span ℝ {(w : E)})ᗮ)
  have hv_ambient_ne : (v : E) ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hv_norm_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hv_ambient_ne
  refine ⟨⟨‖(v : E)‖⁻¹ • (v : E), ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le),
      inv_mul_cancel₀ hv_norm_pos.ne']
  · rw [TauCeti.mem_sphereEquator]
    have hv_orth := v.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv_orth
    rw [real_inner_smul_left]
    rw [real_inner_comm]
    rw [hv_orth, mul_zero]

/-- **Great-sphere cap-hitting probability bound** (`Lemma 3.4` / `lem:bs_nn_cap_hitting_prob`):
for `d ≥ 2`, a unit vector `u ∈ S^d`, and a nonempty proper open spherical cap
`B̃ = {z ∈ S^d | t < ⟪z, u⟫}` with `t ∈ (-1, 1)`, the hitting set
`A = {w ∈ S^d | S_w ∩ B̃ ≠ ∅}` is Borel measurable and satisfies
`σ_d(A) ≤ √(2 π d) * d^(1/d) * σ_d(B̃)^(1/d)`. -/
theorem greatSphere_inter_openSphericalCap_measure_le {d : ℕ} (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
    let Btilde : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
      Metric.openSphericalCap (u : EuclideanSpace ℝ (Fin (d + 1))) t
    let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
      {w | (TauCeti.sphereEquator (w : EuclideanSpace ℝ (Fin (d + 1))) ∩ Btilde).Nonempty}
    MeasurableSet A ∧
      σ.real A ≤ Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) *
        (σ.real Btilde) ^ (1 / (d : ℝ)) := by
  intro σ Btilde A
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  have hfin2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by omega
  have hfin3 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by omega
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp u.2
  have hu_ne : (u : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
    rw [← norm_ne_zero_iff, hu_norm]; exact one_ne_zero
  by_cases ht_neg : t < 0
  · have hA_univ : A = Set.univ := by
      ext w
      simp only [Set.mem_univ, iff_true, A]
      obtain ⟨z₀, hz₀⟩ := exists_unit_mem_sphereEquator hfin2 w
      by_cases hinner : 0 ≤ ⟪(z₀ : EuclideanSpace ℝ (Fin (d + 1))),
          (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
      · exact ⟨z₀, hz₀, by rw [Metric.mem_openSphericalCap]; linarith⟩
      · refine ⟨-z₀, ?_, ?_⟩
        · rw [TauCeti.mem_sphereEquator] at hz₀ ⊢
          change ⟪-(z₀ : EuclideanSpace ℝ (Fin (d + 1))),
            (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0
          rw [inner_neg_left, hz₀, neg_zero]
        · rw [Metric.mem_openSphericalCap]
          change t < ⟪-(z₀ : EuclideanSpace ℝ (Fin (d + 1))),
            (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
          rw [inner_neg_left]
          linarith
    have hA_meas : MeasurableSet A := by rw [hA_univ]; exact MeasurableSet.univ
    have hA_real : σ.real A = 1 := by
      rw [hA_univ, MeasureTheory.measureReal_def, MeasureTheory.measure_univ]
      norm_num
    have hhemi_sub : Metric.openHemisphere (u : EuclideanSpace ℝ (Fin (d + 1))) ⊆ Btilde := by
      intro z hz
      rw [Metric.mem_openHemisphere] at hz
      rw [Metric.mem_openSphericalCap]
      exact lt_trans ht_neg hz
    have hhemi_meas : σ (Metric.openHemisphere (u : EuclideanSpace ℝ (Fin (d + 1)))) = 1 / 2 :=
      TauCeti.Probability.uniformSphereMeasure_openHemisphere hfin2 hu_ne
    have hB_ge : (1 / 2 : ℝ) ≤ σ.real Btilde := by
      have h1 : (σ.real (Metric.openHemisphere (u : EuclideanSpace ℝ (Fin (d + 1))))) = 1 / 2 := by
        rw [MeasureTheory.measureReal_def, hhemi_meas]; norm_num
      rw [← h1]
      exact MeasureTheory.measureReal_mono hhemi_sub
    have h2_le_sqrt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * d) := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have h4 : (4 : ℝ) ≤ 2 * Real.pi * d := by nlinarith
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (2 * Real.pi * d) := Real.sqrt_le_sqrt h4
    have hd_rpow_ge : (1 : ℝ) ≤ (d : ℝ) ^ (1 / (d : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h2_rpow_le : (2 : ℝ) ^ (1 / (d : ℝ)) ≤ 2 := by
      have hle1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hd_pos.le
      calc (2 : ℝ) ^ (1 / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
        _ = 2 := Real.rpow_one 2
    have hrpow_B : (1 / 2 : ℝ) ^ (1 / (d : ℝ)) ≤ (σ.real Btilde) ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hB_ge (by positivity)
    have hprod1 : (2 : ℝ) ^ (1 / (d : ℝ)) * (1 / 2 : ℝ) ^ (1 / (d : ℝ)) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    refine ⟨hA_meas, ?_⟩
    rw [hA_real]
    calc (1 : ℝ) = (2 : ℝ) ^ (1 / (d : ℝ)) * (1 / 2 : ℝ) ^ (1 / (d : ℝ)) := hprod1.symm
      _ ≤ (Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ))) *
            (σ.real Btilde) ^ (1 / (d : ℝ)) := by
          refine mul_le_mul ?_ hrpow_B (by positivity) (by positivity)
          calc (2 : ℝ) ^ (1 / (d : ℝ)) ≤ 2 := h2_rpow_le
            _ = 2 * 1 := (mul_one 2).symm
            _ ≤ Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) :=
                mul_le_mul h2_le_sqrt hd_rpow_ge (by norm_num) (by positivity)
      _ = Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) *
            (σ.real Btilde) ^ (1 / (d : ℝ)) := by ring
  · have ht_nonneg : 0 ≤ t := not_lt.mp ht_neg
    let rho : ℝ := Real.arccos t
    have hcos_rho : Real.cos rho = t := Real.cos_arccos ht.1.le ht.2.le
    have hrho_pos : 0 < rho := Real.arccos_pos.mpr ht.2
    have hrho_le : rho ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr ht_nonneg
    have hsin_pos : 0 < Real.sin rho :=
      Real.sin_pos_of_pos_of_lt_pi hrho_pos (lt_of_le_of_lt hrho_le (by linarith [Real.pi_pos]))
    have hA_eq : A = {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        |⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ| < Real.sin rho} := by
      ext w
      have hw_norm : ‖(w : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp w.2
      let u_perp : EuclideanSpace ℝ (Fin (d + 1)) :=
        (u : EuclideanSpace ℝ (Fin (d + 1))) -
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ •
            (w : EuclideanSpace ℝ (Fin (d + 1)))
      have hw_orth : ⟪(w : EuclideanSpace ℝ (Fin (d + 1))), u_perp⟫_ℝ = 0 := by
        simp only [u_perp, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one, real_inner_comm]
        ring
      have hu_perp_norm_sq : ‖u_perp‖ ^ 2 =
          1 - ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ^ 2 := by
        rw [norm_sub_sq_real]
        simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu_norm, hw_norm,
          one_pow, mul_one, sq_abs]
        ring
      have hu_perp_inner : ⟪u_perp, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = ‖u_perp‖ ^ 2 := by
        rw [hu_perp_norm_sq, real_inner_comm]
        simp only [u_perp, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu_norm, one_pow]
        ring
      constructor
      · rintro ⟨z, hz_eq, hz_cap⟩
        rw [TauCeti.mem_sphereEquator] at hz_eq
        rw [Metric.mem_openSphericalCap] at hz_cap
        have hz_norm : ‖(z : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
          mem_sphere_zero_iff_norm.mp z.2
        have hzu : ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
            (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ =
            ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), u_perp⟫_ℝ := by
          simp only [u_perp, inner_sub_right, real_inner_smul_right, hz_eq, mul_zero, sub_zero]
        have ht_lt_norm : t < ‖u_perp‖ := by
          calc t < ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
                (u : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := hz_cap
            _ = ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), u_perp⟫_ℝ := hzu
            _ ≤ ‖(z : EuclideanSpace ℝ (Fin (d + 1)))‖ * ‖u_perp‖ := real_inner_le_norm _ _
            _ = ‖u_perp‖ := by rw [hz_norm, one_mul]
        have hsq_lt : t ^ 2 < ‖u_perp‖ ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg u_perp]) ht_lt_norm
        have hsin_sq : Real.sin rho ^ 2 = 1 - t ^ 2 := by
          rw [← hcos_rho]
          linarith [Real.sin_sq_add_cos_sq rho]
        have hinner_sq : ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ^ 2 < Real.sin rho ^ 2 := by
          linarith
        exact sq_lt_sq.mp hinner_sq |>.trans_le (le_of_eq (abs_of_pos hsin_pos))
      · intro hlt
        have hinner_sq : ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ^ 2 < Real.sin rho ^ 2 :=
          sq_lt_sq.mpr (by simpa [abs_of_pos hsin_pos] using hlt)
        have hsin_sq : Real.sin rho ^ 2 = 1 - t ^ 2 := by
          rw [← hcos_rho]
          linarith [Real.sin_sq_add_cos_sq rho]
        have hsq_lt : t ^ 2 < ‖u_perp‖ ^ 2 := by linarith
        have ht_lt_norm : t < ‖u_perp‖ :=
          (sq_lt_sq₀ ht_nonneg (norm_nonneg _)).mp hsq_lt
        have hu_perp_pos : 0 < ‖u_perp‖ := lt_of_le_of_lt ht_nonneg ht_lt_norm
        let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
          ⟨‖u_perp‖⁻¹ • u_perp, by
            rw [mem_sphere_zero_iff_norm, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hu_perp_pos.le), inv_mul_cancel₀ hu_perp_pos.ne']⟩
        refine ⟨z, ?_, ?_⟩
        · rw [TauCeti.mem_sphereEquator]
          simp only [z, real_inner_smul_left]
          rw [real_inner_comm, hw_orth, mul_zero]
        · rw [Metric.mem_openSphericalCap]
          simp only [z, real_inner_smul_left, hu_perp_inner]
          have hcalc : ‖u_perp‖⁻¹ * ‖u_perp‖ ^ 2 = ‖u_perp‖ := by
            field_simp [hu_perp_pos.ne']
          rw [hcalc]
          exact ht_lt_norm
    have hA_open : IsOpen A := by
      rw [hA_eq]
      have hcont : Continuous (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          |⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ|) :=
        continuous_abs.comp ((continuous_const.inner continuous_subtype_val))
      exact isOpen_lt hcont continuous_const
    have hA_meas : MeasurableSet A := hA_open.measurableSet
    let S_pos : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
      {w | 0 < ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ∧
        ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ≤
          Real.sin rho}
    let S_zero : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
      {w | ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0}
    let S_neg : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
      {w | 0 < ⟪-(u : EuclideanSpace ℝ (Fin (d + 1))), (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ∧
        ⟪-(u : EuclideanSpace ℝ (Fin (d + 1))), (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ≤
          Real.sin rho}
    have hA_sub : A ⊆ S_pos ∪ (S_zero ∪ S_neg) := by
      intro w hw
      rw [hA_eq] at hw
      have hlt : |⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ| < Real.sin rho := hw
      rcases lt_trichotomy ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ 0 with hneg | hzero | hpos
      · right; right
        simp only [S_neg, Set.mem_ofPred_eq, inner_neg_left]
        rw [abs_of_neg hneg] at hlt
        exact ⟨neg_pos.mpr hneg, hlt.le⟩
      · right; left
        exact hzero
      · left
        simp only [S_pos, Set.mem_ofPred_eq]
        rw [abs_of_pos hpos] at hlt
        exact ⟨hpos, hlt.le⟩
    have hS_zero : σ S_zero = 0 :=
      TauCeti.Probability.uniformSphereMeasure_inner_eq_zero hfin2 hu_ne
    have hS_pos : σ.real S_pos ≤
        Real.sqrt ((d : ℝ) / (2 * Real.pi)) * Real.sin rho := by
      have hle := TauCeti.Probability.uniformSphereMeasure_inner_Ioc_le hfin3 hu_norm hsin_pos.le
        (t := Real.sin rho)
      rw [hfin] at hle
      simpa [σ, S_pos, MeasureTheory.measureReal_def] using hle
    have hS_neg : σ.real S_neg ≤
        Real.sqrt ((d : ℝ) / (2 * Real.pi)) * Real.sin rho := by
      have hneg_norm : ‖-(u : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp [hu_norm]
      have hle := TauCeti.Probability.uniformSphereMeasure_inner_Ioc_le hfin3 hneg_norm
        hsin_pos.le (t := Real.sin rho)
      rw [hfin] at hle
      simpa [σ, S_neg, MeasureTheory.measureReal_def] using hle
    have hA_upper_sin : σ.real A ≤
        2 * Real.sqrt ((d : ℝ) / (2 * Real.pi)) * Real.sin rho := by
      have hμ_le : σ A ≤ σ S_pos + (σ S_zero + σ S_neg) :=
        (MeasureTheory.measure_mono hA_sub).trans
          ((MeasureTheory.measure_union_le _ _).trans
            (add_le_add_right (MeasureTheory.measure_union_le _ _) _))
      rw [hS_zero, zero_add] at hμ_le
      have hfin_pos : σ S_pos ≠ ⊤ := MeasureTheory.measure_ne_top σ S_pos
      have hfin_neg : σ S_neg ≠ ⊤ := MeasureTheory.measure_ne_top σ S_neg
      have hreal_le : σ.real A ≤ σ.real S_pos + σ.real S_neg := by
        rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
          MeasureTheory.measureReal_def, ← ENNReal.toReal_add hfin_pos hfin_neg]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_pos, hfin_neg⟩) hμ_le
      linarith
    have hA_upper_rho : σ.real A ≤ Real.sqrt (2 * (d : ℝ) / Real.pi) * rho := by
      have hsin_le : Real.sin rho ≤ rho := Real.sin_le hrho_pos.le
      have hsqrt_id : 2 * Real.sqrt ((d : ℝ) / (2 * Real.pi)) =
          Real.sqrt (2 * (d : ℝ) / Real.pi) := by
        calc 2 * Real.sqrt ((d : ℝ) / (2 * Real.pi))
            = Real.sqrt (2 ^ 2) * Real.sqrt ((d : ℝ) / (2 * Real.pi)) := by
                rw [Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt 4 * Real.sqrt ((d : ℝ) / (2 * Real.pi)) := by norm_num
          _ = Real.sqrt (4 * ((d : ℝ) / (2 * Real.pi))) :=
              (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _).symm
          _ = Real.sqrt (2 * (d : ℝ) / Real.pi) := by congr 1; ring
      calc σ.real A ≤ 2 * Real.sqrt ((d : ℝ) / (2 * Real.pi)) * Real.sin rho := hA_upper_sin
        _ ≤ 2 * Real.sqrt ((d : ℝ) / (2 * Real.pi)) * rho :=
            mul_le_mul_of_nonneg_left hsin_le (by positivity)
        _ = Real.sqrt (2 * (d : ℝ) / Real.pi) * rho := by rw [hsqrt_id]
    have hB_cap : σ.real Btilde = Metric.sphericalCapMeasure d t := by
      have h := Metric.uniformSphereMeasure_real_openSphericalCap
        (E := EuclideanSpace ℝ (Fin (d + 1))) hfin2 u t
      rw [hfin] at h
      simpa [σ, Btilde] using h
    have hB_int : Metric.sphericalCapMeasure d t =
        Metric.sphericalZonalDensityConst d *
          ∫ τ in t..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) :=
      Metric.sphericalCapMeasure_eq_integral (by omega : 1 ≤ d) ⟨ht.1.le, ht.2.le⟩
    have h_int_lb : (2 / (d : ℝ)) * (1 - t) ^ ((d : ℝ) / 2) ≤
        ∫ τ in t..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) := by
      rw [← integral_one_sub_rpow_eq hd ht.2]
      have hd_sub_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 - 1 := by linarith
      have hint1 : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ ((d : ℝ) / 2 - 1))
          MeasureTheory.volume t 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht.2.le]
        intro τ _
        by_cases hpow : (d : ℝ) / 2 - 1 = 0
        · simp only [hpow, Real.rpow_zero]; exact continuousWithinAt_const
        · have hpos_pow : 0 < (d : ℝ) / 2 - 1 := lt_of_le_of_ne hd_sub_nonneg (Ne.symm hpow)
          exact (continuous_const.sub continuous_id).continuousWithinAt.rpow_const
            (Or.inr hpos_pow.le)
      have hint2 : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1))
          MeasureTheory.volume t 1 := by
        have ha : 0 < (d : ℝ) / 2 := by positivity
        refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
          (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)).mono_set ?_
        rw [Set.uIcc_of_le ht.2.le, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc_left ht.1.le
      refine intervalIntegral.integral_mono_on ht.2.le hint1 hint2 fun τ hτ ↦ ?_
      have hτ0 : 0 ≤ τ := le_trans ht_nonneg hτ.1
      have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
      have hle : 1 - τ ≤ 1 - τ ^ 2 := by nlinarith
      exact Real.rpow_le_rpow h1τ hle hd_sub_nonneg
    have h_one_sub_t : (rho / Real.pi) ^ 2 ≤ 1 - t := by
      have hjordan : (2 / Real.pi) * (rho / 2) ≤ Real.sin (rho / 2) :=
        Real.mul_le_sin (by linarith) (by linarith)
      have hsin_half : rho / Real.pi ≤ Real.sin (rho / 2) := by
        linarith [show (2 / Real.pi) * (rho / 2) = rho / Real.pi by ring]
      have hhalf_sq : (rho / Real.pi) ^ 2 ≤ Real.sin (rho / 2) ^ 2 :=
        sq_le_sq' (by linarith [div_nonneg hrho_pos.le Real.pi_pos.le]) hsin_half
      have htrig : 1 - t = 2 * Real.sin (rho / 2) ^ 2 := by
        rw [← hcos_rho]
        have hcos2 : Real.cos rho = 2 * Real.cos (rho / 2) ^ 2 - 1 := by
          simpa [show 2 * (rho / 2) = rho by ring] using Real.cos_two_mul (rho / 2)
        linarith [Real.sin_sq_add_cos_sq (rho / 2)]
      linarith [sq_nonneg (Real.sin (rho / 2))]
    have hB_lb : (rho / Real.pi) ^ (d : ℝ) / (d : ℝ) ≤ σ.real Btilde := by
      rw [hB_cap, hB_int]
      have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
      have h1 : (1 / 2 : ℝ) * ((2 / (d : ℝ)) * (1 - t) ^ ((d : ℝ) / 2)) ≤
          Metric.sphericalZonalDensityConst d *
            ∫ τ in t..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) := by
        refine mul_le_mul (sphericalZonalDensityConst_ge_half hd) h_int_lb
          (mul_nonneg (by positivity) (Real.rpow_nonneg h1t_nonneg _))
          (Metric.sphericalZonalDensityConst_pos (by omega)).le
      have h2 : (1 - t) ^ ((d : ℝ) / 2) ≥ ((rho / Real.pi) ^ 2) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) h_one_sub_t (by positivity)
      have h3 : ((rho / Real.pi) ^ 2) ^ ((d : ℝ) / 2) = (rho / Real.pi) ^ (d : ℝ) := by
        rw [← Real.rpow_natCast (rho / Real.pi) 2, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [h3] at h2
      have h4 : (rho / Real.pi) ^ (d : ℝ) / (d : ℝ) =
          (1 / 2 : ℝ) * ((2 / (d : ℝ)) * (rho / Real.pi) ^ (d : ℝ)) := by
        field_simp [hd_pos.ne']
      rw [h4]
      exact h1.trans' (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
        (by norm_num))
    have hrho_ub : rho ≤ Real.pi * (d : ℝ) ^ (1 / (d : ℝ)) * (σ.real Btilde) ^ (1 / (d : ℝ)) := by
      have hmul : (rho / Real.pi) ^ (d : ℝ) ≤ (d : ℝ) * σ.real Btilde :=
        (div_le_iff₀ hd_pos).mp hB_lb |>.trans_eq (mul_comm _ _)
      have hrpow := Real.rpow_le_rpow (by positivity) hmul (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      have hlhs : ((rho / Real.pi) ^ (d : ℝ)) ^ (1 / (d : ℝ)) = rho / Real.pi := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      rw [hlhs, Real.mul_rpow hd_pos.le MeasureTheory.measureReal_nonneg] at hrpow
      exact (div_le_iff₀ Real.pi_pos).mp hrpow |>.trans_eq (by ring)
    refine ⟨hA_meas, ?_⟩
    calc σ.real A ≤ Real.sqrt (2 * (d : ℝ) / Real.pi) * rho := hA_upper_rho
      _ ≤ Real.sqrt (2 * (d : ℝ) / Real.pi) *
            (Real.pi * (d : ℝ) ^ (1 / (d : ℝ)) * (σ.real Btilde) ^ (1 / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hrho_ub (by positivity)
      _ = Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) *
            (σ.real Btilde) ^ (1 / (d : ℝ)) := by
          have hsqrt_pi : Real.sqrt (2 * (d : ℝ) / Real.pi) * Real.pi =
              Real.sqrt (2 * Real.pi * d) := by
            calc Real.sqrt (2 * (d : ℝ) / Real.pi) * Real.pi
                = Real.sqrt (2 * (d : ℝ) / Real.pi) * Real.sqrt (Real.pi ^ 2) := by
                    rw [Real.sqrt_sq Real.pi_pos.le]
              _ = Real.sqrt (2 * (d : ℝ) / Real.pi * Real.pi ^ 2) :=
                    (Real.sqrt_mul (by positivity) _).symm
              _ = Real.sqrt (2 * Real.pi * d) := by
                    congr 1; field_simp [Real.pi_pos.ne']
          calc Real.sqrt (2 * (d : ℝ) / Real.pi) *
                  (Real.pi * (d : ℝ) ^ (1 / (d : ℝ)) * (σ.real Btilde) ^ (1 / (d : ℝ)))
              = (Real.sqrt (2 * (d : ℝ) / Real.pi) * Real.pi) *
                  (d : ℝ) ^ (1 / (d : ℝ)) * (σ.real Btilde) ^ (1 / (d : ℝ)) := by ring
            _ = Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) *
                  (σ.real Btilde) ^ (1 / (d : ℝ)) := by rw [hsqrt_pi]

/-- Explicit constant `C_ball(K, d) = max (d + 2) (max (2 K) (√(2πd) d^(1/d) K^(1/d)))` in the
`K`-ply ball-system separator theorem (`Theorem 3.2.2` / `thm:bs_nn_ball_separator`). -/
@[expose] noncomputable def ballSeparatorConst (K d : ℕ) : ℝ :=
  max ((d : ℝ) + 2)
    (max (2 * (K : ℝ))
      (Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) * (K : ℝ) ^ (1 / (d : ℝ))))

/-- Definitional unfolding of `PaperLib.SimpleGraph.ballSeparatorConst`. -/
lemma ballSeparatorConst_def (K d : ℕ) :
    ballSeparatorConst K d =
      max ((d : ℝ) + 2)
        (max (2 * (K : ℝ))
          (Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) * (K : ℝ) ^ (1 / (d : ℝ)))) :=
  rfl

/-- Strict positivity of `PaperLib.SimpleGraph.ballSeparatorConst K d`. -/
theorem ballSeparatorConst_pos (K d : ℕ) : 0 < ballSeparatorConst K d :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma exists_two_antipodal_equator_of_dim_one {d : ℕ} (hd1 : d = 1)
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∀ z ∈ TauCeti.sphereEquator (w : EuclideanSpace ℝ (Fin (d + 1))), z = v ∨ z = -v := by
  subst hd1
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(w : EuclideanSpace ℝ (Fin 2)) 1,
    (w : EuclideanSpace ℝ (Fin 2)) 0]
  have hw_sq : ((w : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      ((w : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
    have hnorm := mem_sphere_zero_iff_norm.mp w.2
    have h := norm_sq_euclideanSpace (w : EuclideanSpace ℝ (Fin 2))
    rw [hnorm, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [norm_sq_euclideanSpace, Fin.sum_univ_two]
      simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    nlinarith [norm_nonneg v₀]
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
  refine ⟨v, fun z hz ↦ ?_⟩
  rw [TauCeti.mem_sphereEquator] at hz
  have hz_sq : ((z : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      ((z : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
    have hnorm := mem_sphere_zero_iff_norm.mp z.2
    have h := norm_sq_euclideanSpace (z : EuclideanSpace ℝ (Fin 2))
    rw [hnorm, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have hzw : (z : EuclideanSpace ℝ (Fin 2)) 0 * (w : EuclideanSpace ℝ (Fin 2)) 0 +
      (z : EuclideanSpace ℝ (Fin 2)) 1 * (w : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
    simpa [inner_euclideanSpace, Fin.sum_univ_two] using hz
  set c : ℝ := (z : EuclideanSpace ℝ (Fin 2)) 0 * (-(w : EuclideanSpace ℝ (Fin 2)) 1) +
    (z : EuclideanSpace ℝ (Fin 2)) 1 * (w : EuclideanSpace ℝ (Fin 2)) 0
  have hc_sq : c ^ 2 = 1 := by
    have hid : ((z : EuclideanSpace ℝ (Fin 2)) 0 * (w : EuclideanSpace ℝ (Fin 2)) 0 +
        (z : EuclideanSpace ℝ (Fin 2)) 1 * (w : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 + c ^ 2 =
        (((z : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((z : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) *
        (((w : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((w : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) := by
      ring
    rw [hzw, hz_sq, hw_sq] at hid
    linarith
  have hz0 : (z : EuclideanSpace ℝ (Fin 2)) 0 = c * (-(w : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hcalc : (z : EuclideanSpace ℝ (Fin 2)) 0 *
        (((w : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((w : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) -
        c * (-(w : EuclideanSpace ℝ (Fin 2)) 1) =
        (w : EuclideanSpace ℝ (Fin 2)) 0 *
          ((z : EuclideanSpace ℝ (Fin 2)) 0 * (w : EuclideanSpace ℝ (Fin 2)) 0 +
           (z : EuclideanSpace ℝ (Fin 2)) 1 * (w : EuclideanSpace ℝ (Fin 2)) 1) := by ring
    rw [hw_sq, hzw, mul_one, mul_zero] at hcalc
    linarith
  have hz1 : (z : EuclideanSpace ℝ (Fin 2)) 1 = c * (w : EuclideanSpace ℝ (Fin 2)) 0 := by
    have hcalc : (z : EuclideanSpace ℝ (Fin 2)) 1 *
        (((w : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((w : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) -
        c * (w : EuclideanSpace ℝ (Fin 2)) 0 =
        (w : EuclideanSpace ℝ (Fin 2)) 1 *
          ((z : EuclideanSpace ℝ (Fin 2)) 0 * (w : EuclideanSpace ℝ (Fin 2)) 0 +
           (z : EuclideanSpace ℝ (Fin 2)) 1 * (w : EuclideanSpace ℝ (Fin 2)) 1) := by ring
    rw [hw_sq, hzw, mul_one, mul_zero] at hcalc
    linarith
  rcases sq_eq_one_iff.mp hc_sq with hc | hc
  · left
    ext i
    fin_cases i
    · simpa [v, v₀, hc] using hz0
    · simpa [v, v₀, hc] using hz1
  · right
    ext i
    fin_cases i
    · simpa [v, v₀, hc] using hz0
    · simpa [v, v₀, hc] using hz1

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_cons_self _ _)
    have hs_int : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    obtain ⟨hsum_int, hsum_eq⟩ := ih hs_int
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_cons]
      exact ha_int.add hsum_int
    · simp_rw [Finset.sum_cons]
      rw [MeasureTheory.integral_add ha_int hsum_int, hsum_eq]

/-- **K-Ply Ball-System Geometric Separator Theorem**
(`Theorem 3.2.2` / `thm:bs_nn_ball_separator`):
for `d ≥ 1`, `K ≥ 1`, a finite nonempty index type `I`, an injective map `f : I → ℝ^d`, and
nonnegative radii `r : I → ℝ` whose open balls `{B(f i, r i)}_{i ∈ I}` have ply at most `K`,
there exists a partition `I = I⁺ ⊔ I⁻ ⊔ S` such that:
1. `|I⁺| ≤ ((d + 1) / (d + 2)) * |I|` and `|I⁻| ≤ ((d + 1) / (d + 2)) * |I|`;
2. `|S| ≤ ballSeparatorConst K d * |I| ^ (1 - 1 / d)`; and
3. `max (r i) (r j) < ‖f i - f j‖` for all `i ∈ I⁺` and `j ∈ I⁻`. -/
theorem exists_ball_separator_of_hasBallPly {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    {I : Type*} [Fintype I] [Nonempty I] {f : I → EuclideanSpace ℝ (Fin d)}
    (hf : Function.Injective f) {r : I → ℝ} (_hr : ∀ i, 0 ≤ r i)
    (hply : HasBallPly f r K) :
    ∃ I_pos I_neg S : Finset I,
      Disjoint I_pos I_neg ∧ Disjoint I_pos S ∧ Disjoint I_neg S ∧
      (∀ i : I, i ∈ I_pos ∨ i ∈ I_neg ∨ i ∈ S) ∧
      (I_pos.card : ℝ) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) * (Fintype.card I : ℝ) ∧
      (I_neg.card : ℝ) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) * (Fintype.card I : ℝ) ∧
      (S.card : ℝ) ≤ ballSeparatorConst K d * (Fintype.card I : ℝ) ^ (1 - 1 / (d : ℝ)) ∧
      ∀ i ∈ I_pos, ∀ j ∈ I_neg, max (r i) (r j) < ‖f i - f j‖ := by
  classical
  let n : ℕ := Fintype.card I
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hd_pos : (0 : ℝ) < d := by positivity
  have hexp_nonneg : 0 ≤ 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hd_pos.le
    linarith
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) :=
    Real.one_le_rpow hn_ge1 hexp_nonneg
  by_cases hsmall : n ≤ d + 2
  · refine ⟨∅, ∅, Finset.univ, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, ?_, ?_, ?_, ?_, fun _ h _ _ ↦ (Finset.notMem_empty _ h).elim⟩
    · intro i; exact Or.inr (Or.inr (Finset.mem_univ i))
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · simp only [Finset.card_univ]
      calc (n : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hsmall
        _ ≤ ballSeparatorConst K d := le_max_left _ _
        _ = ballSeparatorConst K d * 1 := (mul_one _).symm
        _ ≤ ballSeparatorConst K d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_ge1 (ballSeparatorConst_pos K d).le
  · have hcard : d + 2 < n := lt_of_not_ge hsmall
    obtain ⟨Q, lam, hlam_pos, hT_cont, hT_inj, hT_sph, _, hT_pos, hT_neg⟩ :=
      exists_conformal_centerpoint_map hd hcard hf
    let E := EuclideanSpace ℝ (Fin (d + 1))
    let T : EuclideanSpace ℝ (Fin d) → E :=
      fun x ↦ mobiusDilation lam (Q (invStereographic x))
    let Btilde : I → Set (Metric.sphere (0 : E) 1) :=
      fun i ↦ Subtype.val ⁻¹' (T '' Metric.ball (f i) (r i))
    have hB_cap : ∀ i : I, 0 < r i →
        ∃ (u : Metric.sphere (0 : E) 1) (t : ℝ), t ∈ Set.Ioo (-1 : ℝ) 1 ∧
          Btilde i = Metric.openSphericalCap (u : E) t := by
      intro i hri
      obtain ⟨hball_eq, hball_pos⟩ := invStereographic_image_ball (f i) hri
      set a₀ : E := euclideanSnoc ((2 : ℝ) • f i) (‖f i‖ ^ 2 - r i ^ 2 - 1)
      set b₀ : ℝ := ‖f i‖ ^ 2 - r i ^ 2 + 1
      have hQ_im : Q '' {y ∈ Metric.sphere (0 : E) 1 | b₀ < ⟪a₀, y⟫_ℝ} =
          {y ∈ Metric.sphere (0 : E) 1 | b₀ < ⟪Q a₀, y⟫_ℝ} := by
        ext y
        constructor
        · rintro ⟨x, ⟨hx_sph, hx_lt⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [mem_sphere_zero_iff_norm, Q.norm_map]
            exact mem_sphere_zero_iff_norm.mp hx_sph
          · rwa [Q.inner_map_map]
        · rintro ⟨hy_sph, hy_lt⟩
          refine ⟨Q.symm y, ⟨?_, ?_⟩, Q.apply_symm_apply y⟩
          · rw [mem_sphere_zero_iff_norm, Q.symm.norm_map]
            exact mem_sphere_zero_iff_norm.mp hy_sph
          · rw [← Q.inner_map_map, Q.apply_symm_apply]
            exact hy_lt
      have hQa_norm : ‖Q a₀‖ ^ 2 - b₀ ^ 2 = 4 * r i ^ 2 := by
        rw [Q.norm_map]; exact hball_pos
      obtain ⟨hmob_eq, hmob_pos⟩ := mobiusDilation_image_open_cap hlam_pos (Q a₀) b₀
      set atilde : E := euclideanSnoc ((2 * lam⁻¹) • euclideanInit (Q a₀))
        ((lam⁻¹ ^ 2 + 1) * (Q a₀) (Fin.last d) - (lam⁻¹ ^ 2 - 1) * b₀)
      set btilde : ℝ := (lam⁻¹ ^ 2 + 1) * b₀ - (lam⁻¹ ^ 2 - 1) * (Q a₀) (Fin.last d)
      have hab_lt : btilde ^ 2 < ‖atilde‖ ^ 2 := by
        have hpos : 0 < ‖atilde‖ ^ 2 - btilde ^ 2 := by
          rw [hmob_pos, hQa_norm]
          positivity
        linarith
      obtain ⟨hu_sph, ht_mem, hcap_eq⟩ := open_cap_eq_openSphericalCap hab_lt
      refine ⟨⟨‖atilde‖⁻¹ • atilde, hu_sph⟩, btilde / ‖atilde‖, ht_mem, ?_⟩
      rw [← hcap_eq]
      dsimp only [Btilde, T]
      congr 1
      rw [← Set.image_image (fun y ↦ mobiusDilation lam (Q y)) invStereographic _,
        ← Set.image_image (mobiusDilation lam) Q _,
        hball_eq, hQ_im, hmob_eq]
    have hB_meas : ∀ i : I, MeasurableSet (Btilde i) := by
      intro i
      by_cases hri : 0 < r i
      · obtain ⟨u, t, _, hcap⟩ := hB_cap i hri
        rw [hcap]
        exact (Metric.isOpen_openSphericalCap (u : E) t).measurableSet
      · have hle : r i ≤ 0 := not_lt.mp hri
        have hemp : Btilde i = ∅ := by
          simp only [Btilde, Metric.ball_eq_empty.mpr hle, Set.image_empty, Set.preimage_empty]
        rw [hemp]
        exact MeasurableSet.empty
    have hB_ply : ∀ z : Metric.sphere (0 : E) 1,
        #{i : I | z ∈ Btilde i} ≤ K := by
      intro z
      by_cases hne : ∃ i₀ : I, z ∈ Btilde i₀
      · obtain ⟨i₀, hi₀⟩ := hne
        obtain ⟨x₀, _, hx₀⟩ := hi₀
        have hsub : Finset.univ.filter (fun i : I ↦ z ∈ Btilde i) ⊆
            Finset.univ.filter (fun i : I ↦ x₀ ∈ Metric.ball (f i) (r i)) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨x, _, hx_eq⟩ := hi.2
          have hx_eq₀ : x = x₀ := hT_inj (hx_eq.trans hx₀.symm)
          rwa [← hx_eq₀]
        calc #{i : I | z ∈ Btilde i}
            ≤ #{i : I | x₀ ∈ Metric.ball (f i) (r i)} := Finset.card_le_card hsub
          _ ≤ K := (hasBallPly_iff_card_filter.mp hply) x₀
      · push Not at hne
        have hemp : Finset.univ.filter (fun i : I ↦ z ∈ Btilde i) = ∅ := by
          ext i; simp [hne i]
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le K
    let Sw : Metric.sphere (0 : E) 1 → Finset I := fun w ↦
      Finset.univ.filter (fun i : I ↦
        ⟪(w : E), T (f i)⟫_ℝ = 0 ∨ (TauCeti.sphereEquator (w : E) ∩ Btilde i).Nonempty)
    let Iw_pos : Metric.sphere (0 : E) 1 → Finset I := fun w ↦
      Finset.univ.filter (fun i : I ↦ i ∉ Sw w ∧ 0 < ⟪(w : E), T (f i)⟫_ℝ)
    let Iw_neg : Metric.sphere (0 : E) 1 → Finset I := fun w ↦
      Finset.univ.filter (fun i : I ↦ i ∉ Sw w ∧ ⟪(w : E), T (f i)⟫_ℝ < 0)
    have hpart_disj : ∀ w,
        Disjoint (Iw_pos w) (Iw_neg w) ∧ Disjoint (Iw_pos w) (Sw w) ∧
          Disjoint (Iw_neg w) (Sw w) ∧ ∀ i : I, i ∈ Iw_pos w ∨ i ∈ Iw_neg w ∨ i ∈ Sw w := by
      intro w
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_filter] at hi1 hi2
        linarith
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_filter] at hi1
        exact hi1.2.1 hi2
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_filter] at hi1
        exact hi1.2.1 hi2
      · intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Iw_pos, Iw_neg, Sw]
        by_cases hmem : ⟪(w : E), T (f i)⟫_ℝ = 0 ∨
            (TauCeti.sphereEquator (w : E) ∩ Btilde i).Nonempty
        · exact Or.inr (Or.inr hmem)
        · rcases lt_trichotomy ⟪(w : E), T (f i)⟫_ℝ 0 with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨hmem, hlt⟩)
          · exact (hmem (Or.inl heq)).elim
          · exact Or.inl ⟨hmem, hgt⟩
    have hcard_pos : ∀ w : Metric.sphere (0 : E) 1,
        ((Iw_pos w).card : ℝ) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) * (n : ℝ) := by
      intro w
      have hsub : Iw_pos w ⊆ Finset.univ.filter (fun i : I ↦ 0 < ⟪(w : E), T (f i)⟫_ℝ) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2.2⟩
      have hle : ((Iw_pos w).card : ℝ) ≤ (#{i : I | 0 < ⟪(w : E), T (f i)⟫_ℝ} : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (hT_pos (w : E) w.2)
    have hcard_neg : ∀ w : Metric.sphere (0 : E) 1,
        ((Iw_neg w).card : ℝ) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) * (n : ℝ) := by
      intro w
      have hsub : Iw_neg w ⊆ Finset.univ.filter (fun i : I ↦ ⟪(w : E), T (f i)⟫_ℝ < 0) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2.2⟩
      have hle : ((Iw_neg w).card : ℝ) ≤ (#{i : I | ⟪(w : E), T (f i)⟫_ℝ < 0} : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (hT_neg (w : E) w.2)
    have hsep : ∀ (w : Metric.sphere (0 : E) 1) (i : I), i ∈ Iw_pos w →
        ∀ (j : I), j ∈ Iw_neg w → max (r i) (r j) < ‖f i - f j‖ := by
      intro w i hi j hj
      rw [Finset.mem_filter] at hi hj
      have hij : i ≠ j := by
        rintro rfl
        linarith [hi.2.2, hj.2.2]
      have hnorm_pos : 0 < ‖f i - f j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne hij))
      have hlt_side : ∀ (a b : I), a ∉ Sw w →
          0 < ⟪(w : E), T (f a)⟫_ℝ → ⟪(w : E), T (f b)⟫_ℝ < 0 → r a < ‖f a - f b‖ := by
        intro a b ha_not ha_pos hb_neg
        by_contra hle
        have hle' : ‖f a - f b‖ ≤ r a := not_lt.mp hle
        have hab_pos : 0 < ‖f b - f a‖ := by
          rw [norm_sub_rev]
          by_contra h0
          have h0' : ‖f a - f b‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
          rw [norm_eq_zero, sub_eq_zero] at h0'
          have hfab : f a = f b := h0'
          rw [hfab] at ha_pos
          linarith
        let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • f a + t • f b
        let g : ℝ → ℝ := fun t ↦ ⟪(w : E), T (γ t)⟫_ℝ
        have hγ_cont : Continuous γ :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hg_cont : Continuous g := continuous_const.inner (hT_cont.comp hγ_cont)
        have hg0 : 0 < g 0 := by simpa [g, γ] using ha_pos
        have hg1 : g 1 < 0 := by simpa [g, γ] using hb_neg
        have hmem_Icc : (0 : ℝ) ∈ g '' Set.Icc 0 1 :=
          intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨hg1.le, hg0.le⟩
        obtain ⟨tstar, htstar_Icc, htstar_eq⟩ := hmem_Icc
        have htstar_ne1 : tstar ≠ 1 := by rintro rfl; linarith
        have htstar_lt1 : tstar < 1 := lt_of_le_of_ne htstar_Icc.2 htstar_ne1
        let xstar : EuclideanSpace ℝ (Fin d) := γ tstar
        have hxstar_diff : xstar - f a = tstar • (f b - f a) := by
          simp only [xstar, γ]; module
        have hxstar_ball : xstar ∈ Metric.ball (f a) (r a) := by
          rw [Metric.mem_ball, dist_eq_norm, hxstar_diff, norm_smul,
            Real.norm_of_nonneg htstar_Icc.1]
          calc tstar * ‖f b - f a‖ < 1 * ‖f b - f a‖ :=
                mul_lt_mul_of_pos_right htstar_lt1 hab_pos
            _ = ‖f a - f b‖ := by rw [one_mul, norm_sub_rev]
            _ ≤ r a := hle'
        have hT_mem : (⟨T xstar, hT_sph xstar⟩ : Metric.sphere (0 : E) 1) ∈
            TauCeti.sphereEquator (w : E) ∩ Btilde a := by
          refine ⟨?_, ⟨xstar, hxstar_ball, rfl⟩⟩
          rw [TauCeti.mem_sphereEquator, real_inner_comm]
          exact htstar_eq
        apply ha_not
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr ⟨⟨T xstar, hT_sph xstar⟩, hT_mem⟩⟩
      have hri_lt : r i < ‖f i - f j‖ := hlt_side i j hi.2.1 hi.2.2 hj.2.2
      have hrj_lt : r j < ‖f i - f j‖ := by
        by_contra hle
        have hle' : ‖f j - f i‖ ≤ r j := by rw [norm_sub_rev]; exact not_lt.mp hle
        let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • f j + t • f i
        let g : ℝ → ℝ := fun t ↦ ⟪(w : E), T (γ t)⟫_ℝ
        have hγ_cont : Continuous γ :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hg_cont : Continuous g := continuous_const.inner (hT_cont.comp hγ_cont)
        have hg0 : g 0 < 0 := by simpa [g, γ] using hj.2.2
        have hg1 : 0 < g 1 := by simpa [g, γ] using hi.2.2
        have hmem_Icc : (0 : ℝ) ∈ g '' Set.Icc 0 1 :=
          intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0.le, hg1.le⟩
        obtain ⟨tstar, htstar_Icc, htstar_eq⟩ := hmem_Icc
        have htstar_ne1 : tstar ≠ 1 := by rintro rfl; linarith
        have htstar_lt1 : tstar < 1 := lt_of_le_of_ne htstar_Icc.2 htstar_ne1
        let xstar : EuclideanSpace ℝ (Fin d) := γ tstar
        have hxstar_diff : xstar - f j = tstar • (f i - f j) := by
          simp only [xstar, γ]; module
        have hxstar_ball : xstar ∈ Metric.ball (f j) (r j) := by
          rw [Metric.mem_ball, dist_eq_norm, hxstar_diff, norm_smul,
            Real.norm_of_nonneg htstar_Icc.1]
          calc tstar * ‖f i - f j‖ < 1 * ‖f i - f j‖ :=
                mul_lt_mul_of_pos_right htstar_lt1 hnorm_pos
            _ = ‖f j - f i‖ := by rw [one_mul, norm_sub_rev]
            _ ≤ r j := hle'
        have hT_mem : (⟨T xstar, hT_sph xstar⟩ : Metric.sphere (0 : E) 1) ∈
            TauCeti.sphereEquator (w : E) ∩ Btilde j := by
          refine ⟨?_, ⟨xstar, hxstar_ball, rfl⟩⟩
          rw [TauCeti.mem_sphereEquator, real_inner_comm]
          exact htstar_eq
        exact hj.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨_, hT_mem⟩⟩)
      exact max_lt hri_lt hrj_lt
    let σ := TauCeti.Probability.uniformSphereMeasure E
    have hfin : Module.finrank ℝ E = d + 1 := finrank_euclideanSpace_fin
    have hfin2 : 2 ≤ Module.finrank ℝ E := by omega
    let E₀ : Set (Metric.sphere (0 : E) 1) :=
      ⋃ i : I, {w | ⟪(w : E), T (f i)⟫_ℝ = 0}
    have hE₀_zero : σ E₀ = 0 := by
      rw [MeasureTheory.measure_iUnion_null_iff]
      intro i
      have hTi_ne : T (f i) ≠ 0 := by
        intro h0
        have hn1 : ‖T (f i)‖ = 1 := mem_sphere_zero_iff_norm.mp (hT_sph (f i))
        rw [h0, norm_zero] at hn1
        exact zero_ne_one hn1
      have h_eq := TauCeti.Probability.uniformSphereMeasure_inner_eq_zero hfin2 hTi_ne
      simpa [σ, real_inner_comm] using h_eq
    have hE₀_compl_pos : 0 < σ E₀ᶜ := by
      have hcompl : σ E₀ᶜ = 1 := by
        rw [MeasureTheory.measure_compl, hE₀_zero, MeasureTheory.measure_univ, tsub_zero]
        · exact MeasurableSet.iUnion fun i ↦
            (isClosed_eq (continuous_subtype_val.inner continuous_const)
              continuous_const).measurableSet
        · exact MeasureTheory.measure_ne_top _ _
      rw [hcompl]
      exact one_pos
    have hex_w_of_bound : ∃ w : Metric.sphere (0 : E) 1,
        ((Sw w).card : ℝ) ≤ ballSeparatorConst K d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      by_cases hd1 : d = 1
      · have hne : E₀ᶜ.Nonempty := MeasureTheory.nonempty_of_measure_ne_zero hE₀_compl_pos.ne'
        obtain ⟨w, hw⟩ := hne
        refine ⟨w, ?_⟩
        obtain ⟨v, hv⟩ := exists_two_antipodal_equator_of_dim_one hd1 w
        have hnot_eq0 : ∀ i : I, ⟪(w : E), T (f i)⟫_ℝ ≠ 0 := by
          intro i heq
          apply hw
          exact Set.mem_iUnion.mpr ⟨i, heq⟩
        have hsub : Sw w ⊆
            Finset.univ.filter (fun i : I ↦ v ∈ Btilde i) ∪
              Finset.univ.filter (fun i : I ↦ -v ∈ Btilde i) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rcases hi.2 with heq0 | ⟨z, hz_eq, hz_cap⟩
          · exact (hnot_eq0 i heq0).elim
          · rcases hv z hz_eq with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_cap⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_cap⟩)
        have hSw_card : (Sw w).card ≤ 2 * K := by
          calc (Sw w).card
              ≤ (Finset.univ.filter (fun i : I ↦ v ∈ Btilde i) ∪
                  Finset.univ.filter (fun i : I ↦ -v ∈ Btilde i)).card := Finset.card_le_card hsub
            _ ≤ #{i : I | v ∈ Btilde i} + #{i : I | -v ∈ Btilde i} := Finset.card_union_le _ _
            _ ≤ K + K := add_le_add (hB_ply v) (hB_ply (-v))
            _ = 2 * K := by ring
        have hSw_real : ((Sw w).card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hSw_card
        have hrpow1 : (n : ℝ) ^ (1 - 1 / ((1 : ℕ) : ℝ)) = 1 := by norm_num
        rw [hd1]
        calc ((Sw w).card : ℝ) ≤ 2 * (K : ℝ) := hSw_real
          _ ≤ ballSeparatorConst K 1 := le_trans (le_max_left _ _) (le_max_right _ _)
          _ = ballSeparatorConst K 1 * (n : ℝ) ^ (1 - 1 / ((1 : ℕ) : ℝ)) := by
              rw [hrpow1, mul_one]
      · have hd2 : 2 ≤ d := by omega
        let A : I → Set (Metric.sphere (0 : E) 1) :=
          fun i ↦ {w | (TauCeti.sphereEquator (w : E) ∩ Btilde i).Nonempty}
        have hA_bound : ∀ i : I, MeasurableSet (A i) ∧
            σ.real (A i) ≤ Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) *
              (σ.real (Btilde i)) ^ (1 / (d : ℝ)) := by
          intro i
          by_cases hri : 0 < r i
          · obtain ⟨u, t, ht_mem, hcap⟩ := hB_cap i hri
            have hlem := greatSphere_inter_openSphericalCap_measure_le hd2 u ht_mem
            simpa only [A, hcap] using hlem
          · have hle : r i ≤ 0 := not_lt.mp hri
            have hBemp : Btilde i = ∅ := by
              simp only [Btilde, Metric.ball_eq_empty.mpr hle, Set.image_empty, Set.preimage_empty]
            have hAemp : A i = ∅ := by
              ext w; simp [A, hBemp]
            rw [hAemp, hBemp]
            refine ⟨MeasurableSet.empty, ?_⟩
            simp only [MeasureTheory.measureReal_empty,
              Real.zero_rpow (by positivity : 1 / (d : ℝ) ≠ 0), mul_zero, le_refl]
        have hsum_B : ∑ i : I, σ.real (Btilde i) ≤ (K : ℝ) := by
          have hint_ind : ∀ i : I, MeasureTheory.Integrable
              (Set.indicator (Btilde i) (fun _ ↦ (1 : ℝ))) σ :=
            fun i ↦ (MeasureTheory.integrable_const (1 : ℝ)).indicator (hB_meas i)
          obtain ⟨hsumB_int, hsumB_eq⟩ := integral_finset_sum_fun σ Finset.univ
            (fun i z ↦ Set.indicator (Btilde i) (fun _ ↦ (1 : ℝ)) z) (fun i _ ↦ hint_ind i)
          have h_eq_sum : ∑ i : I, σ.real (Btilde i) =
              ∫ z, ∑ i : I, Set.indicator (Btilde i) (fun _ ↦ (1 : ℝ)) z ∂σ := by
            rw [hsumB_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (MeasureTheory.integral_indicator_one (hB_meas i)).symm
          rw [h_eq_sum]
          have hpt : ∀ z : Metric.sphere (0 : E) 1,
              (∑ i : I, Set.indicator (Btilde i) (fun _ ↦ (1 : ℝ)) z) ≤ (K : ℝ) := by
            intro z
            have hsum_card : (∑ i : I, Set.indicator (Btilde i) (fun _ ↦ (1 : ℝ)) z) =
                (#{i : I | z ∈ Btilde i} : ℝ) := by
              simp only [Set.indicator_apply, Finset.sum_boole]
            rw [hsum_card]
            exact_mod_cast hB_ply z
          calc ∫ z, (∑ i : I, Set.indicator (Btilde i) (fun _ ↦ (1 : ℝ)) z) ∂σ
              ≤ ∫ _ : Metric.sphere (0 : E) 1, (K : ℝ) ∂σ :=
                MeasureTheory.integral_mono hsumB_int (MeasureTheory.integrable_const _) hpt
            _ = (K : ℝ) := by simp [MeasureTheory.integral_const]
        have hsum_rpow : ∑ i : I, (σ.real (Btilde i)) ^ (1 / (d : ℝ)) ≤
            (K : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          let abar : ℝ := (K : ℝ) / (n : ℝ)
          have habar_pos : 0 < abar := by
            have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
            exact div_pos hK_pos (by positivity)
          have hw1 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
          have hw2 : (0 : ℝ) ≤ 1 - 1 / (d : ℝ) := hexp_nonneg
          have hw12 : 1 / (d : ℝ) + (1 - 1 / (d : ℝ)) = 1 := by ring
          have hterm : ∀ i : I,
              (σ.real (Btilde i)) ^ (1 / (d : ℝ)) * abar ^ (1 - 1 / (d : ℝ)) ≤
                (1 / (d : ℝ)) * σ.real (Btilde i) + (1 - 1 / (d : ℝ)) * abar := by
            intro i
            exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2
              MeasureTheory.measureReal_nonneg habar_pos.le hw12
          have hsum_w : (∑ i : I, (σ.real (Btilde i)) ^ (1 / (d : ℝ))) *
              abar ^ (1 - 1 / (d : ℝ)) ≤ (K : ℝ) := by
            rw [Finset.sum_mul]
            calc ∑ i : I, (σ.real (Btilde i)) ^ (1 / (d : ℝ)) * abar ^ (1 - 1 / (d : ℝ))
                ≤ ∑ i : I, ((1 / (d : ℝ)) * σ.real (Btilde i) + (1 - 1 / (d : ℝ)) * abar) :=
                  Finset.sum_le_sum fun i _ ↦ hterm i
              _ = (1 / (d : ℝ)) * (∑ i : I, σ.real (Btilde i)) +
                    (1 - 1 / (d : ℝ)) * ((n : ℝ) * abar) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                    Finset.card_univ, nsmul_eq_mul]
                  ring
              _ ≤ (1 / (d : ℝ)) * (K : ℝ) + (1 - 1 / (d : ℝ)) * (K : ℝ) := by
                  have hn_ne : (n : ℝ) ≠ 0 := by positivity
                  have hnabar : (n : ℝ) * abar = (K : ℝ) := by
                    simp only [abar]; field_simp [hn_ne]
                  rw [hnabar]
                  gcongr
              _ = (K : ℝ) := by ring
          have habar_rpow_pos : 0 < abar ^ (1 - 1 / (d : ℝ)) := Real.rpow_pos_of_pos habar_pos _
          have hdiv := (le_div_iff₀ habar_rpow_pos).mpr hsum_w
          have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
          have hK_eq : (K : ℝ) / abar ^ (1 - 1 / (d : ℝ)) =
              (K : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
            rw [show abar = (K : ℝ) / (n : ℝ) from rfl,
              Real.div_rpow hK_pos.le (by positivity), div_div_eq_mul_div,
              div_eq_iff (Real.rpow_pos_of_pos hK_pos _).ne']
            rw [mul_right_comm ((K : ℝ) ^ (1 / (d : ℝ))) ((n : ℝ) ^ (1 - 1 / (d : ℝ))),
              ← Real.rpow_add hK_pos, show (1 / (d : ℝ)) + (1 - 1 / (d : ℝ)) = 1 by ring,
              Real.rpow_one]
          exact hdiv.trans_eq hK_eq
        have hint_A : ∀ i : I, MeasureTheory.Integrable
            (Set.indicator (A i) (fun _ ↦ (1 : ℝ))) σ :=
          fun i ↦ (MeasureTheory.integrable_const (1 : ℝ)).indicator (hA_bound i).1
        obtain ⟨hsumA_int, hsumA_eq⟩ := integral_finset_sum_fun σ Finset.univ
          (fun i w ↦ Set.indicator (A i) (fun _ ↦ (1 : ℝ)) w) (fun i _ ↦ hint_A i)
        have h_int_A : ∫ w, ∑ i : I, Set.indicator (A i) (fun _ ↦ (1 : ℝ)) w ∂σ ≤
            ballSeparatorConst K d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          rw [hsumA_eq]
          have h_eq : ∑ i : I, ∫ w, Set.indicator (A i) (fun _ ↦ (1 : ℝ)) w ∂σ =
              ∑ i : I, σ.real (A i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact MeasureTheory.integral_indicator_one (hA_bound i).1
          rw [h_eq]
          calc ∑ i : I, σ.real (A i)
              ≤ ∑ i : I, Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) *
                  (σ.real (Btilde i)) ^ (1 / (d : ℝ)) :=
                Finset.sum_le_sum fun i _ ↦ (hA_bound i).2
            _ = Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) *
                  ∑ i : I, (σ.real (Btilde i)) ^ (1 / (d : ℝ)) := by
                rw [← Finset.mul_sum]
            _ ≤ Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) *
                  ((K : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) :=
                mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
            _ = (Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ (1 / (d : ℝ)) * (K : ℝ) ^ (1 / (d : ℝ))) *
                  (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by ring
            _ ≤ ballSeparatorConst K d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
                gcongr
                exact le_trans (le_max_right _ _) (le_max_right _ _)
        by_contra h_none
        push Not at h_none
        let M : ℝ := ballSeparatorConst K d * (n : ℝ) ^ (1 - 1 / (d : ℝ))
        have hM_nonneg : 0 ≤ M := mul_nonneg (ballSeparatorConst_pos K d).le (by positivity)
        let k_int : ℕ := Nat.floor M + 1
        have hM_lt_k : M < (k_int : ℝ) := by
          simpa [k_int, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one M
        have hae_ge : ∀ᵐ w ∂σ, (k_int : ℝ) ≤ ∑ i : I, Set.indicator (A i) (fun _ ↦ (1 : ℝ)) w := by
          have hcompl_ae : ∀ᵐ w ∂σ, w ∈ E₀ᶜ := by
            rw [MeasureTheory.ae_iff]
            simpa [compl_compl] using hE₀_zero
          filter_upwards [hcompl_ae] with w hw
          have hnot0 : ∀ i : I, ⟪(w : E), T (f i)⟫_ℝ ≠ 0 :=
            fun i heq ↦ hw (Set.mem_iUnion.mpr ⟨i, heq⟩)
          have hSw_eq : ((Sw w).card : ℝ) =
              ∑ i : I, Set.indicator (A i) (fun _ ↦ (1 : ℝ)) w := by
            have hfilt : Sw w = Finset.univ.filter (fun i : I ↦ w ∈ A i) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Sw, Set.mem_ofPred_eq]
              exact ⟨fun h ↦ h.elim (fun h0 ↦ (hnot0 i h0).elim) id, fun h ↦ Or.inr h⟩
            rw [hfilt]
            simp only [Set.indicator_apply, Finset.sum_boole]
          rw [← hSw_eq]
          have hfloor_lt : Nat.floor M < (Sw w).card := (Nat.floor_lt hM_nonneg).mpr (h_none w)
          have hk_le : k_int ≤ (Sw w).card := hfloor_lt
          exact_mod_cast hk_le
        have hint_le : ∫ _ : Metric.sphere (0 : E) 1, (k_int : ℝ) ∂σ ≤
            ∫ w, ∑ i : I, Set.indicator (A i) (fun _ ↦ (1 : ℝ)) w ∂σ :=
          MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const (k_int : ℝ))
            hsumA_int hae_ge
        simp only [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
          MeasureTheory.measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint_le
        linarith
    obtain ⟨w, hw_bound⟩ := hex_w_of_bound
    exact ⟨Iw_pos w, Iw_neg w, Sw w, (hpart_disj w).1, (hpart_disj w).2.1,
      (hpart_disj w).2.2.1, (hpart_disj w).2.2.2, hcard_pos w, hcard_neg w, hw_bound, hsep w⟩

end SphericalMeasureAndBallSeparator

end SimpleGraph

end PaperLib
