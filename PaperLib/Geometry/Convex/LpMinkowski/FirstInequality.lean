module

public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea

import PaperLib.Geometry.Convex.DualCurvature.Variational
import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
import Mathlib.Analysis.MeanInequalities

/-!
# Firey–Lutwak–Alexandrov $L_p$ Volume Variation and Lutwak's $L_p$ Minkowski First Inequality

This module establishes the Firey–Lutwak–Alexandrov volume first-variation formula for $0 < p$ and
Lutwak's $L_p$ Minkowski first inequality, positive-dilation rigidity, and $L_p$ surface-area
uniqueness theory for $1 < p$ in finite-dimensional real inner product spaces $E$:

- **Firey–Lutwak–Alexandrov $L_p$ volume first variation ($0 < p$)**:
  `Convex.lpMinkowskiSum_rpow_smul_eq_wulffShape`, `Convex.hasDerivAt_volumeReal_wulffShape_lpComb`,
  and `Convex.hasDerivWithinAt_volumeReal_lpMinkowskiSum`.
- **Classical Minkowski first inequality on general $E$ ($p = 1$)**:
  `Convex.classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one` and its positive-homothety
  rigidity `Convex.classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one_eq_iff`.
- **Lutwak's $L_p$ Minkowski first inequality and dilation rigidity ($1 < p$)**:
  `Convex.lpMinkowski_first_inequality_rpow`, `Convex.lpMinkowski_first_inequality`,
  `Convex.lpMinkowski_first_inequality_rpow_eq_iff`, and
  `Convex.lpMinkowski_first_inequality_eq_iff`.
- **Uniqueness for $S_p(K, \cdot)$ ($1 < p$) and planar sharpness witnesses**:
  `Convex.eq_of_lpSurfaceAreaMeasure_eq`,
  `Convex.exists_pos_smul_eq_of_lpSurfaceAreaMeasure_finrank_eq`,
  `Convex.lpSurfaceAreaMeasure_finrank_eq_iff`, `Convex.lpSurfaceAreaMeasure_unitBall_finTwo`,
  `Convex.lpSurfaceAreaMeasure_two_smul_closedBall_finTwo`, and
  `Convex.lpMinkowski_first_inequality_strict_vadd_closedBall_finTwo`.

## Main declarations

- `Convex.lpMinkowskiSum_rpow_smul_eq_wulffShape`,
  `Convex.hasDerivAt_volumeReal_wulffShape_lpComb`,
  `Convex.hasDerivWithinAt_volumeReal_lpMinkowskiSum`
- `Convex.classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one`,
  `Convex.classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one_eq_iff`
- `Convex.lpMinkowski_first_inequality_rpow`, `Convex.lpMinkowski_first_inequality`,
  `Convex.lpMinkowski_first_inequality_rpow_eq_iff`, `Convex.lpMinkowski_first_inequality_eq_iff`
- `Convex.eq_of_lpSurfaceAreaMeasure_eq`,
  `Convex.exists_pos_smul_eq_of_lpSurfaceAreaMeasure_finrank_eq`,
  `Convex.lpSurfaceAreaMeasure_finrank_eq_iff`
- `Convex.lpSurfaceAreaMeasure_unitBall_finTwo`,
  `Convex.lpSurfaceAreaMeasure_two_smul_closedBall_finTwo`,
  `Convex.lpMinkowski_first_inequality_strict_vadd_closedBall_finTwo`
-/

@[expose] public section
noncomputable section

open Bornology Filter MeasureTheory Metric Module Real Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### Private analytic and geometric helpers -/

private lemma ne_zero_of_sphere_unit {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere u

private lemma innerSupportFun_map_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (K : ConvexBody E) (Φ : E ≃ₗᵢ[ℝ] F) (u : E) :
    (K.map Φ.toContinuousLinearMap).innerSupportFun (Φ u) = K.innerSupportFun u := by
  rw [← supportFun_eq_innerSupportFun, ← supportFun_eq_innerSupportFun, ConvexBody.coe_map,
    supportFun_def, supportFun_def]
  change sSup ((fun x ↦ ⟪x, Φ u⟫) '' (Φ '' (K : Set E))) = sSup ((fun x ↦ ⟪x, u⟫) '' (K : Set E))
  congr 1; ext r; simp only [mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by simpa [Φ.inner_map_map] using hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by simpa [Φ.inner_map_map] using hr⟩⟩

private lemma innerSupportFun_pos_of_zero_mem_int {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (u : sphere (0 : E) 1) : 0 < K.innerSupportFun u.1 := by
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hle := K.inner_le_innerSupportFun u.1 (hrK <| by
    rw [mem_closedBall_zero_iff, norm_smul r u.1, Real.norm_of_nonneg hr.le,
      norm_eq_of_mem_sphere u, mul_one])
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
    mul_one] at hle
  exact hr.trans_le hle

private lemma continuous_innerSupportFun_sphere_rpow_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) (a : ℝ) :
    Continuous (fun u : sphere (0 : E) 1 ↦ K.innerSupportFun u.1 ^ a) :=
  (continuous_innerSupportFun_sphere K).rpow_const fun u ↦
    Or.inl (innerSupportFun_pos_of_zero_mem_int K h0 u).ne'

private lemma integrable_of_continuous_sphere {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    {f : sphere (0 : E) 1 → F} (hf : Continuous f) : Integrable f μ := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma volumeReal_smul_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {c : ℝ} (hc : 0 ≤ c) (S : Set E) :
    volume.real (c • S) = c ^ Module.finrank ℝ E * volume.real S := by
  rw [Measure.real, Measure.addHaar_smul_of_nonneg volume hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc _), ← Measure.real]

private lemma volumeReal_pos_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) : 0 < volume.real (K : Set E) :=
  ENNReal.toReal_pos
    (ne_of_gt ((isOpen_interior.measure_pos volume hK).trans_le (measure_mono interior_subset)))
    K.isCompact.measure_lt_top.ne

private lemma rpow_le_max_of_mem_Icc {r R x : ℝ} (hr : 0 < r) (hx : x ∈ Icc r R) (a : ℝ) :
    x ^ a ≤ max (r ^ a) (R ^ a) := by
  rcases le_or_gt 0 a with ha | ha
  · exact (rpow_le_rpow (hr.le.trans hx.1) hx.2 ha).trans (le_max_right _ _)
  · exact (rpow_le_rpow_of_nonpos hr hx.1 ha.le).trans (le_max_left _ _)

private lemma abs_rpow_sub_rpow_le_of_mem_Icc {r R : ℝ} (hr : 0 < r) (q : ℝ)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc r R) (hy₂ : y₂ ∈ Icc r R) :
    |y₁ ^ q - y₂ ^ q| ≤ (|q| * max (r ^ (q - 1)) (R ^ (q - 1))) * |y₁ - y₂| := by
  simpa [Real.norm_eq_abs] using (convex_Icc r R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦
      (hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hr hx.1).ne')).hasDerivWithinAt)
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos (lt_of_lt_of_le hr hx.1) (q - 1))]
      exact mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc hr hx (q - 1)) (abs_nonneg q))
    hy₂ hy₁

local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (p : ℝ) (K : ConvexBody E) : IsFiniteMeasure (lpSurfaceAreaMeasure p K) :=
  isFiniteMeasure_lpSurfaceAreaMeasure p K

/-! ### Section 1: Firey–Lutwak–Alexandrov $L_p$ volume variation ($0 < p$) -/

section LpVolumeVariation

/-- For `0 < p`, `0 ≤ t`, and convex bodies `K, L : ConvexBody E` containing the origin,
`lpMinkowskiSum (ENNReal.ofReal p) K (t ^ (1 / p) • L)` equals
`wulffShape (fun u ↦ (h_K(u)^p + t * h_L(u)^p) ^ (1 / p))`. -/
theorem lpMinkowskiSum_rpow_smul_eq_wulffShape {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ (K : Set E)) (h0L : (0 : E) ∈ (L : Set E)) :
    lpMinkowskiSum (ENNReal.ofReal p) (K : Set E) (t ^ (1 / p) • (L : Set E)) =
      wulffShape (fun u ↦
        (K.innerSupportFun u.1 ^ p + t * L.innerSupportFun u.1 ^ p) ^ (1 / p)) := by
  have hp_ne : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_to : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hLp : ∀ u : E, (supportFun (t ^ (1 / p) • (L : Set E)) u) ^ p =
      t * L.innerSupportFun u ^ p := fun u ↦ by
    rw [supportFun_smul_set_of_nonneg L.nonempty L.isBounded (rpow_nonneg ht _) u,
      supportFun_eq_innerSupportFun]
    have hLu_nn : 0 ≤ L.innerSupportFun u := by simpa using L.inner_le_innerSupportFun u h0L
    rw [mul_rpow (rpow_nonneg ht _) hLu_nn, ← rpow_mul ht, one_div_mul_cancel hp.ne', rpow_one]
  ext x; rw [mem_lpMinkowskiSum_iff, mem_wulffShape_iff]
  refine ⟨fun hx u ↦ ?_, fun hx u ↦ ?_⟩
  · have h := hx u.1
    rwa [lpSupportFun_of_ne_top hp_ne, hp_to, supportFun_eq_innerSupportFun, hLp u.1] at h
  · rcases eq_or_ne u 0 with rfl | hu0
    · rw [inner_zero_right, lpSupportFun_of_ne_top hp_ne, hp_to, supportFun_zero_right K.nonempty,
        supportFun_zero_right (L.nonempty.smul_set), zero_rpow hp.ne', add_zero,
        zero_rpow (one_div_ne_zero hp.ne')]
    · let v : sphere (0 : E) 1 := ⟨‖u‖⁻¹ • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]⟩
      have hu_eq : u = ‖u‖ • v.1 := by
        simp [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      have hKv_nn : 0 ≤ K.innerSupportFun v.1 := by simpa using K.inner_le_innerSupportFun v.1 h0K
      have hLv_nn : 0 ≤ L.innerSupportFun v.1 := by simpa using L.inner_le_innerSupportFun v.1 h0L
      have hK_smul : K.innerSupportFun u = ‖u‖ * K.innerSupportFun v.1 := by
        conv_lhs => rw [← supportFun_eq_innerSupportFun, hu_eq]
        rw [supportFun_smul_of_nonneg K.nonempty K.isBounded v.1 (norm_nonneg u),
          supportFun_eq_innerSupportFun]
      have hL_smul : L.innerSupportFun u = ‖u‖ * L.innerSupportFun v.1 := by
        conv_lhs => rw [← supportFun_eq_innerSupportFun, hu_eq]
        rw [supportFun_smul_of_nonneg L.nonempty L.isBounded v.1 (norm_nonneg u),
          supportFun_eq_innerSupportFun]
      rw [lpSupportFun_of_ne_top hp_ne, hp_to, hLp u, supportFun_eq_innerSupportFun,
        hK_smul, hL_smul, mul_rpow (norm_nonneg u) hKv_nn, mul_rpow (norm_nonneg u) hLv_nn]
      have hfactor : (‖u‖ ^ p * K.innerSupportFun v.1 ^ p +
            t * (‖u‖ ^ p * L.innerSupportFun v.1 ^ p)) ^ (1 / p) =
          ‖u‖ * (K.innerSupportFun v.1 ^ p + t * L.innerSupportFun v.1 ^ p) ^ (1 / p) := by
        rw [show ‖u‖ ^ p * K.innerSupportFun v.1 ^ p + t * (‖u‖ ^ p * L.innerSupportFun v.1 ^ p) =
            ‖u‖ ^ p * (K.innerSupportFun v.1 ^ p + t * L.innerSupportFun v.1 ^ p) by ring,
          mul_rpow (rpow_nonneg (norm_nonneg u) p) (by positivity),
          ← rpow_mul (norm_nonneg u), mul_one_div_cancel hp.ne', rpow_one]
      rw [hfactor]; conv_lhs => rw [hu_eq, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hx v) (norm_nonneg u)

private lemma abs_rpow_linear_approx_le {p r₀ R₀ M x b t : ℝ} (hp : 0 < p) (hr₀ : 0 < r₀)
    (hM : 0 < M) (hx : x ∈ Icc r₀ R₀) (hb : |b| ≤ M) (ht : |t| < r₀ ^ p / (2 * M)) :
    |(x ^ p + t * b) ^ (1 / p) - (x + t * (p⁻¹ * (b * x ^ (1 - p))))| ≤
      (p⁻¹ * (|1 / p - 1| * max ((r₀ ^ p / 2) ^ (1 / p - 1 - 1))
        ((R₀ ^ p + r₀ ^ p / 2) ^ (1 / p - 1 - 1)) * M) * M) * t ^ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le hr₀ hx.1
  set a := x ^ p; set a₁ := r₀ ^ p / 2; set a₂ := R₀ ^ p + r₀ ^ p / 2
  have ha₁_pos : 0 < a₁ := half_pos (rpow_pos_of_pos hr₀ p)
  set L_exp := |1 / p - 1| * max (a₁ ^ (1 / p - 1 - 1)) (a₂ ^ (1 / p - 1 - 1))
  set C₁ := p⁻¹ * (L_exp * M) * M; set g₀ := p⁻¹ * (b * x ^ (1 - p))
  have ha_mem : ∀ τ ∈ Icc (-|t|) |t|, a + τ * b ∈ Icc a₁ a₂ := fun τ hτ ↦ by
    have ha_lo : r₀ ^ p ≤ a := rpow_le_rpow hr₀.le hx.1 hp.le
    have ha_hi : a ≤ R₀ ^ p := rpow_le_rpow hx_pos.le hx.2 hp.le
    have hτb : |τ * b| < r₀ ^ p / 2 := by
      rw [abs_mul]
      calc |τ| * |b| ≤ |t| * M := mul_le_mul (abs_le.mpr hτ) hb (abs_nonneg _) (abs_nonneg t)
        _ < (r₀ ^ p / (2 * M)) * M := mul_lt_mul_of_pos_right ht hM
        _ = r₀ ^ p / 2 := by field_simp
    dsimp [a₁, a₂]; exact ⟨by linarith [(abs_lt.mp hτb).1], by linarith [(abs_lt.mp hτb).2]⟩
  let H : ℝ → ℝ := fun τ ↦ (a + τ * b) ^ (1 / p) - τ * g₀
  have hg_eq : g₀ = (1 / p) * a ^ (1 / p - 1) * b := by
    dsimp [g₀, a]
    rw [← rpow_mul hx_pos.le, show p * (1 / p - 1) = 1 - p by field_simp [hp.ne'], one_div]; ring
  have hH_diff : ∀ τ ∈ Icc (-|t|) |t|, HasDerivWithinAt H
      ((1 / p) * ((a + τ * b) ^ (1 / p - 1) - a ^ (1 / p - 1)) * b) (Icc (-|t|) |t|) τ :=
    fun τ hτ ↦ by
      have hpos_τ : 0 < a + τ * b := ha₁_pos.trans_le (ha_mem τ hτ).1
      have hlin : HasDerivAt (fun s ↦ a + s * b) b τ := by
        simpa using (hasDerivAt_id τ).mul_const b |>.const_add a
      have hd1 : HasDerivAt (fun s ↦ (a + s * b) ^ (1 / p))
          ((1 / p) * (a + τ * b) ^ (1 / p - 1) * b) τ :=
        (hlin.rpow_const (Or.inl hpos_τ.ne')).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s ↦ s * g₀) g₀ τ := by simpa using (hasDerivAt_id τ).mul_const g₀
      exact (hd1.sub hd2).hasDerivWithinAt.congr_deriv (by rw [hg_eq]; ring)
  have hH_norm : ∀ τ ∈ Icc (-|t|) |t|,
      ‖(1 / p) * ((a + τ * b) ^ (1 / p - 1) - a ^ (1 / p - 1)) * b‖ ≤ C₁ * |t| := fun τ hτ ↦ by
    have ha0_mem : a ∈ Icc a₁ a₂ := by
      simpa using ha_mem 0 ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
    have hrpow := abs_rpow_sub_rpow_le_of_mem_Icc ha₁_pos (1 / p - 1) (ha_mem τ hτ) ha0_mem
    rw [add_sub_cancel_left, abs_mul] at hrpow
    have hτ_le : |τ * b| ≤ |t| * M := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr hτ) hb (abs_nonneg _) (abs_nonneg t)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hp)]
    calc (1 / p) * |(a + τ * b) ^ (1 / p - 1) - a ^ (1 / p - 1)| * |b|
        ≤ (1 / p) * (L_exp * (|t| * M)) * M := mul_le_mul
          (mul_le_mul_of_nonneg_left
            (hrpow.trans (mul_le_mul_of_nonneg_left (by rwa [← abs_mul]) (by positivity)))
            (one_div_nonneg.mpr hp.le))
          hb (abs_nonneg _) (by positivity)
      _ = C₁ * |t| := by dsimp [C₁]; rw [one_div]; ring
  have hmvt := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    hH_diff hH_norm ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩
  have hH_sub : H t - H 0 = (a + t * b) ^ (1 / p) - (x + t * g₀) := by
    dsimp [H, a]
    rw [zero_mul, add_zero, zero_mul, sub_zero, ← rpow_mul hx_pos.le, mul_one_div_cancel hp.ne',
      rpow_one]
    ring
  rw [Real.norm_eq_abs, hH_sub, Real.norm_eq_abs, sub_zero, mul_assoc, ← sq, sq_abs] at hmvt
  exact hmvt

section HaarMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma abs_volumeReal_wulffShape_sub_le {r R η : ℝ} (hR : 0 ≤ R) (hη_nn : 0 ≤ η)
    (hη_lt : η < 1 / 2) {f₁ f₂ : sphere (0 : E) 1 → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hf₂_mem : ∀ u, f₂ u ∈ Icc r R) (hdiff : ∀ u, |f₁ u - f₂ u| ≤ η * r) :
    |volume.real (wulffShape f₁) - volume.real (wulffShape f₂)| ≤
      (|(Module.finrank ℝ E : ℝ)| *
        max ((1 / 2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1))
          ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1))) *
        volume.real (closedBall (0 : E) R) * η := by
  set n := Module.finrank ℝ E
  set L_n := |(n : ℝ)| * max ((1 / 2 : ℝ) ^ ((n : ℝ) - 1)) ((2 : ℝ) ^ ((n : ℝ) - 1))
  set V_max := volume.real (closedBall (0 : E) R)
  have hη_lo : 0 < 1 - η := by linarith
  have hη_hi : 0 < 1 + η := by linarith
  have hsub_lo : (1 - η) • wulffShape f₂ ⊆ wulffShape f₁ := by
    rw [← wulffShape_smul hη_lo]; exact wulffShape_le_of_le fun u ↦ by
      dsimp [Pi.smul_apply]
      linarith [(abs_sub_le_iff.mp (hdiff u)).2, mul_le_mul_of_nonneg_left (hf₂_mem u).1 hη_nn]
  have hsub_hi : wulffShape f₁ ⊆ (1 + η) • wulffShape f₂ := by
    rw [← wulffShape_smul hη_hi]; exact wulffShape_le_of_le fun u ↦ by
      dsimp [Pi.smul_apply]
      linarith [(abs_sub_le_iff.mp (hdiff u)).1, mul_le_mul_of_nonneg_left (hf₂_mem u).1 hη_nn]
  have hvol_lo : (1 - η) ^ n * volume.real (wulffShape f₂) ≤ volume.real (wulffShape f₁) := by
    rw [← volumeReal_smul_set hη_lo.le]
    exact measureReal_mono hsub_lo (isCompact_wulffShape hf₁).measure_lt_top.ne
  have hvol_hi : volume.real (wulffShape f₁) ≤ (1 + η) ^ n * volume.real (wulffShape f₂) := by
    rw [← volumeReal_smul_set hη_hi.le]
    exact measureReal_mono hsub_hi ((isCompact_wulffShape hf₂).smul (1 + η)).measure_lt_top.ne
  have hf₂_sub : wulffShape f₂ ⊆ closedBall (0 : E) R := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact mem_closedBall_zero_iff.mpr (by rwa [norm_zero])
    · let ux : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
      have hxu : ⟪x, ux.1⟫ = ‖x‖ := by
        change ⟪x, ‖x‖⁻¹ • x⟫ = ‖x‖
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx0)]
      exact mem_closedBall_zero_iff.mpr (hxu ▸ (mem_wulffShape_iff.mp hx ux).trans (hf₂_mem ux).2)
  have hVG_le : volume.real (wulffShape f₂) ≤ V_max :=
    measureReal_mono hf₂_sub (isCompact_closedBall _ _).measure_lt_top.ne
  have hVG_nn : 0 ≤ volume.real (wulffShape f₂) := measureReal_nonneg
  have hpow_lo : |(1 - η) ^ n - 1| ≤ L_n * η := by
    simpa [rpow_natCast, one_rpow, abs_of_nonneg hη_nn, L_n] using
      abs_rpow_sub_rpow_le_of_mem_Icc (by norm_num : (0 : ℝ) < 1 / 2) (n : ℝ)
        (⟨by linarith, by linarith⟩ : 1 - η ∈ Icc (1 / 2) 2) (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 2)
  have hpow_hi : |(1 + η) ^ n - 1| ≤ L_n * η := by
    simpa [rpow_natCast, one_rpow, abs_of_nonneg hη_nn, L_n] using
      abs_rpow_sub_rpow_le_of_mem_Icc (by norm_num : (0 : ℝ) < 1 / 2) (n : ℝ)
        (⟨by linarith, by linarith⟩ : 1 + η ∈ Icc (1 / 2) 2) (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 2)
  have h3 : (L_n * η) * volume.real (wulffShape f₂) ≤ (L_n * η) * V_max :=
    mul_le_mul_of_nonneg_left hVG_le (by positivity)
  have hlo := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hpow_lo) hVG_nn
  have hhi := mul_le_mul_of_nonneg_right (le_of_abs_le hpow_hi) hVG_nn
  have habs : |volume.real (wulffShape f₁) - volume.real (wulffShape f₂)| ≤ L_n * η * V_max :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact habs.trans_eq (by ring)

/-- **Firey–Lutwak–Alexandrov Volume First Variation for $L_p$-Combinations ($0 < p$)**:
for `0 < p` and convex bodies `K, L : ConvexBody E` with `0 ∈ interior (K : Set E)` and `0 ∈ L`,
$$\left.\frac{d}{dt}\right|_{t=0} \mathrm{vol}\bigl([(h_K^p + t h_L^p)^{1/p}]\bigr)
  = \frac{1}{p} \int_{S_E} h_L(u)^p \, dS_p(K, u).$$ -/
theorem hasDerivAt_volumeReal_wulffShape_lpComb {p : ℝ} (hp : 0 < p)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E)) :
    HasDerivAt
      (fun t : ℝ ↦ volume.real (wulffShape (fun u ↦
        (K.innerSupportFun u.1 ^ p + t * L.innerSupportFun u.1 ^ p) ^ (1 / p))))
      (p⁻¹ * ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K) 0 := by
  by_cases hnt : Nontrivial E
  · set n := Module.finrank ℝ E
    let ψ : sphere (0 : E) 1 → ℝ := fun u ↦ L.innerSupportFun u.1 ^ p
    let g : sphere (0 : E) 1 → ℝ := fun u ↦ p⁻¹ * (ψ u * K.innerSupportFun u.1 ^ (1 - p))
    let F : ℝ → sphere (0 : E) 1 → ℝ := fun t u ↦ (K.innerSupportFun u.1 ^ p + t * ψ u) ^ (1 / p)
    let G : ℝ → sphere (0 : E) 1 → ℝ := fun t u ↦ K.innerSupportFun u.1 + t * g u
    have hψ_cont : Continuous ψ :=
      (continuous_innerSupportFun_sphere L).rpow_const fun _ ↦ Or.inr hp.le
    have hg_cont : Continuous g :=
      continuous_const.mul (hψ_cont.mul (continuous_innerSupportFun_sphere_rpow_aux K h0K (1 - p)))
    have hdG : HasDerivAt (fun t : ℝ ↦ volume.real (wulffShape (G t)))
        (p⁻¹ * ∫ u, ψ u ∂lpSurfaceAreaMeasure p K) 0 := by
      have h := hasDerivAt_volumeReal_wulffShape K h0K hg_cont
      rwa [show ∫ u, g u ∂lpSurfaceAreaMeasure 1 K = p⁻¹ * ∫ u, ψ u ∂lpSurfaceAreaMeasure p K by
        rw [integral_lpSurfaceAreaMeasure_eq_integral_one p K h0K ψ, ← integral_const_mul]] at h
    have hFG0 : F 0 = G 0 := by
      ext u; simp only [F, G, zero_mul, add_zero]
      rw [← rpow_mul (innerSupportFun_pos_of_zero_mem_int K h0K u).le,
        mul_one_div_cancel hp.ne', rpow_one]
    have hK_orig := (isOriginConvexBody_toConvexBody_iff K).mpr h0K
    obtain ⟨r₀, hr₀, R₀, hR₀_ge, hrK, hKR⟩ :=
      hK_orig.exists_closedBall_subset_and_subset_closedBall
    obtain ⟨R_L, hR_L⟩ := L.isBounded.subset_closedBall (0 : E)
    set M := max (max R_L 0 ^ p) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hψ_le : ∀ u : sphere (0 : E) 1, |ψ u| ≤ M := fun u ↦ by
      have hL0 : 0 ≤ L.innerSupportFun u.1 := by simpa using L.inner_le_innerSupportFun u.1 h0L
      have hLR : L.innerSupportFun u.1 ≤ max R_L 0 := by
        rw [← supportFun_eq_innerSupportFun]
        simpa [norm_eq_of_mem_sphere u] using supportFun_le_of_subset_closedBall L.nonempty
          (le_max_right R_L 0) (hR_L.trans (closedBall_subset_closedBall (le_max_left R_L 0))) u.1
      rw [abs_of_nonneg (rpow_nonneg hL0 p)]
      exact (rpow_le_rpow hL0 hLR hp.le).trans (le_max_left _ _)
    have hK_Icc : ∀ u : sphere (0 : E) 1, K.innerSupportFun u.1 ∈ Icc r₀ R₀ := fun u ↦ by
      rw [← supportFun_eq_innerSupportFun]
      exact ⟨by simpa [norm_eq_of_mem_sphere u] using
          le_supportFun_of_closedBall_subset K.isBounded hr₀.le hrK u.1,
        by simpa [norm_eq_of_mem_sphere u] using
          supportFun_le_of_subset_closedBall K.nonempty (hr₀.trans_le hR₀_ge).le hKR u.1⟩
    set Mg := max (p⁻¹ * M * max (r₀ ^ (1 - p)) (R₀ ^ (1 - p))) 1
    have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hg_le : ∀ u : sphere (0 : E) 1, |g u| ≤ Mg := fun u ↦ by
      have hKu_pos := innerSupportFun_pos_of_zero_mem_int K h0K u
      rw [show |g u| = p⁻¹ * |ψ u| * K.innerSupportFun u.1 ^ (1 - p) by
        dsimp [g]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp),
          abs_of_pos (rpow_pos_of_pos hKu_pos _), mul_assoc]]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hψ_le u) (inv_nonneg.mpr hp.le))
        (rpow_le_max_of_mem_Icc hr₀ (hK_Icc u) (1 - p)) (rpow_nonneg hKu_pos.le _)
        (by positivity)).trans (le_max_left _ _)
    set C₁ := p⁻¹ * (|1 / p - 1| * max ((r₀ ^ p / 2) ^ (1 / p - 1 - 1))
      ((R₀ ^ p + r₀ ^ p / 2) ^ (1 / p - 1 - 1)) * M) * M
    set K_val := 2 * (C₁ + 1) / r₀
    set δ₁ := min (r₀ ^ p / (2 * M)) (r₀ / (2 * Mg))
    have hδ₁_pos : 0 < δ₁ := lt_min (div_pos (rpow_pos_of_pos hr₀ p) (mul_pos two_pos hM_pos))
      (div_pos hr₀ (mul_pos two_pos hMg_pos))
    set C_fin := (|(n : ℝ)| * max ((1 / 2 : ℝ) ^ ((n : ℝ) - 1)) ((2 : ℝ) ^ ((n : ℝ) - 1))) *
      volume.real (closedBall (0 : E) (R₀ + r₀ / 2)) * K_val
    let Δ : ℝ → ℝ := fun t ↦ volume.real (wulffShape (F t)) - volume.real (wulffShape (G t))
    have hΔ_bound : ∀ᶠ t in 𝓝 (0 : ℝ), |Δ t| ≤ C_fin * t ^ 2 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₁_pos) hδ₁_pos,
        ((continuous_const.mul (continuous_pow 2)).tendsto' (0 : ℝ) 0 (by simp)).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht₁ ht_eta
      have ht_abs : |t| < δ₁ := abs_lt.mpr ht₁
      have hG_Icc : ∀ u : sphere (0 : E) 1, G t u ∈ Icc (r₀ / 2) (R₀ + r₀ / 2) := fun u ↦ by
        have htg : |t * g u| < r₀ / 2 := by
          rw [abs_mul]
          calc |t| * |g u| ≤ |t| * Mg := mul_le_mul_of_nonneg_left (hg_le u) (abs_nonneg t)
            _ < (r₀ / (2 * Mg)) * Mg :=
                mul_lt_mul_of_pos_right (ht_abs.trans_le (min_le_right _ _)) hMg_pos
            _ = r₀ / 2 := by field_simp
        exact ⟨by linarith only [(hK_Icc u).1, (abs_lt.mp htg).1],
          by linarith only [(hK_Icc u).2, (abs_lt.mp htg).2]⟩
      have hC₁_le : C₁ * t ^ 2 ≤ (K_val * t ^ 2) * (r₀ / 2) := by
        have h : C₁ ≤ K_val * (r₀ / 2) := by
          have hk : K_val * (r₀ / 2) = C₁ + 1 := by dsimp [K_val]; field_simp
          linarith only [hk]
        exact (mul_le_mul_of_nonneg_right h (sq_nonneg t)).trans_eq (by ring)
      exact (abs_volumeReal_wulffShape_sub_le (add_nonneg (hr₀.le.trans hR₀_ge) (half_pos hr₀).le)
        (by positivity : 0 ≤ K_val * t ^ 2) ht_eta
        (((continuous_innerSupportFun_sphere_rpow_aux K h0K p).add
          (continuous_const.mul hψ_cont)).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
        ((continuous_innerSupportFun_sphere K).add (continuous_const.mul hg_cont)) hG_Icc
        fun u ↦ (abs_rpow_linear_approx_le hp hr₀ hM_pos (hK_Icc u) (hψ_le u)
          (ht_abs.trans_le (min_le_left _ _))).trans hC₁_le).trans_eq (by dsimp [C_fin]; ring)
    have hdΔ : HasDerivAt Δ 0 0 := by
      have hΔ0 : Δ 0 = 0 := by simp [Δ, hFG0]
      rw [hasDerivAt_iff_tendsto]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        (by simpa using (continuous_id.abs.tendsto (0 : ℝ)).const_mul C_fin)
      filter_upwards [hΔ_bound] with t ht
      simp only [sub_zero, hΔ0, smul_zero, Real.norm_eq_abs]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · rw [inv_mul_le_iff₀ (abs_pos.mpr ht0)]; exact ht.trans_eq (by rw [← sq_abs]; ring)
    have hsum := hdΔ.add hdG; rw [zero_add] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp [Δ, F, ψ]; ring)
  · have hemp : IsEmpty (sphere (0 : E) 1) := ⟨fun u ↦ ne_zero_of_sphere_unit u
      ((not_nontrivial_iff_subsingleton.mp hnt).elim u.1 0)⟩
    have hfun : (fun t : ℝ ↦ volume.real (wulffShape (fun u ↦
        (K.innerSupportFun u.1 ^ p + t * L.innerSupportFun u.1 ^ p) ^ (1 / p)))) =
        fun _ : ℝ ↦ volume.real (univ : Set E) := by
      ext t; congr 1; ext x; simp only [mem_wulffShape_iff, mem_univ, iff_true]
      exact fun u ↦ hemp.elim u
    rw [hfun, integral_of_isEmpty, mul_zero]; exact hasDerivAt_const 0 _

/-- **Firey–Lutwak–Alexandrov Volume First Variation for $L_p$-Minkowski Sums ($0 < p$)**:
for `0 < p` and convex bodies `K, L : ConvexBody E` with `0 ∈ interior (K : Set E)` and `0 ∈ L`,
$$\left.\frac{d}{dt}\right|_{t = 0^+} \mathrm{vol}\bigl(K +_p t^{1/p} L\bigr)
  = \frac{1}{p} \int_{S_E} h_L(u)^p \, dS_p(K, u).$$ -/
theorem hasDerivWithinAt_volumeReal_lpMinkowskiSum {p : ℝ} (hp : 0 < p)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E)) :
    HasDerivWithinAt
      (fun t : ℝ ↦ volume.real (lpMinkowskiSum (ENNReal.ofReal p) (K : Set E)
        (t ^ (1 / p) • (L : Set E))))
      (p⁻¹ * ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K) (Ici 0) 0 := by
  have heq : ∀ t ∈ Ici (0 : ℝ),
      volume.real (lpMinkowskiSum (ENNReal.ofReal p) (K : Set E) (t ^ (1 / p) • (L : Set E))) =
        volume.real (wulffShape (fun u ↦
          (K.innerSupportFun u.1 ^ p + t * L.innerSupportFun u.1 ^ p) ^ (1 / p))) :=
    fun t ht ↦ congrArg volume.real
      (lpMinkowskiSum_rpow_smul_eq_wulffShape hp ht (interior_subset h0K) h0L)
  exact (hasDerivAt_volumeReal_wulffShape_lpComb hp h0K h0L).hasDerivWithinAt.congr
    heq (heq 0 self_mem_Ici)

end HaarMeasure

end LpVolumeVariation

/-! ### Section 2: Classical Minkowski first inequality for `lpSurfaceAreaMeasure 1 K` -/

section ClassicalMinkowskiFirst

private lemma compact_convex_eq_Icc {S : Set ℝ} (hS_cpt : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) : S = Icc (sInf S) (sSup S) :=
  Subset.antisymm (fun _ hx ↦ ⟨csInf_le hS_cpt.bddBelow hx, le_csSup hS_cpt.bddAbove hx⟩)
    (hS_conv.ordConnected.out (hS_cpt.sInf_mem hS_ne) (hS_cpt.sSup_mem hS_ne))

private lemma isHomotheticSet_Icc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    IsHomotheticSet (Icc a₁ b₁) (Icc a₂ b₂) := by
  set r := (b₂ - a₂) / (b₁ - a₁)
  have hr : 0 < r := div_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)
  have hd₁ : b₁ - a₁ ≠ 0 := (sub_pos.mpr h₁).ne'
  refine isHomotheticSet_iff.mpr ⟨a₂ - r * a₁, r, hr, ?_⟩
  ext x; simp only [mem_vadd_set, mem_smul_set, vadd_eq_add, smul_eq_mul]
  constructor
  · intro ⟨hx1, hx2⟩
    refine ⟨r * (a₁ + r⁻¹ * (x - a₂)), ⟨a₁ + r⁻¹ * (x - a₂), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · linarith [mul_nonneg (inv_nonneg.mpr hr.le) (sub_nonneg.mpr hx1)]
    · have hle : r⁻¹ * (x - a₂) ≤ b₁ - a₁ := by
        rw [inv_mul_le_iff₀ hr]; linarith [div_mul_cancel₀ (b₂ - a₂) hd₁]
      linarith
    · rw [mul_add, mul_inv_cancel_left₀ hr.ne']; ring
  · rintro ⟨_, ⟨y, ⟨hy1, hy2⟩, rfl⟩, rfl⟩
    have hrb : r * (b₁ - a₁) = b₂ - a₂ := div_mul_cancel₀ _ hd₁
    exact ⟨by nlinarith, by nlinarith⟩

private lemma isHomotheticSet_of_eq_one {n : ℕ} (hn1 : n = 1)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    IsHomotheticSet (K : Set (EuclideanSpace ℝ (Fin n)))
      (L : Set (EuclideanSpace ℝ (Fin n))) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).trans
      ((ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (finCongr hn1)).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))
  have he_lin : (e.toLinearEquiv : EuclideanSpace ℝ (Fin n) → ℝ) = e := rfl
  have he_hom : (e.toHomeomorph : EuclideanSpace ℝ (Fin n) → ℝ) = e := rfl
  rw [← isHomotheticSet_image_linearEquiv e.toLinearEquiv, he_lin]
  have hAK_eq := compact_convex_eq_Icc (K.isCompact.image e.continuous)
    (K.convex.linear_image e.toLinearMap) (K.nonempty.image e)
  have hAL_eq := compact_convex_eq_Icc (L.isCompact.image e.continuous)
    (L.convex.linear_image e.toLinearMap) (L.nonempty.image e)
  have hAK_int : (interior (e '' (K : Set _))).Nonempty := by
    rw [← he_hom, ← e.toHomeomorph.image_interior]; exact hK.image _
  have hAL_int : (interior (e '' (L : Set _))).Nonempty := by
    rw [← he_hom, ← e.toHomeomorph.image_interior]; exact hL.image _
  rw [hAK_eq, interior_Icc, nonempty_Ioo] at hAK_int
  rw [hAL_eq, interior_Icc, nonempty_Ioo] at hAL_int
  rw [hAK_eq, hAL_eq]; exact isHomotheticSet_Icc hAK_int hAL_int

private lemma mixedQuermassintegral_zero_of_eq_one {n : ℕ} (hn1 : n = 1)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ConvexBody.mixedQuermassintegral 0 K L = ConvexBody.quermassintegralMixed 0 L := by
  rw [ConvexBody.mixedQuermassintegral_def, ConvexBody.quermassintegralMixed_def]
  congr 1; funext r; have hr0 : r.1 = 0 := by have := r.2; omega
  simp [hr0, hn1]

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma euclidean_transport_quermass_identities [Nontrivial E]
    (K L : ConvexBody E) (h0K : (0 : E) ∈ interior (K : Set E)) :
    let n := Module.finrank ℝ E
    let Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
    let K' := K.map Φ.toContinuousLinearMap
    let L' := L.map Φ.toContinuousLinearMap
    ∃ c : ℝ, 0 < c ∧
      (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K =
        c * ConvexBody.mixedQuermassintegral 0 K' L' ∧
      volume.real (K : Set E) ^ (n - 1) * volume.real (L : Set E) =
        c ^ n * (ConvexBody.quermassintegralMixed 0 K' ^ (n - 1) *
          ConvexBody.quermassintegralMixed 0 L') ∧
      ((n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ n =
        c ^ n * ConvexBody.mixedQuermassintegral 0 K' L' ^ n := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  let F := EuclideanSpace ℝ (Fin n)
  let Φ : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr
  let sΦ : sphere (0 : E) 1 → sphere (0 : F) 1 := Subtype.map Φ fun x hx ↦ by simpa using hx
  let K' : ConvexBody F := K.map Φ.toContinuousLinearMap
  let L' : ConvexBody F := L.map Φ.toContinuousLinearMap
  have himg (M : ConvexBody E) : Φ '' (M : Set E) = (M.map Φ.toContinuousLinearMap : Set F) := by
    rw [ConvexBody.coe_map]; rfl
  have h0K' : (0 : F) ∈ interior (K' : Set F) := by
    have hhom : (K' : Set F) = Φ.toHomeomorph '' (K : Set E) := by rw [ConvexBody.coe_map]; rfl
    rw [hhom, ← Φ.toHomeomorph.image_interior]; exact ⟨0, h0K, map_zero Φ⟩
  obtain ⟨c, hc_pos, hvol, hmap⟩ := exists_pos_smul_euclidean_transport (E := E)
  have hVK : volume.real (K : Set E) = (c : ℝ) * ConvexBody.quermassintegralMixed 0 K' := by
    rw [hvol (K : Set E), himg K, ConvexBody.quermassintegralMixed_zero hn]
  have hVL : volume.real (L : Set E) = (c : ℝ) * ConvexBody.quermassintegralMixed 0 L' := by
    rw [hvol (L : Set E), himg L, ConvexBody.quermassintegralMixed_zero hn]
  have hmap1 := hmap 1 K h0K
  rw [lpSurfaceAreaMeasure_one_eq_areaMeasure hn K' h0K'] at hmap1
  have hcomp : (fun u : sphere (0 : E) 1 ↦ L.innerSupportFun u.1) =
      fun u ↦ L'.innerSupportFun (sΦ u).1 :=
    funext fun u ↦ (innerSupportFun_map_linearIsometryEquiv L Φ u.1).symm
  have hV1 : (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K =
      (c : ℝ) * ConvexBody.mixedQuermassintegral 0 K' L' := by
    rw [hcomp, ← integral_map (Φ.continuous.measurable.subtype_map _).aemeasurable
        (continuous_innerSupportFun_sphere L').aestronglyMeasurable,
      hmap1, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, ← mul_assoc,
      mul_comm (n : ℝ)⁻¹ (c : ℝ), mul_assoc,
      ← ConvexBody.mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n) hn le_rfl K' L',
      Nat.sub_self]
  have hc_pow : (c : ℝ) ^ (n - 1) * (c : ℝ) = (c : ℝ) ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_add, pow_one]
  refine ⟨(c : ℝ), NNReal.coe_pos.mpr hc_pos, hV1, ?_, by rw [hV1, mul_pow]⟩
  rw [hVK, hVL, mul_pow]
  calc ((c : ℝ) ^ (n - 1) * ConvexBody.quermassintegralMixed 0 K' ^ (n - 1)) *
        ((c : ℝ) * ConvexBody.quermassintegralMixed 0 L')
      = ((c : ℝ) ^ (n - 1) * (c : ℝ)) * (ConvexBody.quermassintegralMixed 0 K' ^ (n - 1) *
          ConvexBody.quermassintegralMixed 0 L') := by ring
    _ = (c : ℝ) ^ n * (ConvexBody.quermassintegralMixed 0 K' ^ (n - 1) *
          ConvexBody.quermassintegralMixed 0 L') := by rw [hc_pow]

/-- **Classical Minkowski First Inequality for `lpSurfaceAreaMeasure 1 K`**:
for convex bodies `K, L : ConvexBody E` with `0 ∈ interior (K : Set E)` in a nontrivial
finite-dimensional real inner product space `E`,
$$\mathrm{vol}(K)^{n - 1} \mathrm{vol}(L)
  \le \left(\frac{1}{n} \int_{S_E} h_L(u)\, dS_1(K, u)\right)^n,
  \qquad n = \dim_{\mathbb{R}} E.$$ -/
theorem classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one [Nontrivial E]
    (K L : ConvexBody E) (h0K : (0 : E) ∈ interior (K : Set E)) :
    volume.real (K : Set E) ^ (Module.finrank ℝ E - 1) * volume.real (L : Set E) ≤
      ((Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ Module.finrank ℝ E := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  obtain ⟨c, hc_pos, _, hLHS, hRHS⟩ := euclidean_transport_quermass_identities K L h0K
  rw [hLHS, hRHS]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc_pos.le n)
  by_cases hn2 : 2 ≤ n
  · simpa using ConvexBody.quermassintegralMixed_genMinkowski (i := n) hn2 le_rfl _ _
  · have hn1 : n = 1 := by omega
    have hn_sub : n - 1 = 0 := by omega
    have hpow1 (x : ℝ) : x ^ n = x := by rw [hn1, pow_one]
    rw [hn_sub, pow_zero, one_mul, hpow1, mixedQuermassintegral_zero_of_eq_one hn1]

/-- **Equality Characterization in the Classical Minkowski First Inequality**:
for convex bodies `K, L : ConvexBody E` with `0 ∈ interior (K : Set E)` and nonempty
`interior (L : Set E)`, equality holds in
`classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one` iff `IsHomotheticSet K L`. -/
theorem classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one_eq_iff [Nontrivial E]
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E))
    (hL_int : (interior (L : Set E)).Nonempty) :
    volume.real (K : Set E) ^ (Module.finrank ℝ E - 1) * volume.real (L : Set E) =
        ((Module.finrank ℝ E : ℝ)⁻¹ *
          ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ Module.finrank ℝ E ↔
      IsHomotheticSet (K : Set E) (L : Set E) := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  let F := EuclideanSpace ℝ (Fin n)
  let Φ : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr
  let K' : ConvexBody F := K.map Φ.toContinuousLinearMap
  let L' : ConvexBody F := L.map Φ.toContinuousLinearMap
  have himg_hom (M : ConvexBody E) : (M.map Φ.toContinuousLinearMap : Set F) =
      Φ.toHomeomorph '' (M : Set E) := by rw [ConvexBody.coe_map]; rfl
  have hK'_int : (interior (K' : Set F)).Nonempty := by
    rw [himg_hom K, ← Φ.toHomeomorph.image_interior]; exact ⟨Φ.toHomeomorph 0, ⟨0, h0K, rfl⟩⟩
  have hL'_int : (interior (L' : Set F)).Nonempty := by
    rw [himg_hom L, ← Φ.toHomeomorph.image_interior]; exact hL_int.image _
  have hhom_iff : IsHomotheticSet (K' : Set F) (L' : Set F) ↔
      IsHomotheticSet (K : Set E) (L : Set E) := by
    have hlin (M : ConvexBody E) : (M.map Φ.toContinuousLinearMap : Set F) =
        Φ.toLinearEquiv '' (M : Set E) := by rw [ConvexBody.coe_map]; rfl
    rw [hlin K, hlin L]; exact isHomotheticSet_image_linearEquiv Φ.toLinearEquiv _ _
  obtain ⟨c, hc_pos, _, hLHS, hRHS⟩ := euclidean_transport_quermass_identities K L h0K
  have hscale : (volume.real (K : Set E) ^ (n - 1) * volume.real (L : Set E) =
        ((n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ n) ↔
      (ConvexBody.quermassintegralMixed 0 K' ^ (n - 1) * ConvexBody.quermassintegralMixed 0 L' =
        ConvexBody.mixedQuermassintegral 0 K' L' ^ n) := by
    rw [hLHS, hRHS]; exact mul_right_inj' (pow_pos hc_pos n).ne'
  rw [hscale, ← hhom_iff]
  by_cases hn2 : 2 ≤ n
  · rw [eq_comm]
    simpa using ConvexBody.quermassintegralMixed_genMinkowski_eq_iff (i := n) hn2 le_rfl
      hK'_int hL'_int
  · have hn1 : n = 1 := by omega
    have hn_sub : n - 1 = 0 := by omega
    have hpow1 (x : ℝ) : x ^ n = x := by rw [hn1, pow_one]
    rw [hn_sub, pow_zero, one_mul, hpow1, mixedQuermassintegral_zero_of_eq_one hn1]
    exact ⟨fun _ ↦ isHomotheticSet_of_eq_one hn1 hK'_int hL'_int, fun _ ↦ rfl⟩

end GeneralSpace

end ClassicalMinkowskiFirst

/-! ### Section 3: Lutwak's $L_p$ Minkowski first inequality and dilation rigidity ($1 < p$) -/

section LpMinkowskiFirst

private lemma weighted_amgm_lp_geom_eq {p x y m : ℝ} (hp : 1 < p) (hx : 0 < x)
    (hy : 0 ≤ y) (hm : 0 ≤ m) :
    (y ^ p * x ^ (1 - p)) ^ (1 / p) * (m ^ p * x) ^ (1 - 1 / p) = m ^ (p - 1) * y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [mul_rpow (rpow_nonneg hy p) (rpow_nonneg hx.le _), mul_rpow (rpow_nonneg hm p) hx.le,
    ← rpow_mul hy, ← rpow_mul hx.le, ← rpow_mul hm, mul_one_div_cancel hp0.ne', rpow_one,
    show p * (1 - 1 / p) = p - 1 by field_simp [hp0.ne'],
    show y * x ^ ((1 - p) * (1 / p)) * (m ^ (p - 1) * x ^ (1 - 1 / p)) =
      m ^ (p - 1) * y * (x ^ ((1 - p) * (1 / p)) * x ^ (1 - 1 / p)) by ring,
    ← rpow_add hx, show (1 - p) * (1 / p) + (1 - 1 / p) = 0 by field_simp [hp0.ne']; ring,
    rpow_zero, mul_one]

private lemma weighted_amgm_lp_pointwise {p x y m : ℝ} (hp : 1 < p) (hx : 0 < x)
    (hy : 0 ≤ y) (hm : 0 ≤ m) :
    m ^ (p - 1) * y ≤ (1 / p) * (y ^ p * x ^ (1 - p)) + (1 - 1 / p) * (m ^ p * x) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [← weighted_amgm_lp_geom_eq hp hx hy hm]
  exact geom_mean_le_arith_mean2_weighted (one_div_nonneg.mpr hp0.le)
    (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le))
    (mul_nonneg (rpow_nonneg hy p) (rpow_nonneg hx.le _))
    (mul_nonneg (rpow_nonneg hm p) hx.le) (by ring)

private lemma weighted_amgm_lp_pointwise_eq_iff {p x y m : ℝ} (hp : 1 < p) (hx : 0 < x)
    (hy : 0 ≤ y) (hm : 0 ≤ m) :
    m ^ (p - 1) * y = (1 / p) * (y ^ p * x ^ (1 - p)) + (1 - 1 / p) * (m ^ p * x) ↔
      y = m * x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [← weighted_amgm_lp_geom_eq hp hx hy hm,
    geom_mean_eq_arith_mean2_weighted_iff_of_pos (one_div_pos.mpr hp0)
      (sub_pos.mpr ((div_lt_one hp0).mpr hp))
      (mul_nonneg (rpow_nonneg hy p) (rpow_nonneg hx.le _))
      (mul_nonneg (rpow_nonneg hm p) hx.le) (by ring)]
  refine ⟨fun heq ↦ ?_, fun hy_eq ↦ ?_⟩
  · have hmul : (y ^ p * x ^ (1 - p)) * x ^ (p - 1) = (m ^ p * x) * x ^ (p - 1) :=
      congrArg (· * x ^ (p - 1)) heq
    rw [mul_assoc, ← rpow_add hx, show 1 - p + (p - 1) = 0 by ring, rpow_zero, mul_one,
      mul_assoc, mul_comm x (x ^ (p - 1)), ← rpow_add_one hx.ne', sub_add_cancel,
      ← mul_rpow hm hx.le] at hmul
    have hr : (y ^ p) ^ (1 / p) = ((m * x) ^ p) ^ (1 / p) := congrArg (· ^ (1 / p)) hmul
    rwa [← rpow_mul hy, ← rpow_mul (mul_nonneg hm hx.le),
      mul_one_div_cancel hp0.ne', rpow_one, rpow_one] at hr
  · rw [hy_eq, mul_rpow hm hx.le, mul_assoc, ← rpow_add hx, show p + (1 - p) = 1 by ring, rpow_one]

private lemma rpow_vol_pow_finrank_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]
    (p : ℝ) (K L : ConvexBody E) (h0K : (0 : E) ∈ interior (K : Set E)) :
    (volume.real (K : Set E) ^ (1 - p / (Module.finrank ℝ E : ℝ)) *
        volume.real (L : Set E) ^ (p / (Module.finrank ℝ E : ℝ))) ^ Module.finrank ℝ E =
      volume.real (K : Set E) ^ ((Module.finrank ℝ E : ℝ) - p) * volume.real (L : Set E) ^ p := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hVK_pos : 0 < volume.real (K : Set E) := volumeReal_pos_of_nonempty_interior ⟨0, h0K⟩
  rw [mul_pow, ← rpow_natCast, ← rpow_natCast (volume.real (L : Set E) ^ _),
    ← rpow_mul hVK_pos.le, ← rpow_mul measureReal_nonneg,
    show (1 - p / (Module.finrank ℝ E : ℝ)) * (Module.finrank ℝ E : ℝ) =
      (Module.finrank ℝ E : ℝ) - p by field_simp [hn_pos.ne'],
    div_mul_cancel₀ p hn_pos.ne']

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma integral_innerSupportFun_lpSurfaceAreaMeasure_one [Nontrivial E] (K : ConvexBody E)
    (h0K : (0 : E) ∈ interior (K : Set E)) :
    ∫ u, K.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K =
      (Module.finrank ℝ E : ℝ) * volume.real (K : Set E) := by
  have h := inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self 1 K h0K
  simp only [rpow_one] at h
  exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_pos.mpr Module.finrank_pos).ne').mp h

private def lpAmgmDeficit (p : ℝ) (K L : ConvexBody E) (u : sphere (0 : E) 1) : ℝ :=
  let m := ((Module.finrank ℝ E : ℝ)⁻¹ * ∫ v, L.innerSupportFun v.1 ∂lpSurfaceAreaMeasure 1 K) /
    volume.real (K : Set E)
  ((1 / p) * (L.innerSupportFun u.1 ^ p * K.innerSupportFun u.1 ^ (1 - p)) +
    (1 - 1 / p) * (m ^ p * K.innerSupportFun u.1)) - m ^ (p - 1) * L.innerSupportFun u.1

private lemma continuous_lpAmgmDeficit {p : ℝ} (hp0 : 0 < p) (K L : ConvexBody E)
    (h0K : (0 : E) ∈ interior (K : Set E)) : Continuous (lpAmgmDeficit p K L) :=
  ((continuous_const.mul
      (((continuous_innerSupportFun_sphere L).rpow_const fun _ ↦ Or.inr hp0.le).mul
        (continuous_innerSupportFun_sphere_rpow_aux K h0K (1 - p)))).add
    (continuous_const.mul (continuous_const.mul (continuous_innerSupportFun_sphere K)))).sub
    (continuous_const.mul (continuous_innerSupportFun_sphere L))

private lemma lpAmgmDeficit_nonneg [Nontrivial E] {p : ℝ} (hp : 1 < p) {K L : ConvexBody E}
    (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E)) (u : sphere (0 : E) 1) :
    0 ≤ lpAmgmDeficit p K L u := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hVK_pos : 0 < volume.real (K : Set E) := volumeReal_pos_of_nonempty_interior ⟨0, h0K⟩
  have hLu_nn : ∀ v : sphere (0 : E) 1, 0 ≤ L.innerSupportFun v.1 :=
    fun v ↦ by simpa using L.inner_le_innerSupportFun v.1 h0L
  exact sub_nonneg.mpr <|
    weighted_amgm_lp_pointwise hp (innerSupportFun_pos_of_zero_mem_int K h0K u) (hLu_nn u)
      (div_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) (integral_nonneg hLu_nn)) hVK_pos.le)

private lemma integral_lpAmgmDeficit_eq [Nontrivial E] {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E)) :
    ∫ u, lpAmgmDeficit p K L u ∂lpSurfaceAreaMeasure 1 K =
      (Module.finrank ℝ E : ℝ) * ((1 / p) *
        (((Module.finrank ℝ E : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K) -
          volume.real (K : Set E) ^ (1 - p) *
            ((Module.finrank ℝ E : ℝ)⁻¹ *
              ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ p)) := by
  set n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp0 : 0 < p := zero_lt_one.trans hp
  set VK := volume.real (K : Set E)
  have hVK_pos : 0 < VK := volumeReal_pos_of_nonempty_interior ⟨0, h0K⟩
  set V1 := (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K
  set Vp := (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K
  have hV1_nn : 0 ≤ V1 := mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (integral_nonneg fun u ↦ by simpa using L.inner_le_innerSupportFun u.1 h0L)
  set m := V1 / VK
  have hm_nn : 0 ≤ m := div_nonneg hV1_nn hVK_pos.le
  have hVK_int := integral_innerSupportFun_lpSurfaceAreaMeasure_one K h0K
  have hV1_int : ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K = (n : ℝ) * V1 := by
    dsimp [V1]; rw [mul_inv_cancel_left₀ hn_pos.ne']
  have hVp_int : ∫ u, L.innerSupportFun u.1 ^ p * K.innerSupportFun u.1 ^ (1 - p)
      ∂lpSurfaceAreaMeasure 1 K = (n : ℝ) * Vp := by
    rw [← integral_lpSurfaceAreaMeasure_eq_integral_one p K h0K]
    dsimp [Vp]; rw [mul_inv_cancel_left₀ hn_pos.ne']
  have hint_f1 : Integrable (fun u : sphere (0 : E) 1 ↦
      (1 / p) * (L.innerSupportFun u.1 ^ p * K.innerSupportFun u.1 ^ (1 - p)))
      (lpSurfaceAreaMeasure 1 K) :=
    integrable_of_continuous_sphere <| continuous_const.mul
      (((continuous_innerSupportFun_sphere L).rpow_const fun _ ↦ Or.inr hp0.le).mul
        (continuous_innerSupportFun_sphere_rpow_aux K h0K (1 - p)))
  have hint_f2 : Integrable (fun u : sphere (0 : E) 1 ↦
      (1 - 1 / p) * (m ^ p * K.innerSupportFun u.1)) (lpSurfaceAreaMeasure 1 K) :=
    integrable_of_continuous_sphere <|
      continuous_const.mul (continuous_const.mul (continuous_innerSupportFun_sphere K))
  have hint_f3 : Integrable (fun u : sphere (0 : E) 1 ↦ m ^ (p - 1) * L.innerSupportFun u.1)
      (lpSurfaceAreaMeasure 1 K) :=
    integrable_of_continuous_sphere <| continuous_const.mul (continuous_innerSupportFun_sphere L)
  have hm_pow : m ^ (p - 1) * m = m ^ p := by
    rcases hm_nn.eq_or_lt with hm0 | hm_pos
    · rw [← hm0, zero_rpow (sub_pos.mpr hp).ne', zero_mul, zero_rpow hp0.ne']
    · rw [← rpow_add_one hm_pos.ne', sub_add_cancel]
  have hmVK_eq : m ^ p * VK = VK ^ (1 - p) * V1 ^ p := by
    dsimp [m]; rw [div_rpow hV1_nn hVK_pos.le, div_eq_mul_inv, ← rpow_neg hVK_pos.le, mul_assoc,
      ← rpow_add_one hVK_pos.ne', show -p + 1 = 1 - p by ring, mul_comm]
  have hmV1 : m ^ (p - 1) * ((n : ℝ) * V1) = (n : ℝ) * (VK ^ (1 - p) * V1 ^ p) := by
    calc m ^ (p - 1) * ((n : ℝ) * V1)
        = m ^ (p - 1) * ((n : ℝ) * (m * VK)) := by rw [div_mul_cancel₀ V1 hVK_pos.ne']
      _ = (n : ℝ) * ((m ^ (p - 1) * m) * VK) := by ring
      _ = (n : ℝ) * (VK ^ (1 - p) * V1 ^ p) := by rw [hm_pow, hmVK_eq]
  have hsub := integral_sub (μ := lpSurfaceAreaMeasure 1 K) (hint_f1.add hint_f2) hint_f3
  have hadd := integral_add (μ := lpSurfaceAreaMeasure 1 K) hint_f1 hint_f2
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsub hadd
  change ∫ u, ((1 / p) * (L.innerSupportFun u.1 ^ p * K.innerSupportFun u.1 ^ (1 - p)) +
      (1 - 1 / p) * (m ^ p * K.innerSupportFun u.1)) -
    m ^ (p - 1) * L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K = _
  rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hVp_int, hVK_int, hV1_int, hmV1, mul_left_comm (m ^ p) (n : ℝ) VK, hmVK_eq]
  ring

private lemma rpow_one_sub_mul_v1_rpow_le_vp [Nontrivial E] {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E)) :
    volume.real (K : Set E) ^ (1 - p) *
        ((Module.finrank ℝ E : ℝ)⁻¹ *
          ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ p ≤
      (Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K := by
  have hnn := integral_nonneg (μ := lpSurfaceAreaMeasure 1 K) (f := lpAmgmDeficit p K L)
    (lpAmgmDeficit_nonneg hp h0K h0L)
  rw [integral_lpAmgmDeficit_eq hp h0K h0L] at hnn
  have h1 := nonneg_of_mul_nonneg_right hnn (Nat.cast_pos.mpr Module.finrank_pos)
  linarith [nonneg_of_mul_nonneg_right h1 (one_div_pos.mpr (zero_lt_one.trans hp))]

private lemma ae_eq_mul_of_rpow_one_sub_mul_v1_rpow_eq_vp [Nontrivial E] {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E))
    (heq : volume.real (K : Set E) ^ (1 - p) *
        ((Module.finrank ℝ E : ℝ)⁻¹ *
          ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ p =
      (Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K) :
    ∀ᵐ u ∂lpSurfaceAreaMeasure 1 K,
      L.innerSupportFun u.1 =
        (((Module.finrank ℝ E : ℝ)⁻¹ *
            ∫ v, L.innerSupportFun v.1 ∂lpSurfaceAreaMeasure 1 K) /
          volume.real (K : Set E)) * K.innerSupportFun u.1 := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hVK_pos : 0 < volume.real (K : Set E) := volumeReal_pos_of_nonempty_interior ⟨0, h0K⟩
  have hLu_nn : ∀ u : sphere (0 : E) 1, 0 ≤ L.innerSupportFun u.1 :=
    fun u ↦ by simpa using L.inner_le_innerSupportFun u.1 h0L
  set m := ((Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ v, L.innerSupportFun v.1 ∂lpSurfaceAreaMeasure 1 K) / volume.real (K : Set E)
  have hm_nn : 0 ≤ m :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) (integral_nonneg hLu_nn)) hVK_pos.le
  have hφ_int : ∫ u, lpAmgmDeficit p K L u ∂lpSurfaceAreaMeasure 1 K = 0 := by
    rw [integral_lpAmgmDeficit_eq hp h0K h0L, heq, sub_self, mul_zero, mul_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (lpAmgmDeficit_nonneg hp h0K h0L))
      (integrable_of_continuous_sphere
        (continuous_lpAmgmDeficit (zero_lt_one.trans hp) K L h0K))).mp hφ_int] with u hu
  have hu_eq : m ^ (p - 1) * L.innerSupportFun u.1 =
      (1 / p) * (L.innerSupportFun u.1 ^ p * K.innerSupportFun u.1 ^ (1 - p)) +
        (1 - 1 / p) * (m ^ p * K.innerSupportFun u.1) := by
    have : lpAmgmDeficit p K L u = 0 := hu; dsimp [lpAmgmDeficit] at this; linarith
  exact (weighted_amgm_lp_pointwise_eq_iff hp (innerSupportFun_pos_of_zero_mem_int K h0K u)
    (hLu_nn u) hm_nn).mp hu_eq

private lemma classical_minkowski_rpow_le [Nontrivial E] (K L : ConvexBody E)
    (h0K : (0 : E) ∈ interior (K : Set E)) :
    volume.real (K : Set E) ^ (1 - 1 / (Module.finrank ℝ E : ℝ)) *
        volume.real (L : Set E) ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hVK_pos : 0 < volume.real (K : Set E) := volumeReal_pos_of_nonempty_interior ⟨0, h0K⟩
  have hVL_nn : 0 ≤ volume.real (L : Set E) := measureReal_nonneg
  set V1 := (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K
  have hcls : volume.real (K : Set E) ^ (n - 1) * volume.real (L : Set E) ≤ V1 ^ n :=
    classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one K L h0K
  have hV1_nn : 0 ≤ V1 := by
    obtain ⟨_, hc_pos, hV1_eq, _, _⟩ := euclidean_transport_quermass_identities K L h0K
    change 0 ≤ (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K
    rw [hV1_eq]; exact mul_nonneg hc_pos.le (ConvexBody.mixedQuermassintegral_nonneg 0 _ _)
  have hrpow := rpow_le_rpow (mul_nonneg (pow_nonneg hVK_pos.le _) hVL_nn) hcls
    (one_div_nonneg.mpr hn_pos.le)
  have hexp : ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn_pos.ne']
  rwa [mul_rpow (pow_nonneg hVK_pos.le _) hVL_nn, ← rpow_natCast, ← rpow_natCast V1,
    ← rpow_mul hVK_pos.le, ← rpow_mul hV1_nn, hexp, mul_one_div_cancel hn_pos.ne',
    rpow_one] at hrpow

private lemma rpow_vol_le_rpow_one_sub_mul_v1_rpow [Nontrivial E] {p : ℝ} (hp0 : 0 < p)
    (K L : ConvexBody E) (h0K : (0 : E) ∈ interior (K : Set E)) :
    volume.real (K : Set E) ^ (1 - p / (Module.finrank ℝ E : ℝ)) *
        volume.real (L : Set E) ^ (p / (Module.finrank ℝ E : ℝ)) ≤
      volume.real (K : Set E) ^ (1 - p) *
        ((Module.finrank ℝ E : ℝ)⁻¹ *
          ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ p := by
  set n := Module.finrank ℝ E
  set VK := volume.real (K : Set E); set VL := volume.real (L : Set E)
  have hVK_pos : 0 < VK := volumeReal_pos_of_nonempty_interior ⟨0, h0K⟩
  have hVL_nn : 0 ≤ VL := measureReal_nonneg
  have hcls_p := rpow_le_rpow
    (mul_nonneg (rpow_nonneg hVK_pos.le _) (rpow_nonneg hVL_nn _))
    (classical_minkowski_rpow_le K L h0K) hp0.le
  rw [mul_rpow (rpow_nonneg hVK_pos.le _) (rpow_nonneg hVL_nn _), ← rpow_mul hVK_pos.le,
    ← rpow_mul hVL_nn, show (1 - 1 / (n : ℝ)) * p = p - p / (n : ℝ) by ring,
    show 1 / (n : ℝ) * p = p / (n : ℝ) by ring] at hcls_p
  have hm := mul_le_mul_of_nonneg_left hcls_p (rpow_pos_of_pos hVK_pos (1 - p)).le
  rwa [← mul_assoc, ← rpow_add hVK_pos,
    show 1 - p + (p - p / (n : ℝ)) = 1 - p / (n : ℝ) by ring] at hm

/-- **Lutwak's $L_p$ Minkowski First Inequality (Normalized Exponent Form, $1 < p$)**:
for `1 < p` and convex bodies `K, L : ConvexBody E` with `0 ∈ interior (K : Set E)` and `0 ∈ L`,
$$\mathrm{vol}(K)^{1 - p/n}\, \mathrm{vol}(L)^{p/n}
  \le \frac{1}{n} \int_{S_E} h_L(u)^p \, dS_p(K, u),
  \qquad n = \dim_{\mathbb{R}} E.$$ -/
theorem lpMinkowski_first_inequality_rpow [Nontrivial E] {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E)) :
    volume.real (K : Set E) ^ (1 - p / (Module.finrank ℝ E : ℝ)) *
        volume.real (L : Set E) ^ (p / (Module.finrank ℝ E : ℝ)) ≤
      (Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K :=
  (rpow_vol_le_rpow_one_sub_mul_v1_rpow (zero_lt_one.trans hp) K L h0K).trans
    (rpow_one_sub_mul_v1_rpow_le_vp hp h0K h0L)

/-- **Lutwak's $L_p$ Minkowski First Inequality ($n$-th Power Form, $1 < p$)**:
for `1 < p` and convex bodies `K, L : ConvexBody E` with `0 ∈ interior (K : Set E)` and `0 ∈ L`,
$$\mathrm{vol}(K)^{n - p}\, \mathrm{vol}(L)^p
  \le \left(\frac{1}{n} \int_{S_E} h_L(u)^p \, dS_p(K, u)\right)^n,
  \qquad n = \dim_{\mathbb{R}} E.$$ -/
theorem lpMinkowski_first_inequality [Nontrivial E] {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E)) :
    volume.real (K : Set E) ^ ((Module.finrank ℝ E : ℝ) - p) *
        volume.real (L : Set E) ^ p ≤
      ((Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K) ^ Module.finrank ℝ E := by
  rw [← rpow_vol_pow_finrank_eq p K L h0K]
  exact pow_le_pow_left₀
    (mul_nonneg (rpow_nonneg measureReal_nonneg _) (rpow_nonneg measureReal_nonneg _))
    (lpMinkowski_first_inequality_rpow hp h0K h0L) _

/-- **Equality Characterization in Lutwak's $L_p$ Minkowski First Inequality (Normalized Form)**:
for `1 < p` and convex bodies `K, L : ConvexBody E` with `0 ∈ interior (K : Set E)`, `0 ∈ L`,
and nonempty `interior (L : Set E)`, equality holds in `lpMinkowski_first_inequality_rpow` iff
`L = c • K` for some `c > 0`. -/
theorem lpMinkowski_first_inequality_rpow_eq_iff [Nontrivial E] {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E))
    (hL_int : (interior (L : Set E)).Nonempty) :
    volume.real (K : Set E) ^ (1 - p / (Module.finrank ℝ E : ℝ)) *
        volume.real (L : Set E) ^ (p / (Module.finrank ℝ E : ℝ)) =
      (Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K ↔
      ∃ c : ℝ, 0 < c ∧ L = c • K := by
  set n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp0 : 0 < p := zero_lt_one.trans hp
  set VK := volume.real (K : Set E); set VL := volume.real (L : Set E)
  have hVK_pos : 0 < VK := volumeReal_pos_of_nonempty_interior ⟨0, h0K⟩
  constructor
  · intro heq
    have hVL_pos : 0 < VL := volumeReal_pos_of_nonempty_interior hL_int
    set V1 := (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K
    set Vp := (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K
    have hstep1 := rpow_vol_le_rpow_one_sub_mul_v1_rpow hp0 K L h0K
    have hstep2 := rpow_one_sub_mul_v1_rpow_le_vp hp h0K h0L
    have heq1 : VK ^ (1 - p / (n : ℝ)) * VL ^ (p / (n : ℝ)) = VK ^ (1 - p) * V1 ^ p :=
      le_antisymm hstep1 (heq ▸ hstep2)
    have heq2 : VK ^ (1 - p) * V1 ^ p = Vp := le_antisymm hstep2 (heq1 ▸ heq.ge)
    have hV1_nn : 0 ≤ V1 := (mul_nonneg (rpow_nonneg hVK_pos.le _)
      (rpow_nonneg hVL_pos.le _)).trans (classical_minkowski_rpow_le K L h0K)
    have hcls_eq_rpow : VK ^ (1 - 1 / (n : ℝ)) * VL ^ (1 / (n : ℝ)) = V1 := by
      have hmul : VK ^ (p - 1) * (VK ^ (1 - p / (n : ℝ)) * VL ^ (p / (n : ℝ))) =
          VK ^ (p - 1) * (VK ^ (1 - p) * V1 ^ p) := congrArg ((VK ^ (p - 1)) * ·) heq1
      rw [← mul_assoc, ← rpow_add hVK_pos,
        show p - 1 + (1 - p / (n : ℝ)) = (1 - 1 / (n : ℝ)) * p by ring,
        ← mul_assoc, ← rpow_add hVK_pos, show p - 1 + (1 - p) = 0 by ring, rpow_zero, one_mul,
        rpow_mul hVK_pos.le, show VL ^ (p / (n : ℝ)) = (VL ^ (1 / (n : ℝ))) ^ p by
          rw [← rpow_mul hVL_pos.le, one_div_mul_eq_div],
        ← mul_rpow (rpow_nonneg hVK_pos.le _) (rpow_nonneg hVL_pos.le _)] at hmul
      have hr : ((VK ^ (1 - 1 / (n : ℝ)) * VL ^ (1 / (n : ℝ))) ^ p) ^ (1 / p) =
          (V1 ^ p) ^ (1 / p) := congrArg (· ^ (1 / p)) hmul
      rwa [← rpow_mul (mul_nonneg (rpow_nonneg hVK_pos.le _) (rpow_nonneg hVL_pos.le _)),
        ← rpow_mul hV1_nn, mul_one_div_cancel hp0.ne', rpow_one, rpow_one] at hr
    have hcls_eq : VK ^ (n - 1) * VL = V1 ^ n := by
      have hpow : (VK ^ (1 - 1 / (n : ℝ)) * VL ^ (1 / (n : ℝ))) ^ n = V1 ^ n :=
        congrArg (· ^ n) hcls_eq_rpow
      have hexp : (1 - 1 / (n : ℝ)) * (n : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub Module.finrank_pos, Nat.cast_one]
        have hn_ne' : (Module.finrank ℝ E : ℝ) ≠ 0 := hn_pos.ne'
        dsimp [n]; field_simp [hn_ne']
      rwa [mul_pow, ← rpow_natCast, ← rpow_natCast (VL ^ _), ← rpow_mul hVK_pos.le,
        ← rpow_mul hVL_pos.le, hexp, rpow_natCast, one_div_mul_cancel hn_pos.ne', rpow_one] at hpow
    obtain ⟨c, x₀, hc_pos, hL_hom⟩ := ConvexBody.isHomotheticSet_coe_iff.mp
      ((classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one_eq_iff h0K hL_int).mp
        hcls_eq).symm
    set m := V1 / VK
    have hae_m : ∀ᵐ u ∂lpSurfaceAreaMeasure 1 K,
        L.innerSupportFun u.1 = m * K.innerSupportFun u.1 :=
      ae_eq_mul_of_rpow_one_sub_mul_v1_rpow_eq_vp hp h0K h0L heq2
    have hae_inner : ∀ᵐ u ∂lpSurfaceAreaMeasure 1 K,
        ⟪x₀, u.1⟫ = (m - c) * K.innerSupportFun u.1 := by
      filter_upwards [hae_m] with u hu
      have hLu : L.innerSupportFun u.1 = ⟪x₀, u.1⟫ + c * K.innerSupportFun u.1 := by
        rw [hL_hom, ConvexBody.innerSupportFun_vadd, ConvexBody.innerSupportFun_smul hc_pos.le]
      linarith
    have hint_x₀ : ∫ u : sphere (0 : E) 1, ⟪x₀, u.1⟫ ∂lpSurfaceAreaMeasure 1 K = 0 := by
      simpa [innerSL_apply_apply] using (innerSL ℝ x₀).integral_comp_comm
        (integrable_of_continuous_sphere (μ := lpSurfaceAreaMeasure 1 K) continuous_subtype_val)
    have hmc_eq : (m - c) * ((n : ℝ) * VK) = 0 := by
      rw [← integral_innerSupportFun_lpSurfaceAreaMeasure_one K h0K, ← integral_const_mul,
        ← integral_congr_ae hae_inner, hint_x₀]
    have hmc : m = c := sub_eq_zero.mp <|
      (mul_eq_zero.mp hmc_eq).resolve_right (mul_pos hn_pos hVK_pos).ne'
    have hae_orth : ∀ᵐ u ∂lpSurfaceAreaMeasure 1 K, ⟪x₀, u.1⟫ = 0 := by
      filter_upwards [hae_inner] with u hu; rw [hu, hmc, sub_self, zero_mul]
    have hx₀ : x₀ = 0 := by
      by_contra hx₀_ne
      let v : sphere (0 : E) 1 := ⟨‖x₀‖⁻¹ • x₀, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀_ne)]⟩
      have hsub : {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} ⊆
          {u : sphere (0 : E) 1 | ⟪x₀, u.1⟫ ≠ 0} := fun u hu h0 ↦ hu <| by
        change ⟪u.1, ‖x₀‖⁻¹ • x₀⟫ = 0
        rw [real_inner_smul_right, real_inner_comm x₀ u.1, h0, mul_zero]
      exact lpSurfaceAreaMeasure_inner_ne_zero_ne_zero 1 h0K v
        (measure_mono_null hsub (by simpa [ae_iff] using hae_orth))
    exact ⟨c, hc_pos, by rw [hL_hom, hx₀, zero_vadd]⟩
  · rintro ⟨c, hc_pos, rfl⟩
    have hVL_eq : VL = c ^ (n : ℝ) * VK := by
      change volume.real ((c • K : ConvexBody E) : Set E) = c ^ (n : ℝ) * VK
      rw [ConvexBody.coe_smul, volumeReal_smul_set hc_pos.le, rpow_natCast]
    have hint_eq : (n : ℝ)⁻¹ * ∫ u, (c • K).innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K =
        c ^ p * VK := by
      have hsupp : (fun u : sphere (0 : E) 1 ↦ (c • K).innerSupportFun u.1 ^ p) =
          fun u ↦ c ^ p * K.innerSupportFun u.1 ^ p := funext fun u ↦ by
        rw [ConvexBody.innerSupportFun_smul hc_pos.le,
          mul_rpow hc_pos.le (innerSupportFun_pos_of_zero_mem_int K h0K u).le]
      rw [hsupp, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹ (c ^ p), mul_assoc,
        inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self p K h0K]
    rw [hVL_eq, hint_eq, mul_rpow (rpow_nonneg hc_pos.le _) hVK_pos.le,
      ← rpow_mul hc_pos.le, mul_div_cancel₀ _ hn_pos.ne',
      show VK ^ (1 - p / (n : ℝ)) * (c ^ p * VK ^ (p / (n : ℝ))) =
        c ^ p * (VK ^ (1 - p / (n : ℝ)) * VK ^ (p / (n : ℝ))) by ring,
      ← rpow_add hVK_pos, sub_add_cancel, rpow_one]

/-- **Equality Characterization in Lutwak's $L_p$ Minkowski First Inequality ($n$-th Power Form)**:
for `1 < p` and convex bodies `K, L : ConvexBody E` with `0 ∈ interior (K : Set E)`, `0 ∈ L`,
and nonempty `interior (L : Set E)`, equality holds in `lpMinkowski_first_inequality` iff
`L = c • K` for some `c > 0`. -/
theorem lpMinkowski_first_inequality_eq_iff [Nontrivial E] {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ (L : Set E))
    (hL_int : (interior (L : Set E)).Nonempty) :
    volume.real (K : Set E) ^ ((Module.finrank ℝ E : ℝ) - p) *
        volume.real (L : Set E) ^ p =
      ((Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K) ^ Module.finrank ℝ E ↔
      ∃ c : ℝ, 0 < c ∧ L = c • K := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hVp_nn : 0 ≤ (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (integral_nonneg fun u ↦ rpow_nonneg (by simpa using L.inner_le_innerSupportFun u.1 h0L) p)
  rw [← rpow_vol_pow_finrank_eq p K L h0K, pow_left_inj₀
    (mul_nonneg (rpow_nonneg measureReal_nonneg _) (rpow_nonneg measureReal_nonneg _))
    hVp_nn Module.finrank_pos.ne']
  exact lpMinkowski_first_inequality_rpow_eq_iff hp h0K h0L hL_int

end GeneralSpace

end LpMinkowskiFirst

/-! ### Section 4: Uniqueness theorems for `lpSurfaceAreaMeasure p` ($1 < p$) -/

section LpSurfaceAreaUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Lutwak's Uniqueness Theorem for $L_p$ Surface Area Measures**:
if `1 < p`, `p ≠ dim_ℝ E`, and two convex bodies `K, L : ConvexBody E` containing `0` in their
interiors satisfy `lpSurfaceAreaMeasure p K = lpSurfaceAreaMeasure p L`, then `K = L`. -/
theorem eq_of_lpSurfaceAreaMeasure_eq [Nontrivial E] {p : ℝ} (hp : 1 < p)
    (hpn : p ≠ (Module.finrank ℝ E : ℝ)) {K L : ConvexBody E}
    (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ interior (L : Set E))
    (heq : lpSurfaceAreaMeasure p K = lpSurfaceAreaMeasure p L) :
    K = L := by
  set n := Module.finrank ℝ E
  have hn_ne : n ≠ 0 := Module.finrank_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set VK := volume.real (K : Set E); set VL := volume.real (L : Set E)
  have hVK_pos : 0 < VK := volumeReal_pos_of_nonempty_interior ⟨0, h0K⟩
  have hVL_pos : 0 < VL := volumeReal_pos_of_nonempty_interior ⟨0, h0L⟩
  have hineq1 : VK ^ (1 - p / (n : ℝ)) * VL ^ (p / (n : ℝ)) ≤ VL := by
    have h := lpMinkowski_first_inequality_rpow hp h0K (interior_subset h0L)
    rwa [heq, inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self p L h0L] at h
  have hineq2 : VL ^ (1 - p / (n : ℝ)) * VK ^ (p / (n : ℝ)) ≤ VK := by
    have h := lpMinkowski_first_inequality_rpow hp h0L (interior_subset h0K)
    rwa [← heq, inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self p K h0K] at h
  have hVK_le : VK ^ (1 - p / (n : ℝ)) ≤ VL ^ (1 - p / (n : ℝ)) :=
    le_of_mul_le_mul_right (hineq1.trans_eq (by rw [← rpow_add hVL_pos, sub_add_cancel, rpow_one]))
      (rpow_pos_of_pos hVL_pos _)
  have hVL_le : VL ^ (1 - p / (n : ℝ)) ≤ VK ^ (1 - p / (n : ℝ)) :=
    le_of_mul_le_mul_right (hineq2.trans_eq (by rw [← rpow_add hVK_pos, sub_add_cancel, rpow_one]))
      (rpow_pos_of_pos hVK_pos _)
  have hrpow_eq : VK ^ (1 - p / (n : ℝ)) = VL ^ (1 - p / (n : ℝ)) := le_antisymm hVK_le hVL_le
  have hexp_ne : 1 - p / (n : ℝ) ≠ 0 := fun h0 ↦
    hpn ((div_eq_one_iff_eq hn_pos.ne').mp (by linarith))
  have hvol_eq : VK = VL := by
    have hr : (VK ^ (1 - p / (n : ℝ))) ^ (1 - p / (n : ℝ))⁻¹ =
        (VL ^ (1 - p / (n : ℝ))) ^ (1 - p / (n : ℝ))⁻¹ :=
      congrArg (· ^ (1 - p / (n : ℝ))⁻¹) hrpow_eq
    rwa [← rpow_mul hVK_pos.le, ← rpow_mul hVL_pos.le, mul_inv_cancel₀ hexp_ne,
      rpow_one, rpow_one] at hr
  have hmink_eq : VK ^ (1 - p / (n : ℝ)) * VL ^ (p / (n : ℝ)) =
      (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ^ p ∂lpSurfaceAreaMeasure p K := by
    rw [hvol_eq, ← rpow_add hVL_pos, sub_add_cancel, rpow_one, heq,
      inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self p L h0L]
  obtain ⟨c, hc_pos, hL_eq⟩ := (lpMinkowski_first_inequality_rpow_eq_iff hp h0K
    (interior_subset h0L) ⟨0, h0L⟩).mp hmink_eq
  have hc_pow : c ^ n = 1 := by
    have hV : VL = c ^ n * VK := by
      change volume.real (L : Set E) = c ^ n * VK
      rw [hL_eq, ConvexBody.coe_smul, volumeReal_smul_set hc_pos.le]
    nlinarith [hvol_eq, hVK_pos]
  have hc1 : c = 1 := (pow_left_inj₀ hc_pos.le zero_le_one hn_ne).mp (by simpa using hc_pow)
  rw [hL_eq, hc1, one_smul]

/-- **Critical-Exponent Dilation Rigidity for $S_n(K, \cdot)$ ($\dim_{\mathbb{R}} E > 1$)**:
when `1 < dim_ℝ E` and `0 ∈ interior K`, `0 ∈ interior L`, equality
`lpSurfaceAreaMeasure (dim_ℝ E) K = lpSurfaceAreaMeasure (dim_ℝ E) L` implies `L = c • K` for some
`c > 0`. -/
theorem exists_pos_smul_eq_of_lpSurfaceAreaMeasure_finrank_eq
    (hdim : 1 < Module.finrank ℝ E) {K L : ConvexBody E}
    (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ interior (L : Set E))
    (heq : lpSurfaceAreaMeasure (Module.finrank ℝ E : ℝ) K =
      lpSurfaceAreaMeasure (Module.finrank ℝ E : ℝ) L) :
    ∃ c : ℝ, 0 < c ∧ L = c • K := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.zero_lt_of_lt hdim)
  set n := Module.finrank ℝ E
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hdim
  have hn_ne : (n : ℝ) ≠ 0 := (zero_lt_one.trans hn1).ne'
  refine (lpMinkowski_first_inequality_rpow_eq_iff hn1 h0K (interior_subset h0L) ⟨0, h0L⟩).mp ?_
  rw [div_self hn_ne, sub_self, rpow_zero, one_mul, rpow_one, heq,
    inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self (n : ℝ) L h0L]

/-- **Exact Characterization of Equality of Critical-Exponent $L_n$ Surface Area Measures**:
when `1 < dim_ℝ E` and `0 ∈ interior K`, `0 ∈ interior L`, equality
`lpSurfaceAreaMeasure (dim_ℝ E) K = lpSurfaceAreaMeasure (dim_ℝ E) L` holds iff `L = c • K` for
some `c > 0`. -/
theorem lpSurfaceAreaMeasure_finrank_eq_iff (hdim : 1 < Module.finrank ℝ E)
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E))
    (h0L : (0 : E) ∈ interior (L : Set E)) :
    lpSurfaceAreaMeasure (Module.finrank ℝ E : ℝ) K =
        lpSurfaceAreaMeasure (Module.finrank ℝ E : ℝ) L ↔
      ∃ c : ℝ, 0 < c ∧ L = c • K := by
  refine ⟨exists_pos_smul_eq_of_lpSurfaceAreaMeasure_finrank_eq hdim h0K h0L, ?_⟩
  rintro ⟨c, hc, rfl⟩
  rw [lpSurfaceAreaMeasure_smul _ K hc, sub_self, rpow_zero, ENNReal.ofReal_one, one_smul]

end LpSurfaceAreaUniqueness

/-! ### Section 5: Concrete planar witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

private lemma zero_mem_interior_unitBall_finTwo :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (ConvexBody.unitBall 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [ConvexBody.coe_unitBall, interior_closedBall _ one_ne_zero]; exact mem_ball_self zero_lt_one

/-- For every exponent `p : ℝ`, the $L_p$ surface area measure of `ConvexBody.unitBall 2` in
`EuclideanSpace ℝ (Fin 2)` equals `(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere`. -/
@[simp]
theorem lpSurfaceAreaMeasure_unitBall_finTwo (p : ℝ) :
    lpSurfaceAreaMeasure p (ConvexBody.unitBall 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  rw [lpSurfaceAreaMeasure_eq_withDensity_one p _ zero_mem_interior_unitBall_finTwo,
    lpSurfaceAreaMeasure_one_eq_areaMeasure (by decide : 1 ≤ 2) _ zero_mem_interior_unitBall_finTwo,
    ConvexBody.areaMeasure_unitBall (by decide : 1 ≤ 2)]
  have h1 : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ENNReal.ofReal ((ConvexBody.unitBall 2).innerSupportFun u.1 ^ (1 - p))) = 1 :=
    funext fun u ↦ by
      rw [Pi.one_apply, ConvexBody.innerSupportFun_unitBall, norm_eq_of_mem_sphere u, one_rpow,
        ENNReal.ofReal_one]
  rw [h1, withDensity_one]

/-- **Critical-Exponent Non-Uniqueness Witness (`p = n = 2`)**:
in `EuclideanSpace ℝ (Fin 2)`, the unit disk `B = ConvexBody.unitBall 2` and `(2 : ℝ) • B` satisfy
`lpSurfaceAreaMeasure 2 B = lpSurfaceAreaMeasure 2 (2 • B)` while `B ≠ (2 : ℝ) • B`, showing
`p ≠ dim_ℝ E` is sharp in `eq_of_lpSurfaceAreaMeasure_eq`. -/
theorem lpSurfaceAreaMeasure_two_smul_closedBall_finTwo :
    lpSurfaceAreaMeasure 2 (ConvexBody.unitBall 2) =
      lpSurfaceAreaMeasure 2 ((2 : ℝ) • ConvexBody.unitBall 2) ∧
    ConvexBody.unitBall 2 ≠ (2 : ℝ) • ConvexBody.unitBall 2 := by
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [lpSurfaceAreaMeasure_smul 2 _ two_pos, finrank_euclideanSpace_fin, Nat.cast_ofNat,
      sub_self, rpow_zero, ENNReal.ofReal_one, one_smul]
  · have h : (ConvexBody.unitBall 2).innerSupportFun (EuclideanSpace.single 0 1) =
        ((2 : ℝ) • ConvexBody.unitBall 2).innerSupportFun (EuclideanSpace.single 0 1) :=
      congrArg (fun M : ConvexBody (EuclideanSpace ℝ (Fin 2)) ↦
        M.innerSupportFun (EuclideanSpace.single 0 1)) heq
    rw [ConvexBody.innerSupportFun_smul two_pos.le, ConvexBody.innerSupportFun_unitBall,
      PiLp.norm_single, norm_one] at h
    norm_num at h

/-- **Strict Inequality Witness for Non-Zero Translates (`p = 2` on `EuclideanSpace ℝ (Fin 2)`)**:
for `x₀ = (1/2, 0)`, `K = ConvexBody.unitBall 2`, and `L = x₀ +ᵥ K`, we have `‖x₀‖ = 1 / 2`,
`0 ∈ interior L`, and `IsHomotheticSet K L` (so classical `p = 1` Minkowski equality holds),
whereas Lutwak's $L_2$ Minkowski first inequality is strict. -/
theorem lpMinkowski_first_inequality_strict_vadd_closedBall_finTwo :
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.unitBall 2
    let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := x₀ +ᵥ K
    ‖x₀‖ = 1 / 2 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsHomotheticSet (K : Set (EuclideanSpace ℝ (Fin 2)))
        (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) ^
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 2) *
        volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) ^ (2 : ℝ) <
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ *
        ∫ u, L.innerSupportFun u.1 ^ (2 : ℝ) ∂lpSurfaceAreaMeasure 2 K) ^
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.unitBall 2
  let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := x₀ +ᵥ K
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by simp [x₀, PiLp.norm_single]
  have h0L_int :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ConvexBody.coe_vadd, ConvexBody.coe_unitBall, interior_vadd,
      interior_closedBall _ one_ne_zero, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_zero,
      mem_ball_zero_iff, norm_neg, hx₀_norm]
    norm_num
  have hhom : IsHomotheticSet (K : Set (EuclideanSpace ℝ (Fin 2)))
      (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ConvexBody.coe_vadd]; exact (isTranslateSet_vadd _ x₀).isHomotheticSet
  refine ⟨hx₀_norm, h0L_int, hhom, lt_of_le_of_ne ?_ ?_⟩
  · exact lpMinkowski_first_inequality one_lt_two zero_mem_interior_unitBall_finTwo
      (interior_subset h0L_int)
  · intro heq
    obtain ⟨c, hc_pos, hLc⟩ := (lpMinkowski_first_inequality_eq_iff one_lt_two
      zero_mem_interior_unitBall_finTwo (interior_subset h0L_int) ⟨0, h0L_int⟩).mp heq
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hinner : ⟪x₀, e₀⟫ = 1 / 2 := by simp [x₀, e₀, EuclideanSpace.inner_single_left]
    have hpos : L.innerSupportFun e₀ = (c • K).innerSupportFun e₀ :=
      congrArg (fun M : ConvexBody (EuclideanSpace ℝ (Fin 2)) ↦ M.innerSupportFun e₀) hLc
    have hneg : L.innerSupportFun (-e₀) = (c • K).innerSupportFun (-e₀) :=
      congrArg (fun M : ConvexBody (EuclideanSpace ℝ (Fin 2)) ↦ M.innerSupportFun (-e₀)) hLc
    dsimp only [L, K] at hpos hneg
    rw [ConvexBody.innerSupportFun_vadd, ConvexBody.innerSupportFun_smul hc_pos.le,
      ConvexBody.innerSupportFun_unitBall, he₀_norm, hinner] at hpos
    rw [ConvexBody.innerSupportFun_vadd, ConvexBody.innerSupportFun_smul hc_pos.le,
      ConvexBody.innerSupportFun_unitBall, norm_neg, he₀_norm, inner_neg_right, hinner] at hneg
    linarith

end PlanarWitnesses

end Convex


end
