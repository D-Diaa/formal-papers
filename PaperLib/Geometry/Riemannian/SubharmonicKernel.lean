/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.Riemannian.ComparisonFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Test Potentials for the Schoen–Yau Mean Value Inequality

This module establishes continuity of the constant-curvature model-space ball volume
`R ↦ modelBallVolume n k R` and constructs the 1D $C^2$ radial cutoff test potential `φ` and
associated differential source `rhs` used in Schoen–Yau's proof of the mean value inequality for
subharmonic functions on normal geodesic balls with radial sectional curvature bounded above by `k`.

## Main declarations

* `RiemannianGeometry.curvatureSine_eq_modelSine`: identifies `TauCeti.curvatureSine` with
  `TauCeti.Manifold.modelSine`.
* `RiemannianGeometry.continuous_modelBallRadius`,
  `RiemannianGeometry.continuous_modelBallVolume`: continuity of `modelBallRadius k` and
  `modelBallVolume n k` on `ℝ`.
* `RiemannianGeometry.exists_subharmonicRadialPotential`: existence of a `C²` compactly supported
  radial cutoff potential `φ` (`u ↦ φ(u)`, affine near `0`) and continuous balancing source `rhs`
  satisfying the Schoen–Yau ODE `(φ ∘ sq)'' + (n - 1) C_k (φ ∘ sq)' = rhs` and sharp integral/bound
  estimates at scale `ε → 0⁺`.
-/

public section

open Filter Function MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Model-space volume continuity -/

/-- `TauCeti.curvatureSine` coincides identically with `TauCeti.Manifold.modelSine`. -/
theorem curvatureSine_eq_modelSine (k t : ℝ) : curvatureSine k t = modelSine k t := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [curvatureSine_of_neg hk, modelSine_of_neg hk]
  · simp
  · rw [curvatureSine_of_pos hk, modelSine_of_pos hk]

/-- `TauCeti.Manifold.modelBallRadius k` is continuous on `ℝ`. -/
theorem continuous_modelBallRadius (k : ℝ) : Continuous (modelBallRadius k) := by
  have hrad : modelBallRadius k =
      if 0 < k then fun R ↦ min (max 0 R) (Real.pi / Real.sqrt k)
      else fun R ↦ max 0 R := by
    ext R
    rw [modelBallRadius_def]
    split_ifs <;> rfl
  rw [hrad]
  split_ifs
  · exact (continuous_const.max continuous_id).min continuous_const
  · exact continuous_const.max continuous_id

/-- `R ↦ TauCeti.Manifold.modelBallVolume n k R` is continuous on `ℝ` for every `k : ℝ`. -/
theorem continuous_modelBallVolume (n : ℕ) (k : ℝ) :
    Continuous (fun R ↦ modelBallVolume n k R) := by
  have hfun : (fun R ↦ modelBallVolume n k R) =
      fun R ↦ unitSphereVolume n *
        ∫ r in (0 : ℝ)..(modelBallRadius k R), (modelSine k r) ^ (n - 1) := by
    ext R
    exact modelBallVolume_def n k R
  rw [hfun]
  exact continuous_const.mul <|
    (intervalIntegral.continuous_primitive (fun a b ↦
      ((continuous_modelSine k).pow (n - 1)).intervalIntegrable a b) 0).comp
      (continuous_modelBallRadius k)

/-! ### 2. Piecewise-linear ramps, inner core, and tail bump -/

private def syRamp (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

private lemma syRamp_nonneg (a b t : ℝ) : 0 ≤ syRamp a b t := le_max_left _ _

private lemma syRamp_le_one (a b t : ℝ) : syRamp a b t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma continuous_syRamp (a b : ℝ) : Continuous (syRamp a b) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

private lemma syRamp_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : syRamp a b t = 0 := by
  unfold syRamp
  have hle : (t - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private lemma syRamp_eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : syRamp a b t = 1 := by
  unfold syRamp
  have hge : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  rw [min_eq_left hge, max_eq_right zero_le_one]

private def syCoeff (n : ℕ) (k ε : ℝ) : ℝ := (2 * ε * curvatureSine k ε ^ (n - 1))⁻¹

private lemma syCoeff_pos {n : ℕ} {k ε : ℝ} (hε : 0 < ε)
    (hdom : 0 < k → ε < Real.pi / Real.sqrt k) : 0 < syCoeff n k ε := by
  unfold syCoeff
  exact inv_pos.mpr (mul_pos (mul_pos two_pos hε) (pow_pos (curvatureSine_pos hε hdom) _))

private def syCore (n : ℕ) (k c t : ℝ) : ℝ :=
  -2 * c - 2 * c * ((n : ℝ) - 1) * (if t = 0 then 1 else t * curvatureCotangent k t)

private lemma syCore_zero (n : ℕ) (k c : ℝ) : syCore n k c 0 = -2 * (n : ℝ) * c := by
  simp only [syCore, ↓reduceIte, mul_one]
  ring

private lemma syCore_pos_arg {n : ℕ} {k c t : ℝ} (ht : t ≠ 0) :
    syCore n k c t = -2 * c - 2 * c * ((n : ℝ) - 1) * (t * curvatureCotangent k t) := by
  simp [syCore, ht]

private lemma syCore_nonpos {n : ℕ} (hn : 1 ≤ n) {k c t : ℝ} (hc : 0 < c)
    (ht0 : 0 ≤ t) (ht_dom : 0 < k → t < Real.pi / (2 * Real.sqrt k)) :
    syCore n k c t ≤ 0 := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hterm : 0 ≤ (if t = 0 then 1 else t * curvatureCotangent k t) := by
    split_ifs with ht
    · exact zero_le_one
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      exact mul_nonneg htpos.le (curvatureCotangent_pos htpos ht_dom).le
  unfold syCore
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos two_pos hc).le) hterm,
    mul_nonneg (mul_pos two_pos hc).le hn1]

private lemma syCore_neg {n : ℕ} (hn : 1 ≤ n) {k c t : ℝ} (hc : 0 < c)
    (ht0 : 0 ≤ t) (ht_dom : 0 < k → t < Real.pi / (2 * Real.sqrt k)) :
    syCore n k c t < 0 := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hterm : 0 ≤ (if t = 0 then 1 else t * curvatureCotangent k t) := by
    split_ifs with ht
    · exact zero_le_one
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      exact mul_nonneg htpos.le (curvatureCotangent_pos htpos ht_dom).le
  unfold syCore
  nlinarith [mul_nonneg (mul_pos two_pos hc).le hn1]

private lemma continuousOn_syCore (n : ℕ) (k c ε : ℝ)
    (hdom : 0 < k → ε < Real.pi / Real.sqrt k) :
    ContinuousOn (syCore n k c) (Icc 0 ε) := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then 1 else t * curvatureCotangent k t
  have hg_cont : ContinuousOn g (Icc 0 ε) := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, show g 0 = 1 by simp [g]]
      have htend : Tendsto (fun x ↦ x * curvatureCotangent k x) (𝓝[≠] 0) (𝓝 1) :=
        tendsto_mul_curvatureCotangent_zero k
      rw [Metric.tendsto_nhdsWithin_nhds] at htend
      rw [Metric.tendsto_nhds_nhds]
      intro δ hδ
      obtain ⟨η, hη, hη_imp⟩ := htend δ hδ
      refine ⟨η, hη, fun {x} hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simp [g, hδ]
      · simpa [g, hx0] using hη_imp hx0 hx
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hsine : curvatureSine k t ≠ 0 :=
        (curvatureSine_pos htpos fun hk ↦ ht.2.trans_lt (hdom hk)).ne'
      have hc_at : ContinuousAt (fun x ↦ x * curvatureCotangent k x) t :=
        continuousAt_id.mul (((contDiffOn_curvatureCotangent k).continuousOn.continuousAt
          ((isOpen_ne.preimage (contDiff_curvatureSine k).continuous).mem_nhds hsine)))
      refine (hc_at.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ne.mem_nhds ht0] with x hx
      simp [g, hx]
  exact continuousOn_const.sub (continuousOn_const.mul hg_cont)

private lemma integral_curvatureSine_pow_mul_syCore (n : ℕ) (hn : 1 ≤ n) (k c ε ρ : ℝ)
    (hdom : 0 < k → ε < Real.pi / Real.sqrt k) (hρ0 : 0 ≤ ρ) (hρε : ρ ≤ ε) :
    ∫ t in (0 : ℝ)..ρ, curvatureSine k t ^ (n - 1) * syCore n k c t =
      -2 * c * ρ * curvatureSine k ρ ^ (n - 1) := by
  let F : ℝ → ℝ := fun t ↦ -2 * c * t * curvatureSine k t ^ (n - 1)
  have hF_cont : ContinuousOn F (Icc 0 ρ) :=
    ((continuous_const.mul continuous_id).mul
      ((contDiff_curvatureSine k).continuous.pow (n - 1))).continuousOn
  have hF_deriv : ∀ t ∈ Ioo 0 ρ,
      HasDerivAt F (curvatureSine k t ^ (n - 1) * syCore n k c t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hlt_eps : t < ε := ht.2.trans_le hρε
    have hsine_pos : 0 < curvatureSine k t :=
      curvatureSine_pos ht.1 fun hk ↦ hlt_eps.trans (hdom hk)
    have hpow : HasDerivAt (fun x ↦ curvatureSine k x ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * curvatureSine k t ^ (n - 1 - 1) * curvatureCosine k t) t :=
      (hasDerivAt_curvatureSine k t).pow (n - 1)
    have hlin : HasDerivAt (fun x ↦ -2 * c * x) (-2 * c) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * c)
    have hprod := hlin.mul hpow
    refine hprod.congr_deriv ?_
    rw [syCore_pos_arg ht0, curvatureCotangent_def]
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp
    · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn
      have hpow_eq : curvatureSine k t ^ (n - 1) =
          curvatureSine k t ^ (n - 1 - 1) * curvatureSine k t := by
        conv_lhs => rw [show n - 1 = (n - 1 - 1) + 1 by omega, pow_succ]
      rw [hcast, hpow_eq]
      have hs0 : curvatureSine k t ≠ 0 := hsine_pos.ne'
      field_simp [hs0]
      ring
  have hint : IntervalIntegrable (fun t ↦ curvatureSine k t ^ (n - 1) * syCore n k c t)
      volume 0 ρ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hρ0 ?_
    exact (((contDiff_curvatureSine k).continuous.pow (n - 1)).continuousOn).mul
      ((continuousOn_syCore n k c ε hdom).mono (Icc_subset_Icc_right hρε))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ0 hF_cont hF_deriv hint
  simpa [F] using hftc

private lemma integral_curvatureSine_pow_mul_syCore_eps (n : ℕ) (hn : 1 ≤ n) (k ε : ℝ)
    (hε : 0 < ε) (hdom : 0 < k → ε < Real.pi / Real.sqrt k) :
    ∫ t in (0 : ℝ)..ε, curvatureSine k t ^ (n - 1) * syCore n k (syCoeff n k ε) t = -1 := by
  rw [integral_curvatureSine_pow_mul_syCore n hn k (syCoeff n k ε) ε ε hdom hε.le le_rfl]
  have hs0 : curvatureSine k ε ^ (n - 1) ≠ 0 :=
    (pow_pos (curvatureSine_pos hε hdom) _).ne'
  unfold syCoeff
  field_simp [hε.ne', hs0]

private def syNegPart (n : ℕ) (k ε δ c t : ℝ) : ℝ :=
  (1 - syRamp ε (ε + δ) t) * syCore n k c (max 0 (min t ε))

private lemma continuous_syNegPart (n : ℕ) (k ε δ c : ℝ) (hε : 0 < ε)
    (hdom : 0 < k → ε < Real.pi / Real.sqrt k) : Continuous (syNegPart n k ε δ c) := by
  refine (continuous_const.sub (continuous_syRamp ε (ε + δ))).mul ?_
  have hmaps : MapsTo (fun t : ℝ ↦ max 0 (min t ε)) univ (Icc 0 ε) := fun t _ ↦
    ⟨le_max_left _ _, max_le hε.le (min_le_right _ _)⟩
  have hc : ContinuousOn (fun t : ℝ ↦ syCore n k c (max 0 (min t ε))) univ :=
    (continuousOn_syCore n k c ε hdom).comp
      (continuous_const.max (continuous_id.min continuous_const)).continuousOn hmaps
  exact continuousOn_univ.mp hc

private lemma syNegPart_eq_core {n : ℕ} {k ε δ c t : ℝ} (hδ : 0 < δ) (ht0 : 0 ≤ t) (htε : t ≤ ε) :
    syNegPart n k ε δ c t = syCore n k c t := by
  unfold syNegPart
  rw [syRamp_eq_zero (lt_add_of_pos_right ε hδ) htε, sub_zero, one_mul, min_eq_left htε,
    max_eq_right ht0]

private lemma syNegPart_eq_ramp_core {n : ℕ} {k ε δ c t : ℝ} (hε : 0 < ε) (htε : ε ≤ t) :
    syNegPart n k ε δ c t = (1 - syRamp ε (ε + δ) t) * syCore n k c ε := by
  unfold syNegPart
  rw [min_eq_right htε, max_eq_right hε.le]

private lemma syNegPart_eq_zero {n : ℕ} {k ε δ c t : ℝ} (hδ : 0 < δ) (ht : ε + δ ≤ t) :
    syNegPart n k ε δ c t = 0 := by
  unfold syNegPart
  rw [syRamp_eq_one (lt_add_of_pos_right ε hδ) ht, sub_self, zero_mul]

private lemma syNegPart_nonpos {n : ℕ} (hn : 1 ≤ n) {k ε δ c t : ℝ} (hc : 0 < c)
    (hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k)) :
    syNegPart n k ε δ c t ≤ 0 := by
  unfold syNegPart
  have h1 : 0 ≤ 1 - syRamp ε (ε + δ) t := sub_nonneg.mpr (syRamp_le_one _ _ _)
  have h2 : syCore n k c (max 0 (min t ε)) ≤ 0 :=
    syCore_nonpos hn hc (le_max_left _ _) fun hk ↦ by
      have hpi : 0 < Real.pi / (2 * Real.sqrt k) :=
        div_pos Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr hk))
      exact max_lt hpi ((min_le_right t ε).trans_lt (hε_dom hk))
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

private def syTailPart (ε δ r t : ℝ) : ℝ :=
  syRamp ε (ε + δ) t * (1 - syRamp (r - 2 * δ) (r - δ) t)

private lemma continuous_syTailPart (ε δ r : ℝ) : Continuous (syTailPart ε δ r) :=
  (continuous_syRamp ε (ε + δ)).mul (continuous_const.sub (continuous_syRamp (r - 2 * δ) (r - δ)))

private lemma syTailPart_nonneg (ε δ r t : ℝ) : 0 ≤ syTailPart ε δ r t :=
  mul_nonneg (syRamp_nonneg _ _ _) (sub_nonneg.mpr (syRamp_le_one _ _ _))

private lemma syTailPart_le_one (ε δ r t : ℝ) : syTailPart ε δ r t ≤ 1 := by
  unfold syTailPart
  have h1 := mul_le_of_le_one_right (syRamp_nonneg ε (ε + δ) t)
    (sub_le_self 1 (syRamp_nonneg (r - 2 * δ) (r - δ) t))
  exact h1.trans (syRamp_le_one _ _ _)

private lemma syTailPart_eq_zero_left {ε δ r t : ℝ} (hδ : 0 < δ) (ht : t ≤ ε) :
    syTailPart ε δ r t = 0 := by
  unfold syTailPart
  rw [syRamp_eq_zero (lt_add_of_pos_right ε hδ) ht, zero_mul]

private lemma syTailPart_eq_zero_right {ε δ r t : ℝ} (hδ : 0 < δ) (ht : r - δ ≤ t) :
    syTailPart ε δ r t = 0 := by
  unfold syTailPart
  rw [syRamp_eq_one (by linarith) ht, sub_self, mul_zero]

private lemma syTailPart_eq_ramp_left {ε δ r t : ℝ} (hδ : 0 < δ) (ht : t ≤ r - 2 * δ) :
    syTailPart ε δ r t = syRamp ε (ε + δ) t := by
  unfold syTailPart
  rw [syRamp_eq_zero (by linarith) ht, sub_zero, mul_one]

private lemma syTailPart_eq_one {ε δ r t : ℝ} (hδ : 0 < δ) (h1 : ε + δ ≤ t) (h2 : t ≤ r - 2 * δ) :
    syTailPart ε δ r t = 1 := by
  rw [syTailPart_eq_ramp_left hδ h2, syRamp_eq_one (lt_add_of_pos_right ε hδ) h1]

/-! ### 3. Parameterized 1D Schoen–Yau radial test potential -/

private def syINeg (n : ℕ) (k r ε δ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r,
    curvatureSine k t ^ (n - 1) * (-syNegPart n k ε δ (syCoeff n k ε) t)

private def syITail (n : ℕ) (k r ε δ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1) * syTailPart ε δ r t

private def syB (n : ℕ) (k r ε δ : ℝ) : ℝ := syINeg n k r ε δ / syITail n k r ε δ

private def syRhs (n : ℕ) (k r ε δ t : ℝ) : ℝ :=
  syNegPart n k ε δ (syCoeff n k ε) t + syB n k r ε δ * syTailPart ε δ r t

private lemma syEpsDom {k r ε δ : ℝ} (hδ : 0 < δ) (hord : ε + 3 * δ < r)
    (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    0 < k → ε < Real.pi / Real.sqrt k := fun hk ↦
  lt_trans (by linarith) (hdom hk)

private lemma syINeg_ge_one {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k)) :
    1 ≤ syINeg n k r ε δ := by
  have heps := syEpsDom hδ hord hdom
  have hc_pos := syCoeff_pos (n := n) hε heps
  have hcont : Continuous
      (fun t ↦ curvatureSine k t ^ (n - 1) * (-syNegPart n k ε δ (syCoeff n k ε) t)) :=
    ((contDiff_curvatureSine k).continuous.pow (n - 1)).mul
      (continuous_syNegPart n k ε δ (syCoeff n k ε) hε heps).neg
  have hεr : ε ≤ r := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 ε (μ := volume)) (hcont.intervalIntegrable ε r (μ := volume))
  have h1 :
      ∫ t in (0 : ℝ)..ε,
        curvatureSine k t ^ (n - 1) * (-syNegPart n k ε δ (syCoeff n k ε) t) = 1 := by
    have hEq : EqOn
        (fun t ↦ curvatureSine k t ^ (n - 1) * (-syNegPart n k ε δ (syCoeff n k ε) t))
        (fun t ↦ -(curvatureSine k t ^ (n - 1) * syCore n k (syCoeff n k ε) t))
        (uIcc 0 ε) := by
      intro t ht
      rw [uIcc_of_le hε.le] at ht
      dsimp only
      rw [syNegPart_eq_core hδ ht.1 ht.2]
      ring
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_neg,
      integral_curvatureSine_pow_mul_syCore_eps n hn k ε hε heps, neg_neg]
  have h2 :
      0 ≤ ∫ t in ε..r,
        curvatureSine k t ^ (n - 1) * (-syNegPart n k ε δ (syCoeff n k ε) t) := by
    refine intervalIntegral.integral_nonneg hεr fun t ht ↦ mul_nonneg ?_ ?_
    · exact pow_nonneg (curvatureSine_pos (lt_of_lt_of_le hε ht.1)
        fun hk ↦ ht.2.trans_lt (hdom hk)).le _
    · exact neg_nonneg.mpr (syNegPart_nonpos hn hc_pos hε_dom)
  unfold syINeg
  linarith [hsplit, h1, h2]

private lemma integral_Icc_le_syITail {n : ℕ} {k r ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    ∫ t in (ε + δ)..(r - 2 * δ), curvatureSine k t ^ (n - 1) ≤ syITail n k r ε δ := by
  have hcont : Continuous (fun t ↦ curvatureSine k t ^ (n - 1) * syTailPart ε δ r t) :=
    ((contDiff_curvatureSine k).continuous.pow (n - 1)).mul (continuous_syTailPart ε δ r)
  have he1 : 0 < ε + δ := by linarith
  have he2 : ε + δ < r - 2 * δ := by linarith
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (ε + δ) (μ := volume))
    (hcont.intervalIntegrable (ε + δ) r (μ := volume))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (ε + δ) (r - 2 * δ) (μ := volume))
    (hcont.intervalIntegrable (r - 2 * δ) r (μ := volume))
  have hA :
      0 ≤ ∫ t in (0 : ℝ)..(ε + δ), curvatureSine k t ^ (n - 1) * syTailPart ε δ r t := by
    refine intervalIntegral.integral_nonneg he1.le fun t ht ↦ ?_
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [syTailPart_eq_zero_left hδ hε.le, mul_zero]
    · exact mul_nonneg (pow_nonneg (curvatureSine_pos ht0 fun hk ↦
        lt_of_le_of_lt ht.2 (lt_trans (by linarith) (hdom hk))).le _)
        (syTailPart_nonneg _ _ _ _)
  have hC :
      0 ≤ ∫ t in (r - 2 * δ)..r, curvatureSine k t ^ (n - 1) * syTailPart ε δ r t := by
    refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ mul_nonneg ?_
      (syTailPart_nonneg _ _ _ _)
    exact pow_nonneg (curvatureSine_pos (he1.trans_le (he2.le.trans ht.1))
      fun hk ↦ ht.2.trans_lt (hdom hk)).le _
  have hB :
      ∫ t in (ε + δ)..(r - 2 * δ), curvatureSine k t ^ (n - 1) * syTailPart ε δ r t =
      ∫ t in (ε + δ)..(r - 2 * δ), curvatureSine k t ^ (n - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le he2.le] at ht
    rw [syTailPart_eq_one hδ ht.1 ht.2, mul_one]
  unfold syITail
  linarith [hsplit1, hsplit2, hA, hB, hC]

private lemma syITail_pos {n : ℕ} {k r ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    0 < syITail n k r ε δ := by
  have he1 : 0 < ε + δ := by linarith
  have he2 : ε + δ < r - 2 * δ := by linarith
  have hint_pos : 0 < ∫ t in (ε + δ)..(r - 2 * δ), curvatureSine k t ^ (n - 1) := by
    refine intervalIntegral.integral_pos he2
      (((contDiff_curvatureSine k).continuous.pow (n - 1)).continuousOn)
      (fun t ht ↦ pow_nonneg (curvatureSine_pos (he1.trans ht.1) fun hk ↦
        (ht.2.trans_lt (by linarith : r - 2 * δ < r)).trans (hdom hk)).le _) ?_
    refine ⟨ε + δ, ⟨le_rfl, he2.le⟩, pow_pos (curvatureSine_pos he1 fun hk ↦
      (by linarith : ε + δ < r).trans (hdom hk)) _⟩
  exact hint_pos.trans_le (integral_Icc_le_syITail hε hδ hord hdom)

private lemma syB_pos {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k)) :
    0 < syB n k r ε δ :=
  div_pos (zero_lt_one.trans_le (syINeg_ge_one hn hε hδ hord hdom hε_dom))
    (syITail_pos hε hδ hord hdom)

private lemma continuous_syRhs {n : ℕ} {k r ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    Continuous (syRhs n k r ε δ) :=
  (continuous_syNegPart n k ε δ (syCoeff n k ε) hε (syEpsDom hδ hord hdom)).add
    (continuous_const.mul (continuous_syTailPart ε δ r))

private lemma syRhs_eq_core {n : ℕ} {k r ε δ t : ℝ} (hδ : 0 < δ) (ht0 : 0 ≤ t) (htε : t ≤ ε) :
    syRhs n k r ε δ t = syCore n k (syCoeff n k ε) t := by
  unfold syRhs
  rw [syNegPart_eq_core hδ ht0 htε, syTailPart_eq_zero_left hδ htε, mul_zero, add_zero]

private lemma syRhs_le_syB {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k)) (t : ℝ) :
    syRhs n k r ε δ t ≤ syB n k r ε δ := by
  unfold syRhs
  have h1 : syNegPart n k ε δ (syCoeff n k ε) t ≤ 0 :=
    syNegPart_nonpos hn (syCoeff_pos hε (syEpsDom hδ hord hdom)) hε_dom
  have h2 : syB n k r ε δ * syTailPart ε δ r t ≤ syB n k r ε δ :=
    mul_le_of_le_one_right (syB_pos hn hε hδ hord hdom hε_dom).le (syTailPart_le_one _ _ _ _)
  linarith

private lemma syRhs_eq_zero {n : ℕ} {k r ε δ t : ℝ} (hδ : 0 < δ) (hord : ε + 3 * δ < r)
    (ht : r - δ ≤ t) : syRhs n k r ε δ t = 0 := by
  have ht2 : ε + δ ≤ t := by linarith
  unfold syRhs
  rw [syNegPart_eq_zero hδ ht2, syTailPart_eq_zero_right hδ ht, mul_zero, add_zero]

private lemma integral_syRhs_eq_zero {n : ℕ} {k r ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t = 0 := by
  have heps := syEpsDom hδ hord hdom
  have h1 : Continuous
      (fun t ↦ curvatureSine k t ^ (n - 1) * (-syNegPart n k ε δ (syCoeff n k ε) t)) :=
    ((contDiff_curvatureSine k).continuous.pow (n - 1)).mul
      (continuous_syNegPart n k ε δ (syCoeff n k ε) hε heps).neg
  have h2 : Continuous (fun t ↦ curvatureSine k t ^ (n - 1) * syTailPart ε δ r t) :=
    ((contDiff_curvatureSine k).continuous.pow (n - 1)).mul (continuous_syTailPart ε δ r)
  have hfun : (fun t ↦ curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t) =
      (fun t ↦ syB n k r ε δ * (curvatureSine k t ^ (n - 1) * syTailPart ε δ r t) -
        curvatureSine k t ^ (n - 1) * (-syNegPart n k ε δ (syCoeff n k ε) t)) := by
    ext t
    unfold syRhs
    ring
  rw [hfun, intervalIntegral.integral_sub ((h2.intervalIntegrable _ _).const_mul (syB n k r ε δ))
    (h1.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  change syB n k r ε δ * syITail n k r ε δ - syINeg n k r ε δ = 0
  unfold syB
  rw [div_mul_cancel₀ _ (syITail_pos hε hδ hord hdom).ne', sub_self]

private def syJ (n : ℕ) (k r ε δ ρ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ρ, curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t

private lemma hasDerivAt_syJ {n : ℕ} {k r ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) (ρ : ℝ) :
    HasDerivAt (syJ n k r ε δ) (curvatureSine k ρ ^ (n - 1) * syRhs n k r ε δ ρ) ρ := by
  have hcont : Continuous (fun t ↦ curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t) :=
    ((contDiff_curvatureSine k).continuous.pow (n - 1)).mul (continuous_syRhs hε hδ hord hdom)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 ρ)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private lemma syJ_eq_of_ge {n : ℕ} {k r ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) (hρ : r - δ ≤ ρ) :
    syJ n k r ε δ ρ = 0 := by
  have hcont : Continuous (fun t ↦ curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t) :=
    ((contDiff_curvatureSine k).continuous.pow (n - 1)).mul (continuous_syRhs hε hδ hord hdom)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 r (μ := volume)) (hcont.intervalIntegrable r ρ (μ := volume))
  have h1 := integral_syRhs_eq_zero (n := n) hε hδ hord hdom
  have h2 : ∫ t in r..ρ, curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
    have hge : r - δ ≤ t := by
      rcases le_total r ρ with hrρ | hρr
      · rw [uIcc_of_le hrρ] at ht; linarith [ht.1]
      · rw [uIcc_of_ge hρr] at ht; linarith [ht.1]
    rw [syRhs_eq_zero hδ hord hge, mul_zero]
  unfold syJ
  linarith [hsplit, h1, h2]

private lemma syJ_nonpos {n : ℕ} {k r ε δ ρ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k)) (hρ : 0 ≤ ρ) :
    syJ n k r ε δ ρ ≤ 0 := by
  by_cases hge : r - δ ≤ ρ
  · exact (syJ_eq_of_ge hε hδ hord hdom hge).le
  have hlt : ρ < r - δ := not_le.mp hge
  have hρr : ρ ≤ r := by linarith
  have hc_pos := syCoeff_pos (n := n) hε (syEpsDom hδ hord hdom)
  have hBpos := syB_pos hn hε hδ hord hdom hε_dom
  have hcore_neg : syCore n k (syCoeff n k ε) ε < 0 := syCore_neg hn hc_pos hε.le hε_dom
  let t0 : ℝ :=
    ε + δ * (-syCore n k (syCoeff n k ε) ε) / (syB n k r ε δ - syCore n k (syCoeff n k ε) ε)
  have hden : 0 < syB n k r ε δ - syCore n k (syCoeff n k ε) ε := by linarith
  have ht0_gt : ε < t0 := by
    dsimp [t0]
    linarith [div_pos (mul_pos hδ (neg_pos.mpr hcore_neg)) hden]
  have ht0_lt : t0 < ε + δ := by
    dsimp [t0]
    have hfrac :
        -syCore n k (syCoeff n k ε) ε / (syB n k r ε δ - syCore n k (syCoeff n k ε) ε) < 1 := by
      rw [div_lt_one hden]
      linarith
    rw [mul_div_assoc]
    linarith [mul_lt_mul_of_pos_left hfrac hδ]
  have hramp_le : ∀ t ∈ Icc ε (ε + δ),
      syRhs n k r ε δ t = syCore n k (syCoeff n k ε) ε +
        (syB n k r ε δ - syCore n k (syCoeff n k ε) ε) * ((t - ε) / δ) := by
    intro t ht
    have ht_tail : t ≤ r - 2 * δ := by linarith [ht.2]
    unfold syRhs
    rw [syNegPart_eq_ramp_core hε ht.1, syTailPart_eq_ramp_left hδ ht_tail]
    have hramp_t : syRamp ε (ε + δ) t = (t - ε) / δ := by
      unfold syRamp
      have h0 : 0 ≤ (t - ε) / δ := div_nonneg (sub_nonneg.mpr ht.1) hδ.le
      have h1 : (t - ε) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [ht.2])
      simp only [add_sub_cancel_left]
      rw [min_eq_right h1, max_eq_right h0]
    rw [hramp_t]
    ring
  have hrhs_t0 : syRhs n k r ε δ t0 = 0 := by
    rw [hramp_le t0 ⟨ht0_gt.le, ht0_lt.le⟩]
    dsimp [t0]
    field_simp [hδ.ne', hden.ne']
    ring
  have hcont : Continuous (fun t ↦ curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t) :=
    ((contDiff_curvatureSine k).continuous.pow (n - 1)).mul (continuous_syRhs hε hδ hord hdom)
  rcases le_or_gt ρ t0 with hρt0 | ht0ρ
  · unfold syJ
    refine neg_nonneg.mp ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hρ fun t ht ↦ neg_nonneg.mpr ?_
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp only [curvatureSine_zero_right]
      rcases eq_or_ne (n - 1) 0 with h0 | h0
      · simp only [h0, pow_zero, one_mul]
        rw [syRhs_eq_core hδ le_rfl hε.le]
        exact syCore_nonpos hn hc_pos le_rfl
          fun hk ↦ div_pos Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr hk))
      · rw [zero_pow h0, zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos
        (pow_nonneg (curvatureSine_pos ht_pos fun hk ↦
          lt_of_le_of_lt (le_trans ht.2 hρr) (hdom hk)).le _) ?_
      by_cases htε : t ≤ ε
      · rw [syRhs_eq_core hδ ht_pos.le htε]
        exact syCore_nonpos hn hc_pos ht_pos.le fun hk ↦ htε.trans_lt (hε_dom hk)
      · have ht_gt : ε ≤ t := (not_le.mp htε).le
        have hlin : syRhs n k r ε δ t ≤ syRhs n k r ε δ t0 := by
          rw [hramp_le t ⟨ht_gt, le_trans (le_trans ht.2 hρt0) ht0_lt.le⟩,
            hramp_le t0 ⟨ht0_gt.le, ht0_lt.le⟩]
          have : (t - ε) / δ ≤ (t0 - ε) / δ := div_le_div_of_nonneg_right
            (sub_le_sub_right (le_trans ht.2 hρt0) ε) hδ.le
          nlinarith [hden]
        exact hlin.trans hrhs_t0.le
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 ρ (μ := volume)) (hcont.intervalIntegrable ρ r (μ := volume))
    have htail_nn : 0 ≤ ∫ t in ρ..r, curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t := by
      refine intervalIntegral.integral_nonneg hρr fun t ht ↦ mul_nonneg ?_ ?_
      · exact pow_nonneg (curvatureSine_pos (lt_trans (lt_trans hε ht0_gt)
          (ht0ρ.trans_le ht.1)) fun hk ↦ ht.2.trans_lt (hdom hk)).le _
      · by_cases hted : t ≤ ε + δ
        · have hlin : syRhs n k r ε δ t0 ≤ syRhs n k r ε δ t := by
            rw [hramp_le t0 ⟨ht0_gt.le, ht0_lt.le⟩,
              hramp_le t ⟨ht0_gt.le.trans (ht0ρ.le.trans ht.1), hted⟩]
            have : (t0 - ε) / δ ≤ (t - ε) / δ := div_le_div_of_nonneg_right
              (sub_le_sub_right (ht0ρ.le.trans ht.1) ε) hδ.le
            nlinarith [hden]
          exact hrhs_t0.ge.trans hlin
        · have hge : ε + δ ≤ t := (not_le.mp hted).le
          unfold syRhs
          rw [syNegPart_eq_zero hδ hge, zero_add]
          exact mul_nonneg hBpos.le (syTailPart_nonneg _ _ _ _)
    have hjr := integral_syRhs_eq_zero (n := n) hε hδ hord hdom
    change syJ n k r ε δ ρ + ∫ t in ρ..r, curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t =
      syJ n k r ε δ r at hsplit
    have hjr' : syJ n k r ε δ r = 0 := hjr
    linarith [hsplit, htail_nn, hjr']

private lemma syJ_on_Icc_eps {n : ℕ} {k r ε δ ρ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hρ0 : 0 ≤ ρ) (hρε : ρ ≤ ε) :
    syJ n k r ε δ ρ = -2 * syCoeff n k ε * ρ * curvatureSine k ρ ^ (n - 1) := by
  have hEq : EqOn (fun t ↦ curvatureSine k t ^ (n - 1) * syRhs n k r ε δ t)
      (fun t ↦ curvatureSine k t ^ (n - 1) * syCore n k (syCoeff n k ε) t) (uIcc 0 ρ) := by
    intro t ht
    rw [uIcc_of_le hρ0] at ht
    dsimp only
    rw [syRhs_eq_core hδ ht.1 (ht.2.trans hρε)]
  rw [syJ, intervalIntegral.integral_congr hEq]
  exact integral_curvatureSine_pow_mul_syCore n hn k (syCoeff n k ε) ε ρ
    (syEpsDom hδ hord hdom) hρ0 hρε

private def syEtaDeriv (n : ℕ) (k r ε δ ρ : ℝ) : ℝ :=
  if ρ ≤ 0 then 0 else syJ n k r ε δ ρ / curvatureSine k ρ ^ (n - 1)

private lemma syEtaDeriv_nonpos {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k)) (ρ : ℝ) :
    syEtaDeriv n k r ε δ ρ ≤ 0 := by
  unfold syEtaDeriv
  split_ifs with hρ
  · exact le_rfl
  · have hpos : 0 < ρ := not_le.mp hρ
    by_cases hlt : ρ < r
    · exact div_nonpos_of_nonpos_of_nonneg (syJ_nonpos hn hε hδ hord hdom hε_dom hpos.le)
        (pow_nonneg (curvatureSine_pos hpos fun hk ↦ hlt.trans (hdom hk)).le _)
    · rw [syJ_eq_of_ge hε hδ hord hdom (by linarith [not_lt.mp hlt]), zero_div]

private lemma syEtaDeriv_eq_zero {n : ℕ} {k r ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) (hρ : r - δ ≤ ρ) :
    syEtaDeriv n k r ε δ ρ = 0 := by
  unfold syEtaDeriv
  split_ifs
  · rfl
  · rw [syJ_eq_of_ge hε hδ hord hdom hρ, zero_div]

private lemma syEtaDeriv_on_Ioc {n : ℕ} {k r ε δ ρ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hρ0 : (0 : ℝ) < ρ) (hρε : ρ ≤ ε) :
    syEtaDeriv n k r ε δ ρ = -2 * syCoeff n k ε * ρ := by
  unfold syEtaDeriv
  simp only [not_le_of_gt hρ0, ↓reduceIte]
  rw [syJ_on_Icc_eps hn hδ hord hdom hρ0.le hρε]
  have hs0 : curvatureSine k ρ ^ (n - 1) ≠ 0 :=
    (pow_pos (curvatureSine_pos hρ0 fun hk ↦ hρε.trans_lt (syEpsDom hδ hord hdom hk)) _).ne'
  rw [mul_div_cancel_right₀ _ hs0]

private def syEtaSecond (n : ℕ) (k r ε δ ρ : ℝ) : ℝ :=
  if ρ < r then syRhs n k r ε δ ρ - ((n : ℝ) - 1) * curvatureCotangent k ρ * syEtaDeriv n k r ε δ ρ
  else 0

private lemma syEtaSecond_of_lt {n : ℕ} {k r ε δ ρ : ℝ} (hρ : ρ < r) :
    syEtaSecond n k r ε δ ρ =
      syRhs n k r ε δ ρ - ((n : ℝ) - 1) * curvatureCotangent k ρ * syEtaDeriv n k r ε δ ρ := by
  simp [syEtaSecond, hρ]

private lemma hasDerivAt_syEtaDeriv {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    {ρ : ℝ} (hρ : ρ ∈ Ioi (0 : ℝ)) :
    HasDerivAt (syEtaDeriv n k r ε δ) (syEtaSecond n k r ε δ ρ) ρ := by
  by_cases hlt : ρ < r
  · have hev : syEtaDeriv n k r ε δ =ᶠ[𝓝 ρ]
        fun t ↦ syJ n k r ε δ t / curvatureSine k t ^ (n - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hρ] with t (ht : (0 : ℝ) < t)
      simp only [syEtaDeriv, not_le_of_gt ht, ↓reduceIte]
    have hsine_pos : 0 < curvatureSine k ρ :=
      curvatureSine_pos hρ fun hk ↦ hlt.trans (hdom hk)
    have hpow : HasDerivAt (fun t ↦ curvatureSine k t ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * curvatureSine k ρ ^ (n - 1 - 1) * curvatureCosine k ρ) ρ :=
      (hasDerivAt_curvatureSine k ρ).pow (n - 1)
    have hdiv := (hasDerivAt_syJ (n := n) hε hδ hord hdom ρ).div hpow (pow_pos hsine_pos _).ne'
    refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [syEtaSecond, ite_eq_left hlt]
    have hval : syEtaDeriv n k r ε δ ρ = syJ n k r ε δ ρ / curvatureSine k ρ ^ (n - 1) := by
      simp only [syEtaDeriv, not_le_of_gt hρ, ↓reduceIte]
    rw [hval, curvatureCotangent_def]
    rcases Nat.eq_or_lt_of_le hn with hn1 | _
    · rw [← hn1]; simp
    · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn
      have hpow_eq : curvatureSine k ρ ^ (n - 1) =
          curvatureSine k ρ ^ (n - 1 - 1) * curvatureSine k ρ := by
        conv_lhs => rw [show n - 1 = (n - 1 - 1) + 1 by omega, pow_succ]
      rw [hcast, hpow_eq]
      have hs0 : curvatureSine k ρ ≠ 0 := hsine_pos.ne'
      field_simp [hs0]
  · have hr_le : r ≤ ρ := not_lt.mp hlt
    have hgt : r - δ < ρ := by linarith
    have hev : syEtaDeriv n k r ε δ =ᶠ[𝓝 ρ] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact syEtaDeriv_eq_zero hε hδ hord hdom ht.le
    rw [show syEtaSecond n k r ε δ ρ = 0 by simp [syEtaSecond, hlt]]
    exact (hasDerivAt_const ρ (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuousOn_syEtaDeriv {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    ContinuousOn (syEtaDeriv n k r ε δ) (Ioi 0) := fun _ hρ ↦
  (hasDerivAt_syEtaDeriv hn hε hδ hord hdom hρ).continuousAt.continuousWithinAt

private lemma continuousOn_syEtaSecond {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hδ : 0 < δ) (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    ContinuousOn (syEtaSecond n k r ε δ) (Ioi 0) := by
  intro ρ hρ
  rcases lt_or_ge ρ r with hlt | hge
  · have hsine : curvatureSine k ρ ≠ 0 :=
      (curvatureSine_pos hρ fun hk ↦ hlt.trans (hdom hk)).ne'
    have hc : ContinuousAt
        (fun t ↦ syRhs n k r ε δ t -
          ((n : ℝ) - 1) * curvatureCotangent k t * syEtaDeriv n k r ε δ t) ρ :=
      (continuous_syRhs hε hδ hord hdom).continuousAt.sub ((continuousAt_const.mul
        ((contDiffOn_curvatureCotangent k).continuousOn.continuousAt
          ((isOpen_ne.preimage (contDiff_curvatureSine k).continuous).mem_nhds hsine))).mul
        ((continuousOn_syEtaDeriv hn hε hδ hord hdom).continuousAt (isOpen_Ioi.mem_nhds hρ)))
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hlt] with t (ht : t < r)
    simp only [syEtaSecond, ht, ↓reduceIte]
  · have hev : syEtaSecond n k r ε δ =ᶠ[𝓝 ρ] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds (by linarith : r - δ < ρ)] with t ht
      by_cases htr : t < r
      · simp [syEtaSecond, syRhs_eq_zero hδ hord ht.le, syEtaDeriv_eq_zero hε hδ hord hdom ht.le]
      · simp [syEtaSecond, htr]
    exact ((continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) ρ).congr
      hev.symm).continuousWithinAt

private def syEta (n : ℕ) (k r ε δ ρ : ℝ) : ℝ := ∫ t in ρ..r, (-syEtaDeriv n k r ε δ t)

private lemma syEta_nonneg {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k)) {ρ : ℝ} (_hρ : 0 ≤ ρ) :
    0 ≤ syEta n k r ε δ ρ := by
  rcases le_or_gt ρ r with hρr | hrρ
  · refine intervalIntegral.integral_nonneg hρr fun t _ ↦
      neg_nonneg.mpr (syEtaDeriv_nonpos hn hε hδ hord hdom hε_dom t)
  · have hEq : EqOn (fun t ↦ -syEtaDeriv n k r ε δ t) (fun _ ↦ 0) (uIcc ρ r) := fun t ht ↦ by
      rw [uIcc_of_ge hrρ.le] at ht
      dsimp only
      rw [syEtaDeriv_eq_zero hε hδ hord hdom (by linarith [ht.1]), neg_zero]
    rw [syEta, intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]

private lemma syEta_eq_zero {n : ℕ} {k r ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) (hρ : r - δ ≤ ρ) :
    syEta n k r ε δ ρ = 0 := by
  have hEq : EqOn (fun t ↦ -syEtaDeriv n k r ε δ t) (fun _ ↦ 0) (uIcc ρ r) := fun t ht ↦ by
    have hge : r - δ ≤ t := by
      rcases le_total ρ r with h1 | h2
      · rw [uIcc_of_le h1] at ht; exact hρ.trans ht.1
      · rw [uIcc_of_ge h2] at ht; linarith [ht.1]
    dsimp only
    rw [syEtaDeriv_eq_zero hε hδ hord hdom hge, neg_zero]
  rw [syEta, intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]

private lemma intervalIntegrable_syEtaDeriv {n : ℕ} {k r ε δ a b : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hδ : 0 < δ) (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (syEtaDeriv n k r ε δ) volume a b := by
  refine ((continuousOn_syEtaDeriv hn hε hδ hord hdom).mono ?_).intervalIntegrable
  intro t ht
  exact lt_of_lt_of_le (lt_min ha hb) ht.1

private lemma hasDerivAt_syEta {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    {ρ : ℝ} (hρ : ρ ∈ Ioi (0 : ℝ)) :
    HasDerivAt (syEta n k r ε δ) (syEtaDeriv n k r ε δ ρ) ρ := by
  have hr_pos : 0 < r := by linarith
  have hint : IntervalIntegrable (fun t ↦ -syEtaDeriv n k r ε δ t) volume ρ r :=
    (intervalIntegrable_syEtaDeriv hn hε hδ hord hdom hρ hr_pos).neg
  have hsm : StronglyMeasurableAtFilter (fun t ↦ -syEtaDeriv n k r ε δ t) (𝓝 ρ) volume :=
    (continuousOn_syEtaDeriv hn hε hδ hord hdom).neg.stronglyMeasurableAtFilter isOpen_Ioi ρ hρ
  have hcont : ContinuousAt (fun t ↦ -syEtaDeriv n k r ε δ t) ρ :=
    (continuousOn_syEtaDeriv hn hε hδ hord hdom).neg.continuousAt (isOpen_Ioi.mem_nhds hρ)
  exact (intervalIntegral.integral_hasDerivAt_left hint hsm hcont).congr_deriv (neg_neg _)

private lemma syEta_on_Ioc {n : ℕ} {k r ε δ ρ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hρ0 : 0 < ρ) (hρε : ρ ≤ ε) :
    syEta n k r ε δ ρ = syEta n k r ε δ ε + syCoeff n k ε * (ε ^ 2 - ρ ^ 2) := by
  have hr_pos : 0 < r := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_syEtaDeriv hn hε hδ hord hdom hρ0 hε).neg)
    ((intervalIntegrable_syEtaDeriv hn hε hδ hord hdom hε hr_pos).neg)
  have hEq : EqOn (fun t ↦ -syEtaDeriv n k r ε δ t) (fun t ↦ 2 * syCoeff n k ε * t)
      (uIcc ρ ε) := by
    intro t ht
    rw [uIcc_of_le hρε] at ht
    dsimp only
    rw [syEtaDeriv_on_Ioc hn hδ hord hdom (lt_of_lt_of_le hρ0 ht.1) ht.2]
    ring
  have hint : ∫ t in ρ..ε, -syEtaDeriv n k r ε δ t = syCoeff n k ε * (ε ^ 2 - ρ ^ 2) := by
    rw [intervalIntegral.integral_congr hEq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := ρ) (b := ε)
      (f := fun t ↦ syCoeff n k ε * t ^ 2) (f' := fun t ↦ 2 * syCoeff n k ε * t)
      (fun t _ ↦ ((hasDerivAt_pow 2 t).const_mul (syCoeff n k ε)).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) ρ ε (μ := volume))
    simpa [mul_sub] using hftc
  have hs' :
      (∫ t in ρ..ε, -syEtaDeriv n k r ε δ t) + (∫ t in ε..r, -syEtaDeriv n k r ε δ t) =
        ∫ t in ρ..r, -syEtaDeriv n k r ε δ t := hsplit
  change syEta n k r ε δ ρ = _
  unfold syEta
  linarith [hs', hint]

private lemma contDiffOn_syEta {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    ContDiffOn ℝ 2 (syEta n k r ε δ) (Ioi 0) := by
  rw [show (2 : ℕ∞ω) = ((1 : ℕ∞ω) + 1) by norm_num,
    contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun ρ hρ ↦
      (hasDerivAt_syEta hn hε hδ hord hdom hρ).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hderiv_eq : EqOn (derivWithin (syEta n k r ε δ) (Ioi 0)) (syEtaDeriv n k r ε δ) (Ioi 0) :=
    fun ρ hρ ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioi hρ, (hasDerivAt_syEta hn hε hδ hord hdom hρ).deriv]
  refine ContDiffOn.congr ?_ hderiv_eq
  rw [show (1 : ℕ∞ω) = ((0 : ℕ∞ω) + 1) by norm_num,
    contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun ρ hρ ↦
      (hasDerivAt_syEtaDeriv hn hε hδ hord hdom hρ).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hderiv2_eq :
      EqOn (derivWithin (syEtaDeriv n k r ε δ) (Ioi 0)) (syEtaSecond n k r ε δ) (Ioi 0) :=
    fun ρ hρ ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioi hρ,
        (hasDerivAt_syEtaDeriv hn hε hδ hord hdom hρ).deriv]
  exact contDiffOn_zero.mpr ((continuousOn_syEtaSecond hn hε hδ hord hdom).congr hderiv2_eq)

private def syPhi (n : ℕ) (k r ε δ u : ℝ) : ℝ :=
  if u ≤ 0 then syEta n k r ε δ ε + syCoeff n k ε * ε ^ 2 - syCoeff n k ε * u
  else syEta n k r ε δ (Real.sqrt u)

private lemma syPhi_eq_affine {n : ℕ} {k r ε δ u : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) (hu : u < ε ^ 2) :
    syPhi n k r ε δ u = syEta n k r ε δ ε + syCoeff n k ε * ε ^ 2 - syCoeff n k ε * u := by
  unfold syPhi
  split_ifs with h0
  · rfl
  · have hupos : 0 < u := not_le.mp h0
    have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hupos
    have hs_lt : Real.sqrt u < ε := (Real.sqrt_lt' hε).mpr hu
    rw [syEta_on_Ioc hn hε hδ hord hdom hs_pos hs_lt.le, Real.sq_sqrt hupos.le]
    ring

private lemma syPhi_nonneg {n : ℕ} {k r ε δ u : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k)) (_hu : 0 ≤ u) :
    0 ≤ syPhi n k r ε δ u := by
  unfold syPhi
  split_ifs with h0
  · have hη := syEta_nonneg hn hε hδ hord hdom hε_dom hε.le
    have hc := syCoeff_pos (n := n) hε (syEpsDom hδ hord hdom)
    nlinarith [sq_nonneg ε]
  · exact syEta_nonneg hn hε hδ hord hdom hε_dom (Real.sqrt_nonneg u)

private lemma syPhi_eq_zero {n : ℕ} {k r ε δ u : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hu : (r - δ) ^ 2 ≤ u) : syPhi n k r ε δ u = 0 := by
  have hrδ : 0 < r - δ := by linarith
  have hu_pos : (0 : ℝ) < u := lt_of_lt_of_le (pow_pos hrδ 2) hu
  unfold syPhi
  simp only [not_le_of_gt hu_pos, ↓reduceIte]
  exact syEta_eq_zero hε hδ hord hdom (Real.le_sqrt_of_sq_le hu)

private lemma syPhi_sq {n : ℕ} {k r ε δ t : ℝ} (ht : 0 < t) :
    syPhi n k r ε δ (t ^ 2) = syEta n k r ε δ t := by
  unfold syPhi
  have ht2 : (0 : ℝ) < t ^ 2 := pow_pos ht 2
  simp only [not_le_of_gt ht2, ↓reduceIte, Real.sqrt_sq ht.le]

private lemma contDiff_syPhi {n : ℕ} {k r ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hord : ε + 3 * δ < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    ContDiff ℝ 2 (syPhi n k r ε δ) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge u (ε ^ 2) with hlt | hge
  · have hev : syPhi n k r ε δ =ᶠ[𝓝 u]
        fun x ↦ syEta n k r ε δ ε + syCoeff n k ε * ε ^ 2 - syCoeff n k ε * x := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact syPhi_eq_affine hn hε hδ hord hdom hx
    exact (((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) :
      ContDiffAt ℝ 2 _ u)).congr_of_eventuallyEq hev
  · have hu_pos : 0 < u := lt_of_lt_of_le (pow_pos hε 2) hge
    have hev : syPhi n k r ε δ =ᶠ[𝓝 u] fun x ↦ syEta n k r ε δ (Real.sqrt x) := by
      filter_upwards [Ioi_mem_nhds hu_pos] with x (hx : (0 : ℝ) < x)
      simp only [syPhi, not_le_of_gt hx, ↓reduceIte]
    have hη_at : ContDiffAt ℝ 2 (syEta n k r ε δ) (Real.sqrt u) :=
      (contDiffOn_syEta hn hε hδ hord hdom).contDiffAt
        (isOpen_Ioi.mem_nhds (Real.sqrt_pos.mpr hu_pos))
    have hsq_at : ContDiffAt ℝ 2 Real.sqrt u := Real.contDiffAt_sqrt hu_pos.ne'
    exact (hη_at.comp u hsq_at).congr_of_eventuallyEq hev

/-! ### 4. Asymptotics as `ε → 0⁺` with `δ = ε²` -/

section Asymptotics

private lemma tendsto_syINeg_excess (n : ℕ) (hn : 1 ≤ n) (k r : ℝ) (hr : 0 < r)
    (hdom : 0 < k → r < Real.pi / Real.sqrt k) :
    ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), syINeg n k r ε (ε ^ 2) ≤ 1 + err ε := by
  let g : ℝ → ℝ := fun ε ↦
    (1 + ((n : ℝ) - 1) * (ε * curvatureCotangent k ε)) *
      ((6 : ℝ) ^ (n - 1) * ε)
  refine ⟨g, ?_, ?_⟩
  · have hg1 : Tendsto (fun ε ↦ 1 + ((n : ℝ) - 1) * (ε * curvatureCotangent k ε))
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 + ((n : ℝ) - 1) * 1)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_mul_curvatureCotangent_zero k))
    have hg1' := hg1.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
    have hg2 : Tendsto (fun ε : ℝ ↦ (6 : ℝ) ^ (n - 1) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hmul := (continuousAt_id : ContinuousAt id (0 : ℝ)).tendsto.const_mul ((6 : ℝ) ^ (n - 1))
      simpa using hmul.mono_left nhdsWithin_le_nhds
    simpa [g] using hg1'.mul hg2
  · have hdiv : Tendsto (fun t : ℝ ↦ curvatureSine k t / t) (𝓝[≠] 0) (𝓝 1) :=
      tendsto_curvatureSine_div_zero k
    have hdiv_mem : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        (1 / 2 : ℝ) ≤ curvatureSine k t / t ∧ curvatureSine k t / t ≤ 2 := by
      refine hdiv.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [eventually_nhdsWithin_iff] at hdiv_mem
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp hdiv_mem
    have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (0 < ε ∧ ε < min (r / 4) (1 / 4)) ∧ ε + ε ^ 2 < δ₀ := by
      have hpos_min : (0 : ℝ) < min (r / 4) (1 / 4) :=
        lt_min (div_pos hr (by norm_num)) (by norm_num)
      refine (Filter.eventually_of_mem (Ioo_mem_nhdsGT hpos_min) fun _ h ↦ h).and ?_
      have hcont : ContinuousAt (fun ε : ℝ ↦ ε + ε ^ 2) 0 := by fun_prop
      have hlt : (fun ε : ℝ ↦ ε + ε ^ 2) 0 < δ₀ := by simpa using hδ₀
      exact (hcont.tendsto.eventually (Iio_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hmem] with ε ⟨⟨hε, hε1⟩, hδ0_lt⟩
    have hδ : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
    have hord : ε + 3 * (ε ^ 2) < r := by
      have h1 : ε < r / 4 := hε1.trans_le (min_le_left _ _)
      have h2 : ε < 1 / 4 := hε1.trans_le (min_le_right _ _)
      nlinarith
    have hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k) := fun hk ↦ by
      have h1 : ε < r / 4 := hε1.trans_le (min_le_left _ _)
      linarith [hdom hk, show Real.pi / (2 * Real.sqrt k) = (Real.pi / Real.sqrt k) / 2 by ring]
    have heps := syEpsDom hδ hord hdom
    have hc_pos := syCoeff_pos (n := n) hε heps
    have hε2_lt_r : ε + ε ^ 2 < r := by
      nlinarith [hε1.trans_le (min_le_left _ _), hε1.trans_le (min_le_right _ _)]
    have hcont : Continuous
        (fun t ↦ curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t)) :=
      ((contDiff_curvatureSine k).continuous.pow (n - 1)).mul
        (continuous_syNegPart n k ε (ε ^ 2) (syCoeff n k ε) hε heps).neg
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 ε (μ := volume)) (hcont.intervalIntegrable ε r (μ := volume))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable ε (ε + ε ^ 2) (μ := volume))
      (hcont.intervalIntegrable (ε + ε ^ 2) r (μ := volume))
    have h1 :
        ∫ t in (0 : ℝ)..ε,
          curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t) = 1 := by
      have hEq : EqOn
          (fun t ↦ curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t))
          (fun t ↦ -(curvatureSine k t ^ (n - 1) * syCore n k (syCoeff n k ε) t))
          (uIcc 0 ε) := by
        intro t ht
        rw [uIcc_of_le hε.le] at ht
        dsimp only
        rw [syNegPart_eq_core hδ ht.1 ht.2]
        ring
      rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_neg,
        integral_curvatureSine_pow_mul_syCore_eps n hn k ε hε heps, neg_neg]
    have h3 :
        ∫ t in (ε + ε ^ 2)..r,
          curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le hε2_lt_r.le] at ht
      rw [syNegPart_eq_zero hδ ht.1, neg_zero, mul_zero]
    have hmid_le :
        ∫ t in ε..(ε + ε ^ 2),
          curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t) ≤ g ε := by
      have hcore_nn : 0 ≤ -syCore n k (syCoeff n k ε) ε :=
        neg_nonneg.mpr (syCore_nonpos hn hc_pos hε.le hε_dom)
      have hbound : ∀ t ∈ Icc ε (ε + ε ^ 2),
          curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t) ≤
            (3 * ε) ^ (n - 1) * (-syCore n k (syCoeff n k ε) ε) := by
        intro t ht
        have ht_pos : 0 < t := hε.trans_le ht.1
        have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₀ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact ht.2.trans_lt hδ0_lt
        have hsin_le : curvatureSine k t ≤ 2 * t := by
          have := (hball ht_ball ht_pos.ne').2
          exact (div_le_iff₀ ht_pos).mp this
        have h2t : 2 * t ≤ 3 * ε := by
          have hε_small : ε < 1 / 4 := hε1.trans_le (min_le_right _ _)
          nlinarith [ht.2]
        have hsin_pow : curvatureSine k t ^ (n - 1) ≤ (3 * ε) ^ (n - 1) := by
          refine pow_le_pow_left₀ (curvatureSine_pos ht_pos fun hk ↦
            lt_of_le_of_lt ht.2 (lt_trans hε2_lt_r (hdom hk))).le (hsin_le.trans h2t) _
        have hramp : 1 - syRamp ε (ε + ε ^ 2) t ≤ 1 := sub_le_self 1 (syRamp_nonneg _ _ _)
        have hramp_nn : 0 ≤ 1 - syRamp ε (ε + ε ^ 2) t := sub_nonneg.mpr (syRamp_le_one _ _ _)
        rw [syNegPart_eq_ramp_core hε ht.1]
        have hneg_le :
            -((1 - syRamp ε (ε + ε ^ 2) t) * syCore n k (syCoeff n k ε) ε) ≤
              -syCore n k (syCoeff n k ε) ε := by
          calc -((1 - syRamp ε (ε + ε ^ 2) t) * syCore n k (syCoeff n k ε) ε)
              = (1 - syRamp ε (ε + ε ^ 2) t) * (-syCore n k (syCoeff n k ε) ε) := by ring
            _ ≤ 1 * (-syCore n k (syCoeff n k ε) ε) := mul_le_mul_of_nonneg_right hramp hcore_nn
            _ = -syCore n k (syCoeff n k ε) ε := one_mul _
        have hterm_nn : 0 ≤ -((1 - syRamp ε (ε + ε ^ 2) t) * syCore n k (syCoeff n k ε) ε) := by
          rw [neg_mul_eq_mul_neg]
          exact mul_nonneg hramp_nn hcore_nn
        exact mul_le_mul hsin_pow hneg_le hterm_nn (by positivity)
      have hint1 : IntervalIntegrable
          (fun t ↦ curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t))
          volume ε (ε + ε ^ 2) :=
        hcont.intervalIntegrable _ _
      have hint2 :
          IntervalIntegrable (fun _ : ℝ ↦ (3 * ε) ^ (n - 1) * (-syCore n k (syCoeff n k ε) ε))
            volume ε (ε + ε ^ 2) :=
        intervalIntegrable_const
      have hint_ord : ε ≤ ε + ε ^ 2 := by linarith [sq_nonneg ε]
      have hmono := intervalIntegral.integral_mono_on hint_ord hint1 hint2 hbound
      simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hmono
      have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
        linarith [sq_pos_of_pos hε]
      have hsin_eps : (1 / 2 : ℝ) * ε ≤ curvatureSine k ε := by
        have := (hball hε_ball hε.ne').1
        exact (le_div_iff₀ hε).mp this
      have hsin_pow_eps : ((1 / 2 : ℝ) * ε) ^ (n - 1) ≤ curvatureSine k ε ^ (n - 1) :=
        pow_le_pow_left₀ (by positivity) hsin_eps _
      have hc_le : syCoeff n k ε ≤ (2 * ε * ((1 / 2 : ℝ) * ε) ^ (n - 1))⁻¹ := by
        unfold syCoeff
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsin_pow_eps (by positivity))
      have hcore_val : -syCore n k (syCoeff n k ε) ε =
          2 * syCoeff n k ε * (1 + ((n : ℝ) - 1) * (ε * curvatureCotangent k ε)) := by
        rw [syCore_pos_arg hε.ne']
        ring
      have hfac1_nn : 0 ≤ 1 + ((n : ℝ) - 1) * (ε * curvatureCotangent k ε) := by
        have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hcot_nn : 0 ≤ ε * curvatureCotangent k ε :=
          mul_nonneg hε.le (curvatureCotangent_pos hε hε_dom).le
        linarith [mul_nonneg hn1 hcot_nn]
      have hconst_eq :
          ε ^ 2 * ((3 * ε) ^ (n - 1) *
            (2 * (2 * ε * ((1 / 2 : ℝ) * ε) ^ (n - 1))⁻¹ *
              (1 + ((n : ℝ) - 1) * (ε * curvatureCotangent k ε)))) = g ε := by
        have hpow3 : (3 * ε) ^ (n - 1) = (3 : ℝ) ^ (n - 1) * ε ^ (n - 1) := mul_pow 3 ε _
        have hpow2 : ((1 / 2 : ℝ) * ε) ^ (n - 1) = (1 / 2 : ℝ) ^ (n - 1) * ε ^ (n - 1) :=
          mul_pow (1 / 2) ε _
        have h3eq : (3 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) ^ (n - 1) * (6 : ℝ) ^ (n - 1) := by
          rw [← mul_pow]
          norm_num
        dsimp [g]
        rw [hpow3, hpow2]
        have hεn : ε ^ (n - 1) ≠ 0 := (pow_pos hε _).ne'
        have h2n : (1 / 2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
        field_simp [hε.ne', hεn, h2n]
        rw [h3eq]
        ring
      refine hmono.trans ?_
      rw [hcore_val, ← hconst_eq]
      gcongr
    have hi : syINeg n k r ε (ε ^ 2) =
        (∫ t in (0 : ℝ)..ε,
          curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t)) +
        ((∫ t in ε..(ε + ε ^ 2),
            curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t)) +
          ∫ t in (ε + ε ^ 2)..r,
            curvatureSine k t ^ (n - 1) * (-syNegPart n k ε (ε ^ 2) (syCoeff n k ε) t)) := by
      unfold syINeg
      linarith [hsplit1, hsplit2]
    linarith [hi, h1, h3, hmid_le]

private lemma tendsto_iTail_lower_bound (n : ℕ) (k r : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ t in (ε + ε ^ 2)..(r - 2 * ε ^ 2), curvatureSine k t ^ (n - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1))) := by
  let P : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, curvatureSine k t ^ (n - 1)
  have hP : Continuous P :=
    intervalIntegral.continuous_primitive (fun a b ↦
      ((contDiff_curvatureSine k).continuous.pow (n - 1)).intervalIntegrable a b) 0
  have heq : (fun ε : ℝ ↦ ∫ t in (ε + ε ^ 2)..(r - 2 * ε ^ 2), curvatureSine k t ^ (n - 1)) =
      fun ε ↦ P (r - 2 * ε ^ 2) - P (ε + ε ^ 2) := by
    ext ε
    have hc : Continuous (fun t ↦ curvatureSine k t ^ (n - 1)) :=
      (contDiff_curvatureSine k).continuous.pow (n - 1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (ε + ε ^ 2) (μ := volume))
      (hc.intervalIntegrable (ε + ε ^ 2) (r - 2 * ε ^ 2) (μ := volume))
    dsimp [P]
    linarith [hadd]
  rw [heq]
  have h1 : Tendsto (fun ε : ℝ ↦ P (r - 2 * ε ^ 2)) (𝓝[>] 0) (𝓝 (P r)) := by
    have ht : ContinuousAt (fun ε : ℝ ↦ P (r - 2 * ε ^ 2)) 0 :=
      (hP.continuousAt).comp (by fun_prop)
    simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ P (ε + ε ^ 2)) (𝓝[>] 0) (𝓝 (P 0)) := by
    have ht : ContinuousAt (fun ε : ℝ ↦ P (ε + ε ^ 2)) 0 :=
      (hP.continuousAt).comp (by fun_prop)
    simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
  simpa [P] using h1.sub h2

private lemma tendsto_integral_pow_mul_neg_syCore (n : ℕ) (hn : 1 ≤ n) (k : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-syCore n k (syCoeff n k ε) t))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hlim_a : Tendsto (fun a : ℝ ↦ max ((1 + a) ^ (n - 1) - 1) (1 - (1 - a) ^ (n - 1)))
      (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt
        (fun a : ℝ ↦ max ((1 + a) ^ (n - 1) - 1) (1 - (1 - a) ^ (n - 1))) 0 := by fun_prop
    simpa using hcont.tendsto
  obtain ⟨a, ha0, _, ha_lt⟩ :
      ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧
        max ((1 + a) ^ (n - 1) - 1) (1 - (1 - a) ^ (n - 1)) < η := by
    obtain ⟨δa, hδa, hδa_imp⟩ := Metric.mem_nhds_iff.mp (hlim_a (Iio_mem_nhds hη))
    refine ⟨min (1 / 4) (δa / 2), lt_min (by norm_num) (half_pos hδa),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    refine hδa_imp ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (half_pos hδa))]
    exact (min_le_right _ _).trans_lt (half_lt_self hδa)
  have hdiv : Tendsto (fun t : ℝ ↦ t / curvatureSine k t) (𝓝[≠] 0) (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ ↦ (curvatureSine k t / t)⁻¹) (𝓝[≠] 0) (𝓝 1⁻¹) :=
      (tendsto_curvatureSine_div_zero k).inv₀ one_ne_zero
    simpa using hinv.congr fun t ↦ inv_div _ _
  have ha_ball : Ioo (1 - a) (1 + a) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hmem := hdiv.eventually ha_ball
  rw [eventually_nhdsWithin_iff] at hmem
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hdom_bd :
      ∃ r0 > 0, (0 < k → r0 ≤ Real.pi / (2 * Real.sqrt k)) ∧ r0 ≤ δ₀ := by
    by_cases hk : 0 < k
    · exact ⟨min δ₀ (Real.pi / (2 * Real.sqrt k)),
        lt_min hδ₀ (div_pos Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr hk))),
        fun _ ↦ min_le_right _ _, min_le_left _ _⟩
    · exact ⟨δ₀, hδ₀, fun h ↦ absurd h hk, le_rfl⟩
  obtain ⟨r0, hr0, hr0_half, hr0_le⟩ := hdom_bd
  have hr0_dom : 0 < k → r0 < Real.pi / Real.sqrt k := fun hk ↦
    (hr0_half hk).trans_lt (by
      have hpi : 0 < Real.pi / Real.sqrt k := div_pos Real.pi_pos (Real.sqrt_pos.mpr hk)
      linarith [show Real.pi / (2 * Real.sqrt k) = (Real.pi / Real.sqrt k) / 2 by ring])
  filter_upwards [Ioo_mem_nhdsGT hr0] with ε ⟨hε0, hεr0⟩
  have hε_dom : 0 < k → ε < Real.pi / Real.sqrt k := fun hk ↦ hεr0.trans (hr0_dom hk)
  have hc_pos : 0 < syCoeff n k ε := syCoeff_pos hε0 hε_dom
  have hcore_nn : ∀ t ∈ Icc (0 : ℝ) ε, 0 ≤ -syCore n k (syCoeff n k ε) t := fun t ht ↦
    neg_nonneg.mpr (syCore_nonpos hn hc_pos ht.1 fun hk ↦
      ht.2.trans_lt (hεr0.trans_le (hr0_half hk)))
  have hpow_bounds : ∀ t ∈ Icc (0 : ℝ) ε,
      (1 - a) ^ (n - 1) * curvatureSine k t ^ (n - 1) ≤ t ^ (n - 1) ∧
        t ^ (n - 1) ≤ (1 + a) ^ (n - 1) * curvatureSine k t ^ (n - 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rcases eq_or_ne (n - 1) 0 with hn0 | hn0
      · simp [hn0]
      · simp [zero_pow hn0]
    · have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht.2.trans_lt (hεr0.trans_le hr0_le)
      have hratio := hball ht_ball ht_pos.ne'
      have hs_pos : 0 < curvatureSine k t :=
        curvatureSine_pos ht_pos fun hk ↦ ht.2.trans_lt (hε_dom hk)
      have ht_lo : (1 - a) * curvatureSine k t ≤ t :=
        (le_div_iff₀ hs_pos).mp hratio.1.le
      have ht_hi : t ≤ (1 + a) * curvatureSine k t :=
        (div_le_iff₀ hs_pos).mp hratio.2.le
      have hp1 : ((1 - a) * curvatureSine k t) ^ (n - 1) ≤ t ^ (n - 1) :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hs_pos.le) ht_lo _
      have hp2 : t ^ (n - 1) ≤ ((1 + a) * curvatureSine k t) ^ (n - 1) :=
        pow_le_pow_left₀ ht_pos.le ht_hi _
      rw [mul_pow] at hp1 hp2
      exact ⟨hp1, hp2⟩
  have hcont_core : ContinuousOn (syCore n k (syCoeff n k ε)) (Icc 0 ε) :=
    continuousOn_syCore n k (syCoeff n k ε) ε hε_dom
  have hint_t : IntervalIntegrable
      (fun t ↦ t ^ (n - 1) * (-syCore n k (syCoeff n k ε) t)) volume 0 ε :=
    ContinuousOn.intervalIntegrable_of_Icc hε0.le
      ((continuous_pow (n - 1)).continuousOn.mul hcont_core.neg)
  have hint_s : IntervalIntegrable
      (fun t ↦ curvatureSine k t ^ (n - 1) * (-syCore n k (syCoeff n k ε) t)) volume 0 ε :=
    ContinuousOn.intervalIntegrable_of_Icc hε0.le
      (((contDiff_curvatureSine k).continuous.pow (n - 1)).continuousOn.mul hcont_core.neg)
  have hs_one : ∫ t in (0 : ℝ)..ε,
      curvatureSine k t ^ (n - 1) * (-syCore n k (syCoeff n k ε) t) = 1 := by
    have hfun : (fun t ↦ curvatureSine k t ^ (n - 1) * (-syCore n k (syCoeff n k ε) t)) =
        fun t ↦ -(curvatureSine k t ^ (n - 1) * syCore n k (syCoeff n k ε) t) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_neg,
      integral_curvatureSine_pow_mul_syCore_eps n hn k ε hε0 hε_dom, neg_neg]
  have hlo : (1 - a) ^ (n - 1) ≤
      ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-syCore n k (syCoeff n k ε) t) := by
    have hm := intervalIntegral.integral_mono_on hε0.le (hint_s.const_mul ((1 - a) ^ (n - 1)))
      hint_t fun t ht ↦ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hpow_bounds t ht).1 (hcore_nn t ht)
    rwa [intervalIntegral.integral_const_mul, hs_one, mul_one] at hm
  have hhi : ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-syCore n k (syCoeff n k ε) t) ≤
      (1 + a) ^ (n - 1) := by
    have hm := intervalIntegral.integral_mono_on hε0.le hint_t
      (hint_s.const_mul ((1 + a) ^ (n - 1))) fun t ht ↦ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hpow_bounds t ht).2 (hcore_nn t ht)
    rwa [intervalIntegral.integral_const_mul, hs_one, mul_one] at hm
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [le_max_right ((1 + a) ^ (n - 1) - 1) (1 - (1 - a) ^ (n - 1)), ha_lt, hlo]
  · linarith [le_max_left ((1 + a) ^ (n - 1) - 1) (1 - (1 - a) ^ (n - 1)), ha_lt, hhi]

/-- Existence of a `C²` compactly supported radial cutoff potential `φ` (`u = dist²`) and
continuous balancing source `rhs` on `(0, r)` satisfying the Schoen–Yau radial ODE
`(φ ∘ sq)'' + (n - 1) C_k (φ ∘ sq)' = rhs`, the global source upper bound `B`, and the
`ε → 0⁺` asymptotic normalization bounds at level `θ ∈ (0, 1)`. -/
theorem exists_subharmonicRadialPotential {n : ℕ} (hn : 1 ≤ n) {k r θ ρ : ℝ}
    (hr : 0 < r) (hdom : 0 < k → r < Real.pi / Real.sqrt k)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hρ : 0 < ρ) :
    ∃ (ε δ c B : ℝ) (φ rhs : ℝ → ℝ),
      0 < ε ∧ ε < ρ ∧ 0 < δ ∧ ε + 3 * δ < r ∧ 0 < c ∧ 0 < B ∧
      B ≤ (θ ^ 2 * ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1))⁻¹ ∧
      ContDiff ℝ 2 φ ∧
      (∀ u : ℝ, 0 ≤ u → 0 ≤ φ u) ∧
      (∀ u : ℝ, (r - δ) ^ 2 ≤ u → φ u = 0) ∧
      (∀ u : ℝ, u < ε ^ 2 → φ u = φ 0 - c * u) ∧
      (∀ t : ℝ, 0 < t → deriv (fun s ↦ φ (s ^ 2)) t ≤ 0) ∧
      (∀ t : ℝ, 0 < t → t < r →
        deriv (deriv (fun s ↦ φ (s ^ 2))) t +
          ((n : ℝ) - 1) * curvatureCotangent k t * deriv (fun s ↦ φ (s ^ 2)) t = rhs t) ∧
      Continuous rhs ∧
      (∀ t : ℝ, rhs t ≤ B) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ ε → rhs t ≤ 0) ∧
      rhs 0 = -2 * (n : ℝ) * c ∧
      θ ≤ ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-rhs t) := by
  have hI_r_pos : 0 < ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1) := by
    have hvol : modelBallVolume n k r =
        unitSphereVolume n * ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1) := by
      rw [modelBallVolume_def]
      have hrad : modelBallRadius k r = r := by
        rw [modelBallRadius_def]
        split_ifs with hk
        · rw [max_eq_right hr.le, min_eq_left (hdom hk).le]
        · rw [max_eq_right hr.le]
      rw [hrad]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [curvatureSine_eq_modelSine]
    have hvp : 0 < modelBallVolume n k r := modelBallVolume_pos hn hr
    have hup : 0 < unitSphereVolume n := unitSphereVolume_pos hn
    nlinarith [hvol, hup, hvp]
  obtain ⟨err, herr_lim, herr_ev⟩ := tendsto_syINeg_excess n hn k r hr hdom
  have hcore_lim := tendsto_integral_pow_mul_neg_syCore n hn k
  have htail_lim := tendsto_iTail_lower_bound n k r
  have hpos_min : (0 : ℝ) < min (r / 4) (1 / 4) :=
    lt_min (div_pos hr (by norm_num)) (by norm_num)
  have h1_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min (r / 4) (1 / 4) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hpos_min) fun _ h ↦ h.2
  have h2_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ρ :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hρ) fun _ h ↦ h.2
  have h3_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 + err ε ≤ 1 / θ := by
    have hlt : (1 : ℝ) < 1 / θ := (one_lt_div hθ0).mpr hθ1
    exact (tendsto_const_nhds.add herr_lim).eventually (Iic_mem_nhds (by simpa using hlt))
  have h4_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      θ * (∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1)) ≤
        ∫ t in (ε + ε ^ 2)..(r - 2 * ε ^ 2), curvatureSine k t ^ (n - 1) := by
    have hlt : θ * (∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1)) <
        ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1) := by
      nlinarith [hθ1, hI_r_pos]
    exact htail_lim.eventually (Ici_mem_nhds hlt)
  have h5_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      θ ≤ ∫ t in (0 : ℝ)..ε, t ^ (n - 1) * (-syCore n k (syCoeff n k ε) t) :=
    hcore_lim.eventually (Ici_mem_nhds hθ1)
  have hcomb := (Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h).and
    (h1_ev.and (h2_ev.and (herr_ev.and (h3_ev.and (h4_ev.and h5_ev)))))
  obtain ⟨ε, hε0, hε1, hερ, herr_bd, h3_bd, h4_bd, h5_bd⟩ := hcomb.exists
  let δ : ℝ := ε ^ 2
  have hδ : 0 < δ := sq_pos_of_pos hε0
  have hord : ε + 3 * δ < r := by
    have h1 : ε < r / 4 := hε1.trans_le (min_le_left _ _)
    have h2 : ε < 1 / 4 := hε1.trans_le (min_le_right _ _)
    have hε2 : ε ^ 2 < r / 4 := by
      have hm := mul_lt_mul h2 h1.le hε0 (by norm_num)
      linarith
    dsimp [δ]
    linarith
  have hε_dom : 0 < k → ε < Real.pi / (2 * Real.sqrt k) := fun hk ↦ by
    have h1 : ε < r / 4 := hε1.trans_le (min_le_left _ _)
    linarith [hdom hk, show Real.pi / (2 * Real.sqrt k) = (Real.pi / Real.sqrt k) / 2 by ring]
  have heps := syEpsDom hδ hord hdom
  let c : ℝ := syCoeff n k ε
  let B : ℝ := syB n k r ε δ
  let φ : ℝ → ℝ := syPhi n k r ε δ
  let rhs : ℝ → ℝ := syRhs n k r ε δ
  have hiNeg_bd : syINeg n k r ε δ ≤ 1 / θ := herr_bd.trans h3_bd
  have hiTail_bd : θ * (∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1)) ≤ syITail n k r ε δ :=
    h4_bd.trans (integral_Icc_le_syITail hε0 hδ hord hdom)
  have hB_bd : B ≤ (θ ^ 2 * ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1))⁻¹ := by
    have hden_pos : 0 < θ * (∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1)) :=
      mul_pos hθ0 hI_r_pos
    calc B = syINeg n k r ε δ / syITail n k r ε δ := rfl
      _ ≤ (1 / θ) / (θ * (∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1))) :=
          div_le_div₀ (by positivity) hiNeg_bd hden_pos hiTail_bd
      _ = (θ ^ 2 * ∫ t in (0 : ℝ)..r, curvatureSine k t ^ (n - 1))⁻¹ := by
          field_simp [hθ0.ne', hI_r_pos.ne']
  have hphi_0 : φ 0 = syEta n k r ε δ ε + c * ε ^ 2 := by
    have h0 := syPhi_eq_affine hn hε0 hδ hord hdom (pow_pos hε0 2)
    simpa [φ, c] using h0
  have hsq_ev : ∀ {t : ℝ}, 0 < t → (fun s ↦ φ (s ^ 2)) =ᶠ[𝓝 t] syEta n k r ε δ := fun {t} ht ↦ by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
    exact syPhi_sq hs
  have hd1_eq : ∀ {t : ℝ}, 0 < t →
      deriv (fun s ↦ φ (s ^ 2)) t = syEtaDeriv n k r ε δ t := fun {t} ht ↦ by
    rw [(hsq_ev ht).deriv_eq]
    exact (hasDerivAt_syEta hn hε0 hδ hord hdom ht).deriv
  have hd2_eq : ∀ {t : ℝ}, 0 < t →
      deriv (deriv (fun s ↦ φ (s ^ 2))) t = syEtaSecond n k r ε δ t := fun {t} ht ↦ by
    have hev : deriv (fun s ↦ φ (s ^ 2)) =ᶠ[𝓝 t] syEtaDeriv n k r ε δ := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
      exact hd1_eq hs
    rw [hev.deriv_eq]
    exact (hasDerivAt_syEtaDeriv hn hε0 hδ hord hdom ht).deriv
  refine ⟨ε, δ, c, B, φ, rhs, hε0, hερ, hδ, hord, syCoeff_pos hε0 heps,
    syB_pos hn hε0 hδ hord hdom hε_dom, hB_bd, contDiff_syPhi hn hε0 hδ hord hdom,
    fun u hu ↦ syPhi_nonneg hn hε0 hδ hord hdom hε_dom hu,
    fun u hu ↦ syPhi_eq_zero hε0 hδ hord hdom hu, ?_, ?_, ?_,
    continuous_syRhs hε0 hδ hord hdom,
    fun t ↦ syRhs_le_syB hn hε0 hδ hord hdom hε_dom t, ?_, ?_, ?_⟩
  · intro u hu
    dsimp only [φ, c]
    rw [syPhi_eq_affine hn hε0 hδ hord hdom hu]
    rw [show syEta n k r ε δ ε + syCoeff n k ε * ε ^ 2 = φ 0 from hphi_0.symm]
  · intro t ht
    rw [hd1_eq ht]
    exact syEtaDeriv_nonpos hn hε0 hδ hord hdom hε_dom t
  · intro t ht0 htr
    rw [hd1_eq ht0, hd2_eq ht0, syEtaSecond_of_lt htr]
    ring
  · intro t ht0 htε
    dsimp only [rhs]
    rw [syRhs_eq_core hδ ht0 htε]
    exact syCore_nonpos hn (syCoeff_pos hε0 heps) ht0 fun hk ↦ htε.trans_lt (hε_dom hk)
  · dsimp only [rhs, c]
    rw [syRhs_eq_core hδ le_rfl hε0.le, syCore_zero]
  · have hEq : EqOn (fun t ↦ t ^ (n - 1) * (-rhs t))
        (fun t ↦ t ^ (n - 1) * (-syCore n k c t)) (uIcc 0 ε) := by
      intro t ht
      rw [uIcc_of_le hε0.le] at ht
      dsimp only [rhs, c]
      rw [syRhs_eq_core hδ ht.1 ht.2]
    rw [intervalIntegral.integral_congr hEq]
    exact h5_bd

end Asymptotics

end RiemannianGeometry
