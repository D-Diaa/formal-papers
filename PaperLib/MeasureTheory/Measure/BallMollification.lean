/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.MeasureTheory.Measure.BallDirectionalWidth
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Uniform Ball Mollification and Symmetric Difference Volume Bounds

This module develops the uniform Euclidean ball mollifier
`ballMollify h ε x := ⨍ z in Metric.ball (0 : E) ε, h (x + z)`, sharp symmetric-difference and
set-difference volume estimates for equal-radius balls, and global Lipschitz regularity bounds for
ball mollifications of bounded measurable functions, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Combining orthogonal Cavalieri slicing (`TauCeti.volume_eq_lintegral_volume_lineSection`) via
`MeasureTheory.volume_real_div_ball_le_of_directional_width` with the sharp line-section diameter
bound `|t₂ - t₁| ≤ ‖x - y‖` along the center-difference direction `‖y - x‖⁻¹ • (y - x)` yields
`volume.real (Metric.ball x ε \ Metric.ball y ε) / volume.real (Metric.ball (0 : E) ε) ≤
‖x - y‖ * √d / (ε * √π)` (and hence `≤ ‖x - y‖ * d / ε`) for every finite-dimensional real inner
product space of dimension `d = Module.finrank ℝ E`. For any `volume`-a.e. strongly measurable
map `h : E → F` bounded a.e. by `L ≥ 0`, `ballMollify h ε` is therefore globally Lipschitz with
constant `2 * L * √d / (ε * √π)` (and `2 * L * d / ε`).

## Main definitions

- `MeasureTheory.ballMollify`: uniform ball mollification
  `⨍ z in Metric.ball (0 : E) ε, h (x + z)`.

## Main results

- `MeasureTheory.ballMollify_def`, `MeasureTheory.ballMollify_apply`,
  `MeasureTheory.ballMollify_eq_inv_smul_setIntegral`, `MeasureTheory.ballMollify_real_eq`,
  `MeasureTheory.ballMollify_zero`, `MeasureTheory.ballMollify_nonpos`,
  `MeasureTheory.ballMollify_neg`, `MeasureTheory.ballMollify_smul`,
  `MeasureTheory.ballMollify_add`, `MeasureTheory.ballMollify_sub`,
  `MeasureTheory.ballMollify_const`, `MeasureTheory.norm_ballMollify_le_of_forall`,
  `MeasureTheory.ballMollify_eq_setAverage_ball`, `MeasureTheory.ballMollify_congr_ae`,
  `MeasureTheory.norm_ballMollify_le`, `MeasureTheory.ballMollify_const_of_pos`: algebraic,
  normalization, and translation-invariance properties of `ballMollify`.
- `MeasureTheory.ball_sdiff_ball_directional_width_le`,
  `MeasureTheory.volume_lineSection_ball_sdiff_le`,
  `MeasureTheory.volume_sdiff_ball_le_mul_orthogonal`, `MeasureTheory.volume_sdiff_ball_le`,
  `MeasureTheory.volume_real_ball_sdiff_le`, `MeasureTheory.volume_real_ball_sdiff_div_le`,
  `MeasureTheory.volume_real_ball_sdiff_div_le_finrank`,
  `MeasureTheory.volume_real_symmDiff_ball_div_le`,
  `MeasureTheory.volume_real_symmDiff_ball_div_le_finrank`: directional width and Cavalieri
  volume bounds for set differences and symmetric differences of equal-radius balls.
- `MeasureTheory.norm_ballMollify_sub_le_sqrt`, `MeasureTheory.norm_ballMollify_sub_le`,
  `MeasureTheory.lipschitzWith_ballMollify_sqrt`, `MeasureTheory.lipschitzWith_ballMollify`,
  `MeasureTheory.uniformContinuous_ballMollify`, `MeasureTheory.continuous_ballMollify`,
  `MeasureTheory.euclideanSpace_norm_ballMollify_sub_le_sqrt`,
  `MeasureTheory.euclideanSpace_lipschitzWith_ballMollify_sqrt`: global Lipschitz regularity and
  uniform continuity of `ballMollify`.

## References

* J. C. Duchi, P. L. Bartlett, and M. J. Wainwright, *Randomized Smoothing for Stochastic
  Optimization*, SIAM J. Optim. **22** (2012), no. 2, 674–701, doi:10.1137/110831659.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press,
  Boca Raton, FL, 2025, doi:10.1201/9781003583004, ISBN 978-1-032-94644-3.
* H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer, Berlin, 1996,
  doi:10.1007/978-3-642-62010-2.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge University Press, 2018, ISBN 978-1-108-41519-4.

## Tags

ball mollification, Steklov average, Cavalieri slicing, symmetric difference, Lipschitz smoothing
-/

public section

noncomputable section

open MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal RealInnerProductSpace symmDiff

namespace MeasureTheory

/-! ### Part 1: Uniform Ball Mollification Definition and Basic Properties -/

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The uniform ball mollification of `h : E → F` at radius `ε : ℝ` and point `x : E`, defined
as the integral average `⨍ z in Metric.ball (0 : E) ε, h (x + z)`. -/
@[expose] def ballMollify (h : E → F) (ε : ℝ) (x : E) : F :=
  ⨍ z in Metric.ball (0 : E) ε, h (x + z)

/-- Function-level unfolding of `ballMollify`. -/
theorem ballMollify_def (h : E → F) (ε : ℝ) :
    ballMollify h ε = fun x ↦ ⨍ z in Metric.ball (0 : E) ε, h (x + z) :=
  rfl

/-- Pointwise evaluation of `ballMollify`. -/
theorem ballMollify_apply (h : E → F) (ε : ℝ) (x : E) :
    ballMollify h ε x = ⨍ z in Metric.ball (0 : E) ε, h (x + z) :=
  rfl

/-- Expression of `ballMollify` in terms of the scaled set integral over `Metric.ball 0 ε`. -/
theorem ballMollify_eq_inv_smul_setIntegral (h : E → F) (ε : ℝ) (x : E) :
    ballMollify h ε x =
      (volume.real (Metric.ball (0 : E) ε))⁻¹ • ∫ z in Metric.ball (0 : E) ε, h (x + z) := by
  rw [ballMollify_apply, setAverage_eq]

/-- Expression of real-valued `ballMollify` as a scalar product with
`(volume.real (Metric.ball 0 ε))⁻¹`. -/
theorem ballMollify_real_eq (h : E → ℝ) (ε : ℝ) (x : E) :
    ballMollify h ε x =
      (volume.real (Metric.ball (0 : E) ε))⁻¹ * ∫ z in Metric.ball (0 : E) ε, h (x + z) := by
  rw [ballMollify_eq_inv_smul_setIntegral, smul_eq_mul]

/-- The ball mollification of the zero function vanishes identically. -/
@[simp]
theorem ballMollify_zero (ε : ℝ) (x : E) : ballMollify (0 : E → F) ε x = 0 := by
  simp [ballMollify_apply]

/-- For nonpositive radius `ε ≤ 0`, `Metric.ball (0 : E) ε = ∅`, so `ballMollify h ε x = 0`. -/
theorem ballMollify_nonpos (h : E → F) {ε : ℝ} (hε : ε ≤ 0) (x : E) :
    ballMollify h ε x = 0 := by
  simp [ballMollify_apply, Metric.ball_eq_empty.mpr hε]

/-- Ball mollification commutes with pointwise negation. -/
@[simp]
theorem ballMollify_neg (h : E → F) (ε : ℝ) (x : E) :
    ballMollify (-h) ε x = -ballMollify h ε x := by
  simp [ballMollify_apply]

/-- Ball mollification commutes with real scalar multiplication. -/
theorem ballMollify_smul (c : ℝ) (h : E → F) (ε : ℝ) (x : E) :
    ballMollify (c • h) ε x = c • ballMollify h ε x := by
  simp [ballMollify_apply, average_const_smul]

/-- Additivity of ball mollification for locally integrable functions on the translated ball. -/
theorem ballMollify_add {h₁ h₂ : E → F} {ε : ℝ} {x : E}
    (hh₁ : IntegrableOn (fun z ↦ h₁ (x + z)) (Metric.ball (0 : E) ε) volume)
    (hh₂ : IntegrableOn (fun z ↦ h₂ (x + z)) (Metric.ball (0 : E) ε) volume) :
    ballMollify (h₁ + h₂) ε x = ballMollify h₁ ε x + ballMollify h₂ ε x := by
  simp only [ballMollify_apply, Pi.add_apply]
  exact setAverage_add hh₁ hh₂

/-- Linearity under subtraction for ball mollification. -/
theorem ballMollify_sub {h₁ h₂ : E → F} {ε : ℝ} {x : E}
    (hh₁ : IntegrableOn (fun z ↦ h₁ (x + z)) (Metric.ball (0 : E) ε) volume)
    (hh₂ : IntegrableOn (fun z ↦ h₂ (x + z)) (Metric.ball (0 : E) ε) volume) :
    ballMollify (h₁ - h₂) ε x = ballMollify h₁ ε x - ballMollify h₂ ε x := by
  simp only [ballMollify_apply, Pi.sub_apply]
  exact setAverage_sub hh₁ hh₂

/-- The ball mollification of a constant function on a ball of positive finite volume equals that
constant. -/
theorem ballMollify_const [CompleteSpace F] {ε : ℝ}
    (h0 : volume (Metric.ball (0 : E) ε) ≠ 0) (htop : volume (Metric.ball (0 : E) ε) ≠ ∞)
    (c : F) (x : E) : ballMollify (fun _ ↦ c) ε x = c := by
  rw [ballMollify_apply, setAverage_const h0 htop]

private lemma norm_setAverage_le_of_norm_le_const_ae {X G : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set X} {g : X → G} {L : ℝ}
    (hL : 0 ≤ L) (hg : ∀ᵐ z ∂μ, z ∈ s → ‖g z‖ ≤ L) :
    ‖⨍ z in s, g z ∂μ‖ ≤ L := by
  rw [setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
  by_cases htop : μ s = ∞
  · simp [measureReal_def, htop, hL]
  by_cases h0 : μ s = 0
  · simp [measureReal_def, h0, hL]
  have hpos : 0 < μ.real s := ENNReal.toReal_pos h0 htop
  have hint := norm_setIntegral_le_of_norm_le_const_ae' (lt_top_iff_ne_top.mpr htop) hg
  calc (μ.real s)⁻¹ * ‖∫ z in s, g z ∂μ‖
      ≤ (μ.real s)⁻¹ * (L * μ.real s) := by gcongr
    _ = L := by field_simp [hpos.ne']

/-- Uniform norm bound for ball mollification from a pointwise norm bound on `h`. -/
theorem norm_ballMollify_le_of_forall {h : E → F} {L : ℝ} (hbd : ∀ z, ‖h z‖ ≤ L)
    (ε : ℝ) (x : E) : ‖ballMollify h ε x‖ ≤ L := by
  have hL : 0 ≤ L := (norm_nonneg (h 0)).trans (hbd 0)
  exact norm_setAverage_le_of_norm_le_const_ae hL (ae_of_all _ fun z _ ↦ hbd (x + z))

end Basic

section TranslationInvariant

variable {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddLeftInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Under left-translation invariance of `volume`, `ballMollify h ε x` equals the set average of
`h` over the shifted ball `Metric.ball x ε`. -/
theorem ballMollify_eq_setAverage_ball (h : E → F) (ε : ℝ) (x : E) :
    ballMollify h ε x = ⨍ y in Metric.ball x ε, h y := by
  rw [ballMollify_eq_inv_smul_setIntegral, setAverage_eq]
  have hvol : volume.real (Metric.ball (0 : E) ε) = volume.real (Metric.ball x ε) := by
    have hpre : (x + ·) ⁻¹' Metric.ball x ε = Metric.ball (0 : E) ε := by
      ext z; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre, measureReal_def, measureReal_def, measure_preimage_add]
  have hint :
      (∫ z in Metric.ball (0 : E) ε, h (x + z)) = ∫ y in Metric.ball x ε, h y := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    conv_rhs => rw [← integral_add_left_eq_self (Set.indicator (Metric.ball x ε) h) x]
    congr 1; ext z
    by_cases hz : z ∈ Metric.ball (0 : E) ε
    · have hzx : x + z ∈ Metric.ball x ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp [hz, hzx]
    · have hzx : x + z ∉ Metric.ball x ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp [hz, hzx]
  rw [hvol, hint]

/-- Congruence of `ballMollify` under `volume`-a.e. equality. -/
theorem ballMollify_congr_ae {h₁ h₂ : E → F} (hh : h₁ =ᵐ[volume] h₂) (ε : ℝ) (x : E) :
    ballMollify h₁ ε x = ballMollify h₂ ε x := by
  rw [ballMollify_eq_setAverage_ball, ballMollify_eq_setAverage_ball]
  exact setAverage_congr_fun measurableSet_ball (hh.mono fun _ h ↦ fun _ ↦ h)

/-- Uniform norm bound for ball mollification from a `volume`-a.e. bound `‖h z‖ ≤ L`. -/
theorem norm_ballMollify_le {h : E → F} {L : ℝ} (hh_bd : ∀ᵐ z ∂volume, ‖h z‖ ≤ L)
    (hL : 0 ≤ L) (ε : ℝ) (x : E) : ‖ballMollify h ε x‖ ≤ L := by
  rw [ballMollify_eq_setAverage_ball]
  exact norm_setAverage_le_of_norm_le_const_ae hL (hh_bd.mono fun _ hz _ ↦ hz)

end TranslationInvariant

section InnerProductBasic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a finite-dimensional real inner product space, ball mollification at radius `ε > 0`
preserves constant functions. -/
theorem ballMollify_const_of_pos [CompleteSpace F] {ε : ℝ} (hε : 0 < ε) (c : F) (x : E) :
    ballMollify (fun _ ↦ c) ε x = c :=
  ballMollify_const (measure_ball_pos volume (0 : E) hε).ne' measure_ball_lt_top.ne c x

end InnerProductBasic

/-! ### Part 2: Ball-Difference Volume Bounds via Orthogonal Cavalieri Slicing -/

section BallDiffWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sub_le_of_sq_lt_and_le {s₁ s₂ r c : ℝ} (hr : 0 < r)
    (hs₁ : s₁ ^ 2 < c) (hr₂ : c ≤ (s₂ - r) ^ 2)
    (hs₂ : s₂ ^ 2 < c) (hr₁ : c ≤ (s₁ - r) ^ 2) : s₂ - s₁ ≤ r := by
  by_contra! hgt
  have h1 : 0 < (s₂ - s₁ - r) * (s₁ + s₂ - r) := by
    calc 0 < (s₂ - r) ^ 2 - s₁ ^ 2 := by linarith
      _ = (s₂ - s₁ - r) * (s₁ + s₂ - r) := by ring
  have : 0 < -(s₂ - s₁ + r) * (s₁ + s₂ - r) := by
    calc 0 < (s₁ - r) ^ 2 - s₂ ^ 2 := by linarith
      _ = -(s₂ - s₁ + r) * (s₁ + s₂ - r) := by ring
  have ha : 0 < s₁ + s₂ - r := pos_of_mul_pos_right h1 (by linarith)
  nlinarith

private lemma ball_sdiff_ball_directional_width_le_of_dir {e x y : E} (he : ‖e‖ = 1)
    (hxy : x ≠ y) (hdir : y - x = ‖y - x‖ • e) (ε : ℝ) :
    ∀ x₁ ∈ Metric.ball x ε \ Metric.ball y ε,
      ∀ x₂ ∈ Metric.ball x ε \ Metric.ball y ε,
      ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ ‖x - y‖ := by
  intro x₁ hx₁ x₂ hx₂ t ht
  set r : ℝ := ‖y - x‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  set z₁ : E := x₁ - x
  set z₂ : E := x₂ - x
  have hz_diff : z₂ - z₁ = t • e := by simpa [z₁, z₂, sub_sub_sub_cancel_right] using ht
  have hz₁_in : ‖z₁‖ < ε := by simpa [z₁, Metric.mem_ball, dist_eq_norm] using hx₁.1
  have hz₂_in : ‖z₂‖ < ε := by simpa [z₂, Metric.mem_ball, dist_eq_norm] using hx₂.1
  have hε_pos : 0 < ε := lt_of_le_of_lt (norm_nonneg z₁) hz₁_in
  have hz₁_out : ε ≤ ‖z₁ - r • e‖ := by
    have h := hx₁.2
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at h
    simpa [z₁, r, ← hdir, sub_sub_sub_cancel_right] using h
  have hz₂_out : ε ≤ ‖z₂ - r • e‖ := by
    have h := hx₂.2
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at h
    simpa [z₂, r, ← hdir, sub_sub_sub_cancel_right] using h
  set q := (TauCeti.orthogonalLineEquiv e he).symm z₁
  set p₀ : (ℝ ∙ e)ᗮ := q.1
  set s₁ : ℝ := q.2
  set s₂ : ℝ := s₁ + t
  have hz₁_eq : z₁ = (p₀ : E) + s₁ • e := by
    have h := (TauCeti.orthogonalLineEquiv e he).apply_symm_apply z₁
    rw [← TauCeti.orthogonalLineEquiv_apply e he p₀ s₁]
    exact h.symm
  have hz₂_eq : z₂ = (p₀ : E) + s₂ • e := by
    calc z₂ = z₁ + (z₂ - z₁) := by abel
      _ = z₁ + t • e := by rw [hz_diff]
      _ = ((p₀ : E) + s₁ • e) + t • e := by rw [hz₁_eq]
      _ = (p₀ : E) + s₂ • e := by simp [s₂, add_smul, add_assoc]
  have hs₁ : s₁ ^ 2 < ε ^ 2 - ‖p₀‖ ^ 2 := by
    have hsq : ‖z₁‖ ^ 2 < ε ^ 2 := by nlinarith [norm_nonneg z₁]
    rw [hz₁_eq, TauCeti.norm_add_smul_sq e he p₀ s₁] at hsq
    linarith
  have hs₂ : s₂ ^ 2 < ε ^ 2 - ‖p₀‖ ^ 2 := by
    have hsq : ‖z₂‖ ^ 2 < ε ^ 2 := by nlinarith [norm_nonneg z₂]
    rw [hz₂_eq, TauCeti.norm_add_smul_sq e he p₀ s₂] at hsq
    linarith
  have hr₁ : ε ^ 2 - ‖p₀‖ ^ 2 ≤ (s₁ - r) ^ 2 := by
    have hsq : ε ^ 2 ≤ ‖z₁ - r • e‖ ^ 2 := by nlinarith [hε_pos]
    have hsub : z₁ - r • e = (p₀ : E) + (s₁ - r) • e := by
      rw [hz₁_eq, sub_smul]; abel
    rw [hsub, TauCeti.norm_add_smul_sq e he p₀ (s₁ - r)] at hsq
    linarith
  have hr₂ : ε ^ 2 - ‖p₀‖ ^ 2 ≤ (s₂ - r) ^ 2 := by
    have hsq : ε ^ 2 ≤ ‖z₂ - r • e‖ ^ 2 := by nlinarith [hε_pos]
    have hsub : z₂ - r • e = (p₀ : E) + (s₂ - r) • e := by
      rw [hz₂_eq, sub_smul]; abel
    rw [hsub, TauCeti.norm_add_smul_sq e he p₀ (s₂ - r)] at hsq
    linarith
  have ht_eq : t = s₂ - s₁ := by simp [s₂]
  rw [ht_eq, norm_sub_rev]
  exact abs_le.mpr ⟨by linarith [sub_le_of_sq_lt_and_le hr hs₂ hr₁ hs₁ hr₂],
    sub_le_of_sq_lt_and_le hr hs₁ hr₂ hs₂ hr₁⟩

private lemma unit_dir_of_ne {x y : E} (hxy : x ≠ y) :
    ‖‖y - x‖⁻¹ • (y - x)‖ = 1 ∧ y - x = ‖y - x‖ • (‖y - x‖⁻¹ • (y - x)) := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  exact ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hr], (smul_inv_smul₀ hr (y - x)).symm⟩

/-- Every pair of points in `Metric.ball x ε \ Metric.ball y ε` separated along the unit
direction `‖y - x‖⁻¹ • (y - x)` has separation at most `‖x - y‖`. -/
theorem ball_sdiff_ball_directional_width_le {x y : E} (hxy : x ≠ y) (ε : ℝ) :
    ∀ x₁ ∈ Metric.ball x ε \ Metric.ball y ε,
      ∀ x₂ ∈ Metric.ball x ε \ Metric.ball y ε,
      ∀ t : ℝ, x₂ - x₁ = t • (‖y - x‖⁻¹ • (y - x)) → |t| ≤ ‖x - y‖ := by
  obtain ⟨he, hdir⟩ := unit_dir_of_ne hxy
  exact ball_sdiff_ball_directional_width_le_of_dir he hxy hdir ε

/-- Every parallel line section of `Metric.ball x ε \ Metric.ball y ε` along
`‖y - x‖⁻¹ • (y - x)` has one-dimensional Lebesgue measure at most `ENNReal.ofReal ‖x - y‖`. -/
theorem volume_lineSection_ball_sdiff_le {x y : E} (hxy : x ≠ y) (ε : ℝ) (z₀ : E) :
    volume {t : ℝ | z₀ + t • (‖y - x‖⁻¹ • (y - x)) ∈ Metric.ball x ε \ Metric.ball y ε} ≤
      ENNReal.ofReal ‖x - y‖ :=
  volume_lineSection_le_of_diam (ball_sdiff_ball_directional_width_le hxy ε) z₀

end BallDiffWidth

section BallDiffVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended-real Cavalieri bound for `Metric.ball x ε \ Metric.ball y ε` in terms of the
orthogonal hyperplane ball of radius `ε`. -/
theorem volume_sdiff_ball_le_mul_orthogonal {e : E} (he : ‖e‖ = 1) {x y : E}
    (hdir : y - x = ‖y - x‖ • e) (ε : ℝ) :
    volume (Metric.ball x ε \ Metric.ball y ε) ≤
      ENNReal.ofReal ‖x - y‖ * volume (Metric.ball (0 : (ℝ ∙ e)ᗮ) ε) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hmeas : NullMeasurableSet (Metric.ball x ε \ Metric.ball y ε) volume :=
      (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet
    exact volume_le_mul_volume_orthogonal_ball_of_width he hmeas
      (ball_sdiff_ball_directional_width_le_of_dir he hxy hdir ε) sdiff_subset

private lemma volume_real_ball_pos_all (x₀ : E) {ε : ℝ} (hε : 0 < ε) :
    0 < volume.real (Metric.ball x₀ ε) :=
  ENNReal.toReal_pos (measure_ball_pos volume x₀ hε).ne' measure_ball_lt_top.ne

/-- Relative real-volume bound for `Metric.ball x ε \ Metric.ball y ε`:
`volume.real (ball x ε \ ball y ε) / volume.real (ball 0 ε) ≤ ‖x - y‖ * √d / (ε * √π)`. -/
theorem volume_real_ball_sdiff_div_le {x y : E} {ε : ℝ} (hε : 0 < ε) :
    volume.real (Metric.ball x ε \ Metric.ball y ε) / volume.real (Metric.ball (0 : E) ε) ≤
      ‖x - y‖ * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · obtain ⟨he, hdir⟩ := unit_dir_of_ne hxy
    have hmeas : NullMeasurableSet (Metric.ball x ε \ Metric.ball y ε) volume :=
      (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet
    have hdiv := volume_real_div_ball_le_of_directional_width he hmeas
      (ball_sdiff_ball_directional_width_le_of_dir he hxy hdir ε)
      hε (norm_nonneg _) (x₀ := x) sdiff_subset
    have hvol : volume.real (Metric.ball x ε) = volume.real (Metric.ball (0 : E) ε) := by
      simp [measureReal_def, Measure.addHaar_ball_center]
    rwa [hvol] at hdiv

/-- Real-volume bound for `Metric.ball x ε \ Metric.ball y ε` relative to `volume.real (ball 0 ε)`.
-/
theorem volume_real_ball_sdiff_le {x y : E} {ε : ℝ} (hε : 0 < ε) :
    volume.real (Metric.ball x ε \ Metric.ball y ε) ≤
      (‖x - y‖ * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) *
        volume.real (Metric.ball (0 : E) ε) :=
  (div_le_iff₀ (volume_real_ball_pos_all (0 : E) hε)).mp (volume_real_ball_sdiff_div_le hε)

/-- Extended-real volume bound for `Metric.ball x ε \ Metric.ball y ε` relative to
`volume (ball 0 ε)`. -/
theorem volume_sdiff_ball_le {x y : E} {ε : ℝ} (hε : 0 < ε) :
    volume (Metric.ball x ε \ Metric.ball y ε) ≤
      ENNReal.ofReal (‖x - y‖ * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) *
        volume (Metric.ball (0 : E) ε) := by
  have hfin1 : volume (Metric.ball x ε \ Metric.ball y ε) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hfin2 : volume (Metric.ball (0 : E) ε) ≠ ∞ := measure_ball_lt_top.ne
  rw [← ofReal_measureReal hfin1, ← ofReal_measureReal hfin2,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (volume_real_ball_sdiff_le hε)

private lemma sqrt_div_sqrt_pi_le_nat (d : ℕ) : Real.sqrt (d : ℝ) / Real.sqrt Real.pi ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hpi_ge : (1 : ℝ) ≤ Real.sqrt Real.pi :=
      Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    calc Real.sqrt (d : ℝ) / Real.sqrt Real.pi
        ≤ Real.sqrt (d : ℝ) / 1 := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one hpi_ge
      _ = Real.sqrt (d : ℝ) := div_one _
      _ ≤ d := hsqrt_le

/-- Dimension-linear relative volume bound `‖x - y‖ * d / ε` for `Metric.ball x ε \ Metric.ball y ε`
valid in all finite dimensions (including `d = 0`). -/
theorem volume_real_ball_sdiff_div_le_finrank {x y : E} {ε : ℝ} (hε : 0 < ε) :
    volume.real (Metric.ball x ε \ Metric.ball y ε) / volume.real (Metric.ball (0 : E) ε) ≤
      ‖x - y‖ * (Module.finrank ℝ E : ℝ) / ε := by
  refine (volume_real_ball_sdiff_div_le hε).trans ?_
  have hratio := sqrt_div_sqrt_pi_le_nat (Module.finrank ℝ E)
  calc ‖x - y‖ * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)
      = (‖x - y‖ / ε) * (Real.sqrt (Module.finrank ℝ E : ℝ) / Real.sqrt Real.pi) := by ring
    _ ≤ (‖x - y‖ / ε) * (Module.finrank ℝ E : ℝ) := by gcongr
    _ = ‖x - y‖ * (Module.finrank ℝ E : ℝ) / ε := by ring

/-- Relative volume bound for the symmetric difference `Metric.ball x ε ∆ Metric.ball y ε`:
`volume.real (ball x ε ∆ ball y ε) / volume.real (ball 0 ε) ≤ (2 * √d / (ε * √π)) * ‖x - y‖`. -/
theorem volume_real_symmDiff_ball_div_le {x y : E} {ε : ℝ} (hε : 0 < ε) :
    volume.real (Metric.ball x ε ∆ Metric.ball y ε) / volume.real (Metric.ball (0 : E) ε) ≤
      (2 * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) * ‖x - y‖ := by
  have hsub : volume.real (Metric.ball x ε ∆ Metric.ball y ε) ≤
      volume.real (Metric.ball x ε \ Metric.ball y ε) +
        volume.real (Metric.ball y ε \ Metric.ball x ε) := by
    rw [Set.symmDiff_def]
    exact measureReal_union_le _ _
  have h1 := volume_real_ball_sdiff_div_le (x := x) (y := y) hε
  have h2 := volume_real_ball_sdiff_div_le (x := y) (y := x) hε
  rw [norm_sub_rev] at h2
  calc volume.real (Metric.ball x ε ∆ Metric.ball y ε) / volume.real (Metric.ball (0 : E) ε)
      ≤ (volume.real (Metric.ball x ε \ Metric.ball y ε) +
          volume.real (Metric.ball y ε \ Metric.ball x ε)) /
            volume.real (Metric.ball (0 : E) ε) := by
        gcongr
    _ = volume.real (Metric.ball x ε \ Metric.ball y ε) / volume.real (Metric.ball (0 : E) ε) +
          volume.real (Metric.ball y ε \ Metric.ball x ε) /
            volume.real (Metric.ball (0 : E) ε) := add_div _ _ _
    _ ≤ ‖x - y‖ * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi) +
          ‖x - y‖ * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi) := add_le_add h1 h2
    _ = (2 * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) * ‖x - y‖ := by ring

/-- Dimension-linear relative volume bound for the symmetric difference
`Metric.ball x ε ∆ Metric.ball y ε`. -/
theorem volume_real_symmDiff_ball_div_le_finrank {x y : E} {ε : ℝ} (hε : 0 < ε) :
    volume.real (Metric.ball x ε ∆ Metric.ball y ε) / volume.real (Metric.ball (0 : E) ε) ≤
      (2 * (Module.finrank ℝ E : ℝ) / ε) * ‖x - y‖ := by
  refine (volume_real_symmDiff_ball_div_le hε).trans ?_
  have hratio := sqrt_div_sqrt_pi_le_nat (Module.finrank ℝ E)
  calc (2 * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) * ‖x - y‖
      = (2 * ‖x - y‖ / ε) * (Real.sqrt (Module.finrank ℝ E : ℝ) / Real.sqrt Real.pi) := by ring
    _ ≤ (2 * ‖x - y‖ / ε) * (Module.finrank ℝ E : ℝ) := by gcongr
    _ = (2 * (Module.finrank ℝ E : ℝ) / ε) * ‖x - y‖ := by ring

end BallDiffVolume

/-! ### Part 3: Lipschitz Regularity of Uniform Ball Mollification -/

section Lipschitz

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quantitative Lipschitz estimate for `ballMollify h ε` with the sharp `√d / (ε √π)` factor. -/
theorem norm_ballMollify_sub_le_sqrt {h : E → F} {L ε : ℝ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ z ∂volume, ‖h z‖ ≤ L)
    (hL : 0 ≤ L) (hε : 0 < ε) (x y : E) :
    ‖ballMollify h ε x - ballMollify h ε y‖ ≤
      (2 * L * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) * ‖x - y‖ := by
  have hint (w : E) : IntegrableOn h (Metric.ball w ε) volume := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball w ε)) := ⟨by simp [measure_ball_lt_top]⟩
    exact Integrable.of_bound hh_meas.restrict L (ae_restrict_of_ae hh_bd)
  have hsplit (u v : E) :
      (∫ z in Metric.ball u ε, h z) =
        (∫ z in Metric.ball u ε ∩ Metric.ball v ε, h z) +
          (∫ z in Metric.ball u ε \ Metric.ball v ε, h z) :=
    (integral_inter_add_sdiff (t := Metric.ball v ε) measurableSet_ball (hint u)).symm
  have hdiff_int :
      (∫ z in Metric.ball x ε, h z) - (∫ z in Metric.ball y ε, h z) =
        (∫ z in Metric.ball x ε \ Metric.ball y ε, h z) -
          (∫ z in Metric.ball y ε \ Metric.ball x ε, h z) := by
    rw [hsplit x y, hsplit y x, Set.inter_comm (Metric.ball y ε) (Metric.ball x ε)]
    abel
  have hbd_sdiff (u v : E) :
      ‖∫ z in Metric.ball u ε \ Metric.ball v ε, h z‖ ≤
        L * volume.real (Metric.ball u ε \ Metric.ball v ε) :=
    norm_setIntegral_le_of_norm_le_const_ae'
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)
      (hh_bd.mono fun _ hz _ ↦ hz)
  have hvol_pos : 0 < volume.real (Metric.ball (0 : E) ε) :=
    volume_real_ball_pos_all (0 : E) hε
  rw [ballMollify_eq_setAverage_ball, ballMollify_eq_setAverage_ball, setAverage_eq, setAverage_eq]
  have hvol_eq (w : E) : volume.real (Metric.ball w ε) = volume.real (Metric.ball (0 : E) ε) := by
    simp [measureReal_def, Measure.addHaar_ball_center]
  rw [hvol_eq x, hvol_eq y, ← smul_sub, hdiff_int, norm_smul, norm_inv,
    Real.norm_of_nonneg hvol_pos.le]
  have hnorm_diff :
      ‖(∫ z in Metric.ball x ε \ Metric.ball y ε, h z) -
          (∫ z in Metric.ball y ε \ Metric.ball x ε, h z)‖ ≤
        L * volume.real (Metric.ball x ε \ Metric.ball y ε) +
          L * volume.real (Metric.ball y ε \ Metric.ball x ε) :=
    (norm_sub_le _ _).trans (add_le_add (hbd_sdiff x y) (hbd_sdiff y x))
  have h1 := volume_real_ball_sdiff_div_le (x := x) (y := y) hε
  have h2 := volume_real_ball_sdiff_div_le (x := y) (y := x) hε
  rw [norm_sub_rev] at h2
  calc (volume.real (Metric.ball (0 : E) ε))⁻¹ *
          ‖(∫ z in Metric.ball x ε \ Metric.ball y ε, h z) -
              (∫ z in Metric.ball y ε \ Metric.ball x ε, h z)‖
      ≤ (volume.real (Metric.ball (0 : E) ε))⁻¹ *
          (L * volume.real (Metric.ball x ε \ Metric.ball y ε) +
            L * volume.real (Metric.ball y ε \ Metric.ball x ε)) := by gcongr
    _ = L * (volume.real (Metric.ball x ε \ Metric.ball y ε) /
            volume.real (Metric.ball (0 : E) ε)) +
          L * (volume.real (Metric.ball y ε \ Metric.ball x ε) /
            volume.real (Metric.ball (0 : E) ε)) := by ring
    _ ≤ L * (‖x - y‖ * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) +
          L * (‖x - y‖ * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) := by
        gcongr
    _ = (2 * L * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) * ‖x - y‖ := by
        ring

/-- Quantitative Lipschitz estimate for `ballMollify h ε` with the dimension-linear constant
`2 * L * d / ε`. -/
theorem norm_ballMollify_sub_le {h : E → F} {L ε : ℝ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ z ∂volume, ‖h z‖ ≤ L)
    (hL : 0 ≤ L) (hε : 0 < ε) (x y : E) :
    ‖ballMollify h ε x - ballMollify h ε y‖ ≤
      (2 * L * (Module.finrank ℝ E : ℝ) / ε) * ‖x - y‖ := by
  refine (norm_ballMollify_sub_le_sqrt hh_meas hh_bd hL hε x y).trans ?_
  have hratio := sqrt_div_sqrt_pi_le_nat (Module.finrank ℝ E)
  calc (2 * L * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)) * ‖x - y‖
      = (2 * L * ‖x - y‖ / ε) *
          (Real.sqrt (Module.finrank ℝ E : ℝ) / Real.sqrt Real.pi) := by ring
    _ ≤ (2 * L * ‖x - y‖ / ε) * (Module.finrank ℝ E : ℝ) := by gcongr
    _ = (2 * L * (Module.finrank ℝ E : ℝ) / ε) * ‖x - y‖ := by ring

/-- Global `LipschitzWith` bound for `ballMollify h ε` with constant
`2 * L * √d / (ε * √π)`. -/
theorem lipschitzWith_ballMollify_sqrt {h : E → F} {L ε : ℝ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ z ∂volume, ‖h z‖ ≤ L)
    (hL : 0 ≤ L) (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal
      (2 * L * Real.sqrt (Module.finrank ℝ E : ℝ) / (ε * Real.sqrt Real.pi)))
      (ballMollify h ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp_rw [dist_eq_norm]
  rw [Real.coe_toNNReal _ (by positivity)]
  exact norm_ballMollify_sub_le_sqrt hh_meas hh_bd hL hε x y

/-- Global `LipschitzWith` bound for `ballMollify h ε` with dimension-linear constant
`2 * L * d / ε`. -/
theorem lipschitzWith_ballMollify {h : E → F} {L ε : ℝ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ z ∂volume, ‖h z‖ ≤ L)
    (hL : 0 ≤ L) (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (2 * L * (Module.finrank ℝ E : ℝ) / ε)) (ballMollify h ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp_rw [dist_eq_norm]
  rw [Real.coe_toNNReal _ (by positivity)]
  exact norm_ballMollify_sub_le hh_meas hh_bd hL hε x y

/-- Uniform continuity of `ballMollify h ε` for any bounded a.e. strongly measurable map `h`
and any radius `ε : ℝ`. -/
theorem uniformContinuous_ballMollify {h : E → F} {L : ℝ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ z ∂volume, ‖h z‖ ≤ L)
    (hL : 0 ≤ L) (ε : ℝ) : UniformContinuous (ballMollify h ε) := by
  rcases le_or_gt ε 0 with hε | hε
  · have hzero : ballMollify h ε = fun _ ↦ (0 : F) := funext (ballMollify_nonpos h hε)
    rw [hzero]
    exact uniformContinuous_const
  · exact (lipschitzWith_ballMollify hh_meas hh_bd hL hε).uniformContinuous

/-- Continuity of `ballMollify h ε` for any bounded a.e. strongly measurable map `h` and any
radius `ε : ℝ`. -/
theorem continuous_ballMollify {h : E → F} {L : ℝ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ z ∂volume, ‖h z‖ ≤ L)
    (hL : 0 ≤ L) (ε : ℝ) : Continuous (ballMollify h ε) :=
  (uniformContinuous_ballMollify hh_meas hh_bd hL ε).continuous

/-- Specialization of `norm_ballMollify_sub_le_sqrt` to `EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanSpace_norm_ballMollify_sub_le_sqrt {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → F} {L ε : ℝ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ z ∂volume, ‖h z‖ ≤ L)
    (hL : 0 ≤ L) (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖ballMollify h ε x - ballMollify h ε y‖ ≤
      (2 * L * Real.sqrt (d : ℝ) / (ε * Real.sqrt Real.pi)) * ‖x - y‖ := by
  simpa [finrank_euclideanSpace_fin] using
    norm_ballMollify_sub_le_sqrt hh_meas hh_bd hL hε x y

/-- Specialization of `lipschitzWith_ballMollify_sqrt` to `EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanSpace_lipschitzWith_ballMollify_sqrt {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → F} {L ε : ℝ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_bd : ∀ᵐ z ∂volume, ‖h z‖ ≤ L)
    (hL : 0 ≤ L) (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (2 * L * Real.sqrt (d : ℝ) / (ε * Real.sqrt Real.pi)))
      (ballMollify h ε) := by
  simpa [finrank_euclideanSpace_fin] using
    lipschitzWith_ballMollify_sqrt hh_meas hh_bd hL hε

end Lipschitz

/-! ### Part 4: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact calculation on `ℝ`: for `ε > 0` and `x ∈ [-ε, ε]`, the uniform ball mollification of
the step indicator `1_{[0, ∞)}` equals `(x + ε) / (2 * ε)`. -/
theorem ballMollify_step_real_eq {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Set.Icc (-ε) ε) :
    ballMollify (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ))) ε x = (x + ε) / (2 * ε) := by
  rw [ballMollify_real_eq, measureReal_def, Real.volume_ball,
    ENNReal.toReal_ofReal (by linarith)]
  have hind : (fun z : ℝ ↦ Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)) (x + z)) =
      Set.indicator {z : ℝ | 0 ≤ x + z} (fun _ ↦ (1 : ℝ)) := by
    ext z; simp [Set.indicator_apply]
  have hmeas : MeasurableSet {z : ℝ | 0 ≤ x + z} :=
    measurableSet_le measurable_const (measurable_const.add measurable_id)
  have hsub1 : Set.Ioo (-x) ε ⊆ Metric.ball (0 : ℝ) ε ∩ {z : ℝ | 0 ≤ x + z} := by
    intro z hz
    refine ⟨?_, Set.mem_ofPred_eq.mpr (by linarith [hz.1])⟩
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨by linarith [hx.2, hz.1], hz.2⟩
  have hsub2 : Metric.ball (0 : ℝ) ε ∩ {z : ℝ | 0 ≤ x + z} ⊆ Set.Icc (-x) ε := by
    intro z hz
    have hball : -ε < z ∧ z < ε := by
      simpa [Real.ball_eq_Ioo] using hz.1
    exact ⟨by linarith [Set.mem_ofPred_eq.mp hz.2], hball.2.le⟩
  have hvol_inter :
      volume (Metric.ball (0 : ℝ) ε ∩ {z : ℝ | 0 ≤ x + z}) = ENNReal.ofReal (x + ε) := by
    refine le_antisymm ?_ ?_
    · calc volume (Metric.ball (0 : ℝ) ε ∩ {z : ℝ | 0 ≤ x + z})
          ≤ volume (Set.Icc (-x) ε) := measure_mono hsub2
        _ = ENNReal.ofReal (ε - -x) := Real.volume_Icc
        _ = ENNReal.ofReal (x + ε) := by ring_nf
    · calc ENNReal.ofReal (x + ε)
          = ENNReal.ofReal (ε - -x) := by ring_nf
        _ = volume (Set.Ioo (-x) ε) := Real.volume_Ioo.symm
        _ ≤ volume (Metric.ball (0 : ℝ) ε ∩ {z : ℝ | 0 ≤ x + z}) := measure_mono hsub1
  rw [hind, setIntegral_indicator hmeas, setIntegral_one_eq_measureReal, measureReal_def,
    hvol_inter, ENNReal.toReal_ofReal (by linarith [hx.1])]
  ring

/-- Non-vacuity and strict-margin witness on `ℝ`: mollifying the discontinuous indicator
`1_{[0, ∞)}` at radius `ε > 0` yields a linear ramp of slope `1 / (2 * ε)` on `[-ε, ε]`, strictly
below both the `2 / (ε * √π)` and `2 / ε` Lipschitz bounds. -/
theorem ballMollify_step_real_witness {ε : ℝ} (hε : 0 < ε) :
    let h : ℝ → ℝ := Set.indicator (Set.Ici 0) (fun _ ↦ 1)
    AEStronglyMeasurable h volume ∧ (∀ z, ‖h z‖ ≤ 1) ∧
      (∀ x ∈ Set.Icc (-ε) ε, ∀ y ∈ Set.Icc (-ε) ε,
        ballMollify h ε x - ballMollify h ε y = (1 / (2 * ε)) * (x - y)) ∧
      (1 / (2 * ε)) < 2 * 1 * Real.sqrt (Module.finrank ℝ ℝ : ℝ) / (ε * Real.sqrt Real.pi) ∧
      2 * 1 * Real.sqrt (Module.finrank ℝ ℝ : ℝ) / (ε * Real.sqrt Real.pi) <
        2 * 1 * (Module.finrank ℝ ℝ : ℝ) / ε ∧
      LipschitzWith
        (Real.toNNReal (2 * 1 * Real.sqrt (Module.finrank ℝ ℝ : ℝ) / (ε * Real.sqrt Real.pi)))
        (ballMollify h ε) := by
  dsimp only
  set h : ℝ → ℝ := Set.indicator (Set.Ici 0) (fun _ ↦ 1)
  have hh_meas : AEStronglyMeasurable h volume :=
    (aestronglyMeasurable_const.indicator measurableSet_Ici)
  have hh_bd : ∀ z, ‖h z‖ ≤ 1 := fun z ↦ by
    by_cases hz : z ∈ Set.Ici 0 <;> simp [h, hz]
  have hsqrt_pi_lt : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hsqrt_pi_gt : 1 < Real.sqrt Real.pi :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hm1 :
      (1 / (2 * ε)) < 2 * 1 * Real.sqrt (Module.finrank ℝ ℝ : ℝ) / (ε * Real.sqrt Real.pi) := by
    rw [finrank_self, Nat.cast_one, Real.sqrt_one, mul_one, mul_one, div_lt_div_iff₀
      (by positivity) (by positivity)]
    nlinarith
  have hm2 :
      2 * 1 * Real.sqrt (Module.finrank ℝ ℝ : ℝ) / (ε * Real.sqrt Real.pi) <
        2 * 1 * (Module.finrank ℝ ℝ : ℝ) / ε := by
    rw [finrank_self, Nat.cast_one, Real.sqrt_one]
    simp only [mul_one]
    rw [div_lt_div_iff₀ (by positivity) hε]
    nlinarith
  refine ⟨hh_meas, hh_bd, fun x hx y hy ↦ ?_, hm1, hm2,
    lipschitzWith_ballMollify_sqrt hh_meas (ae_of_all _ hh_bd) zero_le_one hε⟩
  rw [ballMollify_step_real_eq hε hx, ballMollify_step_real_eq hε hy]
  field_simp [hε.ne']
  ring

/-- Sharpness witness for `0 < ε`: for `ε ≤ 0`, `ballMollify` collapses to `0` even on the
constant function `1`, and as `ε ↓ 0` the Lipschitz slope of `ballMollify (1_{[0, ∞)}) ε` grows
without bound like `1 / (2 * ε)`. -/
theorem ballMollify_nonpos_sharpness_witness :
    (∀ ε ≤ (0 : ℝ), ballMollify (fun _ : ℝ ↦ (1 : ℝ)) ε 0 = 0) ∧
      (∀ M : ℝ, ∃ ε > (0 : ℝ), ∃ x y : ℝ,
        M * ‖x - y‖ <
          ‖ballMollify (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ))) ε x -
            ballMollify (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ))) ε y‖) := by
  refine ⟨fun ε hε ↦ ballMollify_nonpos (fun _ ↦ (1 : ℝ)) hε 0, fun M ↦ ?_⟩
  set ε : ℝ := (4 * max M 1)⁻¹
  have hmax : 1 ≤ max M 1 := le_max_right M 1
  have hε : 0 < ε := inv_pos.mpr (by linarith)
  refine ⟨ε, hε, ε, -ε, ?_⟩
  have h1 := ballMollify_step_real_eq hε (⟨by linarith, le_rfl⟩ : ε ∈ Set.Icc (-ε) ε)
  have h2 := ballMollify_step_real_eq hε (⟨le_rfl, by linarith⟩ : -ε ∈ Set.Icc (-ε) ε)
  rw [h1, h2]
  have hval : (ε + ε) / (2 * ε) - (-ε + ε) / (2 * ε) = 1 := by
    field_simp [hε.ne']; ring
  rw [hval, norm_one, Real.norm_eq_abs, show ε - -ε = 2 * ε by ring, abs_of_pos (by linarith)]
  have hM : M ≤ max M 1 := le_max_left M 1
  have hε_eq : 2 * ε = (2 * max M 1)⁻¹ := by simp only [ε]; field_simp; ring
  rw [hε_eq]
  have hmul : M * (2 * max M 1)⁻¹ ≤ max M 1 * (2 * max M 1)⁻¹ := by gcongr
  have hhalf : max M 1 * (2 * max M 1)⁻¹ = 1 / 2 := by field_simp
  linarith

private lemma setIntegral_id_ball_zero_one :
    ∫ z in Metric.ball (0 : ℝ) 1, z = 0 := by
  rw [← integral_indicator measurableSet_ball]
  have heq :
      ∫ z : ℝ, (Metric.ball (0 : ℝ) 1).indicator id (-z) =
        ∫ z : ℝ, (Metric.ball (0 : ℝ) 1).indicator id z :=
    integral_neg_eq_self ((Metric.ball (0 : ℝ) 1).indicator id) volume
  have hneg :
      (fun z : ℝ ↦ (Metric.ball (0 : ℝ) 1).indicator id (-z)) =
        fun z : ℝ ↦ -((Metric.ball (0 : ℝ) 1).indicator id z) := by
    ext z
    by_cases hz : z ∈ Metric.ball (0 : ℝ) 1
    · have hnz : -z ∈ Metric.ball (0 : ℝ) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp [hz, hnz]
    · have hnz : -z ∉ Metric.ball (0 : ℝ) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp [hz, hnz]
  rw [hneg, integral_neg] at heq
  change ∫ z : ℝ, (Metric.ball (0 : ℝ) 1).indicator id z = 0
  linarith

/-- Sharpness witness for the uniform bound `‖h z‖ ≤ L`: for the unbounded function `h z = z ^ 2`
on `ℝ`, `ballMollify h 1 x - ballMollify h 1 0 = x ^ 2` is not globally Lipschitz, while scaling
`1_{[0, ∞)}` by `L > 0` witnesses exact linear dependence on `L / (2 * ε)`. -/
theorem ballMollify_bound_sharpness_witness :
    (∀ x : ℝ, ballMollify (fun z : ℝ ↦ z ^ 2) 1 x - ballMollify (fun z : ℝ ↦ z ^ 2) 1 0 =
        x ^ 2) ∧
      (∀ K : ℝ, ∃ x y : ℝ,
        K * ‖x - y‖ < ‖ballMollify (fun z : ℝ ↦ z ^ 2) 1 x -
          ballMollify (fun z : ℝ ↦ z ^ 2) 1 y‖) ∧
      (∀ L ε : ℝ, 0 < L → 0 < ε →
        let hL : ℝ → ℝ := fun z ↦ L * Set.indicator (Set.Ici 0) (fun _ ↦ 1) z
        (∀ z, ‖hL z‖ ≤ L) ∧
          ‖ballMollify hL ε ε - ballMollify hL ε (-ε)‖ = (L / (2 * ε)) * ‖ε - (-ε)‖) := by
  have hsq : ∀ x : ℝ,
      ballMollify (fun z : ℝ ↦ z ^ 2) 1 x - ballMollify (fun z : ℝ ↦ z ^ 2) 1 0 = x ^ 2 := by
    intro x
    have hint (w : ℝ) :
        IntegrableOn (fun z : ℝ ↦ (w + z) ^ 2) (Metric.ball (0 : ℝ) 1) volume :=
      ((continuous_const.add continuous_id).pow 2).continuousOn.integrableOn_Icc.mono_set
        (fun z hz ↦ by rw [Real.ball_eq_Ioo] at hz; exact ⟨hz.1.le, hz.2.le⟩)
    rw [ballMollify_real_eq, ballMollify_real_eq, ← mul_sub, ← integral_sub (hint x) (hint 0)]
    have hpoly :
        (∫ z in Metric.ball (0 : ℝ) 1, ((x + z) ^ 2 - (0 + z) ^ 2)) =
          ∫ z in Metric.ball (0 : ℝ) 1, (x ^ 2 + (2 * x) * z) := by
      refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
      ring
    have hint1 : IntegrableOn (fun _ : ℝ ↦ x ^ 2) (Metric.ball (0 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    have hint2 : IntegrableOn (fun z : ℝ ↦ (2 * x) * z) (Metric.ball (0 : ℝ) 1) volume :=
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
        (a := -1) (b := 1)).mono_set
        (fun z hz ↦ by
          rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hz
          exact ⟨hz.1.le, hz.2.le⟩)
    rw [hpoly, integral_add hint1 hint2, setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_ball, ENNReal.toReal_ofReal (by norm_num), integral_const_mul,
      setIntegral_id_ball_zero_one, mul_zero, add_zero]
    ring
  refine ⟨hsq, fun K ↦ ?_, fun L ε hL hε ↦ ?_⟩
  · set x : ℝ := max K 0 + 1
    refine ⟨x, 0, ?_⟩
    have hx_pos : 0 < x := by positivity
    rw [hsq x, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx_pos,
      abs_of_pos (sq_pos_of_pos hx_pos)]
    have hKx : K < x := by linarith [le_max_left K 0]
    nlinarith
  · dsimp only
    set hLfn : ℝ → ℝ := fun z ↦ L * Set.indicator (Set.Ici 0) (fun _ ↦ 1) z
    have hbd : ∀ z, ‖hLfn z‖ ≤ L := fun z ↦ by
      by_cases hz : z ∈ Set.Ici 0 <;> simp [hLfn, hz, Real.norm_eq_abs, abs_of_pos hL, hL.le]
    have hsm : hLfn = L • Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)) := by
      ext z; simp [hLfn, smul_eq_mul]
    refine ⟨hbd, ?_⟩
    rw [hsm, ballMollify_smul, ballMollify_smul,
      ballMollify_step_real_eq hε (⟨by linarith, le_rfl⟩ : ε ∈ Set.Icc (-ε) ε),
      ballMollify_step_real_eq hε (⟨le_rfl, by linarith⟩ : -ε ∈ Set.Icc (-ε) ε)]
    have hdiff :
        L • ((ε + ε) / (2 * ε)) - L • ((-ε + ε) / (2 * ε)) = L := by
      simp only [smul_eq_mul]; field_simp [hε.ne']; ring
    rw [hdiff, Real.norm_eq_abs, abs_of_pos hL, Real.norm_eq_abs,
      show ε - -ε = 2 * ε by ring, abs_of_pos (by linarith)]
    field_simp [hε.ne']

end Witnesses

end MeasureTheory
