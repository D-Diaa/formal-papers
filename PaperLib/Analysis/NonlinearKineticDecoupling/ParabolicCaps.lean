module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParabolicRescaling
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Smooth Paraboloid Cap Multipliers, Packing, and Coloring

This module defines ball caps `paraboloidBallCap`, smooth frequency-cap multipliers `capBump`,
inverse-Fourier kernels `capKernel` with exact uniform $L^1$ norm and rapid dual-tube decay,
and combinatorial packing and modulo-coloring bounds for separated cap sets.

## Main declarations

* Ball caps and witnesses: `MeasureTheory.paraboloidBallCap`,
  `MeasureTheory.mem_paraboloidBallCap_iff`, `MeasureTheory.exists_mem_paraboloidBallCap`,
  `MeasureTheory.exists_not_mem_paraboloidBallCap`,
  `MeasureTheory.mem_paraboloidBallCap_parabolicAffine_iff`.
* Smooth cap multipliers and kernels: `MeasureTheory.capBumpFun0`, `MeasureTheory.capBump0`,
  `MeasureTheory.capKernel0`, `MeasureTheory.capBump`, `MeasureTheory.capKernel`,
  `MeasureTheory.capBump_eq_one_of_mem`, `MeasureTheory.tsupport_capBump_subset`,
  `MeasureTheory.disjoint_tsupport_capBump_sixteen`, `MeasureTheory.capKernel_apply`,
  `MeasureTheory.eLpNorm_capKernel_one`, `MeasureTheory.norm_capKernel_le_decay`,
  `MeasureTheory.conv_capKernel_eq_self`, `MeasureTheory.tsupport_fourier_conv_capKernel_subset`.
* Packing, separated configurations, and coloring: `MeasureTheory.card_le_of_separated`,
  `MeasureTheory.IsSeparatedBallCaps`, `MeasureTheory.isSeparatedBallCaps_iff`,
  `MeasureTheory.exists_isSeparatedBallCaps`, `MeasureTheory.exists_not_isSeparatedBallCaps`,
  `MeasureTheory.card_le_of_isSeparatedBallCaps`, `MeasureTheory.exists_coloring_separated`.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace Real ContDiff

namespace MeasureTheory

section CapMultipliers

/-- Ball-cap neighborhood `paraboloidBallCap d c δ` of radius `δ^{1/2}` and thickness `δ`
centered at `c ∈ ℝ^{d-1}` on the elliptic paraboloid. -/
def paraboloidBallCap (d : ℕ) (c : EuclideanSpace ℝ (Fin (d - 1))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ζ | ‖euclidInit ζ - c‖ ≤ δ ^ (1 / 2 : ℝ) ∧ |euclidLast ζ - ‖euclidInit ζ‖ ^ 2| ≤ δ}

/-- Membership characterization for `paraboloidBallCap d c δ`. -/
@[simp]
lemma mem_paraboloidBallCap_iff {d : ℕ} {c : EuclideanSpace ℝ (Fin (d - 1))} {δ : ℝ}
    {ζ : EuclideanSpace ℝ (Fin d)} :
    ζ ∈ paraboloidBallCap d c δ ↔
      ‖euclidInit ζ - c‖ ≤ δ ^ (1 / 2 : ℝ) ∧ |euclidLast ζ - ‖euclidInit ζ‖ ^ 2| ≤ δ := Iff.rfl

/-- Non-vacuity witness: for every `1 ≤ d`, center `c`, and `0 ≤ δ`, the paraboloid point
`(c, ‖c‖ ^ 2)` belongs to `paraboloidBallCap d c δ`. -/
lemma exists_mem_paraboloidBallCap {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ ζ : EuclideanSpace ℝ (Fin d), ζ ∈ paraboloidBallCap d c δ := by
  refine ⟨euclidSnoc c (‖c‖ ^ 2), ?_⟩
  have hd0 : 0 < d := hd
  rw [mem_paraboloidBallCap_iff, euclidInit_euclidSnoc, euclidLast_euclidSnoc hd0,
    sub_self, norm_zero, sub_self, abs_zero]
  exact ⟨Real.rpow_nonneg hδ _, hδ⟩

/-- Non-tautology witness: for every `1 ≤ d`, center `c`, and `0 ≤ δ`, there exists a point in
`ℝ^d` outside `paraboloidBallCap d c δ`. -/
lemma exists_not_mem_paraboloidBallCap {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ ζ : EuclideanSpace ℝ (Fin d), ζ ∉ paraboloidBallCap d c δ := by
  refine ⟨euclidSnoc c (‖c‖ ^ 2 + δ + 1), ?_⟩
  have hd0 : 0 < d := hd
  rw [mem_paraboloidBallCap_iff, euclidInit_euclidSnoc, euclidLast_euclidSnoc hd0]
  rintro ⟨_, hlast⟩
  have hval : ‖c‖ ^ 2 + δ + 1 - ‖c‖ ^ 2 = δ + 1 := by ring
  rw [hval, abs_of_pos (by linarith)] at hlast
  linarith

/-- Parabolic affine rescaling `parabolicAffine hd c₀ hσ` maps `paraboloidBallCap d c δ` onto
the rescaled ball cap at center `σ⁻¹ • (c - c₀)` and scale `δ / σ ^ 2`. -/
lemma mem_paraboloidBallCap_parabolicAffine_iff {d : ℕ} (hd : 0 < d)
    (c₀ c : EuclideanSpace ℝ (Fin (d - 1))) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    parabolicAffine hd c₀ hσ ζ ∈ paraboloidBallCap d (σ⁻¹ • (c - c₀)) (δ / σ ^ 2) ↔
      ζ ∈ paraboloidBallCap d c δ := by
  rw [mem_paraboloidBallCap_iff, mem_paraboloidBallCap_iff, parabolicAffine_offset,
    euclidInit_parabolicAffine]
  have h1 : σ⁻¹ • (euclidInit ζ - c₀) - σ⁻¹ • (c - c₀) = σ⁻¹ • (euclidInit ζ - c) := by
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hsqrt : (δ / σ ^ 2) ^ (1 / 2 : ℝ) = σ⁻¹ * δ ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hδ.le (sq_nonneg σ), ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    norm_num [div_eq_inv_mul]
  rw [h1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ, hsqrt,
    mul_le_mul_iff_right₀ (inv_pos.mpr hσ), abs_mul, abs_of_pos (by positivity : 0 < σ⁻¹ ^ 2),
    inv_pow, div_eq_inv_mul δ (σ ^ 2), mul_le_mul_iff_right₀ (inv_pos.mpr (sq_pos_of_pos hσ))]

/-- Reference radial smooth bump function (`rIn = 3/8`, `rOut = 7/16`) on `ℝ^d`. -/
noncomputable def capBumpFun0 (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 3 / 8
  rOut := 7 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Reference smooth radial bump on `ℝ^d`, equal to `1` on `closedBall 0 (3/8)` and supported in
`closedBall 0 (7/16)`. -/
noncomputable def capBump0 (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((capBumpFun0 d).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (capBumpFun0 d).contDiff)

/-- Reference inverse-Fourier kernel `𝓕⁻ (capBump0 d)` on `ℝ^d`. -/
noncomputable def capKernel0 (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  𝓕⁻ (capBump0 d)

/-- Pointwise evaluation formula for the reference radial bump `capBump0 d`. -/
@[simp]
lemma capBump0_apply (d : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
    capBump0 d η = ((capBumpFun0 d η : ℝ) : ℂ) := rfl

/-- Pointwise unit upper bound `‖capBump0 d η‖ ≤ 1`. -/
lemma norm_capBump0_le_one (d : ℕ) (η : EuclideanSpace ℝ (Fin d)) : ‖capBump0 d η‖ ≤ 1 := by
  rw [capBump0_apply, Complex.norm_real, Real.norm_of_nonneg (capBumpFun0 d).nonneg]
  exact (capBumpFun0 d).le_one

/-- Smooth frequency-cap multiplier `capBump hd c hδ` adapted to `paraboloidBallCap d c δ`. -/
noncomputable def capBump {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let σ := δ ^ (1 / 2 : ℝ)
  let hσ : 0 < σ := Real.rpow_pos_of_pos hδ _
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.subRight (euclidSnoc c (‖c‖ ^ 2))).trans (parabolicLinEquiv hd c hσ).toHomeomorph
  have hsupp : HasCompactSupport (fun ξ ↦ capBump0 d (parabolicAffine hd c hσ ξ)) :=
    ((capBumpFun0 d).hasCompactSupport.comp_left Complex.ofReal_zero).comp_homeomorph e
  have hdiff : ContDiff ℝ ∞ (fun ξ ↦ capBump0 d (parabolicAffine hd c hσ ξ)) :=
    (capBump0 d).smooth'.comp ((parabolicLinEquiv hd c hσ).contDiff.comp
      (contDiff_id.sub contDiff_const))
  hsupp.toSchwartzMap hdiff

/-- Smooth inverse-Fourier kernel `𝓕⁻ (capBump hd c hδ)` adapted to `paraboloidBallCap d c δ`. -/
noncomputable def capKernel {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  𝓕⁻ (capBump hd c hδ)

/-- Pointwise evaluation formula for `capBump hd c hδ` via `capBump0` and `parabolicAffine`. -/
@[simp]
lemma capBump_apply {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin d)) :
    capBump hd c hδ ξ = capBump0 d (parabolicAffine hd c (Real.rpow_pos_of_pos hδ (1 / 2)) ξ) :=
  rfl

/-- Pointwise unit upper bound `‖capBump hd c hδ ξ‖ ≤ 1`. -/
lemma norm_capBump_le_one {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖capBump hd c hδ ξ‖ ≤ 1 :=
  norm_capBump0_le_one d _

/-- `capBump hd c hδ` equals `1` on the inner ball cap `paraboloidBallCap d c (δ / 16)`. -/
lemma capBump_eq_one_of_mem {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ paraboloidBallCap d c (δ / 16)) :
    capBump hd c hδ ξ = 1 := by
  let σ := δ ^ (1 / 2 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hδ _
  let η := parabolicAffine hd c hσ ξ
  have hσ2 : σ ^ 2 = δ := by
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hδ.le]; norm_num
  have hη_init : ‖euclidInit η‖ ≤ 1 / 4 := by
    rw [euclidInit_parabolicAffine, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ]
    have h1 : ‖euclidInit ξ - c‖ ≤ (δ / 16) ^ (1 / 2 : ℝ) := hξ.1
    have h2 : (δ / 16) ^ (1 / 2 : ℝ) = σ / 4 := by
      rw [Real.div_rpow hδ.le (by norm_num : (0 : ℝ) ≤ 16)]
      have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast 4 2,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h16]
    calc σ⁻¹ * ‖euclidInit ξ - c‖ ≤ σ⁻¹ * (σ / 4) := by gcongr; exact h1.trans_eq h2
      _ = 1 / 4 := by field_simp [hσ.ne']
  have hη_off : |euclidLast η - ‖euclidInit η‖ ^ 2| ≤ 1 / 16 := by
    rw [parabolicAffine_offset, abs_mul, abs_of_pos (by positivity : 0 < σ⁻¹ ^ 2), inv_pow, hσ2]
    calc δ⁻¹ * |euclidLast ξ - ‖euclidInit ξ‖ ^ 2| ≤ δ⁻¹ * (δ / 16) := by gcongr; exact hξ.2
      _ = 1 / 16 := by field_simp [hδ.ne']
  have hη_last : |euclidLast η| ≤ 1 / 8 := by
    have h1 : |euclidLast η| ≤ |euclidLast η - ‖euclidInit η‖ ^ 2| + ‖euclidInit η‖ ^ 2 := by
      have := abs_add_le (euclidLast η - ‖euclidInit η‖ ^ 2) (‖euclidInit η‖ ^ 2)
      rw [sub_add_cancel, abs_of_nonneg (sq_nonneg ‖euclidInit η‖)] at this
      exact this
    nlinarith [norm_nonneg (euclidInit η)]
  have hη_norm : ‖η‖ ≤ 3 / 8 := by
    have hsq : ‖η‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
      rw [norm_sq_eq_euclidInit_add_last hd η, ← sq_abs (euclidLast η)]
      nlinarith [norm_nonneg (euclidInit η), abs_nonneg (euclidLast η)]
    nlinarith [norm_nonneg η]
  rw [capBump_apply, capBump0_apply]
  have hone : capBumpFun0 d η = 1 :=
    (capBumpFun0 d).one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, capBumpFun0] using hη_norm)
  change ((capBumpFun0 d η : ℝ) : ℂ) = 1
  rw [hone, Complex.ofReal_one]

/-- Tight horizontal and vertical bounds on points in the topological support of
`capBump hd c hδ`. -/
lemma tsupport_capBump_subset_norm {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ tsupport (capBump hd c hδ : EuclideanSpace ℝ (Fin d) → ℂ)) :
    ‖euclidInit ξ - c‖ ≤ (7 / 16 : ℝ) * δ ^ (1 / 2 : ℝ) ∧
      |euclidLast ξ - ‖euclidInit ξ‖ ^ 2| ≤ δ := by
  let σ := δ ^ (1 / 2 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hδ _
  have hσ2 : σ ^ 2 = δ := by
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hδ.le]; norm_num
  have hsub : tsupport (capBump hd c hδ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      (parabolicAffine hd c hσ) ⁻¹' Metric.closedBall 0 (7 / 16) := by
    refine closure_minimal (fun w hw ↦ ?_)
      (Metric.isClosed_closedBall.preimage ((parabolicLinEquiv hd c hσ).continuous.comp
        (continuous_id.sub continuous_const)))
    have hne : capBumpFun0 d (parabolicAffine hd c hσ w) ≠ 0 := by
      intro h0
      apply hw
      rw [capBump_apply, capBump0_apply]
      change ((capBumpFun0 d (parabolicAffine hd c hσ w) : ℝ) : ℂ) = 0
      rw [h0, Complex.ofReal_zero]
    have hmem : parabolicAffine hd c hσ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        (7 / 16) := by
      have := subset_tsupport (capBumpFun0 d) hne
      rwa [(capBumpFun0 d).tsupport_eq] at this
    exact hmem
  have hη : ‖parabolicAffine hd c hσ ξ‖ ≤ 7 / 16 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hξ
  have hinit : ‖euclidInit (parabolicAffine hd c hσ ξ)‖ ≤ 7 / 16 :=
    (norm_euclidInit_le hd _).trans hη
  have hlast : |euclidLast (parabolicAffine hd c hσ ξ)| ≤ 7 / 16 :=
    (abs_euclidLast_le hd _).trans hη
  constructor
  · rw [euclidInit_parabolicAffine, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ] at hinit
    calc ‖euclidInit ξ - c‖ = σ * (σ⁻¹ * ‖euclidInit ξ - c‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
      _ ≤ σ * (7 / 16) := mul_le_mul_of_nonneg_left hinit hσ.le
      _ = (7 / 16 : ℝ) * σ := mul_comm _ _
  · have hoff : |euclidLast (parabolicAffine hd c hσ ξ) -
        ‖euclidInit (parabolicAffine hd c hσ ξ)‖ ^ 2| ≤ 1 := by
      calc |euclidLast (parabolicAffine hd c hσ ξ) -
              ‖euclidInit (parabolicAffine hd c hσ ξ)‖ ^ 2|
          ≤ |euclidLast (parabolicAffine hd c hσ ξ)| +
              |‖euclidInit (parabolicAffine hd c hσ ξ)‖ ^ 2| := abs_sub _ _
        _ = |euclidLast (parabolicAffine hd c hσ ξ)| +
              ‖euclidInit (parabolicAffine hd c hσ ξ)‖ ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg ‖euclidInit (parabolicAffine hd c hσ ξ)‖)]
        _ ≤ 7 / 16 + (7 / 16) ^ 2 := by
            nlinarith [norm_nonneg (euclidInit (parabolicAffine hd c hσ ξ))]
        _ ≤ 1 := by norm_num
    rw [parabolicAffine_offset, abs_mul, abs_of_pos (by positivity : 0 < σ⁻¹ ^ 2),
      inv_pow, hσ2] at hoff
    calc |euclidLast ξ - ‖euclidInit ξ‖ ^ 2| = δ * (δ⁻¹ * |euclidLast ξ - ‖euclidInit ξ‖ ^ 2|) := by
          rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hoff hδ.le
      _ = δ := mul_one _

/-- The topological support of `capBump hd c hδ` is contained in `paraboloidBallCap d c δ`. -/
lemma tsupport_capBump_subset {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    tsupport (capBump hd c hδ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ := by
  intro ξ hξ
  obtain ⟨h1, h2⟩ := tsupport_capBump_subset_norm hd c hδ hξ
  exact ⟨h1.trans (by nlinarith [Real.rpow_pos_of_pos hδ (1 / 2 : ℝ)]), h2⟩

/-- Centers separated by `4 * δ^{1/2}` have disjoint dilated cap multipliers at scale `16 * δ`. -/
lemma disjoint_tsupport_capBump_sixteen {d : ℕ} (hd : 0 < d)
    {c₁ c₂ : EuclideanSpace ℝ (Fin (d - 1))} {δ : ℝ} (hδ : 0 < δ)
    (hsep : 4 * δ ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖) :
    Disjoint (tsupport (capBump hd c₁ (by positivity : 0 < 16 * δ) :
        EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport (capBump hd c₂ (by positivity : 0 < 16 * δ) :
        EuclideanSpace ℝ (Fin d) → ℂ)) := by
  rw [Set.disjoint_left]
  intro ξ h1 h2
  have h16 : (16 * δ) ^ (1 / 2 : ℝ) = 4 * δ ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hδ.le, show (16 : ℝ) = 4 ^ 2 by norm_num,
      ← Real.rpow_natCast 4 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hb1 := (tsupport_capBump_subset_norm hd c₁ (by positivity) h1).1
  have hb2 := (tsupport_capBump_subset_norm hd c₂ (by positivity) h2).1
  rw [h16] at hb1 hb2
  have htri : ‖c₁ - c₂‖ ≤ ‖euclidInit ξ - c₁‖ + ‖euclidInit ξ - c₂‖ := by
    calc ‖c₁ - c₂‖ = ‖(euclidInit ξ - c₂) - (euclidInit ξ - c₁)‖ := by abel_nf
      _ ≤ ‖euclidInit ξ - c₂‖ + ‖euclidInit ξ - c₁‖ := norm_sub_le _ _
      _ = ‖euclidInit ξ - c₁‖ + ‖euclidInit ξ - c₂‖ := add_comm _ _
  linarith [Real.rpow_pos_of_pos hδ (1 / 2 : ℝ)]

/-- Explicit spatial formula for `capKernel hd c hδ` in terms of `capKernel0 d` and
`parabolicDualLinEquiv`. -/
lemma capKernel_apply {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    capKernel hd c hδ x =
      (((δ ^ (1 / 2 : ℝ)) ^ (d + 1) : ℝ) : ℂ) * (𝐞 ⟪x, euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) *
        capKernel0 d (parabolicDualLinEquiv hd c (Real.rpow_pos_of_pos hδ (1 / 2)) x) := by
  let σ := δ ^ (1 / 2 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hδ _
  let ζ := euclidSnoc c (‖c‖ ^ 2)
  rw [capKernel, SchwartzMap.fourierInv_coe, capKernel0, SchwartzMap.fourierInv_coe]
  change 𝓕⁻ (fun ξ ↦ capBump0 d (parabolicLinEquiv hd c hσ (ξ - ζ))) x = _
  rw [Real.fourierInv_eq]
  have hshift := integral_add_right_eq_self
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      𝐞 ⟪ξ, x⟫ • capBump0 d (parabolicLinEquiv hd c hσ (ξ - ζ))) ζ
  rw [← hshift]
  simp_rw [add_sub_cancel_right]
  have hsplit : (∫ u : EuclideanSpace ℝ (Fin d),
      𝐞 ⟪u + ζ, x⟫ • capBump0 d (parabolicLinEquiv hd c hσ u)) =
      (𝐞 ⟪x, ζ⟫ : ℂ) * 𝓕⁻ ((capBump0 d : EuclideanSpace ℝ (Fin d) → ℂ) ∘
        parabolicLinEquiv hd c hσ) x := by
    rw [Real.fourierInv_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Circle.smul_def, Circle.smul_def, inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul,
      real_inner_comm ζ x]
    ring
  rw [hsplit, ContinuousLinearEquiv.fourierInv_comp (parabolicLinEquiv hd c hσ)]
  have hdet : |(parabolicLinEquiv hd c hσ).toLinearEquiv.toLinearMap.det|⁻¹ = σ ^ (d + 1) := by
    rw [det_parabolicLinEquiv hd c hσ, abs_of_pos (by positivity), inv_pow, inv_inv]
  rw [hdet, adjoint_parabolicLinEquiv_symm hd c hσ]
  change (𝐞 ⟪x, ζ⟫ : ℂ) * (σ ^ (d + 1) • 𝓕⁻ (capBump0 d : EuclideanSpace ℝ (Fin d) → ℂ)
    (parabolicDualLinEquiv hd c hσ x)) = _
  rw [Complex.real_smul]
  change (𝐞 ⟪x, ζ⟫ : ℂ) * (((σ ^ (d + 1) : ℝ) : ℂ) *
    𝓕⁻ (capBump0 d : EuclideanSpace ℝ (Fin d) → ℂ) (parabolicDualLinEquiv hd c hσ x)) =
    ((σ ^ (d + 1) : ℝ) : ℂ) * (𝐞 ⟪x, ζ⟫ : ℂ) *
      𝓕⁻ (capBump0 d : EuclideanSpace ℝ (Fin d) → ℂ) (parabolicDualLinEquiv hd c hσ x)
  ring

/-- The `L^1` norm of `capKernel hd c hδ` equals that of the reference kernel `capKernel0 d`,
uniformly in `c` and `δ > 0`. -/
lemma eLpNorm_capKernel_one {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    eLpNorm (capKernel hd c hδ : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume =
      eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume := by
  let σ := δ ^ (1 / 2 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hδ _
  have hnorm : ∀ x, ‖capKernel hd c hδ x‖ =
      ‖((σ ^ (d + 1) : ℝ) : ℂ) * capKernel0 d (parabolicDualLinEquiv hd c hσ x)‖ := by
    intro x
    rw [capKernel_apply hd c hδ x, norm_mul, norm_mul, Circle.norm_coe, mul_one, norm_mul]
  have hmeas_g : AEStronglyMeasurable
      (fun x ↦ ((σ ^ (d + 1) : ℝ) : ℂ) * capKernel0 d (parabolicDualLinEquiv hd c hσ x)) volume :=
    (continuous_const.mul
      ((capKernel0 d).continuous.comp (parabolicDualLinEquiv hd c hσ).continuous)
      ).aestronglyMeasurable
  rw [eLpNorm_congr_norm_ae (capKernel hd c hδ).continuous.aestronglyMeasurable
    hmeas_g (ae_of_all _ hnorm)]
  have hsmul : (fun x ↦ ((σ ^ (d + 1) : ℝ) : ℂ) * capKernel0 d (parabolicDualLinEquiv hd c hσ x)) =
      ((σ ^ (d + 1) : ℝ) : ℂ) • (⇑(capKernel0 d) ∘ parabolicDualLinEquiv hd c hσ) := by
    ext x; simp [smul_eq_mul]
  rw [hsmul, eLpNorm_const_smul,
    Measure.eLpNorm_comp_continuousLinearEquiv volume (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ)
      (parabolicDualLinEquiv hd c hσ) 1,
    det_parabolicDualLinEquiv hd c hσ]
  simp only [div_one, ENNReal.toReal_one, ENNReal.rpow_one, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hσ.le _), abs_inv, abs_of_pos (pow_pos hσ _)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hσ.le _),
    mul_inv_cancel₀ (pow_ne_zero _ hσ.ne'), ENNReal.ofReal_one, one_mul]

/-- Rapid dual-tube decay of `capKernel hd c hδ`, uniform in `c` and `δ > 0`. -/
lemma norm_capKernel_le_decay {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ∃ C > (0 : ℝ), ∀ (c : EuclideanSpace ℝ (Fin (d - 1))) {δ : ℝ} (hδ : 0 < δ)
      (x : EuclideanSpace ℝ (Fin d)),
      ‖capKernel hd c hδ x‖ ≤
        C * δ ^ (((d : ℝ) + 1) / 2) *
          (1 + ‖parabolicDualLinEquiv hd c (Real.rpow_pos_of_pos hδ (1 / 2)) x‖) ^ (-(M : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := (capKernel0 d).decay' M 0
  obtain ⟨C1, hC1⟩ := (capKernel0 d).decay' 0 0
  have hC1' : ∀ z, ‖capKernel0 d z‖ ≤ C1 := fun z ↦ by
    have h := hC1 z
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have hC0' : ∀ z, ‖z‖ ^ M * ‖capKernel0 d z‖ ≤ C₀ := fun z ↦ by
    have h := hC₀ z
    simp only [norm_iteratedFDeriv_zero] at h
    exact h
  refine ⟨max (max C1 C₀) 1 * (2 ^ M : ℝ), by positivity, fun c δ hδ x ↦ ?_⟩
  let σ := δ ^ (1 / 2 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hδ _
  let y := parabolicDualLinEquiv hd c hσ x
  have hpow_eq : σ ^ (d + 1) = δ ^ (((d : ℝ) + 1) / 2) := by
    rw [← Real.rpow_natCast σ (d + 1), ← Real.rpow_mul hδ.le]
    push_cast; congr 1; ring
  have hdec : (1 + ‖y‖) ^ M * ‖capKernel0 d y‖ ≤ max (max C1 C₀) 1 * (2 ^ M : ℝ) := by
    by_cases hy : ‖y‖ ≤ 1
    · have h1 : (1 + ‖y‖) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
      calc (1 + ‖y‖) ^ M * ‖capKernel0 d y‖ ≤ 2 ^ M * C1 :=
            mul_le_mul h1 (hC1' y) (norm_nonneg _) (by positivity)
        _ ≤ 2 ^ M * max (max C1 C₀) 1 := by
            gcongr; exact (le_max_left C1 C₀).trans (le_max_left _ _)
        _ = max (max C1 C₀) 1 * 2 ^ M := mul_comm _ _
    · push Not at hy
      have h1 : (1 + ‖y‖) ^ M ≤ (2 * ‖y‖) ^ M :=
        pow_le_pow_left₀ (by positivity) (by linarith) M
      calc (1 + ‖y‖) ^ M * ‖capKernel0 d y‖ ≤ (2 * ‖y‖) ^ M * ‖capKernel0 d y‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = 2 ^ M * (‖y‖ ^ M * ‖capKernel0 d y‖) := by rw [mul_pow]; ring
        _ ≤ 2 ^ M * C₀ := by gcongr; exact hC0' y
        _ ≤ 2 ^ M * max (max C1 C₀) 1 := by
            gcongr; exact (le_max_right C1 C₀).trans (le_max_left _ _)
        _ = max (max C1 C₀) 1 * 2 ^ M := mul_comm _ _
  have hpos : 0 < 1 + ‖y‖ := by positivity
  have hbound : ‖capKernel0 d y‖ ≤
      max (max C1 C₀) 1 * (2 ^ M : ℝ) * (1 + ‖y‖) ^ (-(M : ℝ)) := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hpos M)).mpr (by rw [mul_comm]; exact hdec)
  rw [capKernel_apply, norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
  change ‖σ ^ (d + 1)‖ * ‖capKernel0 d y‖ ≤ _
  rw [Real.norm_of_nonneg (pow_nonneg hσ.le _), hpow_eq]
  calc δ ^ (((d : ℝ) + 1) / 2) * ‖capKernel0 d y‖
      ≤ δ ^ (((d : ℝ) + 1) / 2) *
          (max (max C1 C₀) 1 * (2 ^ M : ℝ) * (1 + ‖y‖) ^ (-(M : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = max (max C1 C₀) 1 * (2 ^ M : ℝ) * δ ^ (((d : ℝ) + 1) / 2) *
          (1 + ‖y‖) ^ (-(M : ℝ)) := by ring

/-- Convolution with the dilated kernel `capKernel` at scale `16 * δ` acts as the identity on
Schwartz functions Fourier-supported in `paraboloidBallCap d c δ`. -/
lemma conv_capKernel_eq_self {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {δ : ℝ} (hδ : 0 < δ) {g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hg : tsupport ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      paraboloidBallCap d c δ) :
    (⇑(capKernel hd c (by positivity : 0 < 16 * δ)) ⋆[lsmul ℂ ℂ, volume] ⇑g) = ⇑g := by
  have h16 : (16 * δ) / 16 = δ := by ring
  have hmult : SchwartzMap.fourierMultiplierCLM ℂ (capBump hd c (by positivity : 0 < 16 * δ)) g =
      g := by
    rw [SchwartzMap.fourierMultiplierCLM_apply]
    have hsmul : SchwartzMap.smulLeftCLM ℂ (capBump hd c (by positivity : 0 < 16 * δ)) (𝓕 g) =
        𝓕 g := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply
        (capBump hd c (by positivity : 0 < 16 * δ)).hasTemperateGrowth]
      by_cases hξ : (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ = 0
      · simp [hξ]
      · have hmem : ξ ∈ paraboloidBallCap d c ((16 * δ) / 16) := by
          rw [h16]; exact hg (subset_tsupport _ hξ)
        rw [capBump_eq_one_of_mem hd c (by positivity) hmem, one_smul]
    rw [hsmul, FourierPair.fourierInv_fourier_eq]
  ext x
  have hconv := congrFun (congrArg DFunLike.coe hmult) x
  rw [SchwartzMap.fourierMultiplierCLM_eq_convolution, SchwartzMap.convolution_apply] at hconv
  exact hconv

/-- Applying the Fourier multiplier `capBump hd c hδ` localizes Fourier support into
`paraboloidBallCap d c δ`. -/
lemma tsupport_fourier_conv_capKernel_subset {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) {δ : ℝ} (hδ : 0 < δ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tsupport ((𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (capBump hd c hδ) g) :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      paraboloidBallCap d c δ := by
  have hF : ((𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (capBump hd c hδ) g) :
      𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) =
      fun ξ ↦ capBump hd c hδ ξ * (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
    ext ξ
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (capBump hd c hδ).hasTemperateGrowth, smul_eq_mul]
  rw [hF]
  refine (closure_minimal (fun ξ hξ ↦ subset_tsupport _ (left_ne_zero_of_mul hξ))
    (isClosed_tsupport _)).trans (tsupport_capBump_subset hd c hδ)

end CapMultipliers

section PackingAndColoring

/-- Integer-grid packing bound: any finite `r`-separated subset of `closedBall 0 R` in `ℝ^m` has
cardinality at most `(2 * ⌈2 * R * (m + 1) / r⌉₊ + 2) ^ m`. -/
theorem card_le_of_separated {m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin m))}
    {R r : ℝ} (_hR : 0 ≤ R) (hr : 0 < r)
    (hball : ∀ x ∈ S, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ ‖x - y‖) :
    S.card ≤ (2 * ⌈2 * R * ((m : ℝ) + 1) / r⌉₊ + 2) ^ m := by
  let h : ℝ := r / (2 * ((m : ℝ) + 1))
  have hh : 0 < h := by positivity
  let M : ℕ := ⌈2 * R * ((m : ℝ) + 1) / r⌉₊
  let q : EuclideanSpace ℝ (Fin m) → (Fin m → ℤ) := fun x i ↦ ⌊x i / h⌋
  have hinj : Set.InjOn q S := by
    intro x hx y hy hq
    by_contra hne
    have hcoord : ∀ i : Fin m, |x i - y i| ≤ h := by
      intro i
      have hqi : ⌊x i / h⌋ = ⌊y i / h⌋ := congrFun hq i
      have hx1 : (⌊x i / h⌋ : ℝ) ≤ x i / h := Int.floor_le _
      have hx2 : x i / h < (⌊x i / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hy1 : (⌊x i / h⌋ : ℝ) ≤ y i / h := hqi ▸ Int.floor_le _
      have hy2 : y i / h < (⌊x i / h⌋ : ℝ) + 1 := hqi ▸ Int.lt_floor_add_one _
      have habs : |x i / h - y i / h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos hh, div_le_one hh] at habs
      exact habs
    have hnorm : ‖x - y‖ < r := by
      have hsq : ‖x - y‖ ^ 2 ≤ (m : ℝ) * h ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin m, ‖(x - y) i‖ ^ 2
            = ∑ i : Fin m, |x i - y i| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Real.norm_eq_abs]
          _ ≤ ∑ _i : Fin m, h ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = (m : ℝ) * h ^ 2 := by simp
      have hle : (m : ℝ) * h ^ 2 < r ^ 2 := by
        have h1 : (m : ℝ) < (2 * ((m : ℝ) + 1)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : (m : ℝ) * h ^ 2 = (m : ℝ) / (2 * ((m : ℝ) + 1)) ^ 2 * r ^ 2 := by
          dsimp only [h]; field_simp [show (2 : ℝ) * ((m : ℝ) + 1) ≠ 0 by positivity]
        rw [h2]
        have hlt1 : (m : ℝ) / (2 * ((m : ℝ) + 1)) ^ 2 < 1 :=
          (div_lt_one (by positivity)).mpr h1
        nlinarith [sq_pos_of_pos hr]
      nlinarith [norm_nonneg (x - y), hr]
    exact (hsep x hx y hy hne).not_gt hnorm
  let box : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(M : ℤ) - 1) (M : ℤ)
  have hmaps : Set.MapsTo q S box := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hxi : |x i| ≤ R := by
      calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x i
        _ ≤ R := hball x hx
    have hdiv : |x i / h| ≤ (M : ℝ) := by
      rw [abs_div, abs_of_pos hh]
      calc |x i| / h ≤ R / h := div_le_div_of_nonneg_right hxi hh.le
        _ = 2 * R * ((m : ℝ) + 1) / r := by dsimp only [h]; field_simp [hr.ne']
        _ ≤ (M : ℝ) := Nat.le_ceil _
    have hle := abs_le.mp hdiv
    constructor
    · have : (-(M : ℤ) - 1 : ℝ) ≤ x i / h := by push_cast; linarith
      exact Int.le_floor.mpr (by exact_mod_cast this)
    · have hlt : x i / h < ((M : ℤ) : ℝ) + 1 := by push_cast; linarith
      have : ⌊x i / h⌋ < (M : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast hlt)
      dsimp only [q]; omega
  calc S.card ≤ box.card := Finset.card_le_card_of_injOn q hmaps hinj
    _ = (2 * M + 2) ^ m := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
        congr 1
        rw [Int.card_Icc]
        omega

/-- Separated ball-cap configuration: centers in `closedBall 0 1` pairwise separated by
`4 * δ^{1/2}`. -/
def IsSeparatedBallCaps (d : ℕ) (δ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))) : Prop :=
  (∀ c ∈ S, ‖c‖ ≤ 1) ∧ (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 4 * δ ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖)

/-- Characterization of `IsSeparatedBallCaps d δ S`. -/
@[grind =]
lemma isSeparatedBallCaps_iff {d : ℕ} {δ : ℝ} {S : Finset (EuclideanSpace ℝ (Fin (d - 1)))} :
    IsSeparatedBallCaps d δ S ↔
      (∀ c ∈ S, ‖c‖ ≤ 1) ∧ (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 4 * δ ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖) :=
  Iff.rfl

/-- Non-vacuity witness: for every `2 ≤ d` and `0 < δ ≤ 1 / 4`, there exists a separated
ball-cap configuration `S ⊆ closedBall 0 1` of cardinality `2`. -/
lemma exists_isSeparatedBallCaps {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 4) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin (d - 1))),
      IsSeparatedBallCaps d δ S ∧ S.card = 2 := by
  classical
  have hdm1 : 0 < d - 1 := by omega
  let e : EuclideanSpace ℝ (Fin (d - 1)) := EuclideanSpace.single ⟨0, hdm1⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hne : e ≠ -e := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin (d - 1)) ↦ v ⟨0, hdm1⟩) h
    simp [e] at h0
    linarith
  refine ⟨{e, -e}, ⟨?_, ?_⟩, Finset.card_pair hne⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · simp [he_norm]
    · simp [norm_neg, he_norm]
  · intro c₁ hc₁ c₂ hc₂ h12
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
    have h4 : 4 * δ ^ (1 / 2 : ℝ) ≤ 2 := by
      have hle : δ ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hδ0.le hδ (by norm_num)
      have hquarter : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (1 / 2 : ℝ) 2,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hdiff : ‖e - -e‖ = 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ e, norm_smul, Real.norm_ofNat, he_norm, mul_one]
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · exact (h12 rfl).elim
    · linarith
    · rw [norm_sub_rev]; linarith
    · exact (h12 rfl).elim

/-- Non-tautology witness: for every `2 ≤ d` and `0 < δ`, there exists a two-point
configuration in `closedBall 0 1` failing `IsSeparatedBallCaps d δ`. -/
lemma exists_not_isSeparatedBallCaps {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin (d - 1))),
      (∀ c ∈ S, ‖c‖ ≤ 1) ∧ S.card = 2 ∧ ¬ IsSeparatedBallCaps d δ S := by
  classical
  have hdm1 : 0 < d - 1 := by omega
  let e : EuclideanSpace ℝ (Fin (d - 1)) := EuclideanSpace.single ⟨0, hdm1⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  let r : ℝ := min (2 * δ ^ (1 / 2 : ℝ)) 1
  have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
  have hr_le_one : r ≤ 1 := min_le_right _ _
  have hr_lt : r < 4 * δ ^ (1 / 2 : ℝ) :=
    (min_le_left _ _).trans_lt (by linarith [Real.rpow_pos_of_pos hδ (1 / 2 : ℝ)])
  have hne : (0 : EuclideanSpace ℝ (Fin (d - 1))) ≠ r • e := by
    intro h
    have h0 := congr_arg norm h
    rw [norm_zero, norm_smul, Real.norm_of_nonneg hr_pos.le, he_norm, mul_one] at h0
    exact hr_pos.ne h0
  refine ⟨{0, r • e}, ?_, Finset.card_pair hne, ?_⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · simp
    · rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he_norm, mul_one]
      exact hr_le_one
  · intro hsep
    have hdist := hsep.2 0 (by simp) (r • e) (by simp) hne
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le, he_norm, mul_one] at hdist
    exact hr_lt.not_ge hdist

/-- Explicit cardinality bound for `IsSeparatedBallCaps d δ S` when `0 < δ ≤ 1`. -/
theorem card_le_of_isSeparatedBallCaps {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {S : Finset (EuclideanSpace ℝ (Fin (d - 1)))} (hS : IsSeparatedBallCaps d δ S) :
    (S.card : ℝ) ≤ (((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2) := by
  let σ := δ ^ (1 / 2 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hδ0 _
  have hσ1 : σ ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by norm_num)
  have hcard := card_le_of_separated zero_le_one (by positivity : 0 < 4 * σ) hS.1 hS.2
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.zero_sub, pow_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
      mul_one] at hcard ⊢
    exact_mod_cast hcard
  have hceil : (⌈2 * 1 * (((d - 1 : ℕ) : ℝ) + 1) / (4 * σ)⌉₊ : ℝ) ≤
      (((d - 1 : ℕ) : ℝ) + 1) / (2 * σ) + 1 := by
    have hnn : 0 ≤ 2 * 1 * (((d - 1 : ℕ) : ℝ) + 1) / (4 * σ) := by positivity
    have hlt := Nat.ceil_lt_add_one hnn
    have heq : 2 * 1 * (((d - 1 : ℕ) : ℝ) + 1) / (4 * σ) = (((d - 1 : ℕ) : ℝ) + 1) / (2 * σ) := by
      ring
    linarith
  have hbase : ((2 * ⌈2 * 1 * (((d - 1 : ℕ) : ℝ) + 1) / (4 * σ)⌉₊ + 2 : ℕ) : ℝ) ≤
      ((d : ℝ) + 4) * σ⁻¹ := by
    push_cast
    have hd_eq : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      rw [Nat.cast_sub hd]; simp
    have hinv : 1 ≤ σ⁻¹ := one_le_inv₀ hσ |>.mpr hσ1
    have hmul : 2 * ((((d - 1 : ℕ) : ℝ) + 1) / (2 * σ)) = (d : ℝ) * σ⁻¹ := by
      rw [hd_eq]; field_simp [hσ.ne']
    linarith
  have hrpow : (σ⁻¹) ^ (d - 1) = δ ^ (-((d - 1 : ℕ) : ℝ) / 2) := by
    rw [inv_pow, ← Real.rpow_natCast σ (d - 1), ← Real.rpow_mul hδ0.le, ← Real.rpow_neg hδ0.le]
    congr 1; ring
  calc (S.card : ℝ)
      ≤ ((2 * ⌈2 * 1 * (((d - 1 : ℕ) : ℝ) + 1) / (4 * σ)⌉₊ + 2 : ℕ) : ℝ) ^ (d - 1) := by
        exact_mod_cast hcard
    _ ≤ (((d : ℝ) + 4) * σ⁻¹) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) hbase (d - 1)
    _ = ((d : ℝ) + 4) ^ (d - 1) * (σ⁻¹) ^ (d - 1) := mul_pow _ _ _
    _ = (((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2) := by rw [hrpow]

/-- Integer-grid modulo coloring: any finite `r`-separated set `S ⊆ ℝ^m` can be colored by
`Fin m → Fin (2 * K * (m + 1) + 2)` so that distinct points of the same color are at least
`K * r`-separated. -/
theorem exists_coloring_separated {m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin m))}
    {r : ℝ} (hr : 0 < r) (K : ℕ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ ‖x - y‖) :
    ∃ col : EuclideanSpace ℝ (Fin m) → (Fin m → Fin (2 * K * (m + 1) + 2)),
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x = col y → (K : ℝ) * r ≤ ‖x - y‖ := by
  let h : ℝ := r / (2 * ((m : ℝ) + 1))
  have hh : 0 < h := by positivity
  let N : ℕ := 2 * K * (m + 1) + 2
  have hNpos : 0 < N := by omega
  let q : EuclideanSpace ℝ (Fin m) → (Fin m → ℤ) := fun x i ↦ ⌊x i / h⌋
  let col : EuclideanSpace ℝ (Fin m) → (Fin m → Fin N) :=
    fun x i ↦ ⟨(q x i % (N : ℤ)).toNat, by
      have hmod_lt : q x i % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hNpos)
      have hmod_nn : 0 ≤ q x i % (N : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hNpos.ne')
      omega⟩
  refine ⟨col, fun x hx y hy hne hcol ↦ ?_⟩
  have hqne : q x ≠ q y := by
    intro hq
    have hcoord : ∀ i : Fin m, |x i - y i| ≤ h := by
      intro i
      have hqi : ⌊x i / h⌋ = ⌊y i / h⌋ := congrFun hq i
      have hx1 : (⌊x i / h⌋ : ℝ) ≤ x i / h := Int.floor_le _
      have hx2 : x i / h < (⌊x i / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hy1 : (⌊x i / h⌋ : ℝ) ≤ y i / h := hqi ▸ Int.floor_le _
      have hy2 : y i / h < (⌊x i / h⌋ : ℝ) + 1 := hqi ▸ Int.lt_floor_add_one _
      have habs : |x i / h - y i / h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos hh, div_le_one hh] at habs
      exact habs
    have hnorm : ‖x - y‖ < r := by
      have hsq : ‖x - y‖ ^ 2 ≤ (m : ℝ) * h ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin m, ‖(x - y) i‖ ^ 2
            = ∑ i : Fin m, |x i - y i| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Real.norm_eq_abs]
          _ ≤ ∑ _i : Fin m, h ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = (m : ℝ) * h ^ 2 := by simp
      have hle : (m : ℝ) * h ^ 2 < r ^ 2 := by
        have h1 : (m : ℝ) < (2 * ((m : ℝ) + 1)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : (m : ℝ) * h ^ 2 = (m : ℝ) / (2 * ((m : ℝ) + 1)) ^ 2 * r ^ 2 := by
          dsimp only [h]; field_simp [show (2 : ℝ) * ((m : ℝ) + 1) ≠ 0 by positivity]
        rw [h2]
        have hlt1 : (m : ℝ) / (2 * ((m : ℝ) + 1)) ^ 2 < 1 :=
          (div_lt_one (by positivity)).mpr h1
        nlinarith [sq_pos_of_pos hr]
      nlinarith [norm_nonneg (x - y), hr]
    exact (hsep x hx y hy hne).not_gt hnorm
  have hex : ∃ i : Fin m, q x i ≠ q y i := Function.ne_iff.mp hqne
  obtain ⟨i, hi⟩ := hex
  have hmod_eq : q x i % (N : ℤ) = q y i % (N : ℤ) := by
    have hval := congr_arg Fin.val (congrFun hcol i)
    dsimp only [col] at hval
    have h1 : 0 ≤ q x i % (N : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hNpos.ne')
    have h2 : 0 ≤ q y i % (N : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hNpos.ne')
    omega
  have hdvd : (N : ℤ) ∣ (q x i - q y i) :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq)
  obtain ⟨t, ht⟩ := hdvd
  have htne : t ≠ 0 := fun ht0 ↦ hi (sub_eq_zero.mp (by rw [ht, ht0, mul_zero]))
  have habs_q : (N : ℤ) ≤ |q x i - q y i| := by
    rw [ht, abs_mul, abs_of_pos (by exact_mod_cast hNpos : (0 : ℤ) < N)]
    have : (1 : ℤ) ≤ |t| := Int.one_le_abs htne
    nlinarith
  have hdiff_div : (N : ℝ) - 1 ≤ |x i / h - y i / h| := by
    have hx1 : (q x i : ℝ) ≤ x i / h := Int.floor_le _
    have hx2 : x i / h < (q x i : ℝ) + 1 := Int.lt_floor_add_one _
    have hy1 : (q y i : ℝ) ≤ y i / h := Int.floor_le _
    have hy2 : y i / h < (q y i : ℝ) + 1 := Int.lt_floor_add_one _
    have habsR : (N : ℝ) ≤ |(q x i : ℝ) - (q y i : ℝ)| := by exact_mod_cast habs_q
    rcases le_or_gt (q y i) (q x i) with hle | hlt
    · have : (N : ℝ) ≤ (q x i : ℝ) - (q y i : ℝ) := by
        rwa [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hle)] at habsR
      have : (N : ℝ) - 1 ≤ x i / h - y i / h := by linarith
      exact this.trans (le_abs_self _)
    · have : (N : ℝ) ≤ (q y i : ℝ) - (q x i : ℝ) := by
        rwa [abs_sub_comm, abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hlt.le)] at habsR
      have : (N : ℝ) - 1 ≤ -(x i / h - y i / h) := by linarith
      exact this.trans (neg_le_abs _)
  rw [← sub_div, abs_div, abs_of_pos hh, le_div_iff₀ hh] at hdiff_div
  have hbound : (K : ℝ) * r ≤ ((N : ℝ) - 1) * h := by
    have hNR : (N : ℝ) - 1 = 2 * (K : ℝ) * ((m : ℝ) + 1) + 1 := by
      dsimp only [N]; push_cast; ring
    rw [hNR]
    dsimp only [h]
    have hmul : (2 * (K : ℝ) * ((m : ℝ) + 1)) * (r / (2 * ((m : ℝ) + 1))) = (K : ℝ) * r := by
      field_simp [show (2 : ℝ) * ((m : ℝ) + 1) ≠ 0 by positivity]
    nlinarith [hh]
  calc (K : ℝ) * r ≤ ((N : ℝ) - 1) * h := hbound
    _ ≤ |x i - y i| := hdiff_div
    _ = ‖(x - y) i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i

end PackingAndColoring

end MeasureTheory
