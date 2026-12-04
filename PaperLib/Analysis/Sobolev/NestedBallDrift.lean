/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Nested Ball Symmetric-Difference and Half-Space Slab Geometry

This module proves three explicit Euclidean ball-comparison estimates in `ℝⁿ` (`n ≥ 2`) used in
the level-set center-alignment proof of the Cianchi–Esposito–Fusco–Trombetti quantitative
Pólya–Szegő inequality:

1. **Equal-radius symmetric difference (`measureReal_symmDiff_ball_le`)**:
   `|B(x₁, ρ) ∆ B(x₂, ρ)| ≤ 2 n ω_n ρ^(n - 1) ‖x₁ - x₂‖` for `n ≥ 1` and `ρ ≥ 0`.
2. **Shifted-ball half-space volume imbalance (`le_measureReal_ball_halfSpace_sub`)**:
   `|B(x_* + D • e, ρ) ∩ H_+| - |B(x_* + D • e, ρ) ∩ H_-| ≥ 2 n^(-(n - 1)/2) ρ^(n - 1) D`
   for unit `e ∈ ℝⁿ` and `0 ≤ D ≤ ρ / 2`.
3. **Nested optimal-ball center drift (`norm_sub_le_of_subset_of_symmDiff_ball`)**:
   when `U₂ ⊆ U₁` are approximated by balls `B(x_k, ρ_k)` with relative symmetric-difference
   deficits `α_k`, `‖x₁ - x₂‖ ≤ 2 (ρ₁ - ρ₂) + C_n (α₁ + α₂)^(2 / (n + 1)) ρ₂`.

## Main definitions

* `PaperLib.Analysis.Sobolev.halfSpaceSlabConst`,
  `PaperLib.Analysis.Sobolev.nestedBallDriftThresh`,
  `PaperLib.Analysis.Sobolev.nestedBallDriftConst`: dimensional constants for half-space ball
  imbalance and nested optimal-ball center drift.

## Main results

* `PaperLib.Analysis.Sobolev.measureReal_symmDiff_ball_le`: equal-radius ball symmetric-difference
  bound.
* `PaperLib.Analysis.Sobolev.le_measureReal_ball_halfSpace_sub`: shifted-ball half-space volume
  imbalance bound.
* `PaperLib.Analysis.Sobolev.norm_sub_le_of_subset_of_symmDiff_ball`: nested optimal-ball center
  drift estimate with exponent `2 / (n + 1)`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise symmDiff

private lemma pow_sub_pow_le_mul {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    ∀ m : ℕ, a ^ m - b ^ m ≤ (m : ℝ) * a ^ (m - 1) * (a - b)
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ha : 0 ≤ a := hb.trans hab
    have hstep := pow_sub_pow_le_mul hb hab (m + 1)
    simp only [Nat.add_sub_cancel] at hstep ⊢
    have hid :
        a ^ (m + 2) - b ^ (m + 2) = a ^ (m + 1) * (a - b) + b * (a ^ (m + 1) - b ^ (m + 1)) := by
      ring
    have hmul : b * (a ^ (m + 1) - b ^ (m + 1)) ≤ a * ((↑(m + 1) : ℝ) * a ^ m * (a - b)) := by
      calc b * (a ^ (m + 1) - b ^ (m + 1))
          ≤ b * ((↑(m + 1) : ℝ) * a ^ m * (a - b)) := mul_le_mul_of_nonneg_left hstep hb
        _ ≤ a * ((↑(m + 1) : ℝ) * a ^ m * (a - b)) :=
            mul_le_mul_of_nonneg_right hab (by positivity)
    rw [hid]
    push_cast at hmul ⊢
    have hpow : a * ((m + 1 : ℝ) * a ^ m * (a - b)) = (m + 1 : ℝ) * a ^ (m + 1) * (a - b) := by
      ring
    linarith

/-- Volume of an open Euclidean ball `B(x, ρ)` in `ℝⁿ` (`n ≥ 1`, `ρ ≥ 0`) as `ρ^n * ω_n`. -/
theorem measureReal_ball_eq_pow_mul {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball x ρ) =
      ρ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [ball_zero, measureReal_empty, zero_pow (by omega), zero_mul]
  · rw [show ball x ρ = x +ᵥ ball (0 : EuclideanSpace ℝ (Fin n)) ρ by simp,
      measureReal_def, measure_vadd, Measure.addHaar_ball_of_pos volume 0 hρ_pos,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ _),
      ← measureReal_def]

/-- **Equal-radius ball symmetric-difference bound** (`\label{lem:nbd-ball-symmdiff}`): for `n ≥ 1`,
`x₁, x₂ ∈ ℝⁿ`, and `ρ ≥ 0`, `|B(x₁, ρ) ∆ B(x₂, ρ)| ≤ 2 n ω_n ρ^(n - 1) ‖x₁ - x₂‖`. -/
theorem measureReal_symmDiff_ball_le {n : ℕ} (hn : 1 ≤ n)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball x₁ ρ ∆ ball x₂ ρ) ≤
      2 * (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ρ ^ (n - 1) * ‖x₁ - x₂‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_nn : 0 ≤ ωₙ := measureReal_nonneg
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp only [ball_zero, symmDiff_self, bot_eq_empty, measureReal_empty]
    positivity
  set d := ‖x₁ - x₂‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  rcases le_or_gt ρ d with hle | hlt
  · have hsub : ball x₁ ρ ∆ ball x₂ ρ ⊆ ball x₁ ρ ∪ ball x₂ ρ := symmDiff_subset_union
    have hunion_fin : volume (ball x₁ ρ ∪ ball x₂ ρ) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, measure_ball_lt_top.ne⟩)
        (measure_union_le _ _)
    have hvol : volume.real (ball x₁ ρ ∆ ball x₂ ρ) ≤ 2 * ρ ^ n * ωₙ := by
      calc volume.real (ball x₁ ρ ∆ ball x₂ ρ)
          ≤ volume.real (ball x₁ ρ ∪ ball x₂ ρ) := measureReal_mono hsub hunion_fin
        _ ≤ volume.real (ball x₁ ρ) + volume.real (ball x₂ ρ) := measureReal_union_le _ _
        _ = 2 * ρ ^ n * ωₙ := by
            rw [measureReal_ball_eq_pow_mul hn x₁ hρ, measureReal_ball_eq_pow_mul hn x₂ hρ]; ring
    have hpow : ρ ^ n = ρ ^ (n - 1) * ρ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    have hρd : ρ ^ n ≤ ρ ^ (n - 1) * d := hpow ▸ mul_le_mul_of_nonneg_left hle (pow_nonneg hρ _)
    calc volume.real (ball x₁ ρ ∆ ball x₂ ρ)
        ≤ 2 * (ρ ^ (n - 1) * d) * ωₙ := by nlinarith
      _ ≤ 2 * (n : ℝ) * ωₙ * ρ ^ (n - 1) * d := by
          have : 0 ≤ 2 * ωₙ * ρ ^ (n - 1) * d := by positivity
          nlinarith
  · set r' := ρ - d
    have hr'_nn : 0 ≤ r' := sub_nonneg.2 hlt.le
    have hsub1 : ball x₁ r' ⊆ ball x₁ ρ := ball_subset_ball (sub_le_self ρ hd_nn)
    have hsub2 : ball x₁ r' ⊆ ball x₂ ρ := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have htri : ‖y - x₂‖ ≤ ‖y - x₁‖ + ‖x₁ - x₂‖ := norm_sub_le_norm_sub_add_norm_sub y x₁ x₂
      linarith
    have hsd_sub : ball x₁ ρ ∆ ball x₂ ρ ⊆ (ball x₁ ρ \ ball x₁ r') ∪ (ball x₂ ρ \ ball x₁ r') := by
      intro y hy
      rcases hy with ⟨hy1, hy2⟩ | ⟨hy2, hy1⟩
      · exact Or.inl ⟨hy1, fun h ↦ hy2 (hsub2 h)⟩
      · exact Or.inr ⟨hy2, fun h ↦ hy1 (hsub1 h)⟩
    have hs1_fin : volume (ball x₁ ρ \ ball x₁ r') ≠ ∞ :=
      measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
    have hs2_fin : volume (ball x₂ ρ \ ball x₁ r') ≠ ∞ :=
      measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
    have hunion_fin : volume ((ball x₁ ρ \ ball x₁ r') ∪ (ball x₂ ρ \ ball x₁ r')) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hs1_fin, hs2_fin⟩) (measure_union_le _ _)
    have hs1 : volume.real (ball x₁ ρ \ ball x₁ r') = (ρ ^ n - r' ^ n) * ωₙ := by
      rw [measureReal_sdiff hsub1 measurableSet_ball measure_ball_lt_top.ne,
        measureReal_ball_eq_pow_mul hn x₁ hρ, measureReal_ball_eq_pow_mul hn x₁ hr'_nn]; ring
    have hs2 : volume.real (ball x₂ ρ \ ball x₁ r') = (ρ ^ n - r' ^ n) * ωₙ := by
      rw [measureReal_sdiff hsub2 measurableSet_ball measure_ball_lt_top.ne,
        measureReal_ball_eq_pow_mul hn x₂ hρ, measureReal_ball_eq_pow_mul hn x₁ hr'_nn]; ring
    have hp := pow_sub_pow_le_mul hr'_nn (sub_le_self ρ hd_nn) n
    have hdiff_eq : ρ - r' = d := sub_sub_cancel ρ d
    rw [hdiff_eq] at hp
    calc volume.real (ball x₁ ρ ∆ ball x₂ ρ)
        ≤ volume.real ((ball x₁ ρ \ ball x₁ r') ∪ (ball x₂ ρ \ ball x₁ r')) :=
          measureReal_mono hsd_sub hunion_fin
      _ ≤ volume.real (ball x₁ ρ \ ball x₁ r') + volume.real (ball x₂ ρ \ ball x₁ r') :=
          measureReal_union_le _ _
      _ = 2 * (ρ ^ n - r' ^ n) * ωₙ := by rw [hs1, hs2]; ring
      _ ≤ 2 * ((n : ℝ) * ρ ^ (n - 1) * d) * ωₙ := by nlinarith
      _ = 2 * (n : ℝ) * ωₙ * ρ ^ (n - 1) * d := by ring

/-- Householder reflection sending a unit vector `u` to a unit vector `e` (or the identity when
`e = u`), packaged as a `LinearIsometryEquiv`. -/
private def unitVectorIsometryEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u e : E} (_hu : ‖u‖ = 1) (_he : ‖e‖ = 1) : E ≃ₗᵢ[ℝ] E := by
  classical
  exact if h : e = u then LinearIsometryEquiv.refl ℝ E
  else
    let v := e - u
    have hv_ne : v ≠ 0 := sub_ne_zero.2 h
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
    let f : E →ₗ[ℝ] E :=
      LinearMap.id - ((2 / ‖v‖ ^ 2 : ℝ) • (innerSL ℝ v).toLinearMap).smulRight v
    have hf_norm : ∀ x : E, ‖f x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [f, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smulRight_apply,
          LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm x v]
        field_simp [hv_pos.ne']
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hf_inv : ∀ x : E, f (f x) = x := fun x ↦ by
      simp only [f, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smulRight_apply,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul,
        map_sub, map_smul, real_inner_self_eq_norm_sq]
      have hcancel : 2 / ‖v‖ ^ 2 * ‖v‖ ^ 2 = 2 := div_mul_cancel₀ 2 hv_pos.ne'
      rw [hcancel]
      module
    { toLinearEquiv := LinearEquiv.ofInvolutive f hf_inv
      norm_map' := hf_norm }

private lemma unitVectorIsometryEquiv_apply_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    unitVectorIsometryEquiv hu he u = e := by
  classical
  unfold unitVectorIsometryEquiv
  split_ifs with h
  · exact h.symm
  · set v := e - u
    have hv_ne : v ≠ 0 := sub_ne_zero.2 h
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
    change u - (2 / ‖v‖ ^ 2 * ⟪v, u⟫_ℝ) • v = e
    have hv_sq : ‖v‖ ^ 2 = -2 * ⟪v, u⟫_ℝ := by
      have h1 : ‖e - u‖ ^ 2 = ‖e‖ ^ 2 - 2 * ⟪e, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real e u
      have h2 : ⟪v, u⟫_ℝ = ⟪e, u⟫_ℝ - ‖u‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
      rw [he, hu] at h1
      rw [hu] at h2
      dsimp only [v]
      linarith
    have hcoef : 2 / ‖v‖ ^ 2 * ⟪v, u⟫_ℝ = -1 := by
      have hju : ⟪v, u⟫_ℝ ≠ 0 := by intro hz; rw [hz, mul_zero] at hv_sq; exact hv_pos.ne' hv_sq
      rw [hv_sq]
      field_simp [hju]
    rw [hcoef, neg_one_smul, sub_neg_eq_add]
    dsimp only [v]
    abel

/-- Volume of an axis-aligned open box `{y ∈ ℝⁿ | y i₀ ∈ (a₀, b₀) ∧ ∀ j ≠ i₀, y j ∈ (-w, w)}` in
`EuclideanSpace ℝ (Fin n)`. -/
private lemma measureReal_euclideanBox_eq {n : ℕ} (i0 : Fin n) {a0 b0 w : ℝ}
    (hab : a0 ≤ b0) (hw : 0 ≤ w) :
    let Box : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | y.ofLp i0 ∈ Ioo a0 b0 ∧ ∀ j : Fin n, j ≠ i0 → y.ofLp j ∈ Ioo (-w) w}
    MeasurableSet Box ∧ volume Box ≠ ∞ ∧
      volume.real Box = (b0 - a0) * (2 * w) ^ (n - 1) := by
  intro Box
  let a : Fin n → ℝ := fun j ↦ if j = i0 then a0 else -w
  let b : Fin n → ℝ := fun j ↦ if j = i0 then b0 else w
  let BoxPi : Set (Fin n → ℝ) := Set.pi univ fun j ↦ Ioo (a j) (b j)
  let eqv : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp : MeasurePreserving eqv volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hpre : eqv ⁻¹' Box = BoxPi := by
    ext z
    simp only [mem_preimage, Box, BoxPi, mem_ofPred_eq, mem_univ_pi]
    constructor
    · rintro ⟨hz0, hzj⟩ j
      by_cases hj : j = i0
      · subst hj; simpa [a, b, eqv] using hz0
      · simpa [a, b, hj, eqv] using hzj j hj
    · intro hz
      refine ⟨by simpa [a, b, eqv] using hz i0, fun j hj ↦ by simpa [a, b, hj, eqv] using hz j⟩
  have hm_pi : MeasurableSet BoxPi := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hm_box : MeasurableSet Box := by
    have h1 : Box = eqv.symm ⁻¹' BoxPi := by ext y; rw [← hpre]; simp
    rw [h1]
    exact eqv.symm.measurable hm_pi
  have hvol_eq : volume Box = volume BoxPi := by
    rw [← hpre, hmp.measure_preimage hm_box.nullMeasurableSet]
  have hpi_vol : volume BoxPi =
      ENNReal.ofReal ((b0 - a0) * (2 * w) ^ (n - 1)) := by
    rw [Real.volume_pi_Ioo, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hhead : b i0 - a i0 = b0 - a0 := by simp [a, b]
    have htail : ∏ j ∈ Finset.univ.erase i0, ENNReal.ofReal (b j - a j) =
        ENNReal.ofReal ((2 * w) ^ (n - 1)) := by
      have hcongr : ∏ j ∈ Finset.univ.erase i0, ENNReal.ofReal (b j - a j) =
          ∏ _j ∈ Finset.univ.erase i0, ENNReal.ofReal (2 * w) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjne : j ≠ i0 := Finset.ne_of_mem_erase hj
        simp only [a, b, hjne, ↓reduceIte]
        congr 1; ring
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_fin, ← ENNReal.ofReal_pow (by positivity)]
    rw [hhead, htail, ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]
  have hfin : volume Box ≠ ∞ := by rw [hvol_eq, hpi_vol]; exact ENNReal.ofReal_ne_top
  refine ⟨hm_box, hfin, ?_⟩
  rw [measureReal_def, hvol_eq, hpi_vol,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.2 hab) (pow_nonneg (by positivity) _))]

/-- Dimensional slab-volume constant `n^(-(n - 1)/2)` in `le_measureReal_ball_halfSpace_sub`. -/
def halfSpaceSlabConst (n : ℕ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ ^ (n - 1)

/-- At `n = 1`, `halfSpaceSlabConst 1 = 1`. -/
@[simp]
theorem halfSpaceSlabConst_one : halfSpaceSlabConst 1 = 1 := by
  simp [halfSpaceSlabConst]

/-- `halfSpaceSlabConst n` is strictly positive for `n ≥ 1`. -/
theorem halfSpaceSlabConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < halfSpaceSlabConst n := by
  unfold halfSpaceSlabConst
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  positivity

/-- **Shifted-ball half-space volume imbalance** (`\label{lem:nbd-halfspace-imbalance}`): for
`n ≥ 2`, `x_* ∈ ℝⁿ`, unit `e ∈ ℝⁿ`, `ρ > 0`, and `0 ≤ D ≤ ρ / 2`, the volume excess of
`B(x_* + D • e, ρ)` in `H_+ = {⟪x - x_*, e⟫ > 0}` over `H_- = {⟪x - x_*, e⟫ < 0}` is at least
`2 * halfSpaceSlabConst n * ρ^(n - 1) * D`. -/
theorem le_measureReal_ball_halfSpace_sub {n : ℕ} (hn : 2 ≤ n)
    (xStar e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) {ρ D : ℝ}
    (hρ : 0 < ρ) (hD0 : 0 ≤ D) (hD : D ≤ ρ / 2) :
    2 * halfSpaceSlabConst n * ρ ^ (n - 1) * D ≤
      volume.real (ball (xStar + D • e) ρ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}) -
        volume.real (ball (xStar + D • e) ρ ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}) := by
  rcases eq_or_lt_of_le hD0 with rfl | hD_pos
  · simp only [zero_smul, add_zero, mul_zero]
    have hneg : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • xStar - x)
        volume volume := by
      have h1 : (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • xStar - x) =
          ((2 : ℝ) • xStar + ·) ∘ Neg.neg := by ext x; simp [sub_eq_add_neg]
      rw [h1]
      exact (measurePreserving_add_left volume ((2 : ℝ) • xStar)).comp
        (Measure.measurePreserving_neg volume)
    have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • xStar - x) ⁻¹'
        (ball xStar ρ ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}) =
        ball xStar ρ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ} := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, mem_ofPred_eq]
      have hsub : (2 : ℝ) • xStar - x - xStar = -(x - xStar) := by module
      rw [hsub, norm_neg, inner_neg_left, neg_lt_zero]
    have hm : MeasurableSet (ball xStar ρ ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}) :=
      measurableSet_ball.inter (isOpen_lt ((continuous_id.sub continuous_const).inner
        continuous_const) continuous_const).measurableSet
    have heq : volume (ball xStar ρ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}) =
        volume (ball xStar ρ ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}) := by
      rw [← hpre, hneg.measure_preimage hm.nullMeasurableSet]
    simp [measureReal_def, heq]
  set i0 : Fin n := ⟨0, by omega⟩
  set e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let T := unitVectorIsometryEquiv he0 he
  have hTe0 : T e0 = e := unitVectorIsometryEquiv_apply_unit he0 he
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ xStar + T y
  have hφ_mp : MeasurePreserving φ volume volume :=
    (measurePreserving_add_left volume xStar).comp T.measurePreserving
  set Apos : Set (EuclideanSpace ℝ (Fin n)) := ball (D • e0) ρ ∩ {y | 0 < y.ofLp i0}
  set Aneg : Set (EuclideanSpace ℝ (Fin n)) := ball (D • e0) ρ ∩ {y | y.ofLp i0 < 0}
  have hcoord : ∀ y : EuclideanSpace ℝ (Fin n), ⟪y, e0⟫_ℝ = y.ofLp i0 := fun y ↦ by
    simp [e0, EuclideanSpace.inner_single_right]
  have hpos_img : φ ⁻¹' (ball (xStar + D • e) ρ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}) = Apos := by
    ext y
    simp only [φ, mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, mem_ofPred_eq, Apos]
    have h1 : xStar + T y - (xStar + D • e) = T (y - D • e0) := by
      rw [map_sub, map_smul, hTe0]; abel
    have h2 : xStar + T y - xStar = T y := by abel
    rw [h1, T.norm_map, h2, ← hTe0, T.inner_map_map, hcoord]
  have hneg_img : φ ⁻¹' (ball (xStar + D • e) ρ ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}) = Aneg := by
    ext y
    simp only [φ, mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, mem_ofPred_eq, Aneg]
    have h1 : xStar + T y - (xStar + D • e) = T (y - D • e0) := by
      rw [map_sub, map_smul, hTe0]; abel
    have h2 : xStar + T y - xStar = T y := by abel
    rw [h1, T.norm_map, h2, ← hTe0, T.inner_map_map, hcoord]
  have hm_pos : MeasurableSet (ball (xStar + D • e) ρ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}) :=
    measurableSet_ball.inter (isOpen_lt continuous_const
      ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
  have hm_neg : MeasurableSet (ball (xStar + D • e) ρ ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}) :=
    measurableSet_ball.inter (isOpen_lt
      ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  have hv_pos : volume.real (ball (xStar + D • e) ρ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}) =
      volume.real Apos := by
    rw [measureReal_def, ← hφ_mp.measure_preimage hm_pos.nullMeasurableSet, hpos_img,
      ← measureReal_def]
  have hv_neg : volume.real (ball (xStar + D • e) ρ ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}) =
      volume.real Aneg := by
    rw [measureReal_def, ← hφ_mp.measure_preimage hm_neg.nullMeasurableSet, hneg_img,
      ← measureReal_def]
  rw [hv_pos, hv_neg]
  let R0 : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.id - ((2 : ℝ) • (innerSL ℝ e0).toLinearMap).smulRight e0
    have hf_inv : ∀ y, f (f y) = y := fun y ↦ by
      simp only [f, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smulRight_apply,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, map_sub,
        map_smul, real_inner_self_eq_norm_sq, he0, one_pow]
      module
    have hf_norm : ∀ y, ‖f y‖ = ‖y‖ := fun y ↦ by
      have hsq : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by
        simp only [f, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smulRight_apply,
          LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he0, mul_one, sq_abs,
          real_inner_smul_right, real_inner_comm y e0]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    { toLinearEquiv := LinearEquiv.ofInvolutive f hf_inv, norm_map' := hf_norm }
  have hR0_e0 : R0 e0 = -e0 := by
    change e0 - (2 * ⟪e0, e0⟫_ℝ) • e0 = -e0
    rw [real_inner_self_eq_norm_sq, he0, one_pow, mul_one]
    module
  have hR0_coord : ∀ y : EuclideanSpace ℝ (Fin n), (R0 y).ofLp i0 = -y.ofLp i0 := fun y ↦ by
    rw [← hcoord (R0 y), ← R0.inner_map_map (R0 y) e0, hR0_e0, inner_neg_right]
    have hinv : R0 (R0 y) = y := R0.symm_apply_apply y
    rw [hinv, hcoord]
  let S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ ((2 * D) • e0) + R0 y
  have hS_mp : MeasurePreserving S volume volume :=
    (measurePreserving_add_left volume ((2 * D) • e0)).comp R0.measurePreserving
  set Ahi : Set (EuclideanSpace ℝ (Fin n)) := ball (D • e0) ρ ∩ {y | 2 * D < y.ofLp i0}
  have hS_pre : S ⁻¹' Aneg = Ahi := by
    ext y
    simp only [S, mem_preimage, Aneg, Ahi, mem_inter_iff, mem_ball, dist_eq_norm, mem_ofPred_eq]
    have h1 : (2 * D) • e0 + R0 y - D • e0 = R0 (y - D • e0) := by
      rw [map_sub, map_smul, hR0_e0]; module
    have h2 : ((2 * D) • e0 + R0 y).ofLp i0 = 2 * D - y.ofLp i0 := by
      simp [e0, hR0_coord y, sub_eq_add_neg]
    rw [h1, R0.norm_map, h2]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hm_Aneg : MeasurableSet Aneg :=
    measurableSet_ball.inter
      (isOpen_lt (PiLp.continuous_apply 2 _ i0) continuous_const).measurableSet
  have hv_Ahi : volume.real Ahi = volume.real Aneg := by
    rw [measureReal_def, ← hS_pre, hS_mp.measure_preimage hm_Aneg.nullMeasurableSet,
      ← measureReal_def]
  set s := ρ / (2 * Real.sqrt (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hs_pos : 0 < s := div_pos hρ (by positivity)
  set Rbox : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | y.ofLp i0 ∈ Ioo 0 (2 * D) ∧ ∀ j : Fin n, j ≠ i0 → y.ofLp j ∈ Ioo (-s) s}
  obtain ⟨hm_box, hfin_box, hvol_box⟩ :=
    measureReal_euclideanBox_eq i0 (a0 := 0) (b0 := 2 * D) (w := s) (by positivity) hs_pos.le
  have hRbox_sub : Rbox ⊆ Apos := fun y ⟨hy0, hyj⟩ ↦ by
    refine ⟨?_, hy0.1⟩
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' hρ]
    have hterm : ∀ j : Fin n, ‖(y - D • e0).ofLp j‖ ^ 2 ≤
        if j = i0 then D ^ 2 else s ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      by_cases hj : j = i0
      · subst hj
        have hval : (y - D • e0).ofLp i0 = y.ofLp i0 - D := by simp [e0]
        rw [ite_eq_left rfl, hval]
        nlinarith [hy0.1, hy0.2]
      · have hjmem := hyj j hj
        have hval : (y - D • e0).ofLp j = y.ofLp j := by simp [e0, hj]
        rw [ite_eq_right hj, hval]
        nlinarith [hjmem.1, hjmem.2]
    have hsum_eq : ∑ j : Fin n, (if j = i0 then D ^ 2 else s ^ 2) =
        D ^ 2 + ((n : ℝ) - 1) * s ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      have hcon : ∑ j ∈ Finset.univ.erase i0, (if j = i0 then D ^ 2 else s ^ 2) =
          ∑ _j ∈ Finset.univ.erase i0, s ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
      rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hs_sq : s ^ 2 = ρ ^ 2 / (4 * (n : ℝ)) := by
      dsimp only [s]
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      ring
    have hD_sq : D ^ 2 ≤ ρ ^ 2 / 4 := by nlinarith
    have htot : D ^ 2 + ((n : ℝ) - 1) * s ^ 2 < ρ ^ 2 := by
      rw [hs_sq]
      have h1 : ((n : ℝ) - 1) * (ρ ^ 2 / (4 * (n : ℝ))) < (n : ℝ) * (ρ ^ 2 / (4 * (n : ℝ))) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have h2 : (n : ℝ) * (ρ ^ 2 / (4 * (n : ℝ))) = ρ ^ 2 / 4 := by field_simp [hn_pos.ne']
      have hρ_sq_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      linarith
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_lt (hsum_eq ▸ htot)
  have hAhi_sub : Ahi ⊆ Apos := fun y ⟨hyB, hy2⟩ ↦ by
    refine ⟨hyB, ?_⟩
    rw [mem_ofPred_eq] at hy2 ⊢
    linarith
  have hdisj : Disjoint Rbox Ahi := Set.disjoint_left.2 fun y hy hyhi ↦ by
    have h2 : 2 * D < y.ofLp i0 := hyhi.2
    linarith [hy.1.2]
  have hm_Ahi : MeasurableSet Ahi :=
    measurableSet_ball.inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i0)).measurableSet
  have hfin_Apos : volume Apos ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have hfin_Ahi : volume Ahi ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have hunion_le : volume.real Rbox + volume.real Ahi ≤ volume.real Apos := by
    have heq : volume.real (Rbox ∪ Ahi) = volume.real Rbox + volume.real Ahi := by
      rw [measureReal_def, measure_union hdisj hm_Ahi, ENNReal.toReal_add hfin_box hfin_Ahi,
        ← measureReal_def, ← measureReal_def]
    rw [← heq]
    exact measureReal_mono (union_subset hRbox_sub hAhi_sub) hfin_Apos
  have hbox_val : volume.real Rbox = 2 * halfSpaceSlabConst n * ρ ^ (n - 1) * D := by
    rw [hvol_box, sub_zero]
    have h2s : 2 * s = (Real.sqrt (n : ℝ))⁻¹ * ρ := by
      dsimp only [s]; field_simp [hn_pos.ne']
    rw [h2s, mul_pow, halfSpaceSlabConst]
    ring
  linarith

/-- Dimensional threshold `δ_n ∈ (0, 1 / 16]` for the nested optimal-ball drift lemma. -/
def nestedBallDriftThresh (n : ℕ) : ℝ :=
  min (1 / 16)
    (1 / (16 * (4 : ℝ) ^ (n + 1) * (2 * (n : ℝ) + 1) ^ (((n - 1 : ℕ) : ℝ) / 2) *
      (2 : ℝ) ^ n * (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) + 1)))

/-- `nestedBallDriftThresh n` is strictly positive and at most `1 / 16`. -/
theorem nestedBallDriftThresh_pos {n : ℕ} :
    0 < nestedBallDriftThresh n ∧ nestedBallDriftThresh n ≤ 1 / 16 := by
  unfold nestedBallDriftThresh
  refine ⟨lt_min (by norm_num) ?_, min_le_left _ _⟩
  have hω1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) + 1 :=
    add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have hn1 : 0 < 2 * (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (by positivity) one_pos
  positivity

/-- Dimensional constant `C_n > 0` in `norm_sub_le_of_subset_of_symmDiff_ball`. -/
def nestedBallDriftConst (n : ℕ) : ℝ :=
  (4 * (2 * (n : ℝ) + 1) ^ (((n - 1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ n *
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) + 1)) ^ ((2 : ℝ) / ((n : ℝ) + 1))

/-- `nestedBallDriftConst n` is strictly positive. -/
theorem nestedBallDriftConst_pos (n : ℕ) : 0 < nestedBallDriftConst n := by
  unfold nestedBallDriftConst
  have hω1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) + 1 :=
    add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have hn1 : 0 < 2 * (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (by positivity) one_pos
  positivity

/-- **Nested optimal-ball center drift** (`\label{lem:nbd-nested-drift}`): if `U₂ ⊆ U₁` are
finite-measure sets with `0 < ρ₂ ≤ ρ₁`, `ρ₁ - ρ₂ ≤ nestedBallDriftThresh n * ρ₂`, and
`|U_k ∆ B(x_k, ρ_k)| ≤ α_k ω_n ρ_k^n` (`α_k ≥ 0`, `α₁ + α₂ ≤ nestedBallDriftThresh n`), then
`‖x₁ - x₂‖ ≤ 2 (ρ₁ - ρ₂) + nestedBallDriftConst n * (α₁ + α₂)^(2 / (n + 1)) * ρ₂`. -/
theorem norm_sub_le_of_subset_of_symmDiff_ball {n : ℕ} (hn : 2 ≤ n)
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} (hsub : U₂ ⊆ U₁) (hU₁_fin : volume U₁ ≠ ∞)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {ρ₁ ρ₂ α₁ α₂ : ℝ}
    (hρ₂ : 0 < ρ₂) (hρ₁₂ : ρ₂ ≤ ρ₁)
    (hΔρ : ρ₁ - ρ₂ ≤ nestedBallDriftThresh n * ρ₂)
    (hα₁_nn : 0 ≤ α₁) (hα₂_nn : 0 ≤ α₂)
    (hα_sum : α₁ + α₂ ≤ nestedBallDriftThresh n)
    (hU₁ : volume.real (U₁ ∆ ball x₁ ρ₁) ≤
      α₁ * (ρ₁ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (hU₂ : volume.real (U₂ ∆ ball x₂ ρ₂) ≤
      α₂ * (ρ₂ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    ‖x₁ - x₂‖ ≤ 2 * (ρ₁ - ρ₂) +
      nestedBallDriftConst n * (α₁ + α₂) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * ρ₂ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_nn : 0 ≤ ωₙ := measureReal_nonneg
  have hω1_pos : 0 < ωₙ + 1 := by linarith
  have hth_le : nestedBallDriftThresh n ≤ 1 / 16 := nestedBallDriftThresh_pos.2
  have hρ₁_le : ρ₁ ≤ 2 * ρ₂ := by linarith [mul_le_mul_of_nonneg_right hth_le hρ₂.le]
  set d := ‖x₂ - x₁‖
  rw [norm_sub_rev x₁ x₂]
  rcases le_or_gt d (2 * (ρ₁ - ρ₂)) with hd_small | hd_gt
  · have hnn : 0 ≤ nestedBallDriftConst n * (α₁ + α₂) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * ρ₂ :=
      mul_nonneg (mul_nonneg (nestedBallDriftConst_pos n).le
        (Real.rpow_nonneg (add_nonneg hα₁_nn hα₂_nn) _)) hρ₂.le
    linarith
  have hd_pos : 0 < d := (mul_nonneg zero_le_two (sub_nonneg.2 hρ₁₂)).trans_lt hd_gt
  have hU₂_fin : volume U₂ ≠ ∞ := measure_ne_top_of_subset hsub hU₁_fin
  have hsd1_fin : volume (U₁ ∆ ball x₁ ρ₁) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hU₁_fin, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
  have hsd2_fin : volume (U₂ ∆ ball x₂ ρ₂) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hU₂_fin, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
  have hcap_sub : ball x₂ ρ₂ \ ball x₁ ρ₁ ⊆ (U₂ ∆ ball x₂ ρ₂) ∪ (U₁ ∆ ball x₁ ρ₁) := by
    intro y ⟨hy2, hy1⟩
    by_cases hyU₂ : y ∈ U₂
    · exact Or.inr (Or.inl ⟨hsub hyU₂, hy1⟩)
    · exact Or.inl (Or.inr ⟨hy2, hyU₂⟩)
  have hcap_upper : volume.real (ball x₂ ρ₂ \ ball x₁ ρ₁) ≤
      (α₁ + α₂) * ((2 : ℝ) ^ n * (ωₙ + 1)) * ρ₂ ^ n := by
    have hunion_fin : volume ((U₂ ∆ ball x₂ ρ₂) ∪ (U₁ ∆ ball x₁ ρ₁)) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsd2_fin, hsd1_fin⟩) (measure_union_le _ _)
    have hρ1_pow : ρ₁ ^ n ≤ (2 : ℝ) ^ n * ρ₂ ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hρ₂.le.trans hρ₁₂) hρ₁_le n
    have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hρ2_nn : 0 ≤ ρ₂ ^ n := pow_nonneg hρ₂.le n
    have hρ2_le : ρ₂ ^ n ≤ (2 : ℝ) ^ n * ρ₂ ^ n := le_mul_of_one_le_left hρ2_nn h2n_ge1
    calc volume.real (ball x₂ ρ₂ \ ball x₁ ρ₁)
        ≤ volume.real ((U₂ ∆ ball x₂ ρ₂) ∪ (U₁ ∆ ball x₁ ρ₁)) :=
          measureReal_mono hcap_sub hunion_fin
      _ ≤ volume.real (U₂ ∆ ball x₂ ρ₂) + volume.real (U₁ ∆ ball x₁ ρ₁) :=
          measureReal_union_le _ _
      _ ≤ α₂ * (ρ₂ ^ n * ωₙ) + α₁ * (ρ₁ ^ n * ωₙ) := add_le_add hU₂ hU₁
      _ ≤ α₂ * (((2 : ℝ) ^ n * ρ₂ ^ n) * (ωₙ + 1)) +
            α₁ * (((2 : ℝ) ^ n * ρ₂ ^ n) * (ωₙ + 1)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hρ2_le (by linarith) hω_nn (by positivity)) hα₂_nn)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hρ1_pow (by linarith) hω_nn (by positivity)) hα₁_nn)
      _ = (α₁ + α₂) * ((2 : ℝ) ^ n * (ωₙ + 1)) * ρ₂ ^ n := by ring
  set e : EuclideanSpace ℝ (Fin n) := d⁻¹ • (x₂ - x₁)
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd_pos), inv_mul_cancel₀ hd_pos.ne']
  set i0 : Fin n := ⟨0, by omega⟩
  set e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let T := unitVectorIsometryEquiv he0 he
  have hTe0 : T e0 = e := unitVectorIsometryEquiv_apply_unit he0 he
  have hT_de0 : x₁ + T (d • e0) = x₂ := by
    rw [map_smul, hTe0]
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ x₁ + T y
  have hφ_mp : MeasurePreserving φ volume volume :=
    (measurePreserving_add_left volume x₁).comp T.measurePreserving
  set dTilde := min d (ρ₂ / 4)
  have hdT_pos : 0 < dTilde := lt_min hd_pos (by positivity)
  have hdT_le : dTilde ≤ ρ₂ / 4 := min_le_right _ _
  have hdT_gt : 2 * (ρ₁ - ρ₂) < dTilde :=
    lt_min hd_gt (by linarith [mul_le_mul_of_nonneg_right hth_le hρ₂.le])
  set h0 := dTilde / 4
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  set w0 := Real.sqrt (dTilde * ρ₂ / (4 * (2 * (n : ℝ) + 1)))
  have hw0_pos : 0 < w0 := Real.sqrt_pos.2 (by positivity)
  set Qbox : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | y.ofLp i0 ∈ Ioo (d + ρ₂ - 2 * h0) (d + ρ₂ - h0) ∧
      ∀ j : Fin n, j ≠ i0 → y.ofLp j ∈ Ioo (-w0) w0}
  obtain ⟨hm_Q, _, hvol_Q⟩ := measureReal_euclideanBox_eq i0
    (a0 := d + ρ₂ - 2 * h0) (b0 := d + ρ₂ - h0) (w := w0) (by dsimp only [h0]; linarith)
    hw0_pos.le
  have hQ_sub : Qbox ⊆ φ ⁻¹' (ball x₂ ρ₂ \ ball x₁ ρ₁) := fun y ⟨hy0, hyj⟩ ↦ by
    simp only [φ, mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm]
    have hdiff2 : x₁ + T y - x₂ = T (y - d • e0) := by
      rw [← hT_de0, map_sub]; abel
    have hdiff1 : x₁ + T y - x₁ = T y := by abel
    rw [hdiff2, T.norm_map, hdiff1, T.norm_map]
    refine ⟨?_, ?_⟩
    · rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hρ₂]
      have hterm : ∀ j : Fin n, ‖(y - d • e0).ofLp j‖ ^ 2 ≤
          if j = i0 then (ρ₂ - h0) ^ 2 else w0 ^ 2 := fun j ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        by_cases hj : j = i0
        · subst hj
          have hval : (y - d • e0).ofLp i0 = y.ofLp i0 - d := by simp [e0]
          rw [ite_eq_left rfl, hval]
          have hlo : 0 < ρ₂ - 2 * h0 := by dsimp only [h0]; linarith
          nlinarith [hy0.1, hy0.2]
        · have hjmem := hyj j hj
          have hval : (y - d • e0).ofLp j = y.ofLp j := by simp [e0, hj]
          rw [ite_eq_right hj, hval]
          nlinarith [hjmem.1, hjmem.2]
      have hsum_eq : ∑ j : Fin n, (if j = i0 then (ρ₂ - h0) ^ 2 else w0 ^ 2) =
          (ρ₂ - h0) ^ 2 + ((n : ℝ) - 1) * w0 ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        have hcon : ∑ j ∈ Finset.univ.erase i0, (if j = i0 then (ρ₂ - h0) ^ 2 else w0 ^ 2) =
            ∑ _j ∈ Finset.univ.erase i0, w0 ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
        rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hw0_sq : w0 ^ 2 = dTilde * ρ₂ / (4 * (2 * (n : ℝ) + 1)) :=
        Real.sq_sqrt (by positivity)
      have htot : (ρ₂ - h0) ^ 2 + ((n : ℝ) - 1) * w0 ^ 2 < ρ₂ ^ 2 := by
        rw [hw0_sq]
        have h1 : ((n : ℝ) - 1) * (dTilde * ρ₂ / (4 * (2 * (n : ℝ) + 1))) ≤
            (2 * (n : ℝ) + 1) * (dTilde * ρ₂ / (4 * (2 * (n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : (2 * (n : ℝ) + 1) * (dTilde * ρ₂ / (4 * (2 * (n : ℝ) + 1))) =
            dTilde * ρ₂ / 4 := by field_simp [hn1_pos.ne']
        dsimp only [h0]
        nlinarith [hdT_pos, hdT_le]
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_lt (hsum_eq ▸ htot)
    · rw [not_lt, EuclideanSpace.norm_eq]
      have hy0_gt : ρ₁ < y.ofLp i0 := by
        have hd_ge : dTilde ≤ d := min_le_left _ _
        dsimp only [h0] at hy0
        linarith [hy0.1]
      have hρ1_nn : 0 ≤ ρ₁ := hρ₂.le.trans hρ₁₂
      refine (Real.sqrt_le_sqrt ?_).trans' (Real.sqrt_sq hρ1_nn).ge
      have hsingle : ‖y.ofLp i0‖ ^ 2 ≤ ∑ j : Fin n, ‖y.ofLp j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖y.ofLp j‖) (Finset.mem_univ i0)
      rw [Real.norm_eq_abs, sq_abs] at hsingle
      nlinarith
  have hm_cap : MeasurableSet (ball x₂ ρ₂ \ ball x₁ ρ₁) :=
    measurableSet_ball.diff measurableSet_ball
  have hfin_pre : volume (φ ⁻¹' (ball x₂ ρ₂ \ ball x₁ ρ₁)) ≠ ∞ := by
    rw [hφ_mp.measure_preimage hm_cap.nullMeasurableSet]
    exact measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  have hQ_le_cap : volume.real Qbox ≤ volume.real (ball x₂ ρ₂ \ ball x₁ ρ₁) := by
    have heq : volume.real (φ ⁻¹' (ball x₂ ρ₂ \ ball x₁ ρ₁)) =
        volume.real (ball x₂ ρ₂ \ ball x₁ ρ₁) := by
      rw [measureReal_def, hφ_mp.measure_preimage hm_cap.nullMeasurableSet, ← measureReal_def]
    rw [← heq]
    exact measureReal_mono hQ_sub hfin_pre
  have h2w0 : 2 * w0 = (dTilde * ρ₂ / (2 * (n : ℝ) + 1)) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (2 * w0) ^ 2 = dTilde * ρ₂ / (2 * (n : ℝ) + 1) := by
      dsimp only [w0]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn1_pos.ne']
      norm_num
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hvol_Q_eq : volume.real Qbox =
      (4 * (2 * (n : ℝ) + 1) ^ (((n - 1 : ℕ) : ℝ) / 2))⁻¹ *
        (dTilde / ρ₂) ^ (((n : ℝ) + 1) / 2) * ρ₂ ^ n := by
    rw [hvol_Q, show d + ρ₂ - h0 - (d + ρ₂ - 2 * h0) = h0 by ring, h2w0,
      ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) (n - 1),
      ← Real.rpow_mul (by positivity : 0 ≤ dTilde * ρ₂ / (2 * (n : ℝ) + 1)),
      show (1 : ℝ) / 2 * ↑(n - 1) = ((n - 1 : ℕ) : ℝ) / 2 by ring,
      Real.div_rpow (by positivity) hn1_pos.le,
      Real.mul_rpow hdT_pos.le hρ₂.le]
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpow_d : dTilde * dTilde ^ (((n - 1 : ℕ) : ℝ) / 2) =
        dTilde ^ (((n : ℝ) + 1) / 2) := by
      calc dTilde * dTilde ^ (((n - 1 : ℕ) : ℝ) / 2)
          = dTilde ^ (1 : ℝ) * dTilde ^ (((n - 1 : ℕ) : ℝ) / 2) := by rw [Real.rpow_one]
        _ = dTilde ^ ((1 : ℝ) + ((n - 1 : ℕ) : ℝ) / 2) := (Real.rpow_add hdT_pos _ _).symm
        _ = dTilde ^ (((n : ℝ) + 1) / 2) := by congr 1; rw [hn_sub]; ring
    have hpow_ρ : ρ₂ ^ (((n - 1 : ℕ) : ℝ) / 2) * ρ₂ ^ (((n : ℝ) + 1) / 2) = ρ₂ ^ n := by
      rw [← Real.rpow_add hρ₂, hn_sub,
        show ((n : ℝ) - 1) / 2 + ((n : ℝ) + 1) / 2 = (n : ℝ) by ring, Real.rpow_natCast]
    rw [Real.div_rpow hdT_pos.le hρ₂.le]
    dsimp only [h0]
    have hpos_r : 0 < ρ₂ ^ (((n : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hρ₂ _
    have hpos_2n : 0 < (2 * (n : ℝ) + 1) ^ (((n - 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_pos_of_pos hn1_pos _
    field_simp [hpos_r.ne', hpos_2n.ne']
    calc dTilde * dTilde ^ (((n - 1 : ℕ) : ℝ) / 2) * ρ₂ ^ (((n - 1 : ℕ) : ℝ) / 2) *
          ρ₂ ^ (((n : ℝ) + 1) / 2)
        = (dTilde * dTilde ^ (((n - 1 : ℕ) : ℝ) / 2)) *
            (ρ₂ ^ (((n - 1 : ℕ) : ℝ) / 2) * ρ₂ ^ (((n : ℝ) + 1) / 2)) := by ring
      _ = dTilde ^ (((n : ℝ) + 1) / 2) * ρ₂ ^ n := by rw [hpow_d, hpow_ρ]
  set K_n : ℝ := 4 * (2 * (n : ℝ) + 1) ^ (((n - 1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ n * (ωₙ + 1)
  have hK_pos : 0 < K_n := by positivity
  have hratio_pow : (dTilde / ρ₂) ^ (((n : ℝ) + 1) / 2) ≤ K_n * (α₁ + α₂) := by
    have hcomb := hvol_Q_eq ▸ hQ_le_cap.trans hcap_upper
    have hρn_pos : 0 < ρ₂ ^ n := pow_pos hρ₂ n
    have hden_pos : 0 < 4 * (2 * (n : ℝ) + 1) ^ (((n - 1 : ℕ) : ℝ) / 2) := by positivity
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos] at hcomb
    have hcomb' : (dTilde / ρ₂) ^ (((n : ℝ) + 1) / 2) * ρ₂ ^ n ≤ K_n * (α₁ + α₂) * ρ₂ ^ n := by
      dsimp only [K_n]; linarith
    exact le_of_mul_le_mul_right hcomb' hρn_pos
  have hexp_pos : (0 : ℝ) < (2 : ℝ) / ((n : ℝ) + 1) := by positivity
  have hratio_le : dTilde / ρ₂ ≤
      nestedBallDriftConst n * (α₁ + α₂) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
    have hrp := Real.rpow_le_rpow (by positivity) hratio_pow hexp_pos.le
    rw [← Real.rpow_mul (div_nonneg hdT_pos.le hρ₂.le),
      show ((n : ℝ) + 1) / 2 * ((2 : ℝ) / ((n : ℝ) + 1)) = 1 by field_simp,
      Real.rpow_one, Real.mul_rpow hK_pos.le (add_nonneg hα₁_nn hα₂_nn)] at hrp
    exact hrp
  have hdT_lt : dTilde < ρ₂ / 4 := by
    have hsmall : K_n * (α₁ + α₂) < (1 / 4 : ℝ) ^ (((n : ℝ) + 1) / 2) := by
      have hth2 : nestedBallDriftThresh n ≤ 1 / (4 * (4 : ℝ) ^ (n + 1) * K_n) := by
        unfold nestedBallDriftThresh
        refine (min_le_right _ _).trans_eq ?_
        dsimp only [K_n]; ring
      have hprod : K_n * (α₁ + α₂) ≤ 1 / (4 * (4 : ℝ) ^ (n + 1)) := by
        calc K_n * (α₁ + α₂)
            ≤ K_n * (1 / (4 * (4 : ℝ) ^ (n + 1) * K_n)) :=
              mul_le_mul_of_nonneg_left (hα_sum.trans hth2) hK_pos.le
          _ = 1 / (4 * (4 : ℝ) ^ (n + 1)) := by field_simp [hK_pos.ne']
      have h4_le : ((n : ℝ) + 1) / 2 ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h4_pow : (1 / (4 : ℝ) ^ (n + 1) : ℝ) ≤ (1 / 4 : ℝ) ^ (((n : ℝ) + 1) / 2) := by
        rw [← one_div_pow 4 (n + 1), ← Real.rpow_natCast (1 / 4 : ℝ) (n + 1)]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h4_le
      have hstrict : (1 / (4 * (4 : ℝ) ^ (n + 1)) : ℝ) < 1 / (4 : ℝ) ^ (n + 1) := by
        have : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
        rw [div_lt_div_iff₀ (by positivity) this]; linarith
      exact (hprod.trans_lt hstrict).trans_le h4_pow
    have hlt_pow := hratio_pow.trans_lt hsmall
    by_contra hge
    rw [not_lt] at hge
    have hge_div : (1 / 4 : ℝ) ≤ dTilde / ρ₂ := by rw [le_div_iff₀ hρ₂]; linarith
    exact hlt_pow.not_ge (Real.rpow_le_rpow (by norm_num) hge_div (by positivity))
  have hd_eq_dT : d = dTilde := by
    by_contra hne
    have hmin : dTilde = ρ₂ / 4 :=
      min_eq_right (le_of_not_gt fun hlt ↦ hne (min_eq_left hlt.le).symm)
    exact hdT_lt.ne hmin
  have hd_bound : d ≤ nestedBallDriftConst n * (α₁ + α₂) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * ρ₂ := by
    rw [hd_eq_dT]
    exact (div_le_iff₀ hρ₂).1 hratio_le
  linarith [sub_nonneg.2 hρ₁₂]

end PaperLib.Analysis.Sobolev

end
