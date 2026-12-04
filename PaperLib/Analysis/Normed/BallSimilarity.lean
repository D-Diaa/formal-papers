/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Real-Affine Closed-Ball Similarity Rigidity

If a real-affine map `f : E →ᵃ[ℝ] F` from a real seminormed space `E` to a real normed space `F`
carries `Metric.closedBall c₁ r₁` onto `Metric.closedBall c₂ r₂` (`0 < r₁`, `0 < r₂`), then `f`
preserves the center (`f c₁ = c₂`), satisfies `‖f.linear v‖ ≤ (r₂ / r₁) * ‖v‖`, and has surjective
linear part with lifts `‖v‖ ≤ (r₁ / r₂) * ‖w‖`. Under `Function.Injective f`, `f` is a bijective
affine similarity with factor `r₂ / r₁`, canonical `AffineEquiv` and `LinearIsometryEquiv`, and
preservation of all open and closed balls. When `E` and `F` are finite-dimensional with equal real
dimension (in particular `E = F`, covering `ℂ`), injectivity and similarity hold automatically.

## Main declarations

* `AffineMap.map_center_of_image_closedBall`,
  `AffineMap.linear_image_closedBall_zero_of_image_closedBall`,
  `AffineMap.norm_linear_le_of_image_closedBall`, `AffineMap.dist_le_of_image_closedBall`,
  `AffineMap.exists_linear_eq_and_norm_le_of_image_closedBall`,
  `AffineMap.surjective_linear_of_image_closedBall`, `AffineMap.surjective_of_image_closedBall`.
* `AffineMap.bijective_linear_of_image_closedBall`, `AffineMap.bijective_of_image_closedBall`,
  `AffineMap.norm_linear_of_image_closedBall`, `AffineMap.dist_eq_of_image_closedBall`,
  `AffineMap.affineEquivOfImageClosedBall`, `AffineMap.linearIsometryEquivOfImageClosedBall`,
  `AffineMap.image_closedBall_of_image_closedBall`,
  `AffineMap.preimage_closedBall_of_image_closedBall`,
  `AffineMap.image_ball_of_image_closedBall`, `AffineMap.preimage_ball_of_image_closedBall`.
* `AffineMap.injective_linear_of_image_closedBall_of_finrank_eq`,
  `AffineMap.injective_of_image_closedBall_of_finrank_eq`,
  `AffineMap.dist_eq_of_image_closedBall_of_finrank_eq`,
  `AffineMap.affineEquivOfImageClosedBallOfFinrankEq`,
  `AffineMap.linearIsometryEquivOfImageClosedBallOfFinrankEq`,
  `AffineMap.injective_of_image_closedBall_self`, `AffineMap.dist_eq_of_image_closedBall_self`,
  `AffineMap.affineEquivOfImageClosedBallSelf`,
  `AffineMap.linearIsometryEquivOfImageClosedBallSelf`.
* `AffineMap.complexConjScale_closedBall_witness`, `AffineMap.fst_image_closedBall_zero_one`,
  `AffineMap.fst_not_dist_scaling_of_image_closedBall`,
  `AffineMap.id_image_closedBall_neg_radius_witness`.
-/

public section

namespace AffineMap

private lemma div_mul_le_iff_le_div_mul {a b r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (r₁ / r₂) * a ≤ b ↔ a ≤ (r₂ / r₁) * b := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hr₂, div_mul_eq_mul_div, le_div_iff₀ hr₁]
  constructor <;> intro h <;> linarith

private lemma div_mul_lt_iff_lt_div_mul {a b r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (r₁ / r₂) * a < b ↔ a < (r₂ / r₁) * b := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ hr₂, div_mul_eq_mul_div, lt_div_iff₀ hr₁]
  constructor <;> intro h <;> linarith

section General

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c₁ : E} {c₂ : F} {r₁ r₂ : ℝ} (f : E →ᵃ[ℝ] F)

/-- Any real-affine map carrying `Metric.closedBall c₁ r₁` onto a nonempty closed ball
`Metric.closedBall c₂ r₂` (`0 ≤ r₂`) preserves the center: `f c₁ = c₂`. -/
theorem map_center_of_image_closedBall (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂)
    (hr₂ : 0 ≤ r₂) : f c₁ = c₂ := by
  by_contra hne
  set d : ℝ := ‖f c₁ - c₂‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set y : F := c₂ + (r₂ / d) • (c₂ - f c₁)
  have hy_mem : y ∈ Metric.closedBall c₂ r₂ := by
    rw [Metric.mem_closedBall, dist_eq_norm, show y - c₂ = (r₂ / d) • (c₂ - f c₁) by simp [y],
      norm_smul, Real.norm_of_nonneg (div_nonneg hr₂ hd.le), norm_sub_rev]
    simp [d, hd.ne']
  obtain ⟨x, hx, hfx⟩ := h.symm ▸ hy_mem
  have hx'_mem : (2 : ℝ) • c₁ - x ∈ Metric.closedBall c₁ r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    rwa [show (2 : ℝ) • c₁ - x - c₁ = -(x - c₁) by rw [two_smul]; abel, norm_neg]
  have hfx' : f ((2 : ℝ) • c₁ - x) = (2 : ℝ) • f c₁ - y := by
    rw [show (2 : ℝ) • c₁ - x = (c₁ - x) +ᵥ c₁ by rw [vadd_eq_add, two_smul]; abel, f.map_vadd,
      vadd_eq_add, ← neg_sub x c₁, map_neg, ← vsub_eq_sub, f.linear_apply_vsub, vsub_eq_sub,
      hfx, two_smul]; abel
  have hrefl : (2 : ℝ) • f c₁ - y ∈ Metric.closedBall c₂ r₂ :=
    h ▸ hfx' ▸ Set.mem_image_of_mem f hx'_mem
  rw [Metric.mem_closedBall, dist_eq_norm,
    show (2 : ℝ) • f c₁ - y - c₂ = (2 + r₂ / d) • (f c₁ - c₂) by
      simp only [y, add_smul, two_smul, smul_sub]; abel,
    norm_smul, Real.norm_of_nonneg (by positivity)] at hrefl
  have hcalc : (2 + r₂ / d) * d = 2 * d + r₂ := by field_simp [hd.ne']
  linarith

/-- If `f` sends `Metric.closedBall c₁ r₁` onto `Metric.closedBall c₂ r₂` (`0 ≤ r₂`), then
`f.linear` sends `Metric.closedBall 0 r₁` onto `Metric.closedBall 0 r₂`. -/
theorem linear_image_closedBall_zero_of_image_closedBall
    (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂) (hr₂ : 0 ≤ r₂) :
    f.linear '' Metric.closedBall 0 r₁ = Metric.closedBall 0 r₂ := by
  have hc := f.map_center_of_image_closedBall h hr₂
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hfv : f (v + c₁) ∈ Metric.closedBall c₂ r₂ :=
      h ▸ Set.mem_image_of_mem f (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
    rw [← vadd_eq_add, f.map_vadd, vadd_eq_add, hc] at hfv
    simpa [Metric.mem_closedBall, dist_eq_norm] using hfv
  · intro hw
    obtain ⟨x, hx, hfx⟩ := h.symm ▸
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw : w + c₂ ∈ Metric.closedBall c₂ r₂)
    refine ⟨x - c₁, by simpa [Metric.mem_closedBall, dist_eq_norm] using hx, ?_⟩
    rw [← vsub_eq_sub, f.linear_apply_vsub, vsub_eq_sub, hfx, hc, add_sub_cancel_right]

/-- Norm upper bound: `‖f.linear v‖ ≤ (r₂ / r₁) * ‖v‖` when `0 < r₁` and `0 ≤ r₂`. -/
theorem norm_linear_le_of_image_closedBall
    (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂) (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂)
    (v : E) : ‖f.linear v‖ ≤ (r₂ / r₁) * ‖v‖ := by
  have hl := f.linear_image_closedBall_zero_of_image_closedBall h hr₂
  by_cases hv : ‖v‖ = 0
  · rw [hv, mul_zero]
    by_contra hlt
    push Not at hlt
    set t : ℝ := (r₂ + 1) / ‖f.linear v‖
    have hftv : f.linear (t • v) ∈ Metric.closedBall (0 : F) r₂ :=
      hl ▸ Set.mem_image_of_mem f.linear
        (by rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hv, mul_zero]; exact hr₁.le)
    rw [Metric.mem_closedBall, dist_zero_right, map_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg (by linarith) hlt.le),
      div_mul_cancel₀ (r₂ + 1) hlt.ne'] at hftv
    linarith
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    have hfu : f.linear ((r₁ / ‖v‖) • v) ∈ Metric.closedBall (0 : F) r₂ :=
      hl ▸ Set.mem_image_of_mem f.linear (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr₁.le hv_pos.le), div_mul_cancel₀ r₁ hv])
    rw [Metric.mem_closedBall, dist_zero_right, map_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr₁.le hv_pos.le), div_mul_eq_mul_div,
      div_le_iff₀ hv_pos] at hfu
    rw [div_mul_eq_mul_div, le_div_iff₀ hr₁]; linarith

/-- Distance upper bound: `f` is `(r₂ / r₁)`-Lipschitz whenever `0 < r₁` and `0 ≤ r₂`. -/
theorem dist_le_of_image_closedBall (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂)
    (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂) (x y : E) : dist (f x) (f y) ≤ (r₂ / r₁) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← vsub_eq_sub, ← f.linear_apply_vsub, vsub_eq_sub]
  exact f.norm_linear_le_of_image_closedBall h hr₁ hr₂ (x - y)

/-- Quantitative surjectivity: every `w : F` admits a lift `v : E` with `f.linear v = w` and
`‖v‖ ≤ (r₁ / r₂) * ‖w‖` whenever `0 < r₂`. -/
theorem exists_linear_eq_and_norm_le_of_image_closedBall
    (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂) (hr₂ : 0 < r₂) (w : F) :
    ∃ v : E, f.linear v = w ∧ ‖v‖ ≤ (r₁ / r₂) * ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw], by simp [hw]⟩
  · have hl := f.linear_image_closedBall_zero_of_image_closedBall h hr₂.le
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    obtain ⟨u, hu, hfu⟩ := hl.symm ▸ (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr₂.le hw_pos.le), div_mul_cancel₀ r₂ hw_pos.ne'] :
      (r₂ / ‖w‖) • w ∈ Metric.closedBall (0 : F) r₂)
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    refine ⟨(‖w‖ / r₂) • u, ?_, ?_⟩
    · rw [map_smul, hfu, smul_smul,
        show (‖w‖ / r₂) * (r₂ / ‖w‖) = 1 by field_simp [hr₂.ne', hw_pos.ne'], one_smul]
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hw_pos.le hr₂.le)]
      calc ‖w‖ / r₂ * ‖u‖ ≤ ‖w‖ / r₂ * r₁ :=
            mul_le_mul_of_nonneg_left hu (div_nonneg hw_pos.le hr₂.le)
        _ = r₁ / r₂ * ‖w‖ := by ring

/-- Surjectivity of `f.linear` whenever `0 < r₂`. -/
theorem surjective_linear_of_image_closedBall
    (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂) (hr₂ : 0 < r₂) :
    Function.Surjective f.linear := fun w ↦
  let ⟨v, hv, _⟩ := f.exists_linear_eq_and_norm_le_of_image_closedBall h hr₂ w; ⟨v, hv⟩

/-- Surjectivity of `f` whenever `0 < r₂`. -/
theorem surjective_of_image_closedBall (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂)
    (hr₂ : 0 < r₂) : Function.Surjective f :=
  f.linear_surjective_iff.mp (f.surjective_linear_of_image_closedBall h hr₂)

end General

section Injective

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c₁ : E} {c₂ : F} {r₁ r₂ : ℝ} (f : E →ᵃ[ℝ] F)
  (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂)

include h

/-- Bijectivity of `f.linear` for an injective real-affine ball map (`0 < r₂`). -/
theorem bijective_linear_of_image_closedBall (hr₂ : 0 < r₂) (hf : Function.Injective f) :
    Function.Bijective f.linear :=
  ⟨f.linear_injective_iff.mpr hf, f.surjective_linear_of_image_closedBall h hr₂⟩

/-- Bijectivity of `f` for an injective real-affine ball map (`0 < r₂`). -/
theorem bijective_of_image_closedBall (hr₂ : 0 < r₂) (hf : Function.Injective f) :
    Function.Bijective f :=
  ⟨hf, f.surjective_of_image_closedBall h hr₂⟩

/-- Exact norm scaling: `‖f.linear v‖ = (r₂ / r₁) * ‖v‖` (`0 < r₁`, `0 < r₂`). -/
theorem norm_linear_of_image_closedBall (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hf : Function.Injective f)
    (v : E) : ‖f.linear v‖ = (r₂ / r₁) * ‖v‖ := by
  apply le_antisymm (f.norm_linear_le_of_image_closedBall h hr₁ hr₂.le v)
  obtain ⟨v', hv', hnorm⟩ := f.exists_linear_eq_and_norm_le_of_image_closedBall h hr₂ (f.linear v)
  rw [f.linear_injective_iff.mpr hf hv'] at hnorm
  exact (div_mul_le_iff_le_div_mul hr₂ hr₁).mpr hnorm

/-- Exact distance scaling: `dist (f x) (f y) = (r₂ / r₁) * dist x y` (`0 < r₁`, `0 < r₂`). -/
theorem dist_eq_of_image_closedBall (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hf : Function.Injective f)
    (x y : E) : dist (f x) (f y) = (r₂ / r₁) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← vsub_eq_sub, ← f.linear_apply_vsub, vsub_eq_sub]
  exact f.norm_linear_of_image_closedBall h hr₁ hr₂ hf (x - y)

/-- Canonical affine equivalence `E ≃ᵃ[ℝ] F` of an injective real-affine ball map (`0 < r₂`). -/
noncomputable def affineEquivOfImageClosedBall (hr₂ : 0 < r₂) (hf : Function.Injective f) :
    E ≃ᵃ[ℝ] F :=
  AffineEquiv.ofBijective (f.bijective_of_image_closedBall h hr₂ hf)

theorem affineEquivOfImageClosedBall_def (hr₂ : 0 < r₂) (hf : Function.Injective f) :
    f.affineEquivOfImageClosedBall h hr₂ hf =
      AffineEquiv.ofBijective (f.bijective_of_image_closedBall h hr₂ hf) := by rfl

@[simp]
theorem affineEquivOfImageClosedBall_apply (hr₂ : 0 < r₂) (hf : Function.Injective f) (x : E) :
    f.affineEquivOfImageClosedBall h hr₂ hf x = f x := by rfl

@[simp]
theorem affineEquivOfImageClosedBall_toAffineMap (hr₂ : 0 < r₂) (hf : Function.Injective f) :
    (f.affineEquivOfImageClosedBall h hr₂ hf).toAffineMap = f := by ext x; rfl

@[simp]
theorem affineEquivOfImageClosedBall_linear_apply (hr₂ : 0 < r₂) (hf : Function.Injective f)
    (v : E) : (f.affineEquivOfImageClosedBall h hr₂ hf).linear v = f.linear v := by rfl

@[simp]
theorem affineEquivOfImageClosedBall_symm_apply_apply (hr₂ : 0 < r₂) (hf : Function.Injective f)
    (x : E) : (f.affineEquivOfImageClosedBall h hr₂ hf).symm (f x) = x :=
  (f.affineEquivOfImageClosedBall h hr₂ hf).symm_apply_apply x

@[simp]
theorem apply_affineEquivOfImageClosedBall_symm (hr₂ : 0 < r₂) (hf : Function.Injective f)
    (y : F) : f ((f.affineEquivOfImageClosedBall h hr₂ hf).symm y) = y :=
  (f.affineEquivOfImageClosedBall h hr₂ hf).apply_symm_apply y

@[simp]
theorem affineEquivOfImageClosedBall_symm_center (hr₂ : 0 < r₂) (hf : Function.Injective f) :
    (f.affineEquivOfImageClosedBall h hr₂ hf).symm c₂ = c₁ :=
  (f.affineEquivOfImageClosedBall h hr₂ hf).symm_apply_eq.mpr
    (f.map_center_of_image_closedBall h hr₂.le).symm

/-- Inverse distance scaling for `affineEquivOfImageClosedBall`. -/
theorem dist_affineEquivOfImageClosedBall_symm (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) (y₁ y₂ : F) :
    dist ((f.affineEquivOfImageClosedBall h hr₂ hf).symm y₁)
      ((f.affineEquivOfImageClosedBall h hr₂ hf).symm y₂) = (r₁ / r₂) * dist y₁ y₂ := by
  set e := f.affineEquivOfImageClosedBall h hr₂ hf
  have hdist : dist y₁ y₂ = (r₂ / r₁) * dist (e.symm y₁) (e.symm y₂) := by
    simpa [e] using f.dist_eq_of_image_closedBall h hr₁ hr₂ hf (e.symm y₁) (e.symm y₂)
  rw [hdist, ← mul_assoc]; field_simp [hr₁.ne', hr₂.ne']

/-- Canonical linear isometry equivalence `(r₁ / r₂) • f.linear : E ≃ₗᵢ[ℝ] F` of an injective
real-affine ball map (`0 < r₁`, `0 < r₂`). -/
noncomputable def linearIsometryEquivOfImageClosedBall (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) : E ≃ₗᵢ[ℝ] F :=
  { LinearEquiv.ofBijective ((r₁ / r₂) • f.linear)
      (by
        have hbij := f.bijective_linear_of_image_closedBall h hr₂ hf
        refine ⟨fun x y hxy ↦ hbij.1 (smul_right_injective F (div_ne_zero hr₁.ne' hr₂.ne') hxy),
          fun y ↦ ?_⟩
        obtain ⟨x, hx⟩ := hbij.2 ((r₂ / r₁) • y)
        exact ⟨x, by simp only [LinearMap.smul_apply, hx, smul_smul,
          show (r₁ / r₂) * (r₂ / r₁) = 1 by field_simp [hr₁.ne', hr₂.ne'], one_smul]⟩) with
    norm_map' := fun v ↦ by
      change ‖(r₁ / r₂) • f.linear v‖ = ‖v‖
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr₁.le hr₂.le),
        f.norm_linear_of_image_closedBall h hr₁ hr₂ hf v]; field_simp [hr₁.ne', hr₂.ne'] }

theorem linearIsometryEquivOfImageClosedBall_toLinearMap (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) :
    (f.linearIsometryEquivOfImageClosedBall h hr₁ hr₂ hf).toLinearMap = (r₁ / r₂) • f.linear := by
  rfl

@[simp]
theorem linearIsometryEquivOfImageClosedBall_apply (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) (v : E) :
    f.linearIsometryEquivOfImageClosedBall h hr₁ hr₂ hf v = (r₁ / r₂) • f.linear v := by rfl

@[simp]
theorem linearIsometryEquivOfImageClosedBall_symm_apply (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) (w : F) :
    (f.linearIsometryEquivOfImageClosedBall h hr₁ hr₂ hf).symm w =
      (r₂ / r₁) • (f.affineEquivOfImageClosedBall h hr₂ hf).linear.symm w := by
  set L := f.linearIsometryEquivOfImageClosedBall h hr₁ hr₂ hf
  set e := f.affineEquivOfImageClosedBall h hr₂ hf
  apply L.injective
  rw [L.apply_symm_apply, linearIsometryEquivOfImageClosedBall_apply, map_smul, smul_smul,
    show f.linear (e.linear.symm w) = w from e.linear.apply_symm_apply w,
    show (r₁ / r₂) * (r₂ / r₁) = 1 by field_simp [hr₁.ne', hr₂.ne'], one_smul]

/-- Similarity decomposition `f x = c₂ + (r₂ / r₁) • U (x - c₁)`. -/
theorem apply_eq_center_add_smul_linearIsometryEquiv (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) (x : E) :
    f x = c₂ + (r₂ / r₁) • f.linearIsometryEquivOfImageClosedBall h hr₁ hr₂ hf (x - c₁) := by
  rw [linearIsometryEquivOfImageClosedBall_apply, smul_smul,
    show (r₂ / r₁) * (r₁ / r₂) = 1 by field_simp [hr₁.ne', hr₂.ne'], one_smul,
    ← vsub_eq_sub, f.linear_apply_vsub, vsub_eq_sub,
    f.map_center_of_image_closedBall h hr₂.le]; abel

/-- Inverse similarity decomposition `e.symm y = c₁ + (r₁ / r₂) • U.symm (y - c₂)`. -/
theorem affineEquivOfImageClosedBall_symm_eq (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) (y : F) :
    (f.affineEquivOfImageClosedBall h hr₂ hf).symm y =
      c₁ + (r₁ / r₂) • (f.linearIsometryEquivOfImageClosedBall h hr₁ hr₂ hf).symm (y - c₂) := by
  apply hf
  rw [apply_affineEquivOfImageClosedBall_symm,
    f.apply_eq_center_add_smul_linearIsometryEquiv h hr₁ hr₂ hf, add_sub_cancel_left, map_smul,
    LinearIsometryEquiv.apply_symm_apply, smul_smul,
    show (r₂ / r₁) * (r₁ / r₂) = 1 by field_simp [hr₁.ne', hr₂.ne'], one_smul, add_sub_cancel]

/-- Image of an arbitrary closed ball under an injective real-affine ball-similarity. -/
theorem image_closedBall_of_image_closedBall (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) (x : E) (r : ℝ) :
    f '' Metric.closedBall x r = Metric.closedBall (f x) ((r₂ / r₁) * r) := by
  set e := f.affineEquivOfImageClosedBall h hr₂ hf
  change e.toEquiv '' Metric.closedBall x r = _; rw [e.toEquiv.image_eq_preimage_symm]
  ext y
  change dist (e.symm y) x ≤ r ↔ dist y (f x) ≤ (r₂ / r₁) * r
  have hdist : dist (e.symm y) x = (r₁ / r₂) * dist y (f x) := by
    simpa [e] using f.dist_affineEquivOfImageClosedBall_symm h hr₁ hr₂ hf y (f x)
  rw [hdist, div_mul_le_iff_le_div_mul hr₁ hr₂]

/-- Preimage of an arbitrary closed ball under an injective real-affine ball-similarity. -/
theorem preimage_closedBall_of_image_closedBall (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) (y : F) (r : ℝ) :
    f ⁻¹' Metric.closedBall y r =
      Metric.closedBall ((f.affineEquivOfImageClosedBall h hr₂ hf).symm y) ((r₁ / r₂) * r) := by
  set e := f.affineEquivOfImageClosedBall h hr₂ hf
  ext x
  have hdist : dist (f x) y = (r₂ / r₁) * dist x (e.symm y) := by
    simpa [e] using f.dist_eq_of_image_closedBall h hr₁ hr₂ hf x (e.symm y)
  simp only [Set.mem_preimage, Metric.mem_closedBall, hdist, div_mul_le_iff_le_div_mul hr₂ hr₁]

/-- Preimage of a closed ball centered at `f x` under an injective real-affine ball-similarity. -/
theorem preimage_closedBall_apply_of_image_closedBall (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Function.Injective f) (x : E) (r : ℝ) :
    f ⁻¹' Metric.closedBall (f x) r = Metric.closedBall x ((r₁ / r₂) * r) := by
  rw [f.preimage_closedBall_of_image_closedBall h hr₁ hr₂ hf,
    affineEquivOfImageClosedBall_symm_apply_apply]

/-- Image of an arbitrary open ball under an injective real-affine ball-similarity. -/
theorem image_ball_of_image_closedBall (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hf : Function.Injective f)
    (x : E) (r : ℝ) : f '' Metric.ball x r = Metric.ball (f x) ((r₂ / r₁) * r) := by
  set e := f.affineEquivOfImageClosedBall h hr₂ hf
  change e.toEquiv '' Metric.ball x r = _; rw [e.toEquiv.image_eq_preimage_symm]
  ext y
  change dist (e.symm y) x < r ↔ dist y (f x) < (r₂ / r₁) * r
  have hdist : dist (e.symm y) x = (r₁ / r₂) * dist y (f x) := by
    simpa [e] using f.dist_affineEquivOfImageClosedBall_symm h hr₁ hr₂ hf y (f x)
  rw [hdist, div_mul_lt_iff_lt_div_mul hr₁ hr₂]

/-- Preimage of an arbitrary open ball under an injective real-affine ball-similarity. -/
theorem preimage_ball_of_image_closedBall (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hf : Function.Injective f)
    (y : F) (r : ℝ) :
    f ⁻¹' Metric.ball y r =
      Metric.ball ((f.affineEquivOfImageClosedBall h hr₂ hf).symm y) ((r₁ / r₂) * r) := by
  set e := f.affineEquivOfImageClosedBall h hr₂ hf
  ext x
  have hdist : dist (f x) y = (r₂ / r₁) * dist x (e.symm y) := by
    simpa [e] using f.dist_eq_of_image_closedBall h hr₁ hr₂ hf x (e.symm y)
  simp only [Set.mem_preimage, Metric.mem_ball, hdist, div_mul_lt_iff_lt_div_mul hr₂ hr₁]

end Injective

section FiniteDimensional

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {c₁ : E} {c₂ : F} {r₁ r₂ : ℝ} (f : E →ᵃ[ℝ] F)
  (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂)

include h

/-- Automatic injectivity of `f.linear` between finite-dimensional spaces of equal dimension. -/
theorem injective_linear_of_image_closedBall_of_finrank_eq (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) : Function.Injective f.linear :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
    (f.surjective_linear_of_image_closedBall h hr₂)

/-- Automatic injectivity of `f` between finite-dimensional spaces of equal dimension. -/
theorem injective_of_image_closedBall_of_finrank_eq (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) : Function.Injective f :=
  f.linear_injective_iff.mp (f.injective_linear_of_image_closedBall_of_finrank_eq h hr₂ hdim)

/-- Automatic bijectivity of `f` between finite-dimensional spaces of equal dimension. -/
theorem bijective_of_image_closedBall_of_finrank_eq (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) : Function.Bijective f :=
  f.bijective_of_image_closedBall h hr₂ (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim)

/-- Automatic exact norm scaling between finite-dimensional spaces of equal dimension. -/
theorem norm_linear_of_image_closedBall_of_finrank_eq (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (v : E) : ‖f.linear v‖ = (r₂ / r₁) * ‖v‖ :=
  f.norm_linear_of_image_closedBall h hr₁ hr₂
    (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) v

/-- Automatic exact distance scaling between finite-dimensional spaces of equal dimension. -/
theorem dist_eq_of_image_closedBall_of_finrank_eq (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (x y : E) :
    dist (f x) (f y) = (r₂ / r₁) * dist x y :=
  f.dist_eq_of_image_closedBall h hr₁ hr₂
    (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) x y

/-- Automatic closed-ball image scaling between finite-dimensional spaces of equal dimension. -/
theorem image_closedBall_of_image_closedBall_of_finrank_eq (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (x : E) (r : ℝ) :
    f '' Metric.closedBall x r = Metric.closedBall (f x) ((r₂ / r₁) * r) :=
  f.image_closedBall_of_image_closedBall h hr₁ hr₂
    (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) x r

/-- Automatic open-ball image scaling between finite-dimensional spaces of equal dimension. -/
theorem image_ball_of_image_closedBall_of_finrank_eq (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (x : E) (r : ℝ) :
    f '' Metric.ball x r = Metric.ball (f x) ((r₂ / r₁) * r) :=
  f.image_ball_of_image_closedBall h hr₁ hr₂
    (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) x r

/-- Canonical affine equivalence between finite-dimensional spaces of equal dimension. -/
noncomputable def affineEquivOfImageClosedBallOfFinrankEq (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) : E ≃ᵃ[ℝ] F :=
  f.affineEquivOfImageClosedBall h hr₂ (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim)

theorem affineEquivOfImageClosedBallOfFinrankEq_def (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    f.affineEquivOfImageClosedBallOfFinrankEq h hr₂ hdim =
      f.affineEquivOfImageClosedBall h hr₂
        (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) := by rfl

@[simp]
theorem affineEquivOfImageClosedBallOfFinrankEq_apply (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (x : E) :
    f.affineEquivOfImageClosedBallOfFinrankEq h hr₂ hdim x = f x := by rfl

@[simp]
theorem affineEquivOfImageClosedBallOfFinrankEq_symm_apply_apply (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (x : E) :
    (f.affineEquivOfImageClosedBallOfFinrankEq h hr₂ hdim).symm (f x) = x :=
  f.affineEquivOfImageClosedBall_symm_apply_apply h hr₂
    (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) x

@[simp]
theorem apply_affineEquivOfImageClosedBallOfFinrankEq_symm (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (y : F) :
    f ((f.affineEquivOfImageClosedBallOfFinrankEq h hr₂ hdim).symm y) = y :=
  f.apply_affineEquivOfImageClosedBall_symm h hr₂
    (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) y

/-- Inverse distance scaling for `affineEquivOfImageClosedBallOfFinrankEq`. -/
theorem dist_affineEquivOfImageClosedBallOfFinrankEq_symm (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (y₁ y₂ : F) :
    dist ((f.affineEquivOfImageClosedBallOfFinrankEq h hr₂ hdim).symm y₁)
      ((f.affineEquivOfImageClosedBallOfFinrankEq h hr₂ hdim).symm y₂) = (r₁ / r₂) * dist y₁ y₂ :=
  f.dist_affineEquivOfImageClosedBall_symm h hr₁ hr₂
    (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) y₁ y₂

/-- Canonical linear isometry equivalence `(r₁ / r₂) • f.linear` for equal finite dimension. -/
noncomputable def linearIsometryEquivOfImageClosedBallOfFinrankEq (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) : E ≃ₗᵢ[ℝ] F :=
  f.linearIsometryEquivOfImageClosedBall h hr₁ hr₂
    (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim)

theorem linearIsometryEquivOfImageClosedBallOfFinrankEq_def (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    f.linearIsometryEquivOfImageClosedBallOfFinrankEq h hr₁ hr₂ hdim =
      f.linearIsometryEquivOfImageClosedBall h hr₁ hr₂
        (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) := by rfl

@[simp]
theorem linearIsometryEquivOfImageClosedBallOfFinrankEq_apply (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (v : E) :
    f.linearIsometryEquivOfImageClosedBallOfFinrankEq h hr₁ hr₂ hdim v =
      (r₁ / r₂) • f.linear v := by rfl

@[simp]
theorem linearIsometryEquivOfImageClosedBallOfFinrankEq_symm_apply (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (w : F) :
    (f.linearIsometryEquivOfImageClosedBallOfFinrankEq h hr₁ hr₂ hdim).symm w =
      (r₂ / r₁) • (f.affineEquivOfImageClosedBallOfFinrankEq h hr₂ hdim).linear.symm w :=
  f.linearIsometryEquivOfImageClosedBall_symm_apply h hr₁ hr₂
    (f.injective_of_image_closedBall_of_finrank_eq h hr₂ hdim) w

end FiniteDimensional

section FiniteDimensionalSelf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {c₁ c₂ : E} {r₁ r₂ : ℝ} (f : E →ᵃ[ℝ] E)
  (h : f '' Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂)

include h

/-- Automatic injectivity of a finite-dimensional real-affine self-map (`0 < r₂`), covering `ℂ`. -/
theorem injective_of_image_closedBall_self (hr₂ : 0 < r₂) : Function.Injective f :=
  f.injective_of_image_closedBall_of_finrank_eq h hr₂ rfl

/-- Automatic bijectivity of a finite-dimensional real-affine self-map (`0 < r₂`). -/
theorem bijective_of_image_closedBall_self (hr₂ : 0 < r₂) : Function.Bijective f :=
  f.bijective_of_image_closedBall_of_finrank_eq h hr₂ rfl

/-- Automatic exact norm scaling for finite-dimensional real-affine self-maps. -/
theorem norm_linear_of_image_closedBall_self (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (v : E) :
    ‖f.linear v‖ = (r₂ / r₁) * ‖v‖ :=
  f.norm_linear_of_image_closedBall_of_finrank_eq h hr₁ hr₂ rfl v

/-- Automatic exact distance scaling for finite-dimensional real-affine self-maps (e.g. `ℂ`). -/
theorem dist_eq_of_image_closedBall_self (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x y : E) :
    dist (f x) (f y) = (r₂ / r₁) * dist x y :=
  f.dist_eq_of_image_closedBall_of_finrank_eq h hr₁ hr₂ rfl x y

/-- Canonical affine self-equivalence of a finite-dimensional real normed space (`0 < r₂`). -/
noncomputable def affineEquivOfImageClosedBallSelf (hr₂ : 0 < r₂) : E ≃ᵃ[ℝ] E :=
  f.affineEquivOfImageClosedBallOfFinrankEq h hr₂ rfl

theorem affineEquivOfImageClosedBallSelf_def (hr₂ : 0 < r₂) :
    f.affineEquivOfImageClosedBallSelf h hr₂ =
      f.affineEquivOfImageClosedBallOfFinrankEq h hr₂ rfl := by rfl

@[simp]
theorem affineEquivOfImageClosedBallSelf_apply (hr₂ : 0 < r₂) (x : E) :
    f.affineEquivOfImageClosedBallSelf h hr₂ x = f x := by rfl

@[simp]
theorem affineEquivOfImageClosedBallSelf_symm_apply_apply (hr₂ : 0 < r₂) (x : E) :
    (f.affineEquivOfImageClosedBallSelf h hr₂).symm (f x) = x :=
  f.affineEquivOfImageClosedBallOfFinrankEq_symm_apply_apply h hr₂ rfl x

@[simp]
theorem apply_affineEquivOfImageClosedBallSelf_symm (hr₂ : 0 < r₂) (y : E) :
    f ((f.affineEquivOfImageClosedBallSelf h hr₂).symm y) = y :=
  f.apply_affineEquivOfImageClosedBallOfFinrankEq_symm h hr₂ rfl y

/-- Canonical linear isometry self-equivalence `(r₁ / r₂) • f.linear : E ≃ₗᵢ[ℝ] E`. -/
noncomputable def linearIsometryEquivOfImageClosedBallSelf (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    E ≃ₗᵢ[ℝ] E :=
  f.linearIsometryEquivOfImageClosedBallOfFinrankEq h hr₁ hr₂ rfl

theorem linearIsometryEquivOfImageClosedBallSelf_def (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    f.linearIsometryEquivOfImageClosedBallSelf h hr₁ hr₂ =
      f.linearIsometryEquivOfImageClosedBallOfFinrankEq h hr₁ hr₂ rfl := by rfl

@[simp]
theorem linearIsometryEquivOfImageClosedBallSelf_apply (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (v : E) :
    f.linearIsometryEquivOfImageClosedBallSelf h hr₁ hr₂ v = (r₁ / r₂) • f.linear v := by rfl

@[simp]
theorem linearIsometryEquivOfImageClosedBallSelf_symm_apply (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (w : E) :
    (f.linearIsometryEquivOfImageClosedBallSelf h hr₁ hr₂).symm w =
      (r₂ / r₁) • (f.affineEquivOfImageClosedBallSelf h hr₂).linear.symm w :=
  f.linearIsometryEquivOfImageClosedBallOfFinrankEq_symm_apply h hr₁ hr₂ rfl w

end FiniteDimensionalSelf

section Witnesses

/-- Active `[Nontrivial]` non-vacuity witness on `ℂ`: `z ↦ 2 • star z + 1` maps
`Metric.closedBall (0 : ℂ) 1` onto `Metric.closedBall (1 : ℂ) 2`, fixes the center, is bijective,
and scales every distance by `2`. -/
theorem complexConjScale_closedBall_witness :
    ∃ f : ℂ →ᵃ[ℝ] ℂ,
      f '' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall (1 : ℂ) 2 ∧
      f 0 = 1 ∧ Function.Bijective f ∧
      ∀ z₁ z₂ : ℂ, dist (f z₁) (f z₂) = 2 * dist z₁ z₂ := by
  let f : ℂ →ᵃ[ℝ] ℂ :=
    { toFun := fun z ↦ (2 : ℝ) • star z + 1
      linear := (2 : ℝ) • Complex.conjCLE.toLinearMap
      map_vadd' := fun p v ↦ by
        change (2 : ℝ) • star (v + p) + 1 = (2 : ℝ) • star v + ((2 : ℝ) • star p + 1)
        rw [star_add, smul_add]; abel }
  have himg : f '' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall (1 : ℂ) 2 := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_eq_norm,
        show f z - 1 = (2 : ℝ) • star z from add_sub_cancel_right _ _,
        norm_smul, Real.norm_of_nonneg (by positivity), norm_star]; linarith
    · intro hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      refine ⟨(2⁻¹ : ℝ) • star (w - 1), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity), norm_star]; linarith
      · change (2 : ℝ) • star ((2⁻¹ : ℝ) • star (w - 1)) + 1 = w
        rw [star_smul, star_trivial, star_star, smul_smul]; norm_num
  refine ⟨f, himg, f.map_center_of_image_closedBall himg (by positivity),
    f.bijective_of_image_closedBall_self himg (by positivity), fun z₁ z₂ ↦ ?_⟩
  simpa using f.dist_eq_of_image_closedBall_self himg (by positivity) (by positivity) z₁ z₂

/-- Sharpness witness: `AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ` carries `Metric.closedBall (0 : ℝ × ℝ) 1`
onto `Metric.closedBall (0 : ℝ) 1`. -/
theorem fst_image_closedBall_zero_one :
    (AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ) '' Metric.closedBall (0 : ℝ × ℝ) 1 =
      Metric.closedBall (0 : ℝ) 1 := by
  ext x; constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hab ⊢
    exact le_trans (le_max_left ‖a‖ ‖b‖) (by simpa [Prod.norm_def] using hab)
  · intro hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact ⟨(x, 0), by simpa [Metric.mem_closedBall, Prod.norm_def] using hx, rfl⟩

/-- Sharpness witness: without injectivity or equal finite dimension, `AffineMap.fst` maps the
unit closed ball of `ℝ × ℝ` onto that of `ℝ` without being injective or preserving distances. -/
theorem fst_not_dist_scaling_of_image_closedBall :
    (AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ) '' Metric.closedBall (0 : ℝ × ℝ) 1 =
        Metric.closedBall (0 : ℝ) 1 ∧
      ¬ Function.Injective (AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ) ∧
      ¬ ∀ x y : ℝ × ℝ,
        dist ((AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ) x) ((AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ) y) =
          (1 / 1) * dist x y := by
  refine ⟨fst_image_closedBall_zero_one, fun hinj ↦ ?_, fun hdist ↦ ?_⟩
  · have h01 : ((0 : ℝ), (0 : ℝ)) = (0, 1) := hinj rfl
    exact zero_ne_one (congrArg Prod.snd h01)
  · have h01 := hdist (0, 0) (0, 1); simp [Prod.dist_eq] at h01

/-- Sharpness witness for `0 ≤ r₂`: `AffineMap.id ℝ ℝ` sends `Metric.closedBall 0 (-1)` onto
`Metric.closedBall 1 (-1)` (both empty) while `AffineMap.id ℝ ℝ 0 ≠ 1`. -/
theorem id_image_closedBall_neg_radius_witness :
    AffineMap.id ℝ ℝ '' Metric.closedBall (0 : ℝ) (-1) = Metric.closedBall (1 : ℝ) (-1) ∧
      AffineMap.id ℝ ℝ 0 ≠ 1 :=
  ⟨by simp, by norm_num⟩

end Witnesses

end AffineMap
