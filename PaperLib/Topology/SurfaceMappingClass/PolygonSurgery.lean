module

public import PaperLib.Topology.SurfaceMappingClass.PolygonDisk
public import PaperLib.Topology.SurfaceMappingClass.PolygonGluing

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# General 4-Piece Cut-and-Paste Homeomorphisms

This module proves the general 4-piece untwisted and twisted cut-and-paste homeomorphisms for
polygonal surface quotients:

- `Homeomorph.MappingClassGroup.polygonQuotient_cutPaste_general_untwisted`:
  `P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, !s)] ++ Q₂ ≃ₜ`
  `P₂ ++ [(c, false)] ++ P₁ ++ Q₂ ++ [(c, true)] ++ Q₁`.
- `Homeomorph.MappingClassGroup.polygonQuotient_cutPaste_general_twisted`:
  `P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, s)] ++ Q₂ ≃ₜ`
  `invertWord P₁ ++ [(c, true)] ++ invertWord P₂ ++ Q₂ ++ [(c, true)] ++ Q₁`.
-/

public section

open Metric Set Topology

namespace Homeomorph.MappingClassGroup

/-! ### 1. Half-Disk Gluing and General Untwisted Cut-and-Paste -/

private noncomputable def upperHalfMap (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨⟨(z : ℂ).re, ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2⟩, by
    have hnorm : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    have hnsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
      have h1 : Complex.normSq (z : ℂ) = ‖(z : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
      rw [Complex.normSq_apply] at h1
      nlinarith [norm_nonneg (z : ℂ)]
    have hre2 : (z : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).im]
    set s := Real.sqrt (1 - (z : ℂ).re ^ 2)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hssq : s ^ 2 = 1 - (z : ℂ).re ^ 2 := Real.sq_sqrt (by linarith)
    have him_le : (z : ℂ).im ≤ s := by nlinarith [sq_nonneg ((z : ℂ).im - s)]
    have him_ge : -s ≤ (z : ℂ).im := by nlinarith [sq_nonneg ((z : ℂ).im + s)]
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(⟨(z : ℂ).re, ((z : ℂ).im + s) / 2⟩ : ℂ)‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp only; nlinarith
    nlinarith [norm_nonneg (⟨(z : ℂ).re, ((z : ℂ).im + s) / 2⟩ : ℂ)]⟩

private lemma continuous_upperHalfMap : Continuous upperHalfMap := by
  refine Continuous.subtype_mk ?_ _
  have hre : Continuous fun z : closedBall (0 : ℂ) 1 ↦ (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : closedBall (0 : ℂ) 1 ↦ (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hsq : Continuous fun z : closedBall (0 : ℂ) 1 ↦ Real.sqrt (1 - (z : ℂ).re ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 ↦
      ((z : ℂ).re : ℂ) + ((((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2 : ℝ) : ℂ) *
        Complex.I :=
    (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp ((him.add hsq).div_const 2)).mul continuous_const)
  exact hc.congr fun z ↦ by apply Complex.ext <;> simp

private lemma upperHalfMap_im_nonneg (z : closedBall (0 : ℂ) 1) :
    0 ≤ ((upperHalfMap z : closedBall (0 : ℂ) 1) : ℂ).im := by
  have hnsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq (z : ℂ) = ‖(z : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [Complex.normSq_apply] at h1
    nlinarith [mem_closedBall_zero_iff.mp z.2, norm_nonneg (z : ℂ)]
  have hssq : Real.sqrt (1 - (z : ℂ).re ^ 2) ^ 2 = 1 - (z : ℂ).re ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (z : ℂ).im])
  change 0 ≤ ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2
  nlinarith [Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)]

private lemma upperHalfMap_injective : Function.Injective upperHalfMap := by
  intro z₁ z₂ h
  have hre : ((upperHalfMap z₁ : closedBall (0 : ℂ) 1) : ℂ).re =
      ((upperHalfMap z₂ : closedBall (0 : ℂ) 1) : ℂ).re :=
    congrArg (fun w : closedBall (0 : ℂ) 1 ↦ (w : ℂ).re) h
  change (z₁ : ℂ).re = (z₂ : ℂ).re at hre
  have him : ((upperHalfMap z₁ : closedBall (0 : ℂ) 1) : ℂ).im =
      ((upperHalfMap z₂ : closedBall (0 : ℂ) 1) : ℂ).im :=
    congrArg (fun w : closedBall (0 : ℂ) 1 ↦ (w : ℂ).im) h
  change ((z₁ : ℂ).im + Real.sqrt (1 - (z₁ : ℂ).re ^ 2)) / 2 =
      ((z₂ : ℂ).im + Real.sqrt (1 - (z₂ : ℂ).re ^ 2)) / 2 at him
  rw [hre] at him
  exact Subtype.ext (Complex.ext hre (by linarith))

private lemma upperHalfMap_mem_range_iff (w : closedBall (0 : ℂ) 1) :
    (∃ z, upperHalfMap z = w) ↔ 0 ≤ (w : ℂ).im := by
  constructor
  · rintro ⟨z, rfl⟩; exact upperHalfMap_im_nonneg z
  · intro hw
    have hnsq : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 ≤ 1 := by
      have h1 : Complex.normSq (w : ℂ) = ‖(w : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
      rw [Complex.normSq_apply] at h1
      nlinarith [mem_closedBall_zero_iff.mp w.2, norm_nonneg (w : ℂ)]
    set s := Real.sqrt (1 - (w : ℂ).re ^ 2)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hssq : s ^ 2 = 1 - (w : ℂ).re ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (w : ℂ).im])
    have hw_le : (w : ℂ).im ≤ s := by nlinarith
    let z : closedBall (0 : ℂ) 1 := ⟨⟨(w : ℂ).re, 2 * (w : ℂ).im - s⟩, by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(⟨(w : ℂ).re, 2 * (w : ℂ).im - s⟩ : ℂ)‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp only; nlinarith
      nlinarith [norm_nonneg (⟨(w : ℂ).re, 2 * (w : ℂ).im - s⟩ : ℂ)]⟩
    refine ⟨z, Subtype.ext (Complex.ext rfl ?_)⟩
    change (2 * (w : ℂ).im - s + s) / 2 = (w : ℂ).im; ring

private lemma upperHalfMap_upper_circle {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    upperHalfMap (polygonCirclePt θ) = polygonCirclePt θ := by
  apply Subtype.ext; apply Complex.ext
  · rfl
  · change ((polygonCirclePt θ : ℂ).im +
        Real.sqrt (1 - (polygonCirclePt θ : ℂ).re ^ 2)) / 2 = (polygonCirclePt θ : ℂ).im
    have hsin : 0 ≤ Real.sin (2 * Real.pi * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hre : (polygonCirclePt θ : ℂ).re = Real.cos (2 * Real.pi * θ) := by
      rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_re]
    have him : (polygonCirclePt θ : ℂ).im = Real.sin (2 * Real.pi * θ) := by
      rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_im]
    rw [hre, him, show 1 - Real.cos (2 * Real.pi * θ) ^ 2 = Real.sin (2 * Real.pi * θ) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)], Real.sqrt_sq hsin]; ring

private lemma upperHalfMap_lower_circle {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ ≤ 1) :
    (upperHalfMap (polygonCirclePt θ) : ℂ) = ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
  have hsin : Real.sin (2 * Real.pi * θ) ≤ 0 := by
    have h1' : Real.sin (2 * Real.pi * θ) = -Real.sin (2 * Real.pi * θ - Real.pi) := by
      conv_lhs => rw [show 2 * Real.pi * θ = (2 * Real.pi * θ - Real.pi) + Real.pi by ring]
      exact Real.sin_add_pi _
    rw [h1']
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ 2 * Real.pi * θ - Real.pi by nlinarith [Real.pi_pos])
      (show 2 * Real.pi * θ - Real.pi ≤ Real.pi by nlinarith [Real.pi_pos])]
  have hre : (polygonCirclePt θ : ℂ).re = Real.cos (2 * Real.pi * θ) := by
    rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_re]
  have him : (polygonCirclePt θ : ℂ).im = Real.sin (2 * Real.pi * θ) := by
    rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_im]
  apply Complex.ext
  · change (polygonCirclePt θ : ℂ).re = Real.cos (2 * Real.pi * θ); exact hre
  · change ((polygonCirclePt θ : ℂ).im + Real.sqrt (1 - (polygonCirclePt θ : ℂ).re ^ 2)) / 2 = 0
    rw [hre, him, show 1 - Real.cos (2 * Real.pi * θ) ^ 2 = (-Real.sin (2 * Real.pi * θ)) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)],
      Real.sqrt_sq (by linarith)]; ring

private lemma upperHalfMap_im_eq_zero_iff (z : closedBall (0 : ℂ) 1) :
    ((upperHalfMap z : closedBall (0 : ℂ) 1) : ℂ).im = 0 ↔
      ∃ t : Icc (0 : ℝ) 1, z = polygonCirclePt (1 / 2 + t.1 / 2) ∧
        (upperHalfMap z : ℂ) = ((Real.cos (Real.pi * (1 + t.1)) : ℝ) : ℂ) := by
  constructor
  · intro him0
    have him_eq : (z : ℂ).im = -Real.sqrt (1 - (z : ℂ).re ^ 2) := by
      change ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2 = 0 at him0; linarith
    have hre1 : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
      have h1 : Complex.normSq (z : ℂ) = ‖(z : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
      rw [Complex.normSq_apply] at h1
      have hnsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
        nlinarith [mem_closedBall_zero_iff.mp z.2, norm_nonneg (z : ℂ)]
      constructor <;> nlinarith [sq_nonneg (z : ℂ).im]
    let t : Icc (0 : ℝ) 1 := ⟨1 - Real.arccos (z : ℂ).re / Real.pi, by
      have h0 := Real.arccos_nonneg (z : ℂ).re
      have hpi := Real.arccos_le_pi (z : ℂ).re
      constructor
      · rw [sub_nonneg, div_le_one Real.pi_pos]; exact hpi
      · have : 0 ≤ Real.arccos (z : ℂ).re / Real.pi := div_nonneg h0 Real.pi_pos.le
        linarith⟩
    have hz : z = polygonCirclePt (1 / 2 + t.1 / 2) := by
      have hang : 2 * Real.pi * (1 / 2 + t.1 / 2) = 2 * Real.pi - Real.arccos (z : ℂ).re := by
        simp only [t]; field_simp [Real.pi_ne_zero]; ring
      apply Subtype.ext; apply Complex.ext
      · rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_re, hang, Real.cos_two_pi_sub,
          Real.cos_arccos hre1.1 hre1.2]
      · rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_im, hang, Real.sin_two_pi_sub,
          Real.sin_arccos, him_eq]
    refine ⟨t, hz, ?_⟩
    rw [hz, upperHalfMap_lower_circle (by linarith [t.2.1]) (by linarith [t.2.2])]
    congr 1; ring_nf
  · rintro ⟨t, rfl, hval⟩
    rw [hval, Complex.ofReal_im]

private noncomputable def antipodeDisk : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨-(z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp z.2⟩
  invFun z := ⟨-(z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp z.2⟩
  left_inv z := Subtype.ext (neg_neg (z : ℂ))
  right_inv z := Subtype.ext (neg_neg (z : ℂ))
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.neg) fun z ↦ by
    simp only [Pi.neg_apply, mem_closedBall_zero_iff, norm_neg]
    exact mem_closedBall_zero_iff.mp z.2
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.neg) fun z ↦ by
    simp only [Pi.neg_apply, mem_closedBall_zero_iff, norm_neg]
    exact mem_closedBall_zero_iff.mp z.2

private lemma antipodeDisk_circlePt (θ : ℝ) :
    antipodeDisk (polygonCirclePt θ) = polygonCirclePt (θ + 1 / 2) := by
  apply Subtype.ext
  rw [show (antipodeDisk (polygonCirclePt θ) : ℂ) = -(polygonCirclePt θ : ℂ) from rfl,
    polygonCirclePt_val, polygonCirclePt_val,
    show (↑(2 * Real.pi * (θ + 1 / 2)) * Complex.I : ℂ) =
      ↑(2 * Real.pi * θ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

private noncomputable def lowerHalfMap (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  antipodeDisk (upperHalfMap (antipodeDisk z))

private lemma continuous_lowerHalfMap : Continuous lowerHalfMap :=
  antipodeDisk.continuous.comp (continuous_upperHalfMap.comp antipodeDisk.continuous)

private lemma lowerHalfMap_injective : Function.Injective lowerHalfMap :=
  antipodeDisk.injective.comp (upperHalfMap_injective.comp antipodeDisk.injective)

private lemma lowerHalfMap_im_nonpos (z : closedBall (0 : ℂ) 1) :
    ((lowerHalfMap z : closedBall (0 : ℂ) 1) : ℂ).im ≤ 0 := by
  change -((upperHalfMap (antipodeDisk z) : closedBall (0 : ℂ) 1) : ℂ).im ≤ 0
  linarith [upperHalfMap_im_nonneg (antipodeDisk z)]

private lemma lowerHalfMap_mem_range_iff (w : closedBall (0 : ℂ) 1) :
    (∃ z, lowerHalfMap z = w) ↔ (w : ℂ).im ≤ 0 := by
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ lowerHalfMap_im_nonpos z, fun hw ↦ ?_⟩
  obtain ⟨z, hz⟩ := (upperHalfMap_mem_range_iff (antipodeDisk w)).mpr
    (show 0 ≤ -(w : ℂ).im by linarith)
  exact ⟨antipodeDisk z, by
    simp only [lowerHalfMap,
      show antipodeDisk (antipodeDisk z) = z from antipodeDisk.left_inv z, hz]
    exact antipodeDisk.left_inv w⟩

private lemma lowerHalfMap_lower_circle {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ ≤ 1) :
    lowerHalfMap (polygonCirclePt θ) = polygonCirclePt θ := by
  have h1' : polygonCirclePt (θ + 1 / 2) = polygonCirclePt (θ - 1 / 2) := by
    rw [show θ + 1 / 2 = (θ - 1 / 2) + 1 by ring, polygonCirclePt_add_one]
  rw [lowerHalfMap, antipodeDisk_circlePt, h1',
    upperHalfMap_upper_circle (by linarith) (by linarith), antipodeDisk_circlePt,
    show θ - 1 / 2 + 1 / 2 = θ by ring]

private lemma lowerHalfMap_upper_circle {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    (lowerHalfMap (polygonCirclePt θ) : ℂ) = ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
  rw [lowerHalfMap, antipodeDisk_circlePt]
  change -(upperHalfMap (polygonCirclePt (θ + 1 / 2)) : ℂ) = ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ)
  rw [upperHalfMap_lower_circle (by linarith) (by linarith),
    show 2 * Real.pi * (θ + 1 / 2) = 2 * Real.pi * θ + Real.pi by ring, Real.cos_add_pi,
    Complex.ofReal_neg, neg_neg]

private lemma lowerHalfMap_im_eq_zero_iff (z : closedBall (0 : ℂ) 1) :
    ((lowerHalfMap z : closedBall (0 : ℂ) 1) : ℂ).im = 0 ↔
      ∃ t : Icc (0 : ℝ) 1, z = polygonCirclePt ((1 - t.1) / 2) ∧
        (lowerHalfMap z : ℂ) = ((Real.cos (Real.pi * (1 + t.1)) : ℝ) : ℂ) := by
  constructor
  · intro him0
    have h0 : ((upperHalfMap (antipodeDisk z) : closedBall (0 : ℂ) 1) : ℂ).im = 0 := by
      change -((upperHalfMap (antipodeDisk z) : closedBall (0 : ℂ) 1) : ℂ).im = 0 at him0
      linarith
    obtain ⟨s, hs, _⟩ := (upperHalfMap_im_eq_zero_iff (antipodeDisk z)).mp h0
    let t : Icc (0 : ℝ) 1 := flipUnit s
    have hz : z = polygonCirclePt ((1 - t.1) / 2) := by
      have h1 : z = antipodeDisk (antipodeDisk z) := (antipodeDisk.left_inv z).symm
      rw [h1, hs, antipodeDisk_circlePt,
        show 1 / 2 + s.1 / 2 + 1 / 2 = (1 - t.1) / 2 + 1 by simp [t]; ring,
        polygonCirclePt_add_one]
    refine ⟨t, hz, ?_⟩
    rw [hz, lowerHalfMap_upper_circle (by linarith [t.2.2]) (by linarith [t.2.1])]
    congr 1
    rw [show 2 * Real.pi * ((1 - t.1) / 2) = Real.pi - Real.pi * t.1 by ring,
      show Real.pi * (1 + t.1) = Real.pi * t.1 + Real.pi by ring,
      Real.cos_pi_sub, Real.cos_add_pi]
  · rintro ⟨t, rfl, hval⟩; rw [hval, Complex.ofReal_im]

private noncomputable def joinHalfDisks :
    closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 :=
  Sum.elim upperHalfMap lowerHalfMap

private lemma continuous_joinHalfDisks : Continuous joinHalfDisks :=
  continuous_upperHalfMap.sumElim continuous_lowerHalfMap

private lemma surjective_joinHalfDisks : Function.Surjective joinHalfDisks := fun w ↦ by
  by_cases h : 0 ≤ (w : ℂ).im
  · obtain ⟨z, hz⟩ := (upperHalfMap_mem_range_iff w).mpr h; exact ⟨Sum.inl z, hz⟩
  · obtain ⟨z, hz⟩ := (lowerHalfMap_mem_range_iff w).mpr (by linarith); exact ⟨Sum.inr z, hz⟩

private lemma joinHalfDisks_eq_iff (x y : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1) :
    joinHalfDisks x = joinHalfDisks y ↔ x = y ∨ ∃ t : Icc (0 : ℝ) 1,
      (x = Sum.inl (polygonCirclePt (1 / 2 + t.1 / 2)) ∧
        y = Sum.inr (polygonCirclePt ((1 - t.1) / 2))) ∨
      (x = Sum.inr (polygonCirclePt ((1 - t.1) / 2)) ∧
        y = Sum.inl (polygonCirclePt (1 / 2 + t.1 / 2))) := by
  have hcos_inj : ∀ s t : Icc (0 : ℝ) 1,
      Real.cos (Real.pi * (1 + s.1)) = Real.cos (Real.pi * (1 + t.1)) → s = t := by
    intro s t h
    have h1 : Real.cos (Real.pi * s.1) = Real.cos (Real.pi * t.1) := by
      have hs : Real.cos (Real.pi * (1 + s.1)) = -Real.cos (Real.pi * s.1) := by
        rw [show Real.pi * (1 + s.1) = Real.pi * s.1 + Real.pi by ring, Real.cos_add_pi]
      have ht : Real.cos (Real.pi * (1 + t.1)) = -Real.cos (Real.pi * t.1) := by
        rw [show Real.pi * (1 + t.1) = Real.pi * t.1 + Real.pi by ring, Real.cos_add_pi]
      linarith
    have h2 : Real.pi * s.1 = Real.pi * t.1 :=
      Real.injOn_cos
        ⟨mul_nonneg Real.pi_pos.le s.2.1, mul_le_of_le_one_right Real.pi_pos.le s.2.2⟩
        ⟨mul_nonneg Real.pi_pos.le t.2.1, mul_le_of_le_one_right Real.pi_pos.le t.2.2⟩ h1
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero h2)
  have hmatch : ∀ t : Icc (0 : ℝ) 1,
      upperHalfMap (polygonCirclePt (1 / 2 + t.1 / 2)) =
        lowerHalfMap (polygonCirclePt ((1 - t.1) / 2)) := fun t ↦ by
    apply Subtype.ext
    rw [upperHalfMap_lower_circle (by linarith [t.2.1]) (by linarith [t.2.2]),
      lowerHalfMap_upper_circle (by linarith [t.2.2]) (by linarith [t.2.1])]
    congr 1
    rw [show 2 * Real.pi * (1 / 2 + t.1 / 2) = Real.pi * t.1 + Real.pi by ring,
      show 2 * Real.pi * ((1 - t.1) / 2) = Real.pi - Real.pi * t.1 by ring,
      Real.cos_add_pi, Real.cos_pi_sub]
  have hcross : ∀ z₁ z₂, upperHalfMap z₁ = lowerHalfMap z₂ →
      ∃ t : Icc (0 : ℝ) 1,
        z₁ = polygonCirclePt (1 / 2 + t.1 / 2) ∧ z₂ = polygonCirclePt ((1 - t.1) / 2) := by
    intro z₁ z₂ heq
    have him1 : ((upperHalfMap z₁ : closedBall (0 : ℂ) 1) : ℂ).im = 0 :=
      le_antisymm (by rw [heq]; exact lowerHalfMap_im_nonpos z₂) (upperHalfMap_im_nonneg z₁)
    have him2 : ((lowerHalfMap z₂ : closedBall (0 : ℂ) 1) : ℂ).im = 0 := by rw [← heq]; exact him1
    obtain ⟨s, rfl, hs⟩ := (upperHalfMap_im_eq_zero_iff z₁).mp him1
    obtain ⟨t, rfl, ht⟩ := (lowerHalfMap_im_eq_zero_iff z₂).mp him2
    have hst : s = t := hcos_inj s t (by
      have hv : (upperHalfMap (polygonCirclePt (1 / 2 + s.1 / 2)) : ℂ) =
          (lowerHalfMap (polygonCirclePt ((1 - t.1) / 2)) : ℂ) := congrArg Subtype.val heq
      rw [hs, ht] at hv; exact Complex.ofReal_injective hv)
    subst hst; exact ⟨s, rfl, rfl⟩
  constructor
  · intro heq
    cases x with
    | inl z₁ => cases y with
      | inl z₂ => exact Or.inl (congrArg Sum.inl (upperHalfMap_injective heq))
      | inr z₂ =>
        obtain ⟨t, rfl, rfl⟩ := hcross z₁ z₂ heq; exact Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩
    | inr z₁ => cases y with
      | inl z₂ =>
        obtain ⟨t, rfl, rfl⟩ := hcross z₂ z₁ heq.symm; exact Or.inr ⟨t, Or.inr ⟨rfl, rfl⟩⟩
      | inr z₂ => exact Or.inl (congrArg Sum.inr (lowerHalfMap_injective heq))
  · rintro (rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · exact hmatch t
    · exact (hmatch t).symm

private def pairDiskEntry (w₁ w₂ : List (ℕ × Bool)) : Fin w₁.length ⊕ Fin w₂.length → ℕ × Bool
  | Sum.inl k => w₁[k.1]
  | Sum.inr k => w₂[k.1]

private noncomputable def pairDiskArc (w₁ w₂ : List (ℕ × Bool))
    (i : Fin w₁.length ⊕ Fin w₂.length) (t : Icc (0 : ℝ) 1) :
    closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 :=
  match i with
  | Sum.inl k => Sum.inl (polygonArc w₁.length k t)
  | Sum.inr k => Sum.inr (polygonArc w₂.length k t)

private def pairDiskRel (w₁ w₂ : List (ℕ × Bool))
    (x y : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1) : Prop :=
  ∃ (i₁ i₂ : Fin w₁.length ⊕ Fin w₂.length) (t : Icc (0 : ℝ) 1),
    i₁ ≠ i₂ ∧ (pairDiskEntry w₁ w₂ i₁).1 = (pairDiskEntry w₁ w₂ i₂).1 ∧
    x = pairDiskArc w₁ w₂ i₁ t ∧
    y = (if (pairDiskEntry w₁ w₂ i₁).2 = (pairDiskEntry w₁ w₂ i₂).2
         then pairDiskArc w₁ w₂ i₂ t else pairDiskArc w₁ w₂ i₂ (flipUnit t))

private def pairDiskSetoid (w₁ w₂ : List (ℕ × Bool)) :
    Setoid (closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1) :=
  ⟨Relation.EqvGen (pairDiskRel w₁ w₂), Relation.EqvGen.is_equivalence _⟩

private abbrev PairDiskQuotient (w₁ w₂ : List (ℕ × Bool)) : Type :=
  Quotient (pairDiskSetoid w₁ w₂)

private noncomputable def pairDiskSwap (w₁ w₂ : List (ℕ × Bool)) :
    PairDiskQuotient w₁ w₂ ≃ₜ PairDiskQuotient w₂ w₁ := by
  let sw : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 ≃ₜ
      closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 := Homeomorph.sumComm _ _
  have hstep : ∀ (u v : List (ℕ × Bool)) (x y),
      pairDiskRel u v x y → pairDiskRel v u (sw x) (sw y) := by
    rintro u v x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    refine ⟨i₁.swap, i₂.swap, t, fun h ↦ hne (Equiv.sumComm _ _ |>.injective h), ?_, ?_, ?_⟩
    · cases i₁ <;> cases i₂ <;> simpa [pairDiskEntry] using hlab
    · cases i₁ <;> rfl
    · have hb : (pairDiskEntry v u i₁.swap).2 = (pairDiskEntry v u i₂.swap).2 ↔
          (pairDiskEntry u v i₁).2 = (pairDiskEntry u v i₂).2 := by
        cases i₁ <;> cases i₂ <;> simp [pairDiskEntry]
      simp only [hb]; split_ifs <;> cases i₂ <;> rfl
  refine Homeomorph.Quotient.congr sw (eqvGen_map_iff sw.toEquiv (hstep w₁ w₂) ?_)
  intro y₁ y₂ hy; exact hstep w₂ w₁ y₁ y₂ hy

private noncomputable def pairDiskRotateLeft (u v w₂ : List (ℕ × Bool)) :
    PairDiskQuotient (u ++ v) w₂ ≃ₜ PairDiskQuotient (v ++ u) w₂ := by
  let α : ℝ := -(u.length : ℝ) / ((u ++ v).length : ℝ)
  let f : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 ≃ₜ
      closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 :=
    Homeomorph.sumCongr (rotDiskHomeomorph α) (Homeomorph.refl _)
  let mapI : Fin (u ++ v).length ⊕ Fin w₂.length → Fin (v ++ u).length ⊕ Fin w₂.length :=
    Sum.map (rotatePolygonIdx u v) id
  let invI : Fin (v ++ u).length ⊕ Fin w₂.length → Fin (u ++ v).length ⊕ Fin w₂.length :=
    Sum.map (rotatePolygonIdx v u) id
  have hcomp1 : ∀ i, invI (mapI i) = i := fun i ↦ by
    cases i with | inl k => exact congrArg Sum.inl (rotatePolygonIdx_comp v u k) | inr _ => rfl
  have hcomp2 : ∀ i, mapI (invI i) = i := fun i ↦ by
    cases i with | inl k => exact congrArg Sum.inl (rotatePolygonIdx_comp u v k) | inr _ => rfl
  have hentry : ∀ i, pairDiskEntry (v ++ u) w₂ (mapI i) = pairDiskEntry (u ++ v) w₂ i := fun i ↦ by
    cases i with | inl k => exact rotatePolygonIdx_entry u v k | inr _ => rfl
  have harc : ∀ i t, f (pairDiskArc (u ++ v) w₂ i t) = pairDiskArc (v ++ u) w₂ (mapI i) t :=
    fun i t ↦ by
      cases i with | inl k => exact congrArg Sum.inl (rotatePolygonIdx_arc u v k t) | inr _ => rfl
  refine Homeomorph.Quotient.congr f (eqvGen_map_iff f.toEquiv ?_ ?_)
  · rintro x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    refine ⟨mapI i₁, mapI i₂, t, fun h ↦ hne (by rw [← hcomp1 i₁, ← hcomp1 i₂, h]),
      by rw [hentry, hentry, hlab], harc i₁ t, ?_⟩
    rw [hentry, hentry]; split_ifs <;> exact harc i₂ _
  · rintro x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    have harc' : ∀ i s, f.symm (pairDiskArc (v ++ u) w₂ i s) =
        pairDiskArc (u ++ v) w₂ (invI i) s :=
      fun i s ↦ f.symm_apply_eq.mpr (by rw [harc, hcomp2])
    have hentry' : ∀ i, pairDiskEntry (u ++ v) w₂ (invI i) = pairDiskEntry (v ++ u) w₂ i :=
      fun i ↦ by rw [← hentry (invI i), hcomp2]
    refine ⟨invI i₁, invI i₂, t, fun h ↦ hne (by rw [← hcomp2 i₁, ← hcomp2 i₂, h]),
      by rw [hentry', hentry', hlab], harc' i₁ t, ?_⟩
    rw [hentry', hentry']; split_ifs <;> exact harc' i₂ _

private noncomputable def pairDiskRotateRight (w₁ u v : List (ℕ × Bool)) :
    PairDiskQuotient w₁ (u ++ v) ≃ₜ PairDiskQuotient w₁ (v ++ u) :=
  (pairDiskSwap w₁ (u ++ v)).trans
    ((pairDiskRotateLeft u v w₁).trans (pairDiskSwap (v ++ u) w₁))

private noncomputable def pairDiskFlipLabel (w₁ w₂ : List (ℕ × Bool)) (a : ℕ) :
    PairDiskQuotient w₁ w₂ ≃ₜ
      PairDiskQuotient (w₁.map fun p ↦ if p.1 = a then (p.1, !p.2) else p)
        (w₂.map fun p ↦ if p.1 = a then (p.1, !p.2) else p) := by
  let fl : ℕ × Bool → ℕ × Bool := fun p ↦ if p.1 = a then (p.1, !p.2) else p
  have hfst : ∀ p, (fl p).1 = p.1 := fun p ↦ by dsimp only [fl]; split_ifs <;> rfl
  have hsnd : ∀ p q, p.1 = q.1 → ((fl p).2 = (fl q).2 ↔ p.2 = q.2) := fun p q h ↦ by
    dsimp only [fl]; by_cases ha : p.1 = a <;> simp [ha, ← h]
  have hfl2 : ∀ p, fl (fl p) = p := fun ⟨x, b⟩ ↦ by dsimp only [fl]; split_ifs <;> simp_all
  have hstep : ∀ (u v : List (ℕ × Bool)) (x y),
      pairDiskRel u v x y → pairDiskRel (u.map fl) (v.map fl) x y := by
    rintro u v x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    have hl1 : u.length = (u.map fl).length := by simp
    have hl2 : v.length = (v.map fl).length := by simp
    let cI : Fin u.length ⊕ Fin v.length → Fin (u.map fl).length ⊕ Fin (v.map fl).length :=
      Sum.map (Fin.cast hl1) (Fin.cast hl2)
    have hcinj : Function.Injective cI :=
      Sum.map_injective.mpr ⟨(Fin.castOrderIso hl1).injective, (Fin.castOrderIso hl2).injective⟩
    have hentry : ∀ i, pairDiskEntry (u.map fl) (v.map fl) (cI i) = fl (pairDiskEntry u v i) :=
      fun i ↦ by cases i <;> simp [cI, pairDiskEntry]
    have harc : ∀ i s, pairDiskArc u v i s = pairDiskArc (u.map fl) (v.map fl) (cI i) s :=
      fun i s ↦ by
        cases i with
        | inl k => exact congrArg Sum.inl (polygonArc_cast hl1 k s)
        | inr k => exact congrArg Sum.inr (polygonArc_cast hl2 k s)
    have hb : (pairDiskEntry (u.map fl) (v.map fl) (cI i₁)).2 =
          (pairDiskEntry (u.map fl) (v.map fl) (cI i₂)).2 ↔
        (pairDiskEntry u v i₁).2 = (pairDiskEntry u v i₂).2 := by
      rw [hentry, hentry]; exact hsnd _ _ hlab
    refine ⟨cI i₁, cI i₂, t, fun h ↦ hne (hcinj h),
      by rw [hentry, hentry, hfst, hfst, hlab], harc i₁ t, ?_⟩
    simp only [hb]; split_ifs <;> exact harc i₂ _
  refine Homeomorph.Quotient.congrRight (eqvGen_map_iff (Equiv.refl _) (hstep w₁ w₂) ?_)
  intro y₁ y₂ hy
  have hmap2 : ∀ L : List (ℕ × Bool), (L.map fl).map fl = L := fun L ↦ by
    rw [List.map_map]; simp [Function.comp_def, hfl2]
  simpa [hmap2] using hstep (w₁.map fl) (w₂.map fl) y₁ y₂ hy

private noncomputable def gluePairDisks {P Q : List (ℕ × Bool)} {c : ℕ}
    (hP : P ≠ []) (hQ : Q ≠ []) (hc : ∀ p ∈ P ++ Q, p.1 ≠ c) :
    PairDiskQuotient (P ++ [(c, false)]) ([(c, true)] ++ Q) ≃ₜ PolygonQuotient (P ++ Q) := by
  let w₁ := P ++ [(c, false)]; let w₂ := [(c, true)] ++ Q
  have hPlen : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hP
  have hQlen : (0 : ℝ) < (Q.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hQ
  have hw1_len : w₁.length = P.length + 1 := by simp [w₁]
  have hw2_len : w₂.length = Q.length + 1 := by simp [w₂]
  have ha10 : 0 < (P.length : ℝ) / ((P.length : ℝ) + 1) := div_pos hPlen (by linarith)
  have ha11 : (P.length : ℝ) / ((P.length : ℝ) + 1) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  let pwl₁ := diskPwlHomeomorph ha10 ha11
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have ha20 : 0 < (1 : ℝ) / (1 + (Q.length : ℝ)) := div_pos zero_lt_one (by linarith)
  have ha21 : (1 : ℝ) / (1 + (Q.length : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let pwl₂ := diskPwlHomeomorph ha20 ha21
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have haPQ0 : 0 < (P.length : ℝ) / ((P.length : ℝ) + (Q.length : ℝ)) := div_pos hPlen (by linarith)
  have haPQ1 : (P.length : ℝ) / ((P.length : ℝ) + (Q.length : ℝ)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  let pwlPQ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (diskPwlHomeomorph haPQ0 haPQ1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).symm
  let glueMap : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 :=
    fun x ↦ pwlPQ (joinHalfDisks (Sum.map pwl₁ pwl₂ x))
  let qPQ : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 → PolygonQuotient (P ++ Q) :=
    fun x ↦ polygonQuotientMk (P ++ Q) (glueMap x)
  have hD : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hglue_quot : IsQuotientMap glueMap :=
    pwlPQ.isQuotientMap.comp
      ((IsQuotientMap.of_surjective_continuous surjective_joinHalfDisks
        continuous_joinHalfDisks).comp (Homeomorph.sumCongr pwl₁ pwl₂).isQuotientMap)
  have hqPQ_quot : IsQuotientMap qPQ := (isQuotientMap_polygonQuotientMk (P ++ Q)).comp hglue_quot
  have hq2D_quot : IsQuotientMap (Quotient.mk (pairDiskSetoid w₁ w₂)) := isQuotientMap_quotient_mk'
  have hpwlPQ_first : ∀ {x : ℝ}, 0 ≤ x → x ≤ (P.length : ℝ) →
      pwlPQ (polygonCirclePt (x / (2 * (P.length : ℝ)))) =
        polygonCirclePt (x / ((P.length : ℝ) + (Q.length : ℝ))) := fun hx0 hxP ↦
    pwlPQ.toEquiv.eq_symm_apply.mp (by
      change polygonCirclePt _ = diskPwlHomeomorph haPQ0 haPQ1 _ _ (polygonCirclePt _)
      rw [diskPwlHomeomorph_circlePt, circlePwlLift_first hPlen hQlen hx0 hxP])
  have hpwlPQ_second : ∀ {y : ℝ}, 0 ≤ y → y ≤ (Q.length : ℝ) →
      pwlPQ (polygonCirclePt (1 / 2 + y / (2 * (Q.length : ℝ)))) =
        polygonCirclePt (((P.length : ℝ) + y) / ((P.length : ℝ) + (Q.length : ℝ))) :=
    fun hy0 hyQ ↦ pwlPQ.toEquiv.eq_symm_apply.mp (by
      change polygonCirclePt _ = diskPwlHomeomorph haPQ0 haPQ1 _ _ (polygonCirclePt _)
      rw [diskPwlHomeomorph_circlePt, circlePwlLift_second hPlen hQlen hy0 hyQ])
  have hpwl1_P : ∀ (k : Fin P.length) (t : Icc (0 : ℝ) 1),
      glueMap (Sum.inl (polygonArc w₁.length ⟨k.1, by rw [hw1_len]; omega⟩ t)) =
        polygonArc (P ++ Q).length ⟨k.1, by simp; omega⟩ t := fun k t ↦ by
    change pwlPQ (upperHalfMap
      (pwl₁ (polygonArc w₁.length ⟨k.1, by rw [hw1_len]; omega⟩ t))) = _
    have hk : (k.1 : ℝ) + t.1 ≤ (P.length : ℝ) := by
      have : (k.1 : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast k.2
      linarith [t.2.2]
    have h0 : 0 ≤ (k.1 : ℝ) + t.1 := add_nonneg (Nat.cast_nonneg _) t.2.1
    rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt,
      show ((k.1 : ℝ) + t.1) / (w₁.length : ℝ) = ((k.1 : ℝ) + t.1) / ((P.length : ℝ) + 1) by
        rw [hw1_len]; push_cast; rfl,
      diskPwlHomeomorph_circlePt, circlePwlLift_first hPlen zero_lt_one h0 hk,
      upperHalfMap_upper_circle (div_nonneg h0 (by linarith))
        ((div_le_iff₀ (by linarith)).mpr (by linarith)), hpwlPQ_first h0 hk]
    simp [List.length_append]
  have hpwl2_Q : ∀ (k : Fin Q.length) (t : Icc (0 : ℝ) 1),
      glueMap (Sum.inr (polygonArc w₂.length ⟨k.1 + 1, by rw [hw2_len]; omega⟩ t)) =
        polygonArc (P ++ Q).length ⟨P.length + k.1, by simp⟩ t := fun k t ↦ by
    change pwlPQ (lowerHalfMap
      (pwl₂ (polygonArc w₂.length ⟨k.1 + 1, by rw [hw2_len]; omega⟩ t))) = _
    have hk : (k.1 : ℝ) + t.1 ≤ (Q.length : ℝ) := by
      have : (k.1 : ℝ) + 1 ≤ (Q.length : ℝ) := by exact_mod_cast k.2
      linarith [t.2.2]
    have h0 : 0 ≤ (k.1 : ℝ) + t.1 := add_nonneg (Nat.cast_nonneg _) t.2.1
    have hdiv0 : 0 ≤ ((k.1 : ℝ) + t.1) / (2 * (Q.length : ℝ)) := div_nonneg h0 (by linarith)
    have hdiv1 : ((k.1 : ℝ) + t.1) / (2 * (Q.length : ℝ)) ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt,
      show (((k.1 + 1 : ℕ) : ℝ) + t.1) / (w₂.length : ℝ) =
        (1 + ((k.1 : ℝ) + t.1)) / (1 + (Q.length : ℝ)) by rw [hw2_len]; push_cast; ring,
      diskPwlHomeomorph_circlePt, circlePwlLift_second zero_lt_one hQlen h0 hk,
      lowerHalfMap_lower_circle (by linarith) (by linarith), hpwlPQ_second h0 hk]
    congr 1; simp only [List.length_append, Nat.cast_add]; ring
  have hpwl1_c : ∀ t : Icc (0 : ℝ) 1,
      pwl₁ (polygonArc w₁.length ⟨P.length, by rw [hw1_len]; omega⟩ t) =
        polygonCirclePt (1 / 2 + t.1 / 2) := fun t ↦ by
    rw [polygonArc_eq_circlePt,
      show ((P.length : ℝ) + t.1) / (w₁.length : ℝ) = ((P.length : ℝ) + t.1) / ((P.length : ℝ) + 1)
        by rw [hw1_len]; push_cast; rfl,
      diskPwlHomeomorph_circlePt, circlePwlLift_second hPlen zero_lt_one t.2.1 t.2.2]
    congr 1; ring
  have hpwl2_c : ∀ t : Icc (0 : ℝ) 1,
      pwl₂ (polygonArc w₂.length ⟨0, by rw [hw2_len]; omega⟩ (flipUnit t)) =
        polygonCirclePt ((1 - t.1) / 2) := fun t ↦ by
    rw [polygonArc_eq_circlePt, flipUnit_val,
      show (↑(0 : ℕ) + (1 - t.1)) / (w₂.length : ℝ) = (1 - t.1) / (1 + (Q.length : ℝ)) by
        rw [hw2_len]; push_cast; ring,
      diskPwlHomeomorph_circlePt,
      circlePwlLift_first zero_lt_one hQlen (by linarith [t.2.2]) (by linarith [t.2.1])]
    congr 1; ring
  let toPQ : Fin w₁.length ⊕ Fin w₂.length → Option (Fin (P ++ Q).length)
    | Sum.inl k => if hk : k.1 < P.length then some ⟨k.1, by simp; omega⟩ else none
    | Sum.inr k => if hk : 0 < k.1 then some ⟨P.length + (k.1 - 1), by
        have hk2 := k.2; simp only [List.length_append]; omega⟩ else none
  let fromPQ : Fin (P ++ Q).length → Fin w₁.length ⊕ Fin w₂.length := fun k ↦
    if hk : k.1 < P.length then Sum.inl ⟨k.1, by rw [hw1_len]; omega⟩
    else Sum.inr ⟨k.1 - P.length + 1, by
      have hk2 := k.2; simp only [List.length_append] at hk2; rw [hw2_len]; omega⟩
  have hfrom_to : ∀ k : Fin (P ++ Q).length, toPQ (fromPQ k) = some k := fun k ↦ by
    by_cases hk : k.1 < P.length
    · simp [fromPQ, toPQ, hk]
    · simp only [fromPQ, hk, ↓reduceDIte, toPQ, Nat.succ_pos, Nat.add_sub_cancel]
      congr 1; apply Fin.ext; dsimp only; omega
  have hfrom_entry : ∀ k : Fin (P ++ Q).length, pairDiskEntry w₁ w₂ (fromPQ k) = (P ++ Q)[k.1] := by
    intro k; have hk2 := k.2; simp only [List.length_append] at hk2
    dsimp only [fromPQ]; split_ifs with hk
    · simp [pairDiskEntry, w₁, List.getElem_append_left hk]
    · simp only [pairDiskEntry, w₂, List.getElem_append_right (Nat.le_of_not_lt hk)]; simp
  have hfrom_arc : ∀ (k : Fin (P ++ Q).length) (t : Icc (0 : ℝ) 1),
      glueMap (pairDiskArc w₁ w₂ (fromPQ k) t) = polygonArc (P ++ Q).length k t := fun k t ↦ by
    have hk2 := k.2; simp only [List.length_append] at hk2
    dsimp only [fromPQ]; split_ifs with hk
    · exact hpwl1_P ⟨k.1, hk⟩ t
    · have hk' : (⟨P.length + (k.1 - P.length), by simp; omega⟩ : Fin (P ++ Q).length) = k :=
        Fin.ext (by dsimp only; omega)
      simpa [pairDiskArc, hk'] using hpwl2_Q ⟨k.1 - P.length, by omega⟩ t
  have hto_some : ∀ {i : Fin w₁.length ⊕ Fin w₂.length} {k : Fin (P ++ Q).length},
      toPQ i = some k → pairDiskEntry w₁ w₂ i = (P ++ Q)[k.1] ∧
        (∀ t, glueMap (pairDiskArc w₁ w₂ i t) = polygonArc (P ++ Q).length k t) ∧
        fromPQ k = i := by
    intro i k hik; cases i with
    | inl m =>
      have hm2 := m.2; dsimp only [toPQ] at hik; split_ifs at hik with hm
      injection hik with hk; subst hk
      exact ⟨by simp [pairDiskEntry, w₁, List.getElem_append_left hm],
        fun t ↦ hpwl1_P ⟨m.1, hm⟩ t, by simp [fromPQ, hm]⟩
    | inr m =>
      have hm2 := m.2; simp only [w₂, List.length_append, List.length_cons, List.length_nil] at hm2
      dsimp only [toPQ] at hik; split_ifs at hik with hm
      injection hik with hk; subst hk
      refine ⟨?_, fun t ↦ ?_, ?_⟩
      · simp only [pairDiskEntry, w₂, List.getElem_append_right (Nat.le_add_right P.length _),
          Nat.add_sub_cancel_left, List.cons_append, List.nil_append]
        rcases m with ⟨_ | n, hmn⟩
        · exact absurd hm (Nat.not_lt_zero _)
        · rfl
      · have h := hpwl2_Q ⟨m.1 - 1, by omega⟩ t
        rwa [show (⟨m.1 - 1 + 1, by omega⟩ : Fin w₂.length) = m from
          Fin.ext (by dsimp; omega)] at h
      · simp only [fromPQ, show ¬ (P.length + (m.1 - 1) < P.length) by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
  have hto_none : ∀ {i : Fin w₁.length ⊕ Fin w₂.length}, toPQ i = none →
      (i = Sum.inl ⟨P.length, by rw [hw1_len]; omega⟩ ∨ i = Sum.inr ⟨0, by rw [hw2_len]; omega⟩) ∧
      (pairDiskEntry w₁ w₂ i).1 = c := by
    intro i hi; cases i with
    | inl m =>
      have hm2 := m.2; dsimp only [toPQ] at hi; split_ifs at hi with hm
      have heq : m = ⟨P.length, by rw [hw1_len]; omega⟩ := Fin.ext (by dsimp only; omega)
      exact ⟨Or.inl (congrArg Sum.inl heq), by rw [heq]; simp [pairDiskEntry, w₁]⟩
    | inr m =>
      dsimp only [toPQ] at hi; split_ifs at hi with hm
      have heq : m = ⟨0, by rw [hw2_len]; omega⟩ := Fin.ext (by dsimp only; omega)
      exact ⟨Or.inr (congrArg Sum.inr heq), by rw [heq]; simp [pairDiskEntry, w₂]⟩
  refine homeomorphOfQuotientMaps hq2D_quot hqPQ_quot fun x₁ x₂ ↦ ?_
  rw [Quotient.eq (r := pairDiskSetoid w₁ w₂), polygonQuotientMk_eq_iff]
  change Relation.EqvGen (pairDiskRel w₁ w₂) x₁ x₂ ↔ _
  constructor
  · intro h
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    | rel _ _ hab =>
      rcases hab with ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
      cases h1 : toPQ i₁ with
      | some k₁ =>
        obtain ⟨he1, ha1, hf1⟩ := hto_some h1
        cases h2 : toPQ i₂ with
        | some k₂ =>
          obtain ⟨he2, ha2, hf2⟩ := hto_some h2
          refine Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr
            ⟨k₁, k₂, t, fun hk ↦ hne (by rw [← hf1, ← hf2, hk]),
              by rw [← he1, ← he2]; exact hlab, ha1 t, ?_⟩)
          rw [he1, he2]; split_ifs <;> exact ha2 _
        | none =>
          exact (hc _ (List.getElem_mem k₁.2) (he1.symm ▸ hlab.trans (hto_none h2).2)).elim
      | none =>
        cases h2 : toPQ i₂ with
        | some k₂ =>
          exact (hc _ (List.getElem_mem k₂.2)
            ((hto_some h2).1.symm ▸ hlab.symm.trans (hto_none h1).2)).elim
        | none =>
          have hgl : glueMap (pairDiskArc w₁ w₂ i₁ t) =
              glueMap (if (pairDiskEntry w₁ w₂ i₁).2 = (pairDiskEntry w₁ w₂ i₂).2
                then pairDiskArc w₁ w₂ i₂ t else pairDiskArc w₁ w₂ i₂ (flipUnit t)) := by
            rcases (hto_none h1).1 with rfl | rfl <;> rcases (hto_none h2).1 with rfl | rfl
            · exact (hne rfl).elim
            · have hb1 : (pairDiskEntry w₁ w₂ (Sum.inl ⟨P.length, by rw [hw1_len]; omega⟩)).2 =
                  false := by simp [pairDiskEntry, w₁]
              have hb2 : (pairDiskEntry w₁ w₂ (Sum.inr ⟨0, by rw [hw2_len]; omega⟩)).2 =
                  true := by simp [pairDiskEntry, w₂]
              rw [hb1, hb2]; simp only [Bool.false_eq_true, ↓reduceIte]
              change pwlPQ (joinHalfDisks (Sum.inl (pwl₁ _))) =
                pwlPQ (joinHalfDisks (Sum.inr (pwl₂ _)))
              congr 1; rw [hpwl1_c t, hpwl2_c t]
              exact (joinHalfDisks_eq_iff _ _).mpr (Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩)
            · have hb1 : (pairDiskEntry w₁ w₂ (Sum.inr ⟨0, by rw [hw2_len]; omega⟩)).2 =
                  true := by simp [pairDiskEntry, w₂]
              have hb2 : (pairDiskEntry w₁ w₂ (Sum.inl ⟨P.length, by rw [hw1_len]; omega⟩)).2 =
                  false := by simp [pairDiskEntry, w₁]
              rw [hb1, hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
              change pwlPQ (joinHalfDisks (Sum.inr (pwl₂ _))) =
                pwlPQ (joinHalfDisks (Sum.inl (pwl₁ _)))
              congr 1
              have h2' := hpwl2_c (flipUnit t); rw [flipUnit_flipUnit] at h2'
              rw [h2', hpwl1_c (flipUnit t)]
              exact (joinHalfDisks_eq_iff _ _).mpr (Or.inr ⟨flipUnit t, Or.inr ⟨rfl, rfl⟩⟩)
            · exact (hne rfl).elim
          rw [hgl]; exact Relation.EqvGen.refl _
  · intro h
    have hfib : ∀ x y, glueMap x = glueMap y → Relation.EqvGen (pairDiskRel w₁ w₂) x y := by
      intro x y hxy
      rcases (joinHalfDisks_eq_iff _ _).mp (pwlPQ.injective hxy) with
          heq | ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [(Homeomorph.sumCongr pwl₁ pwl₂).injective heq]; exact Relation.EqvGen.refl _
      · have hx : x = Sum.inl (polygonArc w₁.length ⟨P.length, by rw [hw1_len]; omega⟩ t) :=
          (Homeomorph.sumCongr pwl₁ pwl₂).injective (h1.trans (congrArg Sum.inl (hpwl1_c t).symm))
        have hy : y = Sum.inr (polygonArc w₂.length ⟨0, by rw [hw2_len]; omega⟩ (flipUnit t)) :=
          (Homeomorph.sumCongr pwl₁ pwl₂).injective (h2.trans (congrArg Sum.inr (hpwl2_c t).symm))
        exact Relation.EqvGen.rel _ _
          ⟨Sum.inl ⟨P.length, by rw [hw1_len]; omega⟩, Sum.inr ⟨0, by rw [hw2_len]; omega⟩, t,
            by simp, by simp [pairDiskEntry, w₁, w₂], hx,
            by simp [pairDiskEntry, w₁, w₂, pairDiskArc, hy]⟩
      · have hy : y = Sum.inl (polygonArc w₁.length ⟨P.length, by rw [hw1_len]; omega⟩ t) :=
          (Homeomorph.sumCongr pwl₁ pwl₂).injective (h2.trans (congrArg Sum.inl (hpwl1_c t).symm))
        have hx : x = Sum.inr (polygonArc w₂.length ⟨0, by rw [hw2_len]; omega⟩ (flipUnit t)) :=
          (Homeomorph.sumCongr pwl₁ pwl₂).injective (h1.trans (congrArg Sum.inr (hpwl2_c t).symm))
        exact (Relation.EqvGen.rel _ _
          ⟨Sum.inl ⟨P.length, by rw [hw1_len]; omega⟩, Sum.inr ⟨0, by rw [hw2_len]; omega⟩, t,
            by simp, by simp [pairDiskEntry, w₁, w₂], hy,
            by simp [pairDiskEntry, w₁, w₂, pairDiskArc, hx]⟩).symm
    have hgen : ∀ u₁ u₂ : closedBall (0 : ℂ) 1, Relation.EqvGen (polygonRel (P ++ Q)) u₁ u₂ →
        ∀ y₁ y₂, glueMap y₁ = u₁ → glueMap y₂ = u₂ → Relation.EqvGen (pairDiskRel w₁ w₂) y₁ y₂ := by
      intro u₁ u₂ hu
      induction hu with
      | refl u => intro y₁ y₂ hy1 hy2; exact hfib y₁ y₂ (hy1.trans hy2.symm)
      | symm _ _ _ ih => intro y₁ y₂ hy1 hy2; exact (ih y₂ y₁ hy2 hy1).symm
      | trans u₁ u₂ u₃ _ _ ih1 ih2 =>
        intro y₁ y₃ hy1 hy3
        obtain ⟨y₂, hy2⟩ := hglue_quot.surjective u₂
        exact (ih1 y₁ y₂ hy1 hy2).trans _ _ _ (ih2 y₂ y₃ hy2 hy3)
      | rel _ _ hab =>
        intro y₁ y₂ hy1 hy2
        rcases (polygonRel_def _ _ _).mp hab with ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
        have hstep : Relation.EqvGen (pairDiskRel w₁ w₂)
            (pairDiskArc w₁ w₂ (fromPQ k₁) t)
            (if (P ++ Q)[k₁.1].2 = (P ++ Q)[k₂.1].2 then pairDiskArc w₁ w₂ (fromPQ k₂) t
             else pairDiskArc w₁ w₂ (fromPQ k₂) (flipUnit t)) := by
          refine Relation.EqvGen.rel _ _
            ⟨fromPQ k₁, fromPQ k₂, t, fun heq ↦ hne (Option.some.inj (by
                rw [← hfrom_to k₁, ← hfrom_to k₂, heq])),
              by rw [hfrom_entry, hfrom_entry, hlab], rfl, ?_⟩
          rw [hfrom_entry, hfrom_entry]
        have h2 : glueMap (if (P ++ Q)[k₁.1].2 = (P ++ Q)[k₂.1].2
            then pairDiskArc w₁ w₂ (fromPQ k₂) t
            else pairDiskArc w₁ w₂ (fromPQ k₂) (flipUnit t)) =
            (if (P ++ Q)[k₁.1].2 = (P ++ Q)[k₂.1].2
             then polygonArc (P ++ Q).length k₂ t
             else polygonArc (P ++ Q).length k₂ (flipUnit t)) := by
          split_ifs <;> exact hfrom_arc k₂ _
        exact (hfib y₁ _ (hy1.trans (hfrom_arc k₁ t).symm)).trans _ _ _
          (hstep.trans _ _ _ (hfib _ y₂ (h2.trans hy2.symm)))
    exact hgen _ _ h x₁ x₂ rfl rfl

private noncomputable def gluePairDisksSigned {A B : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    (hA : A ≠ []) (hB : B ≠ []) (ha : ∀ p ∈ A ++ B, p.1 ≠ a) :
    PairDiskQuotient (A ++ [(a, s)]) ([(a, !s)] ++ B) ≃ₜ PolygonQuotient (A ++ B) := by
  cases s with
  | false => exact gluePairDisks hA hB ha
  | true =>
    have hfl : ∀ L : List (ℕ × Bool), (∀ p ∈ L, p.1 ≠ a) →
        (L.map fun p ↦ if p.1 = a then (p.1, !p.2) else p) = L := fun L hL ↦ by
      induction L with
      | nil => rfl
      | cons p t ih => simp [hL p (by simp), ih fun q hq ↦ hL q (by simp [hq])]
    have hL : ((A ++ [(a, true)]).map fun p ↦ if p.1 = a then (p.1, !p.2) else p) =
        A ++ [(a, false)] := by
      rw [List.map_append, hfl A fun p hp ↦ ha p (List.mem_append_left B hp)]; simp
    have hR : (([(a, false)] ++ B).map fun p ↦ if p.1 = a then (p.1, !p.2) else p) =
        [(a, true)] ++ B := by
      rw [List.map_append, hfl B fun p hp ↦ ha p (List.mem_append_right A hp)]; simp
    have h1 := pairDiskFlipLabel (A ++ [(a, true)]) ([(a, false)] ++ B) a
    rw [hL, hR] at h1
    exact h1.trans (gluePairDisks hA hB ha)

/-- **General 4-piece untwisted cut-and-paste**: cutting a polygon
`P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, !s)] ++ Q₂` along a fresh diagonal `c` separating
`P₁ ++ [(a, s)] ++ P₂` from `Q₁ ++ [(a, !s)] ++ Q₂`, then re-gluing along `a`, yields
`P₂ ++ [(c, false)] ++ P₁ ++ Q₂ ++ [(c, true)] ++ Q₁`. -/
theorem polygonQuotient_cutPaste_general_untwisted
    {P₁ P₂ Q₁ Q₂ : List (ℕ × Bool)} {a c : ℕ} {s : Bool}
    (hc_ne : c ≠ a)
    (ha : ∀ p ∈ P₁ ++ P₂ ++ Q₁ ++ Q₂, p.1 ≠ a)
    (hc : ∀ p ∈ P₁ ++ P₂ ++ Q₁ ++ Q₂, p.1 ≠ c) :
    Nonempty (PolygonQuotient (P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, !s)] ++ Q₂) ≃ₜ
      PolygonQuotient (P₂ ++ [(c, false)] ++ P₁ ++ Q₂ ++ [(c, true)] ++ Q₁)) := by
  let P := P₁ ++ [(a, s)] ++ P₂
  let Q := Q₁ ++ [(a, !s)] ++ Q₂
  have hcPQ : ∀ p ∈ P ++ Q, p.1 ≠ c := by
    intro p hp; simp only [P, Q, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((h | rfl) | h) | ((h | rfl) | h)
    · exact hc p (by simp [h])
    · exact hc_ne.symm
    · exact hc p (by simp [h])
    · exact hc p (by simp [h])
    · exact hc_ne.symm
    · exact hc p (by simp [h])
  have haPQ : ∀ p ∈ (P₂ ++ [(c, false)] ++ P₁) ++ (Q₂ ++ [(c, true)] ++ Q₁), p.1 ≠ a := by
    intro p hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((h | rfl) | h) | ((h | rfl) | h)
    · exact ha p (by simp [h])
    · exact hc_ne
    · exact ha p (by simp [h])
    · exact ha p (by simp [h])
    · exact hc_ne
    · exact ha p (by simp [h])
  have e1 : PolygonQuotient (P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, !s)] ++ Q₂) ≃ₜ
      PairDiskQuotient (P ++ [(c, false)]) ([(c, true)] ++ Q) := by
    have h := (gluePairDisks (P := P) (Q := Q) (c := c) (by simp [P]) (by simp [Q]) hcPQ).symm
    rw [show P ++ Q = P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, !s)] ++ Q₂ by
      simp [P, Q, List.append_assoc]] at h
    exact h
  have e2 : PairDiskQuotient (P ++ [(c, false)]) ([(c, true)] ++ Q) ≃ₜ
      PairDiskQuotient ((P₂ ++ [(c, false)] ++ P₁) ++ [(a, s)])
        ([(a, !s)] ++ (Q₂ ++ [(c, true)] ++ Q₁)) := by
    have hL := pairDiskRotateLeft (P₁ ++ [(a, s)]) (P₂ ++ [(c, false)]) ([(c, true)] ++ Q)
    rw [show (P₁ ++ [(a, s)]) ++ (P₂ ++ [(c, false)]) = P ++ [(c, false)] by
        simp [P, List.append_assoc],
      show (P₂ ++ [(c, false)]) ++ (P₁ ++ [(a, s)]) = (P₂ ++ [(c, false)] ++ P₁) ++ [(a, s)] by
        simp [List.append_assoc]] at hL
    have hR := pairDiskRotateRight ((P₂ ++ [(c, false)] ++ P₁) ++ [(a, s)])
      ([(c, true)] ++ Q₁) ([(a, !s)] ++ Q₂)
    rw [show ([(c, true)] ++ Q₁) ++ ([(a, !s)] ++ Q₂) = [(c, true)] ++ Q by
        simp [Q, List.append_assoc],
      show ([(a, !s)] ++ Q₂) ++ ([(c, true)] ++ Q₁) =
        [(a, !s)] ++ (Q₂ ++ [(c, true)] ++ Q₁) by simp [List.append_assoc]] at hR
    exact hL.trans hR
  have e3 : PairDiskQuotient ((P₂ ++ [(c, false)] ++ P₁) ++ [(a, s)])
        ([(a, !s)] ++ (Q₂ ++ [(c, true)] ++ Q₁)) ≃ₜ
      PolygonQuotient (P₂ ++ [(c, false)] ++ P₁ ++ Q₂ ++ [(c, true)] ++ Q₁) := by
    have h := gluePairDisksSigned (A := P₂ ++ [(c, false)] ++ P₁) (B := Q₂ ++ [(c, true)] ++ Q₁)
      (a := a) (s := s) (by simp) (by simp) haPQ
    rw [show (P₂ ++ [(c, false)] ++ P₁) ++ (Q₂ ++ [(c, true)] ++ Q₁) =
        P₂ ++ [(c, false)] ++ P₁ ++ Q₂ ++ [(c, true)] ++ Q₁ by simp [List.append_assoc]] at h
    exact h
  exact ⟨(e1.trans e2).trans e3⟩

private noncomputable def pairDiskInvertLeft (w₁ w₂ : List (ℕ × Bool)) :
    PairDiskQuotient w₁ w₂ ≃ₜ PairDiskQuotient (invertWord w₁) w₂ := by
  let f : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 ≃ₜ
      closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 :=
    Homeomorph.sumCongr conjDiskHomeomorph (Homeomorph.refl _)
  have hstep : ∀ (u v : List (ℕ × Bool)) (x y),
      pairDiskRel u v x y → pairDiskRel (invertWord u) v (f x) (f y) := by
    rintro u v x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    let flipI : Fin u.length ⊕ Fin v.length → Fin (invertWord u).length ⊕ Fin v.length
      | Sum.inl k => Sum.inl ⟨u.length - 1 - k.1, by simp; omega⟩
      | Sum.inr k => Sum.inr k
    have he : ∀ k : Fin u.length,
        (invertWord u)[u.length - 1 - k.1]'(by simp; omega) = (u[k.1].1, !u[k.1].2) := fun k ↦ by
      have hidx : u.length - 1 - (u.length - 1 - k.1) = k.1 := by omega
      simp [invertWord_def, List.getElem_reverse, hidx]
    have hfst : ∀ i, (pairDiskEntry (invertWord u) v (flipI i)).1 = (pairDiskEntry u v i).1 :=
      fun i ↦ by cases i with | inl k => simp [flipI, pairDiskEntry, he] | inr _ => rfl
    have hkne : flipI i₁ ≠ flipI i₂ := by
      cases i₁ with
      | inl k₁ => cases i₂ with
        | inl k₂ =>
          intro h; apply hne; congr 1; apply Fin.ext
          have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only [flipI] at hv; omega
        | inr _ => simp [flipI]
      | inr _ => cases i₂ with
        | inl _ => simp [flipI]
        | inr _ => intro h; exact hne (congrArg Sum.inr (Sum.inr.inj h))
    have hconj_inl : ∀ (k : Fin u.length) (s : Icc (0 : ℝ) 1),
        f (pairDiskArc u v (Sum.inl k) s) =
          pairDiskArc (invertWord u) v (flipI (Sum.inl k)) (flipUnit s) := fun k s ↦ by
      change Sum.inl (conjDiskHomeomorph (polygonArc u.length k s)) = _
      rw [conjDiskHomeomorph_polygonArc, polygonArc_cast (invertWord_length u).symm]; rfl
    have hfinr : ∀ (k : Fin v.length) (s : Icc (0 : ℝ) 1),
        f (pairDiskArc u v (Sum.inr k) s) = pairDiskArc (invertWord u) v (Sum.inr k) s :=
      fun _ _ ↦ rfl
    cases i₁ with
    | inl k₁ =>
      refine ⟨flipI (Sum.inl k₁), flipI i₂, flipUnit t, hkne,
        by rw [hfst (Sum.inl k₁), hfst i₂, hlab], hconj_inl k₁ t, ?_⟩
      cases i₂ with
      | inl k₂ =>
        simp only [pairDiskEntry, flipI, he, flipUnit_flipUnit]
        by_cases h1 : u[k₁.1].2 = u[k₂.1].2
        · simp only [h1, ↓reduceIte]; exact hconj_inl k₂ t
        · have h2 : (!u[k₁.1].2) ≠ (!u[k₂.1].2) := fun h ↦ h1 (Bool.not_inj h)
          simp only [h1, h2, ↓reduceIte]; simpa [flipUnit_flipUnit] using hconj_inl k₂ (flipUnit t)
      | inr k₂ =>
        simp only [pairDiskEntry, flipI, he, flipUnit_flipUnit]
        by_cases h1 : u[k₁.1].2 = v[k₂.1].2
        · simp only [h1, ↓reduceIte]; cases v[k₂.1].2 <;> simp [hfinr]
        · have h2 : (!u[k₁.1].2) = v[k₂.1].2 := by
            cases ha : u[k₁.1].2 <;> cases hb : v[k₂.1].2 <;> simp_all
          simp only [h1, h2, ↓reduceIte]; exact hfinr k₂ (flipUnit t)
    | inr k₁ =>
      refine ⟨flipI (Sum.inr k₁), flipI i₂, t, hkne,
        by rw [hfst (Sum.inr k₁), hfst i₂, hlab], rfl, ?_⟩
      cases i₂ with
      | inl k₂ =>
        simp only [pairDiskEntry, flipI, he]
        by_cases h1 : v[k₁.1].2 = u[k₂.1].2
        · simp only [h1, ↓reduceIte]; cases u[k₂.1].2 <;> simpa using hconj_inl k₂ t
        · have h2 : v[k₁.1].2 = !u[k₂.1].2 := by
            cases ha : v[k₁.1].2 <;> cases hb : u[k₂.1].2 <;> simp_all
          simp only [h2, ↓reduceIte]; simpa [flipUnit_flipUnit] using hconj_inl k₂ (flipUnit t)
      | inr k₂ =>
        simp only [pairDiskEntry, flipI]
        by_cases h1 : v[k₁.1].2 = v[k₂.1].2
        · simp only [h1, ↓reduceIte]; exact hfinr k₂ t
        · simp only [h1, ↓reduceIte]; exact hfinr k₂ (flipUnit t)
  refine Homeomorph.Quotient.congr f (eqvGen_map_iff f.toEquiv (hstep w₁ w₂) ?_)
  intro y₁ y₂ hy
  have hfsym : f.toEquiv.symm = f := by
    ext x; cases x with
    | inl z => exact congrArg (fun g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 ↦
        Sum.inl (g z)) conjDiskHomeomorph_symm
    | inr _ => rfl
  rw [hfsym]; simpa [invertWord_invertWord] using hstep (invertWord w₁) w₂ y₁ y₂ hy

/-- **General 4-piece twisted cut-and-paste**: cutting a polygon
`P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, s)] ++ Q₂` along a fresh diagonal `c` separating
`P₁ ++ [(a, s)] ++ P₂` from `Q₁ ++ [(a, s)] ++ Q₂`, reflecting the first half-disk, and re-gluing
along `a` yields `invertWord P₁ ++ [(c, true)] ++ invertWord P₂ ++ Q₂ ++ [(c, true)] ++ Q₁`. -/
theorem polygonQuotient_cutPaste_general_twisted
    {P₁ P₂ Q₁ Q₂ : List (ℕ × Bool)} {a c : ℕ} {s : Bool}
    (hc_ne : c ≠ a)
    (ha : ∀ p ∈ P₁ ++ P₂ ++ Q₁ ++ Q₂, p.1 ≠ a)
    (hc : ∀ p ∈ P₁ ++ P₂ ++ Q₁ ++ Q₂, p.1 ≠ c) :
    Nonempty (PolygonQuotient (P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, s)] ++ Q₂) ≃ₜ
      PolygonQuotient
        (invertWord P₁ ++ [(c, true)] ++ invertWord P₂ ++ Q₂ ++ [(c, true)] ++ Q₁)) := by
  let P := P₁ ++ [(a, s)] ++ P₂
  let Q := Q₁ ++ [(a, s)] ++ Q₂
  have hcPQ : ∀ p ∈ P ++ Q, p.1 ≠ c := by
    intro p hp; simp only [P, Q, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((h | rfl) | h) | ((h | rfl) | h)
    · exact hc p (by simp [h])
    · exact hc_ne.symm
    · exact hc p (by simp [h])
    · exact hc p (by simp [h])
    · exact hc_ne.symm
    · exact hc p (by simp [h])
  have haPQ : ∀ p ∈ (invertWord P₁ ++ [(c, true)] ++ invertWord P₂) ++ (Q₂ ++ [(c, true)] ++ Q₁),
      p.1 ≠ a := by
    intro p hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((h | rfl) | h) | ((h | rfl) | h)
    · simp only [invertWord_def, List.mem_map, List.mem_reverse] at h
      rcases h with ⟨q, hq, rfl⟩; exact ha q (by simp [hq])
    · exact hc_ne
    · simp only [invertWord_def, List.mem_map, List.mem_reverse] at h
      rcases h with ⟨q, hq, rfl⟩; exact ha q (by simp [hq])
    · exact ha p (by simp [h])
    · exact hc_ne
    · exact ha p (by simp [h])
  have e1 : PolygonQuotient (P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, s)] ++ Q₂) ≃ₜ
      PairDiskQuotient (P ++ [(c, false)]) ([(c, true)] ++ Q) := by
    have h := (gluePairDisks (P := P) (Q := Q) (c := c) (by simp [P]) (by simp [Q]) hcPQ).symm
    rw [show P ++ Q = P₁ ++ [(a, s)] ++ P₂ ++ Q₁ ++ [(a, s)] ++ Q₂ by
      simp [P, Q, List.append_assoc]] at h
    exact h
  have e2 : PairDiskQuotient (P ++ [(c, false)]) ([(c, true)] ++ Q) ≃ₜ
      PairDiskQuotient ((invertWord P₁ ++ [(c, true)] ++ invertWord P₂) ++ [(a, !s)])
        ([(a, s)] ++ (Q₂ ++ [(c, true)] ++ Q₁)) := by
    have hI := pairDiskInvertLeft (P ++ [(c, false)]) ([(c, true)] ++ Q)
    rw [show invertWord (P ++ [(c, false)]) =
        ([(c, true)] ++ invertWord P₂ ++ [(a, !s)]) ++ invertWord P₁ by
      simp [P, invertWord_def, List.append_assoc]] at hI
    have hL := pairDiskRotateLeft ([(c, true)] ++ invertWord P₂ ++ [(a, !s)]) (invertWord P₁)
      ([(c, true)] ++ Q)
    rw [show invertWord P₁ ++ ([(c, true)] ++ invertWord P₂ ++ [(a, !s)]) =
        (invertWord P₁ ++ [(c, true)] ++ invertWord P₂) ++ [(a, !s)] by
      simp [List.append_assoc]] at hL
    have hR := pairDiskRotateRight ((invertWord P₁ ++ [(c, true)] ++ invertWord P₂) ++ [(a, !s)])
      ([(c, true)] ++ Q₁) ([(a, s)] ++ Q₂)
    rw [show ([(c, true)] ++ Q₁) ++ ([(a, s)] ++ Q₂) = [(c, true)] ++ Q by
        simp [Q, List.append_assoc],
      show ([(a, s)] ++ Q₂) ++ ([(c, true)] ++ Q₁) =
        [(a, s)] ++ (Q₂ ++ [(c, true)] ++ Q₁) by simp [List.append_assoc]] at hR
    exact (hI.trans hL).trans hR
  have e3 : PairDiskQuotient ((invertWord P₁ ++ [(c, true)] ++ invertWord P₂) ++ [(a, !s)])
        ([(a, s)] ++ (Q₂ ++ [(c, true)] ++ Q₁)) ≃ₜ
      PolygonQuotient
        (invertWord P₁ ++ [(c, true)] ++ invertWord P₂ ++ Q₂ ++ [(c, true)] ++ Q₁) := by
    have h := gluePairDisksSigned (A := invertWord P₁ ++ [(c, true)] ++ invertWord P₂)
      (B := Q₂ ++ [(c, true)] ++ Q₁) (a := a) (s := !s) (by simp) (by simp) haPQ
    rw [Bool.not_not,
      show (invertWord P₁ ++ [(c, true)] ++ invertWord P₂) ++ (Q₂ ++ [(c, true)] ++ Q₁) =
        invertWord P₁ ++ [(c, true)] ++ invertWord P₂ ++ Q₂ ++ [(c, true)] ++ Q₁ by
        simp [List.append_assoc]] at h
    exact h
  exact ⟨(e1.trans e2).trans e3⟩

end Homeomorph.MappingClassGroup
