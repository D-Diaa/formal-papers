module

public import PaperLib.Topology.SurfaceMappingClass.PolygonMultiQuotient

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Multi-Polygon Gluing Reduction to a Single Surface Polygon

This module proves that any nonempty connected multi-polygon surface system
(`IsMultiSurfaceWords ws`) reduces via iterative half-disk gluing along shared edges to a single
closed polygonal surface quotient `PolygonQuotient w` with `IsSurfaceWord w`.

## Main declarations

- `Homeomorph.MappingClassGroup.multiPolygonQuotient_homeomorph_polygonQuotient`:
  if `ws ≠ []` and `IsMultiSurfaceWords ws`, there exists `w : List (ℕ × Bool)` with
  `IsSurfaceWord w` and `Nonempty (MultiPolygonQuotient ws ≃ₜ PolygonQuotient w)`.
-/

public section

open Metric Set Topology

namespace Homeomorph.MappingClassGroup

/-! ### 1. Half-Disk Gluing Geometry -/

private lemma disk_sq_le_one_m (z : closedBall (0 : ℂ) 1) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
  have h := mem_closedBall_zero_iff.mp z.2
  rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply] at h; linarith

private lemma disk_abs_im_le_sqrt_m (z : closedBall (0 : ℂ) 1) :
    |(z : ℂ).im| ≤ Real.sqrt (1 - (z : ℂ).re ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [disk_sq_le_one_m z])

private noncomputable def upperHalfDisk (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨⟨(z : ℂ).re, ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2⟩, by
    have hre : 0 ≤ 1 - (z : ℂ).re ^ 2 := by linarith [disk_sq_le_one_m z, sq_nonneg (z : ℂ).im]
    have hbd := abs_le.mp (disk_abs_im_le_sqrt_m z)
    have hsq : (((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2) ^ 2 ≤ 1 - (z : ℂ).re ^ 2 := by
      have : (((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2) ^ 2 ≤
          (Real.sqrt (1 - (z : ℂ).re ^ 2)) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt hre] at this
    rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
    dsimp only; linarith⟩

private lemma continuous_upperHalfDisk : Continuous upperHalfDisk := by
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

private lemma upperHalfDisk_im_nonneg (z : closedBall (0 : ℂ) 1) :
    0 ≤ ((upperHalfDisk z : closedBall (0 : ℂ) 1) : ℂ).im := by
  change 0 ≤ ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2
  linarith [(abs_le.mp (disk_abs_im_le_sqrt_m z)).1]

private lemma upperHalfDisk_injective : Function.Injective upperHalfDisk := by
  intro z₁ z₂ h
  have hre := congrArg (fun u : closedBall (0 : ℂ) 1 ↦ (u : ℂ).re) h
  have him := congrArg (fun u : closedBall (0 : ℂ) 1 ↦ (u : ℂ).im) h
  change (z₁ : ℂ).re = (z₂ : ℂ).re at hre
  change ((z₁ : ℂ).im + Real.sqrt (1 - (z₁ : ℂ).re ^ 2)) / 2 =
      ((z₂ : ℂ).im + Real.sqrt (1 - (z₂ : ℂ).re ^ 2)) / 2 at him
  rw [hre] at him; exact Subtype.ext (Complex.ext hre (by linarith))

private lemma upperHalfDisk_mem_range_iff (w : closedBall (0 : ℂ) 1) :
    (∃ z, upperHalfDisk z = w) ↔ 0 ≤ (w : ℂ).im := by
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ upperHalfDisk_im_nonneg z, fun hw0 ↦ ?_⟩
  let y : ℝ := 2 * (w : ℂ).im - Real.sqrt (1 - (w : ℂ).re ^ 2)
  have hre : 0 ≤ 1 - (w : ℂ).re ^ 2 := by linarith [disk_sq_le_one_m w, sq_nonneg (w : ℂ).im]
  have hwle : (w : ℂ).im ≤ Real.sqrt (1 - (w : ℂ).re ^ 2) := (abs_le.mp (disk_abs_im_le_sqrt_m w)).2
  have hy_sq : y ^ 2 ≤ 1 - (w : ℂ).re ^ 2 := by
    have : y ^ 2 ≤ (Real.sqrt (1 - (w : ℂ).re ^ 2)) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hre] at this
  refine ⟨⟨⟨(w : ℂ).re, y⟩, by
    rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
    dsimp only; linarith⟩, Subtype.ext (Complex.ext rfl (by dsimp only [upperHalfDisk, y]; ring))⟩

private lemma upperHalfDisk_upper_circle {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    upperHalfDisk (polygonCirclePt θ) = polygonCirclePt θ := by
  have hsin0 : 0 ≤ Real.sin (2 * Real.pi * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, h0])
      (by nlinarith [Real.pi_pos, h1])
  have hre : (polygonCirclePt θ : ℂ).re = Real.cos (2 * Real.pi * θ) := by
    rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_re]
  have him : (polygonCirclePt θ : ℂ).im = Real.sin (2 * Real.pi * θ) := by
    rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_im]
  have hsq : Real.sqrt (1 - (polygonCirclePt θ : ℂ).re ^ 2) = Real.sin (2 * Real.pi * θ) := by
    rw [hre, show 1 - Real.cos (2 * Real.pi * θ) ^ 2 = Real.sin (2 * Real.pi * θ) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)], Real.sqrt_sq hsin0]
  apply Subtype.ext; apply Complex.ext
  · rfl
  · change ((polygonCirclePt θ : ℂ).im + Real.sqrt (1 - (polygonCirclePt θ : ℂ).re ^ 2)) / 2 =
      (polygonCirclePt θ : ℂ).im
    rw [hsq, him]; ring

private lemma upperHalfDisk_lower_circle {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ ≤ 1) :
    (upperHalfDisk (polygonCirclePt θ) : ℂ) = ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
  have hsin0 : Real.sin (2 * Real.pi * θ) ≤ 0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ 2 * Real.pi * θ - Real.pi by nlinarith [Real.pi_pos, h0])
      (show 2 * Real.pi * θ - Real.pi ≤ Real.pi by nlinarith [Real.pi_pos, h1])
    rw [Real.sin_sub_pi] at h; linarith
  have hre : (polygonCirclePt θ : ℂ).re = Real.cos (2 * Real.pi * θ) := by
    rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_re]
  have him : (polygonCirclePt θ : ℂ).im = Real.sin (2 * Real.pi * θ) := by
    rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_im]
  have hsq : Real.sqrt (1 - (polygonCirclePt θ : ℂ).re ^ 2) = -Real.sin (2 * Real.pi * θ) := by
    rw [hre, show 1 - Real.cos (2 * Real.pi * θ) ^ 2 = (-Real.sin (2 * Real.pi * θ)) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)], Real.sqrt_sq (by linarith)]
  apply Complex.ext
  · change (polygonCirclePt θ : ℂ).re = _; rw [Complex.ofReal_re, hre]
  · change ((polygonCirclePt θ : ℂ).im + Real.sqrt (1 - (polygonCirclePt θ : ℂ).re ^ 2)) / 2 = _
    rw [Complex.ofReal_im, him, hsq]; ring

private lemma upperHalfDisk_im_eq_zero_iff (z : closedBall (0 : ℂ) 1) :
    ((upperHalfDisk z : closedBall (0 : ℂ) 1) : ℂ).im = 0 ↔
      ∃ t : Icc (0 : ℝ) 1, z = polygonCirclePt (1 / 2 + t.1 / 2) ∧
        (upperHalfDisk z : ℂ) = ((Real.cos (Real.pi * (1 + t.1)) : ℝ) : ℂ) := by
  constructor
  · intro him0
    have hy : (z : ℂ).im = -Real.sqrt (1 - (z : ℂ).re ^ 2) := by
      change ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2 = 0 at him0; linarith
    have hx_bd : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
      constructor <;> nlinarith [disk_sq_le_one_m z, sq_nonneg (z : ℂ).im]
    let φ : ℝ := Real.arccos (-(z : ℂ).re)
    let t : ℝ := φ / Real.pi
    have ht0 : 0 ≤ t := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    have ht1 : t ≤ 1 := (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)
    have h2π : 2 * Real.pi * (1 / 2 + t / 2) = φ + Real.pi := by
      dsimp only [t]; field_simp [Real.pi_ne_zero]; ring
    have hcos : Real.cos (2 * Real.pi * (1 / 2 + t / 2)) = (z : ℂ).re := by
      rw [h2π, Real.cos_add_pi, Real.cos_arccos (by linarith) (by linarith), neg_neg]
    have hsin : Real.sin (2 * Real.pi * (1 / 2 + t / 2)) = (z : ℂ).im := by
      rw [h2π, Real.sin_add_pi, Real.sin_arccos, neg_sq, hy]
    have hz : z = polygonCirclePt (1 / 2 + t / 2) := by
      apply Subtype.ext; apply Complex.ext
      · rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_re, hcos]
      · rw [polygonCirclePt_val, Complex.exp_ofReal_mul_I_im, hsin]
    refine ⟨⟨t, ht0, ht1⟩, hz, ?_⟩
    rw [hz, upperHalfDisk_lower_circle (by linarith) (by linarith)]; congr 2; ring
  · rintro ⟨t, rfl, hval⟩; rw [hval, Complex.ofReal_im]

private noncomputable def negDiskMulti : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨-(z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp z.2⟩
  invFun z := ⟨-(z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp z.2⟩
  left_inv z := Subtype.ext (neg_neg _)
  right_inv z := Subtype.ext (neg_neg _)
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val.neg fun z ↦ by
    simp only [Pi.neg_apply, mem_closedBall_zero_iff, norm_neg]
    exact mem_closedBall_zero_iff.mp z.2
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val.neg fun z ↦ by
    simp only [Pi.neg_apply, mem_closedBall_zero_iff, norm_neg]
    exact mem_closedBall_zero_iff.mp z.2

private lemma negDiskMulti_circlePt (θ : ℝ) :
    negDiskMulti (polygonCirclePt θ) = polygonCirclePt (θ + 1 / 2) := by
  apply Subtype.ext
  rw [show (negDiskMulti (polygonCirclePt θ) : ℂ) = -(polygonCirclePt θ : ℂ) from rfl,
    polygonCirclePt_val, polygonCirclePt_val,
    show (↑(2 * Real.pi * (θ + 1 / 2)) * Complex.I : ℂ) =
      ↑(2 * Real.pi * θ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

private noncomputable def lowerHalfDisk (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  negDiskMulti (upperHalfDisk (negDiskMulti z))

private lemma continuous_lowerHalfDisk : Continuous lowerHalfDisk :=
  negDiskMulti.continuous.comp (continuous_upperHalfDisk.comp negDiskMulti.continuous)

private lemma lowerHalfDisk_injective : Function.Injective lowerHalfDisk :=
  negDiskMulti.injective.comp (upperHalfDisk_injective.comp negDiskMulti.injective)

private lemma lowerHalfDisk_im_nonpos (z : closedBall (0 : ℂ) 1) :
    ((lowerHalfDisk z : closedBall (0 : ℂ) 1) : ℂ).im ≤ 0 := by
  change -((upperHalfDisk (negDiskMulti z) : closedBall (0 : ℂ) 1) : ℂ).im ≤ 0
  linarith [upperHalfDisk_im_nonneg (negDiskMulti z)]

private lemma lowerHalfDisk_mem_range_iff (w : closedBall (0 : ℂ) 1) :
    (∃ z, lowerHalfDisk z = w) ↔ (w : ℂ).im ≤ 0 := by
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ lowerHalfDisk_im_nonpos z, fun hw ↦ ?_⟩
  obtain ⟨z, hz⟩ := (upperHalfDisk_mem_range_iff (negDiskMulti w)).mpr
    (show 0 ≤ -(w : ℂ).im by linarith)
  exact ⟨negDiskMulti z, by
    simp only [lowerHalfDisk, show negDiskMulti (negDiskMulti z) = z from negDiskMulti.left_inv z,
      hz]
    exact negDiskMulti.left_inv w⟩

private lemma lowerHalfDisk_lower_circle {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ ≤ 1) :
    lowerHalfDisk (polygonCirclePt θ) = polygonCirclePt θ := by
  have h1' : polygonCirclePt (θ + 1 / 2) = polygonCirclePt (θ - 1 / 2) := by
    rw [show θ + 1 / 2 = (θ - 1 / 2) + 1 by ring, polygonCirclePt_add_one]
  rw [lowerHalfDisk, negDiskMulti_circlePt, h1', upperHalfDisk_upper_circle (by linarith)
    (by linarith), negDiskMulti_circlePt, show θ - 1 / 2 + 1 / 2 = θ by ring]

private lemma lowerHalfDisk_upper_circle {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    (lowerHalfDisk (polygonCirclePt θ) : ℂ) = ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
  rw [lowerHalfDisk, negDiskMulti_circlePt]
  change -(upperHalfDisk (polygonCirclePt (θ + 1 / 2)) : ℂ) =
    ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ)
  rw [upperHalfDisk_lower_circle (by linarith) (by linarith),
    show 2 * Real.pi * (θ + 1 / 2) = 2 * Real.pi * θ + Real.pi by ring, Real.cos_add_pi,
    Complex.ofReal_neg, neg_neg]

private lemma lowerHalfDisk_im_eq_zero_iff (z : closedBall (0 : ℂ) 1) :
    ((lowerHalfDisk z : closedBall (0 : ℂ) 1) : ℂ).im = 0 ↔
      ∃ t : Icc (0 : ℝ) 1, z = polygonCirclePt ((1 - t.1) / 2) ∧
        (lowerHalfDisk z : ℂ) = ((Real.cos (Real.pi * (1 + t.1)) : ℝ) : ℂ) := by
  constructor
  · intro him0
    have h0 : ((upperHalfDisk (negDiskMulti z) : closedBall (0 : ℂ) 1) : ℂ).im = 0 := by
      change -((upperHalfDisk (negDiskMulti z) : closedBall (0 : ℂ) 1) : ℂ).im = 0 at him0
      linarith
    obtain ⟨s, hs, _⟩ := (upperHalfDisk_im_eq_zero_iff (negDiskMulti z)).mp h0
    let t : Icc (0 : ℝ) 1 := flipUnit s
    have hz : z = polygonCirclePt ((1 - t.1) / 2) := by
      have h1 : z = negDiskMulti (negDiskMulti z) := (negDiskMulti.left_inv z).symm
      rw [h1, hs, negDiskMulti_circlePt,
        show 1 / 2 + s.1 / 2 + 1 / 2 = (1 - t.1) / 2 + 1 by simp [t]; ring,
        polygonCirclePt_add_one]
    refine ⟨t, hz, ?_⟩
    rw [hz, lowerHalfDisk_upper_circle (by linarith [t.2.2]) (by linarith [t.2.1])]
    congr 1
    rw [show 2 * Real.pi * ((1 - t.1) / 2) = Real.pi - Real.pi * t.1 by ring,
      show Real.pi * (1 + t.1) = Real.pi * t.1 + Real.pi by ring,
      Real.cos_pi_sub, Real.cos_add_pi]
  · rintro ⟨t, rfl, hval⟩; rw [hval, Complex.ofReal_im]

private lemma upperHalfDisk_eq_lowerHalfDisk_iff (z₁ z₂ : closedBall (0 : ℂ) 1) :
    upperHalfDisk z₁ = lowerHalfDisk z₂ ↔
      ∃ t : Icc (0 : ℝ) 1,
        z₁ = polygonCirclePt (1 / 2 + t.1 / 2) ∧ z₂ = polygonCirclePt ((1 - t.1) / 2) := by
  constructor
  · intro heq
    have him1 : ((upperHalfDisk z₁ : closedBall (0 : ℂ) 1) : ℂ).im = 0 :=
      le_antisymm (by rw [heq]; exact lowerHalfDisk_im_nonpos z₂) (upperHalfDisk_im_nonneg z₁)
    have him2 : ((lowerHalfDisk z₂ : closedBall (0 : ℂ) 1) : ℂ).im = 0 := by rw [← heq]; exact him1
    obtain ⟨s, rfl, hs⟩ := (upperHalfDisk_im_eq_zero_iff z₁).mp him1
    obtain ⟨t, rfl, ht⟩ := (lowerHalfDisk_im_eq_zero_iff z₂).mp him2
    have hcos : Real.cos (Real.pi * (1 + s.1)) = Real.cos (Real.pi * (1 + t.1)) := by
      have hv : (upperHalfDisk (polygonCirclePt (1 / 2 + s.1 / 2)) : ℂ) =
          (lowerHalfDisk (polygonCirclePt ((1 - t.1) / 2)) : ℂ) := congrArg Subtype.val heq
      rw [hs, ht] at hv; exact Complex.ofReal_injective hv
    rw [show Real.pi * (1 + s.1) = Real.pi * s.1 + Real.pi by ring,
      show Real.pi * (1 + t.1) = Real.pi * t.1 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_add_pi, neg_inj] at hcos
    have hinj := Real.injOn_cos
      ⟨by nlinarith [Real.pi_pos, s.2.1], by nlinarith [Real.pi_pos, s.2.2]⟩
      ⟨by nlinarith [Real.pi_pos, t.2.1], by nlinarith [Real.pi_pos, t.2.2]⟩ hcos
    have hst : s = t := Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero hinj)
    subst hst; exact ⟨s, rfl, rfl⟩
  · rintro ⟨t, rfl, rfl⟩
    apply Subtype.ext
    rw [upperHalfDisk_lower_circle (by linarith [t.2.1]) (by linarith [t.2.2]),
      lowerHalfDisk_upper_circle (by linarith [t.2.2]) (by linarith [t.2.1])]
    congr 1
    rw [show 2 * Real.pi * (1 / 2 + t.1 / 2) = Real.pi * t.1 + Real.pi by ring,
      show 2 * Real.pi * ((1 - t.1) / 2) = Real.pi - Real.pi * t.1 by ring,
      Real.cos_add_pi, Real.cos_pi_sub]

/-! ### 2. Gluing the First Two Polygons Along a Shared Opposite-Orientation Edge -/

private lemma labelCount_append_m (u v : List (ℕ × Bool)) (a : ℕ) :
    (u ++ v).count (a, true) + (u ++ v).count (a, false) =
      (u.count (a, true) + u.count (a, false)) + (v.count (a, true) + v.count (a, false)) := by
  simp only [List.count_append]; omega

private lemma sigma_ne_iff_or {ws : List (List (ℕ × Bool))}
    {u₁ u₂ : Σ i : Fin ws.length, Fin ws[i.1].length} :
    (u₁.1 ≠ u₂.1 ∨ u₁.2.1 ≠ u₂.2.1) ↔ u₁ ≠ u₂ := by
  rcases u₁ with ⟨i₁, k₁⟩; rcases u₂ with ⟨i₂, k₂⟩
  constructor
  · rintro (h | h) heq
    · exact h (congrArg Sigma.fst heq)
    · cases heq; exact h rfl
  · intro h; by_cases hij : i₁ = i₂
    · subst hij; right; intro hk; exact h (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))
    · exact Or.inl hij

private lemma exists_glueFirstTwo_map
    {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool} {rest : List (List (ℕ × Bool))}
    (hP : P ≠ []) (hQ : Q ≠ []) :
    ∃ glueMap :
        Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length × closedBall (0 : ℂ) 1 →
        Fin ((P ++ Q) :: rest).length × closedBall (0 : ℂ) 1,
      Continuous glueMap ∧
      Function.Surjective glueMap ∧
      (∀ (k : Fin P.length) (t : Icc (0 : ℝ) 1),
        glueMap (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨k.1, by simp⟩ t) =
          (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨k.1, by simp; omega⟩ t)) ∧
      (∀ (k : Fin Q.length) (t : Icc (0 : ℝ) 1),
        glueMap (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨k.1 + 1, by simp⟩ t) =
          (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨P.length + k.1, by simp⟩ t)) ∧
      (∀ (r : ℕ) (hr : r + 2 < ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length)
          (z : closedBall (0 : ℂ) 1),
        glueMap (⟨r + 2, hr⟩, z) =
          (⟨r + 1, by simp only [List.length_cons] at hr ⊢; omega⟩, z)) ∧
      (∀ x y, glueMap x = glueMap y ↔
        x = y ∨
        ∃ t : Icc (0 : ℝ) 1,
          (x = (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨P.length, by simp⟩ t) ∧
           y = (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨0, by simp⟩ (flipUnit t))) ∨
          (x = (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨0, by simp⟩ (flipUnit t)) ∧
           y = (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨P.length, by simp⟩ t))) := by
  let w₁ := P ++ [(a, s)]
  let w₂ := [(a, !s)] ++ Q
  let ws := w₁ :: w₂ :: rest
  let ws' := (P ++ Q) :: rest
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
  have haPQ0 : 0 < (P.length : ℝ) / ((P.length : ℝ) + (Q.length : ℝ)) :=
    div_pos hPlen (by linarith)
  have haPQ1 : (P.length : ℝ) / ((P.length : ℝ) + (Q.length : ℝ)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  let pwlPQ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (diskPwlHomeomorph haPQ0 haPQ1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).symm
  let glueMap : Fin ws.length × closedBall (0 : ℂ) 1 →
      Fin ws'.length × closedBall (0 : ℂ) 1 := fun ⟨i, z⟩ ↦
    match i with
    | ⟨0, _⟩ => (⟨0, by simp [ws']⟩, pwlPQ (upperHalfDisk (pwl₁ z)))
    | ⟨1, _⟩ => (⟨0, by simp [ws']⟩, pwlPQ (lowerHalfDisk (pwl₂ z)))
    | ⟨r + 2, hr⟩ => (⟨r + 1, by simp only [ws, ws', List.length_cons] at hr ⊢; omega⟩, z)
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
  have hpwl1_a : ∀ t : Icc (0 : ℝ) 1,
      pwl₁ (polygonArc w₁.length ⟨P.length, by rw [hw1_len]; omega⟩ t) =
        polygonCirclePt (1 / 2 + t.1 / 2) := fun t ↦ by
    rw [polygonArc_eq_circlePt,
      show ((P.length : ℝ) + t.1) / (w₁.length : ℝ) =
        ((P.length : ℝ) + t.1) / ((P.length : ℝ) + 1) by rw [hw1_len]; push_cast; rfl,
      diskPwlHomeomorph_circlePt, circlePwlLift_second hPlen zero_lt_one t.2.1 t.2.2]
    congr 1; ring
  have hpwl2_a : ∀ t : Icc (0 : ℝ) 1,
      pwl₂ (polygonArc w₂.length ⟨0, by rw [hw2_len]; omega⟩ (flipUnit t)) =
        polygonCirclePt ((1 - t.1) / 2) := fun t ↦ by
    rw [polygonArc_eq_circlePt, flipUnit_val,
      show (↑(0 : ℕ) + (1 - t.1)) / (w₂.length : ℝ) = (1 - t.1) / (1 + (Q.length : ℝ)) by
        rw [hw2_len]; push_cast; ring,
      diskPwlHomeomorph_circlePt,
      circlePwlLift_first zero_lt_one hQlen (by linarith [t.2.2]) (by linarith [t.2.1])]
    congr 1; ring
  refine ⟨glueMap, ?_, ?_, ?_, ?_, fun _ _ _ ↦ rfl, ?_⟩
  · exact continuous_of_fin_prod _ fun i ↦ by
      rcases i with ⟨_ | _ | r, hr⟩
      · exact continuous_const.prodMk
          (pwlPQ.continuous.comp (continuous_upperHalfDisk.comp pwl₁.continuous))
      · exact continuous_const.prodMk
          (pwlPQ.continuous.comp (continuous_lowerHalfDisk.comp pwl₂.continuous))
      · exact continuous_const.prodMk continuous_id
  · intro ⟨i, w⟩
    rcases i with ⟨_ | r, hr⟩
    · rcases le_total 0 ((pwlPQ.symm w : closedBall (0 : ℂ) 1) : ℂ).im with hw | hw
      · obtain ⟨u, hu⟩ := (upperHalfDisk_mem_range_iff (pwlPQ.symm w)).mpr hw
        refine ⟨(⟨0, by simp⟩, pwl₁.symm u), Prod.ext rfl ?_⟩
        change pwlPQ (upperHalfDisk (pwl₁ (pwl₁.symm u))) = w
        rw [pwl₁.apply_symm_apply, hu, pwlPQ.apply_symm_apply]
      · obtain ⟨u, hu⟩ := (lowerHalfDisk_mem_range_iff (pwlPQ.symm w)).mpr hw
        refine ⟨(⟨1, by simp⟩, pwl₂.symm u), Prod.ext rfl ?_⟩
        change pwlPQ (lowerHalfDisk (pwl₂ (pwl₂.symm u))) = w
        rw [pwl₂.apply_symm_apply, hu, pwlPQ.apply_symm_apply]
    · exact ⟨(⟨r + 2, by simp only [List.length_cons] at hr ⊢; omega⟩, w), rfl⟩
  · intro k t
    refine Prod.ext rfl ?_
    have hk : (k.1 : ℝ) + t.1 ≤ (P.length : ℝ) := by
      have : (k.1 : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast k.2
      linarith [t.2.2]
    have h0 : 0 ≤ (k.1 : ℝ) + t.1 := add_nonneg (Nat.cast_nonneg _) t.2.1
    change pwlPQ (upperHalfDisk (pwl₁ (polygonArc w₁.length ⟨k.1, _⟩ t))) = _
    rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt,
      show ((k.1 : ℝ) + t.1) / (w₁.length : ℝ) = ((k.1 : ℝ) + t.1) / ((P.length : ℝ) + 1) by
        rw [hw1_len]; push_cast; rfl,
      diskPwlHomeomorph_circlePt, circlePwlLift_first hPlen zero_lt_one h0 hk,
      upperHalfDisk_upper_circle (div_nonneg h0 (by linarith))
        ((div_le_iff₀ (by linarith)).mpr (by linarith)), hpwlPQ_first h0 hk]
    simp [List.length_append]
  · intro k t
    refine Prod.ext rfl ?_
    have hk : (k.1 : ℝ) + t.1 ≤ (Q.length : ℝ) := by
      have : (k.1 : ℝ) + 1 ≤ (Q.length : ℝ) := by exact_mod_cast k.2
      linarith [t.2.2]
    have h0 : 0 ≤ (k.1 : ℝ) + t.1 := add_nonneg (Nat.cast_nonneg _) t.2.1
    have hdiv0 : 0 ≤ ((k.1 : ℝ) + t.1) / (2 * (Q.length : ℝ)) := div_nonneg h0 (by linarith)
    have hdiv1 : ((k.1 : ℝ) + t.1) / (2 * (Q.length : ℝ)) ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    change pwlPQ (lowerHalfDisk (pwl₂ (polygonArc w₂.length ⟨k.1 + 1, _⟩ t))) = _
    rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt,
      show (((k.1 + 1 : ℕ) : ℝ) + t.1) / (w₂.length : ℝ) =
        (1 + ((k.1 : ℝ) + t.1)) / (1 + (Q.length : ℝ)) by rw [hw2_len]; push_cast; ring,
      diskPwlHomeomorph_circlePt, circlePwlLift_second zero_lt_one hQlen h0 hk,
      lowerHalfDisk_lower_circle (by linarith) (by linarith), hpwlPQ_second h0 hk]
    congr 1; simp only [List.length_append, Nat.cast_add]; ring
  · rintro ⟨⟨_ | _ | r₁, hr₁⟩, z₁⟩ ⟨⟨_ | _ | r₂, hr₂⟩, z₂⟩
    · constructor
      · intro hxy
        left; exact Prod.ext rfl
          (pwl₁.injective (upperHalfDisk_injective (pwlPQ.injective (congrArg Prod.snd hxy))))
      · rintro (h | ⟨t, ⟨_, h2⟩ | ⟨h1, _⟩⟩)
        · exact congrArg glueMap h
        · have := congrArg (fun p ↦ p.1.1) h2; simp at this
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this
    · constructor
      · intro hxy
        obtain ⟨t, h1, h2⟩ := (upperHalfDisk_eq_lowerHalfDisk_iff _ _).mp
          (pwlPQ.injective (congrArg Prod.snd hxy))
        right; refine ⟨t, Or.inl ⟨Prod.ext rfl (pwl₁.injective (h1.trans (hpwl1_a t).symm)),
          Prod.ext rfl (pwl₂.injective (h2.trans (hpwl2_a t).symm))⟩⟩
      · rintro (h | ⟨t, ⟨h1, h2⟩ | ⟨h1, _⟩⟩)
        · have := congrArg (fun p ↦ p.1.1) h; simp at this
        · have hz1 : z₁ = polygonArc w₁.length ⟨P.length, by simp [w₁]⟩ t :=
            congrArg Prod.snd h1
          have hz2 : z₂ = polygonArc w₂.length ⟨0, by simp [w₂]⟩ (flipUnit t) :=
            congrArg Prod.snd h2
          subst hz1; subst hz2
          refine Prod.ext rfl (congrArg pwlPQ ?_)
          rw [hpwl1_a t, hpwl2_a t]
          exact (upperHalfDisk_eq_lowerHalfDisk_iff _ _).mpr ⟨t, rfl, rfl⟩
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this
    · constructor
      · intro hxy; exfalso; have := congrArg (fun p ↦ p.1.1) hxy; simp [glueMap] at this
      · rintro (h | ⟨t, ⟨_, h2⟩ | ⟨_, h2⟩⟩)
        · have := congrArg (fun p ↦ p.1.1) h; simp at this
        · have := congrArg (fun p ↦ p.1.1) h2; simp at this
        · have := congrArg (fun p ↦ p.1.1) h2; simp at this
    · constructor
      · intro hxy
        obtain ⟨t, h1, h2⟩ := (upperHalfDisk_eq_lowerHalfDisk_iff _ _).mp
          (pwlPQ.injective (congrArg Prod.snd hxy)).symm
        right; refine ⟨t, Or.inr ⟨Prod.ext rfl (pwl₂.injective (h2.trans (hpwl2_a t).symm)),
          Prod.ext rfl (pwl₁.injective (h1.trans (hpwl1_a t).symm))⟩⟩
      · rintro (h | ⟨t, ⟨h1, _⟩ | ⟨h1, h2⟩⟩)
        · have := congrArg (fun p ↦ p.1.1) h; simp at this
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this
        · have hz1 : z₁ = polygonArc w₂.length ⟨0, by simp [w₂]⟩ (flipUnit t) :=
            congrArg Prod.snd h1
          have hz2 : z₂ = polygonArc w₁.length ⟨P.length, by simp [w₁]⟩ t :=
            congrArg Prod.snd h2
          subst hz1; subst hz2
          refine Prod.ext rfl (congrArg pwlPQ ?_)
          rw [hpwl1_a t, hpwl2_a t]
          exact ((upperHalfDisk_eq_lowerHalfDisk_iff _ _).mpr ⟨t, rfl, rfl⟩).symm
    · constructor
      · intro hxy
        left; exact Prod.ext rfl
          (pwl₂.injective (lowerHalfDisk_injective (pwlPQ.injective (congrArg Prod.snd hxy))))
      · rintro (h | ⟨t, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
        · exact congrArg glueMap h
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this
        · have := congrArg (fun p ↦ p.1.1) h2; simp at this
    · constructor
      · intro hxy; exfalso; have := congrArg (fun p ↦ p.1.1) hxy; simp [glueMap] at this
      · rintro (h | ⟨t, ⟨_, h2⟩ | ⟨_, h2⟩⟩)
        · have := congrArg (fun p ↦ p.1.1) h; simp at this
        · have := congrArg (fun p ↦ p.1.1) h2; simp at this
        · have := congrArg (fun p ↦ p.1.1) h2; simp at this
    · constructor
      · intro hxy; exfalso; have := congrArg (fun p ↦ p.1.1) hxy; simp [glueMap] at this
      · rintro (h | ⟨t, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
        · have := congrArg (fun p ↦ p.1.1) h; simp at this
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this
    · constructor
      · intro hxy; exfalso; have := congrArg (fun p ↦ p.1.1) hxy; simp [glueMap] at this
      · rintro (h | ⟨t, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
        · have := congrArg (fun p ↦ p.1.1) h; simp at this
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this
    · constructor
      · intro hxy
        have hr : r₁ = r₂ := by
          have := congrArg (fun p ↦ p.1.1) hxy; simp [glueMap] at this; omega
        have hz : z₁ = z₂ := congrArg Prod.snd hxy
        subst hr; subst hz; exact Or.inl rfl
      · rintro (h | ⟨t, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
        · exact congrArg glueMap h
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this
        · have := congrArg (fun p ↦ p.1.1) h1; simp at this

private def glueToNew {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    {rest : List (List (ℕ × Bool))} :
    (Σ i : Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length,
        Fin (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[i.1]).length) →
      Option (Σ i : Fin ((P ++ Q) :: rest).length, Fin (((P ++ Q) :: rest)[i.1]).length)
  | ⟨⟨0, _⟩, k⟩ =>
      if hk : k.1 < P.length then some ⟨⟨0, by simp⟩, ⟨k.1, by simp; omega⟩⟩ else none
  | ⟨⟨1, _⟩, k⟩ =>
      if hk : 0 < k.1 then
        some ⟨⟨0, by simp⟩, ⟨P.length + (k.1 - 1), by
          have hk2 := k.2; simp only [List.getElem_cons_succ, List.getElem_cons_zero,
            List.length_append, List.length_singleton] at hk2
          simp only [List.getElem_cons_zero, List.length_append]; omega⟩⟩
      else none
  | ⟨⟨r + 2, hr⟩, k⟩ =>
      some ⟨⟨r + 1, by simp only [List.length_cons] at hr ⊢; omega⟩, k⟩

private def glueFromNew {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    {rest : List (List (ℕ × Bool))} :
    (Σ i : Fin ((P ++ Q) :: rest).length, Fin (((P ++ Q) :: rest)[i.1]).length) →
      (Σ i : Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length,
        Fin (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[i.1]).length)
  | ⟨⟨0, _⟩, k⟩ =>
      if hk : k.1 < P.length then
        ⟨⟨0, by simp⟩, ⟨k.1, by simp; omega⟩⟩
      else
        ⟨⟨1, by simp⟩, ⟨k.1 - P.length + 1, by
          have hk2 := k.2; simp only [List.getElem_cons_zero, List.length_append] at hk2
          simp only [List.getElem_cons_succ, List.getElem_cons_zero,
            List.length_append, List.length_singleton]; omega⟩⟩
  | ⟨⟨r + 1, hr⟩, k⟩ =>
      ⟨⟨r + 2, by simp only [List.length_cons] at hr ⊢; omega⟩, k⟩

private lemma glueToNew_glueFromNew {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    {rest : List (List (ℕ × Bool))}
    (u : Σ i : Fin ((P ++ Q) :: rest).length, Fin (((P ++ Q) :: rest)[i.1]).length) :
    glueToNew (a := a) (s := s) (glueFromNew (a := a) (s := s) u) = some u := by
  rcases u with ⟨⟨_ | r, hr⟩, k⟩
  · by_cases hk : k.1 < P.length
    · simp only [glueFromNew, hk, ↓reduceDIte, glueToNew]
    · simp only [glueFromNew, hk, ↓reduceDIte, glueToNew, Nat.succ_pos, Nat.add_sub_cancel]
      congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
  · rfl

private lemma glueToNew_eq_some {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    {rest : List (List (ℕ × Bool))}
    {x : Σ i : Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length,
      Fin (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[i.1]).length}
    {u : Σ i : Fin ((P ++ Q) :: rest).length, Fin (((P ++ Q) :: rest)[i.1]).length}
    (hxu : glueToNew x = some u) :
    ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[x.1.1][x.2.1] =
      ((P ++ Q) :: rest)[u.1.1][u.2.1] ∧
    glueFromNew (a := a) (s := s) u = x := by
  rcases x with ⟨⟨_ | _ | r, hr⟩, m⟩
  · by_cases hm : m.1 < P.length
    · simp only [glueToNew, hm, ↓reduceDIte, Option.some.injEq] at hxu; subst hxu
      refine ⟨by simp [List.getElem_append_left hm], ?_⟩
      simp only [glueFromNew, hm, ↓reduceDIte]
    · simp only [glueToNew, hm, ↓reduceDIte, reduceCtorEq] at hxu
  · by_cases hm : 0 < m.1
    · simp only [glueToNew, hm, ↓reduceDIte, Option.some.injEq] at hxu; subst hxu
      refine ⟨?_, ?_⟩
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
          List.getElem_append_right (Nat.le_add_right P.length _), Nat.add_sub_cancel_left,
          List.cons_append, List.nil_append]
        rcases m with ⟨_ | n, hmn⟩
        · exact absurd hm (Nat.not_lt_zero _)
        · rfl
      · simp only [glueFromNew, show ¬ (P.length + (m.1 - 1) < P.length) by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    · simp only [glueToNew, hm, ↓reduceDIte, reduceCtorEq] at hxu
  · simp only [glueToNew, Option.some.injEq] at hxu; subst hxu
    exact ⟨rfl, rfl⟩

private lemma glueToNew_eq_none {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    {rest : List (List (ℕ × Bool))}
    {x : Σ i : Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length,
      Fin (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[i.1]).length}
    (hx : glueToNew x = none) :
    (x = ⟨⟨0, by simp⟩, ⟨P.length, by simp⟩⟩ ∨
     x = ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩) ∧
    (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[x.1.1][x.2.1]).1 = a := by
  rcases x with ⟨⟨_ | _ | r, hr⟩, m⟩
  · have hm2 := m.2
    simp only [List.getElem_cons_zero, List.length_append, List.length_singleton] at hm2
    by_cases hm : m.1 < P.length
    · simp only [glueToNew, hm, ↓reduceDIte, reduceCtorEq] at hx
    · have heq : m = ⟨P.length, by simp⟩ := Fin.ext (by dsimp only; omega)
      refine ⟨Or.inl (Sigma.ext rfl (heq_of_eq heq)), ?_⟩
      rw [heq]; simp
  · by_cases hm : 0 < m.1
    · simp only [glueToNew, hm, ↓reduceDIte, reduceCtorEq] at hx
    · have heq : m = ⟨0, by simp⟩ := Fin.ext (by dsimp only; omega)
      refine ⟨Or.inr (Sigma.ext rfl (heq_of_eq heq)), ?_⟩
      rw [heq]; simp
  · simp only [glueToNew, reduceCtorEq] at hx

private lemma glueMap_of_glueToNew_eq_some {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    {rest : List (List (ℕ × Bool))}
    (glueMap :
      Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length × closedBall (0 : ℂ) 1 →
      Fin ((P ++ Q) :: rest).length × closedBall (0 : ℂ) 1)
    (hglue_P : ∀ (k : Fin P.length) (t : Icc (0 : ℝ) 1),
      glueMap (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨k.1, by simp⟩ t) =
        (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨k.1, by simp; omega⟩ t))
    (hglue_Q : ∀ (k : Fin Q.length) (t : Icc (0 : ℝ) 1),
      glueMap (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨k.1 + 1, by simp⟩ t) =
        (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨P.length + k.1, by simp⟩ t))
    (hglue_rest : ∀ (r : ℕ) (hr : r + 2 < ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length)
        (z : closedBall (0 : ℂ) 1),
      glueMap (⟨r + 2, hr⟩, z) =
        (⟨r + 1, by simp only [List.length_cons] at hr ⊢; omega⟩, z))
    {x : Σ i : Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length,
      Fin (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[i.1]).length}
    {u : Σ i : Fin ((P ++ Q) :: rest).length, Fin (((P ++ Q) :: rest)[i.1]).length}
    (hxu : glueToNew x = some u) (t : Icc (0 : ℝ) 1) :
    glueMap (x.1, polygonArc (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[x.1.1]).length x.2 t) =
      (u.1, polygonArc (((P ++ Q) :: rest)[u.1.1]).length u.2 t) := by
  rcases x with ⟨⟨_ | _ | r, hr⟩, m⟩
  · by_cases hm : m.1 < P.length
    · simp only [glueToNew, hm, ↓reduceDIte, Option.some.injEq] at hxu; subst hxu
      exact hglue_P ⟨m.1, hm⟩ t
    · simp only [glueToNew, hm, ↓reduceDIte, reduceCtorEq] at hxu
  · have hm2 := m.2
    simp only [List.getElem_cons_succ, List.getElem_cons_zero,
      List.length_append, List.length_singleton] at hm2
    by_cases hm : 0 < m.1
    · simp only [glueToNew, hm, ↓reduceDIte, Option.some.injEq] at hxu; subst hxu
      have h := hglue_Q ⟨m.1 - 1, by omega⟩ t
      rwa [show (⟨m.1 - 1 + 1, by simp; omega⟩ : Fin ([(a, !s)] ++ Q).length) = m from
        Fin.ext (by dsimp; omega)] at h
    · simp only [glueToNew, hm, ↓reduceDIte, reduceCtorEq] at hxu
  · simp only [glueToNew, Option.some.injEq] at hxu; subst hxu
    exact hglue_rest r hr _

private lemma glueFirstTwo_rel_fwd
    {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool} {rest : List (List (ℕ × Bool))}
    (ha : ∀ p ∈ ((P ++ Q) :: rest).flatten, p.1 ≠ a)
    (glueMap :
      Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length × closedBall (0 : ℂ) 1 →
      Fin ((P ++ Q) :: rest).length × closedBall (0 : ℂ) 1)
    (hglue_P : ∀ (k : Fin P.length) (t : Icc (0 : ℝ) 1),
      glueMap (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨k.1, by simp⟩ t) =
        (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨k.1, by simp; omega⟩ t))
    (hglue_Q : ∀ (k : Fin Q.length) (t : Icc (0 : ℝ) 1),
      glueMap (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨k.1 + 1, by simp⟩ t) =
        (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨P.length + k.1, by simp⟩ t))
    (hglue_rest : ∀ (r : ℕ) (hr : r + 2 < ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length)
        (z : closedBall (0 : ℂ) 1),
      glueMap (⟨r + 2, hr⟩, z) =
        (⟨r + 1, by simp only [List.length_cons] at hr ⊢; omega⟩, z))
    (hglue_eq : ∀ x y, glueMap x = glueMap y ↔
      x = y ∨
      ∃ t : Icc (0 : ℝ) 1,
        (x = (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨P.length, by simp⟩ t) ∧
         y = (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨0, by simp⟩ (flipUnit t))) ∨
        (x = (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨0, by simp⟩ (flipUnit t)) ∧
         y = (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨P.length, by simp⟩ t)))
    {x₁ x₂}
    (h : Relation.EqvGen (multiPolygonRel ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)) x₁ x₂) :
    Relation.EqvGen (multiPolygonRel ((P ++ Q) :: rest)) (glueMap x₁) (glueMap x₂) := by
  have hmem_flat : ∀ u : Σ i : Fin ((P ++ Q) :: rest).length, Fin (((P ++ Q) :: rest)[i.1]).length,
      ((P ++ Q) :: rest)[u.1.1][u.2.1] ∈ ((P ++ Q) :: rest).flatten := fun u ↦
    List.mem_flatten.mpr ⟨((P ++ Q) :: rest)[u.1.1], List.getElem_mem u.1.2, List.getElem_mem u.2.2⟩
  have hbA : (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[0][P.length]'(by simp)).2 ≠
      (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[1][0]'(by simp)).2 := by cases s <;> simp
  have hbA' : (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[1][0]'(by simp)).2 ≠
      (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[0][P.length]'(by simp)).2 := hbA.symm
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
  | rel _ _ hab =>
    rcases (multiPolygonRel_def _ _ _).mp hab with ⟨i, k, j, l, t, hne, hlab, rfl, rfl⟩
    have hne_s : (⟨i, k⟩ : Σ r : Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length,
        Fin (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[r.1]).length) ≠ ⟨j, l⟩ :=
      sigma_ne_iff_or.mp hne
    cases h1 : glueToNew (a := a) (s := s) ⟨i, k⟩ with
    | some u₁ =>
      obtain ⟨he1, hf1⟩ := glueToNew_eq_some h1
      have ha1 := glueMap_of_glueToNew_eq_some glueMap hglue_P hglue_Q hglue_rest h1
      cases h2 : glueToNew (a := a) (s := s) ⟨j, l⟩ with
      | some u₂ =>
        obtain ⟨he2, hf2⟩ := glueToNew_eq_some h2
        have ha2 := glueMap_of_glueToNew_eq_some glueMap hglue_P hglue_Q hglue_rest h2
        refine Relation.EqvGen.rel _ _ ((multiPolygonRel_def _ _ _).mpr
          ⟨u₁.1, u₁.2, u₂.1, u₂.2, t,
            sigma_ne_iff_or.mpr fun hu ↦ hne_s (by rw [← hf1, ← hf2, hu]),
            by rw [← he1, ← he2]; exact hlab, ha1 t, ?_⟩)
        rw [he1, he2]; split_ifs <;> exact ha2 _
      | none =>
        exact (ha _ (hmem_flat u₁) (he1.symm ▸ hlab.trans (glueToNew_eq_none h2).2)).elim
    | none =>
      cases h2 : glueToNew (a := a) (s := s) ⟨j, l⟩ with
      | some u₂ =>
        have hne_a := (glueToNew_eq_some h2).1.symm ▸ hlab.symm.trans (glueToNew_eq_none h1).2
        exact (ha _ (hmem_flat u₂) hne_a).elim
      | none =>
        have hgl : glueMap
            (i, polygonArc (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[i.1]).length k t) =
            glueMap (j, if ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[i.1][k.1].2 =
                ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[j.1][l.1].2
              then polygonArc (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[j.1]).length l t
              else polygonArc (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[j.1]).length l
                (flipUnit t)) := by
          rcases (glueToNew_eq_none h1).1 with h1' | h1' <;>
            rcases (glueToNew_eq_none h2).1 with h2' | h2'
          · exact (hne_s (h1'.trans h2'.symm)).elim
          · cases h1'; cases h2'
            simp only [hbA, ↓reduceIte]
            exact (hglue_eq _ _).mpr (Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩)
          · cases h1'; cases h2'
            simp only [hbA', ↓reduceIte]
            exact (hglue_eq _ _).mpr
              (Or.inr ⟨flipUnit t, Or.inr ⟨by rw [flipUnit_flipUnit]; rfl, rfl⟩⟩)
          · exact (hne_s (h1'.trans h2'.symm)).elim
        rw [hgl]; exact Relation.EqvGen.refl _

private lemma glueFirstTwo_rel_bwd
    {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool} {rest : List (List (ℕ × Bool))}
    (glueMap :
      Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length × closedBall (0 : ℂ) 1 →
      Fin ((P ++ Q) :: rest).length × closedBall (0 : ℂ) 1)
    (hglue_surj : Function.Surjective glueMap)
    (hglue_P : ∀ (k : Fin P.length) (t : Icc (0 : ℝ) 1),
      glueMap (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨k.1, by simp⟩ t) =
        (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨k.1, by simp; omega⟩ t))
    (hglue_Q : ∀ (k : Fin Q.length) (t : Icc (0 : ℝ) 1),
      glueMap (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨k.1 + 1, by simp⟩ t) =
        (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨P.length + k.1, by simp⟩ t))
    (hglue_rest : ∀ (r : ℕ) (hr : r + 2 < ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length)
        (z : closedBall (0 : ℂ) 1),
      glueMap (⟨r + 2, hr⟩, z) =
        (⟨r + 1, by simp only [List.length_cons] at hr ⊢; omega⟩, z))
    (hglue_eq : ∀ x y, glueMap x = glueMap y ↔
      x = y ∨
      ∃ t : Icc (0 : ℝ) 1,
        (x = (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨P.length, by simp⟩ t) ∧
         y = (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨0, by simp⟩ (flipUnit t))) ∨
        (x = (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨0, by simp⟩ (flipUnit t)) ∧
         y = (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨P.length, by simp⟩ t)))
    {x₁ x₂}
    (h : Relation.EqvGen (multiPolygonRel ((P ++ Q) :: rest)) (glueMap x₁) (glueMap x₂)) :
    Relation.EqvGen (multiPolygonRel ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)) x₁ x₂ := by
  have hbA : (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[0][P.length]'(by simp)).2 ≠
      (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[1][0]'(by simp)).2 := by cases s <;> simp
  have hfib : ∀ x y, glueMap x = glueMap y →
      Relation.EqvGen (multiPolygonRel ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)) x y := by
    intro x y hxy
    rcases (hglue_eq x y).mp hxy with rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ ((multiPolygonRel_def _ _ _).mpr
        ⟨⟨0, by simp⟩, ⟨P.length, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, t,
          Or.inl (by simp), by simp, rfl, by simp only [hbA, ↓reduceIte]; rfl⟩)
    · exact (Relation.EqvGen.rel _ _ ((multiPolygonRel_def _ _ _).mpr
        ⟨⟨0, by simp⟩, ⟨P.length, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, t,
          Or.inl (by simp), by simp, rfl, by simp only [hbA, ↓reduceIte]; rfl⟩)).symm
  have hgen : ∀ u₁ u₂, Relation.EqvGen (multiPolygonRel ((P ++ Q) :: rest)) u₁ u₂ →
      ∀ y₁ y₂, glueMap y₁ = u₁ → glueMap y₂ = u₂ →
        Relation.EqvGen (multiPolygonRel ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)) y₁ y₂ := by
    intro u₁ u₂ hu
    induction hu with
    | refl _ => intro y₁ y₂ h1 h2; exact hfib y₁ y₂ (h1.trans h2.symm)
    | symm _ _ _ ih => intro y₁ y₂ h1 h2; exact (ih y₂ y₁ h2 h1).symm
    | trans _ u₂ _ _ _ ih1 ih2 =>
      intro y₁ y₃ h1 h3
      obtain ⟨y₂, hy₂⟩ := hglue_surj u₂
      exact (ih1 y₁ y₂ h1 hy₂).trans _ _ _ (ih2 y₂ y₃ hy₂ h3)
    | rel _ _ huv =>
      intro y₁ y₂ h1 h2
      rcases (multiPolygonRel_def _ _ _).mp huv with ⟨i, k, j, l, t, hne, hlab, rfl, rfl⟩
      let u₁ : Σ r : Fin ((P ++ Q) :: rest).length, Fin (((P ++ Q) :: rest)[r.1]).length := ⟨i, k⟩
      let u₂ : Σ r : Fin ((P ++ Q) :: rest).length, Fin (((P ++ Q) :: rest)[r.1]).length := ⟨j, l⟩
      have hne_u : u₁ ≠ u₂ := sigma_ne_iff_or.mp hne
      let f₁ := glueFromNew (a := a) (s := s) u₁
      let f₂ := glueFromNew (a := a) (s := s) u₂
      have hf1_eq := (glueToNew_eq_some (glueToNew_glueFromNew (a := a) (s := s) u₁)).1
      have hf2_eq := (glueToNew_eq_some (glueToNew_glueFromNew (a := a) (s := s) u₂)).1
      have ha1_fn := glueMap_of_glueToNew_eq_some glueMap hglue_P hglue_Q hglue_rest
        (glueToNew_glueFromNew (a := a) (s := s) u₁)
      have ha2_fn := glueMap_of_glueToNew_eq_some glueMap hglue_P hglue_Q hglue_rest
        (glueToNew_glueFromNew (a := a) (s := s) u₂)
      let a₁ := (f₁.1, polygonArc (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[f₁.1.1]).length
        f₁.2 t)
      let a₂ := (f₂.1,
        if ((P ++ Q) :: rest)[i.1][k.1].2 = ((P ++ Q) :: rest)[j.1][l.1].2
        then polygonArc (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[f₂.1.1]).length f₂.2 t
        else polygonArc (((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)[f₂.1.1]).length f₂.2
          (flipUnit t))
      have ha1 : glueMap a₁ = (i, polygonArc (((P ++ Q) :: rest)[i.1]).length k t) := ha1_fn t
      have ha2 : glueMap a₂ = (j,
          if ((P ++ Q) :: rest)[i.1][k.1].2 = ((P ++ Q) :: rest)[j.1][l.1].2
          then polygonArc (((P ++ Q) :: rest)[j.1]).length l t
          else polygonArc (((P ++ Q) :: rest)[j.1]).length l (flipUnit t)) := by
        dsimp only [a₂]; split_ifs <;> exact ha2_fn _
      have hrel :
          Relation.EqvGen (multiPolygonRel ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)) a₁ a₂ :=
        Relation.EqvGen.rel _ _ ((multiPolygonRel_def _ _ _).mpr
          ⟨f₁.1, f₁.2, f₂.1, f₂.2, t,
            sigma_ne_iff_or.mpr fun hf ↦ hne_u (by
              have := congrArg (glueToNew (a := a) (s := s)) hf
              rw [glueToNew_glueFromNew, glueToNew_glueFromNew] at this
              exact Option.some.inj this),
            by rw [hf1_eq, hf2_eq]; exact hlab, rfl,
            by dsimp only [a₂]; rw [hf1_eq, hf2_eq]⟩)
      exact ((hfib y₁ a₁ (h1.trans ha1.symm)).trans _ _ _ hrel).trans _ _ _
        (hfib a₂ y₂ (ha2.trans h2.symm))
  exact hgen _ _ h x₁ x₂ rfl rfl

private noncomputable def multiPolygonGlueFirstTwoHomeomorphAux
    {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool} {rest : List (List (ℕ × Bool))}
    (ha : ∀ p ∈ ((P ++ Q) :: rest).flatten, p.1 ≠ a)
    (glueMap :
      Fin ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length × closedBall (0 : ℂ) 1 →
      Fin ((P ++ Q) :: rest).length × closedBall (0 : ℂ) 1)
    (hglue_cont : Continuous glueMap)
    (hglue_surj : Function.Surjective glueMap)
    (hglue_P : ∀ (k : Fin P.length) (t : Icc (0 : ℝ) 1),
      glueMap (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨k.1, by simp⟩ t) =
        (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨k.1, by simp; omega⟩ t))
    (hglue_Q : ∀ (k : Fin Q.length) (t : Icc (0 : ℝ) 1),
      glueMap (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨k.1 + 1, by simp⟩ t) =
        (⟨0, by simp⟩, polygonArc (P ++ Q).length ⟨P.length + k.1, by simp⟩ t))
    (hglue_rest : ∀ (r : ℕ) (hr : r + 2 < ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest).length)
        (z : closedBall (0 : ℂ) 1),
      glueMap (⟨r + 2, hr⟩, z) =
        (⟨r + 1, by simp only [List.length_cons] at hr ⊢; omega⟩, z))
    (hglue_eq : ∀ x y, glueMap x = glueMap y ↔
      x = y ∨
      ∃ t : Icc (0 : ℝ) 1,
        (x = (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨P.length, by simp⟩ t) ∧
         y = (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨0, by simp⟩ (flipUnit t))) ∨
        (x = (⟨1, by simp⟩, polygonArc ([(a, !s)] ++ Q).length ⟨0, by simp⟩ (flipUnit t)) ∧
         y = (⟨0, by simp⟩, polygonArc (P ++ [(a, s)]).length ⟨P.length, by simp⟩ t))) :
    MultiPolygonQuotient ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest) ≃ₜ
      MultiPolygonQuotient ((P ++ Q) :: rest) := by
  have hD : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hglue_quot : IsQuotientMap glueMap :=
    IsQuotientMap.of_surjective_continuous hglue_surj hglue_cont
  refine homeomorphOfQuotientMaps
    (isQuotientMap_multiPolygonQuotientMk ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest))
    ((isQuotientMap_multiPolygonQuotientMk ((P ++ Q) :: rest)).comp hglue_quot) fun x₁ x₂ ↦ ?_
  rw [multiPolygonQuotientMk_eq_iff, Function.comp_apply, Function.comp_apply,
    multiPolygonQuotientMk_eq_iff]
  exact ⟨glueFirstTwo_rel_fwd ha glueMap hglue_P hglue_Q hglue_rest hglue_eq,
    glueFirstTwo_rel_bwd glueMap hglue_surj hglue_P hglue_Q hglue_rest hglue_eq⟩

private noncomputable def multiPolygonGlueFirstTwoHomeomorph
    {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool} {rest : List (List (ℕ × Bool))}
    (hP : P ≠ []) (hQ : Q ≠ [])
    (ha : ∀ p ∈ ((P ++ Q) :: rest).flatten, p.1 ≠ a) :
    MultiPolygonQuotient ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest) ≃ₜ
      MultiPolygonQuotient ((P ++ Q) :: rest) :=
  let hgm := exists_glueFirstTwo_map (a := a) (s := s) (rest := rest) hP hQ
  multiPolygonGlueFirstTwoHomeomorphAux ha hgm.choose hgm.choose_spec.1 hgm.choose_spec.2.1
    hgm.choose_spec.2.2.1 hgm.choose_spec.2.2.2.1 hgm.choose_spec.2.2.2.2.1
    hgm.choose_spec.2.2.2.2.2

private lemma isMultiSurfaceWords_glueFirstTwo
    {P Q : List (ℕ × Bool)} {a : ℕ} {s : Bool} {rest : List (List (ℕ × Bool))}
    (ha : ∀ p ∈ ((P ++ Q) :: rest).flatten, p.1 ≠ a)
    (hws : IsMultiSurfaceWords ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest)) :
    IsMultiSurfaceWords ((P ++ Q) :: rest) := by
  let ws := (P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest
  let ws' := (P ++ Q) :: rest
  obtain ⟨hlen, hcnt, hconn⟩ := (isMultiSurfaceWords_def _).mp hws
  have hP1 : 1 ≤ P.length := by
    have := hlen (P ++ [(a, s)]) (List.mem_cons_self ..); simp at this; omega
  have hQ1 : 1 ≤ Q.length := by
    have := hlen ([(a, !s)] ++ Q) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp at this; omega
  refine (isMultiSurfaceWords_def _).mpr ⟨fun w hw ↦ ?_, fun x ↦ ?_, fun i j ↦ ?_⟩
  · rcases List.mem_cons.mp hw with rfl | hrest
    · simp only [List.length_append]; omega
    · exact hlen w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
  · by_cases hxa : x = a
    · subst hxa; left; exact labelCount_eq_zero_iff.mpr ha
    · have hx := hcnt x
      have hc1 : ([(a, s)] : List (ℕ × Bool)).count (x, true) +
          ([(a, s)] : List (ℕ × Bool)).count (x, false) = 0 := by
        rw [labelCount_eq_zero_iff]; simp [Ne.symm hxa]
      have hc2 : ([(a, !s)] : List (ℕ × Bool)).count (x, true) +
          ([(a, !s)] : List (ℕ × Bool)).count (x, false) = 0 := by
        rw [labelCount_eq_zero_iff]; simp [Ne.symm hxa]
      simp only [List.flatten_cons, labelCount_append_m, hc1, hc2] at hx ⊢; omega
  · let col : Fin ws.length → Fin ws'.length
      | ⟨0, _⟩ => ⟨0, by simp [ws']⟩
      | ⟨1, _⟩ => ⟨0, by simp [ws']⟩
      | ⟨r + 2, hr⟩ => ⟨r + 1, by simp only [ws, ws', List.length_cons] at hr ⊢; omega⟩
    have hcol_surj : Function.Surjective col := fun u ↦ by
      rcases u with ⟨_ | r, hr⟩
      · exact ⟨⟨0, by simp [ws]⟩, rfl⟩
      · exact ⟨⟨r + 2, by simp only [ws, ws', List.length_cons] at hr ⊢; omega⟩, rfl⟩
    have hmem_col : ∀ (r : Fin ws.length) (p : ℕ × Bool), p ∈ ws[r.1] → p.1 ≠ a →
        p ∈ ws'[(col r).1] := by
      rintro ⟨_ | _ | r, hr⟩ p hp hpa
      · simp only [ws, List.getElem_cons_zero, List.mem_append, List.mem_singleton] at hp
        rcases hp with hP | rfl
        · exact List.mem_append_left Q hP
        · exact (hpa rfl).elim
      · simp only [ws, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_append,
          List.mem_singleton] at hp
        rcases hp with rfl | hQ
        · exact (hpa rfl).elim
        · exact List.mem_append_right P hQ
      · exact hp
    have hwalk : ∀ u v : Fin ws.length, Relation.ReflTransGen (multiPolygonAdj ws) u v →
        Relation.ReflTransGen (multiPolygonAdj ws') (col u) (col v) := by
      intro u v huv; induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        rcases (multiPolygonAdj_def _ _ _).mp hbc with ⟨p, hp, q, hq, heq⟩
        by_cases hpa : p.1 = a
        · have hqa : q.1 = a := heq.symm.trans hpa
          have h01 : ∀ (r : Fin ws.length) (m : ℕ × Bool), m ∈ ws[r.1] → m.1 = a →
              col r = ⟨0, by simp [ws']⟩ := by
            rintro ⟨_ | _ | n, hn⟩ m hm hma
            · rfl
            · rfl
            · exfalso
              have hn' : n < rest.length := by simp only [ws, List.length_cons] at hn; omega
              have hmem : m ∈ ws'.flatten := List.mem_flatten.mpr
                ⟨rest[n], List.mem_cons_of_mem _ (List.getElem_mem hn'), hm⟩
              exact ha m hmem hma
          have hcol_eq : col b = col c := (h01 b p hp hpa).trans (h01 c q hq hqa).symm
          rw [← hcol_eq]; exact ih
        · exact ih.tail ((multiPolygonAdj_def _ _ _).mpr
            ⟨p, hmem_col b p hp hpa, q, hmem_col c q hq (heq ▸ hpa), heq⟩)
    obtain ⟨u, rfl⟩ := hcol_surj i
    obtain ⟨v, rfl⟩ := hcol_surj j
    exact hwalk u v (hconn u v)

/-! ### 3. Main Reduction Theorem: Multi-Polygon to Single Surface Polygon -/

private lemma exists_distinct_adj {ws : List (List (ℕ × Bool))} (h2 : 2 ≤ ws.length)
    (hconn : ∀ i j : Fin ws.length, Relation.ReflTransGen (multiPolygonAdj ws) i j) :
    ∃ i j : Fin ws.length, i ≠ j ∧ multiPolygonAdj ws i j := by
  let i₀ : Fin ws.length := ⟨0, by omega⟩
  let j₀ : Fin ws.length := ⟨1, by omega⟩
  have hne : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have hstep : ∀ a b : Fin ws.length, Relation.ReflTransGen (multiPolygonAdj ws) a b →
      a ≠ b → ∃ u v : Fin ws.length, u ≠ v ∧ multiPolygonAdj ws u v := by
    intro a b hab; induction hab with
    | refl => intro h; exact (h rfl).elim
    | @tail b c _ hbc ih =>
      intro hac
      by_cases hbc_eq : b = c
      · exact ih (hbc_eq ▸ hac)
      · exact ⟨b, c, hbc_eq, hbc⟩
  exact hstep i₀ j₀ (hconn i₀ j₀) hne

private lemma exists_permute_front_two (ws : List (List (ℕ × Bool)))
    {i₀ j₀ : Fin ws.length} (hne : i₀ ≠ j₀) :
    ∃ (w₁ w₂ : List (ℕ × Bool)) (rest : List (List (ℕ × Bool)))
      (σ : Fin ws.length ≃ Fin (w₁ :: w₂ :: rest).length),
      (∀ i : Fin ws.length, (w₁ :: w₂ :: rest)[(σ i).1] = ws[i.1]) ∧
      w₁ = ws[i₀.1] ∧ w₂ = ws[j₀.1] := by
  have h2 : 2 ≤ ws.length := by
    have hi := i₀.2; have hj := j₀.2; have : i₀.1 ≠ j₀.1 := fun h ↦ hne (Fin.ext h); omega
  let f0 : Fin ws.length := ⟨0, by omega⟩
  let f1 : Fin ws.length := ⟨1, by omega⟩
  let τ₁ : Equiv.Perm (Fin ws.length) := Equiv.swap i₀ f0
  let j₁ : Fin ws.length := τ₁ j₀
  have hj1_ne : j₁ ≠ f0 := fun h ↦ hne (τ₁.injective (by simp [j₁, τ₁, h]))
  let τ₂ : Equiv.Perm (Fin ws.length) := Equiv.swap j₁ f1
  let τ : Equiv.Perm (Fin ws.length) := τ₁.trans τ₂
  let ws' : List (List (ℕ × Bool)) := List.ofFn fun k : Fin ws.length ↦ ws[(τ.symm k).1]
  have hlen' : ws'.length = ws.length := List.length_ofFn
  have hcons : ∃ w₁ w₂ rest, ws' = w₁ :: w₂ :: rest := by
    cases h1 : ws' with
    | nil => exfalso; rw [h1] at hlen'; simp at hlen'; omega
    | cons a t =>
      cases h2' : t with
      | nil => exfalso; rw [h1, h2'] at hlen'; simp at hlen'; omega
      | cons b r => exact ⟨a, b, r, rfl⟩
  obtain ⟨w₁, w₂, rest, hws'⟩ := hcons
  have hlen_eq : ws.length = (w₁ :: w₂ :: rest).length := by rw [← hws', hlen']
  let σ : Fin ws.length ≃ Fin (w₁ :: w₂ :: rest).length := τ.trans (finCongr hlen_eq)
  have hget : ∀ k : Fin ws.length, (w₁ :: w₂ :: rest)[k.1]'(hlen_eq ▸ k.2) = ws[(τ.symm k).1] := by
    intro k
    have hk' : k.1 < ws'.length := hlen'.symm ▸ k.2
    have h1 : ws'[k.1]'hk' = ws[(τ.symm k).1] := List.getElem_ofFn hk'
    generalize_proofs hpf; revert hpf; rw [← hws']; intro _; exact h1
  refine ⟨w₁, w₂, rest, σ, fun i ↦ ?_, ?_, ?_⟩
  · have := hget (τ i); simpa [σ] using this
  · have h0 := hget f0
    have hτ0 : τ.symm f0 = i₀ := by
      rw [Equiv.symm_apply_eq]
      have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
      have h1 : τ₁ i₀ = f0 := Equiv.swap_apply_left _ _
      simp [τ, τ₂, h1, Equiv.swap_apply_of_ne_of_ne hj1_ne.symm hf01]
    simpa [f0, hτ0] using h0
  · have h1 := hget f1
    have hτ1 : τ.symm f1 = j₀ := by
      rw [Equiv.symm_apply_eq]
      simp [τ, τ₂, j₁]
    simpa [f1, hτ1] using h1

private lemma split_mem_pair {w : List (ℕ × Bool)} {p : ℕ × Bool} (hp : p ∈ w) :
    ∃ u₁ u₂ : List (ℕ × Bool), w = u₁ ++ [p] ++ u₂ := by
  obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hp
  exact ⟨u₁, u₂, by simp⟩

private lemma exists_swap_first_two (A B : List (ℕ × Bool)) (r : List (List (ℕ × Bool))) :
    ∃ τ : Fin (A :: B :: r).length ≃ Fin (B :: A :: r).length,
      ∀ idx : Fin (A :: B :: r).length, (B :: A :: r)[(τ idx).1] = (A :: B :: r)[idx.1] := by
  let e0 : Fin (A :: B :: r).length := ⟨0, by simp⟩
  let e1 : Fin (A :: B :: r).length := ⟨1, by simp⟩
  refine ⟨Equiv.swap e0 e1, fun idx ↦ ?_⟩
  rcases idx with ⟨_ | _ | n, hn⟩
  · have h : (Equiv.swap e0 e1) ⟨0, hn⟩ = e1 := Equiv.swap_apply_left e0 e1
    simp only [h]; rfl
  · have h : (Equiv.swap e0 e1) ⟨1, hn⟩ = e0 := Equiv.swap_apply_right e0 e1
    simp only [h]; rfl
  · have hne0 : (⟨n + 2, hn⟩ : Fin (A :: B :: r).length) ≠ e0 := by simp [e0, Fin.ext_iff]
    have hne1 : (⟨n + 2, hn⟩ : Fin (A :: B :: r).length) ≠ e1 := by simp [e1, Fin.ext_iff]
    have h : (Equiv.swap e0 e1) ⟨n + 2, hn⟩ = ⟨n + 2, hn⟩ :=
      Equiv.swap_apply_of_ne_of_ne hne0 hne1
    simp only [h]; rfl

/-- **Multi-polygon reduction theorem**: every nonempty connected multi-polygon surface-word system
`ws` (`IsMultiSurfaceWords ws`) has a quotient `MultiPolygonQuotient ws` homeomorphic to a single
closed polygonal surface quotient `PolygonQuotient w` with `IsSurfaceWord w`. -/
theorem multiPolygonQuotient_homeomorph_polygonQuotient {ws : List (List (ℕ × Bool))}
    (hne : ws ≠ []) (hws : IsMultiSurfaceWords ws) :
    ∃ w : List (ℕ × Bool), IsSurfaceWord w ∧
      Nonempty (MultiPolygonQuotient ws ≃ₜ PolygonQuotient w) := by
  have hind : ∀ n : ℕ, ∀ L : List (List (ℕ × Bool)), L.length = n → L ≠ [] →
      IsMultiSurfaceWords L →
      ∃ w : List (ℕ × Bool), IsSurfaceWord w ∧
        Nonempty (MultiPolygonQuotient L ≃ₜ PolygonQuotient w) := by
    intro n
    induction n with
    | zero => intro L hlen hL _; exact (hL (List.eq_nil_of_length_eq_zero hlen)).elim
    | succ m ih =>
      intro L hlen hL hLs
      cases m with
      | zero =>
        match L with
        | [] => exact (hL rfl).elim
        | [w] =>
          rw [isMultiSurfaceWords_singleton] at hLs
          refine ⟨w, (isSurfaceWord_def w).mpr ⟨fun hw0 ↦ by subst hw0; simp at hLs, hLs.2⟩,
            ⟨multiPolygonSingletonHomeomorph w⟩⟩
        | _ :: _ :: _ => simp at hlen
      | succ k =>
        have h2 : 2 ≤ L.length := by omega
        obtain ⟨i₀, j₀, hij, hadj⟩ :=
          exists_distinct_adj h2 ((isMultiSurfaceWords_def L).mp hLs).2.2
        obtain ⟨p, hp, q, hq, hlab⟩ := (multiPolygonAdj_def L i₀ j₀).mp hadj
        obtain ⟨w₁, w₂, rest, σ, hσ, hw₁, hw₂⟩ := exists_permute_front_two L hij
        let ePerm := multiPolygonPermuteHomeomorph σ hσ
        have hL₁ : IsMultiSurfaceWords (w₁ :: w₂ :: rest) :=
          isMultiSurfaceWords_permute σ hσ hLs
        have hp1 : p ∈ w₁ := hw₁ ▸ hp
        have hq2 : q ∈ w₂ := hw₂ ▸ hq
        let a : ℕ := p.1
        obtain ⟨u₁, u₂, hw₁_eq⟩ := split_mem_pair hp1
        obtain ⟨v₁, v₂, hw₂_eq⟩ := split_mem_pair hq2
        let P : List (ℕ × Bool) := u₂ ++ u₁
        let s : Bool := p.2
        have hw₁_rot : w₁ = (u₁ ++ [(a, s)]) ++ u₂ := hw₁_eq
        have hw₁_rot' : u₂ ++ (u₁ ++ [(a, s)]) = P ++ [(a, s)] := by
          simp [P, List.append_assoc]
        let eRot1 : MultiPolygonQuotient (w₁ :: w₂ :: rest) ≃ₜ
            MultiPolygonQuotient ((P ++ [(a, s)]) :: w₂ :: rest) := by
          rw [hw₁_rot, ← hw₁_rot']
          exact multiPolygonRotateHeadHomeomorph (u₁ ++ [(a, s)]) u₂ (w₂ :: rest)
        have hL₂ : IsMultiSurfaceWords ((P ++ [(a, s)]) :: w₂ :: rest) := by
          rw [← hw₁_rot']
          exact isMultiSurfaceWords_rotateHead (u₁ ++ [(a, s)]) u₂ (w₂ :: rest) (hw₁_rot ▸ hL₁)
        obtain ⟨τ_fwd, hτ_fwd⟩ := exists_swap_first_two (P ++ [(a, s)]) w₂ rest
        let eSw1 := multiPolygonPermuteHomeomorph τ_fwd hτ_fwd
        have hL₃ : IsMultiSurfaceWords (w₂ :: (P ++ [(a, s)]) :: rest) :=
          isMultiSurfaceWords_permute τ_fwd hτ_fwd hL₂
        have hq_eq : q = (a, q.2) := Prod.ext hlab.symm rfl
        have hnorm2 : ∃ Q : List (ℕ × Bool),
            Nonempty (MultiPolygonQuotient (w₂ :: (P ++ [(a, s)]) :: rest) ≃ₜ
              MultiPolygonQuotient (([(a, !s)] ++ Q) :: (P ++ [(a, s)]) :: rest)) ∧
            IsMultiSurfaceWords (([(a, !s)] ++ Q) :: (P ++ [(a, s)]) :: rest) := by
          by_cases hsign : q.2 = s
          · let Q₀ : List (ℕ × Bool) := v₂ ++ v₁
            have hw₂_rot : w₂ = (v₁ ++ [(a, s)]) ++ v₂ := by rw [hw₂_eq, hq_eq, hsign]
            have hw₂_rot' : v₂ ++ (v₁ ++ [(a, s)]) = Q₀ ++ [(a, s)] := by
              simp [Q₀, List.append_assoc]
            have eR2 : MultiPolygonQuotient (w₂ :: (P ++ [(a, s)]) :: rest) ≃ₜ
                MultiPolygonQuotient ((Q₀ ++ [(a, s)]) :: (P ++ [(a, s)]) :: rest) := by
              rw [hw₂_rot, ← hw₂_rot']
              exact multiPolygonRotateHeadHomeomorph (v₁ ++ [(a, s)]) v₂ ((P ++ [(a, s)]) :: rest)
            have hL₃' : IsMultiSurfaceWords ((Q₀ ++ [(a, s)]) :: (P ++ [(a, s)]) :: rest) := by
              rw [← hw₂_rot']
              exact isMultiSurfaceWords_rotateHead (v₁ ++ [(a, s)]) v₂ _ (hw₂_rot ▸ hL₃)
            have hinv_eq : invertWord (Q₀ ++ [(a, s)]) = [(a, !s)] ++ invertWord Q₀ := by
              simp [invertWord_def]
            have eI2 : MultiPolygonQuotient ((Q₀ ++ [(a, s)]) :: (P ++ [(a, s)]) :: rest) ≃ₜ
                MultiPolygonQuotient (([(a, !s)] ++ invertWord Q₀) :: (P ++ [(a, s)]) :: rest) := by
              rw [← hinv_eq]
              exact multiPolygonInvertHeadHomeomorph (Q₀ ++ [(a, s)]) ((P ++ [(a, s)]) :: rest)
            have hL₃'' : IsMultiSurfaceWords
                (([(a, !s)] ++ invertWord Q₀) :: (P ++ [(a, s)]) :: rest) := by
              rw [← hinv_eq]
              exact isMultiSurfaceWords_invertHead (Q₀ ++ [(a, s)]) _ hL₃'
            exact ⟨invertWord Q₀, ⟨eR2.trans eI2⟩, hL₃''⟩
          · have hq_neg : q.2 = !s := by
              cases h1 : q.2 <;> cases h2 : s <;> simp [h1, h2] at hsign ⊢
            let Q : List (ℕ × Bool) := v₂ ++ v₁
            have hw₂_rot : w₂ = v₁ ++ ([(a, !s)] ++ v₂) := by
              rw [hw₂_eq, hq_eq, hq_neg, List.append_assoc]
            have hw₂_rot' : ([(a, !s)] ++ v₂) ++ v₁ = [(a, !s)] ++ Q :=
              List.append_assoc [(a, !s)] v₂ v₁
            have eR2 : MultiPolygonQuotient (w₂ :: (P ++ [(a, s)]) :: rest) ≃ₜ
                MultiPolygonQuotient (([(a, !s)] ++ Q) :: (P ++ [(a, s)]) :: rest) := by
              rw [hw₂_rot, ← hw₂_rot']
              exact multiPolygonRotateHeadHomeomorph v₁ ([(a, !s)] ++ v₂) ((P ++ [(a, s)]) :: rest)
            have hL₃' : IsMultiSurfaceWords (([(a, !s)] ++ Q) :: (P ++ [(a, s)]) :: rest) := by
              rw [← hw₂_rot']
              exact isMultiSurfaceWords_rotateHead v₁ ([(a, !s)] ++ v₂) _ (hw₂_rot ▸ hL₃)
            exact ⟨Q, ⟨eR2⟩, hL₃'⟩
        obtain ⟨Q, ⟨eNorm2⟩, hL₄⟩ := hnorm2
        obtain ⟨τ_bwd, hτ_bwd⟩ := exists_swap_first_two ([(a, !s)] ++ Q) (P ++ [(a, s)]) rest
        let eSw2 := multiPolygonPermuteHomeomorph τ_bwd hτ_bwd
        have hL₅ : IsMultiSurfaceWords ((P ++ [(a, s)]) :: ([(a, !s)] ++ Q) :: rest) :=
          isMultiSurfaceWords_permute τ_bwd hτ_bwd hL₄
        have hL₅' := (isMultiSurfaceWords_def _).mp hL₅
        have hP_ne : P ≠ [] := fun h0 ↦ by
          have := hL₅'.1 (P ++ [(a, s)]) (List.mem_cons_self ..); simp [h0] at this
        have hQ_ne : Q ≠ [] := fun h0 ↦ by
          have := hL₅'.1 ([(a, !s)] ++ Q) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          simp [h0] at this
        have ha_fresh : ∀ r ∈ ((P ++ Q) :: rest).flatten, r.1 ≠ a := by
          rw [← labelCount_eq_zero_iff]
          have hca := hL₅'.2.1 a
          have h1 : ([(a, s)] : List (ℕ × Bool)).count (a, true) +
              ([(a, s)] : List (ℕ × Bool)).count (a, false) = 1 := by cases s <;> simp
          have h2 : ([(a, !s)] : List (ℕ × Bool)).count (a, true) +
              ([(a, !s)] : List (ℕ × Bool)).count (a, false) = 1 := by cases s <;> simp
          simp only [List.flatten_cons, labelCount_append_m, h1, h2] at hca ⊢; omega
        let eGlue := multiPolygonGlueFirstTwoHomeomorph (s := s) (rest := rest)
          hP_ne hQ_ne ha_fresh
        have hL₆ : IsMultiSurfaceWords ((P ++ Q) :: rest) :=
          isMultiSurfaceWords_glueFirstTwo ha_fresh hL₅
        have hlen_next : ((P ++ Q) :: rest).length = k + 1 := by
          have hEq : (w₁ :: w₂ :: rest).length = L.length := by
            have := Fintype.card_congr σ; simpa using this.symm
          simp only [List.length_cons] at hEq ⊢; omega
        obtain ⟨w, hw, ⟨eIH⟩⟩ := ih ((P ++ Q) :: rest) hlen_next (by simp) hL₆
        exact ⟨w, hw, ⟨((((ePerm.trans eRot1).trans eSw1).trans eNorm2).trans eSw2).trans
          (eGlue.trans eIH)⟩⟩
  exact hind ws.length ws rfl hne hws

end Homeomorph.MappingClassGroup
