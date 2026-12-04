module

public import PaperLib.Topology.SurfaceMappingClass.PolygonDisk

/-!
# Cut-and-Paste Surgery Homeomorphisms for Polygonal Surface Quotients

This module constructs the three geometric cut-and-paste operations on closed polygonal surface
quotients `PolygonQuotient w`:

- `Homeomorph.MappingClassGroup.polygonQuotient_cancel_pair`: adjacent inverse-pair cancellation
  `A ++ [(a, s), (a, !s)] ≃ₜ A` when `A ≠ []` and `a` does not occur in `A`.
- `Homeomorph.MappingClassGroup.polygonQuotient_cutPaste_untwisted`: untwisted cut-and-paste along
  opposite-orientation edges.
- `Homeomorph.MappingClassGroup.polygonQuotient_cutPaste_twisted`: twisted cut-and-paste along
  same-orientation edges.

All three homeomorphisms are realized via explicit continuous quotient maps of the closed unit disk
`closedBall (0 : ℂ) 1` (half-disk gluing `glueHalfDisks`, disk squaring `foldDisk`, and two-disk
quotients `TwoDiskQuotient`), with zero extra axioms.
-/

public section

open Metric Set Topology

namespace Homeomorph.MappingClassGroup

/-! ### 1. Half-Disk Gluing (`glueHalfDisks`) and Disk Folding (`foldDisk`) -/

private lemma disk_sq_le_one' (z : closedBall (0 : ℂ) 1) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
  have h := mem_closedBall_zero_iff.mp z.2
  rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply] at h; linarith

private lemma disk_abs_im_le_sqrt' (z : closedBall (0 : ℂ) 1) :
    |(z : ℂ).im| ≤ Real.sqrt (1 - (z : ℂ).re ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [disk_sq_le_one' z])

private noncomputable def diskToUpper (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨⟨(z : ℂ).re, ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2⟩, by
    have hre : 0 ≤ 1 - (z : ℂ).re ^ 2 := by linarith [disk_sq_le_one' z, sq_nonneg (z : ℂ).im]
    have hbd := abs_le.mp (disk_abs_im_le_sqrt' z)
    have h0 : 0 ≤ ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2 := by linarith
    have hle : ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2 ≤
        Real.sqrt (1 - (z : ℂ).re ^ 2) := by linarith
    have hsq : (((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2) ^ 2 ≤ 1 - (z : ℂ).re ^ 2 := by
      have : (((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2) ^ 2 ≤
          (Real.sqrt (1 - (z : ℂ).re ^ 2)) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt hre] at this
    rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
    dsimp only; linarith⟩

private lemma continuous_diskToUpper : Continuous diskToUpper := by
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

private lemma diskToUpper_im_nonneg (z : closedBall (0 : ℂ) 1) :
    0 ≤ ((diskToUpper z : closedBall (0 : ℂ) 1) : ℂ).im := by
  change 0 ≤ ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2
  linarith [(abs_le.mp (disk_abs_im_le_sqrt' z)).1]

private lemma diskToUpper_injective : Function.Injective diskToUpper := by
  intro z₁ z₂ h
  have hre := congrArg (fun u : closedBall (0 : ℂ) 1 ↦ (u : ℂ).re) h
  have him := congrArg (fun u : closedBall (0 : ℂ) 1 ↦ (u : ℂ).im) h
  change (z₁ : ℂ).re = (z₂ : ℂ).re at hre
  change ((z₁ : ℂ).im + Real.sqrt (1 - (z₁ : ℂ).re ^ 2)) / 2 =
      ((z₂ : ℂ).im + Real.sqrt (1 - (z₂ : ℂ).re ^ 2)) / 2 at him
  rw [hre] at him; exact Subtype.ext (Complex.ext hre (by linarith))

private lemma diskToUpper_mem_range_iff (w : closedBall (0 : ℂ) 1) :
    (∃ z, diskToUpper z = w) ↔ 0 ≤ (w : ℂ).im := by
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ diskToUpper_im_nonneg z, fun hw0 ↦ ?_⟩
  let y : ℝ := 2 * (w : ℂ).im - Real.sqrt (1 - (w : ℂ).re ^ 2)
  have hre : 0 ≤ 1 - (w : ℂ).re ^ 2 := by linarith [disk_sq_le_one' w, sq_nonneg (w : ℂ).im]
  have hwle : (w : ℂ).im ≤ Real.sqrt (1 - (w : ℂ).re ^ 2) := (abs_le.mp (disk_abs_im_le_sqrt' w)).2
  have hy_sq : y ^ 2 ≤ 1 - (w : ℂ).re ^ 2 := by
    have : y ^ 2 ≤ (Real.sqrt (1 - (w : ℂ).re ^ 2)) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hre] at this
  refine ⟨⟨⟨(w : ℂ).re, y⟩, by
    rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
    dsimp only; linarith⟩, Subtype.ext (Complex.ext rfl (by dsimp only [diskToUpper, y]; ring))⟩

private lemma diskToUpper_upper_circle {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    diskToUpper (polygonCirclePt θ) = polygonCirclePt θ := by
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

private lemma diskToUpper_lower_circle {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ ≤ 1) :
    (diskToUpper (polygonCirclePt θ) : ℂ) = ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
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

private lemma diskToUpper_im_eq_zero_iff (z : closedBall (0 : ℂ) 1) :
    ((diskToUpper z : closedBall (0 : ℂ) 1) : ℂ).im = 0 ↔
      ∃ t : Icc (0 : ℝ) 1, z = polygonCirclePt (1 / 2 + t.1 / 2) ∧
        (diskToUpper z : ℂ) = ((Real.cos (Real.pi * (1 + t.1)) : ℝ) : ℂ) := by
  constructor
  · intro him0
    have hy : (z : ℂ).im = -Real.sqrt (1 - (z : ℂ).re ^ 2) := by
      change ((z : ℂ).im + Real.sqrt (1 - (z : ℂ).re ^ 2)) / 2 = 0 at him0; linarith
    have hx_bd : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
      constructor <;> nlinarith [disk_sq_le_one' z, sq_nonneg (z : ℂ).im]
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
    rw [hz, diskToUpper_lower_circle (by linarith) (by linarith)]
    congr 2; ring
  · rintro ⟨t, rfl, hval⟩; rw [hval, Complex.ofReal_im]

private noncomputable def negDisk : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨-(z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp z.2⟩
  invFun z := ⟨-(z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp z.2⟩
  left_inv z := Subtype.ext (neg_neg _)
  right_inv z := Subtype.ext (neg_neg _)
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.neg)
    fun z ↦ by
      simp only [Pi.neg_apply, mem_closedBall_zero_iff, norm_neg]
      exact mem_closedBall_zero_iff.mp z.2
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.neg) fun z ↦ by
    simp only [Pi.neg_apply, mem_closedBall_zero_iff, norm_neg]
    exact mem_closedBall_zero_iff.mp z.2

private lemma negDisk_circlePt (θ : ℝ) :
    negDisk (polygonCirclePt θ) = polygonCirclePt (θ + 1 / 2) := by
  apply Subtype.ext
  rw [show (negDisk (polygonCirclePt θ) : ℂ) = -(polygonCirclePt θ : ℂ) from rfl,
    polygonCirclePt_val, polygonCirclePt_val,
    show (↑(2 * Real.pi * (θ + 1 / 2)) * Complex.I : ℂ) =
      ↑(2 * Real.pi * θ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

private noncomputable def diskToLower (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  negDisk (diskToUpper (negDisk z))

private lemma continuous_diskToLower : Continuous diskToLower :=
  negDisk.continuous.comp (continuous_diskToUpper.comp negDisk.continuous)

private lemma diskToLower_injective : Function.Injective diskToLower :=
  negDisk.injective.comp (diskToUpper_injective.comp negDisk.injective)

private lemma diskToLower_im_nonpos (z : closedBall (0 : ℂ) 1) :
    ((diskToLower z : closedBall (0 : ℂ) 1) : ℂ).im ≤ 0 := by
  change -((diskToUpper (negDisk z) : closedBall (0 : ℂ) 1) : ℂ).im ≤ 0
  linarith [diskToUpper_im_nonneg (negDisk z)]

private lemma diskToLower_mem_range_iff (w : closedBall (0 : ℂ) 1) :
    (∃ z, diskToLower z = w) ↔ (w : ℂ).im ≤ 0 := by
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ diskToLower_im_nonpos z, fun hw ↦ ?_⟩
  obtain ⟨z, hz⟩ := (diskToUpper_mem_range_iff (negDisk w)).mpr
    (show 0 ≤ -(w : ℂ).im by linarith)
  exact ⟨negDisk z, by
    simp only [diskToLower, show negDisk (negDisk z) = z from negDisk.left_inv z, hz]
    exact negDisk.left_inv w⟩

private lemma diskToLower_lower_circle {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ ≤ 1) :
    diskToLower (polygonCirclePt θ) = polygonCirclePt θ := by
  have h1' : polygonCirclePt (θ + 1 / 2) = polygonCirclePt (θ - 1 / 2) := by
    rw [show θ + 1 / 2 = (θ - 1 / 2) + 1 by ring, polygonCirclePt_add_one]
  rw [diskToLower, negDisk_circlePt, h1', diskToUpper_upper_circle (by linarith) (by linarith),
    negDisk_circlePt, show θ - 1 / 2 + 1 / 2 = θ by ring]

private lemma diskToLower_upper_circle {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    (diskToLower (polygonCirclePt θ) : ℂ) = ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
  rw [diskToLower, negDisk_circlePt]
  change -(diskToUpper (polygonCirclePt (θ + 1 / 2)) : ℂ) = ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ)
  rw [diskToUpper_lower_circle (by linarith) (by linarith),
    show 2 * Real.pi * (θ + 1 / 2) = 2 * Real.pi * θ + Real.pi by ring, Real.cos_add_pi,
    Complex.ofReal_neg, neg_neg]

private lemma diskToLower_im_eq_zero_iff (z : closedBall (0 : ℂ) 1) :
    ((diskToLower z : closedBall (0 : ℂ) 1) : ℂ).im = 0 ↔
      ∃ t : Icc (0 : ℝ) 1, z = polygonCirclePt ((1 - t.1) / 2) ∧
        (diskToLower z : ℂ) = ((Real.cos (Real.pi * (1 + t.1)) : ℝ) : ℂ) := by
  constructor
  · intro him0
    have h0 : ((diskToUpper (negDisk z) : closedBall (0 : ℂ) 1) : ℂ).im = 0 := by
      change -((diskToUpper (negDisk z) : closedBall (0 : ℂ) 1) : ℂ).im = 0 at him0; linarith
    obtain ⟨s, hs, _⟩ := (diskToUpper_im_eq_zero_iff (negDisk z)).mp h0
    let t : Icc (0 : ℝ) 1 := flipUnit s
    have hz : z = polygonCirclePt ((1 - t.1) / 2) := by
      have h1 : z = negDisk (negDisk z) := (negDisk.left_inv z).symm
      rw [h1, hs, negDisk_circlePt,
        show 1 / 2 + s.1 / 2 + 1 / 2 = (1 - t.1) / 2 + 1 by simp [t]; ring,
        polygonCirclePt_add_one]
    refine ⟨t, hz, ?_⟩
    rw [hz, diskToLower_upper_circle (by linarith [t.2.2]) (by linarith [t.2.1])]
    congr 1
    rw [show 2 * Real.pi * ((1 - t.1) / 2) = Real.pi - Real.pi * t.1 by ring,
      show Real.pi * (1 + t.1) = Real.pi * t.1 + Real.pi by ring,
      Real.cos_pi_sub, Real.cos_add_pi]
  · rintro ⟨t, rfl, hval⟩; rw [hval, Complex.ofReal_im]

private noncomputable def glueHalfDisks :
    closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 :=
  Sum.elim diskToUpper diskToLower

private lemma continuous_glueHalfDisks : Continuous glueHalfDisks :=
  Continuous.sumElim continuous_diskToUpper continuous_diskToLower

private lemma surjective_glueHalfDisks : Function.Surjective glueHalfDisks := fun w ↦ by
  rcases le_total 0 (w : ℂ).im with hw | hw
  · obtain ⟨z, hz⟩ := (diskToUpper_mem_range_iff w).mpr hw; exact ⟨Sum.inl z, hz⟩
  · obtain ⟨z, hz⟩ := (diskToLower_mem_range_iff w).mpr hw; exact ⟨Sum.inr z, hz⟩

private lemma glueHalfDisks_eq_iff (x y : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1) :
    glueHalfDisks x = glueHalfDisks y ↔
      x = y ∨
      (∃ (t : Icc (0 : ℝ) 1),
        (x = Sum.inl (polygonCirclePt (1 / 2 + t.1 / 2)) ∧
          y = Sum.inr (polygonCirclePt ((1 - t.1) / 2))) ∨
        (x = Sum.inr (polygonCirclePt ((1 - t.1) / 2)) ∧
          y = Sum.inl (polygonCirclePt (1 / 2 + t.1 / 2)))) := by
  have hcos_inj : ∀ s t : Icc (0 : ℝ) 1,
      Real.cos (Real.pi * (1 + s.1)) = Real.cos (Real.pi * (1 + t.1)) → s = t := fun s t h ↦ by
    rw [show Real.pi * (1 + s.1) = Real.pi * s.1 + Real.pi by ring,
      show Real.pi * (1 + t.1) = Real.pi * t.1 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_add_pi, neg_inj] at h
    have hinj := Real.injOn_cos
      ⟨by nlinarith [Real.pi_pos, s.2.1], by nlinarith [Real.pi_pos, s.2.2]⟩
      ⟨by nlinarith [Real.pi_pos, t.2.1], by nlinarith [Real.pi_pos, t.2.2]⟩ h
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero hinj)
  have hmatch : ∀ t : Icc (0 : ℝ) 1,
      diskToUpper (polygonCirclePt (1 / 2 + t.1 / 2)) =
        diskToLower (polygonCirclePt ((1 - t.1) / 2)) := fun t ↦ by
    apply Subtype.ext
    rw [diskToUpper_lower_circle (by linarith [t.2.1]) (by linarith [t.2.2]),
      diskToLower_upper_circle (by linarith [t.2.2]) (by linarith [t.2.1])]
    congr 1
    rw [show 2 * Real.pi * (1 / 2 + t.1 / 2) = Real.pi * t.1 + Real.pi by ring,
      show 2 * Real.pi * ((1 - t.1) / 2) = Real.pi - Real.pi * t.1 by ring,
      Real.cos_add_pi, Real.cos_pi_sub]
  have hcross : ∀ z₁ z₂, diskToUpper z₁ = diskToLower z₂ →
      ∃ t : Icc (0 : ℝ) 1,
        z₁ = polygonCirclePt (1 / 2 + t.1 / 2) ∧ z₂ = polygonCirclePt ((1 - t.1) / 2) := by
    intro z₁ z₂ heq
    have him1 : ((diskToUpper z₁ : closedBall (0 : ℂ) 1) : ℂ).im = 0 :=
      le_antisymm (by rw [heq]; exact diskToLower_im_nonpos z₂) (diskToUpper_im_nonneg z₁)
    have him2 : ((diskToLower z₂ : closedBall (0 : ℂ) 1) : ℂ).im = 0 := by rw [← heq]; exact him1
    obtain ⟨s, rfl, hs⟩ := (diskToUpper_im_eq_zero_iff z₁).mp him1
    obtain ⟨t, rfl, ht⟩ := (diskToLower_im_eq_zero_iff z₂).mp him2
    have hst : s = t := hcos_inj s t (by
      have hv : (diskToUpper (polygonCirclePt (1 / 2 + s.1 / 2)) : ℂ) =
          (diskToLower (polygonCirclePt ((1 - t.1) / 2)) : ℂ) := congrArg Subtype.val heq
      rw [hs, ht] at hv; exact Complex.ofReal_injective hv)
    subst hst; exact ⟨s, rfl, rfl⟩
  constructor
  · intro heq
    cases x with
    | inl z₁ => cases y with
      | inl z₂ => exact Or.inl (congrArg Sum.inl (diskToUpper_injective heq))
      | inr z₂ =>
        obtain ⟨t, rfl, rfl⟩ := hcross z₁ z₂ heq; exact Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩
    | inr z₁ => cases y with
      | inl z₂ =>
        obtain ⟨t, rfl, rfl⟩ := hcross z₂ z₁ heq.symm; exact Or.inr ⟨t, Or.inr ⟨rfl, rfl⟩⟩
      | inr z₂ => exact Or.inl (congrArg Sum.inr (diskToLower_injective heq))
  · rintro (rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · exact hmatch t
    · exact (hmatch t).symm

/-- Disk folding `z ↦ (diskToUpper z)²`: maps `[0, 1/2]` onto the full boundary circle (`θ ↦ 2θ`)
and zips `[1/2, 3/4]` and `[3/4, 1]` together in reverse orientation. -/
private noncomputable def foldDisk (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨(diskToUpper z : ℂ) ^ 2, by
    rw [mem_closedBall_zero_iff, norm_pow]
    have h := mem_closedBall_zero_iff.mp (diskToUpper z).2
    nlinarith [norm_nonneg (diskToUpper z : ℂ)]⟩

private lemma continuous_foldDisk : Continuous foldDisk :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_diskToUpper).pow 2) _

private lemma surjective_foldDisk : Function.Surjective foldDisk := fun u ↦ by
  let r : ℝ := Real.sqrt ‖(u : ℂ)‖
  let φ : ℝ := if 0 ≤ (u : ℂ).im then Complex.arg (u : ℂ) / 2
    else (Complex.arg (u : ℂ) + 2 * Real.pi) / 2
  have hφ0 : 0 ≤ φ := by
    dsimp only [φ]; split_ifs with h
    · exact div_nonneg (Complex.arg_nonneg_iff.mpr h) zero_le_two
    · linarith [Complex.neg_pi_lt_arg (u : ℂ), Real.pi_pos]
  have hφπ : φ ≤ Real.pi := by
    dsimp only [φ]; split_ifs with h
    · linarith [Complex.arg_le_pi (u : ℂ), Real.pi_pos]
    · have hneg : Complex.arg (u : ℂ) < 0 := by
        by_contra hge; exact h (Complex.arg_nonneg_iff.mp (not_lt.mp hge))
      linarith [Real.pi_pos]
  let w : closedBall (0 : ℂ) 1 := ⟨(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.sqrt_le_one]
    exact mem_closedBall_zero_iff.mp u.2⟩
  have hwim : 0 ≤ (w : ℂ).im := by
    change 0 ≤ ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).im
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ)
  obtain ⟨z, hz⟩ := (diskToUpper_mem_range_iff w).mpr hwim
  refine ⟨z, Subtype.ext ?_⟩
  change (diskToUpper z : ℂ) ^ 2 = (u : ℂ); rw [hz]
  change ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ 2 = (u : ℂ)
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), ← Complex.exp_nat_mul]
  have h2φ : Complex.exp ((2 : ℕ) * ((φ : ℂ) * Complex.I)) =
      Complex.exp ((Complex.arg (u : ℂ) : ℂ) * Complex.I) := by
    dsimp only [φ]; split_ifs with h
    · congr 1; push_cast; ring
    · rw [show ((2 : ℕ) * ((((Complex.arg (u : ℂ) + 2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I) : ℂ) =
          (Complex.arg (u : ℂ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [h2φ]; exact Complex.norm_mul_exp_arg_mul_I (u : ℂ)

private lemma foldDisk_upper_circle {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    foldDisk (polygonCirclePt θ) = polygonCirclePt (2 * θ) := by
  apply Subtype.ext
  change (diskToUpper (polygonCirclePt θ) : ℂ) ^ 2 = (polygonCirclePt (2 * θ) : ℂ)
  rw [diskToUpper_upper_circle h0 h1, polygonCirclePt_val, polygonCirclePt_val,
    sq, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma foldDisk_eq_iff (z₁ z₂ : closedBall (0 : ℂ) 1) :
    foldDisk z₁ = foldDisk z₂ ↔
      z₁ = z₂ ∨
      ∃ t : Icc (0 : ℝ) 1,
        (z₁ = polygonCirclePt (1 / 2 + t.1 / 4) ∧ z₂ = polygonCirclePt (1 - t.1 / 4)) ∨
        (z₁ = polygonCirclePt (1 - t.1 / 4) ∧ z₂ = polygonCirclePt (1 / 2 + t.1 / 4)) := by
  have hmatch : ∀ t : Icc (0 : ℝ) 1,
      foldDisk (polygonCirclePt (1 / 2 + t.1 / 4)) = foldDisk (polygonCirclePt (1 - t.1 / 4)) := by
    intro t; apply Subtype.ext
    change (diskToUpper (polygonCirclePt (1 / 2 + t.1 / 4)) : ℂ) ^ 2 =
      (diskToUpper (polygonCirclePt (1 - t.1 / 4)) : ℂ) ^ 2
    rw [diskToUpper_lower_circle (by linarith [t.2.1]) (by linarith [t.2.2]),
      diskToUpper_lower_circle (by linarith [t.2.2]) (by linarith [t.2.1])]
    norm_cast
    rw [show 2 * Real.pi * (1 / 2 + t.1 / 4) = Real.pi * t.1 / 2 + Real.pi by ring,
      show 2 * Real.pi * (1 - t.1 / 4) = 2 * Real.pi - Real.pi * t.1 / 2 by ring,
      Real.cos_add_pi, Real.cos_two_pi_sub, neg_sq]
  constructor
  · intro heq
    have hsq : (diskToUpper z₁ : ℂ) ^ 2 = (diskToUpper z₂ : ℂ) ^ 2 := congrArg Subtype.val heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact Or.inl (diskToUpper_injective (Subtype.ext h))
    · right
      have h3 : ((diskToUpper z₁ : closedBall (0 : ℂ) 1) : ℂ).im =
          -((diskToUpper z₂ : closedBall (0 : ℂ) 1) : ℂ).im := by rw [h]; simp
      have him1 : ((diskToUpper z₁ : closedBall (0 : ℂ) 1) : ℂ).im = 0 := by
        linarith [diskToUpper_im_nonneg z₁, diskToUpper_im_nonneg z₂]
      have him2 : ((diskToUpper z₂ : closedBall (0 : ℂ) 1) : ℂ).im = 0 := by linarith
      obtain ⟨s₁, rfl, hs₁⟩ := (diskToUpper_im_eq_zero_iff z₁).mp him1
      obtain ⟨s₂, rfl, hs₂⟩ := (diskToUpper_im_eq_zero_iff z₂).mp him2
      rw [hs₁, hs₂, ← Complex.ofReal_neg] at h
      have hcos : Real.cos (Real.pi * s₁.1) = Real.cos (Real.pi * (1 - s₂.1)) := by
        have hr : Real.cos (Real.pi * (1 + s₁.1)) = -Real.cos (Real.pi * (1 + s₂.1)) :=
          Complex.ofReal_injective h
        rw [show Real.pi * (1 + s₁.1) = Real.pi * s₁.1 + Real.pi by ring,
          show Real.pi * (1 + s₂.1) = Real.pi * s₂.1 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_add_pi, neg_neg] at hr
        rw [show Real.pi * (1 - s₂.1) = Real.pi - Real.pi * s₂.1 by ring, Real.cos_pi_sub]
        linarith
      have hsum1 : s₁.1 + s₂.1 = 1 := by
        have hinj := Real.injOn_cos
          ⟨by nlinarith [Real.pi_pos, s₁.2.1], by nlinarith [Real.pi_pos, s₁.2.2]⟩
          ⟨by nlinarith [Real.pi_pos, s₂.2.2], by nlinarith [Real.pi_pos, s₂.2.1]⟩ hcos
        linarith [mul_left_cancel₀ Real.pi_ne_zero hinj]
      rcases le_total s₁.1 (1 / 2) with hle | hle
      · refine ⟨⟨2 * s₁.1, by linarith [s₁.2.1], by linarith⟩, Or.inl ⟨?_, ?_⟩⟩
        · congr 1; dsimp only; ring
        · congr 1; dsimp only; linarith
      · refine ⟨⟨2 * s₂.1, by linarith [s₂.2.1], by linarith⟩, Or.inr ⟨?_, ?_⟩⟩
        · congr 1; dsimp only; linarith
        · congr 1; dsimp only; ring
  · rintro (rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · exact hmatch t
    · exact (hmatch t).symm

/-! ### 2. Adjacent Inverse-Pair Cancellation -/

/-- **Adjacent inverse-pair cancellation**: if `A ≠ []` and the label `a` does not occur in `A`,
then `PolygonQuotient (A ++ [(a, s), (a, !s)])` is homeomorphic to `PolygonQuotient A`. -/
theorem polygonQuotient_cancel_pair {A : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    (hA : A ≠ []) (ha : ∀ p ∈ A, p.1 ≠ a) :
    Nonempty (PolygonQuotient (A ++ [(a, s), (a, !s)]) ≃ₜ PolygonQuotient A) := by
  let w := A ++ [(a, s), (a, !s)]
  have hAlen_pos : 0 < A.length := List.length_pos_iff.mpr hA
  have hAlen : (0 : ℝ) < (A.length : ℝ) := by exact_mod_cast hAlen_pos
  have hwlen : w.length = A.length + 2 := by simp [w]
  have hAl : A.length < w.length := by omega
  have hAl1 : A.length + 1 < w.length := by omega
  let α : ℝ := (A.length : ℝ) / ((A.length : ℝ) + 2)
  have hα0 : 0 < α := div_pos hAlen (by linarith)
  have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let pwl : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    diskPwlHomeomorph hα0 hα1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let qA : closedBall (0 : ℂ) 1 → PolygonQuotient A :=
    fun z ↦ polygonQuotientMk A (foldDisk (pwl z))
  have hD : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hqA_quot : IsQuotientMap qA :=
    (isQuotientMap_polygonQuotientMk A).comp
      ((IsQuotientMap.of_surjective_continuous surjective_foldDisk continuous_foldDisk).comp
        pwl.isQuotientMap)
  have hpwl_A : ∀ (k : Fin A.length) (t : Icc (0 : ℝ) 1),
      foldDisk (pwl (polygonArc w.length ⟨k.1, by rw [hwlen]; omega⟩ t)) =
        polygonArc A.length k t := fun k t ↦ by
    rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt,
      show ((k.1 : ℝ) + t.1) / (w.length : ℝ) = ((k.1 : ℝ) + t.1) / ((A.length : ℝ) + 2) by
        rw [hwlen]; push_cast; rfl,
      diskPwlHomeomorph_circlePt,
      circlePwlLift_first hAlen (by norm_num : (0 : ℝ) < 2)
        (add_nonneg (Nat.cast_nonneg _) t.2.1) (by
          have hk : (k.1 : ℝ) + 1 ≤ (A.length : ℝ) := by exact_mod_cast k.2
          linarith [t.2.2]),
      foldDisk_upper_circle (div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) (by linarith))
        (by
          rw [div_le_iff₀ (by linarith)]
          have hk : (k.1 : ℝ) + 1 ≤ (A.length : ℝ) := by exact_mod_cast k.2
          linarith [t.2.2])]
    congr 1; field_simp [hAlen.ne']
  have hpwl_a1 : ∀ t : Icc (0 : ℝ) 1,
      pwl (polygonArc w.length ⟨A.length, by rw [hwlen]; omega⟩ t) =
        polygonCirclePt (1 / 2 + t.1 / 4) := fun t ↦ by
    rw [polygonArc_eq_circlePt,
      show ((A.length : ℝ) + t.1) / (w.length : ℝ) = ((A.length : ℝ) + t.1) / ((A.length : ℝ) + 2)
        by rw [hwlen]; push_cast; rfl,
      diskPwlHomeomorph_circlePt,
      circlePwlLift_second hAlen (by norm_num : (0 : ℝ) < 2) t.2.1 (by linarith [t.2.2])]
    congr 1; ring
  have hpwl_a2 : ∀ t : Icc (0 : ℝ) 1,
      pwl (polygonArc w.length ⟨A.length + 1, by rw [hwlen]; omega⟩ (flipUnit t)) =
        polygonCirclePt (1 - t.1 / 4) := fun t ↦ by
    rw [polygonArc_eq_circlePt, flipUnit_val,
      show (((A.length + 1 : ℕ) : ℝ) + (1 - t.1)) / (w.length : ℝ) =
        ((A.length : ℝ) + (2 - t.1)) / ((A.length : ℝ) + 2) by rw [hwlen]; push_cast; ring,
      diskPwlHomeomorph_circlePt,
      circlePwlLift_second hAlen (by norm_num : (0 : ℝ) < 2) (by linarith [t.2.2])
        (by linarith [t.2.1])]
    congr 1; ring
  refine ⟨homeomorphOfQuotientMaps (isQuotientMap_polygonQuotientMk w) hqA_quot fun z₁ z₂ ↦ ?_⟩
  rw [polygonQuotientMk_eq_iff, polygonQuotientMk_eq_iff]
  constructor
  · intro h
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    | rel _ _ hab =>
      rcases (polygonRel_def _ _ _).mp hab with ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
      have hk1 := k₁.2; have hk2 := k₂.2
      by_cases h1 : k₁.1 < A.length
      · have h2 : k₂.1 < A.length := by
          by_contra hge
          have heq1 : w[k₁.1].1 = A[k₁.1].1 := by simp [w, List.getElem_append_left h1]
          have heq2 : w[k₂.1].1 = a := by
            have hc : k₂.1 = A.length ∨ k₂.1 = A.length + 1 := by omega
            rcases hc with h | h <;> simp [w, h]
          exact ha _ (List.getElem_mem h1) (heq1.symm.trans (hlab.trans heq2))
        have he1 : w[k₁.1] = A[k₁.1] := by simp [w, List.getElem_append_left h1]
        have he2 : w[k₂.1] = A[k₂.1] := by simp [w, List.getElem_append_left h2]
        refine Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr
          ⟨⟨k₁.1, h1⟩, ⟨k₂.1, h2⟩, t, fun heq ↦ hne (Fin.ext (by simpa using congrArg Fin.val heq)),
            by rw [← he1, ← he2]; exact hlab, hpwl_A ⟨k₁.1, h1⟩ t, ?_⟩)
        rw [he1, he2]; split_ifs <;> exact hpwl_A ⟨k₂.1, h2⟩ _
      · have h2 : ¬ k₂.1 < A.length := fun hlt ↦ by
          have heq2 : w[k₂.1].1 = A[k₂.1].1 := by simp [w, List.getElem_append_left hlt]
          have heq1 : w[k₁.1].1 = a := by
            have hc : k₁.1 = A.length ∨ k₁.1 = A.length + 1 := by omega
            rcases hc with h | h <;> simp [w, h]
          exact ha _ (List.getElem_mem hlt) (heq2.symm.trans (hlab.symm.trans heq1))
        have hne' : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
        have hpair : (k₁.1 = A.length ∧ k₂.1 = A.length + 1) ∨
            (k₁.1 = A.length + 1 ∧ k₂.1 = A.length) := by omega
        have heq_f : foldDisk (pwl (polygonArc w.length k₁ t)) =
            foldDisk (pwl (if w[k₁.1].2 = w[k₂.1].2 then polygonArc w.length k₂ t
              else polygonArc w.length k₂ (flipUnit t))) := by
          rcases hpair with ⟨c1, c2⟩ | ⟨c1, c2⟩
          · have e1 : k₁ = ⟨A.length, hAl⟩ := Fin.ext c1
            have e2 : k₂ = ⟨A.length + 1, hAl1⟩ := Fin.ext c2
            subst e1; subst e2
            have hb : (w[A.length]'hAl).2 ≠ (w[A.length + 1]'hAl1).2 := by cases s <;> simp [w]
            simp only [hb, ↓reduceIte]; rw [hpwl_a1 t, hpwl_a2 t]
            exact (foldDisk_eq_iff _ _).mpr (Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩)
          · have e1 : k₁ = ⟨A.length + 1, hAl1⟩ := Fin.ext c1
            have e2 : k₂ = ⟨A.length, hAl⟩ := Fin.ext c2
            subst e1; subst e2
            have hb : (w[A.length + 1]'hAl1).2 ≠ (w[A.length]'hAl).2 := by cases s <;> simp [w]
            simp only [hb, ↓reduceIte]
            have h1' := hpwl_a2 (flipUnit t); rw [flipUnit_flipUnit] at h1'
            rw [h1', hpwl_a1 (flipUnit t)]
            exact (foldDisk_eq_iff _ _).mpr (Or.inr ⟨flipUnit t, Or.inr ⟨rfl, rfl⟩⟩)
        rw [heq_f]; exact Relation.EqvGen.refl _
  · intro h
    have hbA : (w[A.length]'hAl).2 ≠ (w[A.length + 1]'hAl1).2 := by cases s <;> simp [w]
    have hfib : ∀ x y : closedBall (0 : ℂ) 1, foldDisk (pwl x) = foldDisk (pwl y) →
        Relation.EqvGen (polygonRel w) x y := fun x y hxy ↦ by
      rcases (foldDisk_eq_iff _ _).mp hxy with heq | ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [pwl.injective heq]; exact Relation.EqvGen.refl _
      · have hx : x = polygonArc w.length ⟨A.length, by rw [hwlen]; omega⟩ t :=
          pwl.injective (h1.trans (hpwl_a1 t).symm)
        have hy : y = polygonArc w.length ⟨A.length + 1, by rw [hwlen]; omega⟩ (flipUnit t) :=
          pwl.injective (h2.trans (hpwl_a2 t).symm)
        exact Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr
          ⟨⟨A.length, by rw [hwlen]; omega⟩, ⟨A.length + 1, by rw [hwlen]; omega⟩, t,
            by simp [Fin.ext_iff], by simp [w], hx, by simp [hbA, hy]⟩)
      · have hy : y = polygonArc w.length ⟨A.length, by rw [hwlen]; omega⟩ t :=
          pwl.injective (h2.trans (hpwl_a1 t).symm)
        have hx : x = polygonArc w.length ⟨A.length + 1, by rw [hwlen]; omega⟩ (flipUnit t) :=
          pwl.injective (h1.trans (hpwl_a2 t).symm)
        exact (Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr
          ⟨⟨A.length, by rw [hwlen]; omega⟩, ⟨A.length + 1, by rw [hwlen]; omega⟩, t,
            by simp [Fin.ext_iff], by simp [w], hy, by simp [hbA, hx]⟩)).symm
    have hgen : ∀ u₁ u₂ : closedBall (0 : ℂ) 1, Relation.EqvGen (polygonRel A) u₁ u₂ →
        ∀ x₁ x₂ : closedBall (0 : ℂ) 1, foldDisk (pwl x₁) = u₁ → foldDisk (pwl x₂) = u₂ →
          Relation.EqvGen (polygonRel w) x₁ x₂ := by
      intro u₁ u₂ hu
      induction hu with
      | refl _ => intro x₁ x₂ h1 h2; exact hfib x₁ x₂ (h1.trans h2.symm)
      | symm _ _ _ ih => intro x₁ x₂ h1 h2; exact (ih x₂ x₁ h2 h1).symm
      | trans _ u₂ _ _ _ ih1 ih2 =>
        intro x₁ x₃ h1 h3
        obtain ⟨y₂, hy₂⟩ := surjective_foldDisk u₂
        exact (ih1 x₁ (pwl.symm y₂) h1 (by simp [hy₂])).trans _ _ _
          (ih2 (pwl.symm y₂) x₃ (by simp [hy₂]) h3)
      | rel _ _ huv =>
        intro x₁ x₂ h1 h2
        rcases (polygonRel_def _ _ _).mp huv with ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
        let y₁ := polygonArc w.length ⟨k₁.1, by rw [hwlen]; omega⟩ t
        let y₂ := if A[k₁.1].2 = A[k₂.1].2
          then polygonArc w.length ⟨k₂.1, by rw [hwlen]; omega⟩ t
          else polygonArc w.length ⟨k₂.1, by rw [hwlen]; omega⟩ (flipUnit t)
        have hy1 : foldDisk (pwl y₁) = polygonArc A.length k₁ t := hpwl_A k₁ t
        have hy2 : foldDisk (pwl y₂) =
            if A[k₁.1].2 = A[k₂.1].2 then polygonArc A.length k₂ t
            else polygonArc A.length k₂ (flipUnit t) := by
          dsimp only [y₂]; split_ifs <;> exact hpwl_A k₂ _
        have he1 : w[k₁.1]'(by rw [hwlen]; omega) = A[k₁.1] := by
          simp [w, List.getElem_append_left k₁.2]
        have he2 : w[k₂.1]'(by rw [hwlen]; omega) = A[k₂.1] := by
          simp [w, List.getElem_append_left k₂.2]
        have hrel : Relation.EqvGen (polygonRel w) y₁ y₂ :=
          Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr
            ⟨⟨k₁.1, by rw [hwlen]; omega⟩, ⟨k₂.1, by rw [hwlen]; omega⟩, t,
              fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)),
              by rw [he1, he2]; exact hlab, rfl, by dsimp only [y₂]; rw [he1, he2]⟩)
        exact ((hfib x₁ y₁ (h1.trans hy1.symm)).trans _ _ _ hrel).trans _ _ _
          (hfib y₂ x₂ (hy2.trans h2.symm))
    exact hgen _ _ h z₁ z₂ rfl rfl

/-! ### 3. Two-Disk Quotients and Cut-and-Paste Gluing -/

private def twoDiskEntry (w₁ w₂ : List (ℕ × Bool)) :
    Fin w₁.length ⊕ Fin w₂.length → ℕ × Bool
  | Sum.inl k => w₁[k.1]
  | Sum.inr k => w₂[k.1]

private noncomputable def twoDiskArc (w₁ w₂ : List (ℕ × Bool)) :
    Fin w₁.length ⊕ Fin w₂.length → Icc (0 : ℝ) 1 → closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1
  | Sum.inl k, t => Sum.inl (polygonArc w₁.length k t)
  | Sum.inr k, t => Sum.inr (polygonArc w₂.length k t)

private def twoDiskRel (w₁ w₂ : List (ℕ × Bool))
    (x y : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1) : Prop :=
  ∃ (i₁ i₂ : Fin w₁.length ⊕ Fin w₂.length) (t : Icc (0 : ℝ) 1),
    i₁ ≠ i₂ ∧ (twoDiskEntry w₁ w₂ i₁).1 = (twoDiskEntry w₁ w₂ i₂).1 ∧
    x = twoDiskArc w₁ w₂ i₁ t ∧
    y = if (twoDiskEntry w₁ w₂ i₁).2 = (twoDiskEntry w₁ w₂ i₂).2
        then twoDiskArc w₁ w₂ i₂ t
        else twoDiskArc w₁ w₂ i₂ (flipUnit t)

private def twoDiskSetoid (w₁ w₂ : List (ℕ × Bool)) :
    Setoid (closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1) :=
  ⟨Relation.EqvGen (twoDiskRel w₁ w₂), Relation.EqvGen.is_equivalence _⟩

private abbrev TwoDiskQuotient (w₁ w₂ : List (ℕ × Bool)) : Type :=
  Quotient (twoDiskSetoid w₁ w₂)

private noncomputable def twoDiskSwap (w₁ w₂ : List (ℕ × Bool)) :
    TwoDiskQuotient w₁ w₂ ≃ₜ TwoDiskQuotient w₂ w₁ := by
  let sw : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 ≃ₜ
      closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 := Homeomorph.sumComm _ _
  have hstep : ∀ (u v : List (ℕ × Bool)) (x y),
      twoDiskRel u v x y → twoDiskRel v u (sw x) (sw y) := by
    rintro u v x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    refine ⟨i₁.swap, i₂.swap, t, fun h ↦ hne (Equiv.sumComm _ _ |>.injective h), ?_, ?_, ?_⟩
    · cases i₁ <;> cases i₂ <;> simpa [twoDiskEntry] using hlab
    · cases i₁ <;> rfl
    · have hb : (twoDiskEntry v u i₁.swap).2 = (twoDiskEntry v u i₂.swap).2 ↔
          (twoDiskEntry u v i₁).2 = (twoDiskEntry u v i₂).2 := by
        cases i₁ <;> cases i₂ <;> simp [twoDiskEntry]
      simp only [hb]; split_ifs <;> cases i₂ <;> rfl
  refine Homeomorph.Quotient.congr sw (eqvGen_map_iff sw.toEquiv (hstep w₁ w₂) ?_)
  intro y₁ y₂ hy; exact hstep w₂ w₁ y₁ y₂ hy

private noncomputable def twoDiskRotateLeft (u v w₂ : List (ℕ × Bool)) :
    TwoDiskQuotient (u ++ v) w₂ ≃ₜ TwoDiskQuotient (v ++ u) w₂ := by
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
  have hentry : ∀ i, twoDiskEntry (v ++ u) w₂ (mapI i) = twoDiskEntry (u ++ v) w₂ i := fun i ↦ by
    cases i with | inl k => exact rotatePolygonIdx_entry u v k | inr _ => rfl
  have harc : ∀ i t, f (twoDiskArc (u ++ v) w₂ i t) = twoDiskArc (v ++ u) w₂ (mapI i) t :=
    fun i t ↦ by
      cases i with | inl k => exact congrArg Sum.inl (rotatePolygonIdx_arc u v k t) | inr _ => rfl
  refine Homeomorph.Quotient.congr f (eqvGen_map_iff f.toEquiv ?_ ?_)
  · rintro x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    refine ⟨mapI i₁, mapI i₂, t, fun h ↦ hne (by rw [← hcomp1 i₁, ← hcomp1 i₂, h]),
      by rw [hentry, hentry, hlab], harc i₁ t, ?_⟩
    rw [hentry, hentry]; split_ifs <;> exact harc i₂ _
  · rintro x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    have harc' : ∀ i s, f.symm (twoDiskArc (v ++ u) w₂ i s) =
        twoDiskArc (u ++ v) w₂ (invI i) s :=
      fun i s ↦ f.symm_apply_eq.mpr (by rw [harc, hcomp2])
    have hentry' : ∀ i, twoDiskEntry (u ++ v) w₂ (invI i) = twoDiskEntry (v ++ u) w₂ i :=
      fun i ↦ by rw [← hentry (invI i), hcomp2]
    refine ⟨invI i₁, invI i₂, t, fun h ↦ hne (by rw [← hcomp2 i₁, ← hcomp2 i₂, h]),
      by rw [hentry', hentry', hlab], harc' i₁ t, ?_⟩
    rw [hentry', hentry']; split_ifs <;> exact harc' i₂ _

private noncomputable def twoDiskRotateRight (w₁ u v : List (ℕ × Bool)) :
    TwoDiskQuotient w₁ (u ++ v) ≃ₜ TwoDiskQuotient w₁ (v ++ u) :=
  (twoDiskSwap w₁ (u ++ v)).trans ((twoDiskRotateLeft u v w₁).trans (twoDiskSwap (v ++ u) w₁))

private noncomputable def twoDiskInvertLeft (w₁ w₂ : List (ℕ × Bool)) :
    TwoDiskQuotient w₁ w₂ ≃ₜ TwoDiskQuotient (invertWord w₁) w₂ := by
  let f : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 ≃ₜ
      closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 :=
    Homeomorph.sumCongr conjDiskHomeomorph (Homeomorph.refl _)
  have hstep : ∀ (u v : List (ℕ × Bool)) (x y),
      twoDiskRel u v x y → twoDiskRel (invertWord u) v (f x) (f y) := by
    rintro u v x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    let flipI : Fin u.length ⊕ Fin v.length → Fin (invertWord u).length ⊕ Fin v.length
      | Sum.inl k => Sum.inl ⟨u.length - 1 - k.1, by simp; omega⟩
      | Sum.inr k => Sum.inr k
    have he : ∀ k : Fin u.length,
        (invertWord u)[u.length - 1 - k.1]'(by simp; omega) = (u[k.1].1, !u[k.1].2) := fun k ↦ by
      have hidx : u.length - 1 - (u.length - 1 - k.1) = k.1 := by omega
      simp [invertWord_def, List.getElem_reverse, hidx]
    have hfst : ∀ i, (twoDiskEntry (invertWord u) v (flipI i)).1 = (twoDiskEntry u v i).1 :=
      fun i ↦ by cases i with | inl k => simp [flipI, twoDiskEntry, he] | inr _ => rfl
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
        f (twoDiskArc u v (Sum.inl k) s) =
          twoDiskArc (invertWord u) v (flipI (Sum.inl k)) (flipUnit s) := fun k s ↦ by
      change Sum.inl (conjDiskHomeomorph (polygonArc u.length k s)) = _
      rw [conjDiskHomeomorph_polygonArc, polygonArc_cast (invertWord_length u).symm]; rfl
    have hfinr : ∀ (k : Fin v.length) (s : Icc (0 : ℝ) 1),
        f (twoDiskArc u v (Sum.inr k) s) = twoDiskArc (invertWord u) v (Sum.inr k) s :=
      fun _ _ ↦ rfl
    cases i₁ with
    | inl k₁ =>
      refine ⟨flipI (Sum.inl k₁), flipI i₂, flipUnit t, hkne,
        by rw [hfst (Sum.inl k₁), hfst i₂, hlab], hconj_inl k₁ t, ?_⟩
      cases i₂ with
      | inl k₂ =>
        simp only [twoDiskEntry, flipI, he, flipUnit_flipUnit]
        by_cases h1 : u[k₁.1].2 = u[k₂.1].2
        · simp only [h1, ↓reduceIte]; exact hconj_inl k₂ t
        · have h2 : (!u[k₁.1].2) ≠ (!u[k₂.1].2) := fun h ↦ h1 (Bool.not_inj h)
          simp only [h1, h2, ↓reduceIte]; simpa [flipUnit_flipUnit] using hconj_inl k₂ (flipUnit t)
      | inr k₂ =>
        simp only [twoDiskEntry, flipI, he, flipUnit_flipUnit]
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
        simp only [twoDiskEntry, flipI, he]
        by_cases h1 : v[k₁.1].2 = u[k₂.1].2
        · simp only [h1, ↓reduceIte]; cases u[k₂.1].2 <;> simpa using hconj_inl k₂ t
        · have h2 : v[k₁.1].2 = !u[k₂.1].2 := by
            cases ha : v[k₁.1].2 <;> cases hb : u[k₂.1].2 <;> simp_all
          simp only [h2, ↓reduceIte]; simpa [flipUnit_flipUnit] using hconj_inl k₂ (flipUnit t)
      | inr k₂ =>
        simp only [twoDiskEntry, flipI]
        by_cases h1 : v[k₁.1].2 = v[k₂.1].2 <;> simp only [h1, ↓reduceIte] <;> exact hfinr k₂ _
  refine Homeomorph.Quotient.congr f (eqvGen_map_iff f.toEquiv (hstep w₁ w₂) ?_)
  intro y₁ y₂ hy
  have hfsym : ∀ z, f.toEquiv.symm z = f z := fun z ↦ by cases z <;> simp [f]
  rw [hfsym, hfsym]
  simpa [invertWord_invertWord] using hstep (invertWord w₁) w₂ y₁ y₂ hy

private noncomputable def twoDiskFlipLabel (w₁ w₂ : List (ℕ × Bool)) (a : ℕ) :
    TwoDiskQuotient w₁ w₂ ≃ₜ
      TwoDiskQuotient (w₁.map fun p ↦ if p.1 = a then (p.1, !p.2) else p)
        (w₂.map fun p ↦ if p.1 = a then (p.1, !p.2) else p) := by
  let fl : ℕ × Bool → ℕ × Bool := fun p ↦ if p.1 = a then (p.1, !p.2) else p
  have hfst : ∀ p, (fl p).1 = p.1 := fun p ↦ by dsimp only [fl]; split_ifs <;> rfl
  have hsnd : ∀ p q, p.1 = q.1 → ((fl p).2 = (fl q).2 ↔ p.2 = q.2) := fun p q h ↦ by
    dsimp only [fl]; by_cases ha : p.1 = a <;> simp [ha, ← h]
  have hfl2 : ∀ p, fl (fl p) = p := fun ⟨x, b⟩ ↦ by dsimp only [fl]; split_ifs <;> simp_all
  have hstep : ∀ (u v : List (ℕ × Bool)) (x y),
      twoDiskRel u v x y → twoDiskRel (u.map fl) (v.map fl) x y := by
    rintro u v x y ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    have hl1 : u.length = (u.map fl).length := by simp
    have hl2 : v.length = (v.map fl).length := by simp
    let cI : Fin u.length ⊕ Fin v.length → Fin (u.map fl).length ⊕ Fin (v.map fl).length :=
      Sum.map (Fin.cast hl1) (Fin.cast hl2)
    have hcinj : Function.Injective cI :=
      Sum.map_injective.mpr ⟨(Fin.castOrderIso hl1).injective, (Fin.castOrderIso hl2).injective⟩
    have hentry : ∀ i, twoDiskEntry (u.map fl) (v.map fl) (cI i) = fl (twoDiskEntry u v i) :=
      fun i ↦ by cases i <;> simp [cI, twoDiskEntry]
    have harc : ∀ i s, twoDiskArc u v i s = twoDiskArc (u.map fl) (v.map fl) (cI i) s :=
      fun i s ↦ by
        cases i with
        | inl k => exact congrArg Sum.inl (polygonArc_cast hl1 k s)
        | inr k => exact congrArg Sum.inr (polygonArc_cast hl2 k s)
    have hb : (twoDiskEntry (u.map fl) (v.map fl) (cI i₁)).2 =
          (twoDiskEntry (u.map fl) (v.map fl) (cI i₂)).2 ↔
        (twoDiskEntry u v i₁).2 = (twoDiskEntry u v i₂).2 := by
      rw [hentry, hentry]; exact hsnd _ _ hlab
    refine ⟨cI i₁, cI i₂, t, fun h ↦ hne (hcinj h),
      by rw [hentry, hentry, hfst, hfst, hlab], harc i₁ t, ?_⟩
    simp only [hb]; split_ifs <;> exact harc i₂ _
  refine Homeomorph.Quotient.congrRight (eqvGen_map_iff (Equiv.refl _) (hstep w₁ w₂) ?_)
  intro y₁ y₂ hy
  have hmap2 : ∀ L : List (ℕ × Bool), (L.map fl).map fl = L := fun L ↦ by
    rw [List.map_map]; simp [Function.comp_def, hfl2]
  simpa [hmap2] using hstep (w₁.map fl) (w₂.map fl) y₁ y₂ hy

/-- **Core gluing theorem**: gluing two disks `P ++ [(c, false)]` and `[(c, true)] ++ Q` along
the shared opposite-orientation edge `c` produces `PolygonQuotient (P ++ Q)`. -/
private noncomputable def glueTwoDisksHomeomorph {P Q : List (ℕ × Bool)} {c : ℕ}
    (hP : P ≠ []) (hQ : Q ≠ []) (hc : ∀ p ∈ P ++ Q, p.1 ≠ c) :
    TwoDiskQuotient (P ++ [(c, false)]) ([(c, true)] ++ Q) ≃ₜ PolygonQuotient (P ++ Q) := by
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
    fun x ↦ pwlPQ (glueHalfDisks (Sum.map pwl₁ pwl₂ x))
  let qPQ : closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 → PolygonQuotient (P ++ Q) :=
    fun x ↦ polygonQuotientMk (P ++ Q) (glueMap x)
  have hD : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hglue_quot : IsQuotientMap glueMap :=
    pwlPQ.isQuotientMap.comp
      ((IsQuotientMap.of_surjective_continuous surjective_glueHalfDisks
        continuous_glueHalfDisks).comp (Homeomorph.sumCongr pwl₁ pwl₂).isQuotientMap)
  have hqPQ_quot : IsQuotientMap qPQ := (isQuotientMap_polygonQuotientMk (P ++ Q)).comp hglue_quot
  have hq2D_quot : IsQuotientMap (Quotient.mk (twoDiskSetoid w₁ w₂)) := isQuotientMap_quotient_mk'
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
    change pwlPQ (diskToUpper (pwl₁ (polygonArc w₁.length ⟨k.1, by rw [hw1_len]; omega⟩ t))) = _
    have hk : (k.1 : ℝ) + t.1 ≤ (P.length : ℝ) := by
      have : (k.1 : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast k.2
      linarith [t.2.2]
    have h0 : 0 ≤ (k.1 : ℝ) + t.1 := add_nonneg (Nat.cast_nonneg _) t.2.1
    rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt,
      show ((k.1 : ℝ) + t.1) / (w₁.length : ℝ) = ((k.1 : ℝ) + t.1) / ((P.length : ℝ) + 1) by
        rw [hw1_len]; push_cast; rfl,
      diskPwlHomeomorph_circlePt, circlePwlLift_first hPlen zero_lt_one h0 hk,
      diskToUpper_upper_circle (div_nonneg h0 (by linarith))
        ((div_le_iff₀ (by linarith)).mpr (by linarith)), hpwlPQ_first h0 hk]
    simp [List.length_append]
  have hpwl2_Q : ∀ (k : Fin Q.length) (t : Icc (0 : ℝ) 1),
      glueMap (Sum.inr (polygonArc w₂.length ⟨k.1 + 1, by rw [hw2_len]; omega⟩ t)) =
        polygonArc (P ++ Q).length ⟨P.length + k.1, by simp⟩ t := fun k t ↦ by
    change pwlPQ (diskToLower (pwl₂ (polygonArc w₂.length ⟨k.1 + 1, by rw [hw2_len]; omega⟩ t))) = _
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
      diskToLower_lower_circle (by linarith) (by linarith), hpwlPQ_second h0 hk]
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
  have hfrom_entry : ∀ k : Fin (P ++ Q).length, twoDiskEntry w₁ w₂ (fromPQ k) = (P ++ Q)[k.1] := by
    intro k; have hk2 := k.2; simp only [List.length_append] at hk2
    dsimp only [fromPQ]; split_ifs with hk
    · simp [twoDiskEntry, w₁, List.getElem_append_left hk]
    · simp only [twoDiskEntry, w₂, List.getElem_append_right (Nat.le_of_not_lt hk)]; simp
  have hfrom_arc : ∀ (k : Fin (P ++ Q).length) (t : Icc (0 : ℝ) 1),
      glueMap (twoDiskArc w₁ w₂ (fromPQ k) t) = polygonArc (P ++ Q).length k t := fun k t ↦ by
    have hk2 := k.2; simp only [List.length_append] at hk2
    dsimp only [fromPQ]; split_ifs with hk
    · exact hpwl1_P ⟨k.1, hk⟩ t
    · have hk' : (⟨P.length + (k.1 - P.length), by simp; omega⟩ : Fin (P ++ Q).length) = k :=
        Fin.ext (by dsimp only; omega)
      simpa [twoDiskArc, hk'] using hpwl2_Q ⟨k.1 - P.length, by omega⟩ t
  have hto_some : ∀ {i : Fin w₁.length ⊕ Fin w₂.length} {k : Fin (P ++ Q).length},
      toPQ i = some k → twoDiskEntry w₁ w₂ i = (P ++ Q)[k.1] ∧
        (∀ t, glueMap (twoDiskArc w₁ w₂ i t) = polygonArc (P ++ Q).length k t) ∧
        fromPQ k = i := by
    intro i k hik; cases i with
    | inl m =>
      have hm2 := m.2; dsimp only [toPQ] at hik; split_ifs at hik with hm
      injection hik with hk; subst hk
      exact ⟨by simp [twoDiskEntry, w₁, List.getElem_append_left hm],
        fun t ↦ hpwl1_P ⟨m.1, hm⟩ t, by simp [fromPQ, hm]⟩
    | inr m =>
      have hm2 := m.2; simp only [w₂, List.length_append, List.length_cons, List.length_nil] at hm2
      dsimp only [toPQ] at hik; split_ifs at hik with hm
      injection hik with hk; subst hk
      refine ⟨?_, fun t ↦ ?_, ?_⟩
      · simp only [twoDiskEntry, w₂, List.getElem_append_right (Nat.le_add_right P.length _),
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
      (twoDiskEntry w₁ w₂ i).1 = c := by
    intro i hi; cases i with
    | inl m =>
      have hm2 := m.2; dsimp only [toPQ] at hi; split_ifs at hi with hm
      have heq : m = ⟨P.length, by rw [hw1_len]; omega⟩ := Fin.ext (by dsimp only; omega)
      exact ⟨Or.inl (congrArg Sum.inl heq), by rw [heq]; simp [twoDiskEntry, w₁]⟩
    | inr m =>
      dsimp only [toPQ] at hi; split_ifs at hi with hm
      have heq : m = ⟨0, by rw [hw2_len]; omega⟩ := Fin.ext (by dsimp only; omega)
      exact ⟨Or.inr (congrArg Sum.inr heq), by rw [heq]; simp [twoDiskEntry, w₂]⟩
  refine homeomorphOfQuotientMaps hq2D_quot hqPQ_quot fun x₁ x₂ ↦ ?_
  rw [Quotient.eq (r := twoDiskSetoid w₁ w₂), polygonQuotientMk_eq_iff]
  change Relation.EqvGen (twoDiskRel w₁ w₂) x₁ x₂ ↔ _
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
          have hgl : glueMap (twoDiskArc w₁ w₂ i₁ t) =
              glueMap (if (twoDiskEntry w₁ w₂ i₁).2 = (twoDiskEntry w₁ w₂ i₂).2
                then twoDiskArc w₁ w₂ i₂ t else twoDiskArc w₁ w₂ i₂ (flipUnit t)) := by
            rcases (hto_none h1).1 with rfl | rfl <;> rcases (hto_none h2).1 with rfl | rfl
            · exact (hne rfl).elim
            · have hb1 : (twoDiskEntry w₁ w₂ (Sum.inl ⟨P.length, by rw [hw1_len]; omega⟩)).2 =
                  false := by simp [twoDiskEntry, w₁]
              have hb2 : (twoDiskEntry w₁ w₂ (Sum.inr ⟨0, by rw [hw2_len]; omega⟩)).2 =
                  true := by simp [twoDiskEntry, w₂]
              rw [hb1, hb2]; simp only [Bool.false_eq_true, ↓reduceIte]
              change pwlPQ (glueHalfDisks (Sum.inl (pwl₁ _))) =
                pwlPQ (glueHalfDisks (Sum.inr (pwl₂ _)))
              congr 1; rw [hpwl1_c t, hpwl2_c t]
              exact (glueHalfDisks_eq_iff _ _).mpr (Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩)
            · have hb1 : (twoDiskEntry w₁ w₂ (Sum.inr ⟨0, by rw [hw2_len]; omega⟩)).2 =
                  true := by simp [twoDiskEntry, w₂]
              have hb2 : (twoDiskEntry w₁ w₂ (Sum.inl ⟨P.length, by rw [hw1_len]; omega⟩)).2 =
                  false := by simp [twoDiskEntry, w₁]
              rw [hb1, hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
              change pwlPQ (glueHalfDisks (Sum.inr (pwl₂ _))) =
                pwlPQ (glueHalfDisks (Sum.inl (pwl₁ _)))
              congr 1
              have h2' := hpwl2_c (flipUnit t); rw [flipUnit_flipUnit] at h2'
              rw [h2', hpwl1_c (flipUnit t)]
              exact (glueHalfDisks_eq_iff _ _).mpr (Or.inr ⟨flipUnit t, Or.inr ⟨rfl, rfl⟩⟩)
            · exact (hne rfl).elim
          rw [hgl]; exact Relation.EqvGen.refl _
  · intro h
    have hfib : ∀ x y, glueMap x = glueMap y → Relation.EqvGen (twoDiskRel w₁ w₂) x y := by
      intro x y hxy
      rcases (glueHalfDisks_eq_iff _ _).mp (pwlPQ.injective hxy) with
          heq | ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [(Homeomorph.sumCongr pwl₁ pwl₂).injective heq]; exact Relation.EqvGen.refl _
      · have hx : x = Sum.inl (polygonArc w₁.length ⟨P.length, by rw [hw1_len]; omega⟩ t) :=
          (Homeomorph.sumCongr pwl₁ pwl₂).injective (h1.trans (congrArg Sum.inl (hpwl1_c t).symm))
        have hy : y = Sum.inr (polygonArc w₂.length ⟨0, by rw [hw2_len]; omega⟩ (flipUnit t)) :=
          (Homeomorph.sumCongr pwl₁ pwl₂).injective (h2.trans (congrArg Sum.inr (hpwl2_c t).symm))
        exact Relation.EqvGen.rel _ _
          ⟨Sum.inl ⟨P.length, by rw [hw1_len]; omega⟩, Sum.inr ⟨0, by rw [hw2_len]; omega⟩, t,
            by simp, by simp [twoDiskEntry, w₁, w₂], hx,
            by simp [twoDiskEntry, w₁, w₂, twoDiskArc, hy]⟩
      · have hy : y = Sum.inl (polygonArc w₁.length ⟨P.length, by rw [hw1_len]; omega⟩ t) :=
          (Homeomorph.sumCongr pwl₁ pwl₂).injective (h2.trans (congrArg Sum.inl (hpwl1_c t).symm))
        have hx : x = Sum.inr (polygonArc w₂.length ⟨0, by rw [hw2_len]; omega⟩ (flipUnit t)) :=
          (Homeomorph.sumCongr pwl₁ pwl₂).injective (h1.trans (congrArg Sum.inr (hpwl2_c t).symm))
        exact (Relation.EqvGen.rel _ _
          ⟨Sum.inl ⟨P.length, by rw [hw1_len]; omega⟩, Sum.inr ⟨0, by rw [hw2_len]; omega⟩, t,
            by simp, by simp [twoDiskEntry, w₁, w₂], hy,
            by simp [twoDiskEntry, w₁, w₂, twoDiskArc, hx]⟩).symm
    have hgen : ∀ u₁ u₂ : closedBall (0 : ℂ) 1, Relation.EqvGen (polygonRel (P ++ Q)) u₁ u₂ →
        ∀ y₁ y₂, glueMap y₁ = u₁ → glueMap y₂ = u₂ → Relation.EqvGen (twoDiskRel w₁ w₂) y₁ y₂ := by
      intro u₁ u₂ hu
      induction hu with
      | refl _ => intro y₁ y₂ h1 h2; exact hfib y₁ y₂ (h1.trans h2.symm)
      | symm _ _ _ ih => intro y₁ y₂ h1 h2; exact (ih y₂ y₁ h2 h1).symm
      | trans _ u₂ _ _ _ ih1 ih2 =>
        intro y₁ y₃ h1 h3
        obtain ⟨y₂, hy₂⟩ := hglue_quot.surjective u₂
        exact (ih1 y₁ y₂ h1 hy₂).trans _ _ _ (ih2 y₂ y₃ hy₂ h3)
      | rel _ _ huv =>
        intro y₁ y₂ h1 h2
        rcases (polygonRel_def _ _ _).mp huv with ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
        let a₁ := twoDiskArc w₁ w₂ (fromPQ k₁) t
        let a₂ := if (P ++ Q)[k₁.1].2 = (P ++ Q)[k₂.1].2
          then twoDiskArc w₁ w₂ (fromPQ k₂) t else twoDiskArc w₁ w₂ (fromPQ k₂) (flipUnit t)
        have ha1 : glueMap a₁ = polygonArc (P ++ Q).length k₁ t := hfrom_arc k₁ t
        have ha2 : glueMap a₂ = if (P ++ Q)[k₁.1].2 = (P ++ Q)[k₂.1].2
            then polygonArc (P ++ Q).length k₂ t
            else polygonArc (P ++ Q).length k₂ (flipUnit t) := by
          dsimp only [a₂]; split_ifs <;> exact hfrom_arc k₂ _
        have hrel : Relation.EqvGen (twoDiskRel w₁ w₂) a₁ a₂ :=
          Relation.EqvGen.rel _ _ ⟨fromPQ k₁, fromPQ k₂, t,
            fun h ↦ hne (by
              have := congrArg toPQ h; rw [hfrom_to, hfrom_to] at this; exact Option.some.inj this),
            by rw [hfrom_entry, hfrom_entry]; exact hlab, rfl,
            by dsimp only [a₂]; rw [hfrom_entry, hfrom_entry]⟩
        exact ((hfib y₁ a₁ (h1.trans ha1.symm)).trans _ _ _ hrel).trans _ _ _
          (hfib a₂ y₂ (ha2.trans h2.symm))
    exact hgen _ _ h x₁ x₂ rfl rfl

private noncomputable def glueTwoDisksSigned {A B : List (ℕ × Bool)} {a : ℕ} {s : Bool}
    (hA : A ≠ []) (hB : B ≠ []) (ha : ∀ p ∈ A ++ B, p.1 ≠ a) :
    TwoDiskQuotient (A ++ [(a, s)]) ([(a, !s)] ++ B) ≃ₜ PolygonQuotient (A ++ B) := by
  cases s with
  | false => exact glueTwoDisksHomeomorph hA hB ha
  | true =>
    have hmap : ∀ L : List (ℕ × Bool), (∀ p ∈ L, p.1 ≠ a) →
        (L.map fun p ↦ if p.1 = a then (p.1, !p.2) else p) = L := fun L hL ↦ by
      induction L with
      | nil => rfl
      | cons p t ih =>
        simp [hL p (by simp), ih fun q hq ↦ hL q (by simp [hq])]
    have eFlip := twoDiskFlipLabel (A ++ [(a, true)]) ([(a, false)] ++ B) a
    have h1 : ((A ++ [(a, true)]).map fun p ↦ if p.1 = a then (p.1, !p.2) else p) =
        A ++ [(a, false)] := by
      simp [hmap A fun p hp ↦ ha p (List.mem_append_left B hp)]
    have h2 : (([(a, false)] ++ B).map fun p ↦ if p.1 = a then (p.1, !p.2) else p) =
        [(a, true)] ++ B := by
      simp [hmap B fun p hp ↦ ha p (List.mem_append_right A hp)]
    rw [h1, h2] at eFlip
    exact eFlip.trans (glueTwoDisksHomeomorph hA hB ha)

/-! ### 4. Untwisted and Twisted Cut-and-Paste Homeomorphisms -/

/-- **Untwisted cut-and-paste**: cutting a polygon `[(a, s)] ++ A ++ [(a, !s)] ++ B` along a
fresh diagonal `c` and re-gluing along `a` yields `[(c, true)] ++ B ++ [(c, false)] ++ A`. -/
theorem polygonQuotient_cutPaste_untwisted {A B : List (ℕ × Bool)} {a c : ℕ} {s : Bool}
    (hc_ne : c ≠ a) (ha : ∀ p ∈ A ++ B, p.1 ≠ a) (hc : ∀ p ∈ A ++ B, p.1 ≠ c) :
    Nonempty (PolygonQuotient ([(a, s)] ++ A ++ [(a, !s)] ++ B) ≃ₜ
      PolygonQuotient ([(c, true)] ++ B ++ [(c, false)] ++ A)) := by
  have hc1 : ∀ p ∈ (A ++ [(a, !s)]) ++ (B ++ [(a, s)]), p.1 ≠ c := by
    intro p hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (h | rfl) | (h | rfl)
    · exact hc p (List.mem_append_left B h)
    · exact hc_ne.symm
    · exact hc p (List.mem_append_right A h)
    · exact hc_ne.symm
  have ha2 : ∀ p ∈ ([(c, true)] ++ B) ++ ([(c, false)] ++ A), p.1 ≠ a := by
    intro p hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | h) | (rfl | h)
    · exact hc_ne
    · exact ha p (List.mem_append_right A h)
    · exact hc_ne
    · exact ha p (List.mem_append_left B h)
  have e0 : PolygonQuotient ([(a, s)] ++ A ++ [(a, !s)] ++ B) ≃ₜ
      PolygonQuotient ((A ++ [(a, !s)]) ++ (B ++ [(a, s)])) := by
    have h := polygonQuotientRotateHomeomorph [(a, s)] (A ++ [(a, !s)] ++ B)
    rw [show [(a, s)] ++ (A ++ [(a, !s)] ++ B) = [(a, s)] ++ A ++ [(a, !s)] ++ B by
        simp [List.append_assoc],
      show (A ++ [(a, !s)] ++ B) ++ [(a, s)] = (A ++ [(a, !s)]) ++ (B ++ [(a, s)]) by
        simp [List.append_assoc]] at h
    exact h
  have e1 : PolygonQuotient ((A ++ [(a, !s)]) ++ (B ++ [(a, s)])) ≃ₜ
      TwoDiskQuotient (A ++ ([(a, !s)] ++ [(c, false)])) (([(c, true)] ++ B) ++ [(a, s)]) := by
    have h := (glueTwoDisksHomeomorph (P := A ++ [(a, !s)]) (Q := B ++ [(a, s)]) (c := c)
      (by simp) (by simp) hc1).symm
    rw [show (A ++ [(a, !s)]) ++ [(c, false)] = A ++ ([(a, !s)] ++ [(c, false)]) by
        simp [List.append_assoc],
      show [(c, true)] ++ (B ++ [(a, s)]) = ([(c, true)] ++ B) ++ [(a, s)] by simp] at h
    exact h
  have e2 : TwoDiskQuotient (A ++ ([(a, !s)] ++ [(c, false)])) (([(c, true)] ++ B) ++ [(a, s)]) ≃ₜ
      TwoDiskQuotient (([(c, true)] ++ B) ++ [(a, s)]) ([(a, !s)] ++ ([(c, false)] ++ A)) := by
    have h := (twoDiskSwap (A ++ ([(a, !s)] ++ [(c, false)]))
        (([(c, true)] ++ B) ++ [(a, s)])).trans
      (twoDiskRotateRight (([(c, true)] ++ B) ++ [(a, s)]) A ([(a, !s)] ++ [(c, false)]))
    rw [show ([(a, !s)] ++ [(c, false)]) ++ A = [(a, !s)] ++ ([(c, false)] ++ A) by simp] at h
    exact h
  have e3 : TwoDiskQuotient (([(c, true)] ++ B) ++ [(a, s)]) ([(a, !s)] ++ ([(c, false)] ++ A)) ≃ₜ
      PolygonQuotient ([(c, true)] ++ B ++ [(c, false)] ++ A) := by
    have h := glueTwoDisksSigned (A := [(c, true)] ++ B) (B := [(c, false)] ++ A) (a := a) (s := s)
      (by simp) (by simp) ha2
    rw [show ([(c, true)] ++ B) ++ ([(c, false)] ++ A) =
        [(c, true)] ++ B ++ [(c, false)] ++ A by simp [List.append_assoc]] at h
    exact h
  exact ⟨((e0.trans e1).trans e2).trans e3⟩

/-- **Twisted cut-and-paste**: cutting a polygon `[(a, s)] ++ A ++ [(a, s)] ++ B` along a fresh
diagonal `c`, reflecting one half-disk, and re-gluing along `a` yields a crosscap
`[(c, true), (c, true)] ++ invertWord A ++ B`. -/
theorem polygonQuotient_cutPaste_twisted {A B : List (ℕ × Bool)} {a c : ℕ} {s : Bool}
    (hc_ne : c ≠ a) (ha : ∀ p ∈ A ++ B, p.1 ≠ a) (hc : ∀ p ∈ A ++ B, p.1 ≠ c) :
    Nonempty (PolygonQuotient ([(a, s)] ++ A ++ [(a, s)] ++ B) ≃ₜ
      PolygonQuotient ([(c, true), (c, true)] ++ invertWord A ++ B)) := by
  have hc1 : ∀ p ∈ ([(a, s)] ++ A) ++ ([(a, s)] ++ B), p.1 ≠ c := by
    intro p hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | h) | (rfl | h)
    · exact hc_ne.symm
    · exact hc p (List.mem_append_left B h)
    · exact hc_ne.symm
    · exact hc p (List.mem_append_right A h)
  have ha2 : ∀ p ∈ ([(c, true)] ++ invertWord A) ++ (B ++ [(c, true)]), p.1 ≠ a := by
    intro p hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | h) | (h | rfl)
    · exact hc_ne
    · simp only [invertWord_def, List.mem_map, List.mem_reverse] at h
      rcases h with ⟨q, hq, rfl⟩; exact ha q (List.mem_append_left B hq)
    · exact ha p (List.mem_append_right A h)
    · exact hc_ne
  have e1 : PolygonQuotient ([(a, s)] ++ A ++ [(a, s)] ++ B) ≃ₜ
      TwoDiskQuotient (([(a, s)] ++ A) ++ [(c, false)]) ([(c, true)] ++ ([(a, s)] ++ B)) := by
    have h := (glueTwoDisksHomeomorph (P := [(a, s)] ++ A) (Q := [(a, s)] ++ B) (c := c)
      (by simp) (by simp) hc1).symm
    rw [show ([(a, s)] ++ A) ++ ([(a, s)] ++ B) = [(a, s)] ++ A ++ [(a, s)] ++ B by
        simp [List.append_assoc]] at h
    exact h
  have e2 : TwoDiskQuotient (([(a, s)] ++ A) ++ [(c, false)]) ([(c, true)] ++ ([(a, s)] ++ B)) ≃ₜ
      TwoDiskQuotient (([(c, true)] ++ invertWord A) ++ [(a, !s)])
        ([(a, s)] ++ (B ++ [(c, true)])) := by
    have hI := twoDiskInvertLeft (([(a, s)] ++ A) ++ [(c, false)]) ([(c, true)] ++ ([(a, s)] ++ B))
    rw [show invertWord (([(a, s)] ++ A) ++ [(c, false)]) =
        ([(c, true)] ++ invertWord A) ++ [(a, !s)] by simp [invertWord_def]] at hI
    have h := hI.trans (twoDiskRotateRight (([(c, true)] ++ invertWord A) ++ [(a, !s)])
      [(c, true)] ([(a, s)] ++ B))
    rw [show ([(a, s)] ++ B) ++ [(c, true)] = [(a, s)] ++ (B ++ [(c, true)]) by simp] at h
    exact h
  have e3 : TwoDiskQuotient (([(c, true)] ++ invertWord A) ++ [(a, !s)])
        ([(a, s)] ++ (B ++ [(c, true)])) ≃ₜ
      PolygonQuotient (([(c, true)] ++ invertWord A ++ B) ++ [(c, true)]) := by
    have h := glueTwoDisksSigned (A := [(c, true)] ++ invertWord A) (B := B ++ [(c, true)])
      (a := a) (s := !s) (by simp) (by simp) ha2
    rw [show (!(!s)) = s from Bool.not_not s,
      show ([(c, true)] ++ invertWord A) ++ (B ++ [(c, true)]) =
        ([(c, true)] ++ invertWord A ++ B) ++ [(c, true)] by simp [List.append_assoc]] at h
    exact h
  have e4 : PolygonQuotient (([(c, true)] ++ invertWord A ++ B) ++ [(c, true)]) ≃ₜ
      PolygonQuotient ([(c, true), (c, true)] ++ invertWord A ++ B) := by
    have h := polygonQuotientRotateHomeomorph ([(c, true)] ++ invertWord A ++ B) [(c, true)]
    rw [show [(c, true)] ++ ([(c, true)] ++ invertWord A ++ B) =
        [(c, true), (c, true)] ++ invertWord A ++ B by simp] at h
    exact h
  exact ⟨((e1.trans e2).trans e3).trans e4⟩

end Homeomorph.MappingClassGroup
