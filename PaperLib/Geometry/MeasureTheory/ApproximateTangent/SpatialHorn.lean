/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Three-Dimensional Horn Counterexample to Pointwise Tangent Uniqueness

Constructs the dyadic parabolic strip-horn `PaperLib.Geometry.MeasureTheory.spatialTangentHorn` in
`EuclideanSpace ℝ (Fin 3)` of Borel-measurable, strictly countably `2`-rectifiable structure and
exact `2`-dimensional Euclidean Hausdorff measure `1 / 6`, admitting two distinct approximate
tangent `2`-planes (`PaperLib.Geometry.MeasureTheory.spatialPlaneXY` and
`PaperLib.Geometry.MeasureTheory.spatialPlaneXZ`) at `0`. This demonstrates sharpness of
`IsApproximateTangentPlaneAt.unique_of_le_one` and the necessity of the `μHE[k]`-almost-everywhere
quantifier in approximate tangent plane uniqueness for countably `k`-rectifiable sets.

## Main definitions

* `PaperLib.Geometry.MeasureTheory.spatialHornStrip`: individual horizontal rectangular strip at
  dyadic level `m` and height index `j` in `ℝ³`.
* `PaperLib.Geometry.MeasureTheory.spatialTangentHorn`: dyadic parabolic strip-horn formed by the
  union of `spatialHornStrip m j.val` over `m : ℕ` and `j : Fin (2 ^ m)`.
* `PaperLib.Geometry.MeasureTheory.spatialPlaneXY`: horizontal `(x₁, x₂)`-plane
  `{p ∈ ℝ³ | p 2 = 0}`.
* `PaperLib.Geometry.MeasureTheory.spatialPlaneXZ`: vertical `(x₁, x₃)`-plane
  `{p ∈ ℝ³ | p 1 = 0}`.

## Main results

* `PaperLib.Geometry.MeasureTheory.spatialHornStrip_def`,
  `PaperLib.Geometry.MeasureTheory.mem_spatialHornStrip`,
  `PaperLib.Geometry.MeasureTheory.spatialTangentHorn_def`,
  `PaperLib.Geometry.MeasureTheory.mem_spatialTangentHorn`,
  `PaperLib.Geometry.MeasureTheory.spatialPlaneXY_def`,
  `PaperLib.Geometry.MeasureTheory.mem_spatialPlaneXY`,
  `PaperLib.Geometry.MeasureTheory.spatialPlaneXZ_def`,
  `PaperLib.Geometry.MeasureTheory.mem_spatialPlaneXZ`: definitional and membership
  characterizations for the strips, strip-horn, and coordinate `2`-planes.
* `PaperLib.Geometry.MeasureTheory.measurableSet_spatialTangentHorn`,
  `PaperLib.Geometry.MeasureTheory.isCountableLipschitzImage_spatialTangentHorn`,
  `PaperLib.Geometry.MeasureTheory.euclideanHausdorffMeasure_spatialTangentHorn`: Borel
  measurability, strict countable `2`-rectifiability, and exact `μHE[2]`-measure `1 / 6`.
* `PaperLib.Geometry.MeasureTheory.spatialPlaneXY_ne_spatialPlaneXZ`,
  `PaperLib.Geometry.MeasureTheory.isApproximateTangentPlaneAt_spatialTangentHorn_spatialPlaneXY`,
  `PaperLib.Geometry.MeasureTheory.isApproximateTangentPlaneAt_spatialTangentHorn_spatialPlaneXZ`:
  distinctness of `spatialPlaneXY` and `spatialPlaneXZ` and failure of pointwise approximate tangent
  `2`-plane uniqueness at `0`.

## References

* [H. Federer, *Geometric Measure Theory*][Federer1996] (1996), Classics in Mathematics,
  Springer-Verlag Berlin Heidelberg, §§3.2.16–3.2.19, doi:10.1007/978-3-642-62010-2.
* [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995] (1995), Cambridge
  Studies in Advanced Mathematics 44, Cambridge University Press, Ch. 15 (§§15.11–15.19),
  ISBN 0-521-46576-1, doi:10.1017/CBO9780511623813.
* [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of
  Functions*][lawrenceronald2025] (2nd ed., 2025), Textbooks in Mathematics, CRC Press, Ch. 2,
  ISBN 978-1-032-94644-3, doi:10.1201/9781003583004, Zbl 1569.28001.

## Tags

geometric measure theory, approximate tangent plane, rectifiable set, counterexample, Hausdorff
measure
-/

public section

open Set Filter Metric Module Topology MeasureTheory Measure
open scoped ENNReal

namespace PaperLib.Geometry.MeasureTheory

/-! ### Strips, Strip-Horn, and Coordinate Planes -/

/-- Individual horizontal rectangular strip at dyadic level `m` and height index `j` in `ℝ³`. -/
def spatialHornStrip (m j : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Ioc ((2 : ℝ)⁻¹ ^ (m + 1)) ((2 : ℝ)⁻¹ ^ m) ∧
    p 1 ∈ Icc 0 ((4 : ℝ)⁻¹ ^ (m + 1)) ∧
    p 2 = (j : ℝ) * (2 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ (m + 1)}

/-- Dyadic parabolic strip-horn in `ℝ³` admitting two approximate tangent `2`-planes at `0`. -/
def spatialTangentHorn : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ m : ℕ, ⋃ j : Fin (2 ^ m), spatialHornStrip m j.val

/-- The horizontal `(x₁, x₂)`-plane `{p ∈ ℝ³ | p 2 = 0}`. -/
noncomputable def spatialPlaneXY : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap

/-- The vertical `(x₁, x₃)`-plane `{p ∈ ℝ³ | p 1 = 0}`. -/
noncomputable def spatialPlaneXZ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.ker (EuclideanSpace.proj (1 : Fin 3)).toLinearMap

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.spatialHornStrip`. -/
theorem spatialHornStrip_def (m j : ℕ) : spatialHornStrip m j =
    {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Ioc ((2 : ℝ)⁻¹ ^ (m + 1)) ((2 : ℝ)⁻¹ ^ m) ∧
      p 1 ∈ Icc 0 ((4 : ℝ)⁻¹ ^ (m + 1)) ∧
      p 2 = (j : ℝ) * (2 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ (m + 1)} := by
  rfl

/-- Membership characterization of `PaperLib.Geometry.MeasureTheory.spatialHornStrip`. -/
@[grind =]
theorem mem_spatialHornStrip {m j : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ spatialHornStrip m j ↔ p 0 ∈ Ioc ((2 : ℝ)⁻¹ ^ (m + 1)) ((2 : ℝ)⁻¹ ^ m) ∧
      p 1 ∈ Icc 0 ((4 : ℝ)⁻¹ ^ (m + 1)) ∧
      p 2 = (j : ℝ) * (2 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ (m + 1) := by
  exact Iff.rfl

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.spatialTangentHorn`. -/
theorem spatialTangentHorn_def :
    spatialTangentHorn = ⋃ m : ℕ, ⋃ j : Fin (2 ^ m), spatialHornStrip m j.val := by
  rfl

/-- Membership characterization of `PaperLib.Geometry.MeasureTheory.spatialTangentHorn`. -/
theorem mem_spatialTangentHorn {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ spatialTangentHorn ↔ ∃ (m : ℕ) (j : Fin (2 ^ m)), p ∈ spatialHornStrip m j.val := by
  simp only [spatialTangentHorn_def, mem_iUnion]

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.spatialPlaneXY`. -/
theorem spatialPlaneXY_def :
    spatialPlaneXY = LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap := by
  rfl

/-- Membership characterization of `PaperLib.Geometry.MeasureTheory.spatialPlaneXY`. -/
@[simp, grind =]
theorem mem_spatialPlaneXY {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ spatialPlaneXY ↔ p 2 = 0 := by
  exact Iff.rfl

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.spatialPlaneXZ`. -/
theorem spatialPlaneXZ_def :
    spatialPlaneXZ = LinearMap.ker (EuclideanSpace.proj (1 : Fin 3)).toLinearMap := by
  rfl

/-- Membership characterization of `PaperLib.Geometry.MeasureTheory.spatialPlaneXZ`. -/
@[simp, grind =]
theorem mem_spatialPlaneXZ {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ spatialPlaneXZ ↔ p 1 = 0 := by
  exact Iff.rfl

/-! ### Measurability, Strict Rectifiability, and Hausdorff Measure -/

private lemma isometry_planeXY_lift (z : ℝ) : Isometry (fun u : EuclideanSpace ℝ (Fin 2) ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![u 0, u 1, z]) :=
  Isometry.of_dist_eq fun _ _ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
    simp

private lemma spatialHornStrip_eq_image (m j : ℕ) : spatialHornStrip m j =
    (fun u : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![u 0, u 1, (j : ℝ) * (2 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ (m + 1)]) ''
      {u | u 0 ∈ Ioc ((2 : ℝ)⁻¹ ^ (m + 1)) ((2 : ℝ)⁻¹ ^ m) ∧
        u 1 ∈ Icc 0 ((4 : ℝ)⁻¹ ^ (m + 1))} := by
  ext p
  refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨hp0, hp1, hp2⟩ := mem_spatialHornStrip.mp hp
    refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1], ⟨hp0, hp1⟩, ?_⟩
    ext i
    fin_cases i <;> [rfl; rfl; exact hp2.symm]
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    exact mem_spatialHornStrip.mpr ⟨hu0, hu1, rfl⟩

private lemma measurableSet_spatialHornStrip (m j : ℕ) :
    MeasurableSet (spatialHornStrip m j) := by
  have heq : spatialHornStrip m j =
      ((fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) ⁻¹' Ioc ((2 : ℝ)⁻¹ ^ (m + 1)) ((2 : ℝ)⁻¹ ^ m) ∩
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) ⁻¹' Icc 0 ((4 : ℝ)⁻¹ ^ (m + 1))) ∩
        {p : EuclideanSpace ℝ (Fin 3) |
          p 2 = (j : ℝ) * (2 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ (m + 1)} := by
    ext p
    simp only [mem_spatialHornStrip, mem_inter_iff, mem_preimage, mem_ofPred_eq, and_assoc]
  exact heq ▸ ((measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)).inter
    (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 2).measurable measurable_const)

/-- `spatialTangentHorn` is Borel measurable in `EuclideanSpace ℝ (Fin 3)`. -/
@[measurability]
theorem measurableSet_spatialTangentHorn : MeasurableSet spatialTangentHorn :=
  MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun j ↦ measurableSet_spatialHornStrip m j.val

/-- `spatialTangentHorn` is strictly countably `2`-rectifiable in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCountableLipschitzImage_spatialTangentHorn :
    IsCountableLipschitzImage 2 spatialTangentHorn :=
  IsCountableLipschitzImage.iUnion fun m ↦ IsCountableLipschitzImage.iUnion fun j ↦
    spatialHornStrip_eq_image m j.val ▸ IsCountableLipschitzImage.of_lipschitzOnWith
      (isometry_planeXY_lift _).lipschitzWith.lipschitzOnWith

private lemma euclideanHausdorffMeasure_spatialHornStrip (m j : ℕ) :
    μHE[2] (spatialHornStrip m j) = ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 8 : ℝ) ^ m) := by
  let a := (2 : ℝ)⁻¹ ^ (m + 1)
  let b := (2 : ℝ)⁻¹ ^ m
  let d := (4 : ℝ)⁻¹ ^ (m + 1)
  have hab : a ≤ b := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
  let R : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 ∈ Ioc a b ∧ u 1 ∈ Icc 0 d}
  have hRm : MeasurableSet R :=
    (measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' R =
      Set.pi univ (Fin.cons (Ioc a b) (Fin.cons (Icc 0 d) finZeroElim)) := by
    ext x
    simp [R, Fin.forall_fin_two]
  rw [spatialHornStrip_eq_image, (isometry_planeXY_lift _).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    ← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hRm.nullMeasurableSet, hpre,
    volume_pi_pi, Fin.prod_univ_two]
  simp only [Fin.cons_zero, Fin.cons_one, Real.volume_Ioc, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
  congr 1
  dsimp only [a, b, d]
  rw [show ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ (m + 1)) * (4 : ℝ)⁻¹ ^ (m + 1) =
    (1 / 8 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ m) by ring, ← mul_pow]
  norm_num

private lemma pairwiseDisjoint_spatialHornStrip : Pairwise fun p₁ p₂ : Σ m : ℕ, Fin (2 ^ m) ↦
    Disjoint (spatialHornStrip p₁.1 p₁.2.val) (spatialHornStrip p₂.1 p₂.2.val) := by
  rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ hne
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨hp₁_0, -, hp₁_2⟩ := mem_spatialHornStrip.mp hp₁
  obtain ⟨hp₂_0, -, hp₂_2⟩ := mem_spatialHornStrip.mp hp₂
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have hle : (2 : ℝ)⁻¹ ^ m₂ ≤ (2 : ℝ)⁻¹ ^ (m₁ + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    linarith [hp₁_0.1, hp₂_0.2]
  · apply hne
    congr 1
    apply Fin.ext
    have heq := hp₁_2.symm.trans hp₂_2
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m₁ * (4 : ℝ)⁻¹ ^ (m₁ + 1) := by positivity
    exact_mod_cast (by nlinarith : (j₁.val : ℝ) = (j₂.val : ℝ))
  · have hle : (2 : ℝ)⁻¹ ^ m₁ ≤ (2 : ℝ)⁻¹ ^ (m₂ + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
    linarith [hp₂_0.1, hp₁_0.2]

private lemma euclideanHausdorffMeasure_spatialHornLevel (m : ℕ) :
    μHE[2] (⋃ j : Fin (2 ^ m), spatialHornStrip m j.val) =
      ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m) := by
  rw [measure_iUnion (fun i j hij ↦ @pairwiseDisjoint_spatialHornStrip ⟨m, i⟩ ⟨m, j⟩
    (fun h ↦ hij (by simpa using h))) (fun j ↦ measurableSet_spatialHornStrip m j.val),
    tsum_fintype]
  simp_rw [euclideanHausdorffMeasure_spatialHornStrip]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (2 : ℝ) ^ m * (1 / 8 * (1 / 8) ^ m) = 1 / 8 * (2 * (1 / 8 : ℝ)) ^ m by
    rw [mul_pow]; ring]
  norm_num

/-- The `2`-dimensional Euclidean Hausdorff measure of `spatialTangentHorn` equals `1 / 6`. -/
theorem euclideanHausdorffMeasure_spatialTangentHorn : μHE[2] spatialTangentHorn = 1 / 6 := by
  have hdisj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (⋃ j : Fin (2 ^ m₁), spatialHornStrip m₁ j.val)
      (⋃ j : Fin (2 ^ m₂), spatialHornStrip m₂ j.val) := fun m₁ m₂ hne ↦
    Set.disjoint_iUnion_left.mpr fun i ↦ Set.disjoint_iUnion_right.mpr fun j ↦
      @pairwiseDisjoint_spatialHornStrip ⟨m₁, i⟩ ⟨m₂, j⟩ fun h ↦ hne (congrArg Sigma.fst h)
  rw [spatialTangentHorn_def, measure_iUnion hdisj
    (fun m ↦ MeasurableSet.iUnion fun j ↦ measurableSet_spatialHornStrip m j.val)]
  simp_rw [euclideanHausdorffMeasure_spatialHornLevel]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 / 8 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 6 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-! ### Failure of Pointwise Approximate Tangent Uniqueness -/

/-- The coordinate planes `spatialPlaneXY` and `spatialPlaneXZ` are distinct. -/
theorem spatialPlaneXY_ne_spatialPlaneXZ : spatialPlaneXY ≠ spatialPlaneXZ := fun h ↦ by
  have hmem : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ spatialPlaneXY := by simp
  rw [h] at hmem
  have h0 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = 0 := mem_spatialPlaneXZ.mp hmem
  simp at h0

private lemma norm_and_coord_of_mem_spatialHornStrip {m : ℕ} {j : Fin (2 ^ m)}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ spatialHornStrip m j.val) :
    ‖p‖ ≤ 2 * (2 : ℝ)⁻¹ ^ m ∧ |p 1| ≤ ‖p‖ ^ 2 ∧ |p 2| ≤ ‖p‖ ^ 2 := by
  obtain ⟨hp0, hp1, hp2⟩ := mem_spatialHornStrip.mp hp
  have hp0_pos : 0 ≤ p 0 := le_trans (by positivity) hp0.1.le
  have h1_bound : |p 1| ≤ (4 : ℝ)⁻¹ ^ (m + 1) := by
    rw [abs_of_nonneg hp1.1]
    exact hp1.2
  have h2_bound : |p 2| ≤ (4 : ℝ)⁻¹ ^ (m + 1) := by
    have hj_le : (j.val : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast j.isLt.le
    rw [abs_of_nonneg (by rw [hp2]; positivity), hp2]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_le (by positivity))
      (by positivity)).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul])
  have h4_le_2 : (4 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ m :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)).trans (by gcongr; norm_num)
  have h4_le_sq : (4 : ℝ)⁻¹ ^ (m + 1) ≤ ‖p‖ ^ 2 := by
    have hpow : ((2 : ℝ)⁻¹ ^ (m + 1)) ^ 2 = (4 : ℝ)⁻¹ ^ (m + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    refine (hpow ▸ pow_le_pow_left₀ (by positivity) hp0.1.le 2).trans ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  refine ⟨(sq_le_sq₀ (norm_nonneg p) (by positivity)).mp ?_,
    h1_bound.trans h4_le_sq, h2_bound.trans h4_le_sq⟩
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  have h0 : |p 0| ^ 2 ≤ ((2 : ℝ)⁻¹ ^ m) ^ 2 := by
    rw [abs_of_nonneg hp0_pos]
    exact pow_le_pow_left₀ hp0_pos hp0.2 2
  nlinarith [pow_le_pow_left₀ (abs_nonneg (p 1)) (h1_bound.trans h4_le_2) 2,
    pow_le_pow_left₀ (abs_nonneg (p 2)) (h2_bound.trans h4_le_2) 2]

private lemma isApproximateTangentPlaneAt_spatialTangentHorn_ker_proj (i : Fin 3)
    (hi : i = 1 ∨ i = 2) : IsApproximateTangentPlaneAt 2 spatialTangentHorn 0
      (LinearMap.ker
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap) := by
  rw [isApproximateTangentPlaneAt_iff]
  -- Step 1: verify `finrank ℝ (ker (proj i)) = 2` via rank-nullity.
  have hdim : finrank ℝ ↥(LinearMap.ker
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap) = 2 := by
    have hsurj : Function.Surjective
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap :=
      fun t ↦ ⟨EuclideanSpace.single i t, by simp⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at hrank
    omega
  refine ⟨hdim, ?_, fun ε hε ↦ ?_⟩
  -- Step 2: bound upper `2`-density at `0` from below along `rseq N = 2 * 2⁻¹ ^ N`.
  · let rseq (N : ℕ) : ℝ := 2 * (2 : ℝ)⁻¹ ^ N
    let c : ℝ≥0∞ := ENNReal.ofReal (1 / (32 * Real.pi))
    have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
    have hr_pos (N : ℕ) : 0 < rseq N := by dsimp only [rseq]; positivity
    have hr_lim : Tendsto rseq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa [rseq] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2, Eventually.of_forall hr_pos⟩
    have hbound (N : ℕ) : c ≤ μHE[2] (spatialTangentHorn ∩ closedBall 0 (rseq N)) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (rseq N)) := by
      have hsub : (⋃ j : Fin (2 ^ N), spatialHornStrip N j.val) ⊆
          spatialTangentHorn ∩ closedBall 0 (rseq N) := fun p hp ↦ by
        obtain ⟨j, hpm⟩ := mem_iUnion.mp hp
        exact ⟨mem_spatialTangentHorn.mpr ⟨N, j, hpm⟩,
          mem_closedBall_zero_iff.mpr (norm_and_coord_of_mem_spatialHornStrip hpm).1⟩
      have hmeas_ge := (euclideanHausdorffMeasure_spatialHornLevel N).symm.trans_le
        (measure_mono hsub)
      have hvol : volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (rseq N)) =
          ENNReal.ofReal (4 * Real.pi * (1 / 4 : ℝ) ^ N) := by
        rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (hr_pos N).le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [rseq]
        rw [show (2 * (2 : ℝ)⁻¹ ^ N) ^ 2 * Real.pi = 4 * Real.pi * ((2 : ℝ)⁻¹ ^ 2) ^ N by
          rw [mul_pow, pow_right_comm]; ring]
        norm_num
      rw [hvol, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      refine le_trans ?_ hmeas_ge
      dsimp only [c]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by have := Real.pi_ne_zero; field_simp; ring))
    have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ), c ≤ μHE[2] (spatialTangentHorn ∩ closedBall 0 r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := fun hev ↦
      ((hr_lim.eventually hev).and (Eventually.of_forall hbound)).exists.elim
        fun _ ⟨h1, h2⟩ ↦ h1 h2
    exact lt_of_lt_of_le (ENNReal.half_pos hc_pos.ne')
      (le_limsup_of_frequently_le (hfreq.mono fun _ hr ↦
        (ENNReal.half_lt_self hc_pos.ne' ENNReal.ofReal_ne_top).le.trans hr))
  -- Step 3: show the exterior-cone intersection vanishes for `r ∈ (0, ε)`.
  · refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
    filter_upwards [Ioo_mem_nhdsGT hε] with r ⟨_, hrε⟩
    have hempty : {z ∈ spatialTangentHorn ∩ closedBall 0 r | ε * dist z 0 < infDist (z - 0)
        (LinearMap.ker (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap :
          Set (EuclideanSpace ℝ (Fin 3)))} = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨⟨hzH, hzB⟩, hlt⟩ ↦ not_lt_of_ge (by
        rw [sub_zero, dist_zero_right]
        obtain ⟨m, j, hzm⟩ := mem_spatialTangentHorn.mp hzH
        have hcoord : |z i| ≤ ‖z‖ ^ 2 := by
          rcases hi with rfl | rfl
          · exact (norm_and_coord_of_mem_spatialHornStrip hzm).2.1
          · exact (norm_and_coord_of_mem_spatialHornStrip hzm).2.2
        let q : EuclideanSpace ℝ (Fin 3) := z - EuclideanSpace.single i (z i)
        have hq : q ∈ LinearMap.ker
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap := by simp [q]
        calc infDist z _ ≤ dist z q := infDist_le_dist_of_mem hq
          _ = |z i| := by
              rw [show dist z q = ‖EuclideanSpace.single i (z i)‖ by simp [q],
                PiLp.norm_single, Real.norm_eq_abs]
          _ ≤ ‖z‖ * ‖z‖ := hcoord.trans_eq (sq ‖z‖)
          _ ≤ r * ‖z‖ := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hzB) (norm_nonneg z)
          _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hrε.le (norm_nonneg z)) hlt
    change μHE[2] _ / _ = 0
    rw [hempty, measure_empty, ENNReal.zero_div]

/-- `spatialPlaneXY` is an approximate tangent `2`-plane of `spatialTangentHorn` at `0`. -/
theorem isApproximateTangentPlaneAt_spatialTangentHorn_spatialPlaneXY :
    IsApproximateTangentPlaneAt 2 spatialTangentHorn 0 spatialPlaneXY :=
  isApproximateTangentPlaneAt_spatialTangentHorn_ker_proj 2 (Or.inr rfl)

/-- `spatialPlaneXZ` is an approximate tangent `2`-plane of `spatialTangentHorn` at `0`. -/
theorem isApproximateTangentPlaneAt_spatialTangentHorn_spatialPlaneXZ :
    IsApproximateTangentPlaneAt 2 spatialTangentHorn 0 spatialPlaneXZ :=
  isApproximateTangentPlaneAt_spatialTangentHorn_ker_proj 1 (Or.inl rfl)

end PaperLib.Geometry.MeasureTheory
