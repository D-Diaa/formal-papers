module

public import TauCeti.AlgebraicTopology.Disk.Reattachment
public import TauCeti.Topology.Homotopy.Extension.NDRPair

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

import all TauCeti.Analysis.Normed.Module.Ball.Radial.Push

/-!
# Cofibration and Homotopy Extension Properties of Euclidean Disks

This module equips the boundary sphere `Set.range (TopCat.diskBoundaryInclusion n)` of the
`n`-dimensional Euclidean disk `TopCat.disk n` with explicit, choice-free neighbourhood deformation
retract (`TauCeti.NDRPair`) data for all `n : ℕ` (including `n = 0`), and deduces its homotopy
extension and relative pair-compression consequences under standard Lean axioms.

Specifically:
1. We establish the global real formula `min 1 (max 0 (2 - 2 * ‖w.down.1‖))` and sharp zero-set
   and sublevel characterizations of `TauCeti.TopCat.reattachmentTime` on `TopCat.disk n`, prove
   both the global singularity-free formula `(1 - t) • w + t • (max (1 / 2) ‖w‖)⁻¹ • w` and the
   piecewise nonzero/centre formulas for `TauCeti.TopCat.diskRadialPush n` at radius `1 / 2`, and
   assemble the explicit NDR pair `TopCat.diskBoundaryNDRPair n`. Taking products via
   `TauCeti.NDRPair.prod` yields explicit NDR data `TopCat.diskProdBoundaryNDRPair m n` and the
   homotopy extension property for `(∂𝔻 m × 𝔻 n) ∪ (𝔻 m × ∂𝔻 n)` inside `𝔻 m × 𝔻 n`.
2. We deduce universe-polymorphic boundary homotopy extension
   (`TopCat.exists_homotopy_extension_diskBoundary`), bundled `ContinuousMap.Homotopy` lifting
   across `TopCat.diskBoundaryInclusion n`
   (`TopCat.Hom.exists_homotopy_of_diskBoundaryInclusion_comp_eq`), and homotopy invariance of
   extendability over the disk (`TopCat.Hom.exists_diskBoundaryInclusion_comp_eq_iff_of_homotopic`).
3. We prove relative compression of disk maps modulo the boundary sphere
   (`TopCat.exists_homotopicRel_range_diskBoundaryInclusion`) directly from the explicit cylinder
   retraction of `TopCat.diskBoundaryNDRPair n` and convexity of the closed unit ball, together
   with positive and negative witnesses on nontrivial disks and boundary spheres.

## Main declarations

- `TopCat.coe_reattachmentTime`, `TopCat.reattachmentTime_eq_zero_iff`,
  `TopCat.reattachmentTime_eq_one_iff`, `TopCat.reattachmentTime_lt_one_iff`:
  global real formula and sharp zero-set and radial sublevel characterizations of
  `TauCeti.TopCat.reattachmentTime`.
- `TopCat.reattachmentTime_diskCenter`,
  `TopCat.reattachmentTime_diskBoundaryInclusion_lt_one`,
  `TopCat.reattachmentTime_disk_one_witness`: centre evaluation, boundary sublevel bound,
  and non-tautology witness on `TopCat.disk 1`.
- `TopCat.diskRadialPush_diskCenter`,
  `TopCat.coe_diskRadialPush_half_apply_down`,
  `TopCat.coe_diskRadialPush_half_of_ne_diskCenter`: centre fixed-point identity and global
  singularity-free and piecewise nonzero formulas for `TauCeti.TopCat.diskRadialPush n` at radius
  `1 / 2`.
- `TopCat.diskBoundaryNDRPair`, `TopCat.diskBoundaryNDRPair_def`,
  `TopCat.diskBoundaryNDRPair_control_apply`, `TopCat.coe_diskBoundaryNDRPair_control_apply`,
  `TopCat.diskBoundaryNDRPair_deformation_apply`,
  `TopCat.coe_diskBoundaryNDRPair_deformation_apply_down`,
  `TopCat.coe_diskBoundaryNDRPair_deformation_of_ne_diskCenter`,
  `TopCat.diskBoundaryNDRPair_deformation_diskCenter`: explicit `TauCeti.NDRPair` structure for
  `Set.range (TopCat.diskBoundaryInclusion n)` in `TopCat.disk n` and explicit real/vector
  evaluation formulas for its control map and deformation.
- `TopCat.hasHomotopyExtensionProperty_range_diskBoundaryInclusion`,
  `TopCat.diskBoundaryNDRPair_one_collar_witness`: the boundary sphere has the homotopy extension
  property in `TopCat.disk n`, together with an interior collar-deformation witness on
  `TopCat.disk 1`.
- `TopCat.diskProdBoundaryNDRPair`, `TopCat.hasHomotopyExtensionProperty_diskProdBoundary`,
  `TopCat.diskProdBoundaryNDRPair_one_witness`: product NDR data, homotopy extension property for
  `(∂𝔻 m × 𝔻 n) ∪ (𝔻 m × ∂𝔻 n)` in `TopCat.disk m × TopCat.disk n`, and a nontrivial witness on
  `TopCat.disk 1 × TopCat.disk 1`.
- `TopCat.exists_homotopy_extension_diskBoundary`: extending homotopies from
  `TopCat.diskBoundary n` to `TopCat.disk n` into arbitrary topological spaces.
- `TopCat.Hom.exists_homotopy_of_diskBoundaryInclusion_comp_eq`,
  `TopCat.Hom.exists_diskBoundaryInclusion_comp_eq_iff_of_homotopic`,
  `TopCat.Hom.exists_diskBoundaryInclusion_comp_eq_const_two`,
  `TopCat.Hom.not_exists_diskBoundaryInclusion_comp_eq_id_two`: bundled `TopCat` homotopy lifting,
  homotopy invariance of disk extensions, and positive/negative witnesses on
  `TopCat.diskBoundary 2 ⟶ TopCat.diskBoundary 2`.
- `TopCat.exists_homotopicRel_range_diskBoundaryInclusion`,
  `TopCat.exists_homotopicRel_range_diskBoundaryInclusion_two_witness`,
  `TopCat.not_exists_homotopicRel_id_range_diskBoundaryInclusion_two`: compressing maps
  `TopCat.disk n → Y` into `B ⊆ Y` relative to `Set.range (TopCat.diskBoundaryInclusion n)` and
  positive/negative witnesses on `TopCat.disk 2`.
-/

public section

open CategoryTheory Metric Set unitInterval

universe u

namespace TopCat

open TauCeti (NDRPair HasHomotopyExtensionProperty diskCenter coe_diskCenter_down
  diskCenter_notMem_range_diskBoundaryInclusion mem_range_diskBoundaryInclusion_iff
  radialPush radialRetraction radialPush_of_norm_eq_zero max_norm_smul_radialRetraction
  cylinderExtensionDomain mem_cylinderExtensionDomain_of_mem mem_cylinderExtensionDomain_iff
  noRetraction_diskBoundary)
open TauCeti.TopCat (reattachmentTime reattachmentTime_of_norm_le
  coe_reattachmentTime_of_le_norm reattachmentTime_diskBoundaryInclusion
  continuous_reattachmentTime diskRadialPush coe_diskRadialPush_apply_down
  diskRadialPush_zero diskRadialPush_diskBoundaryInclusion norm_diskRadialPush_one
  isClosedEmbedding_diskBoundaryInclusion)

/-- On `TopCat.disk n`, the reattachment time function evaluates in `ℝ` to the global clamped
formula `min 1 (max 0 (2 - 2 * ‖w.down.1‖))`. -/
theorem coe_reattachmentTime {n : ℕ} (w : TopCat.disk.{u} n) :
    ((reattachmentTime w : unitInterval) : ℝ) = min 1 (max 0 (2 - 2 * ‖w.down.1‖)) := by
  rcases le_total ‖w.down.1‖ (1 / 2) with hle | hge
  · rw [reattachmentTime_of_norm_le hle, Set.Icc.coe_one, max_eq_right (by linarith),
      min_eq_left (by linarith)]
  · have hw₁ : ‖w.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 w.down.2
    rw [coe_reattachmentTime_of_le_norm hge, max_eq_right (by linarith),
      min_eq_right (by linarith)]

/-- The reattachment time function on `TopCat.disk n` vanishes at `w` if and only if `w` lies in
the range of the boundary sphere inclusion `TopCat.diskBoundaryInclusion n`. -/
theorem reattachmentTime_eq_zero_iff {n : ℕ} (w : TopCat.disk.{u} n) :
    reattachmentTime w = 0 ↔ w ∈ Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · rcases le_total ‖w.down.1‖ (1 / 2) with hle | hge
    · exact absurd (hw.symm.trans (reattachmentTime_of_norm_le hle)) zero_ne_one
    · have hcoe : (reattachmentTime w : ℝ) = 2 - 2 * ‖w.down.1‖ :=
        coe_reattachmentTime_of_le_norm hge
      rw [hw, Set.Icc.coe_zero] at hcoe
      exact (mem_range_diskBoundaryInclusion_iff w).2 (by linarith)
  · rintro ⟨s, rfl⟩
    exact reattachmentTime_diskBoundaryInclusion s

/-- The reattachment time function on `TopCat.disk n` takes the value `1` at `w` if and only if
`‖w.down.1‖ ≤ 1 / 2`. -/
theorem reattachmentTime_eq_one_iff {n : ℕ} (w : TopCat.disk.{u} n) :
    reattachmentTime w = 1 ↔ ‖w.down.1‖ ≤ 1 / 2 := by
  refine ⟨fun hw ↦ ?_, reattachmentTime_of_norm_le⟩
  by_contra! hgt
  have hcoe : (reattachmentTime w : ℝ) = 2 - 2 * ‖w.down.1‖ :=
    coe_reattachmentTime_of_le_norm hgt.le
  rw [hw, Set.Icc.coe_one] at hcoe
  linarith

/-- The reattachment time function on `TopCat.disk n` is strictly less than `1` at `w` if and only
if `1 / 2 < ‖w.down.1‖`. -/
theorem reattachmentTime_lt_one_iff {n : ℕ} (w : TopCat.disk.{u} n) :
    reattachmentTime w < 1 ↔ 1 / 2 < ‖w.down.1‖ := by
  refine ⟨fun h ↦ not_le.1 ((reattachmentTime_eq_one_iff w).not.1 h.ne), fun h ↦ ?_⟩
  exact lt_of_le_of_ne (Subtype.coe_le_coe.1 (unitInterval.le_one _))
    ((reattachmentTime_eq_one_iff w).not.2 (not_le.2 h))

/-- At the centre `0` of `TopCat.disk n`, the reattachment time equals `1`. -/
theorem reattachmentTime_diskCenter (n : ℕ) :
    reattachmentTime (diskCenter.{u} n) = 1 := by
  rw [reattachmentTime_eq_one_iff, coe_diskCenter_down, norm_zero]
  norm_num

/-- At every boundary point `TopCat.diskBoundaryInclusion n s`, the reattachment time is strictly
less than `1`. -/
theorem reattachmentTime_diskBoundaryInclusion_lt_one {n : ℕ} (s : TopCat.diskBoundary.{u} n) :
    reattachmentTime (TopCat.diskBoundaryInclusion n s) < 1 := by
  rw [reattachmentTime_diskBoundaryInclusion]
  exact zero_lt_one

/-- Non-tautology witness on the nontrivial 1-disk `TopCat.disk 1`: the centre has
`reattachmentTime = 1` (neither `< 1` nor `= 0`), while there exists a boundary point with
`reattachmentTime = 0 < 1`. -/
theorem reattachmentTime_disk_one_witness :
    Nontrivial (TopCat.disk.{u} 1) ∧
      reattachmentTime (diskCenter.{u} 1) = 1 ∧
      ¬ reattachmentTime (diskCenter.{u} 1) < 1 ∧
      reattachmentTime (diskCenter.{u} 1) ≠ 0 ∧
      ∃ s : TopCat.diskBoundary.{u} 1,
        reattachmentTime (TopCat.diskBoundaryInclusion.{u} 1 s) = 0 ∧
          reattachmentTime (TopCat.diskBoundaryInclusion.{u} 1 s) < 1 := by
  let s₀ : TopCat.diskBoundary.{u} 1 := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : TopCat.diskBoundaryInclusion.{u} 1 s₀ ≠ diskCenter.{u} 1 := fun h ↦
    diskCenter_notMem_range_diskBoundaryInclusion 1 ⟨s₀, h⟩
  refine ⟨⟨⟨TopCat.diskBoundaryInclusion.{u} 1 s₀, diskCenter.{u} 1, hne⟩⟩,
    reattachmentTime_diskCenter 1, ?_, ?_, s₀, reattachmentTime_diskBoundaryInclusion s₀,
    reattachmentTime_diskBoundaryInclusion_lt_one s₀⟩
  · rw [reattachmentTime_diskCenter]
    exact lt_irrefl 1
  · rw [reattachmentTime_diskCenter]
    exact one_ne_zero

private theorem radialPush_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (t : I) (y : E) :
    radialPush r t y = (1 - (t : ℝ)) • y + (t : ℝ) • r⁻¹ • radialRetraction r y := by
  exact rfl

/-- For every nonnegative radius `r` and time `t`, the radial push on `TopCat.disk n` fixes the
centre `TauCeti.diskCenter n`. -/
theorem diskRadialPush_diskCenter {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (t : unitInterval) :
    diskRadialPush n hr (t, diskCenter.{u} n) = diskCenter.{u} n := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_diskRadialPush_apply_down, coe_diskCenter_down, radialPush_of_norm_eq_zero norm_zero,
    smul_zero]

/-- Global singularity-free formula for the radius-`1 / 2` radial shell push on `TopCat.disk n`:
at time `t` and point `w`, the underlying Euclidean vector equals
`(1 - t) • w + t • (max (1 / 2) ‖w‖)⁻¹ • w`. -/
theorem coe_diskRadialPush_half_apply_down {n : ℕ} (t : unitInterval) (w : TopCat.disk.{u} n) :
    ((diskRadialPush n (by norm_num : (0 : ℝ) ≤ 1 / 2) (t, w)).down :
      EuclideanSpace ℝ (Fin n)) =
      (1 - (t : ℝ)) • w.down.1 + (t : ℝ) • (max (1 / 2 : ℝ) ‖w.down.1‖)⁻¹ • w.down.1 := by
  have hret : (1 / 2 : ℝ)⁻¹ • radialRetraction (1 / 2) w.down.1 =
      (max (1 / 2 : ℝ) ‖w.down.1‖)⁻¹ • w.down.1 := by
    rw [max_comm, eq_inv_smul_iff₀ (by positivity), smul_comm, max_norm_smul_radialRetraction,
      inv_smul_smul₀ (by norm_num)]
  rw [coe_diskRadialPush_apply_down, radialPush_def, hret]

/-- Away from the centre `TauCeti.diskCenter n`, the radius-`1 / 2` radial shell push on
`TopCat.disk n` is given by `(1 - t) • w + (2 * t * min ‖w‖ (1 / 2) * ‖w‖⁻¹) • w`. -/
theorem coe_diskRadialPush_half_of_ne_diskCenter {n : ℕ} (t : unitInterval)
    {w : TopCat.disk.{u} n} (hw : w ≠ diskCenter.{u} n) :
    ((diskRadialPush n (by norm_num : (0 : ℝ) ≤ 1 / 2) (t, w)).down :
      EuclideanSpace ℝ (Fin n)) =
      (1 - (t : ℝ)) • w.down.1 +
        ((2 : ℝ) * (t : ℝ) * min ‖w.down.1‖ (1 / 2) * ‖w.down.1‖⁻¹) • w.down.1 := by
  have hw0 : ‖w.down.1‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦
    hw (ULift.ext (Subtype.ext (h0.trans (coe_diskCenter_down n).symm)))
  have hscalar : (t : ℝ) * (max (1 / 2 : ℝ) ‖w.down.1‖)⁻¹ =
      (2 : ℝ) * (t : ℝ) * min ‖w.down.1‖ (1 / 2) * ‖w.down.1‖⁻¹ := by
    rcases le_total ‖w.down.1‖ (1 / 2) with hle | hge
    · rw [max_eq_left hle, min_eq_left hle, mul_inv_cancel_right₀ hw0]
      norm_num
      ring
    · rw [max_eq_right hge, min_eq_right hge]
      ring
  rw [coe_diskRadialPush_half_apply_down, smul_smul, hscalar]

/-- Explicit neighbourhood deformation retract data presenting the boundary sphere
`Set.range (TopCat.diskBoundaryInclusion n)` inside `TopCat.disk n`, with control function
`TauCeti.TopCat.reattachmentTime` and radial deformation `TauCeti.TopCat.diskRadialPush n` at
radius `1 / 2`. -/
noncomputable def diskBoundaryNDRPair (n : ℕ) :
    NDRPair (Set.range (TopCat.diskBoundaryInclusion.{u} n)) where
  control := ⟨reattachmentTime, continuous_reattachmentTime⟩
  control_eq_zero_iff := reattachmentTime_eq_zero_iff
  deformation := diskRadialPush n (by norm_num : (0 : ℝ) ≤ 1 / 2)
  deformation_zero := diskRadialPush_zero _
  deformation_of_mem := fun t _ ⟨s, hs⟩ ↦
    hs ▸ diskRadialPush_diskBoundaryInclusion (by norm_num) (by norm_num) t s
  deformation_one_mem := fun hw ↦
    (mem_range_diskBoundaryInclusion_iff _).2 <|
      norm_diskRadialPush_one (by norm_num) ((reattachmentTime_lt_one_iff _).1 hw).le

/-- Unfolds `TopCat.diskBoundaryNDRPair` to its defining `TauCeti.NDRPair` structure literal. -/
theorem diskBoundaryNDRPair_def (n : ℕ) :
    diskBoundaryNDRPair.{u} n =
      { control := ⟨reattachmentTime, continuous_reattachmentTime⟩
        control_eq_zero_iff := reattachmentTime_eq_zero_iff
        deformation := diskRadialPush n (by norm_num : (0 : ℝ) ≤ 1 / 2)
        deformation_zero := diskRadialPush_zero _
        deformation_of_mem := fun t _ ⟨s, hs⟩ ↦
          hs ▸ diskRadialPush_diskBoundaryInclusion (by norm_num) (by norm_num) t s
        deformation_one_mem := fun hw ↦
          (mem_range_diskBoundaryInclusion_iff _).2 <|
            norm_diskRadialPush_one (by norm_num)
              ((reattachmentTime_lt_one_iff _).1 hw).le } := by
  rfl

/-- The control function of `TopCat.diskBoundaryNDRPair n` evaluates to
`TauCeti.TopCat.reattachmentTime`. -/
@[simp, grind =]
theorem diskBoundaryNDRPair_control_apply {n : ℕ} (w : TopCat.disk.{u} n) :
    (diskBoundaryNDRPair n).control w = reattachmentTime w := by
  rfl

/-- The control function of `TopCat.diskBoundaryNDRPair n` evaluates in `ℝ` to
`min 1 (max 0 (2 - 2 * ‖w.down.1‖))`. -/
theorem coe_diskBoundaryNDRPair_control_apply {n : ℕ} (w : TopCat.disk.{u} n) :
    (((diskBoundaryNDRPair.{u} n).control w : unitInterval) : ℝ) =
      min 1 (max 0 (2 - 2 * ‖w.down.1‖)) := by
  rw [diskBoundaryNDRPair_control_apply, coe_reattachmentTime]

/-- The deformation of `TopCat.diskBoundaryNDRPair n` evaluates to
`TauCeti.TopCat.diskRadialPush n` at radius `1 / 2`. -/
@[simp, grind =]
theorem diskBoundaryNDRPair_deformation_apply {n : ℕ} (p : I × TopCat.disk.{u} n) :
    (diskBoundaryNDRPair n).deformation p =
      diskRadialPush n (by norm_num : (0 : ℝ) ≤ 1 / 2) p := by
  rfl

/-- Global singularity-free formula for the deformation of `TopCat.diskBoundaryNDRPair n`: at
time `t` and point `w`, the underlying Euclidean vector equals
`(1 - t) • w + t • (max (1 / 2) ‖w‖)⁻¹ • w`. -/
theorem coe_diskBoundaryNDRPair_deformation_apply_down {n : ℕ} (t : unitInterval)
    (w : TopCat.disk.{u} n) :
    (((diskBoundaryNDRPair.{u} n).deformation (t, w)).down : EuclideanSpace ℝ (Fin n)) =
      (1 - (t : ℝ)) • w.down.1 + (t : ℝ) • (max (1 / 2 : ℝ) ‖w.down.1‖)⁻¹ • w.down.1 := by
  rw [diskBoundaryNDRPair_deformation_apply, coe_diskRadialPush_half_apply_down]

/-- Away from `TauCeti.diskCenter n`, the deformation of `TopCat.diskBoundaryNDRPair n` evaluates
to `(1 - t) • w + (2 * t * min ‖w‖ (1 / 2) * ‖w‖⁻¹) • w`. -/
theorem coe_diskBoundaryNDRPair_deformation_of_ne_diskCenter {n : ℕ} (t : unitInterval)
    {w : TopCat.disk.{u} n} (hw : w ≠ diskCenter.{u} n) :
    (((diskBoundaryNDRPair.{u} n).deformation (t, w)).down : EuclideanSpace ℝ (Fin n)) =
      (1 - (t : ℝ)) • w.down.1 +
        ((2 : ℝ) * (t : ℝ) * min ‖w.down.1‖ (1 / 2) * ‖w.down.1‖⁻¹) • w.down.1 := by
  rw [diskBoundaryNDRPair_deformation_apply, coe_diskRadialPush_half_of_ne_diskCenter t hw]

/-- The deformation of `TopCat.diskBoundaryNDRPair n` fixes `TauCeti.diskCenter n` at all
times. -/
theorem diskBoundaryNDRPair_deformation_diskCenter {n : ℕ} (t : unitInterval) :
    (diskBoundaryNDRPair.{u} n).deformation (t, diskCenter.{u} n) = diskCenter.{u} n := by
  rw [diskBoundaryNDRPair_deformation_apply, diskRadialPush_diskCenter]

/-- The boundary sphere `Set.range (TopCat.diskBoundaryInclusion n)` has the homotopy extension
property inside the Euclidean disk `TopCat.disk n` for every `n : ℕ`. -/
theorem hasHomotopyExtensionProperty_range_diskBoundaryInclusion (n : ℕ) :
    HasHomotopyExtensionProperty (Set.range (TopCat.diskBoundaryInclusion.{u} n)) :=
  (diskBoundaryNDRPair n).hasHomotopyExtensionProperty

/-- Non-tautology collar-deformation witness for `TopCat.diskBoundaryNDRPair 1` on the nontrivial
1-disk `TopCat.disk 1`: there exists an interior collar point `w` of norm `3 / 4` (outside the
boundary sphere) whose control value lies strictly between `0` and `1` and whose time-`1`
deformation lands in `Set.range (TopCat.diskBoundaryInclusion 1)`. -/
theorem diskBoundaryNDRPair_one_collar_witness :
    Nontrivial (TopCat.disk.{u} 1) ∧
      ∃ w : TopCat.disk.{u} 1,
        ‖w.down.1‖ = 3 / 4 ∧
          w ∉ Set.range (TopCat.diskBoundaryInclusion.{u} 1) ∧
          (diskBoundaryNDRPair.{u} 1).control w < 1 ∧
          (diskBoundaryNDRPair.{u} 1).control w ≠ 0 ∧
          (diskBoundaryNDRPair.{u} 1).deformation (1, w) ∈
            Set.range (TopCat.diskBoundaryInclusion.{u} 1) := by
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 4 : ℝ)
  have hv_norm : ‖v‖ = 3 / 4 := by
    rw [PiLp.norm_single]
    norm_num
  let w : TopCat.disk.{u} 1 := ULift.up ⟨v, by rw [mem_closedBall_zero_iff, hv_norm]; norm_num⟩
  have hw_norm : ‖w.down.1‖ = 3 / 4 := hv_norm
  have hne : w ≠ diskCenter.{u} 1 := fun h ↦ by
    have h0 : ‖w.down.1‖ = 0 := by
      rw [congrArg (fun z : TopCat.disk.{u} 1 ↦ ‖z.down.1‖) h, coe_diskCenter_down, norm_zero]
    linarith
  have hw_notMem : w ∉ Set.range (TopCat.diskBoundaryInclusion.{u} 1) := by
    rw [mem_range_diskBoundaryInclusion_iff, hw_norm]
    norm_num
  have hlt : (diskBoundaryNDRPair.{u} 1).control w < 1 := by
    rw [diskBoundaryNDRPair_control_apply, reattachmentTime_lt_one_iff, hw_norm]
    norm_num
  have hne0 : (diskBoundaryNDRPair.{u} 1).control w ≠ 0 := by
    rw [diskBoundaryNDRPair_control_apply, ne_eq, reattachmentTime_eq_zero_iff]
    exact hw_notMem
  exact ⟨⟨⟨w, diskCenter.{u} 1, hne⟩⟩, w, hw_norm, hw_notMem, hlt, hne0,
    (diskBoundaryNDRPair.{u} 1).deformation_one_mem hlt⟩

/-- Explicit neighbourhood deformation retract data for the product boundary
`(∂𝔻 m × 𝔻 n) ∪ (𝔻 m × ∂𝔻 n)` inside `TopCat.disk m × TopCat.disk n`, obtained as the product of
`TopCat.diskBoundaryNDRPair m` and `TopCat.diskBoundaryNDRPair n`. -/
noncomputable def diskProdBoundaryNDRPair (m n : ℕ) :
    NDRPair
      ((Set.range (TopCat.diskBoundaryInclusion.{u} m) ×ˢ (Set.univ : Set (TopCat.disk.{u} n))) ∪
        ((Set.univ : Set (TopCat.disk.{u} m)) ×ˢ
          Set.range (TopCat.diskBoundaryInclusion.{u} n))) :=
  (diskBoundaryNDRPair m).prod (diskBoundaryNDRPair n)

/-- Unfolds `TopCat.diskProdBoundaryNDRPair m n` to the product `TauCeti.NDRPair.prod` of
`TopCat.diskBoundaryNDRPair m` and `TopCat.diskBoundaryNDRPair n`. -/
theorem diskProdBoundaryNDRPair_def (m n : ℕ) :
    diskProdBoundaryNDRPair.{u} m n = (diskBoundaryNDRPair m).prod (diskBoundaryNDRPair n) := by
  rfl

/-- The control function of `TopCat.diskProdBoundaryNDRPair m n` is the minimum of the two factor
reattachment times. -/
@[simp, grind =]
theorem diskProdBoundaryNDRPair_control_apply {m n : ℕ}
    (p : TopCat.disk.{u} m × TopCat.disk.{u} n) :
    (diskProdBoundaryNDRPair m n).control p =
      min (reattachmentTime p.1) (reattachmentTime p.2) := by
  rw [diskProdBoundaryNDRPair_def, TauCeti.NDRPair.prod_control_apply,
    diskBoundaryNDRPair_control_apply, diskBoundaryNDRPair_control_apply]

/-- The deformation of `TopCat.diskProdBoundaryNDRPair m n` runs the radial pushes of the two disk
factors at proportional speeds governed by the ratio of their reattachment times. -/
@[grind =]
theorem diskProdBoundaryNDRPair_deformation_apply {m n : ℕ} (t : I)
    (x : TopCat.disk.{u} m) (y : TopCat.disk.{u} n) :
    (diskProdBoundaryNDRPair m n).deformation (t, x, y) =
      (diskRadialPush m (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (t * projIcc 0 1 zero_le_one
          ((reattachmentTime y : ℝ) / reattachmentTime x), x),
        diskRadialPush n (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (t * projIcc 0 1 zero_le_one
          ((reattachmentTime x : ℝ) / reattachmentTime y), y)) := by
  rw [diskProdBoundaryNDRPair_def, TauCeti.NDRPair.prod_deformation_apply,
    diskBoundaryNDRPair_control_apply, diskBoundaryNDRPair_control_apply,
    diskBoundaryNDRPair_deformation_apply, diskBoundaryNDRPair_deformation_apply]

/-- The product boundary `(∂𝔻 m × 𝔻 n) ∪ (𝔻 m × ∂𝔻 n)` has the homotopy extension property inside
`TopCat.disk m × TopCat.disk n` for all `m, n : ℕ`. -/
theorem hasHomotopyExtensionProperty_diskProdBoundary (m n : ℕ) :
    HasHomotopyExtensionProperty
      ((Set.range (TopCat.diskBoundaryInclusion.{u} m) ×ˢ (Set.univ : Set (TopCat.disk.{u} n))) ∪
        ((Set.univ : Set (TopCat.disk.{u} m)) ×ˢ
          Set.range (TopCat.diskBoundaryInclusion.{u} n))) :=
  (diskProdBoundaryNDRPair m n).hasHomotopyExtensionProperty

/-- Non-tautology witness for `TopCat.diskProdBoundaryNDRPair 1 1` on the nontrivial product disk
`TopCat.disk 1 × TopCat.disk 1`: the product centre `(diskCenter 1, diskCenter 1)` has control
value `1`, while there exists a product boundary point with control value `0`. -/
theorem diskProdBoundaryNDRPair_one_witness :
    Nontrivial (TopCat.disk.{u} 1 × TopCat.disk.{u} 1) ∧
      (diskProdBoundaryNDRPair.{u} 1 1).control (diskCenter.{u} 1, diskCenter.{u} 1) = 1 ∧
      ∃ p : TopCat.disk.{u} 1 × TopCat.disk.{u} 1,
        p ∈
          (Set.range (TopCat.diskBoundaryInclusion.{u} 1) ×ˢ
              (Set.univ : Set (TopCat.disk.{u} 1))) ∪
            ((Set.univ : Set (TopCat.disk.{u} 1)) ×ˢ
              Set.range (TopCat.diskBoundaryInclusion.{u} 1)) ∧
          (diskProdBoundaryNDRPair.{u} 1 1).control p = 0 := by
  let s₀ : TopCat.diskBoundary.{u} 1 := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
  let p : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 :=
    (TopCat.diskBoundaryInclusion.{u} 1 s₀, diskCenter.{u} 1)
  have hp_mem :
      p ∈
        (Set.range (TopCat.diskBoundaryInclusion.{u} 1) ×ˢ
            (Set.univ : Set (TopCat.disk.{u} 1))) ∪
          ((Set.univ : Set (TopCat.disk.{u} 1)) ×ˢ
            Set.range (TopCat.diskBoundaryInclusion.{u} 1)) :=
    Or.inl ⟨⟨s₀, rfl⟩, Set.mem_univ _⟩
  have hne : p ≠ (diskCenter.{u} 1, diskCenter.{u} 1) := fun h ↦
    diskCenter_notMem_range_diskBoundaryInclusion 1 ⟨s₀, congrArg Prod.fst h⟩
  refine ⟨⟨⟨p, (diskCenter.{u} 1, diskCenter.{u} 1), hne⟩⟩, ?_, p, hp_mem,
    ((diskProdBoundaryNDRPair.{u} 1 1).control_eq_zero_iff p).2 hp_mem⟩
  simp [reattachmentTime_diskCenter]

/-- **Homotopy extension from the boundary sphere to the Euclidean disk.** Given a continuous
initial map `f₀ : C(TopCat.disk n, Y)` into an arbitrary topological space `Y` and a boundary
homotopy `H : C(I × TopCat.diskBoundary n, Y)` agreeing with `f₀` along
`TopCat.diskBoundaryInclusion n` at time `0`, there exists a homotopy `K : C(I × TopCat.disk n, Y)`
starting at `f₀` and restricting to `H` along `TopCat.diskBoundaryInclusion n` at all times. -/
theorem exists_homotopy_extension_diskBoundary {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (f₀ : C(TopCat.disk.{u} n, Y)) (H : C(I × TopCat.diskBoundary.{u} n, Y))
    (hf₀ : ∀ s, H (0, s) = f₀ (TopCat.diskBoundaryInclusion n s)) :
    ∃ K : C(I × TopCat.disk.{u} n, Y),
      (∀ z, K (0, z) = f₀ z) ∧ ∀ t s, K (t, TopCat.diskBoundaryInclusion n s) = H (t, s) := by
  let e : TopCat.diskBoundary.{u} n ≃ₜ Set.range (TopCat.diskBoundaryInclusion.{u} n) :=
    (isClosedEmbedding_diskBoundaryInclusion.{u} n).isEmbedding.toHomeomorph
  have he (s : TopCat.diskBoundary.{u} n) :
      (e s : TopCat.disk.{u} n) = TopCat.diskBoundaryInclusion n s :=
    rfl
  let H' : C(I × Set.range (TopCat.diskBoundaryInclusion.{u} n), Y) :=
    ⟨fun p ↦ H (p.1, e.symm p.2),
      H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))⟩
  obtain ⟨K, hK₀, hK⟩ :=
    (hasHomotopyExtensionProperty_range_diskBoundaryInclusion.{u} n).exists_extension_of_isClosed
      (diskBoundaryNDRPair.{u} n).isClosed f₀ H' fun a ↦
        (hf₀ (e.symm a)).trans
          (congrArg f₀ ((he (e.symm a)).symm.trans (congrArg Subtype.val (e.apply_symm_apply a))))
  exact ⟨K, hK₀, fun t s ↦ (hK t (e s)).trans (congrArg (fun x ↦ H (t, x)) (e.symm_apply_apply s))⟩

/-- **Relative compression of disk maps modulo the boundary sphere.** If a continuous map
`g₀ : C(TopCat.disk n, Y)` into an arbitrary topological space `Y` is homotopic, through maps
carrying `Set.range (TopCat.diskBoundaryInclusion n)` into `B ⊆ Y`, to a map `g₁` with range
contained in `B`, then `g₀` is homotopic relative to `Set.range (TopCat.diskBoundaryInclusion n)`
to a map `g'` with range contained in `B`. -/
theorem exists_homotopicRel_range_diskBoundaryInclusion {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {B : Set Y} {g₀ g₁ : C(TopCat.disk.{u} n, Y)}
    (h : g₀.HomotopicWith g₁ fun f ↦
      Set.MapsTo f (Set.range (TopCat.diskBoundaryInclusion.{u} n)) B)
    (h₁ : Set.range g₁ ⊆ B) :
    ∃ g' : C(TopCat.disk.{u} n, Y),
      g₀.HomotopicRel g' (Set.range (TopCat.diskBoundaryInclusion.{u} n)) ∧ Set.range g' ⊆ B := by
  obtain ⟨F⟩ := h
  let r : C(I × TopCat.disk.{u} n, I × TopCat.disk.{u} n) :=
    (ContinuousMap.subtypeVal _).comp (diskBoundaryNDRPair.{u} n).cylinderRetraction
  have hr (p : I × TopCat.disk.{u} n) :
      r p ∈ cylinderExtensionDomain (Set.range (TopCat.diskBoundaryInclusion.{u} n)) :=
    ((diskBoundaryNDRPair.{u} n).cylinderRetraction p).2
  have hr' (p : I × TopCat.disk.{u} n)
      (hp : p ∈ cylinderExtensionDomain (Set.range (TopCat.diskBoundaryInclusion.{u} n))) :
      r p = p :=
    congrArg Subtype.val ((diskBoundaryNDRPair.{u} n).cylinderRetraction_apply_coe ⟨p, hp⟩)
  have hseg (p : I × TopCat.disk.{u} n) :
      (1 - (p.1 : ℝ)) • p.2.down.1 + (p.1 : ℝ) • (r (1, p.2)).2.down.1 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 p.2.down.2 (r (1, p.2)).2.down.2
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  have hS {x : TopCat.disk.{u} n} (hx : x ∈ Set.range (TopCat.diskBoundaryInclusion.{u} n)) :
      r (1, x) = (1, x) :=
    hr' _ (mem_cylinderExtensionDomain_of_mem hx)
  let seg : C(I × TopCat.disk.{u} n, TopCat.disk.{u} n) :=
    ⟨fun p ↦ ULift.up ⟨(1 - (p.1 : ℝ)) • p.2.down.1 + (p.1 : ℝ) • (r (1, p.2)).2.down.1, hseg p⟩,
      continuous_uliftUp.comp <|
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_uliftDown.comp
              (continuous_snd.comp (r.continuous.comp
                (continuous_const.prodMk continuous_snd))))))).subtype_mk _⟩
  have hseg_apply (p : I × TopCat.disk.{u} n) :
      (seg p).down.1 = (1 - (p.1 : ℝ)) • p.2.down.1 + (p.1 : ℝ) • (r (1, p.2)).2.down.1 :=
    rfl
  refine ⟨⟨fun x ↦ F.symm (r (1, x)), by fun_prop⟩,
    ⟨{ toFun p := F.symm (σ (p.1 * σ (r (1, p.2)).1), seg p)
       continuous_toFun := by fun_prop
       map_zero_left x := by
         have hx : seg (0, x) = x := ULift.ext (Subtype.ext (by simp [hseg_apply]))
         simp [hx, F.symm.apply_one]
       map_one_left x := by
         have hx : seg (1, x) = (r (1, x)).2 := ULift.ext (Subtype.ext (by simp [hseg_apply]))
         simp [hx]
       prop' t x hx := by
         have hsegx : seg (t, x) = x := ULift.ext (Subtype.ext (by
           rw [hseg_apply, hS hx, ← add_smul, sub_add_cancel, one_smul]))
         simp [hS hx, hsegx] }⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain h0 | hs := mem_cylinderExtensionDomain_iff.1 (hr (1, x))
  · simpa [h0, F.symm.apply_zero] using h₁ (mem_range_self _)
  · exact F.symm.prop _ hs

/-- Positive witness for `TopCat.exists_homotopicRel_range_diskBoundaryInclusion` on the 2-disk:
the radial tent map `z ↦ 1 - ‖z‖` on `TopCat.disk 2 → ℝ` does not initially land in `{0}` (since it
evaluates to `1` at the centre), yet satisfies all hypotheses of relative pair compression to `0`
and therefore compresses relative to `Set.range (TopCat.diskBoundaryInclusion 2)` into `{0}`. -/
theorem exists_homotopicRel_range_diskBoundaryInclusion_two_witness :
    ∃ g₀ : C(TopCat.disk.{u} 2, ℝ),
      ¬ Set.range g₀ ⊆ ({0} : Set ℝ) ∧
        ∃ g' : C(TopCat.disk.{u} 2, ℝ),
          g₀.HomotopicRel g' (Set.range (TopCat.diskBoundaryInclusion.{u} 2)) ∧
            Set.range g' ⊆ ({0} : Set ℝ) := by
  let g₀ : C(TopCat.disk.{u} 2, ℝ) :=
    ⟨fun z ↦ 1 - ‖z.down.1‖,
      continuous_const.sub
        (continuous_norm.comp (continuous_subtype_val.comp continuous_uliftDown))⟩
  have hnot : ¬ Set.range g₀ ⊆ ({0} : Set ℝ) := fun h ↦ by
    have h0 : g₀ (diskCenter.{u} 2) = 0 := h (mem_range_self _)
    simp [g₀] at h0
  have hhom : g₀.HomotopicWith (ContinuousMap.const _ 0)
      (fun f ↦ Set.MapsTo f (Set.range (TopCat.diskBoundaryInclusion.{u} 2)) ({0} : Set ℝ)) := by
    refine ⟨{ toFun p := (1 - (p.1 : ℝ)) * g₀ p.2
              continuous_toFun := by fun_prop
              map_zero_left z := by simp
              map_one_left z := by simp
              prop' := ?_ }⟩
    rintro t _ ⟨s, rfl⟩
    simp [g₀]
  refine ⟨g₀, hnot, exists_homotopicRel_range_diskBoundaryInclusion hhom ?_⟩
  rintro _ ⟨_, rfl⟩
  exact rfl

/-- Negative witness for `TopCat.exists_homotopicRel_range_diskBoundaryInclusion` on the 2-disk:
the identity map of `TopCat.disk 2` maps `Set.range (TopCat.diskBoundaryInclusion 2)` into itself,
yet admits no map into `Set.range (TopCat.diskBoundaryInclusion 2)` homotopic to the identity
relative to the boundary sphere. -/
theorem not_exists_homotopicRel_id_range_diskBoundaryInclusion_two :
    Set.MapsTo (ContinuousMap.id (TopCat.disk.{u} 2))
      (Set.range (TopCat.diskBoundaryInclusion.{u} 2))
      (Set.range (TopCat.diskBoundaryInclusion.{u} 2)) ∧
    ¬ ∃ g' : C(TopCat.disk.{u} 2, TopCat.disk.{u} 2),
      (ContinuousMap.id (TopCat.disk.{u} 2)).HomotopicRel g'
        (Set.range (TopCat.diskBoundaryInclusion.{u} 2)) ∧
      Set.range g' ⊆ Set.range (TopCat.diskBoundaryInclusion.{u} 2) := by
  refine ⟨fun _ hz ↦ hz, ?_⟩
  rintro ⟨g', ⟨H⟩, hg'⟩
  let e : TopCat.diskBoundary.{u} 2 ≃ₜ Set.range (TopCat.diskBoundaryInclusion.{u} 2) :=
    (isClosedEmbedding_diskBoundaryInclusion.{u} 2).isEmbedding.toHomeomorph
  let r : C(TopCat.disk.{u} 2, TopCat.diskBoundary.{u} 2) :=
    ⟨fun z ↦ e.symm ⟨g' z, hg' (mem_range_self z)⟩,
      e.symm.continuous.comp (g'.continuous.subtype_mk _)⟩
  refine (noRetraction_diskBoundary.{u} 2).false
    ⟨TopCat.diskBoundaryInclusion 2, TopCat.ofHom r, ?_⟩
  ext s
  have hs : g' (TopCat.diskBoundaryInclusion 2 s) = TopCat.diskBoundaryInclusion 2 s := by
    simpa using H.prop' 1 (TopCat.diskBoundaryInclusion 2 s) ⟨s, rfl⟩
  change e.symm ⟨g' (TopCat.diskBoundaryInclusion 2 s), _⟩ = s
  exact (congrArg e.symm (Subtype.ext hs)).trans (e.symm_apply_apply s)

end TopCat

namespace TopCat.Hom

/-- **Bundled homotopy extension along the boundary inclusion of a disk.** Given boundary maps
`φ₀ φ₁ : TopCat.diskBoundary n ⟶ Y`, an extension `F₀ : TopCat.disk n ⟶ Y` of `φ₀` along
`TopCat.diskBoundaryInclusion n`, and a homotopy `H : φ₀.hom.Homotopy φ₁.hom`, there exist an
extension `F₁ : TopCat.disk n ⟶ Y` of `φ₁` and a homotopy `K : F₀.hom.Homotopy F₁.hom` agreeing
with `H` along `TopCat.diskBoundaryInclusion n` at all times. -/
theorem exists_homotopy_of_diskBoundaryInclusion_comp_eq {Y : TopCat.{u}} {n : ℕ}
    {φ₀ φ₁ : TopCat.diskBoundary.{u} n ⟶ Y} {F₀ : TopCat.disk.{u} n ⟶ Y}
    (hF₀ : TopCat.diskBoundaryInclusion n ≫ F₀ = φ₀) (H : φ₀.hom.Homotopy φ₁.hom) :
    ∃ (F₁ : TopCat.disk.{u} n ⟶ Y) (K : F₀.hom.Homotopy F₁.hom),
      TopCat.diskBoundaryInclusion n ≫ F₁ = φ₁ ∧
        ∀ t s, K (t, TopCat.diskBoundaryInclusion n s) = H (t, s) := by
  obtain ⟨K₀, hK₀, hK⟩ := TopCat.exists_homotopy_extension_diskBoundary F₀.hom H.toContinuousMap
    fun s ↦ (H.apply_zero s).trans (ConcreteCategory.congr_hom hF₀.symm s)
  refine ⟨TopCat.ofHom ⟨fun z ↦ K₀ (1, z), by fun_prop⟩,
    { toContinuousMap := K₀, map_zero_left := hK₀, map_one_left := fun _ ↦ rfl }, ?_, hK⟩
  ext s
  exact (hK 1 s).trans (H.apply_one s)

/-- **Homotopy invariance of extendability from the boundary sphere to the disk.** Homotopic maps
`φ₀, φ₁ : TopCat.diskBoundary n ⟶ Y` either both extend or neither extends across
`TopCat.diskBoundaryInclusion n` to `TopCat.disk n`. -/
theorem exists_diskBoundaryInclusion_comp_eq_iff_of_homotopic {Y : TopCat.{u}} {n : ℕ}
    {φ₀ φ₁ : TopCat.diskBoundary.{u} n ⟶ Y} (h : φ₀.hom.Homotopic φ₁.hom) :
    (∃ F₀ : TopCat.disk.{u} n ⟶ Y, TopCat.diskBoundaryInclusion n ≫ F₀ = φ₀) ↔
      ∃ F₁ : TopCat.disk.{u} n ⟶ Y, TopCat.diskBoundaryInclusion n ≫ F₁ = φ₁ := by
  refine ⟨fun ⟨F₀, hF₀⟩ ↦ ?_, fun ⟨F₁, hF₁⟩ ↦ ?_⟩
  · obtain ⟨H⟩ := h
    obtain ⟨F₁, -, hF₁, -⟩ := exists_homotopy_of_diskBoundaryInclusion_comp_eq hF₀ H
    exact ⟨F₁, hF₁⟩
  · obtain ⟨H⟩ := h.symm
    obtain ⟨F₀, -, hF₀, -⟩ := exists_homotopy_of_diskBoundaryInclusion_comp_eq hF₁ H
    exact ⟨F₀, hF₀⟩

/-- Positive witness on the nontrivial endomorphism hom-type
`TopCat.diskBoundary 2 ⟶ TopCat.diskBoundary 2`: every constant map on `TopCat.diskBoundary 2` (and
every map homotopic to a constant map) extends across `TopCat.diskBoundaryInclusion 2` over
`TopCat.disk 2`. -/
theorem exists_diskBoundaryInclusion_comp_eq_const_two (s₀ : TopCat.diskBoundary.{u} 2) :
    ∃ F : TopCat.disk.{u} 2 ⟶ TopCat.diskBoundary.{u} 2,
      TopCat.diskBoundaryInclusion 2 ≫ F = TopCat.ofHom (ContinuousMap.const _ s₀) :=
  ⟨TopCat.ofHom (ContinuousMap.const _ s₀), by ext; rfl⟩

/-- Negative witness on the nontrivial endomorphism hom-type
`TopCat.diskBoundary 2 ⟶ TopCat.diskBoundary 2`: `TopCat.diskBoundary 2 ⟶ TopCat.diskBoundary 2`
is nontrivial, and whereas constant maps extend over `TopCat.disk 2`, the identity morphism
`𝟙 (TopCat.diskBoundary 2)` does not extend across `TopCat.diskBoundaryInclusion 2` over
`TopCat.disk 2` (and hence is not homotopic to any constant map). -/
theorem not_exists_diskBoundaryInclusion_comp_eq_id_two :
    Nontrivial (TopCat.diskBoundary.{u} 2 ⟶ TopCat.diskBoundary.{u} 2) ∧
      (∃ φ : TopCat.diskBoundary.{u} 2 ⟶ TopCat.diskBoundary.{u} 2,
        ∃ F : TopCat.disk.{u} 2 ⟶ TopCat.diskBoundary.{u} 2,
          TopCat.diskBoundaryInclusion 2 ≫ F = φ) ∧
      ¬ ∃ F : TopCat.disk.{u} 2 ⟶ TopCat.diskBoundary.{u} 2,
        TopCat.diskBoundaryInclusion 2 ≫ F = 𝟙 (TopCat.diskBoundary.{u} 2) := by
  let s₀ : TopCat.diskBoundary.{u} 2 := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
  let s₁ : TopCat.diskBoundary.{u} 2 := ULift.up ⟨EuclideanSpace.single 1 1, by simp⟩
  have hs : s₀ ≠ s₁ := fun h ↦ by
    have h0 : (s₀.down : EuclideanSpace ℝ (Fin 2)) 0 = (s₁.down : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun s : TopCat.diskBoundary.{u} 2 ↦ (s.down : EuclideanSpace ℝ (Fin 2)) 0) h
    simp [s₀, s₁] at h0
  have hnot : ¬ ∃ F : TopCat.disk.{u} 2 ⟶ TopCat.diskBoundary.{u} 2,
      TopCat.diskBoundaryInclusion 2 ≫ F = 𝟙 (TopCat.diskBoundary.{u} 2) := fun ⟨F, hF⟩ ↦
    (TauCeti.noRetraction_diskBoundary.{u} 2).false ⟨TopCat.diskBoundaryInclusion 2, F, hF⟩
  have hne_hom : (𝟙 (TopCat.diskBoundary.{u} 2) : _ ⟶ _) ≠
      TopCat.ofHom (ContinuousMap.const _ s₀) := fun h ↦
    hs (ConcreteCategory.congr_hom h s₁).symm
  exact ⟨⟨⟨𝟙 _, TopCat.ofHom (ContinuousMap.const _ s₀), hne_hom⟩⟩,
    ⟨TopCat.ofHom (ContinuousMap.const _ s₀), exists_diskBoundaryInclusion_comp_eq_const_two s₀⟩,
    hnot⟩

end TopCat.Hom

end
