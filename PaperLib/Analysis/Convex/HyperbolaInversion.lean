/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.LinearImageClosure
public import Mathlib.Analysis.Complex.Basic

/-!
# Continuous Ball-Union Reduction and Focal Hyperbola Branches in `ℂ`

This module establishes two general geometric and topological results unconditionally under standard
Lean axioms:

1. **Continuous ball-union reduction on pseudometric spaces** (`namespace PaperLib.Metric`): if a
   family of closed balls `Metric.closedBall (c r) (ρ r)` varies continuously in `r` over an
   order-connected real interval `I` with least element `α` where the radius vanishes (`ρ α = 0`),
   then every point in the union of the closed balls already lies on the boundary sphere
   `Metric.sphere (c r₁) (ρ r₁)` for some `r₁ ∈ I`. Specializations for `Set.Icc α β` and
   `Set.Ico α β` follow immediately, and a constant-radius counterexample on `ℂ` shows sharpness of
   the vanishing-radius hypothesis `ρ α = 0`.
2. **Focal hyperbola branches in `ℂ` and bridge to `Convex.hyperbolaBranch`**
   (`namespace PaperLib.Complex`): for any `δ : ℝ`, the focal hyperbola region
   `PaperLib.Complex.focalHyperbolaBranch δ = {w : ℂ | 2 * δ ≤ ‖w + 1‖ - ‖w - 1‖}` has foci
   `-1, 1` and focal-distance difference `2 * δ`. As an `ℝ`-parametrized family on `ℂ`, it is
   genuinely distinct from the fixed asymptotic-axis planar epigraph
   `Convex.hyperbolaBranch : Set (ℝ × ℝ)` in `PaperLib.Analysis.Convex.LinearImageClosure`
   (for instance, `PaperLib.Complex.focalHyperbolaBranch 0 = {w : ℂ | 0 ≤ w.re}` is a closed
   half-plane). On the open interval `0 < δ < 1`, however, `PaperLib.Complex.focalHyperbolaBranch δ`
   coincides with `{w : ℂ | 1 ≤ w.re ^ 2 / δ ^ 2 - w.im ^ 2 / (1 - δ ^ 2) ∧ 0 < w.re}`, equals
   the intersection of its closed tangent half-planes, and is the exact linear preimage of
   `Convex.hyperbolaBranch` under the continuous asymptotic-coordinate map
   `PaperLib.Complex.hyperbolaAsymptoteMap δ`, yielding convexity directly from
   `Convex.convex_hyperbolaBranch`.

## Main definitions

* `PaperLib.Complex.focalHyperbolaBranch`: the closed region in `ℂ` bounded by the focal hyperbola
  with foci `-1, 1` and focal-distance difference `2 * δ`.
* `PaperLib.Complex.hyperbolaAsymptoteMap`: real-linear asymptotic-coordinate map
  `ℂ →ₗ[ℝ] ℝ × ℝ` pulling back `Convex.hyperbolaBranch` to
  `PaperLib.Complex.focalHyperbolaBranch δ` for `0 < δ < 1`.

## Main results

* `PaperLib.Metric.iUnion_closedBall_eq_iUnion_sphere_of_continuous`,
  `PaperLib.Metric.iUnion_Icc_closedBall_eq_iUnion_sphere`,
  `PaperLib.Metric.iUnion_Ico_closedBall_eq_iUnion_sphere`: reduction of unions of continuously
  varying closed balls with zero initial radius to unions of spheres.
* `PaperLib.Metric.not_iUnion_Icc_closedBall_eq_iUnion_sphere_of_rho_ne_zero`: counterexample on
  `ℂ` showing sharpness of the vanishing-radius hypothesis `ρ α = 0`.
* `PaperLib.Complex.focalHyperbolaBranch_def`,
  `PaperLib.Complex.mem_focalHyperbolaBranch_iff`,
  `PaperLib.Complex.focalHyperbolaBranch_subset_of_le`,
  `PaperLib.Complex.focalHyperbolaBranch_antitone`,
  `PaperLib.Complex.conj_mem_focalHyperbolaBranch_iff`,
  `PaperLib.Complex.focalHyperbolaBranch_zero`,
  `PaperLib.Complex.isClosed_focalHyperbolaBranch`: basic membership, monotonicity, conjugation
  symmetry, degenerate half-plane case, and closedness of `focalHyperbolaBranch`.
* `PaperLib.Complex.mem_focalHyperbolaBranch_iff_sq`,
  `PaperLib.Complex.focalHyperbolaBranch_eq_sq`,
  `PaperLib.Complex.le_re_of_mem_focalHyperbolaBranch`,
  `PaperLib.Complex.focalHyperbolaBranch_eq_iInter_tangent`: Cartesian quadratic and tangent
  half-plane characterizations for `0 < δ < 1`.
* `PaperLib.Complex.hyperbolaAsymptoteMap_apply`,
  `PaperLib.Complex.continuous_hyperbolaAsymptoteMap`,
  `PaperLib.Complex.mem_focalHyperbolaBranch_iff_mem_convex_hyperbolaBranch`,
  `PaperLib.Complex.focalHyperbolaBranch_eq_preimage_convex_hyperbolaBranch`,
  `PaperLib.Complex.convex_focalHyperbolaBranch`: continuity, asymptotic-coordinate preimage
  equivalence with `Convex.hyperbolaBranch`, and convexity for `0 < δ < 1`.

## References

* [J. R. Munkres, *Topology*][Munkres2000] (2000), 2nd ed., Prentice Hall, Inc., Upper Saddle
  River, NJ, Chapter 3, §24 (Theorem 24.3), ISBN 0-13-181629-2.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Chapter 2, §§2.1–2.3 and 2.5, ISBN 978-0-521-83378-3.
* [R. Schneider, *Convex bodies: the Brunn-Minkowski theory*][schneider2014] (2014), 2nd expanded
  ed., Encyclopedia of Mathematics and its Applications 151, Cambridge University Press, Chapter 1,
  §1.3, doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7, Zbl 1287.52001.

## Tags

ball union, sphere, intermediate value theorem, focal hyperbola, convex set
-/

public section

open Set
open scoped Topology

namespace PaperLib

/-! ### Continuous ball-union reduction -/

namespace Metric

section BallUnion

/-- If centers `c : ℝ → X` and radii `ρ : ℝ → ℝ` vary continuously on an order-connected real
interval `I` with least element `α` satisfying `ρ α = 0`, then the union of the closed balls
`Metric.closedBall (c r) (ρ r)` over `r ∈ I` equals the union of the corresponding spheres
`Metric.sphere (c r) (ρ r)`. -/
theorem iUnion_closedBall_eq_iUnion_sphere_of_continuous
    {X : Type*} [PseudoMetricSpace X] {I : Set ℝ} {α : ℝ}
    {c : ℝ → X} {ρ : ℝ → ℝ}
    (hI : I.OrdConnected) (hα : IsLeast I α)
    (hc : ContinuousOn c I) (hρ : ContinuousOn ρ I) (hρα : ρ α = 0) :
    (⋃ r ∈ I, Metric.closedBall (c r) (ρ r)) =
      ⋃ r ∈ I, Metric.sphere (c r) (ρ r) := by
  refine Subset.antisymm ?_ (iUnion₂_mono fun r _ ↦ Metric.sphere_subset_closedBall)
  intro z hz
  rcases mem_iUnion₂.mp hz with ⟨r₀, hr₀, hz₀⟩
  have hαr₀ : α ≤ r₀ := hα.2 hr₀
  have hsub : Icc α r₀ ⊆ I := hI.out hα.1 hr₀
  let g : ℝ → ℝ := fun r ↦ dist z (c r) - ρ r
  have hg_cont : ContinuousOn g (Icc α r₀) :=
    ((continuous_const.dist continuous_id).comp_continuousOn (hc.mono hsub)).sub (hρ.mono hsub)
  have hgα : 0 ≤ g α := by
    simp only [g, hρα, sub_zero]
    exact dist_nonneg
  have hgr₀ : g r₀ ≤ 0 := sub_nonpos.mpr (Metric.mem_closedBall.mp hz₀)
  have h0_mem : (0 : ℝ) ∈ g '' Icc α r₀ :=
    intermediate_value_Icc' hαr₀ hg_cont ⟨hgr₀, hgα⟩
  rcases h0_mem with ⟨r₁, hr₁, hgr₁⟩
  refine mem_iUnion₂.mpr ⟨r₁, hsub hr₁, ?_⟩
  exact Metric.mem_sphere.mpr (sub_eq_zero.mp hgr₁)

/-- On a closed interval `[α, β]`, if centers `c` and radii `ρ` are continuous with `ρ α = 0`,
then the union of the closed balls `Metric.closedBall (c r) (ρ r)` equals the union of the spheres
`Metric.sphere (c r) (ρ r)`. -/
theorem iUnion_Icc_closedBall_eq_iUnion_sphere
    {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {c : ℝ → X} {ρ : ℝ → ℝ}
    (hc : ContinuousOn c (Icc α β)) (hρ : ContinuousOn ρ (Icc α β)) (hρα : ρ α = 0) :
    (⋃ r ∈ Icc α β, Metric.closedBall (c r) (ρ r)) =
      ⋃ r ∈ Icc α β, Metric.sphere (c r) (ρ r) := by
  by_cases h : α ≤ β
  · exact iUnion_closedBall_eq_iUnion_sphere_of_continuous ordConnected_Icc (isLeast_Icc h)
      hc hρ hρα
  · simp [Icc_eq_empty h]

/-- On a half-open interval `[α, β)`, if centers `c` and radii `ρ` are continuous with `ρ α = 0`,
then the union of the closed balls `Metric.closedBall (c r) (ρ r)` equals the union of the spheres
`Metric.sphere (c r) (ρ r)`. -/
theorem iUnion_Ico_closedBall_eq_iUnion_sphere
    {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {c : ℝ → X} {ρ : ℝ → ℝ}
    (hc : ContinuousOn c (Ico α β)) (hρ : ContinuousOn ρ (Ico α β)) (hρα : ρ α = 0) :
    (⋃ r ∈ Ico α β, Metric.closedBall (c r) (ρ r)) =
      ⋃ r ∈ Ico α β, Metric.sphere (c r) (ρ r) := by
  by_cases h : α < β
  · exact iUnion_closedBall_eq_iUnion_sphere_of_continuous ordConnected_Ico (isLeast_Ico h)
      hc hρ hρα
  · simp [Ico_eq_empty h]

end BallUnion

end Metric

/-! ### Focal hyperbola branches in `ℂ` and bridge to `Convex.hyperbolaBranch` -/

namespace Complex

section FocalHyperbolaBranch

open _root_.Convex (hyperbolaBranch mem_hyperbolaBranch_iff convex_hyperbolaBranch)

/-- The closed region in `ℂ` bounded by the focal hyperbola with foci `-1` and `1` and
focal-distance difference `2 * δ`, defined as `{w : ℂ | 2 * δ ≤ ‖w + 1‖ - ‖w - 1‖}`.
For `0 < δ < 1`, this pulls back the canonical planar epigraph `Convex.hyperbolaBranch` along
`PaperLib.Complex.hyperbolaAsymptoteMap δ`; for `δ = 0`, it degenerates to the closed right
half-plane `{w : ℂ | 0 ≤ w.re}`. -/
def focalHyperbolaBranch (δ : ℝ) : Set ℂ :=
  {w : ℂ | 2 * δ ≤ ‖w + 1‖ - ‖w - 1‖}

/-- Definitional presentation of `PaperLib.Complex.focalHyperbolaBranch`. -/
theorem focalHyperbolaBranch_def (δ : ℝ) :
    focalHyperbolaBranch δ = {w : ℂ | 2 * δ ≤ ‖w + 1‖ - ‖w - 1‖} := by
  rfl

/-- Membership characterization for `PaperLib.Complex.focalHyperbolaBranch`. -/
@[simp, grind =]
theorem mem_focalHyperbolaBranch_iff {δ : ℝ} {w : ℂ} :
    w ∈ focalHyperbolaBranch δ ↔ 2 * δ ≤ ‖w + 1‖ - ‖w - 1‖ := by
  rfl

/-- `PaperLib.Complex.focalHyperbolaBranch` is antitone in the focal parameter `δ`. -/
@[gcongr]
theorem focalHyperbolaBranch_subset_of_le {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    focalHyperbolaBranch δ₂ ⊆ focalHyperbolaBranch δ₁ := fun _ hw ↦
  le_trans (by linarith) (mem_focalHyperbolaBranch_iff.mp hw)

/-- `PaperLib.Complex.focalHyperbolaBranch` is antitone as a function `ℝ → Set ℂ`. -/
theorem focalHyperbolaBranch_antitone : Antitone focalHyperbolaBranch :=
  fun _ _ hδ ↦ focalHyperbolaBranch_subset_of_le hδ

/-- `PaperLib.Complex.focalHyperbolaBranch δ` is symmetric under complex conjugation. -/
theorem conj_mem_focalHyperbolaBranch_iff {δ : ℝ} {w : ℂ} :
    starRingEnd ℂ w ∈ focalHyperbolaBranch δ ↔ w ∈ focalHyperbolaBranch δ := by
  simp only [mem_focalHyperbolaBranch_iff]
  have h1 : ‖starRingEnd ℂ w + 1‖ = ‖w + 1‖ := by
    rw [← Complex.norm_conj (w + 1), map_add, map_one]
  have h2 : ‖starRingEnd ℂ w - 1‖ = ‖w - 1‖ := by
    rw [← Complex.norm_conj (w - 1), map_sub, map_one]
  rw [h1, h2]

private lemma norm_add_one_sq (w : ℂ) : ‖w + 1‖ ^ 2 = (w.re + 1) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  ring

private lemma norm_sub_one_sq (w : ℂ) : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  ring

/-- At `δ = 0`, `PaperLib.Complex.focalHyperbolaBranch 0` is the closed right half-plane
`{w : ℂ | 0 ≤ w.re}`, witnessing its distinction as a parametrized family on `ℂ` from the fixed
first-quadrant epigraph `Convex.hyperbolaBranch`. -/
theorem focalHyperbolaBranch_zero :
    focalHyperbolaBranch 0 = {w : ℂ | 0 ≤ w.re} := by
  ext w
  rw [mem_focalHyperbolaBranch_iff, Set.mem_ofPred_eq]
  have hA0 : 0 ≤ ‖w + 1‖ := norm_nonneg _
  have hB0 : 0 ≤ ‖w - 1‖ := norm_nonneg _
  have hAsq : ‖w + 1‖ ^ 2 = (w.re + 1) ^ 2 + w.im ^ 2 := norm_add_one_sq w
  have hBsq : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := norm_sub_one_sq w
  constructor <;> intro h <;> nlinarith

/-- For `0 < δ < 1`, a complex number `w` belongs to `PaperLib.Complex.focalHyperbolaBranch δ` if
and only if `1 ≤ w.re ^ 2 / δ ^ 2 - w.im ^ 2 / (1 - δ ^ 2)` and `0 < w.re`. -/
theorem mem_focalHyperbolaBranch_iff_sq {δ : ℝ} {w : ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    w ∈ focalHyperbolaBranch δ ↔
      1 ≤ w.re ^ 2 / δ ^ 2 - w.im ^ 2 / (1 - δ ^ 2) ∧ 0 < w.re := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have h1δ2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hA0 : 0 ≤ ‖w + 1‖ := norm_nonneg _
  have hB0 : 0 ≤ ‖w - 1‖ := norm_nonneg _
  have hAsq : ‖w + 1‖ ^ 2 = (w.re + 1) ^ 2 + w.im ^ 2 := norm_add_one_sq w
  have hBsq : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := norm_sub_one_sq w
  -- Step 1: Clear positive denominators to equate the quadratic inequality with
  -- `δ ^ 2 * ‖w - 1‖ ^ 2 ≤ (w.re - δ ^ 2) ^ 2`.
  have hquad_iff :
      1 ≤ w.re ^ 2 / δ ^ 2 - w.im ^ 2 / (1 - δ ^ 2) ↔
        δ ^ 2 * ‖w - 1‖ ^ 2 ≤ (w.re - δ ^ 2) ^ 2 := by
    rw [hBsq]
    have hmul : 0 < δ ^ 2 * (1 - δ ^ 2) := mul_pos hδ2 h1δ2
    have hclear :
        (w.re ^ 2 / δ ^ 2 - w.im ^ 2 / (1 - δ ^ 2)) * (δ ^ 2 * (1 - δ ^ 2)) =
          w.re ^ 2 * (1 - δ ^ 2) - w.im ^ 2 * δ ^ 2 := by
      field_simp
    rw [← mul_le_mul_iff_left₀ hmul, one_mul, hclear]
    constructor <;> intro h <;> nlinarith
  -- Step 2: Relate `2 * δ ≤ ‖w + 1‖ - ‖w - 1‖` to `δ * ‖w - 1‖ ≤ w.re - δ ^ 2` by squaring.
  rw [mem_focalHyperbolaBranch_iff, hquad_iff]
  constructor
  · intro h
    have hAB : ‖w - 1‖ + 2 * δ ≤ ‖w + 1‖ := by linarith
    have hsq : (‖w - 1‖ + 2 * δ) ^ 2 ≤ ‖w + 1‖ ^ 2 := by nlinarith
    have hlin : δ * ‖w - 1‖ ≤ w.re - δ ^ 2 := by nlinarith
    have hre : 0 < w.re := by nlinarith
    refine ⟨?_, hre⟩
    have hδB0 : 0 ≤ δ * ‖w - 1‖ := mul_nonneg hδ0.le hB0
    nlinarith
  · rintro ⟨hsq, hre⟩
    have hx_ge : δ ^ 2 ≤ w.re ^ 2 := by
      have : δ ^ 2 * (1 - δ ^ 2) ≤ w.re ^ 2 * (1 - δ ^ 2) - w.im ^ 2 * δ ^ 2 := by nlinarith
      have : 0 ≤ w.im ^ 2 * δ ^ 2 := by positivity
      nlinarith
    have hx_ge_δ : δ ≤ w.re := by nlinarith
    have hx_sub : 0 ≤ w.re - δ ^ 2 := by nlinarith
    have hlin : δ * ‖w - 1‖ ≤ w.re - δ ^ 2 := by nlinarith
    have hsq2 : (‖w - 1‖ + 2 * δ) ^ 2 ≤ ‖w + 1‖ ^ 2 := by nlinarith
    nlinarith

/-- For `0 < δ < 1`, `PaperLib.Complex.focalHyperbolaBranch δ` admits the Cartesian quadratic
description `{w : ℂ | 1 ≤ w.re ^ 2 / δ ^ 2 - w.im ^ 2 / (1 - δ ^ 2) ∧ 0 < w.re}`. -/
theorem focalHyperbolaBranch_eq_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    focalHyperbolaBranch δ =
      {w : ℂ | 1 ≤ w.re ^ 2 / δ ^ 2 - w.im ^ 2 / (1 - δ ^ 2) ∧ 0 < w.re} :=
  Set.ext fun _ ↦ mem_focalHyperbolaBranch_iff_sq hδ0 hδ1

/-- Every point of `PaperLib.Complex.focalHyperbolaBranch δ` (for `0 < δ < 1`) has real part at
least `δ`. -/
theorem le_re_of_mem_focalHyperbolaBranch {δ : ℝ} {w : ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hw : w ∈ focalHyperbolaBranch δ) : δ ≤ w.re := by
  obtain ⟨hsq, hre⟩ := (mem_focalHyperbolaBranch_iff_sq hδ0 hδ1).mp hw
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have h1δ2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hy : 0 ≤ w.im ^ 2 / (1 - δ ^ 2) := div_nonneg (sq_nonneg _) h1δ2.le
  have hx : 1 ≤ w.re ^ 2 / δ ^ 2 := by linarith
  have hx2 : δ ^ 2 ≤ w.re ^ 2 := by
    have := mul_le_mul_of_nonneg_right hx hδ2.le
    simpa [div_mul_cancel₀ _ hδ2.ne'] using this
  nlinarith

/-- For every real `δ`, `PaperLib.Complex.focalHyperbolaBranch δ` is closed in `ℂ`. -/
theorem isClosed_focalHyperbolaBranch (δ : ℝ) : IsClosed (focalHyperbolaBranch δ) := by
  have hcont : Continuous (fun w : ℂ ↦ ‖w + 1‖ - ‖w - 1‖) :=
    ((continuous_id.add continuous_const).norm).sub ((continuous_id.sub continuous_const).norm)
  exact isClosed_Ici.preimage hcont

/-- Real-linear asymptotic-coordinate map sending `w : ℂ` to
`(w.re / δ + w.im / √(1 - δ ^ 2), w.re / δ - w.im / √(1 - δ ^ 2))`.
For `0 < δ < 1`, this map pulls the canonical planar epigraph `Convex.hyperbolaBranch` back to
`PaperLib.Complex.focalHyperbolaBranch δ`. -/
noncomputable def hyperbolaAsymptoteMap (δ : ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ where
  toFun w := (w.re / δ + w.im / √(1 - δ ^ 2), w.re / δ - w.im / √(1 - δ ^ 2))
  map_add' u v := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im, add_div] <;> ring
  map_smul' c w := by
    ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero,
        RingHom.id_apply, mul_div_assoc] <;>
      ring

/-- Evaluation formula for `PaperLib.Complex.hyperbolaAsymptoteMap`. -/
@[simp]
theorem hyperbolaAsymptoteMap_apply (δ : ℝ) (w : ℂ) :
    hyperbolaAsymptoteMap δ w =
      (w.re / δ + w.im / √(1 - δ ^ 2), w.re / δ - w.im / √(1 - δ ^ 2)) := by
  rfl

/-- `PaperLib.Complex.hyperbolaAsymptoteMap δ` is continuous for every `δ : ℝ`. -/
@[fun_prop]
theorem continuous_hyperbolaAsymptoteMap (δ : ℝ) : Continuous (hyperbolaAsymptoteMap δ) := by
  change Continuous fun w : ℂ ↦
    (w.re / δ + w.im / √(1 - δ ^ 2), w.re / δ - w.im / √(1 - δ ^ 2))
  exact ((Complex.continuous_re.div_const _).add (Complex.continuous_im.div_const _)).prodMk
    ((Complex.continuous_re.div_const _).sub (Complex.continuous_im.div_const _))

/-- Equivalence bridge to `Convex.hyperbolaBranch`: for `0 < δ < 1`, a complex number `w` lies in
`PaperLib.Complex.focalHyperbolaBranch δ` if and only if its asymptotic coordinates
`PaperLib.Complex.hyperbolaAsymptoteMap δ w` lie in `Convex.hyperbolaBranch`. -/
theorem mem_focalHyperbolaBranch_iff_mem_convex_hyperbolaBranch
    {δ : ℝ} {w : ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    w ∈ focalHyperbolaBranch δ ↔ hyperbolaAsymptoteMap δ w ∈ hyperbolaBranch := by
  have h1δ2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hs_sq : √(1 - δ ^ 2) ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt h1δ2.le
  rw [mem_focalHyperbolaBranch_iff_sq hδ0 hδ1, mem_hyperbolaBranch_iff,
    hyperbolaAsymptoteMap_apply]
  dsimp only
  have hprod :
      (w.re / δ + w.im / √(1 - δ ^ 2)) * (w.re / δ - w.im / √(1 - δ ^ 2)) =
        w.re ^ 2 / δ ^ 2 - w.im ^ 2 / (1 - δ ^ 2) := by
    have hdiff :
        (w.re / δ + w.im / √(1 - δ ^ 2)) * (w.re / δ - w.im / √(1 - δ ^ 2)) =
          (w.re / δ) ^ 2 - (w.im / √(1 - δ ^ 2)) ^ 2 := by ring
    rw [hdiff, div_pow, div_pow, hs_sq]
  rw [hprod]
  constructor
  · rintro ⟨hsq, hre⟩
    have hdiv : 0 < w.re / δ := div_pos hre hδ0
    have hpos_u : 0 < w.re / δ + w.im / √(1 - δ ^ 2) := by
      by_contra hu
      have hu' : w.re / δ + w.im / √(1 - δ ^ 2) ≤ 0 := not_lt.mp hu
      have hv : 0 < w.re / δ - w.im / √(1 - δ ^ 2) := by linarith
      have : (w.re / δ + w.im / √(1 - δ ^ 2)) * (w.re / δ - w.im / √(1 - δ ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hu' hv.le
      linarith
    have hnonneg_v : 0 ≤ w.re / δ - w.im / √(1 - δ ^ 2) := by
      by_contra hv
      have hv' : w.re / δ - w.im / √(1 - δ ^ 2) < 0 := not_le.mp hv
      have : (w.re / δ + w.im / √(1 - δ ^ 2)) * (w.re / δ - w.im / √(1 - δ ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos_u.le hv'.le
      linarith
    exact ⟨hpos_u, hnonneg_v, hsq⟩
  · rintro ⟨hu, hv, hsq⟩
    have hdiv : 0 < w.re / δ := by linarith
    exact ⟨hsq, (div_pos_iff_of_pos_right hδ0).mp hdiv⟩

/-- For `0 < δ < 1`, `PaperLib.Complex.focalHyperbolaBranch δ` is the exact linear preimage of the
canonical planar hyperbola epigraph `Convex.hyperbolaBranch` under
`PaperLib.Complex.hyperbolaAsymptoteMap δ`. -/
theorem focalHyperbolaBranch_eq_preimage_convex_hyperbolaBranch
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    focalHyperbolaBranch δ = hyperbolaAsymptoteMap δ ⁻¹' hyperbolaBranch :=
  Set.ext fun _ ↦ mem_focalHyperbolaBranch_iff_mem_convex_hyperbolaBranch hδ0 hδ1

/-- Tangent half-plane characterization: for `0 < δ < 1`,
`PaperLib.Complex.focalHyperbolaBranch δ` is the intersection of the closed tangent half-planes
at all points `(x₀, y₀)` on its boundary branch. -/
theorem focalHyperbolaBranch_eq_iInter_tangent {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    focalHyperbolaBranch δ =
      ⋂ p : {p : ℝ × ℝ // 0 < p.1 ∧ p.1 ^ 2 / δ ^ 2 - p.2 ^ 2 / (1 - δ ^ 2) = 1},
        {w : ℂ | 1 ≤ (p.1.1 / δ ^ 2) * w.re - (p.1.2 / (1 - δ ^ 2)) * w.im} := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have h1δ2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hs_pos : 0 < √(1 - δ ^ 2) := Real.sqrt_pos.mpr h1δ2
  have hs_sq : √(1 - δ ^ 2) ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt h1δ2.le
  ext w
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · -- Step 1: Every branch point satisfies each tangent half-plane inequality via Cauchy–Schwarz.
    intro hw ⟨⟨x₀, y₀⟩, hx₀, hxy₀⟩
    obtain ⟨hsq, hre⟩ := (mem_focalHyperbolaBranch_iff_sq hδ0 hδ1).mp hw
    set a₁ : ℝ := x₀ / δ
    set b₁ : ℝ := y₀ / √(1 - δ ^ 2)
    set a₂ : ℝ := w.re / δ
    set b₂ : ℝ := w.im / √(1 - δ ^ 2)
    have ha₁ : 0 < a₁ := div_pos hx₀ hδ0
    have ha₂ : 0 < a₂ := div_pos hre hδ0
    have h1 : a₁ ^ 2 = 1 + b₁ ^ 2 := by
      have : a₁ ^ 2 - b₁ ^ 2 = 1 := by
        simp only [a₁, b₁, div_pow, hs_sq]
        exact hxy₀
      linarith
    have h2 : 1 + b₂ ^ 2 ≤ a₂ ^ 2 := by
      have : 1 ≤ a₂ ^ 2 - b₂ ^ 2 := by
        simp only [a₂, b₂, div_pow, hs_sq]
        exact hsq
      linarith
    have hprod : 1 + b₁ * b₂ ≤ a₁ * a₂ := by
      have hsq_diff : (1 + b₁ * b₂) ^ 2 ≤ (a₁ * a₂) ^ 2 := by
        have hcs : (1 + b₁ * b₂) ^ 2 ≤ (1 + b₁ ^ 2) * (1 + b₂ ^ 2) := by
          nlinarith [sq_nonneg (b₁ - b₂)]
        have hle : (1 + b₁ ^ 2) * (1 + b₂ ^ 2) ≤ a₁ ^ 2 * a₂ ^ 2 := by
          rw [← h1]
          exact mul_le_mul_of_nonneg_left h2 (sq_nonneg a₁)
        nlinarith
      nlinarith [mul_pos ha₁ ha₂]
    have hlhs : a₁ * a₂ - b₁ * b₂ =
        (x₀ / δ ^ 2) * w.re - (y₀ / (1 - δ ^ 2)) * w.im := by
      simp only [a₁, b₁, a₂, b₂]
      field_simp
      rw [hs_sq]
    linarith
  · -- Step 2: Conversely, test the vertex `(δ, 0)` and the horizontal-slice tangent point
    -- `(δ * √(1 + w.im ^ 2 / (1 - δ ^ 2)), w.im)`.
    intro h
    rw [mem_focalHyperbolaBranch_iff_sq hδ0 hδ1]
    have hv : (δ, (0 : ℝ)) ∈
        {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ^ 2 / δ ^ 2 - p.2 ^ 2 / (1 - δ ^ 2) = 1} := by
      refine ⟨hδ0, ?_⟩
      field_simp
      ring
    have hre_ge : δ ≤ w.re := by
      have h1 := h ⟨(δ, 0), hv⟩
      simp only [zero_div, zero_mul, sub_zero] at h1
      have : 1 ≤ w.re / δ := by
        have heq : δ / δ ^ 2 * w.re = w.re / δ := by field_simp
        linarith
      have := mul_le_mul_of_nonneg_right this hδ0.le
      simpa [div_mul_cancel₀ _ hδ0.ne'] using this
    have hre : 0 < w.re := lt_of_lt_of_le hδ0 hre_ge
    refine ⟨?_, hre⟩
    set r : ℝ := √(1 + w.im ^ 2 / (1 - δ ^ 2))
    have hr_arg : 0 < 1 + w.im ^ 2 / (1 - δ ^ 2) := by positivity
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_arg
    have hr_sq : r ^ 2 = 1 + w.im ^ 2 / (1 - δ ^ 2) := Real.sq_sqrt hr_arg.le
    have hp : (δ * r, w.im) ∈
        {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ^ 2 / δ ^ 2 - p.2 ^ 2 / (1 - δ ^ 2) = 1} := by
      refine ⟨mul_pos hδ0 hr_pos, ?_⟩
      have : (δ * r) ^ 2 / δ ^ 2 = r ^ 2 := by field_simp
      rw [this, hr_sq]
      ring
    have htan := h ⟨(δ * r, w.im), hp⟩
    have hstep : r ^ 2 ≤ r * (w.re / δ) := by
      have heq : (δ * r / δ ^ 2) * w.re = r * (w.re / δ) := by field_simp
      have heq2 : w.im / (1 - δ ^ 2) * w.im = w.im ^ 2 / (1 - δ ^ 2) := by ring
      linarith
    have hr_le : r ≤ w.re / δ := by nlinarith
    have hr2_le : r ^ 2 ≤ (w.re / δ) ^ 2 := by nlinarith
    rw [hr_sq, div_pow] at hr2_le
    linarith

/-- For `0 < δ < 1`, the focal hyperbola branch `PaperLib.Complex.focalHyperbolaBranch δ` is
convex, obtained by pulling back `Convex.convex_hyperbolaBranch` along
`PaperLib.Complex.hyperbolaAsymptoteMap δ`. -/
theorem convex_focalHyperbolaBranch {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Convex ℝ (focalHyperbolaBranch δ) := by
  rw [focalHyperbolaBranch_eq_preimage_convex_hyperbolaBranch hδ0 hδ1]
  exact convex_hyperbolaBranch.linear_preimage (hyperbolaAsymptoteMap δ)

-- Non-vacuity and non-membership sanity examples for `PaperLib.Complex.focalHyperbolaBranch`.
example : (0 : ℂ) ∈ focalHyperbolaBranch 0 := by
  rw [focalHyperbolaBranch_zero, Set.mem_ofPred_eq]
  simp only [Complex.zero_re, le_refl]

example : (1 : ℂ) ∈ focalHyperbolaBranch (1 / 2) := by
  rw [mem_focalHyperbolaBranch_iff_sq (by norm_num) (by norm_num)]
  norm_num

example : (0 : ℂ) ∉ focalHyperbolaBranch (1 / 2) := by
  rw [mem_focalHyperbolaBranch_iff_sq (by norm_num) (by norm_num)]
  norm_num

end FocalHyperbolaBranch

end Complex

/-! ### Non-vacuity and sharpness witnesses -/

namespace Metric

section Witnesses

-- Non-vacuity witness for continuous ball-union reduction on `ℂ`: concentric closed disks around
-- `0` of radii `r ∈ [0, 1]` have the same union as the corresponding circles.
example :
    (⋃ r ∈ Icc (0 : ℝ) 1, Metric.closedBall (0 : ℂ) r) =
      ⋃ r ∈ Icc (0 : ℝ) 1, Metric.sphere (0 : ℂ) r :=
  iUnion_Icc_closedBall_eq_iUnion_sphere continuousOn_const continuousOn_id rfl

/-- Sharpness counterexample for the vanishing-radius hypothesis `ρ α = 0`: with constant radius
`ρ r = 1` on `[0, 1]`, the center `0 : ℂ` lies in the union of closed disks but not in the union
of spheres. -/
theorem not_iUnion_Icc_closedBall_eq_iUnion_sphere_of_rho_ne_zero :
    (⋃ r ∈ Icc (0 : ℝ) 1, Metric.closedBall (0 : ℂ) 1) ≠
      ⋃ r ∈ Icc (0 : ℝ) 1, Metric.sphere (0 : ℂ) 1 := by
  intro heq
  have hmem : (0 : ℂ) ∈ ⋃ r ∈ Icc (0 : ℝ) 1, Metric.closedBall (0 : ℂ) 1 :=
    mem_iUnion₂.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self zero_le_one⟩
  rw [heq] at hmem
  rcases mem_iUnion₂.mp hmem with ⟨r, _, hr⟩
  simp only [Metric.mem_sphere, dist_self] at hr
  exact zero_ne_one hr

end Witnesses

end Metric

end PaperLib

end
