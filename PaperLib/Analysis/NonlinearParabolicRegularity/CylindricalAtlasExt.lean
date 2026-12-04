/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalParametrix

import PaperLib.Analysis.PDE.ParabolicHolderCommutator

/-!
# Right-Endpoint Time Extension and Canonical Atlas Reconstruction

This module builds two bridges between `ParabolicC2HolderSpace` solutions on a slab `[a, b]` and
classical cylindrical parabolic PDE analysis on `closure (cylDomain Ω)`:

1. **Right-endpoint time extension** (`parabolicC2TimeRightExt`): linear extension beyond `t = b`,
   giving two-sided `HasDerivAt` on `Ioc a b` (including `t = b`), joint continuity on
   `Icc a b ×ˢ univ`, spatial `C²` regularity, and pointwise agreement with `cylParabolicOpL` and
   `HasHomogLateralNeumann`.
2. **Canonical Fermi-atlas reconstruction** (`atlasInterior`, `atlasBoundary`, `reconstructAtlas`):
   chart decomposition and reconstruction of a Neumann `ParabolicC2HolderSpace` map depending only
   on values in `closure (cylDomain Ω)`, with idempotence, seam compatibility, commutation with
   `restrictL`, global `C⁰` bounds from `closure (cylDomain Ω)`, and slab-independent norm and
   spatial-trace estimates.

## Main declarations

* `TauCeti.PDE.parabolicC2TimeRightExt`, `TauCeti.PDE.hasDerivAt_parabolicC2TimeRightExt`,
  `TauCeti.PDE.pde_parabolicC2TimeRightExt_eq_cylParabolicOpL`,
  `TauCeti.PDE.neumann_parabolicC2TimeRightExt`
* `TauCeti.PDE.timeDerivL_evenReflectParabolicC2`,
  `TauCeti.PDE.cylToFunExt_mem_closure_of_pullCutoff_ne_zero`
* `TauCeti.PDE.atlasInterior`, `TauCeti.PDE.atlasBoundary`, `TauCeti.PDE.reconstructAtlas`
* `TauCeti.PDE.reconstructAtlas_eq_on_closure`,
  `TauCeti.PDE.hasHomogLateralNeumann_reconstructAtlas`,
  `TauCeti.PDE.reconstructAtlas_congr_on_closure`, `TauCeti.PDE.reconstructAtlas_idempotent`
* `TauCeti.PDE.reconstructAtlas_eq_at_seam`,
  `TauCeti.PDE.timeDerivL_reconstructAtlas_eq_at_seam`,
  `TauCeti.PDE.restrictL_reconstructAtlas`
* `TauCeti.PDE.norm_valueL_reconstructAtlas_le`, `TauCeti.PDE.exists_norm_reconstructAtlas_le`,
  `TauCeti.PDE.exists_norm_atlasPieces_and_trace_le`,
  `TauCeti.PDE.cylParabolicOpL_reconstructAtlas_eq_on_closure`
-/

public section
noncomputable section

open Filter Set Topology Metric InnerProductSpace TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity PaperLib.Analysis.PDE
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction Laplacian

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearParabolicRegularity

/-! ### Classical right-endpoint time extension and PDE bridge -/

section ParabolicTimeRightExt

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear right-endpoint time extension of a `ParabolicC2HolderSpace` function on `[a, b]`,
agreeing with `u` on `[a, b]` and extending linearly with slope `timeDerivL u (·, b)` for `t > b`
so that `HasDerivAt` holds on the entire half-open interval `Ioc a b` including `t = b`. -/
def parabolicC2TimeRightExt {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E ℝ hab) (t : ℝ) (x : E) : ℝ :=
  if t ≤ b then
    u (slabMk x (projIcc a b hab.le t))
  else
    u (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) +
      (t - b) * timeDerivL u (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩)

/-- On `[a, b]`, the right-endpoint extension `parabolicC2TimeRightExt u` agrees pointwise with
`u`. -/
theorem parabolicC2TimeRightExt_of_mem_Icc {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E ℝ hab) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    parabolicC2TimeRightExt u t x = u (slabMk x ⟨t, ht⟩) := by
  simp [parabolicC2TimeRightExt, ht.2, projIcc_of_mem hab.le ht]

/-- Joint continuity of `parabolicC2TimeRightExt u` on `[a, b] × univ`. -/
theorem continuousOn_parabolicC2TimeRightExt {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E ℝ hab) :
    ContinuousOn (Function.uncurry (parabolicC2TimeRightExt u)) (Icc a b ×ˢ univ) := by
  have hcont : Continuous fun p : ℝ × E ↦ timeExtension hab.le u p.2 p.1 :=
    continuous_timeExtension hab.le (valueL u).continuous
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  dsimp only
  rw [Function.uncurry_apply_pair, parabolicC2TimeRightExt_of_mem_Icc u hp.1 p.2, timeExtension_def]
  dsimp only
  rw [projIcc_of_mem hab.le hp.1]

/-- Pointwise bound `|parabolicC2TimeRightExt u t x| ≤ ‖valueL u‖` for `t ∈ [a, b]`. -/
theorem abs_parabolicC2TimeRightExt_le {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E ℝ hab) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    |parabolicC2TimeRightExt u t x| ≤ ‖valueL u‖ := by
  rw [parabolicC2TimeRightExt_of_mem_Icc u ht x, ← Real.norm_eq_abs]
  exact (valueL u).norm_coe_le_norm (slabMk x ⟨t, ht⟩)

/-- Two-sided time differentiability of `parabolicC2TimeRightExt u` at every `t ∈ Ioc a b`
(including the right endpoint `b`) with derivative `timeDerivL u (slabMk x ⟨t, _⟩)`. -/
theorem hasDerivAt_parabolicC2TimeRightExt {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E ℝ hab) {t : ℝ} (ht : t ∈ Ioc a b) (x : E) :
    HasDerivAt (fun s ↦ parabolicC2TimeRightExt u s x)
      (timeDerivL u (slabMk x ⟨t, Ioc_subset_Icc_self ht⟩)) t := by
  rcases ht.2.lt_or_eq with hlt | htb
  · have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 hlt
    have h1 : HasDerivAt (timeExtension hab.le u x)
        (timeDerivL u (slabMk x ⟨t, Ioc_subset_Icc_self ht⟩)) t :=
      (u.hasTimeDerivWithinAt x ⟨t, Ioc_subset_Icc_self ht⟩).hasDerivAt hnhds
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with s hs
    rw [parabolicC2TimeRightExt_of_mem_Icc u hs x, timeExtension_def]
    dsimp only
    rw [projIcc_of_mem hab.le hs]
  · subst htb
    have hleft : HasDerivWithinAt (fun s ↦ parabolicC2TimeRightExt u s x)
        (timeDerivL u (slabMk x ⟨t, right_mem_Icc.mpr hab.le⟩)) (Iic t) t := by
      have h1 := u.hasTimeDerivWithinAt x ⟨t, right_mem_Icc.mpr hab.le⟩
      have hmem : Icc a t ∈ 𝓝[Iic t] t := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Ioi a, Ioi_mem_nhds hab, fun s hs ↦ ⟨hs.1.le, hs.2⟩⟩
      have h2 : HasDerivWithinAt (timeExtension hab.le u x)
          (timeDerivL u (slabMk x ⟨t, right_mem_Icc.mpr hab.le⟩)) (Iic t) t :=
        h1.mono_of_mem_nhdsWithin hmem
      refine h2.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hmem] with s hs
        rw [parabolicC2TimeRightExt_of_mem_Icc u hs x, timeExtension_def]
        dsimp only
        rw [projIcc_of_mem hab.le hs]
      · rw [parabolicC2TimeRightExt_of_mem_Icc u (right_mem_Icc.mpr hab.le) x, timeExtension_def]
        dsimp only
        rw [projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)]
    have hright : HasDerivWithinAt (fun s ↦ parabolicC2TimeRightExt u s x)
        (timeDerivL u (slabMk x ⟨t, right_mem_Icc.mpr hab.le⟩)) (Ici t) t := by
      have hlin : HasDerivAt
          (fun s : ℝ ↦ u (slabMk x ⟨t, right_mem_Icc.mpr hab.le⟩) +
            (s - t) * timeDerivL u (slabMk x ⟨t, right_mem_Icc.mpr hab.le⟩))
          (timeDerivL u (slabMk x ⟨t, right_mem_Icc.mpr hab.le⟩)) t := by
        simpa [one_mul] using (((hasDerivAt_id t).sub_const t).mul_const
          (timeDerivL u (slabMk x ⟨t, right_mem_Icc.mpr hab.le⟩))).const_add
            (u (slabMk x ⟨t, right_mem_Icc.mpr hab.le⟩))
      refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
        · simp [parabolicC2TimeRightExt]
        · simp [parabolicC2TimeRightExt, not_le.mpr hgt]
      · simp [parabolicC2TimeRightExt]
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion

/-- Time differentiability of `parabolicC2TimeRightExt u` at every `t ∈ Ioc a b`. -/
theorem differentiableAt_parabolicC2TimeRightExt {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E ℝ hab) {t : ℝ} (ht : t ∈ Ioc a b) (x : E) :
    DifferentiableAt ℝ (fun s ↦ parabolicC2TimeRightExt u s x) t :=
  (hasDerivAt_parabolicC2TimeRightExt u ht x).differentiableAt

/-- For `t ∈ Ioc a b`, the time derivative of `parabolicC2TimeRightExt u` equals
`timeDerivL u (slabMk x ⟨t, _⟩)`. -/
theorem deriv_parabolicC2TimeRightExt {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E ℝ hab) {t : ℝ} (ht : t ∈ Ioc a b) (x : E) :
    deriv (fun s ↦ parabolicC2TimeRightExt u s x) t =
      timeDerivL u (slabMk x ⟨t, Ioc_subset_Icc_self ht⟩) :=
  (hasDerivAt_parabolicC2TimeRightExt u ht x).deriv

/-- Spatial `C²` regularity of `parabolicC2TimeRightExt u t` at every point `x` for `t ∈ [a, b]`. -/
theorem contDiffAt_parabolicC2TimeRightExt {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E ℝ hab) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    ContDiffAt ℝ 2 (parabolicC2TimeRightExt u t) x := by
  have heq : parabolicC2TimeRightExt u t = fun y ↦ u (slabMk y ⟨t, ht⟩) :=
    funext fun y ↦ parabolicC2TimeRightExt_of_mem_Icc u ht y
  rw [heq]
  exact (u.contDiff_spatialSlice ⟨t, ht⟩).contDiffAt

/-- Spatial `C¹` regularity of `parabolicC2TimeRightExt u t` at every point `x` for `t ∈ [a, b]`. -/
theorem contDiffAt_one_parabolicC2TimeRightExt {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E ℝ hab) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    ContDiffAt ℝ 1 (parabolicC2TimeRightExt u t) x :=
  (contDiffAt_parabolicC2TimeRightExt u ht x).of_le one_le_two

/-- On `Ioc a b × closure (cylDomain Ω)`, the classical parabolic operator `∂_t + L_k + Λ` applied
to `parabolicC2TimeRightExt u` agrees pointwise with `cylParabolicOpL`. -/
theorem pde_parabolicC2TimeRightExt_eq_cylParabolicOpL {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) (Λ : ℝ) {a b : ℝ} (hab : a < b)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    {t : ℝ} (ht : t ∈ Ioc a b) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (cylDomain Ω)) :
    deriv (fun s ↦ parabolicC2TimeRightExt u s x) t +
        stationaryDriftOp k (parabolicC2TimeRightExt u t) x +
        Λ * parabolicC2TimeRightExt u t x =
      cylParabolicOpL hn A (hasLocalizedCylDrift_iff.mp hk).2.1
        (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        Λ hab u (slabMk x ⟨t, Ioc_subset_Icc_self ht⟩) := by
  have hk_supp : ∀ y ∈ closure (cylDomain Ω), x₀ < |axialCoord y| → k y = 0 := fun y hy hax ↦ by
    rcases lt_abs.mp hax with hpos | hneg
    · exact (hasLocalizedCylDrift_iff.mp hk).2.2 y hy
        (Or.inr ((hasLocalizedCylDrift_iff.mp hk).1.trans hpos))
    · exact (hasLocalizedCylDrift_iff.mp hk).2.2 y hy (Or.inl (by linarith))
  have htIcc : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have heq : parabolicC2TimeRightExt u t = fun y ↦ u (slabMk y ⟨t, htIcc⟩) :=
    funext fun y ↦ parabolicC2TimeRightExt_of_mem_Icc u htIcc y
  rw [deriv_parabolicC2TimeRightExt u ht x, heq,
    cylParabolicOpL_apply_on_closure hn A (hasLocalizedCylDrift_iff.mp hk).2.1
      (hasLocalizedCylDrift_iff.mp hk).1.le hk_supp (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      Λ hab u (by simpa [space_slabMk] using hx)]
  simp [space_slabMk]

/-- If the time slice of `u` at `t ∈ [a, b]` satisfies `HasHomogLateralNeumann Ω`, then
`parabolicC2TimeRightExt u t` has vanishing inward normal derivative on `cylLateralBoundary Ω`. -/
theorem neumann_parabolicC2TimeRightExt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hneu : HasHomogLateralNeumann Ω (fun y ↦ u (slabMk y ⟨t, ht⟩)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cylLateralBoundary Ω)
    {ν' : EuclideanSpace ℝ (Fin (n - 1))} (hν : HasInwardUnitNormalAt Ω ν' (cylCrossProj x)) :
    inner ℝ (gradient (parabolicC2TimeRightExt u t) x) (cylLiftNormal ν') = 0 := by
  have heq : parabolicC2TimeRightExt u t = fun y ↦ u (slabMk y ⟨t, ht⟩) :=
    funext fun y ↦ parabolicC2TimeRightExt_of_mem_Icc u ht y
  rw [heq]
  exact hasHomogLateralNeumann_iff.mp hneu x hx ν' hν

end ParabolicTimeRightExt

/-! ### Time derivative of even reflections and multiplication helpers -/

section ReflectionAndMulHelpers

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

/-- Pointwise time derivative of `evenReflectParabolicC2`. -/
theorem timeDerivL_evenReflectParabolicC2 (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    timeDerivL (evenReflectParabolicC2 hn u hu) p =
      timeDerivL u (slabSpaceMap (absNormal hn) p) := by
  have h1 := (evenReflectParabolicC2 hn u hu).hasTimeDerivWithinAt
    (p : ParabolicSpaceTime _).space (slabTime p)
  have h2 := u.hasTimeDerivWithinAt
    (absNormal hn (p : ParabolicSpaceTime _).space) (slabTime p)
  have heq : timeExtension hab.le (evenReflectParabolicC2 hn u hu)
      (p : ParabolicSpaceTime _).space =
      timeExtension hab.le u (absNormal hn (p : ParabolicSpaceTime _).space) := by
    ext t
    simp [timeExtension_def, evenReflectParabolicC2_apply, slabSpaceMap_slabMk]
  rw [heq] at h1
  have huq := uniqueDiffOn_Icc hab (slabTime p) (slabTime p).2
  have hEq := (h1.derivWithin huq).symm.trans (h2.derivWithin huq)
  rw [slabMk_space_slabTime] at hEq
  conv_rhs => rw [← slabMk_space_slabTime p, slabSpaceMap_slabMk]
  exact hEq

/-- Pointwise multiplication of two `ParabolicC2HolderSpace` maps. -/
private def mulParC2 {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα χ u

private lemma mulParC2_apply {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    mulParC2 hα χ u p = χ p * u p := by
  simp [mulParC2]

private lemma norm_mulParC2_apply_le {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ‖mulParC2 hα χ u‖ ≤ 1200 * ‖χ‖ * ‖u‖ := by
  have h1 := norm_mulParabolicC2_le hα χ
  have h2 := ((ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα χ).le_opNorm u
  have h3 : ‖(ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα χ‖ * ‖u‖ ≤ 1200 * ‖χ‖ * ‖u‖ :=
    mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
  dsimp only [mulParC2]
  linarith

private lemma timeDerivL_mulParC2_of_timeDerivL_zero {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ}
    {hab : a < b} (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hχt : timeDerivL χ = 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    timeDerivL (mulParC2 hα χ u) p = χ p * timeDerivL u p := by
  have h1 := (mulParC2 hα χ u).hasTimeDerivWithinAt (p : ParabolicSpaceTime _).space (slabTime p)
  have h2 := (χ.hasTimeDerivWithinAt (p : ParabolicSpaceTime _).space (slabTime p)).mul
    (u.hasTimeDerivWithinAt (p : ParabolicSpaceTime _).space (slabTime p))
  have heq : timeExtension hab.le (mulParC2 hα χ u) (p : ParabolicSpaceTime _).space =
      timeExtension hab.le χ (p : ParabolicSpaceTime _).space *
        timeExtension hab.le u (p : ParabolicSpaceTime _).space := by
    ext t
    simp [timeExtension_def, mulParC2_apply]
  rw [heq] at h1
  have huq := uniqueDiffOn_Icc hab (slabTime p) (slabTime p).2
  have hEq := (h1.derivWithin huq).symm.trans (h2.derivWithin huq)
  rw [slabMk_space_slabTime, hχt, HolderSpace.zero_apply, zero_mul, zero_add,
    timeExtension_def] at hEq
  dsimp only at hEq
  rw [projIcc_of_mem hab.le (slabTime p).2, slabMk_space_slabTime] at hEq
  exact hEq

/-- If `pullCutoff A m (A.psi m) (cylCrossProj w) ≠ 0` and `0 ≤ w₁`, then
`cylToFunExt A m w ∈ closure (cylDomain Ω)`. -/
theorem cylToFunExt_mem_closure_of_pullCutoff_ne_zero (hn : 2 ≤ n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 ≤ w ⟨1, by omega⟩)
    (hsupp : pullCutoff A m (A.psi m) (cylCrossProj w) ≠ 0) :
    cylToFunExt A m w ∈ closure (cylDomain Ω) := by
  have hn0 : 0 < n := by omega
  have hz34 : cylCrossProj w ∈
      closedFermiBox (3 * (A.chart m).r₀ / 4) (3 * (A.chart m).ρ₀ / 4) := by
    by_contra hnot
    exact hsupp (pullCutoff_eq_zero_of_not_mem A m (A.tsupport_psi_subset m) hnot)
  have hz13 : cylCrossProj w ∈
      closedFermiBox (13 * (A.chart m).r₀ / 16) (13 * (A.chart m).ρ₀ / 16) :=
    mem_closedFermiBox_iff.mpr
      ⟨(mem_closedFermiBox_iff.mp hz34).1.trans (by linarith [(A.chart m).r₀_pos]),
       (mem_closedFermiBox_iff.mp hz34).2.trans (by linarith [(A.chart m).ρ₀_pos])⟩
  have hzf : cylCrossProj w ∈ fermiBox (A.chart m).r₀ (A.chart m).ρ₀ :=
    closedFermiBox_subset_fermiBox (by linarith [(A.chart m).r₀_pos])
      (by linarith [(A.chart m).ρ₀_pos]) hz34
  rw [closure_cylDomain hn0, mem_preimage, cylCrossProj_cylToFunExt (hn := hn0),
    toFunExt_eq_on A m hz13, (A.chart m).mem_closure_iff (cylCrossProj w) hzf]
  rwa [← coord_one_eq_axialCoord_cylCrossProj hn]

end ReflectionAndMulHelpers

/-! ### Canonical Fermi-atlas decomposition and reconstruction -/

section CanonicalAtlasReconstruction

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

private lemma hLip_cylTo (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) :
    let h := exists_isBoundedC2Lip_cylToFunExt (by omega) A m
    IsBoundedC2Lip (cylToFunExt A m) h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose := by
  let h := exists_isBoundedC2Lip_cylToFunExt (by omega) A m
  exact h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

private lemma hLip_cylInv (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) :
    let h := exists_isBoundedC2Lip_cylInvFunExt (by omega) A m
    IsBoundedC2Lip (cylInvFunExt A m) h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose := by
  let h := exists_isBoundedC2Lip_cylInvFunExt (by omega) A m
  exact h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- Canonical interior chart piece `V₀ = ψ₀ * u` supported strictly inside `cylDomain Ω`. -/
def atlasInterior (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
  mulParC2 (by norm_num)
    (parabolicC2OfCrossSupport (by omega) (by norm_num) hab
      A.contDiff_psi0 A.hasCompactSupport_psi0)
    u

/-- Pointwise evaluation of `atlasInterior hn A u`: multiplication by `A.psi0 ∘ cylCrossProj`. -/
@[simp]
theorem atlasInterior_apply (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    atlasInterior hn A u p =
      A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * u p := by
  simp [atlasInterior, mulParC2_apply]

/-- Pointwise time derivative of `atlasInterior hn A u`, commuting with the time-independent cutoff
`A.psi0 ∘ cylCrossProj`. -/
theorem timeDerivL_atlasInterior (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    timeDerivL (atlasInterior hn A u) p =
      A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * timeDerivL u p := by
  have h := timeDerivL_mulParC2_of_timeDerivL_zero (by norm_num)
    (parabolicC2OfCrossSupport (by omega) (by norm_num) hab
      A.contDiff_psi0 A.hasCompactSupport_psi0)
    u (timeDerivL_parabolicC2OfCrossSupport (by omega) (by norm_num) hab
      A.contDiff_psi0 A.hasCompactSupport_psi0) p
  simpa [atlasInterior] using h

private lemma normalDeriv_atlasBoundary_raw (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    (t : Icc a b) (w : EuclideanSpace ℝ (Fin n)) (hw : w ⟨1, by omega⟩ = 0) :
    spatialFDerivL
      (mulParC2 (by norm_num)
        (parabolicC2OfCrossSupport (by omega) (by norm_num) hab
          (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
          (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m)))
        (compSmoothSpatialParabolicC2 (by norm_num) (hLip_cylTo hn A m) u))
      (slabMk w t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0 := by
  let v := mulParC2 (by norm_num)
    (parabolicC2OfCrossSupport (by omega) (by norm_num) hab
      (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
      (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m)))
    (compSmoothSpatialParabolicC2 (by norm_num) (hLip_cylTo hn A m) u)
  change spatialFDerivL v (slabMk w t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0
  rw [← v.fderiv_eq t w]
  have hslice : (fun w' ↦ v (slabMk w' t)) =
      fun w' ↦ pullCutoff A m (A.psi m) (cylCrossProj w') *
        u (slabMk (cylToFunExt A m w') t) := by
    ext w'
    dsimp only [v]
    rw [mulParC2_apply, parabolicC2OfCrossSupport_apply, space_slabMk,
      compSmoothSpatialParabolicC2_apply, slabSpatialMap_slabMk]
  rw [hslice]
  exact normalDeriv_pullChart_eq_zero hn A m
    (fun x ↦ (u.hasSpatialFDerivAt t x).differentiableAt)
    (hasHomogLateralNeumann_iff.mp (hu_neu t)) hw

/-- Canonical boundary chart piece `V_m = evenReflect (pullCutoff (ψ_m) * (u ∘ cylToFunExt))`
for a Neumann `ParabolicC2HolderSpace` function `u`. -/
def atlasBoundary (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t))) :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
  evenReflectParabolicC2 hn
    (mulParC2 (by norm_num)
      (parabolicC2OfCrossSupport (by omega) (by norm_num) hab
        (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
        (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m)))
      (compSmoothSpatialParabolicC2 (by norm_num) (hLip_cylTo hn A m) u))
    (normalDeriv_atlasBoundary_raw hn A m u hu_neu)

/-- Pointwise evaluation formula for the even-reflected boundary chart piece
`atlasBoundary hn A m u hu_neu`. -/
theorem atlasBoundary_apply (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    atlasBoundary hn A m u hu_neu p =
      pullCutoff A m (A.psi m)
          (cylCrossProj (absNormal hn (p : ParabolicSpaceTime _).space)) *
        u (slabMk (cylToFunExt A m (absNormal hn (p : ParabolicSpaceTime _).space))
          (slabTime p)) := by
  dsimp only [atlasBoundary]
  rw [evenReflectParabolicC2_apply, mulParC2_apply, parabolicC2OfCrossSupport_apply,
    compSmoothSpatialParabolicC2_apply, ← slabMk_space_slabTime p, slabSpaceMap_slabMk,
    space_slabMk, slabSpatialMap_slabMk]
  simp only [space_slabMk, slabTime_slabMk]

/-- On the nonnegative normal half-space `0 ≤ w₁`, `atlasBoundary hn A m u hu_neu` simplifies
without reflection to `pullCutoff A m (A.psi m) (cylCrossProj w) * u (cylToFunExt A m w, t)`. -/
theorem atlasBoundary_of_nonneg (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    {p : slab (E := EuclideanSpace ℝ (Fin n)) a b}
    (hp : 0 ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩) :
    atlasBoundary hn A m u hu_neu p =
      pullCutoff A m (A.psi m) (cylCrossProj (p : ParabolicSpaceTime _).space) *
        u (slabSpatialMap (cylToFunExt A m) p) := by
  rw [atlasBoundary_apply, absNormal_eq_self_of_nonneg hn hp, ← slabSpatialMap_slabMk,
    slabMk_space_slabTime]

/-- Even reflection invariance of `atlasBoundary hn A m u hu_neu` under `reflectNormalCLM hn`. -/
theorem compSpatialL_reflect_atlasBoundary (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t))) :
    compSpatialL (1 / 2 : ℝ≥0) ℝ hab (reflectNormalCLM hn) (atlasBoundary hn A m u hu_neu) =
      atlasBoundary hn A m u hu_neu :=
  compSpatialL_reflect_evenReflectParabolicC2 hn _ _

/-- Pointwise time derivative of the even-reflected boundary chart piece
`atlasBoundary hn A m u hu_neu`. -/
theorem timeDerivL_atlasBoundary (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    timeDerivL (atlasBoundary hn A m u hu_neu) p =
      pullCutoff A m (A.psi m)
          (cylCrossProj (absNormal hn (p : ParabolicSpaceTime _).space)) *
        timeDerivL u (slabMk (cylToFunExt A m (absNormal hn (p : ParabolicSpaceTime _).space))
          (slabTime p)) := by
  dsimp only [atlasBoundary]
  rw [timeDerivL_evenReflectParabolicC2 hn,
    timeDerivL_mulParC2_of_timeDerivL_zero (by norm_num) _ _
      (timeDerivL_parabolicC2OfCrossSupport (by omega) (by norm_num) hab
        (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
        (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m))),
    parabolicC2OfCrossSupport_apply, timeDerivL_compSmoothSpatialParabolicC2,
    ← slabMk_space_slabTime p, slabSpaceMap_slabMk, space_slabMk, slabSpatialMap_slabMk]
  simp only [space_slabMk, slabTime_slabMk]

/-- Canonical Fermi-atlas reconstruction `ũ = χ₀ * V₀ + ∑ m, χ_m * (V_m ∘ cylInvFunExt)` of a
Neumann `ParabolicC2HolderSpace` function `u`. -/
def reconstructAtlas (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t))) :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
  mulParC2 (by norm_num)
    (parabolicC2OfCrossSupport (by omega) (by norm_num) hab
      A.contDiff_chi0 A.hasCompactSupport_chi0)
    (atlasInterior hn A u) +
  ∑ m : Fin A.numCharts,
    mulParC2 (by norm_num)
      (parabolicC2OfCrossSupport (by omega) (by norm_num) hab
        (A.contDiff_chi m) (A.hasCompactSupport_chi m))
      (compSmoothSpatialParabolicC2 (by norm_num) (hLip_cylInv hn A m)
        (atlasBoundary hn A m u hu_neu))

/-- Pointwise expansion of `reconstructAtlas hn A u hu_neu` into the interior chart piece and the
sum of pushed-forward boundary chart pieces. -/
theorem reconstructAtlas_apply (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    reconstructAtlas hn A u hu_neu p =
      A.chi0 (cylCrossProj (p : ParabolicSpaceTime _).space) *
        (A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * u p) +
      ∑ m : Fin A.numCharts,
        A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) *
          (pullCutoff A m (A.psi m)
              (cylCrossProj (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space))) *
            u (slabMk (cylToFunExt A m
                (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space)))
              (slabTime p))) := by
  dsimp only [reconstructAtlas]
  rw [ParabolicC2HolderSpace.add_apply, eval_finset_sum_parabolicC2, mulParC2_apply,
    parabolicC2OfCrossSupport_apply, atlasInterior_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mulParC2_apply, parabolicC2OfCrossSupport_apply, compSmoothSpatialParabolicC2_apply,
    atlasBoundary_apply, space_slabSpatialMap, slabTime_slabSpatialMap]

/-- On `closure (cylDomain Ω)`, `reconstructAtlas hn A u hu_neu` agrees pointwise with `u`. -/
theorem reconstructAtlas_eq_on_closure (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    {p : slab (E := EuclideanSpace ℝ (Fin n)) a b}
    (hp : (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω)) :
    reconstructAtlas hn A u hu_neu p = u p := by
  have hn0 : 0 < n := by omega
  rw [reconstructAtlas_apply]
  have h0 : A.chi0 (cylCrossProj (p : ParabolicSpaceTime _).space) *
      (A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * u p) =
      A.chi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * u p := by
    by_cases hchi : cylCrossProj (p : ParabolicSpaceTime _).space ∈ tsupport A.chi0
    · rw [A.psi0_eq_one_on_tsupport_chi0 hchi, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hchi, zero_mul, zero_mul]
  have hm : ∀ m : Fin A.numCharts,
      A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) *
        (pullCutoff A m (A.psi m)
            (cylCrossProj (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space))) *
          u (slabMk (cylToFunExt A m
              (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space)))
            (slabTime p))) =
      A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) * u p := fun m ↦ by
    have hpush := push_evenReflect_pull_eq_chi_mul hn A m
      (u := fun x ↦ u (slabMk x (slabTime p))) hp
    simpa [slabMk_space_slabTime] using hpush
  rw [h0]
  simp_rw [hm, ← Finset.sum_mul, ← add_mul]
  rw [A.sum_eq_one_on_closure (by rwa [closure_cylDomain hn0] at hp), one_mul]

/-- For a smooth bounded domain `Ω`, `reconstructAtlas hn A u hu_neu` preserves
`HasHomogLateralNeumann Ω` on every time slice `t ∈ [a, b]`. -/
theorem hasHomogLateralNeumann_reconstructAtlas (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain Ω)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    (t : Icc a b) :
    HasHomogLateralNeumann Ω (fun x ↦ reconstructAtlas hn A u hu_neu (slabMk x t)) := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hn0 : 0 < n := by omega
  let P₀ := mulParC2 hα (parabolicC2OfCrossSupport hn0 hα hab A.contDiff_chi0
    A.hasCompactSupport_chi0) (atlasInterior hn A u)
  let P_m : Fin A.numCharts → ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hab := fun m ↦
    mulParC2 hα (parabolicC2OfCrossSupport hn0 hα hab (A.contDiff_chi m)
      (A.hasCompactSupport_chi m))
      (compSmoothSpatialParabolicC2 hα (hLip_cylInv hn A m) (atlasBoundary hn A m u hu_neu))
  have hEq : (fun x ↦ reconstructAtlas hn A u hu_neu (slabMk x t)) =
      fun x ↦ P₀ (slabMk x t) + ∑ m : Fin A.numCharts, P_m m (slabMk x t) := by
    ext x
    rw [reconstructAtlas_apply]
    dsimp only [P₀, P_m]
    simp only [mulParC2_apply, parabolicC2OfCrossSupport_apply, atlasInterior_apply,
      compSmoothSpatialParabolicC2_apply, atlasBoundary_apply, space_slabSpatialMap,
      slabTime_slabSpatialMap]
  rw [hEq]
  have hP0_d : Differentiable ℝ (fun x ↦ P₀ (slabMk x t)) := fun x ↦
    (P₀.hasSpatialFDerivAt t x).differentiableAt
  have hPm_d : ∀ m ∈ (Finset.univ : Finset (Fin A.numCharts)),
      Differentiable ℝ (fun x ↦ P_m m (slabMk x t)) := fun m _ x ↦
    ((P_m m).hasSpatialFDerivAt t x).differentiableAt
  have hPsum_d : Differentiable ℝ (fun x ↦ ∑ m : Fin A.numCharts, P_m m (slabMk x t)) :=
    fun x ↦ DifferentiableAt.fun_sum fun m hm ↦ hPm_d m hm x
  have hP0_neu : HasHomogLateralNeumann Ω (fun x ↦ P₀ (slabMk x t)) := by
    have h0 : (fun x ↦ P₀ (slabMk x t)) =
        fun x ↦ A.chi0 (cylCrossProj x) * atlasInterior hn A u (slabMk x t) := by
      ext x; simp [P₀, mulParC2_apply]
    rw [h0]
    exact hasHomogLateralNeumann_chi0_mul hΩ A _
  have hPm_neu : ∀ m ∈ (Finset.univ : Finset (Fin A.numCharts)),
      HasHomogLateralNeumann Ω (fun x ↦ P_m m (slabMk x t)) := fun m _ ↦ by
    rw [hasHomogLateralNeumann_iff]
    intro x hx ν' hν
    have hm : (fun x' ↦ P_m m (slabMk x' t)) =
        fun x' ↦ A.chi m (cylCrossProj x') *
          atlasBoundary hn A m u hu_neu (slabMk (cylInvFunExt A m x') t) := by
      ext x'
      dsimp only [P_m]
      rw [mulParC2_apply, parabolicC2OfCrossSupport_apply, space_slabMk,
        compSmoothSpatialParabolicC2_apply, slabSpatialMap_slabMk]
    rw [hm]
    exact inner_grad_pushChart_cylLiftNormal_eq_zero hn hΩ A m
      (fun w ↦ ((atlasBoundary hn A m u hu_neu).hasSpatialFDerivAt t w).differentiableAt)
      (fun w hw ↦ fderiv_single_one_eq_zero_of_compSpatialL_reflect_eq_self hn
        (compSpatialL_reflect_atlasBoundary hn A m u hu_neu) t hw) hx hν
  exact hasHomogLateralNeumann_add hP0_d hPsum_d hP0_neu
    (hasHomogLateralNeumann_finset_sum Finset.univ hPm_d hPm_neu)

/-- Congruence of `reconstructAtlas`: if two Neumann slab maps agree on `closure (cylDomain Ω)`,
their canonical atlas reconstructions agree globally on the slab. -/
theorem reconstructAtlas_congr_on_closure (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    {u₁ u₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab}
    (h₁ : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u₁ (slabMk x t)))
    (h₂ : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u₂ (slabMk x t)))
    (heq : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → u₁ p = u₂ p) :
    reconstructAtlas hn A u₁ h₁ = reconstructAtlas hn A u₂ h₂ := by
  have hn0 : 0 < n := by omega
  ext p
  rw [reconstructAtlas_apply, reconstructAtlas_apply]
  congr 1
  · by_cases hψ0 : A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) = 0
    · simp [hψ0]
    · have hmem : (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) := by
        rw [closure_cylDomain hn0]
        exact subset_closure (A.tsupport_psi0_subset (subset_tsupport _ hψ0))
      rw [heq p hmem]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    let w := absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space)
    by_cases hpc : pullCutoff A m (A.psi m) (cylCrossProj w) = 0
    · simp [w, hpc]
    · have hw_nn : 0 ≤ w ⟨1, by omega⟩ := by
        dsimp only [w]; rw [absNormal_apply]; simp
      have hmem : cylToFunExt A m w ∈ closure (cylDomain Ω) :=
        cylToFunExt_mem_closure_of_pullCutoff_ne_zero hn A m hw_nn hpc
      rw [heq (slabMk (cylToFunExt A m w) (slabTime p)) (by simpa [space_slabMk] using hmem)]

/-- Idempotence of `reconstructAtlas` for a smooth bounded domain `Ω`. -/
theorem reconstructAtlas_idempotent (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain Ω)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t))) :
    reconstructAtlas hn A (reconstructAtlas hn A u hu_neu)
        (hasHomogLateralNeumann_reconstructAtlas hn hΩ A u hu_neu) =
      reconstructAtlas hn A u hu_neu :=
  reconstructAtlas_congr_on_closure hn A _ hu_neu fun _ hp ↦
    reconstructAtlas_eq_on_closure hn A u hu_neu hp

/-- Pointwise time derivative of `reconstructAtlas hn A u hu_neu`. -/
theorem timeDerivL_reconstructAtlas (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    timeDerivL (reconstructAtlas hn A u hu_neu) p =
      A.chi0 (cylCrossProj (p : ParabolicSpaceTime _).space) *
        (A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * timeDerivL u p) +
      ∑ m : Fin A.numCharts,
        A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) *
          (pullCutoff A m (A.psi m)
              (cylCrossProj (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space))) *
            timeDerivL u (slabMk (cylToFunExt A m
                (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space)))
              (slabTime p))) := by
  dsimp only [reconstructAtlas]
  rw [map_add, map_sum, HolderSpace.add_apply, HolderSpace.sum_apply,
    timeDerivL_mulParC2_of_timeDerivL_zero (by norm_num) _ _
      (timeDerivL_parabolicC2OfCrossSupport (by omega) (by norm_num) hab
        A.contDiff_chi0 A.hasCompactSupport_chi0),
    parabolicC2OfCrossSupport_apply, timeDerivL_atlasInterior]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [timeDerivL_mulParC2_of_timeDerivL_zero (by norm_num) _ _
      (timeDerivL_parabolicC2OfCrossSupport (by omega) (by norm_num) hab
        (A.contDiff_chi m) (A.hasCompactSupport_chi m)),
    parabolicC2OfCrossSupport_apply, timeDerivL_compSmoothSpatialParabolicC2,
    timeDerivL_atlasBoundary, space_slabSpatialMap, slabTime_slabSpatialMap]

/-- Seam value compatibility for canonical atlas reconstructions across two adjacent slabs. -/
theorem reconstructAtlas_eq_at_seam (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b c : ℝ} {hab : a < b} {hbc : b < c}
    (u₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (u₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hbc)
    (h₁ : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u₁ (slabMk x t)))
    (h₂ : ∀ t : Icc b c, HasHomogLateralNeumann Ω (fun x ↦ u₂ (slabMk x t)))
    (hval : ∀ x ∈ closure (cylDomain Ω),
      u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) = u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (x : EuclideanSpace ℝ (Fin n)) :
    reconstructAtlas hn A u₁ h₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      reconstructAtlas hn A u₂ h₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩) := by
  have hn0 : 0 < n := by omega
  rw [reconstructAtlas_apply, reconstructAtlas_apply]
  simp only [space_slabMk, slabTime_slabMk]
  congr 1
  · by_cases hψ0 : A.psi0 (cylCrossProj x) = 0
    · simp [hψ0]
    · have hmem : x ∈ closure (cylDomain Ω) := by
        rw [closure_cylDomain hn0]
        exact subset_closure (A.tsupport_psi0_subset (subset_tsupport _ hψ0))
      rw [hval x hmem]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    let w := absNormal hn (cylInvFunExt A m x)
    by_cases hpc : pullCutoff A m (A.psi m) (cylCrossProj w) = 0
    · simp [w, hpc]
    · have hw_nn : 0 ≤ w ⟨1, by omega⟩ := by
        dsimp only [w]; rw [absNormal_apply]; simp
      rw [hval (cylToFunExt A m w) (cylToFunExt_mem_closure_of_pullCutoff_ne_zero hn A m hw_nn hpc)]

/-- Seam time-derivative compatibility for canonical atlas reconstructions across two slabs. -/
theorem timeDerivL_reconstructAtlas_eq_at_seam (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b c : ℝ} {hab : a < b} {hbc : b < c}
    (u₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (u₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hbc)
    (h₁ : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u₁ (slabMk x t)))
    (h₂ : ∀ t : Icc b c, HasHomogLateralNeumann Ω (fun x ↦ u₂ (slabMk x t)))
    (hdt : ∀ x ∈ closure (cylDomain Ω),
      timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
        timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (x : EuclideanSpace ℝ (Fin n)) :
    timeDerivL (reconstructAtlas hn A u₁ h₁) (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL (reconstructAtlas hn A u₂ h₂) (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩) := by
  have hn0 : 0 < n := by omega
  rw [timeDerivL_reconstructAtlas, timeDerivL_reconstructAtlas]
  simp only [space_slabMk, slabTime_slabMk]
  congr 1
  · by_cases hψ0 : A.psi0 (cylCrossProj x) = 0
    · simp [hψ0]
    · have hmem : x ∈ closure (cylDomain Ω) := by
        rw [closure_cylDomain hn0]
        exact subset_closure (A.tsupport_psi0_subset (subset_tsupport _ hψ0))
      rw [hdt x hmem]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    let w := absNormal hn (cylInvFunExt A m x)
    by_cases hpc : pullCutoff A m (A.psi m) (cylCrossProj w) = 0
    · simp [w, hpc]
    · have hw_nn : 0 ≤ w ⟨1, by omega⟩ := by
        dsimp only [w]; rw [absNormal_apply]; simp
      rw [hdt (cylToFunExt A m w) (cylToFunExt_mem_closure_of_pullCutoff_ne_zero hn A m hw_nn hpc)]

/-- Time-slab restriction `restrictL` commutes with `atlasInterior`. -/
theorem restrictL_atlasInterior (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b a' b' : ℝ} {hab : a < b} (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    restrictL ha hb hab' (atlasInterior hn A u) =
      atlasInterior hn A (restrictL ha hb hab' u) := by
  ext p
  rw [restrictL_apply, atlasInterior_apply, atlasInterior_apply, restrictL_apply]

/-- Time-slab restriction `restrictL` commutes with `atlasBoundary`. -/
theorem restrictL_atlasBoundary (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) {a b a' b' : ℝ} {hab : a < b} (ha : a ≤ a') (hb : b' ≤ b)
    (hab' : a' < b')
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    (hu'_neu : ∀ t : Icc a' b',
      HasHomogLateralNeumann Ω (fun x ↦ restrictL ha hb hab' u (slabMk x t))) :
    restrictL ha hb hab' (atlasBoundary hn A m u hu_neu) =
      atlasBoundary hn A m (restrictL ha hb hab' u) hu'_neu := by
  ext p
  rw [restrictL_apply, atlasBoundary_apply, atlasBoundary_apply, restrictL_apply]
  congr 1
  congr 1
  exact Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk])
    (by simp [time_slabMk, coe_slabTime]))

/-- Time-slab restriction `restrictL` commutes with `reconstructAtlas`. -/
theorem restrictL_reconstructAtlas (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b a' b' : ℝ} {hab : a < b} (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    (hu'_neu : ∀ t : Icc a' b',
      HasHomogLateralNeumann Ω (fun x ↦ restrictL ha hb hab' u (slabMk x t))) :
    restrictL ha hb hab' (reconstructAtlas hn A u hu_neu) =
      reconstructAtlas hn A (restrictL ha hb hab' u) hu'_neu := by
  ext p
  rw [restrictL_apply, reconstructAtlas_apply, reconstructAtlas_apply, restrictL_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [restrictL_apply]
  congr 2
  congr 1
  exact Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk])
    (by simp [time_slabMk, coe_slabTime]))

/-- A uniform bound `|u| ≤ M` (`0 ≤ M`) on `closure (cylDomain Ω)` implies
`‖valueL (atlasInterior hn A u)‖ ≤ M` globally on the slab. -/
theorem norm_valueL_atlasInterior_le (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → |u p| ≤ M) :
    ‖valueL (atlasInterior hn A u)‖ ≤ M := by
  have hn0 : 0 < n := by omega
  refine (BoundedContinuousFunction.norm_le hM).mpr fun p ↦ ?_
  change |atlasInterior hn A u p| ≤ M
  rw [atlasInterior_apply]
  by_cases hψ0 : A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) = 0
  · simp [hψ0, hM]
  · have hmem : (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) := by
      rw [closure_cylDomain hn0]
      exact subset_closure (A.tsupport_psi0_subset (subset_tsupport _ hψ0))
    have hIcc := A.psi0_mem_Icc (cylCrossProj (p : ParabolicSpaceTime _).space)
    rw [abs_mul, abs_of_nonneg hIcc.1]
    calc A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * |u p|
        ≤ 1 * M := mul_le_mul hIcc.2 (hu p hmem) (abs_nonneg _) zero_le_one
      _ = M := one_mul M

/-- A uniform bound `|u| ≤ M` (`0 ≤ M`) on `closure (cylDomain Ω)` implies
`‖valueL (atlasBoundary hn A m u hu_neu)‖ ≤ M` globally on the slab. -/
theorem norm_valueL_atlasBoundary_le (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → |u p| ≤ M) :
    ‖valueL (atlasBoundary hn A m u hu_neu)‖ ≤ M := by
  refine (BoundedContinuousFunction.norm_le hM).mpr fun p ↦ ?_
  change |atlasBoundary hn A m u hu_neu p| ≤ M
  rw [atlasBoundary_apply]
  let w := absNormal hn (p : ParabolicSpaceTime _).space
  by_cases hpc : pullCutoff A m (A.psi m) (cylCrossProj w) = 0
  · simp [w, hpc, hM]
  · have hw_nn : 0 ≤ w ⟨1, by omega⟩ := by dsimp only [w]; rw [absNormal_apply]; simp
    have hmem : cylToFunExt A m w ∈ closure (cylDomain Ω) :=
      cylToFunExt_mem_closure_of_pullCutoff_ne_zero hn A m hw_nn hpc
    have hIcc := pullCutoff_mem_Icc A m (A.psi_mem_Icc m) (cylCrossProj w)
    rw [abs_mul, abs_of_nonneg hIcc.1]
    calc pullCutoff A m (A.psi m) (cylCrossProj w) *
            |u (slabMk (cylToFunExt A m w) (slabTime p))|
        ≤ 1 * M := mul_le_mul hIcc.2
          (hu (slabMk (cylToFunExt A m w) (slabTime p)) (by simpa [space_slabMk] using hmem))
          (abs_nonneg _) zero_le_one
      _ = M := one_mul M

/-- A uniform bound `|u| ≤ M` (`0 ≤ M`) on `closure (cylDomain Ω)` implies
`‖valueL (reconstructAtlas hn A u hu_neu)‖ ≤ (1 + A.numCharts) * M` globally on the slab. -/
theorem norm_valueL_reconstructAtlas_le (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → |u p| ≤ M) :
    ‖valueL (reconstructAtlas hn A u hu_neu)‖ ≤ (1 + (A.numCharts : ℝ)) * M := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
  change |reconstructAtlas hn A u hu_neu p| ≤ _
  rw [reconstructAtlas_apply]
  have h0 : |A.chi0 (cylCrossProj (p : ParabolicSpaceTime _).space) *
      (A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * u p)| ≤ M := by
    have hIcc := A.chi0_mem_Icc (cylCrossProj (p : ParabolicSpaceTime _).space)
    have hv0 : |A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * u p| ≤ M := by
      have h := (valueL (atlasInterior hn A u)).norm_coe_le_norm p
      rw [valueL_apply, atlasInterior_apply, Real.norm_eq_abs] at h
      exact h.trans (norm_valueL_atlasInterior_le hn A u hM hu)
    rw [abs_mul, abs_of_nonneg hIcc.1]
    calc A.chi0 (cylCrossProj (p : ParabolicSpaceTime _).space) *
            |A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * u p|
        ≤ 1 * M := mul_le_mul hIcc.2 hv0 (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hm : ∀ m : Fin A.numCharts,
      |A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) *
        (pullCutoff A m (A.psi m)
            (cylCrossProj (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space))) *
          u (slabMk (cylToFunExt A m
              (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space)))
            (slabTime p)))| ≤ M := fun m ↦ by
    have hIcc := A.chi_mem_Icc m (cylCrossProj (p : ParabolicSpaceTime _).space)
    have hvm : |atlasBoundary hn A m u hu_neu (slabSpatialMap (cylInvFunExt A m) p)| ≤ M := by
      have h := (valueL (atlasBoundary hn A m u hu_neu)).norm_coe_le_norm
        (slabSpatialMap (cylInvFunExt A m) p)
      rw [valueL_apply, Real.norm_eq_abs] at h
      exact h.trans (norm_valueL_atlasBoundary_le hn A m u hu_neu hM hu)
    rw [atlasBoundary_apply, space_slabSpatialMap, slabTime_slabSpatialMap] at hvm
    rw [abs_mul, abs_of_nonneg hIcc.1]
    calc A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) * _
        ≤ 1 * M := mul_le_mul hIcc.2 hvm (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hsum : |∑ m : Fin A.numCharts,
      A.chi m (cylCrossProj (p : ParabolicSpaceTime _).space) *
        (pullCutoff A m (A.psi m)
            (cylCrossProj (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space))) *
          u (slabMk (cylToFunExt A m
              (absNormal hn (cylInvFunExt A m (p : ParabolicSpaceTime _).space)))
            (slabTime p)))| ≤ (A.numCharts : ℝ) * M := by
    calc _ ≤ ∑ m : Fin A.numCharts, _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin A.numCharts, M := Finset.sum_le_sum fun m _ ↦ hm m
      _ = (A.numCharts : ℝ) * M := by simp
  calc _ ≤ |A.chi0 (cylCrossProj (p : ParabolicSpaceTime _).space) *
            (A.psi0 (cylCrossProj (p : ParabolicSpaceTime _).space) * u p)| +
          |∑ m : Fin A.numCharts, _| := abs_add_le _ _
    _ ≤ M + (A.numCharts : ℝ) * M := add_le_add h0 hsum
    _ = (1 + (A.numCharts : ℝ)) * M := by ring

/-- Slab-independent bound on `‖reconstructAtlas u‖` in terms of `‖atlasInterior u‖` and
`∑ m, ‖atlasBoundary m u‖`. -/
theorem exists_norm_reconstructAtlas_le (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω) :
    ∃ C_rec : ℝ, 0 < C_rec ∧ ∀ {a b : ℝ} {hab : a < b}
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t))),
      ‖reconstructAtlas hn A u hu_neu‖ ≤
        C_rec * (‖atlasInterior hn A u‖ +
          ∑ m : Fin A.numCharts, ‖atlasBoundary hn A m u hu_neu‖) := by
  have hn0 : 0 < n := by omega
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let C_χ0 := ‖ckHolder2OfCrossSupport hn0 hα A.contDiff_chi0 A.hasCompactSupport_chi0‖
  let C_χ : Fin A.numCharts → ℝ := fun m ↦
    ‖ckHolder2OfCrossSupport hn0 hα (A.contDiff_chi m) (A.hasCompactSupport_chi m)‖
  let C_inv : Fin A.numCharts → ℝ := fun m ↦
    let h := exists_isBoundedC2Lip_cylInvFunExt hn0 A m
    compSmoothBound (1 / 2 : ℝ≥0) h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hC_inv_nn : ∀ m, 0 ≤ C_inv m := fun m ↦
    compSmoothBound_nonneg _ _ (isBoundedC2Lip_iff.mp (hLip_cylInv hn A m)).2.2.1 _
      (isBoundedC2Lip_iff.mp (hLip_cylInv hn A m)).2.2.2.2.2.1 _
  let C_rec : ℝ := 1 + 1200 * C_χ0 + ∑ m : Fin A.numCharts, 1200 * C_χ m * C_inv m
  have hC_rec_pos : 0 < C_rec := by
    have hsum_nn : 0 ≤ ∑ m : Fin A.numCharts, 1200 * C_χ m * C_inv m :=
      Finset.sum_nonneg fun m _ ↦ by have := hC_inv_nn m; positivity
    dsimp only [C_rec]; positivity
  refine ⟨C_rec, hC_rec_pos, fun {a b} {hab} u hu_neu ↦ ?_⟩
  let P₀ := mulParC2 hα (parabolicC2OfCrossSupport hn0 hα hab A.contDiff_chi0
    A.hasCompactSupport_chi0) (atlasInterior hn A u)
  let P_m : Fin A.numCharts → ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hab := fun m ↦
    mulParC2 hα (parabolicC2OfCrossSupport hn0 hα hab (A.contDiff_chi m)
      (A.hasCompactSupport_chi m))
      (compSmoothSpatialParabolicC2 hα (hLip_cylInv hn A m) (atlasBoundary hn A m u hu_neu))
  have hP0_le : ‖P₀‖ ≤ C_rec * ‖atlasInterior hn A u‖ := by
    have h1 := norm_mulParC2_apply_le hα
      (parabolicC2OfCrossSupport hn0 hα hab A.contDiff_chi0 A.hasCompactSupport_chi0)
      (atlasInterior hn A u)
    have h2 : ‖parabolicC2OfCrossSupport hn0 hα hab A.contDiff_chi0 A.hasCompactSupport_chi0‖ ≤
        C_χ0 := by
      dsimp only [C_χ0]
      exact norm_parabolicC2OfCrossSupport_le hn0 hα hab A.contDiff_chi0 A.hasCompactSupport_chi0
    have h3 : 1200 * C_χ0 ≤ C_rec := by
      have hsum_nn : 0 ≤ ∑ m : Fin A.numCharts, 1200 * C_χ m * C_inv m :=
        Finset.sum_nonneg fun m _ ↦ by have := hC_inv_nn m; positivity
      dsimp only [C_rec]; linarith
    have h4 : 1200 * ‖parabolicC2OfCrossSupport hn0 hα hab A.contDiff_chi0
        A.hasCompactSupport_chi0‖ * ‖atlasInterior hn A u‖ ≤ C_rec * ‖atlasInterior hn A u‖ :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans h3)
        (norm_nonneg (atlasInterior hn A u))
    dsimp only [P₀]; linarith
  have hPm_le : ∀ m, ‖P_m m‖ ≤ C_rec * ‖atlasBoundary hn A m u hu_neu‖ := fun m ↦ by
    have h1 := norm_mulParC2_apply_le hα
      (parabolicC2OfCrossSupport hn0 hα hab (A.contDiff_chi m) (A.hasCompactSupport_chi m))
      (compSmoothSpatialParabolicC2 hα (hLip_cylInv hn A m) (atlasBoundary hn A m u hu_neu))
    have hχ : ‖parabolicC2OfCrossSupport hn0 hα hab (A.contDiff_chi m)
        (A.hasCompactSupport_chi m)‖ ≤ C_χ m := by
      dsimp only [C_χ]
      exact norm_parabolicC2OfCrossSupport_le hn0 hα hab (A.contDiff_chi m)
        (A.hasCompactSupport_chi m)
    have hcomp1 := norm_compSmoothSpatialParabolicC2_le (F := ℝ) (hab := hab) hα
      (hLip_cylInv hn A m)
    have hcomp2 := (compSmoothSpatialParabolicC2 (F := ℝ) (hab := hab) hα
      (hLip_cylInv hn A m)).le_opNorm (atlasBoundary hn A m u hu_neu)
    have hcomp3 : ‖compSmoothSpatialParabolicC2 (F := ℝ) (hab := hab) hα (hLip_cylInv hn A m)
        (atlasBoundary hn A m u hu_neu)‖ ≤ C_inv m * ‖atlasBoundary hn A m u hu_neu‖ := by
      have ha : ‖compSmoothSpatialParabolicC2 (F := ℝ) (hab := hab) hα (hLip_cylInv hn A m)‖ *
          ‖atlasBoundary hn A m u hu_neu‖ ≤ C_inv m * ‖atlasBoundary hn A m u hu_neu‖ := by
        dsimp only [C_inv]
        exact mul_le_mul_of_nonneg_right hcomp1 (norm_nonneg (atlasBoundary hn A m u hu_neu))
      linarith
    have hcm : 1200 * C_χ m * C_inv m ≤ C_rec := by
      have hsing := Finset.single_le_sum (f := fun j : Fin A.numCharts ↦ 1200 * C_χ j * C_inv j)
        (fun j _ ↦ by have := hC_inv_nn j; positivity) (Finset.mem_univ m)
      dsimp only [C_rec]; linarith [show 0 ≤ 1200 * C_χ0 by positivity]
    have hprod : 1200 * ‖parabolicC2OfCrossSupport hn0 hα hab (A.contDiff_chi m)
        (A.hasCompactSupport_chi m)‖ *
        ‖compSmoothSpatialParabolicC2 hα (hLip_cylInv hn A m) (atlasBoundary hn A m u hu_neu)‖ ≤
        (1200 * C_χ m) * (C_inv m * ‖atlasBoundary hn A m u hu_neu‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hχ (by norm_num)) hcomp3 (norm_nonneg _) (by positivity)
    have hprod2 : (1200 * C_χ m * C_inv m) * ‖atlasBoundary hn A m u hu_neu‖ ≤
        C_rec * ‖atlasBoundary hn A m u hu_neu‖ :=
      mul_le_mul_of_nonneg_right hcm (norm_nonneg _)
    dsimp only [P_m]; linarith
  have hna := norm_add_le P₀ (∑ m : Fin A.numCharts, P_m m)
  have hns := norm_sum_le (Finset.univ : Finset (Fin A.numCharts)) P_m
  have hsum : ∑ m : Fin A.numCharts, ‖P_m m‖ ≤
      ∑ m : Fin A.numCharts, C_rec * ‖atlasBoundary hn A m u hu_neu‖ :=
    Finset.sum_le_sum fun m _ ↦ hPm_le m
  have hfac : C_rec * ‖atlasInterior hn A u‖ +
      ∑ m : Fin A.numCharts, C_rec * ‖atlasBoundary hn A m u hu_neu‖ =
      C_rec * (‖atlasInterior hn A u‖ +
        ∑ m : Fin A.numCharts, ‖atlasBoundary hn A m u hu_neu‖) := by
    rw [← Finset.mul_sum, ← mul_add]
  have hrec_eq : reconstructAtlas hn A u hu_neu = P₀ + ∑ m : Fin A.numCharts, P_m m := by
    ext q
    rw [reconstructAtlas_apply, ParabolicC2HolderSpace.add_apply, eval_finset_sum_parabolicC2]
    dsimp only [P₀, P_m]
    simp only [mulParC2_apply, parabolicC2OfCrossSupport_apply, atlasInterior_apply,
      compSmoothSpatialParabolicC2_apply, atlasBoundary_apply, space_slabSpatialMap,
      slabTime_slabSpatialMap]
  rw [hrec_eq]
  linarith

/-- Slab-independent bounds on `‖atlasInterior u‖` and `‖atlasBoundary m u‖` in terms of `‖u‖`,
and corresponding spatial-trace bounds for `atlasInterior`, `atlasBoundary`, and `reconstructAtlas`
in terms of `‖u.spatialTrace t‖`. -/
theorem exists_norm_atlasPieces_and_trace_le (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω) :
    ∃ C_p : ℝ, 0 < C_p ∧
      (∀ {a b : ℝ} {hab : a < b}
        (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
        (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t))),
        ‖atlasInterior hn A u‖ ≤ C_p * ‖u‖ ∧
        (∀ m : Fin A.numCharts, ‖atlasBoundary hn A m u hu_neu‖ ≤ C_p * ‖u‖) ∧
        (∀ t : Icc a b,
          ‖(atlasInterior hn A u).spatialTrace t‖ ≤ C_p * ‖u.spatialTrace t‖ ∧
          (∀ m : Fin A.numCharts,
            ‖(atlasBoundary hn A m u hu_neu).spatialTrace t‖ ≤ C_p * ‖u.spatialTrace t‖) ∧
          ‖(reconstructAtlas hn A u hu_neu).spatialTrace t‖ ≤ C_p * ‖u.spatialTrace t‖)) := by
  have hn0 : 0 < n := by omega
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  obtain ⟨C_rec, hC_rec_pos, hrec⟩ := exists_norm_reconstructAtlas_le hn A
  let C_ψ0 := ‖ckHolder2OfCrossSupport hn0 hα A.contDiff_psi0 A.hasCompactSupport_psi0‖
  let C_q : Fin A.numCharts → ℝ := fun m ↦
    ‖ckHolder2OfCrossSupport hn0 hα
      (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
      (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m))‖
  let C_to : Fin A.numCharts → ℝ := fun m ↦
    let h := exists_isBoundedC2Lip_cylToFunExt hn0 A m
    compSmoothBound (1 / 2 : ℝ≥0) h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hC_to_nn : ∀ m, 0 ≤ C_to m := fun m ↦
    compSmoothBound_nonneg _ _ (isBoundedC2Lip_iff.mp (hLip_cylTo hn A m)).2.2.1 _
      (isBoundedC2Lip_iff.mp (hLip_cylTo hn A m)).2.2.2.2.2.1 _
  let C₀ : ℝ := 1 + 1200 * C_ψ0 + ∑ m : Fin A.numCharts, 2400 * C_q m * C_to m
  have hC₀_pos : 0 < C₀ := by
    have hsum_nn : 0 ≤ ∑ m : Fin A.numCharts, 2400 * C_q m * C_to m :=
      Finset.sum_nonneg fun m _ ↦ by have := hC_to_nn m; positivity
    dsimp only [C₀]; positivity
  let C_p : ℝ := max C₀ (C_rec * ((1 + (A.numCharts : ℝ)) * C₀))
  have hC_p_pos : 0 < C_p := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  have hInt_C0 : ∀ {a b : ℝ} {hab : a < b}
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab),
      ‖atlasInterior hn A u‖ ≤ C₀ * ‖u‖ := fun {a b} {hab} u ↦ by
    have h1 := norm_mulParC2_apply_le hα
      (parabolicC2OfCrossSupport hn0 hα hab A.contDiff_psi0 A.hasCompactSupport_psi0) u
    have h2 : ‖parabolicC2OfCrossSupport hn0 hα hab A.contDiff_psi0 A.hasCompactSupport_psi0‖ ≤
        C_ψ0 := by
      dsimp only [C_ψ0]
      exact norm_parabolicC2OfCrossSupport_le hn0 hα hab A.contDiff_psi0 A.hasCompactSupport_psi0
    have h3 : 1200 * C_ψ0 ≤ C₀ := by
      have hsum_nn : 0 ≤ ∑ m : Fin A.numCharts, 2400 * C_q m * C_to m :=
        Finset.sum_nonneg fun m _ ↦ by have := hC_to_nn m; positivity
      dsimp only [C₀]; linarith
    have h4 : 1200 * ‖parabolicC2OfCrossSupport hn0 hα hab A.contDiff_psi0
        A.hasCompactSupport_psi0‖ * ‖u‖ ≤ C₀ * ‖u‖ :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans h3) (norm_nonneg u)
    dsimp only [atlasInterior]; linarith
  have hBdry_C0 : ∀ {a b : ℝ} {hab : a < b} (m : Fin A.numCharts)
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t))),
      ‖atlasBoundary hn A m u hu_neu‖ ≤ C₀ * ‖u‖ := fun {a b} {hab} m u hu_neu ↦ by
    have href := norm_evenReflectParabolicC2_le hn
      (mulParC2 hα
        (parabolicC2OfCrossSupport hn0 hα hab
          (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
          (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m)))
        (compSmoothSpatialParabolicC2 hα (hLip_cylTo hn A m) u))
      (normalDeriv_atlasBoundary_raw hn A m u hu_neu)
    have hmul := norm_mulParC2_apply_le hα
      (parabolicC2OfCrossSupport hn0 hα hab
        (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
        (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m)))
      (compSmoothSpatialParabolicC2 hα (hLip_cylTo hn A m) u)
    have hq : ‖parabolicC2OfCrossSupport hn0 hα hab
        (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
        (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m))‖ ≤ C_q m := by
      dsimp only [C_q]
      exact norm_parabolicC2OfCrossSupport_le hn0 hα hab _ _
    have hcomp1 := norm_compSmoothSpatialParabolicC2_le (F := ℝ) (hab := hab) hα
      (hLip_cylTo hn A m)
    have hcomp2 := (compSmoothSpatialParabolicC2 (F := ℝ) (hab := hab) hα
      (hLip_cylTo hn A m)).le_opNorm u
    have hcomp3 : ‖compSmoothSpatialParabolicC2 (F := ℝ) (hab := hab) hα (hLip_cylTo hn A m) u‖ ≤
        C_to m * ‖u‖ := by
      have ha : ‖compSmoothSpatialParabolicC2 (F := ℝ) (hab := hab) hα (hLip_cylTo hn A m)‖ *
          ‖u‖ ≤ C_to m * ‖u‖ := by
        dsimp only [C_to]
        exact mul_le_mul_of_nonneg_right hcomp1 (norm_nonneg u)
      linarith
    have hcm : 2400 * C_q m * C_to m ≤ C₀ := by
      have hsing := Finset.single_le_sum (f := fun j : Fin A.numCharts ↦ 2400 * C_q j * C_to j)
        (fun j _ ↦ by have := hC_to_nn j; positivity) (Finset.mem_univ m)
      dsimp only [C₀]; linarith [show 0 ≤ 1200 * C_ψ0 by positivity]
    have hprod : 1200 * ‖parabolicC2OfCrossSupport hn0 hα hab
        (contDiff_pullCutoff A m (A.contDiff_psi m) (A.tsupport_psi_subset m))
        (hasCompactSupport_pullCutoff A m (A.tsupport_psi_subset m))‖ *
        ‖compSmoothSpatialParabolicC2 hα (hLip_cylTo hn A m) u‖ ≤
        (1200 * C_q m) * (C_to m * ‖u‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) hcomp3 (norm_nonneg _) (by positivity)
    have hprod2 : (2400 * C_q m * C_to m) * ‖u‖ ≤ C₀ * ‖u‖ :=
      mul_le_mul_of_nonneg_right hcm (norm_nonneg u)
    dsimp only [atlasBoundary]; linarith
  refine ⟨C_p, hC_p_pos, fun {a b} {hab} u hu_neu ↦ ⟨?_, fun m ↦ ?_, fun t ↦ ?_⟩⟩
  · exact (hInt_C0 u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
  · exact (hBdry_C0 m u hu_neu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
  · let U₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
      constTimeParabolicC2 hab (u.spatialTrace t)
    have hU₀_neu : ∀ s : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ U₀ (slabMk x s)) := fun s ↦ by
      have heq : (fun x ↦ U₀ (slabMk x s)) = fun x ↦ u (slabMk x t) := by
        ext x; rw [constTimeParabolicC2_apply, space_slabMk, spatialTrace_apply]
      rw [heq]; exact hu_neu t
    have hU₀_norm : ‖U₀‖ ≤ ‖u.spatialTrace t‖ := by
      have h1 := norm_constTimeParabolicC2_le_one (α := 1 / 2)
        (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hab
      have h2 := (constTimeParabolicC2 (α := 1 / 2)
        (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hab).le_opNorm (u.spatialTrace t)
      have h3 : ‖constTimeParabolicC2 (α := 1 / 2)
          (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hab‖ * ‖u.spatialTrace t‖ ≤
          1 * ‖u.spatialTrace t‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      dsimp only [U₀]; linarith
    have hInt_tr : (atlasInterior hn A u).spatialTrace t = (atlasInterior hn A U₀).spatialTrace t :=
      by
        ext x
        rw [spatialTrace_apply, spatialTrace_apply, atlasInterior_apply, atlasInterior_apply,
          constTimeParabolicC2_apply, space_slabMk, spatialTrace_apply]
    have hBdry_tr : ∀ m, (atlasBoundary hn A m u hu_neu).spatialTrace t =
        (atlasBoundary hn A m U₀ hU₀_neu).spatialTrace t := fun m ↦ by
      ext x
      rw [spatialTrace_apply, spatialTrace_apply, atlasBoundary_apply, atlasBoundary_apply,
        constTimeParabolicC2_apply, space_slabMk, space_slabMk, slabTime_slabMk, spatialTrace_apply]
    have hRec_tr : (reconstructAtlas hn A u hu_neu).spatialTrace t =
        (reconstructAtlas hn A U₀ hU₀_neu).spatialTrace t := by
      ext x
      rw [spatialTrace_apply, spatialTrace_apply, reconstructAtlas_apply, reconstructAtlas_apply,
        constTimeParabolicC2_apply, space_slabMk, slabTime_slabMk, spatialTrace_apply]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [constTimeParabolicC2_apply, space_slabMk, spatialTrace_apply]
    refine ⟨?_, fun m ↦ ?_, ?_⟩
    · rw [hInt_tr]
      have h1 := (atlasInterior hn A U₀).norm_spatialTrace_le t
      have h2 := hInt_C0 U₀
      have h3 : C₀ * ‖U₀‖ ≤ C₀ * ‖u.spatialTrace t‖ :=
        mul_le_mul_of_nonneg_left hU₀_norm hC₀_pos.le
      have h4 : C₀ * ‖u.spatialTrace t‖ ≤ C_p * ‖u.spatialTrace t‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      linarith
    · rw [hBdry_tr m]
      have h1 := (atlasBoundary hn A m U₀ hU₀_neu).norm_spatialTrace_le t
      have h2 := hBdry_C0 m U₀ hU₀_neu
      have h3 : C₀ * ‖U₀‖ ≤ C₀ * ‖u.spatialTrace t‖ :=
        mul_le_mul_of_nonneg_left hU₀_norm hC₀_pos.le
      have h4 : C₀ * ‖u.spatialTrace t‖ ≤ C_p * ‖u.spatialTrace t‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      linarith
    · rw [hRec_tr]
      have h1 := (reconstructAtlas hn A U₀ hU₀_neu).norm_spatialTrace_le t
      have h2 := hrec U₀ hU₀_neu
      have hsum : ∑ m : Fin A.numCharts, ‖atlasBoundary hn A m U₀ hU₀_neu‖ ≤
          (A.numCharts : ℝ) * (C₀ * ‖U₀‖) := by
        calc _ ≤ ∑ _m : Fin A.numCharts, C₀ * ‖U₀‖ :=
              Finset.sum_le_sum fun m _ ↦ hBdry_C0 m U₀ hU₀_neu
          _ = (A.numCharts : ℝ) * (C₀ * ‖U₀‖) := by simp
      have h3 : ‖atlasInterior hn A U₀‖ +
          ∑ m : Fin A.numCharts, ‖atlasBoundary hn A m U₀ hU₀_neu‖ ≤
          (1 + (A.numCharts : ℝ)) * C₀ * ‖u.spatialTrace t‖ := by
        have hi := hInt_C0 U₀
        have hu' : (1 + (A.numCharts : ℝ)) * C₀ * ‖U₀‖ ≤
            (1 + (A.numCharts : ℝ)) * C₀ * ‖u.spatialTrace t‖ :=
          mul_le_mul_of_nonneg_left hU₀_norm (by positivity)
        linarith
      have h4 : C_rec * (‖atlasInterior hn A U₀‖ +
          ∑ m : Fin A.numCharts, ‖atlasBoundary hn A m U₀ hU₀_neu‖) ≤
          C_rec * ((1 + (A.numCharts : ℝ)) * C₀) * ‖u.spatialTrace t‖ := by
        have hmul := mul_le_mul_of_nonneg_left h3 hC_rec_pos.le
        linarith
      have h5 : C_rec * ((1 + (A.numCharts : ℝ)) * C₀) * ‖u.spatialTrace t‖ ≤
          C_p * ‖u.spatialTrace t‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      linarith

/-- `reconstructAtlas` preserves the cylindrical parabolic operator pointwise on
`closure (cylDomain Ω) × [a, b]`. -/
theorem cylParabolicOpL_reconstructAtlas_eq_on_closure (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) (Λ : ℝ) {a b : ℝ} (hab : a < b)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
    {p : slab (E := EuclideanSpace ℝ (Fin n)) a b}
    (hp : (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω)) :
    cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
        (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        Λ hab (reconstructAtlas hn A u hu_neu) p =
      cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
        (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        Λ hab u p := by
  have hn0 : 0 < n := by omega
  have hk_cd : ContDiff ℝ 1 k := (hasLocalizedCylDrift_iff.mp hk).2.1
  have hk_R : 0 ≤ x₀ := (hasLocalizedCylDrift_iff.mp hk).1.le
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let ũ := reconstructAtlas hn A u hu_neu
  let U : Set (slab (E := EuclideanSpace ℝ (Fin n)) a b) :=
    {q | (q : ParabolicSpaceTime _).space ∈ cylDomain Ω}
  have hU_open : IsOpen U :=
    (isOpen_cylDomain hΩ.isOpen).preimage (continuous_space.comp continuous_subtype_val)
  have hU_eq : EqOn ũ u U := fun q hq ↦
    reconstructAtlas_eq_on_closure hn A u hu_neu (subset_closure hq)
  have hfx := eqOn_spatialFDerivL_of_eqOn hU_open hU_eq
  have hfxx := eqOn_spatialSecondFDerivL_of_eqOn hU_open hU_eq
  have hft : EqOn (timeDerivL ũ) (timeDerivL u) U := fun q hq ↦ by
    have hq_mem : (q : ParabolicSpaceTime _).space ∈ cylDomain Ω := hq
    have heq : timeExtension hab.le ũ (q : ParabolicSpaceTime _).space =
        timeExtension hab.le u (q : ParabolicSpaceTime _).space := by
      ext s
      rw [timeExtension_def, timeExtension_def]
      exact reconstructAtlas_eq_on_closure hn A u hu_neu
        (by simpa [space_slabMk] using subset_closure hq_mem)
    have h1 := ũ.derivWithin_eq (q : ParabolicSpaceTime _).space (slabTime q)
    have h2 := u.derivWithin_eq (q : ParabolicSpaceTime _).space (slabTime q)
    rw [slabMk_space_slabTime] at h1 h2
    rw [← h1, ← h2, heq]
  have hop_open : ∀ y ∈ cylDomain Ω,
      cylParabolicOpL hn0 A hk_cd hk_R hα Λ hab ũ (slabMk y (slabTime p)) =
        cylParabolicOpL hn0 A hk_cd hk_R hα Λ hab u (slabMk y (slabTime p)) := fun y hy ↦ by
    have hq : slabMk y (slabTime p) ∈ U := by simpa [U, space_slabMk] using hy
    rw [cylParabolicOpL_eq_euclidean, euclideanParabolicOperatorL_apply,
      euclideanParabolicOperatorL_apply, hft hq, hU_eq hq, hfx hq, hfxx hq]
  have hslice_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ slabMk y (slabTime p)) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ slabMk y (slabTime p)) =
        spatialSlice (slabTime p) := funext fun y ↦ (spatialSlice_apply (slabTime p) y).symm
    rw [heq]
    exact (spatialSlice (slabTime p)).continuous
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) |
      cylParabolicOpL hn0 A hk_cd hk_R hα Λ hab ũ (slabMk y (slabTime p)) =
        cylParabolicOpL hn0 A hk_cd hk_R hα Λ hab u (slabMk y (slabTime p))} :=
    isClosed_eq
      ((cylParabolicOpL hn0 A hk_cd hk_R hα Λ hab ũ).continuous.comp hslice_cont)
      ((cylParabolicOpL hn0 A hk_cd hk_R hα Λ hab u).continuous.comp hslice_cont)
  have hmem := closure_minimal (fun y hy ↦ hop_open y hy) hclosed hp
  simpa [slabMk_space_slabTime] using hmem

end CanonicalAtlasReconstruction

end TauCeti.PDE
