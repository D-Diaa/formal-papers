/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Thickening

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Local Polyak–Łojasiewicz Geometry, Error Bounds, and Scalar Inequalities

Coordinate-free foundational theory for local $\alpha$-Polyak–Łojasiewicz ($\alpha$-PŁ)
optimization (`α ∈ [1, 2]`) on real normed and Hilbert spaces:

- Closed and open metric tubes (`PaperLib.Optimization.metricTube`,
  `PaperLib.Optimization.openMetricTube`), bridges to `Metric.cthickening` / `Metric.thickening`,
  tube inclusion for nonempty compact sets inside open sets
  (`PaperLib.Optimization.exists_metricTube_subset_of_isCompact_of_isOpen`), forbidden annuli
  (`PaperLib.Optimization.forbiddenAnnulus`, `PaperLib.Optimization.closedForbiddenAnnulus`),
  positive barriers on proper spaces, and single-step stay-in-tube lemmas.
- Local gradient smoothness (`PaperLib.Optimization.IsLocallySmooth`), `HasGradientAt` equivalence
  in Hilbert spaces, compact Lipschitz bridges, segment descent
  (`PaperLib.Optimization.apply_le_add_inner_add_div_norm_sq_of_segment`), local $\alpha$-PŁ
  predicates on sets and isolated components (`PaperLib.Optimization.IsLocalAlphaPLOn`,
  `PaperLib.Optimization.IsIsolatedLocalMinComponent`, `PaperLib.Optimization.IsLocalAlphaPL`),
  constancy on connected local-minimizer sets, and bridges to `TauCeti.IsPolyakLojasiewicz`.
- Rebjock–Boumal Hölder error bounds (`PaperLib.Optimization.rpow_infDist_le_of_isLocalAlphaPLOn`
  and sublevel / closed-ball / Hölder growth variants) for `α ∈ (1, 2]` via
  `TauCeti.nonempty_and_infDist_le_of_lojasiewicz` and Ekeland localization.
- Sharp scalar Young and polynomial-rpow bounds
  (`PaperLib.Optimization.mul_sub_rpow_two_div_alpha_le`,
  `PaperLib.Optimization.max_poly_rpow_le`, `PaperLib.Optimization.max_poly_rpow_nonpos`,
  `PaperLib.Optimization.rpow_succ_sub_le`).
- Nontrivial `[Nontrivial E]` non-vacuity and sharpness witnesses for `x ↦ ‖x‖ ^ p` (`p > 2`,
  realizing `α = p / (p - 1) ∈ (1, 2)`).

## Main declarations

- `PaperLib.Optimization.metricTube`, `PaperLib.Optimization.openMetricTube`,
  `PaperLib.Optimization.forbiddenAnnulus`, `PaperLib.Optimization.closedForbiddenAnnulus`,
  `PaperLib.Optimization.exists_metricTube_subset_of_isCompact_of_isOpen`,
  `PaperLib.Optimization.exists_pos_barrier_closedForbiddenAnnulus`,
  `PaperLib.Optimization.exists_pos_barrier_forbiddenAnnulus`,
  `PaperLib.Optimization.sInf_sub_pos_of_forbiddenAnnulus`,
  `PaperLib.Optimization.infDist_le_half_of_norm_sub_le_of_forbiddenAnnulus`,
  `PaperLib.Optimization.infDist_lt_half_of_norm_sub_le_of_closedForbiddenAnnulus`.
- `PaperLib.Optimization.IsLocallySmooth`, `PaperLib.Optimization.IsLocalAlphaPLOn`,
  `PaperLib.Optimization.IsIsolatedLocalMinComponent`, `PaperLib.Optimization.IsLocalAlphaPL`,
  `PaperLib.Optimization.apply_le_add_inner_add_div_norm_sq_of_segment`,
  `PaperLib.Optimization.IsIsolatedLocalMinComponent.exists_metricTube_lt_of_isCompact`.
- `PaperLib.Optimization.nonempty_and_infDist_le_of_isLocalAlphaPLOn_sublevel`,
  `PaperLib.Optimization.nonempty_and_infDist_le_of_isLocalAlphaPLOn_closedBall`,
  `PaperLib.Optimization.rpow_infDist_le_of_isLocalAlphaPLOn`,
  `PaperLib.Optimization.mul_rpow_infDist_le_of_isLocalAlphaPLOn`.
- `PaperLib.Optimization.mul_sub_rpow_two_div_alpha_le`,
  `PaperLib.Optimization.max_poly_rpow_le`, `PaperLib.Optimization.max_poly_rpow_nonpos`,
  `PaperLib.Optimization.rpow_succ_sub_le`.
- `PaperLib.Optimization.isLocallySmooth_norm_rpow_of_two_lt`,
  `PaperLib.Optimization.isLocalAlphaPL_norm_rpow_of_two_lt`,
  `PaperLib.Optimization.not_isLocalAlphaPLOn_norm_rpow_of_gt`,
  `PaperLib.Optimization.not_isLocalAlphaPLOn_norm_rpow_of_lt_tau`,
  `PaperLib.Optimization.rpow_infDist_eq_of_norm_rpow_of_two_lt`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### Metric tubes, forbidden annuli, and positive barrier -/

section MetricTubes

variable {E : Type*} [PseudoMetricSpace E]

/-- Closed metric tube `{x | Metric.infDist x S ≤ R}` of radius `R` around `S : Set E`. -/
def metricTube (S : Set E) (R : ℝ) : Set E := {x | Metric.infDist x S ≤ R}

/-- Defining formula for `PaperLib.Optimization.metricTube`. -/
theorem metricTube_def (S : Set E) (R : ℝ) :
    metricTube S R = {x | Metric.infDist x S ≤ R} := by rfl

/-- Membership characterization for `PaperLib.Optimization.metricTube`. -/
@[simp, grind =] theorem mem_metricTube_iff {S : Set E} {R : ℝ} {x : E} :
    x ∈ metricTube S R ↔ Metric.infDist x S ≤ R := by rfl

/-- Open metric tube `{x | Metric.infDist x S < R}` of radius `R` around `S : Set E`. -/
def openMetricTube (S : Set E) (R : ℝ) : Set E := {x | Metric.infDist x S < R}

/-- Defining formula for `PaperLib.Optimization.openMetricTube`. -/
theorem openMetricTube_def (S : Set E) (R : ℝ) :
    openMetricTube S R = {x | Metric.infDist x S < R} := by rfl

/-- Membership characterization for `PaperLib.Optimization.openMetricTube`. -/
@[simp, grind =] theorem mem_openMetricTube_iff {S : Set E} {R : ℝ} {x : E} :
    x ∈ openMetricTube S R ↔ Metric.infDist x S < R := by rfl

/-- Every set `S` is contained in `metricTube S R` for `0 ≤ R`. -/
theorem subset_metricTube {S : Set E} {R : ℝ} (hR : 0 ≤ R) : S ⊆ metricTube S R :=
  fun _ hx ↦ (Metric.infDist_zero_of_mem hx).trans_le hR

/-- Every set `S` is contained in `openMetricTube S R` for `0 < R`. -/
theorem subset_openMetricTube {S : Set E} {R : ℝ} (hR : 0 < R) : S ⊆ openMetricTube S R :=
  fun _ hx ↦ (Metric.infDist_zero_of_mem hx).trans_lt hR

/-- Monotonicity of `metricTube S R` in `R`. -/
theorem metricTube_mono {S : Set E} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    metricTube S R₁ ⊆ metricTube S R₂ := fun _ hx ↦ hx.trans hR

/-- Monotonicity of `openMetricTube S R` in `R`. -/
theorem openMetricTube_mono {S : Set E} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    openMetricTube S R₁ ⊆ openMetricTube S R₂ := fun _ hx ↦ hx.trans_le hR

/-- Inclusion `openMetricTube S R ⊆ metricTube S R`. -/
theorem openMetricTube_subset_metricTube (S : Set E) (R : ℝ) :
    openMetricTube S R ⊆ metricTube S R :=
  fun _ hx ↦ mem_metricTube_iff.2 (mem_openMetricTube_iff.1 hx).le

/-- Every closed metric tube is closed. -/
theorem isClosed_metricTube (S : Set E) (R : ℝ) : IsClosed (metricTube S R) :=
  isClosed_le (Metric.continuous_infDist_pt S) continuous_const

/-- Every open metric tube is open. -/
theorem isOpen_openMetricTube (S : Set E) (R : ℝ) : IsOpen (openMetricTube S R) :=
  isOpen_lt (Metric.continuous_infDist_pt S) continuous_const

/-- For nonempty `S` and `0 ≤ R`, `metricTube S R = Metric.cthickening R S`. -/
theorem metricTube_eq_cthickening {S : Set E} (hS : S.Nonempty) {R : ℝ} (hR : 0 ≤ R) :
    metricTube S R = Metric.cthickening R S := by
  ext x; rw [mem_metricTube_iff, Metric.mem_cthickening_iff, Metric.infDist,
    ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hS) hR]

/-- For nonempty `S`, `openMetricTube S R = Metric.thickening R S`. -/
theorem openMetricTube_eq_thickening {S : Set E} (hS : S.Nonempty) (R : ℝ) :
    openMetricTube S R = Metric.thickening R S := by
  ext x; rw [mem_openMetricTube_iff, (Metric.mem_thickening_iff_infDist_lt hS).symm]

/-- On a proper space, `metricTube S R` is compact when `S` is nonempty and compact. -/
theorem isCompact_metricTube [ProperSpace E] {S : Set E} (hS_ne : S.Nonempty)
    (hS_comp : IsCompact S) (R : ℝ) : IsCompact (metricTube S R) := by
  rcases lt_or_ge R 0 with hR | hR
  · have hemp : metricTube S R = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hR.not_ge (Metric.infDist_nonneg.trans hx)
    rw [hemp]; exact isCompact_empty
  · rw [metricTube_eq_cthickening hS_ne hR]; exact hS_comp.cthickening

/-- **Compact tube inclusion:** nonempty compact `S ⊆ U` with `U` open admits `R > 0` such that
`metricTube S R ⊆ U` (handling both `U = Set.univ` and `Uᶜ.Nonempty`). -/
theorem exists_metricTube_subset_of_isCompact_of_isOpen {S U : Set E} (hS_ne : S.Nonempty)
    (hS_comp : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ R > 0, metricTube S R ⊆ U := by
  rcases eq_or_ne U univ with rfl | _
  · exact ⟨1, one_pos, subset_univ _⟩
  · obtain ⟨R, hR, hsub⟩ := hS_comp.exists_cthickening_subset_open hU hSU
    exact ⟨R, hR, by rwa [metricTube_eq_cthickening hS_ne hR.le]⟩

/-- Half-open forbidden annulus `metricTube S (3 * R / 4) \ metricTube S (R / 2)`. -/
def forbiddenAnnulus (S : Set E) (R : ℝ) : Set E :=
  metricTube S (3 * R / 4) \ metricTube S (R / 2)

/-- Defining formula for `PaperLib.Optimization.forbiddenAnnulus`. -/
theorem forbiddenAnnulus_def (S : Set E) (R : ℝ) :
    forbiddenAnnulus S R = metricTube S (3 * R / 4) \ metricTube S (R / 2) := by rfl

/-- Membership characterization for `PaperLib.Optimization.forbiddenAnnulus`. -/
@[simp, grind =] theorem mem_forbiddenAnnulus_iff {S : Set E} {R : ℝ} {x : E} :
    x ∈ forbiddenAnnulus S R ↔
      R / 2 < Metric.infDist x S ∧ Metric.infDist x S ≤ 3 * R / 4 := by
  simp [forbiddenAnnulus_def, not_le, and_comm]

/-- Closed forbidden annulus `metricTube S (3 * R / 4) \ openMetricTube S (R / 2)`. -/
def closedForbiddenAnnulus (S : Set E) (R : ℝ) : Set E :=
  metricTube S (3 * R / 4) \ openMetricTube S (R / 2)

/-- Defining formula for `PaperLib.Optimization.closedForbiddenAnnulus`. -/
theorem closedForbiddenAnnulus_def (S : Set E) (R : ℝ) :
    closedForbiddenAnnulus S R = metricTube S (3 * R / 4) \ openMetricTube S (R / 2) := by rfl

/-- Membership characterization for `PaperLib.Optimization.closedForbiddenAnnulus`. -/
@[simp, grind =] theorem mem_closedForbiddenAnnulus_iff {S : Set E} {R : ℝ} {x : E} :
    x ∈ closedForbiddenAnnulus S R ↔
      R / 2 ≤ Metric.infDist x S ∧ Metric.infDist x S ≤ 3 * R / 4 := by
  simp [closedForbiddenAnnulus_def, not_lt, and_comm]

/-- Inclusion `forbiddenAnnulus S R ⊆ closedForbiddenAnnulus S R`. -/
theorem forbiddenAnnulus_subset_closedForbiddenAnnulus (S : Set E) (R : ℝ) :
    forbiddenAnnulus S R ⊆ closedForbiddenAnnulus S R :=
  sdiff_subset_sdiff_right (openMetricTube_subset_metricTube S (R / 2))

/-- The closed forbidden annulus is closed. -/
theorem isClosed_closedForbiddenAnnulus (S : Set E) (R : ℝ) :
    IsClosed (closedForbiddenAnnulus S R) :=
  (isClosed_metricTube S (3 * R / 4)).sdiff (isOpen_openMetricTube S (R / 2))

/-- For `0 < R`, `closedForbiddenAnnulus S R ⊆ metricTube S R \ S`. -/
theorem closedForbiddenAnnulus_subset_sdiff (S : Set E) {R : ℝ} (hR : 0 < R) :
    closedForbiddenAnnulus S R ⊆ metricTube S R \ S := fun x hx ↦ by
  rw [mem_closedForbiddenAnnulus_iff] at hx
  exact ⟨hx.2.trans (by linarith), fun hxS ↦ by rw [Metric.infDist_zero_of_mem hxS] at hx; linarith⟩

/-- **Positive barrier on `closedForbiddenAnnulus`:** when `S` is nonempty and compact in a proper
space, `0 < R`, `f` is continuous on `metricTube S R`, and `l < f x` on `metricTube S R \ S`,
there exists `s₀ > 0` with `s₀ ≤ f x - l` on `closedForbiddenAnnulus S R`. -/
theorem exists_pos_barrier_closedForbiddenAnnulus [ProperSpace E] {S : Set E} (hS_ne : S.Nonempty)
    (hS_comp : IsCompact S) {R l : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf_cont : ContinuousOn f (metricTube S R))
    (hf_gt : ∀ x ∈ metricTube S R \ S, l < f x) :
    ∃ s₀ > 0, ∀ x ∈ closedForbiddenAnnulus S R, s₀ ≤ f x - l := by
  set A := closedForbiddenAnnulus S R
  rcases A.eq_empty_or_nonempty with hA | hA
  · exact ⟨1, one_pos, fun x hx ↦ by simp [A, hA] at hx⟩
  · have hA_sub : A ⊆ metricTube S R \ S := closedForbiddenAnnulus_subset_sdiff S hR
    have hA_comp : IsCompact A :=
      (isCompact_metricTube hS_ne hS_comp (3 * R / 4)).of_isClosed_subset
        (isClosed_closedForbiddenAnnulus S R) sdiff_subset
    obtain ⟨x₀, hx₀, hmin⟩ := hA_comp.exists_isMinOn hA
      ((hf_cont.mono (hA_sub.trans sdiff_subset)).sub continuousOn_const)
    exact ⟨f x₀ - l, sub_pos.2 (hf_gt x₀ (hA_sub hx₀)), fun x hx ↦ hmin hx⟩

/-- **Positive barrier on `forbiddenAnnulus`:** existence of `s₀ > 0` with `s₀ ≤ f x - l` on
`forbiddenAnnulus S R`. -/
theorem exists_pos_barrier_forbiddenAnnulus [ProperSpace E] {S : Set E} (hS_ne : S.Nonempty)
    (hS_comp : IsCompact S) {R l : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf_cont : ContinuousOn f (metricTube S R))
    (hf_gt : ∀ x ∈ metricTube S R \ S, l < f x) :
    ∃ s₀ > 0, ∀ x ∈ forbiddenAnnulus S R, s₀ ≤ f x - l := by
  obtain ⟨s₀, hs₀, hbar⟩ :=
    exists_pos_barrier_closedForbiddenAnnulus hS_ne hS_comp hR hf_cont hf_gt
  exact ⟨s₀, hs₀, fun x hx ↦ hbar x (forbiddenAnnulus_subset_closedForbiddenAnnulus S R hx)⟩

/-- Strict positivity of `sInf ((fun x ↦ f x - l) '' forbiddenAnnulus S R)` when nonempty. -/
theorem sInf_sub_pos_of_forbiddenAnnulus [ProperSpace E] {S : Set E} (hS_ne : S.Nonempty)
    (hS_comp : IsCompact S) {R l : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf_cont : ContinuousOn f (metricTube S R))
    (hf_gt : ∀ x ∈ metricTube S R \ S, l < f x) (hne : (forbiddenAnnulus S R).Nonempty) :
    0 < sInf ((fun x ↦ f x - l) '' forbiddenAnnulus S R) := by
  obtain ⟨s₀, hs₀, hbar⟩ := exists_pos_barrier_forbiddenAnnulus hS_ne hS_comp hR hf_cont hf_gt
  exact hs₀.trans_le (le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hbar x hx))

/-- Single-step stay-in-tube lemma (closed tube, metric): `Metric.infDist x S ≤ R / 2`,
`dist y x ≤ R / 4`, and `f y - l < s₀` with barrier `s₀` on `forbiddenAnnulus S R` imply
`Metric.infDist y S ≤ R / 2`. -/
theorem infDist_le_half_of_dist_le_of_forbiddenAnnulus {S : Set E} {R l s₀ : ℝ} {f : E → ℝ}
    {x y : E} (hx : Metric.infDist x S ≤ R / 2) (hxy : dist y x ≤ R / 4)
    (hbar : ∀ z ∈ forbiddenAnnulus S R, s₀ ≤ f z - l) (hfy : f y - l < s₀) :
    Metric.infDist y S ≤ R / 2 := by
  by_contra! hgt
  have htri : Metric.infDist y S ≤ 3 * R / 4 :=
    (Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := S)).trans (by linarith)
  exact hfy.not_ge (hbar y (mem_forbiddenAnnulus_iff.2 ⟨hgt, htri⟩))

/-- Single-step stay-in-tube lemma (open tube, metric): `Metric.infDist x S < R / 2`,
`dist y x ≤ R / 4`, and `f y - l < s₀` with barrier `s₀` on `closedForbiddenAnnulus S R` imply
`Metric.infDist y S < R / 2`. -/
theorem infDist_lt_half_of_dist_le_of_closedForbiddenAnnulus {S : Set E} {R l s₀ : ℝ} {f : E → ℝ}
    {x y : E} (hx : Metric.infDist x S < R / 2) (hxy : dist y x ≤ R / 4)
    (hbar : ∀ z ∈ closedForbiddenAnnulus S R, s₀ ≤ f z - l) (hfy : f y - l < s₀) :
    Metric.infDist y S < R / 2 := by
  by_contra! hge
  have htri : Metric.infDist y S ≤ 3 * R / 4 :=
    (Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := S)).trans (by linarith)
  exact hfy.not_ge (hbar y (mem_closedForbiddenAnnulus_iff.2 ⟨hge, htri⟩))

end MetricTubes

section NormedTubes

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Normed single-step stay-in-tube lemma on `forbiddenAnnulus S R`. -/
theorem infDist_le_half_of_norm_sub_le_of_forbiddenAnnulus {S : Set E} {R l s₀ : ℝ} {f : E → ℝ}
    {x y : E} (hx : Metric.infDist x S ≤ R / 2) (hxy : ‖y - x‖ ≤ R / 4)
    (hbar : ∀ z ∈ forbiddenAnnulus S R, s₀ ≤ f z - l) (hfy : f y - l < s₀) :
    Metric.infDist y S ≤ R / 2 :=
  infDist_le_half_of_dist_le_of_forbiddenAnnulus hx (by simpa [dist_eq_norm] using hxy) hbar hfy

/-- Normed single-step stay-in-tube lemma on `closedForbiddenAnnulus S R`. -/
theorem infDist_lt_half_of_norm_sub_le_of_closedForbiddenAnnulus {S : Set E} {R l s₀ : ℝ}
    {f : E → ℝ} {x y : E} (hx : Metric.infDist x S < R / 2) (hxy : ‖y - x‖ ≤ R / 4)
    (hbar : ∀ z ∈ closedForbiddenAnnulus S R, s₀ ≤ f z - l) (hfy : f y - l < s₀) :
    Metric.infDist y S < R / 2 :=
  infDist_lt_half_of_dist_le_of_closedForbiddenAnnulus hx (by simpa [dist_eq_norm] using hxy) hbar
    hfy

end NormedTubes

/-! ### Local smoothness, isolated local min components, and local `α`-PŁ predicates -/

section LocalSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate-free local gradient smoothness (`C^{1,1}_{\mathrm{loc}}`): `f` has Fréchet
derivative `innerSL ℝ (g x)` everywhere, and `g` is locally Lipschitz. -/
def IsLocallySmooth (f : E → ℝ) (g : E → E) : Prop :=
  (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ LocallyLipschitz g

/-- Defining formula for `PaperLib.Optimization.IsLocallySmooth`. -/
theorem isLocallySmooth_def (f : E → ℝ) (g : E → E) :
    IsLocallySmooth f g =
      ((∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ LocallyLipschitz g) := by rfl

/-- Characterization of `PaperLib.Optimization.IsLocallySmooth`. -/
@[grind =] theorem isLocallySmooth_iff {f : E → ℝ} {g : E → E} :
    IsLocallySmooth f g ↔
      (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ LocallyLipschitz g := by rfl

/-- Hilbert-space characterization of `PaperLib.Optimization.IsLocallySmooth` via
`HasGradientAt`. -/
theorem isLocallySmooth_iff_hasGradientAt [CompleteSpace E] {f : E → ℝ} {g : E → E} :
    IsLocallySmooth f g ↔ (∀ x : E, HasGradientAt f (g x) x) ∧ LocallyLipschitz g := by
  simp_rw [isLocallySmooth_iff, hasGradientAt_iff_hasFDerivAt_innerSL]

namespace IsLocallySmooth

/-- Fréchet differentiability of `f` with Riesz gradient `g x`. -/
theorem hasFDerivAt {f : E → ℝ} {g : E → E} (h : IsLocallySmooth f g) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x := by exact h.1 x

/-- Hilbert-space `HasGradientAt` field lemma. -/
theorem hasGradientAt [CompleteSpace E] {f : E → ℝ} {g : E → E} (h : IsLocallySmooth f g) (x : E) :
    HasGradientAt f (g x) x := hasGradientAt_iff_hasFDerivAt_innerSL.2 (h.1 x)

/-- Local Lipschitzness of `g`. -/
theorem locallyLipschitz {f : E → ℝ} {g : E → E} (h : IsLocallySmooth f g) :
    LocallyLipschitz g := by exact h.2

/-- Continuity of `f` under `IsLocallySmooth`. -/
theorem continuous {f : E → ℝ} {g : E → E} (h : IsLocallySmooth f g) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (h.hasFDerivAt x).continuousAt

/-- Continuity of `g` under `IsLocallySmooth`. -/
theorem continuous_grad {f : E → ℝ} {g : E → E} (h : IsLocallySmooth f g) : Continuous g :=
  h.locallyLipschitz.continuous

/-- Global `TauCeti.HasLipschitzGrad` implies `IsLocallySmooth`. -/
theorem of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E} (h : TauCeti.HasLipschitzGrad L f g) :
    IsLocallySmooth f g := by
  exact ⟨h.hasFDerivAt, (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L h.nonneg]
    exact h.lipschitz x y).locallyLipschitz⟩

/-- Negation preserves `IsLocallySmooth`. -/
theorem neg {f : E → ℝ} {g : E → E} (h : IsLocallySmooth f g) : IsLocallySmooth (-f) (-g) := by
  refine ⟨fun x ↦ by simpa only [Pi.neg_apply, map_neg] using (h.hasFDerivAt x).neg, fun x ↦ ?_⟩
  obtain ⟨K, s, hs, hK⟩ := h.locallyLipschitz x
  refine ⟨K, s, hs, lipschitzOnWith_iff_dist_le_mul.2 fun u hu v hv ↦ ?_⟩
  simpa only [Pi.neg_apply, dist_neg_neg] using hK.dist_le_mul u hu v hv

/-- On any compact set `K`, `g` is `M`-Lipschitz for some `M > 0`. -/
theorem exists_lipschitzOnWith_grad_of_isCompact {f : E → ℝ} {g : E → E} (h : IsLocallySmooth f g)
    {K : Set E} (hK : IsCompact K) : ∃ M : ℝ≥0, 0 < (M : ℝ) ∧ LipschitzOnWith M g K :=
  exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact h.locallyLipschitz hK

/-- Real-constant compact gradient Lipschitz bound from `IsLocallySmooth`. -/
theorem exists_grad_lipschitz_le_of_isCompact {f : E → ℝ} {g : E → E} (h : IsLocallySmooth f g)
    {K : Set E} (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨M, hM, hMK⟩ := h.exists_lipschitzOnWith_grad_of_isCompact hK
  exact ⟨(M : ℝ), hM, fun x hx y hy ↦ by simpa only [dist_eq_norm] using hMK.dist_le_mul x hx y hy⟩

end IsLocallySmooth

/-- **Segment-restricted quadratic descent lemma:** if `f` has gradient `g` and `g` is
`L`-Lipschitz along `segment ℝ x y`, then `f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_div_norm_sq_of_segment {f : E → ℝ} {g : E → E} {L : ℝ} {x y : E}
    (hf : ∀ z ∈ segment ℝ x y, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ u ∈ segment ℝ x y, ∀ v ∈ segment ℝ x y, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪g x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (k := ℝ) x y t ∈ segment ℝ x y :=
    fun _ ht ↦ lineMap_mem_segment ℝ x y ht
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫_ℝ t := fun t ht ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := ℝ) t
      (hf _ (hmem t ht)) AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (⟪g x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ f x + s * ⟪g x, y - x⟫_ℝ) ⟪g x, y - x⟫_ℝ t := by
      simpa using ((hasDerivAt_id' t).mul_const ⟪g x, y - x⟫_ℝ).const_add (f x)
    have h2 : HasDerivAt (fun s : ℝ ↦ L * ‖y - x‖ ^ 2 * (s * s / 2))
        (L * ‖y - x‖ ^ 2 * t) t := by
      have hm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const (2 : ℝ))
      have hm2 := hm.const_mul (L * ‖y - x‖ ^ 2)
      simpa [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring]
        using hm2
    exact h1.add h2
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫_ℝ ≤
        ⟪g x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    have hcs := real_inner_le_norm (g (AffineMap.lineMap (k := ℝ) x y t) - g x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip := hg _ (hmem t (Ico_subset_Icc_self ht)) x (left_mem_segment ℝ x y)
    have hsub : ‖AffineMap.lineMap (k := ℝ) x y t - x‖ = t * ‖y - x‖ := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg ht.1]
    rw [hsub] at hlip
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hB1 : B 1 = f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  rwa [show φ 1 = f y by simp [φ], hB1] at hle

/-- Set-restricted descent lemma for a segment `[x, y] ⊆ K`. -/
theorem apply_le_add_inner_add_div_norm_sq_of_subset_segment {f : E → ℝ} {g : E → E} {K : Set E}
    {L : ℝ} {x y : E} (hf : ∀ z ∈ K, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ u ∈ K, ∀ v ∈ K, ‖g u - g v‖ ≤ L * ‖u - v‖) (hseg : segment ℝ x y ⊆ K) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  apply_le_add_inner_add_div_norm_sq_of_segment
    (fun z hz ↦ hf z (hseg hz)) (fun u hu v hv ↦ hg u (hseg hu) v (hseg hv))

end LocalSmoothness

section LocalAlphaPLDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Local `α`-Polyak–Łojasiewicz inequality on `U`:** `α ∈ [1, 2]`, `0 < τ`, and
`f x - l ≤ τ * ‖g x‖ ^ α` for every `x ∈ U`. -/
def IsLocalAlphaPLOn (α τ l : ℝ) (f : E → ℝ) (g : E → E) (U : Set E) : Prop :=
  α ∈ Icc 1 2 ∧ 0 < τ ∧ ∀ x ∈ U, f x - l ≤ τ * ‖g x‖ ^ α

/-- Defining formula for `PaperLib.Optimization.IsLocalAlphaPLOn`. -/
theorem isLocalAlphaPLOn_def (α τ l : ℝ) (f : E → ℝ) (g : E → E) (U : Set E) :
    IsLocalAlphaPLOn α τ l f g U =
      (α ∈ Icc 1 2 ∧ 0 < τ ∧ ∀ x ∈ U, f x - l ≤ τ * ‖g x‖ ^ α) := by rfl

/-- Characterization of `PaperLib.Optimization.IsLocalAlphaPLOn`. -/
@[grind =] theorem isLocalAlphaPLOn_iff {α τ l : ℝ} {f : E → ℝ} {g : E → E} {U : Set E} :
    IsLocalAlphaPLOn α τ l f g U ↔
      α ∈ Icc 1 2 ∧ 0 < τ ∧ ∀ x ∈ U, f x - l ≤ τ * ‖g x‖ ^ α := by rfl

namespace IsLocalAlphaPLOn

/-- Exponent membership `α ∈ [1, 2]` extracted from `IsLocalAlphaPLOn`. -/
theorem alpha_mem_Icc {α τ l : ℝ} {f : E → ℝ} {g : E → E} {U : Set E}
    (h : IsLocalAlphaPLOn α τ l f g U) : α ∈ Icc 1 2 := by exact h.1

/-- Lower exponent bound `1 ≤ α` extracted from `IsLocalAlphaPLOn`. -/
theorem one_le_alpha {α τ l : ℝ} {f : E → ℝ} {g : E → E} {U : Set E}
    (h : IsLocalAlphaPLOn α τ l f g U) : 1 ≤ α := by exact h.1.1

/-- Upper exponent bound `α ≤ 2` extracted from `IsLocalAlphaPLOn`. -/
theorem alpha_le_two {α τ l : ℝ} {f : E → ℝ} {g : E → E} {U : Set E}
    (h : IsLocalAlphaPLOn α τ l f g U) : α ≤ 2 := by exact h.1.2

/-- Positivity `0 < τ` extracted from `IsLocalAlphaPLOn`. -/
theorem tau_pos {α τ l : ℝ} {f : E → ℝ} {g : E → E} {U : Set E}
    (h : IsLocalAlphaPLOn α τ l f g U) : 0 < τ := by exact h.2.1

/-- Pointwise inequality `f x - l ≤ τ * ‖g x‖ ^ α` on `U` extracted from `IsLocalAlphaPLOn`. -/
theorem sub_le_mul_norm_rpow {α τ l : ℝ} {f : E → ℝ} {g : E → E} {U : Set E}
    (h : IsLocalAlphaPLOn α τ l f g U) {x : E} (hx : x ∈ U) :
    f x - l ≤ τ * ‖g x‖ ^ α := by exact h.2.2 x hx

/-- Monotonicity of `IsLocalAlphaPLOn` in `τ ≤ τ'`. -/
theorem mono_tau {α τ τ' l : ℝ} {f : E → ℝ} {g : E → E} {U : Set E}
    (h : IsLocalAlphaPLOn α τ l f g U) (hle : τ ≤ τ') : IsLocalAlphaPLOn α τ' l f g U := by
  exact ⟨h.alpha_mem_Icc, h.tau_pos.trans_le hle, fun _ hx ↦
    (h.sub_le_mul_norm_rpow hx).trans
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Restriction of `IsLocalAlphaPLOn` to a subset `V ⊆ U`. -/
theorem subset {α τ l : ℝ} {f : E → ℝ} {g : E → E} {U V : Set E}
    (h : IsLocalAlphaPLOn α τ l f g U) (hVU : V ⊆ U) : IsLocalAlphaPLOn α τ l f g V := by
  exact ⟨h.alpha_mem_Icc, h.tau_pos, fun _ hx ↦ h.sub_le_mul_norm_rpow (hVU hx)⟩

/-- If `x ∈ U`, `l ≤ f x`, and `g x = 0`, then `f x = l`. -/
theorem apply_eq_of_grad_eq_zero {α τ l : ℝ} {f : E → ℝ} {g : E → E} {U : Set E}
    (h : IsLocalAlphaPLOn α τ l f g U) {x : E} (hx : x ∈ U) (hfx : l ≤ f x) (hgx : g x = 0) :
    f x = l := by
  have hle := h.sub_le_mul_norm_rpow hx
  rw [hgx, norm_zero, Real.zero_rpow (zero_lt_one.trans_le h.one_le_alpha).ne', mul_zero] at hle
  linarith

/-- Specialization at `α = 2` on `Set.univ` with `∀ x, l ≤ f x` yields
`TauCeti.IsPolyakLojasiewicz (1 / (2 * τ)) l f g`. -/
theorem isPolyakLojasiewicz {τ l : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsLocalAlphaPLOn 2 τ l f g univ) (hmin : ∀ x : E, l ≤ f x) :
    TauCeti.IsPolyakLojasiewicz (1 / (2 * τ)) l f g := by
  refine ⟨by have := h.tau_pos; positivity, fun x ↦ ⟨hmin x, ?_⟩⟩
  have hle := h.sub_le_mul_norm_rpow (mem_univ x)
  rw [Real.rpow_two] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one h.tau_pos.le)
  have ht : τ ≠ 0 := h.tau_pos.ne'
  have h1 : 1 / τ * (τ * ‖g x‖ ^ 2) = ‖g x‖ ^ 2 := by field_simp
  have h2 : 2 * (1 / (2 * τ)) * (f x - l) = 1 / τ * (f x - l) := by field_simp
  linarith

end IsLocalAlphaPLOn

/-- Global `TauCeti.IsPolyakLojasiewicz μ fStar f g` gives `IsLocalAlphaPLOn 2 (1 / (2 * μ)) fStar`
on `Set.univ`. -/
theorem IsLocalAlphaPLOn.of_isPolyakLojasiewicz {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    IsLocalAlphaPLOn 2 (1 / (2 * μ)) fStar f g univ := by
  refine ⟨⟨by norm_num, le_rfl⟩, by have := h.pos; positivity, fun x _ ↦ ?_⟩
  rw [Real.rpow_two, one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos two_pos h.pos)]
  linarith [h.two_mul_sub_le_norm_sq x]

/-- Equivalence between `TauCeti.IsPolyakLojasiewicz μ l f g` and
`IsLocalAlphaPLOn 2 (1 / (2 * μ)) l f g Set.univ` when `0 < μ` and `∀ x, l ≤ f x`. -/
theorem isPolyakLojasiewicz_iff_isLocalAlphaPLOn {μ l : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hmin : ∀ x : E, l ≤ f x) :
    TauCeti.IsPolyakLojasiewicz μ l f g ↔
      IsLocalAlphaPLOn 2 (1 / (2 * μ)) l f g univ :=
  ⟨fun h ↦ IsLocalAlphaPLOn.of_isPolyakLojasiewicz h, fun h ↦ by
    have heq : 1 / (2 * (1 / (2 * μ))) = μ := by field_simp [hμ.ne']
    simpa only [heq] using h.isPolyakLojasiewicz hmin⟩

end LocalAlphaPLDefs

section IsolatedLocalMinComponent

variable {E : Type*} [TopologicalSpace E]

/-- An *isolated connected component of local minimizers* `M` of `f : E → ℝ`. -/
def IsIsolatedLocalMinComponent (f : E → ℝ) (M : Set E) : Prop :=
  M.Nonempty ∧ IsConnected M ∧ M ⊆ {x | IsLocalMin f x} ∧
    ∃ U, IsOpen U ∧ M ⊆ U ∧ U ∩ {x | IsLocalMin f x} = M

/-- Defining formula for `PaperLib.Optimization.IsIsolatedLocalMinComponent`. -/
theorem isIsolatedLocalMinComponent_def (f : E → ℝ) (M : Set E) :
    IsIsolatedLocalMinComponent f M =
      (M.Nonempty ∧ IsConnected M ∧ M ⊆ {x | IsLocalMin f x} ∧
        ∃ U, IsOpen U ∧ M ⊆ U ∧ U ∩ {x | IsLocalMin f x} = M) := by rfl

/-- Characterization of `PaperLib.Optimization.IsIsolatedLocalMinComponent`. -/
@[grind =] theorem isIsolatedLocalMinComponent_iff {f : E → ℝ} {M : Set E} :
    IsIsolatedLocalMinComponent f M ↔
      M.Nonempty ∧ IsConnected M ∧ M ⊆ {x | IsLocalMin f x} ∧
        ∃ U, IsOpen U ∧ M ⊆ U ∧ U ∩ {x | IsLocalMin f x} = M := by rfl

namespace IsIsolatedLocalMinComponent

/-- Nonemptiness of `M` extracted from `IsIsolatedLocalMinComponent`. -/
theorem nonempty {f : E → ℝ} {M : Set E} (h : IsIsolatedLocalMinComponent f M) :
    M.Nonempty := by exact h.1

/-- Connectedness of `M` extracted from `IsIsolatedLocalMinComponent`. -/
theorem isConnected {f : E → ℝ} {M : Set E} (h : IsIsolatedLocalMinComponent f M) :
    IsConnected M := by exact h.2.1

/-- Local-minimality inclusion `M ⊆ {x | IsLocalMin f x}`. -/
theorem subset_localMin {f : E → ℝ} {M : Set E} (h : IsIsolatedLocalMinComponent f M) :
    M ⊆ {x | IsLocalMin f x} := by exact h.2.2.1

/-- Isolating open neighborhood `U ⊇ M` satisfying `U ∩ {x | IsLocalMin f x} = M`. -/
theorem exists_isOpen_inter_eq {f : E → ℝ} {M : Set E} (h : IsIsolatedLocalMinComponent f M) :
    ∃ U, IsOpen U ∧ M ⊆ U ∧ U ∩ {x | IsLocalMin f x} = M := by exact h.2.2.2

end IsIsolatedLocalMinComponent

/-- Every continuous function `f : E → ℝ` is constant on any connected set `M` of local
minimizers of `f`. -/
theorem exists_eq_const_of_continuous_of_isConnected_localMin {f : E → ℝ} {M : Set E}
    (hf : Continuous f) (hM : IsConnected M) (hmin : M ⊆ {x | IsLocalMin f x}) :
    ∃ l : ℝ, ∀ y ∈ M, f y = l := by
  obtain ⟨x₀, hx₀⟩ := hM.nonempty
  refine ⟨f x₀, fun y hy ↦ ?_⟩
  by_contra hne
  have hlt : ∀ {a b : E}, a ∈ M → b ∈ M → f a < f b → False := fun {a b} ha hb hab ↦ by
    let U₁ : Set E := {z | f z < f b}
    let U₂ : Set E := interior {z | f b ≤ f z}
    have hsub : M ⊆ U₁ ∪ U₂ := fun z hz ↦ (lt_or_ge (f z) (f b)).elim Or.inl fun hzb ↦
      Or.inr (mem_interior_iff_mem_nhds.2 ((hmin hz).mono fun _ hw ↦ hzb.trans hw))
    obtain ⟨_, _, hz1, hz2⟩ := hM.isPreconnected U₁ U₂ (isOpen_lt hf continuous_const)
      isOpen_interior hsub ⟨a, ha, hab⟩ ⟨b, hb, mem_interior_iff_mem_nhds.2 (hmin hb)⟩
    have h1 : f _ < f b := hz1
    have h2 : f b ≤ f _ := interior_subset hz2
    exact h1.not_ge h2
  exact (lt_or_gt_of_ne hne).elim (hlt hy hx₀) (hlt hx₀ hy)

/-- A continuous function is constant on `M` and strictly exceeds that constant on `W \ M` for
some open `W` with `M ⊆ W ⊆ U`. -/
theorem IsIsolatedLocalMinComponent.exists_isOpen_lt_of_continuous {f : E → ℝ} {M U : Set E}
    (h : IsIsolatedLocalMinComponent f M) (hf : Continuous f) (hU : IsOpen U) (hMU : M ⊆ U)
    (hUeq : U ∩ {x | IsLocalMin f x} = M) :
    ∃ l : ℝ, (∀ y ∈ M, f y = l) ∧
      ∃ W, IsOpen W ∧ M ⊆ W ∧ W ⊆ U ∧ ∀ x ∈ W \ M, l < f x := by
  obtain ⟨l, hl⟩ :=
    exists_eq_const_of_continuous_of_isConnected_localMin hf h.isConnected h.subset_localMin
  let W : Set E := U ∩ interior {z | l ≤ f z}
  refine ⟨l, hl, W, hU.inter isOpen_interior, subset_inter hMU fun y hy ↦
    mem_interior_iff_mem_nhds.2 ((h.subset_localMin hy).mono fun _ hz ↦ (hl y hy).symm.trans_le hz),
    inter_subset_left, fun x ⟨⟨hxU, hxV⟩, hxM⟩ ↦ ?_⟩
  refine lt_of_le_of_ne (interior_subset hxV) fun heq ↦ hxM ?_
  rw [← hUeq]
  exact ⟨hxU, mem_nhds_iff.2 ⟨W, fun _ hz ↦ heq.symm.trans_le (interior_subset hz.2),
    hU.inter isOpen_interior, ⟨hxU, hxV⟩⟩⟩

end IsolatedLocalMinComponent

section LocalAlphaPLGlobal

/-- On a pseudo-metric space, a compact isolated local-minimizer component `M` of a continuous
function `f` admits a tube `metricTube M R ⊆ U` with constant level `l` on `M` and `l < f x` on
`metricTube M R \ M`. -/
theorem IsIsolatedLocalMinComponent.exists_metricTube_lt_of_isCompact {E : Type*}
    [PseudoMetricSpace E] {f : E → ℝ} {M U : Set E} (h : IsIsolatedLocalMinComponent f M)
    (hM_comp : IsCompact M) (hf : Continuous f) (hU : IsOpen U) (hMU : M ⊆ U)
    (hUeq : U ∩ {x | IsLocalMin f x} = M) :
    ∃ l : ℝ, (∀ y ∈ M, f y = l) ∧
      ∃ R > 0, metricTube M R ⊆ U ∧ ∀ x ∈ metricTube M R \ M, l < f x := by
  obtain ⟨l, hl, W, hW_open, hMW, hWU, hWgt⟩ := h.exists_isOpen_lt_of_continuous hf hU hMU hUeq
  obtain ⟨R, hR, hMR⟩ :=
    exists_metricTube_subset_of_isCompact_of_isOpen h.nonempty hM_comp hW_open hMW
  exact ⟨l, hl, R, hR, hMR.trans hWU, fun x ⟨hxR, hxM⟩ ↦ hWgt x ⟨hMR hxR, hxM⟩⟩

section NormedPL

variable {E : Type*} [NormedAddCommGroup E]

/-- **Global local `α`-PŁ property:** `α ∈ [1, 2]`, `0 < τ`, and every isolated connected
component `M` of local minimizers admits `l` and an open `U ⊇ M` with `f = l` on `M` and
`IsLocalAlphaPLOn α τ l f g U`. -/
def IsLocalAlphaPL (α τ : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  α ∈ Icc 1 2 ∧ 0 < τ ∧
    ∀ M : Set E, IsIsolatedLocalMinComponent f M →
      ∃ l : ℝ, ∃ U : Set E, IsOpen U ∧ M ⊆ U ∧ (∀ y ∈ M, f y = l) ∧
        IsLocalAlphaPLOn α τ l f g U

/-- Defining formula for `PaperLib.Optimization.IsLocalAlphaPL`. -/
theorem isLocalAlphaPL_def (α τ : ℝ) (f : E → ℝ) (g : E → E) :
    IsLocalAlphaPL α τ f g =
      (α ∈ Icc 1 2 ∧ 0 < τ ∧
        ∀ M : Set E, IsIsolatedLocalMinComponent f M →
          ∃ l : ℝ, ∃ U : Set E, IsOpen U ∧ M ⊆ U ∧ (∀ y ∈ M, f y = l) ∧
            IsLocalAlphaPLOn α τ l f g U) := by rfl

/-- Characterization of `PaperLib.Optimization.IsLocalAlphaPL`. -/
@[grind =] theorem isLocalAlphaPL_iff {α τ : ℝ} {f : E → ℝ} {g : E → E} :
    IsLocalAlphaPL α τ f g ↔
      α ∈ Icc 1 2 ∧ 0 < τ ∧
        ∀ M : Set E, IsIsolatedLocalMinComponent f M →
          ∃ l : ℝ, ∃ U : Set E, IsOpen U ∧ M ⊆ U ∧ (∀ y ∈ M, f y = l) ∧
            IsLocalAlphaPLOn α τ l f g U := by rfl

namespace IsLocalAlphaPL

/-- Exponent membership `α ∈ [1, 2]` extracted from `IsLocalAlphaPL`. -/
theorem alpha_mem_Icc {α τ : ℝ} {f : E → ℝ} {g : E → E} (h : IsLocalAlphaPL α τ f g) :
    α ∈ Icc 1 2 := by exact h.1

/-- Positivity `0 < τ` extracted from `IsLocalAlphaPL`. -/
theorem tau_pos {α τ : ℝ} {f : E → ℝ} {g : E → E} (h : IsLocalAlphaPL α τ f g) : 0 < τ := by
  exact h.2.1

/-- Extraction of local `α`-PŁ open neighborhood around an isolated component `M`. -/
theorem exists_isLocalAlphaPLOn {α τ : ℝ} {f : E → ℝ} {g : E → E} (h : IsLocalAlphaPL α τ f g)
    {M : Set E} (hM : IsIsolatedLocalMinComponent f M) :
    ∃ l : ℝ, ∃ U : Set E, IsOpen U ∧ M ⊆ U ∧ (∀ y ∈ M, f y = l) ∧
      IsLocalAlphaPLOn α τ l f g U := by exact h.2.2 M hM

/-- Monotonicity of `IsLocalAlphaPL` in `τ ≤ τ'`. -/
theorem mono_tau {α τ τ' : ℝ} {f : E → ℝ} {g : E → E} (h : IsLocalAlphaPL α τ f g)
    (hle : τ ≤ τ') : IsLocalAlphaPL α τ' f g := by
  exact ⟨h.alpha_mem_Icc, h.tau_pos.trans_le hle, fun _ hM ↦
    let ⟨l, U, hU, hMU, hl, hpl⟩ := h.exists_isLocalAlphaPLOn hM
    ⟨l, U, hU, hMU, hl, hpl.mono_tau hle⟩⟩

/-- Tube extraction from `IsLocalAlphaPL` near a compact isolated component `M`. -/
theorem exists_metricTube_of_isCompact {α τ : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsLocalAlphaPL α τ f g) (hf : Continuous f) {M : Set E}
    (hM : IsIsolatedLocalMinComponent f M) (hM_comp : IsCompact M) :
    ∃ l R : ℝ, 0 < R ∧ (∀ y ∈ M, f y = l) ∧
      IsLocalAlphaPLOn α τ l f g (metricTube M R) ∧ ∀ x ∈ metricTube M R \ M, l < f x := by
  obtain ⟨l, U, hU, hMU, hl, hpl⟩ := h.exists_isLocalAlphaPLOn hM
  obtain ⟨U₀, hU₀, hMU₀, hU₀eq⟩ := hM.exists_isOpen_inter_eq
  obtain ⟨l', hl', R, hR, hMR, hgt⟩ :=
    hM.exists_metricTube_lt_of_isCompact hM_comp hf (hU.inter hU₀) (subset_inter hMU hMU₀)
      (by ext x; simp only [mem_inter_iff]; constructor
          · rintro ⟨⟨_, hxU₀⟩, hxloc⟩; rw [← hU₀eq]; exact ⟨hxU₀, hxloc⟩
          · intro hxM; exact ⟨⟨hMU hxM, hMU₀ hxM⟩, hM.subset_localMin hxM⟩)
  obtain ⟨y₀, hy₀⟩ := hM.nonempty
  have hll' : l = l' := (hl y₀ hy₀).symm.trans (hl' y₀ hy₀)
  subst hll'
  exact ⟨l, R, hR, hl, hpl.subset (hMR.trans inter_subset_left), hgt⟩

end IsLocalAlphaPL

/-- Global `TauCeti.IsPolyakLojasiewicz μ fStar f g` together with Fréchet differentiability
implies `IsLocalAlphaPL 2 (1 / (2 * μ)) f g`. -/
theorem IsLocalAlphaPL.of_isPolyakLojasiewicz [InnerProductSpace ℝ E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (h : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hf : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsLocalAlphaPL 2 (1 / (2 * μ)) f g := by
  refine ⟨⟨by norm_num, le_rfl⟩, by have := h.pos; positivity, fun M hM ↦ ?_⟩
  refine ⟨fStar, univ, isOpen_univ, subset_univ _, fun y hy ↦ ?_,
    IsLocalAlphaPLOn.of_isPolyakLojasiewicz h⟩
  have hfd0 := (hM.subset_localMin hy).hasFDerivAt_eq_zero (hf y)
  exact h.apply_eq_of_eq_zero (innerSL_inj.mp (hfd0.trans (map_zero (innerSL ℝ)).symm))

end NormedPL

end LocalAlphaPLGlobal

/-! ### Rebjock–Boumal Hölder error bound -/

section RebjockBoumal

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma rpow_sub_le_mul_norm_of_isLocalAlphaPLOn {α τ l : ℝ} {f : E → ℝ} {g : E → E}
    {U : Set E} (hα : α ∈ Ioc 1 2) (hpl : IsLocalAlphaPLOn α τ l f g U) {z : E} (hz : z ∈ U)
    (hzl : l < f z) :
    ENNReal.ofReal ((f z - l) ^ (1 / α)) ≤ ENNReal.ofReal (τ ^ (1 / α)) * ‖innerSL ℝ (g z)‖ₑ := by
  have hα_pos : 0 < α := zero_lt_one.trans hα.1
  have hrpow := Real.rpow_le_rpow (sub_pos.2 hzl).le (hpl.sub_le_mul_norm_rpow hz)
    (one_div_nonneg.2 hα_pos.le)
  rw [Real.mul_rpow hpl.tau_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hα_pos.ne', Real.rpow_one] at hrpow
  rw [← ofReal_norm, innerSL_apply_norm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hpl.tau_pos.le _)]
  exact ENNReal.ofReal_le_ofReal hrpow

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Sublevel Rebjock–Boumal Hölder error bound** via
`TauCeti.nonempty_and_infDist_le_of_lojasiewicz`. -/
theorem nonempty_and_infDist_le_of_isLocalAlphaPLOn_sublevel {α τ l η : ℝ} {f : E → ℝ}
    {g : E → E} {U : Set E} (hα : α ∈ Ioc 1 2) (hpl : IsLocalAlphaPLOn α τ l f g U)
    (hf_lsc : LowerSemicontinuous f) (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hη : 0 < η) (hsub : {z : E | l < f z ∧ f z < l + η} ⊆ U) (hex : ∃ x₀, f x₀ < l + η) :
    {z : E | f z ≤ l}.Nonempty ∧
      ∀ x, f x < l + η →
        Metric.infDist x {z : E | f z ≤ l} ≤
          (α / (α - 1)) * τ ^ (1 / α) * max (f x - l) 0 ^ ((α - 1) / α) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.2 hα.1
  have hθ : (1 / α : ℝ) ∈ Ico 0 1 := ⟨by positivity, (div_lt_one hα_pos).2 hα.1⟩
  obtain ⟨hne, hbd⟩ := TauCeti.nonempty_and_infDist_le_of_lojasiewicz hf_lsc hη
    (Real.rpow_pos_of_pos hpl.tau_pos _) hθ (fun z h1 h2 ↦ by
      rw [(hdiff z (hsub ⟨h1, h2⟩)).descendingSlope_eq]
      exact rpow_sub_le_mul_norm_of_isLocalAlphaPLOn hα hpl (hsub ⟨h1, h2⟩) h1) hex
  have h1θ : (1 : ℝ) - 1 / α = (α - 1) / α := by field_simp [hα_pos.ne']
  have hcoef : τ ^ (1 / α) / (1 - 1 / α) = (α / (α - 1)) * τ ^ (1 / α) := by
    rw [h1θ]; field_simp [hα_pos.ne', hα1.ne']
  exact ⟨hne, fun x hx ↦ by simpa only [← hcoef, ← h1θ] using hbd x hx⟩

/-- **Closed-ball localized Rebjock–Boumal Hölder error bound** via Ekeland's variational
principle on `Metric.closedBall x r`. -/
theorem nonempty_and_infDist_le_of_isLocalAlphaPLOn_closedBall {α τ l r : ℝ} {f : E → ℝ}
    {g : E → E} {x : E} (hα : α ∈ Ioc 1 2)
    (hpl : IsLocalAlphaPLOn α τ l f g (Metric.ball x r))
    (hf_cont : ContinuousOn f (Metric.closedBall x r))
    (hdiff : ∀ z ∈ Metric.ball x r, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hfx : l ≤ f x)
    (hr : (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α) < r) :
    {z ∈ Metric.ball x r | f z ≤ l}.Nonempty ∧
      Metric.infDist x {z ∈ Metric.ball x r | f z ≤ l} ≤
        (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.2 hα.1
  set Rbd := (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α)
  have hRbd_nn : 0 ≤ Rbd := mul_nonneg (mul_nonneg (div_nonneg hα_pos.le hα1.le)
    (Real.rpow_nonneg hpl.tau_pos.le _)) (Real.rpow_nonneg (sub_nonneg.2 hfx) _)
  have hr_pos : 0 < r := hRbd_nn.trans_lt hr
  rcases hfx.eq_or_lt with heq | hgt
  · have hx_mem : x ∈ {z ∈ Metric.ball x r | f z ≤ l} := ⟨Metric.mem_ball_self hr_pos, heq.ge⟩
    exact ⟨⟨x, hx_mem⟩, by rw [Metric.infDist_zero_of_mem hx_mem]; exact hRbd_nn⟩
  · have hθ : (1 / α : ℝ) ∈ Ico 0 1 := ⟨by positivity, (div_lt_one hα_pos).2 hα.1⟩
    have h1θ : (1 : ℝ) - 1 / α = (α - 1) / α := by field_simp [hα_pos.ne']
    have hcoef : τ ^ (1 / α) / (1 - 1 / α) = (α / (α - 1)) * τ ^ (1 / α) := by
      rw [h1θ]; field_simp [hα_pos.ne', hα1.ne']
    let ψ := TauCeti.lojasiewiczProfile (τ ^ (1 / α)) (1 / α)
    have hψ := TauCeti.isDesingularizingOn_lojasiewiczProfile (by linarith [sub_pos.2 hgt] :
      0 < (f x - l) + 1) (Real.rpow_pos_of_pos hpl.tau_pos (1 / α)) hθ
    have hψ_fx : ψ (f x - l) = Rbd := by
      dsimp only [ψ]
      rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ.2 (sub_pos.2 hgt).le, hcoef, h1θ]
    let r₁ : ℝ := (f x - l) + 1 / 2
    have hr₁_gt : f x - l < r₁ := by dsimp [r₁]; linarith
    have hr₁_lt : r₁ < (f x - l) + 1 := by dsimp [r₁]; linarith
    have hr₁_pos : 0 < r₁ := (sub_pos.2 hgt).trans hr₁_gt
    let X := Metric.closedBall x r
    let F : ℝ → ℝ := fun s ↦ ψ (min (max (s - l) 0) r₁)
    let Φ : X → ℝ := fun z ↦ F (f z.1)
    have hclamp : ∀ s : ℝ, min (max (s - l) 0) r₁ ∈ Icc 0 r₁ :=
      fun _ ↦ ⟨le_min (le_max_right _ _) hr₁_pos.le, min_le_right _ _⟩
    have hΦ_cont : Continuous Φ :=
      ((hψ.continuousOn.mono (Icc_subset_Ico_right hr₁_lt)).comp_continuous
        (((continuous_id.sub continuous_const).max continuous_const).min continuous_const)
        hclamp).comp (continuousOn_iff_continuous_domRestrict.1 hf_cont)
    have hΦ_bdd : BddBelow (range Φ) := ⟨0, by
      rintro _ ⟨z, rfl⟩; exact hψ.nonneg (Icc_subset_Ico_right hr₁_lt (hclamp (f z.1)))⟩
    have hx₀ : x ∈ X := Metric.mem_closedBall_self hr_pos.le
    have hstep : ∀ γ ∈ Ioo (Rbd / r) 1,
        ∃ y ∈ {z ∈ Metric.ball x r | f z ≤ l}, γ * dist y x ≤ Rbd := fun γ hγ ↦ by
      have hγ_pos : 0 < γ := (div_nonneg hRbd_nn hr_pos.le).trans_lt hγ.1
      obtain ⟨y, hy_le, hy_min⟩ :=
        @LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist X _
          isClosed_closedBall.completeSpace_coe Φ hΦ_cont.lowerSemicontinuous hΦ_bdd γ hγ_pos
          ⟨x, hx₀⟩
      have hΦx₀ : Φ ⟨x, hx₀⟩ = Rbd := by
        simp only [Φ, F, max_eq_left (sub_pos.2 hgt).le, min_eq_left hr₁_gt.le, hψ_fx]
      have hΦy_nn : 0 ≤ Φ y := hψ.nonneg (Icc_subset_Ico_right hr₁_lt (hclamp (f y.1)))
      have hy_dist : γ * dist y.1 x ≤ Rbd := by
        have h1 : γ * dist y (⟨x, hx₀⟩ : X) ≤ Rbd := by linarith
        simpa [Subtype.dist_eq] using h1
      have hy_ball : y.1 ∈ Metric.ball x r := by
        rw [Metric.mem_ball]
        have hdiv : dist y.1 x ≤ Rbd / γ := (le_div_iff₀ hγ_pos).2 (by linarith [hy_dist])
        have hlt : Rbd / γ < r := (div_lt_iff₀ hγ_pos).2 (by
          have := mul_lt_mul_of_pos_right hγ.1 hr_pos
          rwa [div_mul_cancel₀ _ hr_pos.ne', mul_comm] at this)
        exact hdiv.trans_lt hlt
      have hy_f : f y.1 ≤ l := by
        by_contra! hy_gt
        have hy_pos : 0 < f y.1 - l := sub_pos.2 hy_gt
        have hΦy_le : Φ y ≤ ψ (f x - l) := by
          linarith [hy_le, hΦx₀, hψ_fx,
            mul_nonneg hγ_pos.le (dist_nonneg (x := y) (y := ⟨x, hx₀⟩))]
        have hΦy_lt : Φ y < ψ r₁ :=
          hΦy_le.trans_lt (hψ.strictMonoOn ⟨(sub_pos.2 hgt).le, by linarith⟩
            ⟨hr₁_pos.le, hr₁_lt⟩ hr₁_gt)
        have hy_lt_r₁ : f y.1 - l < r₁ := by
          by_contra! hge
          exact hΦy_lt.ne (by simp only [Φ, F, max_eq_left hy_pos.le, min_eq_right hge])
        have hslope_Φ : TauCeti.descendingSlope (fun z : X ↦ (Φ z : EReal)) y ≤
            ENNReal.ofReal γ := TauCeti.descendingSlope_le_of_eventually_le <| by
          filter_upwards [self_mem_nhdsWithin] with z hzy
          rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
            ← ENNReal.ofReal_mul hγ_pos.le, dist_comm y z]
          exact ENNReal.ofReal_le_ofReal (by linarith [hy_min z hzy])
        have hcomp_slope : TauCeti.descendingSlope (fun z : X ↦ (Φ z : EReal)) y =
            TauCeti.descendingSlope (fun w : E ↦ (F (f w) : EReal)) y.1 :=
          Isometry.descendingSlope_comp (Isometry.of_dist_eq fun _ _ ↦ rfl)
            (fun w : E ↦ (F (f w) : EReal)) y
            (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy_ball)
              fun w hw ↦ ⟨⟨w, Metric.ball_subset_closedBall hw⟩, rfl⟩)
        have hopen_f : {w : E | l < f w} ∈ 𝓝 y.1 :=
          ((hf_cont.mono Metric.ball_subset_closedBall).continuousAt
            (Metric.isOpen_ball.mem_nhds hy_ball)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hy_gt)
        have hchain : ENNReal.ofReal (deriv ψ (f y.1 - l)) *
            TauCeti.descendingSlope (fun w : E ↦ (f w : EReal)) y.1 ≤
              TauCeti.descendingSlope (fun w : E ↦ (F (f w) : EReal)) y.1 := by
          rw [TauCeti.descendingSlope_coe, TauCeti.descendingSlope_coe,
            ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
          refine limsup_le_limsup ?_
          filter_upwards [nhdsWithin_le_nhds hopen_f] with w (hw : l < f w)
          rw [← mul_div_assoc]
          refine ENNReal.div_le_div_right ?_ _
          have hd_pos : 0 < deriv ψ (f y.1 - l) := hψ.deriv_pos ⟨hy_pos, hy_lt_r₁.trans hr₁_lt⟩
          rw [← ENNReal.ofReal_mul hd_pos.le]
          rcases le_or_gt (f w) (f y.1) with hwy | hyw
          · have hw_pos : 0 < f w - l := sub_pos.2 hw
            have htan := hψ.mul_sub_le_sub hw_pos.le (sub_le_sub_right hwy l)
              (hy_lt_r₁.trans hr₁_lt) hy_pos
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show F (f y.1) = ψ (f y.1 - l) by
              simp only [F, max_eq_left hy_pos.le, min_eq_left hy_lt_r₁.le],
              show F (f w) = ψ (f w - l) by
              simp only [F, max_eq_left hw_pos.le,
                min_eq_left ((sub_le_sub_right hwy l).trans_lt hy_lt_r₁).le]]
            linarith
          · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd_pos.le (by linarith))]
            exact bot_le
        have hkl_y : 1 ≤ ENNReal.ofReal (deriv ψ (f y.1 - l)) *
            TauCeti.descendingSlope (fun w : E ↦ (f w : EReal)) y.1 := by
          rw [(hdiff y.1 hy_ball).descendingSlope_eq, TauCeti.deriv_lojasiewiczProfile hθ.2 hy_pos]
          have hmul := mul_le_mul_of_nonneg_left
            (rpow_sub_le_mul_norm_of_isLocalAlphaPLOn hα hpl hy_ball hy_gt)
            (bot_le : 0 ≤ ENNReal.ofReal ((f y.1 - l) ^ (-(1 / α))))
          have hcancel : ENNReal.ofReal ((f y.1 - l) ^ (-(1 / α))) *
              ENNReal.ofReal ((f y.1 - l) ^ (1 / α)) = 1 := by
            rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hy_pos _).le,
              ← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
          rwa [hcancel, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hy_pos _).le,
            mul_comm ((f y.1 - l) ^ (-(1 / α))) (τ ^ (1 / α))] at hmul
        have hγ_ge : 1 ≤ γ := by
          have h1 := (hkl_y.trans hchain).trans (hcomp_slope ▸ hslope_Φ)
          rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hγ_pos.le] at h1
        exact hγ.2.not_ge hγ_ge
      exact ⟨y.1, ⟨hy_ball, hy_f⟩, hy_dist⟩
    obtain ⟨y₀, hy₀, -⟩ := hstep ((Rbd / r + 1) / 2)
      ⟨by linarith [(div_lt_one hr_pos).2 hr], by linarith [(div_lt_one hr_pos).2 hr]⟩
    refine ⟨⟨y₀, hy₀⟩, le_of_tendsto (((continuous_id.mul continuous_const).tendsto' 1 _
      (one_mul _)).mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ((div_lt_one hr_pos).2 hr)] with γ hγ
    obtain ⟨y, hy, hydist⟩ := hstep γ hγ
    calc γ * Metric.infDist x {z ∈ Metric.ball x r | f z ≤ l}
        ≤ γ * dist x y := mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy)
          ((div_nonneg hRbd_nn hr_pos.le).trans hγ.1.le)
      _ = γ * dist y x := by rw [dist_comm]
      _ ≤ Rbd := hydist

/-- **Rebjock–Boumal Hölder error bound on a metric tube:** under `IsLocalAlphaPLOn α τ l f g` on
`metricTube M R` (`α ∈ (1, 2]`) and `l < f` on `metricTube M R \ M`, any `x ∈ metricTube M (R / 2)`
with `l ≤ f x` and `(α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α) < R / 2` satisfies
`Metric.infDist x M ≤ (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α)`. -/
theorem rpow_infDist_le_of_isLocalAlphaPLOn {α τ l R : ℝ} {f : E → ℝ} {g : E → E} {M : Set E}
    {x : E} (hα : α ∈ Ioc 1 2) (hpl : IsLocalAlphaPLOn α τ l f g (metricTube M R))
    (hf_cont : ContinuousOn f (metricTube M R))
    (hdiff : ∀ z ∈ metricTube M R, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hmin : ∀ z ∈ metricTube M R \ M, l < f z)
    (hx_tube : Metric.infDist x M ≤ R / 2) (hfx : l ≤ f x)
    (hsub : (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α) < R / 2) :
    Metric.infDist x M ≤ (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α) := by
  set Rbd := (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α)
  set r := (Rbd + R / 2) / 2
  have hball_sub : Metric.closedBall x r ⊆ metricTube M R := fun z hz ↦ by
    rw [mem_metricTube_iff]; rw [Metric.mem_closedBall] at hz
    exact (Metric.infDist_le_infDist_add_dist (x := z) (y := x) (s := M)).trans
      (by linarith [show r < R / 2 by dsimp [r]; linarith])
  have hopen_sub : Metric.ball x r ⊆ metricTube M R := Metric.ball_subset_closedBall.trans hball_sub
  obtain ⟨hne, hbd⟩ := nonempty_and_infDist_le_of_isLocalAlphaPLOn_closedBall hα
    (hpl.subset hopen_sub) (hf_cont.mono hball_sub) (fun z hz ↦ hdiff z (hopen_sub hz)) hfx
    (by dsimp [r]; linarith)
  have hS_sub : {z ∈ Metric.ball x r | f z ≤ l} ⊆ M := fun z ⟨hz1, hz2⟩ ↦
    by_contra fun hzM ↦ (hmin z ⟨hopen_sub hz1, hzM⟩).not_ge hz2
  exact (Metric.infDist_le_infDist_of_subset hS_sub hne).trans hbd

/-- **Hölder growth lower bound** equivalent to `rpow_infDist_le_of_isLocalAlphaPLOn`. -/
theorem mul_rpow_infDist_le_of_isLocalAlphaPLOn {α τ l R : ℝ} {f : E → ℝ} {g : E → E} {M : Set E}
    {x : E} (hα : α ∈ Ioc 1 2) (hpl : IsLocalAlphaPLOn α τ l f g (metricTube M R))
    (hf_cont : ContinuousOn f (metricTube M R))
    (hdiff : ∀ z ∈ metricTube M R, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hmin : ∀ z ∈ metricTube M R \ M, l < f z)
    (hx_tube : Metric.infDist x M ≤ R / 2) (hfx : l ≤ f x)
    (hsub : (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α) < R / 2) :
    ((α - 1) / α) ^ (α / (α - 1)) * τ ^ (-1 / (α - 1)) *
        Metric.infDist x M ^ (α / (α - 1)) ≤ f x - l := by
  have hα_pos : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.2 hα.1
  have hrpow := Real.rpow_le_rpow Metric.infDist_nonneg
    (rpow_infDist_le_of_isLocalAlphaPLOn hα hpl hf_cont hdiff hmin hx_tube hfx hsub)
    (div_pos hα_pos hα1).le
  rw [Real.mul_rpow (mul_nonneg (div_nonneg hα_pos.le hα1.le) (Real.rpow_nonneg hpl.tau_pos.le _))
    (Real.rpow_nonneg (sub_nonneg.2 hfx) _),
    Real.mul_rpow (div_nonneg hα_pos.le hα1.le) (Real.rpow_nonneg hpl.tau_pos.le _),
    ← Real.rpow_mul hpl.tau_pos.le, ← Real.rpow_mul (sub_nonneg.2 hfx),
    show 1 / α * (α / (α - 1)) = 1 / (α - 1) by field_simp [hα_pos.ne', hα1.ne'],
    show (α - 1) / α * (α / (α - 1)) = 1 by field_simp [hα_pos.ne', hα1.ne'], Real.rpow_one]
    at hrpow
  have hc1 := Real.rpow_pos_of_pos (div_pos hα1 hα_pos) (α / (α - 1))
  have hc2 := Real.rpow_pos_of_pos hpl.tau_pos (-1 / (α - 1))
  have hmul := mul_le_mul_of_nonneg_left hrpow (mul_pos hc1 hc2).le
  have hinv1 : ((α - 1) / α) ^ (α / (α - 1)) * (α / (α - 1)) ^ (α / (α - 1)) = 1 := by
    rw [← Real.mul_rpow (div_pos hα1 hα_pos).le (div_pos hα_pos hα1).le,
      show (α - 1) / α * (α / (α - 1)) = 1 by field_simp [hα1.ne', hα_pos.ne'], Real.one_rpow]
  have hinv2 : τ ^ (-1 / (α - 1)) * τ ^ (1 / (α - 1)) = 1 := by
    rw [← Real.rpow_add hpl.tau_pos, show -1 / (α - 1) + 1 / (α - 1) = 0 by ring, Real.rpow_zero]
  refine hmul.trans_eq ?_
  calc _ = (((α - 1) / α) ^ (α / (α - 1)) * (α / (α - 1)) ^ (α / (α - 1))) *
          (τ ^ (-1 / (α - 1)) * τ ^ (1 / (α - 1))) * (f x - l) := by ring
    _ = f x - l := by rw [hinv1, hinv2]; ring

/-- Component-level Rebjock–Boumal Hölder error bound under `IsLocalAlphaPL` and `IsLocallySmooth`
near a compact isolated component `M`. -/
theorem rpow_infDist_le_of_isLocalAlphaPL {α τ : ℝ} {f : E → ℝ} {g : E → E}
    (hα : 1 < α) (hpl : IsLocalAlphaPL α τ f g) (hsmooth : IsLocallySmooth f g)
    {M : Set E} (hM : IsIsolatedLocalMinComponent f M) (hM_comp : IsCompact M) :
    ∃ l R : ℝ, 0 < R ∧ (∀ y ∈ M, f y = l) ∧
      ∀ x, Metric.infDist x M ≤ R / 2 →
        (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α) < R / 2 →
        Metric.infDist x M ≤ (α / (α - 1)) * τ ^ (1 / α) * (f x - l) ^ ((α - 1) / α) := by
  obtain ⟨l, R, hR, hl, hplM, hmin⟩ :=
    hpl.exists_metricTube_of_isCompact hsmooth.continuous hM hM_comp
  refine ⟨l, R, hR, hl, fun x hx_tube hsub ↦ ?_⟩
  have hfx : l ≤ f x := by
    by_cases hxM : x ∈ M
    · rw [hl x hxM]
    · exact (hmin x ⟨hx_tube.trans (by linarith), hxM⟩).le
  exact rpow_infDist_le_of_isLocalAlphaPLOn ⟨hα, hplM.alpha_le_two⟩ hplM
    hsmooth.continuous.continuousOn (fun z _ ↦ hsmooth.hasFDerivAt z) hmin hx_tube hfx hsub

end RebjockBoumal

/-! ### Scalar Young and polynomial inequalities -/

section ScalarInequalities

/-- **Young envelope bound** for `α ∈ [1, 2)`: for `0 ≤ x` and `0 ≤ c`,
`c * x - x ^ (2 / α) ≤ (α / 2) ^ (α / (2 - α)) * (1 - α / 2) * c ^ (2 / (2 - α))`. -/
theorem mul_sub_rpow_two_div_alpha_le {α x c : ℝ} (hα : α ∈ Ico 1 2) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    c * x - x ^ (2 / α) ≤
      (α / 2) ^ (α / (2 - α)) * (1 - α / 2) * c ^ (2 / (2 - α)) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
  have h2α : 0 < 2 - α := sub_pos.2 hα.2
  let p : ℝ := 2 / α
  let q : ℝ := 2 / (2 - α)
  have hp_gt : 1 < p := (one_lt_div hα_pos).2 hα.2
  have hp_nn : 0 ≤ p := zero_le_one.trans hp_gt.le
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.2 ⟨hp_gt, by dsimp [p, q]; field_simp; ring⟩
  let a : ℝ := p ^ (1 / p) * x
  let b : ℝ := (α / 2) ^ (α / 2) * c
  have ha_nn : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hp_nn (1 / p)) hx
  have hb_nn : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (by positivity) (α / 2)) hc
  have hy := Real.young_inequality_of_nonneg ha_nn hb_nn hpq
  have hab : a * b = c * x := by
    have hmul : p ^ (1 / p) * (α / 2) ^ (α / 2) = 1 := by
      rw [show (1 / p : ℝ) = α / 2 by dsimp [p]; field_simp,
        ← Real.mul_rpow hp_nn (by positivity), show p * (α / 2) = 1 by dsimp [p]; field_simp,
        Real.one_rpow]
    calc a * b = (p ^ (1 / p) * (α / 2) ^ (α / 2)) * (c * x) := by dsimp [a, b]; ring
      _ = c * x := by rw [hmul, one_mul]
  have hap : a ^ p / p = x ^ (2 / α) := by
    dsimp [a]
    rw [Real.mul_rpow (Real.rpow_nonneg hp_nn _) hx, ← Real.rpow_mul hp_nn,
      one_div_mul_cancel hpq.ne_zero, Real.rpow_one, mul_div_cancel_left₀ _ hpq.ne_zero]
  have hbq : b ^ q / q = (α / 2) ^ (α / (2 - α)) * (1 - α / 2) * c ^ (2 / (2 - α)) := by
    dsimp [b]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hc,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ α / 2),
      show α / 2 * q = α / (2 - α) by dsimp [q]; field_simp, div_eq_mul_inv,
      show (q : ℝ)⁻¹ = 1 - α / 2 by dsimp [q]; field_simp]
    ring
  rw [hab, hap, hbq] at hy; linarith

/-- Equality attainment in `mul_sub_rpow_two_div_alpha_le` at `x = (α * c / 2) ^ (α / (2 - α))`.
-/
theorem exists_mul_sub_rpow_two_div_alpha_eq {α c : ℝ} (hα : α ∈ Ico 1 2) (hc : 0 ≤ c) :
    ∃ x ≥ 0, c * x - x ^ (2 / α) =
      (α / 2) ^ (α / (2 - α)) * (1 - α / 2) * c ^ (2 / (2 - α)) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
  have h2α : 0 < 2 - α := sub_pos.2 hα.2
  refine ⟨(α * c / 2) ^ (α / (2 - α)), Real.rpow_nonneg (by positivity) _, ?_⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [Real.zero_rpow (div_pos hα_pos h2α).ne',
      Real.zero_rpow (div_pos two_pos hα_pos).ne', Real.zero_rpow (div_pos two_pos h2α).ne']
  · have hx_split : (α * c / 2) ^ (α / (2 - α)) =
        (α / 2) ^ (α / (2 - α)) * c ^ (α / (2 - α)) := by
      rw [show α * c / 2 = (α / 2) * c by ring, Real.mul_rpow (by positivity) hc]
    have hcx : c * (α * c / 2) ^ (α / (2 - α)) =
        (α / 2) ^ (α / (2 - α)) * c ^ (2 / (2 - α)) := by
      rw [hx_split, mul_left_comm, show c * c ^ (α / (2 - α)) = c ^ (1 : ℝ) * c ^ (α / (2 - α))
        by rw [Real.rpow_one], ← Real.rpow_add hc_pos,
        show (1 : ℝ) + α / (2 - α) = 2 / (2 - α) by field_simp; ring]
    have hxp : ((α * c / 2) ^ (α / (2 - α))) ^ (2 / α) =
        (α / 2) ^ (2 / (2 - α)) * c ^ (2 / (2 - α)) := by
      rw [← Real.rpow_mul (by positivity),
        show α / (2 - α) * (2 / α) = 2 / (2 - α) by field_simp [hα_pos.ne', h2α.ne'],
        show α * c / 2 = (α / 2) * c by ring, Real.mul_rpow (by positivity) hc]
    have hpow : (α / 2) ^ (2 / (2 - α)) = (α / 2) ^ (α / (2 - α)) * (α / 2) := by
      rw [show (2 / (2 - α) : ℝ) = α / (2 - α) + 1 by field_simp [h2α.ne']; ring,
        Real.rpow_add (by positivity), Real.rpow_one]
    rw [hcx, hxp, hpow]; ring

/-- **Polynomial-rpow upper bound:** for `1 ≤ α < 2`, `0 < A₀`, `0 < A₁`, and `0 ≤ B`,
`A₀ * B - A₁ * B ^ (2 / α) + A₂ ≤
  A₂ + (α / 2) ^ (α / (2 - α)) * ((2 - α) / 2) * A₀ ^ (2 / (2 - α)) * A₁ ^ (-α / (2 - α))`. -/
theorem max_poly_rpow_le {α A₀ A₁ A₂ B : ℝ} (hα : α ∈ Ico 1 2) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hB : 0 ≤ B) :
    A₀ * B - A₁ * B ^ (2 / α) + A₂ ≤
      A₂ + (α / 2) ^ (α / (2 - α)) * ((2 - α) / 2) *
        A₀ ^ (2 / (2 - α)) * A₁ ^ (-α / (2 - α)) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
  have h2α : 0 < 2 - α := sub_pos.2 hα.2
  have hy := mul_sub_rpow_two_div_alpha_le hα
    (mul_nonneg (Real.rpow_nonneg hA₁.le (α / 2)) hB)
    (mul_nonneg hA₀.le (Real.rpow_nonneg hA₁.le (-(α / 2))))
  have hcx : A₀ * A₁ ^ (-(α / 2)) * (A₁ ^ (α / 2) * B) = A₀ * B := by
    rw [show A₀ * A₁ ^ (-(α / 2)) * (A₁ ^ (α / 2) * B) =
      A₀ * (A₁ ^ (-(α / 2)) * A₁ ^ (α / 2)) * B by ring,
      ← Real.rpow_add hA₁, neg_add_cancel, Real.rpow_zero, mul_one]
  have hxp : (A₁ ^ (α / 2) * B) ^ (2 / α) = A₁ * B ^ (2 / α) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA₁.le _) hB, ← Real.rpow_mul hA₁.le,
      show α / 2 * (2 / α) = 1 by field_simp [hα_pos.ne'], Real.rpow_one]
  have hcp : (A₀ * A₁ ^ (-(α / 2))) ^ (2 / (2 - α)) =
      A₀ ^ (2 / (2 - α)) * A₁ ^ (-α / (2 - α)) := by
    rw [Real.mul_rpow hA₀.le (Real.rpow_nonneg hA₁.le _), ← Real.rpow_mul hA₁.le,
      show -(α / 2) * (2 / (2 - α)) = -α / (2 - α) by field_simp [h2α.ne']]
  rw [hcx, hxp, hcp, show (1 - α / 2 : ℝ) = (2 - α) / 2 by ring] at hy
  linarith

/-- **Threshold nonpositivity for polynomial-rpow expressions:** for `1 ≤ α < 2`, `0 < A₀`,
`0 < A₁`, and `max (A₂ / A₀) ((2 * A₀ / A₁) ^ (α / (2 - α))) ≤ B`,
`A₀ * B - A₁ * B ^ (2 / α) + A₂ ≤ 0`. -/
theorem max_poly_rpow_nonpos {α A₀ A₁ A₂ B : ℝ} (hα : α ∈ Ico 1 2) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hB : max (A₂ / A₀) ((2 * A₀ / A₁) ^ (α / (2 - α))) ≤ B) :
    A₀ * B - A₁ * B ^ (2 / α) + A₂ ≤ 0 := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
  have h2α : 0 < 2 - α := sub_pos.2 hα.2
  have hB1 : A₂ / A₀ ≤ B := (le_max_left _ _).trans hB
  have hB2 : (2 * A₀ / A₁) ^ (α / (2 - α)) ≤ B := (le_max_right _ _).trans hB
  have hB_pos : 0 < B :=
    (Real.rpow_pos_of_pos (div_pos (mul_pos two_pos hA₀) hA₁) _).trans_le hB2
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hB2 (div_pos h2α hα_pos).le
  rw [← Real.rpow_mul (by positivity),
    show α / (2 - α) * ((2 - α) / α) = 1 by field_simp [hα_pos.ne', h2α.ne'], Real.rpow_one]
    at hpow
  have hB_split : B ^ (2 / α) = B * B ^ ((2 - α) / α) := by
    rw [show B * B ^ ((2 - α) / α) = B ^ (1 : ℝ) * B ^ ((2 - α) / α) by rw [Real.rpow_one],
      ← Real.rpow_add hB_pos, show (1 : ℝ) + (2 - α) / α = 2 / α by field_simp [hα_pos.ne']; ring]
  have hA1 : 2 * A₀ * B ≤ A₁ * B ^ (2 / α) := by
    rw [hB_split, show 2 * A₀ * B = A₁ * (B * (2 * A₀ / A₁)) by field_simp [hA₁.ne']]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hB_pos.le) hA₁.le
  have hA2 : A₂ ≤ A₀ * B := (div_le_iff₀ hA₀).1 hB1 |>.trans_eq (mul_comm B A₀)
  linarith

/-- **Discrete power difference bound:** for `0 < γ` and `k : ℕ`,
`((k : ℝ) + 2) ^ γ - ((k : ℝ) + 1) ^ γ ≤ max γ (γ * 2 ^ (γ - 1)) * ((k : ℝ) + 1) ^ (γ - 1)`. -/
theorem rpow_succ_sub_le {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    ((k : ℝ) + 2) ^ γ - ((k : ℝ) + 1) ^ γ ≤
      max γ (γ * 2 ^ (γ - 1)) * ((k : ℝ) + 1) ^ (γ - 1) := by
  let a : ℝ := (k : ℝ) + 1
  let b : ℝ := (k : ℝ) + 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
    (fun t ↦ γ * t ^ (γ - 1)) hab
    (fun t ht ↦ (Real.continuousAt_rpow_const t γ
      (Or.inl (ha_pos.trans_le ht.1).ne')).continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans ht.1).ne'))
  rw [show b - a = 1 by dsimp [a, b]; ring, div_one] at heq
  rw [← heq]
  rcases le_total γ 1 with hγ1 | hγ1
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha_pos hc.1.le
      (sub_nonpos.2 hγ1)) hγ.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg ha_pos.le _))
  · have h2a : b ≤ 2 * a := by dsimp [a, b]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc_le := Real.rpow_le_rpow (ha_pos.trans hc.1).le (hc.2.le.trans h2a) (sub_nonneg.2 hγ1)
    rw [Real.mul_rpow zero_le_two ha_pos.le] at hc_le
    exact (by have := mul_le_mul_of_nonneg_left hc_le hγ.le; linarith :
      γ * c ^ (γ - 1) ≤ (γ * 2 ^ (γ - 1)) * a ^ (γ - 1)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha_pos.le _))

end ScalarInequalities

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gradient of `x ↦ ‖x‖ ^ p` for `p > 2`:
`HasFDerivAt (fun y ↦ ‖y‖ ^ p) (innerSL ℝ ((p * ‖x‖ ^ (p - 2)) • x)) x`. -/
theorem hasFDerivAt_norm_rpow_of_two_lt {p : ℝ} (hp : 2 < p) (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ p) (innerSL ℝ ((p * ‖x‖ ^ (p - 2)) • x)) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, Real.zero_rpow (sub_pos.2 hp).ne', mul_zero, zero_smul, map_zero,
      hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, norm_zero, Real.zero_rpow (zero_lt_two.trans hp).ne', sub_zero,
      zero_apply]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    have hlim : Tendsto (fun h : E ↦ ‖h‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have h0 : ‖(0 : E)‖ ^ (p - 1) = 0 := by simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      simpa only [h0] using
        (continuous_norm.rpow_const (fun _ ↦ Or.inr (by linarith : 0 ≤ p - 1))).tendsto (0 : E)
    filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    calc ‖h‖ ^ p = ‖h‖ ^ (p - 1) * ‖h‖ := by
          rcases eq_or_ne h 0 with rfl | hh0
          · simp [Real.zero_rpow (zero_lt_two.trans hp).ne']
          · rw [← Real.rpow_add_one (norm_pos_iff.2 hh0).ne', sub_add_cancel]
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hcomp := (Real.hasDerivAt_rpow_const (p := p / 2)
      (Or.inl (sq_pos_of_pos hnx).ne')).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hfn : ((fun t : ℝ ↦ t ^ (p / 2)) ∘ fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ‖y‖ ^ p := by
      ext y; simp only [Function.comp_apply, ← Real.rpow_natCast ‖y‖ 2,
        ← Real.rpow_mul (norm_nonneg y)]
      congr 1; ring
    rw [hfn] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    have hpow : (‖x‖ ^ 2) ^ (p / 2 - 1) = ‖x‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]; congr 1; ring
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, two_smul,
      add_apply, innerSL_apply_apply, real_inner_smul_left, hpow]
    ring

private lemma rpow_sub_rpow_mul_le {q a b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hba : b ≤ a) :
    (a ^ q - b ^ q) * b ≤ q * a ^ q * (a - b) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [mul_zero]; exact mul_nonneg (mul_nonneg hq.le (Real.rpow_nonneg hba _)) (by linarith)
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · have ha_pos : 0 < a := hb_pos.trans hlt
      obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
        (fun t ↦ q * t ^ (q - 1)) hlt
        (fun t ht ↦ (Real.continuousAt_rpow_const t q
          (Or.inl (hb_pos.trans_le ht.1).ne')).continuousWithinAt)
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hb_pos.trans ht.1).ne'))
      have hdiff : a ^ q - b ^ q = q * c ^ (q - 1) * (a - b) := by
        have := (eq_div_iff (sub_pos.2 hlt).ne').1 heq; linarith
      rw [hdiff, show q * c ^ (q - 1) * (a - b) * b = q * (c ^ (q - 1) * b) * (a - b) by ring]
      have hcb : c ^ (q - 1) * b ≤ a ^ q := by
        rcases le_total q 1 with hq1 | hq1
        · have h1 := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hb_pos hc.1.le (sub_nonpos.2 hq1)) hb_pos.le
          rw [← Real.rpow_add_one hb_pos.ne', sub_add_cancel] at h1
          exact h1.trans (Real.rpow_le_rpow hb_pos.le hlt.le hq.le)
        · have h1 := mul_le_mul (Real.rpow_le_rpow (hb_pos.trans hc.1).le hc.2.le
            (sub_nonneg.2 hq1)) hlt.le hb_pos.le (Real.rpow_nonneg ha_pos.le _)
          rwa [← Real.rpow_add_one ha_pos.ne', sub_add_cancel] at h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcb hq.le) (sub_nonneg.2 hba)

/-- Local Lipschitzness of `x ↦ (p * ‖x‖ ^ (p - 2)) • x` for `p > 2`. -/
theorem locallyLipschitz_grad_norm_rpow_of_two_lt {p : ℝ} (hp : 2 < p) :
    LocallyLipschitz (fun x : E ↦ (p * ‖x‖ ^ (p - 2)) • x) := fun x ↦ by
  let q : ℝ := p - 2
  have hq : 0 < q := sub_pos.2 hp
  have hp1 : 0 ≤ p - 1 := by linarith
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg x]
  let L : ℝ≥0 := ⟨p * (p - 1) * R ^ q, by positivity⟩
  refine ⟨L, Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    lipschitzOnWith_iff_dist_le_mul.2 ?_⟩
  have hord : ∀ u v : E, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖v‖ ≤ ‖u‖ →
      ‖(p * ‖u‖ ^ q) • u - (p * ‖v‖ ^ q) • v‖ ≤ (L : ℝ) * ‖u - v‖ := fun u v huR hvR hvu ↦ by
    have hsplit : (p * ‖u‖ ^ q) • u - (p * ‖v‖ ^ q) • v =
        (p * ‖u‖ ^ q) • (u - v) + (p * (‖u‖ ^ q - ‖v‖ ^ q)) • v := by
      rw [smul_sub, mul_sub, sub_smul]; abel
    have h1 : ‖(p * ‖u‖ ^ q) • (u - v)‖ ≤ p * R ^ q * ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (norm_nonneg _) _))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) huR hq.le) (by positivity)) (norm_nonneg _)
    have h2 : ‖(p * (‖u‖ ^ q - ‖v‖ ^ q)) • v‖ ≤ p * q * R ^ q * ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (sub_nonneg.2 (Real.rpow_le_rpow (norm_nonneg _) hvu hq.le)))]
      calc p * (‖u‖ ^ q - ‖v‖ ^ q) * ‖v‖ = p * ((‖u‖ ^ q - ‖v‖ ^ q) * ‖v‖) := by ring
        _ ≤ p * (q * ‖u‖ ^ q * (‖u‖ - ‖v‖)) :=
            mul_le_mul_of_nonneg_left (rpow_sub_rpow_mul_le hq (norm_nonneg _) hvu) (by positivity)
        _ ≤ p * (q * R ^ q * ‖u - v‖) := mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) huR hq.le) hq.le)
            (norm_sub_norm_le u v) (sub_nonneg.2 hvu)
            (mul_nonneg hq.le (Real.rpow_nonneg hR.le _))) (by positivity)
        _ = p * q * R ^ q * ‖u - v‖ := by ring
    calc ‖(p * ‖u‖ ^ q) • u - (p * ‖v‖ ^ q) • v‖
        ≤ ‖(p * ‖u‖ ^ q) • (u - v)‖ + ‖(p * (‖u‖ ^ q - ‖v‖ ^ q)) • v‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ p * R ^ q * ‖u - v‖ + p * q * R ^ q * ‖u - v‖ := add_le_add h1 h2
      _ = (L : ℝ) * ‖u - v‖ := by
          change _ = (p * (p - 1) * R ^ q) * ‖u - v‖; dsimp only [q]; ring
  intro u hu v hv
  rw [Metric.mem_ball, dist_eq_norm] at hu hv
  have hleR : ∀ y : E, ‖y - x‖ < 1 → ‖y‖ ≤ R := fun y hy ↦ by
    have htr := norm_add_le x (y - x)
    rw [add_sub_cancel] at htr
    dsimp [R]; linarith
  have huR : ‖u‖ ≤ R := hleR u hu
  have hvR : ‖v‖ ≤ R := hleR v hv
  rw [dist_eq_norm, dist_eq_norm]
  rcases le_total ‖v‖ ‖u‖ with hvu | huv
  · exact hord u v huR hvR hvu
  · rw [norm_sub_rev, norm_sub_rev u v]; exact hord v u hvR huR huv

/-- `x ↦ ‖x‖ ^ p` (`p > 2`) is locally smooth with gradient `(p * ‖x‖ ^ (p - 2)) • x`. -/
theorem isLocallySmooth_norm_rpow_of_two_lt {p : ℝ} (hp : 2 < p) :
    IsLocallySmooth (fun x : E ↦ ‖x‖ ^ p) (fun x : E ↦ (p * ‖x‖ ^ (p - 2)) • x) :=
  ⟨hasFDerivAt_norm_rpow_of_two_lt hp, locallyLipschitz_grad_norm_rpow_of_two_lt hp⟩

private lemma norm_rpow_localMin_eq_zero {p : ℝ} (hp : 2 < p) {y : E}
    (hy : IsLocalMin (fun x : E ↦ ‖x‖ ^ p) y) : y = 0 := by
  have hfd0 := hy.hasFDerivAt_eq_zero (hasFDerivAt_norm_rpow_of_two_lt hp y)
  have hgy : (p * ‖y‖ ^ (p - 2)) • y = 0 :=
    innerSL_inj.mp (hfd0.trans (map_zero (innerSL ℝ)).symm)
  by_contra hy0
  exact hy0 ((smul_eq_zero.1 hgy).resolve_left
    (mul_pos (zero_lt_two.trans hp) (Real.rpow_pos_of_pos (norm_pos_iff.2 hy0) _)).ne')

/-- `{0}` is an isolated connected component of local minimizers of `x ↦ ‖x‖ ^ p` (`p > 2`). -/
theorem isIsolatedLocalMinComponent_norm_rpow_of_two_lt {p : ℝ} (hp : 2 < p) :
    IsIsolatedLocalMinComponent (fun x : E ↦ ‖x‖ ^ p) ({0} : Set E) := by
  have h0_min : IsLocalMin (fun x : E ↦ ‖x‖ ^ p) (0 : E) := Eventually.of_forall fun y ↦ by
    simpa [Real.zero_rpow (zero_lt_two.trans hp).ne'] using Real.rpow_nonneg (norm_nonneg y) p
  refine ⟨singleton_nonempty 0, isConnected_singleton, ?_, univ, isOpen_univ, subset_univ _, ?_⟩
  · rintro x rfl; exact h0_min
  · ext x; simp only [univ_inter, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨norm_rpow_localMin_eq_zero hp, by rintro rfl; exact h0_min⟩

private lemma norm_grad_norm_rpow {p : ℝ} (hp : 2 < p) (x : E) :
    ‖(p * ‖x‖ ^ (p - 2)) • x‖ = p * ‖x‖ ^ (p - 1) := by
  have hp_pos : 0 < p := zero_lt_two.trans hp
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (by linarith : p - 2 ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hnx.le _)),
      mul_assoc, ← Real.rpow_add_one hnx.ne', show p - 2 + 1 = p - 1 by ring]

private lemma rpow_alpha_norm_grad_norm_rpow {p : ℝ} (hp : 2 < p) (x : E) :
    p ^ (-(p / (p - 1))) * ‖(p * ‖x‖ ^ (p - 2)) • x‖ ^ (p / (p - 1)) = ‖x‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_two.trans hp
  have hp1 : 0 < p - 1 := by linarith
  rw [norm_grad_norm_rpow hp x, Real.mul_rpow hp_pos.le (Real.rpow_nonneg (norm_nonneg x) _),
    ← Real.rpow_mul (norm_nonneg x), show (p - 1) * (p / (p - 1)) = p by field_simp [hp1.ne'],
    ← mul_assoc, ← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Positive `IsLocalAlphaPLOn` witness on `Set.univ` for `x ↦ ‖x‖ ^ p` (`p > 2`). -/
theorem isLocalAlphaPLOn_norm_rpow_of_two_lt {p : ℝ} (hp : 2 < p) :
    IsLocalAlphaPLOn (p / (p - 1)) (p ^ (-(p / (p - 1)))) 0
      (fun x : E ↦ ‖x‖ ^ p) (fun x : E ↦ (p * ‖x‖ ^ (p - 2)) • x) univ := by
  have hp1 : 0 < p - 1 := by linarith
  refine ⟨⟨(one_le_div hp1).2 (by linarith), (div_le_iff₀ hp1).2 (by linarith)⟩,
    Real.rpow_pos_of_pos (zero_lt_two.trans hp) _, fun x _ ↦ ?_⟩
  rw [sub_zero, rpow_alpha_norm_grad_norm_rpow hp x]

/-- Positive `IsLocalAlphaPL` witness for `x ↦ ‖x‖ ^ p` (`p > 2`). -/
theorem isLocalAlphaPL_norm_rpow_of_two_lt {p : ℝ} (hp : 2 < p) :
    IsLocalAlphaPL (p / (p - 1)) (p ^ (-(p / (p - 1))))
      (fun x : E ↦ ‖x‖ ^ p) (fun x : E ↦ (p * ‖x‖ ^ (p - 2)) • x) := by
  have hpl := isLocalAlphaPLOn_norm_rpow_of_two_lt (E := E) hp
  refine ⟨hpl.alpha_mem_Icc, hpl.tau_pos, fun M hM ↦ ⟨0, univ, isOpen_univ, subset_univ _,
    fun y hy ↦ ?_, hpl⟩⟩
  dsimp only
  rw [norm_rpow_localMin_eq_zero hp (hM.subset_localMin hy), norm_zero,
    Real.zero_rpow (zero_lt_two.trans hp).ne']

omit [InnerProductSpace ℝ E] in
/-- Exact Rebjock–Boumal equality for `x ↦ ‖x‖ ^ p` (`p > 2`): at `α = p / (p - 1)` and
`τ = p ^ (-α)`,
`(α / (α - 1)) * τ ^ (1 / α) * (‖x‖ ^ p - 0) ^ ((α - 1) / α) = Metric.infDist x {0}`. -/
theorem rpow_infDist_eq_of_norm_rpow_of_two_lt {p : ℝ} (hp : 2 < p) (x : E) :
    ((p / (p - 1)) / (p / (p - 1) - 1)) * (p ^ (-(p / (p - 1)))) ^ (1 / (p / (p - 1))) *
        (‖x‖ ^ p - 0) ^ ((p / (p - 1) - 1) / (p / (p - 1))) =
      Metric.infDist x ({0} : Set E) := by
  have hp_pos : 0 < p := zero_lt_two.trans hp
  have hp1 : 0 < p - 1 := by linarith
  rw [show (p / (p - 1)) / (p / (p - 1) - 1) = p by field_simp [hp1.ne']; ring,
    show (p / (p - 1) - 1) / (p / (p - 1)) = 1 / p by field_simp [hp1.ne', hp_pos.ne']; ring,
    ← Real.rpow_mul hp_pos.le,
    show -(p / (p - 1)) * (1 / (p / (p - 1))) = -1 by field_simp [hp_pos.ne', hp1.ne'],
    Real.rpow_neg_one, sub_zero, ← Real.rpow_mul (norm_nonneg x),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_inv_cancel₀ hp_pos.ne', one_mul,
    Metric.infDist_singleton, dist_zero_right]

/-- Negative sharpness witness (prefactor too small): for `p > 2`, `τ' < p ^ (-(p / (p - 1)))`,
and any `U` containing a nonzero point, `x ↦ ‖x‖ ^ p` fails `IsLocalAlphaPLOn (p / (p - 1)) τ' 0`
on `U`. -/
theorem not_isLocalAlphaPLOn_norm_rpow_of_lt_tau {p τ' : ℝ} (hp : 2 < p)
    (hτ' : τ' < p ^ (-(p / (p - 1)))) {U : Set E} (hU : ∃ x ∈ U, x ≠ 0) :
    ¬ IsLocalAlphaPLOn (p / (p - 1)) τ' 0 (fun x : E ↦ ‖x‖ ^ p)
      (fun x : E ↦ (p * ‖x‖ ^ (p - 2)) • x) U := by
  intro hpl
  obtain ⟨x, hxU, hx0⟩ := hU
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hineq := hpl.sub_le_mul_norm_rpow hxU
  rw [sub_zero] at hineq
  have hgrad_pos : 0 < ‖(p * ‖x‖ ^ (p - 2)) • x‖ ^ (p / (p - 1)) := by
    rw [norm_grad_norm_rpow hp x]
    exact Real.rpow_pos_of_pos
      (mul_pos (zero_lt_two.trans hp) (Real.rpow_pos_of_pos hnx _)) _
  linarith [rpow_alpha_norm_grad_norm_rpow hp x, mul_lt_mul_of_pos_right hτ' hgrad_pos]

section NontrivialWitnesses

variable [Nontrivial E]

/-- Negative sharpness witness (exponent too large): for `p > 2`, `α' > p / (p - 1)`, any `τ'`,
and any `U ∈ 𝓝 (0 : E)`, `x ↦ ‖x‖ ^ p` fails `IsLocalAlphaPLOn α' τ' 0` on `U`. -/
theorem not_isLocalAlphaPLOn_norm_rpow_of_gt {p α' τ' : ℝ} (hp : 2 < p)
    (hα' : p / (p - 1) < α') {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ¬ IsLocalAlphaPLOn α' τ' 0 (fun x : E ↦ ‖x‖ ^ p)
      (fun x : E ↦ (p * ‖x‖ ^ (p - 2)) • x) U := by
  intro hpl
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hp1 : 0 < p - 1 := by linarith
  have hexp : 0 < (p - 1) * α' - p := by
    have := mul_lt_mul_of_pos_left hα' hp1; rw [mul_div_cancel₀ _ hp1.ne'] at this; linarith
  have hlim : Tendsto (fun t : ℝ ↦ (τ' * p ^ α') * (t * ‖v‖) ^ ((p - 1) * α' - p))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ (t * ‖v‖) ^ ((p - 1) * α' - p)) :=
      (continuous_id.mul continuous_const).rpow_const (fun _ ↦ Or.inr hexp.le)
    simpa [Real.zero_rpow hexp.ne'] using
      (tendsto_const_nhds.mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds))
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ < δ :=
    (((continuous_id.mul continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (show 0 * ‖v‖ < δ by simpa using hδ))
  have h0_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, htδ, ht_lt⟩ :=
    (h0_mem.and (h1.and (hlim.eventually (gt_mem_nhds one_pos)))).exists
  have htv_mem : t • v ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (Set.mem_Ioi.1 ht_pos).le]
    exact htδ)
  have hnorm_tv : ‖t • v‖ = t * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Set.mem_Ioi.1 ht_pos).le]
  have htv_pos : 0 < ‖t • v‖ := hnorm_tv.symm ▸ mul_pos (Set.mem_Ioi.1 ht_pos) hnv
  have hineq := hpl.sub_le_mul_norm_rpow htv_mem
  rw [sub_zero, norm_grad_norm_rpow hp (t • v),
    Real.mul_rpow (zero_lt_two.trans hp).le (Real.rpow_nonneg htv_pos.le _),
    ← Real.rpow_mul htv_pos.le,
    show τ' * (p ^ α' * ‖t • v‖ ^ ((p - 1) * α')) =
      (τ' * p ^ α' * ‖t • v‖ ^ ((p - 1) * α' - p)) * ‖t • v‖ ^ p by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add htv_pos, sub_add_cancel]] at hineq
  rw [← hnorm_tv] at ht_lt
  linarith [mul_lt_mul_of_pos_right ht_lt (Real.rpow_pos_of_pos htv_pos p)]

/-- Non-globally-`L`-smooth witness: for `p > 2`, `x ↦ ‖x‖ ^ p` fails `TauCeti.HasLipschitzGrad L`
for every `L : ℝ`. -/
theorem not_hasLipschitzGrad_norm_rpow_of_two_lt {p L : ℝ} (hp : 2 < p) :
    ¬ TauCeti.HasLipschitzGrad L (fun x : E ↦ ‖x‖ ^ p)
      (fun x : E ↦ (p * ‖x‖ ^ (p - 2)) • x) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hp2 : 0 < p - 2 := sub_pos.2 hp
  have hlim : Tendsto (fun t : ℝ ↦ p * (t * ‖v‖) ^ (p - 2)) atTop atTop :=
    Tendsto.const_mul_atTop (zero_lt_two.trans hp)
      ((tendsto_rpow_atTop hp2).comp (tendsto_id.atTop_mul_const hnv))
  obtain ⟨t, ht_pos, ht_gt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (eventually_gt_atTop L))).exists
  have hlip := h.lipschitz (t • v) 0
  have htv_pos : 0 < t * ‖v‖ := mul_pos ht_pos hnv
  simp only [norm_zero, Real.zero_rpow hp2.ne', mul_zero, zero_smul, sub_zero,
    norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip
  have hlip2 : p * (t * ‖v‖) ^ (p - 2) * (t * ‖v‖) ≤ L * (t * ‖v‖) := by
    have hnn : 0 ≤ p * (t * ‖v‖) ^ (p - 2) := mul_nonneg (zero_lt_two.trans hp).le
      (Real.rpow_nonneg htv_pos.le _)
    rwa [Real.norm_of_nonneg hnn] at hlip
  linarith [mul_lt_mul_of_pos_right ht_gt htv_pos]

/-- **Intended-domain non-vacuity and separation witness:** for every `α ∈ (1, 2)` on any
nontrivial inner product space `E`, there exist `f, g, τ` satisfying `IsLocallySmooth f g` and
`IsLocalAlphaPL α τ f g`, while failing global `HasLipschitzGrad` and global
`TauCeti.IsPolyakLojasiewicz`. -/
theorem exists_isLocallySmooth_and_isLocalAlphaPL_of_Ioo {α : ℝ} (hα : α ∈ Ioo 1 2) :
    ∃ (f : E → ℝ) (g : E → E) (τ : ℝ),
      IsLocallySmooth f g ∧ IsLocalAlphaPL α τ f g ∧
        (∀ L : ℝ, ¬ TauCeti.HasLipschitzGrad L f g) ∧
        (∀ μ fStar : ℝ, ¬ TauCeti.IsPolyakLojasiewicz μ fStar f g) := by
  let p : ℝ := α / (α - 1)
  have hα1 : 0 < α - 1 := sub_pos.2 hα.1
  have hp : 2 < p := (lt_div_iff₀ hα1).2 (by linarith [hα.2])
  have hα_eq : p / (p - 1) = α := by dsimp [p]; field_simp [hα1.ne']; ring
  let f : E → ℝ := fun x ↦ ‖x‖ ^ p
  let g : E → E := fun x ↦ (p * ‖x‖ ^ (p - 2)) • x
  refine ⟨f, g, p ^ (-α), isLocallySmooth_norm_rpow_of_two_lt hp,
    by simpa only [hα_eq] using isLocalAlphaPL_norm_rpow_of_two_lt (E := E) hp,
    fun L ↦ not_hasLipschitzGrad_norm_rpow_of_two_lt hp, fun μ fStar hpl ↦ ?_⟩
  have h0 := hpl.apply_eq_of_eq_zero (x := 0) (by simp [g])
  simp only [f, norm_zero, Real.zero_rpow (zero_lt_two.trans hp).ne'] at h0
  exact not_isLocalAlphaPLOn_norm_rpow_of_gt hp (hα_eq ▸ hα.2) univ_mem
    (by simpa only [← h0] using IsLocalAlphaPLOn.of_isPolyakLojasiewicz hpl)

end NontrivialWitnesses

end Witnesses

end PaperLib.Optimization

end
