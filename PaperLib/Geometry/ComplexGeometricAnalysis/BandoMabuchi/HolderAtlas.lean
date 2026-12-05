/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Finite Precompact Chart Atlases and Global `C^{0,α}(M)` / `C^{2,α}(M)` Hölder Spaces

This file constructs finite precompact chart atlases `PrecompactAtlas E M` on a compact manifold
`M` modeled on a finite-dimensional real normed space `E`, proves the atlas existence and
shrinking-radius lemmas, defines the global `C^0` norm `c0Norm`, builds the global Hölder Banach
spaces `ManifoldC0Alpha A α` (`C^{0,α}(M)`) and `ManifoldC2Alpha A α` (`C^{2,α}(M)`), and proves
the compact inclusion `toC0Alpha : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α` for `α < 1`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Manifold NNReal

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Finite Precompact Chart Atlas -/

section Atlas

/-- A finite atlas of precompact coordinate balls covering a manifold `M` modeled on `E`, such
that every doubled closed ball stays inside the chart target. -/
structure PrecompactAtlas (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] where
  /-- Number of charts in the finite atlas. -/
  N : ℕ
  /-- Base points of the charts. -/
  pt : Fin N → M
  /-- Radii of the inner coordinate balls. -/
  rad : Fin N → ℝ
  /-- Each radius is positive. -/
  rad_pos : ∀ i, 0 < rad i
  /-- Each doubled closed coordinate ball lies inside the chart target. -/
  closedBall_two_subset_target :
    ∀ i, closedBall (extChartAt 𝓘(ℝ, E) (pt i) (pt i)) (2 * rad i) ⊆
      (extChartAt 𝓘(ℝ, E) (pt i)).target
  /-- The inner open coordinate balls cover `M`. -/
  iUnion_symm_ball_eq_univ :
    ⋃ i, (extChartAt 𝓘(ℝ, E) (pt i)).symm ''
      ball (extChartAt 𝓘(ℝ, E) (pt i) (pt i)) (rad i) = univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace PrecompactAtlas

variable (A : PrecompactAtlas E M)

/-- The `i`-th extended chart of the atlas. -/
abbrev chart (i : Fin A.N) : PartialEquiv M E :=
  extChartAt 𝓘(ℝ, E) (A.pt i)

/-- The coordinate center of the `i`-th chart. -/
abbrev center (i : Fin A.N) : E :=
  A.chart i (A.pt i)

/-- The inner open coordinate ball of the `i`-th chart. -/
abbrev innerBall (i : Fin A.N) : Set E :=
  ball (A.center i) (A.rad i)

/-- The inner closed coordinate ball of the `i`-th chart. -/
abbrev innerClosedBall (i : Fin A.N) : Set E :=
  closedBall (A.center i) (A.rad i)

/-- The doubled open coordinate ball of the `i`-th chart. -/
abbrev outerBall (i : Fin A.N) : Set E :=
  ball (A.center i) (2 * A.rad i)

/-- The doubled closed coordinate ball of the `i`-th chart. -/
abbrev outerClosedBall (i : Fin A.N) : Set E :=
  closedBall (A.center i) (2 * A.rad i)

theorem innerClosedBall_subset_outerBall (i : Fin A.N) :
    A.innerClosedBall i ⊆ A.outerBall i :=
  closedBall_subset_ball (by linarith [A.rad_pos i])

theorem innerClosedBall_subset_outerClosedBall (i : Fin A.N) :
    A.innerClosedBall i ⊆ A.outerClosedBall i :=
  closedBall_subset_closedBall (by linarith [A.rad_pos i])

theorem outerBall_subset_target (i : Fin A.N) :
    A.outerBall i ⊆ (A.chart i).target :=
  ball_subset_closedBall.trans (A.closedBall_two_subset_target i)

theorem innerClosedBall_subset_target (i : Fin A.N) :
    A.innerClosedBall i ⊆ (A.chart i).target :=
  (A.innerClosedBall_subset_outerClosedBall i).trans (A.closedBall_two_subset_target i)

theorem innerBall_subset_target (i : Fin A.N) :
    A.innerBall i ⊆ (A.chart i).target :=
  ball_subset_closedBall.trans (A.innerClosedBall_subset_target i)

theorem symm_mem_source_of_mem_outerClosedBall {i : Fin A.N} {y : E}
    (hy : y ∈ A.outerClosedBall i) : (A.chart i).symm y ∈ (A.chart i).source :=
  (A.chart i).map_target (A.closedBall_two_subset_target i hy)

theorem symm_mem_source_of_mem_innerClosedBall {i : Fin A.N} {y : E}
    (hy : y ∈ A.innerClosedBall i) : (A.chart i).symm y ∈ (A.chart i).source :=
  (A.chart i).map_target (A.innerClosedBall_subset_target i hy)

/-- Helper: the inverse image of an open ball contained in a chart target is open in `M`. -/
private theorem isOpen_symm_image_ball {p : M} {r : ℝ}
    (hsub : ball (extChartAt 𝓘(ℝ, E) p p) r ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    IsOpen ((extChartAt 𝓘(ℝ, E) p).symm '' ball (extChartAt 𝓘(ℝ, E) p p) r) := by
  have heq : (extChartAt 𝓘(ℝ, E) p).symm '' ball (extChartAt 𝓘(ℝ, E) p p) r =
      (extChartAt 𝓘(ℝ, E) p).source ∩
        (extChartAt 𝓘(ℝ, E) p) ⁻¹' ball (extChartAt 𝓘(ℝ, E) p p) r := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(extChartAt 𝓘(ℝ, E) p).map_target (hsub hy), ?_⟩
      change extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm y) ∈
        ball (extChartAt 𝓘(ℝ, E) p p) r
      rwa [(extChartAt 𝓘(ℝ, E) p).right_inv (hsub hy)]
    · rintro ⟨hzs, hzb⟩
      exact ⟨extChartAt 𝓘(ℝ, E) p z, hzb, (extChartAt 𝓘(ℝ, E) p).left_inv hzs⟩
  rw [heq]
  exact (continuousOn_extChartAt (I := 𝓘(ℝ, E)) p).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p) isOpen_ball

/-- Every point of `M` lies in the inner open ball of some chart in `A`. -/
theorem exists_chart_mem_innerBall (x : M) :
    ∃ i : Fin A.N, x ∈ (A.chart i).source ∧ A.chart i x ∈ A.innerBall i := by
  have hx : x ∈ ⋃ i, (A.chart i).symm '' A.innerBall i := by
    rw [A.iUnion_symm_ball_eq_univ]
    exact mem_univ x
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
  have hyt : y ∈ (A.chart i).target := A.innerBall_subset_target i hy
  refine ⟨i, (A.chart i).map_target hyt, ?_⟩
  rwa [(A.chart i).right_inv hyt]

/-- A chosen chart index whose inner open ball contains `x`. -/
def chartIndex (x : M) : Fin A.N :=
  (A.exists_chart_mem_innerBall x).choose

theorem mem_source_chartIndex (x : M) :
    x ∈ (A.chart (A.chartIndex x)).source :=
  (A.exists_chart_mem_innerBall x).choose_spec.1

theorem mem_innerBall_chartIndex (x : M) :
    A.chart (A.chartIndex x) x ∈ A.innerBall (A.chartIndex x) :=
  (A.exists_chart_mem_innerBall x).choose_spec.2

theorem mem_innerClosedBall_chartIndex (x : M) :
    A.chart (A.chartIndex x) x ∈ A.innerClosedBall (A.chartIndex x) :=
  ball_subset_closedBall (A.mem_innerBall_chartIndex x)

/-- The inner open ball is dense in the inner closed ball (as a subtype). -/
theorem dense_innerBall_subtype (i : Fin A.N) :
    Dense {z : ↥(A.innerClosedBall i) | z.1 ∈ A.innerBall i} := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcl : z.1 ∈ closure (A.innerBall i) := by
    rw [closure_ball (A.center i) (A.rad_pos i).ne']
    exact z.2
  obtain ⟨w, hwb, hzw⟩ := Metric.mem_closure_iff.1 hcl ε hε
  exact ⟨⟨w, ball_subset_closedBall hwb⟩, hwb, hzw⟩

/-- Shrinking lemma for a precompact atlas on a compact manifold: there is a uniform margin
`δ > 0` such that the balls of radius `rad i - δ` still cover `M`. -/
theorem exists_shrinking_radius [CompactSpace M] :
    ∃ δ > 0, ∀ x : M, ∃ i : Fin A.N,
      x ∈ (A.chart i).source ∧ A.chart i x ∈ ball (A.center i) (A.rad i - δ) := by
  let U : ℕ → Set M := fun n ↦
    ⋃ i : Fin A.N, (A.chart i).symm '' ball (A.center i) (A.rad i - (1 : ℝ) / ((n : ℝ) + 1))
  have hUopen : ∀ n, IsOpen (U n) := fun n ↦ isOpen_iUnion fun i ↦
    isOpen_symm_image_ball <| (ball_subset_ball (by
      have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith)).trans (A.innerBall_subset_target i)
  have hUcover : univ ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨i, hxs, hxb⟩ := A.exists_chart_mem_innerBall x
    have hgap : 0 < A.rad i - dist (A.chart i x) (A.center i) := sub_pos.2 (mem_ball.1 hxb)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, A.chart i x, ?_, (A.chart i).left_inv hxs⟩⟩
    rw [mem_ball]
    linarith
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hUcover
  let n₀ : ℕ := t.sup id
  have hmono : ∀ n ≤ n₀, U n ⊆ U n₀ := fun n hn ↦ iUnion_mono fun i ↦
    image_mono <| ball_subset_ball <| by
      have hle : (1 : ℝ) / ((n₀ : ℝ) + 1) ≤ (1 : ℝ) / ((n : ℝ) + 1) := by gcongr
      linarith
  refine ⟨(1 : ℝ) / ((n₀ : ℝ) + 1), by positivity, fun x ↦ ?_⟩
  obtain ⟨n, hnt, hxn⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  have hxn₀ : x ∈ U n₀ := hmono n (Finset.le_sup (f := id) hnt) hxn
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hxn₀
  have hsub : ball (A.center i) (A.rad i - (1 : ℝ) / ((n₀ : ℝ) + 1)) ⊆ (A.chart i).target :=
    (ball_subset_ball (by
      have : (0 : ℝ) < (1 : ℝ) / ((n₀ : ℝ) + 1) := by positivity
      linarith)).trans (A.innerBall_subset_target i)
  refine ⟨i, (A.chart i).map_target (hsub hy), ?_⟩
  rwa [(A.chart i).right_inv (hsub hy)]

end PrecompactAtlas

/-- Every compact manifold modeled on a real normed space `E` admits a finite precompact chart
atlas. -/
theorem exists_precompactAtlas [CompactSpace M] : Nonempty (PrecompactAtlas E M) := by
  have hrad : ∀ x : M, ∃ r > 0,
      closedBall (extChartAt 𝓘(ℝ, E) x x) (2 * r) ⊆ (extChartAt 𝓘(ℝ, E) x).target := by
    intro x
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x)
      (extChartAt 𝓘(ℝ, E) x x) (mem_extChartAt_target x)
    refine ⟨R / 3, by linarith, (closedBall_subset_ball (by linarith)).trans hball⟩
  choose r hr hclosed using hrad
  let V : M → Set M := fun x ↦ (extChartAt 𝓘(ℝ, E) x).symm ''
    ball (extChartAt 𝓘(ℝ, E) x x) (r x)
  have hVopen : ∀ x : M, IsOpen (V x) := fun x ↦
    PrecompactAtlas.isOpen_symm_image_ball <|
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr x]))).trans
        (hclosed x)
  have hVcover : univ ⊆ ⋃ x : M, V x := fun x _ ↦
    mem_iUnion.2 ⟨x, extChartAt 𝓘(ℝ, E) x x, mem_ball_self (hr x),
      (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVopen hVcover
  let e : Fin t.card ≃ ↥t := t.equivFin.symm
  refine ⟨{
    N := t.card
    pt := fun i ↦ (e i : M)
    rad := fun i ↦ r (e i)
    rad_pos := fun i ↦ hr (e i)
    closedBall_two_subset_target := fun i ↦ hclosed (e i)
    iUnion_symm_ball_eq_univ := ?_
  }⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  refine ⟨e.symm ⟨p, hpt⟩, ?_⟩
  simpa [V] using hxp

end Atlas

/-! ### Part 2: Global `C^0` Norm and `C^{0,α}(M)` Banach Space -/

section C0Norm

/-- The global supremum (`C^0`) norm of a real-valued function on `M`. -/
def c0Norm {M : Type*} (u : M → ℝ) : ℝ :=
  ⨆ x : M, |u x|

theorem c0Norm_nonneg {M : Type*} (u : M → ℝ) : 0 ≤ c0Norm u := by
  by_cases hM : Nonempty M
  · obtain ⟨x⟩ := hM
    by_cases hbdd : BddAbove (range fun z : M ↦ |u z|)
    · exact (abs_nonneg (u x)).trans (le_ciSup hbdd x)
    · rw [c0Norm, Real.iSup_of_not_bddAbove hbdd]
  · rw [not_nonempty_iff] at hM
    simp [c0Norm]

theorem abs_le_c0Norm_of_continuous {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {u : M → ℝ} (hu : Continuous u) (x : M) : |u x| ≤ c0Norm u := by
  have hbdd : BddAbove (range fun z : M ↦ |u z|) := by
    simpa [image_univ] using isCompact_univ.bddAbove_image hu.abs.continuousOn
  exact le_ciSup hbdd x

theorem c0Norm_le_of_forall_abs_le {M : Type*} {u : M → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : M, |u x| ≤ B) : c0Norm u ≤ B := by
  by_cases hM : Nonempty M
  · exact ciSup_le fun x ↦ h x
  · rw [not_nonempty_iff] at hM
    simpa [c0Norm] using hB

end C0Norm

section C0Alpha

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Every closed ball of positive radius in a real normed space has unique derivatives. -/
theorem uniqueDiffOn_closedBall_pos (c : E) {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedBall c r) :=
  uniqueDiffOn_convex (convex_closedBall c r)
    ⟨c, isOpen_ball.subset_interior_iff.2 ball_subset_closedBall (mem_ball_self hr)⟩

/-- A `C^1` function on an open set containing a closed ball is Lipschitz and hence `α`-Hölder
(for `α ≤ 1`) on that closed ball. -/
theorem exists_holderOnWith_of_contDiffOn_closedBall [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {c : E} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ U)
    {g : E → F} (hg : ContDiffOn ℝ 1 g U) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C α g (closedBall c r) := by
  have hfd_cont : ContinuousOn (fderiv ℝ g) (closedBall c r) :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  obtain ⟨L, hL⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hfd_cont
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall c r).exists_bound_of_continuousOn (hg.continuousOn.mono hsub)
  have hlip : LipschitzOnWith L.toNNReal g (closedBall c r) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderivWithin_le
      (fun y hy ↦ ((hg.contDiffAt (hU.mem_nhds (hsub hy))).differentiableAt
        one_ne_zero).differentiableWithinAt)
      (fun y hy ↦ ?_) (convex_closedBall c r)
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_closedBall_pos c hr y hy)
      ((hg.contDiffAt (hU.mem_nhds (hsub hy))).differentiableAt one_ne_zero)]
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hL y hy).trans (Real.le_coe_toNNReal L)
  refine ⟨L.toNNReal + 2 * M.toNNReal, hlip.holderOnWith_of_norm_le (fun y hy ↦ ?_) hα⟩
  exact (hM y hy).trans (Real.le_coe_toNNReal M)

/-- The ambient finite product of chart `HolderSpace`s for `C^{0,α}(M)`. -/
abbrev C0ChartProd (A : PrecompactAtlas E M) (α : ℝ≥0) : Type _ :=
  ∀ i : Fin A.N, HolderSpace α ↥(A.innerClosedBall i) ℝ

/-- The closed compatibility submodule of chartwise `C^{0,α}` tuples agreeing on overlaps. -/
def c0CompatSubmodule (A : PrecompactAtlas E M) (α : ℝ≥0) :
    Submodule ℝ (C0ChartProd A α) where
  carrier := {F | ∀ (i j : Fin A.N) (y : ↥(A.innerClosedBall i)) (z : ↥(A.innerClosedBall j)),
    (A.chart i).symm y = (A.chart j).symm z → F i y = F j z}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' {F G} hF hG i j y z hyz := by
    simp only [Pi.add_apply, HolderSpace.add_apply, hF i j y z hyz, hG i j y z hyz]
  smul_mem' c {F} hF i j y z hyz := by
    simp only [Pi.smul_apply, HolderSpace.smul_apply, hF i j y z hyz]

theorem isClosed_c0CompatSubmodule (A : PrecompactAtlas E M) (α : ℝ≥0) :
    IsClosed (c0CompatSubmodule A α : Set (C0ChartProd A α)) := by
  have hEq : (c0CompatSubmodule A α : Set (C0ChartProd A α)) =
      ⋂ (i : Fin A.N) (j : Fin A.N) (y : ↥(A.innerClosedBall i)) (z : ↥(A.innerClosedBall j))
        (_ : (A.chart i).symm y = (A.chart j).symm z),
        {F : C0ChartProd A α | F i y = F j z} := by
    ext F
    simp [c0CompatSubmodule]
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun y ↦
    isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦ ?_
  have hcont₁ : Continuous (fun F : C0ChartProd A α ↦ F i y) := by
    simpa only [Function.comp_def, HolderSpace.evalCLM_apply] using
      (HolderSpace.evalCLM (α := α) (Y := ℝ) y).continuous.comp (continuous_apply i)
  have hcont₂ : Continuous (fun F : C0ChartProd A α ↦ F j z) := by
    simpa only [Function.comp_def, HolderSpace.evalCLM_apply] using
      (HolderSpace.evalCLM (α := α) (Y := ℝ) z).continuous.comp (continuous_apply j)
  exact isClosed_eq hcont₁ hcont₂

/-- The global Hölder Banach space `C^{0,α}(M)` attached to a finite precompact atlas `A`,
equipped with the chartwise supremum norm `sup_i ‖u ∘ e_i⁻¹‖_{C^{0,α}(B_i)}`. -/
def ManifoldC0Alpha (A : PrecompactAtlas E M) (α : ℝ≥0) : Type _ :=
  c0CompatSubmodule A α

namespace ManifoldC0Alpha

variable {A : PrecompactAtlas E M} {α : ℝ≥0}

instance instNormedAddCommGroup : NormedAddCommGroup (ManifoldC0Alpha A α) := by
  change NormedAddCommGroup ↥(c0CompatSubmodule A α)
  infer_instance

instance instNormedSpace : NormedSpace ℝ (ManifoldC0Alpha A α) := by
  change NormedSpace ℝ ↥(c0CompatSubmodule A α)
  infer_instance

instance instCompleteSpace : CompleteSpace (ManifoldC0Alpha A α) :=
  (isClosed_c0CompatSubmodule A α).completeSpace_coe

/-- The `i`-th chart representative of an element of `C^{0,α}(M)`. -/
def chartVal (u : ManifoldC0Alpha A α) (i : Fin A.N) :
    HolderSpace α ↥(A.innerClosedBall i) ℝ :=
  u.1 i

/-- Coerce an element of `C^{0,α}(M)` to its underlying global function `M → ℝ`. -/
instance instCoeFun : CoeFun (ManifoldC0Alpha A α) (fun _ ↦ M → ℝ) :=
  ⟨fun u x ↦ u.1 (A.chartIndex x) ⟨A.chart (A.chartIndex x) x, A.mem_innerClosedBall_chartIndex x⟩⟩

@[simp]
theorem chartVal_apply (u : ManifoldC0Alpha A α) (i : Fin A.N) (y : ↥(A.innerClosedBall i)) :
    u.chartVal i y = u ((A.chart i).symm y) := by
  let x := (A.chart i).symm y
  have hsymm : (A.chart i).symm y = (A.chart (A.chartIndex x)).symm
      (⟨A.chart (A.chartIndex x) x, A.mem_innerClosedBall_chartIndex x⟩ :
        ↥(A.innerClosedBall (A.chartIndex x))) :=
    ((A.chart (A.chartIndex x)).left_inv (A.mem_source_chartIndex x)).symm
  exact u.2 i (A.chartIndex x) y _ hsymm

@[simp]
theorem zero_apply (x : M) : (0 : ManifoldC0Alpha A α) x = 0 := rfl

@[simp]
theorem add_apply (u v : ManifoldC0Alpha A α) (x : M) : (u + v) x = u x + v x := rfl

@[simp]
theorem sub_apply (u v : ManifoldC0Alpha A α) (x : M) : (u - v) x = u x - v x := rfl

@[simp]
theorem neg_apply (u : ManifoldC0Alpha A α) (x : M) : (-u) x = -u x := rfl

@[simp]
theorem smul_apply (c : ℝ) (u : ManifoldC0Alpha A α) (x : M) : (c • u) x = c * u x := rfl

@[ext]
theorem ext {u v : ManifoldC0Alpha A α} (h : ∀ x, u x = v x) : u = v := by
  apply Subtype.ext
  funext i
  ext y
  change u.chartVal i y = v.chartVal i y
  rw [chartVal_apply, chartVal_apply, h]

theorem norm_chartVal_le (u : ManifoldC0Alpha A α) (i : Fin A.N) :
    ‖u.chartVal i‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.1 i).trans_eq (Submodule.norm_coe u)

theorem norm_le_iff {u : ManifoldC0Alpha A α} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ i : Fin A.N, ‖u.chartVal i‖ ≤ C := by
  change ‖u.1‖ ≤ C ↔ _
  exact pi_norm_le_iff_of_nonneg hC

theorem abs_apply_le_norm (u : ManifoldC0Alpha A α) (x : M) :
    |u x| ≤ ‖u‖ := by
  let i := A.chartIndex x
  let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
  have hx : (A.chart i).symm y = x := (A.chart i).left_inv (A.mem_source_chartIndex x)
  have h1 : |u.chartVal i y| ≤ ‖(u.chartVal i).toBoundedContinuousFunction‖ := by
    simpa [Real.norm_eq_abs] using (u.chartVal i).toBoundedContinuousFunction.norm_coe_le_norm y
  have h2 : ‖(u.chartVal i).toBoundedContinuousFunction‖ ≤ ‖u.chartVal i‖ :=
    (u.chartVal i).norm_toBoundedContinuousFunction_le
  have h3 : u.chartVal i y = u x := by rw [chartVal_apply, hx]
  rw [← h3]
  exact (h1.trans h2).trans (u.norm_chartVal_le i)

theorem c0Norm_le_norm (u : ManifoldC0Alpha A α) : c0Norm u ≤ ‖u‖ :=
  c0Norm_le_of_forall_abs_le (norm_nonneg u) u.abs_apply_le_norm

theorem continuous (u : ManifoldC0Alpha A α) : Continuous (u : M → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := A.chartIndex x
  have hxs : x ∈ (A.chart i).source := A.mem_source_chartIndex x
  have hxb : A.chart i x ∈ A.innerBall i := A.mem_innerBall_chartIndex x
  let U : Set M := (A.chart i).source ∩ (A.chart i) ⁻¹' A.innerBall i
  have hopen : IsOpen U :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E)) (A.pt i)).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (A.pt i)) isOpen_ball
  have hcontOn : ContinuousOn (u : M → ℝ) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : ↥U → ↥(A.innerClosedBall i) := fun z ↦ ⟨A.chart i z.1, ball_subset_closedBall z.2.2⟩
    have hg : Continuous g := Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_extChartAt (I := 𝓘(ℝ, E)) (A.pt i)).mono inter_subset_left)) _
    refine ((u.chartVal i).continuous.comp hg).congr fun z ↦ ?_
    change u.chartVal i (g z) = u z.1
    rw [chartVal_apply]
    exact congrArg u ((A.chart i).left_inv z.2.1)
  exact hcontOn.continuousAt (hopen.mem_nhds ⟨hxs, hxb⟩)

theorem holderOnWith_chart (u : ManifoldC0Alpha A α) (i : Fin A.N) :
    HolderOnWith ‖u‖₊ α (u ∘ (A.chart i).symm) (A.innerClosedBall i) := by
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
  have h1 := (u.chartVal i).holderWith_nnnorm.dist_le ⟨y, hy⟩ ⟨z, hz⟩
  simp only [chartVal_apply, Function.comp_apply, Subtype.dist_eq] at h1 ⊢
  exact h1.trans (mul_le_mul_of_nonneg_right (u.norm_chartVal_le i)
    (Real.rpow_nonneg dist_nonneg _))

/-- Helper bundling the `i`-th chart pullback of `f` into `HolderSpace α`. -/
def chartHolderOfFun [FiniteDimensional ℝ E] (A : PrecompactAtlas E M) (α : ℝ≥0)
    (f : M → ℝ) (i : Fin A.N)
    (hcont : ContinuousOn (f ∘ (A.chart i).symm) (A.innerClosedBall i))
    (hhold : ∃ C : ℝ≥0, HolderOnWith C α (f ∘ (A.chart i).symm) (A.innerClosedBall i)) :
    HolderSpace α ↥(A.innerClosedBall i) ℝ :=
  let _ : CompactSpace ↥(A.innerClosedBall i) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨fun y ↦ f ((A.chart i).symm y),
      continuousOn_iff_continuous_domRestrict.mp hcont⟩)
    (by
      obtain ⟨C, hC⟩ := hhold
      exact ⟨C, fun y z ↦ hC y.1 y.2 z.1 z.2⟩)

@[simp]
theorem chartHolderOfFun_apply [FiniteDimensional ℝ E] (A : PrecompactAtlas E M) (α : ℝ≥0)
    (f : M → ℝ) (i : Fin A.N)
    (hcont : ContinuousOn (f ∘ (A.chart i).symm) (A.innerClosedBall i))
    (hhold : ∃ C : ℝ≥0, HolderOnWith C α (f ∘ (A.chart i).symm) (A.innerClosedBall i))
    (y : ↥(A.innerClosedBall i)) :
    chartHolderOfFun A α f i hcont hhold y = f ((A.chart i).symm y) := by
  simp [chartHolderOfFun]

/-- Construct an element of `C^{0,α}(M)` from a function `f : M → ℝ` whose chart pullbacks are
continuous and `α`-Hölder on each inner closed ball. -/
def ofFun [FiniteDimensional ℝ E] (A : PrecompactAtlas E M) (α : ℝ≥0) (f : M → ℝ)
    (hcont : ∀ i : Fin A.N, ContinuousOn (f ∘ (A.chart i).symm) (A.innerClosedBall i))
    (hhold : ∀ i : Fin A.N, ∃ C : ℝ≥0,
      HolderOnWith C α (f ∘ (A.chart i).symm) (A.innerClosedBall i)) : ManifoldC0Alpha A α :=
  ⟨fun i ↦ chartHolderOfFun A α f i (hcont i) (hhold i),
    fun i j y z hyz ↦ by
      rw [chartHolderOfFun_apply, chartHolderOfFun_apply, hyz]⟩

theorem ofFun_apply [FiniteDimensional ℝ E] (A : PrecompactAtlas E M) (α : ℝ≥0) (f : M → ℝ)
    (hcont : ∀ i : Fin A.N, ContinuousOn (f ∘ (A.chart i).symm) (A.innerClosedBall i))
    (hhold : ∀ i : Fin A.N, ∃ C : ℝ≥0,
      HolderOnWith C α (f ∘ (A.chart i).symm) (A.innerClosedBall i)) (x : M) :
    ofFun A α f hcont hhold x = f x := by
  have h1 : (ofFun A α f hcont hhold).chartVal (A.chartIndex x)
      ⟨A.chart (A.chartIndex x) x, A.mem_innerClosedBall_chartIndex x⟩ =
      f ((A.chart (A.chartIndex x)).symm (A.chart (A.chartIndex x) x)) :=
    chartHolderOfFun_apply A α f (A.chartIndex x) (hcont _) (hhold _) _
  rw [chartVal_apply] at h1
  rwa [(A.chart (A.chartIndex x)).left_inv (A.mem_source_chartIndex x)] at h1

/-- Embed a smooth function `f : C^∞(M, ℝ)` into `C^{0,α}(M)` for `α ≤ 1`. -/
def ofSmooth [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ManifoldC0Alpha A α :=
  ofFun A α f
    (fun i ↦ f.contMDiff.continuous.comp_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i)).mono
        (A.innerClosedBall_subset_target i)))
    (fun i ↦ by
      have hcd : ContDiffOn ℝ 1 (f ∘ (A.chart i).symm) (A.chart i).target := by
        have h := f.contMDiff.comp_contMDiffOn
          (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i))
        exact contMDiffOn_iff_contDiffOn.mp (h.of_le (by simp))
      exact exists_holderOnWith_of_contDiffOn_closedBall (isOpen_extChartAt_target (A.pt i))
        (A.rad_pos i) (A.innerClosedBall_subset_target i) hcd hα1)

theorem ofSmooth_apply [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    ofSmooth A α hα1 f x = f x :=
  ofFun_apply A α f _ _ x

end ManifoldC0Alpha

end C0Alpha

/-! ### Part 3: Compact Inclusion `HolderSpace 1 →L HolderSpace α` on Closed Balls -/

section BallInclusion

variable {E : Type*} [NormedAddCommGroup E]

/-- Continuous inclusion `HolderSpace 1 (closedBall c r) ℝ →L HolderSpace α (closedBall c r) ℝ`
for `α ≤ 1` and `0 < r`. -/
def closedBallHolderOneToAlphaL (c : E) {r : ℝ} (hr : 0 < r) {α : ℝ≥0} (hα1 : α ≤ 1) :
    HolderSpace 1 ↥(closedBall c r) ℝ →L[ℝ] HolderSpace α ↥(closedBall c r) ℝ :=
  let D : ℝ≥0 := ⟨2 * r, by positivity⟩
  have hdiam : ∀ y z : ↥(closedBall c r), dist y z ≤ (D : ℝ) := fun y z ↦ by
    have hy : dist y.1 c ≤ r := mem_closedBall.1 y.2
    have hz : dist z.1 c ≤ r := mem_closedBall.1 z.2
    calc dist y z = dist y.1 z.1 := rfl
      _ ≤ dist y.1 c + dist c z.1 := dist_triangle _ _ _
      _ ≤ r + r := add_le_add hy (by rwa [dist_comm])
      _ = (D : ℝ) := by change r + r = 2 * r; ring
  have hholder : ∀ f : HolderSpace 1 ↥(closedBall c r) ℝ,
      HolderWith (nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) * D ^ (1 - (α : ℝ))) α
        (f : ↥(closedBall c r) → ℝ) := fun f ↦ by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun y _ z _ ↦ ?_
    have h1 : dist (f y) (f z) ≤ nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) * dist y z := by
      simpa using f.holderWith.dist_le y z
    have hαR : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
    have hpow : dist y z ≤ (D : ℝ) ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
      have hle : dist y z ^ (1 - (α : ℝ)) ≤ (D : ℝ) ^ (1 - (α : ℝ)) :=
        Real.rpow_le_rpow dist_nonneg (hdiam y z) (sub_nonneg.2 hαR)
      calc dist y z = dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
            rw [← Real.rpow_add_of_nonneg dist_nonneg (sub_nonneg.2 hαR) α.coe_nonneg,
              sub_add_cancel, Real.rpow_one]
        _ ≤ (D : ℝ) ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg _)
    calc dist (f y) (f z)
        ≤ nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) * dist y z := h1
      _ ≤ nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) *
            ((D : ℝ) ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (NNReal.coe_nonneg _)
      _ = ((nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) * D ^ (1 - (α : ℝ)) : ℝ≥0) : ℝ) *
            dist y z ^ (α : ℝ) := by
          rw [NNReal.coe_mul, NNReal.coe_rpow, mul_assoc]
  let L : HolderSpace 1 ↥(closedBall c r) ℝ →ₗ[ℝ] HolderSpace α ↥(closedBall c r) ℝ :=
    { toFun := fun f ↦ HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
        (by simpa only [HolderSpace.coe_toBoundedContinuousFunction] using (hholder f).memHolder)
      map_add' := fun f g ↦ HolderSpace.ext fun _ ↦ by simp
      map_smul' := fun s f ↦ HolderSpace.ext fun _ ↦ by simp }
  L.mkContinuous (max 1 ((D : ℝ) ^ (1 - (α : ℝ)))) fun f ↦ by
    have hnn : (nnHolderNorm α (f : ↥(closedBall c r) → ℝ) : ℝ) ≤
        nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) * (D : ℝ) ^ (1 - (α : ℝ)) := by
      have := NNReal.coe_le_coe.2 (hholder f).nnholderNorm_le
      simpa [NNReal.coe_mul, NNReal.coe_rpow] using this
    have h1 : (1 : ℝ) ≤ max 1 ((D : ℝ) ^ (1 - (α : ℝ))) := le_max_left _ _
    have h2 : (D : ℝ) ^ (1 - (α : ℝ)) ≤ max 1 ((D : ℝ) ^ (1 - (α : ℝ))) := le_max_right _ _
    have hH : (0 : ℝ) ≤ nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) := NNReal.coe_nonneg _
    change ‖HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction _‖ ≤ _
    rw [HolderSpace.norm_def, HolderSpace.norm_def f,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
      HolderSpace.coe_toBoundedContinuousFunction]
    nlinarith [norm_nonneg f.toBoundedContinuousFunction]

@[simp]
theorem closedBallHolderOneToAlphaL_apply (c : E) {r : ℝ} (hr : 0 < r) {α : ℝ≥0} (hα1 : α ≤ 1)
    (f : HolderSpace 1 ↥(closedBall c r) ℝ) (y : ↥(closedBall c r)) :
    closedBallHolderOneToAlphaL c hr hα1 f y = f y := by
  simp [closedBallHolderOneToAlphaL]

/-- Compactness of `HolderSpace 1 (closedBall c r) ℝ →L HolderSpace α (closedBall c r) ℝ` for
`α < 1` and `FiniteDimensional ℝ E`, by Arzelà–Ascoli and Hölder interpolation. -/
theorem isCompactOperator_closedBallHolderOneToAlphaL [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) {α : ℝ≥0} (hα1 : α < 1) :
    IsCompactOperator (closedBallHolderOneToAlphaL c hr hα1.le) := by
  let _ : CompactSpace ↥(closedBall c r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall c r)
  have hθ : (0 : ℝ) < ((1 - α : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pos, tsub_pos_iff_lt]
    exact hα1
  have hinterp : ∀ f : HolderSpace 1 ↥(closedBall c r) ℝ, ‖f‖ ≤ 2 →
      ‖closedBallHolderOneToAlphaL c hr hα1.le f‖ ≤ ‖f.toBoundedContinuousFunction‖ +
        (2 : ℝ) ^ (α : ℝ) * (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - α : ℝ≥0) : ℝ) := by
    intro f hf
    have h0 : HolderWith (2 * ‖f.toBoundedContinuousFunction‖₊) 0
        (f : ↥(closedBall c r) → ℝ) :=
      holderWith_zero_of_nnnorm_le fun x ↦ by
        simpa using f.toBoundedContinuousFunction.nnNorm_coe_le_nnNorm x
    have hsum : α + (1 - α) = 1 := add_tsub_cancel_of_le hα1.le
    have h := f.holderWith.interpolate h0 hsum
    have hexp : (1 : ℝ≥0) * α + 0 * (1 - α) = α := by simp
    rw [hexp] at h
    have hnn : (nnHolderNorm α (f : ↥(closedBall c r) → ℝ) : ℝ) ≤
        (nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) : ℝ) ^ (α : ℝ) *
          (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - α : ℝ≥0) : ℝ) := by
      have := NNReal.coe_le_coe.2 h.nnholderNorm_le
      simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, coe_nnNorm] using this
    have hA : (nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) : ℝ) ^ (α : ℝ) ≤
        (2 : ℝ) ^ (α : ℝ) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg _)
        ((by simpa using f.nnHolderNorm_le :
          (nnHolderNorm 1 (f : ↥(closedBall c r) → ℝ) : ℝ) ≤ ‖f‖).trans hf)
        (NNReal.coe_nonneg _)
    rw [HolderSpace.norm_def]
    have hto : (closedBallHolderOneToAlphaL c hr hα1.le f).toBoundedContinuousFunction =
        f.toBoundedContinuousFunction := by
      ext y
      rw [HolderSpace.toBoundedContinuousFunction_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
      exact closedBallHolderOneToAlphaL_apply c hr hα1.le f y
    rw [hto, HolderSpace.coe_toBoundedContinuousFunction]
    have hB : 0 ≤ (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - α : ℝ≥0) : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    nlinarith [mul_le_mul_of_nonneg_right hA hB]
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (closedBallHolderOneToAlphaL c hr hα1.le :
      HolderSpace 1 ↥(closedBall c r) ℝ →ₗ[ℝ] HolderSpace α ↥(closedBall c r) ℝ)
    one_pos).2 ?_
  set B : Set (HolderSpace 1 ↥(closedBall c r) ℝ) := closedBall 0 1
  set Aset : Set (↥(closedBall c r) →ᵇ ℝ) := HolderSpace.toBoundedContinuousFunction '' B
  have hA : TotallyBounded Aset := by
    refine (BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) 1)
      (isCompact_closedBall _ _) Aset ?_ ?_).totallyBounded.subset subset_closure
    · rintro _ x ⟨f, hf, rfl⟩
      exact mem_closedBall_zero_iff.2 (by
        simpa using (f.norm_apply_le x).trans (mem_closedBall_zero_iff.1 hf))
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ t) continuous_id.continuousAt _ ?_
      rintro x y ⟨_, f, hf, rfl⟩
      have h := f.holderWith_nnnorm.dist_le x y
      have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.1 hf
      calc dist (f.toBoundedContinuousFunction x) (f.toBoundedContinuousFunction y)
          ≤ ‖f‖ * dist x y := by simpa using h
        _ ≤ 1 * dist x y := by gcongr
        _ = dist x y := one_mul _
  set Φ : ℝ → ℝ := fun s ↦ s + (2 : ℝ) ^ (α : ℝ) * (2 * s) ^ ((1 - α : ℝ≥0) : ℝ)
  have hΦ : ContinuousAt Φ 0 :=
    continuousAt_id.add (continuousAt_const.mul
      ((Real.continuousAt_rpow_const _ _ (Or.inr hθ.le)).comp
        (continuousAt_const.mul continuousAt_id)))
  have hΦ0 : Φ 0 = 0 := by simp [Φ, Real.zero_rpow hθ.ne']
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨δ, hδ, hΦδ⟩ := Metric.continuousAt_iff.1 hΦ ε hε
  obtain ⟨t, htA, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hA δ hδ
  refine ⟨closedBallHolderOneToAlphaL c hr hα1.le ''
      (B ∩ HolderSpace.toBoundedContinuousFunction ⁻¹' t),
    ((htfin.preimage HolderSpace.toBoundedContinuousFunction_injective.injOn).subset
      inter_subset_right).image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (hcover (mem_image_of_mem _ hf))
  obtain ⟨g, hg, rfl⟩ := htA hyt
  refine mem_iUnion₂.2 ⟨closedBallHolderOneToAlphaL c hr hα1.le g,
    mem_image_of_mem _ ⟨hg, hyt⟩, ?_⟩
  have hfg : ‖f - g‖ ≤ 2 := by
    have := norm_sub_le f g
    rw [mem_closedBall_zero_iff] at hf hg
    linarith
  have hsup : ‖(f - g).toBoundedContinuousFunction‖ < δ := by
    rw [HolderSpace.toBoundedContinuousFunction_sub, ← dist_eq_norm]
    exact hy
  have hlt := hΦδ (x := ‖(f - g).toBoundedContinuousFunction‖)
    (by rwa [Real.dist_eq, sub_zero, abs_norm])
  rw [hΦ0, Real.dist_eq, sub_zero] at hlt
  rw [mem_ball, dist_eq_norm, ContinuousLinearMap.coe_coe, ← map_sub]
  exact (hinterp (f - g) hfg).trans_lt ((le_abs_self _).trans_lt hlt)

end BallInclusion

/-! ### Part 4: Global `C^{2,α}(M)` Banach Space and Compact Embedding into `C^{0,α}(M)` -/

section ExtendZero

/-- Extend a function defined on a subset `s ⊆ E` by zero outside `s`. -/
def extendZero {E : Type*} (s : Set E) {F : Type*} [Zero F] (f : ↥s → F) (y : E) : F :=
  @dite F (y ∈ s) (Classical.dec _) (fun hy ↦ f ⟨y, hy⟩) (fun _ ↦ 0)

@[simp]
theorem extendZero_of_mem {E : Type*} {s : Set E} {F : Type*} [Zero F] (f : ↥s → F)
    {y : E} (hy : y ∈ s) : extendZero s f y = f ⟨y, hy⟩ := by
  unfold extendZero; exact dite_eq_left_of_eq_true (eq_true hy)

private theorem extendZero_zero {E : Type*} (s : Set E) {F : Type*} [Zero F] :
    extendZero s (0 : ↥s → F) = 0 := by
  funext y; unfold extendZero; by_cases hy : y ∈ s
  · rw [dite_eq_left_of_eq_true (eq_true hy)]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false hy)]; rfl

private theorem extendZero_add {E : Type*} {s : Set E} {F : Type*} [AddZeroClass F]
    (f g : ↥s → F) : extendZero s (f + g) = extendZero s f + extendZero s g := by
  funext y; unfold extendZero; by_cases hy : y ∈ s
  · simp [dite_eq_left_of_eq_true (eq_true hy)]
  · simp [dite_eq_right_of_eq_false (eq_false hy)]

private theorem extendZero_smul {E : Type*} {s : Set E} {F : Type*} [AddCommGroup F]
    [Module ℝ F] (c : ℝ) (f : ↥s → F) : extendZero s (c • f) = c • extendZero s f := by
  funext y; unfold extendZero; by_cases hy : y ∈ s
  · simp [dite_eq_left_of_eq_true (eq_true hy)]
  · simp [dite_eq_right_of_eq_false (eq_false hy)]

end ExtendZero

section C2Alpha

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The chartwise `C^{2,α}` jet Banach space on the `i`-th inner closed ball. -/
abbrev C2ChartFiber (A : PrecompactAtlas E M) (α : ℝ≥0) (i : Fin A.N) : Type _ :=
  (↥(A.innerClosedBall i) →ᵇ ℝ) ×
    (↥(A.innerClosedBall i) →ᵇ (E →L[ℝ] ℝ)) ×
    HolderSpace α ↥(A.innerClosedBall i) (E →L[ℝ] E →L[ℝ] ℝ)

/-- The finite product of chartwise `C^{2,α}` jet spaces. -/
abbrev C2ChartProd (A : PrecompactAtlas E M) (α : ℝ≥0) : Type _ :=
  ∀ i : Fin A.N, C2ChartFiber A α i

/-- The closed submodule of compatible `C^{2,α}` jets on the atlas `A`. -/
def c2CompatSubmodule (A : PrecompactAtlas E M) (α : ℝ≥0) :
    Submodule ℝ (C2ChartProd A α) where
  carrier := {J |
    (∀ (i j : Fin A.N) (y : ↥(A.innerClosedBall i)) (z : ↥(A.innerClosedBall j)),
      (A.chart i).symm y = (A.chart j).symm z → (J i).1 y = (J j).1 z) ∧
    (∀ (i : Fin A.N) (y : E) (hy : y ∈ A.innerBall i),
      HasFDerivAt (extendZero (A.innerClosedBall i) (J i).1)
        ((J i).2.1 ⟨y, ball_subset_closedBall hy⟩) y) ∧
    (∀ (i : Fin A.N) (y : E) (hy : y ∈ A.innerBall i),
      HasFDerivAt (extendZero (A.innerClosedBall i) (J i).2.1)
        ((J i).2.2 ⟨y, ball_subset_closedBall hy⟩) y)}
  zero_mem' := by
    refine ⟨fun _ _ _ _ _ ↦ rfl, fun i y hy ↦ ?_, fun i y hy ↦ ?_⟩
    · rw [show extendZero (A.innerClosedBall i) ((0 : C2ChartProd A α) i).1 = fun _ ↦ (0 : ℝ) from
        extendZero_zero (A.innerClosedBall i)]
      exact hasFDerivAt_const 0 y
    · rw [show extendZero (A.innerClosedBall i) ((0 : C2ChartProd A α) i).2.1 =
          fun _ ↦ (0 : E →L[ℝ] ℝ) from extendZero_zero (A.innerClosedBall i)]
      exact hasFDerivAt_const 0 y
  add_mem' {J K} hJ hK := by
    refine ⟨fun i j y z hyz ↦ ?_, fun i y hy ↦ ?_, fun i y hy ↦ ?_⟩
    · simp only [Pi.add_apply, Prod.fst_add, add_apply, hJ.1 i j y z hyz, hK.1 i j y z hyz]
    · rw [show extendZero (A.innerClosedBall i) (((J + K) i).1 : ↥(A.innerClosedBall i) → ℝ) =
          extendZero (A.innerClosedBall i) (J i).1 + extendZero (A.innerClosedBall i) (K i).1 from
        extendZero_add (J i).1 (K i).1]
      exact (hJ.2.1 i y hy).add (hK.2.1 i y hy)
    · rw [show extendZero (A.innerClosedBall i)
            (((J + K) i).2.1 : ↥(A.innerClosedBall i) → E →L[ℝ] ℝ) =
          extendZero (A.innerClosedBall i) (J i).2.1 +
            extendZero (A.innerClosedBall i) (K i).2.1 from
        extendZero_add (J i).2.1 (K i).2.1]
      exact (hJ.2.2 i y hy).add (hK.2.2 i y hy)
  smul_mem' c {J} hJ := by
    refine ⟨fun i j y z hyz ↦ ?_, fun i y hy ↦ ?_, fun i y hy ↦ ?_⟩
    · simp only [Pi.smul_apply, Prod.smul_fst, smul_apply, hJ.1 i j y z hyz]
    · rw [show extendZero (A.innerClosedBall i) (((c • J) i).1 : ↥(A.innerClosedBall i) → ℝ) =
          c • extendZero (A.innerClosedBall i) (J i).1 from
        extendZero_smul c (J i).1]
      exact (hJ.2.1 i y hy).const_smul c
    · rw [show extendZero (A.innerClosedBall i)
            (((c • J) i).2.1 : ↥(A.innerClosedBall i) → E →L[ℝ] ℝ) =
          c • extendZero (A.innerClosedBall i) (J i).2.1 from
        extendZero_smul c (J i).2.1]
      exact (hJ.2.2 i y hy).const_smul c

omit [NormedSpace ℝ E] in
private theorem tendstoUniformlyOn_extendZero {s t : Set E} (hts : t ⊆ s)
    {F : Type*} [NormedAddCommGroup F] {fn : ℕ → (↥s →ᵇ F)} {f : ↥s →ᵇ F}
    (hlim : Tendsto fn atTop (𝓝 f)) :
    TendstoUniformlyOn (fun n ↦ extendZero s (fn n)) (extendZero s f) atTop t := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  filter_upwards [eventually_ge_atTop N] with n hn y hy
  rw [extendZero_of_mem _ (hts hy), extendZero_of_mem _ (hts hy)]
  have hle : dist (f ⟨y, hts hy⟩) (fn n ⟨y, hts hy⟩) ≤ dist f (fn n) := by
    rw [dist_comm, dist_comm f (fn n)]
    exact BoundedContinuousFunction.dist_coe_le_dist (x := (⟨y, hts hy⟩ : ↥s))
  exact hle.trans_lt (by rw [dist_comm]; exact hN n hn)

theorem isClosed_c2CompatSubmodule (A : PrecompactAtlas E M) (α : ℝ≥0) :
    IsClosed (c2CompatSubmodule A α : Set (C2ChartProd A α)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro J j hJ hjlim
  have hval : ∀ i : Fin A.N, Tendsto (fun n ↦ (J n i).1) atTop (𝓝 (j i).1) := fun i ↦
    ((continuous_fst.comp (continuous_apply i : Continuous fun K : C2ChartProd A α ↦ K i)).tendsto
      j).comp hjlim
  have hdf : ∀ i : Fin A.N, Tendsto (fun n ↦ (J n i).2.1) atTop (𝓝 (j i).2.1) := fun i ↦
    ((continuous_fst.comp (continuous_snd.comp
      (continuous_apply i : Continuous fun K : C2ChartProd A α ↦ K i))).tendsto j).comp hjlim
  refine ⟨fun i j' y z hyz ↦ ?_, fun i y hy ↦ ?_, fun i y hy ↦ ?_⟩
  · have h1 : Tendsto (fun n ↦ (J n i).1 y) atTop (𝓝 ((j i).1 y)) :=
      ((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto (j i).1).comp (hval i)
    have h2 : Tendsto (fun n ↦ (J n j').1 z) atTop (𝓝 ((j j').1 z)) :=
      ((BoundedContinuousFunction.evalCLM ℝ z).continuous.tendsto (j j').1).comp (hval j')
    exact tendsto_nhds_unique h1 ((funext fun n ↦ (hJ n).1 i j' y z hyz) ▸ h2)
  · have h1 := hasFDerivAt_of_tendstoUniformlyOn
      (f := fun n ↦ extendZero (A.innerClosedBall i) (J n i).1)
      (f' := fun n ↦ extendZero (A.innerClosedBall i) (J n i).2.1)
      (g := extendZero (A.innerClosedBall i) (j i).1)
      (g' := extendZero (A.innerClosedBall i) (j i).2.1)
      isOpen_ball (tendstoUniformlyOn_extendZero ball_subset_closedBall (hdf i))
      (fun n z hz ↦ by
        rw [extendZero_of_mem _ (ball_subset_closedBall hz)]
        exact (hJ n).2.1 i z hz)
      (fun z hz ↦ (tendstoUniformlyOn_extendZero ball_subset_closedBall (hval i)).tendsto_at hz) hy
    rwa [extendZero_of_mem _ (ball_subset_closedBall hy)] at h1
  · have hddf : Tendsto (fun n ↦ ((J n i).2.2).toBoundedContinuousFunction) atTop
        (𝓝 ((j i).2.2).toBoundedContinuousFunction) := by
      have hcont : Continuous (fun K : C2ChartProd A α ↦
          ((K i).2.2).toBoundedContinuousFunction) := by
        simpa only [Function.comp_def, HolderSpace.toBoundedContinuousFunctionCLM_apply] using
          (HolderSpace.toBoundedContinuousFunctionCLM (α := α)
            (X := ↥(A.innerClosedBall i)) (Y := E →L[ℝ] E →L[ℝ] ℝ)).continuous.comp
          (continuous_snd.comp (continuous_snd.comp
            (continuous_apply i : Continuous fun K : C2ChartProd A α ↦ K i)))
      exact (hcont.tendsto j).comp hjlim
    have h2 := hasFDerivAt_of_tendstoUniformlyOn
      (f := fun n ↦ extendZero (A.innerClosedBall i) (J n i).2.1)
      (f' := fun n ↦ extendZero (A.innerClosedBall i) ((J n i).2.2).toBoundedContinuousFunction)
      (g := extendZero (A.innerClosedBall i) (j i).2.1)
      (g' := extendZero (A.innerClosedBall i) ((j i).2.2).toBoundedContinuousFunction)
      isOpen_ball (tendstoUniformlyOn_extendZero ball_subset_closedBall hddf)
      (fun n z hz ↦ by
        rw [extendZero_of_mem _ (ball_subset_closedBall hz),
          HolderSpace.toBoundedContinuousFunction_apply]
        exact (hJ n).2.2 i z hz)
      (fun z hz ↦ (tendstoUniformlyOn_extendZero ball_subset_closedBall (hdf i)).tendsto_at hz) hy
    rwa [extendZero_of_mem _ (ball_subset_closedBall hy),
      HolderSpace.toBoundedContinuousFunction_apply] at h2

/-- The global `C^{2,α}(M)` Banach space attached to a finite precompact atlas `A`. -/
def ManifoldC2Alpha (A : PrecompactAtlas E M) (α : ℝ≥0) : Type _ :=
  c2CompatSubmodule A α

namespace ManifoldC2Alpha

variable {A : PrecompactAtlas E M} {α : ℝ≥0}

instance instNormedAddCommGroup : NormedAddCommGroup (ManifoldC2Alpha A α) := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : ∀ i : Fin A.N, NormedAddCommGroup (C2ChartFiber A α i) := fun _ ↦ inferInstance
  change NormedAddCommGroup ↥(c2CompatSubmodule A α)
  infer_instance

instance instNormedSpace : NormedSpace ℝ (ManifoldC2Alpha A α) := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : ∀ i : Fin A.N, NormedAddCommGroup (C2ChartFiber A α i) := fun _ ↦ inferInstance
  let _ : ∀ i : Fin A.N, NormedSpace ℝ (C2ChartFiber A α i) := fun _ ↦ inferInstance
  change NormedSpace ℝ ↥(c2CompatSubmodule A α)
  infer_instance

instance instCompleteSpace : CompleteSpace (ManifoldC2Alpha A α) := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : CompleteSpace (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : ∀ i : Fin A.N, NormedAddCommGroup (C2ChartFiber A α i) := fun _ ↦ inferInstance
  let _ : ∀ i : Fin A.N, CompleteSpace (C2ChartFiber A α i) := fun _ ↦ inferInstance
  exact (isClosed_c2CompatSubmodule A α).completeSpace_coe

/-- The `i`-th chart value field of a `C^{2,α}` function. -/
def chartVal (u : ManifoldC2Alpha A α) (i : Fin A.N) : ↥(A.innerClosedBall i) →ᵇ ℝ := (u.1 i).1

/-- The `i`-th chart first-derivative field of a `C^{2,α}` function. -/
def chartFDeriv (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    ↥(A.innerClosedBall i) →ᵇ (E →L[ℝ] ℝ) := (u.1 i).2.1

/-- The `i`-th chart second-derivative Hölder field of a `C^{2,α}` function. -/
def chartSecondFDeriv (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    HolderSpace α ↥(A.innerClosedBall i) (E →L[ℝ] E →L[ℝ] ℝ) := (u.1 i).2.2

/-- Coerce an element of `C^{2,α}(M)` to its underlying global function `M → ℝ`. -/
instance instCoeFun : CoeFun (ManifoldC2Alpha A α) (fun _ ↦ M → ℝ) :=
  ⟨fun u x ↦ (u.1 (A.chartIndex x)).1
    ⟨A.chart (A.chartIndex x) x, A.mem_innerClosedBall_chartIndex x⟩⟩

@[simp]
theorem chartVal_apply (u : ManifoldC2Alpha A α) (i : Fin A.N) (y : ↥(A.innerClosedBall i)) :
    u.chartVal i y = u ((A.chart i).symm y) := by
  let x := (A.chart i).symm y
  exact u.2.1 i (A.chartIndex x) y _
    ((A.chart (A.chartIndex x)).left_inv (A.mem_source_chartIndex x)).symm

@[simp] theorem zero_apply (x : M) : (0 : ManifoldC2Alpha A α) x = 0 := rfl

@[simp] theorem add_apply (u v : ManifoldC2Alpha A α) (x : M) : (u + v) x = u x + v x := rfl

@[simp] theorem sub_apply (u v : ManifoldC2Alpha A α) (x : M) : (u - v) x = u x - v x := rfl

@[simp] theorem neg_apply (u : ManifoldC2Alpha A α) (x : M) : (-u) x = -u x := rfl

theorem smul_apply (c : ℝ) (u : ManifoldC2Alpha A α) (x : M) : (c • u) x = c * u x :=
  smul_eq_mul c (u x)

theorem norm_chartVal_le (u : ManifoldC2Alpha A α) (i : Fin A.N) : ‖u.chartVal i‖ ≤ ‖u‖ := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : ∀ j : Fin A.N, NormedAddCommGroup (C2ChartFiber A α j) := fun _ ↦ inferInstance
  exact (le_max_left _ _).trans ((norm_le_pi_norm u.1 i).trans_eq (Submodule.norm_coe u))

theorem norm_chartFDeriv_le (u : ManifoldC2Alpha A α) (i : Fin A.N) : ‖u.chartFDeriv i‖ ≤ ‖u‖ := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : ∀ j : Fin A.N, NormedAddCommGroup (C2ChartFiber A α j) := fun _ ↦ inferInstance
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans
    ((norm_le_pi_norm u.1 i).trans_eq (Submodule.norm_coe u))

theorem norm_chartSecondFDeriv_le (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    ‖u.chartSecondFDeriv i‖ ≤ ‖u‖ := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : ∀ j : Fin A.N, NormedAddCommGroup (C2ChartFiber A α j) := fun _ ↦ inferInstance
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans
    ((norm_le_pi_norm u.1 i).trans_eq (Submodule.norm_coe u))

theorem norm_le_iff {u : ManifoldC2Alpha A α} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ i : Fin A.N,
      ‖u.chartVal i‖ ≤ C ∧ ‖u.chartFDeriv i‖ ≤ C ∧ ‖u.chartSecondFDeriv i‖ ≤ C := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : ∀ j : Fin A.N, NormedAddCommGroup (C2ChartFiber A α j) := fun _ ↦ inferInstance
  change ‖u.1‖ ≤ C ↔ _
  rw [pi_norm_le_iff_of_nonneg hC]
  refine forall_congr' fun i ↦ ?_
  change max ‖u.chartVal i‖ (max ‖u.chartFDeriv i‖ ‖u.chartSecondFDeriv i‖) ≤ C ↔ _
  simp [max_le_iff]

theorem abs_apply_le_norm (u : ManifoldC2Alpha A α) (x : M) : |u x| ≤ ‖u‖ := by
  let i := A.chartIndex x
  let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
  have h1 : |u.chartVal i y| ≤ ‖u.chartVal i‖ := by
    simpa [Real.norm_eq_abs] using (u.chartVal i).norm_coe_le_norm y
  have h2 : u.chartVal i y = u x := by
    rw [chartVal_apply, (A.chart i).left_inv (A.mem_source_chartIndex x)]
  rw [← h2]; exact h1.trans (u.norm_chartVal_le i)

theorem c0Norm_le_norm (u : ManifoldC2Alpha A α) : c0Norm u ≤ ‖u‖ :=
  c0Norm_le_of_forall_abs_le (norm_nonneg u) u.abs_apply_le_norm

theorem contDiffOn_innerBall (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    ContDiffOn ℝ 2 (u ∘ (A.chart i).symm) (A.innerBall i) := by
  have heq : EqOn (extendZero (A.innerClosedBall i) (u.chartVal i))
      (u ∘ (A.chart i).symm) (A.innerBall i) := fun y hy ↦ by
    rw [extendZero_of_mem _ (ball_subset_closedBall hy)]
    exact u.chartVal_apply i ⟨y, ball_subset_closedBall hy⟩
  have hfd1 : ∀ (y : E) (hy : y ∈ A.innerBall i),
      HasFDerivAt (u ∘ (A.chart i).symm)
        (u.chartFDeriv i ⟨y, ball_subset_closedBall hy⟩) y := fun y hy ↦
    (u.2.2.1 i y hy).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.2 ⟨A.innerBall i, isOpen_ball.mem_nhds hy, heq.symm⟩)
  have heq1 : EqOn (extendZero (A.innerClosedBall i) (u.chartFDeriv i))
      (fderiv ℝ (u ∘ (A.chart i).symm)) (A.innerBall i) := fun y hy ↦ by
    rw [extendZero_of_mem _ (ball_subset_closedBall hy), (hfd1 y hy).fderiv]
  have hfd2 : ∀ (y : E) (hy : y ∈ A.innerBall i),
      HasFDerivAt (fderiv ℝ (u ∘ (A.chart i).symm))
        (u.chartSecondFDeriv i ⟨y, ball_subset_closedBall hy⟩) y := fun y hy ↦
    (u.2.2.2 i y hy).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.2 ⟨A.innerBall i, isOpen_ball.mem_nhds hy, heq1.symm⟩)
  have hcont2 : ContinuousOn (fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm))) (A.innerBall i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((u.chartSecondFDeriv i).continuous.comp
      (Continuous.subtype_mk continuous_subtype_val fun z : ↥(A.innerBall i) ↦
        ball_subset_closedBall z.2)).congr fun z ↦ (hfd2 z.1 z.2).fderiv.symm
  have hcd1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ (u ∘ (A.chart i).symm)) (A.innerBall i) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun y hy ↦ (hfd2 y hy).differentiableAt.differentiableWithinAt,
      fun h ↦ by norm_num at h, by simpa only [Nat.cast_zero, contDiffOn_zero] using hcont2⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨fun y hy ↦ (hfd1 y hy).differentiableAt.differentiableWithinAt,
    fun h ↦ by norm_num at h, by simpa using hcd1⟩

/-- Every element of `ManifoldC2Alpha A α` is globally `C^2` on `M`. -/
theorem contMDiff_two [IsManifold 𝓘(ℝ, E) ∞ M] (u : ManifoldC2Alpha A α) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (u : M → ℝ) := by
  intro x
  let i := A.chartIndex x
  have hxs : x ∈ (A.chart i).source := A.mem_source_chartIndex x
  have hxcs : x ∈ (chartAt E (A.pt i)).source := by rwa [← extChartAt_source (I := 𝓘(ℝ, E))]
  have hcd_at : ContDiffAt ℝ 2 (u ∘ (A.chart i).symm) (A.chart i x) :=
    (u.contDiffOn_innerBall i).contDiffAt (isOpen_ball.mem_nhds (A.mem_innerBall_chartIndex x))
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ((u ∘ (A.chart i).symm) ∘ A.chart i) x :=
    (contMDiffAt_iff_contDiffAt.2 hcd_at).comp x
      ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := A.pt i) hxcs).of_le
        (WithTop.coe_le_coe.2 le_top))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (A.pt i)).mem_nhds hxs] with z hz
  simp only [Function.comp_apply]
  rw [(A.chart i).left_inv hz]

theorem continuous [IsManifold 𝓘(ℝ, E) ∞ M] (u : ManifoldC2Alpha A α) : Continuous (u : M → ℝ) :=
  u.contMDiff_two.continuous

theorem contDiffOn_chart [IsManifold 𝓘(ℝ, E) ∞ M] (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    ContDiffOn ℝ 2 (u ∘ (A.chart i).symm) (A.chart i).target :=
  contMDiffOn_iff_contDiffOn.mp (u.contMDiff_two.comp_contMDiffOn
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i)).of_le (WithTop.coe_le_coe.2 le_top)))

@[simp]
theorem chartFDeriv_apply [IsManifold 𝓘(ℝ, E) ∞ M] (u : ManifoldC2Alpha A α) (i : Fin A.N)
    (y : ↥(A.innerClosedBall i)) : u.chartFDeriv i y = fderiv ℝ (u ∘ (A.chart i).symm) y := by
  have hcont_rhs : Continuous (fun z : ↥(A.innerClosedBall i) ↦
      fderiv ℝ (u ∘ (A.chart i).symm) z.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (((u.contDiffOn_chart i).continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target _)
        (by norm_num)).mono (A.innerClosedBall_subset_target i))
  have hclosed : IsClosed {z : ↥(A.innerClosedBall i) |
      u.chartFDeriv i z = fderiv ℝ (u ∘ (A.chart i).symm) z.1} :=
    isClosed_eq (u.chartFDeriv i).continuous hcont_rhs
  have hsub : {z : ↥(A.innerClosedBall i) | z.1 ∈ A.innerBall i} ⊆
      {z : ↥(A.innerClosedBall i) | u.chartFDeriv i z = fderiv ℝ (u ∘ (A.chart i).symm) z.1} := by
    intro z hz
    have heq : EqOn (extendZero (A.innerClosedBall i) (u.chartVal i))
        (u ∘ (A.chart i).symm) (A.innerBall i) := fun w hw ↦ by
      rw [extendZero_of_mem _ (ball_subset_closedBall hw)]
      exact u.chartVal_apply i ⟨w, ball_subset_closedBall hw⟩
    exact ((u.2.2.1 i z.1 hz).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.2
        ⟨A.innerBall i, isOpen_ball.mem_nhds hz, heq.symm⟩)).fderiv.symm
  exact hclosed.closure_subset_iff.2 hsub
    ((A.dense_innerBall_subtype i).closure_eq.symm ▸ mem_univ y)

@[simp]
theorem chartSecondFDeriv_apply [IsManifold 𝓘(ℝ, E) ∞ M] (u : ManifoldC2Alpha A α) (i : Fin A.N)
    (y : ↥(A.innerClosedBall i)) :
    u.chartSecondFDeriv i y = fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y := by
  have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (u ∘ (A.chart i).symm)) (A.chart i).target :=
    (u.contDiffOn_chart i).fderiv_of_isOpen (isOpen_extChartAt_target _) (by norm_num)
  have hcont_rhs : Continuous (fun z : ↥(A.innerClosedBall i) ↦
      fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) z.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((hcd1.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target _) le_rfl).mono
        (A.innerClosedBall_subset_target i))
  have hclosed : IsClosed {z : ↥(A.innerClosedBall i) |
      u.chartSecondFDeriv i z = fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) z.1} :=
    isClosed_eq (u.chartSecondFDeriv i).continuous hcont_rhs
  have hsub : {z : ↥(A.innerClosedBall i) | z.1 ∈ A.innerBall i} ⊆
      {z : ↥(A.innerClosedBall i) |
        u.chartSecondFDeriv i z = fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) z.1} := by
    intro z hz
    have heq : EqOn (extendZero (A.innerClosedBall i) (u.chartFDeriv i))
        (fderiv ℝ (u ∘ (A.chart i).symm)) (A.innerBall i) := fun w hw ↦ by
      rw [extendZero_of_mem _ (ball_subset_closedBall hw)]
      exact u.chartFDeriv_apply i ⟨w, ball_subset_closedBall hw⟩
    exact ((u.2.2.2 i z.1 hz).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.2
        ⟨A.innerBall i, isOpen_ball.mem_nhds hz, heq.symm⟩)).fderiv.symm
  exact hclosed.closure_subset_iff.2 hsub
    ((A.dense_innerBall_subtype i).closure_eq.symm ▸ mem_univ y)

@[ext]
theorem ext [IsManifold 𝓘(ℝ, E) ∞ M] {u v : ManifoldC2Alpha A α} (h : ∀ x, u x = v x) : u = v := by
  have hfun : (u : M → ℝ) = (v : M → ℝ) := funext h
  apply Subtype.ext; funext i; refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine BoundedContinuousFunction.ext fun y ↦ ?_
    change u.chartVal i y = v.chartVal i y; rw [chartVal_apply, chartVal_apply, hfun]
  · refine BoundedContinuousFunction.ext fun y ↦ ?_
    change u.chartFDeriv i y = v.chartFDeriv i y; rw [chartFDeriv_apply, chartFDeriv_apply, hfun]
  · refine HolderSpace.ext fun y ↦ ?_
    change u.chartSecondFDeriv i y = v.chartSecondFDeriv i y
    rw [chartSecondFDeriv_apply, chartSecondFDeriv_apply, hfun]

theorem holderOnWith_iteratedFDeriv_two_chart [IsManifold 𝓘(ℝ, E) ∞ M]
    (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    HolderOnWith (nnHolderNorm α (u.chartSecondFDeriv i : ↥(A.innerClosedBall i) → _)) α
      (iteratedFDeriv ℝ 2 (u ∘ (A.chart i).symm)) (A.innerClosedBall i) := by
  rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
  simpa only [chartSecondFDeriv_apply, Subtype.dist_eq] using
    (u.chartSecondFDeriv i).holderWith.dist_le ⟨y, hy⟩ ⟨z, hz⟩

/-- Continuous projection extracting the `i`-th chart second Fréchet derivative. -/
def chartSecondFDerivCLM (A : PrecompactAtlas E M) (α : ℝ≥0) (i : Fin A.N) :
    ManifoldC2Alpha A α →L[ℝ] HolderSpace α ↥(A.innerClosedBall i) (E →L[ℝ] E →L[ℝ] ℝ) :=
  let L : ManifoldC2Alpha A α →ₗ[ℝ] HolderSpace α ↥(A.innerClosedBall i) (E →L[ℝ] E →L[ℝ] ℝ) :=
    { toFun := fun u ↦ u.chartSecondFDeriv i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  L.mkContinuous 1 fun u ↦ by
    change ‖u.chartSecondFDeriv i‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using u.norm_chartSecondFDeriv_le i

@[simp]
theorem chartSecondFDerivCLM_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (i : Fin A.N)
    (u : ManifoldC2Alpha A α) : chartSecondFDerivCLM A α i u = u.chartSecondFDeriv i := by
  simp [chartSecondFDerivCLM]; rfl

theorem contDiffOn_three_ofSmooth [IsManifold 𝓘(ℝ, E) ∞ M] (A : PrecompactAtlas E M)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (i : Fin A.N) :
    ContDiffOn ℝ 3 (f ∘ (A.chart i).symm) (A.chart i).target :=
  contMDiffOn_iff_contDiffOn.mp ((f.contMDiff.comp_contMDiffOn
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i))).of_le (WithTop.coe_le_coe.2 le_top))

/-- Chart jet constructor for a smooth function `f : C^∞(M, ℝ)`. -/
def smoothChartJet [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (i : Fin A.N) : C2ChartFiber A α i :=
  let _ : CompactSpace ↥(A.innerClosedBall i) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcd : ContDiffOn ℝ 3 (f ∘ (A.chart i).symm) (A.chart i).target :=
    contDiffOn_three_ofSmooth A f i
  have hcd1 : ContDiffOn ℝ 2 (fderiv ℝ (f ∘ (A.chart i).symm)) (A.chart i).target :=
    hcd.fderiv_of_isOpen (isOpen_extChartAt_target _) (by norm_num)
  have hcd2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (f ∘ (A.chart i).symm))) (A.chart i).target :=
    hcd1.fderiv_of_isOpen (isOpen_extChartAt_target _) (by norm_num)
  let val : ↥(A.innerClosedBall i) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun y ↦ f ((A.chart i).symm y),
      continuousOn_iff_continuous_domRestrict.mp
        (hcd.continuousOn.mono (A.innerClosedBall_subset_target i))⟩
  let df : ↥(A.innerClosedBall i) →ᵇ (E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨fun y ↦ fderiv ℝ (f ∘ (A.chart i).symm) y,
      continuousOn_iff_continuous_domRestrict.mp
        (hcd1.continuousOn.mono (A.innerClosedBall_subset_target i))⟩
  let ddf_bcf : ↥(A.innerClosedBall i) →ᵇ (E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y ↦ fderiv ℝ (fderiv ℝ (f ∘ (A.chart i).symm)) y,
        continuousOn_iff_continuous_domRestrict.mp
          (hcd2.continuousOn.mono (A.innerClosedBall_subset_target i))⟩
  let ddf : HolderSpace α ↥(A.innerClosedBall i) (E →L[ℝ] E →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction ddf_bcf (by
      obtain ⟨C, hC⟩ := exists_holderOnWith_of_contDiffOn_closedBall
        (isOpen_extChartAt_target (A.pt i)) (A.rad_pos i) (A.innerClosedBall_subset_target i)
        hcd2 hα1
      exact ⟨C, fun y z ↦ hC y.1 y.2 z.1 z.2⟩)
  (val, df, ddf)

@[simp] theorem smoothChartJet_fst [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (i : Fin A.N) (y : ↥(A.innerClosedBall i)) :
    (smoothChartJet A α hα1 f i).1 y = f ((A.chart i).symm y) := by simp [smoothChartJet]

@[simp] theorem smoothChartJet_snd_fst [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (i : Fin A.N) (y : ↥(A.innerClosedBall i)) :
    (smoothChartJet A α hα1 f i).2.1 y = fderiv ℝ (f ∘ (A.chart i).symm) y := by
  simp [smoothChartJet]

@[simp] theorem smoothChartJet_snd_snd [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (i : Fin A.N) (y : ↥(A.innerClosedBall i)) :
    (smoothChartJet A α hα1 f i).2.2 y = fderiv ℝ (fderiv ℝ (f ∘ (A.chart i).symm)) y := by
  simp [smoothChartJet]

/-- Embed a smooth function `f : C^∞(M, ℝ)` into `ManifoldC2Alpha A α` for `α ≤ 1`. -/
def ofSmooth [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ManifoldC2Alpha A α :=
  ⟨fun i ↦ smoothChartJet A α hα1 f i, by
    refine ⟨fun i j y z hyz ↦ by rw [smoothChartJet_fst, smoothChartJet_fst, hyz],
      fun i y hy ↦ ?_, fun i y hy ↦ ?_⟩
    · have hcd := contDiffOn_three_ofSmooth A f i
      have hfd := ((hcd.contDiffAt ((isOpen_extChartAt_target _).mem_nhds
        (A.innerBall_subset_target i hy))).differentiableAt (by norm_num)).hasFDerivAt
      rw [smoothChartJet_snd_fst]
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [extendZero_of_mem _ (ball_subset_closedBall hz), smoothChartJet_fst]; rfl
    · have hcd1 : ContDiffOn ℝ 2 (fderiv ℝ (f ∘ (A.chart i).symm)) (A.chart i).target :=
        (contDiffOn_three_ofSmooth A f i).fderiv_of_isOpen (isOpen_extChartAt_target _)
          (by norm_num)
      have hfd := ((hcd1.contDiffAt ((isOpen_extChartAt_target _).mem_nhds
        (A.innerBall_subset_target i hy))).differentiableAt (by norm_num)).hasFDerivAt
      rw [smoothChartJet_snd_snd]
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [extendZero_of_mem _ (ball_subset_closedBall hz), smoothChartJet_snd_fst]⟩

theorem ofSmooth_apply [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) : ofSmooth A α hα1 f x = f x := by
  have h1 : (ofSmooth A α hα1 f).chartVal (A.chartIndex x)
      ⟨A.chart (A.chartIndex x) x, A.mem_innerClosedBall_chartIndex x⟩ =
      f ((A.chart (A.chartIndex x)).symm (A.chart (A.chartIndex x) x)) :=
    smoothChartJet_fst A α hα1 f (A.chartIndex x) _
  rw [chartVal_apply] at h1
  rwa [(A.chart (A.chartIndex x)).left_inv (A.mem_source_chartIndex x)] at h1

theorem lipschitzWith_chartVal [IsManifold 𝓘(ℝ, E) ∞ M]
    (u : ManifoldC2Alpha A α) (i : Fin A.N) : LipschitzWith ‖u.chartFDeriv i‖₊ (u.chartVal i) := by
  have hcd := u.contDiffOn_chart i
  have hlip : LipschitzOnWith ‖u.chartFDeriv i‖₊ (u ∘ (A.chart i).symm) (A.innerClosedBall i) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderivWithin_le
      (fun y hy ↦ ((hcd.contDiffAt ((isOpen_extChartAt_target _).mem_nhds
        (A.innerClosedBall_subset_target i hy))).differentiableAt
          (by norm_num)).differentiableWithinAt)
      (fun y hy ↦ ?_) (convex_closedBall _ _)
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_closedBall_pos _ (A.rad_pos i) y hy)
      ((hcd.contDiffAt ((isOpen_extChartAt_target _).mem_nhds
        (A.innerClosedBall_subset_target i hy))).differentiableAt (by norm_num)),
      ← u.chartFDeriv_apply i ⟨y, hy⟩, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact (u.chartFDeriv i).norm_coe_le_norm ⟨y, hy⟩
  intro y z
  simpa only [chartVal_apply, Function.comp_apply, Subtype.edist_eq] using hlip y.2 z.2

/-- Continuous linear map sending `C^{2,α}(M)` into chartwise `C^{0,1}` spaces. -/
def toChartLipschitzCLM [IsManifold 𝓘(ℝ, E) ∞ M] (A : PrecompactAtlas E M) (α : ℝ≥0) :
    ManifoldC2Alpha A α →L[ℝ] (∀ i : Fin A.N, HolderSpace 1 ↥(A.innerClosedBall i) ℝ) :=
  let L : ManifoldC2Alpha A α →ₗ[ℝ] (∀ i : Fin A.N, HolderSpace 1 ↥(A.innerClosedBall i) ℝ) :=
    { toFun := fun u i ↦ HolderSpace.ofBoundedContinuousFunction (u.chartVal i)
        (holderWith_one.2 (lipschitzWith_chartVal u i)).memHolder
      map_add' := fun u v ↦ by
        funext i; refine HolderSpace.ext fun y ↦ ?_
        simp only [Pi.add_apply, HolderSpace.add_apply,
          HolderSpace.ofBoundedContinuousFunction_apply]; rfl
      map_smul' := fun c u ↦ by
        funext i; refine HolderSpace.ext fun y ↦ ?_
        simp only [Pi.smul_apply, RingHom.id_apply, HolderSpace.smul_apply,
          HolderSpace.ofBoundedContinuousFunction_apply]; rfl }
  L.mkContinuous 2 fun u ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := u.norm_chartVal_le i
    have h2 : (nnHolderNorm 1 (u.chartVal i : ↥(A.innerClosedBall i) → ℝ) : ℝ) ≤ ‖u‖ :=
      (NNReal.coe_le_coe.2
        (holderWith_one.2 (lipschitzWith_chartVal u i)).nnholderNorm_le).trans
        (u.norm_chartFDeriv_le i)
    change ‖HolderSpace.ofBoundedContinuousFunction (u.chartVal i) _‖ ≤ _
    rw [HolderSpace.norm_def, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    linarith

@[simp]
theorem toChartLipschitzCLM_apply [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (u : ManifoldC2Alpha A α) (i : Fin A.N)
    (y : ↥(A.innerClosedBall i)) : toChartLipschitzCLM A α u i y = u.chartVal i y := by
  simp [toChartLipschitzCLM]

/-- Componentwise inclusion `Π i, HolderSpace 1 K_i ℝ →L Π i, HolderSpace α K_i ℝ` for `α ≤ 1`. -/
def chartInclusionCLM (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    (∀ i : Fin A.N, HolderSpace 1 ↥(A.innerClosedBall i) ℝ) →L[ℝ] C0ChartProd A α :=
  ContinuousLinearMap.pi fun i ↦
    (closedBallHolderOneToAlphaL (A.center i) (A.rad_pos i) hα1).comp (ContinuousLinearMap.proj i)

/-- The canonical continuous inclusion `toC0Alpha : C^{2,α}(M) →L C^{0,α}(M)` for `α ≤ 1`. -/
def toC0Alpha [IsManifold 𝓘(ℝ, E) ∞ M] (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) :
    ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α :=
  ((chartInclusionCLM A hα1).comp (toChartLipschitzCLM A α)).codRestrict
    (c0CompatSubmodule A α) fun u i j y z hyz ↦ by
      have hi : ((chartInclusionCLM A hα1).comp (toChartLipschitzCLM A α) u) i y =
          u.chartVal i y := by simp [chartInclusionCLM]
      have hj : ((chartInclusionCLM A hα1).comp (toChartLipschitzCLM A α) u) j z =
          u.chartVal j z := by simp [chartInclusionCLM]
      rw [hi, hj]; exact u.2.1 i j y z hyz

theorem toC0Alpha_apply [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) (u : ManifoldC2Alpha A α) (x : M) :
    toC0Alpha A α hα1 u x = u x := by
  have h1 : (toC0Alpha A α hα1 u).chartVal (A.chartIndex x)
      ⟨A.chart (A.chartIndex x) x, A.mem_innerClosedBall_chartIndex x⟩ =
      u.chartVal (A.chartIndex x)
        ⟨A.chart (A.chartIndex x) x, A.mem_innerClosedBall_chartIndex x⟩ := by
    change ((chartInclusionCLM A hα1).comp (toChartLipschitzCLM A α) u) (A.chartIndex x) _ = _
    simp [chartInclusionCLM]
  rw [ManifoldC0Alpha.chartVal_apply, chartVal_apply] at h1
  rwa [(A.chart (A.chartIndex x)).left_inv (A.mem_source_chartIndex x)] at h1

/-- **Compactness of `C^{2,α}(M) ↪ C^{0,α}(M)`** for `α < 1`. -/
theorem isCompactOperator_toC0Alpha [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α < 1) :
    IsCompactOperator (toC0Alpha A α hα1.le) := by
  have hcomp_prod : IsCompactOperator (chartInclusionCLM A hα1.le) := by
    let term : Fin A.N → (∀ i : Fin A.N, HolderSpace 1 ↥(A.innerClosedBall i) ℝ) →L[ℝ]
        C0ChartProd A α := fun i ↦
      (ContinuousLinearMap.single ℝ
          (fun j : Fin A.N ↦ HolderSpace α ↥(A.innerClosedBall j) ℝ) i).comp
        ((closedBallHolderOneToAlphaL (A.center i) (A.rad_pos i) hα1.le).comp
          (ContinuousLinearMap.proj i))
    have hsum : chartInclusionCLM A hα1.le = ∑ i : Fin A.N, term i := by
      ext F i y
      simp only [chartInclusionCLM, term, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, FunLike.coe_sum]
    have hterm : ∀ i : Fin A.N, IsCompactOperator (term i) := fun i ↦
      ((isCompactOperator_closedBallHolderOneToAlphaL (A.center i) (A.rad_pos i) hα1).comp_clm
        (ContinuousLinearMap.proj i :
          (∀ j : Fin A.N, HolderSpace 1 ↥(A.innerClosedBall j) ℝ) →L[ℝ]
            HolderSpace 1 ↥(A.innerClosedBall i) ℝ)).clm_comp
        (ContinuousLinearMap.single ℝ
          (fun j : Fin A.N ↦ HolderSpace α ↥(A.innerClosedBall j) ℝ) i)
    have hfin : ∀ s : Finset (Fin A.N), IsCompactOperator (∑ i ∈ s, ⇑(term i)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simpa using isCompactOperator_zero (M₁ := ∀ i : Fin A.N,
          HolderSpace 1 ↥(A.innerClosedBall i) ℝ) (M₂ := C0ChartProd A α)
      | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hterm a).add ih
    exact hfin Finset.univ
  have hcomp_emb : IsCompactOperator ((chartInclusionCLM A hα1.le).comp
      (toChartLipschitzCLM A α)) :=
    hcomp_prod.comp_clm (toChartLipschitzCLM A α)
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (toC0Alpha A α hα1.le : ManifoldC2Alpha A α →ₗ[ℝ] ManifoldC0Alpha A α) one_pos).2 ?_
  have htb := hcomp_emb.totallyBounded_image_closedBall 1
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, htimg, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded htb ε hε
  refine ⟨(Subtype.val : ManifoldC0Alpha A α → C0ChartProd A α) ⁻¹' t,
    htfin.preimage Subtype.val_injective.injOn, ?_⟩
  rintro f ⟨u, hu, rfl⟩
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (hcover ⟨u, hu, rfl⟩)
  obtain ⟨v, _, rfl⟩ := htimg hyt
  refine mem_iUnion₂.2 ⟨toC0Alpha A α hα1.le v, hyt, ?_⟩
  rw [mem_ball] at hy ⊢
  exact hy

end ManifoldC2Alpha

end C2Alpha

end BandoMabuchi
end TauCeti
