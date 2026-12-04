/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.HolderAtlas
public import TauCeti.Analysis.Holder.Bilinear
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Topology.MetricSpace.Holder

/-!
# Chart Patching and the Laplace–Beltrami Operator on Manifold Hölder Spaces

Building on `PrecompactAtlas`, `ManifoldC0Alpha`, and `ManifoldC2Alpha` from `HolderAtlas.lean`,
this file constructs:

* **Shared helpers**: metric/Hölder utilities and Lebesgue-covered chart transitions on
  `A.outerClosedBall i`.
* **Part 1 (`ChartPatching`)**: `ManifoldC0Alpha.exists_holderOnWith_outerClosedBall`, patching
  `C^{0,α}(M)` regularity onto doubled closed balls.
* **Part 2 (`LaplaceBeltrami`)**: explicit local coordinate formula
  `Δ_g u = ∑_{k,j} a^{kj} ∂_k ∂_j u + ∑_j b^j ∂_j u` (`laplaceBeltrami_comp_symm_eq`) and the
  bounded linear operator `laplaceBeltramiCLM : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α`.

The global interior Schauder a priori estimate is proved in `SchauderEstimate.lean`.
-/

@[expose] public section

noncomputable section

open scoped Manifold Topology NNReal ENNReal ContDiff Matrix BoundedContinuousFunction
open Metric Set Filter Topology Bundle

namespace TauCeti
namespace BandoMabuchi

/-! ### Shared Metric, Hölder, and Chart-Transition Helpers -/

section Helpers

/-- A Lipschitz function on a bounded-diameter set is `α`-Hölder for every `α ≤ 1`. -/
theorem holderOnWith_of_lipschitzOnWith_diam {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set X} {f : X → Y}
    {L D α : ℝ≥0} (hα1 : α ≤ 1) (hlip : LipschitzOnWith L f s)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    HolderOnWith (D ^ (1 - (α : ℝ)) * L) α f s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rcases eq_or_ne (dist x y) 0 with h0 | hne
  · have hfx := hlip.dist_le_mul x hx y hy
    rw [h0, mul_zero] at hfx; exact hfx.trans (by positivity)
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    have hsplit : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    have hpow : dist x y ^ (1 - (α : ℝ)) ≤ (D : ℝ) ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow dist_nonneg (hdiam x hx y hy) (sub_nonneg.2 (NNReal.coe_le_one.2 hα1))
    calc dist (f x) (f y)
        ≤ (L : ℝ) * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          rw [← hsplit]; exact hlip.dist_le_mul x hx y hy
      _ ≤ (L : ℝ) * ((D : ℝ) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
      _ = ((D ^ (1 - (α : ℝ)) * L : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

/-- Pointwise evaluation of a Hölder family of continuous linear maps at a fixed vector. -/
theorem holderOnWith_clm_apply {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} {L : X → E →L[ℝ] F} {K α : ℝ≥0} (hL : HolderOnWith K α L s) (v : E) :
    HolderOnWith (K * ‖v‖₊) α (fun x ↦ L x v) s :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [dist_eq_norm, ← sub_apply]
    calc ‖(L x - L y) v‖
        ≤ ‖L x - L y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((K : ℝ) * dist x y ^ (α : ℝ)) * ‖v‖ := by
          gcongr; simpa only [dist_eq_norm] using hL.dist_le hx hy
      _ = ((K * ‖v‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

/-- A `C^1` map on an open set `U ⊇ s` with `‖fderiv ℝ f x‖ ≤ B` on a convex set `s` of unique
differentiability is `B`-Lipschitz on `s`. -/
theorem lipschitzOnWith_of_contDiffOn_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U s : Set E} {f : E → F} {B : ℝ≥0} (hU : IsOpen U) (hsU : s ⊆ U)
    (hconv : Convex ℝ s) (huniq : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ 1 f U)
    (hB : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ B) : LipschitzOnWith B f s :=
  Convex.lipschitzOnWith_of_nnNorm_fderivWithin_le
    (fun x hx ↦ ((hf.contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt
      one_ne_zero).differentiableWithinAt)
    (fun x hx ↦ by
      rw [fderivWithin_eq_fderiv (huniq x hx)
        ((hf.contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt one_ne_zero),
        ← NNReal.coe_le_coe, coe_nnNorm]
      exact hB x hx) hconv

/-- Pointwise bound `|u x| ≤ c0Norm u` for any `u : ManifoldC2Alpha A α`. -/
theorem abs_apply_le_c0Norm_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {A : PrecompactAtlas E M} {α : ℝ≥0}
    (u : ManifoldC2Alpha A α) (x : M) : |u x| ≤ c0Norm u :=
  le_csSup ⟨‖u‖, by rintro _ ⟨y, rfl⟩; exact u.abs_apply_le_norm y⟩ ⟨x, rfl⟩

/-- Finite Lebesgue-covered smooth transition data on `A.outerClosedBall i`: every point is covered
by a ball `ball y (r y)` mapping into a shrunken subball of some `A.innerClosedBall (j y)`, with
uniform `C^2` and `α`-Hölder derivative bounds on the chart transitions. -/
theorem exists_outerClosedBall_transition_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N) :
    ∃ (t : Finset E) (j : E → Fin A.N) (r : E → ℝ) (δy δL : ℝ) (B₁ B₂ L₁ L₂ : ℝ≥0),
      t.Nonempty ∧ 0 < δy ∧ 0 < δL ∧
      (∀ y ∈ t, y ∈ A.outerClosedBall i) ∧
      (∀ z ∈ A.outerClosedBall i, ∃ y ∈ t, ball z δL ⊆ ball y (r y)) ∧
      (∀ y ∈ t,
        ball y (r y) ⊆ (A.chart i).target ∧
        (∀ z ∈ ball y (r y), (A.chart i).symm z ∈ (A.chart (j y)).source) ∧
        (∀ z ∈ ball y (r y), closedBall (A.chart (j y) ((A.chart i).symm z)) (2 * δy) ⊆
          A.innerClosedBall (j y)) ∧
        ContDiffOn ℝ 2 (A.chart (j y) ∘ (A.chart i).symm) (ball y (r y)) ∧
        LipschitzOnWith B₁ (A.chart (j y) ∘ (A.chart i).symm) (ball y (r y)) ∧
        (∀ z ∈ ball y (r y), ‖fderiv ℝ (A.chart (j y) ∘ (A.chart i).symm) z‖ ≤ B₁) ∧
        (∀ z ∈ ball y (r y), ‖fderiv ℝ (fderiv ℝ (A.chart (j y) ∘ (A.chart i).symm)) z‖ ≤ B₂) ∧
        HolderOnWith L₁ α (fderiv ℝ (A.chart (j y) ∘ (A.chart i).symm)) (ball y (r y)) ∧
        HolderOnWith L₂ α (fderiv ℝ (fderiv ℝ (A.chart (j y) ∘ (A.chart i).symm)))
          (ball y (r y))) := by
  classical
  have hlocal : ∀ y ∈ A.outerClosedBall i,
      ∃ (j : Fin A.N) (r δ : ℝ) (M₁ M₂ L₁ L₂ : ℝ≥0), 0 < r ∧ 0 < δ ∧
        ball y r ⊆ (A.chart i).target ∧
        (∀ z ∈ ball y r, (A.chart i).symm z ∈ (A.chart j).source) ∧
        (∀ z ∈ ball y r, closedBall (A.chart j ((A.chart i).symm z)) (2 * δ) ⊆
          A.innerClosedBall j) ∧
        ContDiffOn ℝ 2 (A.chart j ∘ (A.chart i).symm) (ball y r) ∧
        LipschitzOnWith M₁ (A.chart j ∘ (A.chart i).symm) (ball y r) ∧
        (∀ z ∈ ball y r, ‖fderiv ℝ (A.chart j ∘ (A.chart i).symm) z‖ ≤ M₁) ∧
        (∀ z ∈ ball y r, ‖fderiv ℝ (fderiv ℝ (A.chart j ∘ (A.chart i).symm)) z‖ ≤ M₂) ∧
        HolderOnWith L₁ α (fderiv ℝ (A.chart j ∘ (A.chart i).symm)) (ball y r) ∧
        HolderOnWith L₂ α (fderiv ℝ (fderiv ℝ (A.chart j ∘ (A.chart i).symm))) (ball y r) := by
    intro y hy
    obtain ⟨j, hxj, hxball⟩ := A.exists_chart_mem_innerBall ((A.chart i).symm y)
    have hlt : dist (A.chart j ((A.chart i).symm y)) (A.center j) < A.rad j := mem_ball.1 hxball
    let δ : ℝ := (A.rad j - dist (A.chart j ((A.chart i).symm y)) (A.center j)) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let W : Set E := (A.chart i).target ∩ (A.chart i).symm ⁻¹'
      ((A.chart j).source ∩ (A.chart j) ⁻¹' ball (A.center j) (A.rad j - 2 * δ))
    have hWopen : IsOpen W :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i)).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (A.pt i))
        ((continuousOn_extChartAt (I := 𝓘(ℝ, E)) (A.pt j)).isOpen_inter_preimage
          (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (A.pt j)) isOpen_ball)
    have hyW : y ∈ W := ⟨A.closedBall_two_subset_target i hy, hxj, by
      rw [mem_preimage, mem_ball]; dsimp [δ]; linarith⟩
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 hWopen y hyW
    have hcb : closedBall y (R / 2) ⊆ W := (closedBall_subset_ball (by linarith)).trans hRsub
    have htr : ContDiffOn ℝ 3 (A.chart j ∘ (A.chart i).symm) W :=
      contMDiffOn_iff_contDiffOn.mp (((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := A.pt j)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i)).mono inter_subset_left)
        (fun z hz ↦ by simpa only [mem_preimage, extChartAt_source] using hz.2.1)).of_le
          (WithTop.coe_le_coe.2 le_top))
    have htr1 := htr.fderiv_of_isOpen hWopen (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have htr2 := htr1.fderiv_of_isOpen hWopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall y (R / 2)).exists_bound_of_continuousOn
      (htr1.continuousOn.mono hcb)
    obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall y (R / 2)).exists_bound_of_continuousOn
      (htr2.continuousOn.mono hcb)
    obtain ⟨L₁, hL₁⟩ := exists_holderOnWith_of_contDiffOn_closedBall hWopen (half_pos hR) hcb
      (htr1.of_le (by norm_num)) hα1
    obtain ⟨L₂, hL₂⟩ := exists_holderOnWith_of_contDiffOn_closedBall hWopen (half_pos hR) hcb
      htr2 hα1
    have hlip := lipschitzOnWith_of_contDiffOn_bound hWopen (ball_subset_closedBall.trans hcb)
      (convex_ball y (R / 2)) isOpen_ball.uniqueDiffOn (htr.of_le (by norm_num))
      fun z hz ↦ (hB₁ z (ball_subset_closedBall hz)).trans (Real.le_coe_toNNReal B₁)
    refine ⟨j, R / 2, δ, B₁.toNNReal, B₂.toNNReal, L₁, L₂, half_pos hR, hδ,
      (ball_subset_closedBall.trans hcb).trans inter_subset_left,
      fun z hz ↦ (hcb (ball_subset_closedBall hz)).2.1, fun z hz w hw ↦ ?_,
      (htr.of_le (by norm_num)).mono (ball_subset_closedBall.trans hcb), hlip,
      fun z hz ↦ (hB₁ z (ball_subset_closedBall hz)).trans (Real.le_coe_toNNReal B₁),
      fun z hz ↦ (hB₂ z (ball_subset_closedBall hz)).trans (Real.le_coe_toNNReal B₂),
      hL₁.mono ball_subset_closedBall, hL₂.mono ball_subset_closedBall⟩
    have hz_in : dist (A.chart j ((A.chart i).symm z)) (A.center j) < A.rad j - 2 * δ :=
      mem_ball.1 (hcb (ball_subset_closedBall hz)).2.2
    rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle w (A.chart j ((A.chart i).symm z)) (A.center j)]
  choose! jDep r δ M₁ M₂ L₁ L₂ hr hδ htar hsrc hball hcd hlip hM₁ hM₂ hL₁ hL₂ using hlocal
  let j : E → Fin A.N := fun y ↦ if hy : y ∈ A.outerClosedBall i then jDep y hy else i
  have hK : IsCompact (A.outerClosedBall i) := isCompact_closedBall _ _
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun y ↦ ball y (r y))
    (fun y hy ↦ ball_mem_nhds y (hr y hy))
  have htne : t.Nonempty := by
    obtain ⟨y, hyt, _⟩ := mem_iUnion₂.1 (hcover (mem_closedBall_self (by linarith [A.rad_pos i])))
    exact ⟨y, hyt⟩
  obtain ⟨δL, hδL, hδLK⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun y : t ↦ ball (y : E) (r y)) (fun _ ↦ isOpen_ball) fun z hz ↦ by
      obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (hcover hz)
      exact mem_iUnion.2 ⟨⟨y, hyt⟩, hzy⟩
  let δy : ℝ := t.inf' htne δ
  refine ⟨t, j, r, δy, δL, t.sup M₁, t.sup M₂, t.sup L₁, t.sup L₂, htne,
    (Finset.lt_inf'_iff htne).2 fun y hyt ↦ hδ y (htK y hyt), hδL, htK,
    fun z hz ↦ by obtain ⟨⟨y, hyt⟩, hsub⟩ := hδLK z hz; exact ⟨y, hyt, hsub⟩,
    fun y hyt ↦ ?_⟩
  have hyK := htK y hyt
  have hjy : j y = jDep y hyK := by simp only [j, hyK, ↓reduceDIte]
  have hδle : δy ≤ δ y := Finset.inf'_le _ hyt
  rw [hjy]
  refine ⟨htar y hyK, hsrc y hyK,
    fun z hz ↦ (closedBall_subset_closedBall (by linarith : 2 * δy ≤ 2 * δ y)).trans
      (hball y hyK z hz),
    hcd y hyK, (hlip y hyK).weaken (Finset.le_sup hyt),
    fun z hz ↦ (hM₁ y hyK z hz).trans (NNReal.coe_le_coe.2 (Finset.le_sup hyt)),
    fun z hz ↦ (hM₂ y hyK z hz).trans (NNReal.coe_le_coe.2 (Finset.le_sup hyt)),
    (hL₁ y hyK).mono_const (Finset.le_sup hyt),
    (hL₂ y hyK).mono_const (Finset.le_sup hyt)⟩

end Helpers

/-! ### Part 1: Chart Patching for `C^{0,α}(M)` -/

section ChartPatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Chart patching for `C^{0,α}(M)`**: on every doubled closed ball `outerClosedBall i`, the
chart pullback of any `f : ManifoldC0Alpha A α` is `α`-Hölder with constant `K * ‖f‖₊`. -/
theorem ManifoldC0Alpha.exists_holderOnWith_outerClosedBall
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N) :
    ∃ K : ℝ≥0, ∀ f : ManifoldC0Alpha A α,
      HolderOnWith (K * ‖f‖₊) α (f ∘ (A.chart i).symm) (A.outerClosedBall i) := by
  obtain ⟨_, j, r, δy, δL, B₁, _, _, _, _, hδy, hδL, _, hLeb, hdata⟩ :=
    exists_outerClosedBall_transition_cover A hα1 i
  let δ : ℝ≥0 := ⟨δL, hδL.le⟩
  refine ⟨B₁ ^ (α : ℝ) + 2 * δ ^ (-(α : ℝ)), fun f ↦ ?_⟩
  have hpatch : HolderOnWith (B₁ ^ (α : ℝ) * ‖f‖₊ + (2 * ‖f‖₊) * δ ^ (-(α : ℝ))) α
      (f ∘ (A.chart i).symm) (A.outerClosedBall i) := by
    refine HolderOnWith.of_dist_lt_of_dist_le (show (0 : ℝ≥0) < δ from hδL)
      (fun z hz w hw hzw ↦ ?_) (fun z hz w hw ↦ ?_)
    · obtain ⟨y, hyt, hyball⟩ := hLeb z hz
      have ⟨_, hsrc, hball, _, hlip, _, _, _, _⟩ := hdata y hyt
      have hzy : z ∈ ball y (r y) := hyball (mem_ball_self hδL)
      have hwy : w ∈ ball y (r y) := hyball (by rwa [mem_ball, dist_comm])
      have hmaps : MapsTo (A.chart (j y) ∘ (A.chart i).symm) (ball y (r y))
          (A.innerClosedBall (j y)) := fun u hu ↦ hball u hu (mem_closedBall_self (by linarith))
      have hcomp := (f.holderOnWith_chart (j y)).comp hlip.holderOnWith hmaps
      rw [mul_one, mul_comm ‖f‖₊] at hcomp
      change dist ((f : M → ℝ) ((A.chart i).symm z)) ((f : M → ℝ) ((A.chart i).symm w)) ≤ _
      rw [← (A.chart (j y)).left_inv (hsrc z hzy), ← (A.chart (j y)).left_inv (hsrc w hwy)]
      exact hcomp.dist_le hzy hwy
    · rw [Function.comp_apply, Function.comp_apply, Real.dist_eq]
      calc |f ((A.chart i).symm z) - f ((A.chart i).symm w)|
          ≤ |f ((A.chart i).symm z)| + |f ((A.chart i).symm w)| := abs_sub _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.abs_apply_le_norm _) (f.abs_apply_le_norm _)
        _ = ((2 * ‖f‖₊ : ℝ≥0) : ℝ) := by push_cast; ring
  exact hpatch.mono_const (le_of_eq (by ring))

end ChartPatching

/-! ### Part 2: Coordinate Laplace–Beltrami Formula and Bounded Operator `C^{2,α} →L C^{0,α}` -/

section LaplaceBeltrami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Principal-part coefficient `a^{kj}(y) = g^{kj}(e_p⁻¹(y))` of the Laplace–Beltrami operator. -/
def laplaceCoeffA (p : M) (y : E) (k j : Fin (Module.finrank ℝ E)) : ℝ :=
  Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p ((extChartAt 𝓘(ℝ, E) p).symm y) k j

/-- First-order drift coefficient `b^j(y) = ρ(e_p⁻¹(y))⁻¹ ∑_k ∂_k(ρ(e_p⁻¹(·)) a^{kj})(y)`. -/
def laplaceCoeffB (p : M) (y : E) (j : Fin (Module.finrank ℝ E)) : ℝ :=
  (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p ((extChartAt 𝓘(ℝ, E) p).symm y))⁻¹ *
    ∑ k : Fin (Module.finrank ℝ E),
      fderiv ℝ (fun z : E ↦
        TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p ((extChartAt 𝓘(ℝ, E) p).symm z) *
          laplaceCoeffA (E := E) p z k j) y (Module.finBasis ℝ E k)

omit [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Any point in `(extChartAt 𝓘(ℝ, E) p).target` maps under `symm` into the tangent-bundle
trivialization `baseSet`. -/
theorem map_target_mem_baseSet (p : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    (extChartAt 𝓘(ℝ, E) p).symm y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hy

theorem contDiffOn_laplaceCoeffA (p : M) (k j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun y : E ↦ laplaceCoeffA (E := E) p y k j)
      (extChartAt 𝓘(ℝ, E) p).target := by
  let _ : IsManifold 𝓘(ℝ, E) ((∞ : ℕ∞ω) + 1) M := by
    simpa [WithTop.top_add] using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  exact contMDiffOn_iff_contDiffOn.mp <|
    (Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := 𝓘(ℝ, E)) p k j).comp
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p) fun _ hy ↦ map_target_mem_baseSet p hy

theorem contDiffOn_chartVolumeDensity_comp_symm (p : M) :
    ContDiffOn ℝ ∞ (fun y : E ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p
      ((extChartAt 𝓘(ℝ, E) p).symm y)) (extChartAt 𝓘(ℝ, E) p).target := by
  let _ : IsManifold 𝓘(ℝ, E) ((∞ : ℕ∞ω) + 1) M := by
    simpa [WithTop.top_add] using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  exact contMDiffOn_iff_contDiffOn.mp <|
    (TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) p).comp
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p) fun _ hy ↦ map_target_mem_baseSet p hy

theorem contDiffOn_laplaceCoeffB (p : M) (j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun y : E ↦ laplaceCoeffB (E := E) p y j)
      (extChartAt 𝓘(ℝ, E) p).target := by
  have hρ := contDiffOn_chartVolumeDensity_comp_symm (E := E) p
  refine (hρ.inv fun _ hy ↦
    (TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ, E)) p (map_target_mem_baseSet p hy)).ne').mul
    (ContDiffOn.sum fun k _ ↦ ((hρ.mul (contDiffOn_laplaceCoeffA (E := E) p k j)).fderiv_of_isOpen
      (isOpen_extChartAt_target p) (by simp)).clm_apply contDiffOn_const)

/-- **Coordinate expression of the Laplace–Beltrami operator.** For any `C^2` function `u : M → ℝ`
and `y ∈ (extChartAt 𝓘(ℝ, E) p).target`,
`Δ_g u (e_p⁻¹ y) = ∑_{k,j} a^{kj}(y) ∂_k ∂_j (u ∘ e_p⁻¹)(y) + ∑_j b^j(y) ∂_j (u ∘ e_p⁻¹)(y)`. -/
theorem laplaceBeltrami_comp_symm_eq (p : M) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u ((extChartAt 𝓘(ℝ, E) p).symm y) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        laplaceCoeffA (E := E) p y k j *
          fderiv ℝ (fderiv ℝ (u ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y
            (Module.finBasis ℝ E k) (Module.finBasis ℝ E j) +
      ∑ j : Fin (Module.finrank ℝ E),
        laplaceCoeffB (E := E) p y j *
          fderiv ℝ (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) y (Module.finBasis ℝ E j) := by
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold 𝓘(ℝ, E) ((1 : ℕ∞ω) + 1) M := by
    convert (inferInstance : IsManifold 𝓘(ℝ, E) 2 M) using 1; norm_num
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.2 le_top)
  let e := extChartAt 𝓘(ℝ, E) p
  let x : M := e.symm y
  have hxcs : x ∈ (chartAt E p).source := by
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using e.map_target hy
  have hxbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet :=
    map_target_mem_baseSet p hy
  have hgrad_md : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun z ↦ (⟨z, TauCeti.Manifold.mgradient 𝓘(ℝ, E) u z⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    TauCeti.Manifold.contMDiff_mgradient (by simpa [show ((1 : ℕ∞ω) + 1) = 2 by norm_num] using hu)
  have hdiv := TauCeti.chartVolumeDensity_mul_divergence (I := 𝓘(ℝ, E))
    (X := TauCeti.Manifold.mgradient 𝓘(ℝ, E) u) p hxbase (hgrad_md.mdifferentiable one_ne_zero x)
  have hρpos : 0 < TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p x :=
    TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ, E)) p hxbase
  have hcoeff_eq : ∀ (k : Fin (Module.finrank ℝ E)) {w : M}, w ∈ (chartAt E p).source →
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).localFrameCoeff 𝓘(ℝ, E)
        (Module.finBasis ℝ E) k w (TauCeti.Manifold.mgradient 𝓘(ℝ, E) u w) =
      ∑ j : Fin (Module.finrank ℝ E),
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p w k j *
          fderiv ℝ (u ∘ e.symm) (e w) (Module.finBasis ℝ E j) := by
    intro k w hws
    have hwbase : w ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    rw [TauCeti.Manifold.mgradient_def,
      Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := 𝓘(ℝ, E)) p hws, map_sum]
    have hdelta : ∀ l : Fin (Module.finrank ℝ E),
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).localFrameCoeff 𝓘(ℝ, E)
          (Module.finBasis ℝ E) k w (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) p l w) =
          if k = l then 1 else 0 := fun l ↦ by
      rw [Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source (I := 𝓘(ℝ, E)) p hws l]
      exact TauCeti.Manifold.localFrameCoeff_basisAt (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
        hwbase k l
    simp only [map_smul, smul_eq_mul, hdelta, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Riemannian.Tensor.mvfderiv_chartLocalFrame (I := 𝓘(ℝ, E)) p hws
      (hu.mdifferentiable (by norm_num) w) j]
  have hu_cd : ContDiffOn ℝ 2 (u ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).of_le (WithTop.coe_le_coe.2 le_top)))
  have hρ_cd : ContDiffOn ℝ 1
      (fun z : E ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm z)) e.target :=
    (contDiffOn_chartVolumeDensity_comp_symm (E := E) p).of_le (WithTop.coe_le_coe.2 le_top)
  have hdu_diff : DifferentiableAt ℝ (fderiv ℝ (u ∘ e.symm)) y :=
    ((hu_cd.fderiv_of_isOpen (isOpen_extChartAt_target p) (by norm_num)).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy)).differentiableAt one_ne_zero
  have hterm : ∀ k : Fin (Module.finrank ℝ E),
      mvfderiv 𝓘(ℝ, E) (fun z ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p z *
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).localFrameCoeff 𝓘(ℝ, E)
          (Module.finBasis ℝ E) k z (TauCeti.Manifold.mgradient 𝓘(ℝ, E) u z)) x
        (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) p k x) =
      ∑ j : Fin (Module.finrank ℝ E),
        (fderiv ℝ (fun z : E ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm z) *
            laplaceCoeffA (E := E) p z k j) y (Module.finBasis ℝ E k) *
            fderiv ℝ (u ∘ e.symm) y (Module.finBasis ℝ E j) +
          TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p x * laplaceCoeffA (E := E) p y k j *
            fderiv ℝ (fderiv ℝ (u ∘ e.symm)) y
              (Module.finBasis ℝ E k) (Module.finBasis ℝ E j)) := by
    intro k
    have hρ_md := ((TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := 1) p).contMDiffAt
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).open_baseSet.mem_nhds
        hxbase)).mdifferentiableAt one_ne_zero
    have hlc_md := mdifferentiableAt_localFrameCoeff (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) hxbase
      (hgrad_md.mdifferentiable one_ne_zero x) k
    have hprod_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦
        TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p z *
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).localFrameCoeff 𝓘(ℝ, E)
            (Module.finBasis ℝ E) k z (TauCeti.Manifold.mgradient 𝓘(ℝ, E) u z)) x :=
      hρ_md.mul hlc_md
    rw [Riemannian.Tensor.mvfderiv_chartLocalFrame (I := 𝓘(ℝ, E)) p hxcs hprod_md k,
      e.right_inv hy]
    have hev : ((fun z ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p z *
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).localFrameCoeff 𝓘(ℝ, E)
          (Module.finBasis ℝ E) k z (TauCeti.Manifold.mgradient 𝓘(ℝ, E) u z)) ∘ e.symm) =ᶠ[𝓝 y]
        fun z : E ↦ ∑ j : Fin (Module.finrank ℝ E),
          (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm z) *
            laplaceCoeffA (E := E) p z k j) *
            fderiv ℝ (u ∘ e.symm) z (Module.finBasis ℝ E j) := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).mem_nhds hy] with z hz
      have hzs : e.symm z ∈ (chartAt E p).source := by
        simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using e.map_target hz
      simp only [Function.comp_apply]
      rw [hcoeff_eq k hzs, e.right_inv hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm z) *
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p (e.symm z) k j) * _
      ring
    have hρa_diff : ∀ j : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (fun z : E ↦
        TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p (e.symm z) *
          laplaceCoeffA (E := E) p z k j) y := fun j ↦
      ((hρ_cd.mul ((contDiffOn_laplaceCoeffA (E := E) p k j).of_le
        (WithTop.coe_le_coe.2 le_top))).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hy)).differentiableAt one_ne_zero
    rw [hev.fderiv_eq, fderiv_fun_sum (fun j _ ↦
      (hρa_diff j).fun_mul (hdu_diff.clm_apply (differentiableAt_const _))), sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfd_du : HasFDerivAt (fun z : E ↦ fderiv ℝ (u ∘ e.symm) z (Module.finBasis ℝ E j))
        ((ContinuousLinearMap.apply ℝ ℝ (Module.finBasis ℝ E j)).comp
          (fderiv ℝ (fderiv ℝ (u ∘ e.symm)) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ (Module.finBasis ℝ E j)).hasFDerivAt.comp y
        hdu_diff.hasFDerivAt
    rw [((hρa_diff j).hasFDerivAt.fun_mul hfd_du).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    ring
  refine mul_left_cancel₀ hρpos.ne' ?_
  rw [TauCeti.Manifold.laplaceBeltrami_def]
  change TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) p x *
    TauCeti.Manifold.divergence 𝓘(ℝ, E) (TauCeti.Manifold.mgradient 𝓘(ℝ, E) u) x = _
  rw [hdiv]; simp_rw [hterm, Finset.sum_add_distrib]
  rw [mul_add, Finset.mul_sum]
  conv_rhs => enter [1, 2, k]; rw [Finset.mul_sum]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [laplaceCoeffB, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hρpos.ne', one_mul, Finset.sum_mul]

omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Restrict a `C^1` function on `(A.chart i).target` to `HolderSpace α K_i ℝ`. -/
def chartCoeffHolder (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.N) {g : E → ℝ} (hg : ContDiffOn ℝ 1 g (A.chart i).target) :
    HolderSpace α ↥(A.innerClosedBall i) ℝ :=
  let _ : CompactSpace ↥(A.innerClosedBall i) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨fun y ↦ g y.1,
      continuousOn_iff_continuous_domRestrict.mp
        (hg.continuousOn.mono (A.innerClosedBall_subset_target i))⟩)
    (by
      obtain ⟨C, hC⟩ := exists_holderOnWith_of_contDiffOn_closedBall
        (isOpen_extChartAt_target (A.pt i)) (A.rad_pos i) (A.innerClosedBall_subset_target i)
        hg hα1
      exact ⟨C, fun y z ↦ hC y.1 y.2 z.1 z.2⟩)

omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
@[simp]
theorem chartCoeffHolder_apply (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.N) {g : E → ℝ} (hg : ContDiffOn ℝ 1 g (A.chart i).target)
    (y : ↥(A.innerClosedBall i)) : chartCoeffHolder A hα1 i hg y = g y.1 := by
  simp [chartCoeffHolder]; rfl

omit [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Directional derivative `y ↦ Du(y)(v)` is Lipschitz on `A.innerClosedBall i`. -/
theorem lipschitzWith_chartFDeriv_apply (A : PrecompactAtlas E M) {α : ℝ≥0}
    (u : ManifoldC2Alpha A α) (i : Fin A.N) (v : E) :
    LipschitzWith (‖u.chartSecondFDeriv i‖₊ * ‖v‖₊)
      (fun y : ↥(A.innerClosedBall i) ↦ u.chartFDeriv i y v) := by
  have hcd1 : ContDiffOn ℝ 1 (fun z : E ↦ fderiv ℝ (u ∘ (A.chart i).symm) z v) (A.chart i).target :=
    ((u.contDiffOn_chart i).fderiv_of_isOpen (isOpen_extChartAt_target _) (by norm_num)).clm_apply
      contDiffOn_const
  have hlipOn := lipschitzOnWith_of_contDiffOn_bound (isOpen_extChartAt_target _)
    (A.innerClosedBall_subset_target i) (convex_closedBall _ _)
    (uniqueDiffOn_closedBall_pos _ (A.rad_pos i)) hcd1 fun y hy ↦ by
      have hfd_at : HasFDerivAt (fun z : E ↦ fderiv ℝ (u ∘ (A.chart i).symm) z v)
          ((ContinuousLinearMap.apply ℝ ℝ v).comp
            (fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y)) y :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
          ((((u.contDiffOn_chart i).fderiv_of_isOpen (isOpen_extChartAt_target _)
            (by norm_num)).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
              (A.innerClosedBall_subset_target i hy))).differentiableAt one_ne_zero).hasFDerivAt
      rw [hfd_at.fderiv]
      calc ‖(ContinuousLinearMap.apply ℝ ℝ v).comp
              (fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y)‖
          ≤ ‖ContinuousLinearMap.apply ℝ ℝ v‖ *
              ‖fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖v‖ * ‖u.chartSecondFDeriv i‖ := by
            gcongr
            · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦ by
                simpa [mul_comm] using L.le_opNorm v
            · rw [← u.chartSecondFDeriv_apply i ⟨y, hy⟩]
              exact (u.chartSecondFDeriv i).norm_apply_le ⟨y, hy⟩
        _ = ((‖u.chartSecondFDeriv i‖₊ * ‖v‖₊ : ℝ≥0) : ℝ) := by push_cast; ring
  intro y z
  simpa only [ManifoldC2Alpha.chartFDeriv_apply, Subtype.edist_eq] using hlipOn y.2 z.2

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Bounded linear map extracting `y ↦ (Du_i y) v` into `HolderSpace 1 K_i ℝ`. -/
def chartFDerivApplyH1CLM (A : PrecompactAtlas E M) (α : ℝ≥0) (i : Fin A.N) (v : E) :
    ManifoldC2Alpha A α →L[ℝ] HolderSpace 1 ↥(A.innerClosedBall i) ℝ :=
  let _ : CompactSpace ↥(A.innerClosedBall i) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let toBCF : ManifoldC2Alpha A α → (↥(A.innerClosedBall i) →ᵇ ℝ) := fun u ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun y ↦ u.chartFDeriv i y v,
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (u.chartFDeriv i).continuous⟩
  let hmem : ∀ u : ManifoldC2Alpha A α, MemHolder 1 (toBCF u : ↥(A.innerClosedBall i) → ℝ) :=
    fun u ↦ (holderWith_one.2 (lipschitzWith_chartFDeriv_apply A u i v)).memHolder
  let L : ManifoldC2Alpha A α →ₗ[ℝ] HolderSpace 1 ↥(A.innerClosedBall i) ℝ :=
    { toFun := fun u ↦ HolderSpace.ofBoundedContinuousFunction (toBCF u) (hmem u)
      map_add' := fun u w ↦ HolderSpace.ext fun y ↦ by
        simp only [HolderSpace.ofBoundedContinuousFunction_apply, HolderSpace.add_apply]; rfl
      map_smul' := fun c u ↦ HolderSpace.ext fun y ↦ by
        simp only [HolderSpace.ofBoundedContinuousFunction_apply, HolderSpace.smul_apply]; rfl }
  L.mkContinuous (2 * ‖v‖) fun u ↦ by
    have hsup : ‖toBCF u‖ ≤ ‖v‖ * ‖u‖ :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun y ↦
        ((u.chartFDeriv i y).le_opNorm v).trans <| by
          have h1 := ((u.chartFDeriv i).norm_coe_le_norm y).trans (u.norm_chartFDeriv_le i)
          rw [mul_comm]; gcongr
    have hlip_nn : (nnHolderNorm 1 (toBCF u : ↥(A.innerClosedBall i) → ℝ) : ℝ) ≤ ‖v‖ * ‖u‖ := by
      have h1 : (nnHolderNorm 1 (fun y : ↥(A.innerClosedBall i) ↦ u.chartFDeriv i y v) : ℝ) ≤
          ‖u.chartSecondFDeriv i‖ * ‖v‖ := by
        exact_mod_cast (holderWith_one.2 (lipschitzWith_chartFDeriv_apply A u i v)).nnholderNorm_le
      change (nnHolderNorm 1 (fun y : ↥(A.innerClosedBall i) ↦ u.chartFDeriv i y v) : ℝ) ≤ _
      exact h1.trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (u.norm_chartSecondFDeriv_le i) (norm_nonneg _))
    change ‖HolderSpace.ofBoundedContinuousFunction (toBCF u) (hmem u)‖ ≤ _
    rw [HolderSpace.norm_def, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    linarith

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
@[simp]
theorem chartFDerivApplyH1CLM_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (i : Fin A.N) (v : E)
    (u : ManifoldC2Alpha A α) (y : ↥(A.innerClosedBall i)) :
    chartFDerivApplyH1CLM A α i v u y = u.chartFDeriv i y v := by
  simp [chartFDerivApplyH1CLM]

/-- Chartwise Laplace–Beltrami operator `ManifoldC2Alpha A α →L HolderSpace α K_i ℝ`. -/
def chartLaplaceBeltramiCLM (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) (i : Fin A.N) :
    ManifoldC2Alpha A α →L[ℝ] HolderSpace α ↥(A.innerClosedBall i) ℝ :=
  let mulH := (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (α := α) (X := ↥(A.innerClosedBall i))
  (∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (mulH (chartCoeffHolder A hα1 i ((contDiffOn_laplaceCoeffA (E := E) (A.pt i) k j).of_le
      (WithTop.coe_le_coe.2 le_top)))).comp
      ((HolderSpace.compLeftL (α := α)
        ((ContinuousLinearMap.apply ℝ ℝ (Module.finBasis ℝ E j)).comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (Module.finBasis ℝ E k)))).comp
        (ManifoldC2Alpha.chartSecondFDerivCLM A α i))) +
  (∑ j : Fin (Module.finrank ℝ E),
    (mulH (chartCoeffHolder A hα1 i ((contDiffOn_laplaceCoeffB (E := E) (A.pt i) j).of_le
      (WithTop.coe_le_coe.2 le_top)))).comp
      ((closedBallHolderOneToAlphaL (A.center i) (A.rad_pos i) hα1).comp
        (chartFDerivApplyH1CLM A α i (Module.finBasis ℝ E j))))

theorem chartLaplaceBeltramiCLM_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (i : Fin A.N) (u : ManifoldC2Alpha A α) (y : ↥(A.innerClosedBall i)) :
    chartLaplaceBeltramiCLM A α hα1 i u y =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u ((A.chart i).symm y) := by
  have hsumH : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
      (f : Fin (Module.finrank ℝ E) → HolderSpace α ↥(A.innerClosedBall i) ℝ),
      (∑ a ∈ s, f a) y = ∑ a ∈ s, f a y := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [laplaceBeltrami_comp_symm_eq (A.pt i) u.contMDiff_two
    (A.innerClosedBall_subset_target i y.2)]
  unfold chartLaplaceBeltramiCLM
  simp only [add_apply, sum_apply, HolderSpace.add_apply, hsumH, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
    HolderSpace.compLeftL_apply, chartCoeffHolder_apply, closedBallHolderOneToAlphaL_apply,
    chartFDerivApplyH1CLM_apply, ManifoldC2Alpha.chartSecondFDerivCLM_apply,
    ContinuousLinearMap.apply_apply, ManifoldC2Alpha.chartSecondFDeriv_apply,
    ManifoldC2Alpha.chartFDeriv_apply]

/-- **The global Laplace–Beltrami operator `C^{2,α}(M) →L C^{0,α}(M)`** for `α ≤ 1`. -/
def laplaceBeltramiCLM (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) :
    ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α :=
  (ContinuousLinearMap.pi fun i ↦ chartLaplaceBeltramiCLM A α hα1 i).codRestrict
    (c0CompatSubmodule A α) fun u i j y z hyz ↦ by
      simp only [ContinuousLinearMap.pi_apply]
      rw [chartLaplaceBeltramiCLM_apply, chartLaplaceBeltramiCLM_apply, hyz]

theorem laplaceBeltramiCLM_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (u : ManifoldC2Alpha A α) (x : M) :
    laplaceBeltramiCLM A α hα1 u x = TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x := by
  have h1 : (laplaceBeltramiCLM A α hα1 u).chartVal (A.chartIndex x)
      ⟨A.chart (A.chartIndex x) x, A.mem_innerClosedBall_chartIndex x⟩ =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u
        ((A.chart (A.chartIndex x)).symm (A.chart (A.chartIndex x) x)) := by
    change chartLaplaceBeltramiCLM A α hα1 (A.chartIndex x) u _ = _
    exact chartLaplaceBeltramiCLM_apply A α hα1 (A.chartIndex x) u _
  rw [ManifoldC0Alpha.chartVal_apply] at h1
  rwa [(A.chart (A.chartIndex x)).left_inv (A.mem_source_chartIndex x)] at h1

end LaplaceBeltrami

end BandoMabuchi
end TauCeti
