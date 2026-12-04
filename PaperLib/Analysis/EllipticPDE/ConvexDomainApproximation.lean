/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.EllipticPDE.SchrodingerGroundState
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothConvexGeometry
public import Mathlib.Analysis.Convex.Continuous
public import TauCeti.Analysis.PDE.EnergyForm.Basic
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.EllipticPDE.DirichletHaar
import PaperLib.Analysis.EllipticPDE.SchrodingerSpectral
import PaperLib.Analysis.PDE.DirichletSpectrum
import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexExhaustion
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Topology.MetricSpace.Holder

/-!
# Smooth Convex Exhaustions and Schrödinger Ground-State Convergence

This module provides paper-independent approximation tools for bounded open convex domains
`Ω ⊆ ℝⁿ` (`n ≥ 1`) and Dirichlet Schrödinger ground states of `-Δ + V`:

* `EllipticPDE.isC2AlphaDomain_of_isSmoothConvexDomain`: any smooth convex domain transported via
  an affine isometry equivalence to `EuclideanSpace ℝ (Fin n)` is a `C^{2,α}` (hence `C^{1,1}`)
  domain for every `α ≤ 1`.
* `EllipticPDE.exists_smoothConvex_exhaustion_euclidean`: every nonempty bounded open convex set
  `Ω ⊆ ℝⁿ` (`n ≥ 1`) admits a strictly inner exhaustion `Ω_k ↗ Ω` by convex `C^{2,1/2}` domains
  covering every compact subset `K ⊆ Ω` eventually.
* `EllipticPDE.locally_holder_of_convexOn`: any convex function on an open set `Ω ⊆ ℝⁿ` is locally
  `(1/2)`-Hölder on `Ω`.
* `EllipticPDE.schrodinger_eigenvalue_and_groundState_tendsto_of_exhaustion`: along any compact
  inner exhaustion `Ω_k ↗ Ω`, principal eigenvalues `λ₁(Ω_k) → λ₁(Ω)`, zero-extended ground states
  converge strongly in `H¹₀(Ω)` to the unique positive ground state `u₁`, and a subsequence
  converges almost everywhere on `Ω`.
* `EllipticPDE.logConcave_of_ae_tendsto_continuous`: a.e. convergence on `Ω` from log-concave
  inner approximants to a strictly positive continuous function `g` on a convex open domain `Ω`
  forces pointwise log-concavity of `g` on `Ω`.
* `EllipticPDE.convexDomainApproximation_ball_witness`: active witness on the Euclidean unit ball
  `B₁(0) ⊆ ℝⁿ` with harmonic potential `V(x) = ‖x‖²`.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Pointwise Real RealInnerProductSpace
open scoped Topology

namespace EllipticPDE

/-! ### 1. Smooth convex domains are `C^{2,α}` domains -/

section SmoothConvexC2Alpha

private lemma exists_lipschitzOnWith_ball_contDiffOn_one'
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {s : Set E} {x : E} {r : ℝ}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hsub : closedBall x r ⊆ s) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (ball x r) := by
  have hcont : ContinuousOn (fun y ↦ ‖fderiv ℝ g y‖) (closedBall x r) :=
    ((hg.fderiv_of_isOpen hs (m := 0) (by norm_num)).continuousOn.mono hsub).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hcont
  refine ⟨M.toNNReal, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y hy ↦ (hg.contDiffAt (hs.mem_nhds (hsub (ball_subset_closedBall hy)))).differentiableAt
      one_ne_zero)
    (fun y hy ↦ ?_) (convex_ball x r)⟩
  have hle : ‖fderiv ℝ g y‖ ≤ M := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hM y (ball_subset_closedBall hy)
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact hle.trans (Real.le_coe_toNNReal M)

private lemma exists_holderOnWith_iteratedFDeriv_two_ball_contDiffOn_three'
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {x : E} {r : ℝ} {α : ℝ≥0}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 3 f s) (hsub : closedBall x r ⊆ s) (hα : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 f) (ball x r) := by
  have hf2 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 f) s := fun y hy ↦ by
    have h3 : ContDiffAt ℝ (1 + 2 : ℕ) f y := by
      simpa using hf.contDiffAt (hs.mem_nhds hy)
    exact (h3.iteratedFDeriv_right (m := 1) le_rfl).contDiffWithinAt
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_ball_contDiffOn_one' hs hf2 hsub
  refine ⟨L * ((2 * r).toNNReal) ^ ((1 : ℝ≥0) - α : ℝ), ?_⟩
  refine hL.holderOnWith.of_le (D := (2 * r).toNNReal) (fun y hy z hz ↦ ?_) hα
  rw [edist_dist]
  have hdist : dist y z ≤ 2 * r := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ ≤ r + r := add_le_add (mem_ball.mp hy).le (mem_ball.mp hz).le
      _ = 2 * r := by ring
  calc ENNReal.ofReal (dist y z)
      ≤ ENNReal.ofReal ((2 * r).toNNReal : ℝ) :=
        ENNReal.ofReal_le_ofReal (hdist.trans (Real.le_coe_toNNReal _))
    _ = ((2 * r).toNNReal : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

private lemma shrink_chart_to_balls'
    {E : Type*} [NormedAddCommGroup E]
    {U V : Set E} {Φ Ψ : E → E} {x₀ : E} {r ρ : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hr : 0 < r) (hρ : 0 < ρ)
    (hsubU : ball x₀ r ⊆ U) (hsubV : ball (Φ x₀) ρ ⊆ V)
    (hΦc : ContinuousOn Φ U) (hΨc : ContinuousOn Ψ V)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) :
    ∃ U' V' : Set E,
      IsOpen U' ∧ IsOpen V' ∧ x₀ ∈ U' ∧ U' ⊆ ball x₀ r ∧ V' ⊆ ball (Φ x₀) ρ ∧
      MapsTo Φ U' V' ∧ MapsTo Ψ V' U' ∧ LeftInvOn Ψ Φ U' ∧ RightInvOn Ψ Φ V' := by
  let U' : Set E := ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ
  let V' : Set E := ball (Φ x₀) ρ ∩ Ψ ⁻¹' U'
  have hU'_open : IsOpen U' := by
    have heq : U' = ball x₀ r ∩ (U ∩ Φ ⁻¹' ball (Φ x₀) ρ) :=
      Subset.antisymm (fun _ hx ↦ ⟨hx.1, hsubU hx.1, hx.2⟩) (fun _ hx ↦ ⟨hx.1, hx.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΦc.isOpen_inter_preimage hU isOpen_ball)
  have hV'_open : IsOpen V' := by
    have heq : V' = ball (Φ x₀) ρ ∩ (V ∩ Ψ ⁻¹' U') :=
      Subset.antisymm (fun _ hy ↦ ⟨hy.1, hsubV hy.1, hy.2⟩) (fun _ hy ↦ ⟨hy.1, hy.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΨc.isOpen_inter_preimage hV hU'_open)
  refine ⟨U', V', hU'_open, hV'_open, ⟨mem_ball_self hr, mem_ball_self hρ⟩,
    inter_subset_left, inter_subset_left, ?_, fun _ hy ↦ hy.2,
    hL.mono (inter_subset_left.trans hsubU), hR.mono (inter_subset_left.trans hsubV)⟩
  intro x hx
  refine ⟨hx.2, ?_⟩
  simpa [Set.mem_preimage, hL (hsubU hx.1)] using hx

private lemma affineIsometryEquiv_contDiff {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (g : F₁ ≃ᵃⁱ[ℝ] F₂) : ContDiff ℝ ∞ g := by
  have hfun : (g : F₁ → F₂) = fun x ↦ g.linearIsometryEquiv.toContinuousLinearMap x + g 0 := by
    ext x
    have h0 := g.map_vadd (0 : F₁) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h0
    exact h0
  rw [hfun]
  exact g.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const

/-- Any bounded smooth convex domain in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))`
transported to `EuclideanSpace ℝ (Fin n)` via an affine isometry equivalence is a `C^{2,α}`
domain for all `α ≤ 1`. -/
theorem isC2AlphaDomain_of_isSmoothConvexDomain {n : ℕ} (hn : 0 < n)
    {Ω₀ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))}
    {ψ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) → ℝ} {r R : ℝ}
    (hΩ₀ : IsSmoothConvexDomain Ω₀ ψ r R)
    (g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {α : ℝ≥0} (hα : α ≤ 1) :
    IsC2AlphaDomain hn (g ⁻¹' (Ω₀ : Set _)) α := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let X := WithLp 2 (ℝ × E)
  have hopen : IsOpen (g ⁻¹' (Ω₀ : Set X)) := Ω₀.isOpen.preimage g.continuous
  have hbdd : Bornology.IsBounded (g ⁻¹' (Ω₀ : Set X)) := by
    have him : g ⁻¹' (Ω₀ : Set X) = g.symm '' (Ω₀ : Set X) := by
      ext x
      exact ⟨fun hx ↦ ⟨g x, hx, g.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, g.apply_symm_apply] using hy⟩
    rw [him]
    exact g.symm.lipschitzWith.isBounded_image hΩ₀.isBounded
  have hne : (g ⁻¹' (Ω₀ : Set X)).Nonempty :=
    ⟨g.symm 0, by simpa [mem_preimage, g.apply_symm_apply] using hΩ₀.zero_mem⟩
  rw [isC2AlphaDomain_iff]
  refine ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
  have hgx₀_front : g x₀ ∈ frontier (Ω₀ : Set X) := by
    have hpre : (g ⁻¹' (Ω₀ : Set X)) = (g.toHomeomorph ⁻¹' (Ω₀ : Set X)) := rfl
    rw [hpre, ← g.toHomeomorph.preimage_frontier] at hx₀
    exact hx₀
  obtain ⟨e, φ, a, b, hex₀, ha, hb, hφ0, -, -, hchart, hφ_cd, -, -, -⟩ :=
    hΩ₀.exists_smoothGraphChart zero_lt_one hgx₀_front
  have hgraph := (isLipschitzChartWith_iff (Ω₀ : Set X) 1 e φ a b).1 hchart
  let E_aff : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] X := g.trans e
  let e₀ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] X :=
    (DirichletW2p.splitFirstEquiv hn).toAffineIsometryEquiv
  let emb : (ℝ × E) ≃L[ℝ] X := (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv
  let fstL : X →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
  let sndL : X →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
  let Φ₀ : X → X := fun z ↦ emb (fstL z - φ (sndL z), sndL z)
  let Ψ₀ : X → X := fun w ↦ emb (fstL w + φ (sndL w), sndL w)
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ e₀.symm (Φ₀ (E_aff x))
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ E_aff.symm (Ψ₀ (e₀ y))
  have hΦ₀_fst : ∀ z : X, (Φ₀ z).fst = z.fst - φ z.snd := fun z ↦ rfl
  have hΦ₀_snd : ∀ z : X, (Φ₀ z).snd = z.snd := fun z ↦ rfl
  have hΨ₀_fst : ∀ w : X, (Ψ₀ w).fst = w.fst + φ w.snd := fun w ↦ rfl
  have hΨ₀_snd : ∀ w : X, (Ψ₀ w).snd = w.snd := fun w ↦ rfl
  have hLR₀ : ∀ z : X, Ψ₀ (Φ₀ z) = z := fun z ↦ by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (Φ₀ z).fst + φ (Φ₀ z).snd = z.fst
      rw [hΦ₀_fst, hΦ₀_snd]; ring
    · exact hΦ₀_snd z
  have hRL₀ : ∀ w : X, Φ₀ (Ψ₀ w) = w := fun w ↦ by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (Ψ₀ w).fst - φ (Ψ₀ w).snd = w.fst
      rw [hΨ₀_fst, hΨ₀_snd]; ring
    · exact hΨ₀_snd w
  have hL : ∀ x : EuclideanSpace ℝ (Fin n), Ψ (Φ x) = x := fun x ↦ by
    dsimp only [Φ, Ψ]
    rw [e₀.apply_symm_apply, hLR₀, E_aff.symm_apply_apply]
  have hR : ∀ y : EuclideanSpace ℝ (Fin n), Φ (Ψ y) = y := fun y ↦ by
    dsimp only [Φ, Ψ]
    rw [E_aff.apply_symm_apply, hRL₀, e₀.symm_apply_apply]
  let S_graph : Set X := sndL ⁻¹' ball 0 b
  have hS_open : IsOpen S_graph := isOpen_ball.preimage sndL.continuous
  have hΦ₀_cd : ContDiffOn ℝ 3 Φ₀ S_graph := by
    have hcomp : ContDiffOn ℝ 3 (fun z : X ↦ (fstL z - φ (sndL z), sndL z)) S_graph :=
      (fstL.contDiff.contDiffOn.sub (hφ_cd.of_le (by simp) |>.comp sndL.contDiff.contDiffOn
        (fun _ hz ↦ hz))).prodMk sndL.contDiff.contDiffOn
    exact (emb.contDiff (n := 3)).comp_contDiffOn hcomp
  have hΨ₀_cd : ContDiffOn ℝ 3 Ψ₀ S_graph := by
    have hcomp : ContDiffOn ℝ 3 (fun w : X ↦ (fstL w + φ (sndL w), sndL w)) S_graph :=
      (fstL.contDiff.contDiffOn.add (hφ_cd.of_le (by simp) |>.comp sndL.contDiff.contDiffOn
        (fun _ hw ↦ hw))).prodMk sndL.contDiff.contDiffOn
    exact (emb.contDiff (n := 3)).comp_contDiffOn hcomp
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) := E_aff ⁻¹' normalCylinder a b
  have hU₀_open : IsOpen U₀ := (isOpen_normalCylinder a b).preimage E_aff.continuous
  have hE_aff_x₀ : E_aff x₀ = 0 := hex₀
  have hx₀_U₀ : x₀ ∈ U₀ := by
    change E_aff x₀ ∈ normalCylinder a b
    rw [hE_aff_x₀]
    exact zero_mem_normalCylinder ha hb
  have hU₀_maps : MapsTo E_aff U₀ S_graph := fun x hx ↦ by
    change sndL (E_aff x) ∈ ball 0 b
    have hsnd : sndL (E_aff x) = (E_aff x).snd := rfl
    rw [hsnd, mem_ball, dist_zero_right]
    exact (mem_normalCylinder.1 hx).2.2
  have hΦ_cd3 : ContDiffOn ℝ 3 Φ U₀ :=
    (affineIsometryEquiv_contDiff e₀.symm).of_le (by simp) |>.comp_contDiffOn
      (hΦ₀_cd.comp ((affineIsometryEquiv_contDiff E_aff).of_le (by simp)).contDiffOn hU₀_maps)
  let V₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    (e₀ ⁻¹' S_graph) ∩ {y | Ψ₀ (e₀ y) ∈ normalCylinder a b}
  have hV₀_open : IsOpen V₀ := by
    have heS : IsOpen (e₀ ⁻¹' S_graph) := hS_open.preimage e₀.continuous
    have hΨ₀_cont : ContinuousOn (fun y ↦ Ψ₀ (e₀ y)) (e₀ ⁻¹' S_graph) :=
      hΨ₀_cd.continuousOn.comp e₀.continuous.continuousOn (fun _ hy ↦ hy)
    exact hΨ₀_cont.isOpen_inter_preimage heS (isOpen_normalCylinder a b)
  have hΦx₀_eq : Φ x₀ = 0 := by
    dsimp only [Φ]
    rw [hE_aff_x₀]
    have hΦ0 : Φ₀ 0 = 0 := by
      dsimp only [Φ₀]
      rw [map_zero, map_zero, hφ0, sub_zero]
      exact emb.map_zero
    rw [hΦ0]
    exact e₀.symm.linearIsometryEquiv.map_zero
  have hΦx₀_V₀ : Φ x₀ ∈ V₀ := by
    rw [hΦx₀_eq]
    refine ⟨?_, ?_⟩
    · change sndL (e₀ 0) ∈ ball 0 b
      have he0 : e₀ 0 = 0 := e₀.linearIsometryEquiv.map_zero
      rw [he0, map_zero]
      exact mem_ball_self hb
    · change Ψ₀ (e₀ 0) ∈ normalCylinder a b
      have he0 : e₀ 0 = 0 := e₀.linearIsometryEquiv.map_zero
      have hΨ0 : Ψ₀ 0 = 0 := by
        dsimp only [Ψ₀]
        rw [map_zero, map_zero, hφ0, add_zero]
        exact emb.map_zero
      rw [he0, hΨ0]
      exact zero_mem_normalCylinder ha hb
  have hV₀_maps : MapsTo e₀ V₀ S_graph := fun _ hy ↦ hy.1
  have hΨ_cd3 : ContDiffOn ℝ 3 Ψ V₀ :=
    (affineIsometryEquiv_contDiff E_aff.symm).of_le (by simp) |>.comp_contDiffOn
      (hΨ₀_cd.comp ((affineIsometryEquiv_contDiff e₀).of_le (by simp)).contDiffOn hV₀_maps)
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hU₀_open x₀ hx₀_U₀
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hV₀_open (Φ x₀) hΦx₀_V₀
  have hcU : closedBall x₀ (δ₁ / 2) ⊆ U₀ := (closedBall_subset_ball (half_lt_self hδ₁)).trans hB₁
  have hcV : closedBall (Φ x₀) (δ₂ / 2) ⊆ V₀ :=
    (closedBall_subset_ball (half_lt_self hδ₂)).trans hB₂
  obtain ⟨K₁, hK₁⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_ball_contDiffOn_three' hU₀_open hΦ_cd3 hcU hα
  obtain ⟨K₂, hK₂⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_ball_contDiffOn_three' hV₀_open hΨ_cd3 hcV hα
  obtain ⟨U, V, hU, hV, hx₀U, hUsub, hVsub, hΦUV, hΨVU, hLU, hRV⟩ :=
    shrink_chart_to_balls' hU₀_open hV₀_open (half_pos hδ₁) (half_pos hδ₂)
      (ball_subset_closedBall.trans hcU) (ball_subset_closedBall.trans hcV)
      hΦ_cd3.continuousOn hΨ_cd3.continuousOn (fun x _ ↦ hL x) (fun y _ ↦ hR y)
  refine ⟨U, V, Φ, Ψ, max K₁ K₂, hU, hV, hx₀U, hΦUV, hΨVU, hLU, hRV,
    (hΦ_cd3.of_le (by norm_num)).mono (hUsub.trans (ball_subset_closedBall.trans hcU)),
    (hΨ_cd3.of_le (by norm_num)).mono (hVsub.trans (ball_subset_closedBall.trans hcV)),
    (hK₁.mono hUsub).mono_const (le_max_left K₁ K₂),
    (hK₂.mono hVsub).mono_const (le_max_right K₁ K₂), fun x hx ↦ ?_⟩
  have hxU₀ : E_aff x ∈ normalCylinder a b := hcU (ball_subset_closedBall (hUsub hx))
  have hmem := hgraph.2.2.2.2 (E_aff x) hxU₀
  have he_eq : e.symm (E_aff x) = g x := by
    change e.symm (e (g x)) = g x
    exact e.symm_apply_apply (g x)
  rw [he_eq] at hmem
  have hΦ_coord : Φ x ⟨0, hn⟩ = (E_aff x).fst - φ (E_aff x).snd := by
    dsimp only [Φ, e₀]
    change ((DirichletW2p.splitFirstEquiv hn).symm (Φ₀ (E_aff x))) ⟨0, hn⟩ = _
    rw [DirichletW2p.splitFirstEquiv_symm_zero hn]
    exact hΦ₀_fst (E_aff x)
  simpa [mem_preimage, hΦ_coord, sub_pos] using hmem

end SmoothConvexC2Alpha

/-! ### 2. Smooth convex inner exhaustion in `ℝⁿ` -/

section EuclideanExhaustion

private lemma exists_ball_sub_of_compact_subset_open {E : Type*} [PseudoMetricSpace E]
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ball y δ ⊆ Ω := by
  by_cases hne : K.Nonempty
  · have hloc : ∀ y ∈ K, ∃ r > 0, ball y (2 * r) ⊆ Ω := fun y hy ↦ by
      obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 hΩ y (hKΩ hy)
      refine ⟨R / 2, half_pos hR, ?_⟩
      simpa [two_mul] using hRsub
    choose r hr hsub using hloc
    obtain ⟨t, hcov⟩ := hK.elim_finite_subcover
      (fun y : K ↦ ball y.1 (r y.1 y.2)) (fun _ ↦ isOpen_ball)
      (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr y hy)⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hne
      obtain ⟨z, hzt, -⟩ := mem_iUnion₂.1 (hcov hy₀)
      exact ⟨z, hzt⟩
    let δ : ℝ := t.inf' ht_ne fun y ↦ r y.1 y.2
    have hδ : 0 < δ := (Finset.lt_inf'_iff ht_ne).2 fun z _ ↦ hr z.1 z.2
    refine ⟨δ, hδ, fun y hy z hz ↦ ?_⟩
    obtain ⟨w, hwt, hyw⟩ := mem_iUnion₂.1 (hcov hy)
    have hδw : δ ≤ r w.1 w.2 := Finset.inf'_le (fun y : K ↦ r y.1 y.2) hwt
    refine hsub w.1 w.2 ?_
    rw [mem_ball] at hyw hz ⊢
    calc dist z w.1 ≤ dist z y + dist y w.1 := dist_triangle z y w.1
      _ < δ + r w.1 w.2 := add_lt_add hz hyw
      _ ≤ r w.1 w.2 + r w.1 w.2 := by gcongr
      _ = 2 * r w.1 w.2 := by ring
  · refine ⟨1, zero_lt_one, fun y hy ↦ absurd ⟨y, hy⟩ hne⟩

/-- Every nonempty bounded open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) admits a strictly inner
convex exhaustion `Ω_k` by `C^{2,1/2}` domains satisfying `closure Ω_k ⊆ Ω` and eventually
containing every compact subset `K ⊆ Ω`. -/
theorem exists_smoothConvex_exhaustion_euclidean {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (Ωk : ℕ → Opens (EuclideanSpace ℝ (Fin n))),
      x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ k, IsC2AlphaDomain hn (Ωk k : Set (EuclideanSpace ℝ (Fin n))) (1 / 2 : ℝ≥0)) ∧
      (∀ k, Convex ℝ (Ωk k : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ k, closure (Ωk k : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)),
        IsCompact K → K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ᶠ k in atTop, K ⊆ (Ωk k : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball x₀
  let R : ℝ := max r R₀
  have hR : r ≤ R := le_max_left r R₀
  have hsubR : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball x₀ R :=
    hR₀.trans (ball_subset_ball (le_max_right r R₀))
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let X := WithLp 2 (ℝ × E)
  let e₀ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] X :=
    (DirichletW2p.splitFirstEquiv hn).toAffineIsometryEquiv
  let T : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] X :=
    (AffineIsometryEquiv.vaddConst ℝ (-x₀)).trans e₀
  let Ω₀ : Opens X := ⟨T.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n))),
    Ω.isOpen.preimage T.symm.continuous⟩
  have hT_symm_eq : ∀ z : X, T.symm z = x₀ + e₀.symm z := fun z ↦ by
    simp [T, add_comm]
  have hT_eq : ∀ x : EuclideanSpace ℝ (Fin n), T x = e₀ (x - x₀) := fun x ↦ by
    simp [T, vadd_eq_add, sub_eq_add_neg]
  have hΩ₀_conv : Convex ℝ (Ω₀ : Set X) :=
    hΩ_conv.affine_preimage T.symm.toAffineMap
  have he₀_norm : ∀ z : X, ‖e₀.symm z‖ = ‖z‖ := (DirichletW2p.splitFirstEquiv hn).symm.norm_map
  have hΩ₀_ball : ball (0 : X) r ⊆ (Ω₀ : Set X) := fun z hz ↦ by
    change T.symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    refine hball ?_
    rw [hT_symm_eq, mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [he₀_norm, mem_ball, dist_zero_right] using hz
  have hΩ₀_sub : (Ω₀ : Set X) ⊆ ball (0 : X) R := fun z hz ↦ by
    change T.symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) at hz
    have hmem := hsubR hz
    rw [hT_symm_eq, mem_ball, dist_eq_norm, add_sub_cancel_left] at hmem
    simpa [mem_ball, dist_zero_right, he₀_norm] using hmem
  obtain ⟨ex⟩ := exists_smoothConvexExhaustion hΩ₀_conv hr hR hΩ₀_ball hΩ₀_sub
  let Ωk : ℕ → Opens (EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨T ⁻¹' (ex.domain k : Set X), (ex.domain k).isOpen.preimage T.continuous⟩
  refine ⟨x₀, Ωk, hx₀, ?_, ?_, ?_, ?_⟩
  · intro k
    exact isC2AlphaDomain_of_isSmoothConvexDomain hn (ex.isSmoothConvex k) T (by norm_num)
  · intro k
    exact (ex.isSmoothConvex k).convex.affine_preimage T.toAffineMap
  · intro k x hx
    have hTx_cl : T x ∈ closure (ex.domain k : Set X) := by
      have him : T '' closure (Ωk k : Set (EuclideanSpace ℝ (Fin n))) =
          closure (ex.domain k : Set X) := by
        change T.toHomeomorph '' closure (Ωk k : Set (EuclideanSpace ℝ (Fin n))) =
          closure (ex.domain k : Set X)
        rw [T.toHomeomorph.image_closure]
        congr 1
        ext z
        exact ⟨fun ⟨y, hy, hyz⟩ ↦ by
            change T y ∈ (ex.domain k : Set X) at hy
            exact hyz ▸ hy,
          fun hz ↦ ⟨T.symm z, by
            change T (T.symm z) ∈ (ex.domain k : Set X)
            rw [T.apply_symm_apply]
            exact hz, T.apply_symm_apply z⟩⟩
      rw [← him]
      exact ⟨x, hx, rfl⟩
    have hTx_Ω₀ := ex.closureSubset k hTx_cl
    simpa [Ω₀, mem_preimage, T.symm_apply_apply] using hTx_Ω₀
  · intro K hK_cpt hK_sub
    obtain ⟨δ, hδ, hδ_sub⟩ := exists_ball_sub_of_compact_subset_open hK_cpt Ω.isOpen hK_sub
    obtain ⟨M, hM⟩ := hK_cpt.isBounded.subset_ball x₀
    let M₁ : ℝ := max M 1
    have hM₁ : 0 < M₁ := by positivity
    have hlim : Tendsto (fun k ↦ (1 - ex.scale k) / ex.scale k * M₁) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 1 - ex.scale k) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub ex.tendstoScale
      rw [sub_self] at h1
      have h2 := (h1.div ex.tendstoScale one_ne_zero).mul_const M₁
      simpa using h2
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with k hk y hy
    have hsc_pos : 0 < ex.scale k := lt_of_lt_of_le (by norm_num) (ex.halfLeScale k)
    let yExt : EuclideanSpace ℝ (Fin n) := x₀ + (ex.scale k)⁻¹ • (y - x₀)
    have hyExt_mem : yExt ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      refine hδ_sub y hy ?_
      rw [mem_ball, dist_eq_norm]
      have hdiff : yExt - y = ((1 - ex.scale k) / ex.scale k) • (y - x₀) := by
        dsimp only [yExt]
        have h1 : (1 - ex.scale k) / ex.scale k = (ex.scale k)⁻¹ - 1 := by
          field_simp [hsc_pos.ne']
        rw [h1, sub_smul, one_smul]
        abel
      have hy_dist : ‖y - x₀‖ ≤ M₁ :=
        (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hM hy)).trans (le_max_left M 1)
      have hcoef_nn : 0 ≤ (1 - ex.scale k) / ex.scale k :=
        div_nonneg (sub_nonneg.2 (ex.scaleLtOne k).le) hsc_pos.le
      rw [hdiff, norm_smul, Real.norm_of_nonneg hcoef_nn]
      calc (1 - ex.scale k) / ex.scale k * ‖y - x₀‖
          ≤ (1 - ex.scale k) / ex.scale k * M₁ := mul_le_mul_of_nonneg_left hy_dist hcoef_nn
        _ < δ := hk
    have hT_ext : T yExt ∈ (Ω₀ : Set X) := by
      simpa [Ω₀, mem_preimage, T.symm_apply_apply] using hyExt_mem
    have hTy_eq : T y = ex.scale k • T yExt := by
      rw [hT_eq y, hT_eq yExt]
      dsimp only [yExt]
      rw [add_sub_cancel_left]
      have he₀_map : ∀ v, e₀ v = (DirichletW2p.splitFirstEquiv hn) v := fun _ ↦ rfl
      rw [he₀_map, he₀_map, map_smul, smul_smul, mul_inv_cancel₀ hsc_pos.ne', one_smul]
    change T y ∈ (ex.domain k : Set X)
    rw [hTy_eq]
    exact ex.smulSubset k ⟨T yExt, hT_ext, rfl⟩

end EuclideanExhaustion

/-! ### 3. Local `(1/2)`-Hölder regularity of convex functions on open domains -/

section ConvexHolder

/-- Every convex real-valued function on an open subset `Ω ⊆ ℝⁿ` is locally `(1/2)`-Hölder on
`Ω`. -/
theorem locally_holder_of_convexOn {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ConvexOn ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) V) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) V T := by
  have hLip : LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ (Fin n))) V :=
    hV.locallyLipschitzOn Ω.isOpen
  intro x hx
  obtain ⟨L, t, ht, hLt⟩ := hLip hx
  rw [nhdsWithin_eq_nhds.2 (Ω.isOpen.mem_nhds hx)] at ht
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (Ω.isOpen.mem_nhds hx))
  let B : Set (EuclideanSpace ℝ (Fin n)) := ball x (ρ / 2)
  have hBc_sub : closedBall x (ρ / 2) ⊆ t :=
    (closedBall_subset_ball (half_lt_self hρ)).trans (hρ_sub.trans inter_subset_left)
  have hB_sub : B ⊆ closedBall x (ρ / 2) := ball_subset_closedBall
  have hV_cont : ContinuousOn V (closedBall x (ρ / 2)) :=
    (hLt.continuousOn.mono hBc_sub)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (ρ / 2)).exists_bound_of_continuousOn hV_cont
  let M₀ : ℝ≥0 := M.toNNReal
  have hhol : HolderOnWith (L + 2 * M₀) (1 / 2 : ℝ≥0) V B := by
    refine (hLt.mono (hB_sub.trans hBc_sub)).holderOnWith_of_norm_le (M := M₀) (fun y hy ↦ ?_)
      (by norm_num)
    exact (hM y (hB_sub hy)).trans (Real.le_coe_toNNReal M)
  exact ⟨B, ball_mem_nhds x (half_pos hρ), L + 2 * M₀, hhol⟩

end ConvexHolder

/-! ### 4. Ground-state convergence along inner exhaustions and log-concavity -/

section GroundStateConvergence

private lemma ae_imp_mem_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hs : MeasurableSet s) (hst : s ⊆ t) {P : α → Prop}
    (hP : ∀ᵐ x ∂μ.restrict s, P x) :
    ∀ᵐ x ∂μ.restrict t, x ∈ s → P x := by
  rw [← ae_restrict_iff' hs, Measure.restrict_restrict hs, inter_eq_left.2 hst]
  exact hP

private lemma extendByZeroL_ofTestFunction {n : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : Ω₁ ≤ Ω₂) (φ₁ : 𝓓(Ω₁, ℝ)) (φ₂ : 𝓓(Ω₂, ℝ))
    (heq : ∀ x, (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = φ₂ x) :
    W1p0.extendByZeroL (mu := volume) (p := 2) hsub
        ⟨W1p.ofTestFunctionₗ volume Ω₁ 2 φ₁, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₁⟩ =
      ⟨W1p.ofTestFunctionₗ volume Ω₂ 2 φ₂, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₂⟩ := by
  refine Subtype.ext (show ((W1p0.extendByZeroL (mu := volume) (p := 2) hsub
      ⟨W1p.ofTestFunctionₗ volume Ω₁ 2 φ₁, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₁⟩ :
        W1p volume Ω₂ 2)) = W1p.ofTestFunctionₗ volume Ω₂ 2 φ₂ from
    Subtype.ext ?_)
  have h1 := W1p0.coe_extendByZeroL (mu := volume) (p := 2) hsub
    ⟨W1p.ofTestFunctionₗ volume Ω₁ 2 φ₁, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₁⟩
  have h2 := Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ (mu := volume) (Omega := Ω₁)
    (Omega' := Ω₂) (p := 2) hsub φ₁
  have hm : (TestFunction.monoCLM (Ω₂ := Ω₂) ℝ φ₁ : 𝓓(Ω₂, ℝ)) = φ₂ := by
    ext x
    have hmem := congrFun (TestFunction.monoCLM_apply (n₂ := ⊤) (𝕜 := ℝ) (Ω₂ := Ω₂) φ₁) x
    split_ifs at hmem with h
    · exact hmem.trans (heq x)
    · exact absurd ⟨le_rfl, hsub⟩ h
  rw [hm] at h2
  exact h1.trans h2

private lemma energyFormH1_schrodinger_eq' {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 V u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ + V x * W1p.value u x * W1p.value v x := by
  rw [energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_one_apply, driftForm_apply,
    Pi.zero_apply, inner_zero_left, zero_mul, add_zero, massForm_apply]
  rw [show (W1p.gradient v x).ofLp ⬝ᵥ (W1p.gradient u x).ofLp =
    ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]]

private lemma ae_abs_le_top_bound'' {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |V x| ≤ (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1 := by
  filter_upwards [ae_le_eLpNormEssSup (f := V)
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
  have h1 : ‖V x‖ ≤ (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal :=
    (ENNReal.toReal_le_toReal eNorm_ne_top hV.eLpNorm_lt_top.ne).2
      (hx.trans eLpNormEssSup_le_eLpNorm_top)
  rw [Real.norm_eq_abs] at h1
  linarith

private lemma abs_integral_mul_value_sq_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (w : W1p volume Ω 2) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), V x * W1p.value w x * W1p.value w x| ≤
      ((eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1) *
        ‖W1p.value w‖ ^ 2 := by
  let M₀ : ℝ := (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1
  have hM₀ : 0 ≤ M₀ := by positivity
  have hiV : Integrable (fun x ↦ V x * W1p.value w x * W1p.value w x)
      (volume.restrict (Ω : Set _)) := by
    have hw2 : MemLp (fun x ↦ W1p.value w x * W1p.value w x) 1 (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.value w)).fun_mul (Lp.memLp (W1p.value w))
    simpa [mul_assoc] using memLp_one_iff_integrable.1 (hV.fun_mul hw2)
  have hiM : Integrable (fun x ↦ M₀ * (W1p.value w x * W1p.value w x))
      (volume.restrict (Ω : Set _)) :=
    ((Lp.memLp (W1p.value w)).integrable_mul (Lp.memLp (W1p.value w))).const_mul M₀
  have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖V x * W1p.value w x * W1p.value w x‖ ≤ M₀ * (W1p.value w x * W1p.value w x) := by
    filter_upwards [ae_abs_le_top_bound'' hV] with x hx
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (mul_self_nonneg (W1p.value w x))]
    exact mul_le_mul_of_nonneg_right hx (mul_self_nonneg _)
  calc |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), V x * W1p.value w x * W1p.value w x|
      ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          M₀ * (W1p.value w x * W1p.value w x) :=
        norm_integral_le_of_norm_le hiM hpt
    _ = M₀ * ‖W1p.value w‖ ^ 2 := by
        rw [integral_const_mul, ← W1p.integral_value_sq_eq_norm_value_sq]
        refine congrArg (M₀ * ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))

private lemma bilin_quad_expand' {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : W → W → ℝ)
    (hadd_l : ∀ a b c, B (a + b) c = B a c + B b c)
    (hadd_r : ∀ a b c, B a (b + c) = B a b + B a c)
    (hsmul_l : ∀ r a b, B (r • a) b = r * B a b)
    (hsmul_r : ∀ r a b, B a (r • b) = r * B a b)
    (x y : W) (hsymm : B y x = B x y) (t : ℝ) :
    B (x + t • y) (x + t • y) = B x x + 2 * t * B x y + t ^ 2 * B y y := by
  rw [hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_r, hsmul_l, hsmul_r, hsymm]
  ring

private lemma add_valueL_eq' {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u v : W1p volume Ω 2) :
    W1p.value (u + v) = W1p.value u + W1p.value v := by
  simpa only [W1p.valueL_apply] using
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_add u v

private lemma sub_valueL_eq' {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u v : W1p volume Ω 2) :
    W1p.value (u - v) = W1p.value u - W1p.value v := by
  simpa only [W1p.valueL_apply] using
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_sub u v

private lemma smul_valueL_eq'' {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) (u : W1p volume Ω 2) :
    W1p.value (c • u) = c • W1p.value u := by
  simpa only [W1p.valueL_apply] using
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_smul c u

private lemma inner_norm_sq_add_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (t : ℝ) :
    ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  ring

private lemma quad_step_of_min' {lam eww ewv evv nww nwv nvv e_tot n_tot t : ℝ}
    (hpoly : lam * n_tot ≤ e_tot)
    (he : e_tot = eww + 2 * t * ewv + t ^ 2 * evv)
    (hn : n_tot = nww + 2 * t * nwv + t ^ 2 * nvv)
    (hmin : eww = lam * nww) :
    0 ≤ 2 * t * (ewv - lam * nwv) + t ^ 2 * (evv - lam * nvv) := by
  have h1 : e_tot - lam * n_tot = 2 * t * (ewv - lam * nwv) + t ^ 2 * (evv - lam * nvv) := by
    rw [he, hn, hmin]; ring
  linarith

private lemma eq_zero_of_quad_nonneg (A C : ℝ)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * C) : A = 0 := by
  by_contra hAne
  have hpos : 0 < A ^ 2 := sq_pos_iff.2 hAne
  let t : ℝ := -(A / (|C| + 1))
  have h1 : t * A = -(A ^ 2 / (|C| + 1)) := by dsimp only [t]; ring
  have h2 : t ^ 2 * C ≤ A ^ 2 / (|C| + 1) := by
    have ht2 : t ^ 2 * C = A ^ 2 * C / (|C| + 1) ^ 2 := by dsimp only [t]; field_simp
    have hnum : A ^ 2 * C ≤ A ^ 2 * (|C| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self C).trans (by linarith)) (sq_nonneg A)
    rw [ht2, div_le_div_iff₀ (by positivity) (by positivity),
      show A ^ 2 * (|C| + 1) ^ 2 = (A ^ 2 * (|C| + 1)) * (|C| + 1) by ring]
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  have hposA : 0 < A ^ 2 / (|C| + 1) := div_pos hpos (by positivity)
  have hbad := h t
  linarith

private lemma energyFormH1_quad_expand' {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeffV : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (w v : W1p0 volume Ω 2) (t : ℝ) :
    energyFormH1 (fun _ ↦ 1) 0 V ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2)
        ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2) +
        2 * t * energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (v : W1p volume Ω 2) +
        t ^ 2 * energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (v : W1p volume Ω 2) := by
  have hcoe : ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2) =
      (w : W1p volume Ω 2) + t • (v : W1p volume Ω 2) := rfl
  have hsymm : energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (w : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (v : W1p volume Ω 2) :=
    energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  rw [hcoe]
  exact bilin_quad_expand'
    (energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 V)
    (fun a b c ↦ energyFormH1_add_left hcoeffV a c b)
    (fun a b c ↦ energyFormH1_add_right hcoeffV a b c)
    (fun r a b ↦ energyFormH1_smul_left _ _ _ r a b)
    (fun r a b ↦ energyFormH1_smul_right _ _ _ r a b)
    (w : W1p volume Ω 2) (v : W1p volume Ω 2) hsymm t

private lemma value_norm_sq_quad_expand' {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (w v : W1p0 volume Ω 2) (t : ℝ) :
    ‖W1p.value ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2)‖ ^ 2 =
      ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 +
        2 * t * ⟪W1p.value (w : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 := by
  have hcoe : ((w + t • v : W1p0 volume Ω 2) : W1p volume Ω 2) =
      (w : W1p volume Ω 2) + t • (v : W1p volume Ω 2) := rfl
  rw [hcoe, add_valueL_eq', smul_valueL_eq'']
  exact inner_norm_sq_add_smul _ _ t

private lemma weak_eq_of_rayleigh_minimizer {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam : ℝ}
    (hmin : ∀ w : W1p0 volume Ω 2,
      lam * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    {u : W1p0 volume Ω 2}
    (hu_min : energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (u : W1p volume Ω 2) =
      lam * ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2)
    (φ : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (φ : W1p volume Ω 2) =
      lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ := by
  have hcoeffV := memLp_energyIntegrand_schrodinger hV
  have hquad : ∀ t : ℝ,
      0 ≤ 2 * t * (energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (φ : W1p volume Ω 2) -
            lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (φ : W1p volume Ω 2)⟫_ℝ) +
          t ^ 2 * (energyFormH1 (fun _ ↦ 1) 0 V (φ : W1p volume Ω 2) (φ : W1p volume Ω 2) -
            lam * ‖W1p.value (φ : W1p volume Ω 2)‖ ^ 2) := fun t ↦
    quad_step_of_min' (hmin (u + t • φ))
      (energyFormH1_quad_expand' hcoeffV u φ t) (value_norm_sq_quad_expand' u φ t) hu_min
  exact sub_eq_zero.1 (eq_zero_of_quad_nonneg _ _ hquad)

private lemma energyFormH1_self_sub_abs_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeffV : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume Ω 2) :
    |energyFormH1 (fun _ ↦ 1) 0 V u u - energyFormH1 (fun _ ↦ 1) 0 V v v| ≤
      ‖energyFormH1L (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := 0) (c := V) hcoeffV‖ *
        ‖u - v‖ * (‖u‖ + ‖v‖) := by
  let BL := energyFormH1L (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := 0) (c := V) hcoeffV
  have hBL : ∀ a b : W1p volume Ω 2, BL a b = energyFormH1 (fun _ ↦ 1) 0 V a b :=
    fun a b ↦ energyFormH1L_apply (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := 0) (c := V)
      hcoeffV a b
  have hdiff : BL u u - BL v v = BL (u - v) u + BL v (u - v) := by
    simp only [map_sub, sub_apply]
    ring
  rw [← hBL u u, ← hBL v v, hdiff, ← Real.norm_eq_abs]
  calc ‖BL (u - v) u + BL v (u - v)‖
      ≤ ‖BL (u - v) u‖ + ‖BL v (u - v)‖ := norm_add_le _ _
    _ ≤ ‖BL‖ * ‖u - v‖ * ‖u‖ + ‖BL‖ * ‖v‖ * ‖u - v‖ :=
        add_le_add (BL.le_opNorm₂ (u - v) u) (BL.le_opNorm₂ v (u - v))
    _ = ‖BL‖ * ‖u - v‖ * (‖u‖ + ‖v‖) := by ring

private lemma continuousAt_energyFormH1_diag {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeffV : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (u : W1p volume Ω 2) :
    ContinuousAt (fun v : W1p volume Ω 2 ↦ energyFormH1 (fun _ ↦ 1) 0 V v v) u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ :=
    ‖energyFormH1L (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := 0) (c := V) hcoeffV‖
  let K : ℝ := C * (2 * ‖u‖ + 1) + 1
  let δ : ℝ := min 1 (ε / K)
  refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv
  rw [Real.dist_eq]
  change ‖v - u‖ < δ at hv
  have hv1 : ‖v‖ ≤ ‖u‖ + 1 := by
    have := norm_sub_norm_le v u
    linarith [min_le_left (1 : ℝ) (ε / K)]
  have hsub := energyFormH1_self_sub_abs_le hcoeffV v u
  have hK : ‖v - u‖ * (‖v‖ + ‖u‖) ≤ δ * (2 * ‖u‖ + 1) :=
    mul_le_mul hv.le (by linarith) (by positivity) (by positivity)
  have hCK : C * (‖v - u‖ * (‖v‖ + ‖u‖)) ≤ C * (δ * (2 * ‖u‖ + 1)) :=
    mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  have hδK : K * δ ≤ ε := by
    calc K * δ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hlt : C * (2 * ‖u‖ + 1) * δ < K * δ := by
    dsimp only [K]; nlinarith
  linarith [show C * ‖v - u‖ * (‖v‖ + ‖u‖) = C * (‖v - u‖ * (‖v‖ + ‖u‖)) by ring,
    show C * (δ * (2 * ‖u‖ + 1)) = C * (2 * ‖u‖ + 1) * δ by ring]

private lemma rayleigh_lt_of_close_w1p {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeffV : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam₁ ε : ℝ} (hε : 0 < ε)
    {u₁ : W1p volume Ω 2} (hu₁_norm : ‖W1p.value u₁‖ = 1)
    (hu₁_energy : energyFormH1 (fun _ ↦ 1) 0 V u₁ u₁ = lam₁) :
    ∃ δ > 0, ∀ v : W1p volume Ω 2, dist v u₁ < δ →
      0 < ‖W1p.value v‖ ∧
        energyFormH1 (fun _ ↦ 1) 0 V v v / ‖W1p.value v‖ ^ 2 < lam₁ + ε := by
  have hval_c : Continuous (fun v : W1p volume Ω 2 ↦ ‖W1p.value v‖) := by
    simpa only [W1p.valueL_apply] using
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.norm
  have hQ_c : ContinuousAt
      (fun v : W1p volume Ω 2 ↦ energyFormH1 (fun _ ↦ 1) 0 V v v / ‖W1p.value v‖ ^ 2) u₁ :=
    (continuousAt_energyFormH1_diag hcoeffV u₁).div (hval_c.continuousAt.pow 2)
      (by rw [hu₁_norm]; norm_num)
  have hu₁_pos : 0 < ‖W1p.value u₁‖ := by rw [hu₁_norm]; exact zero_lt_one
  have hu₁_Q : energyFormH1 (fun _ ↦ 1) 0 V u₁ u₁ / ‖W1p.value u₁‖ ^ 2 < lam₁ + ε := by
    simp [hu₁_norm, hu₁_energy, hε]
  have hev_pos : ∀ᶠ v in 𝓝 u₁, 0 < ‖W1p.value v‖ :=
    hval_c.continuousAt.eventually (Ioi_mem_nhds hu₁_pos)
  have hev_Q : ∀ᶠ v in 𝓝 u₁,
      energyFormH1 (fun _ ↦ 1) 0 V v v / ‖W1p.value v‖ ^ 2 < lam₁ + ε :=
    hQ_c.eventually (Iio_mem_nhds hu₁_Q)
  exact Metric.eventually_nhds_iff.1 (hev_pos.and hev_Q)

private lemma tendsto_eigenvalue_of_exhaustion {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {Ωk : ℕ → Opens (EuclideanSpace ℝ (Fin n))} (hsub : ∀ k, Ωk k ≤ Ω)
    (hexh : ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K → K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ∀ᶠ k in atTop, K ⊆ (Ωk k : Set (EuclideanSpace ℝ (Fin n))))
    {lam₁ : ℝ} {u₁ : W1p0 volume Ω 2} {g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (gs : IsSchrodingerGroundState Ω V lam₁ u₁ g₁)
    {lam_k : ℕ → ℝ} {uk : ∀ k, W1p0 volume (Ωk k) 2}
    {gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (gsk : ∀ k, IsSchrodingerGroundState (Ωk k) V (lam_k k) (uk k) (gk k)) :
    Tendsto lam_k atTop (𝓝 lam₁) := by
  have hlow : ∀ k, lam₁ ≤ lam_k k := fun k ↦ by
    let Uk := W1p0.extendByZeroL (mu := volume) (p := 2) (hsub k) (uk k)
    have h1 := gs.rayleigh_le Uk
    have hnorm : ‖W1p.value (Uk : W1p volume Ω 2)‖ = 1 := by
      dsimp only [Uk]; rw [W1p0.norm_value_extendByZeroL, (gsk k).norm_value]
    have henergy : energyFormH1 (fun _ ↦ 1) 0 V (Uk : W1p volume Ω 2) (Uk : W1p volume Ω 2) =
        lam_k k := by
      dsimp only [Uk]
      rw [energyFormH1_extendByZeroL _ _ _ (hsub k) (uk k) (uk k),
        (gsk k).weak_eq (uk k), real_inner_self_eq_norm_sq, (gsk k).norm_value, one_pow, mul_one]
    rw [hnorm, one_pow, mul_one, henergy] at h1
    exact h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcoeffV := memLp_energyIntegrand_schrodinger hV
  have hu₁_energy : energyFormH1 (fun _ ↦ 1) 0 V (u₁ : W1p volume Ω 2) (u₁ : W1p volume Ω 2) =
      lam₁ := by
    rw [gs.weak_eq u₁, real_inner_self_eq_norm_sq, gs.norm_value, one_pow, mul_one]
  obtain ⟨δ, hδ, hδ_prop⟩ := rayleigh_lt_of_close_w1p hcoeffV hε gs.norm_value hu₁_energy
  have hu₁_cl : (u₁ : W1p volume Ω 2) ∈ closure (range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← coe_w1p0Submodule]; exact u₁.2
  obtain ⟨v₀, ⟨φ, rfl⟩, hv₀_dist⟩ := Metric.mem_closure_iff.1 hu₁_cl δ hδ
  let v : W1p0 volume Ω 2 :=
    ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hv_dist : dist (v : W1p volume Ω 2) (u₁ : W1p volume Ω 2) < δ := by
    simpa [v, dist_comm] using hv₀_dist
  obtain ⟨hv_pos, hv_Q⟩ := hδ_prop (v : W1p volume Ω 2) hv_dist
  have htsupp_cpt : IsCompact (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    φ.hasCompactSupport
  filter_upwards [hexh (tsupport (φ : _ → ℝ)) htsupp_cpt φ.tsupport_subset] with k hk_supp
  let φk : 𝓓(Ωk k, ℝ) := TestFunction.mk (φ : _ → ℝ) φ.contDiff φ.hasCompactSupport hk_supp
  let vk : W1p0 volume (Ωk k) 2 :=
    ⟨W1p.ofTestFunctionₗ volume (Ωk k) 2 φk, W1p.ofTestFunctionₗ_mem_w1p0Submodule φk⟩
  have hext : W1p0.extendByZeroL (mu := volume) (p := 2) (hsub k) vk = v :=
    extendByZeroL_ofTestFunction (hsub k) φk φ (fun _ ↦ rfl)
  have hray := (gsk k).rayleigh_le vk
  have hnorm_v : ‖W1p.value (vk : W1p volume (Ωk k) 2)‖ = ‖W1p.value (v : W1p volume Ω 2)‖ :=
    (W1p0.norm_value_extendByZeroL (hsub k) vk).symm.trans
      (congrArg (fun z : W1p0 volume Ω 2 ↦ ‖W1p.value (z : W1p volume Ω 2)‖) hext)
  have henergy_v : energyFormH1 (fun _ ↦ 1) 0 V (vk : W1p volume (Ωk k) 2)
        (vk : W1p volume (Ωk k) 2) =
      energyFormH1 (fun _ ↦ 1) 0 V (v : W1p volume Ω 2) (v : W1p volume Ω 2) :=
    (energyFormH1_extendByZeroL _ _ _ (hsub k) vk vk).symm.trans
      (congrArg (fun z : W1p0 volume Ω 2 ↦
        energyFormH1 (fun _ ↦ 1) 0 V (z : W1p volume Ω 2) (z : W1p volume Ω 2)) hext)
  rw [hnorm_v, henergy_v] at hray
  have hden_pos : 0 < ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 := sq_pos_of_pos hv_pos
  have hup : lam_k k < lam₁ + ε := ((le_div_iff₀ hden_pos).2 hray).trans_lt hv_Q
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlow k], by linarith⟩

private lemma energyFormH1_shifted_bound_and_parallelogram {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {M : ℝ}
    (hM_ge : (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 2 ≤ M)
    (w : W1p0 volume Ω 2) :
    ‖w‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
        (w : W1p volume Ω 2) (w : W1p volume Ω 2) := by
  have hVM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 ≤ V x + M := by
    filter_upwards [ae_abs_le_top_bound'' hV] with x hx
    linarith [(abs_le.1 hx).1]
  have hnorm_sq : ‖w‖ ^ 2 = ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 +
      ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : W1p volume Ω 2)
  have hi_grad : Integrable (fun x ↦
      ⟪W1p.gradient (w : W1p volume Ω 2) x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set _)) :=
    (Lp.memLp (W1p.gradient (w : W1p volume Ω 2))).integrable_inner
      (Lp.memLp (W1p.gradient (w : W1p volume Ω 2)))
  have hVM_mem : MemLp (fun x ↦ V x + M) ⊤ (volume.restrict (Ω : Set _)) :=
    hV.add (memLp_top_const M)
  have hi_pot : Integrable (fun x ↦
      (V x + M) * W1p.value (w : W1p volume Ω 2) x * W1p.value (w : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set _)) := by
    have hw2 : MemLp (fun x ↦ W1p.value (w : W1p volume Ω 2) x *
        W1p.value (w : W1p volume Ω 2) x) 1 (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.value (w : W1p volume Ω 2))).fun_mul
        (Lp.memLp (W1p.value (w : W1p volume Ω 2)))
    simpa [mul_assoc] using memLp_one_iff_integrable.1 (hVM_mem.fun_mul hw2)
  have hi_val : Integrable (fun x ↦
      W1p.value (w : W1p volume Ω 2) x * W1p.value (w : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set _)) :=
    (Lp.memLp (W1p.value (w : W1p volume Ω 2))).integrable_mul
      (Lp.memLp (W1p.value (w : W1p volume Ω 2)))
  have hval_le : ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (V x + M) * W1p.value (w : W1p volume Ω 2) x * W1p.value (w : W1p volume Ω 2) x := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_mono_ae ?_ hi_pot ?_
    · simpa [pow_two] using hi_val
    · filter_upwards [hVM] with x hx
      have hsq : 0 ≤ W1p.value (w : W1p volume Ω 2) x ^ 2 := sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hx hsq
      simpa [pow_two, mul_assoc] using h1
  have hgrad_eq : ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (w : W1p volume Ω 2) x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  rw [hnorm_sq, energyFormH1_schrodinger_eq', integral_add hi_grad hi_pot, hgrad_eq]
  linarith

private lemma energyFormH1_parallelogram' {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeffV : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (V x))
      (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (a b : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 V (a - b) (a - b) =
      2 * energyFormH1 (fun _ ↦ 1) 0 V a a + 2 * energyFormH1 (fun _ ↦ 1) 0 V b b -
        energyFormH1 (fun _ ↦ 1) 0 V (a + b) (a + b) := by
  let BL := energyFormH1L (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := 0) (c := V) hcoeffV
  have hBL : ∀ x y : W1p volume Ω 2, BL x y = energyFormH1 (fun _ ↦ 1) 0 V x y :=
    fun x y ↦ energyFormH1L_apply (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := 0) (c := V)
      hcoeffV x y
  rw [← hBL (a - b) (a - b), ← hBL a a, ← hBL b b, ← hBL (a + b) (a + b)]
  have hsub : BL (a - b) (a - b) = BL a a - BL a b - BL b a + BL b b := by
    simp only [map_sub, sub_apply]; ring
  have hadd : BL (a + b) (a + b) = BL a a + BL a b + BL b a + BL b b := by
    simp only [map_add, add_apply]; ring
  linarith

private lemma extendByZeroL_value_ae_eq_indicator {n : ℕ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω₁ ≤ Ω₂)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} {u : W1p0 volume Ω₁ 2}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (gs : IsSchrodingerGroundState Ω₁ V lam u g) :
    (W1p0.valueL (W1p0.extendByZeroL (mu := volume) (p := 2) hsub u) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω₂ : Set _)]
      (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).indicator g := by
  have h1 := W1p0.valueL_apply (W1p0.extendByZeroL (mu := volume) (p := 2) hsub u)
  have h2 := W1p0.value_extendByZeroL (mu := volume) (p := 2) hsub u
  have hae1 := coeFn_extendByZeroLpₗᵢ ℝ Ω₁.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (W1p.value (u : W1p volume Ω₁ 2))
  have hae2 := ae_imp_mem_restrict (μ := volume) Ω₁.isOpen.measurableSet hsub gs.ae_eq
  have hcoe : (W1p0.valueL (W1p0.extendByZeroL (mu := volume) (p := 2) hsub u) : Lp ℝ 2 _) =
      extendByZeroLpₗᵢ ℝ volume Ω₁.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (W1p.value (u : W1p volume Ω₁ 2)) := h1.trans h2
  filter_upwards [show (W1p0.valueL (W1p0.extendByZeroL (mu := volume) (p := 2) hsub u) :
      _ → ℝ) =ᵐ[volume.restrict (Ω₂ : Set _)] _ from hcoe ▸ hae1, hae2] with x hx1 hx2
  rw [hx1]
  by_cases hx : x ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin n)))
  · simp [indicator_of_mem hx, hx2 hx]
  · simp [indicator_of_notMem hx]

private lemma cauchy_sq_combine {nrm em ep e1 e2 l1 l2 l0 snrm bd : ℝ}
    (h1 : nrm ≤ em) (h2 : em = 2 * e1 + 2 * e2 - ep)
    (h3 : e1 = l1) (h4 : e2 = l2) (h5 : l0 * snrm ≤ ep)
    (h6 : 2 * l1 + 2 * l2 - l0 * snrm < bd) : nrm < bd := by
  linarith

private lemma cauchySeq_of_schrodinger_min_seq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam₁ : ℝ}
    (hmin : ∀ w : W1p0 volume Ω 2,
      lam₁ * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    (M : ℝ) (hM_ge : (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 2 ≤ M)
    (W : ℕ → W1p0 volume Ω 2) (lamW : ℕ → ℝ)
    (hW_norm : ∀ j, ‖W1p.value (W j : W1p volume Ω 2)‖ = 1)
    (hW_energy : ∀ j, energyFormH1 (fun _ ↦ 1) 0 V
      (W j : W1p volume Ω 2) (W j : W1p volume Ω 2) = lamW j)
    (hlamW : Tendsto lamW atTop (𝓝 lam₁))
    {f_lim : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hf_lim_norm : ‖f_lim‖ = 1)
    (hW_val_tend : Tendsto (fun j ↦ W1p.value (W j : W1p volume Ω 2)) atTop (𝓝 f_lim)) :
    CauchySeq W := by
  have hcoeffV := memLp_energyIntegrand_schrodinger hV
  have hcoeffM := memLp_energyIntegrand_schrodinger (hV.add (memLp_top_const M))
  have h_add_shift : ∀ w : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
          (w : W1p volume Ω 2) (w : W1p volume Ω 2) =
        energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2) +
          M * ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 := fun w ↦ by
    rw [energyFormH1_add_const_potential hcoeffV M, real_inner_self_eq_norm_sq]
  rw [Metric.cauchySeq_iff]
  intro δ₀ hδ₀
  have hsum_val : Tendsto (fun p : ℕ × ℕ ↦
      ‖W1p.value (W p.1 : W1p volume Ω 2) + W1p.value (W p.2 : W1p volume Ω 2)‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 4) := by
    have hadd := (hW_val_tend.comp tendsto_fst).add (hW_val_tend.comp tendsto_snd)
    have h4 : ‖f_lim + f_lim‖ ^ 2 = 4 := by
      rw [show f_lim + f_lim = (2 : ℝ) • f_lim by rw [two_smul], norm_smul,
        Real.norm_of_nonneg (by norm_num), hf_lim_norm, mul_one]; norm_num
    simpa only [Function.comp_apply, h4] using (hadd.norm).pow 2
  have hbound_tend : Tendsto (fun p : ℕ × ℕ ↦
      2 * (lamW p.1 + M) + 2 * (lamW p.2 + M) -
        (lam₁ + M) *
          ‖W1p.value (W p.1 : W1p volume Ω 2) + W1p.value (W p.2 : W1p volume Ω 2)‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h1 := ((hlamW.comp (tendsto_fst (g := (atTop : Filter ℕ)))).add_const M).const_mul 2
    have h2 := ((hlamW.comp (tendsto_snd (f := (atTop : Filter ℕ)))).add_const M).const_mul 2
    have hz : 2 * (lam₁ + M) + 2 * (lam₁ + M) - (lam₁ + M) * 4 = 0 := by ring
    simpa only [Function.comp_apply, hz] using (h1.add h2).sub (hsum_val.const_mul (lam₁ + M))
  have hev := hbound_tend.eventually (gt_mem_nhds (sq_pos_of_pos hδ₀))
  rw [Filter.prod_atTop_atTop_eq, Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀.1 N₀.2, fun j hj m hm ↦ ?_⟩
  have hbd := hN₀ (j, m) ⟨le_trans (le_max_left _ _) hj, le_trans (le_max_right _ _) hm⟩
  have h_shift := energyFormH1_shifted_bound_and_parallelogram hV hM_ge (W j - W m)
  have hpara := energyFormH1_parallelogram' hcoeffM (W j : W1p volume Ω 2) (W m : W1p volume Ω 2)
  have hEj : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
      (W j : W1p volume Ω 2) (W j : W1p volume Ω 2) = lamW j + M := by
    rw [h_add_shift (W j), hW_energy j, hW_norm j, one_pow, mul_one]
  have hEm : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
      (W m : W1p volume Ω 2) (W m : W1p volume Ω 2) = lamW m + M := by
    rw [h_add_shift (W m), hW_energy m, hW_norm m, one_pow, mul_one]
  have hEsum : (lam₁ + M) *
        ‖W1p.value (W j : W1p volume Ω 2) + W1p.value (W m : W1p volume Ω 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
        ((W j : W1p volume Ω 2) + (W m : W1p volume Ω 2))
        ((W j : W1p volume Ω 2) + (W m : W1p volume Ω 2)) := by
    let u : W1p0 volume Ω 2 := W j + W m
    have hcoe_add : (u : W1p volume Ω 2) = (W j : W1p volume Ω 2) + (W m : W1p volume Ω 2) := rfl
    have hval_add : W1p.value (u : W1p volume Ω 2) =
        W1p.value (W j : W1p volume Ω 2) + W1p.value (W m : W1p volume Ω 2) := by
      rw [hcoe_add, add_valueL_eq']
    have hbase : (lam₁ + M) * ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
          (u : W1p volume Ω 2) (u : W1p volume Ω 2) := by
      rw [h_add_shift u, add_mul]
      exact add_le_add (hmin u) le_rfl
    have hLHS : (lam₁ + M) *
          ‖W1p.value (W j : W1p volume Ω 2) + W1p.value (W m : W1p volume Ω 2)‖ ^ 2 =
        (lam₁ + M) * ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 :=
      congrArg (fun f ↦ (lam₁ + M) * ‖f‖ ^ 2) hval_add.symm
    have hRHS : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
          (u : W1p volume Ω 2) (u : W1p volume Ω 2) =
        energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M)
          ((W j : W1p volume Ω 2) + (W m : W1p volume Ω 2))
          ((W j : W1p volume Ω 2) + (W m : W1p volume Ω 2)) :=
      congrArg (fun z ↦ energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ V x + M) z z) hcoe_add
    exact hLHS.trans_le (hbase.trans_eq hRHS)
  have hdist_sq : dist (W j) (W m) ^ 2 < δ₀ ^ 2 := by
    rw [dist_eq_norm]
    exact cauchy_sq_combine h_shift hpara hEj hEm hEsum hbd
  exact lt_of_pow_lt_pow_left₀ 2 hδ₀.le hdist_sq

private lemma tendsto_coe_of_tendsto_w1p0 {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W : ℕ → W1p0 volume Ω 2} {u : W1p0 volume Ω 2} (hW : Tendsto W atTop (𝓝 u)) :
    Tendsto (fun j ↦ (W j : W1p volume Ω 2)) atTop (𝓝 (u : W1p volume Ω 2)) := by
  have h0 : Tendsto (fun j ↦ ‖W j - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hW
  exact tendsto_iff_norm_sub_tendsto_zero.2 h0

private lemma abs_eq_one_of_value_smul_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} {c : ℝ}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : f = c • g) : |c| = 1 := by
  have h2 := congrArg norm hfg
  rw [hf, norm_smul, hg, mul_one, Real.norm_eq_abs] at h2
  exact h2.symm

private lemma tendsto_value_of_tendsto_w1p0 {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W : ℕ → W1p0 volume Ω 2} {u : W1p0 volume Ω 2} (hW : Tendsto W atTop (𝓝 u)) :
    Tendsto (fun j ↦ W1p.value (W j : W1p volume Ω 2)) atTop
      (𝓝 (W1p.value (u : W1p volume Ω 2))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hW ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hW
  rw [← sub_valueL_eq']
  exact W1p.norm_value_le ((W j : W1p volume Ω 2) - (u : W1p volume Ω 2))

private lemma norm_w1p0_le_of_energy {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {w : W1p0 volume Ω 2} {lam L : ℝ}
    (hw_norm : ‖W1p.value (w : W1p volume Ω 2)‖ = 1)
    (hw_energy : energyFormH1 (fun _ ↦ 1) 0 V (w : W1p volume Ω 2) (w : W1p volume Ω 2) = lam)
    (hlam : |lam| ≤ L) :
    ‖w‖ ≤ √(max (L + ((eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1) + 1) 1) := by
  let M₀ : ℝ := (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1
  let B : ℝ := √(max (L + M₀ + 1) 1)
  have hsq : ‖w‖ ^ 2 = 1 + ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
    change ‖(w : W1p volume Ω 2)‖ ^ 2 = _
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hw_norm, one_pow]
  have hgrad_eq : ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 =
      lam - ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        V x * W1p.value (w : W1p volume Ω 2) x * W1p.value (w : W1p volume Ω 2) x := by
    have he := hw_energy
    rw [energyFormH1_schrodinger_eq'] at he
    have hi_grad : Integrable (fun x ↦ ⟪W1p.gradient (w : W1p volume Ω 2) x,
        W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ) (volume.restrict (Ω : Set _)) :=
      (Lp.memLp _).integrable_inner (Lp.memLp _)
    have hi_pot : Integrable (fun x ↦ V x * W1p.value (w : W1p volume Ω 2) x *
        W1p.value (w : W1p volume Ω 2) x) (volume.restrict (Ω : Set _)) := by
      have hw2 : MemLp (fun x ↦ W1p.value (w : W1p volume Ω 2) x *
          W1p.value (w : W1p volume Ω 2) x) 1 (volume.restrict (Ω : Set _)) :=
        (Lp.memLp _).fun_mul (Lp.memLp _)
      simpa [mul_assoc] using memLp_one_iff_integrable.1 (hV.fun_mul hw2)
    rw [integral_add hi_grad hi_pot, ← L2.inner_def, real_inner_self_eq_norm_sq] at he
    linarith
  have hpot := abs_integral_mul_value_sq_le hV (w : W1p volume Ω 2)
  rw [hw_norm, one_pow, mul_one] at hpot
  have hle_B : ‖w‖ ^ 2 ≤ B ^ 2 := by
    dsimp only [B]; rw [Real.sq_sqrt (by positivity)]
    have hlamk := (abs_le.1 hlam).2
    have hpotk := (abs_le.1 hpot).1
    linarith [le_max_left (L + M₀ + 1) 1]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 hle_B

private lemma eq_one_of_subseq_nonneg_ae {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {u₁ : W1p0 volume Ω 2} {g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁_ae : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value (u₁ : W1p volume Ω 2) x = g₁ x)
    (hg₁_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g₁ x)
    {W : ℕ → W1p0 volume Ω 2} {u_lim : W1p0 volume Ω 2}
    (hW_val_lim : Tendsto (fun j ↦ W1p.value (W j : W1p volume Ω 2)) atTop
      (𝓝 (W1p.value (u_lim : W1p volume Ω 2))))
    (hW_nn : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ W1p.value (W j : W1p volume Ω 2) x)
    {c : ℝ} (hc_abs : |c| = 1)
    (hval_c_eq : W1p.value (u_lim : W1p volume Ω 2) = c • W1p.value (u₁ : W1p volume Ω 2)) :
    c = 1 := by
  obtain ⟨τ, _, hτ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hW_val_lim).exists_seq_tendsto_ae
  have hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ W1p.value (u_lim : W1p volume Ω 2) x := by
    filter_upwards [hτ_ae, ae_all_iff.2 fun m ↦ hW_nn (τ m)] with x hx hnn
    exact ge_of_tendsto hx (Eventually.of_forall hnn)
  have hval_c : (W1p.value (u_lim : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ c * g₁ x := by
    filter_upwards [hval_c_eq ▸ Lp.coeFn_smul c (W1p.value (u₁ : W1p volume Ω 2)), hg₁_ae]
      with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hne_bot : (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).NeBot := by
    refine ae_neBot.2 fun h0 ↦ (Ω.isOpen.measure_pos (μ := volume) hΩ_ne).ne' ?_
    simpa [Measure.restrict_apply MeasurableSet.univ] using
      congrArg (fun ν : Measure _ ↦ ν Set.univ) h0
  obtain ⟨x, ⟨hnnx, hvcx⟩, hxΩ⟩ :=
    ((hu_nn.and hval_c).and (ae_restrict_mem Ω.isOpen.measurableSet)).exists
  have hc_pos : 0 ≤ c := nonneg_of_mul_nonneg_left (le_of_le_of_eq hnnx hvcx) (hg₁_pos x hxΩ)
  rwa [abs_of_nonneg hc_pos] at hc_abs

private lemma tendsto_groundState_of_exhaustion {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {Ωk : ℕ → Opens (EuclideanSpace ℝ (Fin n))} (hsub : ∀ k, Ωk k ≤ Ω)
    {lam₁ : ℝ} {u₁ : W1p0 volume Ω 2} {g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (gs : IsSchrodingerGroundState Ω V lam₁ u₁ g₁)
    {lam_k : ℕ → ℝ} {uk : ∀ k, W1p0 volume (Ωk k) 2}
    {gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (gsk : ∀ k, IsSchrodingerGroundState (Ωk k) V (lam_k k) (uk k) (gk k))
    (hlam : Tendsto lam_k atTop (𝓝 lam₁)) :
    Tendsto (fun k ↦ W1p0.extendByZeroL (mu := volume) (p := 2) (hsub k) (uk k))
      atTop (𝓝 u₁) := by
  let Uk : ℕ → W1p0 volume Ω 2 := fun k ↦
    W1p0.extendByZeroL (mu := volume) (p := 2) (hsub k) (uk k)
  have hUk_norm_val : ∀ k, ‖W1p.value (Uk k : W1p volume Ω 2)‖ = 1 := fun k ↦ by
    dsimp only [Uk]; rw [W1p0.norm_value_extendByZeroL, (gsk k).norm_value]
  have hUk_energy : ∀ k,
      energyFormH1 (fun _ ↦ 1) 0 V (Uk k : W1p volume Ω 2) (Uk k : W1p volume Ω 2) = lam_k k :=
    fun k ↦ by
      dsimp only [Uk]
      rw [energyFormH1_extendByZeroL _ _ _ (hsub k) (uk k) (uk k),
        (gsk k).weak_eq (uk k), real_inner_self_eq_norm_sq, (gsk k).norm_value, one_pow, mul_one]
  have hUk_nn : ∀ k,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        0 ≤ W1p.value (Uk k : W1p volume Ω 2) x := fun k ↦ by
    filter_upwards [extendByZeroL_value_ae_eq_indicator (hsub k) (gsk k)] with x hx
    rw [← W1p0.valueL_apply, hx]
    by_cases hmem : x ∈ (Ωk k : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hmem]; exact ((gsk k).strictPos x hmem).le
    · simp [indicator_of_notMem hmem]
  by_contra hnot
  rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot
  obtain ⟨s, hs_nhds, hfreq⟩ := hnot
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.1 hs_nhds
  obtain ⟨φ, hφ_mono, hφ_bad⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.1 hlam.cauchySeq.isBounded_range
  let M₀ : ℝ := (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1
  let B : ℝ := √(max (L + M₀ + 1) 1)
  have hUk_bdd : ∀ k, ‖Uk k‖ ≤ B := fun k ↦
    norm_w1p0_le_of_energy hV (hUk_norm_val k) (hUk_energy k) (hL (lam_k k) ⟨k, rfl⟩)
  have hcomp : IsCompactOperator (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    W1p0.isCompactOperator_valueL (hp := by norm_num) hΩ_bdd
  obtain ⟨K, hK_cpt, hK_sub⟩ := hcomp.image_subset_compact_of_bounded (S := Set.range Uk)
    (isBounded_iff_forall_norm_le.2 ⟨B, fun _ ⟨k, hk⟩ ↦ hk ▸ hUk_bdd k⟩)
  obtain ⟨f_lim, -, ψ, hψ_mono, hψ_tend⟩ := hK_cpt.tendsto_subseq
    (fun j ↦ hK_sub ⟨Uk (φ j), ⟨φ j, rfl⟩, rfl⟩)
  let σ : ℕ → ℕ := φ ∘ ψ
  let W : ℕ → W1p0 volume Ω 2 := fun j ↦ Uk (σ j)
  have hW_val_tend : Tendsto (fun j ↦ W1p.value (W j : W1p volume Ω 2)) atTop (𝓝 f_lim) := by
    change Tendsto (fun j ↦ (W1p0.valueL (W j) : Lp ℝ 2 _)) atTop (𝓝 f_lim) at hψ_tend
    exact hψ_tend.congr fun j ↦ W1p0.valueL_apply (W j)
  have hf_lim_norm : ‖f_lim‖ = 1 := by
    have h1 := hW_val_tend.norm
    have h2 : (fun j ↦ ‖W1p.value (W j : W1p volume Ω 2)‖) = fun _ ↦ (1 : ℝ) :=
      funext fun j ↦ hUk_norm_val (σ j)
    rw [h2] at h1
    exact (tendsto_const_nhds_iff.1 h1).symm
  let M : ℝ := (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 2
  have hcoeffV := memLp_energyIntegrand_schrodinger hV
  have hσ_tend : Tendsto σ atTop atTop := hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
  have hW_cauchy : CauchySeq W :=
    cauchySeq_of_schrodinger_min_seq hV gs.rayleigh_le M le_rfl W (fun j ↦ lam_k (σ j))
      (fun j ↦ hUk_norm_val (σ j)) (fun j ↦ hUk_energy (σ j)) (hlam.comp hσ_tend)
      hf_lim_norm hW_val_tend
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hW_cauchy
  have hW_val_lim := tendsto_value_of_tendsto_w1p0 hu_lim
  have hu_val_norm : ‖W1p.value (u_lim : W1p volume Ω 2)‖ = 1 := by
    rwa [← tendsto_nhds_unique hW_val_tend hW_val_lim]
  have hu_energy : energyFormH1 (fun _ ↦ 1) 0 V
        (u_lim : W1p volume Ω 2) (u_lim : W1p volume Ω 2) = lam₁ := by
    have hE_tend := (continuousAt_energyFormH1_diag hcoeffV (u_lim : W1p volume Ω 2)).tendsto.comp
      (tendsto_coe_of_tendsto_w1p0 hu_lim)
    have hE_congr : Tendsto (fun j ↦ lam_k (σ j)) atTop
        (𝓝 (energyFormH1 (fun _ ↦ 1) 0 V
          (u_lim : W1p volume Ω 2) (u_lim : W1p volume Ω 2))) :=
      hE_tend.congr fun j ↦ hUk_energy (σ j)
    exact tendsto_nhds_unique hE_congr (hlam.comp hσ_tend)
  have hu_min : energyFormH1 (fun _ ↦ 1) 0 V
        (u_lim : W1p volume Ω 2) (u_lim : W1p volume Ω 2) =
      lam₁ * ‖W1p.value (u_lim : W1p volume Ω 2)‖ ^ 2 := by
    rw [hu_energy, hu_val_norm, one_pow, mul_one]
  obtain ⟨c, hc⟩ := gs.simple u_lim (weak_eq_of_rayleigh_minimizer hV gs.rayleigh_le hu_min)
  have hval_c_eq : W1p.value (u_lim : W1p volume Ω 2) = c • W1p.value (u₁ : W1p volume Ω 2) := by
    have hcoe : (u_lim : W1p volume Ω 2) = c • (u₁ : W1p volume Ω 2) :=
      congrArg (fun z : W1p0 volume Ω 2 ↦ (z : W1p volume Ω 2)) hc
    exact (congrArg W1p.value hcoe).trans (smul_valueL_eq'' c (u₁ : W1p volume Ω 2))
  have hc_abs : |c| = 1 := abs_eq_one_of_value_smul_eq hu_val_norm gs.norm_value hval_c_eq
  have hc_one : c = 1 :=
    eq_one_of_subseq_nonneg_ae hΩ_ne gs.ae_eq gs.strictPos hW_val_lim (fun j ↦ hUk_nn (σ j))
      hc_abs hval_c_eq
  have hu_eq_u₁ : u_lim = u₁ := by rw [hc, hc_one, one_smul]
  rw [hu_eq_u₁] at hu_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu_lim ε hε
  exact hφ_bad (ψ N) (hε_sub (hN N le_rfl))

/-- **Spectral and ground-state convergence along inner exhaustions.**
Along any exhaustion of a nonempty bounded connected open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) by nonempty
connected subdomains `Ω_k ⊆ Ω` eventually absorbing every compact `K ⊆ Ω`:
1. `λ₁(Ω_k) → λ₁(Ω)`,
2. the zero-extensions `W1p0.extendByZeroL _ (u_k)` converge strongly in `H¹₀(Ω)` to the positive
   normalized ground state `u₁`, and
3. a subsequence of `(Ω_k).indicator (g_k)` converges `volume`-a.e. on `Ω` to `g₁`. -/
theorem schrodinger_eigenvalue_and_groundState_tendsto_of_exhaustion {n : ℕ} (_hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {Ωk : ℕ → Opens (EuclideanSpace ℝ (Fin n))} (hsub : ∀ k, Ωk k ≤ Ω)
    (hexh : ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K → K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ∀ᶠ k in atTop, K ⊆ (Ωk k : Set (EuclideanSpace ℝ (Fin n))))
    {lam₁ : ℝ} {u₁ : W1p0 volume Ω 2} {g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (gs : IsSchrodingerGroundState Ω V lam₁ u₁ g₁)
    {lam_k : ℕ → ℝ} {uk : ∀ k, W1p0 volume (Ωk k) 2}
    {gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (gsk : ∀ k, IsSchrodingerGroundState (Ωk k) V (lam_k k) (uk k) (gk k)) :
    Tendsto lam_k atTop (𝓝 lam₁) ∧
    Tendsto (fun k ↦ W1p0.extendByZeroL (mu := volume) (p := 2) (hsub k) (uk k))
      atTop (𝓝 u₁) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Tendsto (fun j ↦ (Ωk (σ j) : Set (EuclideanSpace ℝ (Fin n))).indicator
          (gk (σ j)) x) atTop (𝓝 (g₁ x)) := by
  have hlam := tendsto_eigenvalue_of_exhaustion hV hsub hexh gs gsk
  have hUk_tend := tendsto_groundState_of_exhaustion hΩ_ne hΩ_bdd hV hsub gs gsk hlam
  have hUk_val_tend : Tendsto
      (fun k ↦ W1p0.valueL (W1p0.extendByZeroL (mu := volume) (p := 2) (hsub k) (uk k)))
      atTop (𝓝 (W1p0.valueL u₁)) := by
    simpa only [W1p0.valueL_apply] using tendsto_value_of_tendsto_w1p0 hUk_tend
  obtain ⟨σ, hσ_mono, hσ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hUk_val_tend).exists_seq_tendsto_ae
  refine ⟨hlam, hUk_tend, σ, hσ_mono, ?_⟩
  have hu₁_ae : (W1p0.valueL u₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      g₁ := by rw [W1p0.valueL_apply]; exact gs.ae_eq
  filter_upwards [hσ_ae, hu₁_ae,
    ae_all_iff.2 fun j ↦ extendByZeroL_value_ae_eq_indicator (hsub (σ j)) (gsk (σ j))] with
    x hx1 hx2 hxind
  rw [← hx2]
  exact hx1.congr fun j ↦ hxind j

/-- **Log-concavity inheritance from a.e. inner approximants.**
If `g : Ω → ℝ` is continuous and strictly positive on an open convex set `Ω ⊆ ℝⁿ`, and
functions `g_k` on inner domains `Ω_k ⊆ Ω` (eventually containing every compact `K ⊆ Ω`) satisfy
log-concavity on `Ω_k` and `(Ω_k).indicator (g_k) → g` a.e. on `Ω`, then `g` is log-concave
everywhere on `Ω`. -/
theorem logConcave_of_ae_tendsto_continuous {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hg_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g x)
    {Ωk : ℕ → Opens (EuclideanSpace ℝ (Fin n))}
    (hexh : ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K → K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ∀ᶠ k in atTop, K ⊆ (Ωk k : Set (EuclideanSpace ℝ (Fin n))))
    {gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgk_lc : ∀ k, ∀ x ∈ (Ωk k : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (Ωk k : Set (EuclideanSpace ℝ (Fin n))),
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        gk k x ^ a * gk k y ^ b ≤ gk k (a • x + b • y))
    (hgk_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k ↦ (Ωk k : Set (EuclideanSpace ℝ (Fin n))).indicator (gk k) x)
        atTop (𝓝 (g x))) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        g x ^ a * g y ^ b ≤ g (a • x + b • y) := by
  intro x hx y hy a b ha hb hab
  let z : EuclideanSpace ℝ (Fin n) := a • x + b • y
  have hz : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hΩ_conv hx hy ha hb hab
  let Bad : Set (EuclideanSpace ℝ (Fin n)) :=
    {w | ¬ Tendsto (fun k ↦ (Ωk k : Set (EuclideanSpace ℝ (Fin n))).indicator (gk k) w)
      atTop (𝓝 (g w))} ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hBad_null : volume Bad = 0 := by
    have h1 := ae_iff.1 hgk_ae
    rw [Measure.restrict_apply₀' Ω.isOpen.measurableSet.nullMeasurableSet] at h1
    exact h1
  let BadShift : Set (EuclideanSpace ℝ (Fin n)) :=
    ((fun h ↦ x + h) ⁻¹' Bad) ∪ ((fun h ↦ y + h) ⁻¹' Bad) ∪ ((fun h ↦ z + h) ⁻¹' Bad)
  have hBadShift_null : volume BadShift = 0 := by
    have hmp : ∀ w : EuclideanSpace ℝ (Fin n), volume ((fun h ↦ w + h) ⁻¹' Bad) = 0 := fun w ↦ by
      rw [(measurePreserving_add_left volume w).measure_preimage
        (NullMeasurableSet.of_null hBad_null)]; exact hBad_null
    exact measure_union_null (measure_union_null (hmp x) (hmp y)) (hmp z)
  have h_shift_ex : ∀ m : ℕ, ∃ h ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / ((m : ℝ) + 1)),
      h ∉ BadShift := fun m ↦ by
    have hpos := isOpen_ball.measure_pos (μ := volume) ⟨(0 : EuclideanSpace ℝ (Fin n)),
      mem_ball_self (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))⟩
    by_contra hem
    push Not at hem
    exact hpos.not_ge ((measure_mono fun h hh ↦ hem h hh).trans hBadShift_null.le)
  choose h hh_ball hh_good using h_shift_ex
  obtain ⟨δx, hδx, hBx⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  obtain ⟨δy, hδy, hBy⟩ := Metric.isOpen_iff.1 Ω.isOpen y hy
  obtain ⟨δz, hδz, hBz⟩ := Metric.isOpen_iff.1 Ω.isOpen z hz
  let δ : ℝ := min δx (min δy δz)
  have hδ : 0 < δ := lt_min hδx (lt_min hδy hδz)
  have hh_tend : Tendsto h atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    exact ⟨M, fun m hm ↦ (mem_ball.1 (hh_ball m)).trans
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)).trans_lt
        hM)⟩
  have hineq_ev : ∀ᶠ m in atTop, g (x + h m) ^ a * g (y + h m) ^ b ≤ g (z + h m) := by
    filter_upwards [hh_tend.eventually (Metric.ball_mem_nhds 0 hδ)] with m hm
    have hhn : ‖h m‖ < δ := by simpa [mem_ball, dist_zero_right] using hm
    have hxm : x + h m ∈ (Ω : Set _) := hBx (by
      simpa [mem_ball, dist_eq_norm] using lt_of_lt_of_le hhn (min_le_left _ _))
    have hym : y + h m ∈ (Ω : Set _) := hBy (by
      simpa [mem_ball, dist_eq_norm] using
        lt_of_lt_of_le hhn ((min_le_right _ _).trans (min_le_left _ _)))
    have hzm : z + h m ∈ (Ω : Set _) := hBz (by
      simpa [mem_ball, dist_eq_norm] using
        lt_of_lt_of_le hhn ((min_le_right _ _).trans (min_le_right _ _)))
    have hx_tend : Tendsto (fun k ↦ (Ωk k : Set _).indicator (gk k) (x + h m))
        atTop (𝓝 (g (x + h m))) := by_contra fun hb' ↦ hh_good m (Or.inl (Or.inl ⟨hb', hxm⟩))
    have hy_tend : Tendsto (fun k ↦ (Ωk k : Set _).indicator (gk k) (y + h m))
        atTop (𝓝 (g (y + h m))) := by_contra fun hb' ↦ hh_good m (Or.inl (Or.inr ⟨hb', hym⟩))
    have hz_tend : Tendsto (fun k ↦ (Ωk k : Set _).indicator (gk k) (z + h m))
        atTop (𝓝 (g (z + h m))) := by_contra fun hb' ↦ hh_good m (Or.inr ⟨hb', hzm⟩)
    let K : Set (EuclideanSpace ℝ (Fin n)) := {x + h m, y + h m, z + h m}
    have hK_cpt : IsCompact K := (Set.finite_singleton _ |>.insert _ |>.insert _).isCompact
    have hK_sub : K ⊆ (Ω : Set _) := fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> assumption
    have h_ev_k : ∀ᶠ k in atTop,
        (Ωk k : Set _).indicator (gk k) (x + h m) ^ a *
            (Ωk k : Set _).indicator (gk k) (y + h m) ^ b ≤
          (Ωk k : Set _).indicator (gk k) (z + h m) := by
      filter_upwards [hexh K hK_cpt hK_sub] with k hk
      have hcomb : a • (x + h m) + b • (y + h m) = z + h m := by
        calc a • (x + h m) + b • (y + h m)
            = (a • x + b • y) + (a + b) • h m := by rw [smul_add, smul_add, add_smul]; abel
          _ = z + h m := by rw [hab, one_smul]
      rw [indicator_of_mem (hk (by simp [K])), indicator_of_mem (hk (by simp [K])),
        indicator_of_mem (hk (by simp [K])), ← hcomb]
      exact hgk_lc k _ (hk (by simp [K])) _ (hk (by simp [K])) a b ha hb hab
    exact le_of_tendsto_of_tendsto ((hx_tend.rpow_const (Or.inl (hg_pos _ hxm).ne')).mul
      (hy_tend.rpow_const (Or.inl (hg_pos _ hym).ne'))) hz_tend h_ev_k
  have hgx := (hg_cont.continuousAt (Ω.isOpen.mem_nhds hx)).tendsto.comp
    (by simpa using tendsto_const_nhds.add hh_tend)
  have hgy := (hg_cont.continuousAt (Ω.isOpen.mem_nhds hy)).tendsto.comp
    (by simpa using tendsto_const_nhds.add hh_tend)
  have hgz := (hg_cont.continuousAt (Ω.isOpen.mem_nhds hz)).tendsto.comp
    (by simpa using tendsto_const_nhds.add hh_tend)
  exact le_of_tendsto_of_tendsto ((hgx.rpow_const (Or.inl (hg_pos x hx).ne')).mul
    (hgy.rpow_const (Or.inl (hg_pos y hy).ne'))) hgz hineq_ev

end GroundStateConvergence

/-! ### 5. Harmonic-potential witness on the Euclidean unit ball -/

section Witness

/-- **Concrete witness on the unit ball `B₁(0) ⊆ ℝⁿ` (`n ≥ 1`) with harmonic potential `‖x‖²`.**
Constructs the smooth convex inner exhaustion `Ω_k` and verifies all hypotheses of
`schrodinger_eigenvalue_and_groundState_tendsto_of_exhaustion`, yielding `λ₁(Ω_k) → λ₁(B₁(0))` and
an a.e. convergent subsequence of ground states. -/
theorem convexDomainApproximation_ball_witness {n : ℕ} (hn : 0 < n) :
    let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
    let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
    ∃ (Ωk : ℕ → Opens (EuclideanSpace ℝ (Fin n)))
      (lam₁ : ℝ) (u₁ : W1p0 volume Ω 2) (g₁ : EuclideanSpace ℝ (Fin n) → ℝ)
      (lam_k : ℕ → ℝ) (uk : ∀ k, W1p0 volume (Ωk k) 2)
      (gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ k, IsC2AlphaDomain hn (Ωk k : Set (EuclideanSpace ℝ (Fin n))) (1 / 2 : ℝ≥0)) ∧
      (∀ k, closure (Ωk k : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
      IsSchrodingerGroundState Ω V lam₁ u₁ g₁ ∧
      (∀ k, IsSchrodingerGroundState (Ωk k) V (lam_k k) (uk k) (gk k)) ∧
      Tendsto lam_k atTop (𝓝 lam₁) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          Tendsto (fun j ↦ (Ωk (σ j) : Set (EuclideanSpace ℝ (Fin n))).indicator
            (gk (σ j)) x) atTop (𝓝 (g₁ x)) := by
  intro Ω V
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) := isBounded_ball
  have hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) := convex_ball 0 1
  obtain ⟨_, Ωk, -, hC2a, hconvk, hclk, hexh⟩ :=
    exists_smoothConvex_exhaustion_euclidean hn hne hbdd hconv
  have hsub : ∀ k, Ωk k ≤ Ω := fun k ↦ subset_closure.trans (hclk k)
  have hV_conv : ConvexOn ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) V :=
    (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).subset (Set.subset_univ _) hconv
  have hV_mem : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine memLp_top_of_bound (continuous_norm.pow 2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hlt : ‖x‖ < 1 := by simpa [Ω, mem_ball, dist_zero_right] using hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  have hV_loc := locally_holder_of_convexOn hV_conv
  obtain ⟨lam₁, u₁, g₁, gs⟩ := exists_isSchrodingerGroundState hn hne hbdd hconv.isPreconnected
    hV_mem (by norm_num) (by norm_num) hV_loc
  have hgs_k : ∀ k, ∃ (lam : ℝ) (u : W1p0 volume (Ωk k) 2) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      IsSchrodingerGroundState (Ωk k) V lam u g := fun k ↦
    exists_isSchrodingerGroundState hn (hC2a k).nonempty (hC2a k).isBounded
      (hconvk k).isPreconnected
      (hV_mem.mono_measure (Measure.restrict_mono (hsub k) le_rfl))
      (by norm_num) (by norm_num) (fun x hx ↦ hV_loc x (hsub k hx))
  choose lam_k uk gk gsk using hgs_k
  obtain ⟨hlam_tend, -, σ, hσ_mono, hσ_ae⟩ :=
    schrodinger_eigenvalue_and_groundState_tendsto_of_exhaustion hn hne hbdd hV_mem hsub hexh
      gs gsk
  exact ⟨Ωk, lam₁, u₁, g₁, lam_k, uk, gk, hC2a, hclk, gs, gsk, hlam_tend, σ, hσ_mono, hσ_ae⟩

end Witness

end EllipticPDE

end
