/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SemilinearParabolicSystem.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Global `C²` Defining Functions, Uniqueness, Quasi-Positivity, and Strong Minimum Principle

Standard Lean axioms comparison, uniqueness, invariance, and strict-positivity theory for
`m`-component
semilinear reaction–diffusion systems on bounded `C²` Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 1`):

1. **Global `C²` boundary defining function (`exists_c2_definingFunction_of_isC2BoundedDomain`)**:
   produces `ψ ∈ C²(ℝⁿ; ℝ)` negative on `Ω`, zero on `frontier Ω`, positive on `(closure Ω)ᶜ`, with
   `gradient ψ y ≠ 0` and `IsOuterUnitNormal Ω y (‖gradient ψ y‖⁻¹ • gradient ψ y)` on `frontier Ω`.
2. **Classical `m`-component uniqueness (`classical_dirichlet_system_solution_unique`,
   `classical_neumann_system_solution_unique`)**: exponential defining-function barrier uniqueness
   on `[0, T) × closure Ω` for admissible Hölder–Lipschitz reactions.
3. **Quasi-positivity invariance (`classical_dirichlet_system_solution_nonneg`,
   `classical_neumann_system_solution_nonneg`)**: `u ≥ 0` on `[0, T) × closure Ω` when `u₀ ≥ 0`.
4. **Strong parabolic minimum principle (`pos_on_of_parabolic_subsolution_connected`)**: moving-ball
   barrier `b(s, y) = ε₀ e^{-λ (s - t₀)} (ρ² - ‖y - y₀(s)‖²)^3` and clopen propagation on connected
   `U`, giving `classical_dirichlet_system_solution_pos_on_of_connected` and
   `classical_neumann_system_solution_pos_on_of_connected`.

## Main declarations

* `PaperLib.PDE.exists_c2_definingFunction_of_isC2BoundedDomain`,
  `PaperLib.PDE.exists_isOuterUnitNormal_of_isC2BoundedDomain`,
  `PaperLib.PDE.classical_dirichlet_system_solution_unique`,
  `PaperLib.PDE.classical_neumann_system_solution_unique`,
  `PaperLib.PDE.classical_dirichlet_system_solution_nonneg`,
  `PaperLib.PDE.classical_neumann_system_solution_nonneg`,
  `PaperLib.PDE.pos_on_of_parabolic_subsolution_connected`,
  `PaperLib.PDE.classical_dirichlet_system_solution_pos_on_of_connected`,
  `PaperLib.PDE.classical_neumann_system_solution_pos_on_of_connected`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Global `C²` boundary defining function on a bounded `C²` domain -/

section DefiningFunction

variable {n : ℕ}

private def coordCLM (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

@[simp]
private lemma coordCLM_apply (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM i x = x i := rfl

private lemma contDiff_indicator_mul_bump
    {U : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (b : ContDiffBump c) (hbU : closedBall c b.rOut ⊆ U) :
    ContDiff ℝ 2 (U.indicator fun x ↦ b x * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ closedBall c b.rOut
  · have hxU : x ∈ U := hbU hx
    have hb2 : ContDiff ℝ 2 b := (b.contDiff (n := (2 : ℕ∞))).of_le le_rfl
    exact (hb2.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hxU))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hxU) fun z hz ↦ Set.indicator_of_mem hz _)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun z hz ↦ by
        by_cases hzU : z ∈ U
        · have hdist : b.rOut ≤ dist z c :=
            le_of_lt (not_le.mp (by simpa [mem_closedBall] using hz))
          simp [Set.indicator_of_mem hzU, b.zero_of_le_dist hdist]
        · simp [Set.indicator_of_notMem hzU])

/-- Every bounded `C²` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) admits a global `C²` defining function `ψ` that
is negative on `Ω`, zero on `frontier Ω`, positive on `(closure Ω)ᶜ`, has nonvanishing gradient on
`frontier Ω`, and normalizes to the outward unit normal at every point of `frontier Ω`. -/
theorem exists_c2_definingFunction_of_isC2BoundedDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 ψ ∧
      (∀ x ∈ Ω, ψ x < 0) ∧
      (∀ y ∈ frontier Ω, ψ y = 0) ∧
      (∀ x ∈ (closure Ω)ᶜ, 0 < ψ x) ∧
      (∀ y ∈ frontier Ω, gradient ψ y ≠ 0) ∧
      (∀ y ∈ frontier Ω, IsOuterUnitNormal Ω y (‖gradient ψ y‖⁻¹ • gradient ψ y)) := by
  have hΩ_def := (isC2BoundedDomain_iff hn Ω).mp hΩ
  have hchart_data : ∀ p : frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ : ℝ),
        IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        MapsTo Φ U V ∧ MapsTo Ψ V U ∧ LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        Ω ∩ U = {x ∈ U | 0 < Φ x ⟨0, hn⟩} ∧ frontier Ω ∩ U = {x ∈ U | Φ x ⟨0, hn⟩ = 0} ∧
        0 < δ ∧ closedBall p.1 (2 * δ) ⊆ U := fun p ↦ by
    obtain ⟨U, V, Φ, Ψ, hU, hV, hpU, hΦ, hΨ, hΦUV, hΨVU, hL, hR, hΩU, hfrU⟩ :=
      hΩ_def.2.2.2 p.1 p.2
    obtain ⟨δ₀, hδ₀, hB⟩ := Metric.isOpen_iff.mp hU p.1 hpU
    exact ⟨U, V, Φ, Ψ, δ₀ / 3, hU, hV, hpU, hΦ, hΨ, hΦUV, hΨVU, hL, hR, hΩU, hfrU,
      by positivity, (closedBall_subset_ball (by linarith)).trans hB⟩
  choose U V Φ Ψ δ hU hV _ hΦ hΨ hΦUV _ hL hR hΩU hfrU hδ hcbU using hchart_data
  let g_chart : frontier Ω → EuclideanSpace ℝ (Fin n) → ℝ := fun p x ↦ -(Φ p x ⟨0, hn⟩)
  have hg_cd : ∀ p : frontier Ω, ContDiffOn ℝ 2 (g_chart p) (U p) := fun p ↦
    ((coordCLM ⟨0, hn⟩).contDiff.comp_contDiffOn (hΦ p)).neg
  have hg_grad_ne : ∀ p : frontier Ω, ∀ x ∈ U p, gradient (g_chart p) x ≠ 0 := by
    intro p x hxU hgrad0
    have hyV : Φ p x ∈ V p := hΦUV p hxU
    have hΦ_diff : DifferentiableAt ℝ (Φ p) x :=
      ((hΦ p).contDiffAt ((hU p).mem_nhds hxU)).differentiableAt two_ne_zero
    have hΨ_diff : DifferentiableAt ℝ (Ψ p) (Φ p x) :=
      ((hΨ p).contDiffAt ((hV p).mem_nhds hyV)).differentiableAt two_ne_zero
    have hev_id : (Φ p ∘ Ψ p) =ᶠ[𝓝 (Φ p x)] id :=
      Filter.eventually_of_mem ((hV p).mem_nhds hyV) fun z hz ↦ hR p hz
    have hcomp_id : (fderiv ℝ (Φ p) x).comp (fderiv ℝ (Ψ p) (Φ p x)) = .id ℝ _ := by
      have h1 : fderiv ℝ (Φ p ∘ Ψ p) (Φ p x) = fderiv ℝ id (Φ p x) := hev_id.fderiv_eq
      have hΦ_at : DifferentiableAt ℝ (Φ p) (Ψ p (Φ p x)) := by rwa [hL p hxU]
      rwa [fderiv_comp (Φ p x) hΦ_at hΨ_diff, hL p hxU, fderiv_id] at h1
    let w : EuclideanSpace ℝ (Fin n) :=
      fderiv ℝ (Ψ p) (Φ p x) (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
    have hfg : fderiv ℝ (g_chart p) x = -(coordCLM ⟨0, hn⟩).comp (fderiv ℝ (Φ p) x) :=
      ((coordCLM ⟨0, hn⟩).hasFDerivAt.comp x hΦ_diff.hasFDerivAt).neg.fderiv
    have h1 := ContinuousLinearMap.ext_iff.mp hcomp_id (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    have hval : fderiv ℝ (g_chart p) x w = -1 := by simp [hfg, w, h1]
    have h0 : fderiv ℝ (g_chart p) x w = 0 := by rw [← inner_gradient_left, hgrad0, inner_zero_left]
    linarith
  have hg_Ω : ∀ p : frontier Ω, Ω ∩ U p = {x ∈ U p | g_chart p x < 0} := fun p ↦ by
    rw [hΩU p]; ext x; simp [g_chart]
  have hg_fr : ∀ p : frontier Ω, frontier Ω ∩ U p = {x ∈ U p | g_chart p x = 0} := fun p ↦ by
    rw [hfrU p]; ext x; simp [g_chart]
  have hg_pos_ext : ∀ p : frontier Ω, ∀ x ∈ U p, x ∈ (closure Ω)ᶜ → 0 < g_chart p x := by
    intro p x hxU hxext
    have h_not_neg : ¬ g_chart p x < 0 := fun hlt ↦
      hxext (subset_closure (((Set.ext_iff.mp (hg_Ω p) x).mpr ⟨hxU, hlt⟩).1))
    have h_ne_zero : g_chart p x ≠ 0 := fun hz ↦
      hxext (frontier_subset_closure (((Set.ext_iff.mp (hg_fr p) x).mpr ⟨hxU, hz⟩).1))
    exact lt_of_le_of_ne (not_lt.mp h_not_neg) h_ne_zero.symm
  have hg_outer : ∀ p : frontier Ω, ∀ y ∈ frontier Ω, y ∈ U p →
      IsOuterUnitNormal Ω y (‖gradient (g_chart p) y‖⁻¹ • gradient (g_chart p) y) := by
    intro p y hy hyU
    have hgn : gradient (g_chart p) y ≠ 0 := hg_grad_ne p y hyU
    have hnorm1 : ‖‖gradient (g_chart p) y‖⁻¹ • gradient (g_chart p) y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgn)]
    exact (isOuterUnitNormal_iff Ω y _).mpr
      ⟨hy, hnorm1, U p, g_chart p, hU p, hyU, (hg_cd p).of_le one_le_two,
        hgn, hg_Ω p, hg_fr p, rfl⟩
  obtain ⟨t, ht⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun p : frontier Ω ↦ ball p.1 (δ p)) (fun _ ↦ isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hδ ⟨y, hy⟩)⟩)
  let bumpStruct : ∀ p : frontier Ω, ContDiffBump p.1 := fun p ↦
    { rIn := δ p, rOut := 2 * δ p, rIn_pos := hδ p, rIn_lt_rOut := by linarith [hδ p] }
  let ψ_loc : frontier Ω → EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    (U p).indicator fun x ↦ (bumpStruct p) x * g_chart p x
  have hψ_loc_cd : ∀ p : frontier Ω, ContDiff ℝ 2 (ψ_loc p) := fun p ↦
    contDiff_indicator_mul_bump (hU p) (hg_cd p) (bumpStruct p) (hcbU p)
  let ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ p ∈ t, ψ_loc p x
  have hρ₀_cd : ContDiff ℝ 2 ρ₀ := ContDiff.sum fun p _ ↦ hψ_loc_cd p
  let W : Set (EuclideanSpace ℝ (Fin n)) := ⋃ p ∈ t, ball p.1 (δ p)
  have hW_open : IsOpen W := isOpen_biUnion fun p _ ↦ isOpen_ball
  have hψ_nonpos_Ω : ∀ p : frontier Ω, ∀ x ∈ Ω, ψ_loc p x ≤ 0 := fun p x hx ↦ by
    dsimp only [ψ_loc]
    by_cases hxU : x ∈ U p
    · rw [Set.indicator_of_mem hxU]
      exact mul_nonpos_of_nonneg_of_nonpos (bumpStruct p).nonneg
        (((Set.ext_iff.mp (hg_Ω p) x).mp ⟨hx, hxU⟩).2).le
    · simp [Set.indicator_of_notMem hxU]
  have hρ₀_neg_W : ∀ x ∈ Ω ∩ W, ρ₀ x < 0 := fun x ⟨hxΩ, hxW⟩ ↦ by
    obtain ⟨p₀, hp₀t, hxB⟩ := mem_iUnion₂.mp hxW
    have hxU : x ∈ U p₀ :=
      hcbU p₀ (ball_subset_closedBall (ball_subset_ball (by linarith [hδ p₀]) hxB))
    have hterm : ψ_loc p₀ x < 0 := by
      simp only [ψ_loc, Set.indicator_of_mem hxU]
      rw [(bumpStruct p₀).one_of_mem_closedBall (ball_subset_closedBall hxB), one_mul]
      exact ((Set.ext_iff.mp (hg_Ω p₀) x).mp ⟨hxΩ, hxU⟩).2
    have hle := Finset.sum_le_sum_of_subset_of_nonpos (Finset.singleton_subset_iff.mpr hp₀t)
      fun p _ _ ↦ hψ_nonpos_Ω p x hxΩ
    rw [Finset.sum_singleton] at hle
    exact hle.trans_lt hterm
  have hψ_zero_fr : ∀ p : frontier Ω, ∀ y ∈ frontier Ω, ψ_loc p y = 0 := fun p y hy ↦ by
    dsimp only [ψ_loc]
    by_cases hyU : y ∈ U p
    · rw [Set.indicator_of_mem hyU, ((Set.ext_iff.mp (hg_fr p) y).mp ⟨hy, hyU⟩).2, mul_zero]
    · simp [Set.indicator_of_notMem hyU]
  have hψ_nonneg_ext : ∀ p : frontier Ω, ∀ x ∈ (closure Ω)ᶜ, 0 ≤ ψ_loc p x := fun p x hx ↦ by
    dsimp only [ψ_loc]
    by_cases hxU : x ∈ U p
    · rw [Set.indicator_of_mem hxU]
      exact mul_nonneg (bumpStruct p).nonneg (hg_pos_ext p x hxU hx).le
    · simp [Set.indicator_of_notMem hxU]
  have hρ₀_pos_W : ∀ x ∈ (closure Ω)ᶜ ∩ W, 0 < ρ₀ x := fun x ⟨hxext, hxW⟩ ↦ by
    obtain ⟨p₀, hp₀t, hxB⟩ := mem_iUnion₂.mp hxW
    have hxU : x ∈ U p₀ :=
      hcbU p₀ (ball_subset_closedBall (ball_subset_ball (by linarith [hδ p₀]) hxB))
    have hterm : 0 < ψ_loc p₀ x := by
      simp only [ψ_loc, Set.indicator_of_mem hxU]
      rw [(bumpStruct p₀).one_of_mem_closedBall (ball_subset_closedBall hxB), one_mul]
      exact hg_pos_ext p₀ x hxU hxext
    have hge := Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hp₀t)
      fun p _ _ ↦ hψ_nonneg_ext p x hxext
    rw [Finset.sum_singleton] at hge
    exact hterm.trans_le hge
  have hsep : ∃ ε₀ > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      Metric.infDist x (frontier Ω) ≤ ε₀ → x ∈ W := by
    by_cases hWc : Wᶜ.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := hΩ.isCompact_frontier.exists_isMinOn hΩ.frontier_nonempty
        (Metric.continuous_infDist_pt Wᶜ).continuousOn
      have hd_pos : 0 < Metric.infDist y₀ Wᶜ :=
        (hW_open.isClosed_compl.notMem_iff_infDist_pos hWc).mp (not_not.mpr (ht hy₀))
      refine ⟨Metric.infDist y₀ Wᶜ / 2, half_pos hd_pos, fun x hx ↦ ?_⟩
      by_contra hxW
      obtain ⟨y, hyfr, hyd⟩ :=
        hΩ.isCompact_frontier.exists_infDist_eq_dist hΩ.frontier_nonempty x
      have h1 : Metric.infDist y₀ Wᶜ ≤ Metric.infDist y Wᶜ := hmin hyfr
      have h2 : Metric.infDist y Wᶜ ≤ dist y x := Metric.infDist_le_dist_of_mem hxW
      rw [dist_comm, ← hyd] at h2
      linarith
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hWc
      exact ⟨1, one_pos, fun x _ ↦ hWc ▸ mem_univ x⟩
  obtain ⟨ε₀, hε₀, hW_strip⟩ := hsep
  let S_in : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Ω | ε₀ / 2 < Metric.infDist x (frontier Ω)}
  let S_out : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ (closure Ω)ᶜ | ε₀ / 2 < Metric.infDist x (frontier Ω)}
  have hS_in_open : IsOpen S_in :=
    hΩ.isOpen.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt (frontier Ω)))
  have hS_out_open : IsOpen S_out :=
    isClosed_closure.isOpen_compl.inter
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt (frontier Ω)))
  obtain ⟨η_in, hη_in_supp, hη_in_cd, hη_in_rng⟩ :=
    hS_in_open.exists_contDiff_support_eq (n := (2 : ℕ∞))
  obtain ⟨η_out, hη_out_supp, hη_out_cd, hη_out_rng⟩ :=
    hS_out_open.exists_contDiff_support_eq (n := (2 : ℕ∞))
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ₀ x - η_in x + η_out x
  have hψ_cd : ContDiff ℝ 2 ψ :=
    (hρ₀_cd.sub (hη_in_cd.of_le le_rfl)).add (hη_out_cd.of_le le_rfl)
  have hη_in_nn : ∀ x, 0 ≤ η_in x := fun x ↦ (hη_in_rng (mem_range_self x)).1
  have hη_out_nn : ∀ x, 0 ≤ η_out x := fun x ↦ (hη_out_rng (mem_range_self x)).1
  have hη_in_zero : ∀ x, x ∉ Ω → η_in x = 0 := fun x hx ↦
    Function.notMem_support.mp fun hs ↦ hx (hη_in_supp ▸ hs).1
  have hη_out_zero : ∀ x ∈ closure Ω, η_out x = 0 := fun x hx ↦
    Function.notMem_support.mp fun hs ↦ (hη_out_supp ▸ hs).1 hx
  have hψ_neg_Ω : ∀ x ∈ Ω, ψ x < 0 := fun x hxΩ ↦ by
    have h_out : η_out x = 0 := hη_out_zero x (subset_closure hxΩ)
    by_cases hdist : Metric.infDist x (frontier Ω) ≤ ε₀
    · linarith [hρ₀_neg_W x ⟨hxΩ, hW_strip x hdist⟩, hη_in_nn x, show ψ x = _ from rfl]
    · push Not at hdist
      have hpos_in : 0 < η_in x := lt_of_le_of_ne (hη_in_nn x)
        (Ne.symm (Function.mem_support.mp (hη_in_supp.symm ▸ (⟨hxΩ, by linarith⟩ : x ∈ S_in))))
      linarith [Finset.sum_nonpos (s := t) fun p _ ↦ hψ_nonpos_Ω p x hxΩ, show ψ x = _ from rfl]
  have hψ_zero_on_fr : ∀ y ∈ frontier Ω, ψ y = 0 := fun y hy ↦ by
    have h0 : ρ₀ y = 0 := Finset.sum_eq_zero fun p _ ↦ hψ_zero_fr p y hy
    have h_in : η_in y = 0 := hη_in_zero y fun hyΩ ↦ hy.2 (hΩ.isOpen.interior_eq.symm ▸ hyΩ)
    simp [ψ, h0, h_in, hη_out_zero y (frontier_subset_closure hy)]
  have hψ_pos_ext : ∀ x ∈ (closure Ω)ᶜ, 0 < ψ x := fun x hxext ↦ by
    have h_in : η_in x = 0 := hη_in_zero x fun hxΩ ↦ hxext (subset_closure hxΩ)
    by_cases hdist : Metric.infDist x (frontier Ω) ≤ ε₀
    · linarith [hρ₀_pos_W x ⟨hxext, hW_strip x hdist⟩, hη_out_nn x, show ψ x = _ from rfl]
    · push Not at hdist
      have hpos_out : 0 < η_out x := lt_of_le_of_ne (hη_out_nn x)
        (Ne.symm (Function.mem_support.mp (hη_out_supp.symm ▸ (⟨hxext, by linarith⟩ : x ∈ S_out))))
      linarith [Finset.sum_nonneg (s := t) fun p _ ↦ hψ_nonneg_ext p x hxext, show ψ x = _ from rfl]
  let N_fr : Set (EuclideanSpace ℝ (Fin n)) := {x | Metric.infDist x (frontier Ω) < ε₀ / 2}
  have hN_fr_open : IsOpen N_fr :=
    isOpen_lt (Metric.continuous_infDist_pt (frontier Ω)) continuous_const
  have hψ_eq_ρ₀ : ∀ x ∈ N_fr, ψ x = ρ₀ x := fun x hx ↦ by
    have h1 : η_in x = 0 := Function.notMem_support.mp fun hs ↦
      not_lt_of_ge (le_of_lt hx) (hη_in_supp ▸ hs).2
    have h2 : η_out x = 0 := Function.notMem_support.mp fun hs ↦
      not_lt_of_ge (le_of_lt hx) (hη_out_supp ▸ hs).2
    simp [ψ, h1, h2]
  have hgrad_fr : ∀ y ∈ frontier Ω,
      gradient ψ y ≠ 0 ∧ IsOuterUnitNormal Ω y (‖gradient ψ y‖⁻¹ • gradient ψ y) := by
    intro y hy
    obtain ⟨p₀, hp₀t, hyB⟩ := mem_iUnion₂.mp (ht hy)
    have hyU₀ : y ∈ U p₀ :=
      hcbU p₀ (ball_subset_closedBall (ball_subset_ball (by linarith [hδ p₀]) hyB))
    let ν₀ : EuclideanSpace ℝ (Fin n) :=
      ‖gradient (g_chart p₀) y‖⁻¹ • gradient (g_chart p₀) y
    have hν₀ : IsOuterUnitNormal Ω y ν₀ := hg_outer p₀ y hy hyU₀
    have hyN : y ∈ N_fr := by
      change Metric.infDist y (frontier Ω) < ε₀ / 2
      rw [Metric.infDist_zero_of_mem hy]; positivity
    have hev : ψ =ᶠ[𝓝 y] ρ₀ :=
      Filter.eventually_of_mem (hN_fr_open.mem_nhds hyN) fun z hz ↦ hψ_eq_ρ₀ z hz
    have hterm_grad : ∀ p : frontier Ω,
        ∃ c_p : ℝ, 0 ≤ c_p ∧ (p = p₀ → 0 < c_p) ∧ gradient (ψ_loc p) y = c_p • ν₀ := by
      intro p
      by_cases hyU : y ∈ U p
      · have h_ind : ψ_loc p =ᶠ[𝓝 y] fun z ↦ (bumpStruct p) z * g_chart p z :=
          Filter.eventually_of_mem ((hU p).mem_nhds hyU) fun z hz ↦ Set.indicator_of_mem hz _
        have hg_y0 : g_chart p y = 0 := ((Set.ext_iff.mp (hg_fr p) y).mp ⟨hy, hyU⟩).2
        have hb_diff : DifferentiableAt ℝ (bumpStruct p) y :=
          (bumpStruct p).contDiff.contDiffAt.differentiableAt two_ne_zero
        have hg_diff : DifferentiableAt ℝ (g_chart p) y :=
          ((hg_cd p).contDiffAt ((hU p).mem_nhds hyU)).differentiableAt two_ne_zero
        have hprod_fd : fderiv ℝ (fun z ↦ (bumpStruct p) z * g_chart p z) y =
            (bumpStruct p) y • fderiv ℝ (g_chart p) y := by
          have h : fderiv ℝ (fun z ↦ (bumpStruct p) z * g_chart p z) y = _ :=
            (hb_diff.hasFDerivAt.mul hg_diff.hasFDerivAt).fderiv
          rw [h, hg_y0, zero_smul, add_zero]
        have hgr_eq : gradient (ψ_loc p) y = (bumpStruct p) y • gradient (g_chart p) y := by
          simp only [gradient, h_ind.fderiv_eq.trans hprod_fd, map_smul]
        have hνp : ‖gradient (g_chart p) y‖⁻¹ • gradient (g_chart p) y = ν₀ :=
          (hg_outer p y hy hyU).unique hν₀
        have hg_norm_pos : 0 < ‖gradient (g_chart p) y‖ :=
          norm_pos_iff.mpr (hg_grad_ne p y hyU)
        have hg_dir : gradient (g_chart p) y = ‖gradient (g_chart p) y‖ • ν₀ := by
          rw [← hνp, smul_smul, mul_inv_cancel₀ hg_norm_pos.ne', one_smul]
        refine ⟨(bumpStruct p) y * ‖gradient (g_chart p) y‖,
          mul_nonneg (bumpStruct p).nonneg hg_norm_pos.le, fun hp_eq ↦ ?_, ?_⟩
        · subst hp_eq
          rw [(bumpStruct p).one_of_mem_closedBall (ball_subset_closedBall hyB), one_mul]
          exact hg_norm_pos
        · rw [hgr_eq]
          conv_lhs => rw [hg_dir]
          rw [smul_smul]
      · by_cases hx_cb : y ∈ closedBall p.1 (2 * δ p)
        · exact absurd (hcbU p hx_cb) hyU
        · have hz_ev : ψ_loc p =ᶠ[𝓝 y] 0 :=
            Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx_cb) fun z hz ↦ by
              by_cases hzU : z ∈ U p
              · have hd_le : (bumpStruct p).rOut ≤ dist z p.1 :=
                  le_of_lt (not_le.mp (by simpa [mem_closedBall] using hz))
                simp [ψ_loc, Set.indicator_of_mem hzU, (bumpStruct p).zero_of_le_dist hd_le]
              · simp [ψ_loc, Set.indicator_of_notMem hzU]
          exact ⟨0, le_rfl, fun hp_eq ↦ absurd (hp_eq ▸ hyU₀) hyU,
            by simp [gradient, hz_ev.fderiv_eq]⟩
    choose c_fn hc_nn hc_p₀ hc_grad using hterm_grad
    have hgrad_sum : gradient ψ y = (∑ p ∈ t, c_fn p) • ν₀ := by
      have hfd_sum : fderiv ℝ ψ y = ∑ p ∈ t, fderiv ℝ (ψ_loc p) y :=
        hev.fderiv_eq.trans
          (fderiv_fun_sum fun p _ ↦ (hψ_loc_cd p).contDiffAt.differentiableAt two_ne_zero)
      have hgr_sum : gradient ψ y = ∑ p ∈ t, gradient (ψ_loc p) y := by
        simp only [gradient, hfd_sum, map_sum]
      rw [hgr_sum, Finset.sum_congr rfl fun p _ ↦ hc_grad p, ← Finset.sum_smul]
    have hc_pos : 0 < ∑ p ∈ t, c_fn p := by
      have hge := Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hp₀t)
        fun p _ _ ↦ hc_nn p
      rw [Finset.sum_singleton] at hge
      exact (hc_p₀ p₀ rfl).trans_le hge
    have hnorm_pos : ‖gradient ψ y‖ = ∑ p ∈ t, c_fn p := by
      rw [hgrad_sum, norm_smul, Real.norm_of_nonneg hc_pos.le, hν₀.norm_eq_one, mul_one]
    have hgn : gradient ψ y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_pos; linarith
    have hdir : ‖gradient ψ y‖⁻¹ • gradient ψ y = ν₀ := by
      rw [hnorm_pos, hgrad_sum, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    exact ⟨hgn, hdir.symm ▸ hν₀⟩
  exact ⟨ψ, hψ_cd, hψ_neg_Ω, hψ_zero_on_fr, hψ_pos_ext,
    fun y hy ↦ (hgrad_fr y hy).1, fun y hy ↦ (hgrad_fr y hy).2⟩

/-- Every boundary point of a bounded `C²` domain admits a unique outward unit normal. -/
theorem exists_isOuterUnitNormal_of_isC2BoundedDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ frontier Ω) :
    ∃ ν : EuclideanSpace ℝ (Fin n), IsOuterUnitNormal Ω y ν := by
  obtain ⟨ψ, _, _, _, _, _, hν⟩ := exists_c2_definingFunction_of_isC2BoundedDomain hΩ
  exact ⟨‖gradient ψ y‖⁻¹ • gradient ψ y, hν y hy⟩

end DefiningFunction

/-! ### 2. Classical `m`-component uniqueness and quasi-positivity invariance -/

section UniquenessAndPositivity

variable {n m : ℕ}

private lemma deriv_nonneg_of_le_on_Icc_left {f : ℝ → ℝ} {a s₀ d_val : ℝ} (ha : a < s₀)
    (hle : ∀ s ∈ Icc a s₀, f s ≤ f s₀) (hd : HasDerivAt f d_val s₀) :
    0 ≤ d_val := by
  by_contra hneg; push Not at hneg
  have htend := hd.tendsto_slope_zero_left.eventually (Iio_mem_nhds hneg)
  obtain ⟨h, hslope, hh_gt, hh_lt⟩ :=
    (htend.and (Ioo_mem_nhdsLT (sub_neg.mpr ha))).exists
  have hdiff_nonpos : f (s₀ + h) - f s₀ ≤ 0 :=
    sub_nonpos.mpr (hle (s₀ + h) ⟨by linarith, by linarith⟩)
  have hnn : 0 ≤ h⁻¹ • (f (s₀ + h) - f s₀) := by
    rw [smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.mpr hh_lt).le hdiff_nonpos
  exact absurd hslope (not_lt_of_ge hnn)

private lemma deriv_nonpos_of_ge_on_Icc_left {f : ℝ → ℝ} {a s₀ d_val : ℝ} (ha : a < s₀)
    (hge : ∀ s ∈ Icc a s₀, f s₀ ≤ f s) (hd : HasDerivAt f d_val s₀) :
    d_val ≤ 0 := by
  linarith [deriv_nonneg_of_le_on_Icc_left (f := fun s ↦ -f s) ha
    (fun s hs ↦ neg_le_neg (hge s hs)) hd.neg]

private lemma inner_grad_outerNormal_nonpos_of_isMinOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {gH : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y ν : EuclideanSpace ℝ (Fin n)} (hν : IsOuterUnitNormal Ω y ν)
    (hH_cont : ContinuousOn H (closure Ω)) (hH_diff : DifferentiableOn ℝ H Ω)
    (hgH_cont : ContinuousOn gH (closure Ω)) (hgH_eq : ∀ x ∈ Ω, gradient H x = gH x)
    (hmin : IsMinOn H (closure Ω) y) :
    ⟪gH y, ν⟫_ℝ ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨r, hr_pos, hray⟩ := hν.exists_inward_ray
  have hgH_y : ContinuousWithinAt (fun z ↦ ⟪gH z, ν⟫_ℝ) (closure Ω) y :=
    (hgH_cont y (frontier_subset_closure hν.mem_frontier)).inner continuousWithinAt_const
  rw [Metric.continuousWithinAt_iff] at hgH_y
  obtain ⟨δ, hδ, hclose⟩ := hgH_y (⟪gH y, ν⟫_ℝ / 2) (half_pos hpos)
  let s₀ : ℝ := min (r / 2) (δ / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hr_pos) (half_pos hδ)
  have hs₀_lt_r : s₀ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y - s • ν
  have hγ_Ω : ∀ s ∈ Ioo 0 s₀, γ s ∈ Ω := fun s hs ↦ hray s ⟨hs.1, hs.2.trans hs₀_lt_r⟩
  have hγ_cl : ∀ s ∈ Icc 0 s₀, γ s ∈ closure Ω := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simpa [γ] using frontier_subset_closure hν.mem_frontier
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact subset_closure (hray s₀ ⟨hs_pos, hs₀_lt_r⟩)
      · exact subset_closure (hγ_Ω s ⟨hs_pos, hs_lt⟩)
  have hcomp_cont : ContinuousOn (H ∘ γ) (Icc 0 s₀) :=
    hH_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn hγ_cl
  have hcomp_deriv : ∀ s ∈ Ioo 0 s₀, HasDerivAt (H ∘ γ) (-⟪gH (γ s), ν⟫_ℝ) s := fun s hs ↦ by
    have hxΩ : γ s ∈ Ω := hγ_Ω s hs
    have hHd : DifferentiableAt ℝ H (γ s) :=
      (hH_diff (γ s) hxΩ).differentiableAt (hΩ_open.mem_nhds hxΩ)
    have hline : HasDerivAt γ (-ν) s := by
      simpa [γ, one_smul] using ((hasDerivAt_id s).smul_const ν).const_sub y
    have hc := hHd.hasFDerivAt.comp_hasDerivAt s hline
    rwa [← inner_gradient_left, hgH_eq (γ s) hxΩ, inner_neg_right] at hc
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (H ∘ γ)
    (fun s ↦ -⟪gH (γ s), ν⟫_ℝ) hs₀_pos hcomp_cont hcomp_deriv
  have hc_dist : dist (γ c) y < δ := by
    rw [dist_eq_norm, show γ c - y = -(c • ν) by simp [γ], norm_neg, norm_smul,
      Real.norm_of_nonneg hc_mem.1.le, hν.norm_eq_one, mul_one]
    exact hc_mem.2.trans_le ((min_le_right _ _).trans (half_lt_self hδ).le)
  have hc_in := hclose (subset_closure (hγ_Ω c hc_mem)) hc_dist
  rw [Real.dist_eq] at hc_in
  have hslope_nn : 0 ≤ (H (γ s₀) - H (γ 0)) / s₀ := by
    have hγ0 : γ 0 = y := by simp [γ]
    rw [hγ0]
    exact div_nonneg (sub_nonneg.mpr (hmin (hγ_cl s₀ ⟨hs₀_pos.le, le_rfl⟩))) hs₀_pos.le
  have hslope_eq : (H (γ s₀) - H (γ 0)) / s₀ = -⟪gH (γ c), ν⟫_ℝ := by simpa using hc_eq.symm
  linarith [(abs_lt.mp hc_in).1]

private lemma neumann_boundary_contact_impossible
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {ψ f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {c_exp C₀ : ℝ}
    (hψ_cd : ContDiff ℝ 2 ψ) (hc_pos : 0 < c_exp)
    (hψ_gn : gradient ψ x₀ ≠ 0)
    (hν₀ : IsOuterUnitNormal Ω x₀ (‖gradient ψ x₀‖⁻¹ • gradient ψ x₀))
    (hf_cont : ContinuousOn f (closure Ω)) (hf_cd : ContDiffOn ℝ 2 f Ω)
    (hg_cont : ContinuousOn g (closure Ω)) (hg_eq : ∀ x ∈ Ω, gradient f x = g x)
    (hg_le : ⟪g x₀, ‖gradient ψ x₀‖⁻¹ • gradient ψ x₀⟫_ℝ ≤ 0)
    (heq_x₀ : f x₀ = c_exp * (C₀ + ψ x₀))
    (hle_cl : ∀ y ∈ closure Ω, f y ≤ c_exp * (C₀ + ψ y)) : False := by
  let H : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ c_exp * (C₀ + ψ y) - f y
  have hmin : IsMinOn H (closure Ω) x₀ := fun y hy ↦ by
    change c_exp * (C₀ + ψ x₀) - f x₀ ≤ c_exp * (C₀ + ψ y) - f y
    rw [heq_x₀, sub_self]
    exact sub_nonneg.mpr (hle_cl y hy)
  have hψ_grad_cont : Continuous (gradient ψ) :=
    (hψ_cd.of_le one_le_two).continuous_gradient (by norm_num)
  have hgH_cont : ContinuousOn (c_exp • gradient ψ - g) (closure Ω) :=
    (continuousOn_const.smul hψ_grad_cont.continuousOn).sub hg_cont
  have hH_cont : ContinuousOn H (closure Ω) :=
    ((continuous_const.mul (continuous_const.add hψ_cd.continuous)).continuousOn).sub hf_cont
  have hH_diff : DifferentiableOn ℝ H Ω :=
    (((differentiable_const _).mul
      ((differentiable_const _).add (hψ_cd.differentiable two_ne_zero))).differentiableOn).sub
      (hf_cd.differentiableOn two_ne_zero)
  have hgH_eq : ∀ x ∈ Ω, gradient H x = (c_exp • gradient ψ - g) x := fun x hx ↦ by
    have h1 := (((hψ_cd.differentiable two_ne_zero x).hasFDerivAt.const_add C₀).const_mul c_exp)
    have h2 : DifferentiableAt ℝ f x :=
      (hf_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero
    have hsub : fderiv ℝ H x = _ := (h1.sub h2.hasFDerivAt).fderiv
    rw [Pi.sub_apply, Pi.smul_apply, ← hg_eq x hx]
    simp only [gradient, hsub, map_sub, map_smul]
  have hle_zero := inner_grad_outerNormal_nonpos_of_isMinOn hΩ_open hν₀
    hH_cont hH_diff hgH_cont hgH_eq hmin
  have hψ_norm_pos : 0 < ‖gradient ψ x₀‖ := norm_pos_iff.mpr hψ_gn
  have hψ_inner : ⟪gradient ψ x₀, ‖gradient ψ x₀‖⁻¹ • gradient ψ x₀⟫_ℝ = ‖gradient ψ x₀‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hψ_norm_pos.ne']
  simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_left, real_inner_smul_left, hψ_inner]
    at hle_zero
  linarith [mul_pos hc_pos hψ_norm_pos]

private lemma exists_first_zero_crossing_on_compact
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKne : K.Nonempty) {T₀ : ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hΦ_cont : ContinuousOn Φ (Icc 0 T₀ ×ˢ K))
    (hΦ0 : ∀ x ∈ K, Φ (0, x) < 0)
    {t₁ : ℝ} {x₁ : EuclideanSpace ℝ (Fin n)} (ht₁ : t₁ ∈ Icc 0 T₀) (hx₁ : x₁ ∈ K)
    (hΦ1 : 0 ≤ Φ (t₁, x₁)) :
    ∃ t₀ ∈ Ioc 0 t₁, ∃ x₀ ∈ K,
      Φ (t₀, x₀) = 0 ∧ ∀ s ∈ Icc 0 t₀, ∀ x ∈ K, Φ (s, x) ≤ 0 := by
  let S : Set ℝ := {s ∈ Icc 0 t₁ | ∃ x ∈ K, 0 ≤ Φ (s, x)}
  have hSne : S.Nonempty := ⟨t₁, ⟨ht₁.1, le_rfl⟩, x₁, hx₁, hΦ1⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_ge : 0 ≤ t₀ := le_csInf hSne fun s hs ↦ hs.1.1
  have ht₀_le : t₀ ≤ t₁ := csInf_le hSbdd ⟨⟨ht₁.1, le_rfl⟩, x₁, hx₁, hΦ1⟩
  have ht₀_Icc : t₀ ∈ Icc 0 T₀ := ⟨ht₀_ge, ht₀_le.trans ht₁.2⟩
  have hex_t₀ : ∃ x₀ ∈ K, 0 ≤ Φ (t₀, x₀) := by
    by_contra hall_neg; push Not at hall_neg
    have hopen_neg : ∀ x ∈ K, ∃ δ_x > 0, ∃ U_x, IsOpen U_x ∧ x ∈ U_x ∧
        ∀ s ∈ Icc 0 T₀, |s - t₀| < δ_x → ∀ y ∈ U_x ∩ K, Φ (s, y) < 0 := fun x hx ↦ by
      have hcw := hΦ_cont (t₀, x) ⟨ht₀_Icc, hx⟩
      rw [Metric.continuousWithinAt_iff] at hcw
      obtain ⟨δ, hδ, hcl⟩ := hcw (-Φ (t₀, x) / 2) (by linarith [hall_neg x hx])
      refine ⟨δ, hδ, ball x δ, isOpen_ball, mem_ball_self hδ, fun s hs hds y ⟨hyB, hyK⟩ ↦ ?_⟩
      have hd : dist (s, y) (t₀, x) < δ := by
        rw [Prod.dist_eq]; exact max_lt (by simpa [Real.dist_eq] using hds) hyB
      have h := hcl ⟨hs, hyK⟩ hd
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2, hall_neg x hx]
    choose δ_f hδ_f U_f hU_open hxU hneg_loc using hopen_neg
    obtain ⟨F_fin, hcover⟩ := hK.elim_finite_subcover (fun x : K ↦ U_f x.1 x.2)
      (fun x ↦ hU_open x.1 x.2) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩)
    obtain ⟨q₀, hq₀K⟩ := hKne
    obtain ⟨i₀, hi₀F, _⟩ := mem_iUnion₂.mp (hcover hq₀K)
    let δ_min : ℝ := F_fin.inf' ⟨i₀, hi₀F⟩ fun p ↦ δ_f p.1 p.2
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_f p.1 p.2
    obtain ⟨s, hsS, hs_lt⟩ := (csInf_lt_iff hSbdd hSne).mp (lt_add_of_pos_right t₀ hδ_min_pos)
    obtain ⟨x_s, hx_sK, hΦ_nn⟩ := hsS.2
    obtain ⟨p, hpF, hx_sU⟩ := mem_iUnion₂.mp (hcover hx_sK)
    have hds : |s - t₀| < δ_f p.1 p.2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (csInf_le hSbdd hsS))]
      exact (sub_lt_iff_lt_add'.mpr hs_lt).trans_le (Finset.inf'_le _ hpF)
    linarith [hneg_loc p.1 p.2 s ⟨hsS.1.1, hsS.1.2.trans ht₁.2⟩ hds x_s ⟨hx_sU, hx_sK⟩]
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge fun h0 ↦ by
    obtain ⟨x₀, hx₀K, hnn⟩ := hex_t₀; linarith [h0 ▸ hΦ0 x₀ hx₀K]
  have hle_before : ∀ s ∈ Ico 0 t₀, ∀ x ∈ K, Φ (s, x) < 0 := fun s hs x hx ↦ by
    by_contra hnn; push Not at hnn
    exact not_le_of_gt hs.2 (csInf_le hSbdd ⟨⟨hs.1, hs.2.le.trans ht₀_le⟩, x, hx, hnn⟩)
  have hle_all : ∀ s ∈ Icc 0 t₀, ∀ x ∈ K, Φ (s, x) ≤ 0 := fun s hs x hx ↦ by
    rcases eq_or_lt_of_le hs.2 with h_eq | hslt
    · rw [h_eq]
      have hcont_s : ContinuousWithinAt (fun r ↦ Φ (r, x)) (Icc 0 T₀) t₀ :=
        (hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr ↦ ⟨hr, hx⟩)) t₀ ht₀_Icc
      by_contra hgt; push Not at hgt
      rw [Metric.continuousWithinAt_iff] at hcont_s
      obtain ⟨η, hη, hcl⟩ := hcont_s (Φ (t₀, x) / 2) (half_pos hgt)
      let r : ℝ := max (t₀ / 2) (t₀ - η / 2)
      have hr_Ico : r ∈ Ico 0 t₀ :=
        ⟨le_trans (half_pos ht₀_pos).le (le_max_left _ _),
         max_lt (half_lt_self ht₀_pos) (by linarith)⟩
      have hr_dist : dist r t₀ < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_Ico.2)]
        linarith [le_max_right (t₀ / 2) (t₀ - η / 2)]
      have h1 := hcl ⟨hr_Ico.1, hr_Ico.2.le.trans ht₀_Icc.2⟩ hr_dist
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1, hle_before r hr_Ico x hx]
    · exact (hle_before s ⟨hs.1, hslt⟩ x hx).le
  obtain ⟨x₀, hx₀K, hnn⟩ := hex_t₀
  exact ⟨t₀, ⟨ht₀_pos, ht₀_le⟩, x₀, hx₀K,
    le_antisymm (hle_all t₀ ⟨ht₀_ge, le_rfl⟩ x₀ hx₀K) hnn, hle_all⟩

private lemma sup_envelope_le_zero_of_barrier
    {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) {T₀ L : ℝ} (hm : Nonempty (Fin m))
    {E : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hE_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ E p.1 p.2)
      (Icc 0 T₀ ×ˢ closure Ω))
    (hE0 : ∀ x ∈ closure Ω, E 0 x ≤ 0)
    (hwitness : ∀ t₀ ∈ Icc 0 T₀, 0 < t₀ → ∀ x₀ ∈ closure Ω, ∀ b_val : ℝ, 0 < b_val →
      E t₀ x₀ = b_val →
      ∃ (j₀ : Fin m) (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
        φ t₀ x₀ = b_val ∧ (∀ s ∈ Icc 0 t₀, ∀ y ∈ closure Ω, φ s y ≤ E s y) ∧
        ContinuousOn (φ t₀) (closure Ω) ∧ ContDiffOn ℝ 2 (φ t₀) Ω ∧
        ((∀ y ∈ frontier Ω, φ t₀ y ≤ 0) ∨
          (∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
            ContinuousOn g (closure Ω) ∧ (∀ x ∈ Ω, gradient (φ t₀) x = g x) ∧
            (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν → ⟪g y, ν⟫_ℝ ≤ 0))) ∧
        (x₀ ∈ Ω → DifferentiableAt ℝ (fun s ↦ φ s x₀) t₀ ∧
          deriv (fun s ↦ φ s x₀) t₀ - d j₀ * Laplacian.laplacian (φ t₀) x₀ ≤ L * b_val)) :
    ∀ t ∈ Icc 0 T₀, ∀ x ∈ closure Ω, E t x ≤ 0 := by
  obtain ⟨i_witness⟩ := hm
  intro t₁ ht₁ x₁ hx₁
  obtain ⟨ψ, hψ_cd, _, _, _, hψ_gn, hψ_outer⟩ :=
    exists_c2_definingFunction_of_isC2BoundedDomain hΩ
  obtain ⟨M_ψ, hM_ψ⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hψ_cd.continuous.continuousOn
  obtain ⟨B₀_raw, hB₀_raw⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hψ_cd.continuous_laplacian.continuousOn
  let A : ℝ := max M_ψ 0
  let B₀ : ℝ := max B₀_raw 0
  have hψ_pos_factor : ∀ x ∈ closure Ω, 1 ≤ A + 1 + ψ x := fun x hx ↦ by
    have h := hM_ψ x hx; rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1, le_max_left M_ψ 0]
  have hΔψ_le : ∀ x ∈ closure Ω, |Laplacian.laplacian ψ x| ≤ B₀ := fun x hx ↦ by
    have h := hB₀_raw x hx; rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left B₀_raw 0)
  let hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i_witness, Finset.mem_univ _⟩
  let D_star : ℝ := Finset.univ.sup' hne_m fun j ↦ d j * B₀
  have hD_star_nn : 0 ≤ D_star :=
    (mul_nonneg (hd i_witness).le (le_max_right B₀_raw 0)).trans
      (Finset.le_sup' (fun j ↦ d j * B₀) (Finset.mem_univ i_witness))
  let K_exp : ℝ := L + D_star + 1
  suffices hall_ε : ∀ ε > 0, E t₁ x₁ ≤ ε * (Real.exp (K_exp * t₁) * (A + 1 + ψ x₁)) by
    by_contra hgt; push Not at hgt
    let P_pos : ℝ := Real.exp (K_exp * t₁) * (A + 1 + ψ x₁)
    have hP_pos : 0 < P_pos := mul_pos (Real.exp_pos _) (by linarith [hψ_pos_factor x₁ hx₁])
    have h := hall_ε (E t₁ x₁ / (2 * P_pos)) (div_pos hgt (by positivity))
    change E t₁ x₁ ≤ E t₁ x₁ / (2 * P_pos) * P_pos at h
    have heq : E t₁ x₁ / (2 * P_pos) * P_pos = E t₁ x₁ / 2 := by field_simp [hP_pos.ne']
    linarith
  intro ε hε
  let β : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t x ↦ ε * Real.exp (K_exp * t) * (A + 1 + ψ x)
  have hβ_pos : ∀ t, ∀ x ∈ closure Ω, 0 < β t x := fun t x hx ↦
    mul_pos (mul_pos hε (Real.exp_pos _)) (by linarith [hψ_pos_factor x hx])
  by_contra hgt; push Not at hgt
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ E p.1 p.2 - β p.1 p.2
  have hβ_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ β p.1 p.2) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
      (continuous_const.add (hψ_cd.continuous.comp continuous_snd))
  have hΦ0 : ∀ x ∈ closure Ω, Φ (0, x) < 0 := fun x hx ↦ by
    change E 0 x - β 0 x < 0; linarith [hE0 x hx, hβ_pos 0 x hx]
  have hΦ1 : 0 ≤ Φ (t₁, x₁) := by
    change 0 ≤ E t₁ x₁ - ε * Real.exp (K_exp * t₁) * (A + 1 + ψ x₁); linarith
  obtain ⟨t₀, ht₀_Ioc, x₀, hx₀_cl, hΦ_zero, hΦ_le⟩ :=
    exists_first_zero_crossing_on_compact hΩ.isCompact_closure
      (hΩ.nonempty.mono subset_closure) (hE_cont.sub hβ_cont.continuousOn) hΦ0 ht₁ hx₁ hΦ1
  have ht₀_Icc : t₀ ∈ Icc 0 T₀ := ⟨ht₀_Ioc.1.le, ht₀_Ioc.2.trans ht₁.2⟩
  have hE_eq : E t₀ x₀ = β t₀ x₀ := by
    change E t₀ x₀ - β t₀ x₀ = 0 at hΦ_zero; linarith
  obtain ⟨j₀, φ, hφ_eq, hφ_le_E, hφ_cont, hφ_cd, hφ_bc, hφ_int⟩ :=
    hwitness t₀ ht₀_Icc ht₀_Ioc.1 x₀ hx₀_cl (β t₀ x₀) (hβ_pos t₀ x₀ hx₀_cl) hE_eq
  have hφ_le_β : ∀ s ∈ Icc 0 t₀, ∀ y ∈ closure Ω, φ s y ≤ β s y := fun s hs y hy ↦ by
    have h : E s y - β s y ≤ 0 := hΦ_le s hs y hy
    exact (hφ_le_E s hs y hy).trans (by linarith)
  by_cases hx₀_fr : x₀ ∈ frontier Ω
  · rcases hφ_bc with hbc_le | ⟨g, hg_cont, hg_eq, hg_le⟩
    · linarith [hbc_le x₀ hx₀_fr, hβ_pos t₀ x₀ hx₀_cl]
    · exact neumann_boundary_contact_impossible hΩ.isOpen hψ_cd
        (mul_pos hε (Real.exp_pos (K_exp * t₀))) (hψ_gn x₀ hx₀_fr) (hψ_outer x₀ hx₀_fr)
        hφ_cont hφ_cd hg_cont hg_eq (hg_le x₀ hx₀_fr _ (hψ_outer x₀ hx₀_fr))
        hφ_eq (fun y hy ↦ hφ_le_β t₀ ⟨ht₀_Ioc.1.le, le_rfl⟩ y hy)
  · have hx₀_Ω : x₀ ∈ Ω := by
      rw [closure_eq_interior_union_frontier, hΩ.isOpen.interior_eq] at hx₀_cl
      exact hx₀_cl.resolve_right hx₀_fr
    obtain ⟨hφ_tdiff, hφ_pde_le⟩ := hφ_int hx₀_Ω
    have hloc_max_x : IsLocalMax (φ t₀ - β t₀) x₀ := by
      refine Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx₀_Ω) fun y hy ↦ ?_
      change φ t₀ y - β t₀ y ≤ φ t₀ x₀ - β t₀ x₀
      rw [hφ_eq, sub_self]
      exact sub_nonpos.mpr (hφ_le_β t₀ ⟨ht₀_Ioc.1.le, le_rfl⟩ y (subset_closure hy))
    have hβ_cd2 : ContDiffAt ℝ 2 (β t₀) x₀ :=
      contDiffAt_const.mul (contDiffAt_const.add hψ_cd.contDiffAt)
    have hφ_cd2 : ContDiffAt ℝ 2 (φ t₀) x₀ := hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx₀_Ω)
    have hlap_sub_le : Laplacian.laplacian (φ t₀ - β t₀) x₀ ≤ 0 :=
      TauCeti.laplacian_nonpos_of_isLocalMax (hφ_cd2.sub hβ_cd2) hloc_max_x
    have hlap_sub_eq := hφ_cd2.laplacian_sub hβ_cd2
    have hlap_β : Laplacian.laplacian (β t₀) x₀ =
        ε * Real.exp (K_exp * t₀) * Laplacian.laplacian ψ x₀ := by
      let c_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ A + 1
      have hc_cd : ContDiffAt ℝ 2 c_fn x₀ := contDiffAt_const
      have h1 : Laplacian.laplacian (c_fn + ψ) x₀ = Laplacian.laplacian ψ x₀ := by
        rw [hc_cd.laplacian_add hψ_cd.contDiffAt, InnerProductSpace.laplacian_const,
          Pi.zero_apply, zero_add]
      have h2 : Laplacian.laplacian ((ε * Real.exp (K_exp * t₀)) • (c_fn + ψ)) x₀ =
          (ε * Real.exp (K_exp * t₀)) • Laplacian.laplacian (c_fn + ψ) x₀ :=
        InnerProductSpace.laplacian_smul (ε * Real.exp (K_exp * t₀)) (hc_cd.add hψ_cd.contDiffAt)
      rw [show β t₀ = (ε * Real.exp (K_exp * t₀)) • (c_fn + ψ) from rfl, h2, h1, smul_eq_mul]
    have hdj_lap_le : d j₀ * Laplacian.laplacian (φ t₀) x₀ ≤ D_star * β t₀ x₀ := by
      have h1 : Laplacian.laplacian (φ t₀) x₀ ≤ Laplacian.laplacian (β t₀) x₀ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (hd j₀).le
      have h3 : d j₀ * Laplacian.laplacian (β t₀) x₀ ≤
          (d j₀ * B₀) * (ε * Real.exp (K_exp * t₀)) := by
        rw [hlap_β]
        have habs := (le_abs_self _).trans (hΔψ_le x₀ hx₀_cl)
        have hpos_c : 0 ≤ d j₀ * (ε * Real.exp (K_exp * t₀)) :=
          mul_nonneg (hd j₀).le (mul_pos hε (Real.exp_pos _)).le
        nlinarith
      have h4 : d j₀ * B₀ ≤ D_star := Finset.le_sup' (fun j ↦ d j * B₀) (Finset.mem_univ j₀)
      have h5 : 1 ≤ A + 1 + ψ x₀ := hψ_pos_factor x₀ hx₀_cl
      have hpos_e : 0 ≤ ε * Real.exp (K_exp * t₀) := (mul_pos hε (Real.exp_pos _)).le
      calc d j₀ * Laplacian.laplacian (φ t₀) x₀
          ≤ (d j₀ * B₀) * (ε * Real.exp (K_exp * t₀)) := h2.trans h3
        _ ≤ D_star * (ε * Real.exp (K_exp * t₀)) := mul_le_mul_of_nonneg_right h4 hpos_e
        _ ≤ D_star * β t₀ x₀ := by
            dsimp only [β]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hpos_e h5) hD_star_nn
    have hβ_tdiff : HasDerivAt (fun s ↦ β s x₀) (K_exp * β t₀ x₀) t₀ := by
      have hexp := (Real.hasDerivAt_exp (K_exp * t₀)).comp t₀
        ((hasDerivAt_id t₀).const_mul K_exp)
      exact ((hexp.const_mul ε).mul_const (A + 1 + ψ x₀)).congr_deriv (by
        dsimp only [β]; simp only [mul_one]; ring)
    have htime_nn : 0 ≤ deriv (fun s ↦ φ s x₀) t₀ - K_exp * β t₀ x₀ :=
      deriv_nonneg_of_le_on_Icc_left ht₀_Ioc.1
        (fun s hs ↦ by
          dsimp only [Pi.sub_apply]
          rw [hφ_eq, sub_self]
          exact sub_nonpos.mpr (hφ_le_β s hs x₀ hx₀_cl))
        (hφ_tdiff.hasDerivAt.sub hβ_tdiff)
    dsimp only [K_exp] at htime_nn
    linarith [hβ_pos t₀ x₀ hx₀_cl]

private lemma exists_common_bound_on_compact_cylinder {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {T₀ : ℝ} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu₁ : ∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u₁ p.1 p.2 i)
      (Icc 0 T₀ ×ˢ closure Ω))
    (hu₂ : ∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u₂ p.1 p.2 i)
      (Icc 0 T₀ ×ˢ closure Ω)) :
    ∃ R ≥ 0, ∀ t ∈ Icc 0 T₀, ∀ x ∈ closure Ω, ∀ i, |u₁ t x i| ≤ R ∧ |u₂ t x i| ≤ R := by
  have hcomp : IsCompact (Icc 0 T₀ ×ˢ closure Ω) := isCompact_Icc.prod hΩ.isCompact_closure
  obtain ⟨R₁, hR₁⟩ := hcomp.exists_bound_of_continuousOn (continuousOn_pi.mpr hu₁)
  obtain ⟨R₂, hR₂⟩ := hcomp.exists_bound_of_continuousOn (continuousOn_pi.mpr hu₂)
  refine ⟨max (max R₁ R₂) 0, le_max_right _ 0, fun t ht x hx i ↦ ⟨?_, ?_⟩⟩
  · exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (u₁ t x) i).trans
      ((hR₁ (t, x) ⟨ht, hx⟩).trans ((le_max_left R₁ R₂).trans (le_max_left _ 0)))
  · exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (u₂ t x) i).trans
      ((hR₂ (t, x) ⟨ht, hx⟩).trans ((le_max_right R₁ R₂).trans (le_max_left _ 0)))

private lemma trajectory_unique_of_bc_or_neu {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F) {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    {T : ℝ} (hT : 0 < T) {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hc₁ : ∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u₁ p.1 p.2 i)
      (Ico 0 T ×ˢ closure Ω))
    (hc₂ : ∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u₂ p.1 p.2 i)
      (Ico 0 T ×ˢ closure Ω))
    (h0₁ : ∀ x ∈ closure Ω, ∀ i, u₁ 0 x i = u₀ x i)
    (h0₂ : ∀ x ∈ closure Ω, ∀ i, u₂ 0 x i = u₀ x i)
    (hcd₁ : ∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u₁ t x i) Ω)
    (hcd₂ : ∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u₂ t x i) Ω)
    (hpde₁ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i, HasDerivAt (fun s ↦ u₁ s x i)
      (d i * Laplacian.laplacian (fun y ↦ u₁ t y i) x + F x (u₁ t x) i) t)
    (hpde₂ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i, HasDerivAt (fun s ↦ u₂ s x i)
      (d i * Laplacian.laplacian (fun y ↦ u₂ t y i) x + F x (u₂ t x) i) t)
    (hbc_or_neu : ∀ t₀ ∈ Ioo 0 T, ∀ j₀ : Fin m, ∀ σ : ℝ,
      (∀ y ∈ frontier Ω, σ * (u₁ t₀ y j₀ - u₂ t₀ y j₀) ≤ 0) ∨
      (∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContinuousOn g (closure Ω) ∧
        (∀ x ∈ Ω, gradient (fun y ↦ σ * (u₁ t₀ y j₀ - u₂ t₀ y j₀)) x = g x) ∧
        (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν → ⟪g y, ν⟫_ℝ ≤ 0))) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u₁ t x = u₂ t x := by
  intro t₁ ht₁ x₁ hx₁
  ext i₁
  let hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
  let T₀ : ℝ := (t₁ + T) / 2
  have hT₀_Ioo : T₀ ∈ Ioo 0 T := ⟨by dsimp only [T₀]; linarith [ht₁.1, hT],
    by dsimp only [T₀]; linarith [ht₁.2]⟩
  have hsub_Ico : Icc 0 T₀ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀_Ioo.2⟩
  obtain ⟨R, hR_nn, hR_bd⟩ := exists_common_bound_on_compact_cylinder hΩ
    (fun i ↦ (hc₁ i).mono (prod_mono hsub_Ico le_rfl))
    (fun i ↦ (hc₂ i).mono (prod_mono hsub_Ico le_rfl))
  obtain ⟨_, _, hboxes⟩ := (isAdmissibleParabolicReactionOn_iff Ω F).mp hF
  obtain ⟨_, L, _, hLip⟩ := hboxes R hR_nn
  let E : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t x ↦ Finset.univ.sup' hne_m fun j ↦ |u₁ t x j - u₂ t x j|
  have hE_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ E p.1 p.2)
      (Icc 0 T₀ ×ˢ closure Ω) :=
    (ContinuousOn.finset_sup' hne_m
      (fun j _ ↦ (((hc₁ j).sub (hc₂ j)).abs).mono (prod_mono hsub_Ico le_rfl))).congr
      fun p _ ↦ by simp [E, Finset.sup'_apply]
  have hE0 : ∀ x ∈ closure Ω, E 0 x ≤ 0 := fun x hx ↦
    (Finset.sup'_le_iff hne_m _).mpr fun j _ ↦ by simp [h0₁ x hx j, h0₂ x hx j]
  have hres := sup_envelope_le_zero_of_barrier (L := (L : ℝ)) hΩ hd ⟨i₁⟩ hE_cont hE0
    (fun t₀ ht₀ ht₀_pos x₀ hx₀ b_val hb_pos hE_eq ↦ by
      have ht₀_Ioo : t₀ ∈ Ioo 0 T := ⟨ht₀_pos, ht₀.2.trans_lt hT₀_Ioo.2⟩
      obtain ⟨j₀, _, hj₀_eq⟩ :=
        Finset.exists_mem_eq_sup' hne_m (fun j ↦ |u₁ t₀ x₀ j - u₂ t₀ x₀ j|)
      have hj₀_abs : |u₁ t₀ x₀ j₀ - u₂ t₀ x₀ j₀| = b_val := hj₀_eq.symm.trans hE_eq
      let σ : ℝ := if 0 ≤ u₁ t₀ x₀ j₀ - u₂ t₀ x₀ j₀ then 1 else -1
      have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
      let φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ σ * (u₁ s y j₀ - u₂ s y j₀)
      refine ⟨j₀, φ, ?_, ?_, ?_, ?_, hbc_or_neu t₀ ht₀_Ioo j₀ σ, fun hx₀_Ω ↦ ?_⟩
      · dsimp only [φ, σ]
        split_ifs with hnn
        · rw [one_mul, ← abs_of_nonneg hnn, hj₀_abs]
        · push Not at hnn; rw [neg_one_mul, ← abs_of_neg hnn, hj₀_abs]
      · intro s _ y _
        calc φ s y ≤ |φ s y| := le_abs_self _
          _ = |u₁ s y j₀ - u₂ s y j₀| := by simp [φ, abs_mul, hσ_abs]
          _ ≤ E s y := Finset.le_sup' (fun j ↦ |u₁ s y j - u₂ s y j|) (Finset.mem_univ j₀)
      · exact continuousOn_const.mul
          (((hc₁ j₀).sub (hc₂ j₀)).comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy ↦ ⟨⟨ht₀_pos.le, ht₀_Ioo.2⟩, hy⟩))
      · exact contDiffOn_const.mul ((hcd₁ t₀ ht₀_Ioo j₀).sub (hcd₂ t₀ ht₀_Ioo j₀))
      · have hd_sub := ((hpde₁ t₀ ht₀_Ioo x₀ hx₀_Ω j₀).sub
          (hpde₂ t₀ ht₀_Ioo x₀ hx₀_Ω j₀)).const_mul σ
        have hc1 := (hcd₁ t₀ ht₀_Ioo j₀).contDiffAt (hΩ.isOpen.mem_nhds hx₀_Ω)
        have hc2 := (hcd₂ t₀ ht₀_Ioo j₀).contDiffAt (hΩ.isOpen.mem_nhds hx₀_Ω)
        have hlap : Laplacian.laplacian (φ t₀) x₀ =
            σ * (Laplacian.laplacian (fun y ↦ u₁ t₀ y j₀) x₀ -
              Laplacian.laplacian (fun y ↦ u₂ t₀ y j₀) x₀) := by
          have hsm : Laplacian.laplacian (σ • ((fun y ↦ u₁ t₀ y j₀) - fun y ↦ u₂ t₀ y j₀)) x₀ =
              σ • Laplacian.laplacian ((fun y ↦ u₁ t₀ y j₀) - fun y ↦ u₂ t₀ y j₀) x₀ :=
            InnerProductSpace.laplacian_smul σ (hc1.sub hc2)
          rw [hc1.laplacian_sub hc2] at hsm
          exact hsm
        have hdist_le : dist (u₁ t₀ x₀) (u₂ t₀ x₀) ≤ b_val := by
          rw [dist_pi_le_iff hb_pos.le]; intro j; rw [Real.dist_eq, ← hE_eq]
          exact Finset.le_sup' (fun k ↦ |u₁ t₀ x₀ k - u₂ t₀ x₀ k|) (Finset.mem_univ j)
        have hFi : |F x₀ (u₁ t₀ x₀) j₀ - F x₀ (u₂ t₀ x₀) j₀| ≤ (L : ℝ) * b_val :=
          (Real.dist_eq _ _ ▸ dist_le_pi_dist (F x₀ (u₁ t₀ x₀)) (F x₀ (u₂ t₀ x₀)) j₀).trans
            (((hLip x₀ hx₀).dist_le_mul (u₁ t₀ x₀) (fun j ↦ (hR_bd t₀ ht₀ x₀ hx₀ j).1)
              (u₂ t₀ x₀) (fun j ↦ (hR_bd t₀ ht₀ x₀ hx₀ j).2)).trans
              (mul_le_mul_of_nonneg_left hdist_le (NNReal.coe_nonneg L)))
        have hd_sub_eq : deriv (fun s ↦ σ * (u₁ s x₀ j₀ - u₂ s x₀ j₀)) t₀ = _ := hd_sub.deriv
        refine ⟨hd_sub.differentiableAt, ?_⟩
        change deriv (fun s ↦ σ * (u₁ s x₀ j₀ - u₂ s x₀ j₀)) t₀ - _ ≤ _
        rw [hd_sub_eq, hlap]
        have hσ_F : σ * (F x₀ (u₁ t₀ x₀) j₀ - F x₀ (u₂ t₀ x₀) j₀) ≤
            |F x₀ (u₁ t₀ x₀) j₀ - F x₀ (u₂ t₀ x₀) j₀| :=
          (le_abs_self _).trans_eq (by rw [abs_mul, hσ_abs, one_mul])
        linarith)
    t₁ ⟨ht₁.1, by dsimp only [T₀]; linarith [ht₁.2]⟩ x₁ hx₁
  have habs_le : |u₁ t₁ x₁ i₁ - u₂ t₁ x₁ i₁| ≤ 0 :=
    (Finset.le_sup' (fun j ↦ |u₁ t₁ x₁ j - u₂ t₁ x₁ j|) (Finset.mem_univ i₁)).trans hres
  linarith [abs_nonneg (u₁ t₁ x₁ i₁ - u₂ t₁ x₁ i₁), abs_eq_zero.mp
    (le_antisymm habs_le (abs_nonneg _))]

/-- **Classical `m`-component Dirichlet system uniqueness**: two classical Dirichlet system
solutions on `[0, T)` with the same initial datum `u₀` agree throughout `[0, T) × closure Ω`. -/
theorem classical_dirichlet_system_solution_unique {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hsol₁ : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u₁)
    (hsol₂ : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u₂) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u₁ t x = u₂ t x := by
  obtain ⟨hT, hc₁, h0₁, hbc₁, _, hcd₁, hpde₁, _⟩ :=
    (isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁
  obtain ⟨_, hc₂, h0₂, hbc₂, _, hcd₂, hpde₂, _⟩ :=
    (isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₂
  exact trajectory_unique_of_bc_or_neu hΩ hd hF hT hc₁ hc₂ h0₁ h0₂ hcd₁ hcd₂ hpde₁ hpde₂
    fun t₀ ht₀ j₀ _ ↦ Or.inl fun y hy ↦
      by simp [hbc₁ t₀ ⟨ht₀.1.le, ht₀.2⟩ y hy j₀, hbc₂ t₀ ⟨ht₀.1.le, ht₀.2⟩ y hy j₀]

/-- **Classical `m`-component Neumann system uniqueness**: two classical Neumann system solutions
on `[0, T)` with the same initial datum `u₀` agree throughout `[0, T) × closure Ω`. -/
theorem classical_neumann_system_solution_unique {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hsol₁ : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u₁)
    (hsol₂ : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u₂) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u₁ t x = u₂ t x := by
  obtain ⟨hT, hc₁, h0₁, hneu₁, hcd₁, hpde₁, _⟩ :=
    (isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁
  obtain ⟨_, hc₂, h0₂, hneu₂, hcd₂, hpde₂, _⟩ :=
    (isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₂
  refine trajectory_unique_of_bc_or_neu hΩ hd hF hT hc₁ hc₂ h0₁ h0₂ hcd₁ hcd₂ hpde₁ hpde₂
    fun t₀ ht₀ j₀ σ ↦ Or.inr ?_
  obtain ⟨g₁, hg₁_c, hg₁_e, hg₁_n⟩ := hneu₁ t₀ ht₀ j₀
  obtain ⟨g₂, hg₂_c, hg₂_e, hg₂_n⟩ := hneu₂ t₀ ht₀ j₀
  refine ⟨σ • (g₁ - g₂), continuousOn_const.smul (hg₁_c.sub hg₂_c),
    fun x hx ↦ ?_, fun y hy ν hν ↦ ?_⟩
  · have hd1 :=
      ((hcd₁ t₀ ht₀ j₀).contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt two_ne_zero
    have hd2 :=
      ((hcd₂ t₀ ht₀ j₀).contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt two_ne_zero
    have hfd : fderiv ℝ (fun y ↦ σ * (u₁ t₀ y j₀ - u₂ t₀ y j₀)) x = _ :=
      ((hd1.hasFDerivAt.sub hd2.hasFDerivAt).const_mul σ).fderiv
    rw [Pi.smul_apply, Pi.sub_apply, ← hg₁_e x hx, ← hg₂_e x hx]
    simp only [gradient, hfd, map_smul, map_sub]
  · simp only [Pi.smul_apply, Pi.sub_apply]
    rw [real_inner_smul_left, inner_sub_left, hg₁_n y hy ν hν, hg₂_n y hy ν hν, sub_zero,
      mul_zero]

private lemma trajectory_nonneg_of_quasiPositive {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hqp : IsQuasiPositiveReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} (hu₀_nn : ∀ x ∈ closure Ω, ∀ i, 0 ≤ u₀ x i)
    {T : ℝ} (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hcont : ∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
      (Ico 0 T ×ˢ closure Ω)) (hu0 : ∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i)
    (hcd : ∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i, HasDerivAt (fun s ↦ u s x i)
      (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t)
    (hbc_or_neu : ∀ t₀ ∈ Ioo 0 T, ∀ j₀ : Fin m, (∀ y ∈ frontier Ω, -u t₀ y j₀ ≤ 0) ∨
      (∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContinuousOn g (closure Ω) ∧
        (∀ x ∈ Ω, gradient (fun y ↦ -u t₀ y j₀) x = g x) ∧
        (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν → ⟪g y, ν⟫_ℝ ≤ 0))) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, ∀ i, 0 ≤ u t x i := by
  have hqp' := (isQuasiPositiveReactionOn_iff Ω F).mp hqp
  intro t₁ ht₁ x₁ hx₁ i₁
  let hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
  let T₀ : ℝ := (t₁ + T) / 2
  have hT₀_Ioo : T₀ ∈ Ioo 0 T := ⟨by dsimp only [T₀]; linarith [ht₁.1, hT],
    by dsimp only [T₀]; linarith [ht₁.2]⟩
  have hsub_Ico : Icc 0 T₀ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀_Ioo.2⟩
  obtain ⟨R, hR_nn, hR_bd⟩ := exists_common_bound_on_compact_cylinder hΩ
    (fun i ↦ (hcont i).mono (prod_mono hsub_Ico le_rfl))
    (fun i ↦ (hcont i).mono (prod_mono hsub_Ico le_rfl))
  obtain ⟨_, _, hboxes⟩ := (isAdmissibleParabolicReactionOn_iff Ω F).mp hF
  obtain ⟨_, L, _, hLip⟩ := hboxes R hR_nn
  let E : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t x ↦ Finset.univ.sup' hne_m fun j ↦ -u t x j
  have hE_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ E p.1 p.2)
      (Icc 0 T₀ ×ˢ closure Ω) :=
    (ContinuousOn.finset_sup' hne_m
      (fun j _ ↦ ((hcont j).neg).mono (prod_mono hsub_Ico le_rfl))).congr
      fun p _ ↦ by simp [E, Finset.sup'_apply]
  have hE0 : ∀ x ∈ closure Ω, E 0 x ≤ 0 := fun x hx ↦
    (Finset.sup'_le_iff hne_m _).mpr fun j _ ↦ by simp [hu0 x hx j, hu₀_nn x hx j]
  have hres := sup_envelope_le_zero_of_barrier (L := (L : ℝ)) hΩ hd ⟨i₁⟩ hE_cont hE0
    (fun t₀ ht₀ ht₀_pos x₀ hx₀ b_val hb_pos hE_eq ↦ by
      have ht₀_Ioo : t₀ ∈ Ioo 0 T := ⟨ht₀_pos, ht₀.2.trans_lt hT₀_Ioo.2⟩
      obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hne_m (fun j ↦ -u t₀ x₀ j)
      have hj₀_val : -u t₀ x₀ j₀ = b_val := hj₀_eq.symm.trans hE_eq
      refine ⟨j₀, fun s y ↦ -u s y j₀, hj₀_val,
        fun s _ y _ ↦ Finset.le_sup' (fun j ↦ -u s y j) (Finset.mem_univ j₀),
        ((hcont j₀).neg).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy ↦ ⟨⟨ht₀_pos.le, ht₀_Ioo.2⟩, hy⟩),
        (hcd t₀ ht₀_Ioo j₀).neg, hbc_or_neu t₀ ht₀_Ioo j₀, fun hx₀_Ω ↦ ?_⟩
      let z_pos : Fin m → ℝ := retractNonnegVec (u t₀ x₀)
      have hz_pos_j₀ : z_pos j₀ = 0 := by
        simp only [z_pos, retractNonnegVec_apply]; exact max_eq_right (by linarith)
      have hF_nn : 0 ≤ F x₀ z_pos j₀ :=
        hqp' x₀ hx₀_Ω z_pos (fun j ↦ by simp [z_pos, retractNonnegVec_apply]) j₀ hz_pos_j₀
      have hz_pos_R : ∀ j, |z_pos j| ≤ R := fun j ↦ by
        have hnn : 0 ≤ z_pos j := by simp [z_pos, retractNonnegVec_apply]
        rw [abs_of_nonneg hnn]; simp only [z_pos, retractNonnegVec_apply]
        exact max_le ((le_abs_self _).trans (hR_bd t₀ ht₀ x₀ hx₀ j).1) hR_nn
      have hdist_le : dist z_pos (u t₀ x₀) ≤ b_val := by
        rw [dist_pi_le_iff hb_pos.le]; intro j
        simp only [z_pos, retractNonnegVec_apply, Real.dist_eq]
        rcases le_total (u t₀ x₀ j) 0 with hneg | hnn
        · rw [max_eq_right hneg, zero_sub, abs_neg, abs_of_nonpos hneg]
          exact (Finset.le_sup' (fun k ↦ -u t₀ x₀ k) (Finset.mem_univ j)).trans hE_eq.le
        · rw [max_eq_left hnn, sub_self, abs_zero]; exact hb_pos.le
      have hF_lip : |F x₀ z_pos j₀ - F x₀ (u t₀ x₀) j₀| ≤ (L : ℝ) * b_val :=
        (Real.dist_eq _ _ ▸ dist_le_pi_dist (F x₀ z_pos) (F x₀ (u t₀ x₀)) j₀).trans
          (((hLip x₀ hx₀).dist_le_mul z_pos hz_pos_R (u t₀ x₀)
            (fun j ↦ (hR_bd t₀ ht₀ x₀ hx₀ j).1)).trans
            (mul_le_mul_of_nonneg_left hdist_le (NNReal.coe_nonneg L)))
      have hneg_pde := (hpde t₀ ht₀_Ioo x₀ hx₀_Ω j₀).neg
      have hneg_eq : deriv (fun s ↦ -u s x₀ j₀) t₀ = _ := hneg_pde.deriv
      have hlap_neg : Laplacian.laplacian (fun y ↦ -u t₀ y j₀) x₀ =
          -Laplacian.laplacian (fun y ↦ u t₀ y j₀) x₀ :=
        congrFun (InnerProductSpace.laplacian_neg (f := fun y ↦ u t₀ y j₀)) x₀
      refine ⟨hneg_pde.differentiableAt, ?_⟩
      change deriv (fun s ↦ -u s x₀ j₀) t₀ - d j₀ * Laplacian.laplacian (fun y ↦ -u t₀ y j₀) x₀ ≤
        (L : ℝ) * b_val
      rw [hneg_eq, hlap_neg]
      linarith [(abs_le.mp hF_lip).2])
    t₁ ⟨ht₁.1, by dsimp only [T₀]; linarith [ht₁.2]⟩ x₁ hx₁
  have hle : -u t₁ x₁ i₁ ≤ 0 :=
    (Finset.le_sup' (fun j ↦ -u t₁ x₁ j) (Finset.mem_univ i₁)).trans hres
  linarith

/-- **Quasi-positivity invariance (Dirichlet)**: if `F` is admissible and quasi-positive on `Ω` and
`u₀ ≥ 0` on `closure Ω`, every classical Dirichlet system solution satisfies `u ≥ 0` throughout
`[0, T) × closure Ω`. -/
theorem classical_dirichlet_system_solution_nonneg {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hqp : IsQuasiPositiveReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} (hu₀_nn : ∀ x ∈ closure Ω, ∀ i, 0 ≤ u₀ x i)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hsol : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, ∀ i, 0 ≤ u t x i := by
  obtain ⟨hT, hcont, hu0, hbc, _, hcd, hpde, _⟩ :=
    (isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol
  exact trajectory_nonneg_of_quasiPositive hΩ hd hF hqp hu₀_nn hT hcont hu0 hcd hpde
    fun t₀ ht₀ j₀ ↦ Or.inl fun y hy ↦ by simp [hbc t₀ ⟨ht₀.1.le, ht₀.2⟩ y hy j₀]

/-- **Quasi-positivity invariance (Neumann)**: if `F` is admissible and quasi-positive on `Ω` and
`u₀ ≥ 0` on `closure Ω`, every classical Neumann system solution satisfies `u ≥ 0` throughout
`[0, T) × closure Ω`. -/
theorem classical_neumann_system_solution_nonneg {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hqp : IsQuasiPositiveReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} (hu₀_nn : ∀ x ∈ closure Ω, ∀ i, 0 ≤ u₀ x i)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hsol : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, ∀ i, 0 ≤ u t x i := by
  obtain ⟨hT, hcont, hu0, hneu, hcd, hpde, _⟩ :=
    (isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol
  refine trajectory_nonneg_of_quasiPositive hΩ hd hF hqp hu₀_nn hT hcont hu0 hcd hpde
    fun t₀ ht₀ j₀ ↦ Or.inr ?_
  obtain ⟨g, hg_c, hg_e, hg_n⟩ := hneu t₀ ht₀ j₀
  exact ⟨-g, hg_c.neg,
    fun x hx ↦ by simp [Pi.neg_apply, gradient, fderiv_fun_neg, ← hg_e x hx],
    fun y hy ν hν ↦ by simp [Pi.neg_apply, inner_neg_left, hg_n y hy ν hν]⟩

end UniquenessAndPositivity

/-! ### 3. Strong parabolic minimum principle on connected open sets -/

section StrongMinimumPrinciple

variable {n m : ℕ}

private lemma contDiff_radial_cubic (ρ : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ (ρ ^ 2 - ‖x - c‖ ^ 2) ^ 3) := by
  have hshift : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x - c) := by
    simpa only [Pi.sub_apply, id_eq] using contDiff_id.sub (contDiff_const (c := c))
  exact (contDiff_const.sub ((contDiff_norm_sq ℝ).comp hshift)).pow 3

private lemma laplacian_radial_cubic (ρ : ℝ) (c y : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin n) ↦ (ρ ^ 2 - ‖x - c‖ ^ 2) ^ 3) y =
      24 * (ρ ^ 2 - ‖y - c‖ ^ 2) * ‖y - c‖ ^ 2 -
        6 * (n : ℝ) * (ρ ^ 2 - ‖y - c‖ ^ 2) ^ 2 := by
  let g : ℝ → ℝ := fun r ↦ (ρ ^ 2 - r) ^ 3
  have hg_cd : ContDiff ℝ 2 g := (contDiff_const.sub contDiff_id).pow 3
  have hg_d1 : deriv g = fun r ↦ -3 * (ρ ^ 2 - r) ^ 2 := by
    ext r
    exact ((((hasDerivAt_const r (ρ ^ 2)).sub (hasDerivAt_id r)).pow 3).congr_deriv
      (by simp only [Nat.add_one_sub_one, zero_sub, Pi.sub_apply, id_eq]; ring)).deriv
  have hg_d2 : ∀ r, deriv (deriv g) r = 6 * (ρ ^ 2 - r) := fun r ↦ by
    rw [hg_d1]
    exact (((((hasDerivAt_const r (ρ ^ 2)).sub (hasDerivAt_id r)).pow 2).const_mul (-3)).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, zero_sub, Pi.sub_apply, id_eq]; ring)).deriv
  have hshift : (fun x : EuclideanSpace ℝ (Fin n) ↦ (ρ ^ 2 - ‖x - c‖ ^ 2) ^ 3) =
      fun x ↦ (fun z : EuclideanSpace ℝ (Fin n) ↦ g (‖z‖ ^ 2)) (x + -c) := by
    ext x; simp [g, sub_eq_add_neg]
  rw [hshift, congrFun (TauCeti.laplacian_comp_add_right
    (fun z : EuclideanSpace ℝ (Fin n) ↦ g (‖z‖ ^ 2)) (-c)) y]
  simp only [← sub_eq_add_neg]
  rw [hg_cd.laplacian_comp_norm_sq (y - c), hg_d2, hg_d1, finrank_euclideanSpace_fin]
  ring

private lemma local_moving_ball_hop_zero_potential
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) {T d : ℝ} (hd : 0 < d)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Ico 0 T ×ˢ U))
    (hw_nn : ∀ t ∈ Ico 0 T, ∀ x ∈ U, 0 ≤ w t x)
    (hw_cd : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (w t) U)
    (hw_pde : ∀ t ∈ Ioo 0 T, ∀ x ∈ U,
      DifferentiableAt ℝ (fun s ↦ w s x) t ∧
      d * Laplacian.laplacian (w t) x ≤ deriv (fun s ↦ w s x) t)
    {p q : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr_pos : 0 < r) (hballU : ball p (2 * r) ⊆ U)
    (hq : q ∈ ball p r) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ < T)
    (hpos_p : 0 < w t₀ p) :
    0 < w t₁ q := by
  have hpU : p ∈ U := hballU (mem_ball_self (by linarith))
  have hw_t₀_cont : ContinuousOn (w t₀) U :=
    hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨⟨ht₀, ht₀₁.trans ht₁⟩, hy⟩)
  have hcw := hw_t₀_cont p hpU
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ_w, hδ_w, hw_close⟩ := hcw (w t₀ p / 2) (half_pos hpos_p)
  let ρ : ℝ := min (r / 2) (δ_w / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr_pos) (half_pos hδ_w)
  have hρ_lt_r : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hw_ge_half : ∀ y ∈ closedBall p ρ, w t₀ p / 2 ≤ w t₀ y := fun y hy ↦ by
    have hyd : dist y p < δ_w :=
      (mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_w))
    have hyU : y ∈ U := hballU (by
      rw [mem_ball]; exact (mem_closedBall.mp hy).trans_lt (by linarith))
    have hc := hw_close hyU hyd; rw [Real.dist_eq] at hc
    linarith [(abs_lt.mp hc).1]
  let ξ : EuclideanSpace ℝ (Fin n) := (t₁ - t₀)⁻¹ • (q - p)
  let y₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ p + (s - t₀) • ξ
  have hy₀_t₀ : y₀ t₀ = p := by simp [y₀]
  have hy₀_t₁ : y₀ t₁ = q := by
    simp only [y₀, ξ, smul_smul]
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr ht₀₁.ne'), one_smul, add_sub_cancel]
  have hy₀_ball : ∀ s ∈ Icc t₀ t₁, dist (y₀ s) p < r := fun s hs ↦ by
    have hθ_nn : 0 ≤ (s - t₀) * (t₁ - t₀)⁻¹ :=
      mul_nonneg (sub_nonneg.mpr hs.1) (inv_nonneg.mpr (sub_pos.mpr ht₀₁).le)
    have hθ_le : (s - t₀) * (t₁ - t₀)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]; exact (div_le_one (sub_pos.mpr ht₀₁)).mpr (by linarith [hs.2])
    rw [dist_eq_norm,
      show y₀ s - p = ((s - t₀) * (t₁ - t₀)⁻¹) • (q - p) by simp [y₀, ξ, smul_smul],
      norm_smul, Real.norm_of_nonneg hθ_nn]
    have hqp_lt : ‖q - p‖ < r := by rwa [← dist_eq_norm, ← mem_ball]
    nlinarith [norm_nonneg (q - p)]
  have htube_U : ∀ s ∈ Icc t₀ t₁, closedBall (y₀ s) ρ ⊆ U := fun s hs y hy ↦ by
    refine hballU ?_; rw [mem_ball]
    calc dist y p ≤ dist y (y₀ s) + dist (y₀ s) p := dist_triangle y (y₀ s) p
      _ < ρ + r := add_lt_add_of_le_of_lt (mem_closedBall.mp hy) (hy₀_ball s hs)
      _ < 2 * r := by linarith
  let K₁' : ℝ := 6 * ρ * ‖ξ‖ + 6 * (n : ℝ) * d + 1
  have hK₁'_pos : 0 < K₁' := by positivity
  let lam : ℝ := K₁' ^ 2 / (24 * d * ρ ^ 2) + 2 * K₁' / ρ ^ 2 + 1
  let ε₀ : ℝ := w t₀ p / (2 * (ρ ^ 6 + 1))
  have hε₀_pos : 0 < ε₀ := div_pos hpos_p (by positivity)
  let b : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s y ↦ ε₀ * Real.exp (-lam * (s - t₀)) * (ρ ^ 2 - ‖y - y₀ s‖ ^ 2) ^ 3
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {x | x.1 ∈ Icc t₀ t₁ ∧ dist x.2 (y₀ x.1) ≤ ρ}
  have hy₀_cont : Continuous y₀ :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hQ_closed : IsClosed Q :=
    (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (continuous_snd.dist (hy₀_cont.comp continuous_fst)) continuous_const)
  have hQ_comp : IsCompact Q :=
    (isCompact_Icc.prod (isCompact_closedBall p (2 * r))).of_isClosed_subset hQ_closed
      fun ⟨s, y⟩ ⟨hs, hy⟩ ↦ ⟨hs, by
        rw [mem_closedBall]
        calc dist y p ≤ dist y (y₀ s) + dist (y₀ s) p := dist_triangle y (y₀ s) p
          _ ≤ ρ + r := add_le_add hy (hy₀_ball s hs).le
          _ ≤ 2 * r := by linarith⟩
  have hQ_ne : Q.Nonempty := ⟨(t₀, p), ⟨le_rfl, ht₀₁.le⟩, by simp [hy₀_t₀, hρ_pos.le]⟩
  have hQ_sub_dom : Q ⊆ Ico 0 T ×ˢ U := fun ⟨s, y⟩ ⟨hs, hy⟩ ↦
    ⟨⟨ht₀.trans hs.1, hs.2.trans_lt ht₁⟩, htube_U s hs (mem_closedBall.mpr hy)⟩
  have hb_cont : Continuous (Function.uncurry b) := by
    have hc : Continuous (fun x : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ε₀ * Real.exp (-lam * (x.1 - t₀)) * (ρ ^ 2 - dist x.2 (y₀ x.1) ^ 2) ^ 3) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.sub continuous_const)))).mul
        ((continuous_const.sub
          ((continuous_snd.dist (hy₀_cont.comp continuous_fst)).pow 2)).pow 3)
    exact hc.congr fun ⟨s, y⟩ ↦ by simp [Function.uncurry, b, dist_eq_norm]
  suffices hge_b : ∀ x ∈ Q, b x.1 x.2 ≤ w x.1 x.2 by
    have hqQ : (t₁, q) ∈ Q := ⟨⟨ht₀₁.le, le_rfl⟩, by simp [hy₀_t₁, hρ_pos.le]⟩
    have hval : 0 < b t₁ q := by
      simp only [b, hy₀_t₁, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero]
      positivity
    exact hval.trans_le (hge_b (t₁, q) hqQ)
  by_contra hnot_ge; push Not at hnot_ge
  obtain ⟨x_bad, hx_badQ, hlt_bad⟩ := hnot_ge
  obtain ⟨⟨s₀, ystar⟩, ⟨hs₀_Icc_raw, hystar_dist_raw⟩, hminQ⟩ :=
    hQ_comp.exists_isMinOn hQ_ne ((hw_cont.mono hQ_sub_dom).sub hb_cont.continuousOn)
  have hs₀_Icc : s₀ ∈ Icc t₀ t₁ := hs₀_Icc_raw
  have hystar_le : ‖ystar - y₀ s₀‖ ≤ ρ := dist_eq_norm ystar (y₀ s₀) ▸ hystar_dist_raw
  have hmin_lt : w s₀ ystar < b s₀ ystar := by
    have hle : w s₀ ystar - b s₀ ystar ≤ w x_bad.1 x_bad.2 - b x_bad.1 x_bad.2 := hminQ hx_badQ
    linarith
  have hystar_U : ystar ∈ U := htube_U s₀ hs₀_Icc (mem_closedBall.mpr hystar_dist_raw)
  have hb_pos_min : 0 < b s₀ ystar :=
    (hw_nn s₀ ⟨ht₀.trans hs₀_Icc.1, hs₀_Icc.2.trans_lt ht₁⟩ ystar hystar_U).trans_lt hmin_lt
  have hnorm_lt_ρ : ‖ystar - y₀ s₀‖ < ρ := by
    by_contra hge; push Not at hge
    have hb0 : b s₀ ystar = 0 := by simp [b, le_antisymm hystar_le hge]
    linarith
  have hs₀_gt_t₀ : t₀ < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun heq ↦ by
    have hystar_p : ‖ystar - p‖ ≤ ρ := by rw [← hy₀_t₀, heq]; exact hystar_le
    have hw_ge : w t₀ p / 2 ≤ w t₀ ystar :=
      hw_ge_half ystar (by rwa [mem_closedBall, dist_eq_norm])
    have hu_nn : 0 ≤ ρ ^ 2 - ‖ystar - p‖ ^ 2 := by nlinarith [norm_nonneg (ystar - p), hystar_p]
    have hpow_le : (ρ ^ 2 - ‖ystar - p‖ ^ 2) ^ 3 ≤ ρ ^ 6 := by
      have h1 : (ρ ^ 2 - ‖ystar - p‖ ^ 2) ^ 3 ≤ (ρ ^ 2) ^ 3 :=
        pow_le_pow_left₀ hu_nn (by linarith [sq_nonneg ‖ystar - p‖]) 3
      linarith [show (ρ ^ 2) ^ 3 = ρ ^ 6 by ring]
    have hb_t₀_le : b t₀ ystar < w t₀ p / 2 := by
      simp only [b, sub_self, mul_zero, Real.exp_zero, mul_one, hy₀_t₀]
      calc ε₀ * (ρ ^ 2 - ‖ystar - p‖ ^ 2) ^ 3
          ≤ ε₀ * ρ ^ 6 := mul_le_mul_of_nonneg_left hpow_le hε₀_pos.le
        _ < ε₀ * (ρ ^ 6 + 1) := mul_lt_mul_of_pos_left (by linarith) hε₀_pos
        _ = w t₀ p / 2 := by dsimp only [ε₀]; field_simp [show ρ ^ 6 + 1 ≠ 0 by positivity]
    have hmin_lt_t₀ : w t₀ ystar < b t₀ ystar := heq.symm ▸ hmin_lt
    linarith
  have hs₀_Ioo : s₀ ∈ Ioo 0 T := ⟨ht₀.trans_lt hs₀_gt_t₀, hs₀_Icc.2.trans_lt ht₁⟩
  have hloc_min_y : IsLocalMin (w s₀ - b s₀) ystar := by
    filter_upwards [isOpen_ball.mem_nhds
      (by rwa [mem_ball, dist_eq_norm] : ystar ∈ ball (y₀ s₀) ρ)] with y hy
    have hle : w s₀ ystar - b s₀ ystar ≤ w s₀ y - b s₀ y :=
      @hminQ (s₀, y) ⟨hs₀_Icc, (mem_ball.mp hy).le⟩
    exact hle
  have hw_cd_at : ContDiffAt ℝ 2 (w s₀) ystar :=
    (hw_cd s₀ hs₀_Ioo).contDiffAt (hU_open.mem_nhds hystar_U)
  have hb_cd_at : ContDiffAt ℝ 2 (b s₀) ystar :=
    (contDiff_const.mul (contDiff_radial_cubic ρ (y₀ s₀))).contDiffAt
  have hlap_ge : 0 ≤ Laplacian.laplacian (w s₀ - b s₀) ystar :=
    TauCeti.laplacian_nonneg_of_isLocalMin (hw_cd_at.sub hb_cd_at) hloc_min_y
  have hlap_le : d * Laplacian.laplacian (b s₀) ystar ≤ d * Laplacian.laplacian (w s₀) ystar := by
    rw [hw_cd_at.laplacian_sub hb_cd_at] at hlap_ge; nlinarith [hd]
  have hdist_lt_ρ : dist ystar (y₀ s₀) < ρ := by rwa [dist_eq_norm]
  obtain ⟨η₀, hη₀_pos, hη₀_ball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_const.dist hy₀_cont).continuousAt.eventually (Iio_mem_nhds hdist_lt_ρ))
  let a_left : ℝ := max t₀ (s₀ - η₀ / 2)
  have ha_lt_s₀ : a_left < s₀ := max_lt hs₀_gt_t₀ (by linarith)
  have hge_left : ∀ s ∈ Icc a_left s₀,
      w s₀ ystar - b s₀ ystar ≤ w s ystar - b s ystar := fun s hs ↦ by
    have hs_dist : dist s s₀ < η₀ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith [(le_max_right t₀ (s₀ - η₀ / 2)).trans hs.1]
    have hle : w s₀ ystar - b s₀ ystar ≤ w s ystar - b s ystar :=
      @hminQ (s, ystar) ⟨⟨(le_max_left t₀ _).trans hs.1, hs.2.trans hs₀_Icc.2⟩,
        (hη₀_ball hs_dist).le⟩
    exact hle
  let z : EuclideanSpace ℝ (Fin n) := ystar - y₀ s₀
  let ζ : ℝ := ρ ^ 2 - ‖z‖ ^ 2
  have hζ_pos : 0 < ζ := by dsimp only [ζ, z]; nlinarith [norm_nonneg (ystar - y₀ s₀), hnorm_lt_ρ]
  have hu_time_eq : ∀ s, ρ ^ 2 - ‖ystar - y₀ s‖ ^ 2 =
      ρ ^ 2 - ‖ystar - p‖ ^ 2 + 2 * (s - t₀) * ⟪ystar - p, ξ⟫_ℝ -
        (s - t₀) ^ 2 * ‖ξ‖ ^ 2 := fun s ↦ by
    have hsub : ystar - y₀ s = (ystar - p) - (s - t₀) • ξ := by simp [y₀, sub_add_eq_sub_sub]
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hu_deriv : HasDerivAt (fun s ↦ (ρ ^ 2 - ‖ystar - y₀ s‖ ^ 2) ^ 3)
      (6 * ζ ^ 2 * ⟪z, ξ⟫_ℝ) s₀ := by
    have hq_d : HasDerivAt (fun s ↦ ρ ^ 2 - ‖ystar - y₀ s‖ ^ 2) (2 * ⟪z, ξ⟫_ℝ) s₀ := by
      rw [funext hu_time_eq]
      have hid_sub : HasDerivAt (fun s ↦ s - t₀) 1 s₀ := (hasDerivAt_id s₀).sub_const t₀
      have h1 := ((hasDerivAt_const s₀ (ρ ^ 2 - ‖ystar - p‖ ^ 2)).add
        ((hid_sub.const_mul 2).mul_const ⟪ystar - p, ξ⟫_ℝ)).sub
        ((hid_sub.pow 2).mul_const (‖ξ‖ ^ 2))
      refine h1.congr_deriv ?_
      have hz_eq : z = (ystar - p) - (s₀ - t₀) • ξ := by simp [z, y₀, sub_add_eq_sub_sub]
      rw [hz_eq]
      conv_rhs => rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    exact (hq_d.pow 3).congr_deriv (by dsimp only [ζ, z]; ring)
  have hb_deriv : HasDerivAt (fun s ↦ b s ystar)
      (ε₀ * Real.exp (-lam * (s₀ - t₀)) * (-lam * ζ ^ 3 + 6 * ζ ^ 2 * ⟪z, ξ⟫_ℝ)) s₀ := by
    have hexp := (((Real.hasDerivAt_exp (-lam * (s₀ - t₀))).comp s₀
      (((hasDerivAt_id s₀).sub_const t₀).const_mul (-lam))).const_mul ε₀)
    exact (hexp.mul hu_deriv).congr_deriv (by
      dsimp only [ζ, z]; simp only [mul_one, Function.comp_apply, id_eq]; ring)
  obtain ⟨hw_tdiff, hw_pde_s₀⟩ := hw_pde s₀ hs₀_Ioo ystar hystar_U
  have htime_le : deriv (fun s ↦ w s ystar) s₀ ≤
      ε₀ * Real.exp (-lam * (s₀ - t₀)) * (-lam * ζ ^ 3 + 6 * ζ ^ 2 * ⟪z, ξ⟫_ℝ) := by
    linarith only [hw_pde_s₀,
      deriv_nonpos_of_ge_on_Icc_left ha_lt_s₀ hge_left (hw_tdiff.hasDerivAt.sub hb_deriv)]
  have hb_lap : Laplacian.laplacian (b s₀) ystar =
      ε₀ * Real.exp (-lam * (s₀ - t₀)) * (24 * ζ * ‖z‖ ^ 2 - 6 * (n : ℝ) * ζ ^ 2) := by
    have hsmul := InnerProductSpace.laplacian_smul (ε₀ * Real.exp (-lam * (s₀ - t₀)))
      ((contDiff_radial_cubic ρ (y₀ s₀)).contDiffAt (x := ystar))
    rw [show b s₀ = (ε₀ * Real.exp (-lam * (s₀ - t₀))) •
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (ρ ^ 2 - ‖y - y₀ s₀‖ ^ 2) ^ 3) from rfl,
      hsmul, laplacian_radial_cubic, smul_eq_mul]
  have hineq_pos_factor : 0 ≤ ε₀ * Real.exp (-lam * (s₀ - t₀)) *
      (-lam * ζ ^ 3 + 6 * ζ ^ 2 * ⟪z, ξ⟫_ℝ - 24 * d * ζ * ‖z‖ ^ 2 +
        6 * (n : ℝ) * d * ζ ^ 2) := by
    rw [hb_lap] at hlap_le; linarith only [hlap_le, hw_pde_s₀, htime_le]
  have hquad_nn : 0 ≤ -lam * ζ ^ 2 + (6 * ⟪z, ξ⟫_ℝ + 6 * (n : ℝ) * d) * ζ - 24 * d * ‖z‖ ^ 2 := by
    have hrew : ε₀ * Real.exp (-lam * (s₀ - t₀)) *
        (-lam * ζ ^ 3 + 6 * ζ ^ 2 * ⟪z, ξ⟫_ℝ - 24 * d * ζ * ‖z‖ ^ 2 + 6 * (n : ℝ) * d * ζ ^ 2) =
        (ε₀ * Real.exp (-lam * (s₀ - t₀)) * ζ) *
          (-lam * ζ ^ 2 + (6 * ⟪z, ξ⟫_ℝ + 6 * (n : ℝ) * d) * ζ - 24 * d * ‖z‖ ^ 2) := by ring
    rw [hrew] at hineq_pos_factor
    exact nonneg_of_mul_nonneg_right hineq_pos_factor
      (mul_pos (mul_pos hε₀_pos (Real.exp_pos _)) hζ_pos)
  have hcs_z : 6 * ⟪z, ξ⟫_ℝ + 6 * (n : ℝ) * d ≤ K₁' := by
    have h1 : ⟪z, ξ⟫_ℝ ≤ ρ * ‖ξ‖ := (real_inner_le_norm z ξ).trans
      (mul_le_mul_of_nonneg_right hnorm_lt_ρ.le (norm_nonneg ξ))
    dsimp only [K₁']; linarith only [h1]
  have hquad_le : 0 ≤ -lam * ζ ^ 2 + K₁' * ζ - 24 * d * ‖z‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcs_z hζ_pos.le
    linarith only [hquad_nn, h1]
  by_cases hz_outer : ρ ^ 2 / 2 ≤ ‖z‖ ^ 2
  · have h_amgm : K₁' * ζ ≤ (K₁' ^ 2 / (24 * d * ρ ^ 2)) * ζ ^ 2 + 6 * d * ρ ^ 2 := by
      have hpos_den : 0 < 24 * d * ρ ^ 2 := by positivity
      have hid : (K₁' ^ 2 / (24 * d * ρ ^ 2)) * ζ ^ 2 + 6 * d * ρ ^ 2 - K₁' * ζ =
          (K₁' * ζ - 12 * d * ρ ^ 2) ^ 2 / (24 * d * ρ ^ 2) := by field_simp [hpos_den.ne']; ring
      linarith only [hid, div_nonneg (sq_nonneg (K₁' * ζ - 12 * d * ρ ^ 2)) hpos_den.le]
    have hlam_ge : K₁' ^ 2 / (24 * d * ρ ^ 2) ≤ lam := by
      dsimp only [lam]; linarith [show 0 ≤ 2 * K₁' / ρ ^ 2 + 1 by positivity]
    have hlam_sq := mul_le_mul_of_nonneg_right hlam_ge (sq_nonneg ζ)
    have h_rad := mul_le_mul_of_nonneg_left hz_outer (show 0 ≤ 24 * d by positivity)
    have hdρ_pos : 0 < d * ρ ^ 2 := mul_pos hd (sq_pos_of_pos hρ_pos)
    linarith only [hquad_le, h_amgm, hlam_sq, h_rad, hdρ_pos]
  · push Not at hz_outer
    have hζ_gt : ρ ^ 2 / 2 < ζ := by dsimp only [ζ]; linarith only [hz_outer]
    have hlam_ge : 2 * K₁' / ρ ^ 2 + 1 ≤ lam := by
      dsimp only [lam]; linarith [show 0 ≤ K₁' ^ 2 / (24 * d * ρ ^ 2) by positivity]
    have hlin_neg : -lam * ζ + K₁' < 0 := by
      have h1 : (2 * K₁' / ρ ^ 2 + 1) * (ρ ^ 2 / 2) = K₁' + ρ ^ 2 / 2 := by
        field_simp [hρ_pos.ne']
      have h2 : (2 * K₁' / ρ ^ 2 + 1) * (ρ ^ 2 / 2) < lam * ζ :=
        (mul_lt_mul_of_pos_left hζ_gt (by positivity)).trans_le
          (mul_le_mul_of_nonneg_right hlam_ge hζ_pos.le)
      linarith only [h1, h2, sq_pos_of_pos hρ_pos]
    have hprod_neg : (-lam * ζ + K₁') * ζ < 0 := mul_neg_of_neg_of_pos hlin_neg hζ_pos
    have hexp_prod : (-lam * ζ + K₁') * ζ = -lam * ζ ^ 2 + K₁' * ζ := by ring
    have hd_z_nn : 0 ≤ 24 * d * ‖z‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg ‖z‖)
    linarith only [hquad_le, hprod_neg, hexp_prod, hd_z_nn]

/-- **Strong parabolic minimum principle on connected open sets**: if `U ⊆ ℝⁿ` is a connected open
set, `d > 0`, `w ≥ 0` is continuous on `[0, T) × U`, `C²` in space and differentiable in time on
`(0, T) × U` with `d * Δ(w t) x - c * w t x ≤ ∂ₜw(t, x)`, and `0 < w 0 x₀` at some `x₀ ∈ U`, then
`0 < w t x` for all `t ∈ (0, T)` and all `x ∈ U`. -/
theorem pos_on_of_parabolic_subsolution_connected
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {T d c : ℝ} (hd : 0 < d)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Ico 0 T ×ˢ U))
    (hw_nn : ∀ t ∈ Ico 0 T, ∀ x ∈ U, 0 ≤ w t x)
    (hw_cd : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (w t) U)
    (hw_pde : ∀ t ∈ Ioo 0 T, ∀ x ∈ U,
      DifferentiableAt ℝ (fun s ↦ w s x) t ∧
      d * Laplacian.laplacian (w t) x - c * w t x ≤ deriv (fun s ↦ w s x) t)
    (hx₀ : ∃ x₀ ∈ U, 0 < w 0 x₀) :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ U, 0 < w t x := by
  let w_til : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ Real.exp (c * t) * w t x
  have hw_til_cont : ContinuousOn (Function.uncurry w_til) (Ico 0 T ×ˢ U) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul hw_cont
  have hw_til_nn : ∀ t ∈ Ico 0 T, ∀ x ∈ U, 0 ≤ w_til t x := fun t ht x hx ↦
    mul_nonneg (Real.exp_pos _).le (hw_nn t ht x hx)
  have hw_til_cd : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (w_til t) U := fun t ht ↦
    contDiffOn_const.mul (hw_cd t ht)
  have hw_til_pde : ∀ t ∈ Ioo 0 T, ∀ x ∈ U,
      DifferentiableAt ℝ (fun s ↦ w_til s x) t ∧
      d * Laplacian.laplacian (w_til t) x ≤ deriv (fun s ↦ w_til s x) t := fun t ht x hx ↦ by
    obtain ⟨htd, hpde_le⟩ := hw_pde t ht x hx
    have hexp_d := (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)
    have hprod_d := hexp_d.mul htd.hasDerivAt
    have hprod_eq : deriv (fun s ↦ w_til s x) t = _ := hprod_d.deriv
    have hlap_smul := InnerProductSpace.laplacian_smul (Real.exp (c * t)) (f := w t)
      ((hw_cd t ht).contDiffAt (hU_open.mem_nhds hx))
    refine ⟨hprod_d.differentiableAt, ?_⟩
    rw [show w_til t = (Real.exp (c * t)) • w t from rfl, hlap_smul, hprod_eq]
    simp only [smul_eq_mul, mul_one, Function.comp_apply]
    nlinarith [Real.exp_pos (c * t)]
  obtain ⟨x₀, hx₀U, hx₀_pos⟩ := hx₀
  have hx₀_til_pos : 0 < w_til 0 x₀ := by simpa [w_til] using hx₀_pos
  intro t_star ht_star x_star hx_star
  suffices hpos_til : 0 < w_til t_star x_star from
    pos_of_mul_pos_right hpos_til (Real.exp_pos _).le
  let t_mid : ℝ := t_star / 2
  have ht_mid_pos : 0 < t_mid := half_pos ht_star.1
  have ht_mid_lt : t_mid < t_star := half_lt_self ht_star.1
  let P : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ U | ∃ t₀ ∈ Ico 0 t_mid, 0 < w_til t₀ y}
  have hP_open : IsOpen P := isOpen_iff_mem_nhds.mpr fun y ⟨hyU, t₀, ht₀_Ico, hy_pos⟩ ↦ by
    have hslice_cont : ContinuousOn (w_til t₀) U :=
      hw_til_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz ↦ ⟨⟨ht₀_Ico.1, ht₀_Ico.2.trans (ht_mid_lt.trans ht_star.2)⟩, hz⟩)
    filter_upwards [hU_open.mem_nhds hyU,
      (hslice_cont.continuousAt (hU_open.mem_nhds hyU)).eventually (Ioi_mem_nhds hy_pos)]
      with z hzU hz_pos
    exact ⟨hzU, t₀, ht₀_Ico, hz_pos⟩
  let Q_comp : Set (EuclideanSpace ℝ (Fin n)) := U \ P
  have hQ_open : IsOpen Q_comp := isOpen_iff_mem_nhds.mpr fun z ⟨hzU, hz_notP⟩ ↦ by
    obtain ⟨R_z, hR_z, hball_z⟩ := Metric.isOpen_iff.mp hU_open z hzU
    let r_z : ℝ := R_z / 2
    have hr_z : 0 < r_z := half_pos hR_z
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr_z)))
      fun p hp_ball ↦ ⟨hball_z (ball_subset_ball (by dsimp only [r_z]; linarith) hp_ball),
        fun ⟨_, t₀, ht₀_Ico, hp_pos⟩ ↦ hz_notP ?_⟩
    have hp_ball_2 : ball p (2 * (r_z / 2)) ⊆ U := fun y hy ↦ hball_z (by
      rw [mem_ball] at hy hp_ball ⊢
      calc dist y z ≤ dist y p + dist p z := dist_triangle y p z
        _ < 2 * (r_z / 2) + r_z / 2 := add_lt_add hy hp_ball
        _ < R_z := by dsimp only [r_z]; linarith)
    let t₁ : ℝ := (t₀ + t_mid) / 2
    have ht₀₁ : t₀ < t₁ := by dsimp only [t₁]; linarith [ht₀_Ico.2]
    have ht₁_lt_mid : t₁ < t_mid := by dsimp only [t₁]; linarith [ht₀_Ico.2]
    exact ⟨hzU, t₁, ⟨by linarith [ht₀_Ico.1], ht₁_lt_mid⟩,
      local_moving_ball_hop_zero_potential hU_open hd hw_til_cont hw_til_nn hw_til_cd hw_til_pde
        (half_pos hr_z) hp_ball_2 (by rwa [mem_ball, dist_comm]) ht₀_Ico.1 ht₀₁
        (ht₁_lt_mid.trans (ht_mid_lt.trans ht_star.2)) hp_pos⟩
  have hx_star_P : x_star ∈ P := by
    by_contra hnot
    have hcov : U ⊆ P ∪ Q_comp := fun y hy ↦ by
      by_cases hyP : y ∈ P
      · exact Or.inl hyP
      · exact Or.inr ⟨hy, hyP⟩
    obtain ⟨y, _, hyP, hyQ⟩ := hU_conn.isPreconnected P Q_comp hP_open hQ_open hcov
      ⟨x₀, hx₀U, hx₀U, 0, ⟨le_rfl, ht_mid_pos⟩, hx₀_til_pos⟩ ⟨x_star, hx_star, hx_star, hnot⟩
    exact hyQ.2 hyP
  obtain ⟨_, t₀, ht₀_Ico, hx_t₀_pos⟩ := hx_star_P
  obtain ⟨R_x, hR_x, hball_x⟩ := Metric.isOpen_iff.mp hU_open x_star hx_star
  have hball_x' : ball x_star (2 * (R_x / 2)) ⊆ U := by
    convert hball_x using 2; ring
  exact local_moving_ball_hop_zero_potential hU_open hd hw_til_cont hw_til_nn hw_til_cd
    hw_til_pde (half_pos hR_x) hball_x' (mem_ball_self (half_pos hR_x))
    ht₀_Ico.1 (ht₀_Ico.2.trans ht_mid_lt) ht_star.2 hx_t₀_pos

private lemma pos_on_component_of_nonneg_trajectory {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω) (hconn : IsConnected Ω)
    {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hqp : IsQuasiPositiveReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu_nn : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, ∀ j, 0 ≤ u t x j)
    (hcont : ∀ j, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 j)
      (Ico 0 T ×ˢ closure Ω)) (hu0 : ∀ x ∈ closure Ω, ∀ j, u 0 x j = u₀ x j)
    (hcd : ∀ t ∈ Ioo 0 T, ∀ j, ContDiffOn ℝ 2 (fun x ↦ u t x j) Ω)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ j, HasDerivAt (fun s ↦ u s x j)
      (d j * Laplacian.laplacian (fun y ↦ u t y j) x + F x (u t x) j) t)
    {i : Fin m} (hx₀ : ∃ x₀ ∈ Ω, 0 < u₀ x₀ i) :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, 0 < u t x i := by
  intro t₁ ht₁ x₁ hx₁
  let T₀ : ℝ := (t₁ + T) / 2
  have hT₀_Ioo : T₀ ∈ Ioo 0 T := ⟨by dsimp only [T₀]; linarith [ht₁.1, ht₁.2],
    by dsimp only [T₀]; linarith [ht₁.2]⟩
  have hsub_Ico : Icc 0 T₀ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀_Ioo.2⟩
  obtain ⟨R, hR_nn, hR_bd⟩ := exists_common_bound_on_compact_cylinder hΩ
    (fun j ↦ (hcont j).mono (prod_mono hsub_Ico le_rfl))
    (fun j ↦ (hcont j).mono (prod_mono hsub_Ico le_rfl))
  obtain ⟨_, _, hboxes⟩ := (isAdmissibleParabolicReactionOn_iff Ω F).mp hF
  obtain ⟨_, L, _, hLip⟩ := hboxes R hR_nn
  have hqp' := (isQuasiPositiveReactionOn_iff Ω F).mp hqp
  obtain ⟨p₀, hp₀Ω, hp₀_pos⟩ := hx₀
  refine pos_on_of_parabolic_subsolution_connected hΩ.isOpen hconn (hd i)
    (c := (L : ℝ)) (w := fun t x ↦ u t x i)
    ((hcont i).mono (prod_mono (Ico_subset_Ico_right hT₀_Ioo.2.le) subset_closure))
    (fun t ht x hx ↦ hu_nn t (Ico_subset_Ico_right hT₀_Ioo.2.le ht) x (subset_closure hx) i)
    (fun t ht ↦ hcd t (Ioo_subset_Ioo_right hT₀_Ioo.2.le ht) i)
    (fun t ht x hx ↦ ?_)
    ⟨p₀, hp₀Ω, by rwa [hu0 p₀ (subset_closure hp₀Ω) i]⟩
    t₁ ⟨ht₁.1, by dsimp only [T₀]; linarith [ht₁.2]⟩ x₁ hx₁
  have ht_Ioo : t ∈ Ioo 0 T := Ioo_subset_Ioo_right hT₀_Ioo.2.le ht
  have ht_Icc : t ∈ Icc 0 T₀ := ⟨ht.1.le, ht.2.le⟩
  have hd_at := hpde t ht_Ioo x hx i
  refine ⟨hd_at.differentiableAt, ?_⟩
  rw [hd_at.deriv]
  let z₀ : Fin m → ℝ := Function.update (u t x) i 0
  have hz₀_nn : ∀ j, 0 ≤ z₀ j := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [z₀]
    · simp [z₀, hj, hu_nn t ⟨ht_Ioo.1.le, ht_Ioo.2⟩ x (subset_closure hx) j]
  have hF_z₀ : 0 ≤ F x z₀ i := hqp' x hx z₀ hz₀_nn i (by simp [z₀])
  have hz₀_R : ∀ j, |z₀ j| ≤ R := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [z₀] using hR_nn
    · simpa [z₀, hj] using (hR_bd t ht_Icc x (subset_closure hx) j).1
  have hui_nn : 0 ≤ u t x i := hu_nn t ⟨ht_Ioo.1.le, ht_Ioo.2⟩ x (subset_closure hx) i
  have hdist_le : dist (u t x) z₀ ≤ u t x i := by
    rw [dist_pi_le_iff hui_nn]
    intro j
    by_cases hj : j = i
    · subst hj; simp [z₀, abs_of_nonneg hui_nn]
    · simp [z₀, hj, hui_nn]
  have hlip_i : |F x (u t x) i - F x z₀ i| ≤ (L : ℝ) * u t x i :=
    (Real.dist_eq _ _ ▸ dist_le_pi_dist (F x (u t x)) (F x z₀) i).trans
      (((hLip x (subset_closure hx)).dist_le_mul (u t x)
        (fun j ↦ (hR_bd t ht_Icc x (subset_closure hx) j).1) z₀ hz₀_R).trans
        (mul_le_mul_of_nonneg_left hdist_le (NNReal.coe_nonneg L)))
  linarith [(abs_le.mp hlip_i).1]

/-- **Componentwise strict interior positivity (Dirichlet)**: on a connected bounded `C²` domain
`Ω`, for an admissible quasi-positive reaction `F` and `u₀ ≥ 0` on `closure Ω`, if `0 < u₀ x₀ i` at
some `x₀ ∈ Ω`, then every classical Dirichlet system solution satisfies `0 < u t x i` throughout
`(0, T) × Ω`. -/
theorem classical_dirichlet_system_solution_pos_on_of_connected {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω) (hconn : IsConnected Ω)
    {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hqp : IsQuasiPositiveReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} (hu₀_nn : ∀ x ∈ closure Ω, ∀ j, 0 ≤ u₀ x j)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hsol : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u) {i : Fin m}
    (hx₀ : ∃ x₀ ∈ Ω, 0 < u₀ x₀ i) : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, 0 < u t x i := by
  have hu_nn := classical_dirichlet_system_solution_nonneg hΩ hd hF hqp hu₀_nn hsol
  obtain ⟨_, hcont, hu0, _, _, hcd, hpde, _⟩ :=
    (isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol
  exact pos_on_component_of_nonneg_trajectory hΩ hconn hd hF hqp hu_nn hcont hu0 hcd hpde hx₀

/-- **Componentwise strict interior positivity (Neumann)**: on a connected bounded `C²` domain `Ω`,
for an admissible quasi-positive reaction `F` and `u₀ ≥ 0` on `closure Ω`, if `0 < u₀ x₀ i` at some
`x₀ ∈ Ω`, then every classical Neumann system solution satisfies `0 < u t x i` throughout
`(0, T) × Ω`. -/
theorem classical_neumann_system_solution_pos_on_of_connected {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω) (hconn : IsConnected Ω)
    {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hqp : IsQuasiPositiveReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} (hu₀_nn : ∀ x ∈ closure Ω, ∀ j, 0 ≤ u₀ x j)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hsol : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u) {i : Fin m}
    (hx₀ : ∃ x₀ ∈ Ω, 0 < u₀ x₀ i) : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, 0 < u t x i := by
  have hu_nn := classical_neumann_system_solution_nonneg hΩ hd hF hqp hu₀_nn hsol
  obtain ⟨_, hcont, hu0, _, hcd, hpde, _⟩ :=
    (isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol
  exact pos_on_component_of_nonneg_trajectory hΩ hconn hd hF hqp hu_nn hcont hu0 hcd hpde hx₀

end StrongMinimumPrinciple

end PaperLib.PDE

end
