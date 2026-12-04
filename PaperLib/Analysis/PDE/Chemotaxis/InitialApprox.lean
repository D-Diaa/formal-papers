/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Chemotaxis.DomainComponents

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey

/-!
# Smooth Neumann-Compatible Initial-Data Regularization in `C⁰` and `W^{1,q}`

This module establishes simultaneous `C⁰(closure Ω)` and `C⁰(closure Ω) ∩ W^{1,q}(Ω)` (`q > n`)
approximation of initial data on smooth bounded Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) by compactly
supported `C^∞` functions satisfying exact homogeneous Neumann boundary conditions along
`frontier Ω`, via Lipschitz-domain Sobolev extension, Morrey's continuous-trace embedding, and
boundary normal-derivative collar correction.

## Main results

* `PaperLib.Analysis.PDE.exists_smooth_neumann_approx_c0`: uniform `C⁰(closure Ω)` approximation
  of nonnegative continuous initial data by nonnegative `w ∈ C^∞_c(ℝⁿ)` with `⟪∇w, ν⟫ = 0` on
  `frontier Ω`.
* `PaperLib.Analysis.PDE.exists_smooth_neumann_approx_c0_w1q`: simultaneous `C⁰(closure Ω)` and
  `W^{1,q}(Ω)` (`q > n`) approximation by `w ∈ C^∞_c(ℝⁿ)` with `⟪∇w, ν⟫ = 0` on `frontier Ω`.

## References

* M. E. Taylor, *Partial Differential Equations I. Basic Theory*, 2nd ed., Applied Mathematical
  Sciences 115, Springer, New York, 2011.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, Berlin, 2003.

## Tags

Sobolev approximation, Morrey embedding, Neumann boundary condition, smooth regularization
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

section SmoothNeumannApproximation

variable {n : ℕ}

private lemma exists_unitBump_oneDim :
    ∃ (β : ContDiffBump (0 : ℝ)) (M_β' : ℝ),
      0 ≤ M_β' ∧ β 0 = 1 ∧
      (∀ s : ℝ, 0 ≤ β s ∧ β s ≤ 1) ∧
      (∀ s : ℝ, |deriv β s| ≤ M_β') ∧
      (∀ s : ℝ, 1 ≤ |s| → β s = 0 ∧ deriv β s = 0) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hβ_cd : ContDiff ℝ ∞ β := β.contDiff
  have hβ_0 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hβ_zero : ∀ s : ℝ, 1 ≤ |s| → β s = 0 := fun s hs ↦
    β.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  have hβ_deriv_gt : ∀ s : ℝ, 1 < |s| → deriv β s = 0 := fun s hs ↦ by
    have hδ : 0 < (|s| - 1) / 2 := by linarith
    have hev : β =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds s hδ] with y hy
      have hdist : |y - s| < (|s| - 1) / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
      have htri : |s| - |y| ≤ |s - y| := abs_sub_abs_le_abs_sub s y
      rw [abs_sub_comm] at htri
      exact hβ_zero y (by linarith)
    rw [hev.deriv_eq, deriv_const]
  have hβ_deriv_ge : ∀ s : ℝ, 1 ≤ |s| → deriv β s = 0 := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hgt | heq
    · exact hβ_deriv_gt s hgt
    · let dir : ℝ := if 0 ≤ s then 1 else -1
      let seq : ℕ → ℝ := fun k ↦ s + dir * (1 / ((k : ℝ) + 1))
      have hseq_gt : ∀ k : ℕ, 1 < |seq k| := fun k ↦ by
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        by_cases hs0 : 0 ≤ s
        · have hs1 : s = 1 := by rw [abs_of_nonneg hs0] at heq; exact heq.symm
          have hval : seq k = 1 + 1 / ((k : ℝ) + 1) := by simp [seq, dir, hs1]
          rw [hval, abs_of_pos (by linarith)]; linarith
        · push Not at hs0
          have hs1 : s = -1 := by rw [abs_of_neg hs0] at heq; linarith
          have hdir : dir = -1 := ite_eq_right (not_le.mpr hs0)
          have hval : seq k = -(1 + 1 / ((k : ℝ) + 1)) := by
            dsimp only [seq]; rw [hs1, hdir]; ring
          rw [hval, abs_neg, abs_of_pos (by linarith)]; linarith
      have hseq_tend : Tendsto seq atTop (𝓝 s) := by
        have hprod : Tendsto (fun k : ℕ ↦ s + dir * (1 / ((k : ℝ) + 1))) atTop
            (𝓝 (s + dir * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
        simpa only [seq, mul_zero, add_zero] using hprod
      have hcont : Continuous (deriv β) := hβ_cd.continuous_deriv (by simp)
      have hlim : Tendsto (fun k ↦ deriv β (seq k)) atTop (𝓝 (deriv β s)) :=
        hcont.continuousAt.tendsto.comp hseq_tend
      have hconst0 : (fun k ↦ deriv β (seq k)) = fun _ ↦ (0 : ℝ) :=
        funext fun k ↦ hβ_deriv_gt (seq k) (hseq_gt k)
      rw [hconst0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
    (hβ_cd.continuous_deriv (by simp)).continuousOn
  refine ⟨β, max 0 M₀, le_max_left 0 M₀, hβ_0, fun s ↦ ⟨β.nonneg, β.le_one⟩, fun s ↦ ?_,
    fun s hs ↦ ⟨hβ_zero s hs, hβ_deriv_ge s hs⟩⟩
  by_cases hs : |s| ≤ 1
  · have hmem : s ∈ Metric.closedBall (0 : ℝ) 1 := by simpa [Metric.mem_closedBall, Real.dist_eq]
    exact (by simpa [Real.norm_eq_abs] using hM₀ s hmem : |deriv β s| ≤ M₀).trans
      (le_max_right 0 M₀)
  · push Not at hs
    rw [hβ_deriv_gt s hs, abs_zero]
    exact le_max_left 0 M₀

private lemma exists_neumann_corrector_of_smooth (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {q : ℝ} (hq1 : 1 ≤ q) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ w ∧
      HasCompactSupport w ∧
      (∀ x ∈ frontier Ω, ∀ ν : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.HasInwardUnitNormalAt Ω ν x → inner ℝ (gradient w x) ν = 0) ∧
      (∀ x ∈ closure Ω, |w x - φ x| ≤ δ) ∧
      eLpNorm (fun x ↦ w x - φ x) (ENNReal.ofReal q) (volume.restrict Ω) +
        eLpNorm (fun x ↦ gradient w x - gradient φ x) (ENNReal.ofReal q) (volume.restrict Ω) ≤
          ENNReal.ofReal δ := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, -, hρ_fr⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ
  obtain ⟨β, M_β', hMβ'_nn, hβ_0, hβ_rng, hβ'_bd, hβ_vanish⟩ := exists_unitBump_oneDim
  obtain ⟨R_Ω, hR_Ω⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hΩ.isBounded.closure
  let R₁ : ℝ := max R_Ω 0 + 1
  let χ_Ω : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨R₁, R₁ + 1, by positivity, by linarith⟩
  have hχ_one_nhds : ∀ x ∈ closure Ω, (χ_Ω : _ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := fun x hx ↦ by
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁ := by
      have hle := hR_Ω hx
      rw [Metric.mem_closedBall] at hle
      rw [Metric.mem_ball]
      dsimp [R₁]; linarith [le_max_left R_Ω 0]
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
    exact χ_Ω.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hgradφ_cd : ContDiff ℝ ∞ (gradient φ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hφ.fderiv_right (m := ∞) (by simp))
  have hgradρ_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  let g_bd : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪gradient φ x, gradient ρ x⟫_ℝ
  have hg_cd : ContDiff ℝ ∞ g_bd := hgradφ_cd.inner ℝ hgradρ_cd
  have hgradg_cd : ContDiff ℝ ∞ (gradient g_bd) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hg_cd.fderiv_right (m := ∞) (by simp))
  obtain ⟨M_g0, hMg0⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hg_cd.continuous.continuousOn
  obtain ⟨M_ρ0, hMρ0⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hgradρ_cd.continuous.continuousOn
  obtain ⟨M_dg0, hMdg0⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hgradg_cd.continuous.continuousOn
  set M_g : ℝ := max 1 M_g0
  set M_ρ : ℝ := max 1 M_ρ0
  set M_dg : ℝ := max 1 M_dg0
  have hMg_bd : ∀ x ∈ closure Ω, |g_bd x| ≤ M_g := fun x hx ↦
    (by simpa [Real.norm_eq_abs] using hMg0 x hx : |g_bd x| ≤ M_g0).trans (le_max_right 1 M_g0)
  have hMρ_bd : ∀ x ∈ closure Ω, ‖gradient ρ x‖ ≤ M_ρ := fun x hx ↦
    (hMρ0 x hx).trans (le_max_right 1 M_ρ0)
  have hMdg_bd : ∀ x ∈ closure Ω, ‖gradient g_bd x‖ ≤ M_dg := fun x hx ↦
    (hMdg0 x hx).trans (le_max_right 1 M_dg0)
  let S_collar : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ {x ∈ Ω | ρ x < 1 / ((k : ℝ) + 1)}
  have hS_meas : ∀ k, MeasurableSet (S_collar k) := fun k ↦
    hΩ.isOpen.measurableSet.inter (measurableSet_lt hρ_cd.continuous.measurable measurable_const)
  have hS_anti : Antitone S_collar := fun k₁ k₂ hk x hx ↦ ⟨hx.1, hx.2.trans_le
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1))⟩
  have hS_iInter : (⋂ k : ℕ, S_collar k) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hρ_pos x hxΩ)
      exact ⟨k, fun hmem ↦ not_lt.mpr hmem.2.le hk⟩
    · exact ⟨0, fun hmem ↦ hxΩ hmem.1⟩
  have hS_fin : volume (S_collar 0) ≠ ⊤ :=
    ((measure_mono (s := S_collar 0) (t := Ω) (fun _ hx ↦ hx.1)).trans_lt
      hΩ.isBounded.measure_lt_top).ne
  have hvol_tend : Tendsto (fun k : ℕ ↦ volume (S_collar k)) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet)
      hS_anti ⟨0, hS_fin⟩
    rwa [hS_iInter, measure_empty] at h
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hpow_tend : Tendsto (fun k : ℕ ↦ (volume (S_collar k)) ^ (1 / q)) atTop (𝓝 0) := by
    have hcont_rpow : Continuous (fun a : ℝ≥0∞ ↦ a ^ (1 / q)) := ENNReal.continuous_rpow_const
    have h := (hcont_rpow.tendsto 0).comp hvol_tend
    rwa [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos)] at h
  let M_grad : ℝ := (1 + M_β') * M_g * M_ρ + M_dg
  have hMgrad_pos : 0 < M_grad := by
    have : 1 ≤ M_g := le_max_left 1 M_g0
    have : 1 ≤ M_ρ := le_max_left 1 M_ρ0
    have : 1 ≤ M_dg := le_max_left 1 M_dg0
    dsimp [M_grad]; positivity
  have hvol_Ω_fin : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  let volFactor : ℝ := (volume Ω).toReal ^ (1 / q) + 1
  have hvf_pos : 0 < volFactor := by positivity
  let r_max : ℝ := min 1 (min (δ / (2 * M_g)) (δ / (4 * M_g * volFactor)))
  have hrmax_pos : 0 < r_max := by
    have : 1 ≤ M_g := le_max_left 1 M_g0
    exact lt_min zero_lt_one (lt_min (div_pos hδ (by positivity)) (div_pos hδ (by positivity)))
  have htarget_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / (4 * M_grad)) :=
    ENNReal.ofReal_pos.mpr (div_pos hδ (by positivity))
  obtain ⟨k₀, hk₀_r⟩ := exists_nat_one_div_lt hrmax_pos
  obtain ⟨k₁, hk₁_vol⟩ := (hpow_tend.eventually (Iio_mem_nhds htarget_pos)).exists_forall_of_atTop
  let k : ℕ := max k₀ k₁
  let r : ℝ := 1 / ((k : ℝ) + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt_rmax : r < r_max := by
    have hle : (k₀ : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (le_max_left k₀ k₁) 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hk₀_r
  have hr_le1 : r ≤ 1 := hr_lt_rmax.le.trans (min_le_left 1 _)
  have hpow_k : volume (S_collar k) ^ (1 / q) < ENNReal.ofReal (δ / (4 * M_grad)) :=
    hk₁_vol k (le_max_right k₀ k₁)
  let ψ : ℝ → ℝ := fun s ↦ s * β (s / r)
  let ψ' : ℝ → ℝ := fun s ↦ β (s / r) + (s / r) * deriv β (s / r)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) s := (hasDerivAt_id s).div_const r
    have hβ_diff : HasDerivAt (fun u : ℝ ↦ (β : ℝ → ℝ) u)
        (deriv (β : ℝ → ℝ) (s / r)) (s / r) :=
      ((β.contDiff : ContDiff ℝ ∞ (β : ℝ → ℝ)).differentiable (by simp) (s / r)).hasDerivAt
    have hβc : HasDerivAt (fun u : ℝ ↦ (β : ℝ → ℝ) (u / r))
        (deriv (β : ℝ → ℝ) (s / r) * (1 / r)) s := by
      simpa only [Function.comp_def] using hβ_diff.comp s hdiv
    exact ((hasDerivAt_id s).mul hβc).congr_deriv (by dsimp [ψ']; ring)
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_id.mul (β.contDiff.comp (contDiff_id.div_const r))
  let w_raw : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x - ψ (ρ x) * g_bd x
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ_Ω x * w_raw x
  have hw_raw_cd : ContDiff ℝ ∞ w_raw := hφ.sub ((hψ_cd.comp hρ_cd).mul hg_cd)
  have hw_cd : ContDiff ℝ ∞ w := χ_Ω.contDiff.mul hw_raw_cd
  have hw_cs : HasCompactSupport w := χ_Ω.hasCompactSupport.mul_right
  have hw_eq_nhds : ∀ x ∈ closure Ω, w =ᶠ[𝓝 x] w_raw := fun x hx ↦ by
    filter_upwards [hχ_one_nhds x hx] with y hy
    simp [w, hy]
  have hgrad_wraw : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient w_raw x = gradient φ x -
        ((ψ' (ρ x) * g_bd x) • gradient ρ x + ψ (ρ x) • gradient g_bd x) := fun x ↦ by
    have hfd_φ := (hφ.differentiable (by simp) x).hasFDerivAt
    have hfd_ρ := (hρ_cd.differentiable (by simp) x).hasFDerivAt
    have hfd_g := (hg_cd.differentiable (by simp) x).hasFDerivAt
    have hfd_ψρ : HasFDerivAt (fun y ↦ ψ (ρ y)) (ψ' (ρ x) • fderiv ℝ ρ x) x :=
      (hψ_deriv (ρ x)).comp_hasFDerivAt x hfd_ρ
    have hfd_prod := hfd_ψρ.mul hfd_g
    have hfd_w := hfd_φ.sub hfd_prod
    have hw_eq : w_raw = φ - (fun y ↦ ψ (ρ y)) * g_bd := rfl
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ w_raw x) = _
    rw [hw_eq, hfd_w.fderiv, map_sub, map_add, map_smul, map_smul, map_smul, smul_smul,
      mul_comm (g_bd x)]
    change gradient φ x - (ψ (ρ x) • gradient g_bd x + (ψ' (ρ x) * g_bd x) • gradient ρ x) = _
    abel
  refine ⟨w, hw_cd, hw_cs, ?_, ?_, ?_⟩
  · intro x hx ν hν
    have hxcl : x ∈ closure Ω := frontier_subset_closure hx
    have hgr_eq : gradient w x = gradient w_raw x := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ w x) = _
      rw [(hw_eq_nhds x hxcl).fderiv_eq]; rfl
    rw [hgr_eq, hgrad_wraw x, hρ_zero x hx, ((hρ_fr x hx).2 ν).mp hν]
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ'0 : ψ' 0 = 1 := by simp [ψ', zero_div, hβ_0]
    rw [hψ0, hψ'0, one_mul, zero_smul, add_zero, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, (hρ_fr x hx).1]
    dsimp [g_bd]; ring
  · intro x hx
    have hwx : w x = w_raw x := (hw_eq_nhds x hx).eq_of_nhds
    rw [hwx]
    dsimp only [w_raw]
    rw [sub_sub_cancel_left, abs_neg, abs_mul]
    have hρ_nn : 0 ≤ ρ x := by
      by_cases hxΩ : x ∈ Ω
      · exact (hρ_pos x hxΩ).le
      · exact (hρ_zero x ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩).ge
    have hψ_bd : |ψ (ρ x)| ≤ r := by
      by_cases hlt : ρ x < r
      · dsimp [ψ]
        rw [abs_mul, abs_of_nonneg hρ_nn, abs_of_nonneg (hβ_rng _).1]
        exact (mul_le_of_le_one_right hρ_nn (hβ_rng _).2).trans hlt.le
      · push Not at hlt
        have h1 : 1 ≤ |ρ x / r| := by
          rw [abs_of_nonneg (div_nonneg hρ_nn hr_pos.le), one_le_div hr_pos]
          exact hlt
        rw [show ψ (ρ x) = 0 by simp [ψ, (hβ_vanish _ h1).1], abs_zero]
        exact hr_pos.le
    have hr_Mg : r * M_g ≤ δ / 2 := by
      have hr_le : r ≤ δ / (2 * M_g) :=
        hr_lt_rmax.le.trans ((min_le_right 1 _).trans (min_le_left _ _))
      have : 1 ≤ M_g := le_max_left 1 M_g0
      calc r * M_g ≤ (δ / (2 * M_g)) * M_g := mul_le_mul_of_nonneg_right hr_le (by positivity)
        _ = δ / 2 := by field_simp
    calc |ψ (ρ x)| * |g_bd x| ≤ r * M_g :=
          mul_le_mul hψ_bd (hMg_bd x hx) (abs_nonneg _) hr_pos.le
      _ ≤ δ / 2 := hr_Mg
      _ ≤ δ := by linarith
  · have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
    have hval_pt : ∀ x ∈ Ω, ‖w x - φ x‖ ≤ r * M_g := fun x hxΩ ↦ by
      have hx := subset_closure hxΩ
      rw [(hw_eq_nhds x hx).eq_of_nhds]
      dsimp only [w_raw]
      rw [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_mul]
      have hρ_nn : 0 ≤ ρ x := (hρ_pos x hxΩ).le
      have hψ_bd : |ψ (ρ x)| ≤ r := by
        by_cases hlt : ρ x < r
        · dsimp [ψ]
          rw [abs_mul, abs_of_nonneg hρ_nn, abs_of_nonneg (hβ_rng _).1]
          exact (mul_le_of_le_one_right hρ_nn (hβ_rng _).2).trans hlt.le
        · push Not at hlt
          have h1 : 1 ≤ |ρ x / r| := by
            rw [abs_of_nonneg (div_nonneg hρ_nn hr_pos.le), one_le_div hr_pos]
            exact hlt
          rw [show ψ (ρ x) = 0 by simp [ψ, (hβ_vanish _ h1).1], abs_zero]
          exact hr_pos.le
      exact mul_le_mul hψ_bd (hMg_bd x hx) (abs_nonneg _) hr_pos.le
    have hval_lp : eLpNorm (fun x ↦ w x - φ x) (ENNReal.ofReal q) (volume.restrict Ω) ≤
        ENNReal.ofReal (δ / 2) := by
      have hwφ_m : AEStronglyMeasurable (fun x ↦ w x - φ x) (volume.restrict Ω) :=
        ((hw_cd.sub hφ).continuous.aestronglyMeasurable).restrict
      have he := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal q) (C := r * M_g) hwφ_m
        ((ae_restrict_mem hΩ.isOpen.measurableSet).mono hval_pt)
      rw [Measure.restrict_apply_univ, hq_toReal] at he
      have hv_eq : volume Ω = ENNReal.ofReal (volume Ω).toReal :=
        (ENNReal.ofReal_toReal hvol_Ω_fin.ne).symm
      rw [hv_eq,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hq_pos.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at he
      refine he.trans (ENNReal.ofReal_le_ofReal ?_)
      have hr_le : r ≤ δ / (4 * M_g * volFactor) :=
        hr_lt_rmax.le.trans ((min_le_right 1 _).trans (min_le_right _ _))
      have hMg_ge1 : 1 ≤ M_g := le_max_left 1 M_g0
      have hpow_le : (volume Ω).toReal ^ q⁻¹ ≤ volFactor := by
        dsimp [volFactor]; rw [one_div]; linarith
      calc (volume Ω).toReal ^ q⁻¹ * (r * M_g)
          ≤ volFactor * ((δ / (4 * M_g * volFactor)) * M_g) :=
            mul_le_mul hpow_le (mul_le_mul_of_nonneg_right hr_le (by positivity))
              (by positivity) hvf_pos.le
        _ = δ / 4 := by field_simp
        _ ≤ δ / 2 := by linarith
    have hgrad_ind : ∀ᵐ x ∂volume.restrict Ω,
        ‖gradient w x - gradient φ x‖ ≤
          ‖(S_collar k).indicator (fun _ ↦ M_grad) x‖ := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      have hxcl : x ∈ closure Ω := subset_closure hxΩ
      have hgr_eq : gradient w x = gradient w_raw x := by
        change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ w x) = _
        rw [(hw_eq_nhds x hxcl).fderiv_eq]; rfl
      rw [hgr_eq, hgrad_wraw x, sub_sub_cancel_left, norm_neg]
      have hρ_pos_x : 0 < ρ x := hρ_pos x hxΩ
      by_cases hlt : ρ x < r
      · have hxS : x ∈ S_collar k := ⟨hxΩ, hlt⟩
        rw [indicator_of_mem hxS, Real.norm_of_nonneg hMgrad_pos.le]
        have hrat_nn : 0 ≤ ρ x / r := div_nonneg hρ_pos_x.le hr_pos.le
        have hrat_le1 : ρ x / r ≤ 1 := (div_le_one hr_pos).mpr hlt.le
        have hψ'_bd : |ψ' (ρ x)| ≤ 1 + M_β' := by
          dsimp [ψ']
          calc |β (ρ x / r) + (ρ x / r) * deriv β (ρ x / r)|
              ≤ |β (ρ x / r)| + |(ρ x / r) * deriv β (ρ x / r)| := abs_add_le _ _
            _ = β (ρ x / r) + (ρ x / r) * |deriv β (ρ x / r)| := by
                rw [abs_of_nonneg (hβ_rng _).1, abs_mul, abs_of_nonneg hrat_nn]
            _ ≤ 1 + 1 * M_β' := add_le_add (hβ_rng _).2
                (mul_le_mul hrat_le1 (hβ'_bd _) (abs_nonneg _) zero_le_one)
            _ = 1 + M_β' := by ring
        have hψ_bd1 : |ψ (ρ x)| ≤ 1 := by
          dsimp [ψ]
          rw [abs_mul, abs_of_nonneg hρ_pos_x.le, abs_of_nonneg (hβ_rng _).1]
          exact (mul_le_of_le_one_right hρ_pos_x.le (hβ_rng _).2).trans (hlt.le.trans hr_le1)
        calc ‖(ψ' (ρ x) * g_bd x) • gradient ρ x + ψ (ρ x) • gradient g_bd x‖
            ≤ ‖(ψ' (ρ x) * g_bd x) • gradient ρ x‖ + ‖ψ (ρ x) • gradient g_bd x‖ :=
              norm_add_le _ _
          _ = |ψ' (ρ x)| * |g_bd x| * ‖gradient ρ x‖ + |ψ (ρ x)| * ‖gradient g_bd x‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          _ ≤ (1 + M_β') * M_g * M_ρ + 1 * M_dg := add_le_add
              (mul_le_mul (mul_le_mul hψ'_bd (hMg_bd x hxcl) (abs_nonneg _) (by positivity))
                (hMρ_bd x hxcl) (norm_nonneg _) (by positivity))
              (mul_le_mul hψ_bd1 (hMdg_bd x hxcl) (norm_nonneg _) zero_le_one)
          _ = M_grad := by dsimp [M_grad]; ring
      · push Not at hlt
        have hx_notS : x ∉ S_collar k := fun hmem ↦ not_lt.mpr hlt hmem.2
        have h1 : 1 ≤ |ρ x / r| := by
          rw [abs_of_nonneg (div_nonneg hρ_pos_x.le hr_pos.le), one_le_div hr_pos]
          exact hlt
        obtain ⟨hb0, hbd0⟩ := hβ_vanish (ρ x / r) h1
        have hψ0 : ψ (ρ x) = 0 := by simp [ψ, hb0]
        have hψ'0 : ψ' (ρ x) = 0 := by simp [ψ', hb0, hbd0]
        rw [hψ0, hψ'0, zero_mul, zero_smul, zero_smul, add_zero, norm_zero,
          indicator_of_notMem hx_notS, norm_zero]
    have hgrad_lp :
        eLpNorm (fun x ↦ gradient w x - gradient φ x) (ENNReal.ofReal q) (volume.restrict Ω) ≤
          ENNReal.ofReal (δ / 2) := by
      have hgwφ_m : AEStronglyMeasurable (fun x ↦ gradient w x - gradient φ x)
          (volume.restrict Ω) := by
        have hgw_c : Continuous (gradient w) :=
          (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hw_cd.continuous_fderiv (by simp))
        exact (hgw_c.sub hgradφ_cd.continuous).aestronglyMeasurable.restrict
      have h1 := eLpNorm_mono_ae (p := ENNReal.ofReal q) hgwφ_m hgrad_ind
      have hsub_S : S_collar k ⊆ Ω := fun _ hx ↦ hx.1
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (hS_meas k).nullMeasurableSet,
        Measure.restrict_restrict (hS_meas k), inter_eq_left.mpr hsub_S] at h1
      have hconst := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal q) (C := M_grad)
        (μ := volume.restrict (S_collar k)) aestronglyMeasurable_const
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg hMgrad_pos.le])
      rw [Measure.restrict_apply_univ, hq_toReal, ← one_div] at hconst
      calc eLpNorm (fun x ↦ gradient w x - gradient φ x) (ENNReal.ofReal q) (volume.restrict Ω)
          ≤ volume (S_collar k) ^ (1 / q) * ENNReal.ofReal M_grad := h1.trans hconst
        _ ≤ ENNReal.ofReal (δ / (4 * M_grad)) * ENNReal.ofReal M_grad := by gcongr
        _ = ENNReal.ofReal ((δ / (4 * M_grad)) * M_grad) :=
            (ENNReal.ofReal_mul (div_nonneg hδ.le (by positivity))).symm
        _ = ENNReal.ofReal (δ / 4) := by congr 1; field_simp
        _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal (by linarith)
    calc eLpNorm (fun x ↦ w x - φ x) (ENNReal.ofReal q) (volume.restrict Ω) +
          eLpNorm (fun x ↦ gradient w x - gradient φ x) (ENNReal.ofReal q) (volume.restrict Ω)
        ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hval_lp hgrad_lp
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

/-- **Smooth compactly supported Neumann-compatible `C⁰(closure Ω)` approximation** preserving
nonnegativity on `closure Ω`. -/
theorem exists_smooth_neumann_approx_c0 (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω)) (hu₀_nn : ∀ x ∈ closure Ω, 0 ≤ u₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ w ∧
      HasCompactSupport w ∧
      (∀ x ∈ frontier Ω, ∀ ν : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.HasInwardUnitNormalAt Ω ν x → inner ℝ (gradient w x) ν = 0) ∧
      (∀ x ∈ closure Ω, 0 ≤ w x) ∧
      (∀ x ∈ closure Ω, |w x - u₀ x| ≤ ε) := by
  let u_shift : closure Ω → ℝ := fun x ↦ u₀ x.1 + ε / 2
  have hu_shift_cont : Continuous u_shift :=
    (hu₀_cont.comp_continuous continuous_subtype_val (fun x ↦ x.2)).add continuous_const
  obtain ⟨U_raw, hU_ext⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    ⟨u_shift, hu_shift_cont⟩
  obtain ⟨R_Ω, hR_Ω⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hΩ.isBounded.closure
  let R₁ : ℝ := max R_Ω 0 + 1
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨R₁, R₁ + 1, by positivity, by linarith⟩
  let U_cs : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x * U_raw x
  have hU_cs_cont : Continuous U_cs := χ.continuous.mul U_raw.continuous
  have hU_cs_supp : tsupport U_cs ⊆ Metric.closedBall 0 (R₁ + 1) :=
    Subset.trans (tsupport_mul_subset_left (f := (χ : _ → ℝ)) (g := U_raw))
      (by rw [χ.tsupport_eq])
  have hU_cs_eq : ∀ x ∈ closure Ω, U_cs x = u₀ x + ε / 2 := fun x hx ↦ by
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (by
      have hle := hR_Ω hx
      rw [Metric.mem_closedBall] at hle ⊢
      change dist x 0 ≤ max R_Ω 0 + 1
      linarith [le_max_left R_Ω 0])
    have hraw : U_raw x = u₀ x + ε / 2 := by
      simpa [u_shift] using DFunLike.congr_fun hU_ext ⟨x, hx⟩
    simp [U_cs, hχ1, hraw]
  obtain ⟨φ, -, hφ_dist⟩ := hU_cs_cont.exists_testFunction_dist_le
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (isCompact_closedBall 0 (R₁ + 1)) hU_cs_supp zero_lt_one (subset_univ _)
    (by positivity : 0 < ε / 4)
  obtain ⟨w, hw_cd, hw_cs, hw_bc, hw_c0, -⟩ := exists_neumann_corrector_of_smooth hn hΩ
    (q := 2) (by norm_num) φ.contDiff (by positivity : 0 < ε / 4)
  refine ⟨w, hw_cd, hw_cs, hw_bc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : |φ x - (u₀ x + ε / 2)| ≤ ε / 4 := by
      simpa [Real.dist_eq, hU_cs_eq x hx] using hφ_dist x
    have h2 := hw_c0 x hx
    linarith [hu₀_nn x hx, (abs_le.mp h1).1, (abs_le.mp h2).1]
  · have h1 : |φ x - (u₀ x + ε / 2)| ≤ ε / 4 := by
      simpa [Real.dist_eq, hU_cs_eq x hx] using hφ_dist x
    have h2 := hw_c0 x hx
    have htri : |w x - u₀ x| ≤ |w x - φ x| + |φ x - (u₀ x + ε / 2)| + ε / 2 := by
      have hdecomp : w x - u₀ x = (w x - φ x) + (φ x - (u₀ x + ε / 2)) + ε / 2 := by ring
      rw [hdecomp]
      exact (abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) (by rw [abs_of_pos (half_pos hε)]))
    linarith

private lemma eqOn_closure_of_continuousOn_ae_eq {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {U : Set X} (hU : IsOpen U) {f₁ f₂ : X → ℝ}
    (hc₁ : ContinuousOn f₁ (closure U)) (hc₂ : ContinuousOn f₂ (closure U))
    (hae : f₁ =ᵐ[μ.restrict U] f₂) : EqOn f₁ f₂ (closure U) := by
  have heqU : EqOn f₁ f₂ U := by
    intro x hx
    by_contra hne
    have hpair_cont : ContinuousOn (fun y ↦ (f₁ y, f₂ y)) U :=
      (hc₁.mono subset_closure).prodMk (hc₂.mono subset_closure)
    let W : Set X := U ∩ (fun y ↦ (f₁ y, f₂ y)) ⁻¹' {p : ℝ × ℝ | p.1 ≠ p.2}
    have hW_open : IsOpen W :=
      hpair_cont.isOpen_inter_preimage hU (isOpen_ne_fun continuous_fst continuous_snd)
    have hxW : x ∈ W := ⟨hx, hne⟩
    have hW_pos : 0 < μ W := hW_open.measure_pos μ ⟨x, hxW⟩
    have hW_zero : μ W = 0 := by
      have h0 : μ.restrict U {y | f₁ y ≠ f₂ y} = 0 := ae_iff.mp hae
      rwa [Measure.restrict_apply' hU.measurableSet, inter_comm] at h0
    exact hW_pos.ne' hW_zero
  intro x hx
  have hne_bot : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht1 : Tendsto f₁ (𝓝[U] x) (𝓝 (f₁ x)) := (hc₁ x hx).mono subset_closure
  have ht2 : Tendsto f₂ (𝓝[U] x) (𝓝 (f₂ x)) := (hc₂ x hx).mono subset_closure
  have ht1' : Tendsto f₂ (𝓝[U] x) (𝓝 (f₁ x)) :=
    ht1.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ heqU hy)
  exact tendsto_nhds_unique ht1' ht2

private lemma holder_eval_abs_le_opNorm {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace X] {α : ℝ≥0} (T : V →L[ℝ] TauCeti.HolderSpace α X ℝ) (v : V) (x : X) :
    |T v x| ≤ ‖T‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs, ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
  exact ((T v).toBoundedContinuousFunction.norm_coe_le_norm x).trans
    ((T v).norm_toBoundedContinuousFunction_le.trans (T.le_opNorm v))

private lemma exists_smooth_morrey_approx_c0_w1q (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {q : ℝ} (hq : (n : ℝ) < q) {qnn : ℝ≥0} (hq_eq : ENNReal.ofReal q = (qnn : ℝ≥0∞))
    [Fact (1 ≤ (qnn : ℝ≥0∞))]
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₀_cont : ContinuousOn v₀ (closure Ω))
    (hv₀_w1q : MemDomainW1p Ω (ENNReal.ofReal q) v₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x ∈ closure Ω, |φ x - v₀ x| ≤ ε / 2) ∧
      domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ φ x - v₀ x) ≤
        ENNReal.ofReal (ε / 2) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hv₀_mem' : MemDomainW1p Ω (qnn : ℝ≥0∞) v₀ := by rwa [← hq_eq]
  obtain ⟨V₀, hV₀_ae⟩ := (memDomainW1p_iff_exists_w1p hΩ.isOpen (qnn : ℝ≥0∞)).mp hv₀_mem'
  let eN := TauCeti.PDE.splitFirstCoordEquiv hn1
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
    ⟨eN '' Ω, eN.toHomeomorph.isOpenMap _ hΩ.isOpen⟩
  have hΩ'_lip : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))).IsLipschitzDomainWith 1
      := TauCeti.PDE.isLipschitzDomainWith_image_of_isSmoothBoundedDomain hn1 hΩ
  have hΩ'_bdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) :=
    eN.lipschitzWith.isBounded_image hΩ.isBounded
  have hpre : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) =
      eN.symm.toAffineIsometryEquiv ⁻¹' (Ωo : Set _) := by
    ext y
    simp only [Ω', Ωo, mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨eN.symm y, hy, eN.apply_symm_apply y⟩⟩
  obtain ⟨V₀', hV₀'_def⟩ : ∃ x : TauCeti.W1p volume Ω' (qnn : ℝ≥0∞),
      x = TauCeti.W1p.compAffineIsometryEquivL (p := (qnn : ℝ≥0∞))
        eN.symm.toAffineIsometryEquiv hpre V₀ := ⟨_, rfl⟩
  have hdim : (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < qnn := by
    have hfr : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
      rw [← eN.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    have hq_coe : (qnn : ℝ) = q := by
      have htr := congrArg ENNReal.toReal hq_eq
      rw [ENNReal.toReal_ofReal (by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith), ENNReal.coe_toReal] at htr
      exact htr.symm
    exact_mod_cast
      (hfr.symm ▸ hq_coe.symm ▸ hq :
        (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ) < qnn)
  obtain ⟨T_mor, hT_mor_ae⟩ :=
    TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith hdim hΩ'_lip hΩ'_bdd
  have hdense := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top
    (p := (qnn : ℝ≥0∞)) ENNReal.coe_ne_top hΩ'_lip hΩ'_bdd
  obtain ⟨K_op, hKop_def⟩ : ∃ x : ℝ, x = max 1 (‖T_mor‖ + 2) := ⟨_, rfl⟩
  have hKop_pos : 0 < K_op := by rw [hKop_def]; positivity
  let η₁ : ℝ := ε / (4 * K_op)
  have hη₁_pos : 0 < η₁ := div_pos hε (by positivity)
  obtain ⟨W_φ', ⟨φ', hW_def⟩, hφ'_dist⟩ := Metric.mem_closure_iff.mp (hdense V₀') η₁ hη₁_pos
  have hW_dist : ‖W_φ' - V₀'‖ < η₁ := by rwa [dist_comm, dist_eq_norm] at hφ'_dist
  obtain ⟨φ, hφ_def⟩ : ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, f = fun x ↦ φ' (eN x) := ⟨_, rfl⟩
  have hφ_cd : ContDiff ℝ ∞ φ := by rw [hφ_def]; exact φ'.contDiff.comp eN.contDiff
  have hV₀'_val_ae : (TauCeti.W1p.value V₀' : _ → ℝ) =ᵐ[volume.restrict (Ω' : Set _)]
      fun y ↦ v₀ (eN.symm y) := by
    rw [hV₀'_def]
    have h1 := TauCeti.W1p.value_compAffineIsometryEquivL_ae
      eN.symm.toAffineIsometryEquiv hpre V₀
    have hmp : MeasurePreserving eN.symm (volume.restrict (Ω' : Set _)) (volume.restrict Ω) := by
      have hpre' : (Ω' : Set _) = eN.symm ⁻¹' Ω := hpre
      conv_lhs => rw [hpre']
      exact eN.symm.measurePreserving.restrict_preimage hΩ.isOpen.measurableSet
    exact h1.trans (hmp.quasiMeasurePreserving.ae hV₀_ae)
  have hW_val_ae : (TauCeti.W1p.value W_φ' : _ → ℝ) =ᵐ[volume.restrict (Ω' : Set _)]
      (φ' : _ → ℝ) := by
    rw [← hW_def]
    have h1 := TauCeti.W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (qnn : ℝ≥0∞) φ')
    have h2₀ := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤)
      (p := (qnn : ℝ≥0∞)) φ'
    have h2 : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (qnn : ℝ≥0∞) φ') :
        _ → ℝ) =ᵐ[volume.restrict (Ω' : Set _)] (φ' : _ → ℝ) :=
      h2₀.filter_mono (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl))
    exact h1.trans h2
  have hdiff_mor_ae : (fun y ↦
      if hy : y ∈ closure (Ω' : Set _) then T_mor (W_φ' - V₀') ⟨y, hy⟩ else 0)
      =ᵐ[volume.restrict (Ω' : Set _)] fun y ↦ φ' y - v₀ (eN.symm y) := by
    have h1 : ∀ᵐ y ∂(volume.restrict (Ω' : Set _)),
        ∀ hy : y ∈ (Ω' : Set _), T_mor (W_φ' - V₀') ⟨y, subset_closure hy⟩ =
          TauCeti.W1p.value (W_φ' - V₀') y := ae_restrict_of_ae (hT_mor_ae (W_φ' - V₀'))
    have h2 := TauCeti.W1p.value_sub_ae W_φ' V₀'
    filter_upwards [h1, h2, hW_val_ae, hV₀'_val_ae,
      ae_restrict_mem Ω'.isOpen.measurableSet] with y hy1 hy2 hyW hyV hyΩ'
    rw [dite_eq_left (subset_closure hyΩ'), hy1 hyΩ', hy2, Pi.sub_apply, hyW, hyV]
  have hmor_cont : ContinuousOn (fun y ↦
      if hy : y ∈ closure (Ω' : Set _) then T_mor (W_φ' - V₀') ⟨y, hy⟩ else 0)
      (closure (Ω' : Set _)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (T_mor (W_φ' - V₀')).continuous using 1
    ext z; exact dite_eq_left z.2
  have hrhs_cont : ContinuousOn (fun y ↦ φ' y - v₀ (eN.symm y)) (closure (Ω' : Set _)) := by
    refine φ'.continuous.continuousOn.sub (hv₀_cont.comp eN.symm.continuous.continuousOn ?_)
    intro y hy
    have hcl_eq : closure (Ω' : Set _) = eN '' closure Ω :=
      (eN.toHomeomorph.image_closure Ω).symm
    obtain ⟨x, hx, rfl⟩ := hcl_eq ▸ hy
    simpa using hx
  have heq_cl := eqOn_closure_of_continuousOn_ae_eq Ω'.isOpen hmor_cont hrhs_cont hdiff_mor_ae
  have hφ_c0 : ∀ x ∈ closure Ω, |φ x - v₀ x| ≤ ε / 2 := by
    intro x hx
    have heNx : eN x ∈ closure (Ω' : Set _) :=
      image_closure_subset_closure_image eN.continuous ⟨x, hx, rfl⟩
    have hval_eq := heq_cl heNx
    dsimp only at hval_eq
    rw [dite_eq_left heNx, eN.symm_apply_apply] at hval_eq
    rw [hφ_def]; dsimp only
    rw [← hval_eq]
    have hK_ge : ‖T_mor‖ ≤ K_op := by
      rw [hKop_def]; exact (le_add_of_nonneg_right (by norm_num)).trans (le_max_right 1 _)
    calc |T_mor (W_φ' - V₀') ⟨eN x, heNx⟩|
        ≤ ‖T_mor‖ * ‖W_φ' - V₀'‖ := holder_eval_abs_le_opNorm T_mor (W_φ' - V₀') ⟨eN x, heNx⟩
      _ ≤ K_op * η₁ := mul_le_mul hK_ge hW_dist.le (norm_nonneg _) hKop_pos.le
      _ = ε / 4 := by dsimp [η₁]; field_simp [hKop_pos.ne']
      _ ≤ ε / 2 := by linarith
  have hpre_inv : (Ωo : Set _) = eN.toAffineIsometryEquiv ⁻¹' (Ω' : Set _) := by
    ext x
    simp only [Ωo, Ω', mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact (eN.injective.mem_set_image).symm
  obtain ⟨D_Ω, hD_def⟩ : ∃ x : TauCeti.W1p volume Ωo (qnn : ℝ≥0∞),
      x = TauCeti.W1p.compAffineIsometryEquivL (p := (qnn : ℝ≥0∞)) eN.toAffineIsometryEquiv
        hpre_inv (W_φ' - V₀') := ⟨_, rfl⟩
  have hD_norm : ‖D_Ω‖ ≤ ‖W_φ' - V₀'‖ := by
    rw [hD_def]
    exact TauCeti.W1p.norm_compAffineIsometryEquivL_le eN.toAffineIsometryEquiv hpre_inv
      (W_φ' - V₀')
  have hD_val_ae : (TauCeti.W1p.value D_Ω : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Ω] fun x ↦ φ x - v₀ x := by
    rw [hD_def]
    have h1 := TauCeti.W1p.value_compAffineIsometryEquivL_ae eN.toAffineIsometryEquiv
      hpre_inv (W_φ' - V₀')
    have h2 : (TauCeti.W1p.value (W_φ' - V₀') : _ → ℝ) =ᵐ[volume.restrict (Ω' : Set _)]
        fun y ↦ φ' y - v₀ (eN.symm y) :=
      (TauCeti.W1p.value_sub_ae W_φ' V₀').trans (hW_val_ae.sub hV₀'_val_ae)
    have hmp : MeasurePreserving eN (volume.restrict Ω) (volume.restrict (Ω' : Set _)) := by
      have hpre_inv' : Ω = eN ⁻¹' (Ω' : Set _) := hpre_inv
      conv_lhs => rw [hpre_inv']
      exact eN.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    filter_upwards [h1, hmp.quasiMeasurePreserving.ae h2] with x hx1 hx2
    rw [hx1, hφ_def]
    have hsymm : eN.symm (eN x) = x := eN.symm_apply_apply x
    simpa [hsymm] using hx2
  refine ⟨φ, hφ_cd, hφ_c0, ?_⟩
  rw [hq_eq, domainW1pENorm_eq_of_hasWeakFDerivOn hΩ.isOpen Fact.out
      ((Lp.memLp (TauCeti.W1p.value D_Ω)).ae_eq hD_val_ae)
      (Lp.memLp (TauCeti.W1p.gradient D_Ω))
      ((TauCeti.W1p.hasWeakFDerivOn D_Ω).congr_ae hD_val_ae),
    eLpNorm_congr_ae hD_val_ae.symm]
  have hval_le : ‖TauCeti.W1p.value D_Ω‖ ≤ ‖D_Ω‖ := TauCeti.W1p.norm_value_le D_Ω
  have hgr_le : ‖TauCeti.W1p.gradient D_Ω‖ ≤ ‖D_Ω‖ := TauCeti.W1p.norm_gradient_le D_Ω
  have he1 : eLpNorm (TauCeti.W1p.value D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω) =
      ENNReal.ofReal ‖TauCeti.W1p.value D_Ω‖ := by
    change eLpNorm (TauCeti.W1p.value D_Ω) (qnn : ℝ≥0∞) (volume.restrict (Ωo : Set _)) = _
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
  have he2 : eLpNorm (TauCeti.W1p.gradient D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω) =
      ENNReal.ofReal ‖TauCeti.W1p.gradient D_Ω‖ := by
    change eLpNorm (TauCeti.W1p.gradient D_Ω) (qnn : ℝ≥0∞) (volume.restrict (Ωo : Set _)) = _
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
  rw [he1, he2, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2_le_K : (2 : ℝ) ≤ K_op := by
    rw [hKop_def]
    exact (by linarith [norm_nonneg T_mor] : (2 : ℝ) ≤ ‖T_mor‖ + 2).trans (le_max_right 1 _)
  calc ‖TauCeti.W1p.value D_Ω‖ + ‖TauCeti.W1p.gradient D_Ω‖
      ≤ 2 * ‖D_Ω‖ := by linarith
    _ ≤ 2 * η₁ := by linarith [hD_norm, hW_dist.le]
    _ ≤ K_op * η₁ := mul_le_mul_of_nonneg_right h2_le_K hη₁_pos.le
    _ = ε / 4 := by dsimp [η₁]; field_simp [hKop_pos.ne']
    _ ≤ ε / 2 := by linarith

/-- **Simultaneous `C⁰(closure Ω) ∩ W^{1,q}(Ω)` (`q > n`) smooth Neumann-compatible
approximation**: every `v₀ ∈ C⁰(closure Ω) ∩ W^{1,q}(Ω)` (`q > n`) is approximated arbitrarily
closely in both `C⁰(closure Ω)` and `domainW1pENorm Ω (ENNReal.ofReal q)` by a compactly supported
`w ∈ C^∞_c(ℝⁿ)` satisfying the exact homogeneous Neumann BC on `frontier Ω`. -/
theorem exists_smooth_neumann_approx_c0_w1q (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {q : ℝ} (hq : (n : ℝ) < q)
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₀_cont : ContinuousOn v₀ (closure Ω))
    (hv₀_w1q : MemDomainW1p Ω (ENNReal.ofReal q) v₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ w ∧
      HasCompactSupport w ∧
      (∀ x ∈ frontier Ω, ∀ ν : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.HasInwardUnitNormalAt Ω ν x → inner ℝ (gradient w x) ν = 0) ∧
      (∀ x ∈ closure Ω, |w x - v₀ x| ≤ ε) ∧
      domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ w x - v₀ x) ≤ ENNReal.ofReal ε := by
  have hq1 : 1 ≤ q := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let qnn : ℝ≥0 := ⟨q, by linarith⟩
  have hq_eq : ENNReal.ofReal q = (qnn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal _
  have : Fact (1 ≤ (qnn : ℝ≥0∞)) := ⟨by rw [← hq_eq]; exact ENNReal.one_le_ofReal.mpr hq1⟩
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  obtain ⟨φ, hφ_cd, hφ_c0, hφ_w1q⟩ :=
    exists_smooth_morrey_approx_c0_w1q hn hΩ hq hq_eq hv₀_cont hv₀_w1q hε
  have hφ_mem : MemDomainW1p Ω (qnn : ℝ≥0∞) (fun x ↦ φ x - v₀ x) := by
    rw [← hq_eq, ← domainW1pENorm_lt_top_iff]
    exact hφ_w1q.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨D_Ω, hD_val_ae⟩ := (memDomainW1p_iff_exists_w1p hΩ.isOpen (qnn : ℝ≥0∞)).mp hφ_mem
  obtain ⟨w, hw_cd, hw_cs, hw_bc, hw_c0, hw_lp⟩ :=
    exists_neumann_corrector_of_smooth hn hΩ hq1 hφ_cd (half_pos hε)
  refine ⟨w, hw_cd, hw_cs, hw_bc, fun x hx ↦ ?_, ?_⟩
  · calc |w x - v₀ x| = |(w x - φ x) + (φ x - v₀ x)| := by ring_nf
      _ ≤ |w x - φ x| + |φ x - v₀ x| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hw_c0 x hx) (hφ_c0 x hx)
      _ = ε := add_halves ε
  · have hwφ_cd1 : ContDiffOn ℝ 1 (fun x ↦ w x - φ x) Ω :=
      ((hw_cd.sub hφ_cd).of_le (by simp)).contDiffOn
    have hwφ_fin :
        eLpNorm (fun x ↦ w x - φ x) (ENNReal.ofReal q) (volume.restrict Ω) < ⊤ ∧
          eLpNorm (fun x ↦ gradient w x - gradient φ x) (ENNReal.ofReal q)
            (volume.restrict Ω) < ⊤ :=
      ENNReal.add_lt_top.mp (hw_lp.trans_lt ENNReal.ofReal_lt_top)
    have hgrad_sub_fn : gradient (fun y ↦ w y - φ y) = fun x ↦ gradient w x - gradient φ x :=
      funext fun x ↦ TauCeti.gradient_sub (hw_cd.differentiable (by simp) x)
        (hφ_cd.differentiable (by simp) x)
    have hwφ_mem : MemLp (fun x ↦ w x - φ x) (qnn : ℝ≥0∞) (volume.restrict (Ωo : Set _)) := by
      rw [memLp_iff, Opens.coe_mk, ← hq_eq]; exact hwφ_fin.1
    have hgr_mem : MemLp (gradient (fun y ↦ w y - φ y)) (qnn : ℝ≥0∞)
        (volume.restrict (Ωo : Set _)) := by
      rw [memLp_iff, Opens.coe_mk, hgrad_sub_fn, ← hq_eq]; exact hwφ_fin.2
    obtain ⟨W_cor, hWcor_val, hWcor_gr⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
        (mu := volume) (Omega := Ωo) (p := (qnn : ℝ≥0∞)) hwφ_cd1 hwφ_mem hgr_mem
    change _ =ᵐ[volume.restrict Ω] _ at hWcor_val hWcor_gr
    let W_tot : TauCeti.W1p volume Ωo (qnn : ℝ≥0∞) := W_cor + D_Ω
    have hWtot_val : (TauCeti.W1p.value W_tot : _ → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ w x - v₀ x := by
      filter_upwards [TauCeti.W1p.value_add_ae W_cor D_Ω, hWcor_val, hD_val_ae] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
      ring
    have hgr_add_ae : (TauCeti.W1p.gradient W_tot : _ → _) =ᵐ[volume.restrict Ω]
        fun x ↦ TauCeti.W1p.gradient W_cor x + TauCeti.W1p.gradient D_Ω x := by
      change (TauCeti.W1p.gradient (W_cor + D_Ω) : _ → _) =ᵐ[volume.restrict (Ωo : Set _)] _
      rw [TauCeti.W1p.gradient_add]
      exact Lp.coeFn_add (TauCeti.W1p.gradient W_cor) (TauCeti.W1p.gradient D_Ω)
    have hWtot_gr : (TauCeti.W1p.gradient W_tot : _ → _) =ᵐ[volume.restrict Ω]
        fun x ↦ (gradient w x - gradient φ x) + TauCeti.W1p.gradient D_Ω x := by
      filter_upwards [hgr_add_ae, hWcor_gr] with x h1 h2
      rw [h1, h2, congrFun hgrad_sub_fn x]
    rw [hq_eq, domainW1pENorm_eq_of_hasWeakFDerivOn hΩ.isOpen Fact.out
        ((Lp.memLp (TauCeti.W1p.value W_tot)).ae_eq hWtot_val)
        (Lp.memLp (TauCeti.W1p.gradient W_tot))
        ((TauCeti.W1p.hasWeakFDerivOn W_tot).congr_ae hWtot_val),
      eLpNorm_congr_ae hWtot_val.symm, eLpNorm_congr_ae hWtot_gr]
    have hv_tri : eLpNorm (TauCeti.W1p.value W_tot) (qnn : ℝ≥0∞) (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ w x - φ x) (qnn : ℝ≥0∞) (volume.restrict Ω) +
          eLpNorm (TauCeti.W1p.value D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω) := by
      rw [← eLpNorm_congr_ae hWcor_val]
      exact (eLpNorm_congr_ae (TauCeti.W1p.value_add_ae W_cor D_Ω)).trans_le
        (eLpNorm_add_le Fact.out)
    have hg_tri :
        eLpNorm (fun x ↦ (gradient w x - gradient φ x) + TauCeti.W1p.gradient D_Ω x)
          (qnn : ℝ≥0∞) (volume.restrict Ω) ≤
          eLpNorm (fun x ↦ gradient w x - gradient φ x) (qnn : ℝ≥0∞) (volume.restrict Ω) +
            eLpNorm (TauCeti.W1p.gradient D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω) := by
      change eLpNorm ((fun x ↦ gradient w x - gradient φ x) + ⇑(TauCeti.W1p.gradient D_Ω))
          (qnn : ℝ≥0∞) (volume.restrict Ω) ≤ _
      exact eLpNorm_add_le Fact.out
    have hD_eq : eLpNorm (TauCeti.W1p.value D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω) +
        eLpNorm (TauCeti.W1p.gradient D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω) =
          domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ φ x - v₀ x) := by
      rw [hq_eq, domainW1pENorm_eq_of_hasWeakFDerivOn hΩ.isOpen Fact.out
          ((Lp.memLp (TauCeti.W1p.value D_Ω)).ae_eq hD_val_ae)
          (Lp.memLp (TauCeti.W1p.gradient D_Ω))
          ((TauCeti.W1p.hasWeakFDerivOn D_Ω).congr_ae hD_val_ae),
        eLpNorm_congr_ae hD_val_ae.symm]
    have hrearr :
        (eLpNorm (fun x ↦ w x - φ x) (qnn : ℝ≥0∞) (volume.restrict Ω) +
          eLpNorm (TauCeti.W1p.value D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω)) +
        (eLpNorm (fun x ↦ gradient w x - gradient φ x) (qnn : ℝ≥0∞) (volume.restrict Ω) +
          eLpNorm (TauCeti.W1p.gradient D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω)) =
        (eLpNorm (fun x ↦ w x - φ x) (qnn : ℝ≥0∞) (volume.restrict Ω) +
          eLpNorm (fun x ↦ gradient w x - gradient φ x) (qnn : ℝ≥0∞) (volume.restrict Ω)) +
        (eLpNorm (TauCeti.W1p.value D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω) +
          eLpNorm (TauCeti.W1p.gradient D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω)) := by
      ac_rfl
    calc eLpNorm (TauCeti.W1p.value W_tot) (qnn : ℝ≥0∞) (volume.restrict Ω) +
          eLpNorm (fun x ↦ (gradient w x - gradient φ x) + TauCeti.W1p.gradient D_Ω x)
            (qnn : ℝ≥0∞) (volume.restrict Ω)
        ≤ (eLpNorm (fun x ↦ w x - φ x) (qnn : ℝ≥0∞) (volume.restrict Ω) +
            eLpNorm (fun x ↦ gradient w x - gradient φ x) (qnn : ℝ≥0∞) (volume.restrict Ω)) +
          (eLpNorm (TauCeti.W1p.value D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω) +
            eLpNorm (TauCeti.W1p.gradient D_Ω) (qnn : ℝ≥0∞) (volume.restrict Ω)) :=
            hrearr ▸ add_le_add hv_tri hg_tri
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          add_le_add (hq_eq ▸ hw_lp) (hD_eq ▸ hφ_w1q)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end SmoothNeumannApproximation

end PaperLib.Analysis.PDE

end
