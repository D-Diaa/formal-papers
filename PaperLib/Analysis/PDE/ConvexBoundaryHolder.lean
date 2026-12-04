/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorDensity
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.EllipticPDE.SemilinearDirichlet
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Convex Exterior Measure Density and Global Boundary Regularity

This module establishes uniform exterior measure density for open convex sets and scale-free
global Lipschitz and $C^\alpha$ boundary regularity for bounded classical Dirichlet solutions of
Poisson's equation on arbitrary (bounded or unbounded) open convex domains. All results are
proved under standard Lean axioms.

1. **Uniform exterior measure density of open convex sets**: every open convex subset $\Omega$ of
   a finite-dimensional real normed space equipped with an additive Haar measure $\mu$ satisfies
   `MeasureTheory.HasExteriorMeasureDensity μ Ω (1 / 2) R₀` for every $R_0 > 0$.
2. **Global Lipschitz and $C^\alpha$ boundary regularity on open convex domains**: for any open
   convex domain $\Omega \subseteq \mathbb{R}^{m+1}$ (bounded or unbounded) and any classical
   solution $v \in C^2(\Omega) \cap C^0(\overline{\Omega})$ vanishing on $\partial\Omega$ with
   $|v| \le M$ and $|\Delta v| \le \gamma$ on $\Omega$, both $v|_{\overline{\Omega}}$ and its zero
   extension $\mathbf{1}_\Omega v$ are globally Lipschitz (and hence globally $\alpha$-Hölder for
   every $\alpha \in (0, 1]$) with constants depending only on $(m, M, \gamma)$ and linear in
   $M + \gamma$.

## Main results

* `PaperLib.PDE.hasExteriorMeasureDensity_convex`:
  uniform exterior measure density $\theta_0 = 1/2$ at all scales $R_0 > 0$ for open convex sets.
* `PaperLib.PDE.exists_lipschitz_bound_convex_dirichlet`,
  `PaperLib.PDE.exists_holder_bound_convex_dirichlet`:
  scale-free global Lipschitz and $C^\alpha$ boundary estimates for bounded classical Dirichlet
  solutions on arbitrary (bounded or unbounded) open convex sets.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, American Mathematical Society, 1996, `doi:10.1090/gsm/012`.
* G. M. Lieberman, *Boundary regularity for solutions of degenerate elliptic equations*,
  Nonlinear Analysis 12 (1988), no. 11, 1203–1219, `doi:10.1016/0362-546x(88)90053-3`.
* B. Simon, *Convexity*, Cambridge University Press, 2011, `doi:10.1017/cbo9780511910135`.
-/

public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal

namespace PaperLib.PDE

open TauCeti.PDE

/-! ### 1. Uniform exterior measure density of open convex sets -/

section ConvexExteriorDensity

/-- Every open convex subset $\Omega$ of a finite-dimensional real normed space equipped with an
additive Haar measure $\mu$ satisfies uniform exterior measure density with proportion $1/2$ at
every scale $R_0 > 0$. -/
theorem hasExteriorMeasureDensity_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    HasExteriorMeasureDensity μ Ω (1 / 2) R₀ := by
  rw [hasExteriorMeasureDensity_iff]
  refine ⟨by norm_num, hR₀, fun x₀ hx₀ ↦ ?_⟩
  rw [hasExteriorMeasureDensityAt_iff]
  refine ⟨by norm_num, hR₀, fun R _ _ ↦ ?_⟩
  have hx₀_not : x₀ ∉ Ω := by
    have := hx₀.2
    rwa [hΩ_open.interior_eq] at this
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ_conv hΩ_open hx₀_not
  let Hpos : Set E := {x | f x₀ ≤ f x}
  let Hneg : Set E := {x | f x ≤ f x₀}
  have hsub_compl : ball x₀ R ∩ Hpos ⊆ ball x₀ R \ Ω := fun x hx ↦
    ⟨hx.1, fun hxΩ ↦ (hf x hxΩ).not_ge hx.2⟩
  have hunion : ball x₀ R ⊆ (ball x₀ R ∩ Hpos) ∪ (ball x₀ R ∩ Hneg) := fun x hx ↦ by
    rcases le_total (f x₀) (f x) with hle | hle
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr ⟨hx, hle⟩
  let σ : E → E := fun x ↦ (2 : ℝ) • x₀ - x
  have hσ_mp : MeasurePreserving σ μ μ := μ.measurePreserving_sub_left ((2 : ℝ) • x₀)
  have hσ_pre : σ ⁻¹' (ball x₀ R ∩ Hpos) = ball x₀ R ∩ Hneg := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_ball, Hpos, Hneg, Set.mem_ofPred_eq, σ]
    have hdist : dist ((2 : ℝ) • x₀ - x) x₀ = dist x x₀ := by
      rw [dist_eq_norm, dist_eq_norm, two_smul, add_sub_assoc, add_sub_cancel_left, norm_sub_rev]
    have hf_eq : f ((2 : ℝ) • x₀ - x) = 2 * f x₀ - f x := by
      rw [map_sub, map_smul, smul_eq_mul]
    rw [hdist, hf_eq]
    constructor <;> rintro ⟨hd, hle⟩ <;> exact ⟨hd, by linarith⟩
  have hHpos_meas : MeasurableSet (ball x₀ R ∩ Hpos) :=
    measurableSet_ball.inter (isClosed_Ici.preimage f.continuous).measurableSet
  have heq_vol : μ (ball x₀ R ∩ Hneg) = μ (ball x₀ R ∩ Hpos) := by
    rw [← hσ_pre, hσ_mp.measure_preimage hHpos_meas.nullMeasurableSet]
  have hfin_ball : μ (ball x₀ R) ≠ ⊤ := measure_ball_lt_top.ne
  have hfin_pos : μ (ball x₀ R ∩ Hpos) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left hfin_ball
  have hfin_sdiff : μ (ball x₀ R \ Ω) ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset hfin_ball
  have hle_enn : μ (ball x₀ R) ≤ μ (ball x₀ R ∩ Hpos) + μ (ball x₀ R ∩ Hpos) := by
    calc μ (ball x₀ R) ≤ μ ((ball x₀ R ∩ Hpos) ∪ (ball x₀ R ∩ Hneg)) := measure_mono hunion
      _ ≤ μ (ball x₀ R ∩ Hpos) + μ (ball x₀ R ∩ Hneg) := measure_union_le _ _
      _ = μ (ball x₀ R ∩ Hpos) + μ (ball x₀ R ∩ Hpos) := by rw [heq_vol]
  have hle_real : μ.real (ball x₀ R) ≤ 2 * μ.real (ball x₀ R ∩ Hpos) := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_pos, hfin_pos⟩) hle_enn
    rw [ENNReal.toReal_add hfin_pos hfin_pos] at hto
    simpa [Measure.real, two_mul] using hto
  have hmono : μ.real (ball x₀ R ∩ Hpos) ≤ μ.real (ball x₀ R \ Ω) :=
    measureReal_mono hsub_compl hfin_sdiff
  linarith

end ConvexExteriorDensity

/-! ### 2. Global Lipschitz and Hölder boundary estimates on open convex domains -/

section ConvexDirichletRegularity

private lemma le_of_continuousOn_closure {E : Type*} [TopologicalSpace E] {A : Set E}
    {w : E → ℝ} {B : ℝ} (hw_cont : ContinuousOn w (closure A))
    (hB : ∀ x ∈ A, B ≤ w x) : ∀ x ∈ closure A, B ≤ w x := by
  intro x hx
  have hne : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht : Tendsto w (𝓝[A] x) (𝓝 (w x)) :=
    (hw_cont x hx).mono_left (nhdsWithin_mono x subset_closure)
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall hB)

private lemma abs_le_of_continuousOn_closure {E : Type*} [TopologicalSpace E] {A : Set E}
    {v : E → ℝ} {M : ℝ} (hv_cont : ContinuousOn v (closure A))
    (hv_bdd : ∀ x ∈ A, |v x| ≤ M) : ∀ x ∈ closure A, |v x| ≤ M := by
  have h1 : ∀ x ∈ closure A, -M ≤ v x :=
    le_of_continuousOn_closure hv_cont fun x hx ↦ (abs_le.mp (hv_bdd x hx)).1
  have h2 : ∀ x ∈ closure A, -M ≤ -v x :=
    le_of_continuousOn_closure (B := -M) hv_cont.neg fun x hx ↦ by
      linarith [(abs_le.mp (hv_bdd x hx)).2]
  exact fun x hx ↦ abs_le.mpr ⟨h1 x hx, by linarith [h2 x hx]⟩

private lemma nonpos_of_laplacian_nonneg_bounded_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {U : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {g : E → ℝ} (hg_cont : ContinuousOn g (closure U))
    (hg_cd : ContDiffOn ℝ 2 g U)
    (hg_lap : ∀ x ∈ U, 0 ≤ Δ g x)
    (hg_fr : ∀ x ∈ frontier U, g x ≤ 0) :
    ∀ x ∈ U, g x ≤ 0 := by
  intro x hxU
  have hcomp : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hfrpos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  refine BddAbove.le_of_forall_pos_exists_add_mul_le
    (hcomp.bddAbove_image (f := fun y : E ↦ ‖y‖ ^ 2) (by fun_prop)) fun ε hε ↦ ?_
  let gε : E → ℝ := fun y ↦ g y + ε • ‖y‖ ^ 2
  have hgε_cont : ContinuousOn gε (closure U) := hg_cont.add (by fun_prop)
  obtain ⟨z, hzcl, hzmax⟩ := hcomp.exists_isMaxOn ⟨x, subset_closure hxU⟩ hgε_cont
  have hzfr : z ∈ frontier U := by
    by_contra hz_not_fr
    have hzU : z ∈ U := by
      by_contra hz_not_U
      exact hz_not_fr ⟨hzcl, by rwa [hU_open.interior_eq]⟩
    have hloc : IsLocalMax gε z :=
      Filter.eventually_of_mem (hU_open.mem_nhds hzU) fun y hy ↦
        isMaxOn_iff.mp hzmax y (subset_closure hy)
    have hgcd : ContDiffAt ℝ 2 gε z :=
      (hg_cd.contDiffAt (hU_open.mem_nhds hzU)).add ((contDiff_norm_sq ℝ).contDiffAt.const_smul ε)
    have hΔ_le : Δ gε z ≤ 0 := (laplacian_nonpos_of_isLocalMax hgcd hloc).2
    have hΔ_eq : Δ gε z = Δ g z + ε * (2 * (Module.finrank ℝ E : ℝ)) :=
      TauCeti.laplacian_add_const_smul_norm_sq ε (hg_cd.contDiffAt (hU_open.mem_nhds hzU))
    have hpos : 0 < ε * (2 * (Module.finrank ℝ E : ℝ)) := mul_pos hε (mul_pos two_pos hfrpos)
    linarith [hg_lap z hzU]
  exact ⟨z, hzcl, by simpa only [gε, smul_eq_mul] using isMaxOn_iff.mp hzmax x (subset_closure hxU),
    hg_fr z hzfr⟩

private lemma exists_mem_frontier_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∉ Ω) :
    ∃ z ∈ frontier Ω, dist x z ≤ dist x y := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_cont : Continuous γ := by fun_prop
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' Ωᶜ
  have hS_closed : IsClosed S := isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage hγ_cont)
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [γ] using hy⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀S : t₀ ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := by
    by_contra hle
    have ht₀_eq : t₀ = 0 := le_antisymm (not_lt.mp hle) ht₀S.1.1
    have : γ 0 ∉ Ω := by simpa [ht₀_eq] using ht₀S.2
    exact this (by simpa [γ] using hx)
  refine ⟨γ t₀, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro δ hδ
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
          (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by
        funext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun n : ℕ ↦ t₀ * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 t₀) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      simpa only [sub_zero, mul_one] using (tendsto_const_nhds (x := t₀)).mul hsub
    have hlim : Tendsto (fun n : ℕ ↦ γ (t₀ * (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (γ t₀)) :=
      hγ_cont.continuousAt.tendsto.comp ht
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hlim δ hδ)
    refine ⟨γ (t₀ * (1 - 1 / ((n : ℝ) + 2))), ?_, by rw [dist_comm]; exact hn n le_rfl⟩
    by_contra hnot
    have hlt : t₀ * (1 - 1 / ((n : ℝ) + 2)) < t₀ := by
      have hpos_div : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    have hmem : t₀ * (1 - 1 / ((n : ℝ) + 2)) ∈ S := by
      refine ⟨⟨?_, hlt.le.trans ht₀S.1.2⟩, hnot⟩
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact mul_nonneg ht₀_pos.le (sub_nonneg.mpr this)
    exact hlt.not_ge (csInf_le hS_bdd hmem)
  · rw [hΩ_open.interior_eq]
    exact ht₀S.2
  · rw [dist_eq_norm, dist_eq_norm]
    have hsub : x - γ t₀ = -(t₀ • (y - x)) := by dsimp only [γ]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht₀_pos.le, norm_sub_rev]
    nlinarith [ht₀S.1.2, norm_nonneg (x - y)]

private lemma exists_inward_unit_normal_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ∀ x ∈ closure Ω, 0 ≤ ⟪x - x₀, ν⟫_ℝ := by
  have hx₀_not : x₀ ∉ Ω := by
    have := hx₀.2
    rwa [hΩ_open.interior_eq] at this
  have hne : Ω.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have := hx₀.1
    simp [hemp] at this
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ_conv hΩ_open hx₀_not
  let w : E := (InnerProductSpace.toDual ℝ E).symm (-f)
  have hw_inner : ∀ x : E, ⟪x - x₀, w⟫_ℝ = f x₀ - f x := fun x ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, neg_apply, map_sub]
    ring
  have hw_pos : ∀ x ∈ Ω, 0 < ⟪x - x₀, w⟫_ℝ := fun x hx ↦ by
    rw [hw_inner]; linarith [hf x hx]
  obtain ⟨y, hy⟩ := hne
  have hw_ne : w ≠ 0 := by
    intro h0
    have := hw_pos y hy
    simp [h0] at this
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, ?_, fun x hx ↦ ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnorm_pos.ne']
  · rw [inner_smul_right]
    have hcl_nonneg : 0 ≤ ⟪x - x₀, w⟫_ℝ := by
      have hcont : ContinuousOn (fun z : E ↦ ⟪z - x₀, w⟫_ℝ) (closure Ω) := by fun_prop
      exact le_of_continuousOn_closure hcont (fun z hz ↦ (hw_pos z hz).le) x hx
    exact mul_nonneg (inv_nonneg.mpr hwnorm_pos.le) hcl_nonneg

private lemma contDiff_inner_sub_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ ν : E) :
    ContDiff ℝ 2 (fun y : E ↦ ⟪y - x₀, ν⟫_ℝ) := by
  have heq : (fun y : E ↦ ⟪y - x₀, ν⟫_ℝ) = (innerSL ℝ ν : E →L[ℝ] ℝ) ∘ (fun y : E ↦ y - x₀) := by
    funext y
    simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [heq]
  exact (innerSL ℝ ν).contDiff.comp (contDiff_id.sub contDiff_const)

private lemma hasFDerivAt_inner_sub_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x₀ ν x : E) :
    HasFDerivAt (fun y : E ↦ ⟪y - x₀, ν⟫_ℝ) (InnerProductSpace.toDual ℝ E ν) x := by
  have h1 : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have h2 : HasFDerivAt (fun y : E ↦ ⟪y, ν⟫_ℝ) (InnerProductSpace.toDual ℝ E ν) (x - x₀) := by
    have heq : (fun y : E ↦ ⟪y, ν⟫_ℝ) = fun y ↦ InnerProductSpace.toDual ℝ E ν y := by
      funext y
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E ν).hasFDerivAt
  have hcomp := h2.comp x h1
  simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using hcomp

private lemma laplacian_inner_sub_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x₀ ν x : E) :
    Δ (fun y : E ↦ ⟪y - x₀, ν⟫_ℝ) x = 0 := by
  have hfd : fderiv ℝ (fun y : E ↦ ⟪y - x₀, ν⟫_ℝ) =
      fun _ ↦ (InnerProductSpace.toDual ℝ E ν : E →L[ℝ] ℝ) := by
    funext y
    exact (hasFDerivAt_inner_sub_const x₀ ν y).fderiv
  rw [TauCeti.laplacian_eq_traceL, hfd, fderiv_const_apply, map_zero]

private lemma gradient_inner_sub_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x₀ ν x : E) :
    gradient (fun y : E ↦ ⟪y - x₀, ν⟫_ℝ) x = ν := by
  rw [gradient, (hasFDerivAt_inner_sub_const x₀ ν x).fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma abs_le_linear_dist_frontier_of_convex {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hv_cont : ContinuousOn v (closure Ω))
    (hv_fr : ∀ x ∈ frontier Ω, v x = 0)
    (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M)
    (hv_lap : ∀ x ∈ Ω, |Δ v x| ≤ γ)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ frontier Ω) :
    ∀ x ∈ Ω ∩ ball x₀ 2,
      |v x| ≤ (((m + 1 : ℝ) + 1 / 2) * M + 2 * γ) * dist x x₀ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨ν, hν_norm, hν_pos⟩ := exists_inward_unit_normal_of_convex hΩ_open hΩ_conv hx₀
  let A_b : ℝ := (γ + (m + 1 : ℝ) * M / 2) / 2
  have hAb_nn : 0 ≤ A_b := by positivity
  let t : E → ℝ := fun x ↦ ⟪x - x₀, ν⟫_ℝ
  let F : ℝ → ℝ := fun s ↦ A_b * (4 * s - s ^ 2)
  let B : E → ℝ := fun x ↦ (M / 4) * ‖x - x₀‖ ^ 2 + F (t x)
  have ht_cd : ContDiff ℝ 2 t := contDiff_inner_sub_const x₀ ν
  have hF_cd : ContDiff ℝ 2 F := by fun_prop
  have hB_cd : ContDiff ℝ 2 B :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).add
      (hF_cd.comp ht_cd)
  have hΔB : ∀ x : E, Δ B x = -γ := fun x ↦ by
    let g₁ : E → ℝ := fun y ↦ (M / 4) * ‖y - x₀‖ ^ 2
    let g₂ : E → ℝ := F ∘ t
    have h1 : ContDiffAt ℝ 2 g₁ x :=
      contDiffAt_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
    have h2 : ContDiffAt ℝ 2 g₂ x := (hF_cd.comp ht_cd).contDiffAt
    have hB_eq : B = g₁ + g₂ := rfl
    have hadd : Δ B x = Δ g₁ x + Δ g₂ x := by
      rw [hB_eq]; exact h1.laplacian_add h2
    have hΔ1 : Δ g₁ x = (m + 1 : ℝ) * M / 2 := by
      have hg₁_smul : g₁ = (M / 4) • (fun y : E ↦ ‖y - x₀‖ ^ 2) := rfl
      have hsm : Δ g₁ x = (M / 4) • Δ (fun y : E ↦ ‖y - x₀‖ ^ 2) x := by
        rw [hg₁_smul]
        exact laplacian_smul (M / 4)
          ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
      have hshift : Δ (fun y : E ↦ ‖y - x₀‖ ^ 2) x = Δ (fun y : E ↦ ‖y‖ ^ 2) (x - x₀) := by
        have heq : (fun y : E ↦ ‖y - x₀‖ ^ 2) = fun y ↦ (fun z : E ↦ ‖z‖ ^ 2) (y + -x₀) := by
          funext y; simp [sub_eq_add_neg]
        rw [heq, congrFun (TauCeti.laplacian_comp_add_right (fun z : E ↦ ‖z‖ ^ 2) (-x₀)) x,
          sub_eq_add_neg]
      simp only [smul_eq_mul] at hsm
      rw [hsm, hshift, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
      push_cast
      ring
    have hF_dd : ∀ s : ℝ, deriv (deriv F) s = -2 * A_b := fun s ↦ by
      have hd1 : deriv F = fun r ↦ A_b * (4 - 2 * r) := by
        funext r
        have h : HasDerivAt F (A_b * (4 - 2 * r)) r := by
          have h1 := ((hasDerivAt_id' r).const_mul 4).sub (hasDerivAt_pow 2 r)
          simpa [F] using h1.const_mul A_b
        exact h.deriv
      rw [hd1]
      have h2 : HasDerivAt (fun r : ℝ ↦ A_b * (4 - 2 * r)) (-2 * A_b) s := by
        have h := (hasDerivAt_const s (4 : ℝ)).sub ((hasDerivAt_id' s).const_mul 2)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h.const_mul A_b
      exact h2.deriv
    have hΔ2 : Δ g₂ x = -2 * A_b := by
      dsimp only [g₂]
      rw [hF_cd.contDiffAt.laplacian_comp ht_cd.contDiffAt, hF_dd (t x),
        gradient_inner_sub_const x₀ ν x, hν_norm, one_pow, mul_one,
        laplacian_inner_sub_const x₀ ν x, mul_zero, add_zero]
    rw [hadd, hΔ1, hΔ2]
    dsimp only [A_b]
    ring
  -- Weak maximum principle for `v - B` and `-v - B` on `U := Ω ∩ ball x₀ 2`.
  let U : Set E := Ω ∩ ball x₀ 2
  have hU_open : IsOpen U := hΩ_open.inter isOpen_ball
  have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset Set.inter_subset_right
  have hclU_sub : closure U ⊆ closure Ω ∩ closedBall x₀ 2 := fun x hx ↦ by
    have hcl_ball : closure U ⊆ closedBall x₀ 2 :=
      (closure_mono (Set.inter_subset_right.trans ball_subset_closedBall)).trans_eq
        isClosed_closedBall.closure_eq
    exact ⟨closure_mono Set.inter_subset_left hx, hcl_ball hx⟩
  have hv_bdd_cl : ∀ x ∈ closure Ω, |v x| ≤ M := abs_le_of_continuousOn_closure hv_cont hv_bdd
  have ht_bounds : ∀ x ∈ closure U, 0 ≤ t x ∧ t x ≤ ‖x - x₀‖ := fun x hx ↦ by
    have hxcl := hclU_sub hx
    refine ⟨hν_pos x hxcl.1, ?_⟩
    have hcs := real_inner_le_norm (x - x₀) ν
    rwa [hν_norm, mul_one] at hcs
  have hF_nn : ∀ x ∈ closure U, 0 ≤ F (t x) := fun x hx ↦ by
    have ⟨ht0, htle⟩ := ht_bounds x hx
    have hnorm2 : ‖x - x₀‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using (hclU_sub hx).2
    dsimp only [F]
    exact mul_nonneg hAb_nn (by nlinarith)
  have hB_fr_bound : ∀ x ∈ frontier U, |v x| ≤ B x := fun x hx ↦ by
    have hxcl := hclU_sub hx.1
    have hx_notU : x ∉ U := by
      have := hx.2
      rwa [hU_open.interior_eq] at this
    by_cases hxΩ : x ∈ Ω
    · have hx_not_ball : x ∉ ball x₀ 2 := fun hb ↦ hx_notU ⟨hxΩ, hb⟩
      have hnorm_eq : ‖x - x₀‖ = 2 := by
        have hle : ‖x - x₀‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hxcl.2
        have hge : 2 ≤ ‖x - x₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hx_not_ball
        linarith
      have hB_ge : M ≤ B x := by
        dsimp only [B]
        rw [hnorm_eq]
        linarith [hF_nn x hx.1]
      exact (hv_bdd_cl x hxcl.1).trans hB_ge
    · have hx_frΩ : x ∈ frontier Ω := ⟨hxcl.1, by rwa [hΩ_open.interior_eq]⟩
      rw [hv_fr x hx_frΩ, abs_zero]
      dsimp only [B]
      have h1 : 0 ≤ (M / 4) * ‖x - x₀‖ ^ 2 := by positivity
      linarith [hF_nn x hx.1]
  have hsub_le : ∀ x ∈ U, (v - B) x ≤ 0 :=
    nonpos_of_laplacian_nonneg_bounded_isOpen (g := v - B) hU_open hU_bdd
      ((hv_cont.mono (hclU_sub.trans Set.inter_subset_left)).sub hB_cd.continuous.continuousOn)
      ((hv_cd.mono Set.inter_subset_left).sub hB_cd.contDiffOn)
      (fun x hx ↦ by
        rw [(hv_cd.contDiffAt (hΩ_open.mem_nhds hx.1)).laplacian_sub hB_cd.contDiffAt, hΔB x]
        linarith [(abs_le.mp (hv_lap x hx.1)).1])
      (fun x hx ↦ by
        change v x - B x ≤ 0
        linarith [(abs_le.mp (hB_fr_bound x hx)).2])
  have hneg_sub_le : ∀ x ∈ U, (-v - B) x ≤ 0 :=
    nonpos_of_laplacian_nonneg_bounded_isOpen (g := -v - B) hU_open hU_bdd
      ((hv_cont.mono (hclU_sub.trans Set.inter_subset_left)).neg.sub hB_cd.continuous.continuousOn)
      ((hv_cd.mono Set.inter_subset_left).neg.sub hB_cd.contDiffOn)
      (fun x hx ↦ by
        have hneg_eq : Δ (-v - B) x = Δ (-v) x - Δ B x :=
          (hv_cd.contDiffAt (hΩ_open.mem_nhds hx.1)).neg.laplacian_sub hB_cd.contDiffAt
        rw [hneg_eq, congrFun (laplacian_neg (f := v)) x, Pi.neg_apply, hΔB x]
        linarith [(abs_le.mp (hv_lap x hx.1)).2])
      (fun x hx ↦ by
        change -v x - B x ≤ 0
        linarith [(abs_le.mp (hB_fr_bound x hx)).1])
  intro x hxU
  have h1_le : v x - B x ≤ 0 := hsub_le x hxU
  have h2_le : -v x - B x ≤ 0 := hneg_sub_le x hxU
  have hv_le_B : |v x| ≤ B x := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm2 : ‖x - x₀‖ ≤ 2 := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hxU.2).le
  have ⟨ht0, htle⟩ := ht_bounds x (subset_closure hxU)
  have hB_lin : B x ≤ (((m + 1 : ℝ) + 1 / 2) * M + 2 * γ) * dist x x₀ := by
    rw [dist_eq_norm]
    have hsq2 : ‖x - x₀‖ ^ 2 ≤ 2 * ‖x - x₀‖ := by nlinarith [norm_nonneg (x - x₀)]
    have h1 : (M / 4) * ‖x - x₀‖ ^ 2 ≤ (M / 2) * ‖x - x₀‖ := by nlinarith
    have h2 : F (t x) ≤ 4 * A_b * ‖x - x₀‖ := by
      dsimp only [F]
      have : 0 ≤ (t x) ^ 2 := sq_nonneg _
      nlinarith
    have hcoef : M / 2 + 4 * A_b = ((m + 1 : ℝ) + 1 / 2) * M + 2 * γ := by
      dsimp only [A_b]; ring
    dsimp only [B]
    nlinarith
  exact hv_le_B.trans hB_lin

private lemma lipschitzWith_indicator_of_zero_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} (hΩ_open : IsOpen Ω) {v : E → ℝ} {K : ℝ≥0}
    (hv_lip : LipschitzOnWith K v (closure Ω)) (hv_fr : ∀ x ∈ frontier Ω, v x = 0) :
    LipschitzWith K (Ω.indicator v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    exact hv_lip.dist_le_mul x (subset_closure hx) y (subset_closure hy)
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hy]
    obtain ⟨z, hz_fr, hxz⟩ := exists_mem_frontier_dist_le hΩ_open hx hy
    rw [← hv_fr z hz_fr]
    exact (hv_lip.dist_le_mul x (subset_closure hx) z hz_fr.1).trans
      (mul_le_mul_of_nonneg_left hxz K.2)
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hy]
    obtain ⟨z, hz_fr, hyz⟩ := exists_mem_frontier_dist_le hΩ_open hy hx
    rw [dist_comm, ← hv_fr z hz_fr]
    have hyz' : dist y z ≤ dist x y := by rwa [dist_comm x y]
    exact (hv_lip.dist_le_mul y (subset_closure hy) z hz_fr.1).trans
      (mul_le_mul_of_nonneg_left hyz' K.2)
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, dist_self]
    positivity

private lemma holderOnWith_of_lipschitzOnWith_and_abs_le {E : Type*} [PseudoMetricSpace E]
    {s : Set E} {v : E → ℝ} {K M : ℝ} {α : ℝ≥0}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hα1 : α ≤ 1)
    (hlip : LipschitzOnWith K.toNNReal v s) (hbdd : ∀ x ∈ s, |v x| ≤ M) :
    HolderOnWith (K + 2 * M).toNNReal α v s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y)) (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  by_cases hd : dist x y ≤ 1
  · have h1 := hlip.dist_le_mul x hx y hy
    rw [Real.coe_toNNReal _ hK] at h1
    have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
      · rw [← hd0]; exact Real.rpow_nonneg le_rfl _
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hdpos hd (NNReal.coe_le_one.mpr hα1)
    calc dist (v x) (v y) ≤ K * dist x y := h1
      _ ≤ K * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow hK
      _ ≤ (K + 2 * M) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
  · have hd1 : 1 ≤ dist x y := (not_le.mp hd).le
    have hpow : (1 : ℝ) ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hd1 α.2
    have hdist : dist (v x) (v y) ≤ 2 * M := by
      rw [Real.dist_eq]
      linarith [abs_sub (v x) (v y), hbdd x hx, hbdd y hy]
    calc dist (v x) (v y) ≤ 2 * M := hdist
      _ = (2 * M) * 1 := (mul_one _).symm
      _ ≤ (2 * M) * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (K + 2 * M) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)

/-- **Global Lipschitz regularity up to the boundary on open convex domains**.
For every dimension $m \in \mathbb{N}$, there exists $C > 0$ depending only on $m$ such that for
every open convex set $\Omega \subseteq \mathbb{R}^{m+1}$ (bounded or unbounded), every
$M, \gamma \ge 0$, and every $v \in C^2(\Omega) \cap C^0(\overline{\Omega})$ vanishing on
$\partial\Omega$ with $|v| \le M$ and $|\Delta v| \le \gamma$ on $\Omega$:
1. $\|Dv(x)\| \le C (M + \gamma)$ for every $x \in \Omega$,
2. $v$ is $C (M + \gamma)$-Lipschitz on $\overline{\Omega}$, and
3. the zero extension $\mathbf{1}_\Omega v$ is globally $C (M + \gamma)$-Lipschitz on
   $\mathbb{R}^{m+1}$. -/
theorem exists_lipschitz_bound_convex_dirichlet (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        IsOpen Ω → Convex ℝ Ω →
        ∀ (M γ : ℝ), 0 ≤ M → 0 ≤ γ →
          ∀ v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
            ContDiffOn ℝ 2 v Ω →
            ContinuousOn v (closure Ω) →
            (∀ x ∈ frontier Ω, v x = 0) →
            (∀ x ∈ Ω, |v x| ≤ M) →
            (∀ x ∈ Ω, |Δ v x| ≤ γ) →
            (∀ x ∈ Ω, ‖fderiv ℝ v x‖ ≤ C * (M + γ)) ∧
            LipschitzOnWith (C * (M + γ)).toNNReal v (closure Ω) ∧
            LipschitzWith (C * (M + γ)).toNNReal (Ω.indicator v) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨C₀, hC₀_pos, hball_est⟩ := exists_norm_fderiv_le_of_laplacian_bound_ball m
  let C_dim : ℝ := C₀ * (3 * (m + 3 : ℝ) + 1)
  have hC_pos : 0 < C_dim := by positivity
  refine ⟨C_dim, hC_pos, fun Ω hΩ_open hΩ_conv M γ hM hγ v hv_cd hv_cont hv_fr hv_bdd hv_lap ↦ ?_⟩
  let L_b : ℝ := ((m + 1 : ℝ) + 1 / 2) * M + 2 * γ
  have hLb_nn : 0 ≤ L_b := by positivity
  have hLb_le : L_b ≤ (m + 3 : ℝ) * (M + γ) := by
    dsimp only [L_b]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hgrad : ∀ x ∈ Ω, ‖fderiv ℝ v x‖ ≤ C_dim * (M + γ) := by
    intro x hxΩ
    by_cases hball : ball x 1 ⊆ Ω
    · have h1 := hball_est x M γ hM hγ v (hv_cd.mono hball)
        (fun y hy ↦ hv_bdd y (hball hy)) (fun y hy ↦ hv_lap y (hball hy))
      have hC0_le : C₀ ≤ C_dim := by
        dsimp only [C_dim]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hC0_le (by positivity))
    · rw [Set.not_subset] at hball
      obtain ⟨y, hy_ball, hy_not⟩ := hball
      obtain ⟨z₁, hz₁_fr, hxz₁⟩ := exists_mem_frontier_dist_le hΩ_open hxΩ hy_not
      have hxz₁_lt : dist x z₁ < 1 := hxz₁.trans_lt (by simpa [mem_ball, dist_comm] using hy_ball)
      let K : Set E := frontier Ω ∩ closedBall x 1
      have hK_comp : IsCompact K :=
        (isCompact_closedBall x 1).of_isClosed_subset
          (isClosed_frontier.inter isClosed_closedBall) Set.inter_subset_right
      have hz₁K : z₁ ∈ K := ⟨hz₁_fr, by rw [mem_closedBall, dist_comm]; exact hxz₁_lt.le⟩
      obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
        hK_comp.exists_isMinOn ⟨z₁, hz₁K⟩ (continuous_const.dist continuous_id).continuousOn
      let d : ℝ := dist x x₀
      have hx₀_not : x₀ ∉ Ω := by
        have := hx₀K.1.2
        rwa [hΩ_open.interior_eq] at this
      have hd_pos : 0 < d := dist_pos.mpr fun h ↦ hx₀_not (h ▸ hxΩ)
      have hd_lt : d < 1 := (isMinOn_iff.mp hx₀_min z₁ hz₁K).trans_lt hxz₁_lt
      have hball_d : ball x d ⊆ Ω := by
        intro z hz
        by_contra hz_not
        obtain ⟨z₀, hz₀_fr, hxz₀⟩ := exists_mem_frontier_dist_le hΩ_open hxΩ hz_not
        have hxz₀_lt : dist x z₀ < d := hxz₀.trans_lt (by simpa [mem_ball, dist_comm] using hz)
        have hz₀K : z₀ ∈ K :=
          ⟨hz₀_fr, by rw [mem_closedBall, dist_comm]; exact (hxz₀_lt.trans hd_lt).le⟩
        exact hxz₀_lt.not_ge (isMinOn_iff.mp hx₀_min z₀ hz₀K)
      let r : ℝ := d / 2
      have hr_pos : 0 < r := half_pos hd_pos
      have hr_lt : r < 1 := by dsimp only [r]; linarith
      let u : E → ℝ := fun z ↦ v (x + r • z)
      have hmap_Ω : Set.MapsTo (fun z : E ↦ x + r • z) (ball 0 1) Ω := fun z hz ↦ by
        refine hball_d ?_
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le]
        have hz1 : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
        dsimp only [r] at *
        nlinarith
      have hmap_ball2 : Set.MapsTo (fun z : E ↦ x + r • z) (ball 0 1) (ball x₀ 2) := fun z hz ↦ by
        rw [mem_ball]
        have hz1 : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
        have hd1 : dist (x + r • z) x < r := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le]
          nlinarith
        have htri := dist_triangle (x + r • z) x x₀
        change dist (x + r • z) x₀ ≤ dist (x + r • z) x + d at htri
        dsimp only [r] at *
        linarith
      have haff_cd : ContDiff ℝ 2 (fun z : E ↦ x + r • z) :=
        contDiff_const.add (contDiff_id.const_smul r)
      have hu_cd : ContDiffOn ℝ 2 u (ball 0 1) := hv_cd.comp haff_cd.contDiffOn hmap_Ω
      have hbar := abs_le_linear_dist_frontier_of_convex hΩ_open hΩ_conv hM hγ hv_cd hv_cont
        hv_fr hv_bdd hv_lap hx₀K.1
      have hu_bdd : ∀ z ∈ ball (0 : E) 1, |u z| ≤ 3 * L_b * r := fun z hz ↦ by
        have h1 := hbar (x + r • z) ⟨hmap_Ω hz, hmap_ball2 hz⟩
        have hz1 : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
        have hdist_le : dist (x + r • z) x₀ ≤ 3 * r := by
          have hd1 : dist (x + r • z) x ≤ r := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le]
            nlinarith
          have htri := dist_triangle (x + r • z) x x₀
          change dist (x + r • z) x₀ ≤ dist (x + r • z) x + d at htri
          dsimp only [r] at *
          linarith
        calc |u z| ≤ L_b * dist (x + r • z) x₀ := h1
          _ ≤ L_b * (3 * r) := mul_le_mul_of_nonneg_left hdist_le hLb_nn
          _ = 3 * L_b * r := by ring
      have hu_lap : ∀ z ∈ ball (0 : E) 1, |Δ u z| ≤ r * γ := fun z hz ↦ by
        have hu_eq : u = fun w ↦ (fun y ↦ v (y + x)) (r • w) := by
          funext w; dsimp only [u]; rw [add_comm]
        have hΔu : Δ u z = r ^ 2 * Δ v (x + r • z) := by
          rw [hu_eq, congrFun (TauCeti.laplacian_comp_smul_right r (fun y ↦ v (y + x))) z,
            congrFun (TauCeti.laplacian_comp_add_right v x) (r • z), smul_eq_mul, add_comm (r • z)]
        rw [hΔu, abs_mul, abs_of_nonneg (sq_nonneg r)]
        have hr2 : r ^ 2 ≤ r := by nlinarith
        calc r ^ 2 * |Δ v (x + r • z)| ≤ r ^ 2 * γ :=
              mul_le_mul_of_nonneg_left (hv_lap _ (hmap_Ω hz)) (sq_nonneg r)
          _ ≤ r * γ := mul_le_mul_of_nonneg_right hr2 hγ
      have hest := hball_est 0 (3 * L_b * r) (r * γ) (by positivity) (by positivity) u
        hu_cd hu_bdd hu_lap
      have hfdu : fderiv ℝ u 0 = r • fderiv ℝ v x := by
        have hv_at : DifferentiableAt ℝ v x :=
          (hv_cd.contDiffAt (hΩ_open.mem_nhds hxΩ)).differentiableAt (by norm_num)
        have haff : HasFDerivAt (fun z : E ↦ x + r • z) (r • ContinuousLinearMap.id ℝ E) 0 := by
          simpa using ((hasFDerivAt_id (0 : E)).const_smul r).const_add x
        have hv_at0 : HasFDerivAt v (fderiv ℝ v x) (x + r • (0 : E)) := by
          simpa only [smul_zero, add_zero] using hv_at.hasFDerivAt
        have hcomp := hv_at0.comp 0 haff
        rw [show u = v ∘ fun z ↦ x + r • z from rfl, hcomp.fderiv]
        ext w
        simp
      rw [hfdu, norm_smul, Real.norm_of_nonneg hr_pos.le] at hest
      have hcancel : ‖fderiv ℝ v x‖ ≤ C₀ * (3 * L_b + γ) := by
        have hrhs : C₀ * (3 * L_b * r + r * γ) = r * (C₀ * (3 * L_b + γ)) := by ring
        rw [hrhs] at hest
        exact le_of_mul_le_mul_left hest hr_pos
      have hfinal : C₀ * (3 * L_b + γ) ≤ C_dim * (M + γ) := by
        dsimp only [C_dim]
        nlinarith
      exact hcancel.trans hfinal
  have hlip_Ω : LipschitzOnWith (C_dim * (M + γ)).toNNReal v Ω :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hv_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt (by norm_num))
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
        exact hgrad x hx)
      hΩ_conv
  have hlip_cl : LipschitzOnWith (C_dim * (M + γ)).toNNReal v (closure Ω) :=
    hlip_Ω.closure hv_cont
  exact ⟨hgrad, hlip_cl, lipschitzWith_indicator_of_zero_frontier hΩ_open hlip_cl hv_fr⟩

/-- **Global $C^\alpha$ Hölder regularity up to the boundary on open convex domains**.
For every dimension $m \in \mathbb{N}$, there exists $C > 0$ depending only on $m$ such that for
every Hölder exponent $\alpha \in [0, 1]$, every open convex set
$\Omega \subseteq \mathbb{R}^{m+1}$ (bounded or unbounded), every $M, \gamma \ge 0$, and every
$v \in C^2(\Omega) \cap C^0(\overline{\Omega})$ vanishing on $\partial\Omega$ with $|v| \le M$
and $|\Delta v| \le \gamma$ on $\Omega$, both $v$ on $\overline{\Omega}$ and its zero extension
$\mathbf{1}_\Omega v$ on $\mathbb{R}^{m+1}$ are $\alpha$-Hölder with constant $C (M + \gamma)$. -/
theorem exists_holder_bound_convex_dirichlet (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : ℝ≥0}, α ≤ 1 →
        ∀ (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          IsOpen Ω → Convex ℝ Ω →
          ∀ (M γ : ℝ), 0 ≤ M → 0 ≤ γ →
            ∀ v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
              ContDiffOn ℝ 2 v Ω →
              ContinuousOn v (closure Ω) →
              (∀ x ∈ frontier Ω, v x = 0) →
              (∀ x ∈ Ω, |v x| ≤ M) →
              (∀ x ∈ Ω, |Δ v x| ≤ γ) →
              HolderOnWith (C * (M + γ)).toNNReal α v (closure Ω) ∧
              HolderWith (C * (M + γ)).toNNReal α (Ω.indicator v) := by
  obtain ⟨C_lip, hClip_pos, hlip⟩ := exists_lipschitz_bound_convex_dirichlet m
  refine ⟨C_lip + 2, by positivity,
    fun {α} hα1 Ω hΩ_open hΩ_conv M γ hM hγ v hv_cd hv_cont hv_fr hv_bdd hv_lap ↦ ?_⟩
  obtain ⟨-, hlip_cl, hlip_ind⟩ :=
    hlip Ω hΩ_open hΩ_conv M γ hM hγ v hv_cd hv_cont hv_fr hv_bdd hv_lap
  have hv_cl_bdd : ∀ x ∈ closure Ω, |v x| ≤ M := abs_le_of_continuousOn_closure hv_cont hv_bdd
  have hind_bdd : ∀ x, |Ω.indicator v x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]; exact hv_bdd x hx
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact hM
  have hconst_le : (C_lip * (M + γ) + 2 * M).toNNReal ≤ ((C_lip + 2) * (M + γ)).toNNReal :=
    Real.toNNReal_le_toNNReal (by nlinarith)
  refine ⟨(holderOnWith_of_lipschitzOnWith_and_abs_le (by positivity) hM hα1 hlip_cl
      hv_cl_bdd).mono_const hconst_le, ?_⟩
  rw [← holderOnWith_univ]
  exact (holderOnWith_of_lipschitzOnWith_and_abs_le (by positivity) hM hα1
    (lipschitzOnWith_univ.mpr hlip_ind) fun x _ ↦ hind_bdd x).mono_const hconst_le

end ConvexDirichletRegularity

/-! ### 3. Nontrivial Euclidean ball example -/

section Examples

/- On $B_1(0) \subseteq \mathbb{R}^{m+1}$, the radial quadratic function $v(x) = 1 - \|x\|^2$
witnesses the hypotheses of `hasExteriorMeasureDensity_convex`,
`exists_lipschitz_bound_convex_dirichlet`, and `exists_holder_bound_convex_dirichlet`. -/
example (m : ℕ) :
    let Ω : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 1
    let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    IsOpen Ω ∧
    Convex ℝ Ω ∧
    HasExteriorMeasureDensity volume Ω (1 / 2) 1 ∧
    ContDiffOn ℝ 2 v Ω ∧
    ContinuousOn v (closure Ω) ∧
    (∀ x ∈ frontier Ω, v x = 0) ∧
    (∀ x ∈ Ω, |v x| ≤ 1) ∧
    (∀ x ∈ Ω, |Δ v x| ≤ 2 * (m + 1 : ℝ)) ∧
    v 0 = 1 := by
  intro Ω v
  have hv_cd : ContDiff ℝ 2 v := contDiff_const.sub (contDiff_norm_sq ℝ)
  refine ⟨isOpen_ball, convex_ball 0 1,
    hasExteriorMeasureDensity_convex isOpen_ball (convex_ball 0 1) zero_lt_one,
    hv_cd.contDiffOn, hv_cd.continuous.continuousOn, ?_, ?_, ?_, by simp [v]⟩
  · intro x hx
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin (m + 1))) one_ne_zero, mem_sphere_zero_iff_norm]
      at hx
    simp [v, hx]
  · intro x hx
    rw [mem_ball_zero_iff] at hx
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [abs_of_nonneg (by dsimp only [v]; linarith)]
    dsimp only [v]
    linarith [sq_nonneg ‖x‖]
  · intro x _
    have hΔ : Δ v x = -(2 * (m + 1 : ℝ)) := by
      have h1 : Δ v x = Δ (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x -
          Δ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖ ^ 2) x :=
        contDiffAt_const.laplacian_sub (contDiff_norm_sq ℝ).contDiffAt
      have hconst : Δ (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x = 0 := by
        rw [TauCeti.laplacian_eq_traceL]
        simp
      rw [h1, hconst, zero_sub, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
      push_cast
      ring
    rw [hΔ, abs_neg, abs_of_nonneg (by positivity)]

end Examples

end PaperLib.PDE
