module

public import PaperLib.Analysis.BoundaryGreen.DirichletGreenRepresentation

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import PaperLib.Analysis.EllipticPDE.DomainGeometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Comparison Principle for the Dirichlet Green Operator

This module establishes the one-sided comparison principle for the Dirichlet Green potential
operator $\mathcal{G}_\Omega$ on bounded $C^2$ domains $\Omega \subset \mathbb{R}^N$ ($N \ge 1$):
if $u \in C^2(\Omega) \cap C(\overline{\Omega})$ satisfies $u \le 0$ on $\partial\Omega$ and
$-\Delta u \le f$ on $\Omega$ with $y \mapsto G_\Omega(x, y) f(y) \in L^1(\Omega)$, then
$u(x) \le \mathcal{G}_\Omega f(x)$ on $\overline{\Omega}$, together with the dual supersolution
inequality.

## Main declarations

* `TauCeti.PDE.le_dirichletGreenOp_of_sub_laplacian`: subsolution comparison
  $u(x) \le \mathcal{G}_\Omega f(x)$ on $\overline{\Omega}$ when $u \le 0$ on $\partial\Omega$ and
  $-\Delta u \le f$ on $\Omega$.
* `TauCeti.PDE.dirichletGreenOp_le_of_super_laplacian`: dual supersolution inequality
  $\mathcal{G}_\Omega f(x) \le u(x)$ on $\overline{\Omega}$ when $u \ge 0$ on $\partial\Omega$ and
  $f \le -\Delta u$ on $\Omega$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open PaperLib.PDE
open scoped ContDiff Convolution ENNReal Gradient Interval NNReal RealInnerProductSpace

private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma continuousOn_laplacian_of_contDiffOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (Δ u) Ω := by
  intro z hz
  obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_tsupp⟩ :=
    (isCompact_singleton (x := z)).exists_contDiff_cutoff hΩ (singleton_subset_iff.mpr hz)
  have h_ext : ContDiff ℝ 2 (fun y ↦ u y * ψ y) :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hu
      (hψ_cd.of_le (by simp)).contDiffOn hΩ hψ_tsupp
  have hev : Δ (fun y ↦ u y * ψ y) =ᶠ[𝓝 z] Δ u := by
    have hψ1 : ∀ᶠ y in 𝓝 z, ψ =ᶠ[𝓝 y] 1 :=
      eventually_eventually_nhds.mpr (mem_interior_iff_mem_nhds.mp (hψ_one (mem_singleton z)))
    filter_upwards [hψ1] with y hy
    have hu_eq : (fun w ↦ u w * ψ w) =ᶠ[𝓝 y] u := by
      filter_upwards [hy] with w hw; simp [hw]
    exact (laplacian_congr_nhds hu_eq).self_of_nhds
  exact (h_ext.continuous_laplacian.continuousAt.congr_of_eventuallyEq hev.symm).continuousWithinAt

private noncomputable def smoothPosPart (η t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / η)

private lemma smoothPosPart_hasDerivAt {η : ℝ} (t : ℝ) :
    HasDerivAt (smoothPosPart η) (Real.smoothTransition (t / η)) t := by
  have hcont : Continuous (fun s : ℝ ↦ Real.smoothTransition (s / η)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const η)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

private lemma smoothPosPart_contDiff {η : ℝ} : ContDiff ℝ 2 (smoothPosPart η) := by
  have hd_cd : ContDiff ℝ 1 (fun t : ℝ ↦ Real.smoothTransition (t / η)) :=
    (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.div_const η)
  have hd_eq : deriv (smoothPosPart η) = fun t : ℝ ↦ Real.smoothTransition (t / η) :=
    funext fun t ↦ (smoothPosPart_hasDerivAt t).deriv
  have h12 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h12, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (smoothPosPart_hasDerivAt t).differentiableAt, ?_, ?_⟩
  · simp
  · rw [hd_eq]; exact hd_cd

private lemma smoothPosPart_deriv_bounds {η : ℝ} (hη : 0 < η) (t : ℝ) :
    0 ≤ deriv (smoothPosPart η) t ∧ deriv (smoothPosPart η) t ≤ 1 ∧
      0 ≤ deriv (deriv (smoothPosPart η)) t := by
  have hd_eq : deriv (smoothPosPart η) = fun s : ℝ ↦ Real.smoothTransition (s / η) :=
    funext fun s ↦ (smoothPosPart_hasDerivAt s).deriv
  rw [hd_eq]
  refine ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, ?_⟩
  have hmono : Monotone (fun s : ℝ ↦ Real.smoothTransition (s / η)) :=
    fun a b hab ↦ Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hη.le)
  exact hmono.deriv_nonneg

private lemma smoothPosPart_eq_zero_of_nonpos {η t : ℝ} (hη : 0 < η) (ht : t ≤ 0) :
    smoothPosPart η t = 0 := by
  rw [smoothPosPart, intervalIntegral.integral_symm]
  have hzero : ∫ s in t..(0 : ℝ), Real.smoothTransition (s / η) =
      ∫ _ in t..(0 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.2 hη.le)
  rw [hzero, intervalIntegral.integral_zero, neg_zero]

private lemma smoothPosPart_bounds {η : ℝ} (hη : 0 < η) (t : ℝ) :
    0 ≤ smoothPosPart η t ∧ max t 0 - η ≤ smoothPosPart η t ∧ smoothPosPart η t ≤ max t 0 := by
  have hcont : Continuous (fun s : ℝ ↦ Real.smoothTransition (s / η)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const η)
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothPosPart_eq_zero_of_nonpos hη ht, max_eq_right ht]
    exact ⟨le_rfl, by linarith, le_rfl⟩
  · rw [max_eq_left ht.le]
    have hnn : 0 ≤ smoothPosPart η t :=
      intervalIntegral.integral_nonneg ht.le fun s _ ↦ Real.smoothTransition.nonneg _
    have hle : smoothPosPart η t ≤ t := by
      calc smoothPosPart η t ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
            intervalIntegral.integral_mono_on ht.le (hcont.intervalIntegrable 0 t)
              intervalIntegrable_const fun s _ ↦ Real.smoothTransition.le_one _
        _ = t := by simp
    refine ⟨hnn, ?_, hle⟩
    rcases le_or_gt t η with htη | htη
    · linarith
    · have hsplit : smoothPosPart η t =
          (∫ s in (0 : ℝ)..η, Real.smoothTransition (s / η)) +
            ∫ s in η..t, Real.smoothTransition (s / η) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 η) (hcont.intervalIntegrable η t)).symm
      have h1 : 0 ≤ ∫ s in (0 : ℝ)..η, Real.smoothTransition (s / η) :=
        intervalIntegral.integral_nonneg hη.le fun s _ ↦ Real.smoothTransition.nonneg _
      have h2 : ∫ s in η..t, Real.smoothTransition (s / η) = t - η := by
        have hcongr : ∫ s in η..t, Real.smoothTransition (s / η) = ∫ _ in η..t, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le htη.le] at hs
          exact Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr hs.1)
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith

private lemma exists_poisson_sol_of_contDiff_hasCompactSupport {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_cpt : HasCompactSupport ψ) :
    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn w (closure Ω) ∧ ContDiffOn ℝ 2 w Ω ∧
      (∀ z ∈ frontier Ω, w z = 0) ∧ (∀ y ∈ Ω, -Δ w y = ψ y) ∧
      (∀ x ∈ closure Ω, w x = dirichletGreenOp N Ω ψ x) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let N_ψ : EuclideanSpace ℝ (Fin N) → ℝ :=
    (fundamentalSolution N) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hN_cd : ContDiff ℝ 2 N_ψ :=
    hψ_cpt.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (locallyIntegrable_fundamentalSolution hN) hψ_cd
  have hN_lap : Δ N_ψ = -ψ :=
    TauCeti.laplacian_convolution_eq_neg_of_integral_laplacian_mul
      (locallyIntegrable_fundamentalSolution hN)
      (fun φ hφ_cd hφ_cpt x ↦ by
        have h1 := integral_fundamentalSolution_sub_mul_neg_laplacian hN x hφ_cd hφ_cpt
        have h2 : (fun y ↦ Δ φ y * fundamentalSolution N (x - y)) =
            fun y ↦ -(fundamentalSolution N (x - y) * (-Δ φ y)) := by
          funext y; simp; ring
        have h3 : ∫ y, -(fundamentalSolution N (x - y) * (-Δ φ y)) =
            -∫ y, fundamentalSolution N (x - y) * (-Δ φ y) :=
          integral_neg (fun y ↦ fundamentalSolution N (x - y) * (-Δ φ y))
        rw [h2, h3, h1])
      hψ_cd hψ_cpt
  let H_ψ : EuclideanSpace ℝ (Fin N) → ℝ := TauCeti.perronSolution Ω N_ψ
  have hreg : ∀ ξ ∈ frontier Ω, ∃ b, TauCeti.IsBarrier Ω ξ b :=
    fun ξ hξ ↦ exists_isBarrier_of_isC2AlphaDomain hΩ.isC2AlphaDomain_zero ξ hξ
  have hN_cont : ContinuousOn N_ψ (frontier Ω) := hN_cd.continuous.continuousOn
  have hH_cont : ContinuousOn H_ψ (closure Ω) :=
    TauCeti.continuousOn_perronSolution hΩ.isOpen hΩ.isBounded hreg hN_cont
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdd_fr : Bornology.IsBounded (N_ψ '' frontier Ω) :=
    (hfr_cpt.image_of_continuousOn hN_cont).isBounded
  have hH_harm : HarmonicOnNhd H_ψ Ω := by
    obtain ⟨M₀, hM₀⟩ := hbdd_fr.exists_norm_le
    have hbdd_above : BddAbove (N_ψ '' frontier Ω) := by
      refine ⟨max M₀ 0, fun r ⟨z, hz, hzr⟩ ↦ ?_⟩
      rw [← hzr]
      exact (le_abs_self _).trans ((hM₀ (N_ψ z) ⟨z, hz, rfl⟩).trans (le_max_left _ _))
    have hne_fam : (TauCeti.perronFamily Ω N_ψ).Nonempty :=
      TauCeti.perronFamily_nonempty hbdd_fr.bddBelow
    exact TauCeti.harmonicOnNhd_perronSolution hΩ.isOpen hΩ.isBounded hbdd_above hne_fam
  have hH_fr : ∀ z ∈ frontier Ω, H_ψ z = N_ψ z := by
    intro z hz
    obtain ⟨b, hb⟩ := hreg z hz
    exact TauCeti.perronSolution_eq_of_isBarrier hΩ.isOpen hΩ.isBounded hbdd_fr hb
      (hN_cont z hz) (frontier_subset_closure hz)
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ N_ψ x - H_ψ x
  have hw_cont : ContinuousOn w (closure Ω) := hN_cd.continuous.continuousOn.sub hH_cont
  have hw_cd : ContDiffOn ℝ 2 w Ω := hN_cd.contDiffOn.sub hH_harm.contDiffOn
  have hw_fr : ∀ z ∈ frontier Ω, w z = 0 := fun z hz ↦ by
    dsimp [w]; rw [hH_fr z hz, sub_self]
  have hw_lap : ∀ y ∈ Ω, -Δ w y = ψ y := by
    intro y hy
    have hN_at : ContDiffAt ℝ 2 N_ψ y := hN_cd.contDiffAt
    have hH_at : ContDiffAt ℝ 2 H_ψ y := (hH_harm y hy).1
    have hH_lap0 : Δ H_ψ y = 0 := (hH_harm y hy).2.self_of_nhds
    have hw_eq : w = N_ψ - H_ψ := rfl
    rw [hw_eq, hN_at.laplacian_sub hH_at, hH_lap0, sub_zero, congrFun hN_lap y]
    simp
  have hw_int : IntegrableOn (fun y ↦ Metric.boundaryDist Ω y * Δ w y) Ω volume := by
    have h_eq : EqOn (fun y ↦ Metric.boundaryDist Ω y * (-ψ y))
        (fun y ↦ Metric.boundaryDist Ω y * Δ w y) Ω := fun y hy ↦ by
      have hlap : Δ w y = -ψ y := by linarith [hw_lap y hy]
      dsimp only
      rw [hlap]
    have hcont_prod : Continuous (fun y ↦ Metric.boundaryDist Ω y * (-ψ y)) :=
      (Metric.continuous_boundaryDist Ω).mul hψ_cd.continuous.neg
    have hcpt_prod : HasCompactSupport (fun y ↦ Metric.boundaryDist Ω y * (-ψ y)) :=
      hψ_cpt.neg.mul_left
    exact (hcont_prod.integrable_of_hasCompactSupport hcpt_prod).integrableOn.congr_fun
      h_eq hΩ.isOpen.measurableSet
  refine ⟨w, hw_cont, hw_cd, hw_fr, hw_lap, ?_⟩
  have hrep := (dirichletGreenOp_neg_laplacian_eq hΩ hw_cont hw_cd hw_fr (Or.inr hw_int)).2
  intro x hx
  have h_congr : EqOn (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ w y))
      (fun y ↦ boundaryGreenKernel N Ω x y * ψ y) Ω := fun y hy ↦ by
    dsimp only
    rw [hw_lap y hy]
  calc w x = dirichletGreenOp N Ω (fun y ↦ -Δ w y) x := hrep x hx
    _ = ∫ y in Ω, boundaryGreenKernel N Ω x y * (-Δ w y) := dirichletGreenOp_apply _ _ _ _
    _ = ∫ y in Ω, boundaryGreenKernel N Ω x y * ψ y :=
        setIntegral_congr_fun hΩ.isOpen.measurableSet h_congr
    _ = dirichletGreenOp N Ω ψ x := (dirichletGreenOp_apply _ _ _ _).symm

private lemma le_dirichletGreenOp_posPart_of_sub_laplacian {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {v g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (closure Ω)) (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hv_fr : ∀ z ∈ frontier Ω, v z ≤ 0)
    (hg_int : ∀ x ∈ Ω, IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * g y) Ω volume)
    (hsub : ∀ y ∈ Ω, -Δ v y ≤ g y)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    v x ≤ dirichletGreenOp N Ω (fun y ↦ max (g y) 0) x := by
  let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp [η]; positivity
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_pos_int : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * max (g y) 0) Ω volume := by
    have h_eq : (fun y ↦ boundaryGreenKernel N Ω x y * max (g y) 0) =
        fun y ↦ max (boundaryGreenKernel N Ω x y * g y) 0 := by
      funext y
      rw [mul_max_of_nonneg (g y) 0 (boundaryGreenKernel_nonneg hΩ x y), mul_zero]
    rw [h_eq]
    exact (hg_int x hx).sup integrableOn_zero
  have h_step : ∀ k : ℕ, v x - 2 * η k ≤ dirichletGreenOp N Ω (fun y ↦ max (g y) 0) x := by
    intro k
    let v_k : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ smoothPosPart (η k) (v y - η k)
    have hvk_cont : ContinuousOn v_k (closure Ω) :=
      smoothPosPart_contDiff.continuous.comp_continuousOn (hv_cont.sub continuousOn_const)
    have hvk_cd : ContDiffOn ℝ 2 v_k Ω :=
      smoothPosPart_contDiff.comp_contDiffOn (hv_cd.sub contDiffOn_const)
    have hvk_fr : ∀ z ∈ frontier Ω, v_k z = 0 := fun z hz ↦ by
      have hvz := hv_fr z hz
      have hηk := hη_pos k
      exact smoothPosPart_eq_zero_of_nonpos hηk (by linarith)
    have hvk_lap_le : ∀ y ∈ Ω, -Δ v_k y ≤ max (g y) 0 := by
      intro y hy
      have hv_at : ContDiffAt ℝ 2 (fun z ↦ v z - η k) y :=
        (hv_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)).sub contDiffAt_const
      have hv_orig_at : ContDiffAt ℝ 2 v y := hv_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)
      have hvk_eq : v_k = (smoothPosPart (η k)) ∘ (fun z ↦ v z - η k) := rfl
      rw [hvk_eq, smoothPosPart_contDiff.contDiffAt.laplacian_comp hv_at]
      obtain ⟨hd1_nn, hd1_le, hd2_nn⟩ := smoothPosPart_deriv_bounds (hη_pos k) (v y - η k)
      have hΔ_sub : Δ (fun z ↦ v z - η k) y = Δ v y := by
        have h_sub_fn : (fun z ↦ v z - η k) =
            v - fun _ : EuclideanSpace ℝ (Fin N) ↦ η k := rfl
        simp [h_sub_fn, hv_orig_at.laplacian_sub contDiffAt_const,
          congrFun (laplacian_const (c := η k)) y]
      rw [hΔ_sub]
      have h_lap_eq : -(deriv (deriv (smoothPosPart (η k))) (v y - η k) *
            ‖∇ (fun z ↦ v z - η k) y‖ ^ 2 +
            deriv (smoothPosPart (η k)) (v y - η k) * Δ v y) =
          deriv (smoothPosPart (η k)) (v y - η k) * (-Δ v y) -
            deriv (deriv (smoothPosPart (η k))) (v y - η k) *
              ‖∇ (fun z ↦ v z - η k) y‖ ^ 2 := by ring
      rw [h_lap_eq]
      have h_quad_nn : 0 ≤ deriv (deriv (smoothPosPart (η k))) (v y - η k) *
          ‖∇ (fun z ↦ v z - η k) y‖ ^ 2 :=
        mul_nonneg hd2_nn (sq_nonneg _)
      have h_lin_le : deriv (smoothPosPart (η k)) (v y - η k) * (-Δ v y) ≤ max (g y) 0 := by
        calc deriv (smoothPosPart (η k)) (v y - η k) * (-Δ v y)
            ≤ deriv (smoothPosPart (η k)) (v y - η k) * g y :=
              mul_le_mul_of_nonneg_left (hsub y hy) hd1_nn
          _ ≤ deriv (smoothPosPart (η k)) (v y - η k) * max (g y) 0 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hd1_nn
          _ ≤ 1 * max (g y) 0 :=
              mul_le_mul_of_nonneg_right hd1_le (le_max_right _ _)
          _ = max (g y) 0 := one_mul _
      linarith
    have hvk_collar_zero : ∃ r_k : ℝ, 0 < r_k ∧
        ∀ y ∈ Metric.boundaryStrip Ω r_k, v_k y = 0 := by
      let S : Set (EuclideanSpace ℝ (Fin N)) := {y ∈ closure Ω | η k ≤ v y}
      have hS_closed : IsClosed S :=
        hv_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
      have hS_cpt : IsCompact S :=
        hΩ.isBounded.isCompact_closure.of_isClosed_subset hS_closed fun _ hy ↦ hy.1
      rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
      · refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
        have hy_notS : y ∉ S := by rw [hS_emp]; exact notMem_empty y
        have hy_lt : v y < η k := by
          by_contra hge
          exact hy_notS ⟨subset_closure hy.1, not_lt.mp hge⟩
        exact smoothPosPart_eq_zero_of_nonpos (hη_pos k) (by linarith)
      · obtain ⟨y₀, hy₀S, hy₀_min⟩ :=
          hS_cpt.exists_isMinOn hS_ne (Metric.continuous_boundaryDist Ω).continuousOn
        have hy₀_not_fr : y₀ ∉ frontier Ω := fun hy₀_fr ↦ by
          have h1 := hy₀S.2
          have h2 := hv_fr y₀ hy₀_fr
          have h3 := hη_pos k
          linarith
        have hy₀Ω : y₀ ∈ Ω := by
          have hmem : y₀ ∈ closure (closure Ω) \ frontier (closure Ω) := by
            rw [closure_closure, hΩ.frontier_closure_eq]
            exact ⟨hy₀S.1, hy₀_not_fr⟩
          rw [closure_sdiff_frontier, hΩ.interior_closure_eq] at hmem
          exact hmem
        have hr_pos : 0 < Metric.boundaryDist Ω y₀ :=
          Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hy₀Ω
        refine ⟨Metric.boundaryDist Ω y₀, hr_pos, fun y hy ↦ ?_⟩
        have hy_notS : y ∉ S := fun hyS ↦
          not_lt_of_ge (hy₀_min hyS) (Metric.mem_boundaryStrip_iff.mp hy).2
        have hy_lt : v y < η k := by
          by_contra hge
          exact hy_notS ⟨subset_closure hy.1, not_lt.mp hge⟩
        exact smoothPosPart_eq_zero_of_nonpos (hη_pos k) (by linarith)
    obtain ⟨r_k, hr_k, hvk_strip0⟩ := hvk_collar_zero
    have hvk_int : IntegrableOn (fun y ↦ Metric.boundaryDist Ω y * Δ v_k y) Ω volume := by
      let K_k : Set (EuclideanSpace ℝ (Fin N)) := closure (Ω \ Metric.boundaryStrip Ω r_k)
      have hKk_sub : K_k ⊆ Ω := by
        intro y hy
        have hy_cl : y ∈ closure Ω := closure_mono sdiff_subset hy
        have hy_ge : r_k ≤ Metric.boundaryDist Ω y := by
          have hcont_ge : IsClosed {z | r_k ≤ Metric.boundaryDist Ω z} :=
            isClosed_Ici.preimage (Metric.continuous_boundaryDist Ω)
          refine hcont_ge.closure_subset_iff.mpr (fun z hz ↦ ?_) hy
          by_contra hlt
          exact hz.2 (Metric.mem_boundaryStrip_iff.mpr ⟨hz.1, not_le.mp hlt⟩)
        have hy_not_fr : y ∉ frontier Ω := fun hy_fr ↦ by
          have hy_notΩ : y ∉ Ω := by simpa [hΩ.isOpen.interior_eq] using hy_fr.2
          have h0 : Metric.boundaryDist Ω y = 0 := Metric.boundaryDist_eq_zero_of_notMem hy_notΩ
          linarith
        have hmem : y ∈ closure (closure Ω) \ frontier (closure Ω) := by
          rw [closure_closure, hΩ.frontier_closure_eq]
          exact ⟨hy_cl, hy_not_fr⟩
        rw [closure_sdiff_frontier, hΩ.interior_closure_eq] at hmem
        exact hmem
      have hKk_cpt : IsCompact K_k :=
        hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_closure
          (closure_mono sdiff_subset)
      have hΔ_cont_Ω : ContinuousOn (Δ v_k) Ω :=
        continuousOn_laplacian_of_contDiffOn hΩ.isOpen hvk_cd
      have h_int_Kk : IntegrableOn (fun y ↦ Metric.boundaryDist Ω y * Δ v_k y) K_k volume :=
        ((Metric.continuous_boundaryDist Ω).continuousOn.mul
          (hΔ_cont_Ω.mono hKk_sub)).integrableOn_compact hKk_cpt
      have h_eq_ind : EqOn (K_k.indicator fun y ↦ Metric.boundaryDist Ω y * Δ v_k y)
          (fun y ↦ Metric.boundaryDist Ω y * Δ v_k y) Ω := by
        intro y hy
        by_cases hy_strip : y ∈ Metric.boundaryStrip Ω r_k
        · have hy_nhds : v_k =ᶠ[𝓝 y] 0 := by
            filter_upwards [(hΩ.isOpen.boundaryStrip r_k).mem_nhds hy_strip] with z hz
            exact hvk_strip0 z hz
          have hΔ0 : Δ v_k y = 0 := by
            rw [(laplacian_congr_nhds hy_nhds).self_of_nhds]
            exact congrFun (laplacian_const (c := (0 : ℝ))) y
          have hy_notKk : y ∉ K_k := by
            have hopen_strip : IsOpen (Metric.boundaryStrip Ω r_k) := hΩ.isOpen.boundaryStrip r_k
            intro hyKk
            obtain ⟨z, hz1, hz2⟩ :=
              mem_closure_iff.mp hyKk (Metric.boundaryStrip Ω r_k) hopen_strip hy_strip
            exact hz2.2 hz1
          rw [indicator_of_notMem hy_notKk]
          dsimp only
          rw [hΔ0, mul_zero]
        · have hyKk : y ∈ K_k := subset_closure ⟨hy, hy_strip⟩
          rw [indicator_of_mem hyKk]
      exact (h_int_Kk.integrable_indicator hKk_cpt.isClosed.measurableSet).integrableOn.congr_fun
        h_eq_ind hΩ.isOpen.measurableSet
    obtain ⟨hvk_g_int, hvk_rep⟩ :=
      dirichletGreenOp_neg_laplacian_eq hΩ hvk_cont hvk_cd hvk_fr (Or.inr hvk_int)
    have h_mono : dirichletGreenOp N Ω (fun y ↦ -Δ v_k y) x ≤
        dirichletGreenOp N Ω (fun y ↦ max (g y) 0) x :=
      dirichletGreenOp_mono_of_nonneg hΩ (hvk_g_int x hx) h_pos_int hvk_lap_le
    have hv_le_vk : v x - 2 * η k ≤ v_k x := by
      have h1 := (smoothPosPart_bounds (hη_pos k) (v x - η k)).2.1
      have h2 : v x - η k ≤ max (v x - η k) 0 := le_max_left _ _
      dsimp only [v_k]
      linarith
    linarith [hvk_rep x (subset_closure hx)]
  have hlim_sub : Tendsto (fun k : ℕ ↦ v x - 2 * η k) atTop (𝓝 (v x)) := by
    simpa using tendsto_const_nhds.sub (hη_lim.const_mul 2)
  exact le_of_tendsto_of_tendsto hlim_sub tendsto_const_nhds (Eventually.of_forall h_step)

private lemma integrableOn_boundaryGreenKernel {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    IntegrableOn (boundaryGreenKernel N Ω x) Ω volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨M₀, hM₀⟩ :=
    (hΩ.isBounded.isCompact_closure.image_of_continuousOn
      (continuousOn_boundaryGreenCorrector hΩ hx)).isBounded.exists_norm_le
  let M_h : ℝ := max M₀ 0 + 1
  have h_fund_int : IntegrableOn (fun y ↦ |fundamentalSolution N (x - y)| + M_h) Ω volume := by
    have h1 : IntegrableOn (fun y ↦ fundamentalSolution N (x - y)) Ω volume := by
      have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin N) ↦ x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have h_int_img : IntegrableOn (fundamentalSolution N)
          ((Homeomorph.subLeft x) '' closure Ω) volume :=
        (locallyIntegrable_fundamentalSolution hN).integrableOn_isCompact
          (hΩ.isBounded.isCompact_closure.image (Homeomorph.subLeft x).continuous)
      have h_int_cl : IntegrableOn (fun y ↦ fundamentalSolution N (x - y)) (closure Ω) volume := by
        rw [← (Homeomorph.subLeft x).preimage_image (closure Ω)]
        exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr
          h_int_img
      exact h_int_cl.mono_set subset_closure
    exact h1.norm.add (integrableOn_const (hs := hΩ.isBounded.measure_lt_top.ne))
  have h_meas : AEStronglyMeasurable (boundaryGreenKernel N Ω x) (volume.restrict Ω) := by
    have hcont : ContinuousOn (boundaryGreenKernel N Ω x) (Ω \ {x}) := by
      have h1 : ContinuousOn (fun y ↦ fundamentalSolution N (x - y)) (Ω \ {x}) :=
        (contDiffOn_fundamentalSolution_compl_zero hN).continuousOn.comp
          (continuous_const.sub continuous_id).continuousOn
          (fun y hy ↦ sub_ne_zero.mpr (Ne.symm hy.2))
      have h2 : ContinuousOn (boundaryGreenCorrector N Ω x) (Ω \ {x}) :=
        (continuousOn_boundaryGreenCorrector hΩ hx).mono (sdiff_subset.trans subset_closure)
      exact (h1.sub h2).congr fun y hy ↦
        boundaryGreenKernel_eq_sub hx hy.1 (Ne.symm hy.2)
    have h_ae : boundaryGreenKernel N Ω x =ᵐ[volume.restrict Ω]
        (Ω \ {x}).indicator (boundaryGreenKernel N Ω x) := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hyΩ hyx
      have hyx' : y ∉ ({x} : Set (EuclideanSpace ℝ (Fin N))) := hyx
      rw [indicator_of_mem (And.intro hyΩ hyx')]
    have hind_meas : AEStronglyMeasurable ((Ω \ {x}).indicator (boundaryGreenKernel N Ω x))
        volume :=
      (aestronglyMeasurable_indicator_iff
        (hΩ.isOpen.measurableSet.diff (measurableSet_singleton x))).mpr
        (hcont.aestronglyMeasurable (hΩ.isOpen.measurableSet.diff (measurableSet_singleton x)))
    exact hind_meas.restrict.congr h_ae.symm
  refine h_fund_int.mono' h_meas
    (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (boundaryGreenKernel_nonneg hΩ x y)]
  by_cases hxy : x = y
  · subst hxy
    rw [boundaryGreenKernel_self]
    positivity
  · rw [boundaryGreenKernel_eq_sub hx hy hxy]
    have hh_le : |boundaryGreenCorrector N Ω x y| ≤ M_h := by
      have := hM₀ (boundaryGreenCorrector N Ω x y) ⟨y, subset_closure hy, rfl⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (by linarith))
    linarith [le_abs_self (fundamentalSolution N (x - y)),
      neg_le_abs (boundaryGreenCorrector N Ω x y)]

private lemma boundaryGreenKernel_eq_zero_of_notMem_connectedComponentIn {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hy_not : y ∉ connectedComponentIn Ω x) :
    boundaryGreenKernel N Ω x y = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let U : Set (EuclideanSpace ℝ (Fin N)) := connectedComponentIn Ω x
  have hU_open : IsOpen U := hΩ.isOpen.connectedComponentIn
  let V : Set (EuclideanSpace ℝ (Fin N)) := Ω \ U
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hUz_open : IsOpen (connectedComponentIn Ω z) := hΩ.isOpen.connectedComponentIn
    refine Filter.mem_of_superset (hUz_open.mem_nhds (mem_connectedComponentIn hz.1)) ?_
    intro w hw
    refine ⟨connectedComponentIn_subset Ω z hw, fun hwU ↦ hz.2 ?_⟩
    have hwU' : w ∈ connectedComponentIn Ω x := hwU
    have hzx : connectedComponentIn Ω z = connectedComponentIn Ω x :=
      (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwU').symm
    change z ∈ connectedComponentIn Ω x
    rw [← hzx]
    exact mem_connectedComponentIn hz.1
  have hV_sub : V ⊆ Ω := sdiff_subset
  have hx_notV : x ∉ V := fun hxV ↦ hxV.2 (mem_connectedComponentIn hx)
  have hclV_not_x : x ∉ closure V := fun hxcl ↦ by
    obtain ⟨z, hzU, hzV⟩ := mem_closure_iff.mp hxcl U hU_open (mem_connectedComponentIn hx)
    exact hzV.2 hzU
  have hG_cont_V : ContinuousOn (boundaryGreenKernel N Ω x) (closure V) := by
    have h1 : ContinuousOn (fun z ↦ fundamentalSolution N (x - z)) (closure V) :=
      (contDiffOn_fundamentalSolution_compl_zero hN).continuousOn.comp
        (continuous_const.sub continuous_id).continuousOn
        (fun z hz hxz ↦ hclV_not_x (by rw [sub_eq_zero.mp hxz]; exact hz))
    have h2 : ContinuousOn (boundaryGreenCorrector N Ω x) (closure V) :=
      (continuousOn_boundaryGreenCorrector hΩ hx).mono (closure_mono hV_sub)
    exact (h1.sub h2).congr fun z hz ↦ by
      by_cases hzΩ : z ∈ Ω
      · exact boundaryGreenKernel_eq_sub hx hzΩ (fun hxz ↦ hclV_not_x (hxz ▸ hz))
      · have hz_frΩ : z ∈ frontier Ω := ⟨closure_mono hV_sub hz, hΩ.isOpen.interior_eq.symm ▸ hzΩ⟩
        dsimp only [Pi.sub_apply]
        rw [boundaryGreenKernel_eq_zero_of_notMem_right x hzΩ,
          boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hz_frΩ, sub_self]
  have hint_eq : interior (closure V) = V := by
    refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal subset_closure hV_open)
    have hz_intΩ : z ∈ interior (closure Ω) := interior_mono (closure_mono hV_sub) hz
    rw [hΩ.interior_closure_eq] at hz_intΩ
    refine ⟨hz_intΩ, fun hzU ↦ ?_⟩
    obtain ⟨w, hwU, hwV⟩ := mem_closure_iff.mp (interior_subset hz) U hU_open hzU
    exact hwV.2 hwU
  have hG_harm_V : HarmonicOnNhd (boundaryGreenKernel N Ω x) (interior (closure V)) := by
    rw [hint_eq]
    intro z hz
    have hne : x ≠ z := fun hxz ↦ hx_notV (hxz ▸ hz)
    exact harmonicOnNhd_boundaryGreenKernel hΩ hx z ⟨hz.1, Ne.symm hne⟩
  have hG_le0 : boundaryGreenKernel N Ω x y ≤ 0 := by
    refine TauCeti.le_of_laplacian_nonneg_le_frontier
      (hΩ.isBounded.subset hV_sub).isCompact_closure hG_cont_V
      (fun z hz ↦ (hG_harm_V z hz).1)
      (fun z hz ↦ le_of_eq ((hG_harm_V z hz).2.self_of_nhds).symm)
      (fun z hz ↦ ?_) (subset_closure ⟨hy, hy_not⟩)
    have hz_clV : z ∈ closure V := by
      have h1 := hz.1
      rwa [closure_closure] at h1
    have hz_not_intV : z ∉ interior (closure V) := hz.2
    have hz_frΩ : z ∈ frontier Ω := by
      have hz_notV : z ∉ V := fun hzV ↦ hz_not_intV (interior_maximal subset_closure hV_open hzV)
      have hz_clΩ : z ∈ closure Ω := closure_mono hV_sub hz_clV
      refine ⟨hz_clΩ, fun hzΩ ↦ ?_⟩
      rw [hΩ.isOpen.interior_eq] at hzΩ
      by_cases hzU : z ∈ U
      · obtain ⟨w, hwU, hwV⟩ := mem_closure_iff.mp hz_clV U hU_open hzU
        exact hwV.2 hwU
      · exact hz_notV ⟨hzΩ, hzU⟩
    have hz_notΩ : z ∉ Ω := by simpa [hΩ.isOpen.interior_eq] using hz_frΩ.2
    rw [boundaryGreenKernel_eq_zero_of_notMem_right x hz_notΩ]
  exact le_antisymm hG_le0 (boundaryGreenKernel_nonneg hΩ x y)

private lemma exists_smooth_compactSupport_approx_boundaryGreenKernel {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_int : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f y) Ω volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      ∫ y in Ω, boundaryGreenKernel N Ω x y * |f y - ψ y| < ε := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let g := boundaryGreenKernel N Ω x
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ boundaryGreenKernel_nonneg hΩ x y
  have hg_int : IntegrableOn g Ω volume := integrableOn_boundaryGreenKernel hΩ hx
  have hgf_norm_int : IntegrableOn (fun y ↦ g y * |f y|) Ω volume := by
    refine IntegrableOn.congr_fun hf_int.norm (fun y _ ↦ ?_) hΩ.isOpen.measurableSet
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn y)]
  let S_pos : Set (EuclideanSpace ℝ (Fin N)) := connectedComponentIn Ω x \ {x}
  have hS_pos_open : IsOpen S_pos := hΩ.isOpen.connectedComponentIn.sdiff isClosed_singleton
  let f_eff : EuclideanSpace ℝ (Fin N) → ℝ := by
    classical
    exact fun y ↦ if y ∈ S_pos then (g y * f y) / g y else 0
  have hf_eff_eq : ∀ y ∈ Ω, g y * f y = g y * f_eff y := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      simp [g]
    · by_cases hyU : y ∈ connectedComponentIn Ω x
      · have hyS : y ∈ S_pos := ⟨hyU, hyx⟩
        have hg_pos : 0 < g y :=
          boundaryGreenKernel_pos_of_same_component hΩ hx hyU (Ne.symm hyx)
        simp only [f_eff, hyS, ↓reduceIte]
        rw [mul_div_cancel₀ _ hg_pos.ne']
      · have hg0 : g y = 0 :=
          boundaryGreenKernel_eq_zero_of_notMem_connectedComponentIn hΩ hx hy hyU
        rw [hg0, zero_mul, zero_mul]
  have hf_eff_meas : AEStronglyMeasurable f_eff volume := by
    have hg_meas_all : AEStronglyMeasurable g volume := by
      have h_eq_ind : g = Ω.indicator g := by
        funext y
        by_cases hy : y ∈ Ω
        · rw [indicator_of_mem hy]
        · dsimp only [g]
          rw [indicator_of_notMem hy, boundaryGreenKernel_eq_zero_of_notMem_right x hy]
      rw [h_eq_ind]
      exact (aestronglyMeasurable_indicator_iff hΩ.isOpen.measurableSet).mpr
        hg_int.aestronglyMeasurable
    have hgf_meas_all : AEStronglyMeasurable (Ω.indicator (fun y ↦ g y * f y)) volume :=
      (aestronglyMeasurable_indicator_iff hΩ.isOpen.measurableSet).mpr
        hf_int.aestronglyMeasurable
    have h_div_meas : AEStronglyMeasurable
        (fun y ↦ Ω.indicator (fun z ↦ g z * f z) y / g y) volume :=
      hgf_meas_all.mul hg_meas_all.aemeasurable.inv.aestronglyMeasurable
    have h_ind_eq : f_eff = S_pos.indicator (fun y ↦ Ω.indicator (fun z ↦ g z * f z) y / g y) := by
      funext y
      by_cases hyS : y ∈ S_pos
      · have hyΩ : y ∈ Ω := connectedComponentIn_subset Ω x hyS.1
        rw [indicator_of_mem hyS, indicator_of_mem hyΩ]
        simp only [f_eff, hyS, ↓reduceIte]
      · rw [indicator_of_notMem hyS]
        simp only [f_eff, hyS, ↓reduceIte]
    rw [h_ind_eq]
    exact (aestronglyMeasurable_indicator_iff hS_pos_open.measurableSet).mpr h_div_meas.restrict
  -- Step 1: Truncate `f_eff` at level `M = k₀ + 1`.
  let f_trunc : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun k y ↦ max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) (f_eff y))
  have hf_trunc_bdd : ∀ k y, |f_trunc k y| ≤ (k : ℝ) + 1 := fun k y ↦ by
    dsimp [f_trunc]
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (min_le_left _ _)⟩
  have hf_trunc_diff_le : ∀ k y, |f_eff y - f_trunc k y| ≤ |f_eff y| := by
    intro k y
    dsimp [f_trunc]
    have hM_nn : 0 ≤ (k : ℝ) + 1 := by positivity
    rcases le_total (f_eff y) (-((k : ℝ) + 1)) with hlo | hlo
    · rw [min_eq_right (by linarith), max_eq_left hlo, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total (f_eff y) ((k : ℝ) + 1) with hmid | hhi
      · rw [min_eq_right hmid, max_eq_right hlo, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_left hhi, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
  have h_trunc_lim : Tendsto (fun k : ℕ ↦ ∫ y in Ω, g y * |f_eff y - f_trunc k y|) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in Ω, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ g y * |f y|)
      (fun k ↦ ?_) hgf_norm_int (fun k ↦ ?_) ?_
    · have hmeas_k : AEStronglyMeasurable (fun y ↦ f_eff y - f_trunc k y) (volume.restrict Ω) :=
        hf_eff_meas.mono_measure Measure.restrict_le_self |>.sub
          ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
            (hf_eff_meas.mono_measure Measure.restrict_le_self))
      exact hg_int.aestronglyMeasurable.mul hmeas_k.norm
    · refine ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn y), abs_abs]
      calc g y * |f_eff y - f_trunc k y|
          ≤ g y * |f_eff y| := mul_le_mul_of_nonneg_left (hf_trunc_diff_le k y) (hg_nn y)
        _ = |g y * f_eff y| := by rw [abs_mul, abs_of_nonneg (hg_nn y)]
        _ = |g y * f y| := by rw [← hf_eff_eq y hy]
        _ = g y * |f y| := by rw [abs_mul, abs_of_nonneg (hg_nn y)]
    · refine Eventually.of_forall fun y ↦ ?_
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt |f_eff y|
      have hev : ∀ᶠ k in atTop, g y * |f_eff y - f_trunc k y| = 0 := by
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have hlt : |f_eff y| < (k : ℝ) + 1 :=
          hk₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
        have habs := abs_lt.mp hlt
        dsimp [f_trunc]
        rw [min_eq_right habs.2.le, max_eq_right habs.1.le, sub_self, abs_zero, mul_zero]
      exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)
  obtain ⟨k₀, hk₀⟩ :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp h_trunc_lim (ε / 5) (by positivity))
  let M : ℝ := (k₀ : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let f₁ : EuclideanSpace ℝ (Fin N) → ℝ := f_trunc k₀
  have hf₁_bdd : ∀ y, |f₁ y| ≤ M := hf_trunc_bdd k₀
  have h_err1 : ∫ y in Ω, g y * |f_eff y - f₁ y| < ε / 5 := by
    have h := hk₀ k₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg hΩ.isOpen.measurableSet fun y _ ↦
        mul_nonneg (hg_nn y) (abs_nonneg _))] at h
    exact h
  -- Step 2: Excise a boundary strip `Metric.boundaryStrip Ω δ`.
  let δ_seq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_seq_pos : ∀ m, 0 < δ_seq m := fun m ↦ by dsimp [δ_seq]; positivity
  have hδ_seq_lim : Tendsto δ_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_strip_lim : Tendsto (fun m : ℕ ↦
      ∫ y in Ω, (Metric.boundaryStrip Ω (δ_seq m)).indicator (fun z ↦ g z * M) y)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in Ω, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ g y * M)
      (fun m ↦ (hg_int.mul_const M).aestronglyMeasurable.indicator
        (hΩ.isOpen.boundaryStrip (δ_seq m)).measurableSet)
      (hg_int.mul_const M)
      (fun m ↦ ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦ ?_)
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ?_)
    · exact (norm_indicator_le_norm_self _ _).trans (by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn y) hM_pos.le)])
    · have hyd : 0 < Metric.boundaryDist Ω y :=
        Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp hδ_seq_lim).2 (Metric.boundaryDist Ω y) hyd] with m hm
      rw [indicator_of_notMem (fun hs ↦ not_lt_of_ge hm.le (Metric.mem_boundaryStrip_iff.mp hs).2)]
  obtain ⟨m₀, hm₀⟩ :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp h_strip_lim (ε / 5) (by positivity))
  let δ : ℝ := δ_seq m₀
  have hδ_pos : 0 < δ := hδ_seq_pos m₀
  have h_err2 : ∫ y in Metric.boundaryStrip Ω δ, g y * M < ε / 5 := by
    have h := hm₀ m₀ le_rfl
    rw [Real.dist_eq, sub_zero,
      setIntegral_indicator (hΩ.isOpen.boundaryStrip δ).measurableSet,
      Set.inter_eq_right.mpr (Metric.boundaryStrip_subset Ω δ),
      abs_of_nonneg (setIntegral_nonneg (hΩ.isOpen.boundaryStrip δ).measurableSet fun y _ ↦
        mul_nonneg (hg_nn y) hM_pos.le)] at h
    exact h
  -- Step 3: Excise a small ball `Metric.ball x r₀` around `x`.
  obtain ⟨δ₀, C_g, _, hδ₀, hC_g, _, hcut⟩ := IsC2Domain.exists_collar_cutoff hΩ
  let δ' : ℝ := min (δ / 2) (δ₀ / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hδ₀)
  have hδ'_lt_δ₀ : δ' < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  obtain ⟨χ, hχ_cd, hχ_cpt, hχ_tsupp, hχ_rng, hχ_one, _, _, _⟩ := hcut hδ'_pos hδ'_lt_δ₀
  let r_top : ℝ := min (δ' / 2) (Metric.boundaryDist Ω x / 2)
  have hr_top : 0 < r_top :=
    lt_min (half_pos hδ'_pos) (half_pos
      (Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx))
  let r_seq : ℕ → ℝ := fun m ↦ r_top / ((m : ℝ) + 1)
  have hr_seq_pos : ∀ m, 0 < r_seq m := fun m ↦ by dsimp [r_seq]; positivity
  have hr_seq_lim : Tendsto r_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_ball_lim : Tendsto (fun m : ℕ ↦
      ∫ y in Ω, (Metric.ball x (r_seq m)).indicator (fun z ↦ g z * (2 * M)) y)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in Ω, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ g y * (2 * M))
      (fun m ↦ (hg_int.mul_const (2 * M)).aestronglyMeasurable.indicator
        Metric.isOpen_ball.measurableSet)
      (hg_int.mul_const (2 * M))
      (fun m ↦ ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦ ?_) ?_
    · exact (norm_indicator_le_norm_self _ _).trans (by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn y) (by positivity))])
    · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hyx
      have hyx' : y ≠ x := hyx
      have hdist_pos : 0 < dist y x := dist_pos.mpr hyx'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp hr_seq_lim).2 (dist y x) hdist_pos] with m hm
      rw [indicator_of_notMem (fun hb ↦ not_lt_of_ge hm.le (Metric.mem_ball.mp hb))]
  obtain ⟨m₁, hm₁⟩ :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp h_ball_lim (ε / 5) (by positivity))
  let r₀ : ℝ := r_seq m₁
  have hr₀_pos : 0 < r₀ := hr_seq_pos m₁
  have hb_sub : Metric.ball x r₀ ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    have hle : Metric.boundaryDist Ω x ≤ dist x z := Metric.boundaryDist_le_dist_of_notMem hzΩ
    have hlt : r₀ ≤ r_top :=
      div_le_self hr_top.le (by linarith [Nat.cast_nonneg (α := ℝ) m₁])
    have : r_top ≤ Metric.boundaryDist Ω x / 2 := min_le_right _ _
    have : 0 < Metric.boundaryDist Ω x :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx
    have hbz := Metric.mem_ball.mp hz
    rw [dist_comm] at hbz
    linarith
  have h_err3 : ∫ y in Metric.ball x r₀, g y * (2 * M) < ε / 5 := by
    have h := hm₁ m₁ le_rfl
    rw [Real.dist_eq, sub_zero,
      setIntegral_indicator Metric.isOpen_ball.measurableSet,
      Set.inter_eq_right.mpr hb_sub,
      abs_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦
        mul_nonneg (hg_nn y) (by positivity))] at h
    exact h
  -- Step 4: Bound `g` outside `Metric.ball x r₀` and approximate in `L¹(volume)`.
  obtain ⟨M₀, hM₀⟩ :=
    (hΩ.isBounded.isCompact_closure.image_of_continuousOn
      (continuousOn_boundaryGreenCorrector hΩ hx)).isBounded.exists_norm_le
  let M_h : ℝ := max M₀ 0 + 1
  let K_out : Set (EuclideanSpace ℝ (Fin N)) := closure Ω \ Metric.ball x r₀
  have hK_out_cpt : IsCompact K_out :=
    hΩ.isBounded.isCompact_closure.diff Metric.isOpen_ball
  have h_fund_cont_out : ContinuousOn (fun y ↦ |fundamentalSolution N (x - y)| + M_h) K_out := by
    refine ((contDiffOn_fundamentalSolution_compl_zero hN).continuousOn.comp
      (continuous_const.sub continuous_id).continuousOn ?_).norm.add continuousOn_const
    intro y hy hxy
    have h0 : x - y = 0 := hxy
    have hx_eq : y = x := (sub_eq_zero.mp h0).symm
    exact hy.2 (hx_eq ▸ Metric.mem_ball_self hr₀_pos)
  obtain ⟨C_out₀, hC_out₀⟩ :=
    (hK_out_cpt.image_of_continuousOn h_fund_cont_out).isBounded.exists_norm_le
  let C_out : ℝ := max C_out₀ 0 + 1
  have hC_out_pos : 0 < C_out := by dsimp [C_out]; positivity
  have hg_out_le : ∀ y ∈ Ω \ Metric.ball x r₀, g y ≤ C_out := by
    intro y hy
    have hy_ne : x ≠ y := fun hxy ↦ hy.2 (hxy ▸ Metric.mem_ball_self hr₀_pos)
    have hyK : y ∈ K_out := ⟨subset_closure hy.1, hy.2⟩
    have h1 : |fundamentalSolution N (x - y)| + M_h ≤ C_out := by
      have := hC_out₀ (|fundamentalSolution N (x - y)| + M_h) ⟨y, hyK, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
      exact this.trans ((le_max_left _ _).trans (by linarith))
    have h2 : g y ≤ |fundamentalSolution N (x - y)| + M_h := by
      dsimp [g]
      rw [boundaryGreenKernel_eq_sub hx hy.1 hy_ne]
      have hh_le : |boundaryGreenCorrector N Ω x y| ≤ M_h := by
        have := hM₀ (boundaryGreenCorrector N Ω x y) ⟨y, subset_closure hy.1, rfl⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans ((le_max_left _ _).trans (by linarith))
      linarith [le_abs_self (fundamentalSolution N (x - y)),
        neg_le_abs (boundaryGreenCorrector N Ω x y)]
    exact h2.trans h1
  let h₀ : EuclideanSpace ℝ (Fin N) → ℝ := (Ω \ Metric.boundaryStrip Ω δ).indicator f₁
  have hh₀_int : Integrable h₀ volume := by
    have h_sdiff_meas : MeasurableSet (Ω \ Metric.boundaryStrip Ω δ) :=
      hΩ.isOpen.measurableSet.diff (hΩ.isOpen.boundaryStrip δ).measurableSet
    have h_meas : AEStronglyMeasurable h₀ volume :=
      (aestronglyMeasurable_indicator_iff h_sdiff_meas).mpr
        (((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
          hf_eff_meas).mono_measure Measure.restrict_le_self)
    have h_dom : Integrable ((Ω \ Metric.boundaryStrip Ω δ).indicator (fun _ ↦ M)) volume :=
      (integrableOn_const
        (hs := (hΩ.isBounded.subset sdiff_subset).measure_lt_top.ne)).integrable_indicator
        h_sdiff_meas
    refine h_dom.mono' h_meas (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ω \ Metric.boundaryStrip Ω δ
    · dsimp [h₀]
      rw [indicator_of_mem hy, indicator_of_mem hy]
      exact hf₁_bdd y
    · dsimp [h₀]; simp [hy]
  let η_0 : ℝ := ε / (10 * C_out)
  have hη₀_pos : 0 < η_0 := by dsimp [η_0]; positivity
  obtain ⟨ψ₀, hψ₀_cpt, hψ₀_l1, hψ₀_cont⟩ :=
    hh₀_int.exists_hasCompactSupport_integral_sub_le hη₀_pos
  let ψ₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (-M) (min M (ψ₀ y))
  have hψ₁_cont : Continuous ψ₁ :=
    continuous_const.max (continuous_const.min hψ₀_cont.1)
  have hψ₁_bdd : ∀ y, |ψ₁ y| ≤ M := fun y ↦ by
    dsimp [ψ₁]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hψ₁_diff_le : ∀ y, |h₀ y - ψ₁ y| ≤ |h₀ y - ψ₀ y| := by
    intro y
    have hh₀_bdd : |h₀ y| ≤ M := by
      by_cases hy : y ∈ Ω \ Metric.boundaryStrip Ω δ
      · dsimp [h₀]; rw [indicator_of_mem hy]; exact hf₁_bdd y
      · dsimp [h₀]; rw [indicator_of_notMem hy, abs_zero]; exact hM_pos.le
    obtain ⟨hh_lo, hh_hi⟩ := abs_le.mp hh₀_bdd
    dsimp [ψ₁]
    rcases le_total (ψ₀ y) (-M) with hlo | hlo
    · rw [min_eq_right (by linarith), max_eq_left hlo,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rcases le_total (ψ₀ y) M with hmid | hhi
      · rw [min_eq_right hmid, max_eq_right hlo]
      · rw [min_eq_left hhi, max_eq_right (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
  let ψ₂ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ψ₁ y * χ y
  have hψ₂_cont : Continuous ψ₂ := hψ₁_cont.mul hχ_cd.continuous
  have hψ₂_cpt : HasCompactSupport ψ₂ := hχ_cpt.mul_left
  have hψ₂_tsupp : tsupport ψ₂ ⊆ Ω := tsupport_mul_subset_right.trans hχ_tsupp
  have hψ₂_bdd : ∀ y, |ψ₂ y| ≤ M := fun y ↦ by
    dsimp [ψ₂]; rw [abs_mul, abs_of_nonneg (hχ_rng y).1]
    calc |ψ₁ y| * χ y ≤ M * 1 := mul_le_mul (hψ₁_bdd y) (hχ_rng y).2 (hχ_rng y).1 hM_pos.le
      _ = M := mul_one _
  have hψ₂_eq_ψ₁ : ∀ y ∈ Ω \ Metric.boundaryStrip Ω δ, ψ₂ y = ψ₁ y := by
    intro y hy
    have hnot_s' : y ∉ Metric.boundaryStrip Ω δ' := fun hs' ↦ by
      have h1 := (Metric.mem_boundaryStrip_iff.mp hs').2
      have h2 : δ' ≤ δ := (min_le_left _ _).trans (half_le_self hδ_pos.le)
      exact hy.2 (Metric.mem_boundaryStrip_iff.mpr ⟨hy.1, h1.trans_le h2⟩)
    dsimp [ψ₂]; rw [hχ_one y ⟨hy.1, hnot_s'⟩, mul_one]
  -- Mollify `ψ₂` at small scale `r > 0` to get `C^2` with compact support in `Ω`.
  have h_open_gap : ∃ r_gap : ℝ, 0 < r_gap ∧
      ∀ y ∈ tsupport ψ₂, Metric.closedBall y r_gap ⊆ Ω := by
    rcases (tsupport ψ₂).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, fun y hy ↦ by rw [hemp] at hy; exact absurd hy (notMem_empty y)⟩
    · obtain ⟨y₀, hy₀_ts, hy₀_min⟩ :=
        hψ₂_cpt.isCompact.exists_isMinOn hne (Metric.continuous_boundaryDist Ω).continuousOn
      have hr_pos : 0 < Metric.boundaryDist Ω y₀ :=
        Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ)
          (hψ₂_tsupp hy₀_ts)
      refine ⟨Metric.boundaryDist Ω y₀ / 2, half_pos hr_pos, fun y hy z hz ↦ ?_⟩
      by_contra hzΩ
      have hle : Metric.boundaryDist Ω y ≤ dist y z := Metric.boundaryDist_le_dist_of_notMem hzΩ
      have h1 : Metric.boundaryDist Ω y₀ ≤ Metric.boundaryDist Ω y := hy₀_min hy
      have h2 : dist y z ≤ Metric.boundaryDist Ω y₀ / 2 := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp hz
      linarith
  obtain ⟨r_gap, hr_gap, h_gap_sub⟩ := h_open_gap
  let G_tot : ℝ := ∫ y in Ω, g y
  have hG_tot_nn : 0 ≤ G_tot :=
    setIntegral_nonneg hΩ.isOpen.measurableSet fun y _ ↦ hg_nn y
  let η_mol : ℝ := ε / (10 * (G_tot + 1))
  have hη_mol_pos : 0 < η_mol := by dsimp [η_mol]; positivity
  obtain ⟨r_uc, hr_uc, hψ₂_uc⟩ :=
    Metric.uniformContinuous_iff.mp (hψ₂_cpt.uniformContinuous_of_continuous hψ₂_cont)
      η_mol hη_mol_pos
  let r : ℝ := min (r_gap / 2) (r_uc / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr_gap) (half_pos hr_uc)
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ :=
    (collarMollifier N r) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ₂
  have hψ_cd : ContDiff ℝ 2 ψ :=
    (hasCompactSupport_collarMollifier hr_pos).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((contDiff_collarMollifier N r).of_le (by simp))
      hψ₂_cont.locallyIntegrable
  have hψ_cpt : HasCompactSupport ψ :=
    (hasCompactSupport_collarMollifier hr_pos).convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hψ₂_cpt
  have hψ_tsupp : tsupport ψ ⊆ Ω := by
    let K_thick : Set (EuclideanSpace ℝ (Fin N)) :=
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ p.1 + p.2) ''
        (tsupport ψ₂ ×ˢ Metric.closedBall 0 r)
    have hK_thick_cpt : IsCompact K_thick :=
      (hψ₂_cpt.isCompact.prod (isCompact_closedBall 0 r)).image
        (continuous_fst.add continuous_snd)
    have h_cth_sub : K_thick ⊆ Ω := by
      rintro z ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩
      have hz_cb : y + u ∈ Metric.closedBall y r_gap := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        exact hu.trans ((min_le_left _ _).trans (half_le_self hr_gap.le))
      exact h_gap_sub y hy hz_cb
    have h_supp0 : ∀ z ∉ K_thick, ψ z = 0 := by
      intro z hz
      dsimp [ψ, convolution]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      by_cases hy : z - t ∈ tsupport ψ₂
      · have ht_gt : r < ‖t‖ := by
          by_contra hle
          push Not at hle
          have ht_cb : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r := by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hle
          exact hz ⟨⟨z - t, t⟩, ⟨hy, ht_cb⟩, sub_add_cancel z t⟩
        rw [collarMollifier_eq_zero_of_le_norm hr_pos ht_gt.le, zero_mul]; rfl
      · have hψ₂0 : ψ₂ (z - t) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
        rw [hψ₂0, mul_zero]; rfl
    refine (closure_minimal (fun z hz ↦ ?_) hK_thick_cpt.isClosed).trans h_cth_sub
    by_contra hnot
    exact hz (h_supp0 z hnot)
  have hψ_bdd : ∀ y, |ψ y| ≤ M := by
    intro y
    dsimp [ψ, convolution]
    have hmol_int : Integrable (collarMollifier N r) volume :=
      (contDiff_collarMollifier N r).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_collarMollifier hr_pos)
    have hint_mol : Integrable (fun t ↦ collarMollifier N r t * ψ₂ (y - t)) volume :=
      (hasCompactSupport_collarMollifier hr_pos).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ)
        (contDiff_collarMollifier N r).continuous hψ₂_cont.locallyIntegrable y
    calc ‖∫ t, collarMollifier N r t * ψ₂ (y - t)‖
        ≤ ∫ t, ‖collarMollifier N r t * ψ₂ (y - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, collarMollifier N r t * M := by
          refine integral_mono hint_mol.norm (hmol_int.mul_const M) fun t ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (collarMollifier_nonneg hr_pos t)]
          exact mul_le_mul_of_nonneg_left (hψ₂_bdd (y - t)) (collarMollifier_nonneg hr_pos t)
      _ = (∫ t, collarMollifier N r t) * M := integral_mul_const M _
      _ = M := by rw [integral_collarMollifier hN hr_pos, one_mul]
  have hψ_sub_ψ₂ : ∀ y, |ψ y - ψ₂ y| ≤ η_mol := by
    intro y
    have hmol_int : Integrable (collarMollifier N r) volume :=
      (contDiff_collarMollifier N r).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_collarMollifier hr_pos)
    have h_const : ψ₂ y = ∫ t, collarMollifier N r t * ψ₂ y := by
      rw [integral_mul_const, integral_collarMollifier hN hr_pos, one_mul]
    have hint1 : Integrable (fun t ↦ collarMollifier N r t * ψ₂ (y - t)) volume :=
      (hasCompactSupport_collarMollifier hr_pos).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ)
        (contDiff_collarMollifier N r).continuous hψ₂_cont.locallyIntegrable y
    have hint2 : Integrable (fun t ↦ collarMollifier N r t * ψ₂ y) volume :=
      hmol_int.mul_const (ψ₂ y)
    have hint_dom : Integrable (fun t ↦ collarMollifier N r t * η_mol) volume :=
      hmol_int.mul_const η_mol
    dsimp [ψ, convolution]
    rw [h_const, ← integral_sub hint1 hint2]
    calc ‖∫ t, (collarMollifier N r t * ψ₂ (y - t) - collarMollifier N r t * ψ₂ y)‖
        ≤ ∫ t, ‖collarMollifier N r t * ψ₂ (y - t) - collarMollifier N r t * ψ₂ y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t, collarMollifier N r t * η_mol := by
          refine integral_mono (hint1.sub hint2).norm hint_dom fun t ↦ ?_
          rw [← mul_sub, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (collarMollifier_nonneg hr_pos t)]
          by_cases ht : ‖t‖ < r
          · have hdist : dist (y - t) y < r_uc := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact ht.trans ((min_le_right _ _).trans_lt (half_lt_self hr_uc))
            exact mul_le_mul_of_nonneg_left (hψ₂_uc hdist).le
              (collarMollifier_nonneg hr_pos t)
          · push Not at ht
            rw [collarMollifier_eq_zero_of_le_norm hr_pos ht, zero_mul]
            exact mul_nonneg le_rfl hη_mol_pos.le
      _ = (∫ t, collarMollifier N r t) * η_mol := integral_mul_const η_mol _
      _ = η_mol := by rw [integral_collarMollifier hN hr_pos, one_mul]
  -- Combine all error terms on `Ω`.
  have h_tot_int : IntegrableOn (fun y ↦ g y * |f y - ψ y|) Ω volume := by
    have h_meas : AEStronglyMeasurable (fun y ↦ g y * |f y - ψ y|) (volume.restrict Ω) := by
      have h_eq_eff : (fun y ↦ g y * |f_eff y - ψ y|) =ᵐ[volume.restrict Ω]
          fun y ↦ g y * |f y - ψ y| := by
        refine ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ?_
        rcases eq_or_ne (g y) 0 with hg0 | hg_ne
        · simp [hg0]
        · have hf_eq : f y = f_eff y := mul_left_cancel₀ hg_ne (hf_eff_eq y hy)
          dsimp only
          rw [hf_eq]
      refine ((hg_int.aestronglyMeasurable.mul
        ((hf_eff_meas.mono_measure Measure.restrict_le_self).sub
          hψ_cd.continuous.aestronglyMeasurable).norm)).congr h_eq_eff
    have h_dom : IntegrableOn (fun y ↦ g y * |f y| + g y * M) Ω volume :=
      hgf_norm_int.add (hg_int.mul_const M)
    refine h_dom.mono' h_meas (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn y), abs_abs]
    calc g y * |f y - ψ y| ≤ g y * (|f y| + |ψ y|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (hg_nn y)
      _ ≤ g y * (|f y| + M) := mul_le_mul_of_nonneg_left (by linarith [hψ_bdd y]) (hg_nn y)
      _ = g y * |f y| + g y * M := mul_add _ _ _
  have h_bd_int1 : IntegrableOn (fun y ↦ g y * |f_eff y - f₁ y|) Ω volume := by
    refine hgf_norm_int.mono'
      (hg_int.aestronglyMeasurable.mul
        ((hf_eff_meas.mono_measure Measure.restrict_le_self).sub
          ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
            (hf_eff_meas.mono_measure Measure.restrict_le_self))).norm)
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn y), abs_abs]
    calc g y * |f_eff y - f₁ y|
        ≤ g y * |f_eff y| := mul_le_mul_of_nonneg_left (hf_trunc_diff_le k₀ y) (hg_nn y)
      _ = |g y * f_eff y| := by rw [abs_mul, abs_of_nonneg (hg_nn y)]
      _ = |g y * f y| := by rw [← hf_eff_eq y hy]
      _ = g y * |f y| := by rw [abs_mul, abs_of_nonneg (hg_nn y)]
  have h_bd_int2 : IntegrableOn (fun y ↦ g y * |f₁ y - ψ y|) Ω volume := by
    refine (hg_int.mul_const (2 * M)).mono'
      (hg_int.aestronglyMeasurable.mul
        (((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
          (hf_eff_meas.mono_measure Measure.restrict_le_self)).sub
          hψ_cd.continuous.aestronglyMeasurable).norm)
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn y), abs_abs]
    calc g y * |f₁ y - ψ y| ≤ g y * (|f₁ y| + |ψ y|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (hg_nn y)
      _ ≤ g y * (2 * M) :=
          mul_le_mul_of_nonneg_left (by linarith [hf₁_bdd y, hψ_bdd y]) (hg_nn y)
  have h_split_1 : ∫ y in Ω, g y * |f y - ψ y| ≤
      (∫ y in Ω, g y * |f_eff y - f₁ y|) + ∫ y in Ω, g y * |f₁ y - ψ y| := by
    rw [← integral_add h_bd_int1 h_bd_int2]
    refine setIntegral_mono_on h_tot_int (h_bd_int1.add h_bd_int2) hΩ.isOpen.measurableSet
      fun y hy ↦ ?_
    rcases eq_or_ne (g y) 0 with hg0 | hg_ne
    · simp [hg0]
    · have hf_eq : f y = f_eff y := mul_left_cancel₀ hg_ne (hf_eff_eq y hy)
      rw [hf_eq, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hg_nn y)
  let S_strip : Set (EuclideanSpace ℝ (Fin N)) := Metric.boundaryStrip Ω δ
  let S_inner : Set (EuclideanSpace ℝ (Fin N)) := Ω \ S_strip
  have h_disj1 : Disjoint S_strip S_inner := disjoint_sdiff_self_right
  have h_union1 : S_strip ∪ S_inner = Ω :=
    Set.union_sdiff_cancel (Metric.boundaryStrip_subset Ω δ)
  have h_split_2 : ∫ y in Ω, g y * |f₁ y - ψ y| =
      (∫ y in S_strip, g y * |f₁ y - ψ y|) + ∫ y in S_inner, g y * |f₁ y - ψ y| := by
    rw [← h_union1]
    exact setIntegral_union h_disj1
      (hΩ.isOpen.measurableSet.diff (hΩ.isOpen.boundaryStrip δ).measurableSet)
      (h_bd_int2.mono_set (Metric.boundaryStrip_subset Ω δ)) (h_bd_int2.mono_set sdiff_subset)
  have h_strip_bound : ∫ y in S_strip, g y * |f₁ y - ψ y| ≤
      2 * ∫ y in S_strip, g y * M := by
    have h_eq : 2 * ∫ y in S_strip, g y * M = ∫ y in S_strip, g y * (2 * M) := by
      rw [← integral_const_mul]
      congr 1 with y; ring
    rw [h_eq]
    refine setIntegral_mono_on (h_bd_int2.mono_set (Metric.boundaryStrip_subset Ω δ))
      (IntegrableOn.mono_set (hg_int.mul_const (2 * M)) (Metric.boundaryStrip_subset Ω δ))
      (hΩ.isOpen.boundaryStrip δ).measurableSet fun y _ ↦ ?_
    calc g y * |f₁ y - ψ y| ≤ g y * (|f₁ y| + |ψ y|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (hg_nn y)
      _ ≤ g y * (2 * M) :=
          mul_le_mul_of_nonneg_left (by linarith [hf₁_bdd y, hψ_bdd y]) (hg_nn y)
  let B_x : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x r₀
  let S_near : Set (EuclideanSpace ℝ (Fin N)) := S_inner ∩ B_x
  let S_far : Set (EuclideanSpace ℝ (Fin N)) := S_inner \ B_x
  have hS_inner_meas : MeasurableSet S_inner :=
    hΩ.isOpen.measurableSet.diff (hΩ.isOpen.boundaryStrip δ).measurableSet
  have hS_near_meas : MeasurableSet S_near := hS_inner_meas.inter Metric.isOpen_ball.measurableSet
  have hS_far_meas : MeasurableSet S_far := hS_inner_meas.diff Metric.isOpen_ball.measurableSet
  have h_disj2 : Disjoint S_near S_far := disjoint_inf_sdiff
  have h_union2 : S_near ∪ S_far = S_inner := Set.inter_union_sdiff S_inner B_x
  have h_split_3 : ∫ y in S_inner, g y * |f₁ y - ψ y| =
      (∫ y in S_near, g y * |f₁ y - ψ y|) + ∫ y in S_far, g y * |f₁ y - ψ y| := by
    rw [← h_union2]
    exact setIntegral_union h_disj2 hS_far_meas
      (h_bd_int2.mono_set (inter_subset_left.trans sdiff_subset))
      (h_bd_int2.mono_set (sdiff_subset.trans sdiff_subset))
  have h_ball_bound : ∫ y in S_near, g y * |f₁ y - ψ y| ≤ ∫ y in B_x, g y * (2 * M) := by
    calc ∫ y in S_near, g y * |f₁ y - ψ y|
        ≤ ∫ y in S_near, g y * (2 * M) := by
          refine setIntegral_mono_on (h_bd_int2.mono_set (inter_subset_left.trans sdiff_subset))
            (IntegrableOn.mono_set (hg_int.mul_const (2 * M))
              (inter_subset_left.trans sdiff_subset))
            hS_near_meas fun y _ ↦ ?_
          calc g y * |f₁ y - ψ y| ≤ g y * (|f₁ y| + |ψ y|) :=
                mul_le_mul_of_nonneg_left (abs_sub _ _) (hg_nn y)
            _ ≤ g y * (2 * M) :=
                mul_le_mul_of_nonneg_left (by linarith [hf₁_bdd y, hψ_bdd y]) (hg_nn y)
      _ ≤ ∫ y in B_x, g y * (2 * M) :=
          setIntegral_mono_set (IntegrableOn.mono_set (hg_int.mul_const (2 * M)) hb_sub)
            (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun y _ ↦
              mul_nonneg (hg_nn y) (by positivity))
            (Eventually.of_forall inter_subset_right)
  have h_far_bound : ∫ y in S_far, g y * |f₁ y - ψ y| < ε / 5 := by
    have h_dom_far : IntegrableOn (fun y ↦ C_out * |h₀ y - ψ₀ y| + g y * η_mol) S_far volume :=
      ((hh₀_int.sub (hψ₀_cont.1.integrable_of_hasCompactSupport hψ₀_cpt)).norm.const_mul
        C_out).integrableOn.add
          (IntegrableOn.mono_set (hg_int.mul_const η_mol) (sdiff_subset.trans sdiff_subset))
    have h_pt_far : ∀ y ∈ S_far, g y * |f₁ y - ψ y| ≤ C_out * |h₀ y - ψ₀ y| + g y * η_mol := by
      intro y hy
      have hy_inner : y ∈ Ω \ S_strip := hy.1
      have hy_out : y ∈ Ω \ Metric.ball x r₀ := ⟨hy_inner.1, hy.2⟩
      have hh₀_eq : h₀ y = f₁ y := by dsimp [h₀]; rw [indicator_of_mem hy_inner]
      have hψ₂_eq : ψ₂ y = ψ₁ y := hψ₂_eq_ψ₁ y hy_inner
      calc g y * |f₁ y - ψ y| ≤ g y * (|f₁ y - ψ₂ y| + |ψ₂ y - ψ y|) :=
            mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hg_nn y)
        _ = g y * |h₀ y - ψ₁ y| + g y * |ψ y - ψ₂ y| := by
            rw [hh₀_eq, hψ₂_eq, abs_sub_comm (ψ₁ y) (ψ y), mul_add]
        _ ≤ C_out * |h₀ y - ψ₀ y| + g y * η_mol := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hψ_sub_ψ₂ y) (hg_nn y))
            calc g y * |h₀ y - ψ₁ y| ≤ C_out * |h₀ y - ψ₁ y| :=
                  mul_le_mul_of_nonneg_right (hg_out_le y hy_out) (abs_nonneg _)
              _ ≤ C_out * |h₀ y - ψ₀ y| :=
                  mul_le_mul_of_nonneg_left (hψ₁_diff_le y) hC_out_pos.le
    calc ∫ y in S_far, g y * |f₁ y - ψ y|
        ≤ ∫ y in S_far, (C_out * |h₀ y - ψ₀ y| + g y * η_mol) :=
          setIntegral_mono_on (h_bd_int2.mono_set (sdiff_subset.trans sdiff_subset))
            h_dom_far hS_far_meas h_pt_far
      _ = (∫ y in S_far, C_out * |h₀ y - ψ₀ y|) + ∫ y in S_far, g y * η_mol :=
          integral_add
            (((hh₀_int.sub (hψ₀_cont.1.integrable_of_hasCompactSupport hψ₀_cpt)).norm.const_mul
              C_out).integrableOn)
            (IntegrableOn.mono_set (hg_int.mul_const η_mol) (sdiff_subset.trans sdiff_subset))
      _ ≤ (∫ y, C_out * ‖h₀ y - ψ₀ y‖) + ∫ y in Ω, g y * η_mol := by
          refine add_le_add ?_ ?_
          · refine setIntegral_le_integral
              ((hh₀_int.sub (hψ₀_cont.1.integrable_of_hasCompactSupport hψ₀_cpt)).norm.const_mul
                C_out)
              (Eventually.of_forall fun y ↦ mul_nonneg hC_out_pos.le (abs_nonneg _))
          · refine setIntegral_mono_set (hg_int.mul_const η_mol)
              (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦
                mul_nonneg (hg_nn y) hη_mol_pos.le)
              (Eventually.of_forall (sdiff_subset.trans sdiff_subset))
      _ = C_out * (∫ y, ‖h₀ y - ψ₀ y‖) + G_tot * η_mol := by
          rw [integral_const_mul, integral_mul_const]
      _ ≤ C_out * η_0 + G_tot * η_mol :=
          add_le_add (mul_le_mul_of_nonneg_left hψ₀_l1 hC_out_pos.le) le_rfl
      _ < ε / 10 + ε / 10 := by
          refine add_lt_add_of_le_of_lt ?_ ?_
          · have h_eq10 : C_out * η_0 = ε / 10 := by
              dsimp [η_0]; field_simp [hC_out_pos.ne']
            exact le_of_eq h_eq10
          · dsimp [η_mol]
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [hG_tot_nn, hε]
      _ = ε / 5 := by ring
  refine ⟨ψ, hψ_cd, hψ_cpt, hψ_tsupp, ?_⟩
  linarith [h_split_1, h_split_2, h_strip_bound, h_split_3, h_ball_bound, h_far_bound,
    h_err1, h_err2, h_err3]

/-- **Subsolution comparison for the Dirichlet Green operator.** If `u ∈ C²(Ω) ∩ C(closure Ω)`
satisfies `u ≤ 0` on `frontier Ω` and `-Δ u ≤ f` on `Ω` with `f` integrable against
`boundaryGreenKernel N Ω x`, then `u x ≤ dirichletGreenOp N Ω f x` for all `x ∈ closure Ω`. -/
theorem le_dirichletGreenOp_of_sub_laplacian {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {u f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_fr : ∀ z ∈ frontier Ω, u z ≤ 0)
    (hf_int : ∀ x ∈ Ω, IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f y) Ω volume)
    (hsub : ∀ y ∈ Ω, -Δ u y ≤ f y) :
    ∀ x ∈ closure Ω, u x ≤ dirichletGreenOp N Ω f x := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨ψ, hψ_cd, hψ_cpt, _, hψ_err⟩ :=
      exists_smooth_compactSupport_approx_boundaryGreenKernel hΩ hxΩ (hf_int x hxΩ) (half_pos hε)
    obtain ⟨w, hw_cont, hw_cd, hw_fr, hw_lap, hw_rep⟩ :=
      exists_poisson_sol_of_contDiff_hasCompactSupport hΩ hψ_cd hψ_cpt
    have hv_cont : ContinuousOn (fun y ↦ u y - w y) (closure Ω) := hu_cont.sub hw_cont
    have hv_cd : ContDiffOn ℝ 2 (fun y ↦ u y - w y) Ω := hu_cd.sub hw_cd
    have hv_fr : ∀ z ∈ frontier Ω, u z - w z ≤ 0 := fun z hz ↦ by
      rw [hw_fr z hz, sub_zero]; exact hu_fr z hz
    have hv_sub : ∀ y ∈ Ω, -Δ (fun z ↦ u z - w z) y ≤ f y - ψ y := by
      intro y hy
      have hu_at : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)
      have hw_at : ContDiffAt ℝ 2 w y := hw_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)
      have hsub_eq : (fun z ↦ u z - w z) = u - w := rfl
      rw [hsub_eq, hu_at.laplacian_sub hw_at]
      linarith [hsub y hy, hw_lap y hy]
    have h_diff_int : ∀ z ∈ Ω,
        IntegrableOn (fun y ↦ boundaryGreenKernel N Ω z y * (f y - ψ y)) Ω volume := by
      intro z hz
      have hψ_z_int : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω z y * ψ y) Ω volume := by
        obtain ⟨M_ψ₀, hM_ψ₀⟩ :=
          (hψ_cpt.isCompact.image hψ_cd.continuous).isBounded.exists_norm_le
        let M_ψ : ℝ := max M_ψ₀ 0 + 1
        refine ((integrableOn_boundaryGreenKernel hΩ hz).mul_const M_ψ).mono'
          ((integrableOn_boundaryGreenKernel hΩ hz).aestronglyMeasurable.mul
            hψ_cd.continuous.aestronglyMeasurable)
          (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boundaryGreenKernel_nonneg hΩ z y)]
        have hψ_le : |ψ y| ≤ M_ψ := by
          by_cases hy : y ∈ tsupport ψ
          · have := hM_ψ₀ (ψ y) ⟨y, hy, rfl⟩
            rw [Real.norm_eq_abs] at this
            exact this.trans ((le_max_left _ _).trans (by linarith))
          · have h0 : ψ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
            rw [h0, abs_zero]; dsimp [M_ψ]; positivity
        exact mul_le_mul_of_nonneg_left hψ_le (boundaryGreenKernel_nonneg hΩ z y)
      have h_eq_sub : (fun y ↦ boundaryGreenKernel N Ω z y * (f y - ψ y)) =
          (fun y ↦ boundaryGreenKernel N Ω z y * f y) -
            (fun y ↦ boundaryGreenKernel N Ω z y * ψ y) := by
        funext y; simp [mul_sub]
      rw [h_eq_sub]
      exact (hf_int z hz).sub hψ_z_int
    have h_pos_bound :=
      le_dirichletGreenOp_posPart_of_sub_laplacian hΩ hv_cont hv_cd hv_fr h_diff_int hv_sub hxΩ
    have h_abs_int :
        IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * |f y - ψ y|) Ω volume := by
      have h_norm :
          IntegrableOn (fun y ↦ ‖boundaryGreenKernel N Ω x y * (f y - ψ y)‖) Ω volume :=
        (h_diff_int x hxΩ).norm
      refine h_norm.congr_fun (fun y _ ↦ ?_) hΩ.isOpen.measurableSet
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boundaryGreenKernel_nonneg hΩ x y)]
    have h_pos_le_abs : dirichletGreenOp N Ω (fun y ↦ max (f y - ψ y) 0) x ≤
        dirichletGreenOp N Ω (fun y ↦ |f y - ψ y|) x := by
      have h_max_int :
          IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * max (f y - ψ y) 0) Ω volume := by
        have h_eq : (fun y ↦ boundaryGreenKernel N Ω x y * max (f y - ψ y) 0) =
            fun y ↦ max (boundaryGreenKernel N Ω x y * (f y - ψ y)) 0 := by
          funext y
          rw [mul_max_of_nonneg (f y - ψ y) 0 (boundaryGreenKernel_nonneg hΩ x y), mul_zero]
        rw [h_eq]; exact (h_diff_int x hxΩ).sup integrableOn_zero
      exact dirichletGreenOp_mono_of_nonneg hΩ h_max_int h_abs_int fun y _ ↦
        max_le (le_abs_self _) (abs_nonneg _)
    have h_neg_diff_int :
        IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * -(f y - ψ y)) Ω volume := by
      have h_eq : (fun y ↦ boundaryGreenKernel N Ω x y * -(f y - ψ y)) =
          -(fun y ↦ boundaryGreenKernel N Ω x y * (f y - ψ y)) := by
        funext y; simp only [Pi.neg_apply]; ring
      rw [h_eq]; exact (h_diff_int x hxΩ).neg
    have h_neg_diff_le_abs : dirichletGreenOp N Ω (fun y ↦ -(f y - ψ y)) x ≤
        dirichletGreenOp N Ω (fun y ↦ |f y - ψ y|) x :=
      dirichletGreenOp_mono_of_nonneg hΩ h_neg_diff_int h_abs_int fun y _ ↦ neg_le_abs _
    have h_op_neg_diff : dirichletGreenOp N Ω ψ x - dirichletGreenOp N Ω f x =
        dirichletGreenOp N Ω (fun y ↦ -(f y - ψ y)) x := by
      have h_eq : (fun y ↦ -(f y - ψ y)) = fun y ↦ ψ y + (-1 : ℝ) * f y := by funext y; ring
      have hψ_x_int : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * ψ y) Ω volume := by
        have h1 : (fun y ↦ boundaryGreenKernel N Ω x y * ψ y) =
            (fun y ↦ boundaryGreenKernel N Ω x y * f y) -
              (fun y ↦ boundaryGreenKernel N Ω x y * (f y - ψ y)) := by
          funext y; simp only [Pi.sub_apply]; ring
        rw [h1]; exact (hf_int x hxΩ).sub (h_diff_int x hxΩ)
      have hneg_f_int :
          IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * ((-1 : ℝ) * f y)) Ω volume := by
        have h2 : (fun y ↦ boundaryGreenKernel N Ω x y * ((-1 : ℝ) * f y)) =
            -(fun y ↦ boundaryGreenKernel N Ω x y * f y) := by
          funext y; simp only [Pi.neg_apply]; ring
        rw [h2]; exact (hf_int x hxΩ).neg
      rw [h_eq, dirichletGreenOp_add hψ_x_int hneg_f_int, dirichletGreenOp_const_mul]
      ring
    have h_abs_val : dirichletGreenOp N Ω (fun y ↦ |f y - ψ y|) x < ε / 2 := by
      rw [dirichletGreenOp_apply]; exact hψ_err
    linarith [hw_rep x hx, h_pos_bound, h_pos_le_abs, h_neg_diff_le_abs, h_op_neg_diff, h_abs_val]
  · have hx_fr : x ∈ frontier Ω := ⟨hx, hΩ.isOpen.interior_eq.symm ▸ hxΩ⟩
    rw [dirichletGreenOp_eq_zero_of_notMem (f := f) hxΩ]
    exact hu_fr x hx_fr

/-- **Supersolution comparison for the Dirichlet Green operator.** If `u ∈ C²(Ω) ∩ C(closure Ω)`
satisfies `0 ≤ u` on `frontier Ω` and `f ≤ -Δ u` on `Ω` with `f` integrable against
`boundaryGreenKernel N Ω x`, then `dirichletGreenOp N Ω f x ≤ u x` for all `x ∈ closure Ω`. -/
theorem dirichletGreenOp_le_of_super_laplacian {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {u f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_fr : ∀ z ∈ frontier Ω, 0 ≤ u z)
    (hf_int : ∀ x ∈ Ω, IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f y) Ω volume)
    (hsuper : ∀ y ∈ Ω, f y ≤ -Δ u y) :
    ∀ x ∈ closure Ω, dirichletGreenOp N Ω f x ≤ u x := by
  have hneg_int : ∀ x ∈ Ω,
      IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * (-f y)) Ω volume := by
    intro x hx
    have h_eq : (fun y ↦ boundaryGreenKernel N Ω x y * (-f y)) =
        -(fun y ↦ boundaryGreenKernel N Ω x y * f y) := by
      funext y; simp [mul_neg]
    rw [h_eq]; exact (hf_int x hx).neg
  have hneg_sub : ∀ y ∈ Ω, -Δ (-u) y ≤ -f y := by
    intro y hy
    have hu_at : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)
    have h_neg_fn : (-u) = (-1 : ℝ) • u := by
      funext z; simp
    rw [h_neg_fn, laplacian_smul (-1 : ℝ) hu_at, smul_eq_mul]
    linarith [hsuper y hy]
  have h_le := le_dirichletGreenOp_of_sub_laplacian hΩ hu_cont.neg hu_cd.neg
    (fun z hz ↦ neg_nonpos.mpr (hu_fr z hz)) hneg_int hneg_sub
  intro x hx
  have h_neg_op : dirichletGreenOp N Ω (fun y ↦ -f y) x = -dirichletGreenOp N Ω f x := by
    have h_eq : (fun y ↦ -f y) = fun y ↦ (-1 : ℝ) * f y := by funext y; ring
    rw [h_eq, dirichletGreenOp_const_mul]
    ring
  have := h_le x hx
  dsimp only [Pi.neg_apply] at this
  linarith

end TauCeti.PDE
