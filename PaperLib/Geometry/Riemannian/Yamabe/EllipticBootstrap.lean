/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.ConformalLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.Connected
import PaperLib.Analysis.Sobolev.SharpSobolev.Sphere
import PaperLib.Analysis.Sobolev.SharpSobolev.SphereMoser
import PaperLib.Geometry.Riemannian.BarrierLaplacian
import PaperLib.Geometry.Riemannian.Yamabe.SchauderBootstrap
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Elliptic Bootstrap and Positivity for Subcritical and Critical Conformal Equations

This module proves Hopf's strong minimum principle and $C^\infty$ elliptic regularity with strict
positivity under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for nonnegative
nontrivial $H^1(M)$ weak solutions of subcritical and critical Yamabe-type semilinear elliptic
equations on closed connected smooth Riemannian manifolds $(M, g)$ of dimension $n > 2$, building
on `PaperLib.Geometry.Riemannian.Yamabe.SchauderBootstrap`.

## Main results

* `PaperLib.ConformalGeometry.eq_zero_or_forall_pos_of_contMDiff_two_laplaceBeltrami_le`: Hopf
  strong minimum principle on connected boundaryless smooth Riemannian manifolds.
* `PaperLib.ConformalGeometry.exists_smooth_pos_of_weak_yamabe_subcritical_or_critical`: smooth
  strictly positive classical solutions from nonnegative nontrivial $H^1(M)$ weak solutions of
  $a_n D(u, \varphi) + \int_M R_g u \varphi \, dV_g = \lambda \int_M u^{p-1} \varphi \, dV_g$
  for $2 < p \le p_n = 2n/(n-2)$, assuming the global critical Sobolev bound on $(M, g)$.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, Berlin, 2001. doi:10.1007/978-3-642-61798-0
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. (N.S.) 17 (1987),
  no. 1, 37–91. doi:10.1090/s0273-0979-1987-15514-5
* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. 11 (1976),
  no. 4, 573–598. doi:10.4310/jdg/1214433725
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
  TauCeti.Manifold TauCeti.MeasureTheory TauCeti.PDE TauCeti.Yamabe TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  RealInnerProductSpace Topology

namespace PaperLib.ConformalGeometry

/-! ### 1. Hopf strong minimum principle on connected Riemannian manifolds -/

/-- **Hopf strong minimum principle on connected smooth Riemannian manifolds.**
If `w : M → ℝ` is `C²` and nonnegative on a connected boundaryless `C^∞` Riemannian manifold
`(M, g)` of dimension `≥ 1`, and satisfies `-Δ_g w + K w ≥ 0` everywhere for a constant `K ≥ 0`,
then either `w ≡ 0` on `M` or `w(x) > 0` for all `x ∈ M`. -/
theorem eq_zero_or_forall_pos_of_contMDiff_two_laplaceBeltrami_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 2 w) (hw_nonneg : ∀ x : M, 0 ≤ w x)
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ x : M, 0 ≤ -laplaceBeltrami I w x + K * w x) :
    (∀ x : M, w x = 0) ∨ (∀ x : M, 0 < w x) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  let Z : Set M := {x : M | w x = 0}
  have hZ_closed : IsClosed Z := isClosed_eq hw.continuous continuous_const
  have hZ_open : IsOpen Z := isOpen_iff_mem_nhds.2 fun x₀ (hwx₀ : w x₀ = 0) ↦ by
    let z₀ := coordToEuc I hn x₀ x₀
    obtain ⟨r, hr, hcl⟩ := nhds_basis_closedBall.mem_iff.1 ((isOpen_coordTarget (I := I) hn x₀)
      |>.mem_nhds (coordToEuc_mem_coordTarget hn (mem_chart_source H x₀)))
    obtain ⟨lam, Λ, β, hlam, hquad, htr, hdrift⟩ :=
      exists_nondivergence_bounds_on_compact (I := I) hn x₀ (isCompact_closedBall z₀ r) hcl
    let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ -w (coordFromEuc I hn x₀ z)
    have hU_tgt : ball z₀ r ⊆ coordTarget I hn x₀ := ball_subset_closedBall.trans hcl
    have hcl_nhds : ∀ z ∈ ball z₀ r, closedBall z₀ r ∈ 𝓝 z := fun _ hz ↦
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have hu_eq : EqOn u (Function.const _ (u z₀)) (ball z₀ r) :=
      eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn isOpen_ball
        (mem_ball_self hr) (convex_ball z₀ r).isPreconnected
        (fun z hz ↦ (contDiffAt_comp_coordFromEuc (I := I) hn (hU_tgt hz) (hw _)).neg)
        (fun z hz ↦ ⟨lam, hlam, Filter.eventually_of_mem (hcl_nhds z hz) fun w' hw' ↦ hquad w' hw'⟩)
        (fun z hz ↦ ⟨Λ, Filter.eventually_map.2 (Filter.eventually_of_mem (hcl_nhds z hz) htr)⟩)
        (fun z hz ↦ ⟨β, Filter.eventually_map.2 (Filter.eventually_of_mem (hcl_nhds z hz) hdrift)⟩)
        (fun _ _ ↦ hK)
        (fun _ _ ↦ ⟨K, Filter.eventually_map.2 (Filter.Eventually.of_forall fun _ ↦ le_rfl)⟩)
        (fun z hz ↦ by
          let y := coordFromEuc I hn x₀ z
          have hΔy := laplaceBeltrami_eq_nondivergence (I := I) hn x₀
            (coordFromEuc_mem_chart_source hn (hU_tgt hz)) (hw y)
          rw [coordToEuc_coordFromEuc hn (hU_tgt hz)] at hΔy
          rw [show fderiv ℝ u z = -fderiv ℝ (w ∘ coordFromEuc I hn x₀) z from fderiv_neg,
            show fderiv ℝ (fderiv ℝ u) z = -fderiv ℝ (fderiv ℝ (w ∘ coordFromEuc I hn x₀)) z by
              rw [show fderiv ℝ u = -(fderiv ℝ (w ∘ coordFromEuc I hn x₀)) from
                funext fun _ ↦ fderiv_neg, fderiv_neg],
            show ∑ i, ∑ j, chartMetricInv I hn x₀ z i j *
                (-fderiv ℝ (fderiv ℝ (w ∘ coordFromEuc I hn x₀)) z)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                (-fderiv ℝ (w ∘ coordFromEuc I hn x₀) z) (chartDrift I hn x₀ z) =
                -laplaceBeltrami I w y by
              rw [hΔy]; simp only [neg_apply, mul_neg, Finset.sum_neg_distrib]; ring]
          change K * (-w y) ≤ -laplaceBeltrami I w y; linarith [hL y])
        (by simp [u, z₀, coordFromEuc_coordToEuc hn (mem_chart_source H x₀), hwx₀])
        (fun z _ ↦ by
          change u z ≤ u z₀
          simp only [u, z₀, coordFromEuc_coordToEuc hn (mem_chart_source H x₀), hwx₀, neg_zero]
          linarith [hw_nonneg (coordFromEuc I hn x₀ z)])
    refine Filter.mem_of_superset ((((contMDiffOn_coordToEuc (I := I) hn x₀).continuousOn)
      |>.isOpen_inter_preimage (chartAt H x₀).open_source isOpen_ball).mem_nhds
        ⟨mem_chart_source H x₀, mem_ball_self hr⟩) fun y hy ↦ by
      have huz := hu_eq hy.2
      simp only [u, z₀, Function.const_apply, coordFromEuc_coordToEuc hn hy.1,
        coordFromEuc_coordToEuc hn (mem_chart_source H x₀), hwx₀, neg_zero, neg_eq_zero] at huz
      exact huz
  rcases isClopen_iff.mp ⟨hZ_closed, hZ_open⟩ with hE | hU
  · exact Or.inr fun x ↦ lt_of_le_of_ne (hw_nonneg x) fun h0 ↦ by
      have : x ∈ Z := h0.symm; rw [hE] at this; exact this
  · exact Or.inl fun x ↦ by have hx : x ∈ Z := hU.symm ▸ mem_univ x; exact hx

/-! ### 2. Local Hölder, chart coordinate, and Moser `L^q` helpers -/
section YamabeHelpers
private lemma locallyIntegrableOn_of_memLp_two {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {W : Opens E} {f : E → F}
    (hf : MemLp f 2 (volume.restrict W.carrier)) : LocallyIntegrableOn f W.carrier volume :=
  fun y hy ↦ by
    obtain ⟨r, hr, hcl⟩ := nhds_basis_closedBall.mem_iff.1 (W.isOpen.mem_nhds hy)
    have : IsFiniteMeasure (volume.restrict (closedBall y r)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall y r).measure_lt_top.ne
    exact ⟨closedBall y r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y hr),
      (hf.mono_measure (Measure.restrict_mono hcl le_rfl)).integrable one_le_two⟩
private lemma holderOnWith_comp_clm {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {K α : ℝ≥0} {f : E → F} {s : Set E} (hf : HolderOnWith K α f s) :
    HolderOnWith (‖L‖₊ * K) α (fun x ↦ L (f x)) s := fun x hx y hy ↦ by
  calc edist (L (f x)) (L (f y)) ≤ ↑‖L‖₊ * edist (f x) (f y) := L.lipschitzWith (f x) (f y)
    _ ≤ ↑‖L‖₊ * (↑K * edist x y ^ (α : ℝ)) := by gcongr; exact hf x hx y hy
    _ = ↑(‖L‖₊ * K) * edist x y ^ (α : ℝ) := by push_cast; ring
private lemma lipschitz_and_bound_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsOpen s) {x : E} {r : ℝ} (hcl : closedBall x r ⊆ s)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f s) :
    ∃ K M : ℝ≥0, LipschitzOnWith K f (closedBall x r) ∧ ∀ y ∈ closedBall x r, |f y| ≤ M := by
  obtain ⟨Md, hMd⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    ((hf.fderiv_of_isOpen hs (m := 0) (by norm_num)).continuousOn.mono hcl)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (hf.continuousOn.mono hcl)
  exact ⟨Real.toNNReal (max Md 0), Real.toNNReal (max M 0),
    (convex_closedBall x r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hf.contDiffAt (hs.mem_nhds (hcl hy))).differentiableAt one_ne_zero)
      fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
        exact (hMd y hy).trans (le_max_left _ _),
    fun y hy ↦ by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]; exact (hM y hy).trans (le_max_left _ _)⟩

private lemma yamabe_forcing_holderOnWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℝ} (hp : 2 < p) {α : ℝ≥0} (hα1 : α ≤ 1)
    {s : Set E} (hs : IsOpen s) {f₁ f₂ u : E → ℝ} {lam : ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ s) (hf₂ : ContDiffOn ℝ 1 f₂ s) (hu : ContDiffOn ℝ 1 u s) :
    ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K α (fun y ↦ f₁ y * (lam * (max (u y) 0) ^ (p - 1) - f₂ y * u y)) U := by
  intro x hx
  obtain ⟨r, hr, hcl⟩ := nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hx)
  obtain ⟨K₁, M₁, hL₁, hB₁⟩ := lipschitz_and_bound_closedBall hs hcl hf₁
  obtain ⟨K₂, M₂, hL₂, hB₂⟩ := lipschitz_and_bound_closedBall hs hcl hf₂
  obtain ⟨Ku, Mu, hLu, hBu⟩ := lipschitz_and_bound_closedBall hs hcl hu
  have hp1 : 0 ≤ p - 1 := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hKpow_nn : 0 ≤ (p - 1) * (Mu : ℝ) ^ (p - 2) := mul_nonneg hp1 (Real.rpow_nonneg Mu.2 _)
  have hstep : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Mu →
      |b ^ (p - 1) - a ^ (p - 1)| ≤ ((p - 1) * (Mu : ℝ) ^ (p - 2)) * (b - a) :=
    fun a b ha hab hbM ↦ by
      obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p - 1))
        (fun t : ℝ ↦ (p - 1) * t ^ (p - 2)) hab (Real.continuous_rpow_const hp1).continuousOn
        fun t ht ↦ by
          have := Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl (by linarith [ht.1]))
          rwa [show p - 1 - 1 = p - 2 by ring] at this
      rw [show b ^ (p - 1) - a ^ (p - 1) = ((p - 1) * c ^ (p - 2)) * (b - a) by
        have hne : b - a ≠ 0 := by linarith
        field_simp [hne] at hc ⊢; linarith, abs_of_nonneg (mul_nonneg
          (mul_nonneg hp1 (Real.rpow_nonneg (by linarith) _)) (by linarith))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) hp2) hp1) (by linarith)
  have hlip_mul : ∀ {g₁ g₂ : E → ℝ} {L₁ L₂ B₁ B₂ : ℝ≥0},
      LipschitzOnWith L₁ g₁ (closedBall x r) → LipschitzOnWith L₂ g₂ (closedBall x r) →
      (∀ y ∈ closedBall x r, |g₁ y| ≤ B₁) → (∀ y ∈ closedBall x r, |g₂ y| ≤ B₂) →
      LipschitzOnWith (B₁ * L₂ + L₁ * B₂) (fun y ↦ g₁ y * g₂ y) (closedBall x r) :=
    fun {g₁ g₂ L₁ L₂ B₁ B₂} hl₁ hl₂ hb₁ hb₂ ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [Real.dist_eq, show g₁ y * g₂ y - g₁ z * g₂ z =
        g₁ y * (g₂ y - g₂ z) + (g₁ y - g₁ z) * g₂ z by ring]
      calc |g₁ y * (g₂ y - g₂ z) + (g₁ y - g₁ z) * g₂ z|
          ≤ |g₁ y| * |g₂ y - g₂ z| + |g₁ y - g₁ z| * |g₂ z| := by
            simpa [abs_mul] using abs_add_le (g₁ y * (g₂ y - g₂ z)) ((g₁ y - g₁ z) * g₂ z)
        _ ≤ B₁ * ((L₂ : ℝ) * dist y z) + ((L₁ : ℝ) * dist y z) * B₂ := by
            gcongr; · exact hb₁ y hy
            · simpa [Real.dist_eq] using hl₂.dist_le_mul y hy z hz
            · simpa [Real.dist_eq] using hl₁.dist_le_mul y hy z hz
            · exact hb₂ z hz
        _ = ((B₁ * L₂ + L₁ * B₂ : ℝ≥0) : ℝ) * dist y z := by push_cast; ring
  have hlip_pow : LipschitzOnWith (Real.toNNReal ((p - 1) * (Mu : ℝ) ^ (p - 2)) * Ku)
      (fun y ↦ (max (u y) 0) ^ (p - 1)) (closedBall x r) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      have hpow : |(max (u y) 0) ^ (p - 1) - (max (u z) 0) ^ (p - 1)| ≤
          ((p - 1) * (Mu : ℝ) ^ (p - 2)) * |max (u y) 0 - max (u z) 0| := by
        rcases lt_trichotomy (max (u y) 0) (max (u z) 0) with hlt | heq | hgt
        · rw [abs_sub_comm (max (u y) 0 ^ _), abs_sub_comm (max (u y) 0),
            abs_of_pos (sub_pos.2 hlt)]
          exact hstep _ _ (le_max_right _ _) hlt (max_le ((le_abs_self _).trans (hBu z hz)) Mu.2)
        · simp [heq]
        · rw [abs_of_pos (sub_pos.2 hgt)]
          exact hstep _ _ (le_max_right _ _) hgt (max_le ((le_abs_self _).trans (hBu y hy)) Mu.2)
      rw [Real.dist_eq, NNReal.coe_mul, mul_assoc, Real.coe_toNNReal _ hKpow_nn]
      exact hpow.trans (mul_le_mul_of_nonneg_left
        ((show |max (u y) 0 - max (u z) 0| ≤ |u y - u z| by
          simpa [Real.dist_eq] using abs_max_sub_max_le_abs (u y) (u z) 0).trans
          (by simpa [Real.dist_eq] using hLu.dist_le_mul y hy z hz)) hKpow_nn)
  have hlip_lam : LipschitzOnWith (‖lam‖₊ * (Real.toNNReal ((p - 1) * (Mu : ℝ) ^ (p - 2)) * Ku))
      (fun y ↦ lam * (max (u y) 0) ^ (p - 1)) (closedBall x r) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc, coe_nnNorm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using hlip_pow.dist_le_mul y hy z hz) (abs_nonneg lam)
  let Mpow : ℝ≥0 := Real.toNNReal ((Mu : ℝ) ^ (p - 1))
  have hB_rhs : ∀ y ∈ closedBall x r,
      |lam * (max (u y) 0) ^ (p - 1) - f₂ y * u y| ≤ (‖lam‖₊ * Mpow + M₂ * Mu : ℝ≥0) :=
    fun y hy ↦ by
      push_cast; rw [Real.norm_eq_abs, show (Mpow : ℝ) = (Mu : ℝ) ^ (p - 1) from
        Real.coe_toNNReal _ (Real.rpow_nonneg Mu.2 _)]
      exact (abs_sub _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
              (max_le ((le_abs_self _).trans (hBu y hy)) Mu.2) hp1) (abs_nonneg lam))
        (by rw [abs_mul]; exact mul_le_mul (hB₂ y hy) (hBu y hy) (abs_nonneg _) M₂.2))
  exact ⟨closedBall x r, closedBall_mem_nhds x hr, _,
    (hlip_mul hL₁ (hlip_lam.sub (hlip_mul hL₂ hLu hB₂ hBu)) hB₁ hB_rhs).holderOnWith_of_norm_le
      (M := M₁ * (‖lam‖₊ * Mpow + M₂ * Mu)) (fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul]; push_cast
        exact mul_le_mul (hB₁ y hy) (hB_rhs y hy) (abs_nonneg _) M₁.2) hα1⟩

private def eucEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (((Module.finBasis ℝ E).reindex (finCongr hdim)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm).toContinuousLinearEquiv

private lemma eucEquiv_finBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (i : Fin (Module.finrank ℝ E)) :
    eucEquiv hdim (Module.finBasis ℝ E i) =
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ (finCongr hdim i) := by
  let b := (Module.finBasis ℝ E).reindex (finCongr hdim)
  rw [show Module.finBasis ℝ E i = b (finCongr hdim i) by simp [b, Basis.reindex_apply]]; ext j
  change (b.equivFun (b (finCongr hdim i))) j =
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (finCongr hdim i)).ofLp j
  rw [Basis.equivFun_self, EuclideanSpace.basisFun_apply, PiLp.single_apply]; simp [eq_comm]

private lemma map_addHaar_eucEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) :
    (Module.finBasis ℝ E).addHaar.map (eucEquiv hdim) =
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let ob := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).reindex (finCongr hdim).symm
  rw [← ob.addHaar_eq_volume, (Module.finBasis ℝ E).map_addHaar (eucEquiv hdim)]
  congr 1; ext i; simp [ob, eucEquiv_finBasis]

private lemma memLp_mul_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    {q : ℝ≥0∞} {C : ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (hg : MemLp g q μ) : MemLp (fun x ↦ f x * g x) q μ :=
  (hg.norm.const_mul C).mono' (hf_meas.mul hg.aestronglyMeasurable)
    (hf_bdd.mono fun x hx ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private lemma memLp_rpow_of_memLp_forall {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {p : ℝ} (hp : 2 < p) (hf_nn : 0 ≤ᵐ[μ] f)
    (hf : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp f q μ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) :
    MemLp (fun x ↦ (f x) ^ (p - 1)) q μ := by
  have hqp : 0 < q.toReal * (p - 1) := mul_pos (ENNReal.toReal_pos hq0 hqtop) (by linarith)
  have hu_q' := hf (ENNReal.ofReal (q.toReal * (p - 1))) ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable (fun x ↦ (f x) ^ (p - 1)) μ :=
    ((hf 2 ENNReal.ofNat_ne_top).aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hqtop hm]
  have hlt : ∫⁻ x, ‖f x‖ₑ ^ (q.toReal * (p - 1)) ∂μ < ⊤ := by
    have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.2 hqp).ne' ENNReal.ofReal_ne_top hu_q'.aestronglyMeasurable).1 hu_q'
    rwa [ENNReal.toReal_ofReal hqp.le] at h1
  rwa [show ∫⁻ x, ‖(f x) ^ (p - 1)‖ₑ ^ q.toReal ∂μ = ∫⁻ x, ‖f x‖ₑ ^ (q.toReal * (p - 1)) ∂μ from
    lintegral_congr_ae (hf_nn.mono fun _ hfx ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hfx _), Real.eNorm_eq_ofReal hfx,
        ← ENNReal.ofReal_rpow_of_nonneg hfx (by linarith : 0 ≤ p - 1), ← ENNReal.rpow_mul,
        mul_comm])]

private lemma weak_eq_restrict_zero_G {n : ℕ} {Ω W : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hW : W ≤ Ω) {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u : W1p volume Ω 2}
    (hweak : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set _), h x * φ x) (ψ : 𝓓(W, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hW u) (W1p.ofTestFunctionₗ volume W 2 ψ) =
      ∫ x in (W : Set _), h x * ψ x := by
  let ψΩ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ ψ
  have hψΩ_eq : (ψΩ : _ → ℝ) = (ψ : _ → ℝ) := funext fun x ↦ by
    simp [ψΩ, TestFunction.monoCLM_apply, hW]
  rw [energyFormH1_restrictL_ofTestFunctionₗ hW a u ψ, hweak ψΩ,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Ω.isOpen.measurableSet.nullMeasurableSet hW
      (Filter.Eventually.of_forall fun x hx ↦ by
        rw [show ψΩ x = 0 by
          rw [hψΩ_eq]; exact image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (ψ.tsupport_subset h),
          mul_zero]), hψΩ_eq]

section ChartBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def cFrom {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) : M := (extChartAt I p).symm ((eucEquiv hdim).symm ξ)

private def cTo {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M) (y : M) :
    EuclideanSpace ℝ (Fin (n + 1)) := eucEquiv hdim (extChartAt I p y)

private def cTgt {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) := (eucEquiv hdim).symm ⁻¹' (extChartAt I p).target

private lemma cFrom_mem_source {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ cTgt (I := I) hdim p) :
    cFrom (I := I) hdim p ξ ∈ (chartAt H p).source := by
  rw [← extChartAt_source (I := I)]; exact (extChartAt I p).map_target hξ

variable [IsManifold I ∞ M]

private lemma cFrom_mem_baseSet {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ cTgt (I := I) hdim p) :
    cFrom (I := I) hdim p ξ ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]; exact cFrom_mem_source (I := I) hdim p hξ

private lemma cFrom_contMDiffOn {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞
      (cFrom (I := I) hdim p) (cTgt (I := I) hdim p) :=
  (contMDiffOn_extChartAt_symm p).comp (eucEquiv hdim).symm.contDiff.contMDiff.contMDiffOn
    fun _ h ↦ h

private lemma cTo_contMDiffOn {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (cTo (I := I) hdim p)
      (chartAt H p).source :=
  (eucEquiv hdim).contDiff.contMDiff.comp_contMDiffOn
    (by simpa [extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := p))

private lemma cOpen_props {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B.carrier ⊆ cTgt (I := I) hdim p) :
    let U : Set M := (chartAt H p).source ∩ cTo (I := I) hdim p ⁻¹' B.carrier
    IsOpen U ∧ U ⊆ (chartAt H p).source ∧ extChartAt I p '' U = (eucEquiv hdim) ⁻¹' B.carrier :=
  ⟨((cTo_contMDiffOn (I := I) hdim p).continuousOn).isOpen_inter_preimage (chartAt H p).open_source
    B.isOpen, inter_subset_left, Set.ext fun y ↦ ⟨fun ⟨_, ⟨_, hxB⟩, h⟩ ↦ h ▸ hxB, fun hy ↦ by
      have ht : y ∈ (extChartAt I p).target := by
        simpa [cTgt] using hB hy
      refine ⟨(extChartAt I p).symm y,
        ⟨by simpa [extChartAt_source] using (extChartAt I p).map_target ht, ?_⟩,
        (extChartAt I p).right_inv ht⟩
      change eucEquiv hdim (extChartAt I p ((extChartAt I p).symm y)) ∈ B.carrier
      rw [(extChartAt I p).right_inv ht]; exact hy⟩⟩

private lemma exists_lifted_testFunction [T2Space M] {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (p : M) {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B.carrier ⊆ cTgt (I := I) hdim p)
    (φ : 𝓓(B, ℝ)) :
    ∃ Φ : C^∞⟮I, M; ℝ⟯, tsupport Φ ⊆ (chartAt H p).source ∩ cTo (I := I) hdim p ⁻¹' B.carrier ∧
      ∀ ξ ∈ B.carrier, Φ (cFrom (I := I) hdim p ξ) = φ ξ := by
  let L := eucEquiv hdim
  have hsupp : tsupport (⇑φ ∘ ⇑L) = L.symm '' tsupport (φ : _ → ℝ) := by
    rw [tsupport, show Function.support (⇑φ ∘ ⇑L) = L.toHomeomorph ⁻¹' Function.support (φ : _ → ℝ)
      from rfl, ← L.toHomeomorph.preimage_closure]
    exact Set.ext fun y ↦ ⟨fun hy ↦ ⟨L y, hy, L.symm_apply_apply y⟩,
      fun ⟨ξ, hξ, h⟩ ↦ h ▸ by simpa [tsupport] using hξ⟩
  obtain ⟨Φfun, hΦ_cd, _, hΦ_supp, hΦ_eq⟩ := exists_contMDiff_comp_extChartAt_symm_eq (I := I)
    (c := p) (φ.contDiff.comp L.contDiff)
    (by rw [HasCompactSupport, hsupp]; exact φ.hasCompactSupport.isCompact.image L.symm.continuous)
    (by rw [hsupp]; rintro _ ⟨ξ, hξ, rfl⟩; exact hB (φ.tsupport_subset hξ))
  refine ⟨⟨Φfun, hΦ_cd⟩, hΦ_supp.trans fun _ ⟨y, h1, h2⟩ ↦ ?_, fun ξ hξ ↦ by
    simpa [cFrom, L] using hΦ_eq (L.symm ξ) (hB hξ)⟩
  rw [hsupp] at h1; rcases h1 with ⟨ξ', hξ', rfl⟩; subst h2
  have ht : L.symm ξ' ∈ (extChartAt I p).target := hB (φ.tsupport_subset hξ')
  refine ⟨by simpa [extChartAt_source] using (extChartAt I p).map_target ht, ?_⟩
  change L (extChartAt I p ((extChartAt I p).symm (L.symm ξ'))) ∈ B.carrier
  rw [(extChartAt I p).right_inv ht, L.apply_symm_apply]; exact φ.tsupport_subset hξ'

end ChartBase

section ManifoldChartHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def cDens {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  chartVolumeDensity (I := I) p (cFrom (I := I) hdim p ξ)

private def cDivA {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  cDens (I := I) hdim p ξ • (chartInvGramMatrix (I := I) p (cFrom (I := I) hdim p ξ)).submatrix
    (finCongr hdim).symm (finCongr hdim).symm

private lemma cDens_pos {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ cTgt (I := I) hdim p) :
    0 < cDens (I := I) hdim p ξ := chartVolumeDensity_pos p (cFrom_mem_baseSet hdim p hξ)

private lemma cDens_contDiffOn [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M) :
    ContDiffOn ℝ ∞ (cDens (I := I) hdim p) (cTgt (I := I) hdim p) :=
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : WithTop ℕ∞)) p)
    |>.comp (cFrom_contMDiffOn hdim p) fun _ h ↦ cFrom_mem_baseSet hdim p h)

private lemma cDivA_contDiffOn_and_elliptic
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKsub : K ⊆ cTgt (I := I) hdim p) :
    (∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ cDivA (I := I) hdim p ξ i j) (cTgt (I := I) hdim p)) ∧
    ∃ lam Lam : ℝ, UniformlyEllipticOn K (cDivA (I := I) hdim p) lam Lam := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hcd : ∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ cDivA (I := I) hdim p ξ i j) (cTgt (I := I) hdim p) :=
    fun i j ↦ (cDens_contDiffOn (I := I) hdim p).mul (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := (∞ : WithTop ℕ∞)) p
        ((finCongr hdim).symm i) ((finCongr hdim).symm j)).comp (cFrom_contMDiffOn hdim p)
        fun _ h ↦ cFrom_mem_baseSet hdim p h))
  exact ⟨hcd, exists_uniformlyEllipticOn_of_compact_posDef hK
    (fun i j ↦ (hcd i j).continuousOn.mono hKsub) fun ξ hξ ↦ posDef_smul_of_pos
      (posDef_submatrix_of_posDef (by
        rw [chartInvGramMatrix_def]
        exact posDef_inv_of_posDef (posDef_chartGramMatrix (I := I) p
          (cFrom_mem_baseSet hdim p (hKsub hξ))))
        (finCongr hdim).symm) (cDens_pos hdim p (hKsub hξ))⟩

variable [I.Boundaryless]

private lemma inner_mgradient_cFrom {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {y : M} (hy : y ∈ (chartAt H p).source) (u v : C^∞⟮I, M; ℝ⟯) :
    let ξ := cTo (I := I) hdim p y
    inner ℝ (mgradient I u y) (mgradient I v y) = (∇ (v ∘ cFrom (I := I) hdim p) ξ).ofLp ⬝ᵥ
      ((chartInvGramMatrix (I := I) p y).submatrix (finCongr hdim).symm (finCongr hdim).symm *ᵥ
        (∇ (u ∘ cFrom (I := I) hdim p) ξ).ofLp) := by
  intro ξ
  have hsymm : (chartInvGramMatrix (I := I) p y)ᵀ = chartInvGramMatrix (I := I) p y := by
    rw [chartInvGramMatrix_def, Matrix.transpose_nonsing_inv,
      show (chartGramMatrix (I := I) p y)ᵀ = chartGramMatrix (I := I) p y from by
        ext i j; simp only [Matrix.transpose_apply, chartGramMatrix_apply]
        exact real_inner_comm _ _]
  have hcoord : ∀ (w : C^∞⟮I, M; ℝ⟯) (j : Fin (n + 1)),
      inner ℝ (chartLocalFrame (I := I) p ((finCongr hdim).symm j) y) (mgradient I w y) =
        (∇ (w ∘ cFrom (I := I) hdim p) ξ).ofLp j := fun w j ↦ by
    have hdiff : DifferentiableAt ℝ (w ∘ (extChartAt I p).symm) ((eucEquiv hdim).symm ξ) := by
      rw [show (eucEquiv hdim).symm ξ = extChartAt I p y by simp [ξ, cTo]]
      have hs := mdifferentiableWithinAt_extChartAt_symm (I := I)
        ((extChartAt I p).map_source (by rwa [extChartAt_source]))
      rw [I.range_eq_univ, mdifferentiableWithinAt_univ] at hs
      exact mdifferentiableAt_iff_differentiableAt.1 ((((extChartAt I p).left_inv
        (by rwa [extChartAt_source])).symm ▸ w.contMDiff.mdifferentiable (by simp) y).comp _ hs)
    rw [inner_mgradient_right, mvfderiv_chartLocalFrame (I := I) p hy
      (w.contMDiff.mdifferentiable (by simp) y) ((finCongr hdim).symm j),
      ← EuclideanSpace.basisFun_inner (Fin (n + 1)) ℝ _ j, real_inner_comm]
    simp only [gradient, InnerProductSpace.toDual_symm_apply]
    change _ = fderiv ℝ ((w ∘ (extChartAt I p).symm) ∘ (eucEquiv hdim).symm) ξ _
    rw [(hdiff.hasFDerivAt.comp ξ (eucEquiv hdim).symm.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ξ, cTo,
      ContinuousLinearEquiv.symm_apply_apply]
    congr 1; exact ((eucEquiv hdim).symm_apply_eq.2
      ((eucEquiv_finBasis hdim ((finCongr hdim).symm j)).symm.trans (by simp))).symm
  conv_lhs => rw [← (sum_inner_chartDualFrame_smul (I := I) p hy (mgradient I u y)).2]
  rw [sum_inner, ← Equiv.sum_comp (finCongr hdim).symm]
  simp only [real_inner_smul_left, chartDualFrame_apply, sum_inner,
    ← Equiv.sum_comp (finCongr hdim).symm, hcoord u, hcoord v, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := congrFun (congrFun hsymm ((finCongr hdim).symm j)) ((finCongr hdim).symm k)
  simp only [Matrix.transpose_apply] at h1; rw [h1]; ring

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma continuous_laplaceBeltrami_of_contMDiff_two {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 2 w) :
    Continuous (laplaceBeltrami I w) :=
  continuous_iff_continuousAt.2 fun x₀ ↦ by
    have hcd2 : ContDiffOn ℝ 2 (w ∘ coordFromEuc I hdim x₀) (coordTarget I hdim x₀) := fun _ hz ↦
      (contDiffAt_comp_coordFromEuc (I := I) hdim hz (hw _)).contDiffWithinAt
    have hF_cont : ContinuousOn (fun z ↦ ∑ i, ∑ j, chartMetricInv I hdim x₀ z i j *
        fderiv ℝ (fderiv ℝ (w ∘ coordFromEuc I hdim x₀)) z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        fderiv ℝ (w ∘ coordFromEuc I hdim x₀) z (chartDrift I hdim x₀ z))
        (coordTarget I hdim x₀) :=
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        ((contDiffOn_chartMetricInv_entry (I := I) hdim x₀ i j).continuousOn).mul
          (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
            (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous)
            |>.comp_continuousOn (((hcd2.fderiv_of_isOpen (isOpen_coordTarget (I := I) hdim x₀)
              (m := 1) (by norm_num)).fderiv_of_isOpen (isOpen_coordTarget (I := I) hdim x₀)
              (m := 0) (by norm_num)).continuousOn))).add
        ((hcd2.fderiv_of_isOpen (isOpen_coordTarget (I := I) hdim x₀) (m := 1)
          (by norm_num)).continuousOn.clm_apply (continuousOn_chartDrift (I := I) hdim x₀))
    exact ((hF_cont.continuousAt ((isOpen_coordTarget (I := I) hdim x₀).mem_nhds
      (coordToEuc_mem_coordTarget hdim (mem_chart_source H x₀)))).comp
      ((contMDiffOn_coordToEuc (I := I) hdim x₀).continuousOn.continuousAt
        ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)))).congr
      (Filter.eventually_of_mem ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
        fun y hy ↦ (laplaceBeltrami_eq_nondivergence (I := I) hdim x₀ hy (hw y)).symm)

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma setIntegral_cOpen_eq {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B.carrier ⊆ cTgt (I := I) hdim p)
    (g : M → ℝ) :
    ∫ x in (chartAt H p).source ∩ cTo (I := I) hdim p ⁻¹' B.carrier, g x ∂riemannianVolume I M =
      ∫ ξ in B.carrier, cDens (I := I) hdim p ξ * g (cFrom (I := I) hdim p ξ) := by
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hUo, hUsrc, hUimg⟩ := cOpen_props (I := I) hdim p hB
  have hmeasL : MeasurableEmbedding (eucEquiv hdim) :=
    (eucEquiv hdim).toHomeomorph.measurableEmbedding
  have hchg := hmeasL.setIntegral_map (μ := (Module.finBasis ℝ E).addHaar)
    (fun ξ ↦ cDens (I := I) hdim p ξ * g (cFrom (I := I) hdim p ξ)) B.carrier
  rw [map_addHaar_eucEquiv hdim] at hchg
  rw [setIntegral_riemannianVolume_of_subset hUsrc hUo.measurableSet g, hUimg, hchg]
  exact setIntegral_congr_fun (B.isOpen.measurableSet.preimage hmeasL.measurable) fun _ _ ↦ by
    simp [cDens, cFrom, smul_eq_mul]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma setLIntegral_cOpen_eq {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B.carrier ⊆ cTgt (I := I) hdim p)
    (g : M → ℝ≥0∞) :
    ∫⁻ x in (chartAt H p).source ∩ cTo (I := I) hdim p ⁻¹' B.carrier, g x ∂riemannianVolume I M =
      ∫⁻ ξ in B.carrier,
        ENNReal.ofReal (cDens (I := I) hdim p ξ) * g (cFrom (I := I) hdim p ξ) := by
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hUo, hUsrc, hUimg⟩ := cOpen_props (I := I) hdim p hB
  have hmeasL : MeasurableEmbedding (eucEquiv hdim) :=
    (eucEquiv hdim).toHomeomorph.measurableEmbedding
  have hBm : MeasurableSet B.carrier := B.isOpen.measurableSet
  rw [setLIntegral_riemannianVolume_of_subset hUsrc hUo.measurableSet g, hUimg,
    ← lintegral_indicator (hBm.preimage hmeasL.measurable),
    ← lintegral_indicator hBm, ← map_addHaar_eucEquiv hdim, hmeasL.lintegral_map]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : eucEquiv hdim y ∈ B.carrier
  · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (mem_preimage.2 hy), cDens, cFrom,
      ContinuousLinearEquiv.symm_apply_apply]
  · simp only [Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (show y ∉ (eucEquiv hdim) ⁻¹' B.carrier from hy)]

omit [I.Boundaryless] in
private lemma ae_comp_cFrom {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B.carrier ⊆ cTgt (I := I) hdim p)
    {P : M → Prop} (hP : ∀ᵐ x ∂riemannianVolume I M, P x) :
    ∀ᵐ ξ ∂volume.restrict B.carrier, P (cFrom (I := I) hdim p ξ) := by
  let S : Set M := toMeasurable (riemannianVolume I M) {x | ¬P x}
  have hS_meas := measurableSet_toMeasurable (riemannianVolume I M) {x | ¬P x}
  have h0 : ∫⁻ ξ in B.carrier, ENNReal.ofReal (cDens (I := I) hdim p ξ) *
      S.indicator 1 (cFrom (I := I) hdim p ξ) = 0 := by
    rw [← setLIntegral_cOpen_eq hdim p hB (S.indicator 1)]
    exact nonpos_iff_eq_zero.1 ((setLIntegral_le_lintegral _ _).trans
      (by rw [lintegral_indicator_one hS_meas, measure_toMeasurable]; simpa [ae_iff] using hP))
  have hmeas_ind : AEMeasurable (fun ξ ↦ ENNReal.ofReal (cDens (I := I) hdim p ξ) *
      S.indicator 1 (cFrom (I := I) hdim p ξ)) (volume.restrict B.carrier) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn ((cDens_contDiffOn (I := I) hdim p).continuousOn
      |>.mono hB)).aemeasurable B.isOpen.measurableSet).mul
      ((measurable_const.indicator hS_meas).comp_aemeasurable
        (((cFrom_contMDiffOn (I := I) hdim p).continuousOn.mono hB).aemeasurable
          B.isOpen.measurableSet))
  filter_upwards [(lintegral_eq_zero_iff' hmeas_ind).1 h0, ae_restrict_mem B.isOpen.measurableSet]
    with ξ hξ hξB
  by_contra hnot
  have hmem : cFrom (I := I) hdim p ξ ∈ S := subset_toMeasurable _ _ hnot
  simp only [Pi.zero_apply, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
    ENNReal.ofReal_eq_zero] at hξ
  exact (cDens_pos hdim p (hB hξB)).not_ge hξ

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma ae_eq_on_cOpen_of_ae_eq_cFrom {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B.carrier ⊆ cTgt (I := I) hdim p)
    {f g : M → ℝ} (hf : AEStronglyMeasurable f (riemannianVolume I M))
    (hg : ContinuousOn g ((chartAt H p).source ∩ cTo (I := I) hdim p ⁻¹' B.carrier))
    (hchart : (fun ξ ↦ f (cFrom (I := I) hdim p ξ)) =ᵐ[volume.restrict B.carrier]
      fun ξ ↦ g (cFrom (I := I) hdim p ξ)) :
    ∀ᵐ z ∂riemannianVolume I M,
      z ∈ (chartAt H p).source ∩ cTo (I := I) hdim p ⁻¹' B.carrier → f z = g z := by
  let U := (chartAt H p).source ∩ cTo (I := I) hdim p ⁻¹' B.carrier
  have hUo := (cOpen_props (I := I) hdim p hB).1
  refine (ae_restrict_iff' hUo.measurableSet).1
    (((lintegral_eq_zero_iff' (f := Set.indicator {z' | f z' ≠ g z'} (fun _ ↦ (1 : ℝ≥0∞))) ?_).1
      ?_).mono fun _ hz ↦ by by_contra hne; simp [Set.indicator, hne] at hz)
  · rw [show Set.indicator {z' | f z' ≠ g z'} (fun _ ↦ (1 : ℝ≥0∞)) =
      fun z' ↦ Set.indicator {s : ℝ | s ≠ 0} (fun _ ↦ (1 : ℝ≥0∞)) (f z' - g z') from
        funext fun z' ↦ by simp [Set.indicator, sub_ne_zero]]
    exact (measurable_const.indicator isOpen_ne.measurableSet).comp_aemeasurable
      (((hf.mono_measure Measure.restrict_le_self).sub
        (hg.aestronglyMeasurable hUo.measurableSet)).aemeasurable)
  · rw [setLIntegral_cOpen_eq hdim p hB]
    have hae0 : (fun ξ ↦ ENNReal.ofReal (cDens (I := I) hdim p ξ) *
        Set.indicator {z' | f z' ≠ g z'} (fun _ ↦ (1 : ℝ≥0∞)) (cFrom (I := I) hdim p ξ)) =ᵐ[
        volume.restrict B.carrier] 0 := hchart.mono fun _ h ↦ by simp [Set.indicator, h]
    exact (lintegral_eq_zero_iff' (aemeasurable_const.congr hae0.symm)).2 hae0

omit [I.Boundaryless] in
private lemma memLp_comp_cFrom {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB_cpt : IsCompact (closure B.carrier))
    (hB_cl : closure B.carrier ⊆ cTgt (I := I) hdim p) {f : M → ℝ} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) (hf : MemLp f q (riemannianVolume I M)) :
    MemLp (fun ξ ↦ f (cFrom (I := I) hdim p ξ)) q (volume.restrict B.carrier) := by
  have hB_tgt := subset_closure.trans hB_cl
  obtain ⟨c, hc, hdens_ge⟩ : ∃ c > 0, ∀ ξ ∈ B.carrier, c ≤ cDens (I := I) hdim p ξ := by
    by_cases hne : (closure B.carrier).Nonempty
    · obtain ⟨ξ₀, hξ₀, hmin⟩ := hB_cpt.exists_isMinOn hne
        ((cDens_contDiffOn (I := I) hdim p).continuousOn.mono hB_cl)
      exact ⟨cDens (I := I) hdim p ξ₀, cDens_pos hdim p (hB_cl hξ₀),
        fun _ h ↦ hmin (subset_closure h)⟩
    · exact ⟨1, one_pos, fun ξ hξ ↦ absurd ⟨ξ, subset_closure hξ⟩ hne⟩
  have hmeas : AEStronglyMeasurable (fun ξ ↦ f (cFrom (I := I) hdim p ξ))
      (volume.restrict B.carrier) := by
    obtain ⟨g, hg, hfg⟩ := hf.aestronglyMeasurable
    exact ((hg.measurable.comp_aemeasurable (((cFrom_contMDiffOn (I := I) hdim p).continuousOn.mono
      hB_tgt).aemeasurable B.isOpen.measurableSet)).aestronglyMeasurable).congr
      (ae_comp_cFrom hdim p hB_tgt hfg.symm)
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hqtop hmeas]
  have h1 : ENNReal.ofReal c * ∫⁻ ξ in B.carrier, ‖f (cFrom (I := I) hdim p ξ)‖ₑ ^ q.toReal ≤
      ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂riemannianVolume I M := by
    calc ENNReal.ofReal c * ∫⁻ ξ in B.carrier, ‖f (cFrom (I := I) hdim p ξ)‖ₑ ^ q.toReal
        ≤ ∫⁻ ξ in B.carrier, ENNReal.ofReal (cDens (I := I) hdim p ξ) *
            ‖f (cFrom (I := I) hdim p ξ)‖ₑ ^ q.toReal := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono' B.isOpen.measurableSet fun ξ hξ ↦ by gcongr; exact hdens_ge ξ hξ
      _ ≤ ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂riemannianVolume I M := by
          rw [← setLIntegral_cOpen_eq hdim p hB_tgt (fun x ↦ ‖f x‖ₑ ^ q.toReal)]
          exact setLIntegral_le_lintegral _ _
  exact lt_of_le_of_lt (by
    calc ∫⁻ ξ in B.carrier, ‖f (cFrom (I := I) hdim p ξ)‖ₑ ^ q.toReal
        = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c *
            ∫⁻ ξ in B.carrier, ‖f (cFrom (I := I) hdim p ξ)‖ₑ ^ q.toReal) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂riemannianVolume I M := by gcongr)
    (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hc))
      ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hqtop hf.aestronglyMeasurable).1 hf))

private lemma chart_dirichletForm_eq {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB_cpt : IsCompact (closure B.carrier))
    (hB_cl : closure B.carrier ⊆ cTgt (I := I) hdim p) (TB : SobolevH1 I M →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u0 : C^∞⟮I, M; ℝ⟯,
      (W1p.gradient (TB (SobolevH1.ofSmooth u0)) : _ → _) =ᵐ[volume.restrict B.carrier]
        ∇ (u0 ∘ cFrom (I := I) hdim p))
    (u : SobolevH1 I M) (φ : 𝓓(B, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_supp : tsupport Φ ⊆ (chartAt H p).source ∩ cTo (I := I) hdim p ⁻¹' B.carrier)
    (hΦ_eq : ∀ ξ ∈ B.carrier, Φ (cFrom (I := I) hdim p ξ) = φ ξ) :
    SobolevH1.dirichletForm u (SobolevH1.ofSmooth Φ) =
      energyFormH1 (cDivA (I := I) hdim p) 0 0 (TB u) (W1p.ofTestFunctionₗ volume B 2 φ) := by
  have hB_tgt := subset_closure.trans hB_cl
  have ha_memLp : MemLp (fun ξ ↦ energyIntegrand (cDivA (I := I) hdim p ξ)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) ξ)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ)) ⊤ (volume.restrict B.carrier) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt
      ((continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
        ((cDivA_contDiffOn_and_elliptic (I := I) hdim p hB_cpt hB_cl).1 i j).continuousOn).mono
        hB_cl)
      continuousOn_const continuousOn_const
  rw [← energyFormH1L_apply ha_memLp]
  refine SobolevH1.induction_on u (isClosed_eq
    ((SobolevH1.dirichletForm.flip (SobolevH1.ofSmooth Φ)).continuous)
    (((energyFormH1L ha_memLp).flip (W1p.ofTestFunctionₗ volume B 2 φ)).comp TB).continuous)
    fun u0 ↦ ?_
  simp only [energyFormH1L_apply, SobolevH1.dirichletForm_ofSmooth]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (chartAt H p).source ∩ cTo (I := I) hdim p ⁻¹' B.carrier) fun x hx ↦ by
      rw [mgradient_eq_zero_iff.2 ((notMem_tsupport_iff_eventuallyEq.1
        fun h ↦ hx (hΦ_supp h)).mvfderiv_eq.trans mvfderiv_zero), inner_zero_right],
    setIntegral_cOpen_eq hdim p hB_tgt, energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [hTB_grad u0, W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := B) (p := 2) φ
    ▸ gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ,
    ae_restrict_mem B.isOpen.measurableSet] with ξ hgu hgφ hξB
  have hinner := inner_mgradient_cFrom (I := I) hdim p (cFrom_mem_source hdim p (hB_tgt hξB)) u0 Φ
  dsimp only at hinner
  rw [show cTo (I := I) hdim p (cFrom (I := I) hdim p ξ) = ξ by
    change eucEquiv hdim (extChartAt I p ((extChartAt I p).symm ((eucEquiv hdim).symm ξ))) = ξ
    rw [(extChartAt I p).right_inv (hB_tgt hξB), ContinuousLinearEquiv.apply_symm_apply]] at hinner
  have hev : (Φ ∘ cFrom (I := I) hdim p) =ᶠ[𝓝 ξ] (φ : _ → ℝ) :=
    Filter.eventually_of_mem (B.isOpen.mem_nhds hξB) fun y hy ↦ hΦ_eq y hy
  rw [hinner, show ∇ (Φ ∘ cFrom (I := I) hdim p) ξ = ∇ (φ : _ → ℝ) ξ by
    simp only [gradient, hev.fderiv_eq]]
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    matrixBilinearForm_apply, hgu, hgφ]
  simp [cDivA, Matrix.smul_mulVec]

variable [T2Space M]

private lemma eq_zero_of_integral_mul_smooth_eq_zero {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {r : M → ℝ} (hr : Continuous r)
    (hzero : ∀ φ : C^∞⟮I, M; ℝ⟯, ∫ x, r x * φ x ∂riemannianVolume I M = 0) :
    ∀ x : M, r x = 0 := by
  intro x₀; by_contra hne
  wlog hpos : 0 < r x₀ generalizing r
  · exact this hr.neg (fun φ ↦ by simpa [neg_mul, integral_neg] using hzero φ)
      (neg_ne_zero.2 hne) (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hne))
  let z₀ := cTo (I := I) hdim x₀ x₀
  have hz₀_tgt : z₀ ∈ cTgt (I := I) hdim x₀ := by simp [z₀, cTo, cTgt]
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_ball.mem_iff.1
    (((hr.comp_continuousOn (cFrom_contMDiffOn (I := I) hdim x₀).continuousOn).isOpen_inter_preimage
      ((isOpen_extChartAt_target x₀).preimage (eucEquiv hdim).symm.continuous) isOpen_Ioi).mem_nhds
      ⟨hz₀_tgt, by simpa [z₀, cFrom, cTo, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
        using hpos⟩)
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball z₀ ρ, isOpen_ball⟩
  have hB_tgt : B.carrier ⊆ cTgt (I := I) hdim x₀ := hball.trans inter_subset_left
  let χ : ContDiffBump z₀ := ⟨ρ / 4, ρ / 2, by linarith, by linarith⟩
  let φB : 𝓓(B, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport,
    χ.tsupport_eq.symm ▸ closedBall_subset_ball (by change ρ / 2 < ρ; linarith)⟩
  obtain ⟨Φ, hΦ_supp, hΦ_eq⟩ := exists_lifted_testFunction (I := I) hdim x₀ hB_tgt φB
  have hint0 := hzero Φ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (chartAt H x₀).source ∩ cTo (I := I) hdim x₀ ⁻¹' B.carrier) fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦ_supp h), mul_zero],
    setIntegral_cOpen_eq hdim x₀ hB_tgt] at hint0
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun ξ ↦
    cDens (I := I) hdim x₀ ξ * (r (cFrom (I := I) hdim x₀ ξ) * φB ξ)
  have hg_cont : ContinuousOn g B.carrier :=
    ((cDens_contDiffOn (I := I) hdim x₀).continuousOn.mono hB_tgt).mul ((hr.comp_continuousOn
      ((cFrom_contMDiffOn (I := I) hdim x₀).continuousOn.mono hB_tgt)).mul
      φB.continuous.continuousOn)
  have hg_int : IntegrableOn g B.carrier volume :=
    (Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun ξ ↦ by
      by_cases hξ : ξ ∈ B.carrier
      · exact hg_cont.continuousAt (B.isOpen.mem_nhds hξ)
      · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hξ
          (((tsupport_mul_subset_right.trans tsupport_mul_subset_right).trans φB.tsupport_subset)
            h)).symm)
      (φB.hasCompactSupport.mul_left.mul_left)).integrableOn
  have hint_pos : 0 < ∫ ξ in B.carrier, g ξ :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem B.isOpen.measurableSet
      fun ξ hξ ↦ mul_nonneg (cDens_pos hdim x₀ (hB_tgt hξ)).le
        (mul_nonneg (hball hξ).2.le (χ.nonneg' ξ))) hg_int).2
      (lt_of_lt_of_le ((hg_cont.isOpen_inter_preimage B.isOpen isOpen_Ioi).measure_pos volume
        ⟨z₀, mem_ball_self hρ, mul_pos (cDens_pos hdim x₀ hz₀_tgt) (mul_pos (hball (mem_ball_self
          hρ)).2 (by simp [φB, χ.one_of_mem_closedBall (mem_closedBall_self
            (by linarith : (0 : ℝ) ≤ ρ / 4))]))⟩) (measure_mono fun ξ hξ ↦ ⟨ne_of_gt hξ.2, hξ.1⟩))
  have heq : ∫ ξ in B.carrier, cDens (I := I) hdim x₀ ξ *
      (r (cFrom (I := I) hdim x₀ ξ) * Φ (cFrom (I := I) hdim x₀ ξ)) = ∫ ξ in B.carrier, g ξ :=
    setIntegral_congr_fun B.isOpen.measurableSet fun ξ hξ ↦ by rw [hΦ_eq ξ hξ]
  linarith

private lemma dirichletForm_eq_integral_neg_laplaceBeltrami_mul {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (u : SobolevH1 I M) (φ : C^∞⟮I, M; ℝ⟯) :
    SobolevH1.dirichletForm u (SobolevH1.ofSmooth φ) =
      ∫ x, (-laplaceBeltrami I φ x) * SobolevH1.toLp u x ∂riemannianVolume I M := by
  have hΔ_cont := (continuous_laplaceBeltrami_of_contMDiff_two (I := I) hdim
    (φ.contMDiff.of_le (by simp))).neg
  obtain ⟨MΔ, hMΔ⟩ := isCompact_univ.exists_bound_of_continuousOn hΔ_cont.continuousOn
  have hΔ_memLp : MemLp (fun x ↦ -laplaceBeltrami I φ x) 2 (riemannianVolume I M) :=
    MemLp.of_bound hΔ_cont.aestronglyMeasurable MΔ
      (Filter.Eventually.of_forall fun x ↦ hMΔ x (mem_univ x))
  let f_lp := hΔ_memLp.toLp (fun x ↦ -laplaceBeltrami I φ x)
  rw [show SobolevH1.dirichletForm u (SobolevH1.ofSmooth φ) = ⟪f_lp, SobolevH1.toLp u⟫_ℝ from
    SobolevH1.induction_on u (isClosed_eq
      ((SobolevH1.dirichletForm.flip (SobolevH1.ofSmooth φ)).continuous)
      ((innerSL ℝ f_lp).comp SobolevH1.toLp).continuous) fun v ↦ by
      rw [SobolevH1.dirichletForm_ofSmooth, L2.inner_def,
        show ∫ x, inner ℝ (mgradient I v x) (mgradient I φ x) ∂riemannianVolume I M =
          -∫ x, v x * laplaceBeltrami I φ x ∂riemannianVolume I M by
          rw [integral_mul_laplaceBeltrami (I := I) (f := v) (g := φ) (v.contMDiff.of_le (by simp))
            (HasCompactSupport.of_compactSpace _) (φ.contMDiff.of_le (by simp))]; ring,
        ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hΔ_memLp.coeFn_toLp, (Lp.ext_iff.1 (SobolevH1.toLp_ofSmooth v)).trans
        (ContinuousMap.coeFn_toLp _ _)] with x (h1 : f_lp x = _)
          (h2 : SobolevH1.toLp (SobolevH1.ofSmooth v) x = _)
      simp only [RCLike.inner_apply, conj_trivial, h1, h2]; change -(v x * _) = v x * -_; ring,
    L2.inner_def]
  exact integral_congr_ae (hΔ_memLp.coeFn_toLp.mono fun _ (h1 : f_lp _ = _) ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, h1, mul_comm])

private lemma memLp_forall_of_weak_yamabe (hdim : 2 < Module.finrank ℝ E)
    {p : ℝ} (hp_gt : 2 < p) (hp_le : p ≤ criticalExponent (Module.finrank ℝ E))
    {lam : ℝ} {u : SobolevH1 I M} (hu_nonneg : 0 ≤ᵐ[riemannianVolume I M] SobolevH1.toLp u)
    (hSob : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧ ∀ w : SobolevH1 I M,
      MemLp (SobolevH1.toLp w) (ENNReal.ofReal (criticalExponent (Module.finrank ℝ E)))
        (riemannianVolume I M) ∧
      C₁ * (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (Module.finrank ℝ E)
          ∂riemannianVolume I M) ^ (2 / criticalExponent (Module.finrank ℝ E)) ≤
        SobolevH1.dirichletForm w w + C₂ * ∫ x, (SobolevH1.toLp w x) ^ 2 ∂riemannianVolume I M)
    (hPDE : ∀ φ : SobolevH1 I M,
      conformalCoefficient (Module.finrank ℝ E) * SobolevH1.dirichletForm u φ +
        ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
            SobolevH1.toLp u x * SobolevH1.toLp φ x ∂riemannianVolume I M =
        lam * ∫ x, (SobolevH1.toLp u x) ^ (p - 1) * SobolevH1.toLp φ x ∂riemannianVolume I M) :
    ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp (SobolevH1.toLp u) q (riemannianVolume I M) := by
  let dV := riemannianVolume I M; let pn := criticalExponent (Module.finrank ℝ E)
  let Rscal := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
  have hR_cont := CovariantDerivative.continuous_scalarCurvature
    (CovariantDerivative.leviCivitaConnection I M)
  have hpn_gt : 2 < pn := by
    have h1 : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
    rw [show pn = 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) from
      criticalExponent_def _, lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨C₁, C₂, hC₁, hC₂, hSob'⟩ := hSob
  have hSob_moser : ∃ C > 0, ∀ v : SobolevH1 I M, MemLp (SobolevH1.toLp v) (ENNReal.ofReal pn) dV ∧
      (∫ x, |SobolevH1.toLp v x| ^ pn ∂dV) ^ (2 / pn) ≤
        C * (∫ x, (SobolevH1.toLp v x) ^ 2 ∂dV + SobolevH1.dirichletForm v v) :=
    ⟨max C₂ 1 / C₁, by positivity, fun v ↦ ⟨(hSob' v).1, by
      have := (hSob' v).2; have hdir := SobolevH1.dirichletForm_self_nonneg v
      have hsq : 0 ≤ ∫ x, (SobolevH1.toLp v x) ^ 2 ∂dV := integral_nonneg fun _ ↦ sq_nonneg _
      rw [div_mul_eq_mul_div, le_div_iff₀ hC₁]; nlinarith [le_max_left C₂ 1, le_max_right C₂ 1]⟩⟩
  obtain ⟨MR, hMR⟩ := isCompact_univ.exists_bound_of_continuousOn hR_cont.continuousOn
  set aM : ℝ := max MR 0 + |lam| with haM_def
  refine SobolevH1.memLp_forall_of_subsolution (p := pn)
    (β := conformalCoefficient (Module.finrank ℝ E)) (a := aM) (M₀ := |lam|) hpn_gt
    (conformalCoefficient_pos hdim) (by positivity) (abs_nonneg lam) hSob_moser hu_nonneg
    fun φ hφ_nn hφ_int ↦ ?_
  have hpow_le : ∀ t : ℝ, 0 ≤ t → t ^ (p - 1) ≤ t + t ^ (pn - 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : pn - 1 ≠ 0)]
    · by_cases h1 : t ≤ 1
      · have := Real.rpow_le_rpow_of_exponent_ge ht_pos h1 (by linarith : (1 : ℝ) ≤ p - 1)
        rw [Real.rpow_one] at this; linarith [Real.rpow_nonneg ht (pn - 1)]
      · linarith [Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) (by linarith : p - 1 ≤ pn - 1)]
  have hR_int : Integrable (fun x ↦ Rscal x * SobolevH1.toLp u x * SobolevH1.toLp φ x) dV :=
    (memLp_mul_of_bdd hR_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hMR x (mem_univ x))
      (Lp.memLp (SobolevH1.toLp u))).integrable_mul (Lp.memLp (SobolevH1.toLp φ))
  have hlam_int : Integrable
      (fun x ↦ lam * ((SobolevH1.toLp u x) ^ (p - 1) * SobolevH1.toLp φ x)) dV :=
    hφ_int.mono' (((Lp.aestronglyMeasurable _).aemeasurable.pow_const _ |>.mul
      (Lp.aestronglyMeasurable _).aemeasurable |>.const_mul lam).aestronglyMeasurable) (by
        filter_upwards [hu_nonneg, hφ_nn] with x (hux : 0 ≤ _) (hφx : 0 ≤ _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hux _),
          abs_of_nonneg hφx, ← mul_assoc, haM_def]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [hpow_le _ hux, abs_nonneg lam, le_max_right MR 0]) hφx)
  have heq := hPDE φ; rw [← integral_const_mul] at heq
  rw [show conformalCoefficient (Module.finrank ℝ E) * SobolevH1.dirichletForm u φ =
      ∫ x, (lam * ((SobolevH1.toLp u x) ^ (p - 1) * SobolevH1.toLp φ x) -
        Rscal x * SobolevH1.toLp u x * SobolevH1.toLp φ x) ∂dV by
    rw [integral_sub hlam_int hR_int]; linarith]
  refine integral_mono_ae (hlam_int.sub hR_int) hφ_int ?_
  filter_upwards [hu_nonneg, hφ_nn] with x (hux : 0 ≤ _) (hφx : 0 ≤ _)
  have hRx : -max MR 0 ≤ Rscal x := by
    linarith [(abs_le.1 (show |Rscal x| ≤ MR from hMR x (mem_univ x))).1, le_max_left MR 0]
  rw [show lam * ((SobolevH1.toLp u x) ^ (p - 1) * SobolevH1.toLp φ x) -
      Rscal x * SobolevH1.toLp u x * SobolevH1.toLp φ x =
      (lam * (SobolevH1.toLp u x) ^ (p - 1) - Rscal x * SobolevH1.toLp u x) *
        SobolevH1.toLp φ x by ring, haM_def]
  have hlm := mul_le_mul_of_nonneg_right (le_abs_self lam) (Real.rpow_nonneg hux (p - 1))
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [hpow_le _ hux, abs_nonneg lam, hlm]) hφx

/-! ### 3. Local chart `C^{1, 1/2}` and `C^{2, 1/2}` regularity -/

section LocalChart

variable {n : ℕ} (hdim : 2 < Module.finrank ℝ E) (hdim_eq : Module.finrank ℝ E = n + 1)
  {p : ℝ} (hp_gt : 2 < p) {lam : ℝ} {u : SobolevH1 I M}
  (hu_nonneg : 0 ≤ᵐ[riemannianVolume I M] SobolevH1.toLp u)
  (hu_memLp : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp (SobolevH1.toLp u) q (riemannianVolume I M))
  (hPDE : ∀ φ : SobolevH1 I M,
    conformalCoefficient (Module.finrank ℝ E) * SobolevH1.dirichletForm u φ +
      ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
          SobolevH1.toLp u x * SobolevH1.toLp φ x ∂riemannianVolume I M =
      lam * ∫ x, (SobolevH1.toLp u x) ^ (p - 1) * SobolevH1.toLp φ x ∂riemannianVolume I M)

include hdim hp_gt hu_nonneg hu_memLp hPDE

private lemma local_chart_weak_eq_setup (x₀ : M) :
    let z₀ := cTo (I := I) hdim_eq x₀ x₀
    let fB : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun ξ ↦ cDens (I := I) hdim_eq x₀ ξ *
      (conformalCoefficient (Module.finrank ℝ E))⁻¹ *
      (lam * (SobolevH1.toLp u (cFrom (I := I) hdim_eq x₀ ξ)) ^ (p - 1) -
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
          (cFrom (I := I) hdim_eq x₀ ξ) * SobolevH1.toLp u (cFrom (I := I) hdim_eq x₀ ξ))
    ∃ (r : ℝ) (_ : 0 < r) (uB₀ : W1p volume ⟨ball z₀ (3 * r / 4), isOpen_ball⟩ 2)
      (K_a : ℝ≥0) (M_a : ℝ), closedBall z₀ r ⊆ cTgt (I := I) hdim_eq x₀ ∧
      LipschitzOnWith K_a (fun ξ ↦ matrixBilinearForm (cDivA (I := I) hdim_eq x₀ ξ))
        (closedBall z₀ r) ∧
      (∀ ξ ∈ closedBall z₀ r, ‖matrixBilinearForm (cDivA (I := I) hdim_eq x₀ ξ)‖ ≤ M_a) ∧
      ((W1p.value uB₀ : _ → ℝ) =ᵐ[volume.restrict (ball z₀ (3 * r / 4))]
        fun ξ ↦ SobolevH1.toLp u (cFrom (I := I) hdim_eq x₀ ξ)) ∧
      (∀ q : ℝ≥0∞, q ≠ 0 → q ≠ ⊤ → MemLp fB q (volume.restrict (ball z₀ (3 * r / 4)))) ∧
      (∀ φ : 𝓓((⟨ball z₀ (3 * r / 4), isOpen_ball⟩ : Opens _), ℝ),
        energyFormH1 (cDivA (I := I) hdim_eq x₀) 0 0 uB₀
          (W1p.ofTestFunctionₗ volume ⟨ball z₀ (3 * r / 4), isOpen_ball⟩ 2 φ) =
          ∫ ξ in ball z₀ (3 * r / 4), fB ξ * φ ξ) := by
  intro z₀ fB; let an := conformalCoefficient (Module.finrank ℝ E)
  let Rscal := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
  have han_pos : 0 < an := conformalCoefficient_pos hdim
  have hR_cd := CovariantDerivative.contMDiff_scalarCurvature
    (CovariantDerivative.leviCivitaConnection I M)
  obtain ⟨MR, hMR⟩ := isCompact_univ.exists_bound_of_continuousOn hR_cd.continuous.continuousOn
  obtain ⟨Ω, hΩ_mem, hΩ_sub, T, hT_sm, hT_val⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) x₀ (eucEquiv hdim_eq)
  have hΩ_tgt : Ω.carrier ⊆ cTgt (I := I) hdim_eq x₀ := fun _ h ↦ hΩ_sub h
  have hlip_Ω := locallyLipschitzOn_matrixBilinearForm_of_contDiffOn Ω.isOpen fun i j ↦
    (((cDivA_contDiffOn_and_elliptic (I := I) hdim_eq x₀ isCompact_singleton
      (singleton_subset_iff.2 (hΩ_tgt hΩ_mem))).1 i j).mono hΩ_tgt).of_le (by simp)
  obtain ⟨K_a, U_a, hU_a, hKU_a⟩ := hlip_Ω hΩ_mem
  rw [nhdsWithin_eq_nhds.2 (Ω.isOpen.mem_nhds hΩ_mem)] at hU_a
  obtain ⟨r, hr, hcl_ΩU⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (Ω.isOpen.mem_nhds hΩ_mem) hU_a)
  have hcl_Ω : closedBall z₀ r ⊆ Ω.carrier := hcl_ΩU.trans inter_subset_left
  let B₀ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball z₀ (3 * r / 4), isOpen_ball⟩
  have hB₀_cl_Ω : closure B₀.carrier ⊆ Ω.carrier :=
    (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hcl_Ω
  have hB₀_cl_tgt : closure B₀.carrier ⊆ cTgt (I := I) hdim_eq x₀ := hB₀_cl_Ω.trans hΩ_tgt
  have hB₀_cpt : IsCompact (closure B₀.carrier) := (isCompact_closedBall z₀ r).of_isClosed_subset
    isClosed_closure (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith)))
  have hB₀_Ω : B₀ ≤ Ω := subset_closure.trans hB₀_cl_Ω
  let TB₀ : SobolevH1 I M →L[ℝ] W1p volume B₀ 2 := (W1p.restrictL hB₀_Ω).comp T
  obtain ⟨Mρ, hMρ⟩ := hB₀_cpt.exists_bound_of_continuousOn
    ((cDens_contDiffOn (I := I) hdim_eq x₀).continuousOn.mono hB₀_cl_tgt)
  let M_a : ℝ := ‖matrixBilinearForm (cDivA (I := I) hdim_eq x₀ z₀)‖ + K_a * r
  have hM_a : ∀ y ∈ closedBall z₀ r, ‖matrixBilinearForm (cDivA (I := I) hdim_eq x₀ y)‖ ≤ M_a := by
    intro y hy
    have hd := (hKU_a.mono (hcl_ΩU.trans inter_subset_right)).dist_le_mul y hy z₀
      (mem_closedBall_self hr.le)
    have htri := norm_sub_norm_le (matrixBilinearForm (cDivA (I := I) hdim_eq x₀ y))
      (matrixBilinearForm (cDivA (I := I) hdim_eq x₀ z₀))
    rw [← dist_eq_norm] at htri
    nlinarith [mem_closedBall.1 hy, K_a.coe_nonneg]
  refine ⟨r, hr, TB₀ u, K_a, M_a, hcl_Ω.trans hΩ_tgt, hKU_a.mono (hcl_ΩU.trans inter_subset_right),
    hM_a, (W1p.value_restrictL_ae hB₀_Ω (T u)).trans
      (ae_restrict_of_ae_restrict_of_subset hB₀_Ω (hT_val u)), fun q hq0 hqtop ↦ ?_, fun φ ↦ ?_⟩
  · have hf_M := (((memLp_rpow_of_memLp_forall hp_gt hu_nonneg hu_memLp hq0 hqtop).const_mul lam)
      |>.sub (memLp_mul_of_bdd hR_cd.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ hMR x (mem_univ x))
        (hu_memLp q hqtop))).const_mul an⁻¹
    exact (memLp_mul_of_bdd (((cDens_contDiffOn (I := I) hdim_eq x₀).continuousOn.mono
        (subset_closure.trans hB₀_cl_tgt)).aestronglyMeasurable B₀.isOpen.measurableSet)
      ((ae_restrict_mem B₀.isOpen.measurableSet).mono fun ξ hξ ↦ hMρ ξ (subset_closure hξ))
      (memLp_comp_cFrom hdim_eq x₀ hB₀_cpt hB₀_cl_tgt hq0 hqtop hf_M)).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [fB, an, Rscal, Pi.sub_apply]; ring)
  · obtain ⟨Φ, hΦ_supp, hΦ_eq⟩ := exists_lifted_testFunction (I := I) hdim_eq x₀
      (subset_closure.trans hB₀_cl_tgt) φ
    rw [← chart_dirichletForm_eq hdim_eq x₀ hB₀_cpt hB₀_cl_tgt TB₀ (fun u0 ↦
      (W1p.gradient_restrictL_ae hB₀_Ω (T (SobolevH1.ofSmooth u0))).trans
        (ae_restrict_of_ae_restrict_of_subset hB₀_Ω (hT_sm u0).2)) u φ Φ hΦ_supp hΦ_eq]
    have hP := hPDE (SobolevH1.ofSmooth Φ)
    have hlift : ∀ g : M → ℝ, ∫ x, g x * SobolevH1.toLp (SobolevH1.ofSmooth Φ) x
        ∂riemannianVolume I M = ∫ ξ in B₀.carrier, cDens (I := I) hdim_eq x₀ ξ *
          (g (cFrom (I := I) hdim_eq x₀ ξ) * φ ξ) := fun g ↦ by
      have h1 : ∫ x, g x * SobolevH1.toLp (SobolevH1.ofSmooth Φ) x ∂riemannianVolume I M =
          ∫ x, g x * Φ x ∂riemannianVolume I M :=
        integral_congr_ae (((Lp.ext_iff.1 (SobolevH1.toLp_ofSmooth Φ)).trans
          (ContinuousMap.coeFn_toLp _ _)).mono fun _ hx ↦ by dsimp only; rw [hx]; rfl)
      rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := (chartAt H x₀).source ∩ cTo (I := I) hdim_eq x₀ ⁻¹' B₀.carrier) fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦ_supp h), mul_zero],
        setIntegral_cOpen_eq hdim_eq x₀ (subset_closure.trans hB₀_cl_tgt)]
      exact setIntegral_congr_fun B₀.isOpen.measurableSet fun ξ hξ ↦ by rw [hΦ_eq ξ hξ]
    rw [show SobolevH1.dirichletForm u (SobolevH1.ofSmooth Φ) =
        an⁻¹ * (lam * ∫ x, (SobolevH1.toLp u x) ^ (p - 1) *
            SobolevH1.toLp (SobolevH1.ofSmooth Φ) x ∂riemannianVolume I M -
          ∫ x, (Rscal x * SobolevH1.toLp u x) *
            SobolevH1.toLp (SobolevH1.ofSmooth Φ) x ∂riemannianVolume I M) by
      field_simp [han_pos.ne']; linarith,
      hlift (fun x ↦ (SobolevH1.toLp u x) ^ (p - 1)), hlift (fun x ↦ Rscal x * SobolevH1.toLp u x)]
    have hφ2 : MemLp (fun ξ ↦ cDens (I := I) hdim_eq x₀ ξ * φ ξ) 2 (volume.restrict B₀.carrier) :=
      (((cDens_contDiffOn (I := I) hdim_eq x₀).continuousOn.mono hB₀_cl_tgt).mul
        φ.continuous.continuousOn).memLp_restrict_of_subset_isCompact hB₀_cpt
        B₀.isOpen.measurableSet subset_closure 2
    have hint1 : Integrable (fun ξ ↦ cDens (I := I) hdim_eq x₀ ξ *
        ((SobolevH1.toLp u (cFrom (I := I) hdim_eq x₀ ξ)) ^ (p - 1) * φ ξ))
        (volume.restrict B₀.carrier) :=
      ((memLp_comp_cFrom hdim_eq x₀ hB₀_cpt hB₀_cl_tgt two_ne_zero ENNReal.ofNat_ne_top
        (memLp_rpow_of_memLp_forall hp_gt hu_nonneg hu_memLp two_ne_zero
          ENNReal.ofNat_ne_top)).integrable_mul hφ2).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
    have hint2 : Integrable (fun ξ ↦ cDens (I := I) hdim_eq x₀ ξ *
        (Rscal (cFrom (I := I) hdim_eq x₀ ξ) * SobolevH1.toLp u (cFrom (I := I) hdim_eq x₀ ξ) *
          φ ξ)) (volume.restrict B₀.carrier) :=
      ((memLp_comp_cFrom hdim_eq x₀ hB₀_cpt hB₀_cl_tgt two_ne_zero ENNReal.ofNat_ne_top
        (memLp_mul_of_bdd hR_cd.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ hMR x (mem_univ x))
          (Lp.memLp (SobolevH1.toLp u)))).integrable_mul hφ2).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
    rw [← integral_const_mul, ← integral_sub (hint1.const_mul lam) hint2, ← integral_const_mul]
    exact setIntegral_congr_fun B₀.isOpen.measurableSet fun _ _ ↦ by
      dsimp only [fB, an, Rscal]; ring

private lemma local_c2_chart_of_weak_yamabe (x₀ : M) :
    let an := conformalCoefficient (Module.finrank ℝ E)
    let Rscal := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
    ∃ (B : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (uB : W1p volume B 2)
      (u_rep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      cTo (I := I) hdim_eq x₀ x₀ ∈ B.carrier ∧ closure B.carrier ⊆ cTgt (I := I) hdim_eq x₀ ∧
      ((W1p.value uB : _ → ℝ) =ᵐ[volume.restrict B.carrier] u_rep) ∧
      ((W1p.value uB : _ → ℝ) =ᵐ[volume.restrict B.carrier]
        fun ξ ↦ SobolevH1.toLp u (cFrom (I := I) hdim_eq x₀ ξ)) ∧
      ContDiffOn ℝ 2 u_rep B.carrier ∧
      (∀ ξ ∈ B.carrier, ∃ U ∈ 𝓝 ξ, ∃ K : ℝ≥0,
        HolderOnWith K (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 u_rep) U) ∧
      (∀ ξ ∈ B.carrier, 0 ≤ u_rep ξ) ∧
      (∀ φ : 𝓓(B, ℝ),
        energyFormH1 (cDivA (I := I) hdim_eq x₀) 0 0 uB (W1p.ofTestFunctionₗ volume B 2 φ) =
          ∫ ξ in B.carrier, cDens (I := I) hdim_eq x₀ ξ * an⁻¹ *
            (lam * (max (u_rep ξ) 0) ^ (p - 1) -
              Rscal (cFrom (I := I) hdim_eq x₀ ξ) * u_rep ξ) * φ ξ) := by
  intro an Rscal; have hn2 : 2 ≤ n := by omega
  have hR_cd := CovariantDerivative.contMDiff_scalarCurvature
    (CovariantDerivative.leviCivitaConnection I M)
  let z₀ := cTo (I := I) hdim_eq x₀ x₀
  obtain ⟨r, hr, uB₀, K_a, M_a, hcl_tgt, hKU_a, hM_a, huB₀_val, hfB₀_memLp, hweak_B₀⟩ :=
    local_chart_weak_eq_setup hdim hdim_eq hp_gt hu_nonneg hu_memLp hPDE x₀
  let B₀ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball z₀ (3 * r / 4), isOpen_ball⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball z₀ (r / 2), isOpen_ball⟩
  let B₂ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball z₀ (r / 4), isOpen_ball⟩
  have hB₀_cl_r : closure B₀.carrier ⊆ closedBall z₀ r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hB₀_cl_tgt : closure B₀.carrier ⊆ cTgt (I := I) hdim_eq x₀ := hB₀_cl_r.trans hcl_tgt
  have hB₀_cpt : IsCompact (closure B₀.carrier) :=
    (isCompact_closedBall z₀ r).of_isClosed_subset isClosed_closure hB₀_cl_r
  have hB₁_B₀ : B₁ ≤ B₀ := ball_subset_ball (by linarith)
  have hB₂_B₁ : B₂ ≤ B₁ := ball_subset_ball (by linarith)
  have hB₂_B₀ : B₂ ≤ B₀ := hB₂_B₁.trans hB₁_B₀
  have hB₂_cl : B₂.carrier ⊆ closure B₀.carrier :=
    (show B₂.carrier ⊆ B₀.carrier from hB₂_B₀).trans subset_closure
  obtain ⟨ha_cd_all, lamE, LamE, ha_ell⟩ := cDivA_contDiffOn_and_elliptic (I := I) hdim_eq x₀
    hB₀_cpt hB₀_cl_tgt
  have ha_cd : ∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ cDivA (I := I) hdim_eq x₀ ξ i j) B₀.carrier :=
    fun i j ↦ (ha_cd_all i j).mono (subset_closure.trans hB₀_cl_tgt)
  have ha_memLp : MemLp (fun ξ ↦ energyIntegrand (cDivA (I := I) hdim_eq x₀ ξ) 0 0) ⊤
      (volume.restrict B₀.carrier) := memLp_energyIntegrand_of_continuousOn hB₀_cpt
    ((continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd_all i j).continuousOn).mono
      hB₀_cl_tgt) continuousOn_const continuousOn_const
  let rDG : ℝ≥0 := ⟨(n : ℝ) + 1, by positivity⟩
  have hrDG1 : 1 < rDG := by
    rw [← NNReal.coe_lt_coe]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    change (1 : ℝ) < (n : ℝ) + 1; linarith
  obtain ⟨α₀, _, hα₀_pos, _, _, hDG⟩ := exists_holderOnWith_preciseRepresentative_of_memLp
    (ι := Fin (n + 1)) (mu := volume) (lam := lamE) (Lam := LamE) (r := rDG) hrDG1 (by
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact lt_two_mul_self (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  let R₁ : ℝ≥0 := ⟨r / 8, by linarith⟩
  have hu_hold_B₁ := hDG (ha_ell.mono_set subset_closure)
    ((continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (ha_cd i j).continuousOn).aestronglyMeasurable B₀.isOpen.measurableSet)
    (hfB₀_memLp (rDG : ℝ≥0∞)
      (ENNReal.coe_ne_zero.2 (zero_lt_one.trans hrDG1).ne') ENNReal.coe_ne_top)
    (energyFormH1_eq_integral_w1p0_of_testFunction uB₀ ha_memLp
      (hfB₀_memLp 2 two_ne_zero ENNReal.ofNat_ne_top) hweak_B₀)
    (show (0 : ℝ) < (R₁ : ℝ) by change (0 : ℝ) < r / 8; linarith)
    ((cthickening_subset_thickening (δ₁ := R₁) (δ₂ := 3 * r / 16)
      (by change r / 8 < 3 * r / 16; linarith) _).trans (by
      change thickening (3 * r / 16) (ball z₀ (r / 2)) ⊆ ball z₀ (3 * r / 4)
      rw [thickening_ball (by linarith) (half_pos hr)]; exact ball_subset_ball (by linarith)))
  let u_rep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    preciseRepresentative volume (W1p.value uB₀ : _ → ℝ)
  have hthick_B₂ : thickening (r / 8) B₂.carrier ⊆ B₀.carrier := by
    change thickening (r / 8) (ball z₀ (r / 4)) ⊆ ball z₀ (3 * r / 4)
    rw [_root_.thickening_ball (by linarith) (by linarith)]; exact ball_subset_ball (by linarith)
  have hthick_cl : thickening (r / 8) B₂.carrier ⊆ closedBall z₀ r :=
    hthick_B₂.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  have hKa := (hKU_a.mono hthick_cl).holderOnWith_of_norm_le (α := (1 / 2 : ℝ≥0))
    (M := Real.toNNReal (max M_a 0)) (fun y hy ↦ by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hM_a y (hthick_cl hy)).trans (le_max_left _ _)) (by norm_num)
  let qS : ℝ≥0∞ := ENNReal.ofReal (2 * (n + 1 : ℝ))
  obtain ⟨_, -, hSch⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp
      (n := n) (α := (1 / 2 : ℝ≥0)) (β := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) le_rfl
      (q := qS)
      (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          exact ENNReal.ofReal_le_ofReal (by linarith))
      (by rw [ENNReal.toReal_ofReal (by positivity)]
          have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          push_cast; field_simp [hp.ne']; linarith)
      (lam := lamE) (Lam := LamE) (M := _ * (r / 8) ^ ((1 / 2 : ℝ≥0) : ℝ))
  have hgrad_hold_B₂ := hSch (ha_ell.mono_set hB₂_cl) hKa
    (show HolderOnWith 0 (1 / 2 : ℝ≥0) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin (n + 1))))
      (thickening (r / 8) B₂.carrier) from fun _ _ _ _ ↦ by simp) le_rfl
    ((hfB₀_memLp qS (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).mono_measure (Measure.restrict_mono hthick_B₂ le_rfl))
    (fun φ ↦ by simpa [B₀, z₀, map_zero] using hweak_B₀ φ) (by linarith) hthick_B₂
  let uB₂ : W1p volume B₂ 2 := W1p.restrictL hB₂_B₀ uB₀
  have huB₂_val_ae : (W1p.value uB₂ : _ → ℝ) =ᵐ[volume.restrict B₂.carrier] u_rep :=
    (W1p.value_restrictL_ae hB₂_B₀ uB₀).trans
      (ae_restrict_of_ae_restrict_of_subset hB₂_B₀ (ae_eq_restrict_preciseRepresentative B₀.isOpen
        (locallyIntegrableOn_of_memLp_two (Lp.memLp (W1p.value uB₀)))))
  obtain ⟨hu_c1_B₂, hu_fd_B₂⟩ := contDiffOn_one_of_hasWeakFDerivOn uB₂ huB₂_val_ae
    ((W1p.gradient_restrictL_ae hB₂_B₀ uB₀).trans
      (ae_restrict_of_ae_restrict_of_subset hB₂_B₀ (ae_eq_restrict_preciseRepresentative B₀.isOpen
        (locallyIntegrableOn_of_memLp_two (Lp.memLp (W1p.gradient uB₀))))))
    ((hu_hold_B₁.continuousOn hα₀_pos).mono hB₂_B₁) (hgrad_hold_B₂.continuousOn (by norm_num))
  have hu_hold1_B₂ : ∀ ξ ∈ B₂.carrier, ∃ U ∈ 𝓝 ξ, ∃ K : ℝ≥0,
      HolderOnWith K (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 1 u_rep) U := fun ξ hξ ↦ by
    obtain ⟨K, hH⟩ : ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) (fderiv ℝ u_rep) B₂.carrier :=
      ⟨_, (holderOnWith_comp_clm (innerSL ℝ) hgrad_hold_B₂).congr
        fun y hy ↦ (hu_fd_B₂ y hy).fderiv.symm⟩
    refine ⟨B₂.carrier, B₂.isOpen.mem_nhds hξ, K, fun y hy z hz ↦ ?_⟩
    have heq : ∀ w, iteratedFDeriv ℝ 1 u_rep w =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).symm
          (fderiv ℝ u_rep w) := fun _ ↦ by
      ext v; simp [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
    rw [heq y, heq z,
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).symm.isometry.edist_eq]
    exact hH y hy z hz
  have huB₂_toLp : (W1p.value uB₂ : _ → ℝ) =ᵐ[volume.restrict B₂.carrier]
      fun ξ ↦ SobolevH1.toLp u (cFrom (I := I) hdim_eq x₀ ξ) :=
    (W1p.value_restrictL_ae hB₂_B₀ uB₀).trans (ae_restrict_of_ae_restrict_of_subset hB₂_B₀ huB₀_val)
  have hu_rep_nn : ∀ ξ ∈ B₂.carrier, 0 ≤ u_rep ξ := fun ξ hξ ↦ min_eq_right_iff.1
    (Measure.eqOn_open_of_ae_eq (by
      filter_upwards [huB₂_val_ae, huB₂_toLp, ae_comp_cFrom hdim_eq x₀
        (hB₂_cl.trans hB₀_cl_tgt) hu_nonneg] with ζ h1 h2 h3
      exact min_eq_right (by rw [← h1, h2]; exact h3))
      B₂.isOpen (hu_c1_B₂.continuousOn.inf continuousOn_const) continuousOn_const hξ)
  let hB₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun ξ ↦ cDens (I := I) hdim_eq x₀ ξ * an⁻¹ *
    (lam * (max (u_rep ξ) 0) ^ (p - 1) - Rscal (cFrom (I := I) hdim_eq x₀ ξ) * u_rep ξ)
  have hweak_B₂ : ∀ φ : 𝓓(B₂, ℝ),
      energyFormH1 (cDivA (I := I) hdim_eq x₀) 0 0 uB₂ (W1p.ofTestFunctionₗ volume B₂ 2 φ) =
        ∫ ξ in B₂.carrier, hB₂ ξ * φ ξ := fun φ ↦ by
    rw [weak_eq_restrict_zero_G hB₂_B₀ hweak_B₀ φ]
    refine integral_congr_ae ?_
    filter_upwards [huB₂_val_ae, huB₂_toLp, ae_restrict_mem B₂.isOpen.measurableSet] with ξ h1 h2 hξ
    dsimp only [hB₂]; rw [h2.symm.trans h1, max_eq_left (hu_rep_nn ξ hξ)]
  have hB₂_tgt : B₂.carrier ⊆ cTgt (I := I) hdim_eq x₀ := hB₂_cl.trans hB₀_cl_tgt
  have hdens_c1 : ContDiffOn ℝ 1 (fun ξ ↦ cDens (I := I) hdim_eq x₀ ξ * an⁻¹) B₂.carrier :=
    (((cDens_contDiffOn (I := I) hdim_eq x₀).mono hB₂_tgt).mul contDiffOn_const).of_le (by simp)
  have hR_c1 : ContDiffOn ℝ 1 (fun ξ ↦ Rscal (cFrom (I := I) hdim_eq x₀ ξ)) B₂.carrier :=
    (contMDiffOn_iff_contDiffOn.1 (hR_cd.comp_contMDiffOn
      ((cFrom_contMDiffOn (I := I) hdim_eq x₀).mono hB₂_tgt))).of_le (by simp)
  obtain ⟨u₁, hu₁_ae, hu₁_c2, hu₁_h2⟩ := exists_contDiffOn_succ_of_energyFormH1 1 le_rfl
    (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) (ha_ell.mono_set hB₂_cl)
    (fun i j ↦ (ha_cd i j).mono hB₂_B₀) (G := 0) contDiffOn_const
    (exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ (by norm_num) B₂.isOpen contDiffOn_const)
    (h := hB₂) (contDiffOn_zero.2 (hdens_c1.continuousOn.mul
      ((continuousOn_const.mul ((Real.continuous_rpow_const (by linarith)).comp_continuousOn
        (hu_c1_B₂.continuousOn.sup continuousOn_const))).sub
        (hR_c1.continuousOn.mul hu_c1_B₂.continuousOn))))
    (fun ξ hξ ↦ by
      obtain ⟨U, hU, K, hK⟩ := yamabe_forcing_holderOnWith hp_gt (α := (1 / 2 : ℝ≥0))
        (by norm_num) B₂.isOpen hdens_c1 hR_c1 hu_c1_B₂ (lam := lam) ξ hξ
      exact ⟨U, hU, K, fun y hy z hz ↦ by
        have heq : ∀ w, iteratedFDeriv ℝ 0 hB₂ w =
            (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).symm (hB₂ w) :=
          fun _ ↦ by ext v; simp [continuousMultilinearCurryFin0_symm_apply]
        rw [heq y, heq z,
          (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).symm.isometry
            |>.edist_eq]
        exact hK y hy z hz⟩)
    ⟨u_rep, huB₂_val_ae, hu_c1_B₂, hu_hold1_B₂⟩ (fun φ ↦ by simpa using hweak_B₂ φ)
  have hu₁_eq : EqOn u₁ u_rep B₂.carrier := Measure.eqOn_open_of_ae_eq
    (hu₁_ae.symm.trans huB₂_val_ae) B₂.isOpen hu₁_c2.continuousOn hu_c1_B₂.continuousOn
  exact ⟨B₂, uB₂, u₁, mem_ball_self (by linarith),
    (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans
      hcl_tgt,
    hu₁_ae, huB₂_toLp, hu₁_c2, hu₁_h2, fun ξ hξ ↦ hu₁_eq hξ ▸ hu_rep_nn ξ hξ, fun φ ↦ by
      rw [hweak_B₂ φ]; exact setIntegral_congr_fun B₂.isOpen.measurableSet fun ξ hξ ↦ by
        simp only [hB₂, hu₁_eq hξ]⟩

end LocalChart

end ManifoldChartHelpers

end YamabeHelpers

/-! ### 4. Main Yamabe elliptic bootstrap and strict positivity theorem -/

/-- **Elliptic bootstrap and Hopf positivity for subcritical and critical Yamabe equations.**
Let `(M, g)` be a compact connected boundaryless smooth Riemannian manifold of dimension `n > 2`
satisfying the global critical Sobolev inequality, let `2 < p ≤ p_n = 2n/(n - 2)`, and let
`λ ∈ ℝ`. If `u ∈ H¹(M)` is a nonnegative, nonzero weak solution of
`a_n D(u, φ) + ∫_M R_g u φ dV_g = λ ∫_M u^{p-1} φ dV_g`, then `u` is represented by a smooth
strictly positive function `w : C^∞(M, ℝ)` solving `L_g w = λ w^{p-1}` classically everywhere. -/
theorem exists_smooth_pos_of_weak_yamabe_subcritical_or_critical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 < Module.finrank ℝ E)
    {p : ℝ} (hp_gt : 2 < p) (hp_le : p ≤ criticalExponent (Module.finrank ℝ E))
    {lam : ℝ} {u : SobolevH1 I M}
    (hu_nonneg : 0 ≤ᵐ[riemannianVolume I M] SobolevH1.toLp u) (hu_ne : u ≠ 0)
    (hSob : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
      ∀ w : SobolevH1 I M,
        MemLp (SobolevH1.toLp w) (ENNReal.ofReal (criticalExponent (Module.finrank ℝ E)))
          (riemannianVolume I M) ∧
        C₁ * (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (Module.finrank ℝ E)
            ∂riemannianVolume I M) ^ (2 / criticalExponent (Module.finrank ℝ E)) ≤
          SobolevH1.dirichletForm w w +
            C₂ * ∫ x, (SobolevH1.toLp w x) ^ 2 ∂riemannianVolume I M)
    (hPDE : ∀ φ : SobolevH1 I M,
      conformalCoefficient (Module.finrank ℝ E) * SobolevH1.dirichletForm u φ +
        ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
            SobolevH1.toLp u x * SobolevH1.toLp φ x ∂riemannianVolume I M =
        lam * ∫ x, (SobolevH1.toLp u x) ^ (p - 1) * SobolevH1.toLp φ x
          ∂riemannianVolume I M) :
    ∃ w : C^∞⟮I, M; ℝ⟯, SobolevH1.ofSmooth w = u ∧ (∀ x : M, 0 < w x) ∧
      ∀ x : M, conformalLaplacian I w x = lam * (w x) ^ (p - 1) := by
  obtain ⟨n, hdim_eq⟩ : ∃ n : ℕ, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  let dV := riemannianVolume I M; let an := conformalCoefficient (Module.finrank ℝ E)
  let Rscal := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
  have han_pos : 0 < an := conformalCoefficient_pos hdim
  have hR_cd := CovariantDerivative.contMDiff_scalarCurvature
    (CovariantDerivative.leviCivitaConnection I M)
  have hu_memLp := memLp_forall_of_weak_yamabe hdim hp_gt hp_le hu_nonneg hSob hPDE
  choose B_ch uB_ch urep_ch hz_ch hBcl_ch huB_ae_ch huB_toLp_ch hu_c2_ch hu_h2_ch hu_nn_ch hweak_ch
    using local_c2_chart_of_weak_yamabe hdim hdim_eq hp_gt hu_nonneg hu_memLp hPDE
  let w_fun : M → ℝ := fun x ↦ urep_ch x (cTo (I := I) hdim_eq x x)
  have hagree : ∀ x₀ : M, ∀ ξ ∈ (B_ch x₀).carrier,
      w_fun (cFrom (I := I) hdim_eq x₀ ξ) = urep_ch x₀ ξ := fun x₀ ξ hξ ↦ by
    let y : M := cFrom (I := I) hdim_eq x₀ ξ
    let V_euc := (B_ch x₀).carrier ∩ cFrom (I := I) hdim_eq x₀ ⁻¹'
      ((chartAt H y).source ∩ cTo (I := I) hdim_eq y ⁻¹' (B_ch y).carrier)
    have hV_open : IsOpen V_euc := ((cFrom_contMDiffOn (I := I) hdim_eq x₀).continuousOn.mono
      (subset_closure.trans (hBcl_ch x₀))).isOpen_inter_preimage (B_ch x₀).isOpen
        (cOpen_props (I := I) hdim_eq y (subset_closure.trans (hBcl_ch y))).1
    have h2_M := ae_eq_on_cOpen_of_ae_eq_cFrom (I := I) hdim_eq y
      (subset_closure.trans (hBcl_ch y)) (Lp.aestronglyMeasurable _)
      ((hu_c2_ch y).continuousOn.comp ((cTo_contMDiffOn (I := I) hdim_eq y).continuousOn.mono
        inter_subset_left) fun _ hz ↦ hz.2)
      (by filter_upwards [(huB_toLp_ch y).symm.trans (huB_ae_ch y),
            ae_restrict_mem (B_ch y).isOpen.measurableSet] with ζ hζ hζB
          simpa [show cTo (I := I) hdim_eq y (cFrom (I := I) hdim_eq y ζ) = ζ by
            change eucEquiv hdim_eq (extChartAt I y ((extChartAt I y).symm
              ((eucEquiv hdim_eq).symm ζ))) = ζ
            rw [(extChartAt I y).right_inv (subset_closure.trans (hBcl_ch y) hζB),
              ContinuousLinearEquiv.apply_symm_apply]] using hζ)
    exact Measure.eqOn_open_of_ae_eq (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
        ((huB_toLp_ch x₀).symm.trans (huB_ae_ch x₀)),
        ae_restrict_of_ae_restrict_of_subset inter_subset_left
          (ae_comp_cFrom hdim_eq x₀ (subset_closure.trans (hBcl_ch x₀)) h2_M),
        ae_restrict_mem hV_open.measurableSet] with ζ h1 h2 hζV
      exact (h2 hζV.2).symm.trans h1) hV_open
      ((hu_c2_ch y).continuousOn.comp ((cTo_contMDiffOn (I := I) hdim_eq y).continuousOn.comp
        ((cFrom_contMDiffOn (I := I) hdim_eq x₀).continuousOn.mono
          (inter_subset_left.trans (subset_closure.trans (hBcl_ch x₀)))) fun _ h ↦ h.2.1)
        fun _ h ↦ h.2.2)
      ((hu_c2_ch x₀).continuousOn.mono inter_subset_left) ⟨hξ, mem_chart_source H y, hz_ch y⟩
  have hcFrom_cTo : ∀ (x₀ y : M), y ∈ (chartAt H x₀).source →
      cFrom (I := I) hdim_eq x₀ (cTo (I := I) hdim_eq x₀ y) = y := fun x₀ y hy ↦ by
    change (extChartAt I x₀).symm ((eucEquiv hdim_eq).symm
      (eucEquiv hdim_eq (extChartAt I x₀ y))) = y
    rw [ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I x₀).left_inv (by simpa [extChartAt_source] using hy)]
  have hw_c2 : ContMDiff I 𝓘(ℝ) 2 w_fun := fun x₀ ↦ by
    have hUo := (cOpen_props (I := I) hdim_eq x₀ (subset_closure.trans (hBcl_ch x₀))).1
    exact (((contMDiffOn_iff_contDiffOn.2 (hu_c2_ch x₀)).comp
      (((cTo_contMDiffOn (I := I) hdim_eq x₀).of_le (by simp)).mono inter_subset_left)
      fun _ hy ↦ hy.2).contMDiffAt (hUo.mem_nhds ⟨mem_chart_source H x₀, hz_ch x₀⟩))
      |>.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hUo.mem_nhds ⟨mem_chart_source H x₀, hz_ch x₀⟩) fun y hy ↦ by
          simpa [hcFrom_cTo x₀ y hy.1] using hagree x₀ (cTo (I := I) hdim_eq x₀ y) hy.2)
  have hw_nn : ∀ x : M, 0 ≤ w_fun x := fun x ↦ hu_nn_ch x _ (hz_ch x)
  have hw_ae : (SobolevH1.toLp u : M → ℝ) =ᵐ[dV] w_fun := by
    let U : M → Set M := fun x₀ ↦
      (chartAt H x₀).source ∩ cTo (I := I) hdim_eq x₀ ⁻¹' (B_ch x₀).carrier
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
      (fun x₀ ↦ (cOpen_props (I := I) hdim_eq x₀ (subset_closure.trans (hBcl_ch x₀))).1)
      fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source H x, hz_ch x⟩
    have hcover : ∀ᵐ x ∂dV, ∀ x₀ ∈ t, x ∈ U x₀ → SobolevH1.toLp u x = w_fun x :=
      (ae_ball_iff t.countable_toSet).2 fun x₀ _ ↦ ae_eq_on_cOpen_of_ae_eq_cFrom (I := I) hdim_eq
        x₀ (subset_closure.trans (hBcl_ch x₀)) (Lp.aestronglyMeasurable _)
        hw_c2.continuous.continuousOn (by
          filter_upwards [(huB_toLp_ch x₀).symm.trans (huB_ae_ch x₀),
            ae_restrict_mem (B_ch x₀).isOpen.measurableSet] with ξ hξ hξB
          rw [hagree x₀ ξ hξB]; exact hξ)
    filter_upwards [hcover] with x hx
    obtain ⟨x₀, hx₀t, hxU⟩ := mem_iUnion₂.1 (ht (mem_univ x)); exact hx x₀ hx₀t hxU
  have hw_pde : ∀ x : M, conformalLaplacian I w_fun x = lam * (w_fun x) ^ (p - 1) := by
    let res : M → ℝ := fun x ↦ conformalLaplacian I w_fun x - lam * (w_fun x) ^ (p - 1)
    have hres_cont : Continuous res :=
      (show Continuous (conformalLaplacian I w_fun) by
        rw [show conformalLaplacian I w_fun = fun x ↦
          an * -laplaceBeltrami I w_fun x + Rscal x * w_fun x from
            funext fun x ↦ conformalLaplacian_def I w_fun x]
        exact (continuous_const.mul (continuous_laplaceBeltrami_of_contMDiff_two hdim_eq hw_c2).neg)
          |>.add (hR_cd.continuous.mul hw_c2.continuous)).sub
        (continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp hw_c2.continuous))
    refine fun x ↦ sub_eq_zero.1 (eq_zero_of_integral_mul_smooth_eq_zero (I := I) hdim_eq hres_cont
      (fun φ ↦ ?_) x)
    have hdir : SobolevH1.dirichletForm u (SobolevH1.ofSmooth φ) =
        ∫ x, (-laplaceBeltrami I w_fun x) * φ x ∂dV := by
      rw [dirichletForm_eq_integral_neg_laplaceBeltrami_mul hdim_eq u φ,
        show ∫ x, (-laplaceBeltrami I φ x) * SobolevH1.toLp u x ∂dV =
          -∫ x, w_fun x * laplaceBeltrami I φ x ∂dV by
            rw [← integral_neg]; exact integral_congr_ae (hw_ae.mono fun _ h ↦ by
              dsimp only; rw [h]; ring),
        integral_mul_laplaceBeltrami (I := I) (f := w_fun) (g := φ) (hw_c2.of_le (by norm_num))
          (HasCompactSupport.of_compactSpace _) (φ.contMDiff.of_le (by simp)), neg_neg,
        show ∫ x, inner ℝ (mgradient I w_fun x) (mgradient I φ x) ∂dV =
          -∫ x, φ x * laplaceBeltrami I w_fun x ∂dV by
            rw [show ∫ x, inner ℝ (mgradient I w_fun x) (mgradient I φ x) ∂dV =
              ∫ x, inner ℝ (mgradient I φ x) (mgradient I w_fun x) ∂dV from
                integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _),
              integral_mul_laplaceBeltrami (I := I) (f := φ) (g := w_fun)
                (φ.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hw_c2]; ring,
        ← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hφ_ae := (Lp.ext_iff.1 (SobolevH1.toLp_ofSmooth φ)).trans (ContinuousMap.coeFn_toLp _ _)
    have hP : ∫ x, an * ((-laplaceBeltrami I w_fun x) * φ x) ∂dV +
        ∫ x, Rscal x * w_fun x * φ x ∂dV = ∫ x, lam * ((w_fun x) ^ (p - 1) * φ x) ∂dV := by
      have := hPDE (SobolevH1.ofSmooth φ)
      rw [hdir, integral_congr_ae (show (fun x ↦ Rscal x * SobolevH1.toLp u x *
          SobolevH1.toLp (SobolevH1.ofSmooth φ) x) =ᵐ[dV] fun x ↦ Rscal x * w_fun x * φ x by
            filter_upwards [hw_ae, hφ_ae] with x h1 h2; rw [h1, h2]; rfl),
        integral_congr_ae (show (fun x ↦ (SobolevH1.toLp u x) ^ (p - 1) *
          SobolevH1.toLp (SobolevH1.ofSmooth φ) x) =ᵐ[dV] fun x ↦ (w_fun x) ^ (p - 1) * φ x by
            filter_upwards [hw_ae, hφ_ae] with x h1 h2; rw [h1, h2]; rfl),
        ← integral_const_mul, ← integral_const_mul] at this
      exact this
    have hint1 : Integrable (fun x ↦ an * ((-laplaceBeltrami I w_fun x) * φ x)) dV :=
      (continuous_const.mul ((continuous_laplaceBeltrami_of_contMDiff_two hdim_eq hw_c2).neg.mul
        φ.contMDiff.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x ↦ Rscal x * w_fun x * φ x) dV :=
      ((hR_cd.continuous.mul hw_c2.continuous).mul φ.contMDiff.continuous)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint3 : Integrable (fun x ↦ lam * ((w_fun x) ^ (p - 1) * φ x)) dV :=
      (continuous_const.mul (((Real.continuous_rpow_const (by linarith)).comp
        hw_c2.continuous).mul φ.contMDiff.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint12 : Integrable (fun x ↦ an * ((-laplaceBeltrami I w_fun x) * φ x) +
        Rscal x * w_fun x * φ x) dV := hint1.add hint2
    have hres_eq : ∫ x, res x * φ x ∂dV = (∫ x, an * ((-laplaceBeltrami I w_fun x) * φ x) ∂dV +
        ∫ x, Rscal x * w_fun x * φ x ∂dV) - ∫ x, lam * ((w_fun x) ^ (p - 1) * φ x) ∂dV := by
      rw [← integral_add hint1 hint2, ← integral_sub hint12 hint3]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [res]; rw [conformalLaplacian_def I w_fun x]; ring)
    linarith
  have hw_pos : ∀ x : M, 0 < w_fun x := by
    obtain ⟨MR, hMR⟩ := isCompact_univ.exists_bound_of_continuousOn hR_cd.continuous.continuousOn
    obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw_c2.continuous.continuousOn
    set M' : ℝ := max Mw 0; set K : ℝ := an⁻¹ * (max MR 0 + |lam| * M' ^ (p - 2))
    have hL : ∀ x : M, 0 ≤ -laplaceBeltrami I w_fun x + K * w_fun x := fun x ↦ by
      have hwx := hw_nn x
      have hpow : (w_fun x) ^ (p - 1) ≤ M' ^ (p - 2) * w_fun x := by
        rcases eq_or_lt_of_le hwx with h0 | hpos
        · simp [← h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hwx ((le_abs_self _).trans
            ((hMw x (mem_univ x)).trans (le_max_left _ _))) (by linarith)) hwx
      have hRx : Rscal x ≤ max MR 0 :=
        (le_abs_self _).trans ((hMR x (mem_univ x)).trans (le_max_left _ _))
      have hcl := hw_pde x; rw [conformalLaplacian_def I w_fun x] at hcl
      have hmul : 0 ≤ an * (-laplaceBeltrami I w_fun x + K * w_fun x) := by
        rw [show an * (-laplaceBeltrami I w_fun x + K * w_fun x) =
            lam * (w_fun x) ^ (p - 1) - Rscal x * w_fun x +
              (max MR 0 + |lam| * M' ^ (p - 2)) * w_fun x by
          have hcancel : an * K = max MR 0 + |lam| * M' ^ (p - 2) := by
            dsimp only [K]; field_simp [han_pos.ne']
          linear_combination hcl + hcancel * w_fun x]
        nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le lam) (Real.rpow_nonneg hwx (p - 1)),
          abs_nonneg lam]
      nlinarith
    rcases eq_zero_or_forall_pos_of_contMDiff_two_laplaceBeltrami_le (by omega) hw_c2 hw_nn
      (by positivity) hL with hzero | hpos
    · exfalso; apply hu_ne
      exact SobolevH1.toLp_injective (Lp.ext ((hw_ae.trans (Filter.Eventually.of_forall hzero))
        |>.trans (show (SobolevH1.toLp (0 : SobolevH1 I M) : M → ℝ) =ᵐ[dV] 0 by
          rw [(SobolevH1.toLp).map_zero]; exact Lp.coeFn_zero _ _ _).symm))
    · exact hpos
  have hw_smooth : ContMDiff I 𝓘(ℝ) ∞ w_fun := fun x₀ ↦ by
    have hB_tgt := subset_closure.trans (hBcl_ch x₀)
    obtain ⟨r, hr, hcl_B⟩ := nhds_basis_closedBall.mem_iff.1 ((B_ch x₀).isOpen.mem_nhds (hz_ch x₀))
    let z₀ := cTo (I := I) hdim_eq x₀ x₀
    let B' : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball z₀ r, isOpen_ball⟩
    have hB'_le : B' ≤ B_ch x₀ := ball_subset_closedBall.trans hcl_B
    have hB'_tgt : B'.carrier ⊆ cTgt (I := I) hdim_eq x₀ :=
      (show B'.carrier ⊆ (B_ch x₀).carrier from hB'_le).trans hB_tgt
    obtain ⟨ha_cd_all, lamE, LamE, ha_ell⟩ := cDivA_contDiffOn_and_elliptic (I := I) hdim_eq x₀
      (isCompact_closedBall z₀ r) (hcl_B.trans hB_tgt)
    let uB' : W1p volume B' 2 := W1p.restrictL hB'_le (uB_ch x₀)
    have huB'_ae : (W1p.value uB' : _ → ℝ) =ᵐ[volume.restrict B'.carrier] urep_ch x₀ :=
      (W1p.value_restrictL_ae hB'_le (uB_ch x₀)).trans
        (ae_restrict_of_ae_restrict_of_subset hB'_le (huB_ae_ch x₀))
    let hB' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun ξ ↦ cDens (I := I) hdim_eq x₀ ξ * an⁻¹ *
      (lam * (urep_ch x₀ ξ) ^ (p - 1) - Rscal (cFrom (I := I) hdim_eq x₀ ξ) * urep_ch x₀ ξ)
    have hurep_pos : ∀ ξ ∈ B'.carrier, 0 < urep_ch x₀ ξ := fun ξ hξ ↦ by
      rw [← hagree x₀ ξ (hB'_le hξ)]; exact hw_pos _
    have hweak_B' : ∀ φ : 𝓓(B', ℝ), energyFormH1 (cDivA (I := I) hdim_eq x₀) 0 0 uB'
        (W1p.ofTestFunctionₗ volume B' 2 φ) =
        (∫ ξ in B'.carrier, inner ℝ (0 : EuclideanSpace ℝ (Fin (n + 1))) (∇ (φ : _ → ℝ) ξ)) +
          ∫ ξ in B'.carrier, hB' ξ * φ ξ := fun φ ↦ by
      simp only [inner_zero_left, integral_zero, zero_add]
      rw [weak_eq_restrict_zero_G hB'_le (hweak_ch x₀) φ]
      exact setIntegral_congr_fun B'.isOpen.measurableSet fun ξ hξ ↦ by
        simp only [hB', an, Rscal, max_eq_left (hurep_pos ξ hξ).le]
    have hboot : ∀ k : ℕ, ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (urep_ch x₀) B'.carrier ∧
        ∀ ξ ∈ B'.carrier, ∃ U ∈ 𝓝 ξ, ∃ K : ℝ≥0,
          HolderOnWith K (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ (k + 2) (urep_ch x₀)) U := by
      intro k; induction k with
      | zero => exact ⟨(hu_c2_ch x₀).mono hB'_le, fun ξ hξ ↦ hu_h2_ch x₀ ξ (hB'_le hξ)⟩
      | succ k ih =>
        have hh_cd : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) hB' B'.carrier :=
          ((((cDens_contDiffOn (I := I) hdim_eq x₀).mono hB'_tgt).mul
            contDiffOn_const).of_le (by simp)).mul ((contDiffOn_const.mul
              (ih.1.rpow_const_of_ne fun ξ hξ ↦ (hurep_pos ξ hξ).ne')).sub
              (((contMDiffOn_iff_contDiffOn.1 (hR_cd.comp_contMDiffOn
                ((cFrom_contMDiffOn (I := I) hdim_eq x₀).mono hB'_tgt))).of_le
                (by simp)).mul ih.1))
        obtain ⟨u₁, hu₁_ae, hu₁_cd, hu₁_h⟩ := exists_contDiffOn_succ_of_energyFormH1 (k + 2)
          (by omega) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
          (ha_ell.mono_set ball_subset_closedBall) (fun i j ↦ (ha_cd_all i j).mono hB'_tgt)
          (G := 0) contDiffOn_const
          (exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ (by norm_num) B'.isOpen
            contDiffOn_const)
          (h := hB') (hh_cd.of_le (by exact_mod_cast Nat.le_succ (k + 1)))
          (exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ (k := k + 1) (by norm_num)
            B'.isOpen hh_cd)
          ⟨urep_ch x₀, huB'_ae, ih.1, ih.2⟩ hweak_B'
        have hu₁_eq : EqOn (urep_ch x₀) u₁ B'.carrier := Measure.eqOn_open_of_ae_eq
          (huB'_ae.symm.trans hu₁_ae) B'.isOpen ih.1.continuousOn hu₁_cd.continuousOn
        refine ⟨hu₁_cd.congr hu₁_eq, fun ξ hξ ↦ ?_⟩
        obtain ⟨U, hU, K, hK⟩ := hu₁_h ξ hξ
        refine ⟨U ∩ B'.carrier, Filter.inter_mem hU (B'.isOpen.mem_nhds hξ), K,
          (hK.mono inter_subset_left).congr fun y hy ↦ ?_⟩
        have hev : urep_ch x₀ =ᶠ[𝓝 y] u₁ :=
          Filter.eventually_of_mem (B'.isOpen.mem_nhds hy.2) hu₁_eq
        exact (hev.iteratedFDeriv ℝ (k + 3)).self_of_nhds.symm
    have hU'_open := (cOpen_props (I := I) hdim_eq x₀ hB'_tgt).1
    exact (((contMDiffOn_iff_contDiffOn.2 (contDiffOn_infty.2 fun k ↦
      (hboot k).1.of_le (by exact_mod_cast Nat.le_add_right k 2))).comp
      ((cTo_contMDiffOn (I := I) hdim_eq x₀).mono inter_subset_left) fun _ hy ↦ hy.2).contMDiffAt
        (hU'_open.mem_nhds ⟨mem_chart_source H x₀, mem_ball_self hr⟩)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU'_open.mem_nhds ⟨mem_chart_source H x₀, mem_ball_self hr⟩)
        fun y hy ↦ by
          simpa [hcFrom_cTo x₀ y hy.1] using hagree x₀ (cTo (I := I) hdim_eq x₀ y) (hB'_le hy.2))
  exact ⟨⟨w_fun, hw_smooth⟩, SobolevH1.toLp_injective (Lp.ext
    (((Lp.ext_iff.1 (SobolevH1.toLp_ofSmooth ⟨w_fun, hw_smooth⟩)).trans
      (ContinuousMap.coeFn_toLp _ _)).trans hw_ae.symm)), hw_pos, hw_pde⟩

/-! ### 5. Unconditional non-degenerate witness on the round 3-sphere `S³` -/

private lemma sphere3_witness_of_fact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (Module.finrank ℝ E = 3 + 1)] (hpt : (Metric.sphere (0 : E) 1).Nonempty) :
    let u₁ : C^∞⟮𝓡 3, Metric.sphere (0 : E) 1; ℝ⟯ := ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩
    ∃ w : C^∞⟮𝓡 3, Metric.sphere (0 : E) 1; ℝ⟯,
      SobolevH1.ofSmooth w = SobolevH1.ofSmooth u₁ ∧ (∀ x, 0 < w x) ∧
      ∀ x, conformalLaplacian (𝓡 3) w x = 6 * (w x) ^ ((6 : ℝ) - 1) := by
  have : ConnectedSpace (Metric.sphere (0 : E) 1) := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank,
      Fact.out (p := Module.finrank ℝ E = 3 + 1)]; norm_num) 0 zero_le_one)
  let u₁ : C^∞⟮𝓡 3, Metric.sphere (0 : E) 1; ℝ⟯ := ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩
  have hae : (SobolevH1.toLp (SobolevH1.ofSmooth u₁) : Metric.sphere (0 : E) 1 → ℝ) =ᵐ[
      riemannianVolume (𝓡 3) (Metric.sphere (0 : E) 1)] fun _ ↦ (1 : ℝ) :=
    (Lp.ext_iff.1 (SobolevH1.toLp_ofSmooth u₁)).trans (ContinuousMap.coeFn_toLp _ _)
  have hne : SobolevH1.ofSmooth u₁ ≠ 0 := fun h0 ↦ by
    have h1 : ∀ᵐ x ∂riemannianVolume (𝓡 3) (Metric.sphere (0 : E) 1), (1 : ℝ) = 0 :=
      hae.symm.trans (by rw [h0, (SobolevH1.toLp).map_zero]; exact Lp.coeFn_zero _ _ _)
    have hpos : (0 : ℝ≥0∞) < riemannianVolume (𝓡 3) (Metric.sphere (0 : E) 1) Set.univ :=
      isOpen_univ.measure_pos _ ⟨⟨hpt.some, hpt.some_mem⟩, mem_univ _⟩
    exact hpos.ne' (by
      rw [← show {x : Metric.sphere (0 : E) 1 | ¬((1 : ℝ) = 0)} = Set.univ from
        Set.ext fun _ ↦ by simp]; simpa [ae_iff] using h1)
  refine exists_smooth_pos_of_weak_yamabe_subcritical_or_critical
    (I := 𝓡 3) (M := Metric.sphere (0 : E) 1) (p := 6) (by simp) (by norm_num)
    (by simp [criticalExponent_def]; norm_num) (hae.mono fun _ h ↦ by rw [h]; exact zero_le_one) hne
    ⟨3 * (3 - 2) / 4 * roundSphereVolume 3 ^ (2 / (3 : ℝ)), 3 * (3 - 2) / 4,
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (roundSphereVolume_pos 3) _), by norm_num,
      fun w ↦ by simpa [finrank_euclideanSpace_fin] using
        ⟨memLp_criticalExponent_toLp_sphere (E := E) (n := 3) (by omega) w,
          sharpSobolev_sphere_H1_volume (E := E) (n := 3) (by omega) w⟩⟩ fun φ ↦ ?_
  rw [show SobolevH1.dirichletForm (SobolevH1.ofSmooth u₁) φ = 0 from SobolevH1.induction_on φ
    (isClosed_eq (SobolevH1.dirichletForm (SobolevH1.ofSmooth u₁)).continuous continuous_const)
    fun ψ ↦ by
      rw [SobolevH1.dirichletForm_ofSmooth]
      simp [show ∀ x, mgradient (𝓡 3) u₁ x = 0 from fun _ ↦
        mgradient_eq_zero_iff.2 (mvfderiv_const (1 : ℝ))], mul_zero, zero_add, ← integral_const_mul]
  exact integral_congr_ae (hae.mono fun x hx ↦ by
    dsimp only; rw [hx, scalarCurvature_sphere (E := E) (n := 3) x]; norm_num)
/-- Unconditional non-degenerate witness on `S³` (`p = p_3 = 6`, `u = 1`, `λ = 6`). -/
private example :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
    ∃ w : C^∞⟮𝓡 3, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1; ℝ⟯,
      SobolevH1.ofSmooth w = SobolevH1.ofSmooth ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩ ∧
      (∀ x, 0 < w x) ∧ ∀ x, conformalLaplacian (𝓡 3) w x = 6 * (w x) ^ ((6 : ℝ) - 1) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  sphere3_witness_of_fact ⟨EuclideanSpace.single 0 1, by
    change dist (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 1
    rw [dist_zero_right]
    exact (PiLp.norm_single 2 (fun _ : Fin 4 ↦ ℝ) 0 (1 : ℝ)).trans (by norm_num)⟩
end PaperLib.ConformalGeometry
