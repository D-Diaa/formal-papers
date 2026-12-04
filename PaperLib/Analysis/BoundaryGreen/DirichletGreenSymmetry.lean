module

public import PaperLib.Analysis.BoundaryGreen.DirichletGreen
public import PaperLib.Analysis.BoundaryGreen.GreenCollarCutoff

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Mollified Dirichlet Green Kernel and Kernel Symmetry

This module constructs the radial mollification `mollifiedFundSol` of the fundamental solution
$\Gamma_N$ and the mollified Dirichlet Green function
$G_{\Omega, \varepsilon}(x, y) = (\Gamma_N * \eta_\varepsilon)(x - y) - h^x(y)$ on bounded
$C^2$ domains $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), establishing exterior agreement with
$G_\Omega(x, y)$, nonnegativity, near-pole domination, and symmetry
$G_\Omega(x, y) = G_\Omega(y, x)$.

## Main declarations

* `TauCeti.PDE.mollifiedFundSol`, `TauCeti.PDE.contDiff_mollifiedFundSol`,
  `TauCeti.PDE.laplacian_mollifiedFundSol`,
  `TauCeti.PDE.mollifiedFundSol_eq_fundamentalSolution_of_lt_norm`,
  `TauCeti.PDE.abs_mollifiedFundSol_le`: smooth radial mollification of $\Gamma_N$.
* `TauCeti.PDE.mollifiedGreen`, `TauCeti.PDE.contDiffOn_mollifiedGreen`,
  `TauCeti.PDE.continuousOn_mollifiedGreen`,
  `TauCeti.PDE.mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist`,
  `TauCeti.PDE.mollifiedGreen_eq_zero_of_mem_frontier`,
  `TauCeti.PDE.laplacian_mollifiedGreen`, `TauCeti.PDE.mollifiedGreen_nonneg`:
  regularized Dirichlet Green kernel $G_{\Omega, \varepsilon}$.
* `TauCeti.PDE.boundaryGreenKernel_symm`: symmetry $G_\Omega(x, y) = G_\Omega(y, x)$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open PaperLib.PDE
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 3. Symmetry, Green Representation Formula, Comparison, and Unit-Ball Torsion -/

section Symmetry

private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- Smooth radial mollification `(collarMollifier N ε) * (fundamentalSolution N)` on `ℝ^N`. -/
def mollifiedFundSol (N : ℕ) (ε : ℝ) (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (collarMollifier N ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fundamentalSolution N) w

/-- `mollifiedFundSol N ε` is `C^∞` for `ε > 0`. -/
theorem contDiff_mollifiedFundSol {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollifiedFundSol N ε) :=
  (hasCompactSupport_collarMollifier hε).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_collarMollifier N ε) (locallyIntegrable_fundamentalSolution hN)

/-- Pointwise distributional-to-classical identity
`Δ (mollifiedFundSol N ε) = -collarMollifier N ε`. -/
theorem laplacian_mollifiedFundSol {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    Δ (mollifiedFundSol N ε) = -collarMollifier N ε := by
  have hlsmul_flip : (ContinuousLinearMap.lsmul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
    ext; simp
  have hflip : mollifiedFundSol N ε =
      fundamentalSolution N ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] collarMollifier N ε := by
    ext w
    dsimp only [mollifiedFundSol]
    rw [← convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ), hlsmul_flip]
  rw [hflip]
  refine TauCeti.laplacian_convolution_eq_neg_of_integral_laplacian_mul
    (locallyIntegrable_fundamentalSolution hN) ?_
    ((contDiff_collarMollifier N ε).of_le (by simp))
    (hasCompactSupport_collarMollifier hε)
  intro φ hφ hφc x
  calc ∫ y, Δ φ y * fundamentalSolution N (x - y)
      = -∫ y, fundamentalSolution N (x - y) * (-Δ φ y) := by
          rw [← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          ring
    _ = -φ x := by rw [integral_fundamentalSolution_sub_mul_neg_laplacian hN x hφ hφc]

private lemma integrable_collarMollifier_mul_fundamentalSolution_sub {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun t ↦ collarMollifier N ε t * fundamentalSolution N (w - t)) volume := by
  have hloc : IntegrableOn (fun t ↦ fundamentalSolution N (w - t))
      (Metric.closedBall 0 ε) volume := by
    have hcomp : IntegrableOn (fundamentalSolution N)
        ((fun t ↦ w - t) '' Metric.closedBall 0 ε) volume :=
      (locallyIntegrable_fundamentalSolution hN).integrableOn_isCompact
        ((isCompact_closedBall 0 ε).image (continuous_const.sub continuous_id))
    have hpre := ((Measure.measurePreserving_sub_left volume w).integrableOn_comp_preimage
      (Homeomorph.subLeft w).measurableEmbedding).mpr hcomp
    exact hpre.mono_set (Set.subset_preimage_image _ _)
  have hprod_on : IntegrableOn
      (fun t ↦ collarMollifier N ε t * fundamentalSolution N (w - t))
      (Metric.closedBall 0 ε) volume :=
    hloc.bdd_mul (contDiff_collarMollifier N ε).continuous.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (collarMollifier_nonneg hε t)]
        exact collarMollifier_le hN hε t)
  rw [← integrable_indicator_iff measurableSet_closedBall] at hprod_on
  refine hprod_on.congr (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht]
    have hgt : ε < ‖t‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at ht; exact ht
    dsimp only
    rw [collarMollifier_eq_zero_of_le_norm hε hgt.le, zero_mul]

/-- Outside `Metric.closedBall 0 ε`, `mollifiedFundSol N ε w` coincides with
`fundamentalSolution N w`. -/
theorem mollifiedFundSol_eq_fundamentalSolution_of_lt_norm {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 < ε) {w : EuclideanSpace ℝ (Fin N)} (hw : ε < ‖w‖) :
    mollifiedFundSol N ε w = fundamentalSolution N w := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hN⟩ 1, by simp⟩
  have hrad : ∀ (r : ℝ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1),
      collarMollifier N ε (r • (θ : EuclideanSpace ℝ (Fin N))) =
        collarMollifier N ε (r • (θ₀ : EuclideanSpace ℝ (Fin N))) := fun r θ ↦
    collarMollifier_eq_of_norm_eq ε (by simp [norm_smul])
  have hharm : HarmonicOnNhd (fun t ↦ fundamentalSolution N (w - t))
      (Metric.closedBall 0 ε) := by
    intro t ht
    have hne : w - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      subst h
      exact not_le_of_gt hw (mem_closedBall_zero_iff.mp ht)
    have hcd : ContDiffAt ℝ 2 (fun z ↦ fundamentalSolution N (w - z)) t :=
      ((contDiffAt_fundamentalSolution hN hne).comp t
        (contDiffAt_const.sub contDiffAt_id)).of_le le_top
    refine ⟨hcd, ?_⟩
    have ht_ball : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ‖w‖ := by
      rw [mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.mp ht).trans_lt hw
    filter_upwards [isOpen_ball.mem_nhds ht_ball] with z hz
    have hne_z : w - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      subst h
      rw [mem_ball_zero_iff] at hz
      exact lt_irrefl _ hz
    have hlap : Δ (fun y ↦ fundamentalSolution N (w - y)) z =
        Δ (fundamentalSolution N) (w - z) := by
      let e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin N) :=
        (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin N))).toAffineIsometryEquiv.trans
          (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin N)) w)
      rw [show (fun y ↦ fundamentalSolution N (w - y)) = fundamentalSolution N ∘ e from
          funext fun y ↦ by simp [e, sub_eq_add_neg],
        congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right e (fundamentalSolution N)) z]
      simp [e, sub_eq_add_neg]
    rw [hlap, (harmonicOnNhd_fundamentalSolution_compl_zero hN (w - z)
      (Set.mem_compl_singleton_iff.mpr hne_z)).2.self_of_nhds]
    rfl
  have hint_prod : Integrable
      (fun t ↦ collarMollifier N ε t * fundamentalSolution N (w - t)) volume := by
    have hcont : ContinuousOn (fun t ↦ fundamentalSolution N (w - t)) (Metric.closedBall 0 ε) :=
      hharm.contDiffOn.continuousOn
    have hprod_on : IntegrableOn
        (fun t ↦ collarMollifier N ε t * fundamentalSolution N (w - t))
        (Metric.closedBall 0 ε) volume :=
      (hcont.integrableOn_compact (isCompact_closedBall 0 ε)).bdd_mul
        (contDiff_collarMollifier N ε).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (collarMollifier_nonneg hε t)]
          exact collarMollifier_le hN hε t)
    rw [← integrable_indicator_iff measurableSet_closedBall] at hprod_on
    refine hprod_on.congr (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      have hgt : ε < ‖t‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at ht; exact ht
      dsimp only
      rw [collarMollifier_eq_zero_of_le_norm hε hgt.le, zero_mul]
  rw [mollifiedFundSol, convolution_def]
  simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_prod]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) •
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          collarMollifier N ε (r • (θ : EuclideanSpace ℝ (Fin N))) *
            fundamentalSolution N (w - r • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere =
      fundamentalSolution N w *
        (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) •
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            collarMollifier N ε (r • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere) := by
    intro r hr
    rcases le_or_gt r ε with hrε | hrε
    · simp_rw [hrad r]
      rw [integral_const_mul, integral_const]
      have hmv := (hharm.mono (Metric.closedBall_subset_closedBall hrε)).integral_toSphere_eq
        (μ := volume) hr.le
      simp only [zero_add, sub_zero] at hmv
      rw [hmv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    · have hzero : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          collarMollifier N ε (r • (θ : EuclideanSpace ℝ (Fin N))) = 0 := fun θ ↦
        collarMollifier_eq_zero_of_le_norm hε (by simp [norm_smul, abs_of_pos hr, hrε.le])
      simp [hzero]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    ← TauCeti.integral_eq_integral_Ioi_integral_toSphere _
      ((contDiff_collarMollifier N ε).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_collarMollifier hε)),
    integral_collarMollifier hN hε, mul_one]

/-- Smooth mollified Dirichlet Green function
`mollifiedFundSol N ε (x - y) - boundaryGreenCorrector N Ω x y`. -/
def mollifiedGreen (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  mollifiedFundSol N ε (x - y) - boundaryGreenCorrector N Ω x y

/-- `mollifiedGreen N Ω ε x` is `C²` on `Ω` for `ε > 0` and `x ∈ Ω`. -/
theorem contDiffOn_mollifiedGreen {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ContDiffOn ℝ 2 (mollifiedGreen N Ω ε x) Ω := by
  have hm : ContDiff ℝ 2 (fun y ↦ mollifiedFundSol N ε (x - y)) :=
    ((contDiff_mollifiedFundSol hN hε).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  exact hm.contDiffOn.sub (harmonicOnNhd_boundaryGreenCorrector hΩ hx).contDiffOn

/-- `mollifiedGreen N Ω ε x` is continuous on `closure Ω` for `ε > 0` and `x ∈ Ω`. -/
theorem continuousOn_mollifiedGreen {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ContinuousOn (mollifiedGreen N Ω ε x) (closure Ω) :=
  (((contDiff_mollifiedFundSol hN hε).continuous.comp
    (continuous_const.sub continuous_id)).continuousOn).sub
    (continuousOn_boundaryGreenCorrector hΩ hx)

/-- For `ε < ‖x - y‖` with `x, y ∈ Ω`, `mollifiedGreen N Ω ε x y = boundaryGreenKernel N Ω x y`. -/
theorem mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {ε : ℝ} (hε : 0 < ε)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : ε < ‖x - y‖) :
    mollifiedGreen N Ω ε x y = boundaryGreenKernel N Ω x y := by
  have hne : x ≠ y := sub_ne_zero.mp fun h ↦ by
    rw [h, norm_zero] at hxy; linarith
  rw [mollifiedGreen, mollifiedFundSol_eq_fundamentalSolution_of_lt_norm hN hε hxy,
    boundaryGreenKernel_eq_sub hx hy hne]

/-- For `0 < ε < Metric.boundaryDist Ω x`, `mollifiedGreen N Ω ε x` vanishes on `frontier Ω`. -/
theorem mollifiedGreen_eq_zero_of_mem_frontier {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    (hεx : ε < Metric.boundaryDist Ω x) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ frontier Ω) :
    mollifiedGreen N Ω ε x z = 0 := by
  have hz_notΩ : z ∉ Ω := fun hzΩ ↦ hz.2 (by rwa [hΩ.isOpen.interior_eq])
  have hxz : ε < ‖x - z‖ := hεx.trans_le (Metric.boundaryDist_le_dist_of_notMem hz_notΩ)
  rw [mollifiedGreen, mollifiedFundSol_eq_fundamentalSolution_of_lt_norm hN hε hxz,
    boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hz, sub_self]

/-- On `Ω`, `Δ (mollifiedGreen N Ω ε x) y = -collarMollifier N ε (x - y)`. -/
theorem laplacian_mollifiedGreen {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {ε : ℝ} (hε : 0 < ε) {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    Δ (mollifiedGreen N Ω ε x) y = -collarMollifier N ε (x - y) := by
  have hm_at : ContDiffAt ℝ 2 (fun z ↦ mollifiedFundSol N ε (x - z)) y :=
    (((contDiff_mollifiedFundSol hN hε).of_le (by simp)).comp
      (contDiff_const.sub contDiff_id)).contDiffAt
  have hc_at : ContDiffAt ℝ 2 (boundaryGreenCorrector N Ω x) y :=
    ((harmonicOnNhd_boundaryGreenCorrector hΩ hx).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hy))
  have hlap_m : Δ (fun z ↦ mollifiedFundSol N ε (x - z)) y =
      Δ (mollifiedFundSol N ε) (x - y) := by
    let e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin N) :=
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin N))).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin N)) x)
    rw [show (fun z ↦ mollifiedFundSol N ε (x - z)) = mollifiedFundSol N ε ∘ e from
        funext fun z ↦ by simp [e, sub_eq_add_neg],
      congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right e (mollifiedFundSol N ε)) y]
    simp [e, sub_eq_add_neg]
  change Δ ((fun z ↦ mollifiedFundSol N ε (x - z)) - boundaryGreenCorrector N Ω x) y = _
  rw [hm_at.laplacian_sub hc_at, hlap_m, laplacian_mollifiedFundSol hN hε,
    Pi.neg_apply, ((harmonicOnNhd_boundaryGreenCorrector hΩ hx y hy).2.self_of_nhds),
    Pi.zero_apply, sub_zero]

/-- Nonnegativity of `mollifiedGreen N Ω ε x` on `closure Ω` for
`0 < ε < Metric.boundaryDist Ω x`. -/
theorem mollifiedGreen_nonneg {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    (hεx : ε < Metric.boundaryDist Ω x) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ closure Ω) :
    0 ≤ mollifiedGreen N Ω ε x y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  refine TauCeti.ge_of_laplacian_nonpos_ge_frontier hΩ.isCompact_closure
    (continuousOn_mollifiedGreen hΩ hε hx)
    (fun z hz ↦ by
      rw [hΩ.interior_closure_eq] at hz
      exact (contDiffOn_mollifiedGreen hΩ hε hx).contDiffAt (hΩ.isOpen.mem_nhds hz))
    (fun z hz ↦ by
      rw [hΩ.interior_closure_eq] at hz
      rw [laplacian_mollifiedGreen hΩ hε hx hz]
      exact neg_nonpos.mpr (collarMollifier_nonneg hε _))
    (fun z hz ↦ by
      rw [hΩ.frontier_closure_eq] at hz
      rw [mollifiedGreen_eq_zero_of_mem_frontier hΩ hε hx hεx hz]) hy

private lemma continuousOn_gradient_of_contDiffOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (∇ u) Ω := by
  have h1 : ContinuousOn (fderiv ℝ u) Ω := by
    intro z hz
    obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_tsupp⟩ :=
      (isCompact_singleton (x := z)).exists_contDiff_cutoff hΩ (singleton_subset_iff.mpr hz)
    have h_ext : ContDiff ℝ 2 (fun y ↦ u y * ψ y) :=
      (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hu
        (hψ_cd.of_le (by simp)).contDiffOn hΩ hψ_tsupp
    have hev : fderiv ℝ (fun y ↦ u y * ψ y) =ᶠ[𝓝 z] fderiv ℝ u := by
      have hψ1 : ∀ᶠ y in 𝓝 z, ψ =ᶠ[𝓝 y] 1 :=
        eventually_eventually_nhds.mpr (mem_interior_iff_mem_nhds.mp (hψ_one (mem_singleton z)))
      filter_upwards [hψ1] with y hy
      have hu_eq : (fun w ↦ u w * ψ w) =ᶠ[𝓝 y] u := by
        filter_upwards [hy] with w hw; simp [hw]
      exact hu_eq.fderiv_eq
    exact ((h_ext.continuous_fderiv two_ne_zero).continuousAt.congr_of_eventuallyEq
      hev.symm).continuousWithinAt
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn h1

/-- **Symmetry of the Dirichlet Green kernel**: for every bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`),
`boundaryGreenKernel N Ω x y = boundaryGreenKernel N Ω y x` for all `x, y`. -/
theorem boundaryGreenKernel_symm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    (x y : EuclideanSpace ℝ (Fin N)) :
    boundaryGreenKernel N Ω x y = boundaryGreenKernel N Ω y x := by
  by_cases hx : x ∈ Ω
  swap
  · rw [boundaryGreenKernel_eq_zero_of_notMem_left hx,
      boundaryGreenKernel_eq_zero_of_notMem_right _ hx]
  by_cases hy : y ∈ Ω
  swap
  · rw [boundaryGreenKernel_eq_zero_of_notMem_right _ hy,
      boundaryGreenKernel_eq_zero_of_notMem_left hy]
  by_cases hxy : x = y
  · subst hxy; rfl
  obtain ⟨δ_bx, C_x, C_gx, hδ_bx, hC_x, hC_gx, hδ_bx_lt, hbd_x⟩ :=
    IsC2Domain.exists_linear_boundary_and_grad_bound_boundaryGreenKernel hΩ hx
  obtain ⟨δ_by, C_y, C_gy, hδ_by, hC_y, hC_gy, hδ_by_lt, hbd_y⟩ :=
    IsC2Domain.exists_linear_boundary_and_grad_bound_boundaryGreenKernel hΩ hy
  let δ_b : ℝ := min δ_bx δ_by
  have hδ_b : 0 < δ_b := lt_min hδ_bx hδ_by
  let ε₀ : ℝ := min δ_b (‖x - y‖ / 3)
  have hε₀ : 0 < ε₀ := lt_min hδ_b (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (by norm_num))
  let ε : ℕ → ℝ := fun n ↦ ε₀ / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ n, ε n < ε₀ := fun n ↦ by
    dsimp [ε]; exact div_lt_self hε₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hgreen_symm_n : ∀ n : ℕ,
      ∫ z in Ω, boundaryGreenKernel N Ω x z * collarMollifier N (ε n) (y - z) =
        ∫ z in Ω, boundaryGreenKernel N Ω y z * collarMollifier N (ε n) (x - z) := by
    intro n
    let u := mollifiedGreen N Ω (ε n) x
    let v := mollifiedGreen N Ω (ε n) y
    have hεn_lt_bx : ε n < δ_bx := (hε_lt n).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hεn_lt_by : ε n < δ_by := (hε_lt n).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hεn_lt_dx : ε n < Metric.boundaryDist Ω x := by linarith
    have hεn_lt_dy : ε n < Metric.boundaryDist Ω y := by linarith
    have hu_eq_strip : ∀ z ∈ Metric.boundaryStrip Ω δ_b,
        u =ᶠ[𝓝 z] boundaryGreenKernel N Ω x := by
      intro z hz
      have hz_bx : z ∈ Metric.boundaryStrip Ω δ_bx :=
        Metric.boundaryStrip_mono_right Ω (min_le_left _ _) hz
      have hzd_pos : 0 < Metric.boundaryDist Ω z :=
        Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hz.1
      have hxz : δ_bx < ‖x - z‖ := by
        have hlip := Metric.abs_boundaryDist_sub_le Ω x z
        have hzd : Metric.boundaryDist Ω z < δ_bx := (Metric.mem_boundaryStrip_iff.mp hz_bx).2
        rw [← dist_eq_norm]
        calc δ_bx = 2 * δ_bx - δ_bx := by ring
          _ < Metric.boundaryDist Ω x - Metric.boundaryDist Ω z :=
              sub_lt_sub (by linarith) hzd
          _ ≤ dist x z := (abs_le.mp hlip).2
      let r_z : ℝ := min ((δ_bx - ε n) / 2) (Metric.boundaryDist Ω z / 2)
      have hr_z : 0 < r_z := lt_min (half_pos (sub_pos.mpr hεn_lt_bx)) (half_pos hzd_pos)
      filter_upwards [Metric.ball_mem_nhds z hr_z] with w hw
      have hwx : ε n < ‖x - w‖ := by
        have htri : ‖x - z‖ ≤ ‖x - w‖ + ‖w - z‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - w) (w - z)
        have : ‖w - z‖ < (δ_bx - ε n) / 2 := by
          rw [← dist_eq_norm]
          exact (mem_ball.mp hw).trans_le (min_le_left _ _)
        linarith
      have hwΩ : w ∈ Ω := by
        by_contra hwΩ
        have hle : Metric.boundaryDist Ω z ≤ dist z w :=
          Metric.boundaryDist_le_dist_of_notMem hwΩ
        have hlt : dist z w < Metric.boundaryDist Ω z / 2 := by
          rw [dist_comm]
          exact (mem_ball.mp hw).trans_le (min_le_right _ _)
        linarith
      exact mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist (hN := hN) (hε_pos n) hx hwΩ hwx
    have hv_eq_strip : ∀ z ∈ Metric.boundaryStrip Ω δ_b,
        v =ᶠ[𝓝 z] boundaryGreenKernel N Ω y := by
      intro z hz
      have hz_by : z ∈ Metric.boundaryStrip Ω δ_by :=
        Metric.boundaryStrip_mono_right Ω (min_le_right _ _) hz
      have hzd_pos : 0 < Metric.boundaryDist Ω z :=
        Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hz.1
      have hyz : δ_by < ‖y - z‖ := by
        have hlip := Metric.abs_boundaryDist_sub_le Ω y z
        have hzd : Metric.boundaryDist Ω z < δ_by := (Metric.mem_boundaryStrip_iff.mp hz_by).2
        rw [← dist_eq_norm]
        calc δ_by = 2 * δ_by - δ_by := by ring
          _ < Metric.boundaryDist Ω y - Metric.boundaryDist Ω z :=
              sub_lt_sub (by linarith) hzd
          _ ≤ dist y z := (abs_le.mp hlip).2
      let r_z : ℝ := min ((δ_by - ε n) / 2) (Metric.boundaryDist Ω z / 2)
      have hr_z : 0 < r_z := lt_min (half_pos (sub_pos.mpr hεn_lt_by)) (half_pos hzd_pos)
      filter_upwards [Metric.ball_mem_nhds z hr_z] with w hw
      have hwy : ε n < ‖y - w‖ := by
        have htri : ‖y - z‖ ≤ ‖y - w‖ + ‖w - z‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - w) (w - z)
        have : ‖w - z‖ < (δ_by - ε n) / 2 := by
          rw [← dist_eq_norm]
          exact (mem_ball.mp hw).trans_le (min_le_left _ _)
        linarith
      have hwΩ : w ∈ Ω := by
        by_contra hwΩ
        have hle : Metric.boundaryDist Ω z ≤ dist z w :=
          Metric.boundaryDist_le_dist_of_notMem hwΩ
        have hlt : dist z w < Metric.boundaryDist Ω z / 2 := by
          rw [dist_comm]
          exact (mem_ball.mp hw).trans_le (min_le_right _ _)
        linarith
      exact mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist (hN := hN) (hε_pos n) hy hwΩ hwy
    have hu_lin : ∀ z ∈ Metric.boundaryStrip Ω δ_b, |u z| ≤ C_x * Metric.boundaryDist Ω z := by
      intro z hz
      have hz_bx := Metric.boundaryStrip_mono_right Ω (min_le_left _ _) hz
      rw [(hu_eq_strip z hz).self_of_nhds,
        abs_of_nonneg (boundaryGreenKernel_nonneg hΩ x z)]
      exact (hbd_x z hz_bx).1
    have hv_lin : ∀ z ∈ Metric.boundaryStrip Ω δ_b, |v z| ≤ C_y * Metric.boundaryDist Ω z := by
      intro z hz
      have hz_by := Metric.boundaryStrip_mono_right Ω (min_le_right _ _) hz
      rw [(hv_eq_strip z hz).self_of_nhds,
        abs_of_nonneg (boundaryGreenKernel_nonneg hΩ y z)]
      exact (hbd_y z hz_by).1
    have hu_grad : ∀ z ∈ Metric.boundaryStrip Ω δ_b, ‖fderiv ℝ u z‖ ≤ C_gx := by
      intro z hz
      rw [(hu_eq_strip z hz).fderiv_eq]
      exact (hbd_x z (Metric.boundaryStrip_mono_right Ω (min_le_left _ _) hz)).2
    have hv_grad : ∀ z ∈ Metric.boundaryStrip Ω δ_b, ‖fderiv ℝ v z‖ ≤ C_gy := by
      intro z hz
      rw [(hv_eq_strip z hz).fderiv_eq]
      exact (hbd_y z (Metric.boundaryStrip_mono_right Ω (min_le_right _ _) hz)).2
    have hu_cd := contDiffOn_mollifiedGreen hΩ (hε_pos n) hx
    have hv_cd := contDiffOn_mollifiedGreen hΩ (hε_pos n) hy
    have hint_gv : IntegrableOn (fun z ↦ ⟪∇ u z, ∇ v z⟫_ℝ) Ω volume := by
      let K_in : Set (EuclideanSpace ℝ (Fin N)) :=
        {z ∈ closure Ω | δ_b / 2 ≤ Metric.boundaryDist Ω z}
      have hK_closed : IsClosed K_in :=
        isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_boundaryDist Ω))
      have hK_cpt : IsCompact K_in :=
        hΩ.isCompact_closure.of_isClosed_subset hK_closed fun _ hz ↦ hz.1
      have hK_sub : K_in ⊆ Ω := fun z hz ↦ by
        by_contra hzΩ
        have hd0 := Metric.boundaryDist_eq_zero_of_notMem hzΩ
        have hge : δ_b / 2 ≤ Metric.boundaryDist Ω z := hz.2
        linarith [half_pos hδ_b]
      have hgu_cont : ContinuousOn (∇ u) Ω :=
        continuousOn_gradient_of_contDiffOn hΩ.isOpen hu_cd
      have hgv_cont : ContinuousOn (∇ v) Ω :=
        continuousOn_gradient_of_contDiffOn hΩ.isOpen hv_cd
      have hint_K : IntegrableOn (fun z ↦ ⟪∇ u z, ∇ v z⟫_ℝ) K_in volume :=
        ((hgu_cont.inner hgv_cont).mono hK_sub).integrableOn_compact hK_cpt
      have hint_strip : IntegrableOn (fun z ↦ ⟪∇ u z, ∇ v z⟫_ℝ)
          (Metric.boundaryStrip Ω δ_b) volume := by
        refine (integrableOn_const (C := C_gx * C_gy)
          ((measure_mono (Metric.boundaryStrip_subset Ω δ_b)).trans_lt
            hΩ.isBounded.measure_lt_top).ne).mono'
          (((hgu_cont.inner hgv_cont).mono (Metric.boundaryStrip_subset Ω δ_b)).aestronglyMeasurable
            (hΩ.isOpen.boundaryStrip δ_b).measurableSet)
          (ae_restrict_of_forall_mem (hΩ.isOpen.boundaryStrip δ_b).measurableSet fun z hz ↦ ?_)
        rw [Real.norm_eq_abs]
        calc |⟪∇ u z, ∇ v z⟫_ℝ| ≤ ‖∇ u z‖ * ‖∇ v z‖ := abs_real_inner_le_norm _ _
          _ ≤ C_gx * C_gy := by
              rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv]
              exact mul_le_mul (hu_grad z hz) (hv_grad z hz) (norm_nonneg _) hC_gx.le
      have hcov : Ω ⊆ K_in ∪ Metric.boundaryStrip Ω δ_b := fun z hz ↦ by
        by_cases hzs : z ∈ Metric.boundaryStrip Ω δ_b
        · exact Or.inr hzs
        · refine Or.inl ⟨subset_closure hz, ?_⟩
          by_contra hlt
          push Not at hlt
          exact hzs (Metric.mem_boundaryStrip_iff.mpr ⟨hz, by linarith [half_pos hδ_b]⟩)
      exact (hint_K.union hint_strip).mono_set hcov
    have hint_uΔv : IntegrableOn (fun z ↦ u z * Δ v z) Ω volume := by
      have h_eq : EqOn (fun z ↦ u z * Δ v z)
          (fun z ↦ u z * (-collarMollifier N (ε n) (y - z))) Ω := fun z hz ↦ by
        dsimp only
        rw [laplacian_mollifiedGreen hΩ (hε_pos n) hy hz]
      refine IntegrableOn.congr_fun ?_ (fun z hz ↦ (h_eq hz).symm) hΩ.isOpen.measurableSet
      have hcont : ContinuousOn (fun z ↦ u z * (-collarMollifier N (ε n) (y - z))) (closure Ω) :=
        (continuousOn_mollifiedGreen hΩ (hε_pos n) hx).mul
          (((contDiff_collarMollifier N (ε n)).continuous.comp
            (continuous_const.sub continuous_id)).neg.continuousOn)
      exact (hcont.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
    have hint_vΔu : IntegrableOn (fun z ↦ v z * Δ u z) Ω volume := by
      have h_eq : EqOn (fun z ↦ v z * Δ u z)
          (fun z ↦ v z * (-collarMollifier N (ε n) (x - z))) Ω := fun z hz ↦ by
        dsimp only
        rw [laplacian_mollifiedGreen hΩ (hε_pos n) hx hz]
      refine IntegrableOn.congr_fun ?_ (fun z hz ↦ (h_eq hz).symm) hΩ.isOpen.measurableSet
      have hcont : ContinuousOn (fun z ↦ v z * (-collarMollifier N (ε n) (x - z))) (closure Ω) :=
        (continuousOn_mollifiedGreen hΩ (hε_pos n) hy).mul
          (((contDiff_collarMollifier N (ε n)).continuous.comp
            (continuous_const.sub continuous_id)).neg.continuousOn)
      exact (hcont.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
    have hgreen2 := IsC2Domain.integral_mul_laplacian_eq_integral_laplacian_mul hΩ
      hu_cd hv_cd hδ_b hC_x hC_y hC_gx hC_gy hu_lin hv_lin hu_grad hv_grad hint_gv hint_uΔv hint_vΔu
    have hlhs : ∫ z in Ω, u z * Δ v z =
        -∫ z in Ω, boundaryGreenKernel N Ω x z * collarMollifier N (ε n) (y - z) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun z hz ↦ ?_
      rw [laplacian_mollifiedGreen hΩ (hε_pos n) hy hz]
      by_cases hyz : ‖y - z‖ < ε n
      · have hxz : ε n < ‖x - z‖ := by
          have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
          have h3 : 3 * ε n < ‖x - y‖ := by
            have hlt3 : ε n < ‖x - y‖ / 3 := (hε_lt n).trans_le (min_le_right _ _)
            linarith
          rw [norm_sub_rev z y] at htri
          have hep := hε_pos n
          linarith
        dsimp only [u]
        rw [mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist (hN := hN) (hε_pos n) hx hz hxz]; ring
      · push Not at hyz
        rw [collarMollifier_eq_zero_of_le_norm (hε_pos n) hyz, neg_zero, mul_zero, mul_zero,
          neg_zero]
    have hrhs : ∫ z in Ω, v z * Δ u z =
        -∫ z in Ω, boundaryGreenKernel N Ω y z * collarMollifier N (ε n) (x - z) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun z hz ↦ ?_
      rw [laplacian_mollifiedGreen hΩ (hε_pos n) hx hz]
      by_cases hxz : ‖x - z‖ < ε n
      · have hyz : ε n < ‖y - z‖ := by
          have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
            have h1 : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
            rwa [norm_sub_rev z y] at h1
          have h3 : 3 * ε n < ‖x - y‖ := by
            have hlt3 : ε n < ‖x - y‖ / 3 := (hε_lt n).trans_le (min_le_right _ _)
            linarith
          have hep := hε_pos n
          linarith
        dsimp only [v]
        rw [mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist (hN := hN) (hε_pos n) hy hz hyz]; ring
      · push Not at hxz
        rw [collarMollifier_eq_zero_of_le_norm (hε_pos n) hxz, neg_zero, mul_zero, mul_zero,
          neg_zero]
    rw [hlhs, hrhs] at hgreen2
    linarith
  have hlim_x : Tendsto
      (fun n ↦ ∫ z in Ω, boundaryGreenKernel N Ω x z * collarMollifier N (ε n) (y - z))
      atTop (𝓝 (boundaryGreenKernel N Ω x y)) := by
    have heq_univ : ∀ n,
        (∫ z in Ω, boundaryGreenKernel N Ω x z * collarMollifier N (ε n) (y - z)) =
          ∫ z, boundaryGreenKernel N Ω x z * collarMollifier N (ε n) (y - z) := fun n ↦ by
      rw [← integral_indicator hΩ.isOpen.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ Ω
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, boundaryGreenKernel_eq_zero_of_notMem_right x hz, zero_mul]
    simp_rw [heq_univ]
    have hcont_at : ContinuousAt (boundaryGreenKernel N Ω x) y :=
      ((harmonicOnNhd_boundaryGreenKernel hΩ hx y ⟨hy, Ne.symm hxy⟩).1.differentiableAt
        two_ne_zero).continuousAt
    have hint_ball : IntegrableOn (boundaryGreenKernel N Ω x) (Metric.closedBall y ε₀) volume := by
      have hsub : Metric.closedBall y ε₀ ⊆ Ω := fun z hz ↦ by
        by_contra hzΩ
        have hdist : Metric.boundaryDist Ω y ≤ ε₀ := by
          refine (Metric.boundaryDist_le_dist_of_notMem hzΩ).trans ?_
          rw [dist_comm]
          exact mem_closedBall.mp hz
        have : ε₀ < Metric.boundaryDist Ω y := by
          have : ε₀ ≤ δ_by := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        linarith
      have hdist_xy : ε₀ < ‖x - y‖ :=
        (min_le_right _ _).trans_lt (by have := norm_pos_iff.mpr (sub_ne_zero.mpr hxy); linarith)
      have hcont_on : ContinuousOn (boundaryGreenKernel N Ω x) (Metric.closedBall y ε₀) :=
        fun z hz ↦ by
          have hxz : x ≠ z := fun h ↦ by
            subst h
            have hle : dist x y ≤ ε₀ := mem_closedBall.mp hz
            rw [dist_eq_norm] at hle
            linarith
          exact (((harmonicOnNhd_boundaryGreenKernel hΩ hx z
            ⟨hsub hz, Ne.symm hxz⟩).1.differentiableAt
            two_ne_zero).continuousAt).continuousWithinAt
      exact hcont_on.integrableOn_compact (isCompact_closedBall y ε₀)
    exact tendsto_integral_mul_collarMollifier hN hcont_at hε₀ hint_ball hε_pos hε_lt hε_tendsto
  have hlim_y : Tendsto
      (fun n ↦ ∫ z in Ω, boundaryGreenKernel N Ω y z * collarMollifier N (ε n) (x - z))
      atTop (𝓝 (boundaryGreenKernel N Ω y x)) := by
    have heq_univ : ∀ n,
        (∫ z in Ω, boundaryGreenKernel N Ω y z * collarMollifier N (ε n) (x - z)) =
          ∫ z, boundaryGreenKernel N Ω y z * collarMollifier N (ε n) (x - z) := fun n ↦ by
      rw [← integral_indicator hΩ.isOpen.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ Ω
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, boundaryGreenKernel_eq_zero_of_notMem_right y hz, zero_mul]
    simp_rw [heq_univ]
    have hcont_at : ContinuousAt (boundaryGreenKernel N Ω y) x :=
      ((harmonicOnNhd_boundaryGreenKernel hΩ hy x ⟨hx, hxy⟩).1.differentiableAt
        two_ne_zero).continuousAt
    have hint_ball : IntegrableOn (boundaryGreenKernel N Ω y) (Metric.closedBall x ε₀) volume := by
      have hsub : Metric.closedBall x ε₀ ⊆ Ω := fun z hz ↦ by
        by_contra hzΩ
        have hdist : Metric.boundaryDist Ω x ≤ ε₀ := by
          refine (Metric.boundaryDist_le_dist_of_notMem hzΩ).trans ?_
          rw [dist_comm]
          exact mem_closedBall.mp hz
        have : ε₀ < Metric.boundaryDist Ω x := by
          have : ε₀ ≤ δ_bx := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        linarith
      have hdist_yx : ε₀ < ‖y - x‖ := by
        rw [norm_sub_rev]
        exact (min_le_right _ _).trans_lt
          (by have := norm_pos_iff.mpr (sub_ne_zero.mpr hxy); linarith)
      have hcont_on : ContinuousOn (boundaryGreenKernel N Ω y) (Metric.closedBall x ε₀) :=
        fun z hz ↦ by
          have hyz : y ≠ z := fun h ↦ by
            subst h
            have hle : dist y x ≤ ε₀ := mem_closedBall.mp hz
            rw [dist_eq_norm] at hle
            linarith
          exact (((harmonicOnNhd_boundaryGreenKernel hΩ hy z
            ⟨hsub hz, Ne.symm hyz⟩).1.differentiableAt
            two_ne_zero).continuousAt).continuousWithinAt
      exact hcont_on.integrableOn_compact (isCompact_closedBall x ε₀)
    exact tendsto_integral_mul_collarMollifier hN hcont_at hε₀ hint_ball hε_pos hε_lt hε_tendsto
  exact tendsto_nhds_unique (hlim_x.congr hgreen_symm_n) hlim_y

private lemma mollifiedFundSol_eq_setIntegral {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin N)) :
    mollifiedFundSol N ε w =
      ∫ t in Metric.closedBall 0 ε, collarMollifier N ε t * fundamentalSolution N (w - t) := by
  rw [mollifiedFundSol, convolution_def]
  simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht]
    have hgt : ε < ‖t‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at ht; exact ht
    dsimp only
    rw [collarMollifier_eq_zero_of_le_norm hε hgt.le, zero_mul]

private lemma setIntegral_abs_fundamentalSolution_sub_le {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} {w : EuclideanSpace ℝ (Fin N)} (hw_lt : ‖w‖ < ε) :
    ∫ t in Metric.closedBall 0 ε, |fundamentalSolution N (w - t)| ≤
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε), |fundamentalSolution N z| := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_ball,
    ← integral_sub_left_eq_self
      (fun t ↦ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ε).indicator
        (fun s ↦ |fundamentalSolution N (w - s)|) t) volume w]
  have hint_rhs : Integrable
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε)).indicator
        (fun z ↦ |fundamentalSolution N z|)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (((locallyIntegrable_fundamentalSolution hN).integrableOn_isCompact
        (isCompact_closedBall 0 (2 * ε))).mono_set ball_subset_closedBall).norm
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
    hint_rhs (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : w - z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
  · rw [indicator_of_mem hz, sub_sub_cancel]
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε) := by
      rw [mem_ball_zero_iff]
      rw [mem_closedBall_zero_iff] at hz
      have h1 : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
        simpa [norm_sub_rev z w] using norm_add_le w (z - w)
      linarith
    rw [indicator_of_mem hz_ball]
  · rw [indicator_of_notMem hz]
    exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _

private lemma abs_mollifiedFundSol_two_le :
    ∃ C_m > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      ∀ {w : EuclideanSpace ℝ (Fin 2)}, 0 < ‖w‖ → ‖w‖ < ε →
        |mollifiedFundSol 2 ε w| ≤ C_m * (|fundamentalSolution 2 w| + 1) := by
  have hN2 : 1 ≤ 2 := by norm_num
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_euclideanSpace hN2
  let I_bump : ℝ := ∫ t, unitRadialBump 2 t
  have hI_pos : 0 < I_bump := integral_unitRadialBump_pos hN2
  let I_log : ℝ := ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |Real.log ‖u‖|
  have hlog_loc : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ |Real.log ‖u‖|)
      (Metric.ball 0 1) volume := by
    have heq : EqOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ |Real.log ‖u‖|)
        (fun u ↦ (2 * Real.pi) * |fundamentalSolution 2 u|) (Metric.ball 0 1) := fun u _ ↦ by
      dsimp only
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      rw [fundamentalSolution_two, abs_mul, abs_neg, one_div, abs_inv,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      field_simp [hpi]
    have hbase : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (2 * Real.pi) * |fundamentalSolution 2 u|) (Metric.ball 0 1) volume :=
      ((((locallyIntegrable_fundamentalSolution hN2).integrableOn_isCompact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall).norm).const_mul (2 * Real.pi)
    exact IntegrableOn.congr_fun hbase (fun u hu ↦ (heq hu).symm) measurableSet_ball
  have hI_log_nn : 0 ≤ I_log := setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _
  let V₂ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let C₂ : ℝ := I_bump⁻¹ * 4 * (2 * Real.pi * V₂ + I_log) + 1
  refine ⟨C₂, by positivity, fun {ε} hε _ {w} hw_pos hw_lt ↦ ?_⟩
  rw [mollifiedFundSol_eq_setIntegral hε w]
  have h2ε_pos : 0 < 2 * ε := by positivity
  have h2ε_lt1 : 2 * ε < 1 := by linarith
  have hw_lt1 : ‖w‖ < 1 := by linarith
  have hlog_2ε_le : |Real.log (2 * ε)| ≤ |Real.log ‖w‖| := by
    rw [abs_of_nonpos (Real.log_nonpos h2ε_pos.le h2ε_lt1.le),
      abs_of_nonpos (Real.log_nonpos (norm_nonneg w) hw_lt1.le)]
    exact neg_le_neg (Real.log_le_log hw_pos (by linarith))
  have hcomp :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε), |Real.log ‖z‖|) ≤
        (2 * ε) ^ 2 * (|Real.log (2 * ε)| * V₂ + I_log) := by
    have hpre : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ (2 * ε) • u) ⁻¹' Metric.ball 0 (2 * ε) := by
      ext u
      simp only [mem_ball_zero_iff, mem_preimage, norm_smul, Real.norm_of_nonneg h2ε_pos.le]
      exact (mul_lt_iff_lt_one_right h2ε_pos).symm
    let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε)).indicator (fun s ↦ |Real.log ‖s‖|)
    have hscale : ∫ x, g₂ x = (2 * ε) ^ 2 * ∫ u, g₂ ((2 * ε) • u) := by
      rw [Measure.integral_comp_smul_of_nonneg volume g₂ (2 * ε),
        finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 h2ε_pos.ne'), one_mul]
      exact h2ε_pos.le
    have heq_s :
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε), |Real.log ‖z‖|) =
          (2 * ε) ^ 2 *
            ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |Real.log (2 * ε * ‖u‖)| := by
      rw [← integral_indicator measurableSet_ball]
      change ∫ x, g₂ x = _
      rw [hscale, ← integral_indicator measurableSet_ball]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [g₂]
      by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      · have hru : (2 * ε) • u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε) := by
          rw [hpre] at hu; exact hu
        rw [indicator_of_mem hu, indicator_of_mem hru, norm_smul, Real.norm_of_nonneg h2ε_pos.le]
      · have hru : (2 * ε) • u ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε) :=
          fun h ↦ hu (hpre ▸ h)
        rw [indicator_of_notMem hu, indicator_of_notMem hru]
    rw [heq_s]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h_pt : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |Real.log (2 * ε * ‖u‖)| ≤ |Real.log (2 * ε)| + |Real.log ‖u‖| := fun u _ ↦ by
      by_cases hu0 : u = 0
      · subst hu0; simp [abs_nonneg]
      · rw [Real.log_mul h2ε_pos.ne' (norm_ne_zero_iff.mpr hu0)]; exact abs_add_le _ _
    have hint_rhs : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 2) ↦
        |Real.log (2 * ε)| + |Real.log ‖u‖|) (Metric.ball 0 1) volume :=
      (integrableOn_const measure_ball_ne_top).add hlog_loc
    have hint_lhs : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 2) ↦
        |Real.log (2 * ε * ‖u‖)|) (Metric.ball 0 1) volume :=
      hint_rhs.mono'
        (by fun_prop : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦
          |Real.log (2 * ε * ‖u‖)|).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact h_pt u hu)
    calc ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |Real.log (2 * ε * ‖u‖)|
        ≤ ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (|Real.log (2 * ε)| + |Real.log ‖u‖|) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball h_pt
      _ = |Real.log (2 * ε)| * V₂ + I_log := by
          rw [integral_add (integrableOn_const measure_ball_ne_top) hlog_loc,
            setIntegral_const, smul_eq_mul, mul_comm]
  have hint_all := integrable_collarMollifier_mul_fundamentalSolution_sub hN2 hε w
  have hlog_le_fund : |Real.log ‖w‖| ≤ (2 * Real.pi) * |fundamentalSolution 2 w| := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [fundamentalSolution_two, abs_mul, abs_neg, one_div, abs_inv,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    field_simp [hpi]
    exact le_rfl
  have h_eps2 : ε ^ (-(2 : ℝ)) * (2 * ε) ^ 2 = 4 := by
    rw [show -(2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    calc (ε ^ 2)⁻¹ * (2 * ε) ^ 2 = ((ε ^ 2)⁻¹ * ε ^ 2) * 4 := by ring
      _ = 4 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul]
  calc |∫ t in Metric.closedBall 0 ε, collarMollifier 2 ε t * fundamentalSolution 2 (w - t)|
      = ‖∫ t in Metric.closedBall 0 ε, collarMollifier 2 ε t * fundamentalSolution 2 (w - t)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Metric.closedBall 0 ε, |collarMollifier 2 ε t * fundamentalSolution 2 (w - t)| :=
        norm_integral_le_integral_norm _
    _ ≤ (I_bump⁻¹ * ε ^ (-(2 : ℝ))) *
          ∫ t in Metric.closedBall 0 ε, |fundamentalSolution 2 (w - t)| := by
        rw [← integral_const_mul]
        have hloc : IntegrableOn (fun t ↦ |fundamentalSolution 2 (w - t)|)
            (Metric.closedBall 0 ε) volume := by
          have hcomp : IntegrableOn (fun z ↦ |fundamentalSolution 2 z|)
              ((fun t ↦ w - t) '' Metric.closedBall 0 ε) volume :=
            ((locallyIntegrable_fundamentalSolution hN2).integrableOn_isCompact
              ((isCompact_closedBall 0 ε).image (continuous_const.sub continuous_id))).norm
          have hpre := ((Measure.measurePreserving_sub_left volume w).integrableOn_comp_preimage
            (Homeomorph.subLeft w).measurableEmbedding).mpr hcomp
          exact hpre.mono_set (Set.subset_preimage_image _ _)
        refine setIntegral_mono_on hint_all.norm.integrableOn (hloc.const_mul _)
          measurableSet_closedBall fun t _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (collarMollifier_nonneg hε t)]
        exact mul_le_mul_of_nonneg_right (collarMollifier_le hN2 hε t) (abs_nonneg _)
    _ ≤ (I_bump⁻¹ * ε ^ (-(2 : ℝ))) *
          ((2 * ε) ^ 2 * (|Real.log (2 * ε)| * V₂ + I_log)) := by
        have hfund2_le :
            (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε),
              |fundamentalSolution 2 z|) ≤
            ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε), |Real.log ‖z‖| := by
          refine setIntegral_mono_on
            (((locallyIntegrable_fundamentalSolution hN2).integrableOn_isCompact
              (isCompact_closedBall 0 (2 * ε))).mono_set ball_subset_closedBall).norm
            (hlog_loc.mono_set (Metric.ball_subset_ball h2ε_lt1.le))
            measurableSet_ball fun z _ ↦ ?_
          rw [fundamentalSolution_two, abs_mul, abs_neg, one_div, abs_inv,
            abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))
        exact mul_le_mul_of_nonneg_left
          ((setIntegral_abs_fundamentalSolution_sub_le hN2 hw_lt).trans
            (hfund2_le.trans hcomp)) (by positivity)
    _ = I_bump⁻¹ * 4 * (|Real.log (2 * ε)| * V₂ + I_log) := by
        calc (I_bump⁻¹ * ε ^ (-(2 : ℝ))) * ((2 * ε) ^ 2 * (|Real.log (2 * ε)| * V₂ + I_log))
            = I_bump⁻¹ * (ε ^ (-(2 : ℝ)) * (2 * ε) ^ 2) *
                (|Real.log (2 * ε)| * V₂ + I_log) := by ring
          _ = I_bump⁻¹ * 4 * (|Real.log (2 * ε)| * V₂ + I_log) := by rw [h_eps2]
    _ ≤ C₂ * (|fundamentalSolution 2 w| + 1) := by
        have hvol_nn : 0 ≤ V₂ := ENNReal.toReal_nonneg
        have h1 : |Real.log (2 * ε)| * V₂ + I_log ≤
            (2 * Real.pi * V₂ + I_log) * (|fundamentalSolution 2 w| + 1) := by
          nlinarith [abs_nonneg (Real.log (2 * ε)), abs_nonneg (fundamentalSolution 2 w),
            Real.pi_pos]
        dsimp [C₂]
        nlinarith [inv_nonneg.mpr hI_pos.le, abs_nonneg (fundamentalSolution 2 w)]

private lemma abs_mollifiedFundSol_three_le {N : ℕ} (hN3 : 3 ≤ N) :
    ∃ C_m > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      ∀ {w : EuclideanSpace ℝ (Fin N)}, 0 < ‖w‖ → ‖w‖ < ε →
        |mollifiedFundSol N ε w| ≤ C_m * (|fundamentalSolution N w| + 1) := by
  have hN : 1 ≤ N := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let I_bump : ℝ := ∫ t, unitRadialBump N t
  have hI_pos : 0 < I_bump := integral_unitRadialBump_pos hN
  have hN3ℝ : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hdenom_pos : 0 < (N : ℝ) * ((N : ℝ) - 2) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    mul_pos (mul_pos (by positivity) (by linarith)) (TauCeti.volume_real_unitBall_pos N)
  let c_N : ℝ := ((N : ℝ) * ((N : ℝ) - 2) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹
  have hc_pos : 0 < c_N := inv_pos.mpr hdenom_pos
  let I_pow : ℝ := ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖u‖ ^ (2 - (N : ℝ))
  have hpow_loc : IntegrableOn (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u‖ ^ (2 - (N : ℝ)))
      (Metric.ball 0 1) volume := by
    have heq : EqOn (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u‖ ^ (2 - (N : ℝ)))
        (fun u ↦ c_N⁻¹ * fundamentalSolution N u) (Metric.ball 0 1) := fun u _ ↦ by
      dsimp only
      rw [fundamentalSolution_of_three_le hN3, TauCeti.newtonianKernel_def]
      dsimp [c_N]
      rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ hdenom_pos.ne', one_mul]
    have hbase : IntegrableOn (fun u : EuclideanSpace ℝ (Fin N) ↦ c_N⁻¹ * fundamentalSolution N u)
        (Metric.ball 0 1) volume :=
      (((locallyIntegrable_fundamentalSolution hN).integrableOn_isCompact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall).const_mul c_N⁻¹
    exact IntegrableOn.congr_fun hbase (fun u hu ↦ (heq hu).symm) measurableSet_ball
  have hI_pow_nn : 0 ≤ I_pow :=
    setIntegral_nonneg measurableSet_ball fun u _ ↦ Real.rpow_nonneg (norm_nonneg u) _
  let C₃ : ℝ := I_bump⁻¹ * 4 * I_pow + 1
  refine ⟨C₃, by positivity, fun {ε} hε _ {w} hw_pos hw_lt ↦ ?_⟩
  rw [mollifiedFundSol_eq_setIntegral hε w]
  have h2ε_pos : 0 < 2 * ε := by positivity
  have hcomp : (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε), ‖z‖ ^ (2 - (N : ℝ))) =
      (2 * ε) ^ N * ((2 * ε) ^ (2 - (N : ℝ)) * I_pow) := by
    have hpre : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 =
        (fun u : EuclideanSpace ℝ (Fin N) ↦ (2 * ε) • u) ⁻¹' Metric.ball 0 (2 * ε) := by
      ext u
      simp only [mem_ball_zero_iff, mem_preimage, norm_smul, Real.norm_of_nonneg h2ε_pos.le]
      exact (mul_lt_iff_lt_one_right h2ε_pos).symm
    let g₃ : EuclideanSpace ℝ (Fin N) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε)).indicator (fun s ↦ ‖s‖ ^ (2 - (N : ℝ)))
    have hscale : ∫ x, g₃ x = (2 * ε) ^ N * ∫ u, g₃ ((2 * ε) • u) := by
      rw [Measure.integral_comp_smul_of_nonneg volume g₃ (2 * ε),
        finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero N h2ε_pos.ne'), one_mul]
      exact h2ε_pos.le
    calc ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε), ‖z‖ ^ (2 - (N : ℝ))
        = ∫ x, g₃ x := (integral_indicator measurableSet_ball).symm
      _ = (2 * ε) ^ N * ∫ u, g₃ ((2 * ε) • u) := hscale
      _ = (2 * ε) ^ N * ((2 * ε) ^ (2 - (N : ℝ)) * I_pow) := by
          congr 1
          rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [g₃]
          by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
          · have hru : (2 * ε) • u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε) := by
              rw [hpre] at hu; exact hu
            rw [indicator_of_mem hu, indicator_of_mem hru, norm_smul,
              Real.norm_of_nonneg h2ε_pos.le, Real.mul_rpow h2ε_pos.le (norm_nonneg u)]
          · have hru : (2 * ε) • u ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε) :=
              fun h ↦ hu (hpre ▸ h)
            rw [indicator_of_notMem hu, indicator_of_notMem hru]
  have hint_all := integrable_collarMollifier_mul_fundamentalSolution_sub hN hε w
  have h_eps_cancel : ε ^ (-(N : ℝ)) * (2 * ε) ^ N = 2 ^ N := by
    rw [mul_pow, Real.rpow_neg hε.le, Real.rpow_natCast]
    calc (ε ^ N)⁻¹ * (2 ^ N * ε ^ N) = ((ε ^ N)⁻¹ * ε ^ N) * 2 ^ N := by ring
      _ = 2 ^ N := by rw [inv_mul_cancel₀ (pow_ne_zero N hε.ne'), one_mul]
  have h2N : (2 : ℝ) ^ N * (2 * ε) ^ (2 - (N : ℝ)) = 4 * ε ^ (2 - (N : ℝ)) := by
    rw [Real.mul_rpow zero_le_two hε.le, ← mul_assoc, ← Real.rpow_natCast (2 : ℝ) N,
      ← Real.rpow_add zero_lt_two]
    norm_num
  calc |∫ t in Metric.closedBall 0 ε, collarMollifier N ε t * fundamentalSolution N (w - t)|
      = ‖∫ t in Metric.closedBall 0 ε, collarMollifier N ε t * fundamentalSolution N (w - t)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Metric.closedBall 0 ε, |collarMollifier N ε t * fundamentalSolution N (w - t)| :=
        norm_integral_le_integral_norm _
    _ ≤ (I_bump⁻¹ * ε ^ (-(N : ℝ))) *
          ∫ t in Metric.closedBall 0 ε, |fundamentalSolution N (w - t)| := by
        rw [← integral_const_mul]
        have hloc : IntegrableOn (fun t ↦ |fundamentalSolution N (w - t)|)
            (Metric.closedBall 0 ε) volume := by
          have hcomp : IntegrableOn (fun z ↦ |fundamentalSolution N z|)
              ((fun t ↦ w - t) '' Metric.closedBall 0 ε) volume :=
            ((locallyIntegrable_fundamentalSolution hN).integrableOn_isCompact
              ((isCompact_closedBall 0 ε).image (continuous_const.sub continuous_id))).norm
          have hpre := ((Measure.measurePreserving_sub_left volume w).integrableOn_comp_preimage
            (Homeomorph.subLeft w).measurableEmbedding).mpr hcomp
          exact hpre.mono_set (Set.subset_preimage_image _ _)
        refine setIntegral_mono_on hint_all.norm.integrableOn (hloc.const_mul _)
          measurableSet_closedBall fun t _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (collarMollifier_nonneg hε t)]
        exact mul_le_mul_of_nonneg_right (collarMollifier_le hN hε t) (abs_nonneg _)
    _ ≤ (I_bump⁻¹ * ε ^ (-(N : ℝ))) *
          (c_N * ((2 * ε) ^ N * ((2 * ε) ^ (2 - (N : ℝ)) * I_pow))) := by
        refine mul_le_mul_of_nonneg_left
          ((setIntegral_abs_fundamentalSolution_sub_le hN hw_lt).trans ?_) (by positivity)
        have h_eq_c : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε),
              |fundamentalSolution N z| =
            c_N * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ε),
              ‖z‖ ^ (2 - (N : ℝ)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
          rw [fundamentalSolution_of_three_le hN3, TauCeti.newtonianKernel_def, abs_mul,
            abs_of_pos hc_pos, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
        rw [h_eq_c, hcomp]
    _ ≤ C₃ * (|fundamentalSolution N w| + 1) := by
        rw [fundamentalSolution_of_three_le hN3, TauCeti.newtonianKernel_def, abs_mul,
          abs_of_pos hc_pos, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
        have hrew : (I_bump⁻¹ * ε ^ (-(N : ℝ))) *
              (c_N * ((2 * ε) ^ N * ((2 * ε) ^ (2 - (N : ℝ)) * I_pow))) =
            (I_bump⁻¹ * 4 * I_pow) * (c_N * ε ^ (2 - (N : ℝ))) := by
          calc (I_bump⁻¹ * ε ^ (-(N : ℝ))) *
                (c_N * ((2 * ε) ^ N * ((2 * ε) ^ (2 - (N : ℝ)) * I_pow)))
              = I_bump⁻¹ * (ε ^ (-(N : ℝ)) * (2 * ε) ^ N) *
                  (2 * ε) ^ (2 - (N : ℝ)) * I_pow * c_N := by ring
            _ = I_bump⁻¹ * ((2 : ℝ) ^ N * (2 * ε) ^ (2 - (N : ℝ))) * I_pow * c_N := by
                rw [h_eps_cancel]; ring
            _ = (I_bump⁻¹ * 4 * I_pow) * (c_N * ε ^ (2 - (N : ℝ))) := by
                rw [h2N]; ring
        have hε_pow_le : ε ^ (2 - (N : ℝ)) ≤ ‖w‖ ^ (2 - (N : ℝ)) := by
          rw [Real.rpow_le_rpow_iff_of_neg hε hw_pos (by linarith)]; exact hw_lt.le
        rw [hrew]
        dsimp [C₃]
        have h1 : (I_bump⁻¹ * 4 * I_pow) * (c_N * ε ^ (2 - (N : ℝ))) ≤
            (I_bump⁻¹ * 4 * I_pow) * (c_N * ‖w‖ ^ (2 - (N : ℝ)) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [hc_pos.le]
        nlinarith [mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg w) (2 - (N : ℝ)))]

/-- Near-pole bound `|mollifiedFundSol N ε w| ≤ C_m * (|fundamentalSolution N w| + 1)` for
`0 < ‖w‖ < ε < 1 / 4`. -/
theorem abs_mollifiedFundSol_le {N : ℕ} (hN : 1 ≤ N) :
    ∃ C_m > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      ∀ {w : EuclideanSpace ℝ (Fin N)}, 0 < ‖w‖ → ‖w‖ < ε →
        |mollifiedFundSol N ε w| ≤ C_m * (|fundamentalSolution N w| + 1) := by
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | hN3
  · refine ⟨1, zero_lt_one, fun {ε} hε _ {w} _ hw_lt ↦ ?_⟩
    rw [mollifiedFundSol_eq_setIntegral hε w]
    have hint := integrable_collarMollifier_mul_fundamentalSolution_sub le_rfl hε w
    have hle : ‖∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ε,
          collarMollifier 1 ε t * fundamentalSolution 1 (w - t)‖ ≤
        ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ε, collarMollifier 1 ε t * 1 := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        hint.norm.integrableOn
        (((contDiff_collarMollifier 1 ε).continuous.mul
            continuous_const).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 ε))
        measurableSet_closedBall fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (collarMollifier_nonneg hε t)]
      refine mul_le_mul_of_nonneg_left ?_ (collarMollifier_nonneg hε t)
      rw [fundamentalSolution_one, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_norm]
      have ht_norm : ‖t‖ ≤ ε := mem_closedBall_zero_iff.mp ht
      have hwt : ‖w - t‖ ≤ 2 * ε := (norm_sub_le w t).trans (by linarith)
      linarith
    have h1 : (∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ε,
          collarMollifier 1 ε t * 1) = 1 := by
      simp_rw [mul_one]
      rw [← integral_indicator measurableSet_closedBall]
      have h_ind : ∀ t, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ε).indicator
          (collarMollifier 1 ε) t = collarMollifier 1 ε t := fun t ↦ by
        by_cases ht : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ε
        · rw [indicator_of_mem ht]
        · rw [indicator_of_notMem ht]
          have hgt : ε < ‖t‖ := by
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at ht; exact ht
          exact (collarMollifier_eq_zero_of_le_norm hε hgt.le).symm
      simp_rw [h_ind]
      exact integral_collarMollifier le_rfl hε
    rw [Real.norm_eq_abs] at hle
    calc |∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ε,
            collarMollifier 1 ε t * fundamentalSolution 1 (w - t)|
        ≤ 1 := hle.trans_eq h1
      _ ≤ 1 * (|fundamentalSolution 1 w| + 1) := by linarith [abs_nonneg (fundamentalSolution 1 w)]
  · exact abs_mollifiedFundSol_two_le
  · exact abs_mollifiedFundSol_three_le hN3

end Symmetry

end TauCeti.PDE
