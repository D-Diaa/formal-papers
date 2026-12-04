/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.ChartBootstrap
public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
public import PaperLib.Geometry.GeometricFlowsMinMax.ShiFamilies

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Smooth Limit Metric and Curvature Convergence along Exponentially Decaying Flows

Combining the chart-level compact-uniform `C^∞` convergence of `ChartBootstrap` with the
second-order coordinate jet formulas of `TauCeti` (`riemannOfJet`, `scalarCurvatureOfJet`), this
module proves:

1. **`contDiffOn_of_tendstoUniformlyOn_iteratedFDeriv`**: compact-uniform convergence of all
   `iteratedFDeriv ℝ m` implies `C^∞` regularity of the limit and convergence of every derivative.
2. **`exists_smooth_limit_metric_of_exp_decay`**: any smooth metric family `g(τ)` whose velocity
   `∂_τ g(τ) = h(τ)` decays exponentially in all `g(τ)`-covariant derivatives converges to a smooth
   Riemannian metric `g_∞` with pointwise convergence of the metric, Ricci tensor, and scalar
   curvature.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Matrix Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Nat RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. `C^∞` Regularity from Compact-Uniform Convergence of Iterated Derivatives -/

section SmoothLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `F τ : E → ℝ` is `C^∞` on an open set `V ⊆ E` for all `τ ≥ τ₀`, `F τ → G` pointwise on
`V`, and for every `m : ℕ` and compact `K ⊆ V`, `iteratedFDeriv ℝ m (F τ)` converges uniformly on
`K` as `τ → ∞`, then `G` is `C^∞` on `V` and `iteratedFDeriv ℝ m (F τ) z → iteratedFDeriv ℝ m G z`
for every `m : ℕ` and `z ∈ V`. -/
theorem contDiffOn_of_tendstoUniformlyOn_iteratedFDeriv
    {V : Set E} (hV : IsOpen V) {F : ℝ → E → ℝ} {G : E → ℝ} {τ₀ : ℝ}
    (hF_sm : ∀ τ ≥ τ₀, ContDiffOn ℝ ∞ (F τ) V)
    (hG_lim : ∀ z ∈ V, Tendsto (fun τ ↦ F τ z) atTop (𝓝 (G z)))
    (hunif : ∀ (m : ℕ) (K : Set E), K ⊆ V → IsCompact K →
      ∃ L : E → (E [×m]→L[ℝ] ℝ),
        TendstoUniformlyOn (fun τ ↦ iteratedFDeriv ℝ m (F τ)) L atTop K) :
    ContDiffOn ℝ ∞ G V ∧
    ∀ (m : ℕ) {z : E}, z ∈ V →
      Tendsto (fun τ ↦ iteratedFDeriv ℝ m (F τ) z) atTop (𝓝 (iteratedFDeriv ℝ m G z)) := by
  let Fc : ℝ → E → ℝ := fun τ ↦ F (max τ τ₀)
  have hFc_sm (τ : ℝ) : ContDiffOn ℝ ∞ (Fc τ) V := hF_sm (max τ τ₀) (le_max_right τ τ₀)
  have hFc_eq : ∀ᶠ τ : ℝ in atTop, Fc τ = F τ :=
    eventually_atTop.mpr ⟨τ₀, fun τ hτ ↦ by simp only [Fc, max_eq_left hτ]⟩
  have hFc_unif (m : ℕ) {K : Set E} (hKV : K ⊆ V) (hK : IsCompact K) :
      ∃ L : E → (E [×m]→L[ℝ] ℝ),
        TendstoUniformlyOn (fun τ ↦ iteratedFDeriv ℝ m (Fc τ)) L atTop K := by
    obtain ⟨L, hL⟩ := hunif m K hKV hK
    refine ⟨L, hL.congr ?_⟩
    filter_upwards [hFc_eq] with τ hτ z _
    rw [hτ]
  -- Canonical pointwise limit of `iteratedFDeriv ℝ m (Fc τ)` on `V`.
  let L (m : ℕ) (z : E) : E [×m]→L[ℝ] ℝ :=
    limUnder atTop (fun τ ↦ iteratedFDeriv ℝ m (Fc τ) z)
  have hL_lim (m : ℕ) {z : E} (hz : z ∈ V) :
      Tendsto (fun τ ↦ iteratedFDeriv ℝ m (Fc τ) z) atTop (𝓝 (L m z)) := by
    obtain ⟨L₀, hL₀⟩ := hFc_unif m (singleton_subset_iff.mpr hz) isCompact_singleton
    have hpt : Tendsto (fun τ ↦ iteratedFDeriv ℝ m (Fc τ) z) atTop (𝓝 (L₀ z)) :=
      hL₀.tendsto_at (mem_singleton z)
    have heq : L m z = L₀ z := hpt.limUnder_eq
    rwa [heq]
  have hL_locunif (m : ℕ) :
      TendstoLocallyUniformlyOn (fun τ ↦ iteratedFDeriv ℝ m (Fc τ)) (L m) atTop V := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV]
    intro K hKV hK
    obtain ⟨L₀, hL₀⟩ := hFc_unif m hKV hK
    refine hL₀.congr_right fun z hz ↦ ?_
    exact tendsto_nhds_unique (hL₀.tendsto_at hz) (hL_lim m (hKV hz))
  -- Prove by induction on `m` that `iteratedFDeriv ℝ m G z = L m z` and `L m` is differentiable.
  have hdiff_L (m : ℕ) {z : E} (hz : z ∈ V) :
      HasFDerivAt (L m)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ (L (m + 1) z)) z := by
    let iso := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ
    have hD (τ : ℝ) (w : E) (hw : w ∈ V) :
        HasFDerivAt (iteratedFDeriv ℝ m (Fc τ))
          (iso (iteratedFDeriv ℝ (m + 1) (Fc τ) w)) w := by
      have hDm : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m (Fc τ)) V := fun p hp ↦
        (((hFc_sm τ).contDiffAt (hV.mem_nhds hp)).iteratedFDeriv_right (m := ∞)
          (by simp)).contDiffWithinAt
      have hfd := ((hDm.contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
      have heq : iso (iteratedFDeriv ℝ (m + 1) (Fc τ) w) =
          fderiv ℝ (iteratedFDeriv ℝ m (Fc τ)) w := by
        rw [iteratedFDeriv_succ_eq_comp_left]; simp [iso]
      rwa [heq]
    have hcomp : TendstoLocallyUniformlyOn
        (fun τ w ↦ iso (iteratedFDeriv ℝ (m + 1) (Fc τ) w))
        (fun w ↦ iso (L (m + 1) w)) atTop V :=
      iso.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hL_locunif (m + 1))
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn hV hcomp hD
      (fun w hw ↦ hL_lim m hw) hz
  have hL_eq_G : ∀ (m : ℕ) {z : E}, z ∈ V → iteratedFDeriv ℝ m G z = L m z := by
    intro m
    induction m with
    | zero =>
        intro z hz
        let c0 := (continuousMultilinearCurryFin0 ℝ E ℝ).symm
        have h1 : Tendsto (fun τ ↦ iteratedFDeriv ℝ 0 (Fc τ) z) atTop
            (𝓝 (iteratedFDeriv ℝ 0 G z)) := by
          have hFcG : Tendsto (fun τ ↦ Fc τ z) atTop (𝓝 (G z)) :=
            (hG_lim z hz).congr' (by filter_upwards [hFc_eq] with τ hτ; rw [hτ])
          have hcont : Continuous c0 := c0.continuous
          have h2 : Tendsto (fun τ ↦ c0 (Fc τ z)) atTop (𝓝 (c0 (G z))) :=
            (hcont.tendsto (G z)).comp hFcG
          simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, c0] using h2
        exact tendsto_nhds_unique h1 (hL_lim 0 hz)
    | succ m ih =>
        intro z hz
        let iso := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ
        have hev : iteratedFDeriv ℝ m G =ᶠ[𝓝 z] L m :=
          eventually_of_mem (hV.mem_nhds hz) fun w hw ↦ ih hw
        have hfd : HasFDerivAt (iteratedFDeriv ℝ m G) (iso (L (m + 1) z)) z :=
          (hdiff_L m hz).congr_of_eventuallyEq hev
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfd.fderiv]
        exact iso.symm_apply_apply (L (m + 1) z)
  have hG_sm : ContDiffOn ℝ ∞ G V := by
    refine contDiffOn_of_differentiableOn (n := (⊤ : ℕ∞)) fun m _ ↦ ?_
    intro z hz
    have hev : iteratedFDerivWithin ℝ m G V =ᶠ[𝓝 z] L m :=
      eventually_of_mem (hV.mem_nhds hz) fun w hw ↦ by
        rw [iteratedFDerivWithin_of_isOpen m hV hw, hL_eq_G m hw]
    exact ((hdiff_L m hz).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  refine ⟨hG_sm, fun m {z} hz ↦ ?_⟩
  rw [hL_eq_G m hz]
  exact (hL_lim m hz).congr' (by filter_upwards [hFc_eq] with τ hτ; rw [hτ])

end SmoothLimit

/-! ### 3. Global Smooth Limit Metric and Ricci / Scalar Curvature Convergence -/

section GlobalLimitMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coordinate jet formula for `metricRicciCLM g y (e_j y) (e_k y)` in a chart `x₀`. -/
theorem metricRicciCLM_apply_localFrame_eq_sum_riemannOfJet
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (j k : ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    metricRicciCLM g y (e.localFrame b j y) (e.localFrame b k y) =
      ∑ i : ι, riemannOfJet
        (LinearMap.toMatrix₂ b b
          (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun q u v ↦ fderiv ℝ (fun z ↦ g.toNondegenerateMetric.chartMetric x₀ z (b u) (b v))
          (extChartAt I x₀ y) (b q))
        (fun r q u v ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.toNondegenerateMetric.chartMetric x₀ z' (b u) (b v)) z (b q))
          (extChartAt I x₀ y) (b r))
        i j k i := by
  intro e
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffCovariantDerivativeOn E 1 (leviCivitaConnection I M).toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      e.open_baseSet (WithTop.coe_le_coe.2 le_top) (WithTop.coe_le_coe.2 le_top)
  have hlc : g.toNondegenerateMetric.IsLeviCivitaConnection (leviCivitaConnection I M) :=
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      fun x v w ↦ (g.toNondegenerateMetric_apply x v w).trans
        (g.inner_riemannianBundle x v w).symm).2
      (isLeviCivitaConnection_leviCivitaConnection I)
  set B := e.basisAt b hbase
  have hB (a : ι) : B a = e.localFrame b a y := (e.localFrame_apply_of_mem_baseSet b hbase).symm
  rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) y, ricciTensorCLM_apply,
    ricciTensor_eq_sum _ y B]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hframe (a : ι) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b a)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b a
  rw [hB, curvatureTensor_apply_of_contMDiffOn _ y e.open_baseSet hbase
    (hframe i) (hframe j) (hframe k),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hbase,
    hlc.localFrameCoeff_curvatureOperator_eq_riemannOfJet b hy hint]

/-- **Existence of a Smooth Limit Metric with Ricci and Scalar Curvature Convergence**:
if `g(τ)` is a smooth family of Riemannian metrics on a smooth boundaryless manifold `M` with
`∂_τ g(τ) = h(τ)` on `Ioi τ_open` (`τ_open < τ₀`) and exponential decay of all covariant
derivatives `|∇^k_{g(τ)} h(τ)|²_{g(τ)} ≤ C_k exp(-δ_k τ)` for `τ ≥ τ₀`, then there exists a smooth
Riemannian metric `g_∞` on `M` such that as `τ → ∞`:
1. `(g τ).inner x u v → g_∞.inner x u v` for every `x : M` and `u, v : TangentSpace I x`,
2. `metricRicciCLM (g τ) x u v → metricRicciCLM g_∞ x u v` for every `x, u, v`,
3. `metricScalarCurvature (g τ) x → metricScalarCurvature g_∞ x` for every `x : M`. -/
theorem exists_smooth_limit_metric_of_exp_decay [I.Boundaryless]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, CovForm I M 1 x} {τ_open τ₀ : ℝ} (hτ_open : τ_open < τ₀)
    (hg_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (Ioi τ_open ×ˢ Set.univ))
    (hderiv : ∀ τ > τ_open, ∀ (x : M) (u v : TangentSpace I x),
      HasDerivAt (fun s ↦ (g s).inner x u v) (h τ x u v) τ)
    (hh_sm : ∀ τ ≥ τ₀, ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 (h τ)))
    (hh_exp : ∀ k : ℕ, ∃ Ck > 0, ∃ δk > 0, ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) (1 + k) (metricIteratedCovDeriv (g τ) 1 k (h τ)) x ≤
        Ck * Real.exp (-δk * τ)) :
    ∃ g_inf : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (∀ (x : M) (u v : TangentSpace I x),
        Tendsto (fun τ ↦ (g τ).inner x u v) atTop (𝓝 (g_inf.inner x u v))) ∧
      (∀ (x : M) (u v : TangentSpace I x),
        Tendsto (fun τ ↦ metricRicciCLM (g τ) x u v) atTop (𝓝 (metricRicciCLM g_inf x u v))) ∧
      (∀ x : M,
        Tendsto (fun τ ↦ metricScalarCurvature (g τ) x) atTop
          (𝓝 (metricScalarCurvature g_inf x))) := by
  obtain ⟨C₀, hC₀, δ₀, hδ₀, hbd0⟩ := hh_exp 0
  have hbd0' : ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) 1 (h τ) x ≤ C₀ * Real.exp (-δ₀ * τ) := fun τ hτ x ↦ by
    simpa only [Nat.add_zero, metricIteratedCovDeriv_zero] using hbd0 τ hτ x
  let L : ℝ := (2 * Real.sqrt C₀ / δ₀) * Real.exp (-(δ₀ / 2) * τ₀)
  have hequiv (τ : ℝ) (hτ : τ₀ ≤ τ) (x : M) (v : TangentSpace I x) :
      Real.exp (-L) * (g τ₀).inner x v v ≤ (g τ).inner x v v ∧
      (g τ).inner x v v ≤ Real.exp L * (g τ₀).inner x v v :=
    metric_equiv_of_exp_decay_deriv hC₀ hδ₀ (fun s hs ↦ hderiv s (lt_of_lt_of_le hτ_open hs))
      hbd0' hτ x v
  -- Step 1: Pointwise convergence of `(g τ).inner x u v` for ALL `x, u, v`.
  have hpt_ex (x : M) (u v : TangentSpace I x) :
      ∃ l : ℝ, Tendsto (fun τ ↦ (g τ).inner x u v) atTop (𝓝 l) := by
    let A : ℝ := Real.sqrt C₀ * Real.exp L *
      Real.sqrt ((g τ₀).inner x u u) * Real.sqrt ((g τ₀).inner x v v)
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    have hbd_uv (τ : ℝ) (hτ : τ₀ ≤ τ) :
        ‖h τ x u v‖ ≤ A * Real.exp (-(δ₀ / 2) * τ) := by
      rw [Real.norm_eq_abs]
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g τ).toRiemannianMetric⟩
      have hcs := abs_evalCov_le 1 (h τ x) ![u, v]
      have hev : evalCov I M 1 (h τ x) ![u, v] = h τ x u v := by
        rw [evalCov_succ, evalCov_zero]; rfl
      have hprod : ∏ k : Fin 2, ‖![u, v] k‖ = ‖u‖ * ‖v‖ := by simp [Fin.prod_univ_two]
      have hsq : Real.sqrt (covFormNormSq I M 1 (h τ x)) ≤
          Real.sqrt C₀ * Real.exp (-(δ₀ / 2) * τ) := by
        have h1 := hbd0' τ hτ x
        rw [metricCovFormNormSq_eq] at h1
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul hC₀.le, ← Real.exp_half] at h2
        have harg : -δ₀ * τ / 2 = -(δ₀ / 2) * τ := by ring
        rwa [harg] at h2
      have hnu : ‖u‖ ≤ Real.sqrt (Real.exp L) * Real.sqrt ((g τ₀).inner x u u) := by
        have h1 := Real.sqrt_le_sqrt (hequiv τ hτ x u).2
        have hnsq : ‖u‖ ^ 2 = (g τ).inner x u u := by rw [← real_inner_self_eq_norm_sq]; rfl
        rw [← hnsq, Real.sqrt_sq (norm_nonneg u), Real.sqrt_mul (Real.exp_pos L).le] at h1
        exact h1
      have hnv : ‖v‖ ≤ Real.sqrt (Real.exp L) * Real.sqrt ((g τ₀).inner x v v) := by
        have h1 := Real.sqrt_le_sqrt (hequiv τ hτ x v).2
        have hnsq : ‖v‖ ^ 2 = (g τ).inner x v v := by rw [← real_inner_self_eq_norm_sq]; rfl
        rw [← hnsq, Real.sqrt_sq (norm_nonneg v), Real.sqrt_mul (Real.exp_pos L).le] at h1
        exact h1
      rw [hev, hprod] at hcs
      have hprod_le : ‖u‖ * ‖v‖ ≤ Real.exp L * Real.sqrt ((g τ₀).inner x u u) *
          Real.sqrt ((g τ₀).inner x v v) := by
        have hmul := mul_le_mul hnu hnv (norm_nonneg v) (by positivity)
        have hsqe : Real.sqrt (Real.exp L) * Real.sqrt (Real.exp L) = Real.exp L :=
          Real.mul_self_sqrt (Real.exp_pos L).le
        calc ‖u‖ * ‖v‖ ≤ (Real.sqrt (Real.exp L) * Real.sqrt ((g τ₀).inner x u u)) *
              (Real.sqrt (Real.exp L) * Real.sqrt ((g τ₀).inner x v v)) := hmul
          _ = (Real.sqrt (Real.exp L) * Real.sqrt (Real.exp L)) *
              Real.sqrt ((g τ₀).inner x u u) * Real.sqrt ((g τ₀).inner x v v) := by ring
          _ = Real.exp L * Real.sqrt ((g τ₀).inner x u u) *
              Real.sqrt ((g τ₀).inner x v v) := by rw [hsqe]
      calc |h τ x u v|
          ≤ Real.sqrt (covFormNormSq I M 1 (h τ x)) * (‖u‖ * ‖v‖) := hcs
        _ ≤ (Real.sqrt C₀ * Real.exp (-(δ₀ / 2) * τ)) *
            (Real.exp L * Real.sqrt ((g τ₀).inner x u u) *
              Real.sqrt ((g τ₀).inner x v v)) := by gcongr
        _ = A * Real.exp (-(δ₀ / 2) * τ) := by dsimp only [A]; ring
    obtain ⟨Lfun, hLfun⟩ := tendstoUniformlyOn_of_norm_deriv_le_exp (X := Unit) (K := {()})
      (F := fun τ _ ↦ (g τ).inner x u v) (F' := fun τ _ ↦ h τ x u v)
      hA_nn (half_pos hδ₀)
      (fun _ _ τ hτ ↦ hderiv τ (lt_of_lt_of_le hτ_open hτ) x u v)
      (fun _ _ τ hτ ↦ hbd_uv τ hτ)
    exact ⟨Lfun (), hLfun.tendsto_at (mem_singleton ())⟩
  -- Canonical pointwise limit bilinear form `gInf_fn x u v`.
  let gInf_fn (x : M) (u v : TangentSpace I x) : ℝ :=
    limUnder atTop (fun τ ↦ (g τ).inner x u v)
  have hlim_fn (x : M) (u v : TangentSpace I x) :
      Tendsto (fun τ ↦ (g τ).inner x u v) atTop (𝓝 (gInf_fn x u v)) := by
    obtain ⟨l, hl⟩ := hpt_ex x u v
    have heq : gInf_fn x u v = l := hl.limUnder_eq
    rwa [heq]
  -- Assemble continuous bilinear form `gInf_inner x : T_x M →L[ℝ] T_x M →L[ℝ] ℝ`.
  have hadd_right (x : M) (u v₁ v₂ : TangentSpace I x) :
      gInf_fn x u (v₁ + v₂) = gInf_fn x u v₁ + gInf_fn x u v₂ := by
    have h1 := (hlim_fn x u v₁).add (hlim_fn x u v₂)
    have h2 : (fun τ ↦ (g τ).inner x u (v₁ + v₂)) =
        fun τ ↦ (g τ).inner x u v₁ + (g τ).inner x u v₂ := funext fun τ ↦ map_add _ v₁ v₂
    exact tendsto_nhds_unique (h2 ▸ hlim_fn x u (v₁ + v₂)) h1
  have hsmul_right (x : M) (u : TangentSpace I x) (c : ℝ) (v : TangentSpace I x) :
      gInf_fn x u (c • v) = c * gInf_fn x u v := by
    have h1 := (hlim_fn x u v).const_mul c
    have h2 : (fun τ ↦ (g τ).inner x u (c • v)) =
        fun τ ↦ c * (g τ).inner x u v := funext fun τ ↦ by rw [map_smul, smul_eq_mul]
    exact tendsto_nhds_unique (h2 ▸ hlim_fn x u (c • v)) h1
  have hsymm_fn (x : M) (u v : TangentSpace I x) : gInf_fn x u v = gInf_fn x v u := by
    have h2 : (fun τ ↦ (g τ).inner x u v) = fun τ ↦ (g τ).inner x v u :=
      funext fun τ ↦ (g τ).symm x u v
    exact tendsto_nhds_unique (h2 ▸ hlim_fn x u v) (hlim_fn x v u)
  let gInf_lin (x : M) (u : TangentSpace I x) : TangentSpace I x →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ gInf_fn x u v
        map_add' := hadd_right x u
        map_smul' := fun c v ↦ by
          simpa only [RingHom.id_apply, smul_eq_mul] using hsmul_right x u c v }
  let gInf_inner (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := gInf_lin x
        map_add' := fun u₁ u₂ ↦ by
          ext v; simp only [gInf_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, add_apply]
          rw [hsymm_fn x (u₁ + u₂) v, hadd_right x v u₁ u₂, hsymm_fn x v u₁, hsymm_fn x v u₂]
        map_smul' := fun c u ↦ by
          ext v; simp only [gInf_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, RingHom.id_apply, smul_apply, smul_eq_mul]
          rw [hsymm_fn x (c • u) v, hsmul_right x v c u, hsymm_fn x v u] }
  have hgInf_apply (x : M) (u v : TangentSpace I x) : gInf_inner x u v = gInf_fn x u v := rfl
  have hlow_inf (x : M) (v : TangentSpace I x) :
      Real.exp (-L) * (g τ₀).inner x v v ≤ gInf_inner x v v :=
    ge_of_tendsto (hlim_fn x v v) (eventually_atTop.mpr ⟨τ₀, fun τ hτ ↦ (hequiv τ hτ x v).1⟩)
  have hpos_inf (x : M) (v : TangentSpace I x) (hv : v ≠ 0) : 0 < gInf_inner x v v :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos (-L)) ((g τ₀).pos x v hv)) (hlow_inf x v)
  have hvonN (x : M) : Bornology.IsVonNBounded ℝ {v : TangentSpace I x | gInf_inner x v v < 1} := by
    let T : TangentSpace I x →L[ℝ] TangentSpace I x :=
      Real.exp (L / 2) • ContinuousLinearMap.id ℝ (TangentSpace I x)
    have hsub : {v : TangentSpace I x | gInf_inner x v v < 1} ⊆
        T '' {w : TangentSpace I x | (g τ₀).inner x w w < 1} := by
      intro v hv
      refine ⟨Real.exp (-(L / 2)) • v, ?_, ?_⟩
      · simp only [mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul]
        have h1 : Real.exp (-(L / 2)) * (Real.exp (-(L / 2)) * (g τ₀).inner x v v) =
            Real.exp (-L) * (g τ₀).inner x v v := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [h1]
        exact lt_of_le_of_lt (hlow_inf x v) hv
      · simp only [T, smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_smul]
    exact (((g τ₀).isVonNBounded x).image T).subset hsub
  -- Step 2: In EVERY chart `x₀` and canonical basis `b = finBasis ℝ E`, the limit chart
  -- components are `C^∞` and `iteratedFDeriv ℝ m` converges for every `m : ℕ`!
  let b := Module.finBasis ℝ E
  have hchart_lim (x₀ : M) (i l : Fin (Module.finrank ℝ E)) :
      let e := trivializationAt E (TangentSpace I) x₀
      let y : E → M := (extChartAt I x₀).symm
      ContDiffOn ℝ ∞ (fun w : E ↦ gInf_inner (y w) (e.localFrame b i (y w))
          (e.localFrame b l (y w))) (extChartAt I x₀).target ∧
      ∀ (m : ℕ) {z : E}, z ∈ (extChartAt I x₀).target →
        Tendsto (fun τ ↦ iteratedFDeriv ℝ m
          (fun w : E ↦ (g τ).inner (y w) (e.localFrame b i (y w))
            (e.localFrame b l (y w))) z)
          atTop (𝓝 (iteratedFDeriv ℝ m
            (fun w : E ↦ gInf_inner (y w) (e.localFrame b i (y w))
              (e.localFrame b l (y w))) z)) := by
    intro e y
    have hV_open : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
    have hF_sm (τ : ℝ) (hτ : τ₀ ≤ τ) : ContDiffOn ℝ ∞
        (fun w : E ↦ (g τ).inner (y w) (e.localFrame b i (y w)) (e.localFrame b l (y w)))
        (extChartAt I x₀).target :=
      (contDiffOn_chartMetric_joint isOpen_Ioi hg_sm b x₀ i l).comp
        (contDiffOn_const.prodMk contDiffOn_id)
        (fun w hw ↦ ⟨lt_of_lt_of_le hτ_open hτ, hw⟩)
    exact contDiffOn_of_tendstoUniformlyOn_iteratedFDeriv hV_open hF_sm
      (fun z _ ↦ hlim_fn (y z) (e.localFrame b i (y z)) (e.localFrame b l (y z)))
      (fun m K hKV hK ↦
        chart_tendstoUniformlyOn_iteratedFDeriv hτ_open hg_sm hderiv hh_sm hh_exp b x₀ hKV hK m i l)
  -- Step 3: Smoothness of `gInf_inner` as a `(0, 2)`-tensor via `contMDiffOn_hom_of_localFrame`.
  have hgInf_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (gInf_inner x)) := by
    intro x₀
    let e := trivializationAt E (TangentSpace I) x₀
    have hx₀_base : x₀ ∈ e.baseSet := by simp [e]
    have hbase_eq : e.baseSet = (extChartAt I x₀).source := by simp [e]
    have hcomp_sm (i l : Fin (Module.finrank ℝ E)) :
        ContMDiffOn I 𝓘(ℝ) ∞
          (fun x : M ↦ gInf_inner x (e.localFrame b i x) (e.localFrame b l x)) e.baseSet := by
      have hcd := (hchart_lim x₀ i l).1
      rw [← contMDiffOn_iff_contDiffOn] at hcd
      have hcomp := hcd.comp (contMDiffOn_extChartAt (I := I) (x := x₀))
        (fun x hx ↦ (extChartAt I x₀).map_source (by simpa [extChartAt_source] using hx))
      have hdom : (chartAt H x₀).source = e.baseSet := by
        rw [hbase_eq, extChartAt_source]
      rw [hdom] at hcomp
      refine hcomp.congr fun x hx ↦ ?_
      have hxs : x ∈ (extChartAt I x₀).source := hbase_eq ▸ hx
      dsimp only [Function.comp_apply]
      generalize hEq : (extChartAt I x₀).symm (extChartAt I x₀ x) = x'
      have hxx' : x' = x := hEq ▸ (extChartAt I x₀).left_inv hxs
      subst hxx'; rfl
    have hinner_sm (i : Fin (Module.finrank ℝ E)) :
        ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
            x (gInf_inner x (e.localFrame b i x))) e.baseSet := by
      let eTriv := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀
      refine contMDiffOn_hom_of_localFrame (J := I) (I := I) (n := ∞) (e := e) (e' := eTriv)
        (b := b) (f := id) (u := e.baseSet) contMDiffOn_id
        (fun x hx ↦ ⟨hx, by simp [eTriv]⟩) fun l ↦ ?_
      intro x hx
      rw [contMDiffWithinAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial M ℝ)]
      refine ⟨contMDiffWithinAt_id, ?_⟩
      exact (hcomp_sm i l x hx).congr (fun y hy ↦ by simp) (by simp)
    have hsm_on : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          x (gInf_inner x)) e.baseSet := by
      let eDual := e.continuousLinearMap (RingHom.id ℝ) (trivializationAt ℝ (Bundle.Trivial M ℝ) x₀)
      refine contMDiffOn_hom_of_localFrame (J := I) (I := I) (n := ∞) (e := e) (e' := eDual)
        (b := b) (f := id) (u := e.baseSet) contMDiffOn_id
        (fun x hx ↦ ⟨hx, by simp [eDual, hx]⟩) hinner_sm
    exact hsm_on.contMDiffAt (e.open_baseSet.mem_nhds hx₀_base)
  let g_inf : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    { inner := gInf_inner
      symm := hsymm_fn
      pos := hpos_inf
      isVonNBounded := hvonN
      contMDiff := hgInf_sm }
  -- Step 4: Convergence of `metricRicciCLM` and `metricScalarCurvature` via `Jet.lean`!
  have hjet_tendsto (x₀ : M) :
      let z₀ := extChartAt I x₀ x₀
      let Gmat_fn (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
          Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
        LinearMap.toMatrix₂ b b (gm.toNondegenerateMetric.chartMetric x₀ z₀).toBilinForm
      let dG_fn (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
          Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
        fun q u v ↦ fderiv ℝ
          (fun z ↦ gm.toNondegenerateMetric.chartMetric x₀ z (b u) (b v)) z₀ (b q)
      let ddG_fn (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
          Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
            Fin (Module.finrank ℝ E) → ℝ :=
        fun r q u v ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ gm.toNondegenerateMetric.chartMetric x₀ z' (b u) (b v)) z (b q)) z₀ (b r)
      Tendsto (fun τ ↦ Gmat_fn (g τ)) atTop (𝓝 (Gmat_fn g_inf)) ∧
      Tendsto (fun τ ↦ dG_fn (g τ)) atTop (𝓝 (dG_fn g_inf)) ∧
      Tendsto (fun τ ↦ ddG_fn (g τ)) atTop (𝓝 (ddG_fn g_inf)) ∧
      (Gmat_fn g_inf).det ≠ 0 := by
    intro z₀ Gmat_fn dG_fn ddG_fn
    let e := trivializationAt E (TangentSpace I) x₀
    let y : E → M := (extChartAt I x₀).symm
    have hz₀ : z₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
    have hV_open : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
    have hcm_eq (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
        (u v : Fin (Module.finrank ℝ E)) :
        (fun z ↦ gm.toNondegenerateMetric.chartMetric x₀ z (b u) (b v)) =ᶠ[𝓝 z₀]
          fun z ↦ gm.inner (y z) (e.localFrame b u (y z)) (e.localFrame b v (y z)) := by
      filter_upwards [hV_open.mem_nhds hz₀] with z hz
      have hzs : y z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
      have hzr : extChartAt I x₀ (y z) = z := (extChartAt I x₀).right_inv hz
      have h1 := gm.toNondegenerateMetric.chartMetric_extChartAt_apply_basis b hzs u v
      rw [hzr] at h1
      exact h1.trans (gm.toNondegenerateMetric_apply (y z) _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hcont_of : Continuous
          (Matrix.of : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) →
            Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) :=
        continuous_matrix fun u v ↦ (continuous_apply v).comp (continuous_apply u)
      have hpi : Tendsto (fun τ u v ↦ Gmat_fn (g τ) u v) atTop (𝓝 fun u v ↦ Gmat_fn g_inf u v) := by
        rw [tendsto_pi_nhds]; intro u; rw [tendsto_pi_nhds]; intro v
        have h1 (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
            Gmat_fn gm u v = gm.inner x₀ (e.localFrame b u x₀) (e.localFrame b v x₀) := by
          simp only [Gmat_fn, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
          have h := gm.toNondegenerateMetric.chartMetric_extChartAt_apply_basis b
            (mem_extChartAt_source x₀) u v
          exact h.trans (gm.toNondegenerateMetric_apply x₀ _ _)
        simp_rw [h1]
        exact hlim_fn x₀ (e.localFrame b u x₀) (e.localFrame b v x₀)
      exact (hcont_of.tendsto (fun u v ↦ Gmat_fn g_inf u v)).comp hpi
    · rw [tendsto_pi_nhds]; intro q; rw [tendsto_pi_nhds]; intro u; rw [tendsto_pi_nhds]; intro v
      have h1 (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
          dG_fn gm q u v = iteratedFDeriv ℝ 1
            (fun z ↦ gm.inner (y z) (e.localFrame b u (y z)) (e.localFrame b v (y z)))
            z₀ (fun _ ↦ b q) := by
        dsimp only [dG_fn]
        rw [(hcm_eq gm u v).fderiv_eq, iteratedFDeriv_one_apply]
      simp_rw [h1]
      have hlim1 := (hchart_lim x₀ u v).2 1 hz₀
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) ℝ
        (fun _ ↦ b q)).continuous.tendsto _).comp hlim1
    · rw [tendsto_pi_nhds]; intro r; rw [tendsto_pi_nhds]; intro q
      rw [tendsto_pi_nhds]; intro u; rw [tendsto_pi_nhds]; intro v
      have h1 (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
          ddG_fn gm r q u v = iteratedFDeriv ℝ 2
            (fun z ↦ gm.inner (y z) (e.localFrame b u (y z)) (e.localFrame b v (y z)))
            z₀ ![b r, b q] := by
        dsimp only [ddG_fn]
        have hev1 : (fun z ↦ fderiv ℝ
            (fun z' ↦ gm.toNondegenerateMetric.chartMetric x₀ z' (b u) (b v)) z (b q)) =ᶠ[𝓝 z₀]
            fun z ↦ fderiv ℝ (fun z' ↦ gm.inner (y z') (e.localFrame b u (y z'))
              (e.localFrame b v (y z'))) z (b q) := by
          filter_upwards [hV_open.mem_nhds hz₀] with z hz
          have hcm_z : (fun z' ↦ gm.toNondegenerateMetric.chartMetric x₀ z' (b u) (b v)) =ᶠ[𝓝 z]
              fun z' ↦ gm.inner (y z') (e.localFrame b u (y z'))
                (e.localFrame b v (y z')) := by
            filter_upwards [hV_open.mem_nhds hz] with z' hz'
            have hzs : y z' ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz'
            have hzr : extChartAt I x₀ (y z') = z' := (extChartAt I x₀).right_inv hz'
            have h1' := gm.toNondegenerateMetric.chartMetric_extChartAt_apply_basis b hzs u v
            rw [hzr] at h1'
            exact h1'.trans (gm.toNondegenerateMetric_apply (y z') _ _)
          rw [hcm_z.fderiv_eq]
        rw [hev1.fderiv_eq]
        have hF_gm : ContDiffOn ℝ ∞ (fun z ↦ gm.inner (y z) (e.localFrame b u (y z))
            (e.localFrame b v (y z))) (extChartAt I x₀).target := by
          have h := contDiffOn_covForm_chart_comp (I := I) (M := M) b x₀ (p := 1)
            (T := gm.inner) gm.contMDiff ![u, v]
          refine h.congr fun w _ ↦ ?_
          rw [evalCov_succ, evalCov_zero]; rfl
        rw [iteratedFDeriv_two_apply]
        have hD : DifferentiableAt ℝ
            (fderiv ℝ (fun z ↦ gm.inner (y z) (e.localFrame b u (y z))
              (e.localFrame b v (y z)))) z₀ :=
          ((hF_gm.fderiv_of_isOpen (m := ∞) hV_open (by simp)).contDiffAt
            (hV_open.mem_nhds hz₀)).differentiableAt (by simp)
        rw [TauCeti.fderiv_clm_apply_const_apply hD]; rfl
      simp_rw [h1]
      have hlim2 := (hchart_lim x₀ u v).2 2 hz₀
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![b r, b q]).continuous.tendsto _).comp hlim2
    · exact (LinearMap.nondegenerate_iff_det_ne_zero b).1
        (g_inf.toNondegenerateMetric.nondegenerate_chartMetric hz₀)
  have htendsto_sum (s : Finset (Fin (Module.finrank ℝ E)))
      (f : Fin (Module.finrank ℝ E) → ℝ → ℝ) (l : Fin (Module.finrank ℝ E) → ℝ)
      (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
      Tendsto (fun τ ↦ ∑ i ∈ s, f i τ) atTop (𝓝 (∑ i ∈ s, l i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  refine ⟨g_inf, hlim_fn, ?_, ?_⟩
  · intro x u v
    let e := trivializationAt E (TangentSpace I) x
    have hx_src : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hx_base : x ∈ e.baseSet := by simp [e]
    have hint : extChartAt I x x ∈ interior (range I) := by
      rw [I.range_eq_univ, interior_univ]; trivial
    obtain ⟨h0, h1, h2, hdet⟩ := hjet_tendsto x
    have hric_basis (j k : Fin (Module.finrank ℝ E)) :
        Tendsto (fun τ ↦ metricRicciCLM (g τ) x (e.localFrame b j x) (e.localFrame b k x))
          atTop (𝓝 (metricRicciCLM g_inf x (e.localFrame b j x) (e.localFrame b k x))) := by
      rw [metricRicciCLM_apply_localFrame_eq_sum_riemannOfJet g_inf b hx_src hint j k]
      have hlhs : (fun τ ↦ metricRicciCLM (g τ) x (e.localFrame b j x) (e.localFrame b k x)) =
          fun τ ↦ ∑ i : Fin (Module.finrank ℝ E), riemannOfJet
            (LinearMap.toMatrix₂ b b
              ((g τ).toNondegenerateMetric.chartMetric x (extChartAt I x x)).toBilinForm)
            (fun q u' v' ↦ fderiv ℝ (fun z ↦ (g τ).toNondegenerateMetric.chartMetric x z
              (b u') (b v')) (extChartAt I x x) (b q))
            (fun r q u' v' ↦ fderiv ℝ (fun z ↦ fderiv ℝ
              (fun z' ↦ (g τ).toNondegenerateMetric.chartMetric x z' (b u') (b v')) z (b q))
              (extChartAt I x x) (b r))
            i j k i := funext fun τ ↦
        metricRicciCLM_apply_localFrame_eq_sum_riemannOfJet (g τ) b hx_src hint j k
      rw [hlhs]
      refine htendsto_sum Finset.univ _ _ fun i _ ↦ ?_
      have hc := ContinuousAt.riemannOfJet (x := (LinearMap.toMatrix₂ b b
          (g_inf.toNondegenerateMetric.chartMetric x (extChartAt I x x)).toBilinForm,
        (fun q u' v' ↦ fderiv ℝ (fun z ↦ g_inf.toNondegenerateMetric.chartMetric x z (b u') (b v'))
          (extChartAt I x x) (b q),
        fun r q u' v' ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g_inf.toNondegenerateMetric.chartMetric x z' (b u') (b v')) z (b q))
          (extChartAt I x x) (b r))))
        (g := Prod.fst) (dg := fun p ↦ p.2.1) (ddg := fun p ↦ p.2.2)
        continuous_fst.continuousAt hdet
        (continuous_fst.comp continuous_snd).continuousAt
        (continuous_snd.comp continuous_snd).continuousAt i j k i
      exact hc.tendsto.comp (h0.prodMk_nhds (h1.prodMk_nhds h2))
    let B := e.basisAt b hx_base
    have hB (a : Fin (Module.finrank ℝ E)) : B a = e.localFrame b a x :=
      (e.localFrame_apply_of_mem_baseSet b hx_base).symm
    have hexp (gm : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y)) :
        metricRicciCLM gm x u v = ∑ j, ∑ k, (B.repr u j) * ((B.repr v k) *
          metricRicciCLM gm x (e.localFrame b j x) (e.localFrame b k x)) := by
      conv_lhs => rw [← B.sum_repr u, ← B.sum_repr v]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hB, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp]
    exact htendsto_sum Finset.univ _ _ fun j _ ↦ htendsto_sum Finset.univ _ _ fun k _ ↦
      ((hric_basis j k).const_mul _).const_mul _
  · intro x
    have hx_src : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hint : extChartAt I x x ∈ interior (range I) := by
      rw [I.range_eq_univ, interior_univ]; trivial
    obtain ⟨h0, h1, h2, hdet⟩ := hjet_tendsto x
    have hsc (gm : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y)) :
        metricScalarCurvature gm x = gm.scalarCurvature x := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gm.toRiemannianMetric⟩
      rw [metricScalarCurvature_eq_scalarCurvature gm (fun _ _ _ ↦ rfl) x,
        gm.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x]
    rw [hsc g_inf, g_inf.scalarCurvature_eq_scalarCurvatureOfJet b hx_src hint]
    have hlhs : (fun τ ↦ metricScalarCurvature (g τ) x) =
        fun τ ↦ scalarCurvatureOfJet
          (LinearMap.toMatrix₂ b b
            ((g τ).toNondegenerateMetric.chartMetric x (extChartAt I x x)).toBilinForm)
          (fun q u' v' ↦ fderiv ℝ (fun z ↦ (g τ).toNondegenerateMetric.chartMetric x z
            (b u') (b v')) (extChartAt I x x) (b q))
          (fun r q u' v' ↦ fderiv ℝ (fun z ↦ fderiv ℝ
            (fun z' ↦ (g τ).toNondegenerateMetric.chartMetric x z' (b u') (b v')) z (b q))
            (extChartAt I x x) (b r)) := funext fun τ ↦ by
      rw [hsc (g τ), (g τ).scalarCurvature_eq_scalarCurvatureOfJet b hx_src hint]
    rw [hlhs]
    have hc := ContinuousAt.scalarCurvatureOfJet (x := (LinearMap.toMatrix₂ b b
        (g_inf.toNondegenerateMetric.chartMetric x (extChartAt I x x)).toBilinForm,
      (fun q u' v' ↦ fderiv ℝ (fun z ↦ g_inf.toNondegenerateMetric.chartMetric x z (b u') (b v'))
        (extChartAt I x x) (b q),
      fun r q u' v' ↦ fderiv ℝ (fun z ↦ fderiv ℝ
        (fun z' ↦ g_inf.toNondegenerateMetric.chartMetric x z' (b u') (b v')) z (b q))
        (extChartAt I x x) (b r))))
      (g := Prod.fst) (dg := fun p ↦ p.2.1) (ddg := fun p ↦ p.2.2)
      continuous_fst.continuousAt hdet
      (continuous_fst.comp continuous_snd).continuousAt
      (continuous_snd.comp continuous_snd).continuousAt
    exact hc.tendsto.comp (h0.prodMk_nhds (h1.prodMk_nhds h2))

end GlobalLimitMetric

/-! ### 4. Constant-Rescaling Laws for Metrics, Connections, Curvature, and Ricci Flows -/

section ConstantRescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Constant rescaling of a smooth Riemannian metric by `c > 0`. -/
def metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  g.rescale (fun _ : M ↦ c) contMDiff_const (fun _ ↦ hc)

omit [T2Space M] [FiniteDimensional ℝ E] in
@[simp]
theorem metricRescaleConst_inner
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) (u v : TangentSpace I x) :
    (metricRescaleConst g hc).inner x u v = c * g.inner x u v :=
  g.rescale_inner (fun _ ↦ c) contMDiff_const (fun _ ↦ hc) x u v

omit [T2Space M] in
/-- Constant rescaling leaves the Levi-Civita connection invariant on every differentiable
vector field. -/
theorem leviCivitaConnection_metricRescaleConst_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(metricRescaleConst g hc).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection I M Y x v) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection I M Y x v) := by
  have h := g.leviCivitaConnection_rescale_apply (n := ∞) (by simp)
    (f := fun _ : M ↦ c) contMDiff_const (fun _ ↦ hc) hY v
  have hconf :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        conformalConnectionTensor I (fun _ : M ↦ c) x (Y x) v) = 0 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    rw [conformalConnectionTensor_apply, mgradient_const]
    have hdc : mvfderiv I (fun _ : M ↦ c) x = 0 := by
      ext w
      change mvfderiv I (fun _ : M ↦ c) x w = 0
      rw [← inner_mgradient, mgradient_const]; simp
    simp [hdc]
  rw [hconf, add_zero] at h
  exact h

/-- Constant rescaling leaves the Ricci `(0, 2)`-tensor invariant. -/
theorem metricRicciCLM_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    metricRicciCLM (metricRescaleConst g hc) x = metricRicciCLM g x := by
  ext u v
  have hlog : ∀ _ : M, c = Real.exp (2 * (Real.log c / 2)) := fun _ ↦ by
    have : 2 * (Real.log c / 2) = Real.log c := by ring
    rw [this, Real.exp_log hc]
  have hric := g.ricciTensor_leviCivitaConnection_rescale (f := fun _ : M ↦ c)
    contMDiff_const (fun _ ↦ hc) hlog x u v
  have h1 : metricRicciCLM (metricRescaleConst g hc) x u v =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(metricRescaleConst g hc).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(metricRescaleConst g hc).toRiemannianMetric⟩
    rw [metricRicciCLM_eq_ricciTensorCLM (metricRescaleConst g hc) (fun _ _ _ ↦ rfl) x,
      ricciTensorCLM_apply]
  have h2 : metricRicciCLM g x u v =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply]
  rw [h1, h2]
  change (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g.rescale (fun _ : M ↦ c) contMDiff_const (fun _ ↦ hc)).toRiemannianMetric⟩;
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) = _
  rw [hric]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hdφ : mvfderiv I (fun _ : M ↦ Real.log c / 2) x = 0 := by
    ext w
    change mvfderiv I (fun _ : M ↦ Real.log c / 2) x w = 0
    rw [← inner_mgradient, mgradient_const]; simp
  simp [hessian_const, laplaceBeltrami_const, mgradient_const, hdφ]

/-- Constant rescaling scales scalar curvature by `c⁻¹`. -/
theorem metricScalarCurvature_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    metricScalarCurvature (metricRescaleConst g hc) x = c⁻¹ * metricScalarCurvature g x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsc_resc : metricScalarCurvature (metricRescaleConst g hc) x =
      (metricRescaleConst g hc).scalarCurvature x := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(metricRescaleConst g hc).toRiemannianMetric⟩
    rw [metricScalarCurvature_eq_scalarCurvature (metricRescaleConst g hc) (fun _ _ _ ↦ rfl) x,
      (metricRescaleConst g hc).scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x]
  rw [hsc_resc, metricRescaleConst, g.scalarCurvature_rescale_eq_sum contMDiff_const (fun _ ↦ hc) b,
    metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) x,
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hric := congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (b i) (b i))
    (metricRicciCLM_metricRescaleConst g hc x)
  have h1 : metricRicciCLM (metricRescaleConst g hc) x (b i) (b i) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g.rescale (fun _ : M ↦ c) contMDiff_const (fun _ ↦ hc)).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i) (b i)) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(metricRescaleConst g hc).toRiemannianMetric⟩
    rw [metricRicciCLM_eq_ricciTensorCLM (metricRescaleConst g hc) (fun _ _ _ ↦ rfl) x,
      ricciTensorCLM_apply]; rfl
  have h2 : metricRicciCLM g x (b i) (b i) =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i) (b i) := by
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply]
  linarith

omit [T2Space M] in
/-- Constant rescaling scales the squared norm of a `(0, p + 1)`-covariant tensor by
`(c⁻¹) ^ (p + 1)`. -/
theorem metricCovFormNormSq_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) :
    metricCovFormNormSq (metricRescaleConst g hc) p T x =
      (c⁻¹) ^ (p + 1) * metricCovFormNormSq g p T x := by
  let s : ℝ := (Real.sqrt c)⁻¹
  have hs_sq : s ^ 2 = c⁻¹ := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt hc.le]
  obtain ⟨bv, hbv_orth, hbv_span, hnorm_g⟩ :
      ∃ bv : Fin (Module.finrank ℝ (TangentSpace I x)) → TangentSpace I x,
        (∀ i j, g.inner x (bv i) (bv j) = if i = j then 1 else 0) ∧
        ⊤ ≤ Submodule.span ℝ (Set.range bv) ∧
        metricCovFormNormSq g p T x =
          ∑ σ : Fin (p + 1) → Fin (Module.finrank ℝ (TangentSpace I x)),
            (evalCov I M p (T x) (fun k ↦ bv (σ k))) ^ 2 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    refine ⟨fun i ↦ b i, fun i j ↦ ?_, b.toBasis.span_eq.ge, ?_⟩
    · change inner ℝ (b i) (b j) = _; exact orthonormal_iff_ite.mp b.orthonormal i j
    · rw [metricCovFormNormSq_eq g p T x, covFormNormSq_def, covFormInner_eq_sum I M p b]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [sq]; rfl
  have hnorm_c : metricCovFormNormSq (metricRescaleConst g hc) p T x =
      ∑ σ : Fin (p + 1) → Fin (Module.finrank ℝ (TangentSpace I x)),
        (evalCov I M p (T x) (fun k ↦ s • bv (σ k))) ^ 2 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(metricRescaleConst g hc).toRiemannianMetric⟩
    let b_c : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x) :=
      OrthonormalBasis.mk (v := fun i ↦ s • bv i)
        (orthonormal_iff_ite.mpr fun i j ↦ by
          change (metricRescaleConst g hc).inner x (s • bv i) (s • bv j) = _
          rw [metricRescaleConst_inner, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
            hbv_orth i j]
          have hcs : c * (s * (s * 1)) = 1 := by
            have h1 : c * (s * (s * 1)) = c * s ^ 2 := by ring
            rw [h1, hs_sq, mul_inv_cancel₀ hc.ne']
          split_ifs <;> nlinarith)
        (by
          refine le_trans hbv_span (Submodule.span_le.mpr ?_)
          rintro _ ⟨i, rfl⟩
          have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hc).ne'
          have heq : bv i = s⁻¹ • (s • bv i) := by rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    rw [metricCovFormNormSq_eq (metricRescaleConst g hc) p T x,
      covFormNormSq_def, covFormInner_eq_sum I M p b_c]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hbc : (⇑b_c ∘ σ) = fun k ↦ s • bv (σ k) := funext fun k ↦ by
      dsimp only [Function.comp_apply, b_c]
      rw [OrthonormalBasis.coe_mk]
    rw [hbc, sq]
  have hscale (σ : Fin (p + 1) → Fin (Module.finrank ℝ (TangentSpace I x))) :
      evalCov I M p (T x) (fun k ↦ s • bv (σ k)) =
        s ^ (p + 1) * evalCov I M p (T x) (fun k ↦ bv (σ k)) := by
    have haux : ∀ (q : ℕ) (S : CovForm I M q x) (v : Fin (q + 1) → TangentSpace I x),
        evalCov I M q S (fun k ↦ s • v k) = s ^ (q + 1) * evalCov I M q S v := by
      intro q
      induction q with
      | zero => intro S v; simp [evalCov_zero]
      | succ q ih =>
          intro S v
          rw [evalCov_succ, evalCov_succ, map_smul, evalCov_smul]
          have htail := ih (S (v 0)) (fun k ↦ v k.succ)
          change s * evalCov I M q (S (v 0)) (fun k ↦ s • v k.succ) =
            s ^ (q + 1 + 1) * evalCov I M q (S (v 0)) (fun k ↦ v k.succ)
          rw [htail, pow_succ']; ring
    exact haux p (T x) (fun k ↦ bv (σ k))
  rw [hnorm_c, hnorm_g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hscale σ, mul_pow, ← pow_mul, mul_comm (p + 1) 2, pow_mul, hs_sq]

/-- Constant rescaling leaves `metricCovFormDeriv` invariant on smooth covariant tensors. -/
theorem metricCovFormDeriv_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) :
    metricCovFormDeriv (metricRescaleConst g hc) p T x = metricCovFormDeriv g p T x := by
  refine covForm_ext I M (p + 1) fun w ↦ ?_
  have hex : ∀ k : Fin (p + 1), ∃ V : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% V) ∧ V x = w k.succ :=
    fun k ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (w k.succ)
  choose V hV_sm hVx using hex
  have hw : w = Fin.cons (w 0) (fun k ↦ V k x) := by
    ext j; refine Fin.cases rfl (fun k ↦ ?_) j; simp [hVx]
  rw [hw]
  have h1 := evalCov_metricCovFormDeriv (metricRescaleConst g hc) p hT hV_sm x (w 0)
  have h2 := evalCov_metricCovFormDeriv g p hT hV_sm x (w 0)
  rw [h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ext j
  by_cases hjk : j = k
  · subst hjk
    simp only [Function.update_self]
    have hlc1 : (metricRescaleConst g hc).toNondegenerateMetric.leviCivitaConnection (V j) x (w 0) =
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
            ⟨(metricRescaleConst g hc).toRiemannianMetric⟩;
          CovariantDerivative.leviCivitaConnection I M (V j) x (w 0)) := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(metricRescaleConst g hc).toRiemannianMetric⟩
      exact (metricRescaleConst g hc
        ).toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
        (fun z a b ↦ (metricRescaleConst g hc).toNondegenerateMetric_apply z a b)
        ((hV_sm j x).mdifferentiableAt (by simp)) (w 0)
    have hlc2 : g.toNondegenerateMetric.leviCivitaConnection (V j) x (w 0) =
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
          CovariantDerivative.leviCivitaConnection I M (V j) x (w 0)) := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      exact g.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
        (fun z a b ↦ g.toNondegenerateMetric_apply z a b)
        ((hV_sm j x).mdifferentiableAt (by simp)) (w 0)
    rw [hlc1, hlc2]
    exact leviCivitaConnection_metricRescaleConst_apply g hc
      ((hV_sm j x).mdifferentiableAt (by simp)) (w 0)
  · simp [Function.update_of_ne hjk]

/-- Constant rescaling leaves `metricIteratedCovDeriv` invariant on smooth covariant tensors. -/
theorem metricIteratedCovDeriv_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ∀ k : ℕ, metricIteratedCovDeriv (metricRescaleConst g hc) p k T =
      metricIteratedCovDeriv g p k T := by
  intro k
  induction k with
  | zero =>
      funext x
      rw [metricIteratedCovDeriv_zero, metricIteratedCovDeriv_zero]
  | succ k ih =>
      funext x
      rw [metricIteratedCovDeriv_succ, metricIteratedCovDeriv_succ, ih]
      exact metricCovFormDeriv_metricRescaleConst g hc (p + k)
        (contMDiff_metricIteratedCovDeriv g p hT k) x

/-- Constant rescaling leaves `metricIteratedRicci` invariant. -/
theorem metricIteratedRicci_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    ∀ m : ℕ, metricIteratedRicci (metricRescaleConst g hc) m = metricIteratedRicci g m := by
  intro m
  induction m with
  | zero =>
      funext x
      rw [metricIteratedRicci_zero, metricIteratedRicci_zero]
      exact metricRicciCLM_metricRescaleConst g hc x
  | succ m ih =>
      funext x
      rw [metricIteratedRicci_succ, metricIteratedRicci_succ, ih]
      exact metricCovFormDeriv_metricRescaleConst g hc (1 + m)
        (contMDiff_metricIteratedRicci g m) x

/-- Constant rescaling scales `metricIteratedRicciNormSq` by `(c⁻¹) ^ (m + 2)`. -/
theorem metricIteratedRicciNormSq_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (m : ℕ) (x : M) :
    metricIteratedRicciNormSq (metricRescaleConst g hc) m x =
      (c⁻¹) ^ (m + 2) * metricIteratedRicciNormSq g m x := by
  have h1 : metricIteratedRicciNormSq (metricRescaleConst g hc) m x =
      metricCovFormNormSq (metricRescaleConst g hc) (1 + m)
        (metricIteratedRicci (metricRescaleConst g hc) m) x := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(metricRescaleConst g hc).toRiemannianMetric⟩
    rw [metricIteratedRicciNormSq_eq_covFormNormSq (metricRescaleConst g hc) (fun _ _ _ ↦ rfl),
      metricCovFormNormSq_eq (metricRescaleConst g hc) (1 + m),
      metricIteratedRicci_eq_iteratedRicci (metricRescaleConst g hc) (fun _ _ _ ↦ rfl)]
  have h2 : metricIteratedRicciNormSq g m x =
      metricCovFormNormSq g (1 + m) (metricIteratedRicci g m) x := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    rw [metricIteratedRicciNormSq_eq_covFormNormSq g (fun _ _ _ ↦ rfl),
      metricCovFormNormSq_eq g (1 + m),
      metricIteratedRicci_eq_iteratedRicci g (fun _ _ _ ↦ rfl)]
  rw [h1, h2, metricIteratedRicci_metricRescaleConst g hc m,
    metricCovFormNormSq_metricRescaleConst g hc (1 + m)]
  have hexp : 1 + m + 1 = m + 2 := by omega
  rw [hexp]

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Joint smoothness of a time-rescaled and spatially scalar-rescaled family of metrics. -/
theorem contMDiffOn_metricRescaleConst_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s₁ s₂ : Set ℝ} {tmap smap : ℝ → ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (s₁ ×ˢ Set.univ))
    (htmap_sm : ContDiffOn ℝ ∞ tmap s₂) (htmap_maps : MapsTo tmap s₂ s₁)
    (hsmap_sm : ContDiffOn ℝ ∞ smap s₂) (hsmap_pos : ∀ τ, 0 < smap τ) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((metricRescaleConst (g (tmap q.1)) (hsmap_pos q.1)).inner q.2))
      (s₂ ×ˢ Set.univ) := by
  have hfst : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M ↦ q.1) (s₂ ×ˢ Set.univ) :=
    contMDiff_fst.contMDiffOn
  have hsnd : ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M ↦ q.2) (s₂ ×ˢ Set.univ) :=
    contMDiff_snd.contMDiffOn
  have hmap : ContMDiffOn (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      (fun q : ℝ × M ↦ (tmap q.1, q.2)) (s₂ ×ˢ Set.univ) :=
    ((contMDiffOn_iff_contDiffOn.mpr htmap_sm).comp hfst (fun q hq ↦ hq.1)).prodMk hsnd
  have hg_comp := hg.comp hmap (fun q hq ↦ ⟨htmap_maps hq.1, mem_univ _⟩)
  have hsmap_md : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M ↦ smap q.1) (s₂ ×ˢ Set.univ) :=
    (contMDiffOn_iff_contDiffOn.mpr hsmap_sm).comp hfst (fun q hq ↦ hq.1)
  intro q hq
  let F := E →L[ℝ] E →L[ℝ] ℝ
  let V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  rw [contMDiffWithinAt_totalSpace_iff (F := F) (E := V)]
  have hcomp_q := (contMDiffWithinAt_totalSpace_iff (F := F) (E := V)).mp (hg_comp q hq)
  refine ⟨hcomp_q.1, ?_⟩
  let e := trivializationAt F V q.2
  have hopen : IsOpen ((Prod.snd : ℝ × M → M) ⁻¹' e.baseSet) :=
    e.open_baseSet.preimage continuous_snd
  have hq_mem : q ∈ (Prod.snd : ℝ × M → M) ⁻¹' e.baseSet :=
    mem_baseSet_trivializationAt F V q.2
  have hev : (fun p : ℝ × M ↦ (e (TotalSpace.mk' F (E := V) p.2
        ((metricRescaleConst (g (tmap p.1)) (hsmap_pos p.1)).inner p.2))).2) =ᶠ[𝓝 q]
      (fun p : ℝ × M ↦ smap p.1 • (e (TotalSpace.mk' F (E := V) p.2
        ((g (tmap p.1)).inner p.2))).2) := by
    filter_upwards [hopen.mem_nhds hq_mem] with p hp
    have hsm : (metricRescaleConst (g (tmap p.1)) (hsmap_pos p.1)).inner p.2 =
        smap p.1 • (g (tmap p.1)).inner p.2 := by
      ext u v; simp [metricRescaleConst_inner]
    rw [hsm]
    exact e.linear ℝ hp |>.map_smul (smap p.1) ((g (tmap p.1)).inner p.2)
  exact ((hsmap_md q hq).smul hcomp_q.2).congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
    hev.self_of_nhds

/-- **Parabolic rescaling of a Ricci flow**: if `g` is a smooth Ricci flow on `Ico a c` and
`c_s > 0`, `t₀ ∈ Ico a c`, `t₀ + c_s⁻¹ * T ≤ c`, then `s ↦ c_s · g(t₀ + c_s⁻¹ * s)` is a smooth
Ricci flow on `Ico 0 T`. -/
theorem IsSmoothRicciFlowOn.parabolic_rescale
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c t₀ c_s T : ℝ} (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hc_s : 0 < c_s) (ht₀ : a ≤ t₀) (hT_end : t₀ + c_s⁻¹ * T ≤ c) :
    IsSmoothRicciFlowOn
      (fun s ↦ metricRescaleConst (g (t₀ + c_s⁻¹ * s)) hc_s) (Ico 0 T) := by
  have hmaps : MapsTo (fun s ↦ t₀ + c_s⁻¹ * s) (Ico 0 T) (Ico a c) := by
    intro s hs
    refine ⟨by nlinarith [hs.1, inv_pos.mpr hc_s], ?_⟩
    have hlt : c_s⁻¹ * s < c_s⁻¹ * T := mul_lt_mul_of_pos_left hs.2 (inv_pos.mpr hc_s)
    linarith
  refine ⟨contMDiffOn_metricRescaleConst_family hg.smooth
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) hmaps contDiffOn_const
    (fun _ ↦ hc_s), fun s hs x v w ↦ ?_⟩
  have hts : t₀ + c_s⁻¹ * s ∈ Ico a c := hmaps hs
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(g (t₀ + c_s⁻¹ * s)).toRiemannianMetric⟩
  have hd_g := hg.hasDerivAt_inner hts (fun _ _ _ ↦ rfl) x v w
  have hd_lin : HasDerivAt (fun r : ℝ ↦ t₀ + c_s⁻¹ * r) c_s⁻¹ s :=
    ((hasDerivAt_const s t₀).add ((hasDerivAt_id s).const_mul c_s⁻¹)).congr_deriv (by ring)
  have hd_comp : HasDerivAt (fun r : ℝ ↦ (g (t₀ + c_s⁻¹ * r)).inner x v w)
      (-2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w * c_s⁻¹) s := by
    simpa only [Function.comp_def] using hd_g.comp s hd_lin
  have hd_scaled := hd_comp.const_mul c_s
  have hfn_eq : (fun r : ℝ ↦ (metricRescaleConst (g (t₀ + c_s⁻¹ * r)) hc_s).inner x v w) =
      fun r ↦ c_s * (g (t₀ + c_s⁻¹ * r)).inner x v w := funext fun r ↦
    metricRescaleConst_inner _ hc_s x v w
  rw [hfn_eq]
  refine hd_scaled.congr_deriv ?_
  have hric_resc :
      let _ : T2Space (WithMetric (metricRescaleConst (g (t₀ + c_s⁻¹ * s)) hc_s)) :=
        (WithMetric.homeomorph _).symm.t2Space;
      (CovariantDerivative.leviCivitaConnection I
        (WithMetric (metricRescaleConst (g (t₀ + c_s⁻¹ * s)) hc_s))).ricciTensor
        (WithMetric.toWithMetric _ x) (mfderiv I I (WithMetric.toWithMetric _) x v)
        (mfderiv I I (WithMetric.toWithMetric _) x w) =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w := by
    have hwm := (ricciTensor_toNondegenerateMetric_eq_withMetric
      (metricRescaleConst (g (t₀ + c_s⁻¹ * s)) hc_s) x v w).symm
    have hclm := (metricRicciCLM_eq_toNondegenerateMetric
      (metricRescaleConst (g (t₀ + c_s⁻¹ * s)) hc_s) x v w).symm
    have hinv := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L v w)
      (metricRicciCLM_metricRescaleConst (g (t₀ + c_s⁻¹ * s)) hc_s x)
    have hlc := metricRicciCLM_eq_ricciTensorCLM (g (t₀ + c_s⁻¹ * s)) (fun _ _ _ ↦ rfl) x
    change (let _ : T2Space (WithMetric (metricRescaleConst (g (t₀ + c_s⁻¹ * s)) hc_s)) :=
        (WithMetric.homeomorph _).symm.t2Space; _) = _
    rw [hwm, hclm, hinv, hlc, ricciTensorCLM_apply]
  rw [hric_resc]
  field_simp [hc_s.ne']

end ConstantRescaling

end TauCeti.Manifold
