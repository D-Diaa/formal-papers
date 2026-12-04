module

public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Classical Robin Boundary Value Problems, Green's Identities, and Eigenfunction Uniqueness

This module develops the foundational classical differential and integral-identity API for
second-order Robin boundary value problems `-Δ u = f` in `Ω`, `⟪∇u, ν⟫ + β u = g` on `∂Ω` on
smooth bounded Euclidean domains `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`), completely under standard
Lean axioms:

1. **Classical Robin solutions (`TauCeti.PDE.IsClassicalRobinSol`)**: functions agreeing on
   `closure Ω` with a global `C²` map `uExt : ℝⁿ → ℝ` whose Laplacian satisfies `-Δ u = f` in `Ω`
   and whose outward normal derivative satisfies `⟪∇uExt, ν⟫ + β u = g` on `frontier Ω`. Intrinsic
   boundary-derivative invariance (`IsClassicalRobinSol.normalDeriv_eq`) and vector-space closure
   (`isClassicalRobinSol_zero`, `IsClassicalRobinSol.add`, `IsClassicalRobinSol.sub`,
   `IsClassicalRobinSol.neg`, `IsClassicalRobinSol.smul`, `isClassicalRobinSol_const`) are proved.
2. **Green's first and second identities for Robin solutions**:
   `IsClassicalRobinSol.integral_laplacian_eq_boundary`, `IsClassicalRobinSol.green_first_identity`,
   and `IsClassicalRobinSol.green_second_identity`, derived via `gaussGreen_outward`.
3. **Uniqueness and nonexistence theorems**:
   - `IsClassicalRobinSol.eq_const_of_laplacian_eq_zero_neumann_eq_zero`: every harmonic
     function with vanishing outward normal derivative on a connected smooth bounded domain is
     constant on `closure Ω`.
   - `IsClassicalRobinSol.unique_of_nonneg_zeroOrder`: uniqueness of classical Robin solutions for
     `-Δ u + c u = f` with `c ≥ 0` and `β > 0`.
   - `IsClassicalRobinSol.eigenvalue_eq_of_pos` and
     `IsClassicalRobinSol.eq_of_eigenpair_pos_sup_eq_one`: Picone / Lagrange identity proving that
     any two positive Robin eigenpairs on a connected smooth bounded domain (`β > 0`) share the
     same eigenvalue and coincide on `closure Ω` when normalized to supremum `1`.
    - `not_exists_pos_neumann_sol` and `not_unique_linear_robin_of_beta_eq_zero`: sharpness
      witnesses at `β = 0` showing that positive solutions to `-Δ u = u^p` cannot exist and
      linear uniqueness fails when `β = 0`.

## Main declarations

* `TauCeti.PDE.IsClassicalRobinSol`, `TauCeti.PDE.isClassicalRobinSol_def`,
  `TauCeti.PDE.isClassicalRobinSol_iff`
* `TauCeti.PDE.IsClassicalRobinSol.contDiffOn`,
  `TauCeti.PDE.IsClassicalRobinSol.continuousOn_closure`,
  `TauCeti.PDE.IsClassicalRobinSol.normalDeriv_eq`, `TauCeti.PDE.IsClassicalRobinSol.congr`
* `TauCeti.PDE.isClassicalRobinSol_zero`, `TauCeti.PDE.IsClassicalRobinSol.add`,
  `TauCeti.PDE.IsClassicalRobinSol.sub`, `TauCeti.PDE.IsClassicalRobinSol.neg`,
  `TauCeti.PDE.IsClassicalRobinSol.smul`, `TauCeti.PDE.isClassicalRobinSol_const`
* `TauCeti.PDE.IsClassicalRobinSol.integral_laplacian_eq_boundary`,
  `TauCeti.PDE.IsClassicalRobinSol.green_first_identity`,
  `TauCeti.PDE.IsClassicalRobinSol.green_second_identity`
* `TauCeti.PDE.IsClassicalRobinSol.eq_const_of_laplacian_eq_zero_neumann_eq_zero`,
  `TauCeti.PDE.IsClassicalRobinSol.unique_of_nonneg_zeroOrder`,
  `TauCeti.PDE.IsClassicalRobinSol.eigenvalue_eq_of_pos`,
  `TauCeti.PDE.IsClassicalRobinSol.exists_const_smul_of_eigenpair_pos`,
  `TauCeti.PDE.IsClassicalRobinSol.eq_of_eigenpair_pos_sup_eq_one`,
  `TauCeti.PDE.not_exists_pos_neumann_sol`,
  `TauCeti.PDE.not_unique_linear_robin_of_beta_eq_zero`
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Private differential and measure-theoretic helpers -/

section Helpers

variable {n : ℕ}

private lemma laplacian_eq_of_eventuallyEq {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : u =ᶠ[𝓝 x] v) :
    Δ u x = Δ v x := by
  have h1 : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ v := Filter.EventuallyEq.fderiv h
  have h2 : fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ v) x := h1.fderiv_eq
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, h2]

private lemma fderiv_eq_of_eqOn_closure {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (heq : Set.EqOn u v (closure Ω))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    fderiv ℝ u x = fderiv ℝ v x := by
  have heq_open : Set.EqOn (fderiv ℝ u) (fderiv ℝ v) Ω := fun y hy ↦
    (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hy) fun z hz ↦ heq (subset_closure hz)).fderiv_eq
  exact Set.EqOn.closure heq_open
    (hu.continuous_fderiv (by simp)) (hv.continuous_fderiv (by simp)) hx

private lemma eqOn_const_of_fderivWithin_eq_zero_of_isOpen
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_diff : DifferentiableOn ℝ f U)
    (hf_deriv : ∀ x ∈ U, fderivWithin ℝ f U x = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) :
    Set.EqOn f (fun _ ↦ f x₀) U := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | f x = f x₀}
  have hS_open : IsOpen S := by
    dsimp only [S]
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, hy_eq⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    refine ⟨r, hr, fun z hz ↦ ⟨hball hz, ?_⟩⟩
    have hconst_ball : ∀ w ∈ ball y r, f w = f y := by
      intro w hw
      refine (convex_ball y r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := f)
        (hf_diff.mono hball) (fun z hz ↦ ?_) hw (Metric.mem_ball_self hr)
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz,
        ← fderivWithin_of_isOpen hU (hball hz)]
      exact hf_deriv z (hball hz)
    rw [hconst_ball z hz, hy_eq]
  have hsub : U ⊆ S := by
    refine hU_conn.subset_of_closure_inter_subset hS_open ⟨x₀, hx₀, ⟨hx₀, rfl⟩⟩ ?_
    rintro y ⟨hy_cl, hyU⟩
    have hy_lim : Tendsto f (𝓝[S] y) (𝓝 (f x₀)) :=
      tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun z hz ↦ hz.2.symm)
    have hne : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
    have hy_cont : Tendsto f (𝓝[S] y) (𝓝 (f y)) :=
      (hf_diff.continuousOn y hyU).mono_left (nhdsWithin_mono y fun _ hz ↦ hz.1)
    exact ⟨hyU, tendsto_nhds_unique hy_cont hy_lim⟩
  exact fun y hy ↦ (hsub hy).2

private lemma contDiffAt_fderiv_of_contDiff_two {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fderiv ℝ u) x := by
  have h2 : ContDiff ℝ (1 + 1) u := by norm_num; exact hu
  exact (h2.fderiv_right le_rfl).differentiable (by simp) x

private lemma gradient_contDiff_of_contDiff_two {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (gradient u) := by
  have h2 : ContDiff ℝ (1 + 1) u := by norm_num; exact hu
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
    (h2.fderiv_right le_rfl)

private lemma laplacian_add_of_contDiff_two {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : ContDiff ℝ 2 u₁) (h₂ : ContDiff ℝ 2 u₂) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (u₁ + u₂) x = Δ u₁ x + Δ u₂ x := by
  have hfd₁ := contDiffAt_fderiv_of_contDiff_two h₁ x
  have hfd₂ := contDiffAt_fderiv_of_contDiff_two h₂ x
  have h1 : fderiv ℝ (u₁ + u₂) =ᶠ[𝓝 x] fderiv ℝ u₁ + fderiv ℝ u₂ := by
    filter_upwards with y
    exact fderiv_add ((h₁.differentiable (by simp)) y) ((h₂.differentiable (by simp)) y)
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    h1.fderiv_eq, fderiv_add hfd₁ hfd₂, map_add]

private lemma laplacian_const_smul_of_contDiff_two (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (c • u) x = c * Δ u x := by
  have hfd := contDiffAt_fderiv_of_contDiff_two hu x
  have h1 : fderiv ℝ (c • u) =ᶠ[𝓝 x] c • fderiv ℝ u := by
    filter_upwards with y
    exact fderiv_const_smul ((hu.differentiable (by simp)) y) c
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    h1.fderiv_eq, fderiv_const_smul hfd c, map_smul, smul_eq_mul]

private lemma interior_closure_eq_of_isSmoothBoundedDomain
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    interior (closure Ω) = Ω := by
  rcases isSmoothBoundedDomain_iff.mp hΩ with ⟨hUopen, _, hcharts⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hUopen)
  by_contra hxΩ
  have hxfr : x ∈ frontier Ω := ⟨interior_subset hx, by rwa [hUopen.interior_eq]⟩
  obtain ⟨V, φ, hV, hxV, hφ, hφx, hgrad, hchart⟩ := hcharts x hxfr
  have hgrad_at : HasGradientAt φ (gradient φ x) x :=
    (hφ.differentiable (by simp) x).hasGradientAt
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • gradient φ x)) (‖gradient φ x‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • gradient φ x) (gradient φ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient φ x)).const_add x
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
        (x + (0 : ℝ) • gradient φ x) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp hgrad_at
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x + t • gradient φ x))
        (InnerProductSpace.toDual ℝ _ (gradient φ x) (gradient φ x)) 0 :=
      hφ_at.comp_hasDerivAt 0 hline
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] using hcomp
  have hpos : 0 < ‖gradient φ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hev_open : ∀ᶠ t : ℝ in 𝓝 0, x + t • gradient φ x ∈ V ∩ interior (closure Ω) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • gradient φ x) := by fun_prop
    have hxmem : (fun t : ℝ ↦ x + t • gradient φ x) 0 ∈ V ∩ interior (closure Ω) := by
      simpa using ⟨hxV, hx⟩
    exact hcont.continuousAt.preimage_mem_nhds ((hV.inter isOpen_interior).mem_nhds hxmem)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ x < φ (x + t • gradient φ x) := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht_pos
    rw [mem_Ioi] at ht_pos
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have hdiff_pos : 0 < φ (x + t • gradient φ x) - φ x := by
      have hmul := mul_pos ht_pos ht
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  have hev_both : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (x + t • gradient φ x ∈ V ∩ interior (closure Ω)) ∧
      φ x < φ (x + t • gradient φ x) :=
    (hev_open.filter_mono nhdsWithin_le_nhds).and hev_pos
  obtain ⟨t, ⟨⟨htV, ht_int⟩, ht_φ⟩, _⟩ := (hev_both.and self_mem_nhdsWithin).exists
  rw [hφx] at ht_φ
  have hW : IsOpen (V ∩ {y | 0 < φ y}) :=
    hV.inter (isOpen_lt continuous_const hφ.continuous)
  obtain ⟨z, ⟨hzV, hzφ⟩, hzU⟩ := mem_closure_iff.mp (interior_subset ht_int) _ hW ⟨htV, ht_φ⟩
  have hzφ' : φ z < 0 := (Set.ext_iff.mp hchart z |>.mp ⟨hzV, hzU⟩).2
  change 0 < φ z at hzφ
  linarith

private lemma boundaryOutwardUnitNormal_closure_eq
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    boundaryOutwardUnitNormal (closure Ω) = boundaryOutwardUnitNormal Ω := by
  rw [← boundaryOutwardUnitNormal_interior (closure Ω),
    interior_closure_eq_of_isSmoothBoundedDomain hΩ]

private lemma surfaceMeasure_closure_eq
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    surfaceMeasure (closure Ω) = surfaceMeasure Ω := by
  have hcomp := IsCompactSmoothDomain.of_isSmoothBoundedDomain hΩ
  rw [← hcomp.surfaceMeasure_interior, interior_closure_eq_of_isSmoothBoundedDomain hΩ]

private lemma integral_closure_eq_integral_open (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in closure Ω, φ x = ∫ x in Ω, φ x := by
  have hae : (Ω : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] closure Ω := by
    have hnull : volume (closure Ω \ Ω) = 0 := by
      have hfr : closure Ω \ Ω = frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]
      rw [hfr, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
      have hlt : μHE[n - 1] (frontier Ω) < ⊤ := by
        simpa [surfaceMeasure_def] using surfaceMeasure_lt_top hn hΩ
      exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : n - 1 < n)
        (frontier Ω)).resolve_right hlt.ne
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    exact ⟨fun h ↦ subset_closure h, fun h ↦ by_contra fun hni ↦ hx ⟨h, hni⟩⟩
  rw [Measure.restrict_congr_set hae]

private lemma volume_real_pos_of_isSmoothBoundedDomain
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty) :
    0 < volume.real Ω := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀
  have hpos : 0 < volume (ball x₀ r) := Metric.measure_ball_pos volume x₀ hr
  have hle : volume (ball x₀ r) ≤ volume Ω := measure_mono hsub
  have hlt_top : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos hle).ne' hlt_top.ne

private lemma integrable_surfaceMeasure_of_continuousOn (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    Integrable φ (surfaceMeasure Ω) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have h1 : IntegrableOn φ (frontier Ω) (surfaceMeasure Ω) :=
    hφ.integrableOn_compact (μ := surfaceMeasure Ω)
      (hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_surfaceMeasure_frontier Ω)] at h1

end Helpers

/-! ### Classical Robin Boundary Value Solutions and Intrinsic Normal Derivative -/

section ClassicalRobinSol

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
  {f g u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- A function `u : EuclideanSpace ℝ (Fin n) → ℝ` is a classical `C²(closure Ω)` solution of the
Robin problem `-Δ u = f` in `Ω`, `⟪∇u, ν⟫ + β u = g` on `frontier Ω`, witnessed by a global `C²`
extension `uExt` agreeing with `u` on `closure Ω`. -/
@[expose] def IsClassicalRobinSol (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (f g u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ uExt : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ 2 uExt ∧ Set.EqOn u uExt (closure Ω) ∧
    (∀ x ∈ Ω, -Δ u x = f x) ∧
    (∀ x ∈ frontier Ω,
      ⟪gradient uExt x, boundaryOutwardUnitNormal Ω x⟫_ℝ + β * u x = g x)

/-- Definitional unfolding of `IsClassicalRobinSol`. -/
theorem isClassicalRobinSol_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (f g u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalRobinSol Ω β f g u =
      ∃ uExt : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 2 uExt ∧ Set.EqOn u uExt (closure Ω) ∧
        (∀ x ∈ Ω, -Δ u x = f x) ∧
        (∀ x ∈ frontier Ω,
          ⟪gradient uExt x, boundaryOutwardUnitNormal Ω x⟫_ℝ + β * u x = g x) :=
  rfl

/-- Logical equivalence unfolding `IsClassicalRobinSol`. -/
theorem isClassicalRobinSol_iff (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (f g u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalRobinSol Ω β f g u ↔
      ∃ uExt : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 2 uExt ∧ Set.EqOn u uExt (closure Ω) ∧
        (∀ x ∈ Ω, -Δ u x = f x) ∧
        (∀ x ∈ frontier Ω,
          ⟪gradient uExt x, boundaryOutwardUnitNormal Ω x⟫_ℝ + β * u x = g x) :=
  Iff.rfl

/-- Every classical Robin solution is `C²` on `Ω`. -/
theorem IsClassicalRobinSol.contDiffOn (hu : IsClassicalRobinSol Ω β f g u) :
    ContDiffOn ℝ 2 u Ω := by
  rcases hu with ⟨uExt, huExt_cd, heq, -, -⟩
  exact huExt_cd.contDiffOn.congr (fun x hx ↦ heq (subset_closure hx))

/-- Every classical Robin solution is continuous on `closure Ω`. -/
theorem IsClassicalRobinSol.continuousOn_closure (hu : IsClassicalRobinSol Ω β f g u) :
    ContinuousOn u (closure Ω) := by
  rcases hu with ⟨uExt, huExt_cd, heq, -, -⟩
  exact huExt_cd.continuous.continuousOn.congr heq

/-- On an open domain `Ω`, the boundary Robin condition of a classical Robin solution holds for
*any* `C¹` function `wExt` agreeing with `u` on `closure Ω`, showing independence of the `C²`
extension. -/
theorem IsClassicalRobinSol.normalDeriv_eq (hΩ : IsOpen Ω)
    (hu : IsClassicalRobinSol Ω β f g u)
    {wExt : EuclideanSpace ℝ (Fin n) → ℝ} (hwExt : ContDiff ℝ 1 wExt)
    (heq_w : Set.EqOn u wExt (closure Ω))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    ⟪gradient wExt x, boundaryOutwardUnitNormal Ω x⟫_ℝ + β * u x = g x := by
  rcases hu with ⟨uExt, huExt_cd, heq_u, -, hbc⟩
  have hfd_eq : fderiv ℝ wExt x = fderiv ℝ uExt x :=
    fderiv_eq_of_eqOn_closure hΩ hwExt (huExt_cd.of_le (by norm_num))
      (heq_w.symm.trans heq_u) (frontier_subset_closure hx)
  have hgrad_eq : gradient wExt x = gradient uExt x := by simp only [gradient, hfd_eq]
  rw [hgrad_eq]
  exact hbc x hx

/-- Congruence of `IsClassicalRobinSol` under equality on `closure Ω`, `Ω`, and `frontier Ω`. -/
theorem IsClassicalRobinSol.congr (hΩ : IsOpen Ω) {f' g' v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalRobinSol Ω β f g u)
    (huv : Set.EqOn u v (closure Ω))
    (hff : Set.EqOn f f' Ω)
    (hgg : Set.EqOn g g' (frontier Ω)) :
    IsClassicalRobinSol Ω β f' g' v := by
  rcases hu with ⟨uExt, huExt_cd, heq, hpde, hbc⟩
  refine ⟨uExt, huExt_cd, huv.symm.trans heq, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlap : Δ v x = Δ u x :=
      laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx)
        fun y hy ↦ (huv (subset_closure hy)).symm)
    rw [hlap, hpde x hx, hff hx]
  · rw [← huv (frontier_subset_closure hx), ← hgg hx]
    exact hbc x hx

/-- The zero function is a classical Robin solution with zero source and boundary data. -/
@[simp]
theorem isClassicalRobinSol_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ) :
    IsClassicalRobinSol Ω β 0 0 0 := by
  refine ⟨0, contDiff_const, fun _ _ ↦ rfl, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp [TauCeti.laplacian_eq_traceL]
  · simp [gradient]

/-- Sum of two classical Robin solutions on an open set `Ω`. -/
theorem IsClassicalRobinSol.add (hΩ : IsOpen Ω)
    {f₁ g₁ u₁ f₂ g₂ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsClassicalRobinSol Ω β f₁ g₁ u₁) (h₂ : IsClassicalRobinSol Ω β f₂ g₂ u₂) :
    IsClassicalRobinSol Ω β (f₁ + f₂) (g₁ + g₂) (u₁ + u₂) := by
  rcases h₁ with ⟨uExt₁, hcd₁, heq₁, hpde₁, hbc₁⟩
  rcases h₂ with ⟨uExt₂, hcd₂, heq₂, hpde₂, hbc₂⟩
  refine ⟨uExt₁ + uExt₂, hcd₁.add hcd₂, fun x hx ↦ by simp [heq₁ hx, heq₂ hx],
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlap1 : Δ u₁ x = Δ uExt₁ x :=
      laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx)
        fun y hy ↦ heq₁ (subset_closure hy))
    have hlap2 : Δ u₂ x = Δ uExt₂ x :=
      laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx)
        fun y hy ↦ heq₂ (subset_closure hy))
    have hlap_sum : Δ (u₁ + u₂) x = Δ (uExt₁ + uExt₂) x :=
      laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx)
        fun y hy ↦ by simp [heq₁ (subset_closure hy), heq₂ (subset_closure hy)])
    rw [Pi.add_apply, hlap_sum, laplacian_add_of_contDiff_two hcd₁ hcd₂ x, ← hlap1, ← hlap2]
    linarith [hpde₁ x hx, hpde₂ x hx]
  · have hd₁ : DifferentiableAt ℝ uExt₁ x := (hcd₁.differentiable (by simp)) x
    have hd₂ : DifferentiableAt ℝ uExt₂ x := (hcd₂.differentiable (by simp)) x
    have hg : gradient (uExt₁ + uExt₂) x = gradient uExt₁ x + gradient uExt₂ x := by
      simp only [gradient, fderiv_add hd₁ hd₂, map_add]
    simp only [Pi.add_apply, hg, inner_add_left]
    linarith [hbc₁ x hx, hbc₂ x hx]

/-- Scalar multiple of a classical Robin solution on an open set `Ω`. -/
theorem IsClassicalRobinSol.smul (hΩ : IsOpen Ω) (c : ℝ) (hu : IsClassicalRobinSol Ω β f g u) :
    IsClassicalRobinSol Ω β (c • f) (c • g) (c • u) := by
  rcases hu with ⟨uExt, hcd, heq, hpde, hbc⟩
  refine ⟨c • uExt, hcd.const_smul c, fun x hx ↦ by simp [heq hx],
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlap1 : Δ u x = Δ uExt x :=
      laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx)
        fun y hy ↦ heq (subset_closure hy))
    have hlap_smul : Δ (c • u) x = Δ (c • uExt) x :=
      laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx)
        fun y hy ↦ by simp [heq (subset_closure hy)])
    rw [Pi.smul_apply, smul_eq_mul, hlap_smul, laplacian_const_smul_of_contDiff_two c hcd x,
      ← hlap1]
    have h1 := hpde x hx
    calc -(c * Δ u x) = c * (-Δ u x) := by ring
      _ = c * f x := by rw [h1]
  · have hd : DifferentiableAt ℝ uExt x := (hcd.differentiable (by simp)) x
    have hg : gradient (c • uExt) x = c • gradient uExt x := by
      simp only [gradient, fderiv_const_smul hd, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul, hg, inner_smul_left, RCLike.conj_to_real]
    have h1 := hbc x hx
    calc c * ⟪gradient uExt x, boundaryOutwardUnitNormal Ω x⟫_ℝ + β * (c * u x)
        = c * (⟪gradient uExt x, boundaryOutwardUnitNormal Ω x⟫_ℝ + β * u x) := by ring
      _ = c * g x := by rw [h1]

/-- Negation of a classical Robin solution on an open set `Ω`. -/
theorem IsClassicalRobinSol.neg (hΩ : IsOpen Ω) (hu : IsClassicalRobinSol Ω β f g u) :
    IsClassicalRobinSol Ω β (-f) (-g) (-u) := by
  simpa using hu.smul hΩ (-1)

/-- Difference of two classical Robin solutions on an open set `Ω`. -/
theorem IsClassicalRobinSol.sub (hΩ : IsOpen Ω)
    {f₁ g₁ u₁ f₂ g₂ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsClassicalRobinSol Ω β f₁ g₁ u₁) (h₂ : IsClassicalRobinSol Ω β f₂ g₂ u₂) :
    IsClassicalRobinSol Ω β (f₁ - f₂) (g₁ - g₂) (u₁ - u₂) := by
  simpa [sub_eq_add_neg] using h₁.add hΩ (h₂.neg hΩ)

/-- A constant function `c` solves the homogeneous Laplacian with Robin boundary data `β * c`. -/
theorem isClassicalRobinSol_const (Ω : Set (EuclideanSpace ℝ (Fin n))) (β c : ℝ) :
    IsClassicalRobinSol Ω β 0 (fun _ ↦ β * c) (fun _ ↦ c) := by
  refine ⟨fun _ ↦ c, contDiff_const, fun _ _ ↦ rfl, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp [TauCeti.laplacian_eq_traceL]
  · simp [gradient]

end ClassicalRobinSol

/-! ### Green's First and Second Identities for Classical Robin Solutions -/

section GreenIdentities

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}

private lemma isCompact_frontier_of_isSmoothBoundedDomain
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- **Divergence-flux balance for classical Robin solutions**: for `n ≥ 2`, any smooth bounded
domain `Ω ⊆ ℝⁿ`, and any classical Robin solution `u` of `-Δ u = f` in `Ω`,
`⟪∇u, ν⟫ + β u = g` on `frontier Ω`,
`(∫ x in Ω, f x) + ∫ x, g x ∂surfaceMeasure Ω = β * ∫ x, u x ∂surfaceMeasure Ω`. -/
theorem IsClassicalRobinSol.integral_laplacian_eq_boundary (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω) {f g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalRobinSol Ω β f g u) :
    (∫ x in Ω, f x) + ∫ x, g x ∂surfaceMeasure Ω = β * ∫ x, u x ∂surfaceMeasure Ω := by
  rcases hu with ⟨uExt, huExt_cd, heq_u, hpde, hbc⟩
  have hcomp : IsCompactSmoothDomain (closure Ω) :=
    IsCompactSmoothDomain.of_isSmoothBoundedDomain hΩ
  have hgrad_cd : ContDiff ℝ 1 (gradient uExt) := gradient_contDiff_of_contDiff_two huExt_cd
  have hgg := gaussGreen_outward hn hcomp isOpen_univ (subset_univ _) hgrad_cd.contDiffOn
  rw [integral_closure_eq_integral_open hn hΩ, boundaryOutwardUnitNormal_closure_eq hΩ,
    surfaceMeasure_closure_eq hΩ] at hgg
  have hdiv_eq : ∀ x ∈ Ω, divVec (gradient uExt) x = -f x := fun x hx ↦ by
    rw [divVec_gradient_eq_laplacian (huExt_cd.contDiffAt (x := x))]
    have hlap : Δ u x = Δ uExt x :=
      laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hx)
        fun y hy ↦ heq_u (subset_closure hy))
    linarith [hpde x hx]
  have hlhs : ∫ x in Ω, divVec (gradient uExt) x = -(∫ x in Ω, f x) := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_eq, integral_neg]
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hu_int : Integrable u (surfaceMeasure Ω) :=
    integrable_surfaceMeasure_of_continuousOn hn hΩ
      ((huExt_cd.continuous.continuousOn.congr heq_u).mono frontier_subset_closure)
  have hg_ae : (fun x ↦ ⟪gradient uExt x, boundaryOutwardUnitNormal Ω x⟫_ℝ + β * u x)
      =ᵐ[surfaceMeasure Ω] g := by
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    exact hbc x hx
  have hnorm_int : Integrable (fun x ↦ ⟪gradient uExt x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure Ω) := by
    have hint_eq : interior Ω = Ω := hΩ.isOpen.interior_eq
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ := exists_smoothOutwardNormalExtension hn (by rwa [hint_eq])
    have hae_N : (fun x ↦ ⟪gradient uExt x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
        =ᵐ[surfaceMeasure Ω] fun x ↦ ⟪gradient uExt x, N x⟫_ℝ := by
      filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
      rw [hN_eq x (by rwa [hint_eq])]
    exact (integrable_surfaceMeasure_of_continuousOn hn hΩ
      (hgrad_cd.continuous.inner hN_cd.continuous).continuousOn).congr hae_N.symm
  have hint_sum := integral_add hnorm_int (hu_int.const_mul β)
  rw [integral_congr_ae hg_ae, integral_const_mul, ← hgg, hlhs] at hint_sum
  linarith

/-- **Green's first identity for classical Robin solutions**: for `n ≥ 2`, a smooth bounded
domain `Ω ⊆ ℝⁿ`, a classical Robin solution `u` with `C²` extension `uExt`, and any `C¹` test
function `vExt : ℝⁿ → ℝ`,
`(∫ x in Ω, ⟪gradient uExt x, gradient vExt x⟫_ℝ) + β * ∫ x, u x * vExt x ∂surfaceMeasure Ω =`
`(∫ x in Ω, f x * vExt x) + ∫ x, g x * vExt x ∂surfaceMeasure Ω`. -/
theorem IsClassicalRobinSol.green_first_identity (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω) {f g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalRobinSol Ω β f g u)
    {uExt vExt : EuclideanSpace ℝ (Fin n) → ℝ}
    (huExt_cd : ContDiff ℝ 2 uExt) (heq_u : Set.EqOn u uExt (closure Ω))
    (hvExt_cd : ContDiff ℝ 1 vExt) :
    (∫ x in Ω, ⟪gradient uExt x, gradient vExt x⟫_ℝ) +
        β * ∫ x, u x * vExt x ∂surfaceMeasure Ω =
      (∫ x in Ω, f x * vExt x) + ∫ x, g x * vExt x ∂surfaceMeasure Ω := by
  have hcomp : IsCompactSmoothDomain (closure Ω) :=
    IsCompactSmoothDomain.of_isSmoothBoundedDomain hΩ
  have hgrad_u : ContDiff ℝ 1 (gradient uExt) := gradient_contDiff_of_contDiff_two huExt_cd
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ vExt x • gradient uExt x
  have hF_cd : ContDiff ℝ 1 F := hvExt_cd.smul hgrad_u
  have hgg := gaussGreen_outward hn hcomp isOpen_univ (subset_univ _) hF_cd.contDiffOn
  rw [integral_closure_eq_integral_open hn hΩ, boundaryOutwardUnitNormal_closure_eq hΩ,
    surfaceMeasure_closure_eq hΩ] at hgg
  have hdiv_eq : ∀ x ∈ Ω, divVec F x =
      ⟪gradient uExt x, gradient vExt x⟫_ℝ - f x * vExt x := fun x hx ↦ by
    have h1 := divVec_smul_fun ((hvExt_cd.differentiable (by simp)) x)
      ((hgrad_u.differentiable (by simp)) x)
    rw [divVec_gradient_eq_laplacian (huExt_cd.contDiffAt (x := x))] at h1
    have hlap : Δ u x = Δ uExt x :=
      laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hx)
        fun y hy ↦ heq_u (subset_closure hy))
    rcases hu with ⟨_, _, _, hpde, _⟩
    have hfx : -Δ u x = f x := hpde x hx
    calc divVec F x = ⟪gradient vExt x, gradient uExt x⟫_ℝ + vExt x * Δ uExt x := h1
      _ = ⟪gradient uExt x, gradient vExt x⟫_ℝ + vExt x * Δ u x := by
          rw [real_inner_comm, hlap]
      _ = ⟪gradient uExt x, gradient vExt x⟫_ℝ - f x * vExt x := by
          linear_combination -vExt x * hfx
  have hgrad_v : Continuous (gradient vExt) := by
    have h2 : ContDiff ℝ (0 + 1) vExt := by norm_num; exact hvExt_cd
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (h2.fderiv_right le_rfl)).continuous
  have hint_inner : IntegrableOn (fun x ↦ ⟪gradient uExt x, gradient vExt x⟫_ℝ) Ω :=
    (hgrad_u.continuous.inner hgrad_v).continuousOn.integrableOn_compact hΩ.isCompact_closure
      |>.mono_set subset_closure
  have hint_fv : IntegrableOn (fun x ↦ f x * vExt x) Ω := by
    have hae_fv : (fun x ↦ (-Δ uExt x) * vExt x) =ᵐ[volume.restrict Ω] fun x ↦ f x * vExt x := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      have hlap : Δ u x = Δ uExt x :=
        laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hx)
          fun y hy ↦ heq_u (subset_closure hy))
      rcases hu with ⟨_, _, _, hpde, _⟩
      have hfx : -Δ u x = f x := hpde x hx
      rw [← hlap, hfx]
    have hlap_cont : Continuous (fun x ↦ (-Δ uExt x) * vExt x) :=
      (huExt_cd.continuous_laplacian.neg).mul hvExt_cd.continuous
    exact (hlap_cont.continuousOn.integrableOn_compact hΩ.isCompact_closure
      |>.mono_set subset_closure).congr_fun_ae hae_fv
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_eq,
    integral_sub hint_inner hint_fv] at hgg
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have huv_int : Integrable (fun x ↦ u x * vExt x) (surfaceMeasure Ω) :=
    integrable_surfaceMeasure_of_continuousOn hn hΩ
      (((huExt_cd.continuous.continuousOn.congr heq_u).mul
        hvExt_cd.continuous.continuousOn).mono frontier_subset_closure)
  have hnorm_int : Integrable (fun x ↦ ⟪F x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure Ω) := by
    have hint_eq : interior Ω = Ω := hΩ.isOpen.interior_eq
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ := exists_smoothOutwardNormalExtension hn (by rwa [hint_eq])
    have hae_N : (fun x ↦ ⟪F x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
        =ᵐ[surfaceMeasure Ω] fun x ↦ ⟪F x, N x⟫_ℝ := by
      filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
      rw [hN_eq x (by rwa [hint_eq])]
    exact (integrable_surfaceMeasure_of_continuousOn hn hΩ
      (hF_cd.continuous.inner hN_cd.continuous).continuousOn).congr hae_N.symm
  have hbc_ae : (fun x ↦ ⟪F x, boundaryOutwardUnitNormal Ω x⟫_ℝ + β * (u x * vExt x))
      =ᵐ[surfaceMeasure Ω] fun x ↦ g x * vExt x := by
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    have hbc_x := hu.normalDeriv_eq hΩ.isOpen (huExt_cd.of_le (by norm_num)) heq_u hx
    simp only [F, inner_smul_left, RCLike.conj_to_real]
    linear_combination vExt x * hbc_x
  have hint_sum := integral_add hnorm_int (huv_int.const_mul β)
  rw [integral_congr_ae hbc_ae, integral_const_mul] at hint_sum
  linarith [hgg, hint_sum]

/-- **Green's second identity for two classical Robin solutions sharing the same `β`**:
for `n ≥ 2`, a smooth bounded domain `Ω ⊆ ℝⁿ`, and two classical Robin solutions `u₁, u₂` with
parameter `β`,
`∫ x in Ω, (f₁ x * u₂ x - f₂ x * u₁ x) = ∫ x, (g₂ x * u₁ x - g₁ x * u₂ x) ∂surfaceMeasure Ω`. -/
theorem IsClassicalRobinSol.green_second_identity (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω)
    {f₁ g₁ u₁ f₂ g₂ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsClassicalRobinSol Ω β f₁ g₁ u₁) (hu₂ : IsClassicalRobinSol Ω β f₂ g₂ u₂) :
    ∫ x in Ω, (f₁ x * u₂ x - f₂ x * u₁ x) =
      ∫ x, (g₂ x * u₁ x - g₁ x * u₂ x) ∂surfaceMeasure Ω := by
  rcases hu₁ with ⟨uExt₁, hcd₁, heq₁, hpde₁, hbc₁⟩
  rcases hu₂ with ⟨uExt₂, hcd₂, heq₂, hpde₂, hbc₂⟩
  have hu₁' : IsClassicalRobinSol Ω β f₁ g₁ u₁ := ⟨uExt₁, hcd₁, heq₁, hpde₁, hbc₁⟩
  have hu₂' : IsClassicalRobinSol Ω β f₂ g₂ u₂ := ⟨uExt₂, hcd₂, heq₂, hpde₂, hbc₂⟩
  have h1 := hu₁'.green_first_identity hn hΩ hcd₁ heq₁ (hcd₂.of_le (by norm_num))
  have h2 := hu₂'.green_first_identity hn hΩ hcd₂ heq₂ (hcd₁.of_le (by norm_num))
  have hgrad1 : Continuous (gradient uExt₁) := (gradient_contDiff_of_contDiff_two hcd₁).continuous
  have hgrad2 : Continuous (gradient uExt₂) := (gradient_contDiff_of_contDiff_two hcd₂).continuous
  have hint_inner_symm :
      ∫ x in Ω, ⟪gradient uExt₁ x, gradient uExt₂ x⟫_ℝ =
        ∫ x in Ω, ⟪gradient uExt₂ x, gradient uExt₁ x⟫_ℝ := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
  have hint_f1u2 : ∫ x in Ω, f₁ x * uExt₂ x = ∫ x in Ω, f₁ x * u₂ x := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    rw [heq₂ (subset_closure hx)]
  have hint_f2u1 : ∫ x in Ω, f₂ x * uExt₁ x = ∫ x in Ω, f₂ x * u₁ x := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    rw [heq₁ (subset_closure hx)]
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hint_b12 : ∫ x, u₁ x * uExt₂ x ∂surfaceMeasure Ω =
      ∫ x, u₂ x * uExt₁ x ∂surfaceMeasure Ω := by
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    rw [heq₁ (frontier_subset_closure hx), heq₂ (frontier_subset_closure hx), mul_comm]
  have hint_g12 : ∫ x, g₁ x * uExt₂ x ∂surfaceMeasure Ω =
      ∫ x, g₁ x * u₂ x ∂surfaceMeasure Ω := by
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    rw [heq₂ (frontier_subset_closure hx)]
  have hint_g21 : ∫ x, g₂ x * uExt₁ x ∂surfaceMeasure Ω =
      ∫ x, g₂ x * u₁ x ∂surfaceMeasure Ω := by
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    rw [heq₁ (frontier_subset_closure hx)]
  have hint_int_f1 : IntegrableOn (fun x ↦ f₁ x * u₂ x) Ω := by
    have hae : (fun x ↦ (-Δ uExt₁ x) * uExt₂ x) =ᵐ[volume.restrict Ω] fun x ↦ f₁ x * u₂ x := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      have hlap : Δ u₁ x = Δ uExt₁ x :=
        laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hx)
          fun y hy ↦ heq₁ (subset_closure hy))
      rw [← hlap, hpde₁ x hx, heq₂ (subset_closure hx)]
    exact ((hcd₁.continuous_laplacian.neg.mul hcd₂.continuous).continuousOn.integrableOn_compact
      hΩ.isCompact_closure |>.mono_set subset_closure).congr_fun_ae hae
  have hint_int_f2 : IntegrableOn (fun x ↦ f₂ x * u₁ x) Ω := by
    have hae : (fun x ↦ (-Δ uExt₂ x) * uExt₁ x) =ᵐ[volume.restrict Ω] fun x ↦ f₂ x * u₁ x := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      have hlap : Δ u₂ x = Δ uExt₂ x :=
        laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hx)
          fun y hy ↦ heq₂ (subset_closure hy))
      rw [← hlap, hpde₂ x hx, heq₁ (subset_closure hx)]
    exact ((hcd₂.continuous_laplacian.neg.mul hcd₁.continuous).continuousOn.integrableOn_compact
      hΩ.isCompact_closure |>.mono_set subset_closure).congr_fun_ae hae
  have hint_g1_int : Integrable (fun x ↦ g₁ x * u₂ x) (surfaceMeasure Ω) := by
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ := exists_smoothOutwardNormalExtension hn
      (by rwa [hΩ.isOpen.interior_eq])
    have hae_N : (fun x ↦ (⟪gradient uExt₁ x, N x⟫_ℝ + β * uExt₁ x) * uExt₂ x)
        =ᵐ[surfaceMeasure Ω] fun x ↦ g₁ x * u₂ x := by
      filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
      rw [hN_eq x (by rwa [hΩ.isOpen.interior_eq]), ← heq₁ (frontier_subset_closure hx),
        ← heq₂ (frontier_subset_closure hx), hbc₁ x hx]
    exact (integrable_surfaceMeasure_of_continuousOn hn hΩ
      (((hgrad1.inner hN_cd.continuous).add (continuous_const.mul hcd₁.continuous)).mul
        hcd₂.continuous).continuousOn).congr hae_N
  have hint_g2_int : Integrable (fun x ↦ g₂ x * u₁ x) (surfaceMeasure Ω) := by
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ := exists_smoothOutwardNormalExtension hn
      (by rwa [hΩ.isOpen.interior_eq])
    have hae_N : (fun x ↦ (⟪gradient uExt₂ x, N x⟫_ℝ + β * uExt₂ x) * uExt₁ x)
        =ᵐ[surfaceMeasure Ω] fun x ↦ g₂ x * u₁ x := by
      filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
      rw [hN_eq x (by rwa [hΩ.isOpen.interior_eq]), ← heq₂ (frontier_subset_closure hx),
        ← heq₁ (frontier_subset_closure hx), hbc₂ x hx]
    exact (integrable_surfaceMeasure_of_continuousOn hn hΩ
      (((hgrad2.inner hN_cd.continuous).add (continuous_const.mul hcd₂.continuous)).mul
        hcd₁.continuous).continuousOn).congr hae_N
  rw [integral_sub hint_int_f1 hint_int_f2, integral_sub hint_g2_int hint_g1_int]
  rw [hint_inner_symm, hint_f1u2, hint_b12, hint_g12] at h1
  rw [hint_f2u1, hint_g21] at h2
  linarith

end GreenIdentities

/-! ### Uniqueness, Eigenpair Simplicity, and Nonexistence Sharpness Witnesses -/

section UniquenessAndSharpness

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma eqOn_zero_of_aeEq_zero_on_isOpen {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f U) (hf_ae : f =ᵐ[volume.restrict U] 0) :
    Set.EqOn f 0 U := by
  intro x hx
  by_contra hne
  have hopen : IsOpen (U ∩ {y | f y ≠ 0}) :=
    hf_cont.isOpen_inter_preimage hU isOpen_ne
  have hmem : x ∈ U ∩ {y | f y ≠ 0} := ⟨hx, hne⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hmem
  have hpos : 0 < volume (ball x r) := Metric.measure_ball_pos volume x hr
  have hzero : volume (U ∩ {y | f y ≠ 0}) = 0 := by
    rw [show (U ∩ {y | f y ≠ 0}) = {y | f y ≠ 0} ∩ U from Set.inter_comm _ _,
      ← Measure.restrict_apply' hU.measurableSet]
    exact ae_iff.mp hf_ae
  exact (lt_of_lt_of_le hpos (measure_mono hball)).ne' hzero

/-- **Harmonic Neumann functions on connected smooth bounded domains are constant**:
if `n ≥ 2`, `Ω ⊆ ℝⁿ` is a connected smooth bounded domain, and `IsClassicalRobinSol Ω 0 0 0 u`
(i.e., `Δ u = 0` in `Ω` and `⟪∇u, ν⟫ = 0` on `frontier Ω`), then there exists `C : ℝ` such that
`u x = C` for all `x ∈ closure Ω`. -/
theorem IsClassicalRobinSol.eq_const_of_laplacian_eq_zero_neumann_eq_zero (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω) (hconn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalRobinSol Ω 0 0 0 u) :
    ∃ C : ℝ, ∀ x ∈ closure Ω, u x = C := by
  rcases hu with ⟨uExt, hcd, heq, hpde, hbc⟩
  have hu' : IsClassicalRobinSol Ω 0 0 0 u := ⟨uExt, hcd, heq, hpde, hbc⟩
  have h1 := hu'.green_first_identity hn hΩ hcd heq (hcd.of_le (by norm_num))
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero] at h1
  have hgrad : Continuous (gradient uExt) := (gradient_contDiff_of_contDiff_two hcd).continuous
  have hnonneg : ∀ x ∈ Ω, 0 ≤ ⟪gradient uExt x, gradient uExt x⟫_ℝ := fun x _ ↦
    real_inner_self_nonneg
  have hint_grad : IntegrableOn (fun x ↦ ⟪gradient uExt x, gradient uExt x⟫_ℝ) Ω :=
    (hgrad.inner hgrad).continuousOn.integrableOn_compact hΩ.isCompact_closure
      |>.mono_set subset_closure
  have hae_zero : (fun x ↦ ⟪gradient uExt x, gradient uExt x⟫_ℝ) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet hnonneg) hint_grad).mp h1
  have hgrad_zero : ∀ x ∈ Ω, gradient uExt x = 0 := by
    have hzero_on := eqOn_zero_of_aeEq_zero_on_isOpen hΩ.isOpen
      (hgrad.inner hgrad).continuousOn hae_zero
    intro x hx
    exact inner_self_eq_zero.mp (hzero_on hx)
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  refine ⟨uExt x₀, fun x hx ↦ ?_⟩
  rw [heq hx]
  have hconst_open : Set.EqOn uExt (fun _ ↦ uExt x₀) Ω := by
    refine eqOn_const_of_fderivWithin_eq_zero_of_isOpen hΩ.isOpen hconn.isPreconnected
      ((hcd.differentiable (by simp)).differentiableOn) (fun y hy ↦ ?_) hx₀
    rw [fderivWithin_of_isOpen hΩ.isOpen hy]
    have hfd := hasGradientAt_iff_hasFDerivAt.mp
      ((hcd.differentiable (by simp) y).hasGradientAt)
    rw [hgrad_zero y hy, map_zero] at hfd
    exact hfd.fderiv
  have hcl_eq : Set.EqOn uExt (fun _ ↦ uExt x₀) (closure Ω) :=
    Set.EqOn.closure hconst_open hcd.continuous continuous_const
  exact hcl_eq hx

/-- **Uniqueness for linear Robin problems with nonnegative zero-order term**: if `n ≥ 2`,
`Ω ⊆ ℝⁿ` is a smooth bounded domain, `β > 0`, `c : ℝⁿ → ℝ` is continuous and nonnegative on
`closure Ω`, and `u₁, u₂` are classical Robin solutions to `-Δ u + c u = f` in `Ω`,
`⟪∇u, ν⟫ + β u = g` on `frontier Ω`, then `u₁ x = u₂ x` for all `x ∈ closure Ω`. -/
theorem IsClassicalRobinSol.unique_of_nonneg_zeroOrder (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω) {β : ℝ} (hβ : 0 < β)
    {c f g u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_cont : ContinuousOn c (closure Ω)) (hc_nonneg : ∀ x ∈ Ω, 0 ≤ c x)
    (hu₁ : IsClassicalRobinSol Ω β (fun x ↦ f x - c x * u₁ x) g u₁)
    (hu₂ : IsClassicalRobinSol Ω β (fun x ↦ f x - c x * u₂ x) g u₂) :
    Set.EqOn u₁ u₂ (closure Ω) := by
  let w := u₁ - u₂
  have hw_sol : IsClassicalRobinSol Ω β (fun x ↦ -c x * w x) 0 w := by
    have hsub := hu₁.sub hΩ.isOpen hu₂
    refine hsub.congr hΩ.isOpen (fun _ _ ↦ rfl) (fun x _ ↦ ?_) (fun _ _ ↦ by simp)
    simp only [Pi.sub_apply, w]
    ring
  rcases hw_sol with ⟨wExt, hcd, heq_w, hpde_w, hbc_w⟩
  have hw_sol' : IsClassicalRobinSol Ω β (fun x ↦ -c x * w x) 0 w :=
    ⟨wExt, hcd, heq_w, hpde_w, hbc_w⟩
  have h1 := hw_sol'.green_first_identity hn hΩ hcd heq_w (hcd.of_le (by norm_num))
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero] at h1
  have hgrad : Continuous (gradient wExt) := (gradient_contDiff_of_contDiff_two hcd).continuous
  have hint_grad : IntegrableOn (fun x ↦ ⟪gradient wExt x, gradient wExt x⟫_ℝ) Ω :=
    (hgrad.inner hgrad).continuousOn.integrableOn_compact hΩ.isCompact_closure
      |>.mono_set subset_closure
  have hint_cw : IntegrableOn (fun x ↦ c x * (w x * wExt x)) Ω := by
    have hae : (fun x ↦ c x * (wExt x * wExt x)) =ᵐ[volume.restrict Ω]
        fun x ↦ c x * (w x * wExt x) := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      rw [heq_w (subset_closure hx)]
    exact ((hc_cont.mul
      (hcd.continuous.continuousOn.mul hcd.continuous.continuousOn)).integrableOn_compact
      hΩ.isCompact_closure |>.mono_set subset_closure).congr_fun_ae hae
  have hneg_cw : ∫ x in Ω, -c x * w x * wExt x = -(∫ x in Ω, c x * (w x * wExt x)) := by
    rw [← integral_neg]
    congr 1
    ext x
    ring
  have hsum_eq : (∫ x in Ω, (⟪gradient wExt x, gradient wExt x⟫_ℝ + c x * (w x * wExt x))) +
      β * ∫ x, w x * wExt x ∂surfaceMeasure Ω = 0 := by
    rw [integral_add hint_grad hint_cw]
    linarith [h1, hneg_cw]
  have hbulk_nonneg :
      0 ≤ ∫ x in Ω, (⟪gradient wExt x, gradient wExt x⟫_ℝ + c x * (w x * wExt x)) := by
    refine setIntegral_nonneg hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hww : w x * wExt x = (wExt x) ^ 2 := by rw [heq_w (subset_closure hx), sq]
    rw [hww]
    exact add_nonneg real_inner_self_nonneg (mul_nonneg (hc_nonneg x hx) (sq_nonneg _))
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hbnd_nonneg : 0 ≤ ∫ x, w x * wExt x ∂surfaceMeasure Ω := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    rw [heq_w (frontier_subset_closure hx)]
    exact mul_self_nonneg _
  have hbulk_zero :
      ∫ x in Ω, (⟪gradient wExt x, gradient wExt x⟫_ℝ + c x * (w x * wExt x)) = 0 := by
    nlinarith
  have hint_cw_nonneg : 0 ≤ ∫ x in Ω, c x * (w x * wExt x) := by
    refine setIntegral_nonneg hΩ.isOpen.measurableSet fun x hx ↦ ?_
    rw [heq_w (subset_closure hx)]
    exact mul_nonneg (hc_nonneg x hx) (mul_self_nonneg _)
  have hint_grad_nonneg : 0 ≤ ∫ x in Ω, ⟪gradient wExt x, gradient wExt x⟫_ℝ :=
    setIntegral_nonneg hΩ.isOpen.measurableSet fun _ _ ↦ real_inner_self_nonneg
  have hint_grad_zero : ∫ x in Ω, ⟪gradient wExt x, gradient wExt x⟫_ℝ = 0 := by
    rw [integral_add hint_grad hint_cw] at hbulk_zero
    linarith
  have hae_grad : (fun x ↦ ⟪gradient wExt x, gradient wExt x⟫_ℝ) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun _ _ ↦ real_inner_self_nonneg)
      hint_grad).mp hint_grad_zero
  have hgrad_zero : ∀ x ∈ Ω, gradient wExt x = 0 := by
    have hzero_on := eqOn_zero_of_aeEq_zero_on_isOpen hΩ.isOpen
      (hgrad.inner hgrad).continuousOn hae_grad
    intro x hx
    exact inner_self_eq_zero.mp (hzero_on hx)
  have hwExt_open : ∀ x ∈ Ω, wExt x = 0 := by
    intro x hx
    let U := connectedComponentIn Ω x
    have hU_open : IsOpen U := hΩ.isOpen.connectedComponentIn
    have hxU : x ∈ U := mem_connectedComponentIn hx
    have hU_sub : U ⊆ Ω := connectedComponentIn_subset Ω x
    have hconst_U : Set.EqOn wExt (fun _ ↦ wExt x) U := by
      refine eqOn_const_of_fderivWithin_eq_zero_of_isOpen hU_open
        isPreconnected_connectedComponentIn ((hcd.differentiable (by simp)).differentiableOn)
        (fun y hy ↦ ?_) hxU
      rw [fderivWithin_of_isOpen hU_open hy]
      have hfd := hasGradientAt_iff_hasFDerivAt.mp
        ((hcd.differentiable (by simp) y).hasGradientAt)
      rw [hgrad_zero y (hU_sub hy), map_zero] at hfd
      exact hfd.fderiv
    have hconst_clU : Set.EqOn wExt (fun _ ↦ wExt x) (closure U) :=
      Set.EqOn.closure hconst_U hcd.continuous continuous_const
    have hgrad_clU : Set.EqOn (gradient wExt) (fun _ ↦ 0) (closure U) :=
      Set.EqOn.closure (fun y hy ↦ hgrad_zero y (hU_sub hy)) hgrad continuous_const
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
    have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, by omega⟩
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • e₀ ∉ U}
    have hS_ne : S.Nonempty := by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp (hΩ.isBounded.subset hU_sub)
      refine ⟨‖x‖ + max R 0 + 1, by positivity, fun hmem ↦ ?_⟩
      have hlt : ‖x + (‖x‖ + max R 0 + 1) • e₀‖ < R := by
        simpa [dist_eq_norm] using hR hmem
      have htri : (‖x‖ + max R 0 + 1) * ‖e₀‖ - ‖x‖ ≤ ‖x + (‖x‖ + max R 0 + 1) • e₀‖ := by
        have h1 := norm_sub_norm_le ((‖x‖ + max R 0 + 1) • e₀) (-x)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_neg, sub_neg_eq_add] at h1
        rwa [add_comm ((‖x‖ + max R 0 + 1) • e₀) x] at h1
      rw [he₀_norm, mul_one] at htri
      linarith [le_max_left R 0]
    let tStar := sInf S
    have htStar_nonneg : 0 ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1
    have hy_cl : x + tStar • e₀ ∈ closure U := by
      by_cases ht0 : tStar = 0
      · rw [ht0, zero_smul, add_zero]
        exact subset_closure hxU
      · have ht_pos : 0 < tStar := lt_of_le_of_ne htStar_nonneg (Ne.symm ht0)
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := min (ε / 2) (tStar / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos ht_pos)
        have hlt_t : tStar - δ < tStar := by linarith
        have hnonneg_t : 0 ≤ tStar - δ := by linarith [min_le_right (ε / 2) (tStar / 2)]
        have hinU : x + (tStar - δ) • e₀ ∈ U := by
          by_contra hnot
          exact not_le_of_gt hlt_t (csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨hnonneg_t, hnot⟩)
        refine ⟨x + (tStar - δ) • e₀, hinU, ?_⟩
        rw [dist_eq_norm, show x + tStar • e₀ - (x + (tStar - δ) • e₀) = δ • e₀ by
          rw [sub_smul]; abel, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hδ_pos.le]
        linarith [min_le_left (ε / 2) (tStar / 2)]
    have hy_notU : x + tStar • e₀ ∉ U := by
      intro hyU
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open _ hyU
      obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right tStar hr)
      have ht_ge : tStar ≤ t := csInf_le ⟨0, fun _ ht' ↦ ht'.1⟩ htS
      have hdist : dist (x + t • e₀) (x + tStar • e₀) < r := by
        rw [dist_eq_norm, show x + t • e₀ - (x + tStar • e₀) = (t - tStar) • e₀ by
          rw [sub_smul]; abel, norm_smul, he₀_norm, mul_one,
          Real.norm_of_nonneg (sub_nonneg.mpr ht_ge)]
        linarith
      exact htS.2 (hball hdist)
    have hy_notΩ : x + tStar • e₀ ∉ Ω := by
      intro hyΩ
      have hsub_cc : connectedComponentIn Ω (x + tStar • e₀) ⊆ U := by
        have hmeet : (connectedComponentIn Ω (x + tStar • e₀) ∩ U).Nonempty := by
          rw [Metric.mem_closure_iff] at hy_cl
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen.connectedComponentIn _
            (mem_connectedComponentIn hyΩ)
          obtain ⟨z, hzU, hzdist⟩ := hy_cl r hr
          rw [dist_comm] at hzdist
          exact ⟨z, hball hzdist, hzU⟩
        obtain ⟨z, hz1, hz2⟩ := hmeet
        have heq_cc : connectedComponentIn Ω z = connectedComponentIn Ω (x + tStar • e₀) :=
          (connectedComponentIn_eq hz1).symm
        have heq_cc2 : connectedComponentIn Ω z = U := (connectedComponentIn_eq hz2).symm
        rw [← heq_cc, heq_cc2]
      exact hy_notU (hsub_cc (mem_connectedComponentIn hyΩ))
    have hy_fr : x + tStar • e₀ ∈ frontier Ω :=
      ⟨closure_mono hU_sub hy_cl, by rwa [hΩ.isOpen.interior_eq]⟩
    have hbc_y := hbc_w (x + tStar • e₀) hy_fr
    rw [hgrad_clU hy_cl, inner_zero_left, zero_add,
      heq_w (frontier_subset_closure hy_fr), hconst_clU hy_cl] at hbc_y
    exact (mul_eq_zero.mp hbc_y).resolve_left hβ.ne'
  have hwExt_cl : Set.EqOn wExt 0 (closure Ω) :=
    Set.EqOn.closure hwExt_open hcd.continuous continuous_const
  intro x hx
  have hwx : w x = 0 := by
    rw [heq_w hx]
    exact hwExt_cl hx
  exact sub_eq_zero.mp hwx

/-- **Simplicity of positive Robin eigenvalues**: on a nonempty smooth bounded domain `Ω ⊆ ℝⁿ`
(`n ≥ 2`), any two positive classical Robin eigenpairs `(λ₁, u₁)` and `(λ₂, u₂)` with the same
boundary parameter `β` satisfy `λ₁ = λ₂`. -/
theorem IsClassicalRobinSol.eigenvalue_eq_of_pos (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty) {β lam₁ lam₂ : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsClassicalRobinSol Ω β (fun x ↦ lam₁ * u₁ x) 0 u₁)
    (hu₂ : IsClassicalRobinSol Ω β (fun x ↦ lam₂ * u₂ x) 0 u₂)
    (hu₁_pos : ∀ x ∈ Ω, 0 < u₁ x) (hu₂_pos : ∀ x ∈ Ω, 0 < u₂ x) :
    lam₁ = lam₂ := by
  have h2 := hu₁.green_second_identity hn hΩ hu₂
  simp only [Pi.zero_apply, zero_mul, sub_self, integral_zero] at h2
  have hint_eq : ∫ x in Ω, ((lam₁ * u₁ x) * u₂ x - (lam₂ * u₂ x) * u₁ x) =
      (lam₁ - lam₂) * ∫ x in Ω, u₁ x * u₂ x := by
    have hfun : (fun x ↦ (lam₁ * u₁ x) * u₂ x - (lam₂ * u₂ x) * u₁ x) =
        fun x ↦ (lam₁ - lam₂) * (u₁ x * u₂ x) := by ext x; ring
    rw [hfun, integral_const_mul]
  rw [hint_eq] at h2
  have hint_pos : 0 < ∫ x in Ω, u₁ x * u₂ x := by
    have hint_on : IntegrableOn (fun x ↦ u₁ x * u₂ x) Ω :=
      (hu₁.continuousOn_closure.mul hu₂.continuousOn_closure).integrableOn_compact
        hΩ.isCompact_closure |>.mono_set subset_closure
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx ↦
        mul_nonneg (hu₁_pos x hx).le (hu₂_pos x hx).le) hint_on]
    have hsub : Ω ⊆ Function.support (fun x ↦ u₁ x * u₂ x) ∩ Ω := fun x hx ↦
      ⟨Function.mem_support.mpr (mul_pos (hu₁_pos x hx) (hu₂_pos x hx)).ne', hx⟩
    have hvol_pos : 0 < volume Ω := by
      have hr := volume_real_pos_of_isSmoothBoundedDomain hΩ hne
      exact ENNReal.toReal_pos_iff.mp hr |>.1
    exact lt_of_lt_of_le hvol_pos (measure_mono hsub)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hint_pos.ne')

/-- **Picone proportionality of positive Robin eigenfunctions**: on a connected smooth bounded
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), any two strictly positive classical Robin eigenfunctions `u₁, u₂` on
`closure Ω` with boundary parameter `β` satisfy `u₂ = c • u₁` on `closure Ω` for some `c > 0`. -/
theorem IsClassicalRobinSol.exists_const_smul_of_eigenpair_pos (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω) (hconn : IsConnected Ω) {β lam₁ lam₂ : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsClassicalRobinSol Ω β (fun x ↦ lam₁ * u₁ x) 0 u₁)
    (hu₂ : IsClassicalRobinSol Ω β (fun x ↦ lam₂ * u₂ x) 0 u₂)
    (hu₁_pos : ∀ x ∈ closure Ω, 0 < u₁ x) (hu₂_pos : ∀ x ∈ closure Ω, 0 < u₂ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure Ω, u₂ x = c * u₁ x := by
  have hlam : lam₁ = lam₂ :=
    hu₁.eigenvalue_eq_of_pos hn hΩ hconn.nonempty hu₂
      (fun x hx ↦ hu₁_pos x (subset_closure hx)) (fun x hx ↦ hu₂_pos x (subset_closure hx))
  rcases hu₁ with ⟨uExt₁, hcd₁, heq₁, hpde₁, hbc₁⟩
  rcases hu₂ with ⟨uExt₂, hcd₂, heq₂, hpde₂, hbc₂⟩
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    hΩ.isCompact_closure.exists_isMinOn ⟨x₀, subset_closure hx₀⟩
      (hcd₁.continuous.continuousOn.congr heq₁)
  set m := u₁ xmin
  have hm_pos : 0 < m := hu₁_pos xmin hxmin_mem
  let W : Set (EuclideanSpace ℝ (Fin n)) := {x | m / 2 < uExt₁ x}
  have hW_open : IsOpen W := isOpen_lt continuous_const hcd₁.continuous
  have hcl_W : closure Ω ⊆ W := fun x hx ↦ by
    change m / 2 < uExt₁ x
    have hle : m ≤ u₁ x := hxmin_min hx
    rw [← heq₁ hx]
    linarith
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ uExt₂ x / uExt₁ x
  have hq_cd : ContDiffOn ℝ 2 q W :=
    hcd₂.contDiffOn.div hcd₁.contDiffOn fun x hx ↦
      (by linarith [show m / 2 < uExt₁ x from hx] : uExt₁ x ≠ 0)
  have hq_fderiv : ∀ x ∈ W, fderiv ℝ q x =
      (uExt₁ x)⁻¹ • fderiv ℝ uExt₂ x - (uExt₂ x / (uExt₁ x) ^ 2) • fderiv ℝ uExt₁ x := by
    intro x hxW
    have hu₁_ne : uExt₁ x ≠ 0 := by linarith [show m / 2 < uExt₁ x from hxW]
    have hd₁ : DifferentiableAt ℝ uExt₁ x := (hcd₁.differentiable (by simp)) x
    have hq_diff : DifferentiableAt ℝ q x :=
      (hq_cd.differentiableOn (by simp)).differentiableAt (hW_open.mem_nhds hxW)
    have hev : (fun y ↦ q y * uExt₁ y) =ᶠ[𝓝 x] uExt₂ := by
      filter_upwards [hW_open.mem_nhds hxW] with y hyW
      have hy_ne : uExt₁ y ≠ 0 := by linarith [show m / 2 < uExt₁ y from hyW]
      exact div_mul_cancel₀ _ hy_ne
    have hprod : fderiv ℝ uExt₂ x =
        q x • fderiv ℝ uExt₁ x + uExt₁ x • fderiv ℝ q x := by
      rw [← hev.fderiv_eq]
      exact (hq_diff.hasFDerivAt.mul hd₁.hasFDerivAt).fderiv
    ext v
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) hprod
    simp only [q, add_apply, smul_apply, sub_apply, smul_eq_mul] at hv ⊢
    field_simp [hu₁_ne] at hv ⊢
    linarith
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    (q x * uExt₂ x) • gradient uExt₁ x + (-uExt₂ x) • gradient uExt₂ x
  have hgrad₁ : ContDiff ℝ 1 (gradient uExt₁) := gradient_contDiff_of_contDiff_two hcd₁
  have hgrad₂ : ContDiff ℝ 1 (gradient uExt₂) := gradient_contDiff_of_contDiff_two hcd₂
  have hF_cd : ContDiffOn ℝ 1 F W :=
    ((hq_cd.of_le (by norm_num)).mul (hcd₂.of_le (by norm_num)).contDiffOn).smul
      (hgrad₁.contDiffOn (s := W))
      |>.add ((hcd₂.of_le (by norm_num)).contDiffOn.neg.smul (hgrad₂.contDiffOn (s := W)))
  have hcomp : IsCompactSmoothDomain (closure Ω) :=
    IsCompactSmoothDomain.of_isSmoothBoundedDomain hΩ
  have hgg := gaussGreen_outward hn hcomp hW_open hcl_W hF_cd
  rw [integral_closure_eq_integral_open hn hΩ, boundaryOutwardUnitNormal_closure_eq hΩ,
    surfaceMeasure_closure_eq hΩ] at hgg
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hbnd_zero : ∫ x, ⟪F x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω = 0 := by
    have hae : (fun x ↦ ⟪F x, boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[surfaceMeasure Ω] 0 := by
      filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
      have hxcl := frontier_subset_closure hx
      have hu₁x : uExt₁ x = u₁ x := (heq₁ hxcl).symm
      have hu₂x : uExt₂ x = u₂ x := (heq₂ hxcl).symm
      have hu₁_ne : u₁ x ≠ 0 := (hu₁_pos x hxcl).ne'
      have hb1 : ⟪gradient uExt₁ x, boundaryOutwardUnitNormal Ω x⟫_ℝ = -(β * u₁ x) := by
        have h := hbc₁ x hx; simp only [Pi.zero_apply] at h; linarith
      have hb2 : ⟪gradient uExt₂ x, boundaryOutwardUnitNormal Ω x⟫_ℝ = -(β * u₂ x) := by
        have h := hbc₂ x hx; simp only [Pi.zero_apply] at h; linarith
      simp only [F, q, Pi.zero_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        hb1, hb2, hu₁x, hu₂x]
      field_simp [hu₁_ne]
      ring
    rw [integral_congr_ae hae]
    simp
  have hdiv_eq : ∀ x ∈ Ω, divVec F x =
      -‖gradient uExt₂ x - q x • gradient uExt₁ x‖ ^ 2 := fun x hx ↦ by
    have hxW : x ∈ W := hcl_W (subset_closure hx)
    have hu₁_ne : uExt₁ x ≠ 0 := by linarith [show m / 2 < uExt₁ x from hxW]
    have hd₂ : DifferentiableAt ℝ uExt₂ x := (hcd₂.differentiable (by simp)) x
    have hq_diff : DifferentiableAt ℝ q x :=
      (hq_cd.differentiableOn (by simp)).differentiableAt (hW_open.mem_nhds hxW)
    have hq_grad : gradient q x =
        (uExt₁ x)⁻¹ • gradient uExt₂ x - (uExt₂ x / (uExt₁ x) ^ 2) • gradient uExt₁ x := by
      simp only [gradient, hq_fderiv x hxW, map_sub, map_smul]
    have hqu₂_diff : DifferentiableAt ℝ (fun y ↦ q y * uExt₂ y) x := hq_diff.mul hd₂
    have hqu₂_grad : gradient (fun y ↦ q y * uExt₂ y) x =
        (2 * q x) • gradient uExt₂ x - (q x ^ 2) • gradient uExt₁ x := by
      have hfd_mul : fderiv ℝ (fun y ↦ q y * uExt₂ y) x =
          q x • fderiv ℝ uExt₂ x + uExt₂ x • fderiv ℝ q x :=
        (hq_diff.hasFDerivAt.mul hd₂.hasFDerivAt).fderiv
      have hg1 : gradient (fun y ↦ q y * uExt₂ y) x =
          q x • gradient uExt₂ x + uExt₂ x • gradient q x := by
        simp only [gradient, hfd_mul, map_add, map_smul]
      rw [hg1, hq_grad]
      ext i
      simp only [q, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hu₁_ne]
      ring
    have hterm1 : divVec (fun y ↦ (q y * uExt₂ y) • gradient uExt₁ y) x =
        ⟪(2 * q x) • gradient uExt₂ x - (q x ^ 2) • gradient uExt₁ x, gradient uExt₁ x⟫_ℝ +
          (q x * uExt₂ x) * Δ uExt₁ x := by
      rw [divVec_smul_fun hqu₂_diff ((hgrad₁.differentiable (by simp)) x),
        divVec_gradient_eq_laplacian (hcd₁.contDiffAt (x := x)), hqu₂_grad]
    have hneg_fn : DifferentiableAt ℝ (fun y ↦ -uExt₂ y) x := hd₂.neg
    have hterm2 : divVec (fun y ↦ (-uExt₂ y) • gradient uExt₂ y) x =
        -⟪gradient uExt₂ x, gradient uExt₂ x⟫_ℝ - uExt₂ x * Δ uExt₂ x := by
      have hneg_grad : gradient (fun y ↦ -uExt₂ y) x = -gradient uExt₂ x := by
        simp only [gradient, fderiv_fun_neg, map_neg]
      rw [divVec_smul_fun hneg_fn ((hgrad₂.differentiable (by simp)) x),
        divVec_gradient_eq_laplacian (hcd₂.contDiffAt (x := x)), hneg_grad, inner_neg_left]
      ring
    have hdiff1 : DifferentiableAt ℝ (fun y ↦ (q y * uExt₂ y) • gradient uExt₁ y) x :=
      hqu₂_diff.smul ((hgrad₁.differentiable (by simp)) x)
    have hdiff2 : DifferentiableAt ℝ (fun y ↦ (-uExt₂ y) • gradient uExt₂ y) x :=
      hneg_fn.smul ((hgrad₂.differentiable (by simp)) x)
    have hdiv_add : divVec F x =
        divVec (fun y ↦ (q y * uExt₂ y) • gradient uExt₁ y) x +
          divVec (fun y ↦ (-uExt₂ y) • gradient uExt₂ y) x :=
      divVec_add hdiff1 hdiff2
    have hlap1 : Δ uExt₁ x = -(lam₁ * uExt₁ x) := by
      have hl : Δ u₁ x = Δ uExt₁ x :=
        laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hx)
          fun y hy ↦ heq₁ (subset_closure hy))
      have hp := hpde₁ x hx; simp only at hp; rw [heq₁ (subset_closure hx)] at hp; linarith
    have hlap2 : Δ uExt₂ x = -(lam₂ * uExt₂ x) := by
      have hl : Δ u₂ x = Δ uExt₂ x :=
        laplacian_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hx)
          fun y hy ↦ heq₂ (subset_closure hy))
      have hp := hpde₂ x hx; simp only at hp; rw [heq₂ (subset_closure hx)] at hp; linarith
    rw [hdiv_add, hterm1, hterm2, hlap1, hlap2, hlam]
    have hsource_cancel :
        (q x * uExt₂ x) * -(lam₂ * uExt₁ x) - uExt₂ x * -(lam₂ * uExt₂ x) = 0 := by
      simp only [q]
      field_simp [hu₁_ne]
      ring
    have hnorm_id :
        ⟪(2 * q x) • gradient uExt₂ x - (q x ^ 2) • gradient uExt₁ x, gradient uExt₁ x⟫_ℝ -
          ⟪gradient uExt₂ x, gradient uExt₂ x⟫_ℝ =
        -‖gradient uExt₂ x - q x • gradient uExt₁ x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm (gradient uExt₁ x)]
      ring
    linarith
  rw [hbnd_zero, setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_eq, integral_neg,
    neg_eq_zero] at hgg
  have hdiff_cont : ContinuousOn (fun x ↦ ‖gradient uExt₂ x - q x • gradient uExt₁ x‖ ^ 2) W :=
    ((hgrad₂.continuous.continuousOn.sub
      ((hq_cd.continuousOn).smul hgrad₁.continuous.continuousOn)).norm).pow 2
  have hint_sq : IntegrableOn (fun x ↦ ‖gradient uExt₂ x - q x • gradient uExt₁ x‖ ^ 2) Ω :=
    (hdiff_cont.mono hcl_W).integrableOn_compact hΩ.isCompact_closure |>.mono_set subset_closure
  have hae_zero :
      (fun x ↦ ‖gradient uExt₂ x - q x • gradient uExt₁ x‖ ^ 2) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun _ _ ↦ sq_nonneg _) hint_sq).mp hgg
  have hcont_on : ContinuousOn (fun x ↦ ‖gradient uExt₂ x - q x • gradient uExt₁ x‖ ^ 2) Ω :=
    hdiff_cont.mono (hcl_W.trans' subset_closure)
  have hzero_on := eqOn_zero_of_aeEq_zero_on_isOpen hΩ.isOpen hcont_on hae_zero
  have hgrad_prop : ∀ x ∈ Ω, gradient uExt₂ x = q x • gradient uExt₁ x := fun x hx ↦
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero_on hx)))
  have hq_const_open : Set.EqOn q (fun _ ↦ q x₀) Ω := by
    refine eqOn_const_of_fderivWithin_eq_zero_of_isOpen hΩ.isOpen hconn.isPreconnected
      ((hq_cd.differentiableOn (by simp)).mono (hcl_W.trans' subset_closure)) (fun x hx ↦ ?_) hx₀
    rw [fderivWithin_of_isOpen hΩ.isOpen hx]
    have hxW : x ∈ W := hcl_W (subset_closure hx)
    have hu₁_ne : uExt₁ x ≠ 0 := by linarith [show m / 2 < uExt₁ x from hxW]
    have hfd_prop : fderiv ℝ uExt₂ x = q x • fderiv ℝ uExt₁ x := by
      have hg := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (hgrad_prop x hx)
      simpa [gradient, map_smul] using hg
    rw [hq_fderiv x hxW, hfd_prop]
    ext v
    simp only [q, sub_apply, smul_apply, zero_apply, smul_eq_mul]
    field_simp [hu₁_ne]
    ring
  have hq_const_cl : Set.EqOn q (fun _ ↦ q x₀) (closure Ω) := fun x hx ↦ by
    have hne : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hlim1 : Tendsto q (𝓝[Ω] x) (𝓝 (q x₀)) :=
      tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (hq_const_open hy).symm)
    have hlim2 : Tendsto q (𝓝[Ω] x) (𝓝 (q x)) :=
      (hq_cd.continuousOn.continuousWithinAt (hcl_W hx)).mono_left
        (nhdsWithin_mono x (hcl_W.trans' subset_closure))
    exact tendsto_nhds_unique hlim2 hlim1
  refine ⟨q x₀, ?_, fun x hx ↦ ?_⟩
  · have hx₀_cl := subset_closure hx₀
    simp only [q]
    rw [← heq₁ hx₀_cl, ← heq₂ hx₀_cl]
    exact div_pos (hu₂_pos x₀ hx₀_cl) (hu₁_pos x₀ hx₀_cl)
  · have hxW : x ∈ W := hcl_W hx
    have hu₁_ne' : u₁ x ≠ 0 := by
      rw [heq₁ hx]
      linarith [show m / 2 < uExt₁ x from hxW]
    have hqx : uExt₂ x / uExt₁ x = q x₀ := hq_const_cl hx
    rw [← heq₂ hx, ← heq₁ hx] at hqx
    exact (div_eq_iff hu₁_ne').mp hqx

/-- **Uniqueness of `L∞`-normalized positive Robin eigenfunctions**: on a connected smooth bounded
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), two strictly positive classical Robin eigenfunctions `u₁, u₂` on
`closure Ω` with `sSup (u₁ '' closure Ω) = 1` and `sSup (u₂ '' closure Ω) = 1` coincide on
`closure Ω`. -/
theorem IsClassicalRobinSol.eq_of_eigenpair_pos_sup_eq_one (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain Ω) (hconn : IsConnected Ω) {β lam₁ lam₂ : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsClassicalRobinSol Ω β (fun x ↦ lam₁ * u₁ x) 0 u₁)
    (hu₂ : IsClassicalRobinSol Ω β (fun x ↦ lam₂ * u₂ x) 0 u₂)
    (hu₁_pos : ∀ x ∈ closure Ω, 0 < u₁ x) (hu₂_pos : ∀ x ∈ closure Ω, 0 < u₂ x)
    (hsup₁ : sSup (u₁ '' closure Ω) = 1) (hsup₂ : sSup (u₂ '' closure Ω) = 1) :
    Set.EqOn u₁ u₂ (closure Ω) := by
  obtain ⟨c, hc_pos, hc_eq⟩ :=
    hu₁.exists_const_smul_of_eigenpair_pos hn hΩ hconn hu₂ hu₁_pos hu₂_pos
  have himg : u₂ '' closure Ω = (fun t ↦ c * t) '' (u₁ '' closure Ω) := by
    ext y
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hc_eq x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hc_eq x hx⟩
  have hne_img : (u₁ '' closure Ω).Nonempty :=
    hconn.nonempty.closure.image u₁
  have hbdd_img : BddAbove (u₁ '' closure Ω) :=
    (hΩ.isCompact_closure.image_of_continuousOn hu₁.continuousOn_closure).bddAbove
  have hbdd_img2 : BddAbove ((fun t ↦ c * t) '' (u₁ '' closure Ω)) := by
    obtain ⟨M, hM⟩ := hbdd_img
    exact ⟨c * M, by rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ht) hc_pos.le⟩
  have hsup_scale : sSup ((fun t ↦ c * t) '' (u₁ '' closure Ω)) = c * sSup (u₁ '' closure Ω) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne_img.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd_img ht) hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le hne_img fun t ht ↦ ?_
      rw [le_div_iff₀' hc_pos]
      exact le_csSup hbdd_img2 ⟨t, ht, rfl⟩
  have hc_one : c = 1 := by
    rw [← himg, hsup₂, hsup₁, mul_one] at hsup_scale
    exact hsup_scale.symm
  intro x hx
  rw [hc_eq x hx, hc_one, one_mul]

/-- **Sharpness witness (`β = 0` nonexistence for `-Δ u = u ^ p`)**: on any nonempty smooth bounded
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), there is no positive classical Neumann (`β = 0`) solution to
`-Δ u = u ^ p` on `closure Ω`. -/
theorem not_exists_pos_neumann_sol (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain Ω)
    (hne : Ω.Nonempty) (p : ℝ) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      IsClassicalRobinSol Ω 0 (fun x ↦ u x ^ p) 0 u ∧ ∀ x ∈ closure Ω, 0 < u x := by
  rintro ⟨u, hu, hu_pos⟩
  have hdiv := hu.integral_laplacian_eq_boundary hn hΩ
  simp only [zero_mul, add_zero, Pi.zero_apply, integral_zero] at hdiv
  have hint_on : IntegrableOn (fun x ↦ u x ^ p) Ω :=
    ((hu.continuousOn_closure.rpow_const fun x hx ↦ Or.inl (hu_pos x hx).ne').integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint_pos : 0 < ∫ x in Ω, u x ^ p := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx ↦
        Real.rpow_nonneg (hu_pos x (subset_closure hx)).le p) hint_on]
    have hsub : Ω ⊆ Function.support (fun x ↦ u x ^ p) ∩ Ω := fun x hx ↦
      ⟨Function.mem_support.mpr (Real.rpow_pos_of_pos (hu_pos x (subset_closure hx)) p).ne', hx⟩
    have hvol_pos : 0 < volume Ω :=
      ENNReal.toReal_pos_iff.mp (volume_real_pos_of_isSmoothBoundedDomain hΩ hne) |>.1
    exact lt_of_lt_of_le hvol_pos (measure_mono hsub)
  linarith

/-- **Sharpness witness (`β = 0` non-uniqueness for `-Δ u = 0`)**: on the Euclidean unit ball
`ball 0 1 ⊆ ℝⁿ`, the homogeneous Neumann (`β = 0`) problem admits distinct classical
solutions (`0` and `1`). -/
theorem not_unique_linear_robin_of_beta_eq_zero :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsClassicalRobinSol (ball 0 1) 0 0 0 u₁ ∧
      IsClassicalRobinSol (ball 0 1) 0 0 0 u₂ ∧
      ¬ Set.EqOn u₁ u₂ (closure (ball 0 1)) := by
  have hconst : IsClassicalRobinSol (ball (0 : EuclideanSpace ℝ (Fin n)) 1) 0 0 0 (fun _ ↦ 1) := by
    have h0 := isClassicalRobinSol_const (ball (0 : EuclideanSpace ℝ (Fin n)) 1) 0 1
    simpa [Pi.zero_def] using h0
  refine ⟨fun _ ↦ 1, 0, hconst, isClassicalRobinSol_zero (ball 0 1) 0, fun heq ↦ ?_⟩
  have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    subset_closure (Metric.mem_ball_self zero_lt_one)
  have h01 := heq hmem
  simp at h01

end UniquenessAndSharpness
end TauCeti.PDE
