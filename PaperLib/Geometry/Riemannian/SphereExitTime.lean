/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.DomainPoisson
public import PaperLib.Geometry.Riemannian.SphereExitProfile
public import PaperLib.Geometry.Riemannian.SphereExitTime.Coordinates
public import PaperLib.Geometry.Riemannian.SphereMoments

import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Equatorial and Polar Exit Times and Measure Concentration on Round Spheres

Under standard Lean axioms, radial Poisson PDE hierarchy and spherical measure concentration on
the round unit
sphere `S^n ⊆ E` (`Module.finrank ℝ E = n + 1`, `1 ≤ n`), combining the 1D hierarchies from
`PaperLib.Geometry.Riemannian.SphereExitProfile` with the coordinate geometry and smooth
radial Laplacian from `PaperLib.Geometry.Riemannian.SphereExitTime.Coordinates`:

1. **Radial Poisson PDEs on `S^n`**: `sphereTubeExitTime δ n (k + 1) ∘ sphereEquatorialDist pN`
   and `sphereBallExitTime δ n (k + 1) ∘ spherePolarDist pN` solve `Δ W_{k+1} = -(k + 1) W_k`
   on `sphereEquatorialOpenTube pN δ` and `spherePolarOpenBall pN (π / 2 - δ)`, vanish on the
   frontiers, and assemble into `IsPoissonHierarchyOn` instances.
2. **Spherical measure concentration**: Gaussian upper bound `cos x ≤ exp (-x² / 2)` on
   `[0, π / 2]`, tail bound for `∫ cos^{n-1}`, and the Lévy-type tube concentration lower bound
   `(1 - 2 exp (-(n - 1) δ² / 2)) vol(S^n) ≤ vol(T_δ(S^{n-1}))` (both for
   `uniformSphereMeasure` and `TauCeti.riemannianVolume`).

## Main declarations

* `TauCeti.Manifold.laplaceBeltrami_sphereTubeExitTime`,
  `TauCeti.Manifold.sphereTubeExitTime_eq_zero_on_frontier`,
  `TauCeti.Manifold.isPoissonHierarchyOn_sphereTubeExitTime`,
  `TauCeti.Manifold.laplaceBeltrami_sphereBallExitTime`,
  `TauCeti.Manifold.sphereBallExitTime_eq_zero_on_frontier`,
  `TauCeti.Manifold.isPoissonHierarchyOn_sphereBallExitTime`.
* `TauCeti.Manifold.cos_le_exp_neg_sq_div_two`,
  `TauCeti.Manifold.integral_cos_pow_tail_le_exp_mul`,
  `TauCeti.Manifold.uniformSphereMeasure_sphereEquatorialTube_ge`,
  `TauCeti.Manifold.riemannianVolume_sphereEquatorialTube_ge`.
* `TauCeti.Manifold.sphereExitTime_circle_witness`,
  `TauCeti.Manifold.sphereExitTime_sphere_two_witness`.
-/

public section

open Filter Manifold MeasureTheory Metric Module Set Topology
open TauCeti TauCeti.Probability ProbabilityTheory
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold NNReal

noncomputable section

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Radial Poisson Hierarchy and Dirichlet Boundary Vanishing on `S^n` -/

section PoissonPDE

variable {n : ℕ}

private lemma inner_coe_sphere_mem_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (pN x : sphere (0 : E) 1) : ⟪(pN : E), (x : E)⟫_ℝ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (by
    simpa [mem_sphere_zero_iff_norm.mp pN.2, mem_sphere_zero_iff_norm.mp x.2] using
      abs_real_inner_le_norm (pN : E) (x : E))

private lemma sphere_contMDiff_height {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = n + 1)] (a : E) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) :=
  ((innerSL ℝ a).contDiff.contMDiff.comp (contMDiff_coe_sphere (E := E) (n := n))).of_le le_top

private lemma sin_mem_Ioo_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin s ∈ Ioo (-1 : ℝ) 1 := by
  have hs2 : Real.sin s ^ 2 < 1 := by
    linarith [Real.sin_sq_add_cos_sq s, sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hs)]
  exact abs_lt.mp (by rw [← sq_lt_one_iff_abs_lt_one]; exact hs2)

/-- On `S^n` (`1 ≤ n`), `U_{k+1}(x) = sphereTubeExitTime δ n (k + 1) (sphereEquatorialDist pN x)`
solves the Poisson equation `Δ U_{k+1} = -(k + 1) U_k` on `sphereEquatorialOpenTube pN δ`. -/
theorem laplaceBeltrami_sphereTubeExitTime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n)
    (pN : sphere (0 : E) 1) {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (k : ℕ) {x : sphere (0 : E) 1} (hx : x ∈ sphereEquatorialOpenTube pN δ) :
    laplaceBeltrami (𝓡 n)
        (fun y ↦ sphereTubeExitTime δ n (k + 1) (sphereEquatorialDist pN y)) x =
      -((k : ℝ) + 1) * sphereTubeExitTime δ n k (sphereEquatorialDist pN x) := by
  have hδabs : |Real.sin δ| < 1 :=
    abs_lt.mpr (sin_mem_Ioo_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδpi⟩)
  let P := sphereTubeProfile δ n (k + 1)
  have heq : (fun y : sphere (0 : E) 1 ↦
        sphereTubeExitTime δ n (k + 1) (sphereEquatorialDist pN y)) =ᶠ[𝓝 x]
      (fun y : sphere (0 : E) 1 ↦ P ⟪(pN : E), (y : E)⟫_ℝ) := by
    filter_upwards [(isOpen_sphereEquatorialOpenTube pN δ).mem_nhds hx] with y hy
    have hsm : sphereEquatorialDist pN y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, sphereEquatorialDist_nonneg pN y],
        (mem_sphereEquatorialOpenTube.mp hy).trans hδpi⟩
    have hy_in : ⟪(pN : E), (y : E)⟫_ℝ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by
      rw [← sin_sphereEquatorialDist pN y]
      exact (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hsm.1], hsm.2.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hsm.2).trans_eq Real.sin_pi_div_two)
    rw [← sphereTubeProfile_sin_eq hn (by linarith [Real.pi_pos, hδ0]) hδpi (k + 1) hsm,
      sin_sphereEquatorialDist, sphereTubeProfile_abs hδabs n (k + 1) hy_in]
  have hx_in : ⟪(pN : E), (x : E)⟫_ℝ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by
    rw [← sin_sphereEquatorialDist pN x]
    have hlt := (mem_sphereEquatorialOpenTube.mp hx).trans hδpi
    exact (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, sphereEquatorialDist_nonneg pN x],
      hlt.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt).trans_eq Real.sin_pi_div_two)
  have hP_c2 : ContDiffAt ℝ 2 P ⟪(pN : E), (x : E)⟫_ℝ :=
    (contDiffOn_sphereTubeProfile hδabs n (k + 1)).contDiffAt (isOpen_Ioo.mem_nhds hx_in)
  have hU_c2 : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2
      (P ∘ fun y : sphere (0 : E) 1 ↦ ⟪(pN : E), (y : E)⟫_ℝ) x :=
    hP_c2.contMDiffAt.comp x ((sphere_contMDiff_height (pN : E) x).of_le (by simp))
  rw [laplaceBeltrami_congr_of_eventuallyEq heq (hU_c2.congr_of_eventuallyEq heq) hU_c2,
    laplaceBeltrami_comp_inner_coe_sphere pN hP_c2, sphereTubeProfile_ode hδabs n k hx_in]
  have hx_sm : sphereEquatorialDist pN x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, sphereEquatorialDist_nonneg pN x],
      (mem_sphereEquatorialOpenTube.mp hx).trans hδpi⟩
  rw [← sphereTubeProfile_sin_eq hn (by linarith [Real.pi_pos, hδ0]) hδpi k hx_sm,
    sin_sphereEquatorialDist, sphereTubeProfile_abs hδabs n k hx_in]

/-- On the frontier of `sphereEquatorialOpenTube pN δ`, `U_{k+1}` vanishes. -/
theorem sphereTubeExitTime_eq_zero_on_frontier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (pN : sphere (0 : E) 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) {x : sphere (0 : E) 1}
    (hx : x ∈ frontier (sphereEquatorialOpenTube pN δ)) :
    sphereTubeExitTime δ n (k + 1) (sphereEquatorialDist pN x) = 0 := by
  rw [frontier_sphereEquatorialOpenTube pN hδ0 hδpi] at hx
  rw [show sphereEquatorialDist pN x = δ from hx, sphereTubeExitTime_at_endpoint]


/-- On `S^n` (`1 ≤ n`), `V_{k+1}(x) = sphereBallExitTime δ n (k + 1) (spherePolarDist pN x)`
solves `Δ V_{k+1} = -(k + 1) V_k` on `spherePolarOpenBall pN (π / 2 - δ)`. -/
theorem laplaceBeltrami_sphereBallExitTime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n)
    (pN : sphere (0 : E) 1) {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (k : ℕ) {x : sphere (0 : E) 1} (hx : x ∈ spherePolarOpenBall pN (Real.pi / 2 - δ)) :
    laplaceBeltrami (𝓡 n)
        (fun y ↦ sphereBallExitTime δ n (k + 1) (spherePolarDist pN y)) x =
      -((k : ℝ) + 1) * sphereBallExitTime δ n k (spherePolarDist pN x) := by
  have hδsin : -1 < Real.sin δ := by linarith [Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)]
  let Q := sphereBallProfile δ n (k + 1)
  have hmem_Ioc : ∀ {y : sphere (0 : E) 1}, y ∈ spherePolarOpenBall pN (Real.pi / 2 - δ) →
      ⟪(pN : E), (y : E)⟫_ℝ ∈ Ioc (-1 : ℝ) 1 := fun {y} hy ↦ by
    have hlt : Real.sin δ < ⟪(pN : E), (y : E)⟫_ℝ := by
      rw [← Real.cos_pi_div_two_sub]
      exact (mem_spherePolarOpenBall_iff_cos_lt (by linarith) (by linarith)).mp hy
    exact ⟨by linarith, (inner_coe_sphere_mem_Icc pN y).2⟩
  have heq : (fun y : sphere (0 : E) 1 ↦
        sphereBallExitTime δ n (k + 1) (spherePolarDist pN y)) =ᶠ[𝓝 x]
      (fun y : sphere (0 : E) 1 ↦ Q ⟪(pN : E), (y : E)⟫_ℝ) := by
    filter_upwards [(isOpen_spherePolarOpenBall pN (Real.pi / 2 - δ)).mem_nhds hx] with y hy
    have hypi : spherePolarDist pN y < Real.pi / 2 :=
      (mem_spherePolarOpenBall.mp hy).trans (by linarith)
    rw [← sphereBallProfile_cos_eq hn hδ0 hδpi (k + 1) (spherePolarDist_nonneg pN y) hypi,
      cos_spherePolarDist]
  have hx_in := hmem_Ioc hx
  have hQ_c2 : ContDiffAt ℝ 2 Q ⟪(pN : E), (x : E)⟫_ℝ :=
    (contDiffOn_sphereBallProfile hn hδsin (k + 1)).contDiffAt (isOpen_Ioi.mem_nhds hx_in.1)
  have hV_c2 : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2
      (Q ∘ fun y : sphere (0 : E) 1 ↦ ⟪(pN : E), (y : E)⟫_ℝ) x :=
    hQ_c2.contMDiffAt.comp x ((sphere_contMDiff_height (pN : E) x).of_le (by simp))
  rw [laplaceBeltrami_congr_of_eventuallyEq heq (hV_c2.congr_of_eventuallyEq heq) hV_c2,
    laplaceBeltrami_comp_inner_coe_sphere pN hQ_c2, sphereBallProfile_ode hn hδ0 hδpi k hx_in]
  have hxpi : spherePolarDist pN x < Real.pi / 2 :=
    (mem_spherePolarOpenBall.mp hx).trans (by linarith)
  rw [← sphereBallProfile_cos_eq hn hδ0 hδpi k (spherePolarDist_nonneg pN x) hxpi,
    cos_spherePolarDist]

/-- On the frontier of `spherePolarOpenBall pN (π / 2 - δ)`, `V_{k+1}` vanishes. -/
theorem sphereBallExitTime_eq_zero_on_frontier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (pN : sphere (0 : E) 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) {x : sphere (0 : E) 1}
    (hx : x ∈ frontier (spherePolarOpenBall pN (Real.pi / 2 - δ))) :
    sphereBallExitTime δ n (k + 1) (spherePolarDist pN x) = 0 := by
  rw [frontier_spherePolarOpenBall pN (by linarith) (by linarith)] at hx
  rw [show spherePolarDist pN x = Real.pi / 2 - δ from hx, sphereBallExitTime_at_endpoint]

/-- The equatorial exit-time functions `k ↦ sphereTubeExitTime δ n k ∘ sphereEquatorialDist pN`
form a Poisson hierarchy on `sphereEquatorialOpenTube pN δ`. -/
theorem isPoissonHierarchyOn_sphereTubeExitTime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n)
    (pN : sphere (0 : E) 1) {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    IsPoissonHierarchyOn (𝓡 n) (sphere (0 : E) 1) (sphereEquatorialOpenTube pN δ)
      (fun k x ↦ sphereTubeExitTime δ n k (sphereEquatorialDist pN x)) := by
  rw [isPoissonHierarchyOn_iff]
  refine ⟨fun _ _ ↦ sphereTubeExitTime_zero δ n _, fun k hk ↦ ?_⟩
  cases k with
  | zero => omega
  | succ m =>
    have hint := (isOpen_sphereEquatorialOpenTube pN δ).interior_eq
    have hδabs : |Real.sin δ| < 1 :=
      abs_lt.mpr (sin_mem_Ioo_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδpi⟩)
    refine ⟨?_, ?_, ?_, fun x hx ↦ sphereTubeExitTime_eq_zero_on_frontier pN hδ0 hδpi m hx⟩
    · rw [closure_sphereEquatorialOpenTube pN hδ0 hδpi]
      have hmem_Ioo : ∀ x ∈ sphereEquatorialTube pN δ, ⟪(pN : E), (x : E)⟫_ℝ ∈ Ioo (-1 : ℝ) 1 :=
        fun x hx ↦ abs_lt.mp (by
          rw [← sin_sphereEquatorialDist pN x]
          have hle : sphereEquatorialDist pN x < Real.pi / 2 :=
            (mem_sphereEquatorialTube.mp hx).trans_lt hδpi
          exact (Real.strictMonoOn_sin
            ⟨by linarith [Real.pi_pos, sphereEquatorialDist_nonneg pN x], hle.le⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ hle).trans_eq Real.sin_pi_div_two)
      refine ((contDiffOn_sphereTubeProfile hδabs n (m + 1)).continuousOn.comp
        ((continuous_const (y := (pN : E))).inner continuous_subtype_val).continuousOn
        hmem_Ioo).congr fun x hx ↦ ?_
      have hsm : sphereEquatorialDist pN x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, sphereEquatorialDist_nonneg pN x],
          (mem_sphereEquatorialTube.mp hx).trans_lt hδpi⟩
      change _ = sphereTubeProfile δ n (m + 1) ⟪(pN : E), (x : E)⟫_ℝ
      rw [← sphereTubeProfile_sin_eq hn (by linarith [Real.pi_pos, hδ0]) hδpi (m + 1) hsm,
        sin_sphereEquatorialDist pN x, sphereTubeProfile_abs hδabs n (m + 1) (hmem_Ioo x hx)]
    · rw [hint]; intro x hx
      have hsm : sphereEquatorialDist pN x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, sphereEquatorialDist_nonneg pN x],
          (mem_sphereEquatorialOpenTube.mp hx).trans hδpi⟩
      have hx_in : ⟪(pN : E), (x : E)⟫_ℝ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by
        rw [← sin_sphereEquatorialDist pN x]
        exact (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hsm.1], hsm.2.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hsm.2).trans_eq Real.sin_pi_div_two)
      have hP_c2 : ContDiffAt ℝ 2 (sphereTubeProfile δ n (m + 1)) ⟪(pN : E), (x : E)⟫_ℝ :=
        (contDiffOn_sphereTubeProfile hδabs n (m + 1)).contDiffAt (isOpen_Ioo.mem_nhds hx_in)
      have hU_c2 : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2
          (sphereTubeProfile δ n (m + 1) ∘ fun y : sphere (0 : E) 1 ↦ ⟪(pN : E), (y : E)⟫_ℝ) x :=
        hP_c2.contMDiffAt.comp x ((sphere_contMDiff_height (pN : E) x).of_le (by simp))
      have heq : (fun y : sphere (0 : E) 1 ↦
            sphereTubeExitTime δ n (m + 1) (sphereEquatorialDist pN y)) =ᶠ[𝓝 x]
          (sphereTubeProfile δ n (m + 1) ∘ fun y : sphere (0 : E) 1 ↦ ⟪(pN : E), (y : E)⟫_ℝ) := by
        filter_upwards [(isOpen_sphereEquatorialOpenTube pN δ).mem_nhds hx] with y hy
        have hysm : sphereEquatorialDist pN y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos, sphereEquatorialDist_nonneg pN y],
            (mem_sphereEquatorialOpenTube.mp hy).trans hδpi⟩
        have hy_in : ⟪(pN : E), (y : E)⟫_ℝ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by
          rw [← sin_sphereEquatorialDist pN y]
          exact (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hysm.1], hysm.2.le⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ hysm.2).trans_eq Real.sin_pi_div_two)
        change _ = sphereTubeProfile δ n (m + 1) ⟪(pN : E), (y : E)⟫_ℝ
        rw [← sphereTubeProfile_abs hδabs n (m + 1) hy_in, ← sin_sphereEquatorialDist pN y,
          sphereTubeProfile_sin_eq hn (by linarith [Real.pi_pos, hδ0]) hδpi (m + 1) hysm]
      exact (hU_c2.congr_of_eventuallyEq heq).contMDiffWithinAt
    · intro x hx; rw [hint] at hx
      rw [laplaceBeltrami_sphereTubeExitTime hn pN hδ0 hδpi m hx, Nat.add_sub_cancel]
      push_cast; ring

/-- The polar exit-time functions `k ↦ sphereBallExitTime δ n k ∘ spherePolarDist pN` form a
Poisson hierarchy on `spherePolarOpenBall pN (π / 2 - δ)`. -/
theorem isPoissonHierarchyOn_sphereBallExitTime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n)
    (pN : sphere (0 : E) 1) {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    IsPoissonHierarchyOn (𝓡 n) (sphere (0 : E) 1) (spherePolarOpenBall pN (Real.pi / 2 - δ))
      (fun k x ↦ sphereBallExitTime δ n k (spherePolarDist pN x)) := by
  rw [isPoissonHierarchyOn_iff]
  refine ⟨fun _ _ ↦ sphereBallExitTime_zero δ n _, fun k hk ↦ ?_⟩
  cases k with
  | zero => omega
  | succ m =>
    have hint := (isOpen_spherePolarOpenBall pN (Real.pi / 2 - δ)).interior_eq
    have hδsin : -1 < Real.sin δ := by linarith [Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)]
    refine ⟨?_, ?_, ?_, fun x hx ↦ sphereBallExitTime_eq_zero_on_frontier pN hδ0 hδpi m hx⟩
    · rw [closure_spherePolarOpenBall pN (by linarith) (by linarith)]
      refine ((contDiffOn_sphereBallProfile hn hδsin (m + 1)).continuousOn.comp
        ((continuous_const (y := (pN : E))).inner continuous_subtype_val).continuousOn
        fun x hx ↦ ?_).congr fun x hx ↦ ?_
      · have hge : Real.sin δ ≤ ⟪(pN : E), (x : E)⟫_ℝ := by
          rw [← Real.cos_pi_div_two_sub]
          exact (spherePolarDist_le_iff (by linarith) (by linarith)).mp hx
        exact lt_of_lt_of_le hδsin hge
      · have hxpi : spherePolarDist pN x < Real.pi / 2 :=
          (show spherePolarDist pN x ≤ _ from hx).trans_lt (by linarith)
        rw [← sphereBallProfile_cos_eq hn hδ0 hδpi (m + 1) (spherePolarDist_nonneg pN x) hxpi,
          cos_spherePolarDist]; rfl
    · rw [hint]; intro x hx
      have hlt : Real.sin δ < ⟪(pN : E), (x : E)⟫_ℝ := by
        rw [← Real.cos_pi_div_two_sub]
        exact (mem_spherePolarOpenBall_iff_cos_lt (by linarith) (by linarith)).mp hx
      have hQ_c2 : ContDiffAt ℝ 2 (sphereBallProfile δ n (m + 1)) ⟪(pN : E), (x : E)⟫_ℝ :=
        (contDiffOn_sphereBallProfile hn hδsin (m + 1)).contDiffAt
          (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hδsin hlt.le))
      have hV_c2 : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2
          (sphereBallProfile δ n (m + 1) ∘ fun y : sphere (0 : E) 1 ↦ ⟪(pN : E), (y : E)⟫_ℝ) x :=
        hQ_c2.contMDiffAt.comp x ((sphere_contMDiff_height (pN : E) x).of_le (by simp))
      have heq : (fun y : sphere (0 : E) 1 ↦
            sphereBallExitTime δ n (m + 1) (spherePolarDist pN y)) =ᶠ[𝓝 x]
          (sphereBallProfile δ n (m + 1) ∘ fun y : sphere (0 : E) 1 ↦ ⟪(pN : E), (y : E)⟫_ℝ) := by
        filter_upwards [(isOpen_spherePolarOpenBall pN (Real.pi / 2 - δ)).mem_nhds hx] with y hy
        have hypi : spherePolarDist pN y < Real.pi / 2 :=
          (mem_spherePolarOpenBall.mp hy).trans (by linarith)
        change _ = sphereBallProfile δ n (m + 1) ⟪(pN : E), (y : E)⟫_ℝ
        rw [← sphereBallProfile_cos_eq hn hδ0 hδpi (m + 1) (spherePolarDist_nonneg pN y) hypi,
          cos_spherePolarDist]
      exact (hV_c2.congr_of_eventuallyEq heq).contMDiffWithinAt
    · intro x hx; rw [hint] at hx
      rw [laplaceBeltrami_sphereBallExitTime hn pN hδ0 hδpi m hx, Nat.add_sub_cancel]
      push_cast; ring


end PoissonPDE

/-! ### Section 2: Spherical Measure Concentration -/

section MeasureConcentration

/-- Elementary Gaussian upper bound `cos x ≤ exp (-x ^ 2 / 2)` for `x ∈ [0, π / 2]`. -/
theorem cos_le_exp_neg_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-x ^ 2 / 2) := by
  let h : ℝ → ℝ := fun u ↦ Real.sin u - u * Real.cos u
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (u * Real.sin u) u := fun u ↦
    ((Real.hasDerivAt_sin u).fun_sub
      ((hasDerivAt_id u).fun_mul (Real.hasDerivAt_cos u))).congr_deriv (by dsimp; ring)
  have hh_mono : MonotoneOn h (Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      (fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hh_deriv u).deriv]
        exact mul_nonneg hu.1.le
          (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (hu.2.le.trans (by linarith [Real.pi_pos])))
  let g : ℝ → ℝ := fun u ↦ Real.cos u * Real.exp (u ^ 2 / 2)
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g ((u * Real.cos u - Real.sin u) * Real.exp (u ^ 2 / 2)) u := fun u ↦ by
    have hexp :
        HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) (u * Real.exp (u ^ 2 / 2)) u := by
      simpa using ((((hasDerivAt_id u).pow 2).div_const 2).exp).congr_deriv (by dsimp; ring)
    exact ((Real.hasDerivAt_cos u).mul hexp).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (Real.continuous_cos.mul (Real.continuous_exp.comp
        ((continuous_pow 2).div_const 2))).continuousOn
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hg_deriv u).deriv]
        have hh0 : 0 ≤ h u := by
          simpa [h] using hh_mono ⟨le_rfl, by positivity⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le
        exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [h] at hh0; linarith) (Real.exp_pos _).le
  have hg_le : g x ≤ g 0 := hg_anti ⟨le_rfl, by positivity⟩ ⟨hx0, hxpi⟩ hx0
  simp only [g, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, mul_one] at hg_le
  rw [neg_div, Real.exp_neg]
  exact ((le_inv_mul_iff₀ (Real.exp_pos (x ^ 2 / 2))).mpr
    (by simpa [mul_comm] using hg_le)).trans_eq (mul_one _)

/-- Tail upper bound for `∫ cos^{n - 1}`: for `1 ≤ n` and `δ ∈ (0, π / 2)`,
`∫ t in δ..(π / 2), (cos t) ^ (n - 1) ≤`
`exp (-(n - 1) δ² / 2) * ∫ t in 0..(π / 2), (cos t) ^ (n - 1)`. -/
theorem integral_cos_pow_tail_le_exp_mul {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) :
    ∫ t in δ..(Real.pi / 2), (Real.cos t) ^ (n - 1) ≤
      Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2) *
        ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.cos t) ^ (n - 1) := by
  have hshift : ∫ t in δ..(Real.pi / 2), (Real.cos t) ^ (n - 1) =
      ∫ u in (0 : ℝ)..(Real.pi / 2 - δ), (Real.cos (u + δ)) ^ (n - 1) := by
    simpa [zero_add, sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ (Real.cos t) ^ (n - 1)) δ
        (a := (0 : ℝ)) (b := Real.pi / 2 - δ)).symm
  have hcosδ_exp : (Real.cos δ) ^ (n - 1) ≤ Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2) := by
    have h1 := pow_le_pow_left₀
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδpi.le⟩)
      (cos_le_exp_neg_sq_div_two hδ0.le hδpi.le) (n - 1)
    rw [← Real.exp_nat_mul, Nat.cast_sub hn, Nat.cast_one] at h1
    simpa [show ((n : ℝ) - 1) * (-δ ^ 2 / 2) = -((n : ℝ) - 1) * δ ^ 2 / 2 by ring] using h1
  have hpt : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 2 - δ),
      (Real.cos (u + δ)) ^ (n - 1) ≤ Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2) *
        (Real.cos u) ^ (n - 1) := fun u hu ↦ by
    have hcu_nonneg : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hu.1], by linarith [hu.2, hδ0]⟩
    have hc_le : Real.cos (u + δ) ≤ Real.cos δ * Real.cos u := by
      rw [Real.cos_add, mul_comm (Real.cos u) (Real.cos δ)]
      linarith [mul_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [Real.pi_pos, hu.2, hδ0]))
        (Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by linarith [Real.pi_pos, hδpi]))]
    have hc_nonneg : 0 ≤ Real.cos (u + δ) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hu.1, hδ0], by linarith [hu.2]⟩
    calc (Real.cos (u + δ)) ^ (n - 1)
        ≤ (Real.cos δ * Real.cos u) ^ (n - 1) := pow_le_pow_left₀ hc_nonneg hc_le _
      _ = (Real.cos δ) ^ (n - 1) * (Real.cos u) ^ (n - 1) := mul_pow _ _ _
      _ ≤ Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2) * (Real.cos u) ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hcosδ_exp (pow_nonneg hcu_nonneg _)
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith : 0 ≤ Real.pi / 2 - δ)
    (((Real.continuous_cos.comp (continuous_id.add continuous_const)).pow _).intervalIntegrable
      _ _)
    ((continuous_const.mul (Real.continuous_cos.pow _)).intervalIntegrable _ _) hpt
  change ∫ u in (0 : ℝ)..(Real.pi / 2 - δ), (Real.cos (u + δ)) ^ (n - 1) ≤
    ∫ u in (0 : ℝ)..(Real.pi / 2 - δ),
      Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2) * (Real.cos u) ^ (n - 1) at hmono
  rw [← hshift, intervalIntegral.integral_const_mul] at hmono
  have hsplit : ∫ u in (0 : ℝ)..(Real.pi / 2 - δ), (Real.cos u) ^ (n - 1) ≤
      ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.cos u) ^ (n - 1) := by
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u) ^ (n - 1)) volume
        0 (Real.pi / 2 - δ) := (Real.continuous_cos.pow _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u) ^ (n - 1)) volume
        (Real.pi / 2 - δ) (Real.pi / 2) := (Real.continuous_cos.pow _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by linarith) fun u hu ↦
      pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu.1, hδpi], hu.2⟩) _)
  exact hmono.trans (mul_le_mul_of_nonneg_left hsplit (Real.exp_pos _).le)

private lemma integral_beta_eq_cos_pow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α)
    (hαpi : α ≤ Real.pi / 2) :
    ∫ t in (0 : ℝ)..((1 - Real.sin α) / 2),
        t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ ((n : ℝ) / 2 - 1) =
      (1 / 2 : ℝ) ^ (n - 1) * ∫ θ in α..(Real.pi / 2), (Real.cos θ) ^ (n - 1) := by
  let φ : ℝ → ℝ := fun θ ↦ (1 - Real.sin θ) / 2
  have hφ_deriv : ∀ θ ∈ Ioo (min α (Real.pi / 2)) (max α (Real.pi / 2)),
      HasDerivAt φ (-Real.cos θ / 2) θ := fun θ _ ↦ by
    simpa [φ] using ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_sin θ)).div_const 2
  have hφ_nonpos : ∀ θ ∈ Ioo (min α (Real.pi / 2)) (max α (Real.pi / 2)),
      -Real.cos θ / 2 ≤ 0 := fun θ hθ ↦ by
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hα0, min_eq_left hαpi ▸ hθ.1],
        (max_eq_right hαpi ▸ hθ.2).le⟩
    linarith
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    ((continuous_const.sub Real.continuous_sin).div_const 2).continuousOn hφ_deriv hφ_nonpos
    (g := fun t ↦ t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ ((n : ℝ) / 2 - 1))
  simp only [Function.comp_apply, Pi.sub_apply, Real.sin_pi_div_two, sub_self, zero_div] at hsub
  rw [intervalIntegral.integral_symm 0 ((1 - Real.sin α) / 2)] at hsub
  rw [← neg_eq_iff_eq_neg.mpr hsub, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 := ae_iff.mpr (by simp)
  filter_upwards [hne] with θ hθ_ne hθ
  rw [uIoc_of_le hαpi] at hθ
  have hθ' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hα0, hθ.1], lt_of_le_of_ne hθ.2 hθ_ne⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ'
  have h1m : 1 - (1 - Real.sin θ) / 2 = (1 + Real.sin θ) / 2 := by ring
  have hm_nonneg : 0 ≤ (1 - Real.sin θ) / 2 := by linarith [Real.sin_le_one θ]
  have hp_nonneg : 0 ≤ (1 + Real.sin θ) / 2 := by linarith [Real.neg_one_le_sin θ]
  have hprod :
      ((1 - Real.sin θ) / 2) * ((1 + Real.sin θ) / 2) = (Real.cos θ / 2) ^ (2 : ℕ) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [h1m, show -(((1 - Real.sin θ) / 2) ^ ((n : ℝ) / 2 - 1) *
      ((1 + Real.sin θ) / 2) ^ ((n : ℝ) / 2 - 1) * (-Real.cos θ / 2)) =
      (((1 - Real.sin θ) / 2) ^ ((n : ℝ) / 2 - 1) *
        ((1 + Real.sin θ) / 2) ^ ((n : ℝ) / 2 - 1)) * (Real.cos θ / 2) by ring,
    ← Real.mul_rpow hm_nonneg hp_nonneg, hprod,
    ← Real.rpow_natCast (Real.cos θ / 2) 2, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2 - 1) = (n : ℝ) - 2 by push_cast; ring]
  conv_lhs => arg 2; rw [← Real.rpow_one (Real.cos θ / 2)]
  rw [← Real.rpow_add (by positivity),
    show (n : ℝ) - 2 + 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one]; ring,
    Real.rpow_natCast, div_pow, one_div, inv_pow]; ring

/-- Uniform sphere measure concentration lower bound on `S^n ⊆ ℝ^{n + 1}`:
`1 - 2 exp (-(n - 1) δ² / 2) ≤ (uniformSphereMeasure _).real (sphereEquatorialTube pN δ)`. -/
theorem uniformSphereMeasure_sphereEquatorialTube_ge {n : ℕ} (hn : 1 ≤ n)
    (pN : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) :
    1 - 2 * Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2) ≤
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).real
        (sphereEquatorialTube pN δ) := by
  let V := EuclideanSpace ℝ (Fin (n + 1))
  let μ := uniformSphereMeasure V
  let f : sphere (0 : V) 1 → ℝ := fun u ↦ ⟪(pN : V), (u : V)⟫_ℝ
  have hf_meas : Measurable f := (continuous_const.inner continuous_subtype_val).measurable
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hsub : f ⁻¹' Ioc (-Real.sin δ) (Real.sin δ) ⊆ sphereEquatorialTube pN δ :=
    fun x hx ↦ (mem_sphereEquatorialTube_iff_abs_inner_le hδ0.le hδpi.le).mpr
      (abs_le.mpr ⟨hx.1.le, hx.2⟩)
  have hprob_le : (μ.map f).real (Ioc (-Real.sin δ) (Real.sin δ)) ≤
      μ.real (sphereEquatorialTube pN δ) := by
    rw [measureReal_def, Measure.map_apply hf_meas measurableSet_Ioc, ← measureReal_def]
    exact measureReal_mono hsub
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have hcdf_diff : (μ.map f).real (Ioc (-Real.sin δ) (Real.sin δ)) =
      cdf (μ.map f) (Real.sin δ) - cdf (μ.map f) (-Real.sin δ) := by
    rw [show Ioc (-Real.sin δ) (Real.sin δ) = Iic (Real.sin δ) \ Iic (-Real.sin δ) by
        ext; simp [and_comm],
      measureReal_sdiff (Iic_subset_Iic.mpr (by linarith : -Real.sin δ ≤ Real.sin δ))
        measurableSet_Iic (measure_ne_top _ _),
      cdf_eq_real, cdf_eq_real]
  have hfin : 2 ≤ Module.finrank ℝ V := by rw [finrank_euclideanSpace_fin]; omega
  have hpN_ne : (pN : V) ≠ 0 := fun h ↦ by
    have := mem_sphere_zero_iff_norm.mp pN.2; rw [h, norm_zero] at this; norm_num at this
  have hpN_norm : ‖(pN : V)‖ = 1 := mem_sphere_zero_iff_norm.mp pN.2
  have ha : 0 < (n : ℝ) / 2 := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; positivity
  have hdim_eq : ((Module.finrank ℝ V : ℝ) - 1) / 2 = (n : ℝ) / 2 := by
    rw [finrank_euclideanSpace_fin]; push_cast; ring
  have hcdf1 := cdf_map_inner_uniformSphereMeasure hfin hpN_ne (Real.sin δ)
  have hcdf2 := cdf_map_inner_uniformSphereMeasure hfin hpN_ne (-Real.sin δ)
  rw [hpN_norm, hdim_eq, mul_one] at hcdf1 hcdf2
  have hsym : regularizedIncompleteBeta ((n : ℝ) / 2) ((n : ℝ) / 2) ((Real.sin δ + 1) / 2) =
      1 - regularizedIncompleteBeta ((n : ℝ) / 2) ((n : ℝ) / 2) ((-Real.sin δ + 1) / 2) := by
    rw [regularizedIncompleteBeta_symm ha ha]; congr 2; ring
  have hmem_δ : (1 - Real.sin δ) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Real.sin_le_one δ], by linarith⟩
  have hmem_half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsym_half := regularizedIncompleteBeta_symm ha ha (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsym_half
  have hhalf_eq : regularizedIncompleteBeta ((n : ℝ) / 2) ((n : ℝ) / 2) (1 / 2) = 1 / 2 := by
    linarith
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha ha hmem_half] at hhalf_eq
  have hbeta_eq : beta ((n : ℝ) / 2) ((n : ℝ) / 2) =
      2 * ((1 / 2 : ℝ) ^ (n - 1) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ (n - 1)) := by
    rw [← integral_beta_eq_cos_pow hn le_rfl (by positivity), Real.sin_zero, sub_zero]
    have hb_pos : 0 < beta ((n : ℝ) / 2) ((n : ℝ) / 2) := beta_pos ha ha
    rw [div_eq_iff hb_pos.ne'] at hhalf_eq
    linarith
  have hI_pos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ (n - 1) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦
        pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩) _)
      (Real.continuous_cos.pow _).integrableOn_Ioc).mpr ?_
    refine lt_of_lt_of_le
      (by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]; exact Real.pi_div_two_pos)
      (measure_mono fun θ hθ ↦ ?_)
    exact ⟨pow_ne_zero _
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩).ne',
      hθ.1, hθ.2.le⟩
  have hreg_eq :
      2 * regularizedIncompleteBeta ((n : ℝ) / 2) ((n : ℝ) / 2) ((1 - Real.sin δ) / 2) =
        (∫ θ in δ..(Real.pi / 2), (Real.cos θ) ^ (n - 1)) /
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ (n - 1) := by
    rw [regularizedIncompleteBeta_def_of_mem_Icc ha ha hmem_δ,
      integral_beta_eq_cos_pow hn hδ0.le hδpi.le, hbeta_eq]
    have hpow_ne : (1 / 2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hpow_ne, hI_pos.ne']
  have htail_div : (∫ θ in δ..(Real.pi / 2), (Real.cos θ) ^ (n - 1)) /
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ (n - 1) ≤
      Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2) :=
    (div_le_iff₀ hI_pos).mpr (integral_cos_pow_tail_le_exp_mul hn hδ0 hδpi)
  have h1m : 1 - 2 * Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2) ≤
      1 - Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2) := by
    linarith [Real.exp_pos (-((n : ℝ) - 1) * δ ^ 2 / 2)]
  refine h1m.trans (le_trans ?_ hprob_le)
  rw [hcdf_diff, hcdf1, hcdf2, hsym,
    show (-Real.sin δ + 1) / 2 = (1 - Real.sin δ) / 2 by ring]
  linarith

/-- **Spherical measure concentration lower bound on `S^n ⊆ E`** (`1 ≤ n`,
`δ ∈ (0, π / 2)`):
`(1 - 2 exp (-(n - 1) δ² / 2)) * vol(S^n) ≤ vol(sphereEquatorialTube pN δ)`. -/
theorem riemannianVolume_sphereEquatorialTube_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [LindelofSpace (sphere (0 : E) 1)]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n) (pN : sphere (0 : E) 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    (1 - 2 * Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2)) *
        (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)).real Set.univ ≤
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)).real
        (sphereEquatorialTube pN δ) := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_eq_succ (Fact.out (p := Module.finrank ℝ E = n + 1))
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ E).reindex
      (finCongr (Fact.out (p := Module.finrank ℝ E = n + 1)))).repr
  let Φ := e.unitSphereRiemannianIsometry (n := n) (k := n)
  let pN' := Φ pN
  have hmp := Φ.measurePreserving_riemannianVolume
  have hΦm : Measurable (Φ : sphere (0 : E) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := Φ.continuous.measurable
  have hpre : Φ ⁻¹' sphereEquatorialTube pN' δ = sphereEquatorialTube pN δ := by
    ext x
    simp [mem_sphereEquatorialTube, sphereEquatorialDist_apply, pN', Φ, e.inner_map_map]
  have huniv : (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)).real Set.univ =
      (TauCeti.riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).real Set.univ := by
    rw [measureReal_def, measureReal_def, ← hmp.map_eq,
      Measure.map_apply hΦm MeasurableSet.univ, Set.preimage_univ]
  have htube : (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)).real
        (sphereEquatorialTube pN δ) =
      (TauCeti.riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).real (sphereEquatorialTube pN' δ) := by
    rw [← hpre, measureReal_def, measureReal_def, ← hmp.map_eq,
      Measure.map_apply hΦm (isClosed_sphereEquatorialTube pN' δ).measurableSet]
  rw [huniv, htube,
    PaperLib.Geometry.Riemannian.riemannianVolume_sphere_eq_smul_uniformSphereMeasure,
    measureReal_def, measureReal_def, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal riemannianTotalVolume_nonneg,
    measure_univ, ENNReal.toReal_one, mul_one, ← measureReal_def,
    mul_comm (1 - 2 * Real.exp (-((n : ℝ) - 1) * δ ^ 2 / 2)) _]
  exact mul_le_mul_of_nonneg_left (uniformSphereMeasure_sphereEquatorialTube_ge hn pN' hδ0 hδpi)
    riemannianTotalVolume_nonneg

end MeasureConcentration

/-! ### Section 3: Non-Vacuity and Domain-Boundary Witnesses -/

section Witnesses

/-- Non-vacuity and outside-domain witness on `S^1 ⊆ ℝ²` (`n = 1`): the equator point `(0, 1)`
lies in `sphereEquatorialOpenTube e₀ (π / 4)` with `sphereEquatorialDist = 0`, whereas
`e₀` itself lies outside `sphereEquatorialTube e₀ (π / 4)` and `-e₀` lies outside
`spherePolarOpenBall e₀ (π / 2)`. -/
theorem sphereExitTime_circle_witness :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let eqPt : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 1 (1 : ℝ), by simp⟩
    eqPt ∈ sphereEquatorialOpenTube e₀ (Real.pi / 4) ∧
      sphereEquatorialDist e₀ eqPt = 0 ∧
      e₀ ∉ sphereEquatorialTube e₀ (Real.pi / 4) ∧
      (-e₀) ∉ spherePolarOpenBall e₀ (Real.pi / 2) := by
  intro e₀ eqPt
  have hinner_eq :
      ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), (eqPt : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
    simp [e₀, eqPt, EuclideanSpace.inner_single_left]
  have hinner_self :
      ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), (e₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e₀.2, one_pow]
  have hinner_neg :
      ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), ((-e₀ : sphere _ 1) : _)⟫_ℝ = -1 := by
    change ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), -(e₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = -1
    rw [inner_neg_right, hinner_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_sphereEquatorialOpenTube, (sphereEquatorialDist_eq_zero_iff e₀ eqPt).mpr hinner_eq]
    exact div_pos Real.pi_pos (by norm_num)
  · exact (sphereEquatorialDist_eq_zero_iff e₀ eqPt).mpr hinner_eq
  · rw [mem_sphereEquatorialTube, sphereEquatorialDist_apply, hinner_self, abs_one,
      Real.arcsin_one, not_le]
    linarith [Real.pi_pos]
  · rw [mem_spherePolarOpenBall, spherePolarDist_apply, hinner_neg, Real.arccos_neg_one, not_lt]
    linarith [Real.pi_pos]

/-- Non-vacuity witness on `S^2 ⊆ ℝ³` (`n = 2`): at radius `δ = π / 4`, the sphere volume
concentration lower bound holds and the radial Poisson equation applies at the equator `eqPt`. -/
theorem sphereExitTime_sphere_two_witness :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let eqPt : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 1 (1 : ℝ), by simp⟩
    laplaceBeltrami (𝓡 2)
        (fun y ↦ sphereTubeExitTime (Real.pi / 4) 2 1 (sphereEquatorialDist e₀ y)) eqPt =
      -1 ∧
    (1 - 2 * Real.exp (-((2 : ℝ) - 1) * (Real.pi / 4) ^ 2 / 2)) *
        (TauCeti.riemannianVolume (𝓡 2)
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).real Set.univ ≤
      (TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).real
        (sphereEquatorialTube e₀ (Real.pi / 4)) := by
  intro e₀ eqPt
  have hinner_eq :
      ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (eqPt : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    simp [e₀, eqPt, EuclideanSpace.inner_single_left]
  have hmem : eqPt ∈ sphereEquatorialOpenTube e₀ (Real.pi / 4) := by
    rw [mem_sphereEquatorialOpenTube, (sphereEquatorialDist_eq_zero_iff e₀ eqPt).mpr hinner_eq]
    exact div_pos Real.pi_pos (by norm_num)
  refine ⟨?_, riemannianVolume_sphereEquatorialTube_ge (n := 2) (by omega) e₀
    (div_pos Real.pi_pos (by norm_num)) (by linarith [Real.pi_pos])⟩
  have hlap := laplaceBeltrami_sphereTubeExitTime (n := 2) (by omega) e₀ (δ := Real.pi / 4)
    (div_pos Real.pi_pos (by norm_num)) (by linarith [Real.pi_pos]) 0 hmem
  simpa using hlap

end Witnesses

end TauCeti.Manifold

end
