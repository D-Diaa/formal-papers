/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sChartPde
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.Topology.Instances.Matrix

/-!
# Twice-Differentiated Chart Monge–Ampère PDE

Establishes compact-ball `C⁴` derivative bounds for the boundary chart `c.Φ`, directional
derivatives of the chart Hessian, and the twice-differentiated flat-chart tangential
Monge–Ampère PDE identity (`tangential_mongeAmpere_twice_pde_identity`) together with its
explicit lower-order right-hand side (`tangentialTwiceRhsLow`).
-/

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_apply)
@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ## Section 1: Chart `C^4` bounds, matrix-inverse/cofactor derivatives, and PDE identity -/

section TwiceChartPde

private lemma hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {y v : E}
    (hf : HasFDerivAt f f' y) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • v)) (f' v) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hf0 : HasFDerivAt f f' (y + (0 : ℝ) • v) := by simpa using hf
  simpa only [Function.comp_def] using hf0.comp_hasDerivAt 0 hγ

private lemma eq_add_of_deriv_eq {lhs_extra L dt1 main dt2 dt3 dt4 : ℝ}
    (h : lhs_extra + L = (dt1 + main) + dt2 - dt3 + dt4) :
    L = main + (dt1 + dt2 - dt3 + dt4 - lhs_extra) := by
  linarith

private lemma norm_fderiv_two_eq_iterated {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (y : E) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ = ‖iteratedFDeriv ℝ 2 f y‖ := by
  rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := f),
    ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ f)),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0)]

private lemma norm_fderiv_three_eq_iterated {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (y : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ = ‖iteratedFDeriv ℝ 3 f y‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ (fderiv ℝ f))),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2)]

private lemma norm_fderiv_four_eq_iterated {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (y : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) y‖ = ‖iteratedFDeriv ℝ 4 f y‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f)))),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 3)]

/-- Compact-ball `C⁴` derivative bounds for `c.Φ` on `closedBall 0 r` (`r < c.R`). -/
theorem exists_chart_c4_bounds {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀) {r : ℝ} (hr_lt : r < c.R) :
    ∃ C2Φ C3Φ C4Φ : ℝ, 0 ≤ C2Φ ∧ 0 ≤ C3Φ ∧ 0 ≤ C4Φ ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ) := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r ⊆ ball 0 c.R :=
    closedBall_subset_ball hr_lt
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :=
    isCompact_closedBall 0 r
  have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 c.Φ) (ball 0 c.R) :=
    ContinuousOn.continuousOn_iteratedFDeriv c.contDiffOn_Φ isOpen_ball (by norm_num)
  have hc3 : ContinuousOn (iteratedFDeriv ℝ 3 c.Φ) (ball 0 c.R) :=
    ContinuousOn.continuousOn_iteratedFDeriv c.contDiffOn_Φ isOpen_ball (by norm_num)
  have hc4 : ContinuousOn (iteratedFDeriv ℝ 4 c.Φ) (ball 0 c.R) :=
    ContinuousOn.continuousOn_iteratedFDeriv c.contDiffOn_Φ isOpen_ball (by norm_num)
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc2.mono hsub)
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc3.mono hsub)
  obtain ⟨C4, hC4⟩ := hK.exists_bound_of_continuousOn (hc4.mono hsub)
  refine ⟨max C2 0, max C3 0, max C4 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [norm_fderiv_two_eq_iterated]
    exact (hC2 y hy).trans (le_max_left _ _)
  · rw [norm_fderiv_three_eq_iterated]
    exact (hC3 y hy).trans (le_max_left _ _)
  · rw [norm_fderiv_four_eq_iterated]
    exact (hC4 y hy).trans (le_max_left _ _)

/-- Directional derivative of `chartHessian (mongeAmpereHessian u) c.Φ` along direction `v`. -/
def chartHessianDir {m : ℕ}
    (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y v : EuclideanSpace ℝ (Fin (m + 1))) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    let ei : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single j 1
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (Φ y) (fderiv ℝ Φ y v)
      (fderiv ℝ Φ y ei) (fderiv ℝ Φ y ej) +
    fderiv ℝ (fderiv ℝ u) (Φ y) (fderiv ℝ (fderiv ℝ Φ) y v ei) (fderiv ℝ Φ y ej) +
    fderiv ℝ (fderiv ℝ u) (Φ y) (fderiv ℝ Φ y ei) (fderiv ℝ (fderiv ℝ Φ) y v ej)

theorem chartHessianDir_def {m : ℕ}
    (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y v : EuclideanSpace ℝ (Fin (m + 1))) (i j : Fin (m + 1)) :
    chartHessianDir u Φ y v i j =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (Φ y) (fderiv ℝ Φ y v)
        (fderiv ℝ Φ y (EuclideanSpace.single i 1)) (fderiv ℝ Φ y (EuclideanSpace.single j 1)) +
      fderiv ℝ (fderiv ℝ u) (Φ y) (fderiv ℝ (fderiv ℝ Φ) y v (EuclideanSpace.single i 1))
        (fderiv ℝ Φ y (EuclideanSpace.single j 1)) +
      fderiv ℝ (fderiv ℝ u) (Φ y) (fderiv ℝ Φ y (EuclideanSpace.single i 1))
        (fderiv ℝ (fderiv ℝ Φ) y v (EuclideanSpace.single j 1)) := rfl

@[simp]
theorem chartHessianDir_zero {m : ℕ}
    (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    chartHessianDir u Φ y 0 = 0 := by
  ext i j
  simp [chartHessianDir]

/-- `chartHessianDir u c.Φ y v` is symmetric on `halfBall 0 0 c.R`. -/
theorem chartHessianDir_isSymm {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (chartHessianDir u c.Φ y v).IsSymm := by
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hu2 : ContDiffAt ℝ 2 u (c.Φ y) := (hu.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hyΩ)
  have hu1_cd : ContDiffOn ℝ 2 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen (m := 2) hΩ_open (by norm_num)
  have hu2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1_cd.fderiv_of_isOpen (m := 1) hΩ_open (by norm_num)
  have hsym3 : ∀ a b,
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y) (fderiv ℝ c.Φ y v) a b =
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y) (fderiv ℝ c.Φ y v) b a := fun a b ↦ by
    have hev : (fun x ↦ fderiv ℝ (fderiv ℝ u) x a b) =ᶠ[𝓝 (c.Φ y)]
        fun x ↦ fderiv ℝ (fderiv ℝ u) x b a := by
      filter_upwards [hΩ_open.mem_nhds hyΩ] with x hx
      have hu2x : ContDiffAt ℝ 2 u x := (hu.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hx)
      exact hu2x.isSymmSndFDerivAt (by norm_num) a b
    have hfd :=
      ((hu2_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt one_ne_zero).hasFDerivAt
    have hd1 : HasFDerivAt (fun x ↦ fderiv ℝ (fderiv ℝ u) x a b)
        (((ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ _ a)).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y))) (c.Φ y) :=
      ((ContinuousLinearMap.apply ℝ ℝ b).comp
        (ContinuousLinearMap.apply ℝ _ a)).hasFDerivAt.comp (c.Φ y) hfd
    have hd2 : HasFDerivAt (fun x ↦ fderiv ℝ (fderiv ℝ u) x b a)
        (((ContinuousLinearMap.apply ℝ ℝ a).comp (ContinuousLinearMap.apply ℝ _ b)).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y))) (c.Φ y) :=
      ((ContinuousLinearMap.apply ℝ ℝ a).comp
        (ContinuousLinearMap.apply ℝ _ b)).hasFDerivAt.comp (c.Φ y) hfd
    have heq := hev.fderiv_eq (𝕜 := ℝ)
    rw [hd1.fderiv, hd2.fderiv] at heq
    simpa using DFunLike.congr_fun heq (fderiv ℝ c.Φ y v)
  have hsym2 : ∀ a b,
      fderiv ℝ (fderiv ℝ u) (c.Φ y) a b = fderiv ℝ (fderiv ℝ u) (c.Φ y) b a := fun a b ↦
    hu2.isSymmSndFDerivAt (by norm_num) a b
  ext i j
  dsimp only [Matrix.transpose_apply, chartHessianDir, Matrix.of_apply]
  rw [hsym3, hsym2 (fderiv ℝ (fderiv ℝ c.Φ) y v (EuclideanSpace.single j 1)),
    hsym2 (fderiv ℝ c.Φ y (EuclideanSpace.single j 1))]
  ring

/-- `HasDerivAt` for `chartHessian (mongeAmpereHessian u) c.Φ (y + t • v) i j` at `t = 0`. -/
theorem hasDerivAt_chartHessian_mongeAmpere {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (i j : Fin (m + 1)) :
    HasDerivAt
      (fun t : ℝ ↦ chartHessian (mongeAmpereHessian u) c.Φ (y + t • v) i j)
      (chartHessianDir u c.Φ y v i j) 0 := by
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hΦ3 : ContDiffOn ℝ 3 c.Φ (ball 0 c.R) := c.contDiffOn_Φ.of_le (by norm_num)
  have hΦ_fd : HasFDerivAt c.Φ (fderiv ℝ c.Φ y) y :=
    ((hΦ3.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt (by norm_num)).hasFDerivAt
  have hDΦ_cd : ContDiffOn ℝ 2 (fderiv ℝ c.Φ) (ball 0 c.R) :=
    hΦ3.fderiv_of_isOpen (m := 2) isOpen_ball (by norm_num)
  have hDΦ_fd : HasFDerivAt (fderiv ℝ c.Φ) (fderiv ℝ (fderiv ℝ c.Φ) y) y :=
    ((hDΦ_cd.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt two_ne_zero).hasFDerivAt
  have hD2u_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω :=
    (hu.fderiv_of_isOpen (m := 2) hΩ_open (by norm_num)).fderiv_of_isOpen (m := 1) hΩ_open
      (by norm_num)
  have hD2u_fd :
      HasFDerivAt (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y)) (c.Φ y) :=
    ((hD2u_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt one_ne_zero).hasFDerivAt
  have hd_D2u : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (c.Φ (y + t • v)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y) (fderiv ℝ c.Φ y v)) 0 :=
    hasDerivAt_comp_line (hD2u_fd.comp y hΦ_fd)
  let ei : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single j 1
  have hd_ei : HasDerivAt (fun t : ℝ ↦ fderiv ℝ c.Φ (y + t • v) ei)
      (fderiv ℝ (fderiv ℝ c.Φ) y v ei) 0 := by
    have hc := hasDerivAt_comp_line (v := v)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ei).hasFDerivAt.comp y
        hDΦ_fd)
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_ej : HasDerivAt (fun t : ℝ ↦ fderiv ℝ c.Φ (y + t • v) ej)
      (fderiv ℝ (fderiv ℝ c.Φ) y v ej) 0 := by
    have hc := hasDerivAt_comp_line (v := v)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ej).hasFDerivAt.comp y
        hDΦ_fd)
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd2 := (hd_D2u.clm_apply hd_ei).clm_apply hd_ej
  have heq : (fun t : ℝ ↦ chartHessian (mongeAmpereHessian u) c.Φ (y + t • v) i j) =
      fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (c.Φ (y + t • v))
        (fderiv ℝ c.Φ (y + t • v) ei) (fderiv ℝ c.Φ (y + t • v) ej) := by
    ext t
    have hmat : mongeAmpereHessian u = fun x ↦ Matrix.of fun a b ↦
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
      ext x a b; simp [mongeAmpereHessian_apply]
    rw [hmat, chartHessian_bilinear_eq]
  rw [heq]
  refine hd2.congr_deriv ?_
  simp only [zero_smul, add_zero, chartHessianDir, Matrix.of_apply, ei, ej, add_apply]

/-- Simplified version of `tangential_mongeAmpere_pde_identity` replacing the adjugate-determinant
factor with `(jacMat c.Φ y)⁻¹`. -/
theorem tangential_mongeAmpere_pde_identity_inv {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hφ : ContDiffOn ℝ 3 φ Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p : Fin (m + 1)) :
    let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
    let M : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      chartHessian (mongeAmpereHessian u) c.Φ
    let wp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun z ↦ fderiv ℝ (fun w ↦ u (c.Φ w) - φ (c.Φ w)) z ep
    let J' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) y ep (EuclideanSpace.single j 1) i
    ∑ q : Fin (m + 1), ∑ r : Fin (m + 1),
      (M y)⁻¹ q r * fderiv ℝ (fderiv ℝ wp) y (EuclideanSpace.single q 1)
        (EuclideanSpace.single r 1) =
    (g (c.Φ y))⁻¹ * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep) +
      2 * ((jacMat c.Φ y)⁻¹ * J').trace -
      ∑ q : Fin (m + 1), ∑ r : Fin (m + 1),
        (M y)⁻¹ q r * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) y
          (EuclideanSpace.single q 1) (EuclideanSpace.single r 1) +
      ∑ q : Fin (m + 1), ∑ r : Fin (m + 1),
        (M y)⁻¹ q r *
          (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
              (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)) +
            fderiv ℝ u (c.Φ y)
              (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
                (EuclideanSpace.single q 1) (EuclideanSpace.single r 1))) := by
  have hid := tangential_mongeAmpere_pde_identity hΩ_open c hu hφ hg hg_pos hdet hy p
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hdet_ne : (jacMat c.Φ y).det ≠ 0 := by
    rw [det_jacMat]
    exact abs_pos.1 (c.c₀_pos.trans_le (c.abs_det_fderiv_Φ_ge y hy_ball))
  have hadj : (jacMat c.Φ y).adjugate = (jacMat c.Φ y).det • (jacMat c.Φ y)⁻¹ :=
    adjugate_eq_det_smul_inv hdet_ne
  let J' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single p 1)
      (EuclideanSpace.single j 1) i
  have ht2 : 2 * ((fderiv ℝ c.Φ y).det)⁻¹ * ((jacMat c.Φ y).adjugate * J').trace =
      2 * ((jacMat c.Φ y)⁻¹ * J').trace := by
    rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, det_jacMat]
    have hne : (fderiv ℝ c.Φ y).det ≠ 0 :=
      abs_pos.1 (c.c₀_pos.trans_le (c.abs_det_fderiv_Φ_ge y hy_ball))
    field_simp [hne]
  dsimp only at hid ⊢
  rw [hid]
  exact congrArg (fun a ↦ _ + a - _ + _) ht2

/-- First term (`dt1`) in the twice-differentiated tangential Monge–Ampère PDE RHS. -/
def twiceDt1 {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) : ℝ :=
  let ep := EuclideanSpace.single p (1 : ℝ)
  let eq_ := EuclideanSpace.single q (1 : ℝ)
  (-(g (cΦ y))⁻¹ ^ 2 * fderiv ℝ g (cΦ y) (fderiv ℝ cΦ y eq_) *
      fderiv ℝ g (cΦ y) (fderiv ℝ cΦ y ep) +
    (g (cΦ y))⁻¹ * fderiv ℝ g (cΦ y) (fderiv ℝ (fderiv ℝ cΦ) y eq_ ep))

/-- Second term (`dt2`) in the twice-differentiated tangential Monge–Ampère PDE RHS. -/
def twiceDt2 {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) : ℝ :=
  let ep := EuclideanSpace.single p (1 : ℝ)
  let eq_ := EuclideanSpace.single q (1 : ℝ)
  let J := jacMat cΦ y
  let Jp : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ cΦ) y ep (EuclideanSpace.single j 1) i
  let Jq : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ cΦ) y eq_ (EuclideanSpace.single j 1) i
  let Jqp : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ)) y eq_ ep (EuclideanSpace.single j 1) i
  2 * ((-J⁻¹ * Jq * J⁻¹) * Jp + J⁻¹ * Jqp).trace

/-- Third term (`dt3`, boundary-data `φ` contribution) in the twice-differentiated PDE RHS. -/
def twiceDt3 {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) : ℝ :=
  let ep := EuclideanSpace.single p (1 : ℝ)
  let eq_ := EuclideanSpace.single q (1 : ℝ)
  let M := chartHessian (mongeAmpereHessian u) cΦ y
  let N' := -M⁻¹ * chartHessianDir u cΦ y eq_ * M⁻¹
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    N' i j * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ cΦ) z ep)) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    M⁻¹ i j * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ ∘ cΦ) w ep) z eq_)) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Fourth term (`dt4`, chart Jacobian/Hessian distortion of `u`) in the twice-differentiated
tangential PDE RHS. -/
def twiceDt4 {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) : ℝ :=
  let ep := EuclideanSpace.single p (1 : ℝ)
  let eq_ := EuclideanSpace.single q (1 : ℝ)
  let M := chartHessian (mongeAmpereHessian u) cΦ y
  let N' := -M⁻¹ * chartHessianDir u cΦ y eq_ * M⁻¹
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    N' i j *
      (fderiv ℝ (fderiv ℝ u) (cΦ y) (fderiv ℝ cΦ y ep)
          (fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ u (cΦ y)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ)) y ep
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) +
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    M⁻¹ i j *
      (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (cΦ y) (fderiv ℝ cΦ y eq_) (fderiv ℝ cΦ y ep)
          (fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ u) (cΦ y) (fderiv ℝ (fderiv ℝ cΦ) y eq_ ep)
          (fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ u) (cΦ y) (fderiv ℝ cΦ y ep)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ)) y eq_
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ u) (cΦ y) (fderiv ℝ cΦ y eq_)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ)) y ep
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ u (cΦ y)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ))) y eq_ ep
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))

/-- Commutator term (`lhs_extra`) from differentiating `M⁻¹` on `D² ∂_p ((u - φ) ∘ cΦ)`. -/
def twiceLhsExtra {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) : ℝ :=
  let ep := EuclideanSpace.single p (1 : ℝ)
  let eq_ := EuclideanSpace.single q (1 : ℝ)
  let M := chartHessian (mongeAmpereHessian u) cΦ y
  let N' := -M⁻¹ * chartHessianDir u cΦ y eq_ * M⁻¹
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    N' i j * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u (cΦ w) - φ (cΦ w)) z ep)) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Explicit right-hand side `rhs` (excluding the `D²g` leading term) for the twice-differentiated
tangential Monge–Ampère PDE in flat chart coordinates. -/
def tangentialTwiceRhsLow {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) : ℝ :=
  twiceDt1 cΦ g y p q + twiceDt2 cΦ y p q - twiceDt3 cΦ u φ y p q +
    twiceDt4 cΦ u y p q - twiceLhsExtra cΦ u φ y p q

theorem twiceDt1_def {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    twiceDt1 cΦ g y p q =
      (-(g (cΦ y))⁻¹ ^ 2 *
          fderiv ℝ g (cΦ y) (fderiv ℝ cΦ y (EuclideanSpace.single q 1)) *
          fderiv ℝ g (cΦ y) (fderiv ℝ cΦ y (EuclideanSpace.single p 1)) +
        (g (cΦ y))⁻¹ * fderiv ℝ g (cΦ y)
          (fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single q 1) (EuclideanSpace.single p 1))) :=
  rfl

theorem twiceDt2_def {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    twiceDt2 cΦ y p q =
      2 * ((-(jacMat cΦ y)⁻¹ *
          (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single q 1)
            (EuclideanSpace.single j 1) i) * (jacMat cΦ y)⁻¹) *
          (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single p 1)
            (EuclideanSpace.single j 1) i) +
        (jacMat cΦ y)⁻¹ *
          (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ)) y (EuclideanSpace.single q 1)
            (EuclideanSpace.single p 1) (EuclideanSpace.single j 1) i)).trace :=
  rfl

theorem twiceDt3_def {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    twiceDt3 cΦ u φ y p q =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (-(chartHessian (mongeAmpereHessian u) cΦ y)⁻¹ *
          chartHessianDir u cΦ y (EuclideanSpace.single q 1) *
          (chartHessian (mongeAmpereHessian u) cΦ y)⁻¹) i j *
          fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ cΦ) z (EuclideanSpace.single p 1))) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u) cΦ y)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ ∘ cΦ) w
            (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

theorem twiceDt4_def {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    twiceDt4 cΦ u y p q =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (-(chartHessian (mongeAmpereHessian u) cΦ y)⁻¹ *
          chartHessianDir u cΦ y (EuclideanSpace.single q 1) *
          (chartHessian (mongeAmpereHessian u) cΦ y)⁻¹) i j *
          (fderiv ℝ (fderiv ℝ u) (cΦ y) (fderiv ℝ cΦ y (EuclideanSpace.single p 1))
              (fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            fderiv ℝ u (cΦ y)
              (fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ)) y (EuclideanSpace.single p 1)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) +
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u) cΦ y)⁻¹ i j *
          (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (cΦ y) (fderiv ℝ cΦ y (EuclideanSpace.single q 1))
              (fderiv ℝ cΦ y (EuclideanSpace.single p 1))
              (fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            fderiv ℝ (fderiv ℝ u) (cΦ y)
              (fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single q 1) (EuclideanSpace.single p 1))
              (fderiv ℝ (fderiv ℝ cΦ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            fderiv ℝ (fderiv ℝ u) (cΦ y) (fderiv ℝ cΦ y (EuclideanSpace.single p 1))
              (fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ)) y (EuclideanSpace.single q 1)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            fderiv ℝ (fderiv ℝ u) (cΦ y) (fderiv ℝ cΦ y (EuclideanSpace.single q 1))
              (fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ)) y (EuclideanSpace.single p 1)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            fderiv ℝ u (cΦ y)
              (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ cΦ))) y (EuclideanSpace.single q 1)
                (EuclideanSpace.single p 1)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) :=
  rfl

theorem twiceLhsExtra_def {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    twiceLhsExtra cΦ u φ y p q =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (-(chartHessian (mongeAmpereHessian u) cΦ y)⁻¹ *
          chartHessianDir u cΦ y (EuclideanSpace.single q 1) *
          (chartHessian (mongeAmpereHessian u) cΦ y)⁻¹) i j *
          fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u (cΦ w) - φ (cΦ w)) z
            (EuclideanSpace.single p 1))) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

theorem tangentialTwiceRhsLow_def {m : ℕ}
    (cΦ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    tangentialTwiceRhsLow cΦ u φ g y p q =
      twiceDt1 cΦ g y p q + twiceDt2 cΦ y p q - twiceDt3 cΦ u φ y p q +
        twiceDt4 cΦ u y p q - twiceLhsExtra cΦ u φ y p q :=
  rfl

private lemma tangential_pde_t1_hasDerivAt {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : ContDiffOn ℝ 2 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p q : Fin (m + 1)) :
    HasDerivAt
      (fun t : ℝ ↦ (g (c.Φ (y + t • EuclideanSpace.single q 1)))⁻¹ *
        fderiv ℝ g (c.Φ (y + t • EuclideanSpace.single q 1))
          (fderiv ℝ c.Φ (y + t • EuclideanSpace.single q 1) (EuclideanSpace.single p 1)))
      (twiceDt1 c.Φ g y p q +
        (g (c.Φ y))⁻¹ * fderiv ℝ (fderiv ℝ g) (c.Φ y)
          (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
          (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))) 0 := by
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hg_y : 0 < g (c.Φ y) := hg_pos _ hyΩ
  have hΦ4 : ContDiffOn ℝ 4 c.Φ (ball 0 c.R) := c.contDiffOn_Φ.of_le (by norm_num)
  have hΦ_fd : HasFDerivAt c.Φ (fderiv ℝ c.Φ y) y :=
    ((hΦ4.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt (by norm_num)).hasFDerivAt
  have hDΦ_cd : ContDiffOn ℝ 2 (fderiv ℝ c.Φ) (ball 0 c.R) :=
    (hΦ4.fderiv_of_isOpen (m := 3) isOpen_ball (by norm_num)).of_le (by norm_num)
  have hDΦ_fd : HasFDerivAt (fderiv ℝ c.Φ) (fderiv ℝ (fderiv ℝ c.Φ) y) y :=
    ((hDΦ_cd.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt two_ne_zero).hasFDerivAt
  have hg_d : HasDerivAt (fun t : ℝ ↦ g (c.Φ (y + t • eq_)))
      (fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y eq_)) 0 :=
    hasDerivAt_comp_line
      (((hg.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt two_ne_zero).hasFDerivAt.comp y
        hΦ_fd)
  have hginv_d : HasDerivAt (fun t : ℝ ↦ (g (c.Φ (y + t • eq_)))⁻¹)
      (-(fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y eq_)) / (g (c.Φ y)) ^ 2) 0 := by
    have h0 : g (c.Φ (y + (0 : ℝ) • eq_)) ≠ 0 := by simpa using hg_y.ne'
    refine ((hasDerivAt_inv h0).comp 0 hg_d).congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring
  have hg1_cd : ContDiffOn ℝ 1 (fderiv ℝ g) Ω :=
    hg.fderiv_of_isOpen (m := 1) hΩ_open (by norm_num)
  have hDg_d : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (c.Φ (y + t • eq_)))
      (fderiv ℝ (fderiv ℝ g) (c.Φ y) (fderiv ℝ c.Φ y eq_)) 0 :=
    hasDerivAt_comp_line
      (((hg1_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt one_ne_zero).hasFDerivAt.comp y
        hΦ_fd)
  have hd_DΦ_ep : HasDerivAt (fun t : ℝ ↦ fderiv ℝ c.Φ (y + t • eq_) ep)
      (fderiv ℝ (fderiv ℝ c.Φ) y eq_ ep) 0 := by
    have hc := hasDerivAt_comp_line (v := eq_)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ep).hasFDerivAt.comp y
        hDΦ_fd)
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine (hginv_d.mul (hDg_d.clm_apply hd_DΦ_ep)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  dsimp only [twiceDt1, ep, eq_]
  ring

private lemma tangential_pde_t2_hasDerivAt {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p q : Fin (m + 1)) :
    HasDerivAt
      (fun t : ℝ ↦ 2 * ((jacMat c.Φ (y + t • EuclideanSpace.single q 1))⁻¹ *
        Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) (y + t • EuclideanSpace.single q 1)
          (EuclideanSpace.single p 1) (EuclideanSpace.single j 1) i).trace)
      (2 * ((-(jacMat c.Φ y)⁻¹ *
          (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)
            (EuclideanSpace.single j 1) i) * (jacMat c.Φ y)⁻¹) *
          (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single p 1)
            (EuclideanSpace.single j 1) i) +
        (jacMat c.Φ y)⁻¹ *
          (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single q 1)
            (EuclideanSpace.single p 1) (EuclideanSpace.single j 1) i)).trace) 0 := by
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  let Jfn : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    jacMat c.Φ
  let Jpfn : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun z ↦ Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) z ep (EuclideanSpace.single j 1) i
  let Jq : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) y eq_ (EuclideanSpace.single j 1) i
  let Jqp : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y eq_ ep (EuclideanSpace.single j 1) i
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hDΦ_cd : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) (ball 0 c.R) :=
    c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)
  have hD2Φ_cd : ContDiffOn ℝ 3 (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
    hDΦ_cd.fderiv_of_isOpen (m := 3) isOpen_ball (by norm_num)
  have hDΦ_fd : HasFDerivAt (fderiv ℝ c.Φ) (fderiv ℝ (fderiv ℝ c.Φ) y) y :=
    ((hDΦ_cd.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt (by norm_num)).hasFDerivAt
  have hD2Φ_fd :
      HasFDerivAt (fderiv ℝ (fderiv ℝ c.Φ)) (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y) y :=
    ((hD2Φ_cd.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt (by norm_num)).hasFDerivAt
  have hJ_det : (Jfn y).det ≠ 0 := by
    dsimp only [Jfn]
    rw [det_jacMat]
    exact abs_pos.1 (c.c₀_pos.trans_le (c.abs_det_fderiv_Φ_ge y hy_ball))
  have hJ_deriv : ∀ i j : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ Jfn (y + t • eq_) i j) (Jq i j) 0 := fun i j ↦ by
    let ej : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single j 1
    let ev := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ej)
    have hc := hasDerivAt_comp_line (v := eq_) (ev.hasFDerivAt.comp y hDΦ_fd)
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simpa [ev, ej, Jfn] using jacMat_apply c.Φ (y + t • eq_) i j
  have hJinv_deriv := hasDerivAt_matrix_inv_of_det_ne_zero
    (A := fun t ↦ Jfn (y + t • eq_)) (by simpa [Jfn] using hJ_det) (by simpa [Jfn] using hJ_deriv)
  have hJp_deriv : ∀ i j : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ Jpfn (y + t • eq_) i j) (Jqp i j) 0 := fun i j ↦ by
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let ej : E := EuclideanSpace.single j 1
    let ev1 : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ E ej)
    let ev2 : (E →L[ℝ] (E →L[ℝ] E)) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.apply ℝ (E →L[ℝ] E) ep
    let ev := ev1.comp ev2
    have hc := hasDerivAt_comp_line (v := eq_) (ev.hasFDerivAt.comp y hD2Φ_fd)
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have htr : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (Jfn (y + t • eq_))⁻¹ i j * Jpfn (y + t • eq_) j i)
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((-(Jfn y)⁻¹ * Jq * (Jfn y)⁻¹) i j * Jpfn y j i + (Jfn y)⁻¹ i j * Jqp j i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    simpa only [Pi.mul_def, zero_smul, add_zero] using (hJinv_deriv i j).mul (hJp_deriv j i)
  have hcongr1 : (fun t : ℝ ↦ 2 * ((Jfn (y + t • eq_))⁻¹ * Jpfn (y + t • eq_)).trace) =
      fun t ↦ 2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (Jfn (y + t • eq_))⁻¹ i j * Jpfn (y + t • eq_) j i := by
    ext t; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  change HasDerivAt (fun t : ℝ ↦ 2 * ((Jfn (y + t • eq_))⁻¹ * Jpfn (y + t • eq_)).trace)
    (2 * ((-(Jfn y)⁻¹ * Jq * (Jfn y)⁻¹) * Jpfn y + (Jfn y)⁻¹ * Jqp).trace) 0
  rw [hcongr1]
  refine (htr.const_mul 2).congr_deriv ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_add_distrib]

private lemma tangential_pde_t4_hasDerivAt {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 4 u Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p q i j : Fin (m + 1)) :
    let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
    let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
    HasDerivAt
      (fun t : ℝ ↦
        fderiv ℝ (fderiv ℝ u) (c.Φ (y + t • eq_)) (fderiv ℝ c.Φ (y + t • eq_) ep)
            (fderiv ℝ (fderiv ℝ c.Φ) (y + t • eq_)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          fderiv ℝ u (c.Φ (y + t • eq_))
            (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) (y + t • eq_) ep
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y) (fderiv ℝ c.Φ y eq_) (fderiv ℝ c.Φ y ep)
          (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ (fderiv ℝ c.Φ) y eq_ ep)
          (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y eq_
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y eq_)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ u (c.Φ y)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y eq_ ep
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) 0 := by
  intro ep eq_
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hΦ4 : ContDiffOn ℝ 4 c.Φ (ball 0 c.R) := c.contDiffOn_Φ.of_le (by norm_num)
  have hΦ_fd : HasFDerivAt c.Φ (fderiv ℝ c.Φ y) y :=
    ((hΦ4.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt (by norm_num)).hasFDerivAt
  have hDΦ_cd : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) (ball 0 c.R) :=
    c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)
  have hD2Φ_cd : ContDiffOn ℝ 3 (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
    hDΦ_cd.fderiv_of_isOpen (m := 3) isOpen_ball (by norm_num)
  have hD3Φ_cd : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) (ball 0 c.R) :=
    hD2Φ_cd.fderiv_of_isOpen (m := 2) isOpen_ball (by norm_num)
  have hDΦ_fd : HasFDerivAt (fderiv ℝ c.Φ) (fderiv ℝ (fderiv ℝ c.Φ) y) y :=
    ((hDΦ_cd.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt (by norm_num)).hasFDerivAt
  have hD2Φ_fd :
      HasFDerivAt (fderiv ℝ (fderiv ℝ c.Φ)) (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y) y :=
    ((hD2Φ_cd.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt (by norm_num)).hasFDerivAt
  have hD3Φ_fd :
      HasFDerivAt (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y) y :=
    ((hD3Φ_cd.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt (by norm_num)).hasFDerivAt
  have hu1_cd : ContDiffOn ℝ 3 (fderiv ℝ u) Ω :=
    hu.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)
  have hu2_cd : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1_cd.fderiv_of_isOpen (m := 2) hΩ_open (by norm_num)
  have hDu_fd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (c.Φ y)) (c.Φ y) :=
    ((hu1_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt (by norm_num)).hasFDerivAt
  have hD2u_fd :
      HasFDerivAt (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y)) (c.Φ y) :=
    ((hu2_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt (by norm_num)).hasFDerivAt
  have hd_Du : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (c.Φ (y + t • eq_)))
      (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y eq_)) 0 :=
    hasDerivAt_comp_line (hDu_fd.comp y hΦ_fd)
  have hd_D2u : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (c.Φ (y + t • eq_)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y) (fderiv ℝ c.Φ y eq_)) 0 :=
    hasDerivAt_comp_line (hD2u_fd.comp y hΦ_fd)
  have hd_DΦ_ep : HasDerivAt (fun t : ℝ ↦ fderiv ℝ c.Φ (y + t • eq_) ep)
      (fderiv ℝ (fderiv ℝ c.Φ) y eq_ ep) 0 := by
    have hc := hasDerivAt_comp_line (v := eq_)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ep).hasFDerivAt.comp y
        hDΦ_fd)
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let ei : E := EuclideanSpace.single i 1
  let ej : E := EuclideanSpace.single j 1
  have hd_D2Φ_ij : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ c.Φ) (y + t • eq_) ei ej)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y eq_ ei ej) 0 := by
    let ev : (E →L[ℝ] (E →L[ℝ] E)) →L[ℝ] E :=
      (ContinuousLinearMap.apply ℝ E ej).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) ei)
    have hc := hasDerivAt_comp_line (v := eq_) (ev.hasFDerivAt.comp y hD2Φ_fd)
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_D3Φ_pij :
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) (y + t • eq_) ep ei ej)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y eq_ ep ei ej) 0 := by
    let ev1 : (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] E))) →L[ℝ] E :=
      ((ContinuousLinearMap.apply ℝ E ej).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) ei)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] (E →L[ℝ] E)) ep)
    have hc := hasDerivAt_comp_line (v := eq_) (ev1.hasFDerivAt.comp y hD3Φ_fd)
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine (((hd_D2u.clm_apply hd_DΦ_ep).clm_apply hd_D2Φ_ij).add
    (hd_Du.clm_apply hd_D3Φ_pij)).congr_deriv ?_
  simp only [zero_smul, add_zero, ei, ej, add_apply]
  ring

private lemma tangential_pde_Minv_hasDerivAt {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (q : Fin (m + 1)) :
    ∀ i j : Fin (m + 1),
      HasDerivAt
        (fun t : ℝ ↦ (chartHessian (mongeAmpereHessian u) c.Φ
          (y + t • EuclideanSpace.single q 1))⁻¹ i j)
        ((-(chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ *
          chartHessianDir u c.Φ y (EuclideanSpace.single q 1) *
          (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹) i j) 0 := by
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  let A : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun t ↦ chartHessian (mongeAmpereHessian u) c.Φ (y + t • eq_)
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hA0 : A 0 = chartHessian (mongeAmpereHessian u) c.Φ y := by
    simp only [A, zero_smul, add_zero]
  have hA_det : (A 0).det ≠ 0 := by
    rw [hA0]
    have h := det_chartHessian (mongeAmpereHessian u) c.Φ y
    rw [det_mongeAmpereHessian, hdet _ hyΩ] at h
    have hdetΦ : (fderiv ℝ c.Φ y).det ≠ 0 :=
      abs_pos.1 (c.c₀_pos.trans_le (c.abs_det_fderiv_Φ_ge y hy_ball))
    rw [h]
    exact mul_ne_zero (pow_ne_zero 2 hdetΦ) (hg_pos _ hyΩ).ne'
  have hA_deriv : ∀ a b : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ A t a b) (chartHessianDir u c.Φ y eq_ a b) 0 :=
    fun a b ↦ hasDerivAt_chartHessian_mongeAmpere hΩ_open c hu hy eq_ a b
  have hinv := hasDerivAt_matrix_inv_of_det_ne_zero hA_det hA_deriv
  intro i j
  simpa only [A, hA0] using hinv i j

private lemma tangential_pde_t4_sum_hasDerivAt {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 4 u Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p q : Fin (m + 1)) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u) c.Φ
          (y + t • EuclideanSpace.single q 1))⁻¹ i j *
          (fderiv ℝ (fderiv ℝ u) (c.Φ (y + t • EuclideanSpace.single q 1))
              (fderiv ℝ c.Φ (y + t • EuclideanSpace.single q 1) (EuclideanSpace.single p 1))
              (fderiv ℝ (fderiv ℝ c.Φ) (y + t • EuclideanSpace.single q 1)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            fderiv ℝ u (c.Φ (y + t • EuclideanSpace.single q 1))
              (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) (y + t • EuclideanSpace.single q 1)
                (EuclideanSpace.single p 1)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))))
      (twiceDt4 c.Φ u y p q) 0 := by
  have hMinv := tangential_pde_Minv_hasDerivAt hΩ_open c (hu.of_le (by norm_num)) hg_pos hdet hy q
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hMinv i j).mul (tangential_pde_t4_hasDerivAt hΩ_open c hu hy p q i j)
  refine hs.congr_deriv ?_
  dsimp only [twiceDt4]
  simp only [zero_smul, add_zero, Finset.sum_add_distrib]

/-- **Twice-differentiated tangential Monge–Ampère PDE identity** in flat chart coordinates:
`∑ i j, (M y)⁻¹ i j * ∂_{i j} (∂_q ∂_p ((u - φ) ∘ c.Φ))(y) =`
`(g (c.Φ y))⁻¹ * D²g(c.Φ y)(DΦ y e_q)(DΦ y e_p) + tangentialTwiceRhsLow c.Φ u φ g y p q`. -/
theorem tangential_mongeAmpere_twice_pde_identity {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 4 u Ω) (hφ : ContDiffOn ℝ 4 φ Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p q : Fin (m + 1)) :
    let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
    let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      chartHessian (mongeAmpereHessian u) c.Φ y
    let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun a ↦ u (c.Φ a) - φ (c.Φ a)) w ep) z eq_
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      M⁻¹ i j * fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) =
    (g (c.Φ y))⁻¹ *
      fderiv ℝ (fderiv ℝ g) (c.Φ y) (fderiv ℝ c.Φ y eq_) (fderiv ℝ c.Φ y ep) +
    tangentialTwiceRhsLow c.Φ u φ g y p q := by
  intro ep eq_ M zpq
  have hopen : IsOpen (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) :=
    isOpen_halfBall 0 0 c.R
  have hmaps : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hΦ4 : ContDiffOn ℝ 4 c.Φ (halfBall 0 0 c.R) :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun w hw ↦ (mem_halfBall.1 hw).1
  have huΦ : ContDiffOn ℝ 4 (u ∘ c.Φ) (halfBall 0 0 c.R) := hu.comp hΦ4 hmaps
  have hφΦ : ContDiffOn ℝ 4 (φ ∘ c.Φ) (halfBall 0 0 c.R) := hφ.comp hΦ4 hmaps
  have hMinv := tangential_pde_Minv_hasDerivAt hΩ_open c (hu.of_le (by norm_num)) hg_pos hdet hy q
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • eq_) eq_ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eq_).const_add y
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • eq_ ∈ halfBall 0 0 c.R :=
    hγ.continuousAt.eventually_mem (hopen.mem_nhds (by simpa using hy))
  have hwp_cd : ContDiffOn ℝ 3
      (fun z ↦ fderiv ℝ (fun a ↦ u (c.Φ a) - φ (c.Φ a)) z ep) (halfBall 0 0 c.R) :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
      ((huΦ.sub hφΦ).fderiv_of_isOpen (m := 3) hopen (by norm_num))
  have hd_L : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (chartHessian (mongeAmpereHessian u) c.Φ (y + t • eq_))⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun a ↦ u (c.Φ a) - φ (c.Φ a)) z ep))
          (y + t • eq_) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (twiceLhsExtra c.Φ u φ y p q +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          M⁻¹ i j * fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) 0 := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hMinv i j).mul (hasDerivAt_snd_partial_eq_snd_partial_deriv hopen hwp_cd hy q i j)
    refine hs.congr_deriv ?_
    dsimp only [twiceLhsExtra, M, zpq, ep, eq_]
    simp only [zero_smul, add_zero, Finset.sum_add_distrib]
  have hφp_cd : ContDiffOn ℝ 3 (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep) (halfBall 0 0 c.R) :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
      (hφΦ.fderiv_of_isOpen (m := 3) hopen (by norm_num))
  have hd_t3 : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (chartHessian (mongeAmpereHessian u) c.Φ (y + t • eq_))⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) (y + t • eq_)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (twiceDt3 c.Φ u φ y p q) 0 := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hMinv i j).mul (hasDerivAt_snd_partial_eq_snd_partial_deriv hopen hφp_cd hy q i j)
    refine hs.congr_deriv ?_
    dsimp only [twiceDt3, ep, eq_]
    simp only [zero_smul, add_zero, Finset.sum_add_distrib]
  have hd_t1 := tangential_pde_t1_hasDerivAt hΩ_open c hg hg_pos hy p q
  have hd_t2 : HasDerivAt
      (fun t : ℝ ↦ 2 * ((jacMat c.Φ (y + t • eq_))⁻¹ *
        Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) (y + t • eq_) ep
          (EuclideanSpace.single j 1) i).trace)
      (twiceDt2 c.Φ y p q) 0 :=
    tangential_pde_t2_hasDerivAt c hy p q
  have hd_t4 := tangential_pde_t4_sum_hasDerivAt hΩ_open c hu hg_pos hdet hy p q
  have hd_R := ((hd_t1.add hd_t2).sub hd_t3).add hd_t4
  have hev : (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (chartHessian (mongeAmpereHessian u) c.Φ (y + t • eq_))⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun a ↦ u (c.Φ a) - φ (c.Φ a)) z ep))
          (y + t • eq_) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =ᶠ[𝓝 0]
      fun t : ℝ ↦
        ((g (c.Φ (y + t • eq_)))⁻¹ * fderiv ℝ g (c.Φ (y + t • eq_))
            (fderiv ℝ c.Φ (y + t • eq_) ep) +
          2 * ((jacMat c.Φ (y + t • eq_))⁻¹ *
            (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) (y + t • eq_) ep
              (EuclideanSpace.single j 1) i)).trace) -
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u) c.Φ (y + t • eq_))⁻¹ i j *
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) (y + t • eq_)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u) c.Φ (y + t • eq_))⁻¹ i j *
            (fderiv ℝ (fderiv ℝ u) (c.Φ (y + t • eq_)) (fderiv ℝ c.Φ (y + t • eq_) ep)
                (fderiv ℝ (fderiv ℝ c.Φ) (y + t • eq_)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
              fderiv ℝ u (c.Φ (y + t • eq_))
                (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) (y + t • eq_) ep
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) := by
    filter_upwards [hnhds] with t ht
    exact tangential_mongeAmpere_pde_identity_inv hΩ_open c (hu.of_le (by norm_num))
      (hφ.of_le (by norm_num)) (hg.of_le (by norm_num)) hg_pos hdet ht p
  have huniq := hd_L.unique (hd_R.congr_of_eventuallyEq hev)
  exact eq_add_of_deriv_eq huniq

end TwiceChartPde

end TauCeti.PDE

end
