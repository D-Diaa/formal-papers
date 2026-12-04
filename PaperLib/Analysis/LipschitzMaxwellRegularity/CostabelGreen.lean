/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelBoundaryReg
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.TietzeExtension

/-!
# Green's Function, Poisson Kernel, and Harmonic Measure on Smooth Star Domains

For a smooth star-shaped domain `D : SmoothStarDomain` in $\mathbb{R}^3$, this module constructs
the Dirichlet Green's function $G_D(x, y)$, its spatial gradient $\nabla_y G_D(x, y)$, the Poisson
kernel $k_x(Q) = -\langle \nabla_y G_D(x, Q), \nu(Q) \rangle$, and harmonic measure
$\omega_D^x = k_x \, d\sigma_D$.

It proves the maximum principle, $0 \le G_D(x, y) \le \Phi(y - x)$, near-pole lower bounds,
tangential vanishing of $\nabla_y G_D(x, \cdot)$ on $\partial D$, nonnegativity $k_x \ge 0$,
Green's second identity, Green's representation formula, $\int_{\partial D} k_x \, d\sigma_D = 1$,
and Poisson reproduction of continuous harmonic functions.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ContDiff Laplacian NNReal ENNReal Convolution

namespace MeasureTheory

public section

section GreenHelpers

/-- Positivity of `D.rMax`. -/
lemma SmoothStarDomain.hrMax_pos (D : SmoothStarDomain) : 0 < D.rMax :=
  D.hrMin_pos.trans_le D.hrMin_le_rMax

/-- Pointwise divergence is local. -/
lemma fderivDivergence_eq_of_eventuallyEq {F G : Euclid3 → Euclid3} {x : Euclid3}
    (h : F =ᶠ[𝓝 x] G) : fderivDivergence F x = fderivDivergence G x := by
  simp only [fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun z ↦ F z j) =ᶠ[𝓝 x] fun z ↦ G z j :=
    h.mono fun z hz ↦ congrArg (fun a : Euclid3 ↦ a j) hz
  rw [hj.fderiv_eq]

/-- Pointwise divergence of an eventually-zero field vanishes. -/
lemma fderivDivergence_eq_zero_of_eventuallyEq_zero {F : Euclid3 → Euclid3} {x : Euclid3}
    (h : F =ᶠ[𝓝 x] fun _ ↦ (0 : Euclid3)) : fderivDivergence F x = 0 := by
  rw [fderivDivergence_eq_of_eventuallyEq h]
  simp [fderivDivergence_apply]

/-- Pointwise divergence of the sum of two differentiable vector fields on `ℝ³`. -/
lemma fderivDivergence_add_at {F G : Euclid3 → Euclid3} {x : Euclid3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y + G y) x = fderivDivergence F x + fderivDivergence G x := by
  have hterm : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ F y j + G y j) x (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j (1 : ℝ)) +
          fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hF
    have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hG
    rw [(hFj.hasFDerivAt.fun_add hGj.hasFDerivAt).fderiv, add_apply]
  simp only [fderivDivergence_apply, PiLp.add_apply, hterm, Finset.sum_add_distrib]

/-- Pointwise divergence of the difference of two differentiable vector fields on `ℝ³`. -/
lemma fderivDivergence_sub_at {F G : Euclid3 → Euclid3} {x : Euclid3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  have hterm : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ F y j - G y j) x (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j (1 : ℝ)) -
          fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hF
    have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hG
    rw [(hFj.hasFDerivAt.fun_sub hGj.hasFDerivAt).fderiv, sub_apply]
  simp only [fderivDivergence_apply, PiLp.sub_apply, hterm, Finset.sum_sub_distrib]

/-- Away from its pole `x`, the 3D Newtonian kernel `y ↦ Φ(y - x)` is `C^∞`. -/
lemma contDiffAt_newtonianKernel3_sub {x y : Euclid3} (hyx : y ≠ x) :
    ContDiffAt ℝ ∞ (fun z ↦ TauCeti.newtonianKernel 3 (z - x)) y := by
  have heq : (fun z ↦ TauCeti.newtonianKernel 3 (z - x)) =
      fun z ↦ (4 * Real.pi * ‖z - x‖)⁻¹ := by
    ext z; exact TauCeti.newtonianKernel_three (z - x)
  rw [heq]
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hyx
  have hnorm : ContDiffAt ℝ ∞ (fun z : Euclid3 ↦ ‖z - x‖) y :=
    (contDiffAt_norm ℝ hsub).comp y (contDiffAt_id.sub contDiffAt_const)
  have hden : (4 * Real.pi * ‖y - x‖) ≠ 0 := by
    positivity [Real.pi_pos, norm_pos_iff.mpr hsub]
  exact (contDiffAt_const.mul hnorm).inv hden

/-- `gradReal` of an eventually-zero scalar function vanishes. -/
lemma gradReal_eq_zero_of_eventuallyEq_zero {u : Euclid3 → ℝ} {y : Euclid3}
    (h : u =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ)) : gradReal u y = 0 := by
  ext j; simp [gradReal_apply, partialDerivReal_apply, h.fderiv_eq]

/-- `gradReal` of a difference of differentiable functions. -/
lemma gradReal_sub_at {u v : Euclid3 → ℝ} {y : Euclid3}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    gradReal (fun z ↦ u z - v z) y = gradReal u y - gradReal v y := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_sub_left, inner_gradReal_eq_fderiv, inner_gradReal_eq_fderiv, inner_gradReal_eq_fderiv,
    (hu.hasFDerivAt.fun_sub hv.hasFDerivAt).fderiv, sub_apply]

/-- `gradReal` of a product of differentiable scalar functions. -/
lemma gradReal_mul_at {u v : Euclid3 → ℝ} {y : Euclid3}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    gradReal (fun z ↦ u z * v z) y = v y • gradReal u y + u y • gradReal v y := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
    inner_gradReal_eq_fderiv, inner_gradReal_eq_fderiv, inner_gradReal_eq_fderiv,
    (hu.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `fderivDivergence (gradReal u) y = Δ u y` for `C²` functions at `y`. -/
lemma fderivDivergence_gradReal_eq_laplacian {u : Euclid3 → ℝ} {y : Euclid3}
    (hu : ContDiffAt ℝ 2 u y) : fderivDivergence (gradReal u) y = Δ u y := by
  rw [fderivDivergence_eq_divReal, divReal_gradReal_eq_laplacian hu]

/-- Pointwise Laplacian of a product `u * v` for `C²` functions at `y`. -/
lemma laplacian_mul_at {u v : Euclid3 → ℝ} {y : Euclid3}
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) :
    Δ (fun z ↦ u z * v z) y =
      v y * Δ u y + 2 * ⟪gradReal u y, gradReal v y⟫_ℝ + u y * Δ v y := by
  have huv_cd : ContDiffAt ℝ 2 (fun z ↦ u z * v z) y := hu.mul hv
  have hgu : ContDiffAt ℝ 1 (gradReal u) y := by
    obtain ⟨U, hU_nhd, hU⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hyV⟩ := _root_.mem_nhds_iff.mp hU_nhd
    exact (contDiffOn_gradReal hVo (hU.mono hVU) (by norm_num)).contDiffAt (hVo.mem_nhds hyV)
  have hgv : ContDiffAt ℝ 1 (gradReal v) y := by
    obtain ⟨U, hU_nhd, hU⟩ := hv.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hyV⟩ := _root_.mem_nhds_iff.mp hU_nhd
    exact (contDiffOn_gradReal hVo (hU.mono hVU) (by norm_num)).contDiffAt (hVo.mem_nhds hyV)
  have hgrad_ev : gradReal (fun z ↦ u z * v z) =ᶠ[𝓝 y]
      fun z ↦ v z • gradReal u z + u z • gradReal v z := by
    filter_upwards [(hu.eventually (by simp)).and (hv.eventually (by simp))] with z ⟨huz, hvz⟩
    exact gradReal_mul_at (huz.differentiableAt (by norm_num)) (hvz.differentiableAt (by norm_num))
  rw [← fderivDivergence_gradReal_eq_laplacian huv_cd,
    fderivDivergence_eq_of_eventuallyEq hgrad_ev,
    fderivDivergence_add_at
      ((hv.differentiableAt (by norm_num)).fun_smul (hgu.differentiableAt one_ne_zero))
      ((hu.differentiableAt (by norm_num)).fun_smul (hgv.differentiableAt one_ne_zero)),
    fderivDivergence_smul_at (hv.differentiableAt (by norm_num)) (hgu.differentiableAt one_ne_zero),
    fderivDivergence_smul_at (hu.differentiableAt (by norm_num)) (hgv.differentiableAt one_ne_zero),
    fderivDivergence_gradReal_eq_laplacian hu, fderivDivergence_gradReal_eq_laplacian hv,
    real_inner_comm (gradReal v y) (gradReal u y)]
  ring

/-- Existence of the smooth harmonic corrector `(h_x, H_x)` for the Green's function pole `x`. -/
private lemma exists_greenCorrector_pair (D : SmoothStarDomain) (x : Euclid3) :
    ∃ p : (Euclid3 → ℝ) × (Euclid3 → Euclid3),
      x ∈ D.openSet →
        HarmonicOnNhd p.1 D.openSet ∧
        ContinuousOn p.1 (closure D.openSet) ∧
        (∀ Q ∈ frontier D.openSet, p.1 Q = TauCeti.newtonianKernel 3 (Q - x)) ∧
        ContinuousOn p.2 (closure D.openSet) ∧
        EqOn (gradReal p.1) p.2 D.openSet := by
  by_cases hx : x ∈ D.openSet
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp D.isOpen_openSet x hx
    let χ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let g : Euclid3 → ℝ := fun y ↦ (1 - χ y) * TauCeti.newtonianKernel 3 (y - x)
    have hg_cd : ContDiff ℝ ∞ g := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ ball x (r / 4)
      · have hev : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz
          have hχ1 : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
          simp only [g, hχ1, sub_self, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hyx : y ≠ x := fun h ↦ hy (h ▸ mem_ball_self (by positivity))
        exact (contDiffAt_const.sub χ.contDiff.contDiffAt).mul (contDiffAt_newtonianKernel3_sub hyx)
    obtain ⟨u, G, hu_h, hu_c, hu_fr, hG_c, hG_eq⟩ :=
      PaperLib.Analysis.PDE.exists_harmonic_grad_continuousOn_closure_smoothStarDomain D hg_cd
    refine ⟨(u, G), fun _ ↦ ⟨hu_h, hu_c, fun Q hQ ↦ ?_, hG_c, hG_eq⟩⟩
    dsimp only
    rw [hu_fr hQ]
    have hQnot : Q ∉ ball x (r / 2) := fun hQb ↦
      (D.isOpen_openSet.frontier_eq ▸ hQ).2 (hball (ball_subset_ball (by linarith) hQb))
    have hχ0 : χ Q = 0 := χ.zero_of_le_dist (not_lt.mp (by simpa [mem_ball] using hQnot))
    simp only [g, hχ0, sub_zero, one_mul]
  · exact ⟨(0, 0), fun h ↦ absurd h hx⟩

end GreenHelpers

/-! ### Section 1: Maximum Principle and Uniqueness on `SmoothStarDomain` -/

/-- Comparison principle for harmonic functions on a `SmoothStarDomain`. -/
theorem SmoothStarDomain.harmonic_le_of_le_frontier (D : SmoothStarDomain) {u v : Euclid3 → ℝ}
    (hu : HarmonicOnNhd u D.openSet) (huc : ContinuousOn u (closure D.openSet))
    (hv : HarmonicOnNhd v D.openSet) (hvc : ContinuousOn v (closure D.openSet))
    (hle : ∀ Q ∈ frontier D.openSet, u Q ≤ v Q) :
    ∀ x ∈ closure D.openSet, u x ≤ v x :=
  hu.subharmonicOn.le_of_le_frontier D.isOpen_openSet D.isBounded_openSet huc hv hvc hle

/-- Uniqueness for the classical Dirichlet problem on a `SmoothStarDomain`. -/
theorem SmoothStarDomain.harmonic_eqOn_closure_of_eqOn_frontier (D : SmoothStarDomain)
    {u v : Euclid3 → ℝ}
    (hu : HarmonicOnNhd u D.openSet) (huc : ContinuousOn u (closure D.openSet))
    (hv : HarmonicOnNhd v D.openSet) (hvc : ContinuousOn v (closure D.openSet))
    (heq : EqOn u v (frontier D.openSet)) : EqOn u v (closure D.openSet) := fun x hx ↦
  le_antisymm
    (D.harmonic_le_of_le_frontier hu huc hv hvc (fun _ hQ ↦ (heq hQ).le) x hx)
    (D.harmonic_le_of_le_frontier hv hvc hu huc (fun _ hQ ↦ (heq hQ).ge) x hx)

/-- Maximum modulus bound for harmonic functions on a `SmoothStarDomain`. -/
theorem SmoothStarDomain.harmonic_abs_le_of_frontier (D : SmoothStarDomain) {u : Euclid3 → ℝ}
    {M : ℝ} (hu : HarmonicOnNhd u D.openSet) (huc : ContinuousOn u (closure D.openSet))
    (hM : ∀ Q ∈ frontier D.openSet, |u Q| ≤ M) :
    ∀ x ∈ closure D.openSet, |u x| ≤ M := fun x hx ↦ by
  have h1 := D.harmonic_le_of_le_frontier hu huc (fun _ _ ↦ harmonicAt_const M) continuousOn_const
    (fun Q hQ ↦ (le_abs_self _).trans (hM Q hQ)) x hx
  have h2 := D.harmonic_le_of_le_frontier (fun _ _ ↦ harmonicAt_const (-M)) continuousOn_const
    hu huc (fun Q hQ ↦ neg_le_of_abs_le (hM Q hQ)) x hx
  exact abs_le.mpr ⟨h2, h1⟩

/-! ### Section 2: Green's Function, Poisson Kernel, and Harmonic Measure -/

/-- The harmonic corrector `h_x` solving `Δ h_x = 0` in `D` with `h_x = Φ(· - x)` on `∂D`. -/
def SmoothStarDomain.greenCorrector (D : SmoothStarDomain) (x : Euclid3) : Euclid3 → ℝ :=
  (exists_greenCorrector_pair D x).choose.1

/-- Continuous boundary extension of `∇ h_x` on `closure D.openSet`. -/
def SmoothStarDomain.greenCorrectorGrad (D : SmoothStarDomain) (x : Euclid3) : Euclid3 → Euclid3 :=
  (exists_greenCorrector_pair D x).choose.2

/-- Dirichlet Green's function `G_D(x, y) = Φ(y - x) - h_x(y)` on a `SmoothStarDomain`. -/
def SmoothStarDomain.green (D : SmoothStarDomain) (x y : Euclid3) : ℝ :=
  TauCeti.newtonianKernel 3 (y - x) - D.greenCorrector x y

@[simp]
lemma SmoothStarDomain.green_def (D : SmoothStarDomain) (x y : Euclid3) :
    D.green x y = TauCeti.newtonianKernel 3 (y - x) - D.greenCorrector x y := by rfl

/-- Spatial gradient `∇_y G_D(x, y)` extended continuously up to `∂D`. -/
def SmoothStarDomain.greenGrad (D : SmoothStarDomain) (x y : Euclid3) : Euclid3 :=
  gradReal (fun z ↦ TauCeti.newtonianKernel 3 (z - x)) y - D.greenCorrectorGrad x y

@[simp]
lemma SmoothStarDomain.greenGrad_def (D : SmoothStarDomain) (x y : Euclid3) :
    D.greenGrad x y =
      gradReal (fun z ↦ TauCeti.newtonianKernel 3 (z - x)) y - D.greenCorrectorGrad x y := by rfl

/-- Poisson kernel `k_x(Q) = -⟪∇_y G_D(x, Q), ν(Q)⟫` on `∂D`. -/
def SmoothStarDomain.poissonKernel (D : SmoothStarDomain) (x Q : Euclid3) : ℝ :=
  -⟪D.greenGrad x Q, D.outwardNormal Q⟫_ℝ

@[simp]
lemma SmoothStarDomain.poissonKernel_def (D : SmoothStarDomain) (x Q : Euclid3) :
    D.poissonKernel x Q = -⟪D.greenGrad x Q, D.outwardNormal Q⟫_ℝ := by rfl

/-- Harmonic measure `ω_D^x = k_x dσ_D` at pole `x ∈ D`. -/
def SmoothStarDomain.harmonicMeasure (D : SmoothStarDomain) (x : Euclid3) : Measure Euclid3 :=
  D.surfaceMeasure.withDensity (fun Q ↦ ENNReal.ofReal (D.poissonKernel x Q))

@[simp]
lemma SmoothStarDomain.harmonicMeasure_def (D : SmoothStarDomain) (x : Euclid3) :
    D.harmonicMeasure x =
      D.surfaceMeasure.withDensity (fun Q ↦ ENNReal.ofReal (D.poissonKernel x Q)) := by rfl

lemma SmoothStarDomain.greenCorrector_harmonicOnNhd (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : HarmonicOnNhd (D.greenCorrector x) D.openSet :=
  ((exists_greenCorrector_pair D x).choose_spec hx).1

lemma SmoothStarDomain.greenCorrector_continuousOn (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : ContinuousOn (D.greenCorrector x) (closure D.openSet) :=
  ((exists_greenCorrector_pair D x).choose_spec hx).2.1

lemma SmoothStarDomain.greenCorrector_eq_frontier (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {Q : Euclid3} (hQ : Q ∈ frontier D.openSet) :
    D.greenCorrector x Q = TauCeti.newtonianKernel 3 (Q - x) :=
  ((exists_greenCorrector_pair D x).choose_spec hx).2.2.1 Q hQ

lemma SmoothStarDomain.greenCorrectorGrad_continuousOn (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : ContinuousOn (D.greenCorrectorGrad x) (closure D.openSet) :=
  ((exists_greenCorrector_pair D x).choose_spec hx).2.2.2.1

lemma SmoothStarDomain.gradReal_greenCorrector_eqOn (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) :
    EqOn (gradReal (D.greenCorrector x)) (D.greenCorrectorGrad x) D.openSet :=
  ((exists_greenCorrector_pair D x).choose_spec hx).2.2.2.2

lemma SmoothStarDomain.green_harmonicOnNhd (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : HarmonicOnNhd (D.green x) (D.openSet \ {x}) := fun y hy ↦ by
  have h1 : HarmonicAt (fun z ↦ TauCeti.newtonianKernel 3 (z - x)) y :=
    TauCeti.harmonicAt_newtonianKernel_sub 3 (by simpa using hy.2)
  have h2 : HarmonicAt (D.greenCorrector x) y := D.greenCorrector_harmonicOnNhd hx y hy.1
  exact h1.sub h2

lemma SmoothStarDomain.green_continuousOn (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : ContinuousOn (D.green x) (closure D.openSet \ {x}) := by
  have h1 : ContinuousOn (fun z ↦ TauCeti.newtonianKernel 3 (z - x)) (closure D.openSet \ {x}) :=
    fun y hy ↦
      (contDiffAt_newtonianKernel3_sub (by simpa using hy.2)).continuousAt.continuousWithinAt
  exact h1.sub ((D.greenCorrector_continuousOn hx).mono sdiff_subset)

lemma SmoothStarDomain.green_eq_zero_frontier (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {Q : Euclid3} (hQ : Q ∈ frontier D.openSet) : D.green x Q = 0 := by
  rw [green_def, D.greenCorrector_eq_frontier hx hQ, sub_self]

lemma SmoothStarDomain.greenGrad_continuousOn (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : ContinuousOn (D.greenGrad x) (closure D.openSet \ {x}) := by
  have hcd : ContDiffOn ℝ ∞ (fun z ↦ TauCeti.newtonianKernel 3 (z - x)) ({x}ᶜ) :=
    fun y hy ↦ (contDiffAt_newtonianKernel3_sub (by simpa using hy)).contDiffWithinAt
  have h1 : ContinuousOn (gradReal (fun z ↦ TauCeti.newtonianKernel 3 (z - x))) ({x}ᶜ) :=
    (contDiffOn_gradReal (m := 1) (n := ∞) isOpen_compl_singleton hcd (by simp)).continuousOn
  exact (h1.mono fun y (hy : y ∈ closure D.openSet \ {x}) ↦ hy.2).sub
    ((D.greenCorrectorGrad_continuousOn hx).mono sdiff_subset)

lemma SmoothStarDomain.gradReal_green_eqOn (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : EqOn (gradReal (D.green x)) (D.greenGrad x) (D.openSet \ {x}) :=
  fun y hy ↦ by
    have h1 : DifferentiableAt ℝ (fun z ↦ TauCeti.newtonianKernel 3 (z - x)) y :=
      (contDiffAt_newtonianKernel3_sub (by simpa using hy.2)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (D.greenCorrector x) y :=
      (D.greenCorrector_harmonicOnNhd hx y hy.1).1.differentiableAt (by norm_num)
    rw [show D.green x = fun z ↦ TauCeti.newtonianKernel 3 (z - x) - D.greenCorrector x z from
        funext fun z ↦ D.green_def x z,
      gradReal_sub_at h1 h2, greenGrad_def, D.gradReal_greenCorrector_eqOn hx hy.1]

/-- The harmonic corrector `h_x` is nonnegative on `closure D.openSet`. -/
theorem SmoothStarDomain.greenCorrector_nonneg (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {y : Euclid3} (hy : y ∈ closure D.openSet) :
    0 ≤ D.greenCorrector x y := by
  refine D.harmonic_le_of_le_frontier (fun _ _ ↦ harmonicAt_const 0) continuousOn_const
    (D.greenCorrector_harmonicOnNhd hx) (D.greenCorrector_continuousOn hx) (fun Q hQ ↦ ?_) y hy
  rw [D.greenCorrector_eq_frontier hx hQ, TauCeti.newtonianKernel_three]
  positivity [Real.pi_pos]

/-- Upper bound `G_D(x, y) ≤ Φ(y - x)` everywhere on `closure D.openSet`. -/
theorem SmoothStarDomain.green_le_newtonianKernel (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {y : Euclid3} (hy : y ∈ closure D.openSet) :
    D.green x y ≤ TauCeti.newtonianKernel 3 (y - x) := by
  rw [green_def]; linarith [D.greenCorrector_nonneg hx hy]

/-- Nonnegativity `0 ≤ G_D(x, y)` on `closure D.openSet \ {x}`. -/
theorem SmoothStarDomain.green_nonneg (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {y : Euclid3} (hy : y ∈ closure D.openSet) (hyx : y ≠ x) :
    0 ≤ D.green x y := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp D.isOpen_openSet x hx
  obtain ⟨M, hM⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn
    (D.greenCorrector_continuousOn hx)
  set M₁ : ℝ := max M 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set ε : ℝ := min (min (r / 2) (‖y - x‖ / 2)) ((8 * Real.pi * M₁)⁻¹)
  have hε_pos : 0 < ε := by
    have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    positivity [Real.pi_pos]
  have hε_r : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_y : ε ≤ ‖y - x‖ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_M : ε ≤ (8 * Real.pi * M₁)⁻¹ := min_le_right _ _
  have hcb_sub : closedBall x ε ⊆ D.openSet :=
    (closedBall_subset_ball (by linarith)).trans hball
  let U : Set Euclid3 := D.openSet \ closedBall x ε
  have hU_open : IsOpen U := D.isOpen_openSet.sdiff isClosed_closedBall
  have hU_bdd : Bornology.IsBounded U := D.isBounded_openSet.subset sdiff_subset
  have hcl_U : closure U ⊆ closure D.openSet \ ball x ε := by
    refine subset_sdiff.mpr ⟨closure_mono sdiff_subset, ?_⟩
    rw [Set.disjoint_left]
    intro z hzU hzB
    have hdisj : Disjoint U (ball x ε) :=
      Set.disjoint_left.mpr fun w hwU hwB ↦ hwU.2 (ball_subset_closedBall hwB)
    exact (hdisj.closure_left isOpen_ball).le_bot ⟨hzU, hzB⟩
  have hcl_ne : closure U ⊆ closure D.openSet \ {x} :=
    hcl_U.trans (sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self hε_pos)))
  have hfr_U : frontier U ⊆ frontier D.openSet ∪ sphere x ε := by
    intro z hz
    have hzcl : z ∈ closure U := hz.1
    have hznot : z ∉ U := (hU_open.frontier_eq ▸ hz).2
    by_cases hzD : z ∈ D.openSet
    · right
      have hzin : z ∈ closedBall x ε := by_contra fun h ↦ hznot ⟨hzD, h⟩
      have hzout : z ∉ ball x ε := (hcl_U hzcl).2
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hzin) (not_lt.mp (by simpa using hzout)))
    · exact Or.inl (D.isOpen_openSet.frontier_eq.symm ▸ ⟨(hcl_U hzcl).1, hzD⟩)
  have hU_sub : U ⊆ D.openSet \ {x} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_closedBall_self hε_pos.le))
  have h0_harm : HarmonicOnNhd (fun _ : Euclid3 ↦ (0 : ℝ)) U := fun _ _ ↦ harmonicAt_const 0
  have h0_le : ∀ z ∈ closure U, (0 : ℝ) ≤ D.green x z :=
    h0_harm.subharmonicOn.le_of_le_frontier hU_open hU_bdd
      continuousOn_const ((D.green_harmonicOnNhd hx).mono hU_sub)
      ((D.green_continuousOn hx).mono hcl_ne) (fun Q hQ ↦ by
        rcases hfr_U hQ with hQfr | hQsph
        · rw [D.green_eq_zero_frontier hx hQfr]
        · rw [green_def, TauCeti.newtonianKernel_three]
          have hdist : ‖Q - x‖ = ε := by simpa [mem_sphere, dist_eq_norm] using hQsph
          rw [hdist]
          have hhc : D.greenCorrector x Q ≤ M₁ :=
            ((le_abs_self _).trans (hM Q (hcl_U hQ.1).1)).trans (le_max_left M 1)
          have hinv : 2 * M₁ ≤ (4 * Real.pi * ε)⁻¹ := by
            rw [le_inv_comm₀ (by positivity) (by positivity [Real.pi_pos])]
            calc 4 * Real.pi * ε ≤ 4 * Real.pi * (8 * Real.pi * M₁)⁻¹ :=
                  mul_le_mul_of_nonneg_left hε_M (by positivity [Real.pi_pos])
              _ = (2 * M₁)⁻¹ := by field_simp [Real.pi_ne_zero, hM₁.ne']; ring
          linarith)
  have hy_clU : y ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    have hδ' : 0 < min δ (‖y - x‖ / 4) := lt_min hδ (by positivity)
    obtain ⟨w, hwD, hwy⟩ := Metric.mem_closure_iff.mp hy (min δ (‖y - x‖ / 4)) hδ'
    refine ⟨w, ⟨hwD, ?_⟩, lt_of_lt_of_le hwy (min_le_left _ _)⟩
    intro hwB
    have h1 : dist y x ≤ dist y w + dist w x := dist_triangle y w x
    have h2 : dist y w < ‖y - x‖ / 4 := lt_of_lt_of_le hwy (min_le_right _ _)
    have h3 : dist w x ≤ ε := mem_closedBall.mp hwB
    rw [dist_eq_norm] at h1
    linarith
  exact h0_le y hy_clU

/-- Upper bound on the corrector and near-pole lower bound on `G_D(x, y)` from an interior ball. -/
theorem SmoothStarDomain.green_ge_near_pole (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ D.openSet) :
    (∀ y ∈ closure D.openSet, D.greenCorrector x y ≤ (4 * Real.pi * r)⁻¹) ∧
    (∀ y ∈ closure D.openSet, y ≠ x → ‖y - x‖ ≤ r / 2 →
      (8 * Real.pi * ‖y - x‖)⁻¹ ≤ D.green x y) := by
  have hcorr : ∀ y ∈ closure D.openSet, D.greenCorrector x y ≤ (4 * Real.pi * r)⁻¹ :=
    D.harmonic_le_of_le_frontier (D.greenCorrector_harmonicOnNhd hx)
      (D.greenCorrector_continuousOn hx) (fun _ _ ↦ harmonicAt_const _) continuousOn_const
      (fun Q hQ ↦ by
        rw [D.greenCorrector_eq_frontier hx hQ, TauCeti.newtonianKernel_three]
        have hQr : r ≤ ‖Q - x‖ := by
          have hnot : Q ∉ ball x r := fun h ↦ (D.isOpen_openSet.frontier_eq ▸ hQ).2 (hball h)
          simpa [mem_ball, dist_eq_norm] using hnot
        exact inv_anti₀ (by positivity [Real.pi_pos])
          (mul_le_mul_of_nonneg_left hQr (by positivity [Real.pi_pos])))
  refine ⟨hcorr, fun y hy hyx hyr ↦ ?_⟩
  have hny : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have h1 : (4 * Real.pi * r)⁻¹ ≤ (8 * Real.pi * ‖y - x‖)⁻¹ :=
    inv_anti₀ (by positivity [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [green_def, TauCeti.newtonianKernel_three]
  have h2 : (4 * Real.pi * ‖y - x‖)⁻¹ - (8 * Real.pi * ‖y - x‖)⁻¹ = (8 * Real.pi * ‖y - x‖)⁻¹ := by
    field_simp [Real.pi_ne_zero, hny.ne']; ring
  linarith [hcorr y hy]

/-! ### Section 3: Boundary Normal Direction and Nonnegativity of the Poisson Kernel -/

/-- If a continuous function on `[0, b]` (`b > 0`) has zero integral on every `[0, τ]`, it vanishes
at `0`. -/
private lemma eq_zero_at_zero_of_integral_eq_zero {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 b)) (hint : ∀ τ ∈ Ioc (0 : ℝ) b, ∫ t in (0 : ℝ)..τ, g t = 0) :
    g 0 = 0 := by
  have hle : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 b) →
      (∀ τ ∈ Ioc (0 : ℝ) b, ∫ t in (0 : ℝ)..τ, f t = 0) → f 0 ≤ 0 := by
    intro f hf hfi
    by_contra! hpos
    have hcont0 : ContinuousWithinAt f (Icc 0 b) 0 := hf.continuousWithinAt ⟨le_rfl, hb.le⟩
    have hev : ∀ᶠ t in 𝓝[Icc 0 b] (0 : ℝ), 0 < f t := hcont0.eventually (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
    set τ : ℝ := min b (δ / 2)
    have hτ_pos : 0 < τ := lt_min hb (by positivity)
    have hτ_le : τ ≤ b := min_le_left _ _
    have hpos_int : 0 < ∫ t in (0 : ℝ)..τ, f t := by
      refine intervalIntegral.integral_pos hτ_pos (hf.mono (Icc_subset_Icc_right hτ_le))
        (fun t ht ↦ (hδ ⟨?_, ⟨ht.1.le, ht.2.trans hτ_le⟩⟩).le) ⟨0, ⟨le_rfl, hτ_pos.le⟩, hpos⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      have : τ ≤ δ / 2 := min_le_right _ _
      linarith [ht.2]
    linarith [hfi τ ⟨hτ_pos, hτ_le⟩]
  have h1 := hle g hg hint
  have h2 := hle (fun t ↦ -g t) hg.neg
    (fun τ hτ ↦ by rw [intervalIntegral.integral_neg, hint τ hτ, neg_zero])
  linarith

/-- On `∂D`, the boundary gradient `D.greenGrad x Q` is purely normal:
`D.greenGrad x Q = -(D.poissonKernel x Q) • D.outwardNormal Q`. -/
theorem SmoothStarDomain.greenGrad_eq_normal_smul (D : SmoothStarDomain) {x Q : Euclid3}
    (hx : x ∈ D.openSet) (hQ : Q ∈ frontier D.openSet) :
    D.greenGrad x Q = -(D.poissonKernel x Q) • D.outwardNormal Q := by
  have hQ0 : Q ≠ 0 := D.frontier_subset_compl_zero hQ
  have hQne : Q ≠ x := fun h ↦ (D.isOpen_openSet.frontier_eq ▸ hQ).2 (h ▸ hx)
  have hν_norm : ‖D.outwardNormal Q‖ = 1 := D.norm_outwardNormal hQ0
  have horth : ∀ v : Euclid3, ⟪v, D.outwardNormal Q⟫_ℝ = 0 → ⟪D.greenGrad x Q, v⟫_ℝ = 0 := by
    intro v hv
    have hgQ : D.gauge Q = 1 := by
      have := D.frontier_openSet_eq.subset hQ; exact this
    have hfg_v : fderiv ℝ D.gauge Q v = 0 := by
      have h1 : ⟪gradReal D.gauge Q, v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        have h2 : ⟪v, D.outwardNormal Q⟫_ℝ =
            ‖gradReal D.gauge Q‖⁻¹ * ⟪v, gradReal D.gauge Q⟫_ℝ := by
          rw [D.outwardNormal_apply, inner_smul_right]
        rw [hv] at h2
        exact (mul_eq_zero.mp h2.symm).resolve_left
          (inv_ne_zero (D.norm_gradReal_gauge_pos hQ0).ne')
      rwa [← inner_gradReal_eq_fderiv]
    let c : ℝ → Euclid3 := fun t ↦ (D.gauge (Q + t • v))⁻¹ • (Q + t • v)
    have hc_cont_at : ContinuousAt (fun t : ℝ ↦ Q + t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hopen_nz : ({(0 : Euclid3)}ᶜ : Set Euclid3) ∈ 𝓝 Q :=
      isOpen_compl_singleton.mem_nhds hQ0
    have hopen_nx : ({x}ᶜ : Set Euclid3) ∈ 𝓝 Q := isOpen_compl_singleton.mem_nhds hQne
    have hgauge_pos : ∀ z : Euclid3, z ≠ 0 → 0 < D.gauge z := fun z hz ↦ by
      rw [D.gauge_apply]; positivity [norm_pos_iff.mpr hz, D.ρ_pos hz]
    have hη_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Q + t • v ≠ 0 ∧ c t ≠ x := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), Q + t • v ≠ 0 := by
        have hq0 : Q + (0 : ℝ) • v = Q := by simp
        exact hc_cont_at.preimage_mem_nhds (hq0.symm ▸ hopen_nz)
      have hc0 : c 0 = Q := by simp [c, hgQ]
      have hcc : ContinuousAt c 0 := by
        have hq0 : Q + (0 : ℝ) • v = Q := by simp
        have hg_ca : ContinuousAt (fun t : ℝ ↦ D.gauge (Q + t • v)) 0 :=
          (D.contDiffOn_gauge.continuousOn.continuousAt (hq0.symm ▸ hopen_nz)).comp hc_cont_at
        exact (hg_ca.inv₀ (by simp [hgQ])).smul hc_cont_at
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), c t ≠ x := by
        have hmem : ({x}ᶜ : Set Euclid3) ∈ 𝓝 (c 0) := by rw [hc0]; exact hopen_nx
        exact hcc.eventually hmem
      exact h1.and h2
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.eventually_nhds_iff.mp hη_ev
    have hc_cd : ContDiffOn ℝ 1 c (Ioo (-η) η) := by
      have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ Q + t • v) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hnz : ∀ t ∈ Ioo (-η) η, Q + t • v ≠ 0 := fun t ht ↦
        (hη_sub (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)).1
      have hgc : ContDiffOn ℝ 1 (fun t : ℝ ↦ D.gauge (Q + t • v)) (Ioo (-η) η) :=
        (D.contDiffOn_gauge.of_le (by simp)).comp hlin.contDiffOn fun t ht ↦ hnz t ht
      refine (hgc.inv fun t ht ↦ (hgauge_pos _ (hnz t ht)).ne').smul hlin.contDiffOn
    have hc_mem_fr : ∀ t ∈ Ioo (-η) η, c t ∈ frontier D.openSet := fun t ht ↦ by
      have hnz := (hη_sub (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)).1
      have hgp := hgauge_pos _ hnz
      rw [D.frontier_openSet_eq]
      change D.gauge ((D.gauge (Q + t • v))⁻¹ • (Q + t • v)) = 1
      rw [D.gauge_smul (inv_pos.mpr hgp), inv_mul_cancel₀ hgp.ne']
    have hc0 : c 0 = Q := by simp [c, hgQ]
    have hc_deriv0 : HasDerivAt c v 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ Q + t • v) v 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) Q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have hgd : HasDerivAt (fun t : ℝ ↦ D.gauge (Q + t • v)) 0 0 := by
        have hq0 : Q + (0 : ℝ) • v = Q := by simp
        have h1 : HasFDerivAt D.gauge (fderiv ℝ D.gauge (Q + (0 : ℝ) • v)) (Q + (0 : ℝ) • v) := by
          rw [hq0]
          exact ((D.contDiffOn_gauge.contDiffAt hopen_nz).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ ↦ D.gauge (Q + t • v))
            (fderiv ℝ D.gauge (Q + (0 : ℝ) • v) v) 0 := h1.comp_hasDerivAt 0 hlin
        rwa [hq0, hfg_v] at h2
      have hinv : HasDerivAt (fun t : ℝ ↦ (D.gauge (Q + t • v))⁻¹) 0 0 := by
        have hval : D.gauge (Q + (0 : ℝ) • v) = 1 := by simp [hgQ]
        have h := hgd.fun_inv (by rw [hval]; exact one_ne_zero)
        rwa [neg_zero, zero_div] at h
      have hsm := hinv.fun_smul hlin
      simpa [c, hgQ] using hsm
    have hK_nx : ∀ t ∈ Icc (0 : ℝ) (η / 2), c t ≠ x := fun t ht ↦
      (hη_sub (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])).2
    have hc_cont_Icc : ContinuousOn c (Icc 0 (η / 2)) :=
      hc_cd.continuousOn.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by positivity)) ((hc_cont_Icc.sub continuousOn_const).norm)
    set δ : ℝ := ‖c t₀ - x‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hK_nx t₀ ht₀))
    have hδ_le : ∀ t ∈ Icc (0 : ℝ) (η / 2), δ ≤ ‖c t - x‖ := fun t ht ↦ hmin ht
    set s₀ : ℝ := max (1 / 2) (1 - δ / (2 * D.rMax))
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hs₀_lt : s₀ < 1 :=
      max_lt (by norm_num) (by linarith [div_pos hδ_pos (mul_pos two_pos D.hrMax_pos)])
    have hsc_ne : ∀ s ∈ Icc s₀ 1, ∀ t ∈ Icc (0 : ℝ) (η / 2), s • c t ≠ x := by
      intro s hs t ht heq
      have h1 : ‖c t - s • c t‖ = (1 - s) * ‖c t‖ := by
        rw [show c t - s • c t = (1 - s) • c t by module, norm_smul,
          Real.norm_of_nonneg (by linarith [hs.2])]
      have hct_fr : c t ∈ frontier D.openSet := hc_mem_fr t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : ‖c t‖ ≤ D.rMax := D.norm_le_rMax_of_mem_frontier hct_fr
      have h3 : 1 - s ≤ δ / (2 * D.rMax) := by
        have := le_trans (le_max_right (1 / 2) (1 - δ / (2 * D.rMax))) hs.1; linarith
      have h4 : ‖c t - x‖ ≤ δ / 2 := by
        rw [← heq, h1]
        calc (1 - s) * ‖c t‖ ≤ (δ / (2 * D.rMax)) * D.rMax :=
              mul_le_mul h3 h2 (norm_nonneg _) (by positivity [D.hrMax_pos])
          _ = δ / 2 := by field_simp [D.hrMax_pos.ne']
      linarith [hδ_le t ht]
    have hsc_inD : ∀ s ∈ Ico s₀ 1, ∀ t ∈ Icc (0 : ℝ) (η / 2), s • c t ∈ D.openSet := by
      intro s hs t ht
      have hfr : c t ∈ frontier D.openSet := hc_mem_fr t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [D.mem_openSet_iff, D.gauge_smul (lt_of_lt_of_le hs₀_pos hs.1),
        D.frontier_openSet_eq.subset hfr, mul_one]
      exact hs.2
    have hsc_cl : ∀ s ∈ Icc s₀ 1, ∀ t ∈ Icc (0 : ℝ) (η / 2), s • c t ∈ closure D.openSet := by
      intro s hs t ht
      have hfr : c t ∈ frontier D.openSet := hc_mem_fr t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [D.closure_openSet_eq]
      change D.gauge (s • c t) ≤ 1
      rw [D.gauge_smul (lt_of_lt_of_le hs₀_pos hs.1), D.frontier_openSet_eq.subset hfr, mul_one]
      exact hs.2
    have hdc_cont_all : ContinuousOn (deriv c) (Icc 0 (η / 2)) :=
      ((hc_cd.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).congr
        (fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioo ht).symm)).mono
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hint_zero : ∀ τ ∈ Ioc (0 : ℝ) (η / 2),
        ∫ t in (0 : ℝ)..τ, ⟪D.greenGrad x (c t), deriv c t⟫_ℝ = 0 := by
      intro τ hτ
      let sn : ℕ → ℝ := fun n ↦ 1 - (1 - s₀) / ((n : ℝ) + 2)
      have hsn_mem : ∀ n, sn n ∈ Ico s₀ 1 := fun n ↦ by
        have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hq : (1 - s₀) / ((n : ℝ) + 2) ≤ (1 - s₀) / 2 :=
          div_le_div_of_nonneg_left (by linarith) two_pos hden
        have hqp : 0 < (1 - s₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
        exact ⟨by dsimp [sn]; linarith, by dsimp [sn]; linarith⟩
      have hsn_tend : Tendsto sn atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have heq : (fun n : ℕ ↦ (1 - s₀) / ((n : ℝ) + 2)) =
              fun n ↦ (1 - s₀) * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) := by
            ext n; simp only [Nat.cast_add, Nat.cast_one]; ring
          rw [heq]
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (tendsto_add_atTop_nat 1)).const_mul (1 - s₀)
        simpa [sn] using tendsto_const_nhds.sub h0
      have hstep : ∀ n,
          D.green x (sn n • c τ) - D.green x (sn n • c 0) =
            ∫ t in (0 : ℝ)..τ, ⟪D.greenGrad x (sn n • c t), sn n • deriv c t⟫_ℝ := by
        intro n
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) τ,
            HasDerivAt (fun u ↦ D.green x (sn n • c u))
              ⟪D.greenGrad x (sn n • c t), sn n • deriv c t⟫_ℝ t := by
          intro t ht
          rw [uIcc_of_le hτ.1.le] at ht
          have htI : t ∈ Ioo (-η) η := ⟨by linarith [ht.1], by linarith [ht.2, hτ.2]⟩
          have htC : t ∈ Icc (0 : ℝ) (η / 2) := ⟨ht.1, ht.2.trans hτ.2⟩
          have hcd_t : HasDerivAt c (deriv c t) t :=
            ((hc_cd.contDiffAt (isOpen_Ioo.mem_nhds htI)).differentiableAt one_ne_zero).hasDerivAt
          have hsc_d : HasDerivAt (fun u ↦ sn n • c u) (sn n • deriv c t) t :=
            hcd_t.const_smul (sn n)
          have hmem : sn n • c t ∈ D.openSet \ {x} :=
            ⟨hsc_inD (sn n) (hsn_mem n) t htC,
              hsc_ne (sn n) (Ico_subset_Icc_self (hsn_mem n)) t htC⟩
          have hgd : DifferentiableAt ℝ (D.green x) (sn n • c t) :=
            (D.green_harmonicOnNhd hx (sn n • c t) hmem).1.differentiableAt (by norm_num)
          have hcomp := hgd.hasFDerivAt.comp_hasDerivAt t hsc_d
          rwa [← inner_gradReal_eq_fderiv, D.gradReal_green_eqOn hx hmem] at hcomp
        have hint : IntervalIntegrable
            (fun t ↦ ⟪D.greenGrad x (sn n • c t), sn n • deriv c t⟫_ℝ) volume 0 τ := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hτ.1.le]
          have h1 : ContinuousOn (fun t ↦ D.greenGrad x (sn n • c t)) (Icc 0 τ) :=
            (D.greenGrad_continuousOn hx).comp
              ((hc_cont_Icc.mono (Icc_subset_Icc_right hτ.2)).const_smul (sn n))
              (fun t ht ↦
                ⟨hsc_cl (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ⟨ht.1, ht.2.trans hτ.2⟩,
                 hsc_ne (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ⟨ht.1, ht.2.trans hτ.2⟩⟩)
          have h2 : ContinuousOn (fun t ↦ sn n • deriv c t) (Icc 0 τ) :=
            (hdc_cont_all.mono (Icc_subset_Icc_right hτ.2)).const_smul (sn n)
          exact h1.inner h2
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
      have hlhs : Tendsto (fun n ↦ D.green x (sn n • c τ) - D.green x (sn n • c 0))
          atTop (𝓝 0) := by
        have hlim : ∀ t ∈ Icc (0 : ℝ) (η / 2),
            Tendsto (fun n ↦ D.green x (sn n • c t)) atTop (𝓝 (D.green x (c t))) := by
          intro t ht
          have hct : c t ∈ closure D.openSet \ {x} :=
            ⟨by simpa using hsc_cl 1 ⟨hs₀_lt.le, le_rfl⟩ t ht, hK_nx t ht⟩
          exact ((D.green_continuousOn hx).continuousWithinAt hct).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa using hsn_tend.smul_const (c t))
              (Eventually.of_forall fun n ↦
                ⟨hsc_cl (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ht,
                 hsc_ne (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ht⟩))
        have hsub := (hlim τ ⟨hτ.1.le, hτ.2⟩).sub (hlim 0 ⟨le_rfl, by positivity⟩)
        rw [D.green_eq_zero_frontier hx (hc_mem_fr τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩),
          hc0, D.green_eq_zero_frontier hx hQ, sub_self] at hsub
        simpa [hc0] using hsub
      have hrhs : Tendsto
          (fun n ↦ ∫ t in (0 : ℝ)..τ, ⟪D.greenGrad x (sn n • c t), sn n • deriv c t⟫_ℝ)
          atTop (𝓝 (∫ t in (0 : ℝ)..τ, ⟪D.greenGrad x (c t), deriv c t⟫_ℝ)) := by
        have hcomp_prod : IsCompact (Icc s₀ 1 ×ˢ Icc (0 : ℝ) τ) := isCompact_Icc.prod isCompact_Icc
        have hG_prod : ContinuousOn (fun p : ℝ × ℝ ↦ D.greenGrad x (p.1 • c p.2))
            (Icc s₀ 1 ×ˢ Icc 0 τ) :=
          (D.greenGrad_continuousOn hx).comp
            (continuousOn_fst.smul (hc_cont_Icc.comp continuousOn_snd
              (fun p hp ↦ ⟨hp.2.1, hp.2.2.trans hτ.2⟩)))
            (fun p hp ↦ ⟨hsc_cl p.1 hp.1 p.2 ⟨hp.2.1, hp.2.2.trans hτ.2⟩,
              hsc_ne p.1 hp.1 p.2 ⟨hp.2.1, hp.2.2.trans hτ.2⟩⟩)
        obtain ⟨MG, hMG⟩ := hcomp_prod.exists_bound_of_continuousOn hG_prod
        have hdc_cont : ContinuousOn (deriv c) (Icc 0 τ) :=
          hdc_cont_all.mono (Icc_subset_Icc_right hτ.2)
        obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc_cont
        have hMG_nn : 0 ≤ MG :=
          (norm_nonneg _).trans (hMG (1, 0) ⟨⟨hs₀_lt.le, le_rfl⟩, ⟨le_rfl, hτ.1.le⟩⟩)
        simp_rw [intervalIntegral.integral_of_le hτ.1.le]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ MG * Mc) (fun n ↦ ?_)
          (integrableOn_const (by simp)) (fun n ↦ ?_) ?_
        · have h1 : ContinuousOn (fun t ↦ D.greenGrad x (sn n • c t)) (Icc 0 τ) :=
            (D.greenGrad_continuousOn hx).comp
              ((hc_cont_Icc.mono (Icc_subset_Icc_right hτ.2)).const_smul (sn n))
              (fun t ht ↦
                ⟨hsc_cl (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ⟨ht.1, ht.2.trans hτ.2⟩,
                 hsc_ne (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ⟨ht.1, ht.2.trans hτ.2⟩⟩)
          exact ((h1.inner (hdc_cont.const_smul (sn n))).mono Ioc_subset_Icc_self
            ).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht' : t ∈ Icc 0 τ := Ioc_subset_Icc_self ht
          calc ‖⟪D.greenGrad x (sn n • c t), sn n • deriv c t⟫_ℝ‖
              ≤ ‖D.greenGrad x (sn n • c t)‖ * ‖sn n • deriv c t‖ := norm_inner_le_norm _ _
            _ ≤ MG * Mc := by
                have hsn1 : ‖sn n • deriv c t‖ ≤ Mc := by
                  rw [norm_smul, Real.norm_of_nonneg (lt_of_lt_of_le hs₀_pos (hsn_mem n).1).le]
                  calc sn n * ‖deriv c t‖ ≤ 1 * Mc :=
                        mul_le_mul (hsn_mem n).2.le (hMc t ht') (norm_nonneg _) zero_le_one
                    _ = Mc := one_mul Mc
                exact mul_le_mul (hMG (sn n, t) ⟨Ico_subset_Icc_self (hsn_mem n), ht'⟩) hsn1
                  (norm_nonneg _) hMG_nn
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht' : t ∈ Icc 0 τ := Ioc_subset_Icc_self ht
          have hct_m : c t ∈ closure D.openSet \ {x} :=
            ⟨by simpa using hsc_cl 1 ⟨hs₀_lt.le, le_rfl⟩ t ⟨ht'.1, ht'.2.trans hτ.2⟩,
             hK_nx t ⟨ht'.1, ht'.2.trans hτ.2⟩⟩
          have hGt : Tendsto (fun n ↦ D.greenGrad x (sn n • c t)) atTop
              (𝓝 (D.greenGrad x (c t))) :=
            ((D.greenGrad_continuousOn hx).continuousWithinAt hct_m).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by simpa using hsn_tend.smul_const (c t))
                (Eventually.of_forall fun n ↦
                  ⟨hsc_cl (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ⟨ht'.1, ht'.2.trans hτ.2⟩,
                   hsc_ne (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ⟨ht'.1, ht'.2.trans hτ.2⟩⟩))
          have hct_d : Tendsto (fun n ↦ sn n • deriv c t) atTop (𝓝 (deriv c t)) := by
            simpa using hsn_tend.smul_const (deriv c t)
          exact hGt.inner hct_d
      have heq_seq : (fun n ↦ D.green x (sn n • c τ) - D.green x (sn n • c 0)) =
          fun n ↦ ∫ t in (0 : ℝ)..τ, ⟪D.greenGrad x (sn n • c t), sn n • deriv c t⟫_ℝ :=
        funext hstep
      rw [heq_seq] at hlhs
      exact tendsto_nhds_unique hrhs hlhs
    let g_int : ℝ → ℝ := fun t ↦ ⟪D.greenGrad x (c t), deriv c t⟫_ℝ
    have hg_cont : ContinuousOn g_int (Icc 0 (η / 2)) :=
      ((D.greenGrad_continuousOn hx).comp hc_cont_Icc
        (fun t ht ↦ ⟨by simpa using hsc_cl 1 ⟨hs₀_lt.le, le_rfl⟩ t ht, hK_nx t ht⟩)).inner
        hdc_cont_all
    have hg0 : g_int 0 = 0 := eq_zero_at_zero_of_integral_eq_zero (by positivity) hg_cont hint_zero
    simpa [g_int, hc0, hc_deriv0.deriv] using hg0
  let w : Euclid3 := D.greenGrad x Q - ⟪D.greenGrad x Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q
  have hw_orth : ⟪w, D.outwardNormal Q⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      hν_norm, one_pow, mul_one, sub_self]
  have hw_zero : ⟪D.greenGrad x Q, w⟫_ℝ = 0 := horth w hw_orth
  have hw_sq : ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hww : ⟪w, w⟫_ℝ = ⟪D.greenGrad x Q, w⟫_ℝ -
        ⟪D.greenGrad x Q, D.outwardNormal Q⟫_ℝ * ⟪D.outwardNormal Q, w⟫_ℝ := by
      simp only [w, inner_sub_left, inner_smul_left, conj_trivial]
    rw [hww, hw_zero, real_inner_comm w (D.outwardNormal Q), hw_orth, mul_zero, sub_self]
  have hsub := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq))
  rw [poissonKernel_def, neg_neg]
  exact hsub

/-- Nonnegativity of the Poisson kernel `k_x(Q) ≥ 0` for `x ∈ D` and `Q ∈ ∂D`. -/
theorem SmoothStarDomain.poissonKernel_nonneg (D : SmoothStarDomain) {x Q : Euclid3}
    (hx : x ∈ D.openSet) (hQ : Q ∈ frontier D.openSet) :
    0 ≤ D.poissonKernel x Q := by
  have hQ0 : Q ≠ 0 := D.frontier_subset_compl_zero hQ
  have hQne : Q ≠ x := fun h ↦ (D.isOpen_openSet.frontier_eq ▸ hQ).2 (h ▸ hx)
  have hgQ : D.gauge Q = 1 := D.frontier_openSet_eq.subset hQ
  have hQnorm : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  set s₀ : ℝ := max (1 / 2) (1 - ‖Q - x‖ / (2 * ‖Q‖))
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs₀_lt : s₀ < 1 := max_lt (by norm_num)
    (by linarith [div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hQne)) (mul_pos two_pos hQnorm)])
  have hray_ne : ∀ t ∈ Icc s₀ 1, t • Q ≠ x := fun t ht heq ↦ by
    have h1 : ‖Q - t • Q‖ = (1 - t) * ‖Q‖ := by
      rw [show Q - t • Q = (1 - t) • Q by module, norm_smul,
        Real.norm_of_nonneg (by linarith [ht.2])]
    have h2 : 1 - t ≤ ‖Q - x‖ / (2 * ‖Q‖) := by
      have := le_trans (le_max_right (1 / 2) (1 - ‖Q - x‖ / (2 * ‖Q‖))) ht.1; linarith
    have h3 : ‖Q - x‖ ≤ ‖Q - x‖ / 2 :=
      calc ‖Q - x‖ = ‖Q - t • Q‖ := by rw [heq]
        _ = (1 - t) * ‖Q‖ := h1
        _ ≤ (‖Q - x‖ / (2 * ‖Q‖)) * ‖Q‖ := mul_le_mul_of_nonneg_right h2 hQnorm.le
        _ = ‖Q - x‖ / 2 := by field_simp [hQnorm.ne']
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hQne)]
  have hray_inD : ∀ t ∈ Ico s₀ 1, t • Q ∈ D.openSet := fun t ht ↦ by
    rw [D.mem_openSet_iff, D.gauge_smul (lt_of_lt_of_le hs₀_pos ht.1), hgQ, mul_one]; exact ht.2
  have hray_cl : ∀ t ∈ Icc s₀ 1, t • Q ∈ closure D.openSet := fun t ht ↦ by
    rw [D.closure_openSet_eq]; change D.gauge (t • Q) ≤ 1
    rw [D.gauge_smul (lt_of_lt_of_le hs₀_pos ht.1), hgQ, mul_one]; exact ht.2
  have hcont_ray : ContinuousOn (fun t : ℝ ↦ ⟪D.greenGrad x (t • Q), Q⟫_ℝ) (Icc s₀ 1) :=
    ((D.greenGrad_continuousOn hx).comp (continuousOn_id.smul continuousOn_const)
      (fun t ht ↦ ⟨hray_cl t ht, hray_ne t ht⟩)).inner continuousOn_const
  have hint_nonpos : ∀ s ∈ Ico s₀ 1,
      ∫ t in s..(1 : ℝ), ⟪D.greenGrad x (t • Q), Q⟫_ℝ ≤ 0 := by
    intro s hs
    have hFTC : ∀ s' ∈ Ico s 1,
        ∫ t in s..s', ⟪D.greenGrad x (t • Q), Q⟫_ℝ = D.green x (s' • Q) - D.green x (s • Q) := by
      intro s' hs'
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ D.green x (t • Q)) (fun t ht ↦ ?_)
        ((hcont_ray.mono (by
          rw [uIcc_of_le hs'.1]; exact Icc_subset_Icc hs.1 hs'.2.le)).intervalIntegrable)
      rw [uIcc_of_le hs'.1] at ht
      have hmem : t • Q ∈ D.openSet \ {x} :=
        ⟨hray_inD t ⟨hs.1.trans ht.1, ht.2.trans_lt hs'.2⟩,
         hray_ne t ⟨hs.1.trans ht.1, ht.2.trans hs'.2.le⟩⟩
      have hgd : DifferentiableAt ℝ (D.green x) (t • Q) :=
        (D.green_harmonicOnNhd hx (t • Q) hmem).1.differentiableAt (by norm_num)
      have hline : HasDerivAt (fun u : ℝ ↦ u • Q) Q t := by
        simpa using (hasDerivAt_id t).smul_const Q
      have hcomp := hgd.hasFDerivAt.comp_hasDerivAt t hline
      rwa [← inner_gradReal_eq_fderiv, D.gradReal_green_eqOn hx hmem] at hcomp
    let sn : ℕ → ℝ := fun n ↦ 1 - (1 - s) / ((n : ℝ) + 2)
    have hsn_mem : ∀ n, sn n ∈ Ico s 1 := fun n ↦ by
      have hq : (1 - s) / ((n : ℝ) + 2) ≤ (1 - s) / 2 :=
        div_le_div_of_nonneg_left (by linarith [hs.2]) two_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hqp : 0 < (1 - s) / ((n : ℝ) + 2) := div_pos (by linarith [hs.2]) (by linarith)
      exact ⟨by dsimp [sn]; linarith [hs.2], by dsimp [sn]; linarith⟩
    have hsn_tend : Tendsto sn atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - s) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ (1 - s) / ((n : ℝ) + 2)) =
            fun n ↦ (1 - s) * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) := by
          ext n; simp only [Nat.cast_add, Nat.cast_one]; ring
        rw [heq]
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (tendsto_add_atTop_nat 1)).const_mul (1 - s)
      simpa [sn] using tendsto_const_nhds.sub h0
    have hlhs : Tendsto (fun n ↦ ∫ t in s..(sn n), ⟪D.greenGrad x (t • Q), Q⟫_ℝ) atTop
        (𝓝 (∫ t in s..(1 : ℝ), ⟪D.greenGrad x (t • Q), Q⟫_ℝ)) := by
      have hcont_int : ContinuousOn (fun u ↦ ∫ t in s..u, ⟪D.greenGrad x (t • Q), Q⟫_ℝ)
          (Icc s 1) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval' (a := s) (b₁ := s) (b₂ := 1)
          (f := fun t ↦ ⟪D.greenGrad x (t • Q), Q⟫_ℝ) (μ := volume)
          ((hcont_ray.mono (by
            rw [uIcc_of_le hs.2.le]; exact Icc_subset_Icc_left hs.1)).intervalIntegrable)
          (by rw [uIcc_of_le hs.2.le]; exact ⟨le_rfl, hs.2.le⟩)
        rwa [uIcc_of_le hs.2.le] at h1
      exact (hcont_int.continuousWithinAt ⟨hs.2.le, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_tend
          (Eventually.of_forall fun n ↦ Ico_subset_Icc_self (hsn_mem n)))
    have hrhs : Tendsto (fun n ↦ D.green x (sn n • Q) - D.green x (s • Q)) atTop
        (𝓝 (-D.green x (s • Q))) := by
      have hQcl : Q ∈ closure D.openSet \ {x} :=
        ⟨by simpa using hray_cl 1 ⟨hs₀_lt.le, le_rfl⟩, hQne⟩
      have h1 : Tendsto (fun n ↦ D.green x (sn n • Q)) atTop (𝓝 (D.green x Q)) :=
        ((D.green_continuousOn hx).continuousWithinAt hQcl).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using hsn_tend.smul_const Q)
            (Eventually.of_forall fun n ↦
              ⟨hray_cl (sn n) ⟨hs.1.trans (hsn_mem n).1, (hsn_mem n).2.le⟩,
               hray_ne (sn n) ⟨hs.1.trans (hsn_mem n).1, (hsn_mem n).2.le⟩⟩))
      have hsub := h1.sub (tendsto_const_nhds (x := D.green x (s • Q)))
      rwa [D.green_eq_zero_frontier hx hQ, zero_sub] at hsub
    have heq : ∫ t in s..(1 : ℝ), ⟪D.greenGrad x (t • Q), Q⟫_ℝ = -D.green x (s • Q) := by
      have hfn : (fun n ↦ ∫ t in s..(sn n), ⟪D.greenGrad x (t • Q), Q⟫_ℝ) =
          fun n ↦ D.green x (sn n • Q) - D.green x (s • Q) :=
        funext fun n ↦ hFTC (sn n) (hsn_mem n)
      rw [hfn] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    rw [heq]
    linarith [D.green_nonneg hx (hray_cl s (Ico_subset_Icc_self hs))
      (hray_ne s (Ico_subset_Icc_self hs))]
  have hinner_nonpos : ⟪D.greenGrad x Q, Q⟫_ℝ ≤ 0 := by
    by_contra! hpos
    have hcont1 : ContinuousWithinAt (fun t : ℝ ↦ ⟪D.greenGrad x (t • Q), Q⟫_ℝ) (Icc s₀ 1) 1 :=
      hcont_ray.continuousWithinAt ⟨hs₀_lt.le, le_rfl⟩
    have hev : ∀ᶠ t in 𝓝[Icc s₀ 1] (1 : ℝ), 0 < ⟪D.greenGrad x (t • Q), Q⟫_ℝ :=
      hcont1.eventually (Ioi_mem_nhds (by simpa using hpos))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
    set s : ℝ := max s₀ (1 - δ / 2)
    have hs_mem : s ∈ Ico s₀ 1 := ⟨le_max_left _ _, max_lt hs₀_lt (by linarith)⟩
    have hint_pos : 0 < ∫ t in s..(1 : ℝ), ⟪D.greenGrad x (t • Q), Q⟫_ℝ := by
      refine intervalIntegral.integral_pos hs_mem.2
        (hcont_ray.mono (Icc_subset_Icc_left hs_mem.1))
        (fun t ht ↦ (hδ ⟨?_, ⟨hs_mem.1.trans ht.1.le, ht.2⟩⟩).le)
        ⟨1, ⟨hs_mem.2.le, le_rfl⟩, by simpa using hpos⟩
      rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      have : 1 - δ / 2 ≤ t := (le_max_right s₀ (1 - δ / 2)).trans ht.1.le
      linarith
    linarith [hint_nonpos s hs_mem]
  rw [D.greenGrad_eq_normal_smul hx hQ, inner_smul_left, conj_trivial,
    real_inner_comm Q (D.outwardNormal Q)] at hinner_nonpos
  have hQn_pos : 0 < ⟪Q, D.outwardNormal Q⟫_ℝ :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos D.hrMin_pos)
      (Real.sqrt_pos.mpr (by positivity [D.hrMin_pos])))
      (D.inner_self_outwardNormal_ge hQ)
  have : 0 ≤ D.poissonKernel x Q * ⟪Q, D.outwardNormal Q⟫_ℝ := by linarith
  exact nonneg_of_mul_nonneg_left this hQn_pos

/-- Continuity of the Poisson kernel on `frontier D.openSet`. -/
lemma SmoothStarDomain.poissonKernel_continuousOn (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : ContinuousOn (D.poissonKernel x) (frontier D.openSet) := by
  have hfr_ne : frontier D.openSet ⊆ closure D.openSet \ {x} := fun Q hQ ↦
    ⟨hQ.1, fun h ↦ (D.isOpen_openSet.frontier_eq ▸ hQ).2 (h ▸ hx)⟩
  have h1 := (D.greenGrad_continuousOn hx).mono hfr_ne
  have h2 := (D.contDiffOn_outwardNormal.continuousOn).mono D.frontier_subset_compl_zero
  exact (h1.inner h2).neg

/-! ### Section 4: Green's Second Identity, Representation Formula, and Poisson Reproduction -/

/-- **Green's second identity** on a `SmoothStarDomain` for `C²(D) ∩ C¹(closure D)` functions. -/
theorem SmoothStarDomain.gaussGreen_second_identity (D : SmoothStarDomain)
    {u v : Euclid3 → ℝ} {Gu Gv : Euclid3 → Euclid3}
    (hu_cd : ContDiffOn ℝ 2 u D.openSet) (hv_cd : ContDiffOn ℝ 2 v D.openSet)
    (hu_c : ContinuousOn u (closure D.openSet)) (hv_c : ContinuousOn v (closure D.openSet))
    (hGu_c : ContinuousOn Gu (closure D.openSet)) (hGv_c : ContinuousOn Gv (closure D.openSet))
    (hGu_eq : EqOn (gradReal u) Gu D.openSet) (hGv_eq : EqOn (gradReal v) Gv D.openSet)
    (hint : IntegrableOn (fun y ↦ u y * Δ v y - v y * Δ u y) D.openSet volume) :
    ∫ y in D.openSet, (u y * Δ v y - v y * Δ u y) =
      ∫ Q, (u Q * ⟪Gv Q, D.outwardNormal Q⟫_ℝ - v Q * ⟪Gu Q, D.outwardNormal Q⟫_ℝ)
        ∂D.surfaceMeasure := by
  let F : Euclid3 → Euclid3 := fun y ↦ u y • Gv y - v y • Gu y
  have hF_cd : ContDiffOn ℝ 1 F D.openSet := by
    have hGu_cd : ContDiffOn ℝ 1 Gu D.openSet :=
      (contDiffOn_gradReal D.isOpen_openSet hu_cd (by norm_num)).congr fun y hy ↦ (hGu_eq hy).symm
    have hGv_cd : ContDiffOn ℝ 1 Gv D.openSet :=
      (contDiffOn_gradReal D.isOpen_openSet hv_cd (by norm_num)).congr fun y hy ↦ (hGv_eq hy).symm
    exact ((hu_cd.of_le one_le_two).smul hGv_cd).sub ((hv_cd.of_le one_le_two).smul hGu_cd)
  have hF_c : ContinuousOn F (closure D.openSet) := (hu_c.smul hGv_c).sub (hv_c.smul hGu_c)
  have hdiv_eq : EqOn (fderivDivergence F) (fun y ↦ u y * Δ v y - v y * Δ u y) D.openSet := by
    intro y hy
    have hu2 : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt (D.isOpen_openSet.mem_nhds hy)
    have hv2 : ContDiffAt ℝ 2 v y := hv_cd.contDiffAt (D.isOpen_openSet.mem_nhds hy)
    have hF_ev : F =ᶠ[𝓝 y] fun z ↦ u z • gradReal v z - v z • gradReal u z :=
      Filter.eventually_of_mem (D.isOpen_openSet.mem_nhds hy) fun z hz ↦ by
        simp only [F, hGu_eq hz, hGv_eq hz]
    have hgu_d : DifferentiableAt ℝ (gradReal u) y :=
      ((contDiffOn_gradReal D.isOpen_openSet hu_cd (by norm_num)).contDiffAt
        (D.isOpen_openSet.mem_nhds hy)).differentiableAt one_ne_zero
    have hgv_d : DifferentiableAt ℝ (gradReal v) y :=
      ((contDiffOn_gradReal D.isOpen_openSet hv_cd (by norm_num)).contDiffAt
        (D.isOpen_openSet.mem_nhds hy)).differentiableAt one_ne_zero
    rw [fderivDivergence_eq_of_eventuallyEq hF_ev,
      fderivDivergence_sub_at ((hu2.differentiableAt (by norm_num)).fun_smul hgv_d)
        ((hv2.differentiableAt (by norm_num)).fun_smul hgu_d),
      fderivDivergence_smul_at (hu2.differentiableAt (by norm_num)) hgv_d,
      fderivDivergence_smul_at (hv2.differentiableAt (by norm_num)) hgu_d,
      fderivDivergence_gradReal_eq_laplacian hu2, fderivDivergence_gradReal_eq_laplacian hv2,
      real_inner_comm (gradReal v y) (gradReal u y)]
    ring
  have hF_div : IntegrableOn (fderivDivergence F) D.openSet volume :=
    hint.congr_fun hdiv_eq.symm D.isOpen_openSet.measurableSet
  rw [← setIntegral_congr_fun D.isOpen_openSet.measurableSet hdiv_eq,
    D.gaussGreen_of_contDiffOn hF_cd hF_c hF_div]
  refine integral_congr_ae (ae_of_all _ fun Q ↦ ?_)
  simp only [F, inner_sub_left, inner_smul_left, conj_trivial]

/-- Continuity of `Δ f` for a globally `C²` function on `ℝ³`. -/
private lemma continuous_laplacian_of_contDiff {f : Euclid3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hlap : Δ f = fun y ↦ ∑ i : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ f z (b i)) y (b i) :=
    funext fun y ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hf.fderiv_right (by norm_num)).differentiable one_ne_zero y)
  have hc : ∀ i : Fin 3, Continuous (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z (b i)) y (b i)) :=
    fun i ↦ (((hf.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hsum : (fun y ↦ ∑ i : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ f z (b i)) y (b i)) =
      fun y ↦ (fderiv ℝ (fun z ↦ fderiv ℝ f z (b 0)) y (b 0) +
        fderiv ℝ (fun z ↦ fderiv ℝ f z (b 1)) y (b 1)) +
        fderiv ℝ (fun z ↦ fderiv ℝ f z (b 2)) y (b 2) :=
    funext fun y ↦ Fin.sum_univ_three _
  rw [hlap, hsum]
  exact ((hc 0).add (hc 1)).add (hc 2)

/-- Integrability of `y ↦ Φ(y - x)` on `D.openSet`. -/
private lemma integrableOn_newtonianKernel3_sub (D : SmoothStarDomain) (x : Euclid3) :
    IntegrableOn (fun y ↦ TauCeti.newtonianKernel 3 (y - x)) D.openSet volume := by
  have hloc0 : IntegrableOn (TauCeti.newtonianKernel 3)
      ((fun z ↦ z - x) '' closure D.openSet) volume :=
    (TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
      (D.isCompact_closure_openSet.image (continuous_sub_right x))
  have hcomp : IntegrableOn (fun y ↦ TauCeti.newtonianKernel 3 (y - x))
      (closure D.openSet) volume := by
    have hmp := (measurePreserving_sub_right (volume : Measure Euclid3) x
      ).integrableOn_comp_preimage (f := TauCeti.newtonianKernel 3)
      (Homeomorph.subRight x).measurableEmbedding
      (s := (fun z ↦ z - x) '' closure D.openSet)
    rw [Set.preimage_image_eq _ sub_left_injective] at hmp
    exact hmp.mpr hloc0
  exact hcomp.mono_set subset_closure

/-- Part 1 of Green's representation: cutoff bump `u₁ = φ * u` supported inside `ball x (r / 2)`. -/
private lemma green_representation_part1 (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ D.openSet)
    {u : Euclid3 → ℝ} (hu_cd : ContDiffOn ℝ 2 u D.openSet)
    (φ : ContDiffBump x) (hφ_in : φ.rIn = r / 4) (hφ_out : φ.rOut = r / 2) :
    let u₁ : Euclid3 → ℝ := fun y ↦ φ y * u y
    ContDiff ℝ 2 u₁ ∧
    Continuous (Δ u₁) ∧
    IntegrableOn (fun y ↦ D.green x y * Δ u₁ y) D.openSet volume ∧
    ∫ y in D.openSet, D.green x y * Δ u₁ y = -u x := by
  intro u₁
  have hφ2 : ContDiff ℝ 2 (φ : Euclid3 → ℝ) := φ.contDiff (n := (2 : ℕ∞))
  have hcb_sub : closedBall x (r / 2) ⊆ D.openSet :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hφ_zero_out : ∀ y, y ∉ closedBall x (r / 2) → φ y = 0 := fun y hy ↦
    φ.zero_of_le_dist (by
      rw [hφ_out]; exact not_lt.mp fun h ↦ hy (ball_subset_closedBall h))
  have hu₁_cd : ContDiff ℝ 2 u₁ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ D.openSet
    · exact hφ2.contDiffAt.mul (hu_cd.contDiffAt (D.isOpen_openSet.mem_nhds hy))
    · have hnot : y ∉ closedBall x (r / 2) := fun h ↦ hy (hcb_sub h)
      have hev : u₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
        simp only [u₁, hφ_zero_out z hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hΔu₁_cont : Continuous (Δ u₁) := continuous_laplacian_of_contDiff hu₁_cd
  have hu₁_zero_out : ∀ y, y ∉ closedBall x (r / 2) → u₁ y = 0 := fun y hy ↦ by
    simp only [u₁, hφ_zero_out y hy, zero_mul]
  have hu₁_comp : HasCompactSupport u₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (r / 2))
      (fun y hy ↦ by_contra fun hnot ↦ hy (hu₁_zero_out y hnot))
  have hΔu₁_zero_out : ∀ y, y ∉ closedBall x (r / 2) → Δ u₁ y = 0 := fun y hy ↦ by
    have hev : u₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy) hu₁_zero_out
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]
  have hgu₁_zero_out : ∀ y, y ∉ closedBall x (r / 2) → gradReal u₁ y = 0 := fun y hy ↦
    gradReal_eq_zero_of_eventuallyEq_zero
      (Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy) hu₁_zero_out)
  have hnewt : ∫ y in D.openSet, TauCeti.newtonianKernel 3 (y - x) * Δ u₁ y = -u x := by
    have h1 := TauCeti.integral_laplacian_mul_newtonianKernel_sub (n := 3) (by norm_num)
      (by norm_num) hu₁_cd hu₁_comp x
    have hφx : φ x = 1 := φ.one_of_mem_closedBall (by
      rw [hφ_in]; exact mem_closedBall_self (by positivity))
    simp only [u₁, hφx, one_mul] at h1
    rw [← h1]
    have hcomm : (fun y ↦ TauCeti.newtonianKernel 3 (y - x) * Δ u₁ y) =
        fun y ↦ Δ u₁ y * TauCeti.newtonianKernel 3 (y - x) := funext fun y ↦ mul_comm _ _
    rw [hcomm, ← integral_indicator D.isOpen_openSet.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ D.openSet
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      dsimp only
      rw [hΔu₁_zero_out y (fun h ↦ hy (hcb_sub h)), zero_mul]
  have hcorr_int : ∫ y in D.openSet, D.greenCorrector x y * Δ u₁ y = 0 := by
    have hint12 : IntegrableOn
        (fun y ↦ D.greenCorrector x y * Δ u₁ y - u₁ y * Δ (D.greenCorrector x) y)
        D.openSet volume := by
      have hcont : ContinuousOn (fun y ↦ D.greenCorrector x y * Δ u₁ y) (closure D.openSet) :=
        (D.greenCorrector_continuousOn hx).mul hΔu₁_cont.continuousOn
      have heq : EqOn (fun y ↦ D.greenCorrector x y * Δ u₁ y - u₁ y * Δ (D.greenCorrector x) y)
          (fun y ↦ D.greenCorrector x y * Δ u₁ y) D.openSet := fun y hy ↦ by
        dsimp only
        rw [(D.greenCorrector_harmonicOnNhd hx y hy).2.self_of_nhds, Pi.zero_apply, mul_zero,
          sub_zero]
      exact ((hcont.integrableOn_compact D.isCompact_closure_openSet).mono_set
        subset_closure).congr_fun heq.symm D.isOpen_openSet.measurableSet
    have h2nd := D.gaussGreen_second_identity
      (u := D.greenCorrector x) (v := u₁) (Gu := D.greenCorrectorGrad x) (Gv := gradReal u₁)
      (fun y hy ↦ (D.greenCorrector_harmonicOnNhd hx y hy).1.contDiffWithinAt)
      hu₁_cd.contDiffOn (D.greenCorrector_continuousOn hx) hu₁_cd.continuous.continuousOn
      (D.greenCorrectorGrad_continuousOn hx)
      (contDiff_gradReal_of_le (m := 1) hu₁_cd (by norm_num)).continuous.continuousOn
      (D.gradReal_greenCorrector_eqOn hx) (fun _ _ ↦ rfl) hint12
    have hlhs :
        ∫ y in D.openSet, (D.greenCorrector x y * Δ u₁ y - u₁ y * Δ (D.greenCorrector x) y) =
          ∫ y in D.openSet, D.greenCorrector x y * Δ u₁ y :=
      setIntegral_congr_fun D.isOpen_openSet.measurableSet fun y hy ↦ by
        rw [(D.greenCorrector_harmonicOnNhd hx y hy).2.self_of_nhds, Pi.zero_apply, mul_zero,
          sub_zero]
    have hrhs : ∫ Q, (D.greenCorrector x Q * ⟪gradReal u₁ Q, D.outwardNormal Q⟫_ℝ -
        u₁ Q * ⟪D.greenCorrectorGrad x Q, D.outwardNormal Q⟫_ℝ) ∂D.surfaceMeasure = 0 := by
      rw [← D.setIntegral_frontier_eq_integral_surfaceMeasure]
      refine setIntegral_eq_zero_of_forall_eq_zero fun Q hQ ↦ ?_
      have hQnot : Q ∉ closedBall x (r / 2) := fun h ↦
        (D.isOpen_openSet.frontier_eq ▸ hQ).2 (hcb_sub h)
      rw [hu₁_zero_out Q hQnot, hgu₁_zero_out Q hQnot, inner_zero_left, mul_zero, zero_mul,
        sub_zero]
    linarith
  have hloc_newt : IntegrableOn (fun y ↦ TauCeti.newtonianKernel 3 (y - x)) D.openSet volume :=
    integrableOn_newtonianKernel3_sub D x
  obtain ⟨MΔ₁, hMΔ₁⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn
    hΔu₁_cont.continuousOn
  have hint_newt : IntegrableOn (fun y ↦ TauCeti.newtonianKernel 3 (y - x) * Δ u₁ y)
      D.openSet volume := by
    refine (hloc_newt.norm.mul_const MΔ₁).mono'
      (hloc_newt.aestronglyMeasurable.mul hΔu₁_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem D.isOpen_openSet.measurableSet] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hMΔ₁ y (subset_closure hy)) (norm_nonneg _)
  have hint_corr : IntegrableOn (fun y ↦ D.greenCorrector x y * Δ u₁ y) D.openSet volume :=
    (((D.greenCorrector_continuousOn hx).mul hΔu₁_cont.continuousOn).integrableOn_compact
      D.isCompact_closure_openSet).mono_set subset_closure
  have hsub : (fun y ↦ D.green x y * Δ u₁ y) =
      fun y ↦ TauCeti.newtonianKernel 3 (y - x) * Δ u₁ y - D.greenCorrector x y * Δ u₁ y := by
    ext y; rw [D.green_def, sub_mul]
  refine ⟨hu₁_cd, hΔu₁_cont, ?_, ?_⟩
  · rw [hsub]; exact hint_newt.sub hint_corr
  · rw [hsub, integral_sub hint_newt hint_corr, hnewt, hcorr_int, sub_zero]

/-- Part 2 of Green's representation: outer piece `u₂ = (1 - φ) * u` vanishing near `x`. -/
private lemma green_representation_part2 (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ D.openSet)
    {u : Euclid3 → ℝ} {Gu : Euclid3 → Euclid3}
    (hu_cd : ContDiffOn ℝ 2 u D.openSet) (hu_c : ContinuousOn u (closure D.openSet))
    (hGu_c : ContinuousOn Gu (closure D.openSet)) (hGu_eq : EqOn (gradReal u) Gu D.openSet)
    (φ : ContDiffBump x) (hφ_in : φ.rIn = r / 4) (hφ_out : φ.rOut = r / 2)
    (hΔu₂_int : IntegrableOn (Δ (fun y ↦ (1 - φ y) * u y)) D.openSet volume) :
    let u₂ : Euclid3 → ℝ := fun y ↦ (1 - φ y) * u y
    IntegrableOn (fun y ↦ D.green x y * Δ u₂ y) D.openSet volume ∧
    -∫ y in D.openSet, D.green x y * Δ u₂ y =
      -∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure := by
  intro u₂
  have hφ2 : ContDiff ℝ 2 (φ : Euclid3 → ℝ) := φ.contDiff (n := (2 : ℕ∞))
  have hcb_sub : closedBall x (r / 2) ⊆ D.openSet :=
    (closedBall_subset_ball (by linarith)).trans hball
  let Gu₂ : Euclid3 → Euclid3 := fun y ↦ (1 - φ y) • Gu y - u y • gradReal φ y
  let F : Euclid3 → Euclid3 := fun y ↦
    if y = x then 0 else u₂ y • D.greenGrad x y - D.green x y • Gu₂ y
  have hφ_one_in : ∀ y ∈ ball x (r / 4), φ y = 1 := fun y hy ↦
    φ.one_of_mem_closedBall (by rw [hφ_in]; exact ball_subset_closedBall hy)
  have hu₂_zero_in : ∀ y ∈ ball x (r / 4), u₂ y = 0 := fun y hy ↦ by
    simp only [u₂, hφ_one_in y hy, sub_self, zero_mul]
  have hGu₂_zero_in : ∀ y ∈ ball x (r / 4), Gu₂ y = 0 := fun y hy ↦ by
    have hφ_ev : (fun z ↦ φ z - 1) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ by
        dsimp only
        rw [hφ_one_in z hz, sub_self]
    have hgrad0 : gradReal φ y = 0 := by
      have h0 := gradReal_eq_zero_of_eventuallyEq_zero hφ_ev
      have h1 := gradReal_sub_at (hφ2.differentiable (by norm_num) y) (differentiableAt_const 1)
      have hgc : gradReal (fun _ : Euclid3 ↦ (1 : ℝ)) y = 0 := by
        ext j; simp [gradReal_apply, partialDerivReal_apply]
      rw [h1, hgc, sub_zero] at h0; exact h0
    simp only [Gu₂, hφ_one_in y hy, sub_self, zero_smul, hgrad0, smul_zero, sub_self]
  have hF_zero_in : ∀ y ∈ ball x (r / 4), F y = 0 := fun y hy ↦ by
    by_cases hyx : y = x
    · simp [F, hyx]
    · simp [F, hyx, hu₂_zero_in y hy, hGu₂_zero_in y hy]
  have hu₂_cd : ContDiffOn ℝ 2 u₂ D.openSet := (contDiff_const.sub hφ2).contDiffOn.mul hu_cd
  have hGu₂_eq : EqOn (gradReal u₂) Gu₂ D.openSet := fun y hy ↦ by
    have hu_d : DifferentiableAt ℝ u y :=
      (hu_cd.contDiffAt (D.isOpen_openSet.mem_nhds hy)).differentiableAt (by norm_num)
    have h1φ_d : DifferentiableAt ℝ (fun z ↦ 1 - φ z) y :=
      (differentiableAt_const (1 : ℝ)).fun_sub (hφ2.differentiable (by norm_num) y)
    have hgrad_1φ : gradReal (fun z ↦ 1 - φ z) y = -gradReal φ y := by
      rw [gradReal_sub_at (differentiableAt_const 1) (hφ2.differentiable (by norm_num) y)]
      have hgc : gradReal (fun _ : Euclid3 ↦ (1 : ℝ)) y = 0 := by
        ext j; simp [gradReal_apply, partialDerivReal_apply]
      rw [hgc, zero_sub]
    rw [show u₂ = fun z ↦ (1 - φ z) * u z from rfl, gradReal_mul_at h1φ_d hu_d, hgrad_1φ,
      hGu_eq hy]
    simp only [Gu₂, smul_neg, sub_eq_add_neg, add_comm]
  have hF_cd : ContDiffOn ℝ 1 F D.openSet := by
    intro y hy
    by_cases hyB : y ∈ ball x (r / 4)
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) hF_zero_in)).contDiffWithinAt
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self (by positivity))
      have hU : D.openSet \ {x} ∈ 𝓝 y :=
        (D.isOpen_openSet.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
      have hG_cd : ContDiffAt ℝ 2 (D.green x) y := (D.green_harmonicOnNhd hx y ⟨hy, hyx⟩).1
      have hGG_cd : ContDiffAt ℝ 1 (D.greenGrad x) y := by
        have h1 : ContDiffOn ℝ 1 (gradReal (D.green x)) (D.openSet \ {x}) :=
          contDiffOn_gradReal (D.isOpen_openSet.sdiff isClosed_singleton)
            (fun z hz ↦ (D.green_harmonicOnNhd hx z hz).1.contDiffWithinAt) (by norm_num)
        exact (h1.contDiffAt hU).congr_of_eventuallyEq
          (Filter.eventually_of_mem hU fun z hz ↦ (D.gradReal_green_eqOn hx hz).symm)
      have hGu₂_cd : ContDiffAt ℝ 1 Gu₂ y :=
        ((contDiffOn_gradReal D.isOpen_openSet hu₂_cd (by norm_num)).contDiffAt
          (D.isOpen_openSet.mem_nhds hy)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (D.isOpen_openSet.mem_nhds hy) fun z hz ↦ (hGu₂_eq hz).symm)
      have hF_ev : F =ᶠ[𝓝 y] fun z ↦ u₂ z • D.greenGrad x z - D.green x z • Gu₂ z :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hyx) fun z hz ↦ by
          simp only [F, show z ≠ x from hz, ↓reduceIte]
      exact ((((hu₂_cd.of_le one_le_two).contDiffAt (D.isOpen_openSet.mem_nhds hy)).smul
        hGG_cd).sub ((hG_cd.of_le one_le_two).smul hGu₂_cd)).congr_of_eventuallyEq hF_ev
        |>.contDiffWithinAt
  have hF_c : ContinuousOn F (closure D.openSet) := by
    intro y hy
    by_cases hyB : y ∈ ball x (r / 4)
    · exact (continuousAt_const.congr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) fun z hz ↦ (hF_zero_in z hz).symm)
        ).continuousWithinAt
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self (by positivity))
      have h1 : ContinuousOn (fun z ↦ u₂ z • D.greenGrad x z - D.green x z • Gu₂ z)
          (closure D.openSet \ {x}) := by
        have hu₂_c : ContinuousOn u₂ (closure D.openSet \ {x}) :=
          ((continuous_const.sub hφ2.continuous).continuousOn.mul hu_c).mono sdiff_subset
        have hGu₂_c : ContinuousOn Gu₂ (closure D.openSet \ {x}) :=
          (((continuous_const.sub hφ2.continuous).continuousOn.smul hGu_c).sub
            (hu_c.smul (contDiff_gradReal_of_le (m := 1) hφ2
              (by norm_num)).continuous.continuousOn)).mono sdiff_subset
        exact (hu₂_c.smul (D.greenGrad_continuousOn hx)).sub ((D.green_continuousOn hx).smul hGu₂_c)
      have hcl_nhd : closure D.openSet \ {x} ∈ 𝓝[closure D.openSet] y :=
        mem_nhdsWithin.mpr ⟨{x}ᶜ, isOpen_compl_singleton, hyx, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩⟩
      exact ((h1.continuousWithinAt ⟨hy, hyx⟩).mono_of_mem_nhdsWithin hcl_nhd).congr_of_eventuallyEq
        (Filter.eventually_of_mem hcl_nhd fun z hz ↦ by
          simp only [F, show z ≠ x from hz.2, ↓reduceIte])
        (by simp only [F, hyx, ↓reduceIte])
  have hdivF_eq : EqOn (fderivDivergence F) (fun y ↦ -(D.green x y * Δ u₂ y)) D.openSet := by
    intro y hy
    by_cases hyB : y ∈ ball x (r / 4)
    · have hdiv0 : fderivDivergence F y = 0 :=
        fderivDivergence_eq_zero_of_eventuallyEq_zero
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) hF_zero_in)
      have hu₂_ev : u₂ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) hu₂_zero_in
      dsimp only
      rw [hdiv0, (laplacian_congr_nhds hu₂_ev).eq_of_nhds, laplacian_const, Pi.zero_apply,
        mul_zero, neg_zero]
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self (by positivity))
      have hU : D.openSet \ {x} ∈ 𝓝 y :=
        (D.isOpen_openSet.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
      have hG2 : ContDiffAt ℝ 2 (D.green x) y := (D.green_harmonicOnNhd hx y ⟨hy, hyx⟩).1
      have hu₂2 : ContDiffAt ℝ 2 u₂ y := hu₂_cd.contDiffAt (D.isOpen_openSet.mem_nhds hy)
      have hF_ev : F =ᶠ[𝓝 y]
          fun z ↦ u₂ z • gradReal (D.green x) z - D.green x z • gradReal u₂ z :=
        Filter.eventually_of_mem hU fun z hz ↦ by
          simp only [F, show z ≠ x from hz.2, ↓reduceIte, D.gradReal_green_eqOn hx hz, hGu₂_eq hz.1]
      have hgG_d : DifferentiableAt ℝ (gradReal (D.green x)) y :=
        ((contDiffOn_gradReal (D.isOpen_openSet.sdiff isClosed_singleton)
          (fun z hz ↦ (D.green_harmonicOnNhd hx z hz).1.contDiffWithinAt)
          (by norm_num)).contDiffAt hU).differentiableAt one_ne_zero
      have hgu₂_d : DifferentiableAt ℝ (gradReal u₂) y :=
        ((contDiffOn_gradReal D.isOpen_openSet hu₂_cd (by norm_num)).contDiffAt
          (D.isOpen_openSet.mem_nhds hy)).differentiableAt one_ne_zero
      dsimp only
      rw [fderivDivergence_eq_of_eventuallyEq hF_ev,
        fderivDivergence_sub_at ((hu₂2.differentiableAt (by norm_num)).fun_smul hgG_d)
          ((hG2.differentiableAt (by norm_num)).fun_smul hgu₂_d),
        fderivDivergence_smul_at (hu₂2.differentiableAt (by norm_num)) hgG_d,
        fderivDivergence_smul_at (hG2.differentiableAt (by norm_num)) hgu₂_d,
        fderivDivergence_gradReal_eq_laplacian hG2, fderivDivergence_gradReal_eq_laplacian hu₂2,
        (D.green_harmonicOnNhd hx y ⟨hy, hyx⟩).2.self_of_nhds, Pi.zero_apply,
        real_inner_comm (gradReal (D.green x) y) (gradReal u₂ y)]
      ring
  have hGΔu₂_int : IntegrableOn (fun y ↦ D.green x y * Δ u₂ y) D.openSet volume := by
    have hG_m : AEStronglyMeasurable (D.green x) (volume.restrict D.openSet) := by
      have h1 : AEStronglyMeasurable (D.green x) (volume.restrict (D.openSet \ {x})) :=
        ((D.green_continuousOn hx).mono (sdiff_subset_sdiff_left subset_closure)
          ).aestronglyMeasurable (D.isOpen_openSet.sdiff isClosed_singleton).measurableSet
      have hset : (D.openSet \ {x}) =ᵐ[volume] D.openSet :=
        ae_eq_set.mpr ⟨by simp,
          measure_mono_null (fun y hy ↦ by_contra fun h ↦ hy.2 ⟨hy.1, h⟩) (measure_singleton x)⟩
      rwa [Measure.restrict_congr_set hset] at h1
    refine (hΔu₂_int.norm.const_mul (Real.pi * r)⁻¹).mono'
      (hG_m.mul hΔu₂_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem D.isOpen_openSet.measurableSet] with y hy
    by_cases hyB : y ∈ ball x (r / 4)
    · have hu₂_ev : u₂ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) hu₂_zero_in
      rw [(laplacian_congr_nhds hu₂_ev).eq_of_nhds, laplacian_const, Pi.zero_apply,
        mul_zero, norm_zero]
      positivity [Real.pi_pos]
    · have hyr : r / 4 ≤ ‖y - x‖ := by simpa [mem_ball, dist_eq_norm] using hyB
      have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self (by positivity))
      rw [norm_mul, Real.norm_of_nonneg (D.green_nonneg hx (subset_closure hy) hyx)]
      have hGle : D.green x y ≤ (Real.pi * r)⁻¹ := by
        calc D.green x y ≤ TauCeti.newtonianKernel 3 (y - x) :=
              D.green_le_newtonianKernel hx (subset_closure hy)
          _ = (4 * Real.pi * ‖y - x‖)⁻¹ := TauCeti.newtonianKernel_three _
          _ ≤ (4 * Real.pi * (r / 4))⁻¹ :=
              inv_anti₀ (by positivity [Real.pi_pos]) (by nlinarith [Real.pi_pos])
          _ = (Real.pi * r)⁻¹ := by ring
      exact mul_le_mul_of_nonneg_right hGle (norm_nonneg _)
  refine ⟨hGΔu₂_int, ?_⟩
  have hF_div : IntegrableOn (fderivDivergence F) D.openSet volume :=
    hGΔu₂_int.neg.congr_fun hdivF_eq.symm D.isOpen_openSet.measurableSet
  have hgg := D.gaussGreen_of_contDiffOn hF_cd hF_c hF_div
  rw [setIntegral_congr_fun D.isOpen_openSet.measurableSet hdivF_eq, integral_neg] at hgg
  rw [hgg, ← D.setIntegral_frontier_eq_integral_surfaceMeasure,
    ← D.setIntegral_frontier_eq_integral_surfaceMeasure, ← integral_neg]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun Q hQ ↦ ?_
  have hQne : Q ≠ x := fun h ↦ (D.isOpen_openSet.frontier_eq ▸ hQ).2 (h ▸ hx)
  have hQnot : Q ∉ closedBall x (r / 2) := fun h ↦
    (D.isOpen_openSet.frontier_eq ▸ hQ).2 (hcb_sub h)
  have hφ0 : φ Q = 0 := φ.zero_of_le_dist (by
    rw [hφ_out]; exact not_lt.mp fun h ↦ hQnot (ball_subset_closedBall h))
  simp only [F, hQne, ↓reduceIte, u₂, hφ0, sub_zero, one_mul, D.green_eq_zero_frontier hx hQ,
    zero_smul, sub_zero, inner_smul_left, conj_trivial, D.poissonKernel_def]
  ring

/-- **Green's representation formula** on a `SmoothStarDomain` for `u ∈ C²(D) ∩ C¹(closure D)`
with `Δ u ∈ L¹(D)`. -/
theorem SmoothStarDomain.green_representation (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {u : Euclid3 → ℝ} {Gu : Euclid3 → Euclid3}
    (hu_cd : ContDiffOn ℝ 2 u D.openSet) (hu_c : ContinuousOn u (closure D.openSet))
    (hGu_c : ContinuousOn Gu (closure D.openSet)) (hGu_eq : EqOn (gradReal u) Gu D.openSet)
    (hΔ_int : IntegrableOn (Δ u) D.openSet volume) :
    u x = ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure -
      ∫ y in D.openSet, D.green x y * Δ u y := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp D.isOpen_openSet x hx
  let φ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  obtain ⟨hu₁_cd, hΔu₁_cont, hGΔu₁_int, hpart1⟩ :=
    green_representation_part1 D hx hr hball hu_cd φ rfl rfl
  let u₁ : Euclid3 → ℝ := fun y ↦ φ y * u y
  let u₂ : Euclid3 → ℝ := fun y ↦ (1 - φ y) * u y
  have hu₂_cd : ContDiffOn ℝ 2 u₂ D.openSet :=
    (contDiff_const.sub (φ.contDiff (n := (2 : ℕ∞)))).contDiffOn.mul hu_cd
  have hΔ_add : EqOn (Δ u) (fun y ↦ Δ u₁ y + Δ u₂ y) D.openSet := fun y hy ↦ by
    have hsum : u = fun z ↦ u₁ z + u₂ z := by ext z; simp only [u₁, u₂]; ring
    have h1 := hu₁_cd.contDiffAt (x := y)
    have h2 := hu₂_cd.contDiffAt (D.isOpen_openSet.mem_nhds hy)
    conv_lhs => rw [hsum]
    exact h1.laplacian_add h2
  have hΔu₂_int : IntegrableOn (Δ u₂) D.openSet volume := by
    have h1 : IntegrableOn (Δ u₁) D.openSet volume :=
      (hΔu₁_cont.continuousOn.integrableOn_compact D.isCompact_closure_openSet).mono_set
        subset_closure
    have heq : EqOn (Δ u₂) (fun y ↦ Δ u y - Δ u₁ y) D.openSet := fun y hy ↦ by
      linarith [hΔ_add hy]
    exact (hΔ_int.sub h1).congr_fun heq.symm D.isOpen_openSet.measurableSet
  obtain ⟨hGΔu₂_int, hpart2⟩ :=
    green_representation_part2 D hx hr hball hu_cd hu_c hGu_c hGu_eq φ rfl rfl hΔu₂_int
  have hsum_int : ∫ y in D.openSet, D.green x y * Δ u y =
      (∫ y in D.openSet, D.green x y * Δ u₁ y) + ∫ y in D.openSet, D.green x y * Δ u₂ y := by
    rw [← integral_add hGΔu₁_int hGΔu₂_int]
    refine setIntegral_congr_fun D.isOpen_openSet.measurableSet fun y hy ↦ ?_
    rw [hΔ_add hy, mul_add]
  linarith

/-- The Poisson kernel integrates to `1` against `D.surfaceMeasure`. -/
theorem SmoothStarDomain.integral_poissonKernel (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : ∫ Q, D.poissonKernel x Q ∂D.surfaceMeasure = 1 := by
  have hΔ1 : ∀ y : Euclid3, Δ (fun _ : Euclid3 ↦ (1 : ℝ)) y = 0 := fun y ↦
    (harmonicAt_const (1 : ℝ) (x := y)).2.eq_of_nhds
  have h := D.green_representation hx (u := fun _ ↦ (1 : ℝ)) (Gu := fun _ ↦ (0 : Euclid3))
    contDiffOn_const continuousOn_const continuousOn_const
    (fun y _ ↦ by ext j; simp [gradReal_apply, partialDerivReal_apply])
    (by
      have heq : EqOn (Δ (fun _ : Euclid3 ↦ (1 : ℝ))) (fun _ ↦ (0 : ℝ)) D.openSet := fun y _ ↦
        hΔ1 y
      exact integrableOn_zero.congr_fun heq.symm D.isOpen_openSet.measurableSet)
  have hzero : ∫ y in D.openSet, D.green x y * Δ (fun _ : Euclid3 ↦ (1 : ℝ)) y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ by rw [hΔ1 y, mul_zero]
  simp only [mul_one, hzero, sub_zero] at h
  exact h.symm

/-- Harmonic measure `ω_D^x` is a probability measure on `ℝ³`. -/
theorem SmoothStarDomain.harmonicMeasure_univ (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : D.harmonicMeasure x univ = 1 := by
  rw [harmonicMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (D.poissonKernel x) D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn (D.poissonKernel_continuousOn hx)
  have hnn : 0 ≤ᵐ[D.surfaceMeasure] D.poissonKernel x := by
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun Q hQ ↦ ?_) D.surfaceMeasure_compl_frontier
    intro hfr; exact hQ (D.poissonKernel_nonneg hx hfr)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, D.integral_poissonKernel hx,
    ENNReal.ofReal_one]

/-- Harmonic measure is a probability measure. -/
lemma SmoothStarDomain.isProbabilityMeasure_harmonicMeasure (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) : IsProbabilityMeasure (D.harmonicMeasure x) :=
  ⟨D.harmonicMeasure_univ hx⟩

/-- Real measure of any measurable set under `D.harmonicMeasure x` equals the set integral of
`D.poissonKernel x`. -/
theorem SmoothStarDomain.harmonicMeasure_real_apply (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {s : Set Euclid3} (hs : MeasurableSet s) :
    (D.harmonicMeasure x s).toReal = ∫ Q in s, D.poissonKernel x Q ∂D.surfaceMeasure := by
  rw [harmonicMeasure_def, withDensity_apply _ hs]
  have hint : IntegrableOn (D.poissonKernel x) s D.surfaceMeasure :=
    (D.integrable_surfaceMeasure_of_continuousOn (D.poissonKernel_continuousOn hx)).integrableOn
  have hnn_all : 0 ≤ᵐ[D.surfaceMeasure] D.poissonKernel x := by
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun Q hQ ↦ ?_) D.surfaceMeasure_compl_frontier
    intro hfr; exact hQ (D.poissonKernel_nonneg hx hfr)
  have hnn : 0 ≤ᵐ[D.surfaceMeasure.restrict s] D.poissonKernel x := ae_restrict_of_ae hnn_all
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- **Poisson integral representation** for every harmonic function on `D` continuous on
`closure D`. -/
theorem SmoothStarDomain.harmonic_eq_integral_poissonKernel (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {u : Euclid3 → ℝ}
    (hu : HarmonicOnNhd u D.openSet) (huc : ContinuousOn u (closure D.openSet)) :
    u x = ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure := by
  let uFr : C(frontier D.openSet, ℝ) :=
    ⟨fun Q ↦ u Q, (huc.mono frontier_subset_closure).domRestrict⟩
  obtain ⟨f, hf_eq⟩ := uFr.exists_restrict_eq isClosed_frontier
  have hf_fr : ∀ Q ∈ frontier D.openSet, f Q = u Q := fun Q hQ ↦ by
    have := congrArg (fun g : C(frontier D.openSet, ℝ) ↦ g ⟨Q, hQ⟩) hf_eq
    exact this
  have happrox : ∀ ε > 0, |u x - ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure| ≤ 2 * ε := by
    intro ε hε
    have huc_ball : UniformContinuousOn f (closedBall (0 : Euclid3) (D.rMax + 2)) :=
      (isCompact_closedBall 0 (D.rMax + 2)).uniformContinuousOn_of_continuous
        f.continuous.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc_ball ε hε
    set ρ_out : ℝ := min (δ / 2) 1
    have hρ_pos : 0 < ρ_out := lt_min (by positivity) zero_lt_one
    let ρ : ContDiffBump (0 : Euclid3) := ⟨ρ_out / 2, ρ_out, by positivity, by linarith⟩
    let g : Euclid3 → ℝ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    have hg_cd : ContDiff ℝ ∞ g :=
      ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ρ.contDiff_normed f.continuous.locallyIntegrable
    have hg_close : ∀ Q ∈ frontier D.openSet, |g Q - u Q| ≤ ε := fun Q hQ ↦ by
      rw [← hf_fr Q hQ, ← Real.dist_eq]
      refine ρ.dist_normed_convolution_le f.continuous.aestronglyMeasurable fun z hz ↦ ?_
      have hQ_norm : ‖Q‖ ≤ D.rMax := D.norm_le_rMax_of_mem_frontier hQ
      have hQ_cb : Q ∈ closedBall (0 : Euclid3) (D.rMax + 2) := by
        rw [mem_closedBall_zero_iff]; linarith
      have hz_cb : z ∈ closedBall (0 : Euclid3) (D.rMax + 2) := by
        rw [mem_closedBall_zero_iff]
        have h1 : dist z Q < ρ_out := hz
        have h2 : ρ_out ≤ 1 := min_le_right _ _
        have h3 := dist_triangle z Q 0
        rw [dist_zero_right, dist_zero_right] at h3
        linarith
      have hdist_lt : dist z Q < δ := lt_of_lt_of_le hz ((min_le_left _ _).trans (by linarith))
      exact (hδ z hz_cb Q hQ_cb hdist_lt).le
    obtain ⟨v, Gv, hv_h, hv_c, hv_fr, hGv_c, hGv_eq⟩ :=
      PaperLib.Analysis.PDE.exists_harmonic_grad_continuousOn_closure_smoothStarDomain D hg_cd
    have hv_rep : v x = ∫ Q, D.poissonKernel x Q * g Q ∂D.surfaceMeasure := by
      have h1 := D.green_representation hx (u := v) (Gu := Gv)
        (fun y hy ↦ (hv_h y hy).1.contDiffWithinAt) hv_c hGv_c hGv_eq
        (integrableOn_zero.congr_fun (fun y hy ↦ ((hv_h y hy).2.self_of_nhds).symm)
          D.isOpen_openSet.measurableSet)
      have hΔ0 : ∫ y in D.openSet, D.green x y * Δ v y = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
          rw [(hv_h y hy).2.self_of_nhds, Pi.zero_apply, mul_zero]
      rw [hΔ0, sub_zero, ← D.setIntegral_frontier_eq_integral_surfaceMeasure] at h1
      rw [h1, ← D.setIntegral_frontier_eq_integral_surfaceMeasure]
      exact setIntegral_congr_fun isClosed_frontier.measurableSet fun Q hQ ↦ by rw [hv_fr hQ]
    have hdiff_x : |u x - v x| ≤ ε := by
      have h := D.harmonic_abs_le_of_frontier (hu.sub hv_h) (huc.sub hv_c) (fun Q hQ ↦ by
        simp only [Pi.sub_apply, hv_fr hQ]
        rw [abs_sub_comm]; exact hg_close Q hQ) x (subset_closure hx)
      simpa using h
    have hint_g : Integrable (fun Q ↦ D.poissonKernel x Q * g Q) D.surfaceMeasure :=
      D.integrable_surfaceMeasure_of_continuousOn
        ((D.poissonKernel_continuousOn hx).mul hg_cd.continuous.continuousOn)
    have hint_u : Integrable (fun Q ↦ D.poissonKernel x Q * u Q) D.surfaceMeasure :=
      D.integrable_surfaceMeasure_of_continuousOn
        ((D.poissonKernel_continuousOn hx).mul (huc.mono frontier_subset_closure))
    have hdiff_int : |v x - ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure| ≤ ε := by
      rw [hv_rep, ← integral_sub hint_g hint_u]
      calc |∫ Q, (D.poissonKernel x Q * g Q - D.poissonKernel x Q * u Q) ∂D.surfaceMeasure|
          ≤ ∫ Q, |D.poissonKernel x Q * g Q - D.poissonKernel x Q * u Q| ∂D.surfaceMeasure :=
            abs_integral_le_integral_abs
        _ ≤ ∫ Q, D.poissonKernel x Q * ε ∂D.surfaceMeasure := by
            rw [← D.setIntegral_frontier_eq_integral_surfaceMeasure,
              ← D.setIntegral_frontier_eq_integral_surfaceMeasure]
            refine setIntegral_mono_on ?_ ?_ isClosed_frontier.measurableSet fun Q hQ ↦ ?_
            · exact (hint_g.sub hint_u).abs.integrableOn
            · exact ((D.integrable_surfaceMeasure_of_continuousOn
                (D.poissonKernel_continuousOn hx)).mul_const ε).integrableOn
            · rw [← mul_sub, abs_mul, abs_of_nonneg (D.poissonKernel_nonneg hx hQ)]
              exact mul_le_mul_of_nonneg_left (hg_close Q hQ) (D.poissonKernel_nonneg hx hQ)
        _ = ε := by rw [integral_mul_const, D.integral_poissonKernel hx, one_mul]
    calc |u x - ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure|
        = |(u x - v x) + (v x - ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure)| := by ring_nf
      _ ≤ |u x - v x| + |v x - ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure| := abs_add_le _ _
      _ ≤ 2 * ε := by linarith
  have hzero : |u x - ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure| = 0 := by
    by_contra hne
    have hpos : 0 < |u x - ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    linarith [happrox (|u x - ∫ Q, D.poissonKernel x Q * u Q ∂D.surfaceMeasure| / 4) (by linarith)]
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

end

end MeasureTheory
