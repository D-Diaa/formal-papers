/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelGreen
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetry of Green's Function, Energy Identity, and Rellich Identities

For a smooth star-shaped domain `D : SmoothStarDomain` in $\mathbb{R}^3$, this module proves:
- `SmoothStarDomain.green_symm`: symmetry $G_D(x, y) = G_D(y, x)$ via smooth pole cutoffs and
  Green's second identity;
- `SmoothStarDomain.green_energy_eq`: the Green energy identity
  $2 \int_D G_D(x, y) \|\nabla h(y)\|^2 \, dy = \int_{\partial D} k_x(Q) (h(Q) - h(x))^2 \, d\sigma$
  for harmonic $h$;
- `SmoothStarDomain.rellich_global_identity` and
  `SmoothStarDomain.rellich_global_normal_le_tangential`: the global Rellich identity and
  normal-by-tangential $L^2(\partial D)$ control with explicit constants depending only on
  `(D.rMin, D.rMax, D.M)`;
- `SmoothStarDomain.rellich_local_poissonKernel_sq_le`: the localized Rellich inequality for the
  Poisson kernel $k_x$ against any smooth cutoff $\eta$ vanishing near the pole $x$.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ContDiff Laplacian NNReal ENNReal

namespace MeasureTheory

public section

/-! ### Section 1: Pointwise Hessian Symmetry and Rellich Divergence Identity -/

/-- Symmetry of the Hessian written via `gradReal`: for `C²` scalar functions on `ℝ³`,
`⟪fderiv ℝ (gradReal u) y v, w⟫_ℝ = ⟪fderiv ℝ (gradReal u) y w, v⟫_ℝ`. -/
lemma inner_fderiv_gradReal_comm {u : Euclid3 → ℝ} {y : Euclid3}
    (hu : ContDiffAt ℝ 2 u y) (v w : Euclid3) :
    ⟪fderiv ℝ (gradReal u) y v, w⟫_ℝ = ⟪fderiv ℝ (gradReal u) y w, v⟫_ℝ := by
  have hgu_d : DifferentiableAt ℝ (gradReal u) y := by
    obtain ⟨U, hU_nhd, hU⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hyV⟩ := _root_.mem_nhds_iff.mp hU_nhd
    exact ((contDiffOn_gradReal hVo (hU.mono hVU) (by norm_num)).contDiffAt
      (hVo.mem_nhds hyV)).differentiableAt one_ne_zero
  have hf_d : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hinner_eq : ∀ a b : Euclid3,
      ⟪fderiv ℝ (gradReal u) y a, b⟫_ℝ = fderiv ℝ (fderiv ℝ u) y a b := fun a b ↦ by
    have hfun : (fun z ↦ ⟪b, gradReal u z⟫_ℝ) = fun z ↦ fderiv ℝ u z b := by
      ext z; rw [real_inner_comm, inner_gradReal_eq_fderiv]
    have h1 : fderiv ℝ (fun z ↦ ⟪b, gradReal u z⟫_ℝ) y a = ⟪b, fderiv ℝ (gradReal u) y a⟫_ℝ := by
      have hfd : HasFDerivAt (fun z ↦ ⟪b, gradReal u z⟫_ℝ)
          ((innerSL ℝ b).comp (fderiv ℝ (gradReal u) y)) y :=
        (innerSL ℝ b).hasFDerivAt.comp y hgu_d.hasFDerivAt
      simpa using congrArg (fun L : Euclid3 →L[ℝ] ℝ ↦ L a) hfd.fderiv
    have h2 : fderiv ℝ (fun z ↦ fderiv ℝ u z b) y a = fderiv ℝ (fderiv ℝ u) y a b := by
      have hfd : HasFDerivAt (fun z ↦ fderiv ℝ u z b)
          ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ u) y)) y :=
        (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp y hf_d.hasFDerivAt
      simpa using congrArg (fun L : Euclid3 →L[ℝ] ℝ ↦ L a) hfd.fderiv
    rw [real_inner_comm, ← h1, hfun, h2]
  rw [hinner_eq v w, hinner_eq w v]
  exact (hu.isSymmSndFDerivAt (by simp)).eq v w

/-- **Pointwise Rellich divergence identity**: for `u` `C²` at `y` with `Δ u y = 0` and `V`
differentiable at `y`, the Rellich flux
`R(z) = ‖∇u(z)‖² V(z) - 2 ⟪V(z), ∇u(z)⟫ ∇u(z)` has divergence
`(div V)(y) ‖∇u(y)‖² - 2 ⟪(DV)(y)(∇u(y)), ∇u(y)⟫`. -/
lemma fderivDivergence_rellich_at {u : Euclid3 → ℝ} {V : Euclid3 → Euclid3} {y : Euclid3}
    (hu : ContDiffAt ℝ 2 u y) (hΔ : Δ u y = 0) (hV : DifferentiableAt ℝ V y) :
    fderivDivergence
        (fun z ↦ ‖gradReal u z‖ ^ 2 • V z - (2 * ⟪V z, gradReal u z⟫_ℝ) • gradReal u z) y =
      fderivDivergence V y * ‖gradReal u y‖ ^ 2 -
        2 * ⟪fderiv ℝ V y (gradReal u y), gradReal u y⟫_ℝ := by
  have hgu_d : DifferentiableAt ℝ (gradReal u) y := by
    obtain ⟨U, hU_nhd, hU⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨V', hVU, hVo, hyV⟩ := _root_.mem_nhds_iff.mp hU_nhd
    exact ((contDiffOn_gradReal hVo (hU.mono hVU) (by norm_num)).contDiffAt
      (hVo.mem_nhds hyV)).differentiableAt one_ne_zero
  have hnsq_eq : (fun z ↦ ‖gradReal u z‖ ^ 2) = fun z ↦ ⟪gradReal u z, gradReal u z⟫_ℝ := by
    ext z; exact (real_inner_self_eq_norm_sq _).symm
  have hnsq_hfd : HasFDerivAt (fun z ↦ ‖gradReal u z‖ ^ 2)
      ((innerSL ℝ (gradReal u y)).comp (fderiv ℝ (gradReal u) y) +
        (innerSL ℝ (gradReal u y)).comp (fderiv ℝ (gradReal u) y)) y := by
    rw [hnsq_eq]
    have h := hgu_d.hasFDerivAt.inner ℝ hgu_d.hasFDerivAt
    refine h.congr_fderiv ?_
    ext w
    simp [innerSL_apply_apply, real_inner_comm]
  have hnsq_d : DifferentiableAt ℝ (fun z ↦ ‖gradReal u z‖ ^ 2) y := hnsq_hfd.differentiableAt
  have hnsq_fderiv : ∀ w : Euclid3,
      fderiv ℝ (fun z ↦ ‖gradReal u z‖ ^ 2) y w =
        2 * ⟪gradReal u y, fderiv ℝ (gradReal u) y w⟫_ℝ := fun w ↦ by
    rw [hnsq_hfd.fderiv]; simp [innerSL_apply_apply]; ring
  have hinn_hfd : HasFDerivAt (fun z ↦ 2 * ⟪V z, gradReal u z⟫_ℝ)
      ((2 : ℝ) • ((innerSL ℝ (V y)).comp (fderiv ℝ (gradReal u) y) +
        (innerSL ℝ (gradReal u y)).comp (fderiv ℝ V y))) y := by
    have h := (hV.hasFDerivAt.inner ℝ hgu_d.hasFDerivAt).const_mul (2 : ℝ)
    refine h.congr_fderiv ?_
    ext w
    simp [innerSL_apply_apply, real_inner_comm]
    ring
  have hinn_d : DifferentiableAt ℝ (fun z ↦ 2 * ⟪V z, gradReal u z⟫_ℝ) y :=
    hinn_hfd.differentiableAt
  have hinn_fderiv : ∀ w : Euclid3,
      fderiv ℝ (fun z ↦ 2 * ⟪V z, gradReal u z⟫_ℝ) y w =
        2 * (⟪V y, fderiv ℝ (gradReal u) y w⟫_ℝ + ⟪gradReal u y, fderiv ℝ V y w⟫_ℝ) := fun w ↦ by
    rw [hinn_hfd.fderiv]; simp [innerSL_apply_apply]; ring
  rw [fderivDivergence_sub_at (hnsq_d.fun_smul hV) (hinn_d.fun_smul hgu_d),
    fderivDivergence_smul_at hnsq_d hV, fderivDivergence_smul_at hinn_d hgu_d,
    fderivDivergence_gradReal_eq_laplacian hu, hΔ, mul_zero, add_zero,
    inner_gradReal_eq_fderiv, inner_gradReal_eq_fderiv,
    hnsq_fderiv (V y), hinn_fderiv (gradReal u y),
    real_inner_comm (fderiv ℝ (gradReal u) y (V y)) (gradReal u y),
    inner_fderiv_gradReal_comm hu (V y) (gradReal u y),
    real_inner_comm (V y) (fderiv ℝ (gradReal u) y (gradReal u y)),
    real_inner_comm (fderiv ℝ V y (gradReal u y)) (gradReal u y)]
  ring

/-! ### Section 2: Symmetry of Green's Function and Energy Identity -/

/-- Auxiliary pole-cutoff data `(g_x, G_x)` for `G_D(x, ·)` vanishing on `ball x (r / 4)`. -/
private lemma green_cutoff_data (D : SmoothStarDomain) {x : Euclid3} (hx : x ∈ D.openSet)
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ D.openSet)
    (φ : ContDiffBump x) (hφ_in : φ.rIn = r / 4) (hφ_out : φ.rOut = r / 2) :
    let g : Euclid3 → ℝ := fun z ↦ if z = x then 0 else (1 - φ z) * D.green x z
    let G : Euclid3 → Euclid3 := fun z ↦
      if z = x then 0 else (1 - φ z) • D.greenGrad x z - D.green x z • gradReal φ z
    ContDiffOn ℝ 2 g D.openSet ∧
    ContinuousOn g (closure D.openSet) ∧
    ContinuousOn G (closure D.openSet) ∧
    EqOn (gradReal g) G D.openSet ∧
    IntegrableOn (Δ g) D.openSet volume ∧
    (∀ Q ∈ frontier D.openSet, g Q = 0) ∧
    (∀ z ∈ D.openSet, z ∉ closedBall x (r / 2) → g z = D.green x z ∧ Δ g z = 0) := by
  intro g G
  have hφ2 : ContDiff ℝ 2 (φ : Euclid3 → ℝ) := φ.contDiff (n := (2 : ℕ∞))
  have hcb_sub : closedBall x (r / 2) ⊆ D.openSet :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hφ_one : ∀ z ∈ ball x (r / 4), φ z = 1 := fun z hz ↦
    φ.one_of_mem_closedBall (by rw [hφ_in]; exact ball_subset_closedBall hz)
  have hφ_zero : ∀ z, z ∉ closedBall x (r / 2) → φ z = 0 := fun z hz ↦
    φ.zero_of_le_dist (by rw [hφ_out]; exact not_lt.mp fun h ↦ hz (ball_subset_closedBall h))
  have hg_zero_in : ∀ z ∈ ball x (r / 4), g z = 0 := fun z hz ↦ by
    by_cases hzx : z = x
    · simp [g, hzx]
    · simp [g, hzx, hφ_one z hz]
  have hG_zero_in : ∀ z ∈ ball x (r / 4), G z = 0 := fun z hz ↦ by
    by_cases hzx : z = x
    · simp [G, hzx]
    · have hφ_ev : (fun w ↦ φ w - 1) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
          dsimp only; rw [hφ_one w hw, sub_self]
      have hgrad0 : gradReal φ z = 0 := by
        have h0 := gradReal_eq_zero_of_eventuallyEq_zero hφ_ev
        have h1 := gradReal_sub_at (hφ2.differentiable (by norm_num) z) (differentiableAt_const 1)
        have hgc : gradReal (fun _ : Euclid3 ↦ (1 : ℝ)) z = 0 := by
          ext j; simp [gradReal_apply, partialDerivReal_apply]
        rw [h1, hgc, sub_zero] at h0; exact h0
      simp [G, hzx, hφ_one z hz, hgrad0]
  have hg_cd : ContDiffOn ℝ 2 g D.openSet := by
    intro z hz
    by_cases hzB : z ∈ ball x (r / 4)
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzB) hg_zero_in)).contDiffWithinAt
    · have hzx : z ≠ x := fun h ↦ hzB (h ▸ mem_ball_self (by positivity))
      have hev : g =ᶠ[𝓝 z] fun w ↦ (1 - φ w) * D.green x w :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hzx) fun w hw ↦ by
          simp only [g, show w ≠ x from hw, ↓reduceIte]
      exact (((contDiffAt_const.sub hφ2.contDiffAt).mul
        (D.green_harmonicOnNhd hx z ⟨hz, hzx⟩).1).congr_of_eventuallyEq hev).contDiffWithinAt
  have hg_c : ContinuousOn g (closure D.openSet) := by
    intro z hz
    by_cases hzB : z ∈ ball x (r / 4)
    · exact (continuousAt_const.congr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzB) fun w hw ↦ (hg_zero_in w hw).symm)
        ).continuousWithinAt
    · have hzx : z ≠ x := fun h ↦ hzB (h ▸ mem_ball_self (by positivity))
      have h1 : ContinuousOn (fun w ↦ (1 - φ w) * D.green x w) (closure D.openSet \ {x}) :=
        ((continuous_const.sub hφ2.continuous).continuousOn.mono sdiff_subset).mul
          (D.green_continuousOn hx)
      have hcl_nhd : closure D.openSet \ {x} ∈ 𝓝[closure D.openSet] z :=
        mem_nhdsWithin.mpr ⟨{x}ᶜ, isOpen_compl_singleton, hzx, fun w ⟨hw1, hw2⟩ ↦ ⟨hw2, hw1⟩⟩
      exact ((h1.continuousWithinAt ⟨hz, hzx⟩).mono_of_mem_nhdsWithin hcl_nhd).congr_of_eventuallyEq
        (Filter.eventually_of_mem hcl_nhd fun w hw ↦ by
          simp only [g, show w ≠ x from hw.2, ↓reduceIte])
        (by simp only [g, hzx, ↓reduceIte])
  have hG_c : ContinuousOn G (closure D.openSet) := by
    intro z hz
    by_cases hzB : z ∈ ball x (r / 4)
    · exact (continuousAt_const.congr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzB) fun w hw ↦ (hG_zero_in w hw).symm)
        ).continuousWithinAt
    · have hzx : z ≠ x := fun h ↦ hzB (h ▸ mem_ball_self (by positivity))
      have h1 : ContinuousOn (fun w ↦ (1 - φ w) • D.greenGrad x w - D.green x w • gradReal φ w)
          (closure D.openSet \ {x}) :=
        (((continuous_const.sub hφ2.continuous).continuousOn.mono sdiff_subset).smul
          (D.greenGrad_continuousOn hx)).sub
          ((D.green_continuousOn hx).smul
            ((contDiff_gradReal_of_le (m := 1) hφ2 (by norm_num)).continuous.continuousOn.mono
              sdiff_subset))
      have hcl_nhd : closure D.openSet \ {x} ∈ 𝓝[closure D.openSet] z :=
        mem_nhdsWithin.mpr ⟨{x}ᶜ, isOpen_compl_singleton, hzx, fun w ⟨hw1, hw2⟩ ↦ ⟨hw2, hw1⟩⟩
      exact ((h1.continuousWithinAt ⟨hz, hzx⟩).mono_of_mem_nhdsWithin hcl_nhd).congr_of_eventuallyEq
        (Filter.eventually_of_mem hcl_nhd fun w hw ↦ by
          simp only [G, show w ≠ x from hw.2, ↓reduceIte])
        (by simp only [G, hzx, ↓reduceIte])
  have hG_eq : EqOn (gradReal g) G D.openSet := by
    intro z hz
    by_cases hzB : z ∈ ball x (r / 4)
    · rw [hG_zero_in z hzB]
      exact gradReal_eq_zero_of_eventuallyEq_zero
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzB) hg_zero_in)
    · have hzx : z ≠ x := fun h ↦ hzB (h ▸ mem_ball_self (by positivity))
      have hev : g =ᶠ[𝓝 z] fun w ↦ (1 - φ w) * D.green x w :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hzx) fun w hw ↦ by
          simp only [g, show w ≠ x from hw, ↓reduceIte]
      have hgrad_ev : gradReal g z = gradReal (fun w ↦ (1 - φ w) * D.green x w) z := by
        ext j; simp [gradReal_apply, partialDerivReal_apply, hev.fderiv_eq]
      have h1φ_d : DifferentiableAt ℝ (fun w ↦ 1 - φ w) z :=
        (differentiableAt_const (1 : ℝ)).fun_sub (hφ2.differentiable (by norm_num) z)
      have hGx_d : DifferentiableAt ℝ (D.green x) z :=
        (D.green_harmonicOnNhd hx z ⟨hz, hzx⟩).1.differentiableAt (by norm_num)
      have hgrad_1φ : gradReal (fun w ↦ 1 - φ w) z = -gradReal φ z := by
        rw [gradReal_sub_at (differentiableAt_const 1) (hφ2.differentiable (by norm_num) z)]
        have hgc : gradReal (fun _ : Euclid3 ↦ (1 : ℝ)) z = 0 := by
          ext j; simp [gradReal_apply, partialDerivReal_apply]
        rw [hgc, zero_sub]
      rw [hgrad_ev, gradReal_mul_at h1φ_d hGx_d, hgrad_1φ,
        D.gradReal_green_eqOn hx ⟨hz, hzx⟩]
      simp only [G, hzx, ↓reduceIte, smul_neg, sub_eq_add_neg, add_comm]
  have hout : ∀ z ∈ D.openSet, z ∉ closedBall x (r / 2) → g z = D.green x z ∧ Δ g z = 0 := by
    intro z hz hnot
    have hzx : z ≠ x := fun h ↦ hnot (h ▸ mem_closedBall_self (by positivity))
    have hgz : g z = D.green x z := by
      simp only [g, hzx, ↓reduceIte, hφ_zero z hnot, sub_zero, one_mul]
    have hev : g =ᶠ[𝓝 z] D.green x := by
      filter_upwards [Filter.inter_mem (isClosed_closedBall.isOpen_compl.mem_nhds hnot)
        (isOpen_compl_singleton.mem_nhds hzx)] with w hw
      simp only [g, show w ≠ x from hw.2, ↓reduceIte, hφ_zero w hw.1, sub_zero, one_mul]
    have hΔ0 : Δ g z = 0 := by
      rw [(laplacian_congr_nhds hev).eq_of_nhds,
        (D.green_harmonicOnNhd hx z ⟨hz, hzx⟩).2.self_of_nhds, Pi.zero_apply]
    exact ⟨hgz, hΔ0⟩
  have hΔ_int : IntegrableOn (Δ g) D.openSet volume := by
    have hΔ_cont : ContinuousOn (Δ g) (closedBall x (r / 2)) := by
      intro z hz
      have hzD : z ∈ D.openSet := hcb_sub hz
      by_cases hzB : z ∈ ball x (r / 4)
      · have hev : Δ g =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hzB] with w hw
          have hg0 : g =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hg_zero_in
          rw [(laplacian_congr_nhds hg0).eq_of_nhds, laplacian_const, Pi.zero_apply]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
      · have hzx : z ≠ x := fun h ↦ hzB (h ▸ mem_ball_self (by positivity))
        have hopen : IsOpen (D.openSet \ {x}) := D.isOpen_openSet.sdiff isClosed_singleton
        have hU : D.openSet \ {x} ∈ 𝓝 z := hopen.mem_nhds ⟨hzD, hzx⟩
        have hformula : Δ g =ᶠ[𝓝 z]
            fun w ↦ -2 * ⟪gradReal φ w, D.greenGrad x w⟫_ℝ -
              D.green x w * Δ (φ : Euclid3 → ℝ) w := by
          filter_upwards [hU] with w hw
          have hev_g : g =ᶠ[𝓝 w] fun u ↦ (1 - φ u) * D.green x u :=
            Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hw.2) fun u hu ↦ by
              simp only [g, show u ≠ x from hu, ↓reduceIte]
          have h1φ_cd : ContDiffAt ℝ 2 (fun u ↦ 1 - φ u) w := contDiffAt_const.sub hφ2.contDiffAt
          have hG_cd : ContDiffAt ℝ 2 (D.green x) w := (D.green_harmonicOnNhd hx w hw).1
          have hgrad_1φ : gradReal (fun u ↦ 1 - φ u) w = -gradReal φ w := by
            rw [gradReal_sub_at (differentiableAt_const 1) (hφ2.differentiable (by norm_num) w)]
            have hgc : gradReal (fun _ : Euclid3 ↦ (1 : ℝ)) w = 0 := by
              ext j; simp [gradReal_apply, partialDerivReal_apply]
            rw [hgc, zero_sub]
          have hΔ_1φ : Δ (fun u ↦ 1 - φ u) w = -Δ (φ : Euclid3 → ℝ) w := by
            rw [← fderivDivergence_gradReal_eq_laplacian h1φ_cd]
            have hgev : gradReal (fun u ↦ 1 - φ u) =ᶠ[𝓝 w] fun u ↦ (0 : Euclid3) - gradReal φ u :=
              Eventually.of_forall fun u ↦ by
                have hgc : gradReal (fun _ : Euclid3 ↦ (1 : ℝ)) u = 0 := by
                  ext j; simp [gradReal_apply, partialDerivReal_apply]
                rw [gradReal_sub_at (differentiableAt_const 1)
                  (hφ2.differentiable (by norm_num) u), hgc]
            rw [fderivDivergence_eq_of_eventuallyEq hgev,
              fderivDivergence_sub_at (differentiableAt_const _)
                ((contDiff_gradReal_of_le (m := 1) hφ2 (by norm_num)).differentiable
                  one_ne_zero w),
              fderivDivergence_eq_zero_of_eventuallyEq_zero (Eventually.of_forall fun _ ↦ rfl),
              fderivDivergence_gradReal_eq_laplacian hφ2.contDiffAt, zero_sub]
          rw [(laplacian_congr_nhds hev_g).eq_of_nhds,
            laplacian_mul_at h1φ_cd hG_cd, hgrad_1φ, hΔ_1φ,
            (D.green_harmonicOnNhd hx w hw).2.self_of_nhds, Pi.zero_apply,
            D.gradReal_green_eqOn hx hw, inner_neg_left]
          ring
        have hΔφ_cont : Continuous (Δ (φ : Euclid3 → ℝ)) := by
          let b := EuclideanSpace.basisFun (Fin 3) ℝ
          have hlap : Δ (φ : Euclid3 → ℝ) =
              fun w ↦ ∑ i : Fin 3, fderiv ℝ (fun u ↦ fderiv ℝ (φ : Euclid3 → ℝ) u (b i)) w (b i) :=
            funext fun w ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
              ((hφ2.fderiv_right (by norm_num)).differentiable one_ne_zero w)
          have hc : ∀ i : Fin 3,
              Continuous (fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ (φ : Euclid3 → ℝ) u (b i)) w (b i)) :=
            fun i ↦ (((hφ2.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
              one_ne_zero).clm_apply continuous_const
          have hsum : (fun w ↦ ∑ i : Fin 3,
                fderiv ℝ (fun u ↦ fderiv ℝ (φ : Euclid3 → ℝ) u (b i)) w (b i)) =
              fun w ↦ (fderiv ℝ (fun u ↦ fderiv ℝ (φ : Euclid3 → ℝ) u (b 0)) w (b 0) +
                fderiv ℝ (fun u ↦ fderiv ℝ (φ : Euclid3 → ℝ) u (b 1)) w (b 1)) +
                fderiv ℝ (fun u ↦ fderiv ℝ (φ : Euclid3 → ℝ) u (b 2)) w (b 2) :=
            funext fun w ↦ Fin.sum_univ_three _
          rw [hlap, hsum]
          exact ((hc 0).add (hc 1)).add (hc 2)
        have hcont_rhs : ContinuousAt
            (fun w ↦ -2 * ⟪gradReal φ w, D.greenGrad x w⟫_ℝ -
              D.green x w * Δ (φ : Euclid3 → ℝ) w) z := by
          have h1 : ContinuousAt (D.greenGrad x) z :=
            ((D.greenGrad_continuousOn hx).mono (sdiff_subset_sdiff_left subset_closure)
              ).continuousAt hU
          have h2 : ContinuousAt (D.green x) z :=
            ((D.green_continuousOn hx).mono (sdiff_subset_sdiff_left subset_closure)
              ).continuousAt hU
          exact (continuousAt_const.mul
            (((contDiff_gradReal_of_le (m := 1) hφ2 (by norm_num)).continuous.continuousAt
              ).inner h1)).sub (h2.mul hΔφ_cont.continuousAt)
        exact (hcont_rhs.congr hformula.symm).continuousWithinAt
    have hcomp : IntegrableOn (Δ g) (closedBall x (r / 2)) volume :=
      hΔ_cont.integrableOn_compact (isCompact_closedBall x (r / 2))
    have hdiff : IntegrableOn (Δ g) (D.openSet \ closedBall x (r / 2)) volume := by
      have hzero : EqOn (Δ g) (fun _ ↦ (0 : ℝ)) (D.openSet \ closedBall x (r / 2)) :=
        fun z hz ↦ (hout z hz.1 hz.2).2
      exact integrableOn_zero.congr_fun hzero.symm
        (D.isOpen_openSet.sdiff isClosed_closedBall).measurableSet
    have hunion : closedBall x (r / 2) ∪ (D.openSet \ closedBall x (r / 2)) = D.openSet :=
      union_sdiff_cancel hcb_sub
    rw [← hunion]
    exact hcomp.union hdiff
  have hfr : ∀ Q ∈ frontier D.openSet, g Q = 0 := fun Q hQ ↦ by
    have hQne : Q ≠ x := fun h ↦ (D.isOpen_openSet.frontier_eq ▸ hQ).2 (h ▸ hx)
    simp only [g, hQne, ↓reduceIte, D.green_eq_zero_frontier hx hQ, mul_zero]
  exact ⟨hg_cd, hg_c, hG_c, hG_eq, hΔ_int, hfr, hout⟩

/-- **Symmetry of the Dirichlet Green's function**: `G_D(x, y) = G_D(y, x)` for distinct
`x, y ∈ D.openSet`. -/
theorem SmoothStarDomain.green_symm (D : SmoothStarDomain) {x y : Euclid3}
    (hx : x ∈ D.openSet) (hy : y ∈ D.openSet) (hxy : x ≠ y) :
    D.green x y = D.green y x := by
  obtain ⟨rx, hrx, hbx⟩ := Metric.isOpen_iff.mp D.isOpen_openSet x hx
  obtain ⟨ry, hry, hby⟩ := Metric.isOpen_iff.mp D.isOpen_openSet y hy
  set r : ℝ := min (min rx ry) (dist x y / 3)
  have hr_pos : 0 < r := lt_min (lt_min hrx hry) (by positivity [dist_pos.mpr hxy])
  have hball_x : ball x r ⊆ D.openSet :=
    (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hbx
  have hball_y : ball y r ⊆ D.openSet :=
    (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hby
  have hr_dist : r ≤ dist x y / 3 := min_le_right _ _
  let φx : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φy : ContDiffBump y := ⟨r / 4, r / 2, by positivity, by linarith⟩
  obtain ⟨hgx_cd, hgx_c, hGx_c, hGx_eq, hΔgx_int, hgx_fr, hgx_out⟩ :=
    green_cutoff_data D hx hr_pos hball_x φx rfl rfl
  obtain ⟨hgy_cd, hgy_c, hGy_c, hGy_eq, hΔgy_int, hgy_fr, hgy_out⟩ :=
    green_cutoff_data D hy hr_pos hball_y φy rfl rfl
  let gx : Euclid3 → ℝ := fun z ↦ if z = x then 0 else (1 - φx z) * D.green x z
  let gy : Euclid3 → ℝ := fun z ↦ if z = y then 0 else (1 - φy z) * D.green y z
  have hgx_fr' : ∀ Q ∈ frontier D.openSet, gx Q = 0 := hgx_fr
  have hgy_fr' : ∀ Q ∈ frontier D.openSet, gy Q = 0 := hgy_fr
  have hgx_out' : ∀ z ∈ D.openSet, z ∉ closedBall x (r / 2) → gx z = D.green x z ∧ Δ gx z = 0 :=
    hgx_out
  have hgy_out' : ∀ z ∈ D.openSet, z ∉ closedBall y (r / 2) → gy z = D.green y z ∧ Δ gy z = 0 :=
    hgy_out
  have hdisj : Disjoint (closedBall x (r / 2)) (closedBall y (r / 2)) := by
    rw [Set.disjoint_left]
    intro z hzx hzy
    have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    have h2 : dist x z ≤ r / 2 := by simpa [mem_closedBall, dist_comm] using hzx
    have h3 : dist z y ≤ r / 2 := by simpa [mem_closedBall] using hzy
    linarith [dist_pos.mpr hxy]
  have hy_not : y ∉ closedBall x (r / 2) := fun h ↦
    Set.disjoint_left.mp hdisj h (mem_closedBall_self (by positivity))
  have hx_not : x ∉ closedBall y (r / 2) := fun h ↦
    Set.disjoint_left.mp hdisj (mem_closedBall_self (by positivity)) h
  have hrepx : D.green x y = -∫ z in D.openSet, gy z * Δ gx z := by
    have hrep : gx y = (∫ Q, D.poissonKernel y Q * gx Q ∂D.surfaceMeasure) -
        ∫ z in D.openSet, D.green y z * Δ gx z :=
      D.green_representation hy hgx_cd hgx_c hGx_c hGx_eq hΔgx_int
    have hbdry : ∫ Q, D.poissonKernel y Q * gx Q ∂D.surfaceMeasure = 0 := by
      rw [← D.setIntegral_frontier_eq_integral_surfaceMeasure]
      exact setIntegral_eq_zero_of_forall_eq_zero fun Q hQ ↦ by rw [hgx_fr' Q hQ, mul_zero]
    rw [hbdry, zero_sub, (hgx_out' y hy hy_not).1] at hrep
    rw [hrep]
    congr 1
    refine setIntegral_congr_fun D.isOpen_openSet.measurableSet fun z hz ↦ ?_
    by_cases hzc : z ∈ closedBall x (r / 2)
    · rw [(hgy_out' z hz (Set.disjoint_left.mp hdisj hzc)).1]
    · rw [(hgx_out' z hz hzc).2, mul_zero, mul_zero]
  have hrepy : D.green y x = -∫ z in D.openSet, gx z * Δ gy z := by
    have hrep : gy x = (∫ Q, D.poissonKernel x Q * gy Q ∂D.surfaceMeasure) -
        ∫ z in D.openSet, D.green x z * Δ gy z :=
      D.green_representation hx hgy_cd hgy_c hGy_c hGy_eq hΔgy_int
    have hbdry : ∫ Q, D.poissonKernel x Q * gy Q ∂D.surfaceMeasure = 0 := by
      rw [← D.setIntegral_frontier_eq_integral_surfaceMeasure]
      exact setIntegral_eq_zero_of_forall_eq_zero fun Q hQ ↦ by rw [hgy_fr' Q hQ, mul_zero]
    rw [hbdry, zero_sub, (hgy_out' x hx hx_not).1] at hrep
    rw [hrep]
    congr 1
    refine setIntegral_congr_fun D.isOpen_openSet.measurableSet fun z hz ↦ ?_
    by_cases hzc : z ∈ closedBall y (r / 2)
    · rw [(hgx_out' z hz (Set.disjoint_right.mp hdisj hzc)).1]
    · rw [(hgy_out' z hz hzc).2, mul_zero, mul_zero]
  obtain ⟨Mgx, hMgx⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn hgx_c
  obtain ⟨Mgy, hMgy⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn hgy_c
  have hint1 : IntegrableOn (fun z ↦ gx z * Δ gy z) D.openSet volume := by
    refine (hΔgy_int.norm.const_mul Mgx).mono'
      ((hgx_c.mono subset_closure).aestronglyMeasurable D.isOpen_openSet.measurableSet
        |>.mul hΔgy_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem D.isOpen_openSet.measurableSet] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMgx z (subset_closure hz)) (norm_nonneg _)
  have hint2 : IntegrableOn (fun z ↦ gy z * Δ gx z) D.openSet volume := by
    refine (hΔgx_int.norm.const_mul Mgy).mono'
      ((hgy_c.mono subset_closure).aestronglyMeasurable D.isOpen_openSet.measurableSet
        |>.mul hΔgx_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem D.isOpen_openSet.measurableSet] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMgy z (subset_closure hz)) (norm_nonneg _)
  have h2nd := D.gaussGreen_second_identity hgx_cd hgy_cd hgx_c hgy_c hGx_c hGy_c hGx_eq hGy_eq
    (hint1.sub hint2)
  have hbdry0 : ∫ Q, (gx Q * ⟪(if Q = y then 0 else (1 - φy Q) • D.greenGrad y Q -
      D.green y Q • gradReal φy Q), D.outwardNormal Q⟫_ℝ -
      gy Q * ⟪(if Q = x then 0 else (1 - φx Q) • D.greenGrad x Q -
      D.green x Q • gradReal φx Q), D.outwardNormal Q⟫_ℝ) ∂D.surfaceMeasure = 0 := by
    rw [← D.setIntegral_frontier_eq_integral_surfaceMeasure]
    exact setIntegral_eq_zero_of_forall_eq_zero fun Q hQ ↦ by
      rw [hgx_fr' Q hQ, hgy_fr' Q hQ, zero_mul, zero_mul, sub_self]
  rw [hbdry0, integral_sub hint1 hint2] at h2nd
  linarith

/-- **Green energy identity**: for `h` harmonic on `D` with `h, ∇h` continuous up to `closure D`,
`2 ∫_D G_D(x, y) ‖∇h(y)‖² dy = ∫_{∂D} k_x(Q) (h(Q) - h(x))² dσ(Q)`. -/
theorem SmoothStarDomain.green_energy_eq (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) {h : Euclid3 → ℝ} {H : Euclid3 → Euclid3}
    (hh : HarmonicOnNhd h D.openSet) (hh_c : ContinuousOn h (closure D.openSet))
    (hH_c : ContinuousOn H (closure D.openSet)) (hH_eq : EqOn (gradReal h) H D.openSet) :
    2 * ∫ y in D.openSet, D.green x y * ‖H y‖ ^ 2 =
      ∫ Q, D.poissonKernel x Q * (h Q - h x) ^ 2 ∂D.surfaceMeasure := by
  let u : Euclid3 → ℝ := fun y ↦ (h y - h x) ^ 2
  let Gu : Euclid3 → Euclid3 := fun y ↦ (2 * (h y - h x)) • H y
  have hu_eq : u = fun y ↦ (h y - h x) * (h y - h x) := by ext y; simp only [u, sq]
  have hu_cd : ContDiffOn ℝ 2 u D.openSet := fun y hy ↦
    ((hh y hy).1.sub contDiffAt_const).pow 2 |>.contDiffWithinAt
  have hu_c : ContinuousOn u (closure D.openSet) := (hh_c.sub continuousOn_const).pow 2
  have hGu_c : ContinuousOn Gu (closure D.openSet) :=
    (continuousOn_const.mul (hh_c.sub continuousOn_const)).smul hH_c
  have hGu_eq : EqOn (gradReal u) Gu D.openSet := fun y hy ↦ by
    have hd : DifferentiableAt ℝ (fun z ↦ h z - h x) y :=
      ((hh y hy).1.sub contDiffAt_const).differentiableAt (by norm_num)
    have hgrad_sub : gradReal (fun z ↦ h z - h x) y = H y := by
      rw [gradReal_sub_at ((hh y hy).1.differentiableAt (by norm_num)) (differentiableAt_const _),
        hH_eq hy]
      have hgc : gradReal (fun _ : Euclid3 ↦ h x) y = 0 := by
        ext j; simp [gradReal_apply, partialDerivReal_apply]
      rw [hgc, sub_zero]
    rw [hu_eq, gradReal_mul_at hd hd, hgrad_sub]
    simp only [Gu]
    module
  have hΔu_eq : EqOn (Δ u) (fun y ↦ 2 * ‖H y‖ ^ 2) D.openSet := fun y hy ↦ by
    have hsub_cd : ContDiffAt ℝ 2 (fun z ↦ h z - h x) y := (hh y hy).1.sub contDiffAt_const
    have hgrad_sub : gradReal (fun z ↦ h z - h x) y = H y := by
      rw [gradReal_sub_at ((hh y hy).1.differentiableAt (by norm_num)) (differentiableAt_const _),
        hH_eq hy]
      have hgc : gradReal (fun _ : Euclid3 ↦ h x) y = 0 := by
        ext j; simp [gradReal_apply, partialDerivReal_apply]
      rw [hgc, sub_zero]
    have hΔsub : Δ (fun z ↦ h z - h x) y = 0 := by
      rw [← fderivDivergence_gradReal_eq_laplacian hsub_cd]
      have hgev : gradReal (fun z ↦ h z - h x) =ᶠ[𝓝 y] gradReal h :=
        Filter.eventually_of_mem (D.isOpen_openSet.mem_nhds hy) fun z hz ↦ by
          rw [gradReal_sub_at ((hh z hz).1.differentiableAt (by norm_num))
            (differentiableAt_const _)]
          have hgc : gradReal (fun _ : Euclid3 ↦ h x) z = 0 := by
            ext j; simp [gradReal_apply, partialDerivReal_apply]
          rw [hgc, sub_zero]
      rw [fderivDivergence_eq_of_eventuallyEq hgev,
        fderivDivergence_gradReal_eq_laplacian (hh y hy).1, (hh y hy).2.self_of_nhds, Pi.zero_apply]
    rw [hu_eq, laplacian_mul_at hsub_cd hsub_cd, hΔsub, hgrad_sub, real_inner_self_eq_norm_sq]
    ring
  have hΔu_int : IntegrableOn (Δ u) D.openSet volume := by
    have hcont : ContinuousOn (fun y ↦ 2 * ‖H y‖ ^ 2) (closure D.openSet) :=
      continuousOn_const.mul (hH_c.norm.pow 2)
    exact ((hcont.integrableOn_compact D.isCompact_closure_openSet).mono_set
      subset_closure).congr_fun hΔu_eq.symm D.isOpen_openSet.measurableSet
  have hrep := D.green_representation hx hu_cd hu_c hGu_c hGu_eq hΔu_int
  have hux : u x = 0 := by simp [u]
  rw [hux] at hrep
  have hint_eq : ∫ y in D.openSet, D.green x y * Δ u y =
      2 * ∫ y in D.openSet, D.green x y * ‖H y‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun D.isOpen_openSet.measurableSet fun y hy ↦ ?_
    rw [hΔu_eq hy]; ring
  linarith

/-! ### Section 3: Global Rellich Identity and Normal-by-Tangential Control -/

/-- **Global Rellich identity** on a `SmoothStarDomain` for `V(y) = y`: for any harmonic function
`h` on `D` whose gradient extends continuously to `H` on `closure D`, writing `H_N = ⟪H, ν⟫` and
`H_T = H - H_N • ν`,
`∫_{∂D} H_N² ⟪Q, ν⟫ dσ + ∫_D ‖H‖² dy = ∫_{∂D} (‖H_T‖² ⟪Q, ν⟫ - 2 H_N ⟪Q, H_T⟫) dσ`. -/
theorem SmoothStarDomain.rellich_global_identity (D : SmoothStarDomain)
    {h : Euclid3 → ℝ} {H : Euclid3 → Euclid3}
    (hh : HarmonicOnNhd h D.openSet) (hH_c : ContinuousOn H (closure D.openSet))
    (hH_eq : EqOn (gradReal h) H D.openSet) :
    ∫ Q, (⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ) ∂D.surfaceMeasure +
      ∫ y in D.openSet, ‖H y‖ ^ 2 =
      ∫ Q, (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 *
          ⟪Q, D.outwardNormal Q⟫_ℝ -
        2 * ⟪H Q, D.outwardNormal Q⟫_ℝ *
          ⟪Q, H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q⟫_ℝ) ∂D.surfaceMeasure := by
  let R : Euclid3 → Euclid3 := fun y ↦ ‖H y‖ ^ 2 • y - (2 * ⟪y, H y⟫_ℝ) • H y
  have hH_cd : ContDiffOn ℝ 1 H D.openSet :=
    (contDiffOn_gradReal D.isOpen_openSet (fun y hy ↦ (hh y hy).1.contDiffWithinAt)
      (by norm_num)).congr fun y hy ↦ (hH_eq hy).symm
  have hR_cd : ContDiffOn ℝ 1 R D.openSet := by
    have hnsq : ContDiffOn ℝ 1 (fun y ↦ ‖H y‖ ^ 2) D.openSet := by
      have heq : (fun y ↦ ‖H y‖ ^ 2) = fun y ↦ ⟪H y, H y⟫_ℝ := by
        ext y; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact hH_cd.inner ℝ hH_cd
    have hinn : ContDiffOn ℝ 1 (fun y ↦ 2 * ⟪y, H y⟫_ℝ) D.openSet :=
      contDiffOn_const.mul (contDiffOn_id.inner ℝ hH_cd)
    exact (hnsq.smul contDiffOn_id).sub (hinn.smul hH_cd)
  have hR_c : ContinuousOn R (closure D.openSet) := by
    have hc2 : ContinuousOn (fun y ↦ 2 * ⟪y, H y⟫_ℝ) (closure D.openSet) :=
      continuousOn_const.mul (continuousOn_id.inner hH_c)
    exact ((hH_c.norm.pow 2).smul continuousOn_id).sub (hc2.smul hH_c)
  have hdivR : EqOn (fderivDivergence R) (fun y ↦ ‖H y‖ ^ 2) D.openSet := by
    intro y hy
    have hR_ev : R =ᶠ[𝓝 y]
        fun z ↦ ‖gradReal h z‖ ^ 2 • z - (2 * ⟪z, gradReal h z⟫_ℝ) • gradReal h z :=
      Filter.eventually_of_mem (D.isOpen_openSet.mem_nhds hy) fun z hz ↦ by
        simp only [R, hH_eq hz]
    have hdiv_id : fderivDivergence (fun z : Euclid3 ↦ z) y = 3 := by
      have hproj : ∀ i : Fin 3,
          fderiv ℝ (fun z : Euclid3 ↦ z.ofLp i) y (EuclideanSpace.single i (1 : ℝ)) = 1 :=
        fun i ↦ by
          let L : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj i
          have hfd : HasFDerivAt (fun z : Euclid3 ↦ z.ofLp i) L y := L.hasFDerivAt
          rw [hfd.fderiv]; simp [L]
      simp [fderivDivergence_apply, hproj]
    rw [fderivDivergence_eq_of_eventuallyEq hR_ev,
      fderivDivergence_rellich_at (hh y hy).1 (by rw [(hh y hy).2.self_of_nhds]; rfl)
        differentiableAt_fun_id,
      hdiv_id, fderiv_fun_id, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hH_eq hy]
    ring
  have hR_div : IntegrableOn (fderivDivergence R) D.openSet volume :=
    (((hH_c.norm.pow 2).integrableOn_compact D.isCompact_closure_openSet).mono_set
      subset_closure).congr_fun hdivR.symm D.isOpen_openSet.measurableSet
  have hgg := D.gaussGreen_of_contDiffOn hR_cd hR_c hR_div
  rw [setIntegral_congr_fun D.isOpen_openSet.measurableSet hdivR] at hgg
  -- Decompose boundary integrand `⟪R Q, ν Q⟫` into normal and tangential parts
  have hfr_sub : frontier D.openSet ⊆ closure D.openSet := frontier_subset_closure
  have hν_c : ContinuousOn D.outwardNormal (frontier D.openSet) :=
    D.contDiffOn_outwardNormal.continuousOn.mono D.frontier_subset_compl_zero
  have hH_fr : ContinuousOn H (frontier D.openSet) := hH_c.mono hfr_sub
  have hf1_int : Integrable (fun Q ↦ ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ)
      D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn
      (((hH_fr.inner hν_c).pow 2).mul (continuousOn_id.inner hν_c))
  have hHT_c : ContinuousOn (fun Q ↦ H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q)
      (frontier D.openSet) := by
    have hc1 : ContinuousOn (fun Q ↦ ⟪H Q, D.outwardNormal Q⟫_ℝ) (frontier D.openSet) :=
      hH_fr.inner hν_c
    exact hH_fr.sub (hc1.smul hν_c)
  have hf2_int : Integrable
      (fun Q ↦ ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 *
          ⟪Q, D.outwardNormal Q⟫_ℝ -
        2 * ⟪H Q, D.outwardNormal Q⟫_ℝ *
          ⟪Q, H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q⟫_ℝ) D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn
      (((hHT_c.norm.pow 2).mul (continuousOn_id.inner hν_c)).sub
        ((continuousOn_const.mul (hH_fr.inner hν_c)).mul (continuousOn_id.inner hHT_c)))
  have hbdry_eq : ∫ Q, ⟪R Q, D.outwardNormal Q⟫_ℝ ∂D.surfaceMeasure =
      ∫ Q, (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 *
          ⟪Q, D.outwardNormal Q⟫_ℝ -
        2 * ⟪H Q, D.outwardNormal Q⟫_ℝ *
          ⟪Q, H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q⟫_ℝ) ∂D.surfaceMeasure -
      ∫ Q, (⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ) ∂D.surfaceMeasure := by
    rw [← integral_sub hf2_int hf1_int, ← D.setIntegral_frontier_eq_integral_surfaceMeasure,
      ← D.setIntegral_frontier_eq_integral_surfaceMeasure]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun Q hQ ↦ ?_
    have hν1 : ‖D.outwardNormal Q‖ = 1 := D.norm_outwardNormal (D.frontier_subset_compl_zero hQ)
    set a := ⟪H Q, D.outwardNormal Q⟫_ℝ
    set T := H Q - a • D.outwardNormal Q
    have hH_decomp : H Q = a • D.outwardNormal Q + T := by simp [T]
    have hT_orth : ⟪T, D.outwardNormal Q⟫_ℝ = 0 := by
      simp [T, inner_sub_left, inner_smul_left, hν1, a]
    have hH_norm : ‖H Q‖ ^ 2 = a ^ 2 + ‖T‖ ^ 2 := by
      rw [hH_decomp, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, hν1, one_pow, mul_one, hT_orth,
        real_inner_comm T (D.outwardNormal Q)]
      ring
    have hQH : ⟪Q, H Q⟫_ℝ = a * ⟪Q, D.outwardNormal Q⟫_ℝ + ⟪Q, T⟫_ℝ := by
      rw [hH_decomp, inner_add_right, inner_smul_right]
    simp only [R, inner_sub_left, inner_smul_left, conj_trivial, hH_norm, hQH, a]
    ring
  linarith

/-- Explicit structural constant for the global Rellich normal-by-tangential estimate on a
`SmoothStarDomain` with parameters `(rMin, rMax, M)`. -/
def rellichGlobalConst (rMin rMax M : ℝ) : ℝ :=
  let c₀ := rMin ^ 2 / Real.sqrt (rMin ^ 2 + M ^ 2)
  1 + 2 * rMax / c₀ + 4 * rMax ^ 2 / c₀ ^ 2

@[simp]
lemma rellichGlobalConst_def (rMin rMax M : ℝ) :
    rellichGlobalConst rMin rMax M =
      1 + 2 * rMax / (rMin ^ 2 / Real.sqrt (rMin ^ 2 + M ^ 2)) +
        4 * rMax ^ 2 / (rMin ^ 2 / Real.sqrt (rMin ^ 2 + M ^ 2)) ^ 2 := by rfl

/-- Positivity of `rellichGlobalConst`. -/
lemma rellichGlobalConst_pos {rMin rMax M : ℝ} (hrMin : 0 < rMin) (hrMax : 0 < rMax) :
    0 < rellichGlobalConst rMin rMax M := by
  rw [rellichGlobalConst_def]
  have hc₀ : 0 < rMin ^ 2 / Real.sqrt (rMin ^ 2 + M ^ 2) :=
    div_pos (sq_pos_of_pos hrMin) (Real.sqrt_pos.mpr (by positivity [hrMin]))
  positivity

/-- **Global Rellich normal-by-tangential $L^2(\partial D)$ bound**: for any harmonic function `h`
on `D` with gradient continuously extending to `H` on `closure D`,
`∫_{∂D} ‖H‖² dσ ≤ rellichGlobalConst D.rMin D.rMax D.M * ∫_{∂D} ‖H_T‖² dσ`. -/
theorem SmoothStarDomain.rellich_global_normal_le_tangential (D : SmoothStarDomain)
    {h : Euclid3 → ℝ} {H : Euclid3 → Euclid3}
    (hh : HarmonicOnNhd h D.openSet) (hH_c : ContinuousOn H (closure D.openSet))
    (hH_eq : EqOn (gradReal h) H D.openSet) :
    ∫ Q, ‖H Q‖ ^ 2 ∂D.surfaceMeasure ≤
      rellichGlobalConst D.rMin D.rMax D.M *
        ∫ Q, ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 ∂D.surfaceMeasure := by
  set c₀ : ℝ := D.rMin ^ 2 / Real.sqrt (D.rMin ^ 2 + D.M ^ 2)
  have hc₀ : 0 < c₀ :=
    div_pos (sq_pos_of_pos D.hrMin_pos) (Real.sqrt_pos.mpr (by positivity [D.hrMin_pos]))
  have hid := D.rellich_global_identity hh hH_c hH_eq
  have hvol_nn : 0 ≤ ∫ y in D.openSet, ‖H y‖ ^ 2 :=
    setIntegral_nonneg D.isOpen_openSet.measurableSet fun y _ ↦ sq_nonneg _
  have hfr_sub : frontier D.openSet ⊆ closure D.openSet := frontier_subset_closure
  have hν_c : ContinuousOn D.outwardNormal (frontier D.openSet) :=
    D.contDiffOn_outwardNormal.continuousOn.mono D.frontier_subset_compl_zero
  have hH_fr : ContinuousOn H (frontier D.openSet) := hH_c.mono hfr_sub
  have hHT_c : ContinuousOn (fun Q ↦ H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q)
      (frontier D.openSet) := by
    have hc1 : ContinuousOn (fun Q ↦ ⟪H Q, D.outwardNormal Q⟫_ℝ) (frontier D.openSet) :=
      hH_fr.inner hν_c
    exact hH_fr.sub (hc1.smul hν_c)
  have hN_int : Integrable (fun Q ↦ ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2) D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn ((hH_fr.inner hν_c).pow 2)
  have hT_int : Integrable
      (fun Q ↦ ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn (hHT_c.norm.pow 2)
  have hNq_int : Integrable (fun Q ↦ ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ)
      D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn
      (((hH_fr.inner hν_c).pow 2).mul (continuousOn_id.inner hν_c))
  have hrhs_int : Integrable
      (fun Q ↦ ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 *
          ⟪Q, D.outwardNormal Q⟫_ℝ -
        2 * ⟪H Q, D.outwardNormal Q⟫_ℝ *
          ⟪Q, H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q⟫_ℝ) D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn
      (((hHT_c.norm.pow 2).mul (continuousOn_id.inner hν_c)).sub
        ((continuousOn_const.mul (hH_fr.inner hν_c)).mul (continuousOn_id.inner hHT_c)))
  -- Pointwise Young bound on `∂D`
  have hpt : ∀ Q ∈ frontier D.openSet,
      (c₀ / 2) * ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 ≤
        (D.rMax + 2 * D.rMax ^ 2 / c₀) *
          ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 +
        (⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ -
          (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 *
              ⟪Q, D.outwardNormal Q⟫_ℝ -
            2 * ⟪H Q, D.outwardNormal Q⟫_ℝ *
              ⟪Q, H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q⟫_ℝ)) := by
    intro Q hQ
    have hν1 : ‖D.outwardNormal Q‖ = 1 := D.norm_outwardNormal (D.frontier_subset_compl_zero hQ)
    have hq_ge : c₀ ≤ ⟪Q, D.outwardNormal Q⟫_ℝ := D.inner_self_outwardNormal_ge hQ
    have hq_pos : 0 < ⟪Q, D.outwardNormal Q⟫_ℝ := hc₀.trans_le hq_ge
    have hQ_le : ‖Q‖ ≤ D.rMax := D.norm_le_rMax_of_mem_frontier hQ
    have hq_le : ⟪Q, D.outwardNormal Q⟫_ℝ ≤ D.rMax := by
      calc ⟪Q, D.outwardNormal Q⟫_ℝ ≤ ‖Q‖ * ‖D.outwardNormal Q‖ := real_inner_le_norm _ _
        _ = ‖Q‖ := by rw [hν1, mul_one]
        _ ≤ D.rMax := hQ_le
    set a := ⟪H Q, D.outwardNormal Q⟫_ℝ
    set T := H Q - a • D.outwardNormal Q
    set q := ⟪Q, D.outwardNormal Q⟫_ℝ
    have hcs : |⟪Q, T⟫_ℝ| ≤ D.rMax * ‖T‖ :=
      (abs_real_inner_le_norm Q T).trans (mul_le_mul_of_nonneg_right hQ_le (norm_nonneg _))
    have hyoung : 2 * |a| * (D.rMax * ‖T‖) ≤ (q / 2) * a ^ 2 + (2 * D.rMax ^ 2 / q) * ‖T‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (q / 2) * |a| - Real.sqrt (2 / q) * (D.rMax * ‖T‖)) ^ 2 :=
        sq_nonneg _
      have h1 : Real.sqrt (q / 2) ^ 2 = q / 2 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (2 / q) ^ 2 = 2 / q := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (q / 2) * Real.sqrt (2 / q) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (q / 2) * (2 / q) = 1 := by field_simp [hq_pos.ne']
        rw [this, Real.sqrt_one]
      have hexp : (Real.sqrt (q / 2) * |a| - Real.sqrt (2 / q) * (D.rMax * ‖T‖)) ^ 2 =
          (q / 2) * a ^ 2 + (2 * D.rMax ^ 2 / q) * ‖T‖ ^ 2 - 2 * |a| * (D.rMax * ‖T‖) := by
        calc (Real.sqrt (q / 2) * |a| - Real.sqrt (2 / q) * (D.rMax * ‖T‖)) ^ 2
            = Real.sqrt (q / 2) ^ 2 * |a| ^ 2 +
              Real.sqrt (2 / q) ^ 2 * (D.rMax * ‖T‖) ^ 2 -
              2 * (Real.sqrt (q / 2) * Real.sqrt (2 / q)) * (|a| * (D.rMax * ‖T‖)) := by ring
          _ = (q / 2) * a ^ 2 + (2 / q) * (D.rMax * ‖T‖) ^ 2 -
              2 * 1 * (|a| * (D.rMax * ‖T‖)) := by rw [h1, h2, h3, sq_abs]
          _ = (q / 2) * a ^ 2 + (2 * D.rMax ^ 2 / q) * ‖T‖ ^ 2 -
              2 * |a| * (D.rMax * ‖T‖) := by ring
      linarith
    have hcross : -2 * a * ⟪Q, T⟫_ℝ ≤ (q / 2) * a ^ 2 + (2 * D.rMax ^ 2 / q) * ‖T‖ ^ 2 := by
      have h1 : -2 * a * ⟪Q, T⟫_ℝ ≤ 2 * |a| * |⟪Q, T⟫_ℝ| := by
        calc -2 * a * ⟪Q, T⟫_ℝ ≤ |-2 * a * ⟪Q, T⟫_ℝ| := le_abs_self _
          _ = 2 * |a| * |⟪Q, T⟫_ℝ| := by rw [abs_mul, abs_mul, abs_neg, abs_two]
      have h2 : 2 * |a| * |⟪Q, T⟫_ℝ| ≤ 2 * |a| * (D.rMax * ‖T‖) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      linarith
    have hdiv_le : 2 * D.rMax ^ 2 / q ≤ 2 * D.rMax ^ 2 / c₀ :=
      div_le_div_of_nonneg_left (by positivity) hc₀ hq_ge
    have hcoef1 : (c₀ / 2) * a ^ 2 ≤ (q / 2) * a ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hcoef2 : q * ‖T‖ ^ 2 ≤ D.rMax * ‖T‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)
    have hcoef3 : (2 * D.rMax ^ 2 / q) * ‖T‖ ^ 2 ≤ (2 * D.rMax ^ 2 / c₀) * ‖T‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
    linarith
  have hint_le :
      (c₀ / 2) * ∫ Q, ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 ∂D.surfaceMeasure ≤
        (D.rMax + 2 * D.rMax ^ 2 / c₀) *
          ∫ Q, ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 ∂D.surfaceMeasure := by
    have hdiff_le : ∫ Q, (⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ -
        (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 *
            ⟪Q, D.outwardNormal Q⟫_ℝ -
          2 * ⟪H Q, D.outwardNormal Q⟫_ℝ *
            ⟪Q, H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q⟫_ℝ))
          ∂D.surfaceMeasure ≤ 0 := by
      rw [integral_sub hNq_int hrhs_int]
      linarith
    have hdiff_int : Integrable
        (fun Q ↦ ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ -
          (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 *
              ⟪Q, D.outwardNormal Q⟫_ℝ -
            2 * ⟪H Q, D.outwardNormal Q⟫_ℝ *
              ⟪Q, H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q⟫_ℝ))
        D.surfaceMeasure := hNq_int.sub hrhs_int
    have hmono :
        ∫ Q in frontier D.openSet, (c₀ / 2) * ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 ∂D.surfaceMeasure ≤
          ∫ Q in frontier D.openSet,
            ((D.rMax + 2 * D.rMax ^ 2 / c₀) *
                ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 +
              (⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ -
                (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 *
                    ⟪Q, D.outwardNormal Q⟫_ℝ -
                  2 * ⟪H Q, D.outwardNormal Q⟫_ℝ *
                    ⟪Q, H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q⟫_ℝ)))
              ∂D.surfaceMeasure :=
      setIntegral_mono_on (hN_int.const_mul _).integrableOn
        ((hT_int.const_mul _).add hdiff_int).integrableOn
        isClosed_frontier.measurableSet hpt
    rw [D.setIntegral_frontier_eq_integral_surfaceMeasure,
      D.setIntegral_frontier_eq_integral_surfaceMeasure,
      integral_const_mul, integral_add (hT_int.const_mul _) hdiff_int,
      integral_const_mul] at hmono
    linarith
  have hN_le : ∫ Q, ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 ∂D.surfaceMeasure ≤
      (2 * D.rMax / c₀ + 4 * D.rMax ^ 2 / c₀ ^ 2) *
        ∫ Q, ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 ∂D.surfaceMeasure := by
    have hmul := mul_le_mul_of_nonneg_left hint_le
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ c₀ / 2))
    have hc_eq : (c₀ / 2)⁻¹ * (D.rMax + 2 * D.rMax ^ 2 / c₀) =
        2 * D.rMax / c₀ + 4 * D.rMax ^ 2 / c₀ ^ 2 := by
      field_simp [hc₀.ne']; ring
    have hlhs : (c₀ / 2)⁻¹ * ((c₀ / 2) *
        ∫ Q, ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 ∂D.surfaceMeasure) =
        ∫ Q, ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 ∂D.surfaceMeasure := by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hlhs, ← mul_assoc, hc_eq] at hmul
    exact hmul
  have hH_split : ∫ Q, ‖H Q‖ ^ 2 ∂D.surfaceMeasure =
      ∫ Q, ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 ∂D.surfaceMeasure +
        ∫ Q, ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 ∂D.surfaceMeasure := by
    rw [← integral_add hN_int hT_int, ← D.setIntegral_frontier_eq_integral_surfaceMeasure,
      ← D.setIntegral_frontier_eq_integral_surfaceMeasure]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun Q hQ ↦ ?_
    have hν1 : ‖D.outwardNormal Q‖ = 1 := D.norm_outwardNormal (D.frontier_subset_compl_zero hQ)
    set a := ⟪H Q, D.outwardNormal Q⟫_ℝ
    set T := H Q - a • D.outwardNormal Q
    have hH_decomp : H Q = a • D.outwardNormal Q + T := by simp [T]
    have hT_orth : ⟪T, D.outwardNormal Q⟫_ℝ = 0 := by
      simp [T, inner_sub_left, inner_smul_left, hν1, a]
    rw [hH_decomp, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hν1, one_pow, mul_one, hT_orth,
      real_inner_comm T (D.outwardNormal Q)]
    ring
  rw [hH_split, rellichGlobalConst_def]
  change ∫ Q, ⟪H Q, D.outwardNormal Q⟫_ℝ ^ 2 ∂D.surfaceMeasure +
      ∫ Q, ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 ∂D.surfaceMeasure ≤
    (1 + 2 * D.rMax / c₀ + 4 * D.rMax ^ 2 / c₀ ^ 2) *
      ∫ Q, ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2 ∂D.surfaceMeasure
  linarith

/-! ### Section 4: Localized Rellich Inequality for the Poisson Kernel -/

/-- **Localized Rellich inequality for the Poisson kernel**: for `x ∈ D` and any `C²` cutoff
`η : ℝ³ → ℝ` vanishing on a neighborhood of `x`,
`∫_{∂D} η(Q)² ⟪Q, ν(Q)⟫ k_x(Q)² dσ(Q) ≤ 6 D.rMax ∫_D |η(y)| ‖∇η(y)‖ ‖∇G_D(x, y)‖² dy`. -/
theorem SmoothStarDomain.rellich_local_poissonKernel_sq_le (D : SmoothStarDomain)
    {x : Euclid3} (hx : x ∈ D.openSet) {η : Euclid3 → ℝ}
    (hη : ContDiff ℝ 2 η) (hη_zero : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ)) :
    ∫ Q, (η Q) ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ * (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure ≤
      6 * D.rMax * ∫ y in D.openSet, |η y| * ‖gradReal η y‖ * ‖D.greenGrad x y‖ ^ 2 := by
  obtain ⟨r, hr, hball_zero⟩ := Metric.eventually_nhds_iff.mp hη_zero
  have hη_in : ∀ y ∈ ball x r, η y = 0 := fun y hy ↦ hball_zero (by simpa [mem_ball] using hy)
  let V : Euclid3 → Euclid3 := fun y ↦ (η y) ^ 2 • y
  let R : Euclid3 → Euclid3 := fun y ↦
    if y = x then 0
    else ‖D.greenGrad x y‖ ^ 2 • V y - (2 * ⟪V y, D.greenGrad x y⟫_ℝ) • D.greenGrad x y
  have hV_cd : ContDiff ℝ 2 V := (hη.pow 2).smul contDiff_id
  have hR_zero_in : ∀ y ∈ ball x r, R y = 0 := fun y hy ↦ by
    by_cases hyx : y = x
    · simp [R, hyx]
    · simp [R, V, hyx, hη_in y hy]
  have hR_cd : ContDiffOn ℝ 1 R D.openSet := by
    intro y hy
    by_cases hyB : y ∈ ball x r
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) hR_zero_in)).contDiffWithinAt
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hr)
      have hU : D.openSet \ {x} ∈ 𝓝 y :=
        (D.isOpen_openSet.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
      have hGG_cd : ContDiffAt ℝ 1 (D.greenGrad x) y := by
        have h1 : ContDiffOn ℝ 1 (gradReal (D.green x)) (D.openSet \ {x}) :=
          contDiffOn_gradReal (D.isOpen_openSet.sdiff isClosed_singleton)
            (fun z hz ↦ (D.green_harmonicOnNhd hx z hz).1.contDiffWithinAt) (by norm_num)
        exact (h1.contDiffAt hU).congr_of_eventuallyEq
          (Filter.eventually_of_mem hU fun z hz ↦ (D.gradReal_green_eqOn hx hz).symm)
      have hnsq : ContDiffAt ℝ 1 (fun z ↦ ‖D.greenGrad x z‖ ^ 2) y := by
        have heq : (fun z ↦ ‖D.greenGrad x z‖ ^ 2) = fun z ↦ ⟪D.greenGrad x z, D.greenGrad x z⟫_ℝ :=
          funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
        rw [heq]; exact hGG_cd.inner ℝ hGG_cd
      have hinn : ContDiffAt ℝ 1 (fun z ↦ 2 * ⟪V z, D.greenGrad x z⟫_ℝ) y :=
        contDiffAt_const.mul ((hV_cd.of_le one_le_two).contDiffAt.inner ℝ hGG_cd)
      have hR_ev : R =ᶠ[𝓝 y]
          fun z ↦ ‖D.greenGrad x z‖ ^ 2 • V z - (2 * ⟪V z, D.greenGrad x z⟫_ℝ) • D.greenGrad x z :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hyx) fun z hz ↦ by
          simp only [R, show z ≠ x from hz, ↓reduceIte]
      exact ((hnsq.smul (hV_cd.of_le one_le_two).contDiffAt).sub
        (hinn.smul hGG_cd)).congr_of_eventuallyEq hR_ev |>.contDiffWithinAt
  have hR_c : ContinuousOn R (closure D.openSet) := by
    intro y hy
    by_cases hyB : y ∈ ball x r
    · exact (continuousAt_const.congr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) fun z hz ↦ (hR_zero_in z hz).symm)
        ).continuousWithinAt
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hr)
      have h1 : ContinuousOn
          (fun z ↦ ‖D.greenGrad x z‖ ^ 2 • V z - (2 * ⟪V z, D.greenGrad x z⟫_ℝ) • D.greenGrad x z)
          (closure D.openSet \ {x}) := by
        have hc2 : ContinuousOn (fun z ↦ 2 * ⟪V z, D.greenGrad x z⟫_ℝ) (closure D.openSet \ {x}) :=
          continuousOn_const.mul (hV_cd.continuous.continuousOn.inner (D.greenGrad_continuousOn hx))
        exact (((D.greenGrad_continuousOn hx).norm.pow 2).smul hV_cd.continuous.continuousOn).sub
          (hc2.smul (D.greenGrad_continuousOn hx))
      have hcl_nhd : closure D.openSet \ {x} ∈ 𝓝[closure D.openSet] y :=
        mem_nhdsWithin.mpr ⟨{x}ᶜ, isOpen_compl_singleton, hyx, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩⟩
      exact ((h1.continuousWithinAt ⟨hy, hyx⟩).mono_of_mem_nhdsWithin hcl_nhd).congr_of_eventuallyEq
        (Filter.eventually_of_mem hcl_nhd fun z hz ↦ by
          simp only [R, show z ≠ x from hz.2, ↓reduceIte])
        (by simp only [R, hyx, ↓reduceIte])
  -- Compute `fderiv ℝ V y` and `fderivDivergence V y` explicitly
  have hη_sq_fderiv : ∀ y w : Euclid3,
      fderiv ℝ (fun z ↦ (η z) ^ 2) y w = 2 * η y * ⟪gradReal η y, w⟫_ℝ := fun y w ↦ by
    have hη_d : DifferentiableAt ℝ η y := hη.differentiable (by norm_num) y
    have h := (hη_d.hasFDerivAt.fun_mul hη_d.hasFDerivAt).fderiv
    have hsq : (fun z ↦ (η z) ^ 2) = fun z ↦ η z * η z := funext fun z ↦ sq (η z)
    rw [hsq, h, add_apply, smul_apply, smul_eq_mul,
      ← inner_gradReal_eq_fderiv]
    ring
  have hV_fderiv : ∀ y w : Euclid3,
      fderiv ℝ V y w = (2 * η y * ⟪gradReal η y, w⟫_ℝ) • y + (η y) ^ 2 • w := fun y w ↦ by
    have hη2_d : DifferentiableAt ℝ (fun z ↦ (η z) ^ 2) y :=
      (hη.pow 2).differentiable (by norm_num) y
    have hfd : HasFDerivAt (fun z : Euclid3 ↦ (η z) ^ 2 • z)
        ((η y) ^ 2 • ContinuousLinearMap.id ℝ Euclid3 +
          (fderiv ℝ (fun z ↦ (η z) ^ 2) y).smulRight y) y :=
      hη2_d.hasFDerivAt.fun_smul (hasFDerivAt_id y)
    have hV_eq : V = fun z ↦ (η z) ^ 2 • z := rfl
    rw [hV_eq, hfd.fderiv, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hη_sq_fderiv, add_comm]
  have hV_div : ∀ y : Euclid3,
      fderivDivergence V y = 3 * (η y) ^ 2 + 2 * η y * ⟪gradReal η y, y⟫_ℝ := fun y ↦ by
    have hη2_d : DifferentiableAt ℝ (fun z ↦ (η z) ^ 2) y :=
      (hη.pow 2).differentiable (by norm_num) y
    have hdiv_id : fderivDivergence (fun z : Euclid3 ↦ z) y = 3 := by
      have hproj : ∀ i : Fin 3,
          fderiv ℝ (fun z : Euclid3 ↦ z.ofLp i) y (EuclideanSpace.single i (1 : ℝ)) = 1 :=
        fun i ↦ by
          let L : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj i
          have hfd : HasFDerivAt (fun z : Euclid3 ↦ z.ofLp i) L y := L.hasFDerivAt
          rw [hfd.fderiv]; simp [L]
      simp [fderivDivergence_apply, hproj]
    rw [show V = fun z ↦ (η z) ^ 2 • z from rfl,
      fderivDivergence_smul_at hη2_d differentiableAt_fun_id, hdiv_id,
      inner_gradReal_eq_fderiv, hη_sq_fderiv]
    ring
  let divFormula : Euclid3 → ℝ := fun y ↦
    if y = x then 0
    else (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2 -
      4 * η y * ⟪gradReal η y, D.greenGrad x y⟫_ℝ * ⟪y, D.greenGrad x y⟫_ℝ +
      2 * η y * ⟪gradReal η y, y⟫_ℝ * ‖D.greenGrad x y‖ ^ 2
  have hdivR_eq : EqOn (fderivDivergence R) divFormula D.openSet := by
    intro y hy
    by_cases hyB : y ∈ ball x r
    · have h0 : fderivDivergence R y = 0 :=
        fderivDivergence_eq_zero_of_eventuallyEq_zero
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) hR_zero_in)
      rw [h0]
      by_cases hyx : y = x
      · simp [divFormula, hyx]
      · simp [divFormula, hyx, hη_in y hyB]
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hr)
      have hU : D.openSet \ {x} ∈ 𝓝 y :=
        (D.isOpen_openSet.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
      have hR_ev : R =ᶠ[𝓝 y] fun z ↦
          ‖gradReal (D.green x) z‖ ^ 2 • V z -
            (2 * ⟪V z, gradReal (D.green x) z⟫_ℝ) • gradReal (D.green x) z :=
        Filter.eventually_of_mem hU fun z hz ↦ by
          simp only [R, show z ≠ x from hz.2, ↓reduceIte, D.gradReal_green_eqOn hx hz]
      rw [fderivDivergence_eq_of_eventuallyEq hR_ev,
        fderivDivergence_rellich_at (D.green_harmonicOnNhd hx y ⟨hy, hyx⟩).1
          (by rw [(D.green_harmonicOnNhd hx y ⟨hy, hyx⟩).2.self_of_nhds]; rfl)
          (hV_cd.differentiable (by norm_num) y),
        D.gradReal_green_eqOn hx ⟨hy, hyx⟩, hV_div y, hV_fderiv y (D.greenGrad x y),
        inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        real_inner_self_eq_norm_sq]
      simp only [divFormula, hyx, ↓reduceIte]
      ring
  have hdivFormula_c : ContinuousOn divFormula (closure D.openSet) := by
    intro y hy
    by_cases hyB : y ∈ ball x r
    · have hev : divFormula =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) fun z hz ↦ by
          by_cases hzx : z = x
          · simp [divFormula, hzx]
          · simp [divFormula, hzx, hη_in z hz]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hr)
      have hgη_c : ContinuousOn (gradReal η) (closure D.openSet \ {x}) :=
        (contDiff_gradReal_of_le (m := 1) hη (by norm_num)).continuous.continuousOn
      have h1 : ContinuousOn (fun z ↦ (η z) ^ 2 * ‖D.greenGrad x z‖ ^ 2 -
          4 * η z * ⟪gradReal η z, D.greenGrad x z⟫_ℝ * ⟪z, D.greenGrad x z⟫_ℝ +
          2 * η z * ⟪gradReal η z, z⟫_ℝ * ‖D.greenGrad x z‖ ^ 2) (closure D.openSet \ {x}) :=
        ((((hη.continuous.continuousOn.pow 2).mul
          ((D.greenGrad_continuousOn hx).norm.pow 2)).sub
          (((continuousOn_const.mul hη.continuous.continuousOn).mul
            (hgη_c.inner (D.greenGrad_continuousOn hx))).mul
            (continuousOn_id.inner (D.greenGrad_continuousOn hx)))).add
          (((continuousOn_const.mul hη.continuous.continuousOn).mul
            (hgη_c.inner continuousOn_id)).mul
            ((D.greenGrad_continuousOn hx).norm.pow 2)))
      have hcl_nhd : closure D.openSet \ {x} ∈ 𝓝[closure D.openSet] y :=
        mem_nhdsWithin.mpr ⟨{x}ᶜ, isOpen_compl_singleton, hyx, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩⟩
      exact ((h1.continuousWithinAt ⟨hy, hyx⟩).mono_of_mem_nhdsWithin hcl_nhd).congr_of_eventuallyEq
        (Filter.eventually_of_mem hcl_nhd fun z hz ↦ by
          simp only [divFormula, show z ≠ x from hz.2, ↓reduceIte])
        (by simp only [divFormula, hyx, ↓reduceIte])
  have hdiv_int : IntegrableOn (fderivDivergence R) D.openSet volume :=
    ((hdivFormula_c.integrableOn_compact D.isCompact_closure_openSet).mono_set
      subset_closure).congr_fun hdivR_eq.symm D.isOpen_openSet.measurableSet
  have hgg := D.gaussGreen_of_contDiffOn hR_cd hR_c hdiv_int
  rw [setIntegral_congr_fun D.isOpen_openSet.measurableSet hdivR_eq] at hgg
  have hbdry : ∫ Q, ⟪R Q, D.outwardNormal Q⟫_ℝ ∂D.surfaceMeasure =
      -∫ Q, (η Q) ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ * (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure := by
    rw [← integral_neg, ← D.setIntegral_frontier_eq_integral_surfaceMeasure,
      ← D.setIntegral_frontier_eq_integral_surfaceMeasure]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun Q hQ ↦ ?_
    have hQne : Q ≠ x := fun h ↦ (D.isOpen_openSet.frontier_eq ▸ hQ).2 (h ▸ hx)
    have hν1 : ‖D.outwardNormal Q‖ = 1 := D.norm_outwardNormal (D.frontier_subset_compl_zero hQ)
    rw [show R Q = ‖D.greenGrad x Q‖ ^ 2 • V Q -
        (2 * ⟪V Q, D.greenGrad x Q⟫_ℝ) • D.greenGrad x Q by simp [R, hQne],
      D.greenGrad_eq_normal_smul hx hQ]
    simp only [V, norm_smul, Real.norm_eq_abs, abs_neg, hν1, mul_one, sq_abs, inner_sub_left,
      inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, one_pow]
    ring
  -- Continuity & integrability of the RHS upper bound `|η y| * ‖∇η y‖ * ‖∇G_x y‖²`
  have hrhs_c : ContinuousOn (fun y ↦ |η y| * ‖gradReal η y‖ * ‖D.greenGrad x y‖ ^ 2)
      (closure D.openSet) := by
    intro y hy
    by_cases hyB : y ∈ ball x r
    · have hev : (fun z ↦ |η z| * ‖gradReal η z‖ * ‖D.greenGrad x z‖ ^ 2) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) fun z hz ↦ by
          simp [hη_in z hz]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hr)
      have h1 : ContinuousOn (fun z ↦ |η z| * ‖gradReal η z‖ * ‖D.greenGrad x z‖ ^ 2)
          (closure D.openSet \ {x}) :=
        ((hη.continuous.abs.continuousOn.mul
          (contDiff_gradReal_of_le (m := 1) hη (by norm_num)).continuous.norm.continuousOn).mono
          sdiff_subset).mul ((D.greenGrad_continuousOn hx).norm.pow 2)
      have hcl_nhd : closure D.openSet \ {x} ∈ 𝓝[closure D.openSet] y :=
        mem_nhdsWithin.mpr ⟨{x}ᶜ, isOpen_compl_singleton, hyx, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩⟩
      exact (h1.continuousWithinAt ⟨hy, hyx⟩).mono_of_mem_nhdsWithin hcl_nhd
  have hrhs_int : IntegrableOn (fun y ↦ |η y| * ‖gradReal η y‖ * ‖D.greenGrad x y‖ ^ 2)
      D.openSet volume :=
    (hrhs_c.integrableOn_compact D.isCompact_closure_openSet).mono_set subset_closure
  -- Pointwise miracle-sign inequality: `-divFormula y ≤ 6 * D.rMax * |η y| * ‖∇η y‖ * ‖∇G_x y‖²`
  have hpt : ∀ y ∈ D.openSet,
      -divFormula y ≤ 6 * D.rMax * (|η y| * ‖gradReal η y‖ * ‖D.greenGrad x y‖ ^ 2) := by
    intro y hy
    by_cases hyx : y = x
    · simp only [divFormula, hyx, ↓reduceIte, neg_zero]
      positivity [D.hrMax_pos]
    · simp only [divFormula, hyx, ↓reduceIte]
      have hy_norm : ‖y‖ ≤ D.rMax :=
        (mem_ball_zero_iff.mp (D.openSet_subset_ball_rMax hy)).le
      set g := D.greenGrad x y
      have h1 : 4 * η y * ⟪gradReal η y, g⟫_ℝ * ⟪y, g⟫_ℝ ≤
          4 * D.rMax * (|η y| * ‖gradReal η y‖ * ‖g‖ ^ 2) := by
        calc 4 * η y * ⟪gradReal η y, g⟫_ℝ * ⟪y, g⟫_ℝ
            ≤ |4 * η y * ⟪gradReal η y, g⟫_ℝ * ⟪y, g⟫_ℝ| := le_abs_self _
          _ = 4 * |η y| * |⟪gradReal η y, g⟫_ℝ| * |⟪y, g⟫_ℝ| := by
              simp [abs_mul]
          _ ≤ 4 * |η y| * (‖gradReal η y‖ * ‖g‖) * (‖y‖ * ‖g‖) := by
              gcongr
              · exact abs_real_inner_le_norm _ _
              · exact abs_real_inner_le_norm _ _
          _ ≤ 4 * |η y| * (‖gradReal η y‖ * ‖g‖) * (D.rMax * ‖g‖) := by gcongr
          _ = 4 * D.rMax * (|η y| * ‖gradReal η y‖ * ‖g‖ ^ 2) := by ring
      have h2 : -(2 * η y * ⟪gradReal η y, y⟫_ℝ * ‖g‖ ^ 2) ≤
          2 * D.rMax * (|η y| * ‖gradReal η y‖ * ‖g‖ ^ 2) := by
        calc -(2 * η y * ⟪gradReal η y, y⟫_ℝ * ‖g‖ ^ 2)
            ≤ |-(2 * η y * ⟪gradReal η y, y⟫_ℝ * ‖g‖ ^ 2)| := le_abs_self _
          _ = 2 * |η y| * |⟪gradReal η y, y⟫_ℝ| * ‖g‖ ^ 2 := by
              simp [abs_mul, abs_neg]
          _ ≤ 2 * |η y| * (‖gradReal η y‖ * ‖y‖) * ‖g‖ ^ 2 := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ 2 * |η y| * (‖gradReal η y‖ * D.rMax) * ‖g‖ ^ 2 := by gcongr
          _ = 2 * D.rMax * (|η y| * ‖gradReal η y‖ * ‖g‖ ^ 2) := by ring
      have h3 : 0 ≤ (η y) ^ 2 * ‖g‖ ^ 2 := by positivity
      linarith
  have hmono := setIntegral_mono_on
    ((hdivFormula_c.integrableOn_compact D.isCompact_closure_openSet).mono_set
      subset_closure).fun_neg
    (hrhs_int.const_mul (6 * D.rMax)) D.isOpen_openSet.measurableSet hpt
  rw [integral_neg, integral_const_mul] at hmono
  linarith

/-- Explicit unweighted boundary form of `rellich_local_poissonKernel_sq_le` using the uniform
lower bound `⟪Q, ν(Q)⟫ ≥ D.rMin² / √(D.rMin² + D.M²)`. -/
theorem SmoothStarDomain.rellich_local_poissonKernel_sq_le_explicit (D : SmoothStarDomain)
    {x : Euclid3} (hx : x ∈ D.openSet) {η : Euclid3 → ℝ}
    (hη : ContDiff ℝ 2 η) (hη_zero : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ)) :
    ∫ Q, (η Q) ^ 2 * (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure ≤
      (6 * D.rMax * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2) *
        ∫ y in D.openSet, |η y| * ‖gradReal η y‖ * ‖D.greenGrad x y‖ ^ 2 := by
  set c₀ : ℝ := D.rMin ^ 2 / Real.sqrt (D.rMin ^ 2 + D.M ^ 2)
  have hc₀ : 0 < c₀ :=
    div_pos (sq_pos_of_pos D.hrMin_pos) (Real.sqrt_pos.mpr (by positivity [D.hrMin_pos]))
  have hbase := D.rellich_local_poissonKernel_sq_le hx hη hη_zero
  have hint_lhs : Integrable (fun Q ↦ (η Q) ^ 2 * (D.poissonKernel x Q) ^ 2) D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn
      ((hη.continuous.continuousOn.pow 2).mul ((D.poissonKernel_continuousOn hx).pow 2))
  have hint_mid : Integrable
      (fun Q ↦ (η Q) ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ * (D.poissonKernel x Q) ^ 2)
      D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn
      (((hη.continuous.continuousOn.pow 2).mul
        (continuousOn_id.inner (D.contDiffOn_outwardNormal.continuousOn.mono
          D.frontier_subset_compl_zero))).mul ((D.poissonKernel_continuousOn hx).pow 2))
  have hlow : c₀ * ∫ Q, (η Q) ^ 2 * (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure ≤
      ∫ Q, (η Q) ^ 2 * ⟪Q, D.outwardNormal Q⟫_ℝ * (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure := by
    rw [← integral_const_mul, ← D.setIntegral_frontier_eq_integral_surfaceMeasure,
      ← D.setIntegral_frontier_eq_integral_surfaceMeasure]
    refine setIntegral_mono_on (hint_lhs.const_mul c₀).integrableOn hint_mid.integrableOn
      isClosed_frontier.measurableSet fun Q hQ ↦ ?_
    have hq := D.inner_self_outwardNormal_ge hQ
    have hnn : 0 ≤ (η Q) ^ 2 * (D.poissonKernel x Q) ^ 2 := by positivity
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hbase) (inv_nonneg.mpr hc₀.le)
  have hconst : c₀⁻¹ * (6 * D.rMax) =
      6 * D.rMax * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2 := by
    have hs : 0 < Real.sqrt (D.rMin ^ 2 + D.M ^ 2) :=
      Real.sqrt_pos.mpr (by positivity [D.hrMin_pos])
    dsimp only [c₀]
    field_simp [D.hrMin_pos.ne', hs.ne']
  rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul, ← mul_assoc, hconst] at hmul
  exact hmul

end

end MeasureTheory
