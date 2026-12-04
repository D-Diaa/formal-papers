/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelCarleson

/-!
# Boundary Caccioppoli and `B₂` Reverse Hölder Inequalities for the Poisson Kernel

This module establishes the boundary Caccioppoli inequality for the Green's function and the
local and global `B₂` reverse Hölder inequalities for the Poisson kernel `D.poissonKernel` on
`SmoothStarDomain`s, with all constants uniform in `(rMin, rMax, M)`:

1. **Boundary Caccioppoli inequality** (`SmoothStarDomain.green_boundary_caccioppoli`):
   `∫_D η² ‖∇G_D(x, ·)‖² ≤ 4 ∫_D G_D(x, ·)² ‖∇η‖²` for any `C²` cutoff `η` vanishing near `x`.
2. **Local `B₂` reverse Hölder** (`exists_poissonKernel_reverseHolder_two`):
   combining `rellich_local_poissonKernel_sq_le_explicit`, boundary Caccioppoli, Carleson's
   estimate, and lower Green–harmonic measure comparability.
3. **Global `L²` bound and all-scales `B₂` for `k_0`**
   (`exists_poissonKernel_zero_l2_bound`, `exists_poissonKernel_zero_reverseHolder_two`).
-/

public section

open scoped Topology ENNReal NNReal InnerProductSpace
open MeasureTheory Set Filter Metric InnerProductSpace

namespace MeasureTheory

noncomputable section

private lemma SmoothStarDomain.continuousOn_closure_of_zero_nhds (D : SmoothStarDomain)
    {x : Euclid3} {E : Type*} [TopologicalSpace E] [Zero E] {f : Euclid3 → E}
    (hf_zero : f =ᶠ[𝓝 x] fun _ ↦ (0 : E))
    (hf_cont : ContinuousOn f (closure D.openSet \ {x})) :
    ContinuousOn f (closure D.openSet) := by
  obtain ⟨ρ, hρ, h0⟩ := Metric.eventually_nhds_iff_ball.mp hf_zero
  intro y hy
  by_cases hyB : y ∈ ball x ρ
  · exact (continuousAt_const.congr
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) fun z hz ↦ (h0 z hz).symm)
      ).continuousWithinAt
  · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hρ)
    have hcl_nhd : closure D.openSet \ {x} ∈ 𝓝[closure D.openSet] y :=
      mem_nhdsWithin.mpr ⟨{x}ᶜ, isOpen_compl_singleton, hyx, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩⟩
    exact (hf_cont.continuousWithinAt ⟨hy, hyx⟩).mono_of_mem_nhdsWithin hcl_nhd

private lemma SmoothStarDomain.integrableOn_openSet_of_zero_nhds (D : SmoothStarDomain)
    {x : Euclid3} {f : Euclid3 → ℝ}
    (hf_zero : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ))
    (hf_cont : ContinuousOn f (closure D.openSet \ {x})) :
    IntegrableOn f D.openSet volume :=
  ((D.continuousOn_closure_of_zero_nhds hf_zero hf_cont).integrableOn_compact
    D.isCompact_closure_openSet).mono_set subset_closure

/-- **Boundary Caccioppoli inequality** for the Green's function `D.green x`:
for any `C²` cutoff `η` vanishing on a neighborhood of the pole `x`,
`∫_D η² ‖∇G_D(x, ·)‖² ≤ 4 ∫_D G_D(x, ·)² ‖∇η‖²`. -/
theorem SmoothStarDomain.green_boundary_caccioppoli (D : SmoothStarDomain)
    {x : Euclid3} (hx : x ∈ D.openSet) {η : Euclid3 → ℝ}
    (hη : ContDiff ℝ 2 η) (hη_zero : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ)) :
    ∫ y in D.openSet, (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2 ≤
      4 * ∫ y in D.openSet, (D.green x y) ^ 2 * ‖gradReal η y‖ ^ 2 := by
  obtain ⟨r, hr, hη_in⟩ := Metric.eventually_nhds_iff_ball.mp hη_zero
  let F : Euclid3 → Euclid3 := fun y ↦
    if y = x then 0 else ((η y) ^ 2 * D.green x y) • D.greenGrad x y
  let divF : Euclid3 → ℝ := fun y ↦
    if y = x then 0
    else (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2 +
      2 * η y * D.green x y * ⟪gradReal η y, D.greenGrad x y⟫_ℝ
  have hF_zero_in : ∀ y ∈ ball x r, F y = 0 := fun y hy ↦ by
    by_cases hyx : y = x
    · simp [F, hyx]
    · simp [F, hyx, hη_in y hy]
  have hgradη_zero_in : ∀ y ∈ ball x r, gradReal η y = 0 := fun y hy ↦
    gradReal_eq_zero_of_eventuallyEq_zero
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hη_in)
  have hdivF_zero_in : ∀ y ∈ ball x r, divF y = 0 := fun y hy ↦ by
    by_cases hyx : y = x
    · simp [divF, hyx]
    · simp [divF, hyx, hη_in y hy, hgradη_zero_in y hy]
  have hF_cd : ContDiffOn ℝ 1 F D.openSet := by
    intro y hy
    by_cases hyB : y ∈ ball x r
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) hF_zero_in)).contDiffWithinAt
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hr)
      have hU : D.openSet \ {x} ∈ 𝓝 y :=
        (D.isOpen_openSet.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
      have hG_cd : ContDiffAt ℝ 1 (D.green x) y :=
        ((D.green_harmonicOnNhd hx y ⟨hy, hyx⟩).1.of_le (by norm_num))
      have hGG_cd : ContDiffAt ℝ 1 (D.greenGrad x) y := by
        have h1 : ContDiffOn ℝ 1 (gradReal (D.green x)) (D.openSet \ {x}) :=
          contDiffOn_gradReal (D.isOpen_openSet.sdiff isClosed_singleton)
            (fun z hz ↦ (D.green_harmonicOnNhd hx z hz).1.contDiffWithinAt) (by norm_num)
        exact (h1.contDiffAt hU).congr_of_eventuallyEq
          (Filter.eventually_of_mem hU fun z hz ↦ (D.gradReal_green_eqOn hx hz).symm)
      have hF_ev : F =ᶠ[𝓝 y] fun z ↦ ((η z) ^ 2 * D.green x z) • D.greenGrad x z :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hyx) fun z hz ↦ by
          simp only [F, show z ≠ x from hz, ↓reduceIte]
      exact ((((hη.of_le one_le_two).contDiffAt.pow 2).mul hG_cd).smul hGG_cd)
        |>.congr_of_eventuallyEq hF_ev |>.contDiffWithinAt
  have hF_c : ContinuousOn F (closure D.openSet) := by
    intro y hy
    by_cases hyB : y ∈ ball x r
    · exact (continuousAt_const.congr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) fun z hz ↦ (hF_zero_in z hz).symm)
        ).continuousWithinAt
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hr)
      have h1 : ContinuousOn (fun z ↦ ((η z) ^ 2 * D.green x z) • D.greenGrad x z)
          (closure D.openSet \ {x}) :=
        ((hη.continuous.continuousOn.pow 2).mul (D.green_continuousOn hx)).smul
          (D.greenGrad_continuousOn hx)
      have hcl_nhd : closure D.openSet \ {x} ∈ 𝓝[closure D.openSet] y :=
        mem_nhdsWithin.mpr ⟨{x}ᶜ, isOpen_compl_singleton, hyx, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩⟩
      exact ((h1.continuousWithinAt ⟨hy, hyx⟩).mono_of_mem_nhdsWithin hcl_nhd)
        |>.congr_of_eventuallyEq
        (Filter.eventually_of_mem hcl_nhd fun z hz ↦ by
          simp only [F, show z ≠ x from hz.2, ↓reduceIte])
        (by simp only [F, hyx, ↓reduceIte])
  have hdivF_c : ContinuousOn divF (closure D.openSet) := by
    intro y hy
    by_cases hyB : y ∈ ball x r
    · exact (continuousAt_const.congr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) fun z hz ↦ (hdivF_zero_in z hz).symm)
        ).continuousWithinAt
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hr)
      have hgradη_c : Continuous (gradReal η) :=
        continuousOn_univ.mp
          (contDiffOn_gradReal (m := 1) isOpen_univ hη.contDiffOn (by norm_num)).continuousOn
      have h1 : ContinuousOn
          (fun z ↦ (η z) ^ 2 * ‖D.greenGrad x z‖ ^ 2 +
            2 * η z * D.green x z * ⟪gradReal η z, D.greenGrad x z⟫_ℝ)
          (closure D.openSet \ {x}) :=
        ((hη.continuous.continuousOn.pow 2).mul ((D.greenGrad_continuousOn hx).norm.pow 2)).add
          (((continuousOn_const.mul hη.continuous.continuousOn).mul (D.green_continuousOn hx)).mul
            (hgradη_c.continuousOn.inner (D.greenGrad_continuousOn hx)))
      have hcl_nhd : closure D.openSet \ {x} ∈ 𝓝[closure D.openSet] y :=
        mem_nhdsWithin.mpr ⟨{x}ᶜ, isOpen_compl_singleton, hyx, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩⟩
      exact ((h1.continuousWithinAt ⟨hy, hyx⟩).mono_of_mem_nhdsWithin hcl_nhd)
        |>.congr_of_eventuallyEq
        (Filter.eventually_of_mem hcl_nhd fun z hz ↦ by
          simp only [divF, show z ≠ x from hz.2, ↓reduceIte])
        (by simp only [divF, hyx, ↓reduceIte])
  have hdiv_eq : EqOn (fderivDivergence F) divF D.openSet := by
    intro y hy
    by_cases hyB : y ∈ ball x r
    · rw [fderivDivergence_eq_zero_of_eventuallyEq_zero
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) hF_zero_in), hdivF_zero_in y hyB]
    · have hyx : y ≠ x := fun h ↦ hyB (h ▸ mem_ball_self hr)
      have hU : D.openSet \ {x} ∈ 𝓝 y :=
        (D.isOpen_openSet.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
      have hG_h := D.green_harmonicOnNhd hx y ⟨hy, hyx⟩
      have hG_c2 : ContDiffAt ℝ 2 (D.green x) y := hG_h.1
      have hG_d : DifferentiableAt ℝ (D.green x) y := hG_c2.differentiableAt (by norm_num)
      have hη_d : DifferentiableAt ℝ η y := hη.differentiable (by norm_num) y
      have hη2_d : DifferentiableAt ℝ (fun z ↦ (η z) ^ 2) y := hη_d.pow 2
      have hGG_ev : D.greenGrad x =ᶠ[𝓝 y] gradReal (D.green x) :=
        Filter.eventually_of_mem hU fun z hz ↦ (D.gradReal_green_eqOn hx hz).symm
      have hGG_d : DifferentiableAt ℝ (D.greenGrad x) y := by
        have h1 : ContDiffOn ℝ 1 (gradReal (D.green x)) (D.openSet \ {x}) :=
          contDiffOn_gradReal (D.isOpen_openSet.sdiff isClosed_singleton)
            (fun z hz ↦ (D.green_harmonicOnNhd hx z hz).1.contDiffWithinAt) (by norm_num)
        exact ((h1.contDiffAt hU).congr_of_eventuallyEq hGG_ev).differentiableAt one_ne_zero
      have hdivGG : fderivDivergence (D.greenGrad x) y = 0 := by
        rw [fderivDivergence_eq_of_eventuallyEq hGG_ev,
          fderivDivergence_gradReal_eq_laplacian hG_c2]
        exact hG_h.2.self_of_nhds
      have hF_ev : F =ᶠ[𝓝 y] fun z ↦ ((η z) ^ 2 * D.green x z) • D.greenGrad x z :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hyx) fun z hz ↦ by
          simp only [F, show z ≠ x from hz, ↓reduceIte]
      have hgrad_η2 : gradReal (fun z ↦ (η z) ^ 2) y = (2 * η y) • gradReal η y := by
        have hsq : (fun z ↦ (η z) ^ 2) = fun z ↦ η z * η z := funext fun z ↦ sq (η z)
        rw [hsq, gradReal_mul_at hη_d hη_d, ← two_smul ℝ, smul_smul, mul_comm (2 : ℝ)]
      have hprod_d : DifferentiableAt ℝ (fun z ↦ (η z) ^ 2 * D.green x z) y := hη2_d.mul hG_d
      rw [fderivDivergence_eq_of_eventuallyEq hF_ev,
        fderivDivergence_smul_at hprod_d hGG_d, hdivGG, mul_zero, add_zero,
        gradReal_mul_at hη2_d hG_d, hgrad_η2, D.gradReal_green_eqOn hx ⟨hy, hyx⟩,
        inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        conj_trivial, conj_trivial, conj_trivial, real_inner_self_eq_norm_sq]
      simp only [divF, hyx, ↓reduceIte]; ring
  have hdiv_int : IntegrableOn (fderivDivergence F) D.openSet volume :=
    ((hdivF_c.integrableOn_compact D.isCompact_closure_openSet).mono_set subset_closure).congr_fun
      hdiv_eq.symm D.isOpen_openSet.measurableSet
  have hgg := D.gaussGreen_of_contDiffOn hF_cd hF_c hdiv_int
  rw [setIntegral_congr_fun D.isOpen_openSet.measurableSet hdiv_eq] at hgg
  have hbdry_zero : ∫ Q, ⟪F Q, D.outwardNormal Q⟫_ℝ ∂D.surfaceMeasure = 0 := by
    rw [← D.setIntegral_frontier_eq_integral_surfaceMeasure]
    refine setIntegral_eq_zero_of_forall_eq_zero fun Q hQ ↦ ?_
    have hQx : Q ≠ x := fun h ↦ (D.isOpen_openSet.frontier_eq ▸ hQ).2 (h ▸ hx)
    simp only [F, hQx, ↓reduceIte, D.green_eq_zero_frontier hx hQ, mul_zero, zero_smul,
      inner_zero_left]
  have hdiv_zero : ∫ y in D.openSet, divF y = 0 := by linarith
  have hA_c : ContinuousOn (fun y ↦ if y = x then (0 : ℝ) else (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2)
      (closure D.openSet) :=
    D.continuousOn_closure_of_zero_nhds
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun z hz ↦ by
        by_cases hzx : z = x <;> simp [hzx, hη_in z hz])
      (((hη.continuous.continuousOn.pow 2).mul ((D.greenGrad_continuousOn hx).norm.pow 2)).congr
        fun z hz ↦ by simp [show z ≠ x from hz.2])
  have hgradη_c : Continuous (gradReal η) :=
    continuousOn_univ.mp
      (contDiffOn_gradReal (m := 1) isOpen_univ hη.contDiffOn (by norm_num)).continuousOn
  have hB_c : ContinuousOn
      (fun y ↦ if y = x then (0 : ℝ) else (D.green x y) ^ 2 * ‖gradReal η y‖ ^ 2)
      (closure D.openSet) :=
    D.continuousOn_closure_of_zero_nhds
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun z hz ↦ by
        by_cases hzx : z = x <;> simp [hzx, hgradη_zero_in z hz])
      ((((D.green_continuousOn hx).pow 2).mul (hgradη_c.continuousOn.norm.pow 2)).congr
        fun z hz ↦ by simp [show z ≠ x from hz.2])
  have hA_eq : EqOn (fun y ↦ (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2)
      (fun y ↦ if y = x then 0 else (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2) D.openSet := fun y _ ↦ by
    by_cases hyx : y = x
    · subst hyx; simp [hη_in y (mem_ball_self hr)]
    · simp [hyx]
  have hB_eq : EqOn (fun y ↦ (D.green x y) ^ 2 * ‖gradReal η y‖ ^ 2)
      (fun y ↦ if y = x then 0 else (D.green x y) ^ 2 * ‖gradReal η y‖ ^ 2) D.openSet :=
    fun y _ ↦ by
    by_cases hyx : y = x
    · subst hyx; simp [hgradη_zero_in y (mem_ball_self hr)]
    · simp [hyx]
  have hA_int : IntegrableOn (fun y ↦ if y = x then (0 : ℝ) else (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2)
      D.openSet volume :=
    (hA_c.integrableOn_compact D.isCompact_closure_openSet).mono_set subset_closure
  have hB_int : IntegrableOn
      (fun y ↦ if y = x then (0 : ℝ) else (D.green x y) ^ 2 * ‖gradReal η y‖ ^ 2)
      D.openSet volume :=
    (hB_c.integrableOn_compact D.isCompact_closure_openSet).mono_set subset_closure
  have hdiv_int : IntegrableOn divF D.openSet volume :=
    (hdivF_c.integrableOn_compact D.isCompact_closure_openSet).mono_set subset_closure
  have hpt : ∀ y ∈ D.openSet,
      (1 / 2 : ℝ) * (if y = x then (0 : ℝ) else (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2) ≤
        divF y + 2 * (if y = x then (0 : ℝ) else (D.green x y) ^ 2 * ‖gradReal η y‖ ^ 2) := by
    intro y _
    by_cases hyx : y = x
    · simp [divF, hyx]
    · simp only [divF, hyx, ↓reduceIte]
      have hcs : |⟪gradReal η y, D.greenGrad x y⟫_ℝ| ≤ ‖gradReal η y‖ * ‖D.greenGrad x y‖ :=
        abs_real_inner_le_norm _ _
      have habs : -(2 * η y * D.green x y * ⟪gradReal η y, D.greenGrad x y⟫_ℝ) ≤
          2 * (|η y| * ‖D.greenGrad x y‖) * (|D.green x y| * ‖gradReal η y‖) := by
        calc -(2 * η y * D.green x y * ⟪gradReal η y, D.greenGrad x y⟫_ℝ)
            ≤ |2 * η y * D.green x y * ⟪gradReal η y, D.greenGrad x y⟫_ℝ| := neg_le_abs _
          _ = 2 * |η y| * |D.green x y| * |⟪gradReal η y, D.greenGrad x y⟫_ℝ| := by
              simp [abs_mul]
          _ ≤ 2 * |η y| * |D.green x y| * (‖gradReal η y‖ * ‖D.greenGrad x y‖) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = 2 * (|η y| * ‖D.greenGrad x y‖) * (|D.green x y| * ‖gradReal η y‖) := by ring
      have hamgm : 2 * (|η y| * ‖D.greenGrad x y‖) * (|D.green x y| * ‖gradReal η y‖) ≤
          (1 / 2 : ℝ) * (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2 +
            2 * (D.green x y) ^ 2 * ‖gradReal η y‖ ^ 2 := by
        have hsq : 0 ≤ (|η y| * ‖D.greenGrad x y‖ - 2 * (|D.green x y| * ‖gradReal η y‖)) ^ 2 :=
          sq_nonneg _
        have h3 : |η y| ^ 2 = (η y) ^ 2 := sq_abs _
        have h4 : |D.green x y| ^ 2 = (D.green x y) ^ 2 := sq_abs _
        nlinarith [hsq, h3, h4]
      linarith
  have hint : ∫ y in D.openSet,
        (1 / 2 : ℝ) * (if y = x then (0 : ℝ) else (η y) ^ 2 * ‖D.greenGrad x y‖ ^ 2) ≤
      ∫ y in D.openSet,
        (divF y + 2 * (if y = x then (0 : ℝ) else (D.green x y) ^ 2 * ‖gradReal η y‖ ^ 2)) :=
    setIntegral_mono_on (hA_int.const_mul (1 / 2))
      (hdiv_int.add (hB_int.const_mul 2)) D.isOpen_openSet.measurableSet hpt
  rw [integral_const_mul, integral_add hdiv_int (hB_int.const_mul 2), hdiv_zero, zero_add,
    integral_const_mul] at hint
  rw [setIntegral_congr_fun D.isOpen_openSet.measurableSet hA_eq,
    setIntegral_congr_fun D.isOpen_openSet.measurableSet hB_eq]
  linarith

private lemma volume_real_ball_euclid3 (z : Euclid3) {r : ℝ} (hr : 0 < r) :
    volume.real (ball z r) = r ^ 3 * volume.real (ball (0 : Euclid3) 1) := by
  have h := Measure.addHaar_ball (volume : Measure Euclid3) z hr.le
  simp only [finrank_euclideanSpace_fin] at h
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    measureReal_def]

/-- **Local `B₂` reverse Hölder inequality** for the Poisson kernel `D.poissonKernel x` on balls
`ball Q₀ r` bounded away from the pole `x`, with constant uniform in `(rMin, rMax, M)`. -/
theorem exists_poissonKernel_reverseHolder_two {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_B2 > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → 8 * D.harnackScaleFactor * r ≤ rMin / 2 →
      ∀ {x : Euclid3}, x ∈ D.openSet →
        x ∉ closedBall Q₀ (8 * D.harnackScaleFactor * r) →
        ∫ Q in ball Q₀ r, (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure ≤
          C_B2 * (D.surfaceMeasure.real (ball Q₀ r))⁻¹ *
            (D.harmonicMeasure x (ball Q₀ r)).toReal ^ 2 := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C₁, hC₁, _, _, hcut⟩ := exists_radialCutoff_deriv_bounds
  obtain ⟨C_carl, hC_carl, hcarl⟩ := exists_carleson_estimate hrMin hrMinMax hM
  obtain ⟨C_lo, hC_lo, hlo⟩ := exists_green_le_harmonicMeasure_ball (M := M) hrMin hrMinMax
  set c_cork : ℝ := 1 / (4 * rMax * (Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2))
  have hc_pos : 0 < c_cork := by
    have hs : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set C_sc : ℝ := (27 : ℝ) ^ (Nat.floor (8 / c_cork) + 1)
  have hCsc_pos : 0 < C_sc := by positivity
  set C_rel : ℝ := 6 * rMax * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hCrel_pos : 0 < C_rel := by
    have hs : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set ω₃ : ℝ := volume.real (ball (0 : Euclid3) 1)
  have hω₃_pos : 0 < ω₃ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C_up : ℝ := surfaceUpperConst rMin rMax M
  have hCup_pos : 0 < C_up := surfaceUpperConst_pos hrMin hrMax
  set C_B2 : ℝ := 64 * C_rel * C₁ ^ 3 * ω₃ * C_carl ^ 2 * C_sc ^ 2 * C_lo ^ 2 * C_up
  have hCB2_pos : 0 < C_B2 := by positivity
  refine ⟨C_B2, hCB2_pos, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr h8κr {x} hx hx_out ↦ ?_⟩
  have hκ4 : 4 ≤ D.harnackScaleFactor := D.harnackScaleFactor_ge_four
  have hc_eq : D.corkRadiusFactor = c_cork := by
    rw [D.corkRadiusFactor_def, D.gaugeLipConst_def, hDmin, hDmax, hDM]
  have h4r_le_2rMax : 4 * r ≤ 2 * D.rMax := by
    have h1 : 32 * r ≤ 8 * D.harnackScaleFactor * r := by nlinarith
    linarith [D.hrMin_le_rMax]
  let η : Euclid3 → ℝ := radialCutoff Q₀ r
  let ψ : Euclid3 → ℝ := radialCutoff Q₀ (2 * r)
  have hη_cd : ContDiff ℝ 2 η := (contDiff_radialCutoff Q₀ r).of_le (by simp)
  have hψ_cd : ContDiff ℝ 2 ψ := (contDiff_radialCutoff Q₀ (2 * r)).of_le (by simp)
  have hx_dist : 8 * D.harnackScaleFactor * r < ‖x - Q₀‖ := by
    simpa [mem_closedBall, dist_eq_norm] using hx_out
  have hη_zero : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    refine Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self (show (0 : ℝ) < r by positivity))) fun y hy ↦ ?_
    have hyx : ‖y - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    have hyQ : 2 * r ≤ ‖y - Q₀‖ := by
      have htri : ‖x - Q₀‖ ≤ ‖x - y‖ + ‖y - Q₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - Q₀)
      rw [norm_sub_rev x y] at htri; nlinarith
    exact radialCutoff_eq_zero_of_not_mem_ball hr (by simpa [mem_ball, dist_eq_norm] using hyQ)
  have hψ_zero : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    refine Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self (show (0 : ℝ) < r by positivity))) fun y hy ↦ ?_
    have hyx : ‖y - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    have hyQ : 2 * (2 * r) ≤ ‖y - Q₀‖ := by
      have htri : ‖x - Q₀‖ ≤ ‖x - y‖ + ‖y - Q₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - Q₀)
      rw [norm_sub_rev x y] at htri; nlinarith
    exact radialCutoff_eq_zero_of_not_mem_ball (by positivity)
      (by simpa [mem_ball, dist_eq_norm] using hyQ)
  -- Step 1: Restrict integral to `ball Q₀ r` and apply local Rellich
  have hstep1 : ∫ Q in ball Q₀ r, (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure ≤
      ∫ Q, (η Q) ^ 2 * (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure := by
    have hint : Integrable (fun Q ↦ (η Q) ^ 2 * (D.poissonKernel x Q) ^ 2) D.surfaceMeasure :=
      D.integrable_surfaceMeasure_of_continuousOn
        ((hη_cd.continuous.continuousOn.pow 2).mul ((D.poissonKernel_continuousOn hx).pow 2))
    have h1 : ∫ Q in ball Q₀ r, (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure =
        ∫ Q in ball Q₀ r, (η Q) ^ 2 * (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure := by
      refine setIntegral_congr_fun measurableSet_ball fun Q hQ ↦ ?_
      rw [show η Q = 1 from radialCutoff_eq_one_of_mem_closedBall hr (ball_subset_closedBall hQ),
        one_pow, one_mul]
    rw [h1]
    exact setIntegral_le_integral hint (ae_of_all _ fun Q ↦ by positivity)
  have hstep2 := D.rellich_local_poissonKernel_sq_le_explicit hx hη_cd hη_zero
  rw [hDmin, hDmax, hDM] at hstep2
  -- Step 2: Bound `|η y| * ‖∇η y‖ ≤ (C₁ / r) * (ψ y) ^ 2` everywhere
  have hstep3 : ∫ y in D.openSet, |η y| * ‖gradReal η y‖ * ‖D.greenGrad x y‖ ^ 2 ≤
      (C₁ / r) * ∫ y in D.openSet, (ψ y) ^ 2 * ‖D.greenGrad x y‖ ^ 2 := by
    have hgradη_c : Continuous (gradReal η) :=
      continuousOn_univ.mp
        (contDiffOn_gradReal (m := 1) isOpen_univ hη_cd.contDiffOn (by norm_num)).continuousOn
    have h_int_lhs : IntegrableOn (fun y ↦ |η y| * ‖gradReal η y‖ * ‖D.greenGrad x y‖ ^ 2)
        D.openSet volume :=
      D.integrableOn_openSet_of_zero_nhds
        (hη_zero.mono fun y hy ↦ by simp [hy])
        (((hη_cd.continuous.abs.continuousOn).mul hgradη_c.norm.continuousOn).mul
          ((D.greenGrad_continuousOn hx).norm.pow 2))
    have h_int_rhs : IntegrableOn (fun y ↦ (ψ y) ^ 2 * ‖D.greenGrad x y‖ ^ 2) D.openSet volume :=
      D.integrableOn_openSet_of_zero_nhds
        (hψ_zero.mono fun y hy ↦ by simp [hy])
        ((hψ_cd.continuous.continuousOn.pow 2).mul ((D.greenGrad_continuousOn hx).norm.pow 2))
    rw [← integral_const_mul]
    refine setIntegral_mono_on h_int_lhs (h_int_rhs.const_mul (C₁ / r))
      D.isOpen_openSet.measurableSet fun y _ ↦ ?_
    obtain ⟨hgn, _, hsupp⟩ := hcut Q₀ hr y
    by_cases hy2 : y ∈ ball Q₀ (2 * r)
    · have hψ1 : ψ y = 1 :=
        radialCutoff_eq_one_of_mem_closedBall (by positivity) (ball_subset_closedBall hy2)
      have hη_abs : |η y| ≤ 1 := by
        rw [abs_of_nonneg (radialCutoff_nonneg Q₀ r y)]; exact radialCutoff_le_one Q₀ r y
      rw [hψ1, one_pow, one_mul]
      calc |η y| * ‖gradReal η y‖ * ‖D.greenGrad x y‖ ^ 2
          ≤ 1 * (C₁ / r) * ‖D.greenGrad x y‖ ^ 2 := by gcongr
        _ = C₁ / r * ‖D.greenGrad x y‖ ^ 2 := by ring
    · rw [(hsupp hy2).1, norm_zero, mul_zero, zero_mul]
      positivity
  -- Step 3: Apply boundary Caccioppoli to `ψ`
  have hstep4 := D.green_boundary_caccioppoli hx hψ_cd hψ_zero
  -- Step 4: Bound `∫_D G² ‖∇ψ‖²` via Carleson at `(Q₀, 4 * r)`
  have h2κ4r : 2 * D.harnackScaleFactor * (4 * r) ≤ rMin / 2 := by linarith
  have hball_avoid : x ∉ closure (D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * (4 * r))) := by
    intro hxcl
    have h1 : closure (D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * (4 * r))) ⊆
        closedBall Q₀ (8 * D.harnackScaleFactor * r) :=
      closure_minimal (inter_subset_right.trans
        (by rw [show 2 * D.harnackScaleFactor * (4 * r) = 8 * D.harnackScaleFactor * r by ring]
            exact ball_subset_closedBall)) isClosed_closedBall
    exact hx_out (h1 hxcl)
  have hcarl_G : ∀ y ∈ D.openSet ∩ ball Q₀ (4 * r),
      D.green x y ≤ C_carl * D.green x (D.corkscrew Q₀ (4 * r)) := by
    have hsub_u : D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * (4 * r)) ⊆ D.openSet \ {x} :=
      fun z hz ↦ ⟨hz.1, fun hzx ↦ hball_avoid (subset_closure (hzx ▸ hz))⟩
    have hcl_u : closure (D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * (4 * r))) ⊆
        closure D.openSet \ {x} :=
      fun z hz ↦ ⟨closure_mono inter_subset_left hz, fun hzx ↦ hball_avoid (hzx ▸ hz)⟩
    exact hcarl D hDmin hDmax hDM hQ₀ (by positivity) h2κ4r
      ((D.green_harmonicOnNhd hx).mono hsub_u) ((D.green_continuousOn hx).mono hcl_u)
      (fun z hz ↦ D.green_nonneg hx (subset_closure hz.1) (hsub_u hz).2)
      (fun Q hQ ↦ D.green_eq_zero_frontier hx hQ.1)
  have hstep5 : ∫ y in D.openSet, (D.green x y) ^ 2 * ‖gradReal ψ y‖ ^ 2 ≤
      16 * C₁ ^ 2 * r * ω₃ * C_carl ^ 2 * (D.green x (D.corkscrew Q₀ (4 * r))) ^ 2 := by
    have hsupp_eq : ∫ y in D.openSet, (D.green x y) ^ 2 * ‖gradReal ψ y‖ ^ 2 =
        ∫ y in D.openSet ∩ ball Q₀ (4 * r), (D.green x y) ^ 2 * ‖gradReal ψ y‖ ^ 2 := by
      rw [← integral_indicator D.isOpen_openSet.measurableSet,
        ← integral_indicator (D.isOpen_openSet.inter isOpen_ball).measurableSet]
      congr 1; funext y
      by_cases hy : y ∈ D.openSet ∩ ball Q₀ (4 * r)
      · rw [indicator_of_mem hy, indicator_of_mem hy.1]
      · rw [indicator_of_notMem hy]
        by_cases hyD : y ∈ D.openSet
        · rw [indicator_of_mem hyD]
          have hnot4 : y ∉ ball Q₀ (2 * (2 * r)) := by
            intro h; exact hy ⟨hyD, by rwa [show 2 * (2 * r) = 4 * r by ring] at h⟩
          have h0 : gradReal ψ y = 0 := (hcut Q₀ (by positivity : 0 < 2 * r) y).2.2 hnot4 |>.1
          rw [h0]; simp
        · rw [indicator_of_notMem hyD]
    rw [hsupp_eq]
    have hgradψ_c : Continuous (gradReal ψ) :=
      continuousOn_univ.mp
        (contDiffOn_gradReal (m := 1) isOpen_univ hψ_cd.contDiffOn (by norm_num)).continuousOn
    have hcl4_sub : closure (D.openSet ∩ ball Q₀ (4 * r)) ⊆ closure D.openSet \ {x} :=
      fun z hz ↦ ⟨closure_mono inter_subset_left hz, fun hzx ↦ by
        have h1 : closure (D.openSet ∩ ball Q₀ (4 * r)) ⊆ closedBall Q₀ (4 * r) :=
          closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
        have h2 : x ∈ closedBall Q₀ (4 * r) := hzx ▸ h1 hz
        have h3 : ‖x - Q₀‖ ≤ 4 * r := by simpa [mem_closedBall, dist_eq_norm] using h2
        nlinarith⟩
    have hint_lhs : IntegrableOn (fun y ↦ (D.green x y) ^ 2 * ‖gradReal ψ y‖ ^ 2)
        (D.openSet ∩ ball Q₀ (4 * r)) volume := by
      have hcomp : IsCompact (closure (D.openSet ∩ ball Q₀ (4 * r))) :=
        D.isCompact_closure_openSet.of_isClosed_subset isClosed_closure
          (closure_mono inter_subset_left)
      have hc : ContinuousOn (fun y ↦ (D.green x y) ^ 2 * ‖gradReal ψ y‖ ^ 2)
          (closure (D.openSet ∩ ball Q₀ (4 * r))) :=
        (((D.green_continuousOn hx).mono hcl4_sub).pow 2).mul (hgradψ_c.continuousOn.norm.pow 2)
      exact (hc.integrableOn_compact hcomp).mono_set subset_closure
    set M_val : ℝ := (C_carl * D.green x (D.corkscrew Q₀ (4 * r))) ^ 2 * (C₁ / (2 * r)) ^ 2
    have hpt : ∀ y ∈ D.openSet ∩ ball Q₀ (4 * r),
        (D.green x y) ^ 2 * ‖gradReal ψ y‖ ^ 2 ≤ M_val := fun y hy ↦ by
      have hG_nn : 0 ≤ D.green x y :=
        D.green_nonneg hx (subset_closure hy.1) (hcl4_sub (subset_closure hy)).2
      have hG_le := hcarl_G y hy
      have hgrad_le := (hcut Q₀ (by positivity : 0 < 2 * r) y).1
      dsimp only [M_val]; gcongr
    have hfin : volume (D.openSet ∩ ball Q₀ (4 * r)) ≠ ⊤ :=
      (measure_mono inter_subset_right |>.trans_lt measure_ball_lt_top).ne
    have hmono := setIntegral_mono_on hint_lhs (integrableOn_const hfin)
      (D.isOpen_openSet.inter isOpen_ball).measurableSet hpt
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol_le : volume.real (D.openSet ∩ ball Q₀ (4 * r)) ≤ (4 * r) ^ 3 * ω₃ := by
      calc volume.real (D.openSet ∩ ball Q₀ (4 * r))
          ≤ volume.real (ball Q₀ (4 * r)) :=
            measureReal_mono inter_subset_right measure_ball_lt_top.ne
        _ = (4 * r) ^ 3 * ω₃ := volume_real_ball_euclid3 Q₀ (by positivity)
    calc ∫ y in D.openSet ∩ ball Q₀ (4 * r), (D.green x y) ^ 2 * ‖gradReal ψ y‖ ^ 2
        ≤ volume.real (D.openSet ∩ ball Q₀ (4 * r)) * M_val := hmono
      _ ≤ ((4 * r) ^ 3 * ω₃) * M_val := mul_le_mul_of_nonneg_right hvol_le (by positivity)
      _ = 16 * C₁ ^ 2 * r * ω₃ * C_carl ^ 2 * (D.green x (D.corkscrew Q₀ (4 * r))) ^ 2 := by
          dsimp only [M_val]; field_simp [hr.ne']; ring
  -- Step 5: Harnack from `4 * r` to `r` + Lower Green–HM + Ahlfors upper bound
  have hsc_G : D.green x (D.corkscrew Q₀ (4 * r)) ≤ C_sc * D.green x (D.corkscrew Q₀ r) := by
    have hsub : D.openSet ∩ ball Q₀ (4 * r / 2) ⊆ D.openSet \ {x} := fun z hz ↦ by
      refine ⟨hz.1, fun hzx ↦ ?_⟩
      have h1 : ‖z - Q₀‖ < 4 * r / 2 := by simpa [mem_ball, dist_eq_norm] using hz.2
      rw [hzx] at h1; nlinarith only [h1, hx_dist, hκ4, hr]
    have h1 := (D.harnack_corkscrew_scales hQ₀ hr (by linarith) h4r_le_2rMax hsub
      (D.green_harmonicOnNhd hx) (fun z hz ↦ D.green_nonneg hx (subset_closure hz.1) hz.2)).2
    have hfl : Nat.floor (2 * (4 * r) / (D.corkRadiusFactor * r)) + 1 =
        Nat.floor (8 / c_cork) + 1 := by
      rw [hc_eq, show 2 * (4 * r) / (c_cork * r) = 8 / c_cork by
        field_simp [hr.ne', hc_pos.ne']; ring]
    rwa [hfl] at h1
  have hx_not_cork :
      x ∈ D.openSet \ closedBall (D.corkscrew Q₀ r) (D.corkRadiusFactor * r / 8) := by
    refine ⟨hx, fun hmem ↦ ?_⟩
    have h1 : ‖x - D.corkscrew Q₀ r‖ ≤ D.corkRadiusFactor * r / 8 := by
      simpa [mem_closedBall, dist_eq_norm] using hmem
    have h2 : ‖D.corkscrew Q₀ r - Q₀‖ ≤ r / 4 := D.dist_corkscrew_le hQ₀ hr.le
    have h3 : D.corkRadiusFactor ≤ 1 / 4 := D.corkRadiusFactor_le_quarter
    have htri : ‖x - Q₀‖ ≤ ‖x - D.corkscrew Q₀ r‖ + ‖D.corkscrew Q₀ r - Q₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - D.corkscrew Q₀ r) (D.corkscrew Q₀ r - Q₀)
    nlinarith only [h1, h2, h3, htri, hx_dist, hκ4, hr]
  have hlo_G : r * D.green x (D.corkscrew Q₀ r) ≤ C_lo * (D.harmonicMeasure x (ball Q₀ r)).toReal :=
    hlo D hDmin hDmax hDM hQ₀ hr (by linarith only [h4r_le_2rMax, hr, hDmax]) x hx_not_cork
  have hG_bound : D.green x (D.corkscrew Q₀ r) ≤
      C_lo * r⁻¹ * (D.harmonicMeasure x (ball Q₀ r)).toReal := by
    rw [show C_lo * r⁻¹ * (D.harmonicMeasure x (ball Q₀ r)).toReal =
        (C_lo * (D.harmonicMeasure x (ball Q₀ r)).toReal) / r by ring,
      le_div_iff₀ hr, mul_comm]
    exact hlo_G
  have hG4_sq : (D.green x (D.corkscrew Q₀ (4 * r))) ^ 2 ≤
      C_sc ^ 2 * C_lo ^ 2 * r⁻¹ ^ 2 * (D.harmonicMeasure x (ball Q₀ r)).toReal ^ 2 := by
    have h0 : 0 ≤ D.green x (D.corkscrew Q₀ (4 * r)) := by
      have hc_mem := D.corkscrew_mem_openSet hQ₀ (by positivity) h4r_le_2rMax
      have hc_ne : D.corkscrew Q₀ (4 * r) ≠ x := fun h ↦ by
        have h1 : ‖D.corkscrew Q₀ (4 * r) - Q₀‖ ≤ (4 * r) / 4 :=
          D.dist_corkscrew_le hQ₀ (by positivity : (0 : ℝ) ≤ 4 * r)
        rw [h] at h1; nlinarith only [h1, hx_dist, hκ4, hr]
      exact D.green_nonneg hx (subset_closure hc_mem) hc_ne
    have hcomb : D.green x (D.corkscrew Q₀ (4 * r)) ≤
        C_sc * C_lo * r⁻¹ * (D.harmonicMeasure x (ball Q₀ r)).toReal :=
      hsc_G.trans (by
        calc C_sc * D.green x (D.corkscrew Q₀ r)
            ≤ C_sc * (C_lo * r⁻¹ * (D.harmonicMeasure x (ball Q₀ r)).toReal) :=
              mul_le_mul_of_nonneg_left hG_bound hCsc_pos.le
          _ = C_sc * C_lo * r⁻¹ * (D.harmonicMeasure x (ball Q₀ r)).toReal := by ring)
    have hsq := pow_le_pow_left₀ h0 hcomb 2
    simpa only [mul_pow] using hsq
  have hσ_pos : 0 < D.surfaceMeasure.real (ball Q₀ r) := by
    have hloσ := D.surfaceMeasure_real_ball_ge hQ₀ hr (by linarith only [h4r_le_2rMax, hr])
    have hc_posσ := surfaceLowerConst_pos D.hrMin_pos D.hrMax_pos D.hM_nonneg
    exact (mul_pos hc_posσ (sq_pos_of_pos hr)).trans_le hloσ
  have hσ_le : D.surfaceMeasure.real (ball Q₀ r) ≤ C_up * r ^ 2 := by
    have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
    calc D.surfaceMeasure.real (ball Q₀ r)
        ≤ D.surfaceMeasure.real (closedBall Q₀ r) :=
          measureReal_mono ball_subset_closedBall (measure_ne_top _ _)
      _ ≤ surfaceUpperConst D.rMin D.rMax D.M * r ^ 2 :=
          D.surfaceMeasure_real_closedBall_le hQ₀ hr
      _ = C_up * r ^ 2 := by rw [hDmin, hDmax, hDM]
  have hrinv_sq : r⁻¹ ^ 2 ≤ C_up * (D.surfaceMeasure.real (ball Q₀ r))⁻¹ := by
    have h1 : (C_up * r ^ 2)⁻¹ ≤ (D.surfaceMeasure.real (ball Q₀ r))⁻¹ :=
      inv_anti₀ hσ_pos hσ_le
    have h2 : r⁻¹ ^ 2 = C_up * (C_up * r ^ 2)⁻¹ := by
      field_simp [hCup_pos.ne', hr.ne']
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 hCup_pos.le
  -- Combine all steps
  have hK_nn : 0 ≤ 64 * C_rel * C₁ ^ 3 * ω₃ * C_carl ^ 2 := by positivity
  have h4_comb : (C₁ / r) * (4 * ∫ y in D.openSet, (D.green x y) ^ 2 * ‖gradReal ψ y‖ ^ 2) ≤
      64 * C₁ ^ 3 * ω₃ * C_carl ^ 2 * (D.green x (D.corkscrew Q₀ (4 * r))) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hstep5 (show (0 : ℝ) ≤ 4 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₁ / r by positivity)
    exact h2.trans_eq (by field_simp [hr.ne']; ring)
  have hstep_mid : ∫ Q in ball Q₀ r, (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure ≤
      64 * C_rel * C₁ ^ 3 * ω₃ * C_carl ^ 2 * (D.green x (D.corkscrew Q₀ (4 * r))) ^ 2 := by
    calc ∫ Q in ball Q₀ r, (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure
        ≤ C_rel * ∫ y in D.openSet, |η y| * ‖gradReal η y‖ * ‖D.greenGrad x y‖ ^ 2 :=
          hstep1.trans hstep2
      _ ≤ C_rel * ((C₁ / r) * ∫ y in D.openSet, (ψ y) ^ 2 * ‖D.greenGrad x y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep3 hCrel_pos.le
      _ ≤ C_rel * ((C₁ / r) * (4 * ∫ y in D.openSet, (D.green x y) ^ 2 * ‖gradReal ψ y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep4 (by positivity)) hCrel_pos.le
      _ ≤ C_rel * (64 * C₁ ^ 3 * ω₃ * C_carl ^ 2 * (D.green x (D.corkscrew Q₀ (4 * r))) ^ 2) :=
          mul_le_mul_of_nonneg_left h4_comb hCrel_pos.le
      _ = 64 * C_rel * C₁ ^ 3 * ω₃ * C_carl ^ 2 * (D.green x (D.corkscrew Q₀ (4 * r))) ^ 2 := by
          ring
  have hG4_fin : (D.green x (D.corkscrew Q₀ (4 * r))) ^ 2 ≤
      C_sc ^ 2 * C_lo ^ 2 * (C_up * (D.surfaceMeasure.real (ball Q₀ r))⁻¹) *
        (D.harmonicMeasure x (ball Q₀ r)).toReal ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hrinv_sq (show 0 ≤ C_sc ^ 2 * C_lo ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (D.harmonicMeasure x (ball Q₀ r)).toReal)
    exact hG4_sq.trans h2
  exact (hstep_mid.trans (mul_le_mul_of_nonneg_left hG4_fin hK_nn)).trans_eq (by
    dsimp only [C_B2]; ring)

/-- Uniform global `L²` bound on `D.poissonKernel 0` depending only on `(rMin, rMax, M)`. -/
theorem exists_poissonKernel_zero_l2_bound {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) :
    ∃ C_glob > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
        ∫ Q, (D.poissonKernel 0 Q) ^ 2 ∂D.surfaceMeasure ≤ C_glob := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C₁, hC₁, _, _, hcut⟩ := exists_radialCutoff_deriv_bounds
  set C_rel : ℝ := 6 * rMax * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hCrel_pos : 0 < C_rel := by
    have hs : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set ω₃ : ℝ := volume.real (ball (0 : Euclid3) 1)
  have hω₃_pos : 0 < ω₃ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C_glob : ℝ := C_rel * (4 * C₁ / rMin) * 4 *
    ((4 * Real.pi * (rMin / 8))⁻¹ ^ 2 * (8 * C₁ / rMin) ^ 2 * ((rMin / 4) ^ 3 * ω₃))
  have hCglob_pos : 0 < C_glob := by positivity [Real.pi_pos]
  refine ⟨C_glob, hCglob_pos, fun D hDmin hDmax hDM ↦ ?_⟩
  let η : Euclid3 → ℝ := fun y ↦ 1 - radialCutoff 0 (rMin / 4) y
  let ψ : Euclid3 → ℝ := fun y ↦ 1 - radialCutoff 0 (rMin / 8) y
  have hη_cd : ContDiff ℝ 2 η :=
    contDiff_const.sub ((contDiff_radialCutoff 0 (rMin / 4)).of_le (by simp))
  have hψ_cd : ContDiff ℝ 2 ψ :=
    contDiff_const.sub ((contDiff_radialCutoff 0 (rMin / 8)).of_le (by simp))
  have hη_zero : η =ᶠ[𝓝 (0 : Euclid3)] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < rMin / 4)))
      fun y hy ↦ by
        dsimp only [η]
        rw [radialCutoff_eq_one_of_mem_closedBall (by positivity) (ball_subset_closedBall hy),
          sub_self]
  have hψ_zero : ψ =ᶠ[𝓝 (0 : Euclid3)] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < rMin / 8)))
      fun y hy ↦ by
        dsimp only [ψ]
        rw [radialCutoff_eq_one_of_mem_closedBall (by positivity) (ball_subset_closedBall hy),
          sub_self]
  have hη_fr : ∀ Q ∈ frontier D.openSet, η Q = 1 := fun Q hQ ↦ by
    dsimp only [η]
    have hQ_ge : rMin ≤ ‖Q‖ := hDmin ▸ D.norm_ge_rMin_of_mem_frontier hQ
    have hnot : Q ∉ ball (0 : Euclid3) (2 * (rMin / 4)) := by
      rw [mem_ball_zero_iff]; linarith
    rw [radialCutoff_eq_zero_of_not_mem_ball (by positivity) hnot, sub_zero]
  have hgrad_neg : ∀ (r : ℝ) (y : Euclid3),
      gradReal (fun z ↦ 1 - radialCutoff 0 r z) y = -gradReal (radialCutoff 0 r) y := fun r y ↦ by
    rw [gradReal_sub_at (differentiableAt_const 1)
      ((contDiff_radialCutoff 0 r).differentiable (by simp) y)]
    have h0 : gradReal (fun _ : Euclid3 ↦ (1 : ℝ)) y = 0 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      simp [inner_gradReal_eq_fderiv]
    rw [h0, zero_sub]
  have hlhs_eq : ∫ Q, (D.poissonKernel 0 Q) ^ 2 ∂D.surfaceMeasure =
      ∫ Q, (η Q) ^ 2 * (D.poissonKernel 0 Q) ^ 2 ∂D.surfaceMeasure := by
    rw [← D.setIntegral_frontier_eq_integral_surfaceMeasure,
      ← D.setIntegral_frontier_eq_integral_surfaceMeasure]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun Q hQ ↦ ?_
    rw [hη_fr Q hQ, one_pow, one_mul]
  rw [hlhs_eq]
  have hstep1 := D.rellich_local_poissonKernel_sq_le_explicit D.zero_mem_openSet hη_cd hη_zero
  rw [hDmin, hDmax, hDM] at hstep1
  have hstep2 : ∫ y in D.openSet, |η y| * ‖gradReal η y‖ * ‖D.greenGrad 0 y‖ ^ 2 ≤
      (4 * C₁ / rMin) * ∫ y in D.openSet, (ψ y) ^ 2 * ‖D.greenGrad 0 y‖ ^ 2 := by
    have hgradη_c : Continuous (gradReal η) :=
      continuousOn_univ.mp
        (contDiffOn_gradReal (m := 1) isOpen_univ hη_cd.contDiffOn (by norm_num)).continuousOn
    have h_int_lhs : IntegrableOn (fun y ↦ |η y| * ‖gradReal η y‖ * ‖D.greenGrad 0 y‖ ^ 2)
        D.openSet volume :=
      D.integrableOn_openSet_of_zero_nhds
        (hη_zero.mono fun y hy ↦ by simp [hy])
        (((hη_cd.continuous.abs.continuousOn).mul hgradη_c.norm.continuousOn).mul
          ((D.greenGrad_continuousOn D.zero_mem_openSet).norm.pow 2))
    have h_int_rhs : IntegrableOn (fun y ↦ (ψ y) ^ 2 * ‖D.greenGrad 0 y‖ ^ 2) D.openSet volume :=
      D.integrableOn_openSet_of_zero_nhds
        (hψ_zero.mono fun y hy ↦ by simp [hy])
        ((hψ_cd.continuous.continuousOn.pow 2).mul
          ((D.greenGrad_continuousOn D.zero_mem_openSet).norm.pow 2))
    rw [← integral_const_mul]
    refine setIntegral_mono_on h_int_lhs (h_int_rhs.const_mul (4 * C₁ / rMin))
      D.isOpen_openSet.measurableSet fun y _ ↦ ?_
    by_cases hyin : y ∈ ball (0 : Euclid3) (rMin / 4)
    · have hηy : η y = 0 := by
        dsimp only [η]
        rw [radialCutoff_eq_one_of_mem_closedBall (by positivity) (ball_subset_closedBall hyin),
          sub_self]
      rw [hηy, abs_zero, zero_mul, zero_mul]; positivity
    · have hψy : ψ y = 1 := by
        dsimp only [ψ]
        have hnot : y ∉ ball (0 : Euclid3) (2 * (rMin / 8)) := by
          rwa [show 2 * (rMin / 8) = rMin / 4 by ring]
        rw [radialCutoff_eq_zero_of_not_mem_ball (by positivity) hnot, sub_zero]
      have hη_abs : |η y| ≤ 1 := by
        dsimp only [η]
        have h0 := radialCutoff_nonneg 0 (rMin / 4) y
        have h1 := radialCutoff_le_one 0 (rMin / 4) y
        rw [abs_of_nonneg (by linarith)]; linarith
      have hgrad_eta : ‖gradReal η y‖ ≤ 4 * C₁ / rMin := by
        rw [show gradReal η y = -gradReal (radialCutoff 0 (rMin / 4)) y from
          hgrad_neg (rMin / 4) y, norm_neg]
        exact ((hcut 0 (by positivity : 0 < rMin / 4) y).1).trans_eq (by ring)
      rw [hψy, one_pow, one_mul]
      calc |η y| * ‖gradReal η y‖ * ‖D.greenGrad 0 y‖ ^ 2
          ≤ 1 * (4 * C₁ / rMin) * ‖D.greenGrad 0 y‖ ^ 2 := by gcongr
        _ = 4 * C₁ / rMin * ‖D.greenGrad 0 y‖ ^ 2 := by ring
  have hstep3 := D.green_boundary_caccioppoli D.zero_mem_openSet hψ_cd hψ_zero
  have hstep4 : ∫ y in D.openSet, (D.green 0 y) ^ 2 * ‖gradReal ψ y‖ ^ 2 ≤
      (4 * Real.pi * (rMin / 8))⁻¹ ^ 2 * (8 * C₁ / rMin) ^ 2 * ((rMin / 4) ^ 3 * ω₃) := by
    have hgradψ_c : Continuous (gradReal ψ) :=
      continuousOn_univ.mp
        (contDiffOn_gradReal (m := 1) isOpen_univ hψ_cd.contDiffOn (by norm_num)).continuousOn
    let A : Set Euclid3 :=
      D.openSet ∩ (ball (0 : Euclid3) (rMin / 4) \ ball (0 : Euclid3) (rMin / 8))
    have hA_meas : MeasurableSet A :=
      D.isOpen_openSet.measurableSet.inter (measurableSet_ball.diff measurableSet_ball)
    have hsupp : ∫ y in D.openSet, (D.green 0 y) ^ 2 * ‖gradReal ψ y‖ ^ 2 =
        ∫ y in A, (D.green 0 y) ^ 2 * ‖gradReal ψ y‖ ^ 2 := by
      rw [← integral_indicator D.isOpen_openSet.measurableSet,
        ← integral_indicator hA_meas]
      congr 1; funext y
      by_cases hyA : y ∈ A
      · rw [indicator_of_mem hyA, indicator_of_mem hyA.1]
      · rw [indicator_of_notMem hyA]
        by_cases hyD : y ∈ D.openSet
        · rw [indicator_of_mem hyD]
          have hgrad0 : gradReal ψ y = 0 := by
            by_cases hy8 : y ∈ ball (0 : Euclid3) (rMin / 8)
            · exact gradReal_eq_zero_of_eventuallyEq_zero
                (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy8) fun z hz ↦ by
                  dsimp only [ψ]
                  rw [radialCutoff_eq_one_of_mem_closedBall (by positivity)
                    (ball_subset_closedBall hz), sub_self])
            · have hy4 : y ∉ ball (0 : Euclid3) (2 * (rMin / 8)) := by
                intro h
                exact hyA ⟨hyD, by rwa [show 2 * (rMin / 8) = rMin / 4 by ring] at h, hy8⟩
              rw [show gradReal ψ y = -gradReal (radialCutoff 0 (rMin / 8)) y from
                hgrad_neg (rMin / 8) y,
                (hcut 0 (by positivity : 0 < rMin / 8) y).2.2 hy4 |>.1, neg_zero]
          simp [hgrad0]
        · rw [indicator_of_notMem hyD]
    rw [hsupp]
    have hclA_sub : closure A ⊆ closure D.openSet \ {0} := fun z hz ↦ by
      refine ⟨closure_mono inter_subset_left hz, fun hz0 ↦ ?_⟩
      have hdisj : Disjoint A (ball (0 : Euclid3) (rMin / 8)) :=
        Set.disjoint_left.mpr fun w hwA hwB ↦ hwA.2.2 hwB
      exact (hdisj.closure_left isOpen_ball).le_bot
        ⟨hz, hz0.symm ▸ mem_ball_self (by positivity)⟩
    have hint_A : IntegrableOn (fun y ↦ (D.green 0 y) ^ 2 * ‖gradReal ψ y‖ ^ 2) A volume := by
      have hcomp : IsCompact (closure A) :=
        D.isCompact_closure_openSet.of_isClosed_subset isClosed_closure
          (closure_mono inter_subset_left)
      exact ((((D.green_continuousOn D.zero_mem_openSet).mono hclA_sub).pow 2).mul
        (hgradψ_c.continuousOn.norm.pow 2)).integrableOn_compact hcomp |>.mono_set subset_closure
    have hfin : volume A ≠ ⊤ :=
      (measure_mono (inter_subset_right.trans sdiff_subset) |>.trans_lt measure_ball_lt_top).ne
    have hpt : ∀ y ∈ A, (D.green 0 y) ^ 2 * ‖gradReal ψ y‖ ^ 2 ≤
        (4 * Real.pi * (rMin / 8))⁻¹ ^ 2 * (8 * C₁ / rMin) ^ 2 := fun y hy ↦ by
      have hny : rMin / 8 ≤ ‖y‖ := by
        simpa [mem_ball_zero_iff] using hy.2.2
      have hG_nn : 0 ≤ D.green 0 y :=
        D.green_nonneg D.zero_mem_openSet (subset_closure hy.1) (hclA_sub (subset_closure hy)).2
      have hG_le : D.green 0 y ≤ (4 * Real.pi * (rMin / 8))⁻¹ := by
        have h1 := D.green_le_newtonianKernel D.zero_mem_openSet (subset_closure hy.1)
        rw [TauCeti.newtonianKernel_three, sub_zero] at h1
        exact h1.trans (inv_anti₀ (by positivity [Real.pi_pos]) (by gcongr))
      have hgrad_le : ‖gradReal ψ y‖ ≤ 8 * C₁ / rMin := by
        rw [show gradReal ψ y = -gradReal (radialCutoff 0 (rMin / 8)) y from
          hgrad_neg (rMin / 8) y, norm_neg]
        exact ((hcut 0 (by positivity : 0 < rMin / 8) y).1).trans_eq (by ring)
      gcongr
    have hmono := setIntegral_mono_on hint_A (integrableOn_const hfin) hA_meas hpt
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hvol_le : volume.real A ≤ (rMin / 4) ^ 3 * ω₃ := by
      calc volume.real A ≤ volume.real (ball (0 : Euclid3) (rMin / 4)) :=
            measureReal_mono (inter_subset_right.trans sdiff_subset) measure_ball_lt_top.ne
        _ = (rMin / 4) ^ 3 * ω₃ := volume_real_ball_euclid3 0 (by positivity)
    exact hmono.trans (mul_le_mul_of_nonneg_left hvol_le (by positivity))
  calc ∫ Q, (η Q) ^ 2 * (D.poissonKernel 0 Q) ^ 2 ∂D.surfaceMeasure
      ≤ C_rel * ∫ y in D.openSet, |η y| * ‖gradReal η y‖ * ‖D.greenGrad 0 y‖ ^ 2 := hstep1
    _ ≤ C_rel * ((4 * C₁ / rMin) * ∫ y in D.openSet, (ψ y) ^ 2 * ‖D.greenGrad 0 y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 hCrel_pos.le
    _ ≤ C_rel * ((4 * C₁ / rMin) *
          (4 * ∫ y in D.openSet, (D.green 0 y) ^ 2 * ‖gradReal ψ y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 (by positivity)) hCrel_pos.le
    _ = C_rel * (4 * C₁ / rMin) * 4 * ∫ y in D.openSet, (D.green 0 y) ^ 2 * ‖gradReal ψ y‖ ^ 2 := by
        ring
    _ ≤ C_glob := mul_le_mul_of_nonneg_left hstep4 (by positivity)

/-- **All-scales `B₂` reverse Hölder inequality** for `D.poissonKernel 0` on every ball `ball Q₀ r`
(`r > 0`), with constant uniform in `(rMin, rMax, M)`. -/
theorem exists_poissonKernel_zero_reverseHolder_two {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_B2 > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r →
        ∫ Q in ball Q₀ r, (D.poissonKernel 0 Q) ^ 2 ∂D.surfaceMeasure ≤
          C_B2 * (D.surfaceMeasure.real (ball Q₀ r))⁻¹ *
            (D.harmonicMeasure 0 (ball Q₀ r)).toReal ^ 2 := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_loc, hC_loc, hloc⟩ := exists_poissonKernel_reverseHolder_two hrMin hrMinMax hM
  obtain ⟨C_glob, hC_glob, hglob⟩ := exists_poissonKernel_zero_l2_bound (M := M) hrMin hrMinMax
  obtain ⟨c_hm, hc_hm, hv_ex⟩ := exists_harmonic_le_harmonicMeasure_ball (M := M) hrMin hrMinMax
  set κ : ℝ := 4 * (1 + (2 * M + 2 * rMax) / rMin)
  have hκ_ge4 : 4 ≤ κ := by
    have : 0 ≤ (2 * M + 2 * rMax) / rMin := by positivity
    linarith
  set r₀ : ℝ := rMin / (16 * κ)
  have hr₀_pos : 0 < r₀ := by positivity
  set c_cork : ℝ := 1 / (4 * rMax * (Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2))
  have hc_pos : 0 < c_cork := by
    have hs : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set N₀ : ℕ := Nat.floor (8 * rMax / (c_cork * r₀)) + 1
  set c_low : ℝ := c_hm / (27 : ℝ) ^ N₀
  have hclow_pos : 0 < c_low := by positivity
  set C_tot : ℝ := surfaceUpperConst rMin rMax M * (2 * rMax) ^ 2
  have hCtot_pos : 0 < C_tot := mul_pos (surfaceUpperConst_pos hrMin hrMax) (by positivity)
  set C_B2 : ℝ := max C_loc (C_glob * C_tot / c_low ^ 2)
  have hCB2_pos : 0 < C_B2 := lt_of_lt_of_le hC_loc (le_max_left _ _)
  refine ⟨C_B2, hCB2_pos, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr ↦ ?_⟩
  have hκ_eq : D.harnackScaleFactor = κ := by
    rw [D.harnackScaleFactor_def, hDmin, hDmax, hDM]
  have hc_eq : D.corkRadiusFactor = c_cork := by
    rw [D.corkRadiusFactor_def, D.gaugeLipConst_def, hDmin, hDmax, hDM]
  by_cases hsmall : 8 * D.harnackScaleFactor * r ≤ rMin / 2
  · have h0_out : (0 : Euclid3) ∉ closedBall Q₀ (8 * D.harnackScaleFactor * r) := by
      rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
      have hQ_ge : rMin ≤ ‖Q₀‖ := hDmin ▸ D.norm_ge_rMin_of_mem_frontier hQ₀
      linarith
    exact (hloc D hDmin hDmax hDM hQ₀ hr hsmall D.zero_mem_openSet h0_out).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (sq_nonneg _))
  · push Not at hsmall
    have hr₀_le_r : r₀ ≤ r := by
      rw [hκ_eq] at hsmall; dsimp only [r₀]
      rw [div_le_iff₀ (by positivity)]; linarith
    have hr₀_le_2rMax : r₀ ≤ 2 * rMax := by
      have : r₀ ≤ rMin := by
        dsimp only [r₀]; rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hσ_le : D.surfaceMeasure.real (ball Q₀ r) ≤ C_tot := by
      have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
      have hsub_fr : frontier D.openSet ⊆ closedBall Q₀ (2 * rMax) := fun Q hQ ↦ by
        rw [mem_closedBall, dist_eq_norm]
        have h1 : ‖Q‖ ≤ rMax := hDmax ▸ D.norm_le_rMax_of_mem_frontier hQ
        have h2 : ‖Q₀‖ ≤ rMax := hDmax ▸ D.norm_le_rMax_of_mem_frontier hQ₀
        exact (norm_sub_le Q Q₀).trans (by linarith)
      have h_le_fr :
          D.surfaceMeasure.real (ball Q₀ r) ≤ D.surfaceMeasure.real (frontier D.openSet) := by
        have h1 : D.surfaceMeasure (ball Q₀ r) ≤ D.surfaceMeasure (frontier D.openSet) := by
          calc D.surfaceMeasure (ball Q₀ r) ≤ D.surfaceMeasure univ := measure_mono (subset_univ _)
            _ = D.surfaceMeasure (frontier D.openSet) := by
                have := D.surfaceMeasure_compl_frontier
                rw [← measure_add_measure_compl isClosed_frontier.measurableSet, this, add_zero]
        exact ENNReal.toReal_mono (measure_ne_top _ _) h1
      calc D.surfaceMeasure.real (ball Q₀ r)
          ≤ D.surfaceMeasure.real (frontier D.openSet) := h_le_fr
        _ ≤ D.surfaceMeasure.real (closedBall Q₀ (2 * rMax)) :=
            measureReal_mono hsub_fr (measure_ne_top _ _)
        _ ≤ surfaceUpperConst D.rMin D.rMax D.M * (2 * rMax) ^ 2 :=
            D.surfaceMeasure_real_closedBall_le hQ₀ (by positivity)
        _ = C_tot := by rw [hDmin, hDmax, hDM]
    have hσ_pos : 0 < D.surfaceMeasure.real (ball Q₀ r) := by
      have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
      have h1 := D.surfaceMeasure_real_ball_ge hQ₀ hr₀_pos (hDmax.symm ▸ hr₀_le_2rMax)
      have h2 : D.surfaceMeasure.real (ball Q₀ r₀) ≤ D.surfaceMeasure.real (ball Q₀ r) :=
        measureReal_mono (ball_subset_ball hr₀_le_r) (measure_ne_top _ _)
      have hc := surfaceLowerConst_pos D.hrMin_pos D.hrMax_pos D.hM_nonneg
      nlinarith [sq_pos_of_pos hr₀_pos]
    have hhm_ge : c_low ≤ (D.harmonicMeasure 0 (ball Q₀ r)).toReal := by
      obtain ⟨v, hv_h, hv_c, hv_bnd, hv_le_hm, hv_ge⟩ :=
        hv_ex D hDmin hDmax hDM hQ₀ hr₀_pos hr₀_le_2rMax
      have hhar := D.harnack_corkscrew_zero hQ₀ hr₀_pos (hDmax.symm ▸ hr₀_le_2rMax)
        hv_h (fun z hz ↦ (hv_bnd z (subset_closure hz)).1)
      have hN_eq : Nat.floor (8 * D.rMax / (D.corkRadiusFactor * r₀)) + 1 = N₀ := by
        rw [hDmax, hc_eq]
      rw [hN_eq] at hhar
      have hv0_ge : c_low ≤ v 0 := by
        dsimp only [c_low]; rw [div_le_iff₀ (by positivity)]; linarith
      have : IsProbabilityMeasure (D.harmonicMeasure 0) :=
        D.isProbabilityMeasure_harmonicMeasure D.zero_mem_openSet
      exact hv0_ge.trans ((hv_le_hm 0 D.zero_mem_openSet).trans
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (ball_subset_ball hr₀_le_r))))
    have hint_le : ∫ Q in ball Q₀ r, (D.poissonKernel 0 Q) ^ 2 ∂D.surfaceMeasure ≤ C_glob :=
      (setIntegral_le_integral
        (D.integrable_surfaceMeasure_of_continuousOn
          ((D.poissonKernel_continuousOn D.zero_mem_openSet).pow 2))
        (ae_of_all _ fun Q ↦ sq_nonneg _)).trans (hglob D hDmin hDmax hDM)
    have hprod_ge : 1 ≤ C_tot * (D.surfaceMeasure.real (ball Q₀ r))⁻¹ *
        ((D.harmonicMeasure 0 (ball Q₀ r)).toReal ^ 2 / c_low ^ 2) := by
      have h1 : 1 ≤ C_tot * (D.surfaceMeasure.real (ball Q₀ r))⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hσ_pos]; exact hσ_le
      have h2 : 1 ≤ (D.harmonicMeasure 0 (ball Q₀ r)).toReal ^ 2 / c_low ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hclow_pos)]
        exact pow_le_pow_left₀ hclow_pos.le hhm_ge 2
      nlinarith
    calc ∫ Q in ball Q₀ r, (D.poissonKernel 0 Q) ^ 2 ∂D.surfaceMeasure
        ≤ C_glob := hint_le
      _ ≤ C_glob * (C_tot * (D.surfaceMeasure.real (ball Q₀ r))⁻¹ *
            ((D.harmonicMeasure 0 (ball Q₀ r)).toReal ^ 2 / c_low ^ 2)) := by nlinarith
      _ = (C_glob * C_tot / c_low ^ 2) * (D.surfaceMeasure.real (ball Q₀ r))⁻¹ *
            (D.harmonicMeasure 0 (ball Q₀ r)).toReal ^ 2 := by ring
      _ ≤ C_B2 * (D.surfaceMeasure.real (ball Q₀ r))⁻¹ *
            (D.harmonicMeasure 0 (ball Q₀ r)).toReal ^ 2 := by
          gcongr; exact le_max_right _ _

end

end MeasureTheory
