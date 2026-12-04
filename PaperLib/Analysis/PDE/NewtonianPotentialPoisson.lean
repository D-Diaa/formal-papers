/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import PaperLib.Analysis.PDE.NewtonianPotentialW2p
import PaperLib.Analysis.Sobolev.CalderonDifferentiability
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Hessian

/-!
# Almost-everywhere Laplacian of the Newtonian potential

For `d ≥ 3` and `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)` (with no smoothness assumptions on `ρ`), the
Newtonian potential `u(s) = ∫ x, G_d(s - x) ρ(x) dx` (`G_d = TauCeti.newtonianKernel d`) has Fréchet
derivative `Du` differentiable almost everywhere on `ℝ^d` and satisfies Poisson's equation
`Δu = -ρ` almost everywhere on `ℝ^d`, under standard Lean axioms.

## Main results

* Compactly supported case (in `PaperLib.PDE`):
  `ae_differentiableAt_fderiv_and_laplacian_newtonianKernel_integral_of_hasCompactSupport`
  and `PaperLib.PDE.ae_laplacian_newtonianKernel_integral_of_hasCompactSupport`.
* `PaperLib.PDE.ae_differentiableAt_fderiv_and_laplacian_newtonianKernel_integral`:
  for any `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)`, `Du` is differentiable and `Δu = -ρ` almost everywhere.
* `PaperLib.PDE.ae_laplacian_newtonianKernel_integral`:
  almost-everywhere Poisson equation `Δu = -ρ` for `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)`.

## References

* A. P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math., Vol. IV, Amer. Math. Soc., 1961, pp. 33–49.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 9.4.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.1 and §5.8.3.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Laplacian NNReal RealInnerProductSpace Topology

private lemma integrable_of_bounded_of_compactSupport {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) (hρ_cpt : HasCompactSupport ρ) :
    Integrable ρ volume := by
  obtain ⟨M, hM⟩ := hρ_bdd
  have hts : IntegrableOn ρ (tsupport ρ) volume :=
    (integrableOn_const hρ_cpt.isCompact.measure_lt_top.ne (C := M)).mono' hρ_meas.restrict
      (ae_restrict_of_ae (hM.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx))
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport ρ)).1 hts

private lemma ae_of_ae_restrict_ball_nat {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ R : ℕ, ∀ᵐ s ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1)),
      P s) :
    ∀ᵐ s, P s := by
  rw [ae_iff]
  have hunion : {s | ¬ P s} =
      ⋃ R : ℕ, {s | ¬ P s} ∩ ball (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ball, dist_zero_right]
    refine ⟨fun hx ↦ ⟨Nat.floor ‖x‖, hx, Nat.lt_floor_add_one ‖x‖⟩, ?_⟩
    rintro ⟨_, hx, _⟩
    exact hx
  rw [hunion]
  refine measure_iUnion_null fun R ↦ ?_
  have hR := ae_iff.1 (h R)
  rwa [Measure.restrict_apply' measurableSet_ball] at hR

private lemma laplacian_add_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f₁ f₂ : E → ℝ} {s : E}
    (hf₁_loc : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ f₁ y)
    (hf₂_loc : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ f₂ y)
    (hf₁' : DifferentiableAt ℝ (fderiv ℝ f₁) s)
    (hf₂' : DifferentiableAt ℝ (fderiv ℝ f₂) s) :
    DifferentiableAt ℝ (fderiv ℝ (fun y ↦ f₁ y + f₂ y)) s ∧
      Δ (fun y ↦ f₁ y + f₂ y) s = Δ f₁ s + Δ f₂ s := by
  have hfd : fderiv ℝ (fun y ↦ f₁ y + f₂ y) =ᶠ[𝓝 s] fderiv ℝ f₁ + fderiv ℝ f₂ := by
    filter_upwards [hf₁_loc, hf₂_loc] with y hy₁ hy₂
    exact fderiv_add hy₁ hy₂
  refine ⟨(hf₁'.add hf₂').congr_of_eventuallyEq hfd, ?_⟩
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    hfd.fderiv_eq, fderiv_add hf₁' hf₂', map_add]

/-- **Almost-everywhere differentiability of the gradient and Poisson equation** for the Newtonian
potential of a bounded compactly supported density `ρ : ℝ^d → ℝ` (`d ≥ 3`), with no smoothness
assumption on `ρ`. -/
theorem ae_differentiableAt_fderiv_and_laplacian_newtonianKernel_integral_of_hasCompactSupport
    {d : ℕ} (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M)
    (hρ_cpt : HasCompactSupport ρ) :
    ∀ᵐ s,
      DifferentiableAt ℝ (fderiv ℝ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x)) s ∧
        Δ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x) s = -ρ s := by
  refine ae_of_ae_restrict_ball_nat fun R ↦ ?_
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x
  set Ω : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨ball (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1), isOpen_ball⟩
  set p : ℝ≥0 := ⟨(d : ℝ) + 1, by positivity⟩
  have hp_fact : Fact (1 ≤ (p : ℝ≥0∞)) := by
    refine ⟨?_⟩
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
    change (1 : ℝ) ≤ (d : ℝ) + 1
    exact_mod_cast (by omega : 1 ≤ d + 1)
  have hp1 : (1 : ℝ≥0∞) < p := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
    change (1 : ℝ) < (d : ℝ) + 1
    exact_mod_cast (by omega : 1 < d + 1)
  have hp_dim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0) < p := by
    rw [finrank_euclideanSpace_fin]
    change (d : ℝ) < (d : ℝ) + 1
    linarith
  have hρ_int := integrable_of_bounded_of_compactSupport hρ_meas hρ_bdd hρ_cpt
  have hcont_fderiv : Continuous (fderiv ℝ u) :=
    continuous_fderiv_newtonianKernel_integral hd hρ_meas hρ_int hρ_bdd
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  obtain ⟨w, hw_val, hw_tr⟩ := exists_w1p_fderiv_orthonormalBasis_newtonianKernel_integral
    hd hρ_meas hρ_bdd hρ_cpt hp1 (Ω := Ω) isBounded_ball b
  have hcal : ∀ i, ∀ᵐ s ∂volume.restrict (Ω : Set _),
      HasFDerivAt (fun y ↦ fderiv ℝ u y (b i)) (innerSL ℝ (TauCeti.W1p.gradient (w i) s)) s :=
    fun i ↦ PaperLib.Sobolev.ae_hasFDerivAt_of_continuousOn_of_finrank_lt hp_dim (w i)
      (hcont_fderiv.clm_apply continuous_const).continuousOn (hw_val i)
  filter_upwards [ae_all_iff.2 hcal, hw_tr] with s hs_fd hs_tr
  have hdu_eq : fderiv ℝ u = fun y ↦ ∑ i, (fun z ↦ fderiv ℝ u z (b i)) y • innerSL ℝ (b i) := by
    ext y v
    dsimp only
    rw [sum_apply]
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_smul, smul_eq_mul, mul_comm]
  have hs_diff : DifferentiableAt ℝ (fderiv ℝ u) s := by
    rw [hdu_eq]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (hs_fd i).differentiableAt.smul_const (innerSL ℝ (b i))
  refine ⟨hs_diff, ?_⟩
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hs_diff]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hs_tr
  rw [(hs_fd i).fderiv, innerSL_apply_apply]

/-- **Almost-everywhere Poisson equation** for the Newtonian potential of a bounded compactly
supported density `ρ : ℝ^d → ℝ` (`d ≥ 3`). -/
theorem ae_laplacian_newtonianKernel_integral_of_hasCompactSupport
    {d : ℕ} (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M)
    (hρ_cpt : HasCompactSupport ρ) :
    ∀ᵐ s, Δ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x) s = -ρ s :=
  (ae_differentiableAt_fderiv_and_laplacian_newtonianKernel_integral_of_hasCompactSupport
    hd hρ_meas hρ_bdd hρ_cpt).mono fun _ h ↦ h.2

private lemma differentiableAt_fderiv_and_laplacian_eq_zero_of_vanishes_closedBall
    {d : ℕ} (hd : 3 ≤ d) {ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₂_meas : AEStronglyMeasurable ρ₂ volume) (hρ₂_int : Integrable ρ₂ volume)
    (hρ₂_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ₂ x| ≤ M) {r : ℝ} (hr : 0 < r)
    {s : EuclideanSpace ℝ (Fin d)} (hvan : ∀ x ∈ closedBall s r, ρ₂ x = 0) :
    DifferentiableAt ℝ
        (fderiv ℝ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ₂ x)) s ∧
      Δ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ₂ x) s = 0 := by
  set G := TauCeti.newtonianKernel d
  set u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x, G (y - x) * ρ₂ x
  have hu₂_fd : fderiv ℝ u₂ = fun y ↦ ∫ x, ρ₂ x • fderiv ℝ G (y - x) :=
    funext fun y ↦ (hasFDerivAt_newtonianKernel_integral hd hρ₂_meas hρ₂_int hρ₂_bdd y).fderiv
  set C₂ : ℝ := ((d : ℝ) + 1) *
    ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have hC₂ : 0 ≤ C₂ := by have := TauCeti.volume_real_unitBall_pos d; positivity
  set bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ C₂ * (r / 2) ^ (-(d : ℝ)) * ‖ρ₂ x‖
  set F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun y x ↦ ρ₂ x • fderiv ℝ G (y - x)
  set F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun y x ↦ ρ₂ x • fderiv ℝ (fderiv ℝ G) (y - x)
  have hF_meas : ∀ y, AEStronglyMeasurable (F y) volume := fun y ↦
    hρ₂_meas.smul
      ((measurable_fderiv ℝ G).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hF_int : Integrable (F s) volume :=
    integrable_smul_fderiv_newtonianKernel_sub hd hρ₂_meas hρ₂_int hρ₂_bdd s
  have hF'_meas : AEStronglyMeasurable (F' s) volume :=
    hρ₂_meas.smul ((measurable_fderiv ℝ (fderiv ℝ G)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hr2 : 0 < r / 2 := half_pos hr
  have hdist_ge : ∀ x, x ∉ closedBall s r → ∀ y ∈ ball s (r / 2), r / 2 ≤ ‖y - x‖ := by
    intro x hx y hy
    have hxs : r < dist x s := not_le.1 (by simpa [mem_closedBall] using hx)
    have hys : dist y s < r / 2 := mem_ball.1 hy
    have htri : dist x s ≤ dist x y + dist y s := dist_triangle x y s
    simp only [dist_eq_norm] at hxs hys htri
    rw [norm_sub_rev x y] at htri
    linarith
  have h_bound : ∀ x, ∀ y ∈ ball s (r / 2), ‖F' y x‖ ≤ bound x := by
    intro x y hy
    by_cases hx : x ∈ closedBall s r
    · simp only [F', hvan x hx, zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hC₂ (Real.rpow_nonneg hr2.le _)) (norm_nonneg _)
    · have hnorm : r / 2 ≤ ‖y - x‖ := hdist_ge x hx y hy
      dsimp only [F']
      rw [norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs,
        ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two G (y - x),
        LinearIsometryEquiv.norm_map]
      have hle := (TauCeti.norm_iteratedFDeriv_two_newtonianKernel_le (y - x)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hr2 hnorm (by linarith : -(d : ℝ) ≤ 0)) hC₂)
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by simp only [bound]; ring)
  have hbound_int : Integrable bound volume :=
    hρ₂_int.norm.const_mul (C₂ * (r / 2) ^ (-(d : ℝ)))
  have h_diff : ∀ x, ∀ y ∈ ball s (r / 2), HasFDerivAt (fun y' ↦ F y' x) (F' y x) y := by
    intro x y hy
    by_cases hx : x ∈ closedBall s r
    · have h0 : (fun y' ↦ F y' x) = fun _ ↦ 0 := funext fun y' ↦ by simp [F, hvan x hx]
      rw [h0]
      simpa [F', hvan x hx] using hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y
    · have hne : y - x ≠ 0 := norm_pos_iff.1 (hr2.trans_le (hdist_ge x hx y hy))
      have hdG : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (y - x)) (y - x) :=
        (((TauCeti.contDiffAt_newtonianKernel d hne).fderiv_right (m := 1)
          (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hdsub : HasFDerivAt (fun y' ↦ fderiv ℝ G (y' - x))
          (fderiv ℝ (fderiv ℝ G) (y - x)) y := by
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
          hdG.comp y ((hasFDerivAt_id y).sub_const x)
      exact hdsub.const_smul (ρ₂ x)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds s hr2)
    (.of_forall hF_meas) hF_int hF'_meas (.of_forall h_bound) hbound_int (.of_forall h_diff)
  rw [← hu₂_fd] at hmain
  refine ⟨hmain.differentiableAt, ?_⟩
  have hF'_int : Integrable (F' s) volume :=
    hbound_int.mono' hF'_meas (.of_forall fun x ↦ h_bound x s (mem_ball_self hr2))
  rw [TauCeti.laplacian_eq_traceL, hmain.fderiv,
    ← ContinuousLinearMap.integral_comp_comm _ hF'_int]
  have hzero : ∀ x, TauCeti.traceL (F' s x) = 0 := fun x ↦ by
    dsimp only [F']
    rw [map_smul, ← TauCeti.laplacian_eq_traceL G (s - x)]
    by_cases hx : x ∈ closedBall s r
    · rw [hvan x hx, zero_smul]
    · have hne : s - x ≠ 0 :=
        norm_pos_iff.1 (hr2.trans_le (hdist_ge x hx s (mem_ball_self hr2)))
      dsimp only [G]
      rw [TauCeti.laplacian_newtonianKernel d hne, smul_zero]
  simp_rw [hzero, integral_zero]

/-- **Almost-everywhere differentiability of the gradient and Poisson equation** for the Newtonian
potential of any `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)` (`d ≥ 3`), with no smoothness or compact-support
assumptions on `ρ`. -/
theorem ae_differentiableAt_fderiv_and_laplacian_newtonianKernel_integral
    {d : ℕ} (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_int : Integrable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) :
    ∀ᵐ s,
      DifferentiableAt ℝ (fderiv ℝ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x)) s ∧
        Δ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x) s = -ρ s := by
  refine ae_of_ae_restrict_ball_nat fun R ↦ ?_
  set r : ℝ := (R : ℝ) + 1
  have hr : 0 < r := by positivity
  obtain ⟨M, hM⟩ := hρ_bdd
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_cpt, _⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r)).exists_contDiff_cutoff
      (U := ball (0 : EuclideanSpace ℝ (Fin d)) (3 * r))
      isOpen_ball (closedBall_subset_ball (by linarith))
  have hχ_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x ↦ hχ_range (mem_range_self x)
  have hχ_eq_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r), χ x = 1 :=
    fun x hx ↦ interior_subset (hχ_one hx)
  set ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ x * ρ x
  set ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 - χ x) * ρ x
  have hρ₁_meas : AEStronglyMeasurable ρ₁ volume :=
    hχ_smooth.continuous.aestronglyMeasurable.mul hρ_meas
  have hρ₂_meas : AEStronglyMeasurable ρ₂ volume :=
    (continuous_const.sub hχ_smooth.continuous).aestronglyMeasurable.mul hρ_meas
  have hρ₁_bdd : ∃ M' : ℝ, ∀ᵐ x, |ρ₁ x| ≤ M' := ⟨M, hM.mono fun x hx ↦ by
    dsimp only [ρ₁]
    rw [abs_mul, abs_of_nonneg (hχ_mem x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_mem x).2).trans hx⟩
  have hρ₂_bdd : ∃ M' : ℝ, ∀ᵐ x, |ρ₂ x| ≤ M' := ⟨M, hM.mono fun x hx ↦ by
    dsimp only [ρ₂]
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hχ_mem x).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hχ_mem x).1])).trans hx⟩
  have hρ₁_cpt : HasCompactSupport ρ₁ := hχ_cpt.mul_right
  have hρ₁_int : Integrable ρ₁ volume :=
    integrable_of_bounded_of_compactSupport hρ₁_meas hρ₁_bdd hρ₁_cpt
  have hρ₂_int : Integrable ρ₂ volume :=
    hρ_int.bdd_mul (continuous_const.sub hχ_smooth.continuous).aestronglyMeasurable (c := 1)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hχ_mem x).2)]
        linarith [(hχ_mem x).1])
  set u₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ₁ x
  set u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ₂ x
  have hu_eq : (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x) = fun y ↦ u₁ y + u₂ y := by
    ext y
    dsimp only [u₁, u₂]
    rw [← integral_add (integrable_newtonianKernel_sub_mul hd hρ₁_meas hρ₁_int hρ₁_bdd y)
      (integrable_newtonianKernel_sub_mul hd hρ₂_meas hρ₂_int hρ₂_bdd y)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ρ₁, ρ₂]
    ring
  have hu₁_diff : ∀ y, DifferentiableAt ℝ u₁ y := fun y ↦
    (hasFDerivAt_newtonianKernel_integral hd hρ₁_meas hρ₁_int hρ₁_bdd y).differentiableAt
  have hu₂_diff : ∀ y, DifferentiableAt ℝ u₂ y := fun y ↦
    (hasFDerivAt_newtonianKernel_integral hd hρ₂_meas hρ₂_int hρ₂_bdd y).differentiableAt
  have hae₁ := ae_restrict_of_ae (s := ball (0 : EuclideanSpace ℝ (Fin d)) r)
    (ae_differentiableAt_fderiv_and_laplacian_newtonianKernel_integral_of_hasCompactSupport
      hd hρ₁_meas hρ₁_bdd hρ₁_cpt)
  filter_upwards [hae₁, ae_restrict_mem measurableSet_ball] with s ⟨hs₁_fd, hs₁_Δ⟩ hsB
  have hs_in : s ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r) := by
    rw [mem_closedBall, dist_zero_right]
    have hsr : ‖s‖ < r := by simpa [mem_ball, dist_zero_right] using hsB
    linarith
  have hvan : ∀ x ∈ closedBall s r, ρ₂ x = 0 := fun x hx ↦ by
    have hx2r : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r) := by
      rw [mem_closedBall, dist_zero_right]
      have hxs : dist x s ≤ r := mem_closedBall.1 hx
      have hs0 : dist s 0 < r := mem_ball.1 hsB
      have htri : dist x 0 ≤ dist x s + dist s 0 := dist_triangle x s 0
      rw [dist_zero_right] at htri
      linarith
    simp [ρ₂, hχ_eq_one x hx2r]
  obtain ⟨hs₂_fd, hs₂_Δ⟩ := differentiableAt_fderiv_and_laplacian_eq_zero_of_vanishes_closedBall
    hd hρ₂_meas hρ₂_int hρ₂_bdd hr hvan
  have hcomb := laplacian_add_of_differentiableAt (.of_forall hu₁_diff) (.of_forall hu₂_diff)
    hs₁_fd hs₂_fd
  rw [hu_eq]
  refine ⟨hcomb.1, ?_⟩
  rw [hcomb.2, hs₁_Δ, hs₂_Δ, add_zero]
  simp [ρ₁, hχ_eq_one s hs_in]

/-- **Almost-everywhere Poisson equation** for the Newtonian potential: for `d ≥ 3` and every
`ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)`, `Δ (G_d ⋆ ρ) = -ρ` almost everywhere on `ℝ^d`. -/
theorem ae_laplacian_newtonianKernel_integral
    {d : ℕ} (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_int : Integrable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) :
    ∀ᵐ s, Δ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x) s = -ρ s :=
  (ae_differentiableAt_fderiv_and_laplacian_newtonianKernel_integral
    hd hρ_meas hρ_int hρ_bdd).mono fun _ h ↦ h.2

end PaperLib.PDE

end
