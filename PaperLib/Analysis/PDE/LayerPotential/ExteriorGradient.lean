/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LayerPotential.HeatRegularization

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.EnergyDuality

/-!
# Exterior Gradient Convergence for Heat-Regularized 3D Single-Layer Potentials

Pointwise convergence of the spatial gradient of the truncated heat-kernel potential
`PaperLib.LayerPotential.heatPotential` to the negated spatial gradient of
`LayerPotential.singleLayerPotential3D` on the complement of `frontier Ω`.

## Main results

* `PaperLib.LayerPotential.tendsto_gradient_heatPotential_compl_frontier`: pointwise convergence
  $\nabla w_{1/(n+1),\,n+1}(x) \to -\nabla \mathcal{S}_\Omega[\psi](x)$ for all
  $x \notin \partial\Omega$.

## References

* H. Ammari, H. Kang, and H. Lee, *Layer Potential Techniques in Spectral Analysis*,
  Mathematical Surveys and Monographs 153, Amer. Math. Soc., 2009, Ch. 2.
-/

public section

noncomputable section

namespace PaperLib.LayerPotential

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

private lemma isFiniteMeasure_surface {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
    inter_self] at hlt

private lemma ae_of_forall_frontier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (h : ∀ x ∈ frontier Ω, P x) :
    ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, P x := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall h

private lemma integral_Ioi_heatKernel_deriv_coeff {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    ∫ s in Set.Ioi (0 : ℝ), (2 * s)⁻¹ * TauCeti.heatKernel s z =
      (4 * Real.pi * ‖z‖ ^ 3)⁻¹ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpi : 0 < Real.pi := Real.pi_pos
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  set a : ℝ := ‖z‖ ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hsub := integral_comp_rpow_Ioi
    (fun s ↦ (2 * s)⁻¹ * TauCeti.heatKernel s z) (p := (-2 : ℝ)) (by norm_num)
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ),
          (|(-2 : ℝ)| * x ^ ((-2 : ℝ) - 1)) •
            ((2 * x ^ (-2 : ℝ))⁻¹ * TauCeti.heatKernel (x ^ (-2 : ℝ)) z)) =
        ∫ x in Set.Ioi (0 : ℝ),
          (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (x ^ 2 * Real.exp (-a * x ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    rw [smul_eq_mul, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
    have habs : |(-2 : ℝ)| = 2 := by norm_num
    have hexp_pow : (-2 : ℝ) - 1 = -3 := by norm_num
    have hx2_nonneg : 0 ≤ x ^ (-2 : ℝ) := Real.rpow_nonneg hx_pos.le _
    have hmul_pow :
        (4 * Real.pi * x ^ (-2 : ℝ)) ^ (-(3 : ℝ) / 2) =
          (4 * Real.pi) ^ (-(3 : ℝ) / 2) * x ^ (3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hx2_nonneg, ← Real.rpow_mul hx_pos.le]
      congr 2; norm_num
    have harg : -‖z‖ ^ 2 / (4 * x ^ (-2 : ℝ)) = -a * x ^ 2 := by
      rw [Real.rpow_neg hx_pos.le, Real.rpow_two]
      dsimp [a]; field_simp [hx_pos.ne']
    rw [habs, hexp_pow, hmul_pow, harg]
    have hx_rpow3 : x ^ (-3 : ℝ) = (x ^ (3 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hx_pos3 : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hx_rpow3, hx_pos3, Real.rpow_neg hx_pos.le, Real.rpow_two]
    field_simp [hx_pos.ne']
  have hgauss_sq :
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-a * x ^ 2) =
        (2 * a)⁻¹ * (Real.sqrt (Real.pi / a) / 2) := by
    let F : ℝ → ℝ := fun x ↦ -(2 * a)⁻¹ * x * Real.exp (-a * x ^ 2)
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (x ^ 2 * Real.exp (-a * x ^ 2) - (2 * a)⁻¹ * Real.exp (-a * x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * a)⁻¹ * t) (-(2 * a)⁻¹) x := by
        simpa using (hasDerivAt_id x).const_mul (-(2 * a)⁻¹)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
          ((-2 * a * x) * Real.exp (-a * x ^ 2)) x := by
        have hp : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-2 * a * x) x := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 x).const_mul (-a))
        simpa [mul_comm] using hp.exp
      refine (h1.mul h2).congr_deriv ?_
      field_simp [ha.ne']
      ring
    have hint_g1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) (Set.Ioi 0) volume :=
      (integrable_exp_neg_mul_sq ha).integrableOn
    have hint_g2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) (Set.Ioi 0) volume := by
      have ha2 : 0 < a / 2 := half_pos ha
      refine ((integrable_exp_neg_mul_sq ha2).integrableOn.const_mul (2 / a)).mono'
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hsplit : Real.exp (-a * x ^ 2) =
          Real.exp (-(a / 2 * x ^ 2)) * Real.exp (-(a / 2) * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hu : a / 2 * x ^ 2 * Real.exp (-(a / 2 * x ^ 2)) ≤ 1 := by
        have hadd := Real.add_one_le_exp (a / 2 * x ^ 2)
        rw [Real.exp_neg]
        calc a / 2 * x ^ 2 * (Real.exp (a / 2 * x ^ 2))⁻¹
            ≤ Real.exp (a / 2 * x ^ 2) * (Real.exp (a / 2 * x ^ 2))⁻¹ := by gcongr; linarith
          _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
      rw [hsplit]
      calc x ^ 2 * (Real.exp (-(a / 2 * x ^ 2)) * Real.exp (-(a / 2) * x ^ 2))
          = (2 / a) * (a / 2 * x ^ 2 * Real.exp (-(a / 2 * x ^ 2))) *
              Real.exp (-(a / 2) * x ^ 2) := by
              field_simp [ha.ne']
        _ ≤ (2 / a) * 1 * Real.exp (-(a / 2) * x ^ 2) := by gcongr
        _ = (2 / a) * Real.exp (-(a / 2) * x ^ 2) := by ring
    have htend : Tendsto F atTop (𝓝 0) := by
      have hbd : ∀ᶠ x in atTop, ‖F x‖ ≤ (2 * a)⁻¹ * (x ^ (1 : ℝ) * Real.exp (-a * x)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hxx2 : x ≤ x ^ 2 := by nlinarith
        have hexp : Real.exp (-a * x ^ 2) ≤ Real.exp (-a * x) :=
          Real.exp_le_exp.mpr (by nlinarith)
        rw [Real.norm_eq_abs]
        dsimp [F]
        rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity),
          abs_of_nonneg (by linarith), abs_of_pos (Real.exp_pos _), Real.rpow_one]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (by linarith)) (by positivity)
      have hlim0 : Tendsto (fun x : ℝ ↦ (2 * a)⁻¹ * (x ^ (1 : ℝ) * Real.exp (-a * x)))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).const_mul (2 * a)⁻¹
      exact squeeze_zero_norm' hbd hlim0
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hint_g2.sub (hint_g1.const_mul (2 * a)⁻¹)) htend
    simp only [F, mul_zero, zero_mul, sub_zero] at hftc
    rw [integral_sub hint_g2 (hint_g1.const_mul _), sub_eq_zero] at hftc
    rw [hftc, integral_const_mul, integral_gaussian_Ioi]
  rw [← hsub, hcongr, integral_const_mul, hgauss_sq]
  have hsqrt : Real.sqrt (Real.pi / a) = 2 * Real.sqrt Real.pi / ‖z‖ := by
    have hsq : Real.pi / a = (2 * Real.sqrt Real.pi / ‖z‖) ^ 2 := by
      dsimp [a]; rw [div_pow, mul_pow, Real.sq_sqrt hpi.le]; field_simp [hr.ne']; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hpow4pi : (4 * Real.pi) ^ (-(3 : ℝ) / 2) = (8 * Real.pi * Real.sqrt Real.pi)⁻¹ := by
    have h4pi : 4 * Real.pi = (2 * Real.sqrt Real.pi) ^ (2 : ℝ) := by
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt hpi.le]; ring
    rw [h4pi, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (-(3 : ℝ) / 2) = -3 by norm_num, Real.rpow_neg (by positivity),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    congr 1
    calc (2 * Real.sqrt Real.pi) ^ 3
        = 8 * (Real.sqrt Real.pi) ^ 2 * Real.sqrt Real.pi := by ring
      _ = 8 * Real.pi * Real.sqrt Real.pi := by rw [Real.sq_sqrt hpi.le]
  rw [hsqrt, hpow4pi]
  dsimp [a]
  field_simp [hr.ne', hpi.ne', hspi.ne']
  ring

private lemma hasFDerivAt_laplaceGreen3D {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    HasFDerivAt LayerPotential.laplaceGreen3D
      ((4 * Real.pi * ‖z‖ ^ 3)⁻¹ • innerSL ℝ z) z := by
  have hne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h1 := ((hasFDerivAt_id z).norm_sq).rpow_const (p := -(1 : ℝ) / 2) (Or.inl hne)
  have h2 := h1.const_mul (-(4 * Real.pi)⁻¹)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · simp only [id_eq]
    rw [LayerPotential.laplaceGreen3D_eq, show (-(1 : ℝ) / 2 : ℝ) = -((2 : ℝ)⁻¹) by norm_num,
      Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one]
    field_simp [Real.pi_ne_zero]
  · ext v
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hp : (‖z‖ ^ 2) ^ (-(1 : ℝ) / 2 - 1) = (‖z‖ ^ 3)⁻¹ := by
      rw [show (-(1 : ℝ) / 2 - 1 : ℝ) = -(3 : ℝ) / 2 by norm_num,
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -3 by norm_num, Real.rpow_neg (norm_nonneg _),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [id_eq, ContinuousLinearMap.comp_id, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hp]
    field_simp [Real.pi_ne_zero, hz_pos.ne']
    ring

/-- Pointwise convergence of spatial gradients
`gradient (heatPotential Ω ψ (1 / (n + 1)) (n + 1)) x → -gradient (singleLayerPotential3D Ω ψ) x`
at every point `x ∉ frontier Ω`. -/
theorem tendsto_gradient_heatPotential_compl_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ frontier Ω) :
    Tendsto (fun n : ℕ ↦
      gradient (heatPotential Ω ψ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) x)
      atTop (𝓝 (-gradient (LayerPotential.singleLayerPotential3D Ω ψ) x)) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  let r₂ : ℝ := r / 2
  have hr₂_pos : 0 < r₂ := half_pos hr_pos
  have hr₂_le : ∀ z ∈ ball x r₂, ∀ y ∈ frontier Ω, r₂ ≤ ‖z - y‖ := fun z hz y hy ↦ by
    have hny : r ≤ ‖x - y‖ := by
      have hnot : y ∉ ball x r := fun h ↦ hr_ball h hy
      simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hnot
    have hzx : ‖z - x‖ < r₂ := by simpa [mem_ball, dist_eq_norm] using hz
    have htri : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by congr 1; abel
        _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
        _ = ‖z - x‖ + ‖z - y‖ := by rw [norm_sub_rev]
    dsimp [r₂] at hzx ⊢; linarith
  let C_ker : ℝ := (4 / r₂) * (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ)⁻¹ * (4 * Real.pi * r₂)⁻¹
  have hC_ker_nn : 0 ≤ C_ker := by dsimp [C_ker]; positivity
  have hker_fderiv (t T : ℝ) (ht : 0 < t) (z : EuclideanSpace ℝ (Fin 3))
      (hz_mem : z ∈ ball x r₂) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ frontier Ω) :
      HasFDerivAt (fun w ↦ heatTruncKernel t T (w - y))
        (∫ s in Set.Ioc t T, fderiv ℝ (TauCeti.heatKernel s) (z - y)) z ∧
        ‖∫ s in Set.Ioc t T, fderiv ℝ (TauCeti.heatKernel s) (z - y)‖ ≤ C_ker := by
    let μs : Measure ℝ := volume.restrict (Set.Ioc t T)
    have : IsFiniteMeasure μs := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    let M_s : ℝ := (2 * t)⁻¹ * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.sqrt (8 * max T t)
    have hM_s_nn : 0 ≤ M_s := by dsimp [M_s]; positivity
    have hbd_unif : ∀ s ∈ Set.Ioc t T, ∀ w : EuclideanSpace ℝ (Fin 3),
        ‖fderiv ℝ (TauCeti.heatKernel s) (w - y)‖ ≤ M_s := fun s hs w ↦ by
      have hs0 : 0 < s := ht.trans hs.1
      refine (norm_fderiv_heatKernel_le_exp hs0 (w - y)).trans ?_
      have hexp1 : Real.exp (-‖w - y‖ ^ 2 / (8 * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div, Left.neg_nonpos_iff]; positivity)
      calc (2 * s)⁻¹ * (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.sqrt (8 * s) *
            Real.exp (-‖w - y‖ ^ 2 / (8 * s))
          ≤ (2 * s)⁻¹ * (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.sqrt (8 * s) * 1 := by gcongr
        _ ≤ (2 * t)⁻¹ * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.sqrt (8 * max T t) := by
              rw [mul_one]
              refine mul_le_mul (mul_le_mul
                (inv_anti₀ (by positivity) (by linarith [hs.1]))
                (Real.rpow_le_rpow_of_nonpos (by positivity)
                  (mul_le_mul_of_nonneg_left hs.1.le (by positivity)) (by norm_num))
                (by positivity) (by positivity))
                (Real.sqrt_le_sqrt (by linarith [hs.2, le_max_left T t]))
                (by positivity) (by positivity)
    have hfd_aesm (w : EuclideanSpace ℝ (Fin 3)) :
        AEStronglyMeasurable (fun s : ℝ ↦ fderiv ℝ (TauCeti.heatKernel s) (w - y)) μs := by
      have hm : Measurable fun s : ℝ ↦
          (-(2 * s)⁻¹ * ((4 * Real.pi * s) ^ (-(3 : ℝ) / 2) *
            Real.exp (-‖w - y‖ ^ 2 / (4 * s)))) • innerSL ℝ (w - y) := by
        exact Measurable.smul_const (by fun_prop) (innerSL ℝ (w - y))
      refine hm.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
      have hs0 : 0 < s := ht.trans hs.1
      dsimp only
      rw [(hasFDerivAt_heatKernel hs0 (w - y)).fderiv, TauCeti.heatKernel_apply,
        finrank_euclideanSpace_fin, Nat.cast_ofNat]
    have hhk_aesm (w : EuclideanSpace ℝ (Fin 3)) :
        AEStronglyMeasurable (fun s : ℝ ↦ TauCeti.heatKernel s (w - y)) μs := by
      have hm : Measurable fun s : ℝ ↦
          (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.exp (-‖w - y‖ ^ 2 / (4 * s)) := by fun_prop
      refine hm.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_)
      dsimp only
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
    have hhk_int (w : EuclideanSpace ℝ (Fin 3)) :
        Integrable (fun s : ℝ ↦ TauCeti.heatKernel s (w - y)) μs :=
      integrableOn_heatKernel_Ioc ht (w - y)
    have hfd_int : Integrable (fun s : ℝ ↦ fderiv ℝ (TauCeti.heatKernel s) (z - y)) μs := by
      refine (integrable_const M_s).mono' (hfd_aesm z) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun s hs ↦ hbd_unif s hs z
    have hfd_has : HasFDerivAt (fun w ↦ heatTruncKernel t T (w - y))
        (∫ s in Set.Ioc t T, fderiv ℝ (TauCeti.heatKernel s) (z - y)) z := by
      rw [show (fun w ↦ heatTruncKernel t T (w - y)) =
          fun w ↦ ∫ s, TauCeti.heatKernel s (w - y) ∂μs from rfl]
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun w s ↦ TauCeti.heatKernel s (w - y))
        (F' := fun w s ↦ fderiv ℝ (TauCeti.heatKernel s) (w - y)) (Filter.univ_mem)
        (Eventually.of_forall fun w ↦ hhk_aesm w) (hhk_int z) (hfd_aesm z)
        ?_ (integrable_const M_s) ?_
      · rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s hs w _ ↦ hbd_unif s hs w
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs w _ ↦ ?_
        have hs0 : 0 < s := ht.trans hs.1
        have hcomp := (hasFDerivAt_heatKernel hs0 (w - y)).comp w ((hasFDerivAt_id w).sub_const y)
        refine hcomp.congr_fderiv ?_
        rw [(hasFDerivAt_heatKernel hs0 (w - y)).fderiv]
        ext v; simp
    refine ⟨hfd_has, ?_⟩
    have hrz : r₂ ≤ ‖z - y‖ := hr₂_le z hz_mem y hy
    have hz_ne : z - y ≠ 0 := norm_pos_iff.mp (hr₂_pos.trans_le hrz)
    have hint_oi : IntegrableOn (fun s ↦ TauCeti.heatKernel (2 * s) (z - y))
        (Set.Ioi 0) volume := by
      have hsc := integral_comp_mul_left_Ioi (fun s ↦ TauCeti.heatKernel s (z - y)) 0 two_pos
      rw [mul_zero] at hsc
      refine Integrable.of_integral_ne_zero ?_
      rw [hsc, smul_eq_mul, LayerPotential.integral_Ioi_heatKernel_fin_three hz_ne]
      have hpos : 0 < -LayerPotential.laplaceGreen3D (z - y) :=
        neg_pos.mpr (LayerPotential.laplaceGreen3D_neg_of_ne_zero hz_ne)
      exact (mul_pos (by positivity) hpos).ne'
    have hint_oi_val :
        ∫ s in Set.Ioi (0 : ℝ), TauCeti.heatKernel (2 * s) (z - y) =
          (2 : ℝ)⁻¹ * (-LayerPotential.laplaceGreen3D (z - y)) := by
      have hsc := integral_comp_mul_left_Ioi (fun s ↦ TauCeti.heatKernel s (z - y)) 0 two_pos
      rw [mul_zero] at hsc
      rw [hsc, smul_eq_mul, LayerPotential.integral_Ioi_heatKernel_fin_three hz_ne]
    have hbd_norm :
        ∫ s in Set.Ioc t T, ‖fderiv ℝ (TauCeti.heatKernel s) (z - y)‖ ≤
          (4 / r₂) * (2 : ℝ) ^ ((3 : ℝ) / 2) *
            ∫ s in Set.Ioc t T, TauCeti.heatKernel (2 * s) (z - y) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hfd_int.norm ?_ ?_
      · exact (hint_oi.mono_set (fun s (hs : s ∈ Set.Ioc _ _) ↦ ht.trans hs.1)).const_mul _
      · change ∀ᵐ s ∂(volume.restrict (Set.Ioc t T)), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s hs ↦
          norm_fderiv_heatKernel_le_heatKernel_two (ht.trans hs.1) hr₂_pos hrz
    have hsub_oi :
        ∫ s in Set.Ioc t T, TauCeti.heatKernel (2 * s) (z - y) ≤
          ∫ s in Set.Ioi (0 : ℝ), TauCeti.heatKernel (2 * s) (z - y) := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
      refine integral_mono
        ((hint_oi.mono_set (fun s (hs : s ∈ Set.Ioc _ _) ↦
          ht.trans hs.1)).integrable_indicator measurableSet_Ioc)
        (hint_oi.integrable_indicator measurableSet_Ioi) fun s ↦ ?_
      by_cases hs : s ∈ Set.Ioc t T
      · rw [indicator_of_mem hs, indicator_of_mem (ht.trans hs.1)]
      · rw [indicator_of_notMem hs]
        by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
        · rw [indicator_of_mem hs0]; exact (TauCeti.heatKernel_pos (mul_pos two_pos hs0) _).le
        · rw [indicator_of_notMem hs0]
    have hlg_le : -LayerPotential.laplaceGreen3D (z - y) ≤ (4 * Real.pi * r₂)⁻¹ := by
      rw [LayerPotential.laplaceGreen3D_eq, neg_neg]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hrz (by positivity))
    calc ‖∫ s in Set.Ioc t T, fderiv ℝ (TauCeti.heatKernel s) (z - y)‖
        ≤ ∫ s in Set.Ioc t T, ‖fderiv ℝ (TauCeti.heatKernel s) (z - y)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ (4 / r₂) * (2 : ℝ) ^ ((3 : ℝ) / 2) *
            ∫ s in Set.Ioc t T, TauCeti.heatKernel (2 * s) (z - y) := hbd_norm
      _ ≤ (4 / r₂) * (2 : ℝ) ^ ((3 : ℝ) / 2) *
            ∫ s in Set.Ioi (0 : ℝ), TauCeti.heatKernel (2 * s) (z - y) := by gcongr
      _ = (4 / r₂) * (2 : ℝ) ^ ((3 : ℝ) / 2) *
            ((2 : ℝ)⁻¹ * (-LayerPotential.laplaceGreen3D (z - y))) := by rw [hint_oi_val]
      _ = (4 / r₂) * (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ)⁻¹ *
            (-LayerPotential.laplaceGreen3D (z - y)) := by ring
      _ ≤ C_ker := by dsimp [C_ker]; exact mul_le_mul_of_nonneg_left hlg_le (by positivity)
  have hw_fderiv (t T : ℝ) (ht : 0 < t) :
      fderiv ℝ (heatPotential Ω ψ t T) x =
        ∫ y, ψ y • (∫ s in Set.Ioc t T, fderiv ℝ (TauCeti.heatKernel s) (x - y)) ∂σ := by
    have hfn_aesm (z : EuclideanSpace ℝ (Fin 3)) :
        AEStronglyMeasurable (fun y ↦ heatTruncKernel t T (z - y) * ψ y) σ :=
      ((measurable_heatTruncKernel.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable ψ)
    have hfn_int (z : EuclideanSpace ℝ (Fin 3)) (hz_mem : z ∈ ball x r₂) :
        Integrable (fun y ↦ heatTruncKernel t T (z - y) * ψ y) σ := by
      refine (hψ_int.const_mul (4 * Real.pi * r₂)⁻¹).mono' (hfn_aesm z)
        (ae_of_forall_frontier fun y hy ↦ ?_)
      have hrz : r₂ ≤ ‖z - y‖ := hr₂_le z hz_mem y hy
      have hz_ne : z - y ≠ 0 := norm_pos_iff.mp (hr₂_pos.trans_le hrz)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
      refine mul_le_mul_of_nonneg_right ((heatTruncKernel_le_neg_laplaceGreen3D ht hz_ne).trans ?_)
        (abs_nonneg _)
      rw [LayerPotential.laplaceGreen3D_eq, neg_neg]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hrz (by positivity))
    have hfd_aesm : AEStronglyMeasurable
        (fun y ↦ ψ y • (∫ s in Set.Ioc t T, fderiv ℝ (TauCeti.heatKernel s) (x - y))) σ := by
      have hm_in : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
          (-(∫ s in Set.Ioc t T, (2 * s)⁻¹ * TauCeti.heatKernel s (x - y))) •
            innerSL ℝ (x - y) := by
        have hm_sc : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
            ∫ s in Set.Ioc t T, (2 * s)⁻¹ * TauCeti.heatKernel s (x - y) := by
          have hsm : StronglyMeasurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 3))
              (s : ℝ) ↦ (2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) := by
            have hrew : (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) ↦
                (2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) =
                fun p ↦ (2 * p.2)⁻¹ * ((4 * Real.pi * p.2) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-‖x - p.1‖ ^ 2 / (4 * p.2))) := by
              ext p
              simp only [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
              rfl
            rw [hrew]; exact (by fun_prop : Measurable _).stronglyMeasurable
          exact hsm.integral_prod_right'.measurable
        exact hm_sc.neg.smul
          ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)).measurable
      refine ((Lp.aestronglyMeasurable ψ).smul hm_in.aestronglyMeasurable).congr
        (ae_of_forall_frontier fun y _ ↦ ?_)
      dsimp only
      have hcongr_s :
          (∫ s in Set.Ioc t T, fderiv ℝ (TauCeti.heatKernel s) (x - y)) =
            ∫ s in Set.Ioc t T,
              (-(2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) • innerSL ℝ (x - y) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [(hasFDerivAt_heatKernel (ht.trans hs.1) (x - y)).fderiv]
      rw [hcongr_s, integral_smul_const]
      simp_rw [neg_mul]
      rw [integral_neg]
      rfl
    rw [show heatPotential Ω ψ t T = fun z ↦ ∫ y, heatTruncKernel t T (z - y) * ψ y ∂σ from rfl]
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z y ↦ heatTruncKernel t T (z - y) * ψ y)
      (F' := fun z y ↦ ψ y • ∫ s in Set.Ioc t T, fderiv ℝ (TauCeti.heatKernel s) (z - y))
      (ball_mem_nhds x hr₂_pos)
      (Eventually.of_forall hfn_aesm) (hfn_int x (mem_ball_self hr₂_pos)) hfd_aesm ?_
      (hψ_int.const_mul C_ker) ?_).fderiv
    · refine ae_of_forall_frontier fun y hy z hz_mem ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm C_ker]
      exact mul_le_mul_of_nonneg_left (hker_fderiv t T ht z hz_mem y hy).2 (abs_nonneg _)
    · refine ae_of_forall_frontier fun y hy z hz_mem ↦ ?_
      have hhas := (hker_fderiv t T ht z hz_mem y hy).1.mul_const (ψ y)
      refine hhas.congr_fderiv ?_
      ext v; simp [smul_apply]
  let C_lg : ℝ := (4 * Real.pi * r₂ ^ 2)⁻¹
  have hC_lg_nn : 0 ≤ C_lg := by dsimp [C_lg]; positivity
  have hU_fderiv :
      fderiv ℝ (LayerPotential.singleLayerPotential3D Ω ψ) x =
        ∫ y, ψ y • ((4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ • innerSL ℝ (x - y)) ∂σ := by
    have hfn_aesm (z : EuclideanSpace ℝ (Fin 3)) :
        AEStronglyMeasurable (fun y ↦ LayerPotential.laplaceGreen3D (z - y) * ψ y) σ := by
      have hm : Measurable fun y ↦ LayerPotential.laplaceGreen3D (z - y) := by
        have hrew : (fun y : EuclideanSpace ℝ (Fin 3) ↦ LayerPotential.laplaceGreen3D (z - y)) =
            fun y ↦ -(4 * Real.pi * ‖z - y‖)⁻¹ := by
          ext y; exact LayerPotential.laplaceGreen3D_eq _
        rw [hrew]; fun_prop
      exact hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)
    have hfn_int (z : EuclideanSpace ℝ (Fin 3)) (hz_mem : z ∈ ball x r₂) :
        Integrable (fun y ↦ LayerPotential.laplaceGreen3D (z - y) * ψ y) σ := by
      refine (hψ_int.const_mul (4 * Real.pi * r₂)⁻¹).mono' (hfn_aesm z)
        (ae_of_forall_frontier fun y hy ↦ ?_)
      have hrz : r₂ ≤ ‖z - y‖ := hr₂_le z hz_mem y hy
      rw [Real.norm_eq_abs, abs_mul, LayerPotential.laplaceGreen3D_eq, abs_neg, abs_inv,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hrz (by positivity))) (abs_nonneg _)
    have hfd_aesm : AEStronglyMeasurable
        (fun y ↦ ψ y • ((4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ • innerSL ℝ (x - y))) σ := by
      have hm : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
          (4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ • innerSL ℝ (x - y) :=
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
          (4 * Real.pi * ‖x - y‖ ^ 3)⁻¹).smul
          ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)).measurable
      exact (Lp.aestronglyMeasurable ψ).smul hm.aestronglyMeasurable
    have hfd_bd (z : EuclideanSpace ℝ (Fin 3)) (hz_mem : z ∈ ball x r₂)
        (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ frontier Ω) :
        ‖(4 * Real.pi * ‖z - y‖ ^ 3)⁻¹ • innerSL ℝ (z - y)‖ ≤ C_lg := by
      have hrz : r₂ ≤ ‖z - y‖ := hr₂_le z hz_mem y hy
      have hzy_pos : 0 < ‖z - y‖ := hr₂_pos.trans_le hrz
      have hin : ‖innerSL ℝ (z - y)‖ ≤ ‖z - y‖ := by
        rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
        intro v
        rw [innerSL_apply_apply, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm (z - y) v).trans (by rw [mul_comm])
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (4 * Real.pi * ‖z - y‖ ^ 3)⁻¹ * ‖innerSL ℝ (z - y)‖
          ≤ (4 * Real.pi * ‖z - y‖ ^ 3)⁻¹ * ‖z - y‖ := mul_le_mul_of_nonneg_left hin (by positivity)
        _ = (4 * Real.pi * ‖z - y‖ ^ 2)⁻¹ := by field_simp [Real.pi_ne_zero, hzy_pos.ne']
        _ ≤ C_lg := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hr₂_pos.le hrz 2) (by positivity))
    rw [show LayerPotential.singleLayerPotential3D Ω ψ =
        fun z ↦ ∫ y, LayerPotential.laplaceGreen3D (z - y) * ψ y ∂σ by
      ext z; exact LayerPotential.singleLayerPotential3D_def _ _ _]
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z y ↦ LayerPotential.laplaceGreen3D (z - y) * ψ y)
      (F' := fun z y ↦ ψ y • ((4 * Real.pi * ‖z - y‖ ^ 3)⁻¹ • innerSL ℝ (z - y)))
      (ball_mem_nhds x hr₂_pos)
      (Eventually.of_forall hfn_aesm) (hfn_int x (mem_ball_self hr₂_pos)) hfd_aesm ?_
      (hψ_int.const_mul C_lg) ?_).fderiv
    · refine ae_of_forall_frontier fun y hy z hz_mem ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm C_lg]
      exact mul_le_mul_of_nonneg_left (hfd_bd z hz_mem y hy) (abs_nonneg _)
    · refine ae_of_forall_frontier fun y hy z hz_mem ↦ ?_
      have hrz : r₂ ≤ ‖z - y‖ := hr₂_le z hz_mem y hy
      have hz_ne : z - y ≠ 0 := norm_pos_iff.mp (hr₂_pos.trans_le hrz)
      have hhas := ((hasFDerivAt_laplaceGreen3D hz_ne).comp z
        ((hasFDerivAt_id z).sub_const y)).mul_const (ψ y)
      refine hhas.congr_fderiv ?_
      ext v; simp [smul_apply, mul_comm]
  have hfderiv_tendsto :
      Tendsto (fun n : ℕ ↦ fderiv ℝ (heatPotential Ω ψ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) x)
        atTop (𝓝 (-fderiv ℝ (LayerPotential.singleLayerPotential3D Ω ψ) x)) := by
    have hrew_n (n : ℕ) :
        fderiv ℝ (heatPotential Ω ψ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) x =
          ∫ y, ψ y • (∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
            fderiv ℝ (TauCeti.heatKernel s) (x - y)) ∂σ :=
      hw_fderiv _ _ (one_div_pos.mpr (Nat.cast_add_one_pos n))
    simp_rw [hrew_n, hU_fderiv, ← integral_neg]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ C_ker * |ψ y|) ?_
      (hψ_int.const_mul C_ker) ?_ ?_
    · intro n
      have ht_pos : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
      have hm_in : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
          (-(∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
            (2 * s)⁻¹ * TauCeti.heatKernel s (x - y))) • innerSL ℝ (x - y) := by
        have hm_sc : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
            ∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
              (2 * s)⁻¹ * TauCeti.heatKernel s (x - y) := by
          have hsm : StronglyMeasurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 3))
              (s : ℝ) ↦ (2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) := by
            have hrew : (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) ↦
                (2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) =
                fun p ↦ (2 * p.2)⁻¹ * ((4 * Real.pi * p.2) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-‖x - p.1‖ ^ 2 / (4 * p.2))) := by
              ext p
              simp only [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
              rfl
            rw [hrew]; exact (by fun_prop : Measurable _).stronglyMeasurable
          exact hsm.integral_prod_right'.measurable
        exact hm_sc.neg.smul
          ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)).measurable
      refine ((Lp.aestronglyMeasurable ψ).smul hm_in.aestronglyMeasurable).congr
        (ae_of_forall_frontier fun y _ ↦ ?_)
      dsimp only
      have hcongr_s :
          (∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
            fderiv ℝ (TauCeti.heatKernel s) (x - y)) =
            ∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
              (-(2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) • innerSL ℝ (x - y) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [(hasFDerivAt_heatKernel (ht_pos.trans hs.1) (x - y)).fderiv]
      rw [hcongr_s, integral_smul_const]
      simp_rw [neg_mul]
      rw [integral_neg]
      rfl
    · intro n
      refine ae_of_forall_frontier fun y hy ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm C_ker]
      exact mul_le_mul_of_nonneg_left
        (hker_fderiv _ _ (one_div_pos.mpr (Nat.cast_add_one_pos n)) x (mem_ball_self hr₂_pos)
          y hy).2 (abs_nonneg _)
    · refine ae_of_forall_frontier fun y hy ↦ ?_
      have hrz : r₂ ≤ ‖x - y‖ := hr₂_le x (mem_ball_self hr₂_pos) y hy
      have hz_ne : x - y ≠ 0 := norm_pos_iff.mp (hr₂_pos.trans_le hrz)
      have hsc_tend : Tendsto
          (fun n : ℕ ↦ ∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
            (2 * s)⁻¹ * TauCeti.heatKernel s (x - y))
          atTop (𝓝 (4 * Real.pi * ‖x - y‖ ^ 3)⁻¹) := by
        rw [← integral_Ioi_heatKernel_deriv_coeff hz_ne]
        have heq_ind (n : ℕ) :
            (∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
                (2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) =
              ∫ s in Set.Ioi (0 : ℝ),
                (Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
                  (fun s ↦ (2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) s := by
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi,
            Set.indicator_indicator,
            Set.inter_eq_self_of_subset_right fun s (hs : s ∈ Set.Ioc _ _) ↦
              (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).trans hs.1]
        simp_rw [heq_ind]
        have hint_deriv : IntegrableOn (fun s ↦ (2 * s)⁻¹ * TauCeti.heatKernel s (x - y))
            (Set.Ioi 0) volume := by
          refine Integrable.of_integral_ne_zero ?_
          rw [integral_Ioi_heatKernel_deriv_coeff hz_ne]
          exact inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
            (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz_ne)))
        have hm_s : Measurable fun s : ℝ ↦ (2 * s)⁻¹ * TauCeti.heatKernel s (x - y) := by
          have hrew : (fun s : ℝ ↦ (2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) =
              fun s ↦ (2 * s)⁻¹ * ((4 * Real.pi * s) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * s))) := by
            ext s; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
          rw [hrew]; fun_prop
        refine tendsto_integral_of_dominated_convergence _
          (fun n ↦ (hm_s.aestronglyMeasurable.indicator measurableSet_Ioc).restrict)
          hint_deriv ?_ ?_
        · intro n
          rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall fun s hs ↦ ?_
          have hnn : 0 ≤ (2 * s)⁻¹ * TauCeti.heatKernel s (x - y) :=
            mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (hs : 0 < s).le))
              (TauCeti.heatKernel_pos hs _).le
          by_cases hmem : s ∈ Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
          · rw [indicator_of_mem hmem, Real.norm_of_nonneg hnn]
          · rw [indicator_of_notMem hmem, norm_zero]; exact hnn
        · rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall fun s hs ↦ ?_
          obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (hs : 0 < s)
          obtain ⟨N₂, hN₂⟩ := exists_nat_gt s
          refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
          rw [indicator_of_mem]
          constructor
          · have hN₁le : (N₁ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
              exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left N₁ N₂) hn) 1
            exact (one_div_le_one_div_of_le
              (by positivity : (0 : ℝ) < (N₁ : ℝ) + 1) hN₁le).trans_lt hN₁
          · exact hN₂.le.trans (by
              have := le_trans (le_max_right N₁ N₂) hn
              exact_mod_cast this.trans (Nat.le_succ n))
      have hcongr_n (n : ℕ) :
          (∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
            fderiv ℝ (TauCeti.heatKernel s) (x - y)) =
            (-(∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
              (2 * s)⁻¹ * TauCeti.heatKernel s (x - y))) • innerSL ℝ (x - y) := by
        have ht_pos : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
        have hcongr_s :
            (∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
              fderiv ℝ (TauCeti.heatKernel s) (x - y)) =
              ∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
                (-(2 * s)⁻¹ * TauCeti.heatKernel s (x - y)) • innerSL ℝ (x - y) :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            rw [(hasFDerivAt_heatKernel (ht_pos.trans hs.1) (x - y)).fderiv]
        rw [hcongr_s, integral_smul_const]
        simp_rw [neg_mul]
        rw [integral_neg]
      simp_rw [hcongr_n]
      have hlim_sm := (hsc_tend.neg.smul_const (innerSL ℝ (x - y))).const_smul (ψ y)
      simpa only [neg_smul, smul_neg] using hlim_sm
  have hcomp :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.tendsto
      (-fderiv ℝ (LayerPotential.singleLayerPotential3D Ω ψ) x)).comp hfderiv_tendsto
  simpa only [Function.comp_def, gradient, map_neg] using hcomp

end PaperLib.LayerPotential

end
