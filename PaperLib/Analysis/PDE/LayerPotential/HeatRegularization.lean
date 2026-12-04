/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LayerPotential.SingleLayer
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.EnergyDuality
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Heat-Kernel Regularization and Energy Limits for 3D Single-Layer Potentials

Truncated heat-kernel potential regularization $w_{t,T}(x) = \int_{\partial\Omega}
\bigl(\int_t^T p_s(x - y)\,ds\bigr) \psi(y)\,d\sigma_\Omega(y)$ for boundary densities
$\psi \in L^2(\partial\Omega)$ on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^3$,
establishing smoothness, $L^2(\mathbb{R}^3)$ gradient control, integration by parts against
compactly supported smooth test functions, and convergence as $t \to 0^+$, $T \to \infty$.

## Main definitions

* `PaperLib.LayerPotential.heatTruncKernel`: truncated heat kernel
  $\int_t^T p_s(z)\,ds$.
* `PaperLib.LayerPotential.heatPotential`: truncated heat-kernel potential
  $\int_{\partial\Omega} \mathrm{heatTruncKernel}\,t\,T\,(x - y)\,\psi(y)\,d\sigma_\Omega(y)$.

## Main results

* `PaperLib.LayerPotential.contDiff_heatPotential`: smoothness of `heatPotential`.
* `PaperLib.LayerPotential.memLp_heatPotential` and
  `PaperLib.LayerPotential.memLp_gradient_heatPotential`: global $L^2(\mathbb{R}^3)$ regularity.
* `PaperLib.LayerPotential.integral_inner_gradient_heatPotential_eq`: integration by parts identity.

## References

* H. Ammari, H. Kang, and H. Lee, *Layer Potential Techniques in Spectral Analysis*,
  Mathematical Surveys and Monographs 153, Amer. Math. Soc., 2009, Ch. 2
  (DOI: 10.1090/surv/153).
-/

public section

noncomputable section

namespace PaperLib.LayerPotential

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TopologicalSpace
open scoped BigOperators ContDiff Convolution ENNReal InnerProductSpace NNReal Topology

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

private lemma isCompact_frontier_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsCompact (frontier Ω) :=
  isCompact_of_isClosed_isBounded isClosed_frontier
    ((MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.closure.subset frontier_subset_closure)

/-- Truncated heat kernel $\int_t^T p_s(z)\,ds$ on $\mathbb{R}^3$. -/
@[expose] def heatTruncKernel (t T : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ s in Set.Ioc t T, TauCeti.heatKernel s z

/-- Truncated heat-kernel single-layer potential on $\mathbb{R}^3$ associated to a boundary
density $\psi$ on $\partial\Omega$. -/
@[expose] def heatPotential (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (t T : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y, heatTruncKernel t T (x - y) * ψ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω

private lemma heatKernel_le_exp_of_mem_Ioc {t T s : ℝ} (ht : 0 < t)
    (hs : s ∈ Set.Ioc t T) (z : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ TauCeti.heatKernel s z ∧
      TauCeti.heatKernel s z ≤
        (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * T)) := by
  have hs_pos : 0 < s := ht.trans hs.1
  have hT_pos : 0 < T := hs_pos.trans_le hs.2
  refine ⟨(TauCeti.heatKernel_pos hs_pos z).le, ?_⟩
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left hs.1.le (by positivity)) (by norm_num)
  · have hdiv : ‖z‖ ^ 2 / (4 * T) ≤ ‖z‖ ^ 2 / (4 * s) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hs.2])
    linarith [show -‖z‖ ^ 2 / (4 * s) = -(‖z‖ ^ 2 / (4 * s)) by ring,
      show -‖z‖ ^ 2 / (4 * T) = -(‖z‖ ^ 2 / (4 * T)) by ring]

/-- Integrability of `TauCeti.heatKernel s z` on `Set.Ioc t T` for `0 < t`. -/
theorem integrableOn_heatKernel_Ioc {t T : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun s ↦ TauCeti.heatKernel s z) (Set.Ioc t T) volume := by
  by_cases hT : t ≤ T
  · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    have hrew : (fun u ↦ TauCeti.heatKernel u z) =
        fun u ↦ (4 * Real.pi * u) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * u)) := by
      ext u
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
    rw [hrew]
    refine ContinuousOn.mul ?_ ?_
    · refine (continuousOn_const.mul continuousOn_id).rpow_const fun u hu ↦ Or.inl ?_
      dsimp only [Pi.mul_apply, id_eq]
      have hu_pos : 0 < u := ht.trans_le hu.1
      positivity
    · refine ContinuousOn.rexp (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun u hu ↦ ?_)
      have hu_pos : 0 < u := ht.trans_le hu.1
      positivity
  · rw [Set.Ioc_eq_empty_of_le (not_le.mp hT).le]; exact integrableOn_empty

/-- Nonnegativity of `PaperLib.LayerPotential.heatTruncKernel` for `t > 0`. -/
theorem heatTruncKernel_nonneg {t T : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ heatTruncKernel t T z :=
  setIntegral_nonneg measurableSet_Ioc fun _ hs ↦ (TauCeti.heatKernel_pos (ht.trans hs.1) z).le

private lemma heatTruncKernel_le_exp {t T : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (z : EuclideanSpace ℝ (Fin 3)) :
    heatTruncKernel t T z ≤
      (T - t) * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * T)) := by
  let M : ℝ := (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * T))
  calc heatTruncKernel t T z
      ≤ ∫ _ in Set.Ioc t T, M := by
          refine setIntegral_mono_on (integrableOn_heatKernel_Ioc ht z)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun s hs ↦ (heatKernel_le_exp_of_mem_Ioc ht hs z).2
    _ = (T - t) * M := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le htT]
    _ = (T - t) * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * T)) := by ring

/-- Pointwise domination of `PaperLib.LayerPotential.heatTruncKernel` by `-laplaceGreen3D`. -/
theorem heatTruncKernel_le_neg_laplaceGreen3D {t T : ℝ} (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    heatTruncKernel t T z ≤ -LayerPotential.laplaceGreen3D z := by
  have hint : IntegrableOn (fun s ↦ TauCeti.heatKernel s z) (Set.Ioi 0) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [LayerPotential.integral_Ioi_heatKernel_fin_three hz]
    exact (neg_pos.mpr (LayerPotential.laplaceGreen3D_neg_of_ne_zero hz)).ne'
  rw [← LayerPotential.integral_Ioi_heatKernel_fin_three hz, heatTruncKernel,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  refine integral_mono ((integrableOn_heatKernel_Ioc ht z).integrable_indicator measurableSet_Ioc)
    (hint.integrable_indicator measurableSet_Ioi) fun s ↦ ?_
  by_cases hs : s ∈ Set.Ioc t T
  · rw [indicator_of_mem hs, indicator_of_mem (ht.trans hs.1)]
  · rw [indicator_of_notMem hs]
    by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
    · rw [indicator_of_mem hs0]; exact (TauCeti.heatKernel_pos hs0 z).le
    · rw [indicator_of_notMem hs0]

/-- Explicit Fréchet derivative of `TauCeti.heatKernel s` in $\mathbb{R}^3$. -/
theorem hasFDerivAt_heatKernel {s : ℝ} (hs : 0 < s)
    (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (TauCeti.heatKernel s)
      ((-(2 * s)⁻¹ * TauCeti.heatKernel s z) • innerSL ℝ z) z := by
  have heq : TauCeti.heatKernel s = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s)) := by
    ext x; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    simpa [two_smul] using ((hasFDerivAt_id z).norm_sq)
  have harg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -‖x‖ ^ 2 / (4 * s))
      (-(2 * s)⁻¹ • innerSL ℝ z) z := by
    refine (((hsq.neg).const_mul (4 * s)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp only [Pi.neg_apply]; ring)
    ext v
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hs.ne']
    ring
  have hexp := (harg.exp.const_mul ((4 * Real.pi * s) ^ (-(3 : ℝ) / 2)))
  refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ congrFun heq x)).congr_fderiv ?_
  ext v
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Gaussian spatial gradient bound for `TauCeti.heatKernel s` in $\mathbb{R}^3$. -/
theorem norm_fderiv_heatKernel_le_exp {s : ℝ} (hs : 0 < s)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (TauCeti.heatKernel s) z‖ ≤
      (2 * s)⁻¹ * (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.sqrt (8 * s) *
        Real.exp (-‖z‖ ^ 2 / (8 * s)) := by
  rw [(hasFDerivAt_heatKernel hs z).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_inv, abs_of_nonneg (by positivity),
    abs_of_nonneg (TauCeti.heatKernel_pos hs z).le]
  have hin : ‖innerSL ℝ z‖ ≤ ‖z‖ := by
    rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg z)]
    intro v
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm z v).trans (by rw [mul_comm])
  have hu : ‖z‖ * Real.exp (-‖z‖ ^ 2 / (8 * s)) ≤ Real.sqrt (8 * s) := by
    let u : ℝ := ‖z‖ / Real.sqrt (8 * s)
    have h8s : 0 < Real.sqrt (8 * s) := Real.sqrt_pos.mpr (by positivity)
    have hu_sq : u ^ 2 = ‖z‖ ^ 2 / (8 * s) := by
      dsimp [u]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hadd : u ≤ Real.exp (u ^ 2) := by
      have h1 : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
      exact h1.trans (by linarith [Real.add_one_le_exp (u ^ 2)])
    have hle1 : u * Real.exp (-(u ^ 2)) ≤ 1 := by
      rw [Real.exp_neg]
      calc u * (Real.exp (u ^ 2))⁻¹
          ≤ Real.exp (u ^ 2) * (Real.exp (u ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right hadd (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have heq_u : ‖z‖ * Real.exp (-‖z‖ ^ 2 / (8 * s)) =
        Real.sqrt (8 * s) * (u * Real.exp (-(u ^ 2))) := by
      rw [hu_sq, neg_div]
      dsimp [u]
      field_simp [h8s.ne']
    rw [heq_u]
    exact mul_le_of_le_one_right h8s.le hle1
  have hsplit : Real.exp (-‖z‖ ^ 2 / (4 * s)) =
      Real.exp (-‖z‖ ^ 2 / (8 * s)) * Real.exp (-‖z‖ ^ 2 / (8 * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos_hk : 0 ≤ (2 * s)⁻¹ * TauCeti.heatKernel s z :=
    mul_nonneg (by positivity) (TauCeti.heatKernel_pos hs z).le
  calc (2 * s)⁻¹ * TauCeti.heatKernel s z * ‖innerSL ℝ z‖
      ≤ (2 * s)⁻¹ * TauCeti.heatKernel s z * ‖z‖ := mul_le_mul_of_nonneg_left hin hpos_hk
    _ = (2 * s)⁻¹ * (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) *
          (‖z‖ * Real.exp (-‖z‖ ^ 2 / (8 * s))) * Real.exp (-‖z‖ ^ 2 / (8 * s)) := by
          rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat, hsplit]; ring
    _ ≤ (2 * s)⁻¹ * (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.sqrt (8 * s) *
          Real.exp (-‖z‖ ^ 2 / (8 * s)) := by gcongr

/-- Off-diagonal domination of the spatial gradient of `TauCeti.heatKernel s` by
`TauCeti.heatKernel (2 * s)` for `r ≤ ‖z‖`. -/
theorem norm_fderiv_heatKernel_le_heatKernel_two {s : ℝ} (hs : 0 < s)
    {r : ℝ} (hr : 0 < r) {z : EuclideanSpace ℝ (Fin 3)} (hz : r ≤ ‖z‖) :
    ‖fderiv ℝ (TauCeti.heatKernel s) z‖ ≤
      (4 / r) * (2 : ℝ) ^ ((3 : ℝ) / 2) * TauCeti.heatKernel (2 * s) z := by
  rw [(hasFDerivAt_heatKernel hs z).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_inv, abs_of_nonneg (by positivity),
    abs_of_nonneg (TauCeti.heatKernel_pos hs z).le]
  have hin : ‖innerSL ℝ z‖ ≤ ‖z‖ := by
    rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg z)]
    intro v
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm z v).trans (by rw [mul_comm])
  have hexp_le : ‖z‖ / (2 * s) * Real.exp (-‖z‖ ^ 2 / (4 * s)) ≤
      (4 / r) * Real.exp (-‖z‖ ^ 2 / (8 * s)) := by
    have hu : ‖z‖ ^ 2 / (8 * s) * Real.exp (-(‖z‖ ^ 2 / (8 * s))) ≤ 1 := by
      have hadd := Real.add_one_le_exp (‖z‖ ^ 2 / (8 * s))
      have hpos : 0 < Real.exp (‖z‖ ^ 2 / (8 * s)) := Real.exp_pos _
      rw [Real.exp_neg]
      calc ‖z‖ ^ 2 / (8 * s) * (Real.exp (‖z‖ ^ 2 / (8 * s)))⁻¹
          ≤ Real.exp (‖z‖ ^ 2 / (8 * s)) * (Real.exp (‖z‖ ^ 2 / (8 * s)))⁻¹ := by
              gcongr; linarith
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    have hsplit : Real.exp (-‖z‖ ^ 2 / (4 * s)) =
        Real.exp (-(‖z‖ ^ 2 / (8 * s))) * Real.exp (-‖z‖ ^ 2 / (8 * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc ‖z‖ / (2 * s) * (Real.exp (-(‖z‖ ^ 2 / (8 * s))) * Real.exp (-‖z‖ ^ 2 / (8 * s)))
        = (4 / ‖z‖) * (‖z‖ ^ 2 / (8 * s) * Real.exp (-(‖z‖ ^ 2 / (8 * s)))) *
            Real.exp (-‖z‖ ^ 2 / (8 * s)) := by
            have hz0 : ‖z‖ ≠ 0 := (hr.trans_le hz).ne'
            field_simp [hz0, hs.ne']
            ring
      _ ≤ (4 / r) * 1 * Real.exp (-‖z‖ ^ 2 / (8 * s)) := by gcongr
      _ = (4 / r) * Real.exp (-‖z‖ ^ 2 / (8 * s)) := by ring
  have hk_eq : (2 : ℝ) ^ ((3 : ℝ) / 2) * TauCeti.heatKernel (2 * s) z =
      (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (8 * s)) := by
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
      show 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) by ring,
      Real.mul_rpow (by positivity) (by positivity),
      show 4 * (2 * s) = 8 * s by ring, ← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos]
    norm_num
  have hpos_hk : 0 ≤ (2 * s)⁻¹ * TauCeti.heatKernel s z :=
    mul_nonneg (by positivity) (TauCeti.heatKernel_pos hs z).le
  calc (2 * s)⁻¹ * TauCeti.heatKernel s z * ‖innerSL ℝ z‖
      ≤ (2 * s)⁻¹ * TauCeti.heatKernel s z * ‖z‖ := mul_le_mul_of_nonneg_left hin hpos_hk
    _ = (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) *
          (‖z‖ / (2 * s) * Real.exp (-‖z‖ ^ 2 / (4 * s))) := by
          rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]; ring
    _ ≤ (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * ((4 / r) * Real.exp (-‖z‖ ^ 2 / (8 * s))) := by
          gcongr
    _ = (4 / r) * ((4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (8 * s))) := by ring
    _ = (4 / r) * (2 : ℝ) ^ ((3 : ℝ) / 2) * TauCeti.heatKernel (2 * s) z := by
          rw [← hk_eq]; ring

/-- Measurability of `PaperLib.LayerPotential.heatTruncKernel t T`. -/
theorem measurable_heatTruncKernel {t T : ℝ} :
    Measurable (heatTruncKernel t T) := by
  have hsm : StronglyMeasurable
      (Function.uncurry fun (z : EuclideanSpace ℝ (Fin 3)) (s : ℝ) ↦
        TauCeti.heatKernel s z) := by
    have hrew : (Function.uncurry fun (z : EuclideanSpace ℝ (Fin 3)) (s : ℝ) ↦
        TauCeti.heatKernel s z) =
        fun p ↦ (4 * Real.pi * p.2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) := by
      ext p
      simp only [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
      rfl
    have hm : Measurable (Function.uncurry fun (z : EuclideanSpace ℝ (Fin 3)) (s : ℝ) ↦
        TauCeti.heatKernel s z) := by rw [hrew]; fun_prop
    exact hm.stronglyMeasurable
  exact (hsm.integral_prod_right').measurable

private lemma heatPotential_bound_exp {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 3),
      |heatPotential Ω ψ t T x| ≤ C * Real.exp (-‖x‖ ^ 2 / (8 * T)) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hK : IsCompact (frontier Ω) := isCompact_frontier_of_isBoundedLipschitzDomain hΩ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  let R₀ : ℝ := max R 0
  have hK_sub : frontier Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ :=
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  let M : ℝ := ∫ y, |ψ y| ∂σ
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  let C₀ : ℝ := (T - t) * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp (R₀ ^ 2 / (4 * T))
  refine ⟨C₀ * M + 1, by positivity, fun x ↦ ?_⟩
  have hpt : ∀ y ∈ frontier Ω, ‖heatTruncKernel t T (x - y) * ψ y‖ ≤
      C₀ * Real.exp (-‖x‖ ^ 2 / (8 * T)) * |ψ y| := fun y hy ↦ by
    have hy_norm : ‖y‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hK_sub hy
    have htri : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * R₀ ^ 2 := by
      have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
      nlinarith [norm_nonneg x, norm_nonneg (x - y), norm_nonneg y,
        sq_nonneg (‖x - y‖ - ‖y‖), sq_nonneg (R₀ - ‖y‖)]
    have hexp_sub : Real.exp (-‖x - y‖ ^ 2 / (4 * T)) ≤
        Real.exp (R₀ ^ 2 / (4 * T)) * Real.exp (-‖x‖ ^ 2 / (8 * T)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hT_pos : 0 < T := ht.trans_le htT
      rw [show R₀ ^ 2 / (4 * T) + -‖x‖ ^ 2 / (8 * T) = (2 * R₀ ^ 2 - ‖x‖ ^ 2) / (8 * T) by ring,
        show -‖x - y‖ ^ 2 / (4 * T) = (-2 * ‖x - y‖ ^ 2) / (8 * T) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc heatTruncKernel t T (x - y)
        ≤ (T - t) * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * T)) :=
            heatTruncKernel_le_exp ht htT (x - y)
      _ ≤ (T - t) * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) *
            (Real.exp (R₀ ^ 2 / (4 * T)) * Real.exp (-‖x‖ ^ 2 / (8 * T))) := by gcongr
      _ = C₀ * Real.exp (-‖x‖ ^ 2 / (8 * T)) := by dsimp [C₀]; ring
  have hint : Integrable (fun y ↦ heatTruncKernel t T (x - y) * ψ y) σ := by
    refine (hψ_int.const_mul (C₀ * Real.exp (-‖x‖ ^ 2 / (8 * T)))).mono' ?_
      (ae_of_forall_frontier hpt)
    exact ((measurable_heatTruncKernel.comp (measurable_const.sub measurable_id))
      |>.aestronglyMeasurable).mul (Lp.aestronglyMeasurable ψ)
  calc |heatPotential Ω ψ t T x|
      ≤ ∫ y, ‖heatTruncKernel t T (x - y) * ψ y‖ ∂σ := by
          rw [heatPotential, ← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, C₀ * Real.exp (-‖x‖ ^ 2 / (8 * T)) * |ψ y| ∂σ :=
          integral_mono_ae hint.norm (hψ_int.const_mul _) (ae_of_forall_frontier hpt)
    _ = C₀ * Real.exp (-‖x‖ ^ 2 / (8 * T)) * M := integral_const_mul _ _
    _ ≤ (C₀ * M + 1) * Real.exp (-‖x‖ ^ 2 / (8 * T)) := by
          have hexp_pos : 0 < Real.exp (-‖x‖ ^ 2 / (8 * T)) := Real.exp_pos _
          nlinarith

private lemma heatPotential_eq_heatKernel_convolution
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    heatPotential Ω ψ t T =
      TauCeti.heatKernel (t / 2) ⋆ heatPotential Ω ψ (t / 2) (T - t / 2) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  have ht2 : 0 < t / 2 := half_pos ht
  have htT2 : t / 2 ≤ T - t / 2 := by linarith
  ext x
  rw [heatPotential, MeasureTheory.convolution_def]
  have h_pt (y : EuclideanSpace ℝ (Fin 3)) :
      heatTruncKernel t T (x - y) =
        ∫ w : EuclideanSpace ℝ (Fin 3),
          TauCeti.heatKernel (t / 2) w * heatTruncKernel (t / 2) (T - t / 2) (x - w - y) := by
    have hshift : heatTruncKernel t T (x - y) =
        ∫ r in Set.Ioc (t / 2) (T - t / 2), TauCeti.heatKernel (t / 2 + r) (x - y) := by
      rw [heatTruncKernel, ← intervalIntegral.integral_of_le htT]
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun r ↦ TauCeti.heatKernel r (x - y)) (t / 2) (a := t - t / 2) (b := T - t / 2)
      simp only [add_sub_cancel] at hcomp
      rw [show t - t / 2 = t / 2 by ring] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le htT2]
    have hck (r : ℝ) (hr : r ∈ Set.Ioc (t / 2) (T - t / 2)) :
        TauCeti.heatKernel (t / 2 + r) (x - y) =
          ∫ w : EuclideanSpace ℝ (Fin 3),
            TauCeti.heatKernel (t / 2) w * TauCeti.heatKernel r (x - w - y) := by
      have hr0 : 0 < r := ht2.trans hr.1
      have hsg := congrFun (TauCeti.heatKernel_convolution_heatKernel
        (E := EuclideanSpace ℝ (Fin 3)) ht2 hr0) (x - y)
      rw [← hsg, MeasureTheory.convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp [sub_sub, add_comm y w]
    rw [hshift]
    simp_rw [setIntegral_congr_fun measurableSet_Ioc hck]
    have hjoint : Integrable
        (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          TauCeti.heatKernel (t / 2) q.2 * TauCeti.heatKernel q.1 (x - q.2 - y))
        ((volume.restrict (Set.Ioc (t / 2) (T - t / 2))).prod volume) := by
      have hbd : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3),
          q.1 ∈ Set.Ioc (t / 2) (T - t / 2) →
            ‖TauCeti.heatKernel (t / 2) q.2 * TauCeti.heatKernel q.1 (x - q.2 - y)‖ ≤
              (4 * Real.pi * (t / 2)) ^ (-(3 : ℝ) / 2) * TauCeti.heatKernel (t / 2) q.2 := by
        intro q hq
        have h1 := (TauCeti.heatKernel_pos ht2 q.2).le
        have h2 := heatKernel_le_exp_of_mem_Ioc ht2 hq (x - q.2 - y)
        rw [Real.norm_of_nonneg (mul_nonneg h1 h2.1), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (h2.2.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
            rw [neg_div, Left.neg_nonpos_iff]
            have hT2 : 0 < T - t / 2 := ht2.trans_le htT2
            exact div_nonneg (sq_nonneg _) (by positivity))))) h1
      have hmeas : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          TauCeti.heatKernel (t / 2) q.2 * TauCeti.heatKernel q.1 (x - q.2 - y)) := by
        have hrew : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
            TauCeti.heatKernel (t / 2) q.2 * TauCeti.heatKernel q.1 (x - q.2 - y)) =
            fun q ↦ ((4 * Real.pi * (t / 2)) ^ (-(3 : ℝ) / 2) *
              Real.exp (-‖q.2‖ ^ 2 / (4 * (t / 2)))) *
              ((4 * Real.pi * q.1) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖x - q.2 - y‖ ^ 2 / (4 * q.1))) := by
          ext q; simp_rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
        rw [hrew]; fun_prop
      have hdom : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          (4 * Real.pi * (t / 2)) ^ (-(3 : ℝ) / 2) * TauCeti.heatKernel (t / 2) q.2)
          ((volume.restrict (Set.Ioc (t / 2) (T - t / 2))).prod volume) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (t / 2) (T - t / 2))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        exact ((integrable_const ((4 * Real.pi * (t / 2)) ^ (-(3 : ℝ) / 2)) :
            Integrable _ (volume.restrict (Set.Ioc (t / 2) (T - t / 2)))).mul_prod
          (TauCeti.integrable_heatKernel ht2))
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
        Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
      exact Eventually.of_forall fun q hq ↦ hbd q hq.1
    rw [integral_integral_swap hjoint]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [heatTruncKernel]
    rw [integral_const_mul]
  simp_rw [h_pt]
  let M₂ : ℝ := ((T - t / 2) - t / 2) * (4 * Real.pi * (t / 2)) ^ (-(3 : ℝ) / 2)
  have hM₂_nn : 0 ≤ M₂ := mul_nonneg (sub_nonneg.mpr htT2) (by positivity)
  have hjoint2 : Integrable
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (TauCeti.heatKernel (t / 2) q.2 *
          heatTruncKernel (t / 2) (T - t / 2) (x - q.2 - q.1)) * ψ q.1)
      (σ.prod volume) := by
    have hdom : Integrable
        (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          (M₂ * |ψ q.1|) * TauCeti.heatKernel (t / 2) q.2)
        (σ.prod volume) :=
      (hψ_int.const_mul M₂).mul_prod (TauCeti.integrable_heatKernel ht2)
    refine hdom.mono' ?_ (Eventually.of_forall fun q ↦ ?_)
    · have hm1 : Measurable fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          TauCeti.heatKernel (t / 2) q.2 := by
        have hrew : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            TauCeti.heatKernel (t / 2) q.2) =
            fun q ↦ (4 * Real.pi * (t / 2)) ^ (-(3 : ℝ) / 2) *
              Real.exp (-‖q.2‖ ^ 2 / (4 * (t / 2))) := by
          ext q; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
        rw [hrew]; fun_prop
      have hm2 : Measurable fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          heatTruncKernel (t / 2) (T - t / 2) (x - q.2 - q.1) :=
        measurable_heatTruncKernel.comp
          ((continuous_const.sub continuous_snd).sub continuous_fst).measurable
      exact ((hm1.mul hm2).aestronglyMeasurable).mul (Lp.aestronglyMeasurable ψ).comp_fst
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (TauCeti.heatKernel_pos ht2 q.2).le,
        abs_of_nonneg (heatTruncKernel_nonneg ht2 _)]
      have hk_le : heatTruncKernel (t / 2) (T - t / 2) (x - q.2 - q.1) ≤ M₂ := by
        refine (heatTruncKernel_le_exp ht2 htT2 _).trans ?_
        refine mul_le_of_le_one_right hM₂_nn (Real.exp_le_one_iff.mpr ?_)
        rw [neg_div, Left.neg_nonpos_iff]
        have hT2 : 0 < T - t / 2 := ht2.trans_le htT2
        exact div_nonneg (sq_nonneg _) (by positivity)
      have hkq : 0 ≤ TauCeti.heatKernel (t / 2) q.2 := (TauCeti.heatKernel_pos ht2 q.2).le
      calc TauCeti.heatKernel (t / 2) q.2 * heatTruncKernel (t / 2) (T - t / 2) (x - q.2 - q.1) *
            |ψ q.1|
          ≤ TauCeti.heatKernel (t / 2) q.2 * M₂ * |ψ q.1| := by gcongr
        _ = M₂ * |ψ q.1| * TauCeti.heatKernel (t / 2) q.2 := by ring
  have hrew_int :
      (∫ y, (∫ w, TauCeti.heatKernel (t / 2) w *
          heatTruncKernel (t / 2) (T - t / 2) (x - w - y)) * ψ y ∂σ) =
        ∫ y, (∫ w, (TauCeti.heatKernel (t / 2) w *
          heatTruncKernel (t / 2) (T - t / 2) (x - w - y)) * ψ y) ∂σ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_mul_const]
  rw [hrew_int, integral_integral_swap hjoint2]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [heatPotential]
  simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  rfl

/-- Smoothness (`ContDiff ℝ ∞`) of `PaperLib.LayerPotential.heatPotential` for `0 < t ≤ T`. -/
theorem contDiff_heatPotential
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ContDiff ℝ ∞ (heatPotential Ω ψ t T) := by
  rw [heatPotential_eq_heatKernel_convolution hΩ ψ ht htT]
  have ht2 : 0 < t / 2 := half_pos ht
  have htT2 : t / 2 ≤ T - t / 2 := by linarith
  obtain ⟨C, hC_pos, hC⟩ := heatPotential_bound_exp hΩ ψ ht2 htT2
  refine TauCeti.contDiff_heatKernel_convolution (M := C) ht2 (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (hC y).trans (mul_le_of_le_one_right hC_pos.le (Real.exp_le_one_iff.mpr ?_))
  rw [neg_div, Left.neg_nonpos_iff]
  have hT2 : 0 < T - t / 2 := ht2.trans_le htT2
  exact div_nonneg (sq_nonneg _) (by positivity)

/-- Global $L^2(\mathbb{R}^3)$ membership of `PaperLib.LayerPotential.heatPotential`. -/
theorem memLp_heatPotential
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    MemLp (heatPotential Ω ψ t T) 2 volume := by
  obtain ⟨C, _, hC⟩ := heatPotential_bound_exp hΩ ψ ht htT
  have hT : 0 < T := ht.trans_le htT
  have hexp_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-‖x‖ ^ 2 / (4 * T))) := by
    have hrew : (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2 / (4 * T))) =
        fun x ↦ (4 * Real.pi * T) ^ ((3 : ℝ) / 2) * TauCeti.heatKernel T x := by
      ext x
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
        ← mul_assoc, ← Real.rpow_add (by positivity)]
      norm_num
    rw [hrew]
    exact (TauCeti.integrable_heatKernel hT).const_mul _
  have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (heatPotential Ω ψ t T x) ^ 2) := by
    refine (hexp_int.const_mul (C ^ 2)).mono'
      (((contDiff_heatPotential hΩ ψ ht htT).continuous.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : (heatPotential Ω ψ t T x) ^ 2 ≤ (C * Real.exp (-‖x‖ ^ 2 / (8 * T))) ^ 2 := by
      rw [← sq_abs (heatPotential Ω ψ t T x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
    refine h1.trans_eq ?_
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2; ring
  exact (memLp_two_iff_integrable_sq
    (contDiff_heatPotential hΩ ψ ht htT).continuous.aestronglyMeasurable).mpr hsq_int

/-- Global $L^2(\mathbb{R}^3)$ membership of `gradient (heatPotential Ω ψ t T)`. -/
theorem memLp_gradient_heatPotential
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    MemLp (gradient (heatPotential Ω ψ t T)) 2 volume := by
  have ht2 : 0 < t / 2 := half_pos ht
  have htT2 : t / 2 ≤ T - t / 2 := by linarith
  have hT2 : 0 < T - t / 2 := ht2.trans_le htT2
  have hT : 0 < T := ht.trans_le htT
  have hcd := contDiff_heatPotential hΩ ψ ht htT
  have hgrad_cont : Continuous (gradient (heatPotential Ω ψ t T)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hcd.continuous_fderiv (by simp))
  let f := heatPotential Ω ψ (t / 2) (T - t / 2)
  have hf_cont : Continuous f := (contDiff_heatPotential hΩ ψ ht2 htT2).continuous
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := heatPotential_bound_exp hΩ ψ ht2 htT2
  let K₁ : ℝ := (2 * (t / 2))⁻¹ * (4 * Real.pi * (t / 2)) ^ (-(3 : ℝ) / 2) * Real.sqrt (8 * (t / 2))
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hexp_f_int : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-‖w‖ ^ 2 / (8 * (T - t / 2)))) := by
    have hrew : (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖w‖ ^ 2 / (8 * (T - t / 2)))) =
        fun w ↦ (4 * Real.pi * (2 * (T - t / 2))) ^ ((3 : ℝ) / 2) *
          TauCeti.heatKernel (2 * (T - t / 2)) w := by
      ext w
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
        ← mul_assoc, ← Real.rpow_add (by positivity)]
      norm_num
      ring
    rw [hrew]
    exact (TauCeti.integrable_heatKernel (by positivity)).const_mul _
  have hf_int : Integrable f := (hexp_f_int.const_mul C₀).mono' hf_cont.aestronglyMeasurable
    (Eventually.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hC₀ w)
  have h_conv_eq (x : EuclideanSpace ℝ (Fin 3)) :
      heatPotential Ω ψ t T x = ∫ w : EuclideanSpace ℝ (Fin 3),
        f w * TauCeti.heatKernel (t / 2) (x - w) := by
    rw [heatPotential_eq_heatKernel_convolution hΩ ψ ht htT, MeasureTheory.convolution_def]
    have hsub := integral_sub_left_eq_self
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ TauCeti.heatKernel (t / 2) (x - w) * f w) volume x
    simp only [sub_sub_cancel] at hsub
    simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    change ∫ w, TauCeti.heatKernel (t / 2) w * f (x - w) = _
    rw [hsub]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ mul_comm _ _)
  let D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun x w ↦ (f w) • fderiv ℝ (TauCeti.heatKernel (t / 2)) (x - w)
  have hD_bd (x w : EuclideanSpace ℝ (Fin 3)) : ‖D x w‖ ≤ K₁ * |f w| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm K₁]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_fderiv_heatKernel_le_exp ht2 (x - w)).trans ?_
    exact mul_le_of_le_one_right hK₁_pos.le (Real.exp_le_one_iff.mpr (by
      rw [neg_div, Left.neg_nonpos_iff]; exact div_nonneg (sq_nonneg _) (by positivity)))
  have hD_int (x : EuclideanSpace ℝ (Fin 3)) : Integrable (D x) := by
    have hm : Continuous (D x) := by
      refine hf_cont.smul ?_
      have hrew : (fun w ↦ fderiv ℝ (TauCeti.heatKernel (t / 2)) (x - w)) =
          fun w ↦ (-(2 * (t / 2))⁻¹ * TauCeti.heatKernel (t / 2) (x - w)) •
            innerSL ℝ (x - w) := by
        ext w; rw [(hasFDerivAt_heatKernel ht2 (x - w)).fderiv]
      rw [hrew]
      refine ((continuous_const.mul ((TauCeti.contDiff_heatKernel (t / 2) (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)))).smul
        ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))
    exact (hf_int.norm.const_mul K₁).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hD_bd x w)
  have hfd_eq (x : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (heatPotential Ω ψ t T) x = ∫ w, D x w := by
    have h_fn_int (z : EuclideanSpace ℝ (Fin 3)) :
        Integrable (fun w ↦ f w * TauCeti.heatKernel (t / 2) (z - w)) := by
      refine (hf_int.norm.const_mul ((4 * Real.pi * (t / 2)) ^ (-(3 : ℝ) / 2))).mono'
        ((hf_cont.mul ((TauCeti.contDiff_heatKernel (t / 2) (k := 0)).continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos ht2 _).le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
        rw [neg_div, Left.neg_nonpos_iff]; exact div_nonneg (sq_nonneg _) (by positivity)))
    rw [funext h_conv_eq]
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (Filter.univ_mem)
      (Eventually.of_forall fun z ↦ (h_fn_int z).aestronglyMeasurable)
      (h_fn_int x) (hD_int x).aestronglyMeasurable
      (Eventually.of_forall fun w z _ ↦ hD_bd z w) (hf_int.norm.const_mul K₁)
      (Eventually.of_forall fun w z _ ↦ ?_)).fderiv
    have h1 := (hasFDerivAt_heatKernel ht2 (z - w)).comp z ((hasFDerivAt_id z).sub_const w)
    have h2 := h1.const_mul (f w)
    refine h2.congr_fderiv ?_
    dsimp only [D]
    rw [(hasFDerivAt_heatKernel ht2 (z - w)).fderiv]
    ext v; simp
  have hexp16_int : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-‖w‖ ^ 2 / (16 * T))) := by
    have hrew : (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖w‖ ^ 2 / (16 * T))) =
        fun w ↦ (4 * Real.pi * (4 * T)) ^ ((3 : ℝ) / 2) * TauCeti.heatKernel (4 * T) w := by
      ext w
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
        ← mul_assoc, ← Real.rpow_add (by positivity)]
      norm_num
      ring
    rw [hrew]
    exact (TauCeti.integrable_heatKernel (by positivity)).const_mul _
  let I₀ : ℝ := ∫ w : EuclideanSpace ℝ (Fin 3), Real.exp (-‖w‖ ^ 2 / (16 * T))
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have h_pt_bound (x : EuclideanSpace ℝ (Fin 3)) :
      ‖gradient (heatPotential Ω ψ t T) x‖ ≤
        K₁ * C₀ * I₀ * Real.exp (-‖x‖ ^ 2 / (32 * T)) := by
    rw [gradient, LinearIsometryEquiv.norm_map, hfd_eq x]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt (w : EuclideanSpace ℝ (Fin 3)) :
        ‖D x w‖ ≤
          (K₁ * C₀ * Real.exp (-‖x‖ ^ 2 / (32 * T))) * Real.exp (-‖x - w‖ ^ 2 / (16 * T)) := by
      have htri : ‖x‖ ^ 2 ≤ 2 * ‖x - w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
        have h1 : ‖x‖ ≤ ‖x - w‖ + ‖w‖ := norm_le_norm_sub_add x w
        nlinarith [norm_nonneg x, norm_nonneg (x - w), norm_nonneg w,
          sq_nonneg (‖x - w‖ - ‖w‖)]
      have hle1 : Real.exp (-‖x - w‖ ^ 2 / (8 * (t / 2))) ≤
          Real.exp (-‖x - w‖ ^ 2 / (16 * T)) * Real.exp (-‖x - w‖ ^ 2 / (16 * T)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [show -‖x - w‖ ^ 2 / (16 * T) + -‖x - w‖ ^ 2 / (16 * T) =
          -(‖x - w‖ ^ 2 / (8 * T)) by ring, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have hle2 : Real.exp (-‖w‖ ^ 2 / (8 * (T - t / 2))) ≤ Real.exp (-‖w‖ ^ 2 / (16 * T)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have hle3 : Real.exp (-‖x - w‖ ^ 2 / (16 * T)) * Real.exp (-‖w‖ ^ 2 / (16 * T)) ≤
          Real.exp (-‖x‖ ^ 2 / (32 * T)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [show -‖x - w‖ ^ 2 / (16 * T) + -‖w‖ ^ 2 / (16 * T) =
          (-2 * ‖x - w‖ ^ 2 - 2 * ‖w‖ ^ 2) / (32 * T) by ring,
          show -‖x‖ ^ 2 / (32 * T) = (-‖x‖ ^ 2) / (32 * T) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [norm_smul, Real.norm_eq_abs]
      calc |f w| * ‖fderiv ℝ (TauCeti.heatKernel (t / 2)) (x - w)‖
          ≤ (C₀ * Real.exp (-‖w‖ ^ 2 / (8 * (T - t / 2)))) *
              (K₁ * Real.exp (-‖x - w‖ ^ 2 / (8 * (t / 2)))) := by
              gcongr
              · exact hC₀ w
              · exact norm_fderiv_heatKernel_le_exp ht2 (x - w)
        _ ≤ (C₀ * Real.exp (-‖w‖ ^ 2 / (16 * T))) *
              (K₁ * (Real.exp (-‖x - w‖ ^ 2 / (16 * T)) *
                Real.exp (-‖x - w‖ ^ 2 / (16 * T)))) := by gcongr
        _ = (K₁ * C₀) *
              (Real.exp (-‖x - w‖ ^ 2 / (16 * T)) * Real.exp (-‖w‖ ^ 2 / (16 * T))) *
              Real.exp (-‖x - w‖ ^ 2 / (16 * T)) := by ring
        _ ≤ (K₁ * C₀) * Real.exp (-‖x‖ ^ 2 / (32 * T)) * Real.exp (-‖x - w‖ ^ 2 / (16 * T)) := by
              gcongr
        _ = (K₁ * C₀ * Real.exp (-‖x‖ ^ 2 / (32 * T))) * Real.exp (-‖x - w‖ ^ 2 / (16 * T)) := by
              ring
    have hint_rhs : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
        (K₁ * C₀ * Real.exp (-‖x‖ ^ 2 / (32 * T))) * Real.exp (-‖x - w‖ ^ 2 / (16 * T))) :=
      (hexp16_int.comp_sub_left x).const_mul _
    calc ∫ w, ‖D x w‖
        ≤ ∫ w, (K₁ * C₀ * Real.exp (-‖x‖ ^ 2 / (32 * T))) *
            Real.exp (-‖x - w‖ ^ 2 / (16 * T)) :=
            integral_mono (hD_int x).norm hint_rhs hpt
      _ = (K₁ * C₀ * Real.exp (-‖x‖ ^ 2 / (32 * T))) * I₀ := by
            rw [integral_const_mul]
            congr 1
            exact integral_sub_left_eq_self (fun w ↦ Real.exp (-‖w‖ ^ 2 / (16 * T))) volume x
      _ = K₁ * C₀ * I₀ * Real.exp (-‖x‖ ^ 2 / (32 * T)) := by ring
  have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖gradient (heatPotential Ω ψ t T) x‖ ^ 2) := by
    refine (hexp16_int.const_mul ((K₁ * C₀ * I₀) ^ 2)).mono'
      ((hgrad_cont.norm.pow 2).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖gradient (heatPotential Ω ψ t T) x‖ ^ 2 ≤
        (K₁ * C₀ * I₀ * Real.exp (-‖x‖ ^ 2 / (32 * T))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h_pt_bound x) 2
    refine h1.trans_eq ?_
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2; ring
  exact (memLp_two_iff_integrable_sq_norm hgrad_cont.aestronglyMeasurable).mpr hsq_int

/-- Integration-by-parts pairing between `gradient (heatPotential Ω ψ t T)` and any compactly
supported $C^2$ test function `v` on $\mathbb{R}^3$. -/
theorem integral_inner_gradient_heatPotential_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv_cd : ContDiff ℝ 2 v) (hv_supp : HasCompactSupport v) :
    ∫ x, ⟪gradient (heatPotential Ω ψ t T) x, gradient v x⟫_ℝ =
      ∫ y, ((TauCeti.heatKernel t ⋆ v) y - (TauCeti.heatKernel T ⋆ v) y) * ψ y
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  let w := heatPotential Ω ψ t T
  have hw_cd : ContDiff ℝ ∞ w := contDiff_heatPotential hΩ ψ ht htT
  have hΔv_supp : HasCompactSupport (Laplacian.laplacian v) := hv_supp.laplacian
  have hΔv_cont : Continuous (Laplacian.laplacian v) :=
    (hv_cd.laplacian (by simp : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
  have hK_cpt : IsCompact (tsupport v ∪ tsupport (Laplacian.laplacian v)) :=
    hv_supp.isCompact.union hΔv_supp.isCompact
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_sub : tsupport v ∪ tsupport (Laplacian.laplacian v) ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ χ x * w x
  have hu_cd : ContDiff ℝ 1 u := (χ.contDiff.mul hw_cd).of_le (by simp)
  have hu_supp : HasCompactSupport u := χ.hasCompactSupport.mul_right
  have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    hv_cd hu_cd hu_supp
  have hL : (∫ x, ⟪gradient w x, gradient v x⟫_ℝ) = ∫ x, ⟪gradient v x, gradient u x⟫_ℝ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
    · have hnhds : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 1) ∈ nhds x :=
        closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith)))
      have heq_uw : u =ᶠ[nhds x] w := by
        filter_upwards [hnhds] with z hz
        simp [u, χ.one_of_mem_closedBall hz]
      have hg_eq : gradient u x = gradient w x := by
        simp [gradient, heq_uw.fderiv_eq]
      dsimp only; rw [hg_eq, real_inner_comm]
    · have hxv : x ∉ tsupport v := fun h ↦ hx (hK_sub (Or.inl h))
      have hv0 : v =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxv
      have hgv : gradient v x = 0 := by
        simp [gradient, hv0.fderiv_eq]
      simp [hgv]
  have hR_eq : (∫ x, u x * Laplacian.laplacian v x) = ∫ x, w x * Laplacian.laplacian v x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
    · have hx1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 1) :=
        mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans (by linarith))
      simp [u, χ.one_of_mem_closedBall hx1]
    · have hxΔ : x ∉ tsupport (Laplacian.laplacian v) := fun h ↦ hx (hK_sub (Or.inr h))
      simp [image_eq_zero_of_notMem_tsupport hxΔ]
  rw [hL, hibp, hR_eq]
  obtain ⟨MΔ, hMΔ⟩ := hΔv_supp.exists_bound_of_continuous hΔv_cont
  have hMΔ_nn : 0 ≤ MΔ := (norm_nonneg _).trans (hMΔ 0)
  have hΔv_int : Integrable (Laplacian.laplacian v) :=
    hΔv_cont.integrable_of_hasCompactSupport hΔv_supp
  let μs : Measure ℝ := volume.restrict (Set.Ioc t T)
  have : IsFiniteMeasure μs := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let M_ker : ℝ := (4 * Real.pi * t) ^ (-(3 : ℝ) / 2)
  have hFubini1 : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (heatTruncKernel t T (p.1 - p.2) * ψ p.2) * Laplacian.laplacian v p.1)
      (volume.prod σ) := by
    let T_len : ℝ := max (T - t) 0
    have hker_le (z : EuclideanSpace ℝ (Fin 3)) : heatTruncKernel t T z ≤ T_len * M_ker := by
      by_cases hle : t ≤ T
      · refine (heatTruncKernel_le_exp ht hle z).trans ?_
        have hT_pos : 0 < T := ht.trans_le hle
        calc (T - t) * M_ker * Real.exp (-‖z‖ ^ 2 / (4 * T))
            ≤ (T - t) * M_ker * 1 := by
              gcongr
              exact Real.exp_le_one_iff.mpr (by rw [neg_div, Left.neg_nonpos_iff]; positivity)
          _ ≤ T_len * M_ker := by
              rw [mul_one]; gcongr; exact le_max_left _ _
      · have h0 : heatTruncKernel t T z = 0 := by
          rw [heatTruncKernel, Set.Ioc_eq_empty_of_le (not_le.mp hle).le, setIntegral_empty]
        rw [h0]; positivity
    refine ((hΔv_int.norm.const_mul (T_len * M_ker)).mul_prod hψ_int).mono' ?_
      (Eventually.of_forall fun p ↦ ?_)
    · have hm_ker : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          heatTruncKernel t T (p.1 - p.2)) :=
        measurable_heatTruncKernel.comp (continuous_fst.sub continuous_snd).measurable
      exact ((hm_ker.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ).comp_snd).mul
        hΔv_cont.aestronglyMeasurable.comp_fst)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _),
        ← Real.norm_eq_abs (Laplacian.laplacian v p.1)]
      calc heatTruncKernel t T (p.1 - p.2) * |ψ p.2| * |Laplacian.laplacian v p.1|
          ≤ (T_len * M_ker) * |ψ p.2| * ‖Laplacian.laplacian v p.1‖ := by
              gcongr
              · exact hker_le _
              · exact (Real.norm_eq_abs _).symm.le
        _ = (T_len * M_ker * ‖Laplacian.laplacian v p.1‖) * |ψ p.2| := by ring
  have hFubini2 (y : EuclideanSpace ℝ (Fin 3)) : Integrable
      (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        TauCeti.heatKernel q.2 (q.1 - y) * Laplacian.laplacian v q.1)
      (volume.prod μs) := by
    refine ((hΔv_int.norm.const_mul M_ker).mul_prod (integrable_const (1 : ℝ))).mono' ?_ ?_
    · have hm : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          TauCeti.heatKernel q.2 (q.1 - y)) := by
        have hrew : (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ TauCeti.heatKernel q.2 (q.1 - y)) =
            fun q ↦ (4 * Real.pi * q.2) ^ (-(3 : ℝ) / 2) *
              Real.exp (-‖q.1 - y‖ ^ 2 / (4 * q.2)) := by
          ext q; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
        rw [hrew]; fun_prop
      exact hm.aestronglyMeasurable.mul hΔv_cont.aestronglyMeasurable.comp_fst
    · rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
        Measure.prod_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)]
      refine Eventually.of_forall fun q hq ↦ ?_
      have hq_mem : q.2 ∈ Set.Ioc t T := hq.2
      have hhk := heatKernel_le_exp_of_mem_Ioc ht hq_mem (q.1 - y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hhk.1,
        ← Real.norm_eq_abs (Laplacian.laplacian v q.1)]
      have hT_pos : 0 < T := (ht.trans hq_mem.1).trans_le hq_mem.2
      calc TauCeti.heatKernel q.2 (q.1 - y) * |Laplacian.laplacian v q.1|
          ≤ M_ker * Real.exp (-‖q.1 - y‖ ^ 2 / (4 * T)) * ‖Laplacian.laplacian v q.1‖ := by
              gcongr
              · exact hhk.2
              · exact (Real.norm_eq_abs _).symm.le
        _ ≤ M_ker * 1 * ‖Laplacian.laplacian v q.1‖ := by
            gcongr
            exact Real.exp_le_one_iff.mpr (by rw [neg_div, Left.neg_nonpos_iff]; positivity)
        _ = M_ker * ‖Laplacian.laplacian v q.1‖ * (1 : ℝ) := by ring
  have hswap1 :
      (∫ x, w x * Laplacian.laplacian v x) =
        ∫ y, (∫ x, heatTruncKernel t T (x - y) * Laplacian.laplacian v x) * ψ y ∂σ := by
    have hcongr1 : (∫ x, w x * Laplacian.laplacian v x) =
        ∫ x, ∫ y, (heatTruncKernel t T (x - y) * ψ y) * Laplacian.laplacian v x ∂σ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [w, heatPotential]
      rw [← integral_mul_const]
    rw [hcongr1, integral_integral_swap hFubini1]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hcongr2 : (∫ x, (heatTruncKernel t T (x - y) * ψ y) * Laplacian.laplacian v x) =
        ∫ x, (heatTruncKernel t T (x - y) * Laplacian.laplacian v x) * ψ y :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
    dsimp only
    rw [hcongr2, integral_mul_const]
  rw [hswap1, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hinner : (∫ x, heatTruncKernel t T (x - y) * Laplacian.laplacian v x) =
      (TauCeti.heatKernel T ⋆ v) y - (TauCeti.heatKernel t ⋆ v) y := by
    have hcongr3 : (∫ x, heatTruncKernel t T (x - y) * Laplacian.laplacian v x) =
        ∫ x, ∫ s, TauCeti.heatKernel s (x - y) * Laplacian.laplacian v x ∂μs := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [heatTruncKernel]
      rw [← integral_mul_const]
    rw [hcongr3, integral_integral_swap (hFubini2 y)]
    have hconv_s (s : ℝ) : (∫ x, TauCeti.heatKernel s (x - y) * Laplacian.laplacian v x) =
        (TauCeti.heatKernel s ⋆ Laplacian.laplacian v) y := by
      rw [MeasureTheory.convolution_def]
      have hsub := integral_sub_left_eq_self
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          TauCeti.heatKernel s (y - x) * Laplacian.laplacian v x) volume y
      simp only [sub_sub_cancel] at hsub
      simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hcongr_yx : (∫ x, TauCeti.heatKernel s (x - y) * Laplacian.laplacian v x) =
          ∫ x, TauCeti.heatKernel s (y - x) * Laplacian.laplacian v x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [← neg_sub x y, TauCeti.heatKernel_neg])
      rw [hcongr_yx, ← hsub]
    simp_rw [hconv_s]
    have hint_conv (b : ℝ) (hb : 0 ≤ b) : IntervalIntegrable
        (fun s ↦ (TauCeti.heatKernel s ⋆ Laplacian.laplacian v) y) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 b)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := MΔ)).mono' ?_ ?_
      · have hsm_joint : Measurable (Function.uncurry fun (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
            TauCeti.heatKernel s x * Laplacian.laplacian v (y - x)) := by
          have hrew : (Function.uncurry fun (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
              TauCeti.heatKernel s x * Laplacian.laplacian v (y - x)) =
              fun p ↦ (4 * Real.pi * p.1) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) * Laplacian.laplacian v (y - p.2) := by
            ext p
            simp only [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]; rfl
          rw [hrew]
          exact (by fun_prop : Measurable _).mul
            (hΔv_cont.measurable.comp (measurable_const.sub measurable_snd))
        have hconv_eq : (fun s : ℝ ↦ (TauCeti.heatKernel s ⋆ Laplacian.laplacian v) y) =
            fun s ↦ ∫ x, Function.uncurry (fun (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
              TauCeti.heatKernel s x * Laplacian.laplacian v (y - x)) (s, x) := by
          ext s; rw [MeasureTheory.convolution_def]
          simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rfl
        rw [hconv_eq]
        exact (hsm_joint.stronglyMeasurable.integral_prod_right').aestronglyMeasurable.restrict
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs ↦ ?_
        have hs_pos : 0 < s := hs.1
        rw [MeasureTheory.convolution_def]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ x, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.heatKernel s x)
                (Laplacian.laplacian v (y - x))‖
            = ∫ x, TauCeti.heatKernel s x * ‖Laplacian.laplacian v (y - x)‖ := by
                refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
                simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
                  abs_of_nonneg (TauCeti.heatKernel_pos hs_pos x).le]
          _ ≤ ∫ x, TauCeti.heatKernel s x * MΔ := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦
                  mul_nonneg (TauCeti.heatKernel_pos hs_pos x).le (norm_nonneg _))
                  ((TauCeti.integrable_heatKernel hs_pos).mul_const MΔ)
                  (Eventually.of_forall fun x ↦ mul_le_mul_of_nonneg_left (hMΔ _)
                    (TauCeti.heatKernel_pos hs_pos x).le)
          _ = MΔ := by
                rw [integral_mul_const, TauCeti.integral_heatKernel hs_pos, one_mul]
    rw [← intervalIntegral.integral_of_le htT,
      ← intervalIntegral.integral_interval_sub_left (hint_conv T (ht.le.trans htT))
        (hint_conv t ht.le),
      ← TauCeti.heatKernel_convolution_sub_eq_integral hv_cd hv_supp (ht.trans_le htT) y,
      ← TauCeti.heatKernel_convolution_sub_eq_integral hv_cd hv_supp ht y]
    ring
  dsimp only
  rw [hinner]
  ring


/-- Pointwise upper bound on `|heatPotential Ω ψ t T x|` outside `frontier Ω` by
`-singleLayerPotential3D Ω |ψ| x`, uniform in `0 < t ≤ T`. -/
theorem heatPotential_abs_le_neg_singleLayerPotential3D_abs
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ frontier Ω) :
    |heatPotential Ω ψ t T x| ≤
      -LayerPotential.singleLayerPotential3D Ω (fun y ↦ |ψ y|) x := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  have hr_le : ∀ y ∈ frontier Ω, r ≤ ‖x - y‖ := fun y hy ↦ by
    have hnot : y ∉ ball x r := fun h ↦ hr_ball h hy
    simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hnot
  have hmeas_g : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
      -LayerPotential.laplaceGreen3D (x - y) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ -LayerPotential.laplaceGreen3D (x - y)) =
        fun y ↦ (4 * Real.pi * ‖x - y‖)⁻¹ := by
      ext y; rw [LayerPotential.laplaceGreen3D_eq, neg_neg]
    rw [heq]; fun_prop
  have hdom_bd : ∀ y ∈ frontier Ω,
      ‖-LayerPotential.laplaceGreen3D (x - y) * |ψ y|‖ ≤ (4 * Real.pi * r)⁻¹ * |ψ y| := by
    intro y hy
    have hz : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
    have hpos : 0 < -LayerPotential.laplaceGreen3D (x - y) :=
      neg_pos.mpr (LayerPotential.laplaceGreen3D_neg_of_ne_zero hz)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos.le, abs_abs, LayerPotential.laplaceGreen3D_eq,
      neg_neg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hr_le y hy) (by positivity))
  have hint_dom : Integrable (fun y ↦ -LayerPotential.laplaceGreen3D (x - y) * |ψ y|) σ :=
    (hψ_int.const_mul (4 * Real.pi * r)⁻¹).mono'
      (hmeas_g.aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)))
      (ae_of_forall_frontier hdom_bd)
  have hint_w : Integrable (fun y ↦ heatTruncKernel t T (x - y) * ψ y) σ := by
    refine hint_dom.mono' (((measurable_heatTruncKernel.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable ψ)) (ae_of_forall_frontier fun y hy ↦ ?_)
    have hz : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
    have hpos : 0 < -LayerPotential.laplaceGreen3D (x - y) :=
      neg_pos.mpr (LayerPotential.laplaceGreen3D_neg_of_ne_zero hz)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
    exact mul_le_mul_of_nonneg_right (heatTruncKernel_le_neg_laplaceGreen3D ht hz) (abs_nonneg _)
  calc |heatPotential Ω ψ t T x|
      ≤ ∫ y, ‖heatTruncKernel t T (x - y) * ψ y‖ ∂σ := by
          rw [heatPotential, ← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, -LayerPotential.laplaceGreen3D (x - y) * |ψ y| ∂σ := by
          refine integral_mono_ae hint_w.norm hint_dom (ae_of_forall_frontier fun y hy ↦ ?_)
          have hz : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
          exact mul_le_mul_of_nonneg_right (heatTruncKernel_le_neg_laplaceGreen3D ht hz)
            (abs_nonneg _)
    _ = -LayerPotential.singleLayerPotential3D Ω (fun y ↦ |ψ y|) x := by
          rw [LayerPotential.singleLayerPotential3D_def, ← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; ring

/-- Pointwise convergence `heatPotential Ω ψ (1 / (n + 1)) (n + 1) x →
-singleLayerPotential3D Ω ψ x`
at every point `x ∉ frontier Ω`. -/
theorem tendsto_heatPotential_compl_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ frontier Ω) :
    Tendsto (fun n : ℕ ↦
      heatPotential Ω ψ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) x)
      atTop (𝓝 (-LayerPotential.singleLayerPotential3D Ω ψ x)) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  have hr_le : ∀ y ∈ frontier Ω, r ≤ ‖x - y‖ := fun y hy ↦ by
    have hnot : y ∉ ball x r := fun h ↦ hr_ball h hy
    simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hnot
  have hker_tendsto : ∀ y ∈ frontier Ω,
      Tendsto (fun n : ℕ ↦ heatTruncKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (x - y))
        atTop (𝓝 (-LayerPotential.laplaceGreen3D (x - y))) := fun y hy ↦ by
    have hz : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
    have hint_val := LayerPotential.integral_Ioi_heatKernel_fin_three hz
    have hpos : 0 < -LayerPotential.laplaceGreen3D (x - y) :=
      neg_pos.mpr (LayerPotential.laplaceGreen3D_neg_of_ne_zero hz)
    have hint_oi : IntegrableOn (fun s ↦ TauCeti.heatKernel s (x - y)) (Set.Ioi 0) volume :=
      Integrable.of_integral_ne_zero (hint_val ▸ hpos.ne')
    rw [← hint_val]
    have heq_ind (n : ℕ) :
        heatTruncKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (x - y) =
          ∫ s in Set.Ioi (0 : ℝ),
            (Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
              (fun s ↦ TauCeti.heatKernel s (x - y)) s := by
      rw [heatTruncKernel, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioi,
        Set.indicator_indicator, Set.inter_eq_self_of_subset_right (fun s (hs : s ∈ Set.Ioc _ _) ↦
          (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).trans hs.1)]
    simp_rw [heq_ind]
    have hm_s : Measurable fun s : ℝ ↦ TauCeti.heatKernel s (x - y) := by
      have hrew : (fun s : ℝ ↦ TauCeti.heatKernel s (x - y)) =
          fun s ↦ (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * s)) := by
        ext s; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
      rw [hrew]; fun_prop
    refine tendsto_integral_of_dominated_convergence (fun s ↦ TauCeti.heatKernel s (x - y))
      (fun n ↦ (hm_s.aestronglyMeasurable.indicator measurableSet_Ioc).restrict)
      hint_oi ?_ ?_
    · intro n
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s hs ↦ ?_
      have hnonneg : 0 ≤ TauCeti.heatKernel s (x - y) := (TauCeti.heatKernel_pos hs _).le
      by_cases hmem : s ∈ Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
      · rw [indicator_of_mem hmem, Real.norm_of_nonneg hnonneg]
      · rw [indicator_of_notMem hmem, norm_zero]; exact hnonneg
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs_pos : 0 < s := hs
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hs_pos
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt s
      refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
      rw [indicator_of_mem]
      constructor
      · have hN₁le : (N₁ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left N₁ N₂) hn) 1
        exact (one_div_le_one_div_of_le (by positivity) hN₁le).trans_lt hN₁
      · exact hN₂.le.trans (by
          have : (N₂ : ℝ) ≤ (n : ℝ) + 1 := by
            have := le_trans (le_max_right N₁ N₂) hn
            exact_mod_cast this.trans (Nat.le_succ n)
          exact this)
  have heq_neg : -LayerPotential.singleLayerPotential3D Ω ψ x =
      ∫ y, (-LayerPotential.laplaceGreen3D (x - y)) * ψ y ∂σ := by
    rw [LayerPotential.singleLayerPotential3D_def, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only; ring
  rw [heq_neg]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ (4 * Real.pi * r)⁻¹ * |ψ y|)
    (fun n ↦ ((measurable_heatTruncKernel.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ)))
    (hψ_int.const_mul _) (fun n ↦ ae_of_forall_frontier fun y hy ↦ ?_)
    (ae_of_forall_frontier fun y hy ↦ ?_)
  · have ht : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    have hz : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
    refine mul_le_mul_of_nonneg_right ((heatTruncKernel_le_neg_laplaceGreen3D ht hz).trans ?_)
      (abs_nonneg _)
    rw [LayerPotential.laplaceGreen3D_eq, neg_neg]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hr_le y hy) (by positivity))
  · exact (hker_tendsto y hy).mul_const (ψ y)


end PaperLib.LayerPotential

end
