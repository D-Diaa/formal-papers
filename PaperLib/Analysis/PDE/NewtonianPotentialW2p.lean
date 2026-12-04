/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.FourierMultiplier
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Hessian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# `C¹` and `W^{2,p}` regularity of the Newtonian potential

For `d ≥ 3` and `ρ : ℝ^d → ℝ`, the Newtonian potential is `u(s) = ∫ x, G_d(s - x) ρ(x) dx`, where
`G_d = TauCeti.newtonianKernel d`. Under standard Lean axioms, for `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)` we
prove `u ∈ C¹(ℝ^d)` with derivative obtained under the integral sign; for bounded compactly
supported `ρ` and `1 < p < ∞`, each `D u(·) w` lies in `W^{1,p}` on any bounded open set (and
ball) with weak Hessian given by iterated Riesz transforms, and `-Δu = ρ` almost everywhere.

## Main results

* `PaperLib.PDE.integrable_newtonianKernel_sub_mul`,
  `PaperLib.PDE.integrable_smul_fderiv_newtonianKernel_sub`: integrability of `G_d * ρ`, `ρ • DG_d`.
* `PaperLib.PDE.hasFDerivAt_newtonianKernel_integral`,
  `PaperLib.PDE.fderiv_newtonianKernel_integral_apply`,
  `PaperLib.PDE.continuous_fderiv_newtonianKernel_integral`: `C¹` regularity of `u`.
* `PaperLib.PDE.hasWeakFDerivOn_fderiv_newtonianKernel_integral`,
  `PaperLib.PDE.exists_w1p_fderiv_newtonianKernel_integral`,
  `PaperLib.PDE.ae_sum_rieszTransform_re_eq_neg`,
  `PaperLib.PDE.exists_w1p_fderiv_orthonormalBasis_newtonianKernel_integral`,
  `PaperLib.PDE.exists_w1p_fderiv_basis_newtonianKernel_integral`: `W^{1,p}` regularity of `Du`
  and `-Δu = ρ` almost everywhere.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 4.1 (Lemma 4.1) and Section 9.4.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III, §1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.1.
-/

public section

noncomputable section

namespace PaperLib.PDE

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open Topology
open scoped Convolution Distributions ENNReal NNReal RealInnerProductSpace

private lemma nontrivial_euclidean_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma nonneg_of_ae_abs_le {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : ∀ᵐ x, |ρ x| ≤ M) : 0 ≤ M := by
  have := nontrivial_euclidean_of_three_le hd
  obtain ⟨_, hx⟩ := hM.exists; exact (abs_nonneg _).trans hx

private lemma inv_sub_two_unitBall_nonneg {d : ℕ} (hd : 3 ≤ d) :
    0 ≤ ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ := by
  have : (0 : ℝ) < (d : ℝ) - 2 := sub_pos.2 (by exact_mod_cast (by omega : 2 < d))
  have := TauCeti.volume_real_unitBall_pos d; positivity

private lemma aestronglyMeasurable_newtonianKernel_sub_mul {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : AEStronglyMeasurable ρ volume)
    (y : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun x ↦ TauCeti.newtonianKernel d (y - x) * ρ x) volume :=
  ((by rw [show TauCeti.newtonianKernel d = fun x : EuclideanSpace ℝ (Fin d) ↦
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        ‖x‖ ^ (2 - (d : ℝ)) from funext (TauCeti.newtonianKernel_def d)]; fun_prop :
    Measurable (TauCeti.newtonianKernel d)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hρ

private lemma aestronglyMeasurable_smul_fderiv_newtonianKernel_sub {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : AEStronglyMeasurable ρ volume)
    (y : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun x ↦ ρ x • fderiv ℝ (TauCeti.newtonianKernel d) (y - x)) volume :=
  hρ.smul ((measurable_fderiv ℝ (TauCeti.newtonianKernel d)).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable

private lemma norm_newtonianKernel_le_const_mul {d : ℕ} (hd : 3 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖TauCeti.newtonianKernel d x‖ ≤
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        ‖x‖ ^ (2 - (d : ℝ)) := by
  rw [TauCeti.newtonianKernel_def, Real.norm_of_nonneg
    (mul_nonneg (inv_sub_two_unitBall_nonneg hd) (Real.rpow_nonneg (norm_nonneg x) _))]

private lemma integrableOn_and_norm_setIntegral_le_of_norm_ae_le_rpow {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : AEStronglyMeasurable f volume) {B : Set (EuclideanSpace ℝ (Fin d))}
    (y : EuclideanSpace ℝ (Fin d)) {R C α : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hα : -(d : ℝ) < α)
    (hsub : B ⊆ ball y R) (hpt : ∀ᵐ x ∂volume.restrict B, ‖f x‖ ≤ C * ‖y - x‖ ^ α) :
    IntegrableOn f B volume ∧ ‖∫ x in B, f x‖ ≤
      C * (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        R ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
  have hrpow : IntegrableOn (fun x ↦ C * ‖y - x‖ ^ α) (ball y R) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (E := EuclideanSpace ℝ (Fin d)) (mu := volume)
      (by rw [finrank_euclideanSpace_fin]; exact hα) y).const_mul C
  have hi : IntegrableOn f B volume := (hrpow.mono_set hsub).mono' hf.restrict hpt
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm
    (hrpow.mono_set hsub) hpt).trans ((setIntegral_mono_set hrpow
      (ae_of_all _ fun _ ↦ mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
      hsub.eventuallySubset).trans_eq ?_))⟩
  rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball
    (by rw [finrank_euclideanSpace_fin]; exact hα) hR y, finrank_euclideanSpace_fin]; ring

private lemma integrableOn_and_norm_setIntegral_newtonianKernel_mul_le {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    {M : ℝ} (hM : ∀ᵐ x, |ρ x| ≤ M) {B : Set (EuclideanSpace ℝ (Fin d))}
    (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) (hsub : B ⊆ ball y R) :
    IntegrableOn (fun x ↦ TauCeti.newtonianKernel d (y - x) * ρ x) B volume ∧
      ‖∫ x in B, TauCeti.newtonianKernel d (y - x) * ρ x‖ ≤
        ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          M * (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ 2 / 2 := by
  have hM0 := nonneg_of_ae_abs_le hd hM
  set C₀ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have hC₀ := inv_sub_two_unitBall_nonneg hd
  have hpt : ∀ᵐ x ∂volume.restrict B,
      ‖TauCeti.newtonianKernel d (y - x) * ρ x‖ ≤ (C₀ * M) * ‖y - x‖ ^ (2 - (d : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hM] with x hx
    rw [norm_mul, Real.norm_eq_abs, show (C₀ * M) * ‖y - x‖ ^ (2 - (d : ℝ)) =
      (C₀ * ‖y - x‖ ^ (2 - (d : ℝ))) * M by ring]
    exact mul_le_mul (norm_newtonianKernel_le_const_mul hd _) hx (abs_nonneg _) (by positivity)
  have hres := integrableOn_and_norm_setIntegral_le_of_norm_ae_le_rpow
    (aestronglyMeasurable_newtonianKernel_sub_mul hρ_meas y) y hR (mul_nonneg hC₀ hM0)
    (by linarith) hsub hpt
  exact ⟨hres.1, hres.2.trans_eq (by rw [show (d : ℝ) + (2 - (d : ℝ)) = 2 by ring, Real.rpow_two])⟩

private lemma integrableOn_and_norm_setIntegral_smul_fderiv_newtonianKernel_le {d : ℕ}
    (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    {M : ℝ} (hM : ∀ᵐ x, |ρ x| ≤ M) {B : Set (EuclideanSpace ℝ (Fin d))}
    (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) (hsub : B ⊆ ball y R) :
    IntegrableOn (fun x ↦ ρ x • fderiv ℝ (TauCeti.newtonianKernel d) (y - x)) B volume ∧
      ‖∫ x in B, ρ x • fderiv ℝ (TauCeti.newtonianKernel d) (y - x)‖ ≤
        ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          M * (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R := by
  have hd2 : d ≠ 2 := by omega
  have hM0 := nonneg_of_ae_abs_le hd hM
  have hω := TauCeti.volume_real_unitBall_pos d
  set C₁ := ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have hpt : ∀ᵐ x ∂volume.restrict B,
      ‖ρ x • fderiv ℝ (TauCeti.newtonianKernel d) (y - x)‖ ≤
        (M * C₁) * ‖y - x‖ ^ (1 - (d : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hM] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne (y - x) 0 with h0 | hne
    · rw [h0, TauCeti.fderiv_newtonianKernel_zero, norm_zero, mul_zero]; positivity
    · rw [TauCeti.norm_fderiv_newtonianKernel d hd2 hne,
        show (M * C₁) * ‖y - x‖ ^ (1 - (d : ℝ)) = M * (C₁ * ‖y - x‖ ^ (1 - (d : ℝ))) by ring]
      gcongr
  have hres := integrableOn_and_norm_setIntegral_le_of_norm_ae_le_rpow
    (aestronglyMeasurable_smul_fderiv_newtonianKernel_sub hρ_meas y) y hR
    (mul_nonneg hM0 (by positivity)) (by linarith) hsub hpt
  exact ⟨hres.1, hres.2.trans_eq
    (by rw [show (d : ℝ) + (1 - (d : ℝ)) = 1 by ring, Real.rpow_one]; ring)⟩

/-- For `d ≥ 3` and `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)`, `x ↦ G_d(s - x) ρ(x)` is integrable on `ℝ^d`. -/
@[fun_prop]
theorem integrable_newtonianKernel_sub_mul {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_int : Integrable ρ volume) (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M)
    (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ TauCeti.newtonianKernel d (s - x) * ρ x) volume := by
  obtain ⟨M, hM⟩ := hρ_bdd
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set C₀ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have hC₀ := inv_sub_two_unitBall_nonneg hd
  rw [← integrableOn_univ, ← union_compl_self (ball s 1)]
  refine (integrableOn_and_norm_setIntegral_newtonianKernel_mul_le hd hρ_meas hM s zero_le_one
    Subset.rfl).1.union ((hρ_int.norm.const_mul C₀).integrableOn.mono'
      (aestronglyMeasurable_newtonianKernel_sub_mul hρ_meas s).restrict ?_)
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
  have hx1 : 1 ≤ ‖s - x‖ := not_lt.1 (by simpa [dist_comm, dist_eq_norm] using hx)
  have hpow := (Real.rpow_le_rpow_of_nonpos zero_lt_one hx1
    (by linarith : 2 - (d : ℝ) ≤ 0)).trans_eq (Real.one_rpow _)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((norm_newtonianKernel_le_const_mul hd (s - x)).trans
    ((mul_le_mul_of_nonneg_left hpow hC₀).trans_eq (mul_one C₀))) (abs_nonneg _)

/-- For `d ≥ 3` and `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)`, `x ↦ ρ(x) • DG_d(s - x)` is Bochner integrable
on `ℝ^d`. -/
@[fun_prop]
theorem integrable_smul_fderiv_newtonianKernel_sub {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_int : Integrable ρ volume) (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M)
    (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ρ x • fderiv ℝ (TauCeti.newtonianKernel d) (s - x)) volume := by
  obtain ⟨M, hM⟩ := hρ_bdd
  have hd2 : d ≠ 2 := by omega
  set C₁ := ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  rw [← integrableOn_univ, ← union_compl_self (ball s 1)]
  refine (integrableOn_and_norm_setIntegral_smul_fderiv_newtonianKernel_le hd hρ_meas hM s
    zero_le_one Subset.rfl).1.union ((hρ_int.norm.const_mul C₁).integrableOn.mono'
      (aestronglyMeasurable_smul_fderiv_newtonianKernel_sub hρ_meas s).restrict ?_)
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
  have hx1 : 1 ≤ ‖s - x‖ := not_lt.1 (by simpa [dist_comm, dist_eq_norm] using hx)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((TauCeti.norm_fderiv_newtonianKernel_le d hd2 zero_lt_one
    hx1).trans_eq (by simp [C₁, mul_comm])) (abs_nonneg _)

private lemma norm_setIntegral_le_mul_integral_norm {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → F} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f s volume) (hρ : Integrable ρ volume) {K : ℝ} (hK : 0 ≤ K)
    (hpt : ∀ᵐ x ∂volume.restrict s, ‖f x‖ ≤ K * |ρ x|) :
    ‖∫ x in s, f x‖ ≤ K * ∫ x, ‖ρ x‖ :=
  (norm_integral_le_integral_norm _).trans ((integral_mono_ae hf.norm
    (hρ.norm.const_mul K).integrableOn (by
      filter_upwards [hpt] with x hx; simpa only [Real.norm_eq_abs] using hx)).trans
    ((setIntegral_le_integral (hρ.norm.const_mul K)
      (.of_forall fun _ ↦ mul_nonneg hK (norm_nonneg _))).trans_eq (integral_const_mul _ _)))

private lemma norm_fderiv_newtonianKernel_sub_fderiv_le {d : ℕ} (hd : 3 ≤ d)
    {z h : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (hh : ‖h‖ ≤ ‖z‖ / 2) :
    ‖fderiv ℝ (TauCeti.newtonianKernel d) (z + h) -
        fderiv ℝ (TauCeti.newtonianKernel d) z‖ ≤
      ((d : ℝ) + 1) * ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (‖z‖ / 2) ^ (-(d : ℝ)) * ‖h‖ := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set G := TauCeti.newtonianKernel d
  set C₂ := ((d : ℝ) + 1) * ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have hC₂ : 0 ≤ C₂ := by have := TauCeti.volume_real_unitBall_pos d; positivity
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hdiff : ∀ y ∈ closedBall z ‖h‖,
      HasFDerivWithinAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) y) (closedBall z ‖h‖) y ∧
        ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ C₂ * (‖z‖ / 2) ^ (-(d : ℝ)) := fun y hy ↦ by
    have hyz : ‖y - z‖ ≤ ‖h‖ := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hy_norm : ‖z‖ / 2 ≤ ‖y‖ := by linarith [norm_sub_norm_le z y, norm_sub_rev z y]
    refine ⟨((TauCeti.contDiffAt_newtonianKernel d (norm_pos_iff.1 (by linarith))).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt.hasFDerivWithinAt, ?_⟩
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two G y,
      LinearIsometryEquiv.norm_map]
    exact (TauCeti.norm_iteratedFDeriv_two_newtonianKernel_le y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hy_norm (by linarith)) hC₂)
  simpa only [add_sub_cancel_left] using
    (convex_closedBall z ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hdiff y hy).1) (fun y hy ↦ (hdiff y hy).2) (mem_closedBall_self (norm_nonneg h))
      (show z + h ∈ closedBall z ‖h‖ by simp [mem_closedBall, dist_eq_norm])

private lemma norm_newtonianKernel_sub_sub_fderiv_le {d : ℕ} (hd : 3 ≤ d)
    {z h : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (hh : ‖h‖ ≤ ‖z‖ / 2) :
    ‖TauCeti.newtonianKernel d (z + h) - TauCeti.newtonianKernel d z -
        fderiv ℝ (TauCeti.newtonianKernel d) z h‖ ≤
      ((d : ℝ) + 1) * ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (‖z‖ / 2) ^ (-(d : ℝ)) * ‖h‖ ^ 2 := by
  set G := TauCeti.newtonianKernel d
  set K := ((d : ℝ) + 1) * ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
    (‖z‖ / 2) ^ (-(d : ℝ))
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hK : 0 ≤ K := by have := TauCeti.volume_real_unitBall_pos d; positivity
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ G y - fderiv ℝ G z y
  have hdiff : ∀ y ∈ closedBall z ‖h‖,
      HasFDerivWithinAt φ (fderiv ℝ G y - fderiv ℝ G z) (closedBall z ‖h‖) y ∧
        ‖fderiv ℝ G y - fderiv ℝ G z‖ ≤ K * ‖h‖ := fun y hy ↦ by
    have hyz : ‖y - z‖ ≤ ‖h‖ := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hy_norm : ‖z‖ / 2 ≤ ‖y‖ := by linarith [norm_sub_norm_le z y, norm_sub_rev z y]
    refine ⟨(((TauCeti.contDiffAt_newtonianKernel d (norm_pos_iff.1 (by linarith))).differentiableAt
      (by norm_num)).hasFDerivAt.sub (fderiv ℝ G z).hasFDerivAt).hasFDerivWithinAt, ?_⟩
    rw [show y = z + (y - z) by abel]
    exact (norm_fderiv_newtonianKernel_sub_fderiv_le hd hz (hyz.trans hh)).trans
      (mul_le_mul_of_nonneg_left hyz hK)
  rw [← show φ (z + h) - φ z = G (z + h) - G z - fderiv ℝ G z h by simp only [φ, map_add]; ring]
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using
    (convex_closedBall z ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hdiff y hy).1) (fun y hy ↦ (hdiff y hy).2) (mem_closedBall_self (norm_nonneg h))
      (show z + h ∈ closedBall z ‖h‖ by simp [mem_closedBall, dist_eq_norm])

private lemma exists_newtonianKernel_integral_diff_norm_le {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_int : Integrable ρ volume) {M : ℝ} (hM : ∀ᵐ x, |ρ x| ≤ M)
    (s : EuclideanSpace ℝ (Fin d)) :
    ∃ A₁ A₂ A₃ A₄ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧ 0 ≤ A₄ ∧
      ∀ h : EuclideanSpace ℝ (Fin d), 0 < ‖h‖ → ‖h‖ ≤ 1 / 16 →
        ‖(∫ x, TauCeti.newtonianKernel d (s + h - x) * ρ x) -
            (∫ x, TauCeti.newtonianKernel d (s - x) * ρ x) -
            (∫ x, ρ x • fderiv ℝ (TauCeti.newtonianKernel d) (s - x)) h‖ ≤
          A₁ * ‖h‖ ^ (3 / 2 : ℝ) + A₂ * ‖h‖ ^ (7 / 4 : ℝ) +
            (A₃ * ‖h‖ ^ (13 / 8 : ℝ) + A₄ * ‖h‖ ^ (2 : ℝ)) := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hM0 := nonneg_of_ae_abs_le hd hM
  set G := TauCeti.newtonianKernel d
  set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω := TauCeti.volume_real_unitBall_pos d
  set C₀ := ((d : ℝ) * ((d : ℝ) - 2) * ω)⁻¹
  set C₁ := ((d : ℝ) * ω)⁻¹
  set C₂ := ((d : ℝ) + 1) * C₁
  have hC₀ := inv_sub_two_unitBall_nonneg hd
  refine ⟨C₀ * M * (d : ℝ) * ω * 4, C₁ * M * (d : ℝ) * ω,
    (2 : ℝ) ^ d * C₂ * M * (2 * (d : ℝ) * ω), (2 : ℝ) ^ d * C₂ * (∫ x, ‖ρ x‖),
    by positivity, by positivity, by positivity,
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _), fun h hh0 hh16 ↦ ?_⟩
  set r : ℝ := ‖h‖ ^ (3 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hh0 _
  have hr_lt_one : r < 1 := (Real.rpow_le_rpow hh0.le hh16 (by norm_num)).trans_lt (by norm_num)
  have h_le_half_r : ‖h‖ ≤ r / 2 := by
    rw [show ‖h‖ = ‖h‖ ^ (1 / 4 : ℝ) * r by rw [← Real.rpow_add hh0]; norm_num]
    nlinarith [(Real.rpow_le_rpow hh0.le hh16 (by norm_num)).trans_eq
      (by norm_num : (1 / 16 : ℝ) ^ (1 / 4 : ℝ) = 1 / 2)]
  have hi1 : Integrable (fun x ↦ G (s + h - x) * ρ x) volume :=
    integrable_newtonianKernel_sub_mul hd hρ_meas hρ_int ⟨M, hM⟩ (s + h)
  have hi2 : Integrable (fun x ↦ G (s - x) * ρ x) volume :=
    integrable_newtonianKernel_sub_mul hd hρ_meas hρ_int ⟨M, hM⟩ s
  have hi3 : Integrable (fun x ↦ ρ x • fderiv ℝ G (s - x)) volume :=
    integrable_smul_fderiv_newtonianKernel_sub hd hρ_meas hρ_int ⟨M, hM⟩ s
  have hi12 : Integrable (fun x ↦ G (s + h - x) * ρ x - G (s - x) * ρ x) volume := hi1.sub hi2
  have hi3h : Integrable (fun x ↦ fderiv ℝ G (s - x) h * ρ x) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ h).integrable_comp hi3).congr (.of_forall fun x ↦ by
      simp only [apply_apply, smul_apply, smul_eq_mul, mul_comm])
  set E_err := fun x ↦ (G (s + h - x) - G (s - x) - fderiv ℝ G (s - x) h) * ρ x
  have hE_err : Integrable E_err volume :=
    (hi12.sub hi3h).congr (.of_forall fun x ↦ by dsimp only [E_err, Pi.sub_apply]; ring)
  rw [show (∫ x, G (s + h - x) * ρ x) - (∫ x, G (s - x) * ρ x) -
      (∫ x, ρ x • fderiv ℝ G (s - x)) h = ∫ x, E_err x by
    rw [ContinuousLinearMap.integral_apply hi3 h, show (∫ x, (ρ x • fderiv ℝ G (s - x)) h) =
        ∫ x, fderiv ℝ G (s - x) h * ρ x from integral_congr_ae (.of_forall fun x ↦ by
      simp only [smul_apply, smul_eq_mul, mul_comm]), ← integral_sub hi1 hi2,
      ← integral_sub hi12 hi3h]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [E_err, Pi.sub_apply]; ring)]
  have hball_r : ‖∫ x in ball s r, E_err x‖ ≤
      C₀ * M * (d : ℝ) * ω * 4 * ‖h‖ ^ (3 / 2 : ℝ) +
        C₁ * M * (d : ℝ) * ω * ‖h‖ ^ (7 / 4 : ℝ) := by
    have hG_sub : ball s r ⊆ ball (s + h) (2 * r) := fun x hx ↦ by
      rw [mem_ball, dist_eq_norm, show x - (s + h) = (x - s) - h by abel]
      linarith [norm_sub_le (x - s) h, mem_ball.1 hx, dist_eq_norm x s]
    have hG1 := (integrableOn_and_norm_setIntegral_newtonianKernel_mul_le hd hρ_meas hM (s + h)
      (by positivity) hG_sub).2
    have hG2 := (integrableOn_and_norm_setIntegral_newtonianKernel_mul_le hd hρ_meas hM s
      (by positivity) (ball_subset_ball (by linarith : r ≤ 2 * r))).2
    have hDG : ‖∫ x in ball s r, fderiv ℝ G (s - x) h * ρ x‖ ≤
        C₁ * M * (d : ℝ) * ω * ‖h‖ ^ (7 / 4 : ℝ) := by
      rw [show ∫ x in ball s r, fderiv ℝ G (s - x) h * ρ x =
          (∫ x in ball s r, ρ x • fderiv ℝ G (s - x)) h by
        rw [ContinuousLinearMap.integral_apply hi3.integrableOn h]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])]
      refine (le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
        (integrableOn_and_norm_setIntegral_smul_fderiv_newtonianKernel_le hd hρ_meas hM s
          hr_pos.le Subset.rfl).2 (norm_nonneg _)).trans_eq (by
        rw [mul_assoc, show r * ‖h‖ = ‖h‖ ^ (7 / 4 : ℝ) from by
          rw [show r * ‖h‖ = ‖h‖ ^ (3 / 4 : ℝ) * ‖h‖ ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hh0]; norm_num]))
    have hi12r : IntegrableOn (fun x ↦ G (s + h - x) * ρ x - G (s - x) * ρ x)
        (ball s r) volume := hi1.integrableOn.sub hi2.integrableOn
    rw [show ∫ x in ball s r, E_err x = (∫ x in ball s r, G (s + h - x) * ρ x) -
        (∫ x in ball s r, G (s - x) * ρ x) - ∫ x in ball s r, fderiv ℝ G (s - x) h * ρ x by
      rw [← integral_sub hi1.integrableOn hi2.integrableOn, ← integral_sub hi12r hi3h.integrableOn]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [E_err, Pi.sub_apply]; ring)]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ((add_le_add
      (add_le_add hG1 hG2) hDG).trans_eq (by
        rw [← show r ^ 2 = ‖h‖ ^ (3 / 2 : ℝ) by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hh0.le]; norm_num]; ring))
  have hmvt_outer : ∀ x, r ≤ ‖s - x‖ →
      ‖G (s + h - x) - G (s - x) - fderiv ℝ G (s - x) h‖ ≤
        (2 : ℝ) ^ d * C₂ * ‖h‖ ^ 2 * ‖s - x‖ ^ (-(d : ℝ)) := fun x hx ↦ by
    have hpow2 : (‖s - x‖ / 2) ^ (-(d : ℝ)) = (2 : ℝ) ^ d * ‖s - x‖ ^ (-(d : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (hr_pos.trans_le hx).le (by positivity), Real.inv_rpow
        two_pos.le, Real.rpow_neg two_pos.le, inv_inv, Real.rpow_natCast, mul_comm]
    rw [show s + h - x = (s - x) + h by abel]
    exact (norm_newtonianKernel_sub_sub_fderiv_le hd (norm_pos_iff.1 (hr_pos.trans_le hx))
      (h_le_half_r.trans (by linarith))).trans_eq
      (by rw [show ((d : ℝ) + 1) * ((d : ℝ) * ω)⁻¹ = C₂ from rfl, hpow2]; ring)
  have hball_ann : ‖∫ x in ball s 1 \ ball s r, E_err x‖ ≤
      (2 : ℝ) ^ d * C₂ * M * (2 * (d : ℝ) * ω) * ‖h‖ ^ (13 / 8 : ℝ) := by
    have hr_half : r ^ (-1 / 2 : ℝ) * ‖h‖ ^ 2 = ‖h‖ ^ (13 / 8 : ℝ) := by
      rw [← Real.rpow_mul hh0.le, ← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_add hh0]; norm_num
    have hpt : ∀ᵐ x ∂volume.restrict (ball s 1 \ ball s r), ‖E_err x‖ ≤
        ((2 : ℝ) ^ d * C₂ * M * ‖h‖ ^ (13 / 8 : ℝ)) * ‖s - x‖ ^ (1 / 2 - (d : ℝ)) := by
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball),
        ae_restrict_of_ae hM] with x hx hMx
      have hxr : r ≤ ‖s - x‖ := not_lt.1 (by simpa [dist_comm, dist_eq_norm] using hx.2)
      have hsp : ‖s - x‖ ^ (-(d : ℝ)) = ‖s - x‖ ^ (-1 / 2 : ℝ) * ‖s - x‖ ^ (1 / 2 - (d : ℝ)) := by
        rw [← Real.rpow_add (hr_pos.trans_le hxr)]; congr 1; ring
      have hle_r := Real.rpow_le_rpow_of_nonpos hr_pos hxr (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      rw [norm_mul, Real.norm_eq_abs]
      calc ‖G (s + h - x) - G (s - x) - fderiv ℝ G (s - x) h‖ * |ρ x|
          ≤ ((2 : ℝ) ^ d * C₂ * ‖h‖ ^ 2 * ‖s - x‖ ^ (-(d : ℝ))) * M :=
            mul_le_mul (hmvt_outer x hxr) hMx (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ d * C₂ * M * (‖s - x‖ ^ (-1 / 2 : ℝ) * ‖h‖ ^ 2) *
              ‖s - x‖ ^ (1 / 2 - (d : ℝ)) := by rw [hsp]; ring
        _ ≤ _ := by rw [← hr_half]; gcongr
    exact (integrableOn_and_norm_setIntegral_le_of_norm_ae_le_rpow hE_err.aestronglyMeasurable s
      zero_le_one (by positivity) (by linarith) sdiff_subset hpt).2.trans_eq
      (by rw [show (d : ℝ) + (1 / 2 - (d : ℝ)) = 1 / 2 by ring, Real.one_rpow]; ring)
  have hball_c : ‖∫ x in (ball s 1)ᶜ, E_err x‖ ≤ (2 : ℝ) ^ d * C₂ * (∫ x, ‖ρ x‖) * ‖h‖ ^ 2 := by
    refine (norm_setIntegral_le_mul_integral_norm hE_err.integrableOn hρ_int
      (K := (2 : ℝ) ^ d * C₂ * ‖h‖ ^ 2) (by positivity) ?_).trans_eq (by ring)
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx1 : 1 ≤ ‖s - x‖ := not_lt.1 (by simpa [dist_comm, dist_eq_norm] using hx)
    have hpow1 := (Real.rpow_le_rpow_of_nonpos zero_lt_one hx1
      (by linarith : -(d : ℝ) ≤ 0)).trans_eq (Real.one_rpow _)
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hmvt_outer x (hr_lt_one.le.trans hx1)) (abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (by positivity))
        (abs_nonneg _)).trans_eq (by ring))
  rw [← integral_add_compl measurableSet_ball hE_err, show (ball s r)ᶜ =
      (ball s 1 \ ball s r) ∪ (ball s 1)ᶜ from by
        ext x; simp only [mem_compl_iff, mem_ball, mem_union, Set.mem_sdiff]
        exact ⟨fun h ↦ by by_cases hx1 : dist x s < 1 <;> [exact .inl ⟨hx1, h⟩; exact .inr hx1],
          fun h ↦ h.elim And.right fun hx1 hlt ↦ hx1 (hlt.trans hr_lt_one)⟩,
    setIntegral_union (disjoint_compl_right.mono_left sdiff_subset) measurableSet_ball.compl
      hE_err.integrableOn hE_err.integrableOn, Real.rpow_two]
  exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans
    (add_le_add hball_r (add_le_add hball_ann hball_c))

/-- **Fréchet differentiability of the Newtonian potential** for `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)`
(`d ≥ 3`). -/
theorem hasFDerivAt_newtonianKernel_integral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_int : Integrable ρ volume) (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M)
    (s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x)
      (∫ x, ρ x • fderiv ℝ (TauCeti.newtonianKernel d) (s - x)) s := by
  obtain ⟨M, hM⟩ := hρ_bdd
  obtain ⟨A₁, A₂, A₃, A₄, _, _, _, _, hdiff_bd⟩ :=
    exists_newtonianKernel_integral_diff_norm_le hd hρ_meas hρ_int hM s
  rw [hasFDerivAt_iff_tendsto]
  have hlim : ∀ {α : ℝ}, 0 < α →
      Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - s‖ ^ α) (𝓝 s) (𝓝 0) := fun {α} hα ↦ by
    simpa [Function.comp_def, Real.zero_rpow hα.ne'] using
      (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp
        (by simpa [sub_self, norm_zero] using ((by fun_prop : Continuous fun y ↦ ‖y -
          s‖).continuousAt
          (x := s)).tendsto)
  refine squeeze_zero' (.of_forall fun y ↦ by positivity) ?_ (by
    simpa using (((hlim (by norm_num : (0 : ℝ) < 1 / 2)).const_mul A₁).add
      ((hlim (by norm_num : (0 : ℝ) < 3 / 4)).const_mul A₂)).add (((hlim (by norm_num :
        (0 : ℝ) < 5 / 8)).const_mul A₃).add ((hlim (by norm_num : (0 : ℝ) < 1)).const_mul A₄)))
  filter_upwards [ball_mem_nhds s (by norm_num : (0 : ℝ) < 1 / 16)] with y hy
  rw [mem_ball, dist_eq_norm] at hy
  rcases eq_or_ne (y - s) 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < ‖y - s‖ := norm_pos_iff.2 hne
    have hdiff := hdiff_bd (y - s) hpos hy.le
    rw [show s + (y - s) = y by abel] at hdiff
    have hdiv : ∀ {c α : ℝ}, ‖y - s‖⁻¹ * (c * ‖y - s‖ ^ α) = c * ‖y - s‖ ^ (α - 1) :=
      fun {c α} ↦ by rw [mul_left_comm, ← Real.rpow_neg_one, ← Real.rpow_add hpos]; ring_nf
    refine (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 (norm_nonneg _))).trans_eq ?_
    simp only [mul_add, hdiv]; norm_num

/-- **Directional derivative of the Newtonian potential** for `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)` (`d ≥ 3`).
-/
theorem fderiv_newtonianKernel_integral_apply {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_int : Integrable ρ volume) (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M)
    (s v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x) s v =
      ∫ x, fderiv ℝ (TauCeti.newtonianKernel d) (s - x) v * ρ x := by
  rw [(hasFDerivAt_newtonianKernel_integral hd hρ_meas hρ_int hρ_bdd s).fderiv,
    ContinuousLinearMap.integral_apply
      (integrable_smul_fderiv_newtonianKernel_sub hd hρ_meas hρ_int hρ_bdd s) v]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])

/-- **`C¹` regularity of the Newtonian potential**: for `ρ ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)` (`d ≥ 3`),
the Fréchet derivative `s ↦ D u(s)` is continuous on `ℝ^d`. -/
theorem continuous_fderiv_newtonianKernel_integral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_int : Integrable ρ volume) (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) :
    Continuous (fderiv ℝ (fun y ↦ ∫ x, TauCeti.newtonianKernel d (y - x) * ρ x)) := by
  obtain ⟨M, hM⟩ := hρ_bdd
  have hM0 := nonneg_of_ae_abs_le hd hM
  set G := TauCeti.newtonianKernel d
  set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω := TauCeti.volume_real_unitBall_pos d
  set C₁ := ((d : ℝ) * ω)⁻¹
  have hC₁ : 0 < C₁ := by positivity
  set C₂ := ((d : ℝ) + 1) * C₁
  rw [show fderiv ℝ (fun y ↦ ∫ x, G (y - x) * ρ x) = fun y ↦ ∫ x, ρ x • fderiv ℝ G (y - x) from
      funext fun y ↦ (hasFDerivAt_newtonianKernel_integral hd hρ_meas hρ_int ⟨M, hM⟩ y).fderiv,
    continuous_iff_continuousAt]
  intro s₀; rw [Metric.continuousAt_iff]; intro ε hε
  set K₁ := C₁ * (M + 1) * (d : ℝ) * ω * 3
  set δ := ε / (4 * K₁)
  have hδ : 0 < δ := by positivity
  set K₂ := C₂ * δ ^ (-(d : ℝ)) * (∫ x, ‖ρ x‖) + 1
  have hK₂ : 0 < K₂ := by
    have : 0 ≤ ∫ x, ‖ρ x‖ := integral_nonneg fun _ ↦ norm_nonneg _; positivity
  set η := min δ (ε / (4 * K₂))
  refine ⟨η, lt_min hδ (by positivity), fun {s} hs ↦ ?_⟩
  rw [dist_eq_norm] at hs ⊢
  have hsδ : ‖s - s₀‖ < δ := hs.trans_le (min_le_left _ _)
  have his : Integrable (fun x ↦ ρ x • fderiv ℝ G (s - x)) volume :=
    integrable_smul_fderiv_newtonianKernel_sub hd hρ_meas hρ_int ⟨M, hM⟩ s
  have his₀ : Integrable (fun x ↦ ρ x • fderiv ℝ G (s₀ - x)) volume :=
    integrable_smul_fderiv_newtonianKernel_sub hd hρ_meas hρ_int ⟨M, hM⟩ s₀
  have hdiff : Integrable (fun x ↦ ρ x • fderiv ℝ G (s - x) - ρ x • fderiv ℝ G (s₀ - x))
      volume := his.sub his₀
  have hsplit : (∫ x, ρ x • fderiv ℝ G (s - x)) - ∫ x, ρ x • fderiv ℝ G (s₀ - x) =
      (∫ x in ball s₀ (2 * δ), ρ x • fderiv ℝ G (s - x)) -
        (∫ x in ball s₀ (2 * δ), ρ x • fderiv ℝ G (s₀ - x)) +
        ∫ x in (ball s₀ (2 * δ))ᶜ, ρ x • (fderiv ℝ G (s - x) - fderiv ℝ G (s₀ - x)) := by
    rw [← integral_sub his his₀, ← integral_add_compl measurableSet_ball hdiff,
      ← integral_sub his.integrableOn his₀.integrableOn]
    congr 1; exact integral_congr_ae (.of_forall fun x ↦ by simp only [smul_sub])
  have hball_bd : ∀ y ∈ ball s₀ δ,
      ‖∫ x in ball s₀ (2 * δ), ρ x • fderiv ℝ G (y - x)‖ ≤ ε / 4 := fun y hy ↦ by
    have hsub : ball s₀ (2 * δ) ⊆ ball y (3 * δ) := fun x hx ↦ by
      rw [mem_ball] at hy hx ⊢; linarith [dist_triangle x s₀ y, dist_comm s₀ y]
    refine (integrableOn_and_norm_setIntegral_smul_fderiv_newtonianKernel_le hd hρ_meas hM y
      (by positivity) hsub).2.trans ?_
    calc C₁ * M * (d : ℝ) * ω * (3 * δ) ≤ C₁ * (M + 1) * (d : ℝ) * ω * 3 * δ := by
          rw [show C₁ * M * (d : ℝ) * ω * (3 * δ) = C₁ * M * (d : ℝ) * ω * 3 * δ by ring]
          gcongr; linarith
      _ = ε / 4 := by simp only [δ, K₁]; field_simp
  have houter : ‖∫ x in (ball s₀ (2 * δ))ᶜ,
      ρ x • (fderiv ℝ G (s - x) - fderiv ℝ G (s₀ - x))‖ < ε / 2 := by
    have hint_c : IntegrableOn (fun x ↦ ρ x • (fderiv ℝ G (s - x) - fderiv ℝ G (s₀ - x)))
        (ball s₀ (2 * δ))ᶜ volume := hdiff.integrableOn.congr_fun
      (fun x _ ↦ by dsimp only [Pi.sub_apply]; rw [smul_sub]) measurableSet_ball.compl
    have hbd : ‖∫ x in (ball s₀ (2 * δ))ᶜ,
        ρ x • (fderiv ℝ G (s - x) - fderiv ℝ G (s₀ - x))‖ ≤
        (C₂ * δ ^ (-(d : ℝ)) * (∫ x, ‖ρ x‖)) * ‖s - s₀‖ := by
      refine (norm_setIntegral_le_mul_integral_norm hint_c hρ_int
        (K := C₂ * δ ^ (-(d : ℝ)) * ‖s - s₀‖) (by positivity) ?_).trans_eq (by ring)
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      have hx2δ : 2 * δ ≤ ‖s₀ - x‖ := not_lt.1 (by simpa [dist_comm, dist_eq_norm] using hx)
      have hm := norm_fderiv_newtonianKernel_sub_fderiv_le hd (norm_pos_iff.1 (by linarith))
        (by linarith : ‖s - s₀‖ ≤ ‖s₀ - x‖ / 2)
      have hpow := Real.rpow_le_rpow_of_nonpos hδ (by linarith : δ ≤ ‖s₀ - x‖ / 2)
        (by linarith : -(d : ℝ) ≤ 0)
      rw [norm_smul, Real.norm_eq_abs, show s - x = (s₀ - x) + (s - s₀) by abel]
      exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
          (norm_nonneg _)) (abs_nonneg _)).trans_eq (by ring))
    have hK₂_lt : (C₂ * δ ^ (-(d : ℝ)) * (∫ x, ‖ρ x‖)) * ‖s - s₀‖ < K₂ * η :=
      (mul_le_mul_of_nonneg_left hs.le (mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ norm_nonneg _))).trans_lt
          (mul_lt_mul_of_pos_right (by simp [K₂]) (lt_min hδ (by positivity)))
    have hη_bd : K₂ * η ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hK₂.le).trans_eq (by field_simp)
    linarith
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans_lt
    ((add_lt_add_of_le_of_lt (add_le_add (hball_bd s (mem_ball_iff_norm.2 hsδ))
      (hball_bd s₀ (mem_ball_self hδ))) houter).trans_eq (by ring))

private lemma memLp_of_bounded_of_compactSupport {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf_meas : AEStronglyMeasurable f volume)
    (hf_cpt : HasCompactSupport f) {M : ℝ} (hfM : ∀ᵐ x, ‖f x‖ ≤ M) (q : ℝ≥0∞) :
    MemLp f q volume := by
  have : IsFiniteMeasure (volume.restrict (tsupport f)) :=
    ⟨by simpa using hf_cpt.isCompact.measure_lt_top⟩
  rw [memLp_iff, ← Set.indicator_eq_self.2 (subset_tsupport f),
    eLpNorm_indicator_eq_eLpNorm_restrict hf_cpt.isCompact.measurableSet.nullMeasurableSet]
  exact ((memLp_top_of_bound hf_meas.restrict M (ae_restrict_of_ae hfM)).mono_exponent
    le_top).eLpNorm_lt_top

private lemma integrable_of_bounded_of_compactSupport {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) (hρ_cpt : HasCompactSupport ρ) :
    Integrable ρ volume :=
  let ⟨_, hM⟩ := hρ_bdd
  memLp_one_iff_integrable.1 (memLp_of_bounded_of_compactSupport hρ_meas hρ_cpt
    (hM.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx) 1)

private lemma memLp_ofReal_of_bounded_of_compactSupport {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) (hρ_cpt : HasCompactSupport ρ) (q : ℝ≥0∞) :
    MemLp (fun x ↦ (ρ x : ℂ)) q volume :=
  let ⟨_, hM⟩ := hρ_bdd
  memLp_of_bounded_of_compactSupport (Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_meas)
    (hρ_cpt.comp_left Complex.ofReal_zero)
    (hM.mono fun _ hx ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hx) q

private lemma memLp_rieszTransform_rieszTransform_re {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) (hρ_cpt : HasCompactSupport ρ)
    {p : ℝ≥0} (hp1 : 1 < (p : ℝ≥0∞)) {ρC : Lp ℂ 2 volume}
    (hρC : (ρC : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ))
    (v w : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x ↦ (TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ w ρC) x).re)
      (p : ℝ≥0∞) volume := by
  have := nontrivial_euclidean_of_three_le hd
  obtain ⟨_, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le
    (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) hp1 ENNReal.coe_ne_top
  have hρC_p : eLpNorm (ρC : EuclideanSpace ℝ (Fin d) → ℂ) (p : ℝ≥0∞) volume < ⊤ := by
    rw [eLpNorm_congr_ae hρC]
    exact (memLp_ofReal_of_bounded_of_compactSupport hρ_meas hρ_bdd hρ_cpt _).eLpNorm_lt_top
  exact Complex.reCLM.comp_memLp' ((hC v _).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) ((hC w ρC).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) hρC_p))))

private lemma integral_fderiv_mul_fderiv_convolution_eq_neg_iteratedFDeriv {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) (hρ_cpt : HasCompactSupport ρ)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (φ : 𝓓(Ω, ℝ)) (v w : EuclideanSpace ℝ (Fin d)) :
    ∫ x, fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v *
        fderiv ℝ (fun y ↦ ∫ z, TauCeti.newtonianKernel d (y - z) * ρ z) x w =
      -∫ y, ρ y * iteratedFDeriv ℝ 2
        (TauCeti.newtonianKernel d ⋆[lsmul ℝ ℝ, volume] (φ : EuclideanSpace ℝ (Fin d) → ℝ))
        y ![v, w] := by
  have hρ_int := integrable_of_bounded_of_compactSupport hρ_meas hρ_bdd hρ_cpt
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    φ.contDiff.of_le (by simp)
  have hφ2 := hφ.of_le (by simp : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  set φv : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v
  set φw : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x w
  have hφv_cpt : HasCompactSupport φv :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun A : _ →L[ℝ] ℝ ↦ A v) (zero_apply v)
  have hφv_c1 : ContDiff ℝ 1 φv :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  set Gw : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ (TauCeti.newtonianKernel d) z w
  have hGw_loc : LocallyIntegrable Gw volume := locallyIntegrableOn_univ.1
    ((ContinuousLinearMap.apply ℝ ℝ w).locallyIntegrableOn_comp
      ((TauCeti.locallyIntegrable_fderiv_newtonianKernel d).locallyIntegrableOn univ))
  have hdu : ∀ x, fderiv ℝ (fun y ↦ ∫ z, TauCeti.newtonianKernel d (y - z) * ρ z) x w =
      (Gw ⋆[lsmul ℝ ℝ, volume] ρ) x := fun x ↦ by
    rw [fderiv_newtonianKernel_integral_apply hd hρ_meas hρ_int hρ_bdd x w,
      convolution_lsmul_swap]; simp [Gw]
  have hsymm : ∀ x, fderiv ℝ φv x w = fderiv ℝ φw x v := fun x ↦ by
    have hfd := (hφ2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) (x := x)
    have hv := congrArg (fun L : _ →L[ℝ] ℝ ↦ L w)
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    have hw := congrArg (fun L : _ →L[ℝ] ℝ ↦ L v)
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hv hw
    rw [show fderiv ℝ φv x w = _ from hv, show fderiv ℝ φw x v = _ from hw,
      hφ2.contDiffAt.isSymmSndFDerivAt (by simp) w v]
  have hconv_deriv : ∀ y, ∫ x, fderiv ℝ φw x v * TauCeti.newtonianKernel d (x - y) =
      iteratedFDeriv ℝ 2
        (TauCeti.newtonianKernel d ⋆[lsmul ℝ ℝ, volume] (φ : EuclideanSpace ℝ (Fin d) → ℝ))
        y ![v, w] := fun y ↦ by
    have h1 : ∫ x, fderiv ℝ φw x v * TauCeti.newtonianKernel d (x - y) =
        (TauCeti.newtonianKernel d ⋆[lsmul ℝ ℝ, volume] fun z ↦ fderiv ℝ φw z v) y := by
      rw [convolution_lsmul_swap]; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [TauCeti.newtonianKernel_sub_comm d x y, smul_eq_mul, mul_comm])
    rw [h1, ← φ.hasCompactSupport.fderiv_fderiv_convolution_right_apply (lsmul ℝ ℝ)
      (TauCeti.locallyIntegrable_newtonianKernel d) hφ2 y v w, fderiv_clm_apply
      (((φ.hasCompactSupport.contDiff_convolution_right (lsmul ℝ ℝ)
        (TauCeti.locallyIntegrable_newtonianKernel d) hφ2).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero y) (differentiableAt_const _),
      iteratedFDeriv_two_apply]; simp
  simp_rw [hdu]
  rw [integral_mul_convolution_eq_integral_mul_integral_left_comp_sub
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) hφv_cpt hGw_loc hρ_int hρ_cpt,
    ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hneg : ∫ x, φv x * Gw (x - y) = -∫ x, fderiv ℝ φv x w * TauCeti.newtonianKernel d (x - y) :=
    by have := TauCeti.integral_fderiv_mul_newtonianKernel_sub hφv_c1 hφv_cpt w y
       dsimp only [Gw]; linarith
  dsimp only; rw [hneg, mul_neg, ← hconv_deriv y]
  congr 2; exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hsymm x])

private lemma inner_rieszTransform_rieszTransform_eq_integral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {ρC : Lp ℂ 2 volume}
    (hρC : (ρC : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (φ : 𝓓(Ω, ℝ)) (v w : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ρ y * iteratedFDeriv ℝ 2
        (TauCeti.newtonianKernel d ⋆[lsmul ℝ ℝ, volume] (φ : EuclideanSpace ℝ (Fin d) → ℝ))
        y ![v, w] =
      ∫ y, (φ : EuclideanSpace ℝ (Fin d) → ℝ) y *
        (TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ w ρC) y).re := by
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    φ.contDiff.of_le (by simp)
  set Φ := TauCeti.newtonianKernel d ⋆[lsmul ℝ ℝ, volume] (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  set φC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x : ℂ)
  have hφC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φC := Complex.ofRealCLM.contDiff.comp hφ
  have hφC_cpt : HasCompactSupport φC := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφC_mem2 := hφC.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hφC_cpt
  set φC_L2 := hφC_mem2.toLp φC
  set R2φ := TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ w φC_L2)
  set R2ρ := TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ w ρC)
  have hGφC : (TauCeti.newtonianKernel d ⋆[lsmul ℝ ℝ, volume] φC) = Complex.ofRealCLM ∘ Φ := by
    funext y
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (((φ.hasCompactSupport.convolutionExists_right (lsmul ℝ ℝ)
        (TauCeti.locallyIntegrable_newtonianKernel d) hφ.continuous) y).integrable)
    dsimp only [Φ]; rw [Function.comp_apply, convolution_def, convolution_def, ← hcomm]
    exact integral_congr_ae (.of_forall fun t ↦ by
      dsimp only [φC]; rw [lsmul_apply, lsmul_apply, Complex.real_smul, smul_eq_mul,
        Complex.ofRealCLM_apply, Complex.ofReal_mul])
  have hD2_coe : ∀ y, iteratedFDeriv ℝ 2
      (TauCeti.newtonianKernel d ⋆[lsmul ℝ ℝ, volume] φC) y ![v, w] =
      ((iteratedFDeriv ℝ 2 Φ y ![v, w] : ℝ) : ℂ) := fun y ↦ by
    simpa [hGφC] using congrArg (fun M : ContinuousMultilinearMap ℝ _ ℂ ↦ M ![v, w])
      (Complex.ofRealCLM.iteratedFDeriv_comp_left ((φ.hasCompactSupport.contDiff_convolution_right
        (lsmul ℝ ℝ) (TauCeti.locallyIntegrable_newtonianKernel d) (hφ.of_le (by simp :
          (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))).contDiffAt (x := y)) (i := 2) le_rfl)
  have hhess : (R2φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun y ↦ iteratedFDeriv ℝ 2 (TauCeti.newtonianKernel d ⋆[lsmul ℝ ℝ, volume] φC) y ![v, w] := by
    dsimp only [R2φ]; rw [TauCeti.rieszTransform_rieszTransform_apply]
    filter_upwards [Lp.coeFn_neg (Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp v w) φC_L2),
      TauCeti.coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp (F := ℂ) hd hφC hφC_cpt v w] with y
      h1 h2; rw [h1, Pi.neg_apply, h2, neg_neg]
  have hadj : TauCeti.rieszTransform ℂ w (TauCeti.rieszTransform ℂ v ρC) = R2ρ := by
    dsimp only [R2ρ]; rw [TauCeti.rieszTransform_rieszTransform_apply,
      TauCeti.rieszTransform_rieszTransform_apply, show TauCeti.hessianSymbolLp w v =
        TauCeti.hessianSymbolLp v w from Lp.ext (by
          filter_upwards [TauCeti.coeFn_hessianSymbolLp w v,
            TauCeti.coeFn_hessianSymbolLp v w] with ξ h1 h2
          rw [h1, h2, TauCeti.hessianSymbol_apply, TauCeti.hessianSymbol_apply, mul_comm])]
  have hinner : inner ℂ ρC R2φ = inner ℂ R2ρ φC_L2 := by
    dsimp only [R2φ]
    calc inner ℂ ρC (TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ w φC_L2))
        = inner ℂ ((-TauCeti.rieszTransform ℂ v) ρC) (TauCeti.rieszTransform ℂ w φC_L2) := by
          rw [← TauCeti.adjoint_rieszTransform (v := v), ContinuousLinearMap.adjoint_inner_left]
      _ = inner ℂ ((-TauCeti.rieszTransform ℂ w) ((-TauCeti.rieszTransform ℂ v) ρC)) φC_L2 := by
          rw [← TauCeti.adjoint_rieszTransform (v := w), ContinuousLinearMap.adjoint_inner_left]
      _ = inner ℂ R2ρ φC_L2 := by simp only [neg_apply, map_neg, neg_neg, hadj]
  have hL_eq : (inner ℂ ρC R2φ).re = ∫ y, ρ y * iteratedFDeriv ℝ 2 Φ y ![v, w] := by
    have heq : (fun y ↦ inner ℂ (ρC y) (R2φ y)) =ᵐ[volume]
        fun y ↦ ((ρ y * iteratedFDeriv ℝ 2 Φ y ![v, w] : ℝ) : ℂ) := by
      filter_upwards [hρC, hhess] with y hy1 hy2
      simp only [hy1, hy2, hD2_coe, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [L2.inner_def, integral_congr_ae heq]; simpa [Complex.reCLM_apply] using
      (Complex.reCLM.integral_comp_comm ((L2.integrable_inner ρC R2φ).congr heq)).symm
  have hcoe_φ : (φC_L2 : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] φC := hφC_mem2.coeFn_toLp
  have hR_eq : (inner ℂ R2ρ φC_L2).re =
      ∫ y, (φ : EuclideanSpace ℝ (Fin d) → ℝ) y * (R2ρ y).re := by
    have heq : (fun y ↦ inner ℂ (R2ρ y) (φC_L2 y)) =ᵐ[volume]
        fun y ↦ star (R2ρ y) * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) y : ℂ) := by
      filter_upwards [hcoe_φ] with y hy
      simp only [hy, φC, RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [L2.inner_def, integral_congr_ae heq, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm ((L2.integrable_inner R2ρ φC_L2).congr heq)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Complex.reCLM_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre := congrArg Complex.re hinner; rwa [hL_eq, hR_eq] at hre

/-- **Weak second derivatives of the Newtonian potential** via the Riesz transforms: for
compactly supported bounded `ρ : ℝ^d → ℝ` (`d ≥ 3`), `ρC` representing `ρ` in `L²(ℝ^d, ℂ)`, and
any orthonormal basis `b`, every directional derivative `y ↦ D u(y) w` is weakly differentiable on
any open set `Ω` with weak derivative `∑ j, (R_{b j} (R_w ρC) y).re • innerSL ℝ (b j)`. -/
theorem hasWeakFDerivOn_fderiv_newtonianKernel_integral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) (hρ_cpt : HasCompactSupport ρ)
    {ρC : Lp ℂ 2 volume}
    (hρC : (ρC : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.HasWeakFDerivOn volume Ω
      (fun y ↦ fderiv ℝ (fun z ↦ ∫ x, TauCeti.newtonianKernel d (z - x) * ρ x) y w)
      (fun y ↦ ∑ j : ι,
        (TauCeti.rieszTransform ℂ (b j) (TauCeti.rieszTransform ℂ w ρC) y).re •
          innerSL ℝ (b j)) := by
  classical
  have hcont := (continuous_fderiv_newtonianKernel_integral hd hρ_meas
    (integrable_of_bounded_of_compactSupport hρ_meas hρ_bdd hρ_cpt) hρ_bdd).clm_apply
    (continuous_const (y := w))
  refine b.toBasis.hasWeakFDerivOn_of_forall
    (hcont.locallyIntegrable.locallyIntegrableOn (Ω : Set _)) fun i ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis]
  have heval : ∀ x, (∑ j : ι, (TauCeti.rieszTransform ℂ (b j) (TauCeti.rieszTransform ℂ w ρC)
      x).re • innerSL ℝ (b j)) (b i) = (TauCeti.rieszTransform ℂ (b i)
        (TauCeti.rieszTransform ℂ w ρC) x).re := fun x ↦ by simp [b.inner_eq_ite]
  have hloc : LocallyIntegrableOn (fun y ↦ (∑ j : ι, (TauCeti.rieszTransform ℂ (b j)
      (TauCeti.rieszTransform ℂ w ρC) y).re • innerSL ℝ (b j)) (b i)) Ω volume := by
    simp_rw [heval]; exact ((memLp_rieszTransform_rieszTransform_re hd hρ_meas hρ_bdd hρ_cpt
      (p := 2) (by norm_num) hρC (b i) w).locallyIntegrable one_le_two).locallyIntegrableOn
      (Ω : Set _)
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, hcont.locallyIntegrable.locallyIntegrableOn (Ω : Set _), hloc, fun φ ↦ ?_⟩
  have hφd : ∀ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (b i) =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (b i) := fun x ↦
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp_rw [hφd, heval, smul_eq_mul]
  rw [integral_fderiv_mul_fderiv_convolution_eq_neg_iteratedFDeriv hd hρ_meas hρ_bdd hρ_cpt φ (b i)
    w, inner_rieszTransform_rieszTransform_eq_integral hd hρC φ (b i) w]

/-- **`W^{1,p}` regularity of first derivatives of the Newtonian potential** on any bounded open
set `Ω ⊆ ℝ^d` (`d ≥ 3`, `1 < p < ∞`), with weak gradient given explicitly along any orthonormal
basis `b` by the iterated Riesz transforms of `ρ`. -/
theorem exists_w1p_fderiv_newtonianKernel_integral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) (hρ_cpt : HasCompactSupport ρ)
    {ρC : Lp ℂ 2 volume}
    (hρC : (ρC : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ))
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp1 : 1 < (p : ℝ≥0∞))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ f : TauCeti.W1p volume Ω (p : ℝ≥0∞),
      (TauCeti.W1p.value f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (fun y ↦ fderiv ℝ (fun z ↦ ∫ x, TauCeti.newtonianKernel d (z - x) * ρ x) y w) ∧
      (TauCeti.W1p.gradient f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (Ω : Set _)] fun y ↦ ∑ j : ι,
          (TauCeti.rieszTransform ℂ (b j) (TauCeti.rieszTransform ℂ w ρC) y).re • b j := by
  have hcont := (continuous_fderiv_newtonianKernel_integral hd hρ_meas
    (integrable_of_bounded_of_compactSupport hρ_meas hρ_bdd hρ_cpt) hρ_bdd).clm_apply
    (continuous_const (y := w))
  have hD_mem : MemLp (fun y ↦ ∑ j : ι, (TauCeti.rieszTransform ℂ (b j)
      (TauCeti.rieszTransform ℂ w ρC) y).re • innerSL ℝ (b j))
      (p : ℝ≥0∞) (volume.restrict (Ω : Set _)) := memLp_finsetSum (Finset.univ : Finset ι)
    fun j _ ↦ (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (innerSL ℝ (b j))).comp_memLp' ((memLp_rieszTransform_rieszTransform_re hd hρ_meas hρ_bdd
        hρ_cpt hp1 hρC (b j) w).restrict (Ω : Set _))
  obtain ⟨f, hf_val, hf_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (hcont.continuousOn.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure
      Ω.isOpen.measurableSet subset_closure (p : ℝ≥0∞)) hD_mem
    (hasWeakFDerivOn_fderiv_newtonianKernel_integral hd hρ_meas hρ_bdd hρ_cpt hρC b w Ω)
  have hdual : ∀ u : EuclideanSpace ℝ (Fin d),
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (innerSL ℝ u) = u :=
    fun u ↦ ext_inner_right ℝ fun v ↦ by simp [InnerProductSpace.toDual_symm_apply]
  refine ⟨f, hf_val, ?_⟩; filter_upwards [hf_grad] with y hy
  rw [hy, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hdual]

/-- **Trace identity for iterated Riesz transforms**: for `d ≥ 3`, any orthonormal basis `b`, and
`ρ : ℝ^d → ℝ` represented by `ρC ∈ L²(ℝ^d, ℂ)`, summing the real parts of `R_{b i} (R_{b i} ρC)`
equals `-ρ` almost everywhere. -/
theorem ae_sum_rieszTransform_re_eq_neg {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {ρC : Lp ℂ 2 volume}
    (hρC : (ρC : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ y ∂volume, ∑ i : ι,
      (TauCeti.rieszTransform ℂ (b i) (TauCeti.rieszTransform ℂ (b i) ρC) y).re = -ρ y := by
  have := nontrivial_euclidean_of_three_le hd
  have hsum := congrArg (fun T ↦ T ρC) (TauCeti.sum_rieszTransform_compL_rieszTransform (F := ℂ) b)
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply] at hsum
  filter_upwards [EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦
      (g : EuclideanSpace ℝ (Fin d) → ℂ)) hsum), Lp.coeFn_fun_finsetSum Finset.univ fun i : ι ↦
      TauCeti.rieszTransform ℂ (b i) (TauCeti.rieszTransform ℂ (b i) ρC), Lp.coeFn_neg ρC,
    hρC] with y h1 h2 h3 h4
  simpa only [Complex.re_sum, Complex.neg_re, Complex.ofReal_re] using congrArg Complex.re
    (show ∑ i : ι, TauCeti.rieszTransform ℂ (b i) (TauCeti.rieszTransform ℂ (b i) ρC) y =
      -(ρ y : ℂ) by rw [← h2, h1, h3, Pi.neg_apply, h4])

/-- **First-order Sobolev regularity of the Newtonian potential gradient along an orthonormal
basis on bounded open sets** (`d ≥ 3`, `1 < p < ∞`): for bounded compactly supported `ρ`, each
partial derivative `y ↦ fderiv ℝ u y (b i)` belongs to `W^{1,p}(Ω)` and the trace of their weak
gradients satisfies `-Δu = ρ` almost everywhere on `Ω`. -/
theorem exists_w1p_fderiv_orthonormalBasis_newtonianKernel_integral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) (hρ_cpt : HasCompactSupport ρ)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp1 : 1 < (p : ℝ≥0∞))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ (w : ι → TauCeti.W1p volume Ω (p : ℝ≥0∞)),
      (∀ i : ι, (TauCeti.W1p.value (w i) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)]
          fun y ↦ fderiv ℝ (fun z ↦ ∫ x, TauCeti.newtonianKernel d (z - x) * ρ x) y (b i)) ∧
      (∀ᵐ y ∂volume.restrict (Ω : Set _),
        ∑ i : ι, ⟪TauCeti.W1p.gradient (w i) y, b i⟫_ℝ = -ρ y) := by
  classical
  have hρC_mem2 := memLp_ofReal_of_bounded_of_compactSupport hρ_meas hρ_bdd hρ_cpt 2
  set ρC := hρC_mem2.toLp _
  have hρC := hρC_mem2.coeFn_toLp
  choose w hw_val hw_grad using fun i ↦
    exists_w1p_fderiv_newtonianKernel_integral hd hρ_meas hρ_bdd hρ_cpt hρC hp1 hΩ b (b i)
  refine ⟨w, hw_val, ?_⟩
  filter_upwards [ae_all_iff.2 hw_grad, ae_restrict_of_ae (μ := volume)
    (s := (Ω : Set (EuclideanSpace ℝ (Fin d)))) (ae_sum_rieszTransform_re_eq_neg hd hρC b)] with
    y hy_grad hy_tr
  refine (Finset.sum_congr rfl fun i _ ↦ congrArg (⟪·, b i⟫_ℝ) (hy_grad i)).trans ?_
  simpa [sum_inner, real_inner_smul_left, b.inner_eq_ite] using hy_tr

/-- **First-order Sobolev regularity of the Newtonian potential gradient on balls** (`d ≥ 3`,
`1 < p < ∞`): for bounded compactly supported `ρ`, each coordinate partial derivative
`y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin d) ℝ i)` belongs to `W^{1,p}(B(0, R))` and the
trace of their weak gradients satisfies `-Δu = ρ` almost everywhere on `B(0, R)`. -/
theorem exists_w1p_fderiv_basis_newtonianKernel_integral {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume)
    (hρ_bdd : ∃ M : ℝ, ∀ᵐ x, |ρ x| ≤ M) (hρ_cpt : HasCompactSupport ρ)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp1 : 1 < (p : ℝ≥0∞)) (R : ℝ) :
    ∃ (w : Fin d → TauCeti.W1p volume
        (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Metric.isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)),
      (∀ i : Fin d, (TauCeti.W1p.value (w i) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)]
          fun y ↦ fderiv ℝ (fun z ↦ ∫ x, TauCeti.newtonianKernel d (z - x) * ρ x) y
            (EuclideanSpace.basisFun (Fin d) ℝ i)) ∧
      (∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
        ∑ i : Fin d, ⟪TauCeti.W1p.gradient (w i) y,
          EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ = -ρ y) :=
  exists_w1p_fderiv_orthonormalBasis_newtonianKernel_integral hd hρ_meas hρ_bdd hρ_cpt hp1
    (Ω := ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Metric.isOpen_ball⟩)
    Metric.isBounded_ball (EuclideanSpace.basisFun (Fin d) ℝ)

end PaperLib.PDE

end
