/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.CollarWolffLower
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCompare
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential

import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCollar
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianHarnack
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianRadial
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianReplace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# All-Dimension Interior Excess Decay and Deviation Bound

Generalizes the $L^1$ deviation estimate (`avg_pos_sub_le_kHessian_rpow_all`), one-scale excess
decay (`excess_decay_one_step_all`), interior finite-scale excess iteration
(`interior_excess_iteration_all`), and dyadic Wolff integral covering (`sum_scales_le_wolff_all`)
to all integers $1 \le k \le N$ using real exponents $R^{N - 2k}$.

## Main declarations

* `TauCeti.PDE.avg_pos_sub_le_kHessian_rpow_all`
* `TauCeti.PDE.excess_decay_one_step_all`
* `TauCeti.PDE.m_step_le_all`
* `TauCeti.PDE.interior_excess_iteration_all`
* `TauCeti.PDE.sum_scales_le_wolff_all`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal RealInnerProductSpace

namespace TauCeti.PDE

section Helpers

variable {N : ℕ}

private lemma volume_real_ball_cd (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) =
      r ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

private lemma volume_real_ball_pos_cd (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball x₀ r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne

private lemma contDiff_norm_sq_sub_cd (n : WithTop ℕ∞) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) =
      fun x ↦ ∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i (x - x₀)) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2

private lemma hessianMatrix_norm_sq_sub_cd (x₀ x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y - x₀‖ ^ 2) x = (2 : ℝ) • 1 := by
  have h1 := hessianMatrix_comp_norm_sq (g := id) x₀ x contDiff_id.contDiffAt
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun _ ↦ by simp
  have hd2 : deriv (deriv (id : ℝ → ℝ)) (‖x - x₀‖ ^ 2) = 0 := by rw [hd1, deriv_const]
  rw [hd2, hd1] at h1
  simpa [mul_zero, zero_smul, add_zero, mul_one] using h1

private lemma hessianMatrix_congr_cd {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (h : f =ᶠ[𝓝 x] g) :
    euclidHessian f x = euclidHessian g x := by
  ext i j
  rw [euclidHessian_apply, euclidHessian_apply]
  have h1 : (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
      hy.fderiv_eq
  exact congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    h1.fderiv_eq

private lemma continuous_kHessianOp_cd {j : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (fun x ↦ kHessianOp j v x) := by
  have heq : (fun x ↦ kHessianOp j v x) = fun x ↦ elemSymmMatrix j (euclidHessian v x) :=
    funext fun x ↦ kHessianOp_def j v x
  rw [heq]
  have hhess : Continuous (euclidHessian v) :=
    continuousOn_univ.mp
      (contDiffOn_hessianMatrix (n := 0) isOpen_univ hv.contDiffOn).continuousOn
  exact (contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) j).continuous.comp hhess

private lemma max_sub_three_mul_le_smoothPosPart_cd {ε t : ℝ} (hε : 0 < ε) :
    max t 0 - 3 * ε ≤ smoothPosPart ε (t - 2 * ε) := by
  by_cases ht : 3 * ε ≤ t
  · have hge : ε ≤ t - 2 * ε := by linarith
    rw [smoothPosPart_eq_self_of_le hε hge, max_eq_left (by linarith)]
    linarith
  · have hmax : max t 0 ≤ 3 * ε := max_le (by linarith) (by positivity)
    linarith [smoothPosPart_nonneg hε (t - 2 * ε)]

private lemma isKAdmissibleMatrix_smul_one_nonneg_cd {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsKAdmissibleMatrix (N := N) k (c • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  refine kw_isKAdm_of_posSemidef k ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      star_trivial, eq_comm]
  · intro ξ
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum : ∑ i : Fin N, ξ i * ∑ j : Fin N, c * (if i = j then 1 else 0) * ξ j =
        c * ∑ i : Fin N, ξ i * ξ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finset.sum_ite_eq, mul_left_comm]
    rw [hsum]
    exact mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i))

private lemma avg_subball_le_cd {x₀ : EuclideanSpace ℝ (Fin N)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    (hnn : ∀ x ∈ Metric.ball x₀ r₂, 0 ≤ g x) :
    (⨍ x in Metric.ball x₀ r₁, g x) ≤ (r₂ / r₁) ^ N * (⨍ x in Metric.ball x₀ r₂, g x) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le h12
  have hint₂ : IntegrableOn g (Metric.ball x₀ r₂) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r₂)).mono_set
      Metric.ball_subset_closedBall
  have hmono : (∫ x in Metric.ball x₀ r₁, g x) ≤ ∫ x in Metric.ball x₀ r₂, g x :=
    setIntegral_mono_set hint₂
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hnn))
      (Eventually.of_forall (Metric.ball_subset_ball h12))
  have hv₁_pos : 0 < volume.real (Metric.ball x₀ r₁) := volume_real_ball_pos_cd x₀ hr₁
  have hv₂_pos : 0 < volume.real (Metric.ball x₀ r₂) := volume_real_ball_pos_cd x₀ hr₂
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω := volume_real_ball_pos_cd 0 one_pos
  have hv₁ : volume.real (Metric.ball x₀ r₁) = r₁ ^ N * ω := volume_real_ball_cd x₀ hr₁
  have hv₂ : volume.real (Metric.ball x₀ r₂) = r₂ ^ N * ω := volume_real_ball_cd x₀ hr₂
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hstep : (volume.real (Metric.ball x₀ r₁))⁻¹ * (∫ x in Metric.ball x₀ r₁, g x) ≤
      (volume.real (Metric.ball x₀ r₁))⁻¹ * (∫ x in Metric.ball x₀ r₂, g x) :=
    mul_le_mul_of_nonneg_left hmono (inv_pos.mpr hv₁_pos).le
  have hcoeff : (volume.real (Metric.ball x₀ r₁))⁻¹ =
      (r₂ / r₁) ^ N * (volume.real (Metric.ball x₀ r₂))⁻¹ := by
    rw [hv₁, hv₂, div_pow]
    have hr₁N : r₁ ^ N ≠ 0 := (pow_pos hr₁ N).ne'
    have hr₂N : r₂ ^ N ≠ 0 := (pow_pos hr₂ N).ne'
    field_simp [hr₁N, hr₂N, hω_pos.ne']
  calc (volume.real (Metric.ball x₀ r₁))⁻¹ * (∫ x in Metric.ball x₀ r₁, g x)
      ≤ (volume.real (Metric.ball x₀ r₁))⁻¹ * (∫ x in Metric.ball x₀ r₂, g x) := hstep
    _ = (r₂ / r₁) ^ N * ((volume.real (Metric.ball x₀ r₂))⁻¹ *
          (∫ x in Metric.ball x₀ r₂, g x)) := by rw [hcoeff, mul_assoc]

private lemma setAverage_add_const_le_cd {x₀ : EuclideanSpace ℝ (Fin N)} {r c : ℝ} (hr : 0 < r)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Metric.ball x₀ r, f x ≤ g x + c) :
    (⨍ x in Metric.ball x₀ r, f x) ≤ (⨍ x in Metric.ball x₀ r, g x) + c := by
  have hfi : IntegrableOn f (Metric.ball x₀ r) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      Metric.ball_subset_closedBall
  have hgi : IntegrableOn g (Metric.ball x₀ r) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      Metric.ball_subset_closedBall
  have hci : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) (Metric.ball x₀ r) :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r) := volume_real_ball_pos_cd x₀ hr
  have hint : (∫ x in Metric.ball x₀ r, f x) ≤
      (∫ x in Metric.ball x₀ r, g x) + c * volume.real (Metric.ball x₀ r) := by
    have hrhs : (∫ x in Metric.ball x₀ r, (g x + c)) =
        (∫ x in Metric.ball x₀ r, g x) + c * volume.real (Metric.ball x₀ r) := by
      rw [integral_add hgi hci, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hrhs]
    exact setIntegral_mono_on hfi (hgi.add hci) measurableSet_ball hle
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hint (inv_pos.mpr hvol_pos).le
  rw [mul_add, mul_left_comm (volume.real (Metric.ball x₀ r))⁻¹ c,
    inv_mul_cancel₀ hvol_pos.ne', mul_one] at hmul
  exact hmul

private lemma setAverage_const_le_cd {x₀ : EuclideanSpace ℝ (Fin N)} {r c : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    (hle : ∀ x ∈ Metric.ball x₀ r, c ≤ g x) :
    c ≤ ⨍ x in Metric.ball x₀ r, g x := by
  have hgi : IntegrableOn g (Metric.ball x₀ r) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      Metric.ball_subset_closedBall
  have hci : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) (Metric.ball x₀ r) :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r) := volume_real_ball_pos_cd x₀ hr
  have hint : c * volume.real (Metric.ball x₀ r) ≤ ∫ x in Metric.ball x₀ r, g x := by
    have heq : (∫ _ in Metric.ball x₀ r, c) = c * volume.real (Metric.ball x₀ r) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← heq]
    exact setIntegral_mono_on hci hgi measurableSet_ball hle
  rw [setAverage_eq, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hint (inv_pos.mpr hvol_pos).le
  rwa [mul_left_comm (volume.real (Metric.ball x₀ r))⁻¹ c,
    inv_mul_cancel₀ hvol_pos.ne', mul_one] at hmul

private lemma exists_eq_collarBallInf {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 ≤ r) :
    ∃ y ∈ Metric.closedBall x₀ r, g y = collarBallInf g x₀ r := by
  obtain ⟨y, hy, hymin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hr) hg.continuousOn
  exact ⟨y, hy, le_antisymm (le_collarBallInf hr fun z hz ↦ hymin hz) (collarBallInf_le hg hy)⟩

end Helpers

/-! ### 1. All-Dimension Deviation Estimate ($1 \le k \le N$) -/

section DeviationAll

private lemma avg_pos_sub_le_kHessian_k1_all (N : ℕ) (h1N : 1 ≤ N) :
    ∃ C_dev : ℝ, 0 < C_dev ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
        ∀ {W htilde : EuclideanSpace ℝ (Fin N) → ℝ},
          ContDiff ℝ 3 W → ContDiff ℝ 3 htilde →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix 1 (euclidHessian W x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix 1 (euclidHessian htilde x)) →
          (∀ x ∈ Metric.sphere x₀ R, htilde x ≤ W x) →
          (⨍ x in Metric.ball x₀ R, max (htilde x - W x) 0) ≤
            C_dev * ((∫ x in Metric.ball x₀ R, kHessianOp 1 W x) /
              R ^ ((N : ℝ) - 2)) := by
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω := volume_real_ball_pos_cd 0 one_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set C_dev : ℝ := 1 / (2 * (N : ℝ) * ω)
  refine ⟨C_dev, by positivity, fun x₀ R hR W htilde hW_cd hh_cd hW_adm hh_adm hbdry ↦ ?_⟩
  classical
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ htilde x - W x
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (w x) 0
  have hw_cd2 : ContDiff ℝ 2 w := (hh_cd.sub hW_cd).of_le (by norm_num)
  have hf_cont : Continuous f := hw_cd2.continuous.max continuous_const
  have hf_int : IntegrableOn f (Metric.ball x₀ R) :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      Metric.ball_subset_closedBall
  have hS1W_cont : Continuous (fun x ↦ kHessianOp 1 W x) :=
    continuous_kHessianOp_cd (hW_cd.of_le (by norm_num))
  have hS1W_int : IntegrableOn (fun x ↦ kHessianOp 1 W x) (Metric.ball x₀ R) :=
    (hS1W_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      Metric.ball_subset_closedBall
  have hS1W_nn : ∀ x ∈ Metric.ball x₀ R, 0 ≤ kHessianOp 1 W x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff 1 _).mp (hW_adm x hx)).2 1 le_rfl le_rfl
  have hvol_eq : volume.real (Metric.ball x₀ R) = R ^ N * ω := volume_real_ball_cd x₀ hR
  have hvol_pos : 0 < volume.real (Metric.ball x₀ R) := volume_real_ball_pos_cd x₀ hR
  set I_W : ℝ := ∫ x in Metric.ball x₀ R, kHessianOp 1 W x
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / 3
  have hε_pos : 0 < ε := by positivity
  let η : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ if x ∈ Metric.ball x₀ R then smoothPosPart ε (w x - 2 * ε) else 0
  let S : Set (EuclideanSpace ℝ (Fin N)) := {y | w y - 2 * ε < -ε}
  have hS_open : IsOpen S :=
    isOpen_lt (hw_cd2.continuous.sub continuous_const) continuous_const
  let K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall x₀ R \ S
  have hK_closed : IsClosed K := isClosed_closedBall.sdiff hS_open
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ R).diff hS_open
  have hK_sub_ball : K ⊆ Metric.ball x₀ R := fun y hy ↦ by
    have hcl : dist y x₀ ≤ R := Metric.mem_closedBall.mp hy.1
    rcases lt_or_eq_of_le hcl with hlt | heq
    · exact Metric.mem_ball.mpr hlt
    · exfalso
      apply hy.2
      have hsph : y ∈ Metric.sphere x₀ R := Metric.mem_sphere.mpr heq
      have hwy : w y ≤ 0 := sub_nonpos.mpr (hbdry y hsph)
      change w y - 2 * ε < -ε
      linarith
  have hsupp_sub_K : Function.support η ⊆ K := fun y hy ↦ by
    by_contra hnot
    apply hy
    by_cases hball : y ∈ Metric.ball x₀ R
    · have hcl : y ∈ Metric.closedBall x₀ R := Metric.ball_subset_closedBall hball
      have hmemS : y ∈ S := by
        by_contra hns; exact hnot ⟨hcl, hns⟩
      simp only [η, hball, ↓reduceIte]
      exact smoothPosPart_eq_zero_of_le hε_pos (le_of_lt hmemS)
    · simp only [η, hball, ↓reduceIte]
  have htsupp_sub_K : tsupport η ⊆ K := closure_minimal hsupp_sub_K hK_closed
  have hη_sub : tsupport η ⊆ Metric.ball x₀ R := htsupp_sub_K.trans hK_sub_ball
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub_K
  have hη_cd_on : ContDiffOn ℝ 2 η (Metric.ball x₀ R) := by
    refine ContDiffOn.congr (f := fun x ↦ smoothPosPart ε (w x - 2 * ε)) ?_
      (fun x hx ↦ by simp only [η, hx, ↓reduceIte])
    exact ((contDiff_smoothPosPart ε).comp (hw_cd2.sub contDiff_const)).contDiffOn
  have hη_cd : ContDiff ℝ 2 η :=
    contDiff_indicator_of_tsupport_subset (n := 2) Metric.isOpen_ball hη_cd_on hη_sub
      (fun x hx ↦ by simp only [η, hx, ↓reduceIte])
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (N : ℝ))
  have hu_eq : u = fun x ↦
      (-(1 / (2 * (N : ℝ)))) * ‖x - x₀‖ ^ 2 + R ^ 2 / (2 * (N : ℝ)) := by
    ext x; dsimp only [u]; field_simp [hN_pos.ne']; ring
  have hu_cd : ContDiff ℝ 3 u := by
    rw [hu_eq]
    exact (contDiff_const.mul (contDiff_norm_sq_sub_cd 3 x₀)).add contDiff_const
  have hu_hess : ∀ x, euclidHessian u x = (-(1 / (N : ℝ))) • 1 := fun x ↦ by
    rw [hu_eq, euclidHessian_add_const,
      hessianMatrix_smul_of_contDiffAt (-(1 / (2 * (N : ℝ))))
        (contDiff_norm_sq_sub_cd 2 x₀).contDiffAt,
      hessianMatrix_norm_sq_sub_cd, smul_smul]
    congr 1; field_simp [hN_pos.ne']
  have hswap := integral_mul_trace_newtonTensor_hessian_eq_swap Metric.isOpen_ball
    hu_cd.contDiffOn hu_cd.contDiffOn hη_cd hη_cs hη_sub 0
  have hlhs_swap : (∫ x in Metric.ball x₀ R,
        η x * (kwNewtonTensor 0 (euclidHessian u x) * euclidHessian u x).trace) =
      -(∫ x in Metric.ball x₀ R, η x) := by
    have htr : ∀ x,
        (kwNewtonTensor 0 (euclidHessian u x) * euclidHessian u x).trace = -1 := fun x ↦ by
      rw [kwNewtonTensor_zero, one_mul, hu_hess x, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul]
      field_simp [hN_pos.ne']
    simp_rw [htr, mul_neg_one, integral_neg]
  have hrhs_swap : (∫ x in Metric.ball x₀ R,
        u x * (kwNewtonTensor 0 (euclidHessian u x) * euclidHessian η x).trace) =
      ∫ x in Metric.ball x₀ R, u x * (euclidHessian η x).trace := by
    simp_rw [kwNewtonTensor_zero, one_mul]
  have hη_int_eq : (∫ x in Metric.ball x₀ R, η x) =
      ∫ x in Metric.ball x₀ R, u x * (-(euclidHessian η x).trace) := by
    rw [hlhs_swap, hrhs_swap] at hswap
    have hneg : ∫ x in Metric.ball x₀ R, u x * (-(euclidHessian η x).trace) =
        -(∫ x in Metric.ball x₀ R, u x * (euclidHessian η x).trace) := by
      simp_rw [mul_neg, integral_neg]
    linarith only [hswap, hneg]
  have hpt_trace : ∀ x ∈ Metric.ball x₀ R, -(euclidHessian η x).trace ≤ kHessianOp 1 W x := by
    intro x hx
    have hev : η =ᶠ[𝓝 x] (smoothPosPart ε ∘ fun y ↦ w y - 2 * ε) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      simp only [η, hy, ↓reduceIte, Function.comp_apply]
    rw [hessianMatrix_congr_cd hev,
      lpv_hessMat_comp_real (contDiff_smoothPosPart ε).contDiffAt
        (hw_cd2.sub contDiff_const).contDiffAt,
      deriv_smoothPosPart]
    have hw_sub : euclidHessian (fun y ↦ w y - 2 * ε) x =
        euclidHessian htilde x - euclidHessian W x := by
      have heq1 : (fun y ↦ w y - 2 * ε) = fun y ↦ w y + (-(2 * ε)) := funext fun y ↦ by ring
      rw [heq1, euclidHessian_add_const]
      exact hessianMatrix_sub_of_contDiffAt (hh_cd.of_le (by norm_num)).contDiffAt
        (hW_cd.of_le (by norm_num)).contDiffAt
    rw [hw_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      smul_eq_mul, smul_eq_mul]
    set θ : ℝ := smoothStep ε (w x - 2 * ε)
    set σ : ℝ := deriv (smoothStep ε) (w x - 2 * ε)
    have hθ := smoothStep_mem_Icc ε (w x - 2 * ε)
    have hσ : 0 ≤ σ := deriv_smoothStep_nonneg hε_pos (w x - 2 * ε)
    have hvec_nn : 0 ≤ (Matrix.vecMulVec (gradient (fun y ↦ w y - 2 * ε) x).ofLp
        (gradient (fun y ↦ w y - 2 * ε) x).ofLp).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have htr_h : 0 ≤ (euclidHessian htilde x).trace := by
      rw [← elemSymmMatrix_one h1N]
      exact ((isKAdmissibleMatrix_iff 1 _).mp (hh_adm x hx)).2 1 le_rfl le_rfl
    have htr_W : (euclidHessian W x).trace = kHessianOp 1 W x := by
      rw [kHessianOp_def, elemSymmMatrix_one h1N]
    have hSW_nn : 0 ≤ kHessianOp 1 W x := hS1W_nn x hx
    rw [htr_W]
    have h1 : 0 ≤ θ * (euclidHessian htilde x).trace := mul_nonneg hθ.1 htr_h
    have h2 : θ * kHessianOp 1 W x ≤ 1 * kHessianOp 1 W x :=
      mul_le_mul_of_nonneg_right hθ.2 hSW_nn
    have h3 : 0 ≤ σ * (Matrix.vecMulVec (gradient (fun y ↦ w y - 2 * ε) x).ofLp
        (gradient (fun y ↦ w y - 2 * ε) x).ofLp).trace := mul_nonneg hσ hvec_nn
    linarith
  have hpt_u : ∀ x ∈ Metric.ball x₀ R,
      u x * (-(euclidHessian η x).trace) ≤ (R ^ 2 / (2 * (N : ℝ))) * kHessianOp 1 W x := by
    intro x hx
    have hdist : ‖x - x₀‖ < R := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx
    have hsq_le : ‖x - x₀‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist.le 2
    have hu_nn : 0 ≤ u x := div_nonneg (by linarith) (by positivity)
    have hu_le : u x ≤ R ^ 2 / (2 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖x - x₀‖]) (by positivity)
    calc u x * (-(euclidHessian η x).trace)
        ≤ u x * kHessianOp 1 W x := mul_le_mul_of_nonneg_left (hpt_trace x hx) hu_nn
      _ ≤ (R ^ 2 / (2 * (N : ℝ))) * kHessianOp 1 W x :=
          mul_le_mul_of_nonneg_right hu_le (hS1W_nn x hx)
  have hHη_cont : Continuous (euclidHessian η) :=
    continuousOn_univ.mp
      (contDiffOn_hessianMatrix (n := 0) isOpen_univ hη_cd.contDiffOn).continuousOn
  have hlhs_int : IntegrableOn (fun x ↦ u x * (-(euclidHessian η x).trace)) (Metric.ball x₀ R) := by
    have htr_cont : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.trace :=
      (Matrix.traceLinearMap (Fin N) ℝ ℝ).continuous_of_finiteDimensional
    have hcont : Continuous (fun x ↦ u x * (-(euclidHessian η x).trace)) :=
      hu_cd.continuous.mul (htr_cont.comp hHη_cont).neg
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      Metric.ball_subset_closedBall
  have hη_le_rhs : (∫ x in Metric.ball x₀ R, η x) ≤ (R ^ 2 / (2 * (N : ℝ))) * I_W := by
    rw [hη_int_eq, ← integral_const_mul]
    exact setIntegral_mono_on hlhs_int (hS1W_int.const_mul _) measurableSet_ball hpt_u
  have hη_int : IntegrableOn η (Metric.ball x₀ R) :=
    (hη_cd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      Metric.ball_subset_closedBall
  have hf_le_η : (∫ x in Metric.ball x₀ R, f x) - 3 * ε * volume.real (Metric.ball x₀ R) ≤
      ∫ x in Metric.ball x₀ R, η x := by
    have hsub_int : (∫ x in Metric.ball x₀ R, (f x - 3 * ε)) =
        (∫ x in Metric.ball x₀ R, f x) - 3 * ε * volume.real (Metric.ball x₀ R) := by
      rw [integral_sub hf_int (integrableOn_const (hs := measure_ball_lt_top.ne)),
        setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hsub_int]
    refine setIntegral_mono_on (hf_int.sub (integrableOn_const (hs := measure_ball_lt_top.ne)))
      hη_int measurableSet_ball fun x hx ↦ ?_
    simp only [η, hx, ↓reduceIte, f]
    exact max_sub_three_mul_le_smoothPosPart_cd hε_pos
  have hcomb : (∫ x in Metric.ball x₀ R, f x) ≤
      (R ^ 2 / (2 * (N : ℝ))) * I_W + δ * volume.real (Metric.ball x₀ R) := by
    have h3 : 3 * ε = δ := by dsimp only [ε]; ring
    rw [h3] at hf_le_η
    linarith only [hf_le_η, hη_le_rhs]
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hvol_pos).le
  rw [setAverage_eq, smul_eq_mul]
  have hcoeff_eq : (volume.real (Metric.ball x₀ R))⁻¹ * ((R ^ 2 / (2 * (N : ℝ))) * I_W +
        δ * volume.real (Metric.ball x₀ R)) =
      C_dev * (I_W / R ^ ((N : ℝ) - 2)) + δ := by
    have hRN : R ^ N = R ^ 2 * R ^ ((N : ℝ) - 2) := by
      rw [← Real.rpow_natCast R N, ← Real.rpow_natCast R 2, ← Real.rpow_add hR]
      congr 1; ring
    rw [mul_add, mul_left_comm (volume.real (Metric.ball x₀ R))⁻¹ δ,
      inv_mul_cancel₀ hvol_pos.ne', mul_one, hvol_eq, hRN]
    dsimp only [C_dev]
    have hR2 : R ^ 2 ≠ 0 := (pow_pos hR 2).ne'
    have hRN2 : R ^ ((N : ℝ) - 2) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    field_simp [hR2, hRN2, hN_pos.ne', hω_pos.ne']
  linarith only [hdiv, hcoeff_eq]

private lemma avg_pos_sub_le_kHessian_ge2_all (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    ∃ C_dev : ℝ, 0 < C_dev ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
        ∀ {W htilde : EuclideanSpace ℝ (Fin N) → ℝ},
          ContDiff ℝ 3 W → ContDiff ℝ 3 htilde →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian W x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian htilde x)) →
          (∀ x ∈ Metric.sphere x₀ R, htilde x ≤ W x) →
          (⨍ x in Metric.ball x₀ R, max (htilde x - W x) 0) ≤
            C_dev * ((∫ x in Metric.ball x₀ R, kHessianOp k W x) /
              R ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
    linarith
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkN)
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω := volume_real_ball_pos_cd 0 one_pos
  set C_dev : ℝ := 1 + 1 / (ω * (Nat.choose N k : ℝ) * ((k : ℝ) - 1))
  have hC_ge1 : 1 ≤ C_dev := by
    dsimp only [C_dev]
    linarith [show (0 : ℝ) < 1 / (ω * (Nat.choose N k : ℝ) * ((k : ℝ) - 1)) by positivity]
  refine ⟨C_dev, by positivity, fun x₀ R hR W htilde hW_cd hh_cd hW_adm hh_adm hbdry ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (htilde x - W x) 0
  have hf_cont : Continuous f := (hh_cd.continuous.sub hW_cd.continuous).max continuous_const
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ le_max_right _ _
  have hvol_eq : volume.real (Metric.ball x₀ R) = R ^ N * ω := volume_real_ball_cd x₀ hR
  have hvol_pos : 0 < volume.real (Metric.ball x₀ R) := volume_real_ball_pos_cd x₀ hR
  have hSkW_cont : Continuous (fun x ↦ kHessianOp k W x) :=
    continuous_kHessianOp_cd (hW_cd.of_le (by norm_num))
  have hSkW_int : IntegrableOn (fun x ↦ kHessianOp k W x) (Metric.ball x₀ R) :=
    (hSkW_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      Metric.ball_subset_closedBall
  have hSkW_nn : ∀ x ∈ Metric.ball x₀ R, 0 ≤ kHessianOp k W x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hW_adm x hx)).2 k hk1 le_rfl
  set I_W : ℝ := ∫ x in Metric.ball x₀ R, kHessianOp k W x
  have hIW_nn : 0 ≤ I_W := setIntegral_nonneg measurableSet_ball hSkW_nn
  set μ : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict (Metric.ball x₀ R)
  have hμ_real_eq : ∀ s : ℝ, μ.real {a | s < f a} =
      volume.real {x ∈ Metric.ball x₀ R | s < f x} := fun s ↦ by
    have hms : MeasurableSet {a | s < f a} := (isOpen_lt continuous_const hf_cont).measurableSet
    rw [Measure.real, Measure.restrict_apply hms, Measure.real]
    congr 2; ext x; exact and_comm
  have htail : ∀ s : ℝ, 0 < s →
      μ.real {a | s < f a} ≤ I_W * R ^ (2 * k) / ((Nat.choose N k : ℝ) * s ^ k) := by
    intro s hs
    set t : ℝ := s / 2
    have ht_pos : 0 < t := half_pos hs
    let q : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ htilde x - t + (t / R ^ 2) * (‖x - x₀‖ ^ 2 - R ^ 2)
    have hq_cd : ContDiff ℝ 3 q :=
      (hh_cd.sub contDiff_const).add
        (contDiff_const.mul ((contDiff_norm_sq_sub_cd 3 x₀).sub contDiff_const))
    have hq_hess : ∀ x, euclidHessian q x = euclidHessian htilde x + (s / R ^ 2) • 1 := fun x ↦ by
      have heq1 : q = fun y ↦
          (htilde y + (t / R ^ 2) * ‖y - x₀‖ ^ 2) + (-t - (t / R ^ 2) * R ^ 2) := by
        ext y; dsimp only [q]; ring
      rw [heq1, euclidHessian_add_const,
        hessianMatrix_add_of_contDiffAt (hh_cd.of_le (by norm_num)).contDiffAt
          (contDiff_const.mul (contDiff_norm_sq_sub_cd 2 x₀)).contDiffAt,
        hessianMatrix_smul_of_contDiffAt (t / R ^ 2) (contDiff_norm_sq_sub_cd 2 x₀).contDiffAt,
        hessianMatrix_norm_sq_sub_cd, smul_smul]
      congr 2; dsimp only [t]; ring
    have hsR_nn : 0 ≤ s / R ^ 2 := by positivity
    have hq_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian q x) := fun x hx ↦ by
      rw [hq_hess x]
      exact isKAdmissibleMatrix_add hkN (hh_adm x hx)
        (isKAdmissibleMatrix_smul_one_nonneg_cd hsR_nn)
    have hq_lo : ∀ x ∈ Metric.ball x₀ R,
        (Nat.choose N k : ℝ) * (s / R ^ 2) ^ k ≤ kHessianOp k q x := fun x hx ↦ by
      rw [kHessianOp_def, hq_hess x]
      have hge := elemSymmMatrix_add_smul_one_ge hk1 hkN (hh_adm x hx) hsR_nn
      have hnn : 0 ≤ elemSymmMatrix k (euclidHessian htilde x) :=
        ((isKAdmissibleMatrix_iff k _).mp (hh_adm x hx)).2 k hk1 le_rfl
      linarith only [hge, hnn]
    set G : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Metric.ball x₀ R | W x < q x}
    have hG_sub_ball : G ⊆ Metric.ball x₀ R := fun _ hx ↦ hx.1
    have hG_open : IsOpen G :=
      Metric.isOpen_ball.inter (isOpen_lt hW_cd.continuous hq_cd.continuous)
    have hclG_sub_cl : closure G ⊆ Metric.closedBall x₀ R :=
      closure_minimal (hG_sub_ball.trans Metric.ball_subset_closedBall) isClosed_closedBall
    have hclG_le : ∀ x ∈ closure G, W x ≤ q x := fun x hx ↦
      closure_minimal (s := G) (fun _ hy ↦ hy.2.le)
        (isClosed_le hW_cd.continuous hq_cd.continuous) hx
    have hclG_sub_ball : closure G ⊆ Metric.ball x₀ R := fun x hx ↦ by
      have hdist : dist x x₀ ≤ R := Metric.mem_closedBall.mp (hclG_sub_cl hx)
      rcases lt_or_eq_of_le hdist with hlt | heq
      · exact Metric.mem_ball.mpr hlt
      · exfalso
        have hsph : x ∈ Metric.sphere x₀ R := Metric.mem_sphere.mpr heq
        have hnorm : ‖x - x₀‖ = R := by rw [← dist_eq_norm]; exact heq
        have hqx : q x = htilde x - t := by dsimp only [q]; rw [hnorm]; ring
        have hle1 : W x ≤ q x := hclG_le x hx
        have hle2 : htilde x ≤ W x := hbdry x hsph
        linarith only [hle1, hle2, hqx, ht_pos]
    have hclG_comp : IsCompact (closure G) :=
      (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hclG_sub_cl
    have hcomp_mass := integral_kHessianOp_le_of_lt_subset hk1 le_rfl hkN Metric.isOpen_ball
      hW_cd.contDiffOn hq_cd.contDiffOn hW_adm hq_adm hclG_comp hclG_sub_ball
    have hmass_le_IW : (∫ x in G, kHessianOp k W x) ≤ I_W :=
      setIntegral_mono_set hSkW_int
        ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hSkW_nn))
        (Eventually.of_forall hG_sub_ball)
    have hSkq_cont : Continuous (fun x ↦ kHessianOp k q x) :=
      continuous_kHessianOp_cd (hq_cd.of_le (by norm_num))
    have hSkq_int : IntegrableOn (fun x ↦ kHessianOp k q x) G :=
      (hSkq_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
        (hG_sub_ball.trans Metric.ball_subset_closedBall)
    have hG_fin : volume G ≠ ⊤ :=
      ((measure_mono hG_sub_ball).trans_lt measure_ball_lt_top).ne
    have hconst_le : (Nat.choose N k : ℝ) * (s / R ^ 2) ^ k * volume.real G ≤
        ∫ x in G, kHessianOp k q x := by
      have heq : ∫ _ in G, ((Nat.choose N k : ℝ) * (s / R ^ 2) ^ k) =
          (Nat.choose N k : ℝ) * (s / R ^ 2) ^ k * volume.real G := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← heq]
      exact setIntegral_mono_on (integrableOn_const (hs := hG_fin)) hSkq_int
        hG_open.measurableSet fun x hx ↦ hq_lo x hx.1
    have hsub_G : {x ∈ Metric.ball x₀ R | s < f x} ⊆ G := fun x hx ↦ by
      refine ⟨hx.1, ?_⟩
      have hpos : s < htilde x - W x := by
        have h1 : s < max (htilde x - W x) 0 := hx.2
        rcases lt_max_iff.mp h1 with h | h
        · exact h
        · linarith
      have hsq_nn : 0 ≤ (t / R ^ 2) * ‖x - x₀‖ ^ 2 := by positivity
      have hmulR : (t / R ^ 2) * (‖x - x₀‖ ^ 2 - R ^ 2) =
          (t / R ^ 2) * ‖x - x₀‖ ^ 2 - t := by
        field_simp [hR.ne']
      dsimp only [q]
      rw [hmulR]
      dsimp only [t] at *
      linarith
    have hvol_mono : volume.real {x ∈ Metric.ball x₀ R | s < f x} ≤ volume.real G :=
      measureReal_mono hsub_G hG_fin
    have hcoeff_pos : 0 < (Nat.choose N k : ℝ) * (s / R ^ 2) ^ k := by positivity
    have hbound1 : (Nat.choose N k : ℝ) * (s / R ^ 2) ^ k *
        volume.real {x ∈ Metric.ball x₀ R | s < f x} ≤ I_W :=
      (mul_le_mul_of_nonneg_left hvol_mono hcoeff_pos.le).trans
        (hconst_le.trans (hcomp_mass.trans hmass_le_IW))
    rw [hμ_real_eq s]
    have hdiv := (le_div_iff₀' hcoeff_pos).mpr hbound1
    have hsimp : I_W / ((Nat.choose N k : ℝ) * (s / R ^ 2) ^ k) =
        I_W * R ^ (2 * k) / ((Nat.choose N k : ℝ) * s ^ k) := by
      rw [div_pow, ← pow_mul]
      have hR2k : R ^ (2 * k) ≠ 0 := (pow_pos hR (2 * k)).ne'
      have hsk : s ^ k ≠ 0 := (pow_pos hs k).ne'
      field_simp [hchoose_pos.ne', hR2k, hsk]
    linarith only [hdiv, hsimp]
  have hf_int_μ : Integrable f μ :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      Metric.ball_subset_closedBall
  have hlayer : (∫ x in Metric.ball x₀ R, f x) = ∫ s in Set.Ioi 0, μ.real {a | s < f a} :=
    hf_int_μ.integral_eq_integral_meas_lt (Eventually.of_forall hf_nn)
  by_cases hIW0 : I_W = 0
  · have hzero : ∀ s ∈ Set.Ioi (0 : ℝ), μ.real {a | s < f a} = 0 := fun s hs ↦ by
      have h1 := htail s hs
      rw [hIW0, zero_mul, zero_div] at h1
      exact le_antisymm h1 measureReal_nonneg
    have hint0 : (∫ x in Metric.ball x₀ R, f x) = 0 := by
      rw [hlayer, setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
    rw [setAverage_eq, hint0, smul_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hIW_pos : 0 < I_W := lt_of_le_of_ne hIW_nn (Ne.symm hIW0)
  obtain ⟨xm, _, hxm⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hR.le) hf_cont.continuousOn
  set S_max : ℝ := max (f xm) 1
  have hSmax_pos : 0 < S_max := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hf_le_Smax : ∀ x ∈ Metric.ball x₀ R, f x ≤ S_max := fun x hx ↦
    (hxm (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)
  let gtail : ℝ → ℝ := fun s ↦ μ.real {a | s < f a}
  have hgtail_anti : Antitone gtail := fun a b hab ↦
    measureReal_mono (fun x hx ↦ lt_of_le_of_lt hab hx)
      (by
        change μ {x | a < f x} ≠ ⊤
        exact (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          (by simp [μ, measure_ball_lt_top])).ne)
  have hgtail_nn : ∀ s, 0 ≤ gtail s := fun _ ↦ measureReal_nonneg
  have hgtail_le_vol : ∀ s, gtail s ≤ volume.real (Metric.ball x₀ R) := fun s ↦ by
    rw [show gtail s = volume.real {x ∈ Metric.ball x₀ R | s < f x} from hμ_real_eq s]
    exact measureReal_mono (fun _ hx ↦ hx.1) measure_ball_lt_top.ne
  have hgtail_zero : ∀ s ∈ Set.Ioi S_max, gtail s = 0 := fun s hs ↦ by
    rw [show gtail s = volume.real {x ∈ Metric.ball x₀ R | s < f x} from hμ_real_eq s]
    have hemp : {x ∈ Metric.ball x₀ R | s < f x} = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx, hlt⟩
      exact not_le.mpr hlt ((hf_le_Smax x hx).trans (Set.mem_Ioi.mp hs).le)
    rw [hemp, measureReal_empty]
  have hgtail_int_Ioc : ∀ a b : ℝ, IntegrableOn gtail (Set.Ioc a b) := fun a b ↦
    Integrable.mono' (integrableOn_const (C := volume.real (Metric.ball x₀ R))
        (hs := measure_Ioc_lt_top.ne))
      hgtail_anti.measurable.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (hgtail_nn s)]; exact hgtail_le_vol s)
  have hgtail_int_tail : IntegrableOn gtail (Set.Ioi S_max) :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi S_max)).congr_fun
      (fun s hs ↦ (hgtail_zero s hs).symm) measurableSet_Ioi
  have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 S_max ∪ Set.Ioi S_max :=
    (Set.Ioc_union_Ioi_eq_Ioi hSmax_pos.le).symm
  have hlayer_Ioc : (∫ x in Metric.ball x₀ R, f x) = ∫ s in Set.Ioc 0 S_max, gtail s := by
    rw [hlayer]
    change ∫ s in Set.Ioi 0, gtail s = ∫ s in Set.Ioc 0 S_max, gtail s
    rw [hIoi_split, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hgtail_int_Ioc 0 S_max) hgtail_int_tail,
      setIntegral_congr_fun measurableSet_Ioi hgtail_zero, integral_zero, add_zero]
  set T : ℝ := (I_W / R ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (div_pos hIW_pos (Real.rpow_pos_of_pos hR _)) _
  have hbound_int : (∫ x in Metric.ball x₀ R, f x) ≤
      C_dev * T * volume.real (Metric.ball x₀ R) := by
    rw [hlayer_Ioc]
    by_cases hST : S_max ≤ T
    · have h1 : (∫ s in Set.Ioc 0 S_max, gtail s) ≤ S_max * volume.real (Metric.ball x₀ R) := by
        calc ∫ s in Set.Ioc 0 S_max, gtail s
            ≤ ∫ _ in Set.Ioc 0 S_max, volume.real (Metric.ball x₀ R) :=
              setIntegral_mono_on (hgtail_int_Ioc 0 S_max)
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                fun s _ ↦ hgtail_le_vol s
          _ = S_max * volume.real (Metric.ball x₀ R) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hSmax_pos.le, sub_zero]
      calc ∫ s in Set.Ioc 0 S_max, gtail s
          ≤ S_max * volume.real (Metric.ball x₀ R) := h1
        _ ≤ T * volume.real (Metric.ball x₀ R) := mul_le_mul_of_nonneg_right hST hvol_pos.le
        _ ≤ C_dev * T * volume.real (Metric.ball x₀ R) :=
            mul_le_mul_of_nonneg_right
              (by simpa [one_mul] using mul_le_mul_of_nonneg_right hC_ge1 hT_pos.le) hvol_pos.le
    · have hTS : T < S_max := lt_of_not_ge hST
      have hunion : Set.Ioc 0 S_max = Set.Ioc 0 T ∪ Set.Ioc T S_max :=
        (Set.Ioc_union_Ioc_eq_Ioc hT_pos.le hTS.le).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hgtail_int_Ioc 0 T) (hgtail_int_Ioc T S_max)]
      have hpart1 : (∫ s in Set.Ioc 0 T, gtail s) ≤ T * volume.real (Metric.ball x₀ R) := by
        calc ∫ s in Set.Ioc 0 T, gtail s
            ≤ ∫ _ in Set.Ioc 0 T, volume.real (Metric.ball x₀ R) :=
              setIntegral_mono_on (hgtail_int_Ioc 0 T)
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                fun s _ ↦ hgtail_le_vol s
          _ = T * volume.real (Metric.ball x₀ R) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT_pos.le, sub_zero]
      set A : ℝ := I_W * R ^ (2 * k) / (Nat.choose N k : ℝ)
      have hA_nn : 0 ≤ A := by positivity
      have hrpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (-(k : ℝ))) (Set.Icc T S_max) :=
        fun s hs ↦
          (Real.continuousAt_rpow_const s _
            (Or.inl (hT_pos.trans_le hs.1).ne')).continuousWithinAt
      have hrpow_int : IntegrableOn (fun s : ℝ ↦ A * s ^ (-(k : ℝ))) (Set.Ioc T S_max) :=
        ((hrpow_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul A
      have hpart2 : (∫ s in Set.Ioc T S_max, gtail s) ≤
          A * (T ^ (1 - (k : ℝ)) / ((k : ℝ) - 1)) := by
        have hmono : (∫ s in Set.Ioc T S_max, gtail s) ≤
            ∫ s in Set.Ioc T S_max, A * s ^ (-(k : ℝ)) := by
          refine setIntegral_mono_on (hgtail_int_Ioc T S_max) hrpow_int measurableSet_Ioc
            fun s hs ↦ ?_
          have hs_pos : 0 < s := hT_pos.trans hs.1
          have ht := htail s hs_pos
          have heq : I_W * R ^ (2 * k) / ((Nat.choose N k : ℝ) * s ^ k) =
              A * s ^ (-(k : ℝ)) := by
            dsimp only [A]
            rw [Real.rpow_neg hs_pos.le, Real.rpow_natCast, div_mul_eq_div_div, div_eq_mul_inv]
          linarith only [ht, heq]
        have heval : (∫ s in Set.Ioc T S_max, A * s ^ (-(k : ℝ))) =
            A * ((S_max ^ (-(k : ℝ) + 1) - T ^ (-(k : ℝ) + 1)) / (-(k : ℝ) + 1)) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hTS.le]
          congr 1
          refine integral_rpow (Or.inr ⟨?_, ?_⟩)
          · linarith
          · rw [Set.uIcc_of_le hTS.le]; simp [not_le.mpr hT_pos]
        have hfrac_le : (S_max ^ (-(k : ℝ) + 1) - T ^ (-(k : ℝ) + 1)) / (-(k : ℝ) + 1) ≤
            T ^ (1 - (k : ℝ)) / ((k : ℝ) - 1) := by
          have hexp : -(k : ℝ) + 1 = 1 - (k : ℝ) := by ring
          rw [hexp]
          have hrew : (S_max ^ (1 - (k : ℝ)) - T ^ (1 - (k : ℝ))) / (1 - (k : ℝ)) =
              (T ^ (1 - (k : ℝ)) - S_max ^ (1 - (k : ℝ))) / ((k : ℝ) - 1) := by
            have hne1 : (1 : ℝ) - (k : ℝ) ≠ 0 := by linarith
            have hne2 : (k : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hne1, hne2]; ring
          rw [hrew]
          exact div_le_div_of_nonneg_right
            (sub_le_self _ (Real.rpow_nonneg hSmax_pos.le _)) hkm1_pos.le
        exact hmono.trans (heval.le.trans (mul_le_mul_of_nonneg_left hfrac_le hA_nn))
      have hT_pow : T ^ (k : ℝ) = I_W / R ^ ((N : ℝ) - 2 * (k : ℝ)) := by
        dsimp only [T]
        rw [← Real.rpow_mul (div_nonneg hIW_nn (Real.rpow_nonneg hR.le _)),
          inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
      have hT_comb : (I_W / R ^ ((N : ℝ) - 2 * (k : ℝ))) * T ^ (1 - (k : ℝ)) = T := by
        rw [← hT_pow, ← Real.rpow_add hT_pos, show (k : ℝ) + (1 - (k : ℝ)) = 1 by ring,
          Real.rpow_one]
      have hpart2_eq : A * (T ^ (1 - (k : ℝ)) / ((k : ℝ) - 1)) =
          (1 / (ω * (Nat.choose N k : ℝ) * ((k : ℝ) - 1))) * T *
            volume.real (Metric.ball x₀ R) := by
        have hRN : R ^ N = R ^ (2 * k) * R ^ ((N : ℝ) - 2 * (k : ℝ)) := by
          rw [← Real.rpow_natCast R N, ← Real.rpow_natCast R (2 * k), ← Real.rpow_add hR]
          congr 1; push_cast; ring
        rw [hvol_eq, hRN]
        dsimp only [A]
        have hR2k : R ^ (2 * k) ≠ 0 := (pow_pos hR (2 * k)).ne'
        have hRN2k : R ^ ((N : ℝ) - 2 * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
        calc (I_W * R ^ (2 * k) / (Nat.choose N k : ℝ)) * (T ^ (1 - (k : ℝ)) / ((k : ℝ) - 1))
            = (I_W / R ^ ((N : ℝ) - 2 * (k : ℝ))) * T ^ (1 - (k : ℝ)) *
                (R ^ (2 * k) * R ^ ((N : ℝ) - 2 * (k : ℝ)) /
                  ((Nat.choose N k : ℝ) * ((k : ℝ) - 1))) := by
              field_simp [hRN2k, hchoose_pos.ne', hkm1_pos.ne']
          _ = T * (R ^ (2 * k) * R ^ ((N : ℝ) - 2 * (k : ℝ)) /
                ((Nat.choose N k : ℝ) * ((k : ℝ) - 1))) := by rw [hT_comb]
          _ = (1 / (ω * (Nat.choose N k : ℝ) * ((k : ℝ) - 1))) * T *
                (R ^ (2 * k) * R ^ ((N : ℝ) - 2 * (k : ℝ)) * ω) := by
              field_simp [hω_pos.ne', hchoose_pos.ne', hkm1_pos.ne']
      have htotal_eq : T * volume.real (Metric.ball x₀ R) +
            (1 / (ω * (Nat.choose N k : ℝ) * ((k : ℝ) - 1))) * T *
              volume.real (Metric.ball x₀ R) =
          C_dev * T * volume.real (Metric.ball x₀ R) := by
        dsimp only [C_dev]; ring
      linarith only [hpart1, hpart2, hpart2_eq, htotal_eq]
  rw [setAverage_eq, smul_eq_mul]
  have hdiv := mul_le_mul_of_nonneg_left hbound_int (inv_pos.mpr hvol_pos).le
  rwa [← mul_assoc, mul_comm (volume.real (Metric.ball x₀ R))⁻¹ (C_dev * T), mul_assoc,
    inv_mul_cancel₀ hvol_pos.ne', mul_one] at hdiv

/-- All-dimension $L^1$ deviation estimate ($1 \le k \le N$). -/
theorem avg_pos_sub_le_kHessian_rpow_all (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ C_dev : ℝ, 0 < C_dev ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
        ∀ {W htilde : EuclideanSpace ℝ (Fin N) → ℝ},
          ContDiff ℝ 3 W → ContDiff ℝ 3 htilde →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian W x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian htilde x)) →
          (∀ x ∈ Metric.sphere x₀ R, htilde x ≤ W x) →
          (⨍ x in Metric.ball x₀ R, max (htilde x - W x) 0) ≤
            C_dev * ((∫ x in Metric.ball x₀ R, kHessianOp k W x) /
              R ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹) := by
  by_cases hk : k = 1
  · subst hk
    obtain ⟨C, hC_pos, hC⟩ := avg_pos_sub_le_kHessian_k1_all N (by omega)
    refine ⟨C, hC_pos, fun x₀ R hR W htilde hW hh hW_adm hh_adm hbdry ↦ ?_⟩
    simpa [Nat.cast_one, inv_one, Real.rpow_one] using hC x₀ hR hW hh hW_adm hh_adm hbdry
  · exact avg_pos_sub_le_kHessian_ge2_all N k (by omega) hkN

end DeviationAll

/-! ### 2. All-Dimension Excess Decay and Interior Iteration -/

section ExcessAll

variable {N : ℕ}

/-- One-scale excess decay for all $1 \le k \le N$. -/
theorem excess_decay_one_step_all {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {lam C₀ C_dev : ℝ} (hlam : 8 ≤ lam) (hC₀ : 0 < C₀)
    (hosc :
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R δ_h : ℝ}, 0 < R → 0 ≤ δ_h →
        ∀ {h : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 3 h →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian h x)) →
          (∀ x ∈ Metric.ball x₀ R,
            ¬ IsStrictKAdmKW k (euclidHessian h x - δ_h • 1)) →
          (∀ x ∈ Metric.closedBall x₀ R, h x ≤ 0) →
          ∀ y₁ ∈ Metric.closedBall x₀ (R / lam), ∀ y₂ ∈ Metric.closedBall x₀ (R / lam),
            (-h y₁) - (-h y₂) ≤
              (1 / 2) * (⨍ x in Metric.ball x₀ R, (-h x)) + C₀ * R ^ 2 * δ_h)
    (hdev :
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
        ∀ {W htilde : EuclideanSpace ℝ (Fin N) → ℝ},
          ContDiff ℝ 3 W → ContDiff ℝ 3 htilde →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian W x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian htilde x)) →
          (∀ x ∈ Metric.sphere x₀ R, htilde x ≤ W x) →
          (⨍ x in Metric.ball x₀ R, max (htilde x - W x) 0) ≤
            C_dev * ((∫ x in Metric.ball x₀ R, kHessianOp k W x) /
              R ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹))
    {x₀ : EuclideanSpace ℝ (Fin N)} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    {W : EuclideanSpace ℝ (Fin N) → ℝ} (hW_cd : ContDiff ℝ 3 W)
    (hW_adm : ∀ x ∈ Metric.ball x₀ (ρ + σ), IsKAdmissibleMatrix k (euclidHessian W x)) :
    (⨍ x in Metric.ball x₀ (ρ / lam), (-W x - collarBallInf (fun y ↦ -W y) x₀ (ρ / lam))) ≤
      (1 / 2) * (⨍ x in Metric.ball x₀ ρ, (-W x - collarBallInf (fun y ↦ -W y) x₀ ρ)) +
        lam ^ N * C_dev *
          ((∫ x in Metric.ball x₀ ρ, kHessianOp k W x) /
            ρ ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹) := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_gt1 : 1 < lam := by linarith
  have hρ_div : 0 < ρ / lam := div_pos hρ hlam_pos
  have hρ_le : ρ / lam ≤ ρ := div_le_self hρ.le hlam_gt1.le
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -W x
  have hu_cont : Continuous u := hW_cd.continuous.neg
  set mρ : ℝ := collarBallInf u x₀ ρ
  set m_in : ℝ := collarBallInf u x₀ (ρ / lam)
  set Eρ : ℝ := ⨍ x in Metric.ball x₀ ρ, (u x - mρ)
  set I_rpow : ℝ :=
    ((∫ x in Metric.ball x₀ ρ, kHessianOp k W x) /
      ρ ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹)
  let W₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ W x + mρ
  have hW₁_cd : ContDiff ℝ 3 W₁ := hW_cd.add contDiff_const
  have hW₁_hess : ∀ x, euclidHessian W₁ x = euclidHessian W x := fun x ↦
    euclidHessian_add_const W mρ x
  have hW₁_adm : ∀ x ∈ Metric.ball x₀ (ρ + σ), IsKAdmissibleMatrix k (euclidHessian W₁ x) :=
    fun x hx ↦ by rw [hW₁_hess x]; exact hW_adm x hx
  have hW₁_adm_ρ : ∀ x ∈ Metric.ball x₀ ρ, IsKAdmissibleMatrix k (euclidHessian W₁ x) :=
    fun x hx ↦ hW₁_adm x (Metric.ball_subset_ball (by linarith) hx)
  have hW₁_np : ∀ x ∈ Metric.closedBall x₀ ρ, W₁ x ≤ 0 := fun x hx ↦ by
    have hle : mρ ≤ u x := collarBallInf_le hu_cont hx
    dsimp only [W₁, u] at *; linarith only [hle]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ_h : ℝ := ε / (3 + C₀ * ρ ^ 2)
  have hden_pos : 0 < 3 + C₀ * ρ ^ 2 := by positivity
  have hδh_pos : 0 < δ_h := div_pos hε hden_pos
  obtain ⟨h, hh_cd, hh_strict, hh_not, hh_np, hW₁_le_h, hh_bdry⟩ :=
    exists_approx_kHarmonic_replacement hk1 hkN hρ hσ hW₁_cd hW₁_adm hW₁_np hδh_pos
  have hh_adm : ∀ x ∈ Metric.ball x₀ ρ, IsKAdmissibleMatrix k (euclidHessian h x) :=
    fun x hx ↦ (hh_strict x hx).isKAdmissibleMatrix
  have havg_h : (⨍ x in Metric.ball x₀ ρ, (-h x)) ≤ Eρ + δ_h := by
    refine setAverage_add_const_le_cd hρ hh_cd.continuous.neg (hu_cont.sub continuous_const)
      fun x hx ↦ ?_
    have hle := hW₁_le_h x (Metric.ball_subset_closedBall hx)
    dsimp only [W₁, u] at *; linarith only [hle]
  set c_h : ℝ := collarBallInf (fun x ↦ -h x) x₀ (ρ / lam)
  obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := exists_eq_collarBallInf hh_cd.continuous.neg hρ_div.le
  have hch_osc : ∀ x ∈ Metric.closedBall x₀ (ρ / lam),
      (-h x) - c_h ≤ (1 / 2) * Eρ + (1 / 2 + C₀ * ρ ^ 2) * δ_h := fun x hx ↦ by
    have h1 := hosc x₀ hρ hδh_pos.le hh_cd hh_adm hh_not hh_np x hx y₂ hy₂_mem
    have hy₂_c : -h y₂ = c_h := hy₂_eq
    linarith only [h1, havg_h, hy₂_c]
  have hm_in_ge : c_h + mρ - δ_h ≤ m_in := by
    refine le_collarBallInf hρ_div.le fun y hy ↦ ?_
    have hy_ρ : y ∈ Metric.closedBall x₀ ρ := Metric.closedBall_subset_closedBall hρ_le hy
    have h1 : W₁ y - δ_h ≤ h y := hW₁_le_h y hy_ρ
    have h2 : c_h ≤ -h y := collarBallInf_le hh_cd.continuous.neg hy
    dsimp only [W₁, u] at *; linarith only [h1, h2]
  let htilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ h x - δ_h
  have hht_cd : ContDiff ℝ 3 htilde := hh_cd.sub contDiff_const
  have hht_adm : ∀ x ∈ Metric.ball x₀ ρ, IsKAdmissibleMatrix k (euclidHessian htilde x) :=
    fun x hx ↦ by
      have heq : htilde = fun y ↦ h y + (-δ_h) := funext fun y ↦ by dsimp only [htilde]; ring
      rw [heq, euclidHessian_add_const]
      exact hh_adm x hx
  have hht_bdry : ∀ x ∈ Metric.sphere x₀ ρ, htilde x ≤ W₁ x := fun x hx ↦ by
    have h1 := hh_bdry x hx; dsimp only [htilde]; linarith only [h1]
  have hdev_bd := hdev x₀ hρ hW₁_cd hht_cd hW₁_adm_ρ hht_adm hht_bdry
  have hSk_eq : (∫ x in Metric.ball x₀ ρ, kHessianOp k W₁ x) =
      ∫ x in Metric.ball x₀ ρ, kHessianOp k W x := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [kHessianOp_def, kHessianOp_def, hW₁_hess x]
  rw [hSk_eq] at hdev_bd
  have hdev_sub : (⨍ x in Metric.ball x₀ (ρ / lam), max (htilde x - W₁ x) 0) ≤
      lam ^ N * C_dev * I_rpow := by
    have hsub : (⨍ x in Metric.ball x₀ (ρ / lam), max (htilde x - W₁ x) 0) ≤
        (ρ / (ρ / lam)) ^ N * (⨍ x in Metric.ball x₀ ρ, max (htilde x - W₁ x) 0) :=
      avg_subball_le_cd hρ_div hρ_le
        ((hht_cd.continuous.sub hW₁_cd.continuous).max continuous_const)
        (fun _ _ ↦ le_max_right _ _)
    have hratio : ρ / (ρ / lam) = lam := by field_simp [hρ.ne', hlam_pos.ne']
    rw [hratio] at hsub
    calc (⨍ x in Metric.ball x₀ (ρ / lam), max (htilde x - W₁ x) 0)
        ≤ lam ^ N * (⨍ x in Metric.ball x₀ ρ, max (htilde x - W₁ x) 0) := hsub
      _ ≤ lam ^ N * (C_dev * I_rpow) := mul_le_mul_of_nonneg_left hdev_bd (by positivity)
      _ = lam ^ N * C_dev * I_rpow := by ring
  have hpt : ∀ x ∈ Metric.ball x₀ (ρ / lam),
      (u x - m_in) ≤ max (htilde x - W₁ x) 0 +
        ((1 / 2) * Eρ + (5 / 2 + C₀ * ρ ^ 2) * δ_h) := fun x hx ↦ by
    have hosc_x := hch_osc x (Metric.ball_subset_closedBall hx)
    have hmax : htilde x - W₁ x ≤ max (htilde x - W₁ x) 0 := le_max_left _ _
    dsimp only [htilde, W₁, u] at *
    linarith only [hm_in_ge, hosc_x, hmax]
  have havg_in : (⨍ x in Metric.ball x₀ (ρ / lam), (u x - m_in)) ≤
      (⨍ x in Metric.ball x₀ (ρ / lam), max (htilde x - W₁ x) 0) +
        ((1 / 2) * Eρ + (5 / 2 + C₀ * ρ ^ 2) * δ_h) :=
    setAverage_add_const_le_cd hρ_div (hu_cont.sub continuous_const)
      ((hht_cd.continuous.sub hW₁_cd.continuous).max continuous_const) hpt
  have herr_le : (5 / 2 + C₀ * ρ ^ 2) * δ_h ≤ ε := by
    have h1 : (5 / 2 + C₀ * ρ ^ 2) * δ_h ≤ (3 + C₀ * ρ ^ 2) * δ_h :=
      mul_le_mul_of_nonneg_right (by linarith) hδh_pos.le
    have h2 : (3 + C₀ * ρ ^ 2) * δ_h = ε := by
      dsimp only [δ_h]; exact mul_div_cancel₀ ε hden_pos.ne'
    linarith only [h1, h2]
  dsimp only [u, m_in, Eρ, I_rpow] at *
  linarith only [havg_in, hdev_sub, herr_le]

/-- One-step lower-infimum increment bound for continuous functions. -/
theorem m_step_le_all {lam : ℝ} (hlam : 8 ≤ lam) {x₀ : EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hρ : 0 < ρ) {W : EuclideanSpace ℝ (Fin N) → ℝ} (hW : Continuous W) :
    collarBallInf (fun y ↦ -W y) x₀ (ρ / lam) - collarBallInf (fun y ↦ -W y) x₀ ρ ≤
      lam ^ N * (⨍ x in Metric.ball x₀ ρ, (-W x - collarBallInf (fun y ↦ -W y) x₀ ρ)) := by
  have hlam_pos : 0 < lam := by linarith
  have hρ_div : 0 < ρ / lam := div_pos hρ hlam_pos
  have hρ_le : ρ / lam ≤ ρ := div_le_self hρ.le (by linarith)
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ -W y
  have hu : Continuous u := hW.neg
  have h1 : collarBallInf u x₀ (ρ / lam) - collarBallInf u x₀ ρ ≤
      ⨍ x in Metric.ball x₀ (ρ / lam), (u x - collarBallInf u x₀ ρ) :=
    setAverage_const_le_cd hρ_div (hu.sub continuous_const) fun x hx ↦
      sub_le_sub_right (collarBallInf_le hu (Metric.ball_subset_closedBall hx)) _
  have h2 : (⨍ x in Metric.ball x₀ (ρ / lam), (u x - collarBallInf u x₀ ρ)) ≤
      (ρ / (ρ / lam)) ^ N * (⨍ x in Metric.ball x₀ ρ, (u x - collarBallInf u x₀ ρ)) :=
    avg_subball_le_cd hρ_div hρ_le (hu.sub continuous_const) fun x hx ↦
      sub_nonneg.mpr (collarBallInf_le hu (Metric.ball_subset_closedBall hx))
  have hratio : ρ / (ρ / lam) = lam := by field_simp [hρ.ne', hlam_pos.ne']
  rw [hratio] at h2
  exact h1.trans h2

/-- Interior finite-scale excess iteration from scale `i` to `i + K`:
`m (i + K) - m i ≤ 2 C_λ (1/2)^i E_0 + 2 (C_λ + C_λ^2) C_dev ∑_{l < i + K} a_l`. -/
theorem interior_excess_iteration_all {i K : ℕ} {C_lam C_dev : ℝ}
    (hClam : 0 ≤ C_lam) (hCdev : 0 ≤ C_dev)
    {E m a : ℕ → ℝ} (hE_nn : ∀ j, 0 ≤ E j) (ha_nn : ∀ j, 0 ≤ a j)
    (hstepE : ∀ j < i + K, E (j + 1) ≤ (1 / 2) * E j + C_lam * C_dev * a j)
    (hstepM : ∀ j, i ≤ j → j < i + K → m (j + 1) - m j ≤ C_lam * E j) :
    m (i + K) - m i ≤ 2 * C_lam * (1 / 2 : ℝ) ^ i * E 0 +
      2 * (C_lam + C_lam ^ 2) * C_dev * ∑ l ∈ Finset.range (i + K), a l := by
  have hEi_le : E i ≤ (1 / 2 : ℝ) ^ i * E 0 +
      C_lam * C_dev * ∑ l ∈ Finset.range i, a l := by
    have hrec : ∀ p : ℕ, p ≤ i →
        E p ≤ (1 / 2 : ℝ) ^ p * E 0 + C_lam * C_dev * ∑ l ∈ Finset.range p, a l := by
      intro p hp
      induction p with
      | zero => simp
      | succ p ih =>
        have hp_lt : p < i + K := by omega
        have h1 := hstepE p hp_lt
        have h2 := ih (by omega)
        have hsum_nn : 0 ≤ C_lam * C_dev * ∑ l ∈ Finset.range p, a l :=
          mul_nonneg (mul_nonneg hClam hCdev) (Finset.sum_nonneg fun l _ ↦ ha_nn l)
        rw [pow_succ', Finset.sum_range_succ, mul_add]
        linarith
    exact hrec i le_rfl
  have hsum_half : (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, E (i + j) ≤
      E i - E (i + K) + C_lam * C_dev * ∑ j ∈ Finset.range K, a (i + j) := by
    have hpt : ∀ j ∈ Finset.range K,
        (1 / 2 : ℝ) * E (i + j) ≤ (E (i + j) - E (i + (j + 1))) + C_lam * C_dev * a (i + j) :=
      fun j hj ↦ by
        have hjK : i + j < i + K := by rw [Finset.mem_range] at hj; omega
        have h1 := hstepE (i + j) hjK
        rw [show i + (j + 1) = i + j + 1 by omega]
        linarith
    calc (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, E (i + j)
        = ∑ j ∈ Finset.range K, (1 / 2 : ℝ) * E (i + j) := Finset.mul_sum ..
      _ ≤ ∑ j ∈ Finset.range K, ((E (i + j) - E (i + (j + 1))) + C_lam * C_dev * a (i + j)) :=
          Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range K, (E (i + j) - E (i + (j + 1)))) +
            ∑ j ∈ Finset.range K, C_lam * C_dev * a (i + j) := Finset.sum_add_distrib
      _ = E i - E (i + K) + C_lam * C_dev * ∑ j ∈ Finset.range K, a (i + j) := by
          rw [Finset.sum_range_sub' (fun j ↦ E (i + j)) K, add_zero, ← Finset.mul_sum]
  have hsumE : ∑ j ∈ Finset.range K, E (i + j) ≤
      2 * E i + 2 * C_lam * C_dev * ∑ j ∈ Finset.range K, a (i + j) := by
    linarith only [hsum_half, hE_nn (i + K)]
  have htel : m (i + K) - m i ≤ C_lam * ∑ j ∈ Finset.range K, E (i + j) := by
    calc m (i + K) - m i
        = ∑ j ∈ Finset.range K, (m (i + (j + 1)) - m (i + j)) := by
          simpa using (Finset.sum_range_sub (fun j ↦ m (i + j)) K).symm
      _ ≤ ∑ j ∈ Finset.range K, C_lam * E (i + j) :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [show i + (j + 1) = i + j + 1 by omega]
            exact hstepM (i + j) (by omega) (by rw [Finset.mem_range] at hj; omega)
      _ = C_lam * ∑ j ∈ Finset.range K, E (i + j) := (Finset.mul_sum ..).symm
  have ha_split : (∑ l ∈ Finset.range i, a l) + ∑ j ∈ Finset.range K, a (i + j) =
      ∑ l ∈ Finset.range (i + K), a l := by
    have hsplit : ∀ K' : ℕ, ∑ l ∈ Finset.range (i + K'), a l =
        (∑ l ∈ Finset.range i, a l) + ∑ j ∈ Finset.range K', a (i + j) := by
      intro K'
      induction K' with
      | zero => simp
      | succ K' ih =>
        rw [← add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    exact (hsplit K).symm
  have hmulE := mul_le_mul_of_nonneg_left hsumE hClam
  have hmulEi := mul_le_mul_of_nonneg_left hEi_le (mul_nonneg two_pos.le hClam)
  have h2c : 2 * (C_lam + C_lam ^ 2) * C_dev =
      2 * C_lam * C_dev + 2 * C_lam * (C_lam * C_dev) := by ring
  have hexpE : C_lam * (2 * E i + 2 * C_lam * C_dev * ∑ j ∈ Finset.range K, a (i + j)) =
      2 * C_lam * E i + 2 * C_lam * (C_lam * C_dev) * ∑ j ∈ Finset.range K, a (i + j) := by ring
  have hexpEi :
      2 * C_lam * ((1 / 2 : ℝ) ^ i * E 0 + C_lam * C_dev * ∑ l ∈ Finset.range i, a l) =
      2 * C_lam * (1 / 2 : ℝ) ^ i * E 0 +
        2 * C_lam * (C_lam * C_dev) * ∑ l ∈ Finset.range i, a l := by
    ring
  have hsum_combine :
      2 * C_lam * (C_lam * C_dev) * ∑ l ∈ Finset.range i, a l +
        2 * C_lam * (C_lam * C_dev) * ∑ j ∈ Finset.range K, a (i + j) =
      2 * C_lam * (C_lam * C_dev) * ∑ l ∈ Finset.range (i + K), a l := by
    rw [← mul_add, ha_split]
  have hrem_nn : 0 ≤ 2 * C_lam * C_dev * ∑ l ∈ Finset.range (i + K), a l :=
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hClam) hCdev)
      (Finset.sum_nonneg fun l _ ↦ ha_nn l)
  linarith [h2c, hexpE, hexpEi, hsum_combine, hrem_nn]

/-- All-dimension dyadic Wolff integral covering for an interior ball $B(x_0, \lambda R_0)$:
bounds $\sum_{j < J} a_W(j)$ by a dimensional multiple of
$\int_{r_0}^{\lambda R_0} \mathcal{W}\text{-integrand}\,dt$, for all $1 \le k \le N$. -/
theorem sum_scales_le_wolff_all {k : ℕ} (hk1 : 1 ≤ k) (_hkN : k ≤ N)
    {lam R₀ : ℝ} (hlam : 8 ≤ lam) (hR₀ : 0 < R₀)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cd : ContDiff ℝ 3 v)
    (x₀ : EuclideanSpace ℝ (Fin N))
    (hv_adm : ∀ x ∈ Metric.ball x₀ (lam * R₀), IsKAdmissibleMatrix k (euclidHessian v x))
    {J : ℕ} :
    let ρ : ℕ → ℝ := fun j ↦ R₀ / lam ^ j
    let a_v : ℕ → ℝ := fun j ↦
      ((∫ x in Metric.ball x₀ (ρ j), kHessianOp k v x) /
        (ρ j) ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹)
    let c_step : ℝ :=
      ((lam - 1) / lam) / (max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1) ^ ((k : ℝ)⁻¹)
    let μ_v : Measure (EuclideanSpace ℝ (Fin N)) :=
      volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)
    ENNReal.ofReal (∑ j ∈ Finset.range J, a_v j) ≤
      ENNReal.ofReal c_step⁻¹ *
        ∫⁻ t in Set.Ioc (R₀ / lam ^ J) (lam * R₀),
          TauCeti.wolffIntegrand μ_v
            (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t := by
  intro ρ a_v c_step μ_v
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
  have hlam_pos : 0 < lam := by linarith
  have hlam_gt1 : 1 < lam := by linarith
  have hmax_pos : 0 < max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc_pos : 0 < c_step := by
    dsimp only [c_step]
    exact div_pos (div_pos (by linarith) hlam_pos) (Real.rpow_pos_of_pos hmax_pos _)
  have hρ_pos : ∀ j : ℕ, 0 < ρ j := fun j ↦ div_pos hR₀ (pow_pos hlam_pos j)
  have hρ_le_R₀ : ∀ j : ℕ, ρ j ≤ R₀ := fun j ↦
    div_le_self hR₀.le (one_le_pow₀ hlam_gt1.le)
  have hSkv_cont : Continuous (fun x ↦ kHessianOp k v x) :=
    continuous_kHessianOp_cd (hv_cd.of_le (by norm_num))
  have hSkv_nn : ∀ x ∈ Metric.ball x₀ (lam * R₀), 0 ≤ kHessianOp k v x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hv_adm x hx)).2 k hk1 le_rfl
  have hμv_ball : ∀ r : ℝ, r ≤ lam * R₀ → μ_v (Metric.ball x₀ r) =
      ENNReal.ofReal (∫ x in Metric.ball x₀ r, kHessianOp k v x) := fun r hr ↦ by
    have hint : IntegrableOn (fun x ↦ kHessianOp k v x) (Metric.ball x₀ r) :=
      (hSkv_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
        Metric.ball_subset_closedBall
    rw [show μ_v (Metric.ball x₀ r) =
        (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)) (Metric.ball x₀ r) from rfl,
      withDensity_apply _ measurableSet_ball]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦
        hSkv_nn x (Metric.ball_subset_ball hr hx)))).symm
  have hexp1 : 2 * (k : ℝ) / ((k : ℝ) + 1) * ((k : ℝ) + 1) - (N : ℝ) =
      -(((N : ℝ) - 2 * (k : ℝ))) := by
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hk1_ne]; ring
  have hexp2 : 1 / (((k : ℝ) + 1) - 1) = (k : ℝ)⁻¹ := by simp
  have ha_nn : ∀ j : ℕ, 0 ≤ a_v j := fun j ↦ by
    have hI_nn : 0 ≤ ∫ x in Metric.ball x₀ (ρ j), kHessianOp k v x :=
      setIntegral_nonneg measurableSet_ball fun x hx ↦
        hSkv_nn x (Metric.ball_subset_ball (by nlinarith [hρ_le_R₀ j, hlam_gt1]) hx)
    exact Real.rpow_nonneg (div_nonneg hI_nn (Real.rpow_nonneg (hρ_pos j).le _)) _
  let S : ℕ → Set ℝ := fun j ↦ Set.Ioc (ρ j) (lam * ρ j)
  have hS_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) S := by
    have hlt_disj : ∀ ⦃a b : ℕ⦄, a < b → Disjoint (S a) (S b) := fun a b hab ↦ by
      rw [Set.disjoint_left]
      intro t hta htb
      have h1 : lam ^ (a + 1) ≤ lam ^ b := pow_le_pow_right₀ hlam_gt1.le hab
      have hb1 : 1 ≤ b := by omega
      have h2 : lam * ρ b ≤ ρ a := by
        dsimp only [ρ]
        rw [show lam * (R₀ / lam ^ b) = R₀ / lam ^ (b - 1) by
          nth_rw 1 [← Nat.sub_add_cancel hb1, pow_add, pow_one]
          field_simp [hlam_pos.ne']]
        exact div_le_div_of_nonneg_left hR₀.le (pow_pos hlam_pos a)
          (pow_le_pow_right₀ hlam_gt1.le (by omega))
      linarith [hta.1, htb.2]
    intro i _ j _ hij
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt_disj hlt
    · exact (hij rfl).elim
    · exact (hlt_disj hgt).symm
  have hS_sub : ∀ j ∈ Finset.range J, S j ⊆ Set.Ioc (R₀ / lam ^ J) (lam * R₀) := fun j hj ↦ by
    have hj_lt : j < J := Finset.mem_range.mp hj
    intro t ⟨ht_lo, ht_hi⟩
    refine ⟨lt_of_le_of_lt ?_ ht_lo, ht_hi.trans ?_⟩
    · exact div_le_div_of_nonneg_left hR₀.le (pow_pos hlam_pos j)
        (pow_le_pow_right₀ hlam_gt1.le hj_lt.le)
    · exact mul_le_mul_of_nonneg_left (hρ_le_R₀ j) hlam_pos.le
  have hstep_j : ∀ j ∈ Finset.range J, ENNReal.ofReal (c_step * a_v j) ≤
      ∫⁻ t in S j,
        TauCeti.wolffIntegrand μ_v
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t := fun j _ ↦ by
    set ρj : ℝ := ρ j
    have hρj_pos : 0 < ρj := hρ_pos j
    have hlen : lam * ρj - ρj = (lam - 1) * ρj := by ring
    have hvol_S : volume (S j) = ENNReal.ofReal ((lam - 1) * ρj) := by
      rw [Real.volume_Ioc, hlen]
    have hle_pt : ∀ t ∈ S j, ENNReal.ofReal (a_v j * c_step) ≤
        TauCeti.wolffIntegrand μ_v
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t *
          ENNReal.ofReal ((lam - 1) * ρj) := fun t ⟨ht_lo, ht_hi⟩ ↦ by
      have ht_pos : 0 < t := hρj_pos.trans ht_lo
      have ht_le : t ≤ lam * ρj := ht_hi
      have ht_max : t ≤ lam * R₀ := ht_hi.trans (mul_le_mul_of_nonneg_left (hρ_le_R₀ j) hlam_pos.le)
      have hIt_nn : 0 ≤ ∫ x in Metric.ball x₀ t, kHessianOp k v x :=
        setIntegral_nonneg measurableSet_ball fun x hx ↦
          hSkv_nn x (Metric.ball_subset_ball ht_max hx)
      have hIj_nn : 0 ≤ ∫ x in Metric.ball x₀ ρj, kHessianOp k v x :=
        setIntegral_nonneg measurableSet_ball fun x hx ↦
          hSkv_nn x (Metric.ball_subset_ball (by nlinarith [hρ_le_R₀ j, hlam_gt1]) hx)
      have hI_mono : (∫ x in Metric.ball x₀ ρj, kHessianOp k v x) ≤
          ∫ x in Metric.ball x₀ t, kHessianOp k v x :=
        setIntegral_mono_set
          ((hSkv_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ t)).mono_set
            Metric.ball_subset_closedBall)
          ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦
            hSkv_nn x (Metric.ball_subset_ball ht_max hx)))
          (Eventually.of_forall (Metric.ball_subset_ball ht_lo.le))
      have hpow_le : t ^ ((N : ℝ) - 2 * (k : ℝ)) ≤
          max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1 * ρj ^ ((N : ℝ) - 2 * (k : ℝ)) := by
        by_cases hexp : 0 ≤ (N : ℝ) - 2 * (k : ℝ)
        · calc t ^ ((N : ℝ) - 2 * (k : ℝ))
              ≤ (lam * ρj) ^ ((N : ℝ) - 2 * (k : ℝ)) :=
                Real.rpow_le_rpow ht_pos.le ht_le hexp
            _ = lam ^ ((N : ℝ) - 2 * (k : ℝ)) * ρj ^ ((N : ℝ) - 2 * (k : ℝ)) :=
                Real.mul_rpow hlam_pos.le hρj_pos.le
            _ ≤ max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1 * ρj ^ ((N : ℝ) - 2 * (k : ℝ)) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρj_pos.le _)
        · push Not at hexp
          calc t ^ ((N : ℝ) - 2 * (k : ℝ))
              ≤ ρj ^ ((N : ℝ) - 2 * (k : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hρj_pos ht_lo.le hexp.le
            _ ≤ max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1 * ρj ^ ((N : ℝ) - 2 * (k : ℝ)) :=
                le_mul_of_one_le_left (Real.rpow_nonneg hρj_pos.le _) (le_max_right _ _)
      have hquot_le : (∫ x in Metric.ball x₀ ρj, kHessianOp k v x) /
            (max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1 * ρj ^ ((N : ℝ) - 2 * (k : ℝ))) ≤
          (∫ x in Metric.ball x₀ t, kHessianOp k v x) / t ^ ((N : ℝ) - 2 * (k : ℝ)) :=
        (div_le_div_of_nonneg_right hI_mono (by positivity)).trans
          (div_le_div_of_nonneg_left hIt_nn (Real.rpow_pos_of_pos ht_pos _) hpow_le)
      have hrpow_eq : ((∫ x in Metric.ball x₀ ρj, kHessianOp k v x) /
            (max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1 * ρj ^ ((N : ℝ) - 2 * (k : ℝ)))) ^
            ((k : ℝ)⁻¹) =
          a_v j / (max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1) ^ ((k : ℝ)⁻¹) := by
        dsimp only [a_v, ρj]
        rw [mul_comm (max _ 1), ← div_div,
          Real.div_rpow (div_nonneg hIj_nn (Real.rpow_nonneg hρj_pos.le _)) hmax_pos.le]
      have hnum_le : a_v j / (max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1) ^ ((k : ℝ)⁻¹) ≤
          ((∫ x in Metric.ball x₀ t, kHessianOp k v x) /
            t ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹) := by
        rw [← hrpow_eq]
        exact Real.rpow_le_rpow (div_nonneg hIj_nn (by positivity)) hquot_le hinv_nn
      have hreal_pt : a_v j * c_step ≤
          (((∫ x in Metric.ball x₀ t, kHessianOp k v x) /
            t ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹) / t) * ((lam - 1) * ρj) := by
        have h1 : a_v j * c_step =
            (a_v j / (max (lam ^ ((N : ℝ) - 2 * (k : ℝ))) 1) ^ ((k : ℝ)⁻¹)) /
              (lam * ρj) * ((lam - 1) * ρj) := by
          dsimp only [c_step]
          have hρj_ne : ρj ≠ 0 := hρj_pos.ne'
          have hlam_ne : lam ≠ 0 := hlam_pos.ne'
          field_simp [hρj_ne, hlam_ne]
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (by nlinarith [hρj_pos, hlam_gt1])
        exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg (div_nonneg hIt_nn
            (Real.rpow_nonneg ht_pos.le _)) _) ht_pos ht_le)
      have hW_eval : TauCeti.wolffIntegrand μ_v (2 * (k : ℝ) / ((k : ℝ) + 1))
            ((k : ℝ) + 1) (N : ℝ) x₀ t =
          ENNReal.ofReal
            ((((∫ x in Metric.ball x₀ t, kHessianOp k v x) /
              t ^ ((N : ℝ) - 2 * (k : ℝ))) ^ ((k : ℝ)⁻¹)) / t) := by
        rw [TauCeti.wolffIntegrand_def, hμv_ball t ht_max, hexp1, Real.rpow_neg ht_pos.le,
          hexp2, ← ENNReal.ofReal_mul hIt_nn, ← div_eq_mul_inv,
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg hIt_nn (Real.rpow_nonneg ht_pos.le _)) hinv_nn,
          ← ENNReal.ofReal_div_of_pos ht_pos]
      rw [hW_eval, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal_pt
    have hvol_pos_ne : ENNReal.ofReal ((lam - 1) * ρj) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by nlinarith [hρj_pos, hlam_gt1])).ne'
    have hconst : ENNReal.ofReal (c_step * a_v j) =
        ∫⁻ _ in S j, ENNReal.ofReal (a_v j * c_step) / ENNReal.ofReal ((lam - 1) * ρj) := by
      rw [setLIntegral_const, hvol_S, ENNReal.div_mul_cancel hvol_pos_ne ENNReal.ofReal_ne_top,
        mul_comm (a_v j)]
    rw [hconst]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    exact ENNReal.div_le_of_le_mul (hle_pt t ht)
  have hsum : ENNReal.ofReal (c_step * ∑ j ∈ Finset.range J, a_v j) ≤
      ∫⁻ t in Set.Ioc (R₀ / lam ^ J) (lam * R₀),
        TauCeti.wolffIntegrand μ_v
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t := by
    calc ENNReal.ofReal (c_step * ∑ j ∈ Finset.range J, a_v j)
        = ENNReal.ofReal (∑ j ∈ Finset.range J, c_step * a_v j) := by rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range J, ENNReal.ofReal (c_step * a_v j) :=
          ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg hc_pos.le (ha_nn j)
      _ ≤ ∑ j ∈ Finset.range J, ∫⁻ t in S j,
            TauCeti.wolffIntegrand μ_v
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t :=
          Finset.sum_le_sum hstep_j
      _ = ∫⁻ t in ⋃ j ∈ Finset.range J, S j,
            TauCeti.wolffIntegrand μ_v
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t :=
          (lintegral_biUnion_finset hS_disj (fun _ _ ↦ measurableSet_Ioc) _).symm
      _ ≤ ∫⁻ t in Set.Ioc (R₀ / lam ^ J) (lam * R₀),
            TauCeti.wolffIntegrand μ_v
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t :=
          lintegral_mono_set (Set.iUnion₂_subset hS_sub)
  have hbd := mul_le_mul_of_nonneg_left hsum (zero_le (a := ENNReal.ofReal c_step⁻¹))
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), ← mul_assoc,
    inv_mul_cancel₀ hc_pos.ne', one_mul] at hbd
  exact hbd

end ExcessAll

end TauCeti.PDE

end
