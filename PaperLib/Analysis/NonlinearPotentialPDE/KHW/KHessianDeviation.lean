/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCompare
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCollar
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Deviation Estimate for $k$-Admissible Functions

Establishes the subcritical and critical ($1 \le k$, $2k \le N$) $L^1$ deviation bound comparing
two smooth $k$-admissible functions $W, \tilde{h} \in C^3(\mathbb{R}^N)$ with
$\tilde{h} \le W$ on $\partial B(x_0, R)$:
$$\fint_{B(x_0, R)} \max(\tilde{h} - W, 0)
  \le C_{\mathrm{dev}}(N, k)
    \left(\frac{1}{R^{N - 2k}} \int_{B(x_0, R)} S_k(D^2 W)\right)^{1/k}.$$

For $k = 1$ ($N \ge 2$) the proof uses integration by parts against the quadratic Green barrier
$(R^2 - \|x - x_0\|^2)/(2N)$ and a smooth positive-part cutoff without dominated convergence.
For $k \ge 2$ ($2k \le N$) the proof combines the smooth total-mass comparison theorem with
quadratic level test functions and the layer-cake formula.

## Main declarations

* `TauCeti.PDE.avg_pos_sub_le_kHessian_rpow`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Private Helpers -/

section Helpers

variable {N : ℕ}

private lemma volume_real_ball_d (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) =
      r ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

private lemma volume_real_ball_pos_d (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball x₀ r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne

private lemma contDiff_norm_sq_sub_d (n : WithTop ℕ∞) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) =
      fun x ↦ ∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i (x - x₀)) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2

private lemma hessianMatrix_norm_sq_sub_d (x₀ x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y - x₀‖ ^ 2) x = (2 : ℝ) • 1 := by
  have h1 := hessianMatrix_comp_norm_sq (g := id) x₀ x contDiff_id.contDiffAt
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun _ ↦ by simp
  have hd2 : deriv (deriv (id : ℝ → ℝ)) (‖x - x₀‖ ^ 2) = 0 := by rw [hd1, deriv_const]
  rw [hd2, hd1] at h1
  simpa [mul_zero, zero_smul, add_zero, mul_one] using h1

private lemma hessianMatrix_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin N) → ℝ}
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

private lemma continuous_kHessianOp_d {j : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (fun x ↦ kHessianOp j v x) := by
  have heq : (fun x ↦ kHessianOp j v x) = fun x ↦ elemSymmMatrix j (euclidHessian v x) :=
    funext fun x ↦ kHessianOp_def j v x
  rw [heq]
  have hhess : Continuous (euclidHessian v) :=
    continuousOn_univ.mp
      (contDiffOn_hessianMatrix (n := 0) isOpen_univ hv.contDiffOn).continuousOn
  exact (contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) j).continuous.comp hhess

private lemma max_sub_three_mul_le_smoothPosPart {ε t : ℝ} (hε : 0 < ε) :
    max t 0 - 3 * ε ≤ smoothPosPart ε (t - 2 * ε) := by
  by_cases ht : 3 * ε ≤ t
  · have hge : ε ≤ t - 2 * ε := by linarith
    rw [smoothPosPart_eq_self_of_le hε hge, max_eq_left (by linarith)]
    linarith
  · have hmax : max t 0 ≤ 3 * ε := max_le (by linarith) (by positivity)
    linarith [smoothPosPart_nonneg hε (t - 2 * ε)]

private lemma isKAdmissibleMatrix_smul_one_nonneg {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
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

end Helpers

/-! ### 2. Case $k = 1$ ($N \ge 2$) via Green Barrier Integration by Parts -/

section CaseK1

private lemma avg_pos_sub_le_kHessian_k1 (N : ℕ) (h2N : 2 ≤ N) :
    ∃ C_dev : ℝ, 0 < C_dev ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
        ∀ {W htilde : EuclideanSpace ℝ (Fin N) → ℝ},
          ContDiff ℝ 3 W → ContDiff ℝ 3 htilde →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix 1 (euclidHessian W x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix 1 (euclidHessian htilde x)) →
          (∀ x ∈ Metric.sphere x₀ R, htilde x ≤ W x) →
          (⨍ x in Metric.ball x₀ R, max (htilde x - W x) 0) ≤
            C_dev * ((∫ x in Metric.ball x₀ R, kHessianOp 1 W x) / R ^ (N - 2)) := by
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω := volume_real_ball_pos_d 0 one_pos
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
    continuous_kHessianOp_d (hW_cd.of_le (by norm_num))
  have hS1W_int : IntegrableOn (fun x ↦ kHessianOp 1 W x) (Metric.ball x₀ R) :=
    (hS1W_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      Metric.ball_subset_closedBall
  have hS1W_nn : ∀ x ∈ Metric.ball x₀ R, 0 ≤ kHessianOp 1 W x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff 1 _).mp (hW_adm x hx)).2 1 le_rfl le_rfl
  have hvol_eq : volume.real (Metric.ball x₀ R) = R ^ N * ω := volume_real_ball_d x₀ hR
  have hvol_pos : 0 < volume.real (Metric.ball x₀ R) := volume_real_ball_pos_d x₀ hR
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
    exact (contDiff_const.mul (contDiff_norm_sq_sub_d 3 x₀)).add contDiff_const
  have hu_hess : ∀ x, euclidHessian u x = (-(1 / (N : ℝ))) • 1 := fun x ↦ by
    rw [hu_eq, euclidHessian_add_const,
      hessianMatrix_smul_of_contDiffAt (-(1 / (2 * (N : ℝ))))
        (contDiff_norm_sq_sub_d 2 x₀).contDiffAt,
      hessianMatrix_norm_sq_sub_d, smul_smul]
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
    rw [hessianMatrix_congr_of_eventuallyEq hev,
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
      rw [← elemSymmMatrix_one (by omega : 1 ≤ N)]
      exact ((isKAdmissibleMatrix_iff 1 _).mp (hh_adm x hx)).2 1 le_rfl le_rfl
    have htr_W : (euclidHessian W x).trace = kHessianOp 1 W x := by
      rw [kHessianOp_def, elemSymmMatrix_one (by omega : 1 ≤ N)]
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
    exact max_sub_three_mul_le_smoothPosPart hε_pos
  have hcomb : (∫ x in Metric.ball x₀ R, f x) ≤
      (R ^ 2 / (2 * (N : ℝ))) * I_W + δ * volume.real (Metric.ball x₀ R) := by
    have h3 : 3 * ε = δ := by dsimp only [ε]; ring
    rw [h3] at hf_le_η
    linarith only [hf_le_η, hη_le_rhs]
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hvol_pos).le
  rw [setAverage_eq, smul_eq_mul]
  have hcoeff_eq : (volume.real (Metric.ball x₀ R))⁻¹ * ((R ^ 2 / (2 * (N : ℝ))) * I_W +
        δ * volume.real (Metric.ball x₀ R)) =
      C_dev * (I_W / R ^ (N - 2)) + δ := by
    have hRN : R ^ N = R ^ 2 * R ^ (N - 2) := by rw [← pow_add, show 2 + (N - 2) = N by omega]
    rw [mul_add, mul_left_comm (volume.real (Metric.ball x₀ R))⁻¹ δ,
      inv_mul_cancel₀ hvol_pos.ne', mul_one, hvol_eq, hRN]
    dsimp only [C_dev]
    have hR2 : R ^ 2 ≠ 0 := (pow_pos hR 2).ne'
    have hRN2 : R ^ (N - 2) ≠ 0 := (pow_pos hR (N - 2)).ne'
    field_simp [hR2, hRN2, hN_pos.ne', hω_pos.ne']
  linarith only [hdiv, hcoeff_eq]

end CaseK1

/-! ### 3. Case $k \ge 2$ ($2k \le N$) via Layercake and Mass Comparison -/

section CaseKGe2

private lemma avg_pos_sub_le_kHessian_ge2 (N k : ℕ) (hk2 : 2 ≤ k) (h2k : 2 * k ≤ N) :
    ∃ C_dev : ℝ, 0 < C_dev ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
        ∀ {W htilde : EuclideanSpace ℝ (Fin N) → ℝ},
          ContDiff ℝ 3 W → ContDiff ℝ 3 htilde →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian W x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian htilde x)) →
          (∀ x ∈ Metric.sphere x₀ R, htilde x ≤ W x) →
          (⨍ x in Metric.ball x₀ R, max (htilde x - W x) 0) ≤
            C_dev * ((∫ x in Metric.ball x₀ R, kHessianOp k W x) / R ^ (N - 2 * k)) ^
              ((k : ℝ)⁻¹) := by
  have hk1 : 1 ≤ k := by omega
  have hkN : k ≤ N := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
    linarith
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkN)
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω := volume_real_ball_pos_d 0 one_pos
  set C_dev : ℝ := 1 + 1 / (ω * (Nat.choose N k : ℝ) * ((k : ℝ) - 1))
  have hC_ge1 : 1 ≤ C_dev := by
    dsimp only [C_dev]; linarith [show (0 : ℝ) < 1 / (ω * (Nat.choose N k : ℝ) * ((k : ℝ) - 1))
      by positivity]
  refine ⟨C_dev, by positivity, fun x₀ R hR W htilde hW_cd hh_cd hW_adm hh_adm hbdry ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (htilde x - W x) 0
  have hf_cont : Continuous f := (hh_cd.continuous.sub hW_cd.continuous).max continuous_const
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ le_max_right _ _
  have hvol_eq : volume.real (Metric.ball x₀ R) = R ^ N * ω := volume_real_ball_d x₀ hR
  have hvol_pos : 0 < volume.real (Metric.ball x₀ R) := volume_real_ball_pos_d x₀ hR
  have hSkW_cont : Continuous (fun x ↦ kHessianOp k W x) :=
    continuous_kHessianOp_d (hW_cd.of_le (by norm_num))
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
  -- Tail estimate for all `s > 0` via total mass comparison against a quadratic perturbation.
  have htail : ∀ s : ℝ, 0 < s →
      μ.real {a | s < f a} ≤ I_W * R ^ (2 * k) / ((Nat.choose N k : ℝ) * s ^ k) := by
    intro s hs
    set t : ℝ := s / 2
    have ht_pos : 0 < t := half_pos hs
    let q : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ htilde x - t + (t / R ^ 2) * (‖x - x₀‖ ^ 2 - R ^ 2)
    have hq_cd : ContDiff ℝ 3 q :=
      (hh_cd.sub contDiff_const).add
        (contDiff_const.mul ((contDiff_norm_sq_sub_d 3 x₀).sub contDiff_const))
    have hq_hess : ∀ x, euclidHessian q x = euclidHessian htilde x + (s / R ^ 2) • 1 := fun x ↦ by
      have heq1 : q = fun y ↦
          (htilde y + (t / R ^ 2) * ‖y - x₀‖ ^ 2) + (-t - (t / R ^ 2) * R ^ 2) := by
        ext y; dsimp only [q]; ring
      rw [heq1, euclidHessian_add_const,
        hessianMatrix_add_of_contDiffAt (hh_cd.of_le (by norm_num)).contDiffAt
          (contDiff_const.mul (contDiff_norm_sq_sub_d 2 x₀)).contDiffAt,
        hessianMatrix_smul_of_contDiffAt (t / R ^ 2) (contDiff_norm_sq_sub_d 2 x₀).contDiffAt,
        hessianMatrix_norm_sq_sub_d, smul_smul]
      congr 2; dsimp only [t]; ring
    have hsR_nn : 0 ≤ s / R ^ 2 := by positivity
    have hq_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian q x) := fun x hx ↦ by
      rw [hq_hess x]
      exact isKAdmissibleMatrix_add hkN (hh_adm x hx) (isKAdmissibleMatrix_smul_one_nonneg hsR_nn)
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
      continuous_kHessianOp_d (hq_cd.of_le (by norm_num))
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
  -- Layercake formula on `μ = volume.restrict (ball x₀ R)`.
  have hf_int_μ : Integrable f μ :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      Metric.ball_subset_closedBall
  have hlayer : (∫ x in Metric.ball x₀ R, f x) = ∫ s in Set.Ioi 0, μ.real {a | s < f a} :=
    hf_int_μ.integral_eq_integral_meas_lt (Eventually.of_forall hf_nn)
  -- Case `I_W = 0`: tail vanishes identically.
  by_cases hIW0 : I_W = 0
  · have hzero : ∀ s ∈ Set.Ioi (0 : ℝ), μ.real {a | s < f a} = 0 := fun s hs ↦ by
      have h1 := htail s hs
      rw [hIW0, zero_mul, zero_div] at h1
      exact le_antisymm h1 measureReal_nonneg
    have hint0 : (∫ x in Metric.ball x₀ R, f x) = 0 := by
      rw [hlayer, setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
    rw [setAverage_eq, hint0, smul_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  -- Case `I_W > 0`: split at truncation threshold `T`.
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
    rw [hIoi_split, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hgtail_int_Ioc 0 S_max) hgtail_int_tail,
      setIntegral_congr_fun measurableSet_Ioi hgtail_zero, integral_zero, add_zero]
  set T : ℝ := (I_W / R ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (div_pos hIW_pos (pow_pos hR _)) _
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
      have hT_pow : T ^ (k : ℝ) = I_W / R ^ (N - 2 * k) := by
        dsimp only [T]
        rw [← Real.rpow_mul (div_nonneg hIW_nn (pow_nonneg hR.le _)), inv_mul_cancel₀ hk_pos.ne',
          Real.rpow_one]
      have hT_comb : (I_W / R ^ (N - 2 * k)) * T ^ (1 - (k : ℝ)) = T := by
        rw [← hT_pow, ← Real.rpow_add hT_pos, show (k : ℝ) + (1 - (k : ℝ)) = 1 by ring,
          Real.rpow_one]
      have hpart2_eq : A * (T ^ (1 - (k : ℝ)) / ((k : ℝ) - 1)) =
          (1 / (ω * (Nat.choose N k : ℝ) * ((k : ℝ) - 1))) * T *
            volume.real (Metric.ball x₀ R) := by
        have hRN : R ^ N = R ^ (2 * k) * R ^ (N - 2 * k) := by
          rw [← pow_add, show 2 * k + (N - 2 * k) = N by omega]
        rw [hvol_eq, hRN]
        dsimp only [A]
        have hR2k : R ^ (2 * k) ≠ 0 := (pow_pos hR (2 * k)).ne'
        have hRN2k : R ^ (N - 2 * k) ≠ 0 := (pow_pos hR (N - 2 * k)).ne'
        calc (I_W * R ^ (2 * k) / (Nat.choose N k : ℝ)) * (T ^ (1 - (k : ℝ)) / ((k : ℝ) - 1))
            = (I_W / R ^ (N - 2 * k)) * T ^ (1 - (k : ℝ)) *
                (R ^ (2 * k) * R ^ (N - 2 * k) / ((Nat.choose N k : ℝ) * ((k : ℝ) - 1))) := by
              field_simp [hRN2k, hchoose_pos.ne', hkm1_pos.ne']
          _ = T * (R ^ (2 * k) * R ^ (N - 2 * k) / ((Nat.choose N k : ℝ) * ((k : ℝ) - 1))) := by
              rw [hT_comb]
          _ = (1 / (ω * (Nat.choose N k : ℝ) * ((k : ℝ) - 1))) * T *
                (R ^ (2 * k) * R ^ (N - 2 * k) * ω) := by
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

end CaseKGe2

/-! ### 4. Unified Subcritical and Critical Deviation Estimate -/

section DeviationEstimate

/-- **$L^1$ deviation estimate for $k$-admissible functions ($1 \le k$, $2k \le N$)**: there exists
a dimensional constant $C_{\mathrm{dev}}(N, k) > 0$ such that for every ball $B(x_0, R)$ and
every pair $W, \tilde{h} \in C^3(\mathbb{R}^N)$ with $D^2 W, D^2 \tilde{h} \in \overline{\Gamma}_k$
on $B(x_0, R)$ and $\tilde{h} \le W$ on $\partial B(x_0, R)$,
$$\fint_{B(x_0, R)} \max(\tilde{h} - W, 0)
  \le C_{\mathrm{dev}}(N, k)
    \left(\frac{1}{R^{N - 2k}} \int_{B(x_0, R)} S_k(D^2 W)\right)^{1/k}.$$ -/
theorem avg_pos_sub_le_kHessian_rpow (N k : ℕ) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N) :
    ∃ C_dev : ℝ, 0 < C_dev ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
        ∀ {W htilde : EuclideanSpace ℝ (Fin N) → ℝ},
          ContDiff ℝ 3 W → ContDiff ℝ 3 htilde →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian W x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian htilde x)) →
          (∀ x ∈ Metric.sphere x₀ R, htilde x ≤ W x) →
          (⨍ x in Metric.ball x₀ R, max (htilde x - W x) 0) ≤
            C_dev * ((∫ x in Metric.ball x₀ R, kHessianOp k W x) / R ^ (N - 2 * k)) ^
              ((k : ℝ)⁻¹) := by
  by_cases hk : k = 1
  · subst hk
    obtain ⟨C, hC_pos, hC⟩ := avg_pos_sub_le_kHessian_k1 N (by omega)
    refine ⟨C, hC_pos, fun x₀ R hR W htilde hW hh hW_adm hh_adm hbdry ↦ ?_⟩
    simpa [Nat.cast_one, inv_one, Real.rpow_one] using hC x₀ hR hW hh hW_adm hh_adm hbdry
  · exact avg_pos_sub_le_kHessian_ge2 N k (by omega) h2k

end DeviationEstimate

end TauCeti.PDE

end
