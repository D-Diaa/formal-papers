/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCompare
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianRadial
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KhessWolffSubharm
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianViscosity

/-!
# Weak Harnack Inequality and $L^1$-Base Iterated IBP Mass Bound

Establishes the weak Harnack inequality for smooth $k$-admissible nonpositive functions and the
$L^1$-base iterated integration-by-parts mass bound controlling $\int_{B_{r_1}} S_j(D^2 u)$ in
terms of $(r_2 - r_1)^{-2j} M^{j - 1} \int_{B_{r_2}} (-u)$.

## Main declarations

* `TauCeti.PDE.avg_neg_le_inf_of_isKAdmissible`
* `TauCeti.PDE.integral_kHessianOp_ball_le_mul_avg`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Private Helpers -/

section Helpers

variable {N : ℕ}

private lemma volume_real_ball (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) =
      r ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

private lemma volume_real_ball_pos (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball x₀ r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne

private lemma isHermitian_smul_one_h (t : ℝ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    star_trivial, eq_comm]


private lemma continuous_kHessianOp_h {j : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (fun x ↦ kHessianOp j v x) := by
  have heq : (fun x ↦ kHessianOp j v x) = fun x ↦ elemSymmMatrix j (euclidHessian v x) :=
    funext fun x ↦ kHessianOp_def j v x
  rw [heq]
  have hhess : Continuous (euclidHessian v) :=
    continuousOn_univ.mp
      (contDiffOn_hessianMatrix (n := 0) isOpen_univ hv.contDiffOn).continuousOn
  exact (contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) j).continuous.comp hhess


end Helpers

/-! ### 2. Weak Harnack Inequality -/

section WeakHarnack

variable {N : ℕ}

/-- **Weak Harnack inequality for smooth $k$-admissible nonpositive functions**:
if $1 \le k \le N$, $r > 0$, $h \in C^2(B(x_0, 4r))$ with $D^2 h \in \overline{\Gamma}_k$ and
$h \le 0$ on $B(x_0, 4r)$, then for every $y \in \overline{B(x_0, r)}$,
$\fint_{B(x_0, 2r)} (-h) \le (3/2)^N (-h(y))$. -/
theorem avg_neg_le_inf_of_isKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_cd : ContDiffOn ℝ 2 h (Metric.ball x₀ (4 * r)))
    (hh_adm : ∀ x ∈ Metric.ball x₀ (4 * r), IsKAdmissibleMatrix k (euclidHessian h x))
    (hh_np : ∀ x ∈ Metric.ball x₀ (4 * r), h x ≤ 0) :
    ∀ y ∈ Metric.closedBall x₀ r,
      (⨍ z in Metric.ball x₀ (2 * r), (-h z)) ≤ ((3 / 2 : ℝ) ^ N) * (-h y) := by
  have hN : 1 ≤ N := hk1.trans hkN
  have h4r : 0 < 4 * r := by positivity
  have hconn : IsConnected (Metric.ball x₀ (4 * r)) :=
    ⟨⟨x₀, Metric.mem_ball_self h4r⟩, (convex_ball x₀ (4 * r)).isPreconnected⟩
  have hksub := kw_isKSubharm_of_contDiffOn hk1 hkN Metric.isOpen_ball hh_cd hh_adm
  have hvsub := hksub.isViscSubharmonicOn hk1 hkN
  have hne : ∃ z ∈ Metric.ball x₀ (4 * r), (h z : EReal) ≠ ⊥ :=
    ⟨x₀, Metric.mem_ball_self h4r, EReal.coe_ne_bot _⟩
  have hmv := (isViscSubharmonicOn_locallyIntegrableOn hN Metric.isOpen_ball hconn hvsub hne).2.2
  have hopen : ∀ y ∈ Metric.ball x₀ r,
      (⨍ z in Metric.ball x₀ (2 * r), (-h z)) ≤ ((3 / 2 : ℝ) ^ N) * (-h y) := by
    intro y hy
    have hdist_y : dist y x₀ < r := Metric.mem_ball.mp hy
    have hcl : Metric.closedBall y (3 * r) ⊆ Metric.ball x₀ (4 * r) := fun z hz ↦ by
      rw [Metric.mem_ball]
      have hzy : dist z y ≤ 3 * r := Metric.mem_closedBall.mp hz
      linarith [dist_triangle z y x₀]
    have hsub : Metric.ball x₀ (2 * r) ⊆ Metric.ball y (3 * r) := fun z hz ↦ by
      rw [Metric.mem_ball]
      have hzx : dist z x₀ < 2 * r := Metric.mem_ball.mp hz
      have hxy : dist x₀ y < r := by rwa [dist_comm]
      linarith [dist_triangle z x₀ y]
    have hmean_er := hmv (by positivity : 0 < 3 * r) hcl
    simp only [EReal.toReal_coe] at hmean_er
    have hmean : h y ≤ ⨍ z in Metric.ball y (3 * r), h z := EReal.coe_le_coe_iff.mp hmean_er
    have hmean_neg : (⨍ z in Metric.ball y (3 * r), (-h z)) ≤ -h y := by
      have heq : (⨍ z in Metric.ball y (3 * r), (-h z)) = -(⨍ z in Metric.ball y (3 * r), h z) := by
        rw [setAverage_eq, setAverage_eq, integral_neg, smul_neg]
      linarith only [heq, hmean]
    have hint_y : IntegrableOn (fun z ↦ -h z) (Metric.ball y (3 * r)) :=
      ((hh_cd.continuousOn.mono hcl).neg.integrableOn_compact
        (isCompact_closedBall y (3 * r))).mono_set Metric.ball_subset_closedBall
    have hint_mono : (∫ z in Metric.ball x₀ (2 * r), (-h z)) ≤
        ∫ z in Metric.ball y (3 * r), (-h z) :=
      setIntegral_mono_set hint_y
        ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun z hz ↦
          neg_nonneg.mpr (hh_np z (hcl (Metric.ball_subset_closedBall hz)))))
        (Eventually.of_forall hsub)
    have hv2_pos : 0 < volume.real (Metric.ball x₀ (2 * r)) :=
      volume_real_ball_pos x₀ (by positivity)
    have hv3_pos : 0 < volume.real (Metric.ball y (3 * r)) :=
      volume_real_ball_pos y (by positivity)
    have hratio : volume.real (Metric.ball y (3 * r)) =
        (3 / 2 : ℝ) ^ N * volume.real (Metric.ball x₀ (2 * r)) := by
      rw [volume_real_ball y (by positivity : 0 < 3 * r),
        volume_real_ball x₀ (by positivity : 0 < 2 * r)]
      have hpow : (3 * r) ^ N = (3 / 2 : ℝ) ^ N * (2 * r) ^ N := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow, mul_assoc]
    have hlhs_eq : volume.real (Metric.ball x₀ (2 * r)) *
        (⨍ z in Metric.ball x₀ (2 * r), (-h z)) =
        ∫ z in Metric.ball x₀ (2 * r), (-h z) := by
      rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hv2_pos.ne', one_mul]
    have hrhs_eq : volume.real (Metric.ball y (3 * r)) *
        (⨍ z in Metric.ball y (3 * r), (-h z)) =
        ∫ z in Metric.ball y (3 * r), (-h z) := by
      rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hv3_pos.ne', one_mul]
    have hprod : volume.real (Metric.ball x₀ (2 * r)) *
        (⨍ z in Metric.ball x₀ (2 * r), (-h z)) ≤
        volume.real (Metric.ball x₀ (2 * r)) * (((3 / 2 : ℝ) ^ N) * (-h y)) := by
      calc volume.real (Metric.ball x₀ (2 * r)) * (⨍ z in Metric.ball x₀ (2 * r), (-h z))
          = ∫ z in Metric.ball x₀ (2 * r), (-h z) := hlhs_eq
        _ ≤ ∫ z in Metric.ball y (3 * r), (-h z) := hint_mono
        _ = volume.real (Metric.ball y (3 * r)) *
              (⨍ z in Metric.ball y (3 * r), (-h z)) := hrhs_eq.symm
        _ ≤ volume.real (Metric.ball y (3 * r)) * (-h y) :=
              mul_le_mul_of_nonneg_left hmean_neg hv3_pos.le
        _ = volume.real (Metric.ball x₀ (2 * r)) * (((3 / 2 : ℝ) ^ N) * (-h y)) := by
              rw [hratio]; ring
    exact le_of_mul_le_mul_left hprod hv2_pos
  intro y hy
  have hy_in : y ∈ Metric.ball x₀ (4 * r) :=
    Metric.closedBall_subset_ball (by linarith) hy
  have hseq : Tendsto (fun n : ℕ ↦ x₀ + (1 - ((n : ℝ) + 2)⁻¹) • (y - x₀)) atTop (𝓝 y) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have ht2 := (tendsto_const_nhds (x := x₀)).add (ht1.smul (tendsto_const_nhds (x := y - x₀)))
    simpa [sub_zero, one_smul, add_sub_cancel] using ht2
  have hcont_at : ContinuousAt (fun z ↦ ((3 / 2 : ℝ) ^ N) * (-h z)) y :=
    continuousAt_const.mul (hh_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hy_in)).neg
  refine ge_of_tendsto (hcont_at.tendsto.comp hseq) (Eventually.of_forall fun n ↦ ?_)
  refine hopen _ ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr hn_pos
  have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; linarith
  have hfac_nn : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹ := by linarith
  rw [Real.norm_of_nonneg hfac_nn]
  have hny : ‖y - x₀‖ ≤ r := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hy
  calc (1 - ((n : ℝ) + 2)⁻¹) * ‖y - x₀‖
      ≤ (1 - ((n : ℝ) + 2)⁻¹) * r := mul_le_mul_of_nonneg_left hny hfac_nn
    _ < 1 * r := mul_lt_mul_of_pos_right (by linarith) hr
    _ = r := one_mul r

end WeakHarnack

/-! ### 3. $L^1$-Base Iterated Integration-by-Parts Mass Bound -/

section IteratedIBP

variable {N : ℕ}

private lemma trace_newtonTensor_hessian_cutoff_bound {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hkN : k ≤ N) {C₀ : ℝ}
    (hC₀ : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
      ∀ (x : EuclideanSpace ℝ (Fin N)) (ξ : Fin N → ℝ),
        -(C₀ / (r₂ - r₁) ^ 2) * (ξ ⬝ᵥ ξ) ≤
          ξ ⬝ᵥ (euclidHessian (lpvRadCut x₀ r₁ r₂) x *ᵥ ξ))
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (x : EuclideanSpace ℝ (Fin N))
    (hu_adm : IsKAdmissibleMatrix k (euclidHessian u x)) :
    -((C₀ / (r₂ - r₁) ^ 2) * ((N - j + 1 : ℕ) : ℝ) * kHessianOp (j - 1) u x) ≤
      (kwNewtonTensor (j - 1) (euclidHessian u x) *
        euclidHessian (lpvRadCut x₀ r₁ r₂) x).trace := by
  let η : EuclideanSpace ℝ (Fin N) → ℝ := lpvRadCut x₀ r₁ r₂
  have hη_cd : ContDiff ℝ 2 η := lpv_cd_radCut x₀ r₁ r₂ 2
  set c : ℝ := C₀ / (r₂ - r₁) ^ 2
  have hP_herm : (euclidHessian η x + c • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian :=
    (hessianMatrix_isHermitian_of_contDiffAt hη_cd.contDiffAt).add (isHermitian_smul_one_h c)
  have hP_psd : ∀ ξ : Fin N → ℝ,
      0 ≤ ξ ⬝ᵥ ((euclidHessian η x + c • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ ξ) := fun ξ ↦ by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    linarith [hC₀ x₀ hr₁ h12 x ξ]
  have hT_psd : ∀ ξ : Fin N → ℝ,
      0 ≤ ξ ⬝ᵥ (kwNewtonTensor (j - 1) (euclidHessian u x) *ᵥ ξ) :=
    newtonTensor_posSemidef_of_isKAdmissible hkN hu_adm (by omega)
  have htr_nn := trace_mul_nonneg_of_posSemidef hT_psd hP_herm hP_psd
  rw [mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, kw_trace_newtonTensor] at htr_nn
  have hN_eq : (N - (j - 1) : ℕ) = N - j + 1 := by omega
  rw [hN_eq] at htr_nn
  rw [kHessianOp_def]
  linarith

private lemma integral_kHessianOp_ball_base_one {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {C₀ : ℝ}
    (hC₀ : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
      ∀ (x : EuclideanSpace ℝ (Fin N)) (ξ : Fin N → ℝ),
        -(C₀ / (r₂ - r₁) ^ 2) * (ξ ⬝ᵥ ξ) ≤
          ξ ⬝ᵥ (euclidHessian (lpvRadCut x₀ r₁ r₂) x *ᵥ ξ))
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 3 u)
    (hu_adm : ∀ x ∈ Metric.ball x₀ r₂, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_np : ∀ x ∈ Metric.ball x₀ r₂, u x ≤ 0) :
    (∫ x in Metric.ball x₀ r₁, kHessianOp 1 u x) ≤
      (C₀ * (N : ℝ) / (r₂ - r₁) ^ 2) * ∫ x in Metric.ball x₀ r₂, (-u x) := by
  let η : EuclideanSpace ℝ (Fin N) → ℝ := lpvRadCut x₀ r₁ r₂
  have hη_cd : ContDiff ℝ 2 η := lpv_cd_radCut x₀ r₁ r₂ 2
  have hη_cs : HasCompactSupport η := lpv_hcs_radCut x₀ hr₁ h12
  have hη_sub : tsupport η ⊆ Metric.ball x₀ r₂ := tsupport_radialCutoff_subset_ball x₀ hr₁ h12
  have hibp := mul_integral_mul_kHessianOp_eq_trace_hessian_cutoff (j := 1) Metric.isOpen_ball
    hu.contDiffOn hη_cd hη_cs hη_sub le_rfl
  rw [Nat.cast_one, one_mul] at hibp
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hη_int : IntegrableOn (fun x ↦ η x * kHessianOp 1 u x) (Metric.ball x₀ r₂) :=
    ((hη_cd.continuous.mul (continuous_kHessianOp_h hu2)).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r₂)).mono_set Metric.ball_subset_closedBall
  have hS1_nn : ∀ x ∈ Metric.ball x₀ r₂, 0 ≤ kHessianOp 1 u x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hx)).2 1 le_rfl hk1
  have hlhs_ge : (∫ x in Metric.ball x₀ r₁, kHessianOp 1 u x) ≤
      ∫ x in Metric.ball x₀ r₂, η x * kHessianOp 1 u x := by
    calc (∫ x in Metric.ball x₀ r₁, kHessianOp 1 u x)
        = ∫ x in Metric.ball x₀ r₁, η x * kHessianOp 1 u x :=
          setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
            dsimp only [η]
            rw [radialCutoff_eq_one_of_mem_closedBall x₀ hr₁ h12
              (Metric.ball_subset_closedBall hx), one_mul]
      _ ≤ ∫ x in Metric.ball x₀ r₂, η x * kHessianOp 1 u x :=
          setIntegral_mono_set hη_int
            ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦
              mul_nonneg (lpvRadCut_nonneg x₀ r₁ r₂ x) (hS1_nn x hx)))
            (Eventually.of_forall (Metric.ball_subset_ball h12.le))
  have hrhs_cont : Continuous (fun x ↦ u x * (kwNewtonTensor 0 (euclidHessian u x) *
      euclidHessian η x).trace) := by
    have hHu : Continuous (euclidHessian u) :=
      continuousOn_univ.mp
        (contDiffOn_hessianMatrix (n := 0) isOpen_univ hu2.contDiffOn).continuousOn
    have hHη : Continuous (euclidHessian η) :=
      continuousOn_univ.mp
        (contDiffOn_hessianMatrix (n := 0) isOpen_univ hη_cd.contDiffOn).continuousOn
    have hT := (contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) 0).continuous.comp hHu
    exact hu.continuous.mul (continuous_trace_matrix.comp (hT.mul hHη))
  have hrhs_int : IntegrableOn (fun x ↦ u x * (kwNewtonTensor 0 (euclidHessian u x) *
      euclidHessian η x).trace) (Metric.ball x₀ r₂) :=
    (hrhs_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r₂)).mono_set Metric.ball_subset_closedBall
  have hnegu_int : IntegrableOn (fun x ↦ -u x) (Metric.ball x₀ r₂) :=
    (hu.continuous.neg.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r₂)).mono_set Metric.ball_subset_closedBall
  have hpt : ∀ x ∈ Metric.ball x₀ r₂,
      u x * (kwNewtonTensor 0 (euclidHessian u x) * euclidHessian η x).trace ≤
        (C₀ * (N : ℝ) / (r₂ - r₁) ^ 2) * (-u x) := fun x hx ↦ by
    have htr := trace_newtonTensor_hessian_cutoff_bound (j := 1) le_rfl hk1 hkN hC₀ x₀ hr₁ h12 x
      (hu_adm x hx)
    simp only [Nat.sub_self, kHessianOp_zero_deg, mul_one] at htr
    have hN_eq : (N - 1 + 1 : ℕ) = N := by omega
    rw [hN_eq] at htr
    have hux : 0 ≤ -u x := neg_nonneg.mpr (hu_np x hx)
    have hmul := mul_le_mul_of_nonneg_left htr hux
    have hlhs : (-u x) * (kwNewtonTensor 0 (euclidHessian u x) * euclidHessian η x).trace =
        -(u x * (kwNewtonTensor 0 (euclidHessian u x) * euclidHessian η x).trace) := by ring
    have hrhs_eq : (-u x) * -((C₀ / (r₂ - r₁) ^ 2) * (N : ℝ)) =
        -((C₀ * (N : ℝ) / (r₂ - r₁) ^ 2) * (-u x)) := by ring
    linarith only [hmul, hlhs, hrhs_eq]
  have hrhs_le : (∫ x in Metric.ball x₀ r₂,
        u x * (kwNewtonTensor 0 (euclidHessian u x) * euclidHessian η x).trace) ≤
      (C₀ * (N : ℝ) / (r₂ - r₁) ^ 2) * ∫ x in Metric.ball x₀ r₂, (-u x) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hrhs_int (hnegu_int.const_mul _) measurableSet_ball hpt
  exact hlhs_ge.trans (hibp.trans_le hrhs_le)

private lemma integral_kHessianOp_ball_step_global {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hkN : k ≤ N) {C₀ : ℝ}
    (hC₀ : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
      ∀ (x : EuclideanSpace ℝ (Fin N)) (ξ : Fin N → ℝ),
        -(C₀ / (r₂ - r₁) ^ 2) * (ξ ⬝ᵥ ξ) ≤
          ξ ⬝ᵥ (euclidHessian (lpvRadCut x₀ r₁ r₂) x *ᵥ ξ))
    (hC₀_pos : 0 < C₀) (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ M : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 3 u)
    (hu_adm : ∀ x ∈ Metric.ball x₀ r₂, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_np : ∀ x ∈ Metric.ball x₀ r₂, u x ≤ 0)
    (hu_lo : ∀ x ∈ Metric.ball x₀ r₂, -M ≤ u x) :
    (∫ x in Metric.ball x₀ r₁, kHessianOp j u x) ≤
      (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / ((j : ℝ) * (r₂ - r₁) ^ 2)) *
        ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x := by
  let η : EuclideanSpace ℝ (Fin N) → ℝ := lpvRadCut x₀ r₁ r₂
  have hη_cd : ContDiff ℝ 2 η := lpv_cd_radCut x₀ r₁ r₂ 2
  have hη_cs : HasCompactSupport η := lpv_hcs_radCut x₀ hr₁ h12
  have hη_sub : tsupport η ⊆ Metric.ball x₀ r₂ := tsupport_radialCutoff_subset_ball x₀ hr₁ h12
  have hibp := mul_integral_mul_kHessianOp_eq_trace_hessian_cutoff Metric.isOpen_ball
    hu.contDiffOn hη_cd hη_cs hη_sub hj1
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hSj_nn : ∀ x ∈ Metric.ball x₀ r₂, 0 ≤ kHessianOp j u x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hx)).2 j hj1 hjk
  have hSprev_nn : ∀ x ∈ Metric.ball x₀ r₂, 0 ≤ kHessianOp (j - 1) u x := fun x hx ↦ by
    by_cases hj1' : j = 1
    · subst hj1'; simp
    · rw [kHessianOp_def]
      exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hx)).2 (j - 1) (by omega) (by omega)
  have hη_int : IntegrableOn (fun x ↦ η x * kHessianOp j u x) (Metric.ball x₀ r₂) :=
    ((hη_cd.continuous.mul (continuous_kHessianOp_h hu2)).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r₂)).mono_set Metric.ball_subset_closedBall
  have hprev_int : IntegrableOn (fun x ↦ kHessianOp (j - 1) u x) (Metric.ball x₀ r₂) :=
    ((continuous_kHessianOp_h hu2).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r₂)).mono_set Metric.ball_subset_closedBall
  have hlhs_ge : (∫ x in Metric.ball x₀ r₁, kHessianOp j u x) ≤
      ∫ x in Metric.ball x₀ r₂, η x * kHessianOp j u x := by
    calc (∫ x in Metric.ball x₀ r₁, kHessianOp j u x)
        = ∫ x in Metric.ball x₀ r₁, η x * kHessianOp j u x :=
          setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
            dsimp only [η]
            rw [radialCutoff_eq_one_of_mem_closedBall x₀ hr₁ h12
              (Metric.ball_subset_closedBall hx), one_mul]
      _ ≤ ∫ x in Metric.ball x₀ r₂, η x * kHessianOp j u x :=
          setIntegral_mono_set hη_int
            ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦
              mul_nonneg (lpvRadCut_nonneg x₀ r₁ r₂ x) (hSj_nn x hx)))
            (Eventually.of_forall (Metric.ball_subset_ball h12.le))
  have hrhs_cont : Continuous (fun x ↦ u x * (kwNewtonTensor (j - 1) (euclidHessian u x) *
      euclidHessian η x).trace) := by
    have hHu : Continuous (euclidHessian u) :=
      continuousOn_univ.mp
        (contDiffOn_hessianMatrix (n := 0) isOpen_univ hu2.contDiffOn).continuousOn
    have hHη : Continuous (euclidHessian η) :=
      continuousOn_univ.mp
        (contDiffOn_hessianMatrix (n := 0) isOpen_univ hη_cd.contDiffOn).continuousOn
    have hT := (contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) (j - 1)).continuous.comp hHu
    exact hu.continuous.mul (continuous_trace_matrix.comp (hT.mul hHη))
  have hrhs_int : IntegrableOn (fun x ↦ u x * (kwNewtonTensor (j - 1) (euclidHessian u x) *
      euclidHessian η x).trace) (Metric.ball x₀ r₂) :=
    (hrhs_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r₂)).mono_set Metric.ball_subset_closedBall
  have hpt : ∀ x ∈ Metric.ball x₀ r₂,
      u x * (kwNewtonTensor (j - 1) (euclidHessian u x) * euclidHessian η x).trace ≤
        (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) * kHessianOp (j - 1) u x := fun x hx ↦ by
    have htr := trace_newtonTensor_hessian_cutoff_bound hj1 hjk hkN hC₀ x₀ hr₁ h12 x (hu_adm x hx)
    have hux : 0 ≤ -u x := neg_nonneg.mpr (hu_np x hx)
    have hneg_le : -u x ≤ M := by linarith only [hu_lo x hx]
    have hmul1 := mul_le_mul_of_nonneg_left htr hux
    have hpos_rhs : 0 ≤ (C₀ / (r₂ - r₁) ^ 2) * ((N - j + 1 : ℕ) : ℝ) *
        kHessianOp (j - 1) u x :=
      mul_nonneg (mul_nonneg (div_nonneg hC₀_pos.le (sq_nonneg _)) (Nat.cast_nonneg _))
        (hSprev_nn x hx)
    have hmul2 := mul_le_mul_of_nonneg_right hneg_le hpos_rhs
    have hlhs : (-u x) * (kwNewtonTensor (j - 1) (euclidHessian u x) * euclidHessian η x).trace =
        -(u x * (kwNewtonTensor (j - 1) (euclidHessian u x) * euclidHessian η x).trace) := by ring
    have hmid : (-u x) * -((C₀ / (r₂ - r₁) ^ 2) * ((N - j + 1 : ℕ) : ℝ) *
        kHessianOp (j - 1) u x) = -((-u x) * ((C₀ / (r₂ - r₁) ^ 2) * ((N - j + 1 : ℕ) : ℝ) *
        kHessianOp (j - 1) u x)) := by ring
    have heq : M * ((C₀ / (r₂ - r₁) ^ 2) * ((N - j + 1 : ℕ) : ℝ) * kHessianOp (j - 1) u x) =
        (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) * kHessianOp (j - 1) u x := by ring
    linarith only [hmul1, hmul2, hlhs, hmid, heq]
  have hrhs_le : (∫ x in Metric.ball x₀ r₂,
        u x * (kwNewtonTensor (j - 1) (euclidHessian u x) * euclidHessian η x).trace) ≤
      (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) *
        ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hrhs_int (hprev_int.const_mul _) measurableSet_ball hpt
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : (j : ℝ) * (∫ x in Metric.ball x₀ r₁, kHessianOp j u x) ≤
      (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) *
        ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x :=
    (mul_le_mul_of_nonneg_left hlhs_ge hj_pos.le).trans (hibp.trans_le hrhs_le)
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hj_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hj_pos.ne', one_mul] at hdiv
  have heq : (j : ℝ)⁻¹ * ((C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) *
      ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x) =
      (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / ((j : ℝ) * (r₂ - r₁) ^ 2)) *
        ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x := by
    field_simp [hj_pos.ne', (sub_pos.mpr h12).ne']
  linarith only [hdiv, heq]

/-- **$L^1$-base iterated IBP mass bound**: for $1 \le j \le k \le N$, there exists
$C(N, j) > 0$ such that for all $x_0$, $0 < r_1 < r_2$, $M \ge 0$, and $u \in C^3(\mathbb{R}^N)$
with $D^2 u \in \overline{\Gamma}_k$ and $-M \le u \le 0$ on $B(x_0, r_2)$,
$\int_{B(x_0, r_1)} S_j(D^2 u) \le C(N, j) (r_2 - r_1)^{-2j} M^{j - 1} \int_{B(x_0, r_2)} (-u)$. -/
theorem integral_kHessianOp_ball_le_mul_avg (N j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ}, j ≤ k → k ≤ N →
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ M : ℝ}, 0 < r₁ → r₁ < r₂ →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 3 u →
        (∀ x ∈ Metric.ball x₀ r₂, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ r₂, u x ≤ 0) →
        (∀ x ∈ Metric.ball x₀ r₂, -M ≤ u x) →
        (∫ x in Metric.ball x₀ r₁, kHessianOp j u x) ≤
          C * ((r₂ - r₁) ^ (2 * j))⁻¹ * M ^ (j - 1) *
            ∫ x in Metric.ball x₀ r₂, (-u x) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_radialCutoff_hessian_lower_bound
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  induction m with
  | zero =>
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨C₀ * (N : ℝ), mul_pos hC₀_pos hN_pos, fun {k} hk1 hkN x₀ r₁ r₂ M hr₁ h12 u hu hu_adm
        hu_np _ ↦ ?_⟩
    have hbase := integral_kHessianOp_ball_base_one hk1 hkN (hC₀ N) x₀ hr₁ h12 hu hu_adm hu_np
    have heq : (C₀ * (N : ℝ) / (r₂ - r₁) ^ 2) * ∫ x in Metric.ball x₀ r₂, (-u x) =
        C₀ * (N : ℝ) * ((r₂ - r₁) ^ (2 * (0 + 1)))⁻¹ * M ^ (0 + 1 - 1) *
          ∫ x in Metric.ball x₀ r₂, (-u x) := by
      simp [div_eq_mul_inv]
    linarith only [hbase, heq]
  | succ m ih =>
    obtain ⟨Cprev, hCprev_pos, hCprev⟩ := ih (by omega) (by omega)
    set jcur : ℕ := m + 2
    have hNj_pos : (0 : ℝ) < ((N - jcur + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_pos : (0 : ℝ) < (jcur : ℝ) := Nat.cast_pos.mpr (by omega)
    set Cnew : ℝ := C₀ * ((N - jcur + 1 : ℕ) : ℝ) / (jcur : ℝ) *
      (2 : ℝ) ^ (2 * jcur) * Cprev
    refine ⟨Cnew, by positivity, fun {k} hjk hkN x₀ r₁ r₂ M hr₁ h12 u hu hu_adm hu_np hu_lo ↦ ?_⟩
    set rmid : ℝ := (r₁ + r₂) / 2
    have h1m : r₁ < rmid := by dsimp only [rmid]; linarith
    have hm2 : rmid < r₂ := by dsimp only [rmid]; linarith
    have hrmid_pos : 0 < rmid := hr₁.trans h1m
    have hsub_mid : Metric.ball x₀ rmid ⊆ Metric.ball x₀ r₂ := Metric.ball_subset_ball hm2.le
    have hM_nn : 0 ≤ M := by
      have h0 := hu_np x₀ (Metric.mem_ball_self (hr₁.trans h12))
      have h1 := hu_lo x₀ (Metric.mem_ball_self (hr₁.trans h12))
      linarith
    have hstep := integral_kHessianOp_ball_step_global (j := jcur) (by omega) (by omega) hkN
      (hC₀ N) hC₀_pos x₀ hr₁ h1m hu (fun x hx ↦ hu_adm x (hsub_mid hx))
      (fun x hx ↦ hu_np x (hsub_mid hx)) (fun x hx ↦ hu_lo x (hsub_mid hx))
    have hih := hCprev (by omega) hkN x₀ hrmid_pos hm2 hu hu_adm hu_np hu_lo
    have hcoeff_nn : 0 ≤ C₀ * ((N - jcur + 1 : ℕ) : ℝ) * M / ((jcur : ℝ) * (rmid - r₁) ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg hC₀_pos.le hNj_pos.le) hM_nn)
        (mul_nonneg hj_pos.le (sq_nonneg _))
    have hmul := hstep.trans (mul_le_mul_of_nonneg_left hih hcoeff_nn)
    have hd1 : rmid - r₁ = (r₂ - r₁) / 2 := by dsimp only [rmid]; ring
    have hd2 : r₂ - rmid = (r₂ - r₁) / 2 := by dsimp only [rmid]; ring
    have hpow_eq : ((rmid - r₁) ^ 2)⁻¹ * ((r₂ - rmid) ^ (2 * (m + 1)))⁻¹ =
        (2 : ℝ) ^ (2 * jcur) * ((r₂ - r₁) ^ (2 * jcur))⁻¹ := by
      rw [hd1, hd2, div_pow, div_pow, inv_div, inv_div]
      have h2j : (2 : ℕ) + 2 * (m + 1) = 2 * jcur := by dsimp only [jcur]; omega
      rw [div_mul_div_comm, ← pow_add, ← pow_add, h2j, div_eq_mul_inv]
    have hM_eq : M * M ^ (m + 1 - 1) = M ^ (m + 1 + 1 - 1) := by
      change M * M ^ m = M ^ (m + 1)
      rw [pow_succ']
    have hfinal : (C₀ * ((N - jcur + 1 : ℕ) : ℝ) * M / ((jcur : ℝ) * (rmid - r₁) ^ 2)) *
          (Cprev * ((r₂ - rmid) ^ (2 * (m + 1)))⁻¹ * M ^ (m + 1 - 1) *
            ∫ x in Metric.ball x₀ r₂, (-u x)) =
        Cnew * ((r₂ - r₁) ^ (2 * (m + 1 + 1)))⁻¹ * M ^ (m + 1 + 1 - 1) *
          ∫ x in Metric.ball x₀ r₂, (-u x) := by
      have hsub_eq : C₀ * ((N - jcur + 1 : ℕ) : ℝ) * M / ((jcur : ℝ) * (rmid - r₁) ^ 2) =
          (C₀ * ((N - jcur + 1 : ℕ) : ℝ) / (jcur : ℝ)) * M * ((rmid - r₁) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv, mul_comm ((jcur : ℝ)⁻¹)]; ring
      rw [hsub_eq]
      calc (C₀ * ((N - jcur + 1 : ℕ) : ℝ) / (jcur : ℝ)) * M * ((rmid - r₁) ^ 2)⁻¹ *
            (Cprev * ((r₂ - rmid) ^ (2 * (m + 1)))⁻¹ * M ^ (m + 1 - 1) *
              ∫ x in Metric.ball x₀ r₂, (-u x))
          = (C₀ * ((N - jcur + 1 : ℕ) : ℝ) / (jcur : ℝ)) * Cprev *
              (((rmid - r₁) ^ 2)⁻¹ * ((r₂ - rmid) ^ (2 * (m + 1)))⁻¹) *
              (M * M ^ (m + 1 - 1)) * ∫ x in Metric.ball x₀ r₂, (-u x) := by ring
        _ = (C₀ * ((N - jcur + 1 : ℕ) : ℝ) / (jcur : ℝ)) * Cprev *
              ((2 : ℝ) ^ (2 * jcur) * ((r₂ - r₁) ^ (2 * jcur))⁻¹) *
              M ^ (m + 1 + 1 - 1) * ∫ x in Metric.ball x₀ r₂, (-u x) := by
              rw [hpow_eq, hM_eq]
        _ = Cnew * ((r₂ - r₁) ^ (2 * (m + 1 + 1)))⁻¹ * M ^ (m + 1 + 1 - 1) *
              ∫ x in Metric.ball x₀ r₂, (-u x) := by
              dsimp only [Cnew, jcur]; ring
    linarith only [hmul, hfinal]

end IteratedIBP

end TauCeti.PDE
