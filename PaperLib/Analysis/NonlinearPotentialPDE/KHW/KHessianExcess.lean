/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianExtend
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianDeviation
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianHarnack
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianReplace

/-!
# Excess Decay and Subcritical Fixed-Scale Wolff Potential Bound

Combines the global smooth $k$-admissible extension (`KHessianExtend`), almost-$k$-harmonic
replacement (`KHessianReplace`), two-sided oscillation contraction (`KHessianHarnack`), and
subcritical/critical $L^1$ deviation bound (`KHessianDeviation`) to establish the Labutin–Phuc–
Verbitsky fixed-scale smooth Wolff potential upper bound for all $1 \le k$ with $2k \le N$.

## Main declarations

* `TauCeti.PDE.subcritical_fixedScale_smooth_wolffBound`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Private Helpers -/

section Helpers

variable {N : ℕ}

private def ballInfE (g : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (r : ℝ) : ℝ :=
  sInf (g '' Metric.closedBall x₀ r)

private lemma ballInfE_le {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall x₀ r) : ballInfE g x₀ r ≤ g x :=
  csInf_le ((isCompact_closedBall x₀ r).image hg).bddBelow ⟨x, hx, rfl⟩

private lemma le_ballInfE {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r c : ℝ} (hr : 0 ≤ r)
    (hc : ∀ x ∈ Metric.closedBall x₀ r, c ≤ g x) : c ≤ ballInfE g x₀ r :=
  le_csInf ((Metric.nonempty_closedBall.mpr hr).image g) (by
    rintro _ ⟨x, hx, rfl⟩; exact hc x hx)

private lemma exists_eq_ballInfE {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 ≤ r) :
    ∃ y ∈ Metric.closedBall x₀ r, g y = ballInfE g x₀ r := by
  obtain ⟨y, hy, hymin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hr) hg.continuousOn
  exact ⟨y, hy, le_antisymm (le_ballInfE hr fun z hz ↦ hymin hz) (ballInfE_le hg hy)⟩

private lemma volume_real_ball_e (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) =
      r ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

private lemma volume_real_ball_pos_e (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball x₀ r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne

private lemma continuous_kHessianOp_e {j : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (fun x ↦ kHessianOp j v x) := by
  have heq : (fun x ↦ kHessianOp j v x) = fun x ↦ elemSymmMatrix j (euclidHessian v x) :=
    funext fun x ↦ kHessianOp_def j v x
  rw [heq]
  have hhess : Continuous (euclidHessian v) :=
    continuousOn_univ.mp
      (contDiffOn_hessianMatrix (n := 0) isOpen_univ hv.contDiffOn).continuousOn
  exact (contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) j).continuous.comp hhess

private lemma avg_subball_le {x₀ : EuclideanSpace ℝ (Fin N)} {r₁ r₂ : ℝ}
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
  have hv₁_pos : 0 < volume.real (Metric.ball x₀ r₁) := volume_real_ball_pos_e x₀ hr₁
  have hv₂_pos : 0 < volume.real (Metric.ball x₀ r₂) := volume_real_ball_pos_e x₀ hr₂
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω := volume_real_ball_pos_e 0 one_pos
  have hv₁ : volume.real (Metric.ball x₀ r₁) = r₁ ^ N * ω := volume_real_ball_e x₀ hr₁
  have hv₂ : volume.real (Metric.ball x₀ r₂) = r₂ ^ N * ω := volume_real_ball_e x₀ hr₂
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

private lemma pow_add_pow_le_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ n : ℕ, 1 ≤ n → x ^ n + y ^ n ≤ (x + y) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hih := ih (by omega)
      have h1 : (x + y) * (x ^ (m + 1) + y ^ (m + 1)) ≤ (x + y) * (x + y) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hih (by linarith)
      have hstep : (x + y) ^ (m + 2) = (x + y) * (x + y) ^ (m + 1) := pow_succ' _ _
      have h2 : (x + y) * (x ^ (m + 1) + y ^ (m + 1)) =
          x ^ (m + 2) + y ^ (m + 2) + x * y ^ (m + 1) + y * x ^ (m + 1) := by
        rw [pow_succ' x (m + 1), pow_succ' y (m + 1)]; ring
      have hnn1 : 0 ≤ x * y ^ (m + 1) := mul_nonneg hx (pow_nonneg hy _)
      have hnn2 : 0 ≤ y * x ^ (m + 1) := mul_nonneg hy (pow_nonneg hx _)
      linarith

private lemma rpow_inv_add_le {k : ℕ} (hk1 : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ ((k : ℝ)⁻¹) ≤ a ^ ((k : ℝ)⁻¹) + b ^ ((k : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := a ^ ((k : ℝ)⁻¹)
  set y : ℝ := b ^ ((k : ℝ)⁻¹)
  have hx : 0 ≤ x := Real.rpow_nonneg ha _
  have hy : 0 ≤ y := Real.rpow_nonneg hb _
  have hxk : x ^ k = a := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
  have hyk : y ^ k = b := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
  have hab : a + b ≤ (x + y) ^ k := by
    rw [← hxk, ← hyk]; exact pow_add_pow_le_add_pow hx hy k hk1
  calc (a + b) ^ ((k : ℝ)⁻¹)
      ≤ ((x + y) ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by linarith) hab (inv_nonneg.mpr hk_pos.le)
    _ = ((x + y) ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) := by rw [Real.rpow_natCast]
    _ = x + y := by
        rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]

private lemma setAverage_add_const_le {x₀ : EuclideanSpace ℝ (Fin N)} {r c : ℝ} (hr : 0 < r)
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
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r) := volume_real_ball_pos_e x₀ hr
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

private lemma setAverage_const_le {x₀ : EuclideanSpace ℝ (Fin N)} {r c : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    (hle : ∀ x ∈ Metric.ball x₀ r, c ≤ g x) :
    c ≤ ⨍ x in Metric.ball x₀ r, g x := by
  have hgi : IntegrableOn g (Metric.ball x₀ r) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      Metric.ball_subset_closedBall
  have hci : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) (Metric.ball x₀ r) :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r) := volume_real_ball_pos_e x₀ hr
  have hint : c * volume.real (Metric.ball x₀ r) ≤ ∫ x in Metric.ball x₀ r, g x := by
    have heq : (∫ _ in Metric.ball x₀ r, c) = c * volume.real (Metric.ball x₀ r) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← heq]
    exact setIntegral_mono_on hci hgi measurableSet_ball hle
  rw [setAverage_eq, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hint (inv_pos.mpr hvol_pos).le
  rwa [mul_left_comm (volume.real (Metric.ball x₀ r))⁻¹ c,
    inv_mul_cancel₀ hvol_pos.ne', mul_one] at hmul

private lemma le_of_ball_le_continuous {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : Continuous v)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hle : ∀ y ∈ Metric.ball x₀ r₀, v y ≤ M) :
    ∀ y ∈ Metric.closedBall x₀ r₀, v y ≤ M := by
  intro y hy
  have hdist : ‖y - x₀‖ ≤ r₀ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hy
  let seq : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun n ↦ x₀ + (1 - 1 / ((n : ℝ) + 2)) • (y - x₀)
  have htend_s : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have htend_seq : Tendsto seq atTop (𝓝 y) := by
    have hsub : x₀ + (1 - 0 : ℝ) • (y - x₀) = y := by simp
    rw [← hsub]
    exact tendsto_const_nhds.add (htend_s.smul tendsto_const_nhds)
  have hmem : ∀ n : ℕ, seq n ∈ Metric.ball x₀ r₀ := fun n ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [seq]
    rw [add_sub_cancel_left, norm_smul]
    have hcoeff_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hcoeff_lt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [Real.norm_of_nonneg hcoeff_pos.le]
    rcases eq_or_lt_of_le (norm_nonneg (y - x₀)) with h0 | hpos
    · rw [← h0, mul_zero]; exact hr₀
    · calc (1 - 1 / ((n : ℝ) + 2)) * ‖y - x₀‖
          < 1 * ‖y - x₀‖ := mul_lt_mul_of_pos_right hcoeff_lt1 hpos
        _ = ‖y - x₀‖ := one_mul _
        _ ≤ r₀ := hdist
  exact le_of_tendsto (hv.continuousAt.tendsto.comp htend_seq)
    (Eventually.of_forall fun n ↦ hle (seq n) (hmem n))

end Helpers

/-! ### 2. One-Scale Excess Decay and Discrete Iteration -/

section ExcessDecay

variable {N : ℕ}

private lemma excess_decay_one_step {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N)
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
            C_dev * ((∫ x in Metric.ball x₀ R, kHessianOp k W x) / R ^ (N - 2 * k)) ^
              ((k : ℝ)⁻¹))
    {x₀ : EuclideanSpace ℝ (Fin N)} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    {W : EuclideanSpace ℝ (Fin N) → ℝ} (hW_cd : ContDiff ℝ 3 W)
    (hW_adm : ∀ x ∈ Metric.ball x₀ (ρ + σ), IsKAdmissibleMatrix k (euclidHessian W x)) :
    (⨍ x in Metric.ball x₀ (ρ / lam), (-W x - ballInfE (fun y ↦ -W y) x₀ (ρ / lam))) ≤
      (1 / 2) * (⨍ x in Metric.ball x₀ ρ, (-W x - ballInfE (fun y ↦ -W y) x₀ ρ)) +
        lam ^ N * C_dev *
          ((∫ x in Metric.ball x₀ ρ, kHessianOp k W x) / ρ ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹) := by
  have hkN : k ≤ N := by omega
  have hlam_pos : 0 < lam := by linarith
  have hlam_gt1 : 1 < lam := by linarith
  have hρ_div : 0 < ρ / lam := div_pos hρ hlam_pos
  have hρ_le : ρ / lam ≤ ρ := div_le_self hρ.le hlam_gt1.le
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -W x
  have hu_cont : Continuous u := hW_cd.continuous.neg
  set mρ : ℝ := ballInfE u x₀ ρ
  set m_in : ℝ := ballInfE u x₀ (ρ / lam)
  set Eρ : ℝ := ⨍ x in Metric.ball x₀ ρ, (u x - mρ)
  set I_rpow : ℝ :=
    ((∫ x in Metric.ball x₀ ρ, kHessianOp k W x) / ρ ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹)
  let W₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ W x + mρ
  have hW₁_cd : ContDiff ℝ 3 W₁ := hW_cd.add contDiff_const
  have hW₁_hess : ∀ x, euclidHessian W₁ x = euclidHessian W x := fun x ↦
    euclidHessian_add_const W mρ x
  have hW₁_adm : ∀ x ∈ Metric.ball x₀ (ρ + σ), IsKAdmissibleMatrix k (euclidHessian W₁ x) :=
    fun x hx ↦ by rw [hW₁_hess x]; exact hW_adm x hx
  have hW₁_adm_ρ : ∀ x ∈ Metric.ball x₀ ρ, IsKAdmissibleMatrix k (euclidHessian W₁ x) :=
    fun x hx ↦ hW₁_adm x (Metric.ball_subset_ball (by linarith) hx)
  have hW₁_np : ∀ x ∈ Metric.closedBall x₀ ρ, W₁ x ≤ 0 := fun x hx ↦ by
    have hle : mρ ≤ u x := ballInfE_le hu_cont hx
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
    refine setAverage_add_const_le hρ hh_cd.continuous.neg (hu_cont.sub continuous_const)
      fun x hx ↦ ?_
    have hle := hW₁_le_h x (Metric.ball_subset_closedBall hx)
    dsimp only [W₁, u] at *; linarith only [hle]
  set c_h : ℝ := ballInfE (fun x ↦ -h x) x₀ (ρ / lam)
  obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := exists_eq_ballInfE hh_cd.continuous.neg hρ_div.le
  have hch_osc : ∀ x ∈ Metric.closedBall x₀ (ρ / lam),
      (-h x) - c_h ≤ (1 / 2) * Eρ + (1 / 2 + C₀ * ρ ^ 2) * δ_h := fun x hx ↦ by
    have h1 := hosc x₀ hρ hδh_pos.le hh_cd hh_adm hh_not hh_np x hx y₂ hy₂_mem
    have hy₂_c : -h y₂ = c_h := hy₂_eq
    linarith only [h1, havg_h, hy₂_c]
  have hm_in_ge : c_h + mρ - δ_h ≤ m_in := by
    refine le_ballInfE hρ_div.le fun y hy ↦ ?_
    have hy_ρ : y ∈ Metric.closedBall x₀ ρ := Metric.closedBall_subset_closedBall hρ_le hy
    have h1 : W₁ y - δ_h ≤ h y := hW₁_le_h y hy_ρ
    have h2 : c_h ≤ -h y := ballInfE_le hh_cd.continuous.neg hy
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
      avg_subball_le hρ_div hρ_le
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
    setAverage_add_const_le hρ_div (hu_cont.sub continuous_const)
      ((hht_cd.continuous.sub hW₁_cd.continuous).max continuous_const) hpt
  have herr_le : (5 / 2 + C₀ * ρ ^ 2) * δ_h ≤ ε := by
    have h1 : (5 / 2 + C₀ * ρ ^ 2) * δ_h ≤ (3 + C₀ * ρ ^ 2) * δ_h :=
      mul_le_mul_of_nonneg_right (by linarith) hδh_pos.le
    have h2 : (3 + C₀ * ρ ^ 2) * δ_h = ε := by
      dsimp only [δ_h]; exact mul_div_cancel₀ ε hden_pos.ne'
    linarith only [h1, h2]
  dsimp only [u, m_in, Eρ, I_rpow] at *
  linarith only [havg_in, hdev_sub, herr_le]

private lemma m_step_le {lam : ℝ} (hlam : 8 ≤ lam) {x₀ : EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hρ : 0 < ρ) {W : EuclideanSpace ℝ (Fin N) → ℝ} (hW : Continuous W) :
    ballInfE (fun y ↦ -W y) x₀ (ρ / lam) - ballInfE (fun y ↦ -W y) x₀ ρ ≤
      lam ^ N * (⨍ x in Metric.ball x₀ ρ, (-W x - ballInfE (fun y ↦ -W y) x₀ ρ)) := by
  have hlam_pos : 0 < lam := by linarith
  have hρ_div : 0 < ρ / lam := div_pos hρ hlam_pos
  have hρ_le : ρ / lam ≤ ρ := div_le_self hρ.le (by linarith)
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ -W y
  have hu : Continuous u := hW.neg
  have h1 : ballInfE u x₀ (ρ / lam) - ballInfE u x₀ ρ ≤
      ⨍ x in Metric.ball x₀ (ρ / lam), (u x - ballInfE u x₀ ρ) :=
    setAverage_const_le hρ_div (hu.sub continuous_const) fun x hx ↦
      sub_le_sub_right (ballInfE_le hu (Metric.ball_subset_closedBall hx)) _
  have h2 : (⨍ x in Metric.ball x₀ (ρ / lam), (u x - ballInfE u x₀ ρ)) ≤
      (ρ / (ρ / lam)) ^ N * (⨍ x in Metric.ball x₀ ρ, (u x - ballInfE u x₀ ρ)) :=
    avg_subball_le hρ_div hρ_le (hu.sub continuous_const) fun x hx ↦
      sub_nonneg.mpr (ballInfE_le hu (Metric.ball_subset_closedBall hx))
  have hratio : ρ / (ρ / lam) = lam := by field_simp [hρ.ne', hlam_pos.ne']
  rw [hratio] at h2
  exact h1.trans h2

private lemma finite_scale_iteration {J : ℕ} (hJ : 1 ≤ J) {C_lam C_dev δ_b : ℝ}
    (hClam : 0 ≤ C_lam) (hCdev : 0 < C_dev)
    {E m a : ℕ → ℝ} (hEJ : 0 ≤ E J) (ha_nn : ∀ j, 0 ≤ a j)
    (hstepE : ∀ j < J, E (j + 1) ≤ (1 / 2) * E j + C_lam * C_dev * a j)
    (hstepM : ∀ j < J, m (j + 1) - m j ≤ C_lam * E j)
    (hE0 : E 0 ≤ 3 * δ_b + C_dev * a 0) (hm0 : m 0 ≤ 3 * δ_b) :
    m J ≤ (3 + 6 * C_lam) * δ_b +
      2 * (C_lam + C_lam ^ 2) * C_dev * ∑ j ∈ Finset.range J, a j := by
  have hsum_half : (1 / 2 : ℝ) * (∑ j ∈ Finset.range J, E j) ≤
      E 0 - E J + C_lam * C_dev * ∑ j ∈ Finset.range J, a j := by
    have hpt : ∀ j ∈ Finset.range J,
        (1 / 2 : ℝ) * E j ≤ (E j - E (j + 1)) + C_lam * C_dev * a j := fun j hj ↦ by
      have := hstepE j (Finset.mem_range.mp hj); linarith
    calc (1 / 2 : ℝ) * (∑ j ∈ Finset.range J, E j)
        = ∑ j ∈ Finset.range J, (1 / 2 : ℝ) * E j := Finset.mul_sum ..
      _ ≤ ∑ j ∈ Finset.range J, ((E j - E (j + 1)) + C_lam * C_dev * a j) :=
          Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range J, (E j - E (j + 1))) +
            ∑ j ∈ Finset.range J, C_lam * C_dev * a j := Finset.sum_add_distrib
      _ = (E 0 - E J) + C_lam * C_dev * ∑ j ∈ Finset.range J, a j := by
          rw [Finset.sum_range_sub' E J, ← Finset.mul_sum]
  have hsumE : ∑ j ∈ Finset.range J, E j ≤
      2 * E 0 + 2 * C_lam * C_dev * ∑ j ∈ Finset.range J, a j := by
    linarith only [hsum_half, hEJ]
  have htel : m J - m 0 ≤ C_lam * ∑ j ∈ Finset.range J, E j := by
    calc m J - m 0
        = ∑ j ∈ Finset.range J, (m (j + 1) - m j) := (Finset.sum_range_sub m J).symm
      _ ≤ ∑ j ∈ Finset.range J, C_lam * E j :=
          Finset.sum_le_sum fun j hj ↦ hstepM j (Finset.mem_range.mp hj)
      _ = C_lam * ∑ j ∈ Finset.range J, E j := (Finset.mul_sum ..).symm
  have ha0 : a 0 ≤ ∑ j ∈ Finset.range J, a j :=
    Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_range.mpr (by omega))
  have hmulE := mul_le_mul_of_nonneg_left hsumE hClam
  have hmul0 := mul_le_mul_of_nonneg_left hE0 (mul_nonneg two_pos.le hClam)
  have hmula0 := mul_le_mul_of_nonneg_left ha0
    (mul_nonneg (mul_nonneg two_pos.le hClam) hCdev.le)
  have hring : C_lam * (2 * (3 * δ_b + C_dev * a 0) +
        2 * C_lam * C_dev * ∑ j ∈ Finset.range J, a j) =
      6 * C_lam * δ_b + 2 * C_lam * C_dev * a 0 +
        2 * C_lam ^ 2 * C_dev * ∑ j ∈ Finset.range J, a j := by ring
  have hring2 : 2 * (C_lam + C_lam ^ 2) * C_dev * ∑ j ∈ Finset.range J, a j =
      2 * C_lam * C_dev * ∑ j ∈ Finset.range J, a j +
        2 * C_lam ^ 2 * C_dev * ∑ j ∈ Finset.range J, a j := by ring
  have hring3 : C_lam * (2 * E 0 + 2 * C_lam * C_dev * ∑ j ∈ Finset.range J, a j) =
      2 * C_lam * E 0 + 2 * C_lam ^ 2 * C_dev * ∑ j ∈ Finset.range J, a j := by ring
  linarith only [htel, hm0, hmulE, hmul0, hmula0, hring, hring2, hring3]

end ExcessDecay

/-! ### 3. Wolff Integral Covering Comparison -/

section WolffComparison

variable {N : ℕ}

private lemma sum_scales_le_wolffIntegral {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N)
    {lam : ℝ} (hlam : 8 ≤ lam)
    {U D : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUcomp : IsCompact (closure U)) (hUsubD : closure U ⊆ D)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_adm : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x))
    {x₀ : EuclideanSpace ℝ (Fin N)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hx₀ : x₀ ∈ U) (hr₀_le_d : r₀ ≤ Metric.diam U)
    {J : ℕ} (hJ : 1 ≤ J) (hJm1 : r₀ < 2 * Metric.diam U / lam ^ (J - 1)) :
    let d : ℝ := Metric.diam U
    let ρ : ℕ → ℝ := fun j ↦ 2 * d / lam ^ j
    let a_v : ℕ → ℝ := fun j ↦
      ((∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x) / (ρ j) ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹)
    let c_step : ℝ := (lam - 1) / (lam * (lam ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹))
    let μU : Measure (EuclideanSpace ℝ (Fin N)) :=
      (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)).restrict U
    ENNReal.ofReal (∑ j ∈ Finset.range J, a_v j) ≤
      ENNReal.ofReal (2 + c_step⁻¹) *
        ∫⁻ t in Set.Ioc ((1 / 2 : ℝ) * r₀) (2 * d),
          TauCeti.wolffIntegrand μU
            (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t := by
  intro d ρ a_v c_step μU
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
  have hlam_pos : 0 < lam := by linarith
  have hlam_gt1 : 1 < lam := by linarith
  have hd_pos : 0 < d := hr₀.trans_le hr₀_le_d
  have hc_pos : 0 < c_step := by
    dsimp only [c_step]
    exact div_pos (by linarith) (mul_pos hlam_pos (Real.rpow_pos_of_pos (pow_pos hlam_pos _) _))
  have hSkv_cont : Continuous (fun x ↦ kHessianOp k v x) :=
    continuous_kHessianOp_e (hv_cd.of_le (by simp))
  have hSkv_nn : ∀ x ∈ U, 0 ≤ kHessianOp k v x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hv_adm x (hUsubD (subset_closure hx)))).2 k hk1 le_rfl
  have hSkv_int_U : IntegrableOn (fun x ↦ kHessianOp k v x) U :=
    (hSkv_cont.continuousOn.integrableOn_compact hUcomp).mono_set subset_closure
  have hμU_ball : ∀ r : ℝ, μU (Metric.ball x₀ r) =
      ENNReal.ofReal (∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v x) := fun r ↦ by
    have hms : MeasurableSet (Metric.ball x₀ r ∩ U) := measurableSet_ball.inter hUo.measurableSet
    have hint : IntegrableOn (fun x ↦ kHessianOp k v x) (Metric.ball x₀ r ∩ U) :=
      hSkv_int_U.mono_set Set.inter_subset_right
    rw [show μU (Metric.ball x₀ r) =
        ((volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)).restrict U)
          (Metric.ball x₀ r) from rfl,
      Measure.restrict_apply measurableSet_ball, withDensity_apply _ hms]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' hms).mpr (Eventually.of_forall fun x hx ↦ hSkv_nn x hx.2))).symm
  have hexp1 : 2 * (k : ℝ) / ((k : ℝ) + 1) * ((k : ℝ) + 1) - (N : ℝ) =
      -((N - 2 * k : ℕ) : ℝ) := by
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hk1_ne, Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hexp2 : 1 / (((k : ℝ) + 1) - 1) = (k : ℝ)⁻¹ := by simp
  have hW_eval : ∀ t : ℝ, 0 < t →
      TauCeti.wolffIntegrand μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t =
        ENNReal.ofReal
          ((((∫ x in Metric.ball x₀ t ∩ U, kHessianOp k v x) / t ^ (N - 2 * k)) ^
              ((k : ℝ)⁻¹)) / t) := fun t ht ↦ by
    have hIt_nn : 0 ≤ ∫ x in Metric.ball x₀ t ∩ U, kHessianOp k v x :=
      setIntegral_nonneg (measurableSet_ball.inter hUo.measurableSet) fun x hx ↦ hSkv_nn x hx.2
    rw [TauCeti.wolffIntegrand_def, hμU_ball t, hexp1, Real.rpow_neg ht.le, Real.rpow_natCast,
      hexp2, ← ENNReal.ofReal_mul hIt_nn, ← div_eq_mul_inv,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hIt_nn (pow_nonneg ht.le _)) hinv_nn,
      ← ENNReal.ofReal_div_of_pos ht]
  set I_full : Set ℝ := Set.Ioc ((1 / 2 : ℝ) * r₀) (2 * d)
  set W_int : ℝ≥0∞ := ∫⁻ t in I_full,
    TauCeti.wolffIntegrand μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t
  have ha_nn : ∀ j : ℕ, 0 ≤ a_v j := fun j ↦ by
    have hρj : 0 < ρ j := div_pos (by positivity) (pow_pos hlam_pos j)
    have hIt_nn : 0 ≤ ∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x :=
      setIntegral_nonneg (measurableSet_ball.inter hUo.measurableSet) fun x hx ↦ hSkv_nn x hx.2
    exact Real.rpow_nonneg (div_nonneg hIt_nn (pow_nonneg hρj.le _)) _
  -- Bound `j = 0` over `Set.Ioc d (2 * d) ⊆ I_full`.
  have hj0_bd : ENNReal.ofReal (a_v 0) ≤ ENNReal.ofReal 2 * W_int := by
    have hsub_full : Set.Ioc d (2 * d) ⊆ I_full := fun t ht ↦
      ⟨by linarith [ht.1], ht.2⟩
    have hI0_eq : ∀ t : ℝ, d < t →
        Metric.ball x₀ t ∩ U = U := fun t ht ↦ by
      refine Set.inter_eq_right.mpr fun y hy ↦ ?_
      rw [Metric.mem_ball]
      exact (Metric.dist_le_diam_of_mem hUb hy hx₀).trans_lt ht
    have hρ0_eq : ρ 0 = 2 * d := by simp [ρ]
    have hpart : ENNReal.ofReal ((1 / 2 : ℝ) * a_v 0) ≤
        ∫⁻ t in Set.Ioc d (2 * d),
          TauCeti.wolffIntegrand μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t := by
      have hconst : ENNReal.ofReal ((1 / 2 : ℝ) * a_v 0) =
          ∫⁻ _ in Set.Ioc d (2 * d), ENNReal.ofReal (a_v 0 / (2 * d)) := by
        rw [setLIntegral_const, Real.volume_Ioc, show 2 * d - d = d by ring,
          ← ENNReal.ofReal_mul (div_nonneg (ha_nn 0) (by positivity))]
        congr 1; field_simp [hd_pos.ne']
      rw [hconst]
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
      have ht_pos : 0 < t := hd_pos.trans ht.1
      rw [hW_eval t ht_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have hU_t : Metric.ball x₀ t ∩ U = U := hI0_eq t ht.1
      have hU_0 : Metric.ball x₀ (ρ 0) ∩ U = U := hI0_eq (ρ 0) (by rw [hρ0_eq]; linarith)
      have hIt_eq : (∫ x in Metric.ball x₀ t ∩ U, kHessianOp k v x) =
          ∫ x in Metric.ball x₀ (ρ 0) ∩ U, kHessianOp k v x := by rw [hU_t, hU_0]
      have hI0_nn : 0 ≤ ∫ x in Metric.ball x₀ (ρ 0) ∩ U, kHessianOp k v x :=
        setIntegral_nonneg (measurableSet_ball.inter hUo.measurableSet) fun x hx ↦ hSkv_nn x hx.2
      have hnum : a_v 0 ≤
          ((∫ x in Metric.ball x₀ t ∩ U, kHessianOp k v x) / t ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹) := by
        dsimp only [a_v]
        rw [hIt_eq, hρ0_eq]
        have hI2d_nn : 0 ≤ ∫ x in Metric.ball x₀ (2 * d) ∩ U, kHessianOp k v x := by
          rwa [← hρ0_eq]
        exact Real.rpow_le_rpow (div_nonneg hI2d_nn (by positivity))
          (div_le_div_of_nonneg_left hI2d_nn (pow_pos ht_pos _)
            (pow_le_pow_left₀ ht_pos.le ht.2 _)) hinv_nn
      exact (div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * d)).trans
        (div_le_div_of_nonneg_left (Real.rpow_nonneg (div_nonneg (by rw [hIt_eq]; exact hI0_nn)
          (pow_nonneg ht_pos.le _)) _) ht_pos ht.2)
    have hmul2 := mul_le_mul_of_nonneg_left (hpart.trans (lintegral_mono_set hsub_full))
      (zero_le (a := ENNReal.ofReal 2))
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * ((1 / 2 : ℝ) * a_v 0) = a_v 0 by ring] at hmul2
    exact hmul2
  -- Bound `j ∈ Finset.Ico 1 J` via pairwise disjoint intervals `S j = Ioc (ρ j) (ρ (j - 1))`.
  let S : ℕ → Set ℝ := fun j ↦ Set.Ioc (ρ j) (ρ (j - 1))
  have hS_sub : ∀ j ∈ Finset.Ico 1 J, S j ⊆ I_full := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjJ : j < J := (Finset.mem_Ico.mp hj).2
    have hρ_le_Jm1 : ρ (J - 1) ≤ ρ j :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlam_pos j)
        (pow_le_pow_right₀ hlam_gt1.le (by omega))
    have hρ_le_top : ρ (j - 1) ≤ 2 * d :=
      div_le_self (by positivity) (one_le_pow₀ hlam_gt1.le)
    intro t ht
    refine ⟨?_, ht.2.trans hρ_le_top⟩
    have : r₀ < ρ (J - 1) := hJm1
    linarith [ht.1]
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.Ico 1 J) : Set ℕ) S := by
    intro j₁ hj₁ j₂ hj₂ hne
    have h1 : 1 ≤ j₁ := (Finset.mem_Ico.mp hj₁).1
    have h2 : 1 ≤ j₂ := (Finset.mem_Ico.mp hj₂).1
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ρ (j₂ - 1) ≤ ρ j₁ :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hlam_pos j₁)
          (pow_le_pow_right₀ hlam_gt1.le (by omega))
      linarith [ht₁.1, ht₂.2]
    · have hle : ρ (j₁ - 1) ≤ ρ j₂ :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hlam_pos j₂)
          (pow_le_pow_right₀ hlam_gt1.le (by omega))
      linarith [ht₂.1, ht₁.2]
  have hstep_j : ∀ j ∈ Finset.Ico 1 J,
      ENNReal.ofReal (c_step * a_v j) ≤
        ∫⁻ t in S j,
          TauCeti.wolffIntegrand μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hρj_pos : 0 < ρ j := div_pos (by positivity) (pow_pos hlam_pos j)
    have hρ_prev : ρ (j - 1) = lam * ρ j := by
      dsimp only [ρ]
      have hpow : lam ^ j = lam * lam ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hj1]
      rw [hpow]
      have hne1 : lam ≠ 0 := hlam_pos.ne'
      have hne2 : lam ^ (j - 1) ≠ 0 := (pow_pos hlam_pos (j - 1)).ne'
      field_simp [hne1, hne2]
    set val : ℝ := a_v j / ((lam ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹) * (lam * ρ j))
    have hval_nn : 0 ≤ val := by
      dsimp only [val]
      exact div_nonneg (ha_nn j)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
    have hconst : ENNReal.ofReal (c_step * a_v j) =
        ∫⁻ _ in S j, ENNReal.ofReal val := by
      rw [setLIntegral_const, show S j = Set.Ioc (ρ j) (ρ (j - 1)) from rfl,
        Real.volume_Ioc, hρ_prev, show lam * ρ j - ρ j = (lam - 1) * ρ j by ring,
        ← ENNReal.ofReal_mul hval_nn]
      congr 1
      dsimp only [c_step, val]
      have hne_p : (lam ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹) ≠ 0 :=
        (Real.rpow_pos_of_pos (pow_pos hlam_pos _) _).ne'
      field_simp [hlam_pos.ne', hρj_pos.ne', hne_p]
    rw [hconst]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := hρj_pos.trans ht.1
    have ht_le : t ≤ lam * ρ j := by rw [← hρ_prev]; exact ht.2
    rw [hW_eval t ht_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hI_mono : (∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x) ≤
        ∫ x in Metric.ball x₀ t ∩ U, kHessianOp k v x := by
      refine setIntegral_mono_set (hSkv_int_U.mono_set Set.inter_subset_right)
        ((ae_restrict_iff' (measurableSet_ball.inter hUo.measurableSet)).mpr
          (Eventually.of_forall fun x hx ↦ hSkv_nn x hx.2))
        (Eventually.of_forall (Set.inter_subset_inter_left U (Metric.ball_subset_ball ht.1.le)))
    have hIj_nn : 0 ≤ ∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x :=
      setIntegral_nonneg (measurableSet_ball.inter hUo.measurableSet) fun x hx ↦ hSkv_nn x hx.2
    have hIt_nn : 0 ≤ ∫ x in Metric.ball x₀ t ∩ U, kHessianOp k v x := hIj_nn.trans hI_mono
    have hpow_le : t ^ (N - 2 * k) ≤ lam ^ (N - 2 * k) * (ρ j) ^ (N - 2 * k) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ ht_pos.le ht_le _
    have hquot_le : (∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x) /
          (lam ^ (N - 2 * k) * (ρ j) ^ (N - 2 * k)) ≤
        (∫ x in Metric.ball x₀ t ∩ U, kHessianOp k v x) / t ^ (N - 2 * k) :=
      (div_le_div_of_nonneg_right hI_mono (by positivity)).trans
        (div_le_div_of_nonneg_left hIt_nn (pow_pos ht_pos _) hpow_le)
    have hrpow_eq : ((∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x) /
          (lam ^ (N - 2 * k) * (ρ j) ^ (N - 2 * k))) ^ ((k : ℝ)⁻¹) =
        a_v j / (lam ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹) := by
      dsimp only [a_v]
      rw [mul_comm (lam ^ (N - 2 * k)), ← div_div,
        Real.div_rpow (div_nonneg hIj_nn (pow_nonneg hρj_pos.le _)) (by positivity)]
    have hnum_le : a_v j / (lam ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹) ≤
        ((∫ x in Metric.ball x₀ t ∩ U, kHessianOp k v x) / t ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹) := by
      rw [← hrpow_eq]
      exact Real.rpow_le_rpow (div_nonneg hIj_nn (by positivity)) hquot_le hinv_nn
    dsimp only [val]
    rw [div_mul_eq_div_div]
    exact (div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ lam * ρ j)).trans
      (div_le_div_of_nonneg_left (Real.rpow_nonneg (div_nonneg hIt_nn (pow_nonneg ht_pos.le _)) _)
        ht_pos ht_le)
  have hsum_Ico : ENNReal.ofReal (c_step * ∑ j ∈ Finset.Ico 1 J, a_v j) ≤ W_int := by
    calc ENNReal.ofReal (c_step * ∑ j ∈ Finset.Ico 1 J, a_v j)
        = ENNReal.ofReal (∑ j ∈ Finset.Ico 1 J, c_step * a_v j) := by rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.Ico 1 J, ENNReal.ofReal (c_step * a_v j) :=
          ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg hc_pos.le (ha_nn j)
      _ ≤ ∑ j ∈ Finset.Ico 1 J, ∫⁻ t in S j,
            TauCeti.wolffIntegrand μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t :=
          Finset.sum_le_sum hstep_j
      _ = ∫⁻ t in ⋃ j ∈ Finset.Ico 1 J, S j,
            TauCeti.wolffIntegrand μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t :=
          (lintegral_biUnion_finset hS_disj (fun _ _ ↦ measurableSet_Ioc) _).symm
      _ ≤ W_int := lintegral_mono_set (Set.iUnion₂_subset hS_sub)
  have hIco_bd : ENNReal.ofReal (∑ j ∈ Finset.Ico 1 J, a_v j) ≤
      ENNReal.ofReal c_step⁻¹ * W_int := by
    have hmul := mul_le_mul_of_nonneg_left hsum_Ico (zero_le (a := ENNReal.ofReal c_step⁻¹))
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), ← mul_assoc,
      inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
    exact hmul
  have hsplit : ∑ j ∈ Finset.range J, a_v j = a_v 0 + ∑ j ∈ Finset.Ico 1 J, a_v j := by
    have hset : Finset.range J = insert 0 (Finset.Ico 1 J) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_insert (by simp)]
  rw [hsplit, ENNReal.ofReal_add (ha_nn 0) (Finset.sum_nonneg fun j _ ↦ ha_nn j)]
  calc ENNReal.ofReal (a_v 0) + ENNReal.ofReal (∑ j ∈ Finset.Ico 1 J, a_v j)
      ≤ ENNReal.ofReal 2 * W_int + ENNReal.ofReal c_step⁻¹ * W_int := add_le_add hj0_bd hIco_bd
    _ = (ENNReal.ofReal 2 + ENNReal.ofReal c_step⁻¹) * W_int := (add_mul ..).symm
    _ = ENNReal.ofReal (2 + c_step⁻¹) * W_int := by
        rw [← ENNReal.ofReal_add (by positivity) (inv_nonneg.mpr hc_pos.le)]

end WolffComparison

/-! ### 4. Subcritical and Critical Fixed-Scale Smooth Wolff Upper Bound -/

section SubcriticalBound

/-- **Subcritical and critical ($1 \le k$, $2k \le N$) fixed-scale smooth Wolff upper bound**:
matches the exact `hsmooth` hypothesis of `wolffBound_of_fixedScale_smooth_wolffBound` with
truncation parameter $c = 1/2$. -/
theorem subcritical_fixedScale_smooth_wolffBound (N k : ℕ) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {U D : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U → IsOpen D →
        Bornology.IsBounded U → IsCompact (closure U) → closure U ⊆ D →
        volume (frontier U) = 0 →
        ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) v →
          (∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x)) →
          (∀ x ∈ frontier U, 0 ≤ v x) →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r₀ : ℝ}, 0 < r₀ →
            Metric.closedBall x₀ r₀ ⊆ U →
            ∀ M : ℝ, (∀ y ∈ Metric.ball x₀ r₀, v y ≤ M) →
              ENNReal.ofReal (-M) ≤ ENNReal.ofReal K *
                ∫⁻ t in Set.Ioc ((1 / 2 : ℝ) * r₀) (2 * Metric.diam U),
                  TauCeti.wolffIntegrand
                    ((volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)).restrict U)
                    (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t := by
  have hkN : k ≤ N := by omega
  have hN : 1 ≤ N := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨lam, C₀, hlam, hC₀_pos, hosc⟩ := osc_contract_of_almostKHarmonic N k hk1 hkN
  obtain ⟨C_dev, hCdev_pos, hdev⟩ := avg_pos_sub_le_kHessian_rpow N k hk1 h2k
  have hlam_pos : 0 < lam := by linarith
  have hlam_gt1 : 1 < lam := by linarith
  set C_lam : ℝ := lam ^ N
  have hClam_pos : 0 < C_lam := pow_pos hlam_pos N
  set C₁ : ℝ := 2 * (C_lam + C_lam ^ 2) * C_dev
  have hC₁_pos : 0 < C₁ := by positivity
  set c_step : ℝ := (lam - 1) / (lam * (lam ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹))
  have hc_step_pos : 0 < c_step :=
    div_pos (by linarith) (mul_pos hlam_pos (Real.rpow_pos_of_pos (pow_pos hlam_pos _) _))
  set K : ℝ := C₁ * (2 + c_step⁻¹)
  have hK_pos : 0 < K := mul_pos hC₁_pos (by positivity)
  refine ⟨K, hK_pos, fun {U D} hUo hDo hUb hUcomp hUsubD hfr {v} hv_cd hv_adm hv_bdry
      {x₀ r₀} hr₀ hball_sub M hv_le ↦ ?_⟩
  have hx₀ : x₀ ∈ U := hball_sub (Metric.mem_closedBall_self hr₀.le)
  have hr₀_le_d : r₀ ≤ Metric.diam U := by
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
    have he₀ : ‖e₀‖ = 1 := by
      dsimp only [e₀, EuclideanSpace.single]; rw [PiLp.norm_single, norm_one]
    have hx₁ : x₀ + r₀ • e₀ ∈ U := hball_sub (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₀.le, he₀, mul_one])
    have hdist := Metric.dist_le_diam_of_mem hUb hx₁ hx₀
    rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₀.le, he₀,
      mul_one] at hdist
  set d : ℝ := Metric.diam U
  have hd_pos : 0 < d := hr₀.trans_le hr₀_le_d
  set R₀ : ℝ := 2 * d
  have hR₀_pos : 0 < R₀ := by positivity
  let ρ : ℕ → ℝ := fun j ↦ R₀ / lam ^ j
  have hρ_pos : ∀ j : ℕ, 0 < ρ j := fun j ↦ div_pos hR₀_pos (pow_pos hlam_pos j)
  have hρ_le_R₀ : ∀ j : ℕ, ρ j ≤ R₀ := fun j ↦
    div_le_self hR₀_pos.le (one_le_pow₀ hlam_gt1.le)
  have hρ_step : ∀ j : ℕ, ρ (j + 1) = ρ j / lam := fun j ↦ by
    dsimp only [ρ]; rw [pow_succ, div_div]
  have hex_J : ∃ J : ℕ, ρ J ≤ r₀ := by
    have htend : Tendsto ρ atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ ↦ (lam⁻¹ : ℝ) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hlam_pos.le)
          (inv_lt_one_of_one_lt₀ hlam_gt1)
      have heq : ρ = fun j ↦ R₀ * (lam⁻¹ : ℝ) ^ j := by
        ext j; dsimp only [ρ]; rw [inv_pow, div_eq_mul_inv]
      rw [heq]
      simpa [mul_zero] using h1.const_mul R₀
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend) r₀ hr₀
    refine ⟨J, ?_⟩
    have h1 := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (hρ_pos J)] at h1
    exact h1.le
  classical
  set J : ℕ := Nat.find hex_J
  have hρJ_le : ρ J ≤ r₀ := Nat.find_spec hex_J
  have hJ_ge1 : 1 ≤ J := by
    by_contra hlt
    have hJ0 : J = 0 := by omega
    rw [hJ0] at hρJ_le
    have : ρ 0 = R₀ := by simp [ρ]
    linarith [hr₀_le_d]
  have hJm1_gt : r₀ < ρ (J - 1) := by
    have hmin := Nat.find_min hex_J (show J - 1 < J by omega)
    exact lt_of_not_ge hmin
  let a_v : ℕ → ℝ := fun j ↦
    ((∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x) / (ρ j) ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹)
  have hv_le_cl : ∀ y ∈ Metric.closedBall x₀ r₀, v y ≤ M :=
    le_of_ball_le_continuous hv_cd.continuous hr₀ hv_le
  have hSkv_nn : ∀ x ∈ U, 0 ≤ kHessianOp k v x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hv_adm x (hUsubD (subset_closure hx)))).2 k hk1 le_rfl
  -- Real upper bound `-M ≤ C₁ * ∑ j ∈ range J, a_v j` by sending `δ_b, η → 0⁺`.
  have hreal_bd : -M ≤ C₁ * ∑ j ∈ Finset.range J, a_v j := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ_b : ℝ := ε / (2 * (3 + 6 * C_lam))
    have hδb_pos : 0 < δ_b := by positivity
    set B_sum : ℝ :=
      C₁ * (∑ j ∈ Finset.range J, ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹)) + 1
    have hB_pos : 0 < B_sum := by
      have hnn : 0 ≤ ∑ j ∈ Finset.range J, ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹) :=
        Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (inv_nonneg.mpr (pow_nonneg (hρ_pos j).le _)) _
      dsimp only [B_sum]; linarith [mul_nonneg hC₁_pos.le hnn]
    set η : ℝ := (ε / (2 * B_sum)) ^ k
    have hη_pos : 0 < η := pow_pos (by positivity) k
    have hη_rpow : η ^ ((k : ℝ)⁻¹) = ε / (2 * B_sum) := by
      dsimp only [η]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ε / (2 * B_sum)),
        mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
    have hU_sub : closure U ⊆ Metric.ball x₀ R₀ := fun x hx ↦ by
      rw [Metric.mem_ball]
      have hdist := Metric.dist_le_diam_of_mem hUb.closure hx (subset_closure hx₀)
      rw [Metric.diam_closure] at hdist
      dsimp only [R₀, d]; linarith
    obtain ⟨σ, W, hσ_pos, hW_cd, hW_strict, hW_le0, hW_sph, hW_le_v, hW_mass⟩ :=
      PaperLib.Analysis.NonlinearPotentialPDE.KHW.exists_global_extension_approx
        hk1 hkN hUo hDo hUcomp hUsubD hfr (hv_cd.of_le (by simp)) hv_adm hv_bdry
        hR₀_pos hU_sub (show (0 : ℝ) < 3 * δ_b by positivity) hη_pos
    let uW : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -W x
    have huW_cont : Continuous uW := hW_cd.continuous.neg
    let m : ℕ → ℝ := fun j ↦ ballInfE uW x₀ (ρ j)
    let E : ℕ → ℝ := fun j ↦ ⨍ x in Metric.ball x₀ (ρ j), (uW x - m j)
    let a_W : ℕ → ℝ := fun j ↦
      ((∫ x in Metric.ball x₀ (ρ j), kHessianOp k W x) / (ρ j) ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹)
    have hW_adm_ball : ∀ j : ℕ, ∀ x ∈ Metric.ball x₀ (ρ j + σ),
        IsKAdmissibleMatrix k (euclidHessian W x) := fun j x hx ↦
      (hW_strict x (Metric.ball_subset_ball (by linarith [hρ_le_R₀ j]) hx)).isKAdmissibleMatrix
    have hEJ_nn : 0 ≤ E J := by
      dsimp only [E, m]
      rw [setAverage_eq, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (setIntegral_nonneg measurableSet_ball fun x hx ↦ ?_)
      exact sub_nonneg.mpr (ballInfE_le huW_cont (Metric.ball_subset_closedBall hx))
    have haW_nn : ∀ j : ℕ, 0 ≤ a_W j := fun j ↦ by
      have hI_nn : 0 ≤ ∫ x in Metric.ball x₀ (ρ j), kHessianOp k W x :=
        setIntegral_nonneg measurableSet_ball fun x hx ↦ by
          rw [kHessianOp_def]
          have ha := hW_adm_ball j x (Metric.ball_subset_ball (by linarith) hx)
          exact ((isKAdmissibleMatrix_iff k _).mp ha).2 k hk1 le_rfl
      exact Real.rpow_nonneg (div_nonneg hI_nn (pow_nonneg (hρ_pos j).le _)) _
    have hstepE : ∀ j < J, E (j + 1) ≤ (1 / 2) * E j + C_lam * C_dev * a_W j := fun j _ ↦ by
      dsimp only [E, m, a_W, C_lam]
      rw [hρ_step j]
      exact excess_decay_one_step hk1 h2k hlam hC₀_pos hosc hdev (hρ_pos j) hσ_pos
        hW_cd (hW_adm_ball j)
    have hstepM : ∀ j < J, m (j + 1) - m j ≤ C_lam * E j := fun j _ ↦ by
      dsimp only [E, m, C_lam]
      rw [hρ_step j]
      exact m_step_le hlam (hρ_pos j) hW_cd.continuous
    have hm0_nn : 0 ≤ m 0 := by
      refine le_ballInfE (hρ_pos 0).le fun x hx ↦ ?_
      have hx' : x ∈ Metric.closedBall x₀ R₀ := by simpa [ρ] using hx
      exact neg_nonneg.mpr (hW_le0 x hx')
    have hm0_le : m 0 ≤ 3 * δ_b := by
      let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
      have he₀ : ‖e₀‖ = 1 := by
        dsimp only [e₀, EuclideanSpace.single]; rw [PiLp.norm_single, norm_one]
      have hz_sph : x₀ + R₀ • e₀ ∈ Metric.sphere x₀ R₀ := by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hR₀_pos.le, he₀, mul_one]
      have hz_cl : x₀ + R₀ • e₀ ∈ Metric.closedBall x₀ (ρ 0) := by
        have h0 : ρ 0 = R₀ := by simp [ρ]
        rw [h0]; exact Metric.sphere_subset_closedBall hz_sph
      have h1 : m 0 ≤ uW (x₀ + R₀ • e₀) := ballInfE_le huW_cont hz_cl
      have h2 : -(3 * δ_b) ≤ W (x₀ + R₀ • e₀) := (zero_sub (3 * δ_b)) ▸ hW_sph _ hz_sph
      dsimp only [uW] at h1; linarith only [h1, h2]
    have hE0_le : E 0 ≤ 3 * δ_b + C_dev * a_W 0 := by
      have h0 : ρ 0 = R₀ := by simp [ρ]
      dsimp only [E, a_W]
      rw [h0]
      let hconst : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ -(3 * δ_b)
      have hconst_adm : ∀ x ∈ Metric.ball x₀ R₀,
          IsKAdmissibleMatrix k (euclidHessian hconst x) := fun x _ ↦ by
        rw [euclidHessian_const]
        exact kw_isKAdm_of_posSemidef k (by ext i j; simp)
          (fun ξ ↦ by simp)
      have hdev0 := hdev x₀ hR₀_pos hW_cd contDiff_const
        (fun x hx ↦ by
          have := hW_adm_ball 0 x (Metric.ball_subset_ball (by rw [h0]; linarith) hx)
          exact this)
        hconst_adm (fun x hx ↦ (zero_sub (3 * δ_b)) ▸ hW_sph x hx)
      have hpt : ∀ x ∈ Metric.ball x₀ R₀,
          uW x - m 0 ≤ max (hconst x - W x) 0 + 3 * δ_b := fun x _ ↦ by
        have hmax : -(3 * δ_b) - W x ≤ max (-(3 * δ_b) - W x) 0 := le_max_left _ _
        dsimp only [uW, hconst]; linarith only [hm0_nn, hmax]
      have havg : (⨍ x in Metric.ball x₀ R₀, (uW x - m 0)) ≤
          (⨍ x in Metric.ball x₀ R₀, max (-(3 * δ_b) - W x) 0) + 3 * δ_b :=
        setAverage_add_const_le hR₀_pos (huW_cont.sub continuous_const)
          ((continuous_const.sub hW_cd.continuous).max continuous_const) hpt
      linarith only [havg, hdev0]
    have hiter := finite_scale_iteration hJ_ge1 hClam_pos.le hCdev_pos hEJ_nn haW_nn hstepE hstepM
      hE0_le hm0_le
    have hmJ_ge : -M ≤ m J := by
      refine le_ballInfE (hρ_pos J).le fun y hy ↦ ?_
      have hy_r₀ : y ∈ Metric.closedBall x₀ r₀ := Metric.closedBall_subset_closedBall hρJ_le hy
      have h1 : W y ≤ v y := hW_le_v y (hball_sub hy_r₀)
      have h2 : v y ≤ M := hv_le_cl y hy_r₀
      dsimp only [uW]; linarith only [h1, h2]
    have haW_le : ∀ j ∈ Finset.range J,
        a_W j ≤ a_v j + η ^ ((k : ℝ)⁻¹) * ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹) := fun j _ ↦ by
      have hmass := hW_mass (ρ j) (hρ_pos j) (hρ_le_R₀ j)
      have hIv_nn : 0 ≤ ∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x :=
        setIntegral_nonneg (measurableSet_ball.inter hUo.measurableSet) fun x hx ↦ hSkv_nn x hx.2
      have hIW_nn : 0 ≤ ∫ x in Metric.ball x₀ (ρ j), kHessianOp k W x :=
        setIntegral_nonneg measurableSet_ball fun x hx ↦ by
          rw [kHessianOp_def]
          have ha := hW_adm_ball j x (Metric.ball_subset_ball (by linarith) hx)
          exact ((isKAdmissibleMatrix_iff k _).mp ha).2 k hk1 le_rfl
      have hden_pos : 0 < (ρ j) ^ (N - 2 * k) := pow_pos (hρ_pos j) _
      have hdiv_le : (∫ x in Metric.ball x₀ (ρ j), kHessianOp k W x) / (ρ j) ^ (N - 2 * k) ≤
          (∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x) / (ρ j) ^ (N - 2 * k) +
            η / (ρ j) ^ (N - 2 * k) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hmass hden_pos.le
      calc a_W j
          ≤ ((∫ x in Metric.ball x₀ (ρ j) ∩ U, kHessianOp k v x) / (ρ j) ^ (N - 2 * k) +
                η / (ρ j) ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹) :=
            Real.rpow_le_rpow (div_nonneg hIW_nn hden_pos.le) hdiv_le (inv_nonneg.mpr hk_pos.le)
        _ ≤ a_v j + (η / (ρ j) ^ (N - 2 * k)) ^ ((k : ℝ)⁻¹) :=
            rpow_inv_add_le hk1 (div_nonneg hIv_nn hden_pos.le) (div_nonneg hη_pos.le hden_pos.le)
        _ = a_v j + η ^ ((k : ℝ)⁻¹) * ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹) := by
            rw [div_eq_mul_inv, Real.mul_rpow hη_pos.le (inv_nonneg.mpr hden_pos.le)]
    have hsum_le : ∑ j ∈ Finset.range J, a_W j ≤
        (∑ j ∈ Finset.range J, a_v j) +
          η ^ ((k : ℝ)⁻¹) * ∑ j ∈ Finset.range J, ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹) := by
      calc ∑ j ∈ Finset.range J, a_W j
          ≤ ∑ j ∈ Finset.range J,
              (a_v j + η ^ ((k : ℝ)⁻¹) * ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹)) :=
            Finset.sum_le_sum haW_le
        _ = (∑ j ∈ Finset.range J, a_v j) +
              ∑ j ∈ Finset.range J,
                η ^ ((k : ℝ)⁻¹) * ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹) := Finset.sum_add_distrib
        _ = (∑ j ∈ Finset.range J, a_v j) +
              η ^ ((k : ℝ)⁻¹) * ∑ j ∈ Finset.range J, ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
    have hterm1 : (3 + 6 * C_lam) * δ_b = ε / 2 := by
      dsimp only [δ_b]; field_simp [show (3 + 6 * C_lam : ℝ) ≠ 0 by positivity]
    have hterm2 : C₁ * (η ^ ((k : ℝ)⁻¹) *
        ∑ j ∈ Finset.range J, ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹)) ≤ ε / 2 := by
      rw [hη_rpow]
      have hle_B : C₁ * ∑ j ∈ Finset.range J, ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹) ≤ B_sum := by
        dsimp only [B_sum]; linarith
      calc C₁ * (ε / (2 * B_sum) *
              ∑ j ∈ Finset.range J, ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹))
          = (C₁ * ∑ j ∈ Finset.range J, ((ρ j) ^ (N - 2 * k))⁻¹ ^ ((k : ℝ)⁻¹)) *
              (ε / (2 * B_sum)) := by ring
        _ ≤ B_sum * (ε / (2 * B_sum)) :=
            mul_le_mul_of_nonneg_right hle_B (by positivity)
        _ = ε / 2 := by field_simp [hB_pos.ne']
    have hC₁_sum := mul_le_mul_of_nonneg_left hsum_le hC₁_pos.le
    rw [mul_add] at hC₁_sum
    have hC₁_eq : 2 * (C_lam + C_lam ^ 2) * C_dev = C₁ := rfl
    rw [hC₁_eq] at hiter
    linarith only [hmJ_ge, hiter, hC₁_sum, hterm1, hterm2]
  -- Compare `∑ j ∈ range J, a_v j` to the truncated Wolff integral.
  have hwolff := sum_scales_le_wolffIntegral hk1 h2k hlam hUo hUb hUcomp hUsubD hv_cd hv_adm hr₀
    hx₀ hr₀_le_d hJ_ge1 hJm1_gt
  calc ENNReal.ofReal (-M)
      ≤ ENNReal.ofReal (C₁ * ∑ j ∈ Finset.range J, a_v j) := ENNReal.ofReal_le_ofReal hreal_bd
    _ = ENNReal.ofReal C₁ * ENNReal.ofReal (∑ j ∈ Finset.range J, a_v j) :=
        ENNReal.ofReal_mul hC₁_pos.le
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (2 + c_step⁻¹) *
          ∫⁻ t in Set.Ioc ((1 / 2 : ℝ) * r₀) (2 * d),
            TauCeti.wolffIntegrand
              ((volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)).restrict U)
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t) :=
        mul_le_mul_of_nonneg_left hwolff zero_le
    _ = ENNReal.ofReal K *
          ∫⁻ t in Set.Ioc ((1 / 2 : ℝ) * r₀) (2 * d),
            TauCeti.wolffIntegrand
              ((volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k v x)).restrict U)
              (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) x₀ t := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁_pos.le]

end SubcriticalBound

end TauCeti.PDE

end
