module

public import PaperLib.NumericalAnalysis.NeuralNetwork.WideNTKCore
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Perturbation Bounds and Directional Second Derivatives for Wide Neural Tangent Kernels

Under standard Lean axioms, this internal support module proves:
1. Pre-activation perturbation bounds (`norm_ntkPreAct_sub_le_of_ball`), backward adjoint norm and
   perturbation bounds (`norm_ntkAdjPre_le_of_ball`, `norm_ntkAdjPre_sub_le_of_ball`,
   `norm_ntkBackVec_le_of_ball`), and gradient norm bounds (`norm_ntkGrad_le_of_ball`) on
   parameter balls `Metric.closedBall θ₀ R`.
2. Exact 1D directional first and second derivatives along `t ↦ θ + t • w`
   (`hasDerivAt_ntkHidden_line`, `secondDeriv_ntkEval_line_eq`), the telescoping second-derivative
   formula (`ntkEvalD2_eq_sum`), and the unit-direction bound `abs_ntkEvalD2_le_balanced`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace NeuralNetwork

section InternalBounds

private lemma ball_setup_nonneg {ρ : ℝ → ℝ} {L : ℕ} {d : Fin (L + 1) → ℕ} (hL : 0 < L)
    (hd : ∀ l, 0 < d l) {κ B₁ Λ₀ R : ℝ} (hκ : 1 ≤ κ) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁)
    {θ₀ : NTKParamSpace d}
    (hΛ : ∀ l : Fin L,
      ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
        Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)) ∧
      ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)))
    (hR : 0 ≤ R) :
    0 ≤ κ ∧ 0 ≤ B₁ ∧ 0 ≤ Λ₀ ∧ 0 ≤ Λ₀ + R := by
  let l0 : Fin L := ⟨0, hL⟩
  have hsq_pos : 0 < Real.sqrt (max (d l0.castSucc : ℝ) (d l0.succ)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (by exact_mod_cast hd l0.castSucc) (le_max_left _ _))
  have hΛ₀ : 0 ≤ Λ₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΛ l0).1) hsq_pos
  exact ⟨zero_le_one.trans hκ, (abs_nonneg _).trans (hB₁ 0), hΛ₀, add_nonneg hΛ₀ hR⟩

private lemma gamma_nonneg_of_wc {ρ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) {d : Fin (L + 1) → ℕ}
    {θ₀ : NTKParamSpace d} {x : EuclideanSpace ℝ (Fin (d 0))} {Λ₀ γ₀ : ℝ}
    (hm_pos : 0 < Real.sqrt (minHiddenWidth d)) (hwc : IsNTKWellConditioned ρ d θ₀ x Λ₀ γ₀) :
    0 ≤ γ₀ := by
  let l0 : Fin L := ⟨0, hL⟩
  exact (div_le_div_iff_of_pos_right hm_pos).mp
    (by simpa only [zero_div] using (norm_nonneg _).trans (hwc.2 l0))

private lemma sqrt_max_div_sqrt_le_kappa {L : ℕ} {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (i : Fin L) (hi0 : 0 < i.val) :
    Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) / Real.sqrt (d i.castSucc) ≤ κ := by
  by_cases hi1 : i.val + 1 < L
  · have h1 := sqrt_max_div_sqrt_le_of_balanced hd hκ hbal i hi0 hi1
    have h2 : Real.sqrt κ ≤ κ := by
      calc Real.sqrt κ
          ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hκ (by decide))
        _ = κ := Real.sqrt_sq (zero_le_one.trans hκ)
    exact h1.trans h2
  · have hieq : i.val + 1 = L := by omega
    have hisucc : i.succ = Fin.last L := Fin.ext (by simp [hieq])
    have hd1 : (d i.succ : ℝ) ≤ d i.castSucc := by
      rw [hisucc, hd_out]
      exact_mod_cast hd i.castSucc
    rw [max_eq_left hd1]
    have hpos : Real.sqrt (d i.castSucc) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast hd i.castSucc)).ne'
    rw [div_self hpos]
    exact hκ

private lemma norm_toLp_ofLp_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v.ofLp‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

lemma hidden_cast_apply {ρ : ℝ → ℝ} {L : ℕ} {d : Fin (L + 1) → ℕ}
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    {a b : Fin (L + 1)} (hab : a = b) (r : Fin (d b)) :
    ntkHidden ρ d θ x b r =
      ntkHidden ρ d θ x a (Fin.cast (congrArg d hab.symm) r) := by
  subst hab; rfl

lemma backHidden_cast_apply {ρ : ℝ → ℝ} {L : ℕ} {d : Fin (L + 1) → ℕ}
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    {a b : Fin (L + 1)} (hab : a = b) (r : Fin (d b)) :
    ntkBackHidden ρ d θ x b r =
      ntkBackHidden ρ d θ x a (Fin.cast (congrArg d hab.symm) r) := by
  subst hab; rfl

private lemma fin_sum_sq_cast {m n : ℕ} (h : m = n) (f : Fin m → ℝ) :
    (∑ i : Fin m, f i ^ 2) = ∑ j : Fin n, f (Fin.cast h.symm j) ^ 2 := by
  subst h; rfl

private lemma norm_ntkBackHidden_last {ρ : ℝ → ℝ} {L : ℕ} {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ‖ntkBackHidden ρ d θ x (Fin.last L)‖ = 1 := by
  rw [ntkBackHidden_last, EuclideanSpace.norm_eq]
  have hr0 : (⟨0, hd (Fin.last L)⟩ : Fin (d (Fin.last L))) ∈ Finset.univ := Finset.mem_univ _
  have hsum : (∑ r : Fin (d (Fin.last L)),
      ‖(WithLp.toLp 2 (fun r : Fin (d (Fin.last L)) ↦ if r.val = 0 then (1 : ℝ) else 0) :
        EuclideanSpace ℝ (Fin (d (Fin.last L)))) r‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hd (Fin.last L)⟩]
    · simp
    · intro r _ hr
      have hr' : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [hr']
    · intro hmem; exact False.elim (hmem hr0)
  rw [hsum, Real.sqrt_one]

lemma norm_ntkPreAct_sub_le_of_ball {ρ : ℝ → ℝ} {L : ℕ} {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) {κ B₀ B₁ Bₓ Λ₀ R : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hdiff : Differentiable ℝ ρ) (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁)
    {θ θ₀ : NTKParamSpace d}
    (hΛ : ∀ l : Fin L,
      ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
        Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)) ∧
      ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)))
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R)
    {x : EuclideanSpace ℝ (Fin (d 0))} (hx : ‖x‖ ≤ Bₓ)
    (i : Fin L) (hi : i.val + 1 < L) :
    ‖ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) -
        ntkPreAct (θ₀ i) (ntkHidden ρ d θ₀ x i.castSucc)‖ ≤
      ntkPreActDiffBound κ B₁ Λ₀ R (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) L) (i.val + 1) := by
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans hB₀
  have hBₓ_nn : 0 ≤ Bₓ := (norm_nonneg _).trans hx
  have hL_pos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hi
  obtain ⟨hκ_nn, hB₁_nn, hΛ₀_nn, hΛ_nn⟩ := ball_setup_nonneg hL_pos hd hκ hB₁ hΛ hR
  set Hmax := ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) L
  have hH_nn : 0 ≤ Hmax := ntkHiddenFactor_nonneg hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ_nn L
  suffices h : ∀ k : ℕ, ∀ j : Fin L, j.val = k → j.val + 1 < L →
      ‖ntkPreAct (θ j) (ntkHidden ρ d θ x j.castSucc) -
        ntkPreAct (θ₀ j) (ntkHidden ρ d θ₀ x j.castSucc)‖ ≤
        ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1) from
    h i.val i rfl hi
  intro k
  induction k with
  | zero =>
    intro l hl _
    have hl0 : l = ⟨0, hL_pos⟩ := Fin.ext hl
    subst hl0
    let l0 : Fin L := ⟨0, hL_pos⟩
    let x0 : EuclideanSpace ℝ (Fin (d l0.castSucc)) := x
    have hxθ : ntkHidden ρ d θ x l0.castSucc = x0 := ntkHidden_zero ρ d θ x
    have hxθ₀ : ntkHidden ρ d θ₀ x l0.castSucc = x0 := ntkHidden_zero ρ d θ₀ x
    rw [hxθ, hxθ₀]
    have heq : ntkPreAct (θ l0) x0 - ntkPreAct (θ₀ l0) x0 =
        ((d l0.castSucc : ℝ)⁻¹).sqrt •
          ((θ l0 - θ₀ l0).weight.toEuclideanLin.toContinuousLinearMap x0 +
            (θ l0 - θ₀ l0).bias) := by
      ext r
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, ntkPreAct_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        NTKLayer.weight_sub, NTKLayer.bias_sub, Matrix.sub_apply, sub_mul, smul_eq_mul]
      rw [Finset.sum_sub_distrib]
      ring
    rw [heq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hW := opNorm_weight_sub_le hθ l0
    have hb := norm_bias_sub_le hθ l0
    have hinv1 : ((d l0.castSucc : ℝ)⁻¹).sqrt ≤ 1 := by
      rw [Real.sqrt_inv]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hd l0.castSucc))
    have hBxH : Bₓ ≤ Hmax :=
      ntkHiddenFactor_mono hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ_nn (Nat.zero_le L)
    have hnorm : ‖(θ l0 - θ₀ l0).weight.toEuclideanLin.toContinuousLinearMap x0 +
          (θ l0 - θ₀ l0).bias‖ ≤ R * (Hmax + 1) := by
      calc ‖(θ l0 - θ₀ l0).weight.toEuclideanLin.toContinuousLinearMap x0 +
              (θ l0 - θ₀ l0).bias‖
          ≤ ‖(θ l0 - θ₀ l0).weight.toEuclideanLin.toContinuousLinearMap x0‖ +
              ‖(θ l0 - θ₀ l0).bias‖ := norm_add_le _ _
        _ ≤ R * Bₓ + R := add_le_add
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hW hx (norm_nonneg _) hR)) hb
        _ ≤ R * Hmax + R := by gcongr
        _ = R * (Hmax + 1) := by ring
    rw [ntkPreActDiffBound_succ, ntkPreActDiffBound_zero]
    calc ((d l0.castSucc : ℝ)⁻¹).sqrt * _
        ≤ 1 * (R * (Hmax + 1)) := mul_le_mul hinv1 hnorm (norm_nonneg _) zero_le_one
      _ = R * (Hmax + 1) + (Λ₀ * κ * B₁ + 1) * 0 := by ring
  | succ k ih =>
    intro l hl hl_lt
    let j : Fin L := ⟨k, by omega⟩
    have hj_eq : j.val = k := rfl
    have hj_succ : j.succ = l.castSucc := Fin.ext (by simp [j, hl])
    have hj_lt : j.val + 1 < L := by simp [j]; omega
    have ih' := ih j hj_eq hj_lt
    set h := ntkHidden ρ d θ x l.castSucc
    set h₀ := ntkHidden ρ d θ₀ x l.castSucc
    have heq : ntkPreAct (θ l) h - ntkPreAct (θ₀ l) h₀ =
        ((d l.castSucc : ℝ)⁻¹).sqrt •
          ((θ l - θ₀ l).weight.toEuclideanLin.toContinuousLinearMap h +
            (θ l - θ₀ l).bias +
            (θ₀ l).weight.toEuclideanLin.toContinuousLinearMap (h - h₀)) := by
      ext r
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, ntkPreAct_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        NTKLayer.weight_sub, NTKLayer.bias_sub, Matrix.sub_apply, sub_mul, mul_sub, smul_eq_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    have hh_norm : ‖h‖ ≤ Hmax * Real.sqrt (d l.castSucc) := by
      have h1 := norm_ntkHidden_le_of_ball hd hκ hbal hdiff hB₀ hB₁ hΛ hθ hx l.castSucc
        (by rw [Fin.val_castSucc]; omega)
      have h2 := ntkHiddenFactor_mono hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ_nn
        (by simp : l.castSucc.val ≤ L)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    have hh_diff : ‖h - h₀‖ ≤
        B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1) := by
      let z := ntkPreAct (θ j) (ntkHidden ρ d θ x j.castSucc)
      let z₀ := ntkPreAct (θ₀ j) (ntkHidden ρ d θ₀ x j.castSucc)
      have hsq : ‖h - h₀‖ ^ 2 ≤ (B₁ * ‖z - z₀‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
          Finset.mul_sum, fin_sum_sq_cast (congrArg d hj_succ.symm) (fun i ↦ (h - h₀) i)]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hr : |(h - h₀) (Fin.cast (congrArg d hj_succ.symm).symm r)| ≤ B₁ * |(z - z₀) r| := by
          have hr1 : h (Fin.cast (congrArg d hj_succ.symm).symm r) = ρ (z r) := by
            dsimp [h, z]
            rw [← hidden_cast_apply θ x hj_succ.symm r, ntkHidden_succ_of_lt ρ d θ x j hj_lt]
            rfl
          have hr0 : h₀ (Fin.cast (congrArg d hj_succ.symm).symm r) = ρ (z₀ r) := by
            dsimp [h₀, z₀]
            rw [← hidden_cast_apply θ₀ x hj_succ.symm r, ntkHidden_succ_of_lt ρ d θ₀ x j hj_lt]
            rfl
          rw [PiLp.sub_apply, PiLp.sub_apply, hr1, hr0]
          exact abs_sub_le_of_deriv_bound hdiff hB₁ (z r) (z₀ r)
        simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
          pow_le_pow_left₀ (abs_nonneg _) hr 2
      have hle : ‖h - h₀‖ ≤ B₁ * ‖z - z₀‖ :=
        (abs_le_of_sq_le_sq' hsq (by positivity)).2
      exact hle.trans (mul_le_mul_of_nonneg_left ih' hB₁_nn)
    have hl_pos : 0 < l.val := by omega
    have hratio : Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) /
          Real.sqrt (d l.castSucc) ≤ κ := by
      have h1 := sqrt_max_div_sqrt_le_of_balanced hd hκ hbal l hl_pos hl_lt
      have h2 : Real.sqrt κ ≤ κ := by
        calc Real.sqrt κ
            ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hκ (by decide))
          _ = κ := Real.sqrt_sq hκ_nn
      exact h1.trans h2
    have hinv_le : ((d l.castSucc : ℝ)⁻¹).sqrt ≤ 1 := by
      rw [Real.sqrt_inv]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hd l.castSucc))
    have hinv_mul : ((d l.castSucc : ℝ)⁻¹).sqrt * Real.sqrt (d l.castSucc) = 1 := by
      rw [Real.sqrt_inv, inv_mul_cancel₀
        (Real.sqrt_pos.mpr (by exact_mod_cast hd l.castSucc)).ne']
    have hW := opNorm_weight_sub_le hθ l
    have hb := norm_bias_sub_le hθ l
    have hW0 := (hΛ l).1
    have hZ_nn := ntkPreActDiffBound_nonneg hκ_nn hB₁_nn hΛ₀_nn hR hH_nn (j.val + 1)
    rw [heq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have htri : ‖(θ l - θ₀ l).weight.toEuclideanLin.toContinuousLinearMap h +
          (θ l - θ₀ l).bias +
          (θ₀ l).weight.toEuclideanLin.toContinuousLinearMap (h - h₀)‖ ≤
        R * (Hmax * Real.sqrt (d l.castSucc)) + R +
          Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) *
            (B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1)) := by
      have t1 : ‖(θ l - θ₀ l).weight.toEuclideanLin.toContinuousLinearMap h‖ ≤
          R * (Hmax * Real.sqrt (d l.castSucc)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hW hh_norm (norm_nonneg _) hR)
      have t3 : ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap (h - h₀)‖ ≤
          Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) *
            (B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hW0 hh_diff (norm_nonneg _) (by positivity))
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 hb)) t3)
    have hdist : ((d l.castSucc : ℝ)⁻¹).sqrt * (R * (Hmax * Real.sqrt (d l.castSucc)) + R +
          Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) *
            (B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1))) ≤
        R * (Hmax + 1) +
          (Λ₀ * κ * B₁ + 1) * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1) := by
      have s1 : ((d l.castSucc : ℝ)⁻¹).sqrt * (R * (Hmax * Real.sqrt (d l.castSucc))) =
          R * Hmax := by
        calc ((d l.castSucc : ℝ)⁻¹).sqrt * (R * (Hmax * Real.sqrt (d l.castSucc)))
            = R * Hmax * (((d l.castSucc : ℝ)⁻¹).sqrt * Real.sqrt (d l.castSucc)) := by ring
          _ = R * Hmax * 1 := by rw [hinv_mul]
          _ = R * Hmax := mul_one _
      have s2 : ((d l.castSucc : ℝ)⁻¹).sqrt * R ≤ R :=
        mul_le_of_le_one_left hR hinv_le
      have s3 : ((d l.castSucc : ℝ)⁻¹).sqrt *
            (Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) *
              (B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1))) ≤
          Λ₀ * κ * B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1) := by
        have hrat : ((d l.castSucc : ℝ)⁻¹).sqrt *
              Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) ≤ κ := by
          simpa [Real.sqrt_inv, inv_mul_eq_div] using hratio
        calc ((d l.castSucc : ℝ)⁻¹).sqrt *
              (Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) *
                (B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1)))
            = Λ₀ * (((d l.castSucc : ℝ)⁻¹).sqrt *
                Real.sqrt (max (d l.castSucc : ℝ) (d l.succ))) *
                (B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1)) := by ring
          _ ≤ Λ₀ * κ * (B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1)) := by
              gcongr
          _ = Λ₀ * κ * B₁ * ntkPreActDiffBound κ B₁ Λ₀ R Hmax (j.val + 1) := by ring
      rw [mul_add, mul_add]
      linarith
    have hstep := (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans hdist
    have hval : l.val + 1 = j.val + 1 + 1 := by omega
    rw [hval, ntkPreActDiffBound_succ]
    exact hstep

lemma norm_ntkAdjPre_le_of_ball {ρ : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ B₁ Λ₀ R : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hB₁ : ∀ z, |deriv ρ z| ≤ B₁)
    {θ θ₀ : NTKParamSpace d}
    (hΛ : ∀ l : Fin L,
      ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
        Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)) ∧
      ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)))
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R)
    (x : EuclideanSpace ℝ (Fin (d 0))) (i : Fin L) :
    ‖ntkAdjPre ρ d θ x i‖ ≤
      ntkAdjNormBound κ B₁ (Λ₀ + R) (L - 1 - i.val) := by
  obtain ⟨hκ_nn, hB₁_nn, _, hΛ_nn⟩ := ball_setup_nonneg (by omega) hd hκ hB₁ hΛ hR
  suffices h : ∀ k : ℕ, ∀ j : Fin L, L - 1 - j.val = k →
      ‖ntkAdjPre ρ d θ x j‖ ≤ ntkAdjNormBound κ B₁ (Λ₀ + R) k from
    h (L - 1 - i.val) i rfl
  intro k
  induction k with
  | zero =>
    intro j hj
    have hnlt : ¬ (j.val + 1 < L) := by omega
    have hjsucc : Fin.last L = j.succ := Fin.ext (by simp; omega)
    have hadj : ‖ntkAdjPre ρ d θ x j‖ = 1 := by
      have heq : ntkAdjPre ρ d θ x j =
          WithLp.toLp 2 (fun r : Fin (d j.succ) ↦ if r.val = 0 then (1 : ℝ) else 0) := by
        ext r
        rw [ntkAdjPre_apply]
        split_ifs
        rw [backHidden_cast_apply θ x hjsucc r, ntkBackHidden_last]
        simp
      rw [heq, EuclideanSpace.norm_eq]
      have hsum : (∑ r : Fin (d j.succ),
          ‖(WithLp.toLp 2 (fun r : Fin (d j.succ) ↦ if r.val = 0 then (1 : ℝ) else 0) :
            EuclideanSpace ℝ (Fin (d j.succ))) r‖ ^ 2) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hd j.succ⟩]
        · simp
        · intro r _ hr
          have hr' : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
          simp [hr']
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hsum, Real.sqrt_one]
    rw [hadj]
    exact le_rfl
  | succ k ih =>
    intro j hj
    have hjlt : j.val + 1 < L := by omega
    let j' : Fin L := ⟨j.val + 1, hjlt⟩
    have hj'eq : L - 1 - j'.val = k := by simp [j']; omega
    have ih' := ih j' hj'eq
    have hj'cast : j'.castSucc = j.succ := Fin.ext (by simp [j'])
    have hadj_le : ‖ntkAdjPre ρ d θ x j‖ ≤
        B₁ * ‖ntkBackHidden ρ d θ x j'.castSucc‖ := by
      have hsq : ‖ntkAdjPre ρ d θ x j‖ ^ 2 ≤
          (B₁ * ‖ntkBackHidden ρ d θ x j'.castSucc‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
          Finset.mul_sum, fin_sum_sq_cast (congrArg d hj'cast.symm)]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hr : |ntkAdjPre ρ d θ x j (Fin.cast (congrArg d hj'cast.symm).symm r)| ≤
            B₁ * |ntkBackHidden ρ d θ x j'.castSucc r| := by
          rw [ntkAdjPre_apply]
          split_ifs
          rw [abs_mul, backHidden_cast_apply θ x hj'cast.symm]
          exact mul_le_mul_of_nonneg_right (hB₁ _) (abs_nonneg _)
        simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
          pow_le_pow_left₀ (abs_nonneg _) hr 2
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hback_le : ‖ntkBackHidden ρ d θ x j'.castSucc‖ ≤
        (Λ₀ + R) * κ * ‖ntkAdjPre ρ d θ x j'‖ := by
      rw [ntkBackHidden_castSucc_eq_transpose_mulVec, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hW := opNorm_weight_ball_le hd (fun l ↦ (hΛ l).1) hθ j'
      rw [← opNorm_transpose_eq] at hW
      have hratio := sqrt_max_div_sqrt_le_kappa hd hd_out hκ hbal j' (by simp [j'])
      have hrat : ((d j'.castSucc : ℝ)⁻¹).sqrt *
            Real.sqrt (max (d j'.castSucc : ℝ) (d j'.succ)) ≤ κ := by
        simpa [Real.sqrt_inv, inv_mul_eq_div] using hratio
      calc ((d j'.castSucc : ℝ)⁻¹).sqrt *
            ‖(θ j').weightᵀ.toEuclideanLin.toContinuousLinearMap (ntkAdjPre ρ d θ x j')‖
          ≤ ((d j'.castSucc : ℝ)⁻¹).sqrt *
              ((Λ₀ + R) * Real.sqrt (max (d j'.castSucc : ℝ) (d j'.succ)) *
                ‖ntkAdjPre ρ d θ x j'‖) := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
        _ = (Λ₀ + R) * (((d j'.castSucc : ℝ)⁻¹).sqrt *
              Real.sqrt (max (d j'.castSucc : ℝ) (d j'.succ))) *
              ‖ntkAdjPre ρ d θ x j'‖ := by ring
        _ ≤ (Λ₀ + R) * κ * ‖ntkAdjPre ρ d θ x j'‖ := by gcongr
    have hnn := ntkAdjNormBound_nonneg hκ_nn hB₁_nn hΛ_nn k
    have hprod : B₁ * (Λ₀ + R) * κ * ‖ntkAdjPre ρ d θ x j'‖ ≤
        B₁ * (Λ₀ + R) * κ * ntkAdjNormBound κ B₁ (Λ₀ + R) k :=
      mul_le_mul_of_nonneg_left ih' (by positivity)
    rw [ntkAdjNormBound_succ]
    calc ‖ntkAdjPre ρ d θ x j‖
        ≤ B₁ * ((Λ₀ + R) * κ * ‖ntkAdjPre ρ d θ x j'‖) :=
          hadj_le.trans (mul_le_mul_of_nonneg_left hback_le hB₁_nn)
      _ = B₁ * (Λ₀ + R) * κ * ‖ntkAdjPre ρ d θ x j'‖ := by ring
      _ ≤ (B₁ * (Λ₀ + R) * κ + 1) * ntkAdjNormBound κ B₁ (Λ₀ + R) k := by
          linarith

lemma norm_ntkAdjPre_sub_le_of_ball {ρ : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ}
    (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hdiff1 : Differentiable ℝ ρ) (hdiff2 : Differentiable ℝ (deriv ρ))
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁) (hB₂ : ∀ z, |deriv (deriv ρ) z| ≤ B₂)
    {θ θ₀ : NTKParamSpace d} {x : EuclideanSpace ℝ (Fin (d 0))}
    (hwc : IsNTKWellConditioned ρ d θ₀ x Λ₀ γ₀)
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R) (hx : ‖x‖ ≤ Bₓ)
    (i : Fin L) :
    let Hmax := ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) L
    let Zdiff := ntkPreActDiffBound κ B₁ Λ₀ R Hmax L
    let Gmax := ntkAdjNormBound κ B₁ (Λ₀ + R) L
    ‖ntkAdjPre ρ d θ x i - ntkAdjPre ρ d θ₀ x i‖ ≤
      ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax (L - 1 - i.val) /
        Real.sqrt (minHiddenWidth d) := by
  have hm_pos : (0 : ℝ) < Real.sqrt (minHiddenWidth d) :=
    Real.sqrt_pos.mpr (by exact_mod_cast minHiddenWidth_pos hL hd)
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans hB₀
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  have hBₓ_nn : 0 ≤ Bₓ := (norm_nonneg _).trans hx
  obtain ⟨hκ_nn, hB₁_nn, hΛ₀_nn, hΛ_nn⟩ := ball_setup_nonneg (by omega) hd hκ hB₁ hwc.1 hR
  have hγ₀_nn : 0 ≤ γ₀ := gamma_nonneg_of_wc (by omega) hm_pos hwc
  set Hmax := ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) L
  set Zdiff := ntkPreActDiffBound κ B₁ Λ₀ R Hmax L
  set Gmax := ntkAdjNormBound κ B₁ (Λ₀ + R) L
  have hH_nn : 0 ≤ Hmax := ntkHiddenFactor_nonneg hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ_nn L
  have hZ_nn : 0 ≤ Zdiff := ntkPreActDiffBound_nonneg hκ_nn hB₁_nn hΛ₀_nn hR hH_nn L
  have hG_nn : 0 ≤ Gmax := ntkAdjNormBound_nonneg hκ_nn hB₁_nn hΛ_nn L
  suffices h : ∀ k : ℕ, ∀ j : Fin L, L - 1 - j.val = k →
      ‖ntkAdjPre ρ d θ x j - ntkAdjPre ρ d θ₀ x j‖ ≤
        ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax k / Real.sqrt (minHiddenWidth d) from
    h (L - 1 - i.val) i rfl
  intro k
  induction k with
  | zero =>
    intro j hj
    have hnlt : ¬ (j.val + 1 < L) := by omega
    have hjsucc : Fin.last L = j.succ := Fin.ext (by simp; omega)
    have heq : ntkAdjPre ρ d θ x j = ntkAdjPre ρ d θ₀ x j := by
      ext r
      rw [ntkAdjPre_apply, ntkAdjPre_apply]
      split_ifs
      rw [backHidden_cast_apply θ x hjsucc r, backHidden_cast_apply θ₀ x hjsucc r,
        ntkBackHidden_last, ntkBackHidden_last]
    rw [heq, sub_self, norm_zero, ntkAdjDiffBound_zero, zero_div]
  | succ k ih =>
    intro j hj
    have hjlt : j.val + 1 < L := by omega
    let j' : Fin L := ⟨j.val + 1, hjlt⟩
    have hj'eq : L - 1 - j'.val = k := by simp [j']; omega
    have ih' := ih j' hj'eq
    have hj'pos : 0 < j'.val := by simp [j']
    have hj'cast : j'.castSucc = j.succ := Fin.ext (by simp [j'])
    set C := ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax k
    have hC_nn : 0 ≤ C := ntkAdjDiffBound_nonneg hκ_nn hB₁_nn hB₂_nn hΛ₀_nn hγ₀_nn hR hZ_nn hG_nn k
    have hback_sub : ‖ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j'‖ ≤
        (Λ₀ * κ * C + R * Gmax) / Real.sqrt (minHiddenWidth d) := by
      rw [ntkBackVec_of_pos ρ d θ x j' hj'pos, ntkBackVec_of_pos ρ d θ₀ x j' hj'pos,
        ntkBackHidden_castSucc_eq_transpose_mulVec, ntkBackHidden_castSucc_eq_transpose_mulVec]
      have heq : ((d j'.castSucc : ℝ)⁻¹).sqrt •
            (θ j').weightᵀ.toEuclideanLin.toContinuousLinearMap (ntkAdjPre ρ d θ x j') -
          ((d j'.castSucc : ℝ)⁻¹).sqrt •
            (θ₀ j').weightᵀ.toEuclideanLin.toContinuousLinearMap (ntkAdjPre ρ d θ₀ x j') =
          ((d j'.castSucc : ℝ)⁻¹).sqrt •
            ((θ₀ j').weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x j' - ntkAdjPre ρ d θ₀ x j') +
              (θ j' - θ₀ j').weightᵀ.toEuclideanLin.toContinuousLinearMap
                (ntkAdjPre ρ d θ x j')) := by
        rw [NTKLayer.weight_sub, Matrix.transpose_sub, map_sub, map_sub]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply]
        module
      rw [heq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hW0 := (hwc.1 j').1
      rw [← opNorm_transpose_eq] at hW0
      have hWd := opNorm_weight_sub_le hθ j'
      rw [← opNorm_transpose_eq] at hWd
      have hG := (norm_ntkAdjPre_le_of_ball hL hd hd_out hκ hbal hB₁ hwc.1 hR hθ x j').trans
        (ntkAdjNormBound_mono hκ_nn hB₁_nn hΛ_nn (by omega : L - 1 - j'.val ≤ L))
      have hratio := sqrt_max_div_sqrt_le_kappa hd hd_out hκ hbal j' hj'pos
      have hrat : ((d j'.castSucc : ℝ)⁻¹).sqrt *
            Real.sqrt (max (d j'.castSucc : ℝ) (d j'.succ)) ≤ κ := by
        simpa [Real.sqrt_inv, inv_mul_eq_div] using hratio
      have hinv_m : ((d j'.castSucc : ℝ)⁻¹).sqrt ≤ 1 / Real.sqrt (minHiddenWidth d) := by
        rw [Real.sqrt_inv, one_div]
        exact inv_anti₀ hm_pos (Real.sqrt_le_sqrt
          (by exact_mod_cast minHiddenWidth_le j'.castSucc (by simp [j']) (by simp)))
      have htri : ‖(θ₀ j').weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x j' - ntkAdjPre ρ d θ₀ x j') +
            (θ j' - θ₀ j').weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x j')‖ ≤
          Λ₀ * Real.sqrt (max (d j'.castSucc : ℝ) (d j'.succ)) *
              (C / Real.sqrt (minHiddenWidth d)) + R * Gmax := by
        have t1 : ‖(θ₀ j').weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x j' - ntkAdjPre ρ d θ₀ x j')‖ ≤
            Λ₀ * Real.sqrt (max (d j'.castSucc : ℝ) (d j'.succ)) *
              (C / Real.sqrt (minHiddenWidth d)) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hW0 ih' (norm_nonneg _) (by positivity))
        have t2 : ‖(θ j' - θ₀ j').weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x j')‖ ≤ R * Gmax :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hWd hG (norm_nonneg _) hR)
        exact (norm_add_le _ _).trans (add_le_add t1 t2)
      calc ((d j'.castSucc : ℝ)⁻¹).sqrt * _
          ≤ ((d j'.castSucc : ℝ)⁻¹).sqrt *
              (Λ₀ * Real.sqrt (max (d j'.castSucc : ℝ) (d j'.succ)) *
                (C / Real.sqrt (minHiddenWidth d)) + R * Gmax) :=
            mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
        _ = Λ₀ * (((d j'.castSucc : ℝ)⁻¹).sqrt *
              Real.sqrt (max (d j'.castSucc : ℝ) (d j'.succ))) *
              (C / Real.sqrt (minHiddenWidth d)) +
              ((d j'.castSucc : ℝ)⁻¹).sqrt * (R * Gmax) := by ring
        _ ≤ Λ₀ * κ * (C / Real.sqrt (minHiddenWidth d)) +
              (1 / Real.sqrt (minHiddenWidth d)) * (R * Gmax) := by
            gcongr
        _ = (Λ₀ * κ * C + R * Gmax) / Real.sqrt (minHiddenWidth d) := by ring
    let z := ntkPreAct (θ j) (ntkHidden ρ d θ x j.castSucc)
    let z₀ := ntkPreAct (θ₀ j) (ntkHidden ρ d θ₀ x j.castSucc)
    have hz_diff : ‖z - z₀‖ ≤ Zdiff :=
      (norm_ntkPreAct_sub_le_of_ball hd hκ hbal hdiff1 hB₀ hB₁ hwc.1 hR hθ hx j hjlt).trans
        (ntkPreActDiffBound_mono hκ_nn hB₁_nn hΛ₀_nn hR hH_nn (by omega : j.val + 1 ≤ L))
    have hβ₀_inf : ∀ r : Fin (d j.succ),
        |ntkBackHidden ρ d θ₀ x j.succ r| ≤ γ₀ / Real.sqrt (minHiddenWidth d) := by
      intro r
      have hr1 : |ntkBackHidden ρ d θ₀ x j.succ r| ≤ ‖(ntkBackVec ρ d θ₀ x j').ofLp‖ := by
        rw [ntkBackVec_of_pos ρ d θ₀ x j' hj'pos, backHidden_cast_apply θ₀ x hj'cast r]
        simpa [Real.norm_eq_abs] using
          norm_le_pi_norm (ntkBackHidden ρ d θ₀ x j'.castSucc).ofLp
            (Fin.cast (congrArg d hj'cast.symm) r)
      exact hr1.trans (hwc.2 j')
    let u₁ : EuclideanSpace ℝ (Fin (d j.succ)) :=
      WithLp.toLp 2 fun r ↦ B₂ * (γ₀ / Real.sqrt (minHiddenWidth d)) * |(z - z₀) r|
    let u₂ : EuclideanSpace ℝ (Fin (d j.succ)) :=
      WithLp.toLp 2 fun r ↦
        B₁ * |(ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j')
          (Fin.cast (congrArg d hj'cast.symm) r)|
    have hnorm_le : ‖ntkAdjPre ρ d θ x j - ntkAdjPre ρ d θ₀ x j‖ ≤ ‖u₁ + u₂‖ := by
      have hsq : ‖ntkAdjPre ρ d θ x j - ntkAdjPre ρ d θ₀ x j‖ ^ 2 ≤ ‖u₁ + u₂‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hr_diff : |(ntkAdjPre ρ d θ x j - ntkAdjPre ρ d θ₀ x j) r| ≤
            B₂ * (γ₀ / Real.sqrt (minHiddenWidth d)) * |(z - z₀) r| +
              B₁ * |(ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j')
                (Fin.cast (congrArg d hj'cast.symm) r)| := by
          rw [PiLp.sub_apply, ntkAdjPre_apply, ntkAdjPre_apply]
          split_ifs
          have hsplit : deriv ρ (z r) * ntkBackHidden ρ d θ x j.succ r -
                deriv ρ (z₀ r) * ntkBackHidden ρ d θ₀ x j.succ r =
              (deriv ρ (z r) - deriv ρ (z₀ r)) * ntkBackHidden ρ d θ₀ x j.succ r +
                deriv ρ (z r) *
                  (ntkBackHidden ρ d θ x j.succ r - ntkBackHidden ρ d θ₀ x j.succ r) := by
            ring
          rw [hsplit]
          have hd_sub := abs_sub_le_of_deriv_bound hdiff2 hB₂ (z r) (z₀ r)
          have hβ_sub : |ntkBackHidden ρ d θ x j.succ r - ntkBackHidden ρ d θ₀ x j.succ r| =
              |(ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j')
                (Fin.cast (congrArg d hj'cast.symm) r)| := by
            rw [PiLp.sub_apply, ntkBackVec_of_pos ρ d θ x j' hj'pos,
              ntkBackVec_of_pos ρ d θ₀ x j' hj'pos,
              backHidden_cast_apply θ x hj'cast r,
              backHidden_cast_apply θ₀ x hj'cast r]
          calc |((deriv ρ (z r) - deriv ρ (z₀ r)) * ntkBackHidden ρ d θ₀ x j.succ r +
                  deriv ρ (z r) *
                    (ntkBackHidden ρ d θ x j.succ r - ntkBackHidden ρ d θ₀ x j.succ r))|
              ≤ |(deriv ρ (z r) - deriv ρ (z₀ r)) * ntkBackHidden ρ d θ₀ x j.succ r| +
                  |deriv ρ (z r) *
                    (ntkBackHidden ρ d θ x j.succ r - ntkBackHidden ρ d θ₀ x j.succ r)| :=
                abs_add_le _ _
            _ = |deriv ρ (z r) - deriv ρ (z₀ r)| * |ntkBackHidden ρ d θ₀ x j.succ r| +
                  |deriv ρ (z r)| *
                    |(ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j')
                      (Fin.cast (congrArg d hj'cast.symm) r)| := by
                rw [abs_mul, abs_mul, hβ_sub]
            _ ≤ B₂ * |z r - z₀ r| * (γ₀ / Real.sqrt (minHiddenWidth d)) +
                  B₁ * |(ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j')
                    (Fin.cast (congrArg d hj'cast.symm) r)| := by
                gcongr
                · exact hβ₀_inf r
                · exact hB₁ (z r)
            _ = B₂ * (γ₀ / Real.sqrt (minHiddenWidth d)) * |(z - z₀) r| +
                  B₁ * |(ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j')
                    (Fin.cast (congrArg d hj'cast.symm) r)| := by
                rw [PiLp.sub_apply (x := z) (y := z₀)]; ring
        have hnn : 0 ≤ B₂ * (γ₀ / Real.sqrt (minHiddenWidth d)) * |(z - z₀) r| +
            B₁ * |(ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j')
              (Fin.cast (congrArg d hj'cast.symm) r)| := by positivity
        simpa only [Real.norm_eq_abs, sq_abs, PiLp.add_apply, u₁, u₂] using
          pow_le_pow_left₀ (abs_nonneg _) hr_diff 2
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
    have hu₁ : ‖u₁‖ = B₂ * (γ₀ / Real.sqrt (minHiddenWidth d)) * ‖z - z₀‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp only [u₁, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg B₂),
        Real.sqrt_sq hB₂_nn, Real.sqrt_sq (by positivity)]
    have hu₂ : ‖u₂‖ = B₁ * ‖ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j'‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp only [u₂, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg B₁), Real.sqrt_sq hB₁_nn,
        fin_sum_sq_cast (congrArg d hj'cast)]
    rw [ntkAdjDiffBound_succ]
    calc ‖ntkAdjPre ρ d θ x j - ntkAdjPre ρ d θ₀ x j‖
        ≤ ‖u₁‖ + ‖u₂‖ := hnorm_le.trans (norm_add_le u₁ u₂)
      _ = B₂ * (γ₀ / Real.sqrt (minHiddenWidth d)) * ‖z - z₀‖ +
            B₁ * ‖ntkBackVec ρ d θ x j' - ntkBackVec ρ d θ₀ x j'‖ := by rw [hu₁, hu₂]
      _ ≤ B₂ * (γ₀ / Real.sqrt (minHiddenWidth d)) * Zdiff +
            B₁ * ((Λ₀ * κ * C + R * Gmax) / Real.sqrt (minHiddenWidth d)) := by
          gcongr
      _ = (B₂ * Zdiff * γ₀ + (B₁ * Λ₀ * κ + 1) * C + B₁ * R * Gmax - C) /
            Real.sqrt (minHiddenWidth d) := by ring
      _ ≤ (B₂ * Zdiff * γ₀ + (B₁ * Λ₀ * κ + 1) * C + B₁ * R * Gmax) /
            Real.sqrt (minHiddenWidth d) := by
          gcongr
          linarith

lemma norm_ntkBackVec_le_of_ball {ρ : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ}
    (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hdiff1 : Differentiable ℝ ρ) (hdiff2 : Differentiable ℝ (deriv ρ))
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁) (hB₂ : ∀ z, |deriv (deriv ρ) z| ≤ B₂)
    {θ θ₀ : NTKParamSpace d} {x : EuclideanSpace ℝ (Fin (d 0))}
    (hwc : IsNTKWellConditioned ρ d θ₀ x Λ₀ γ₀)
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R) (hx : ‖x‖ ≤ Bₓ)
    (l : Fin L) :
    let Hmax := ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) L
    let Zdiff := ntkPreActDiffBound κ B₁ Λ₀ R Hmax L
    let Gmax := ntkAdjNormBound κ B₁ (Λ₀ + R) L
    let Gdiff := ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax L
    ‖(ntkBackVec ρ d θ x l).ofLp‖ ≤
      (γ₀ + Λ₀ * κ * Gdiff + R * Gmax) / Real.sqrt (minHiddenWidth d) := by
  have hm_pos : (0 : ℝ) < Real.sqrt (minHiddenWidth d) :=
    Real.sqrt_pos.mpr (by exact_mod_cast minHiddenWidth_pos hL hd)
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans hB₀
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  have hBₓ_nn : 0 ≤ Bₓ := (norm_nonneg _).trans hx
  obtain ⟨hκ_nn, hB₁_nn, hΛ₀_nn, hΛ_nn⟩ := ball_setup_nonneg (by omega) hd hκ hB₁ hwc.1 hR
  have hγ₀_nn : 0 ≤ γ₀ := gamma_nonneg_of_wc (by omega) hm_pos hwc
  set Hmax := ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) L
  set Zdiff := ntkPreActDiffBound κ B₁ Λ₀ R Hmax L
  set Gmax := ntkAdjNormBound κ B₁ (Λ₀ + R) L
  set Gdiff := ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax L
  have hH_nn : 0 ≤ Hmax := ntkHiddenFactor_nonneg hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ_nn L
  have hZ_nn : 0 ≤ Zdiff := ntkPreActDiffBound_nonneg hκ_nn hB₁_nn hΛ₀_nn hR hH_nn L
  have hG_nn : 0 ≤ Gmax := ntkAdjNormBound_nonneg hκ_nn hB₁_nn hΛ_nn L
  have hGd_nn : 0 ≤ Gdiff :=
    ntkAdjDiffBound_nonneg hκ_nn hB₁_nn hB₂_nn hΛ₀_nn hγ₀_nn hR hZ_nn hG_nn L
  by_cases hl0 : l.val = 0
  · have hzero : ntkBackVec ρ d θ x l = 0 := by rw [ntkBackVec_def]; split_ifs; rfl
    rw [hzero]
    have h0 : ‖(0 : Fin (d l.castSucc) → ℝ)‖ = 0 := norm_zero
    change ‖(0 : Fin (d l.castSucc) → ℝ)‖ ≤ _
    rw [h0]
    positivity
  · have hl_pos : 0 < l.val := Nat.pos_of_ne_zero hl0
    have hdiff_adj :=
      (norm_ntkAdjPre_sub_le_of_ball hL hd hd_out hκ hbal hdiff1 hdiff2 hB₀ hB₁ hB₂
        hwc hR hθ hx l).trans
        (div_le_div_of_nonneg_right
          (ntkAdjDiffBound_mono hκ_nn hB₁_nn hB₂_nn hΛ₀_nn hγ₀_nn hR hZ_nn hG_nn
            (by omega : L - 1 - l.val ≤ L)) hm_pos.le)
    have hback_sub : ‖ntkBackVec ρ d θ x l - ntkBackVec ρ d θ₀ x l‖ ≤
        (Λ₀ * κ * Gdiff + R * Gmax) / Real.sqrt (minHiddenWidth d) := by
      rw [ntkBackVec_of_pos ρ d θ x l hl_pos, ntkBackVec_of_pos ρ d θ₀ x l hl_pos,
        ntkBackHidden_castSucc_eq_transpose_mulVec, ntkBackHidden_castSucc_eq_transpose_mulVec]
      have heq : ((d l.castSucc : ℝ)⁻¹).sqrt •
            (θ l).weightᵀ.toEuclideanLin.toContinuousLinearMap (ntkAdjPre ρ d θ x l) -
          ((d l.castSucc : ℝ)⁻¹).sqrt •
            (θ₀ l).weightᵀ.toEuclideanLin.toContinuousLinearMap (ntkAdjPre ρ d θ₀ x l) =
          ((d l.castSucc : ℝ)⁻¹).sqrt •
            ((θ₀ l).weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x l - ntkAdjPre ρ d θ₀ x l) +
              (θ l - θ₀ l).weightᵀ.toEuclideanLin.toContinuousLinearMap
                (ntkAdjPre ρ d θ x l)) := by
        rw [NTKLayer.weight_sub, Matrix.transpose_sub, map_sub, map_sub]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply]
        module
      rw [heq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hW0 := (hwc.1 l).1
      rw [← opNorm_transpose_eq] at hW0
      have hWd := opNorm_weight_sub_le hθ l
      rw [← opNorm_transpose_eq] at hWd
      have hG := (norm_ntkAdjPre_le_of_ball hL hd hd_out hκ hbal hB₁ hwc.1 hR hθ x l).trans
        (ntkAdjNormBound_mono hκ_nn hB₁_nn hΛ_nn (by omega : L - 1 - l.val ≤ L))
      have hratio := sqrt_max_div_sqrt_le_kappa hd hd_out hκ hbal l hl_pos
      have hrat : ((d l.castSucc : ℝ)⁻¹).sqrt *
            Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) ≤ κ := by
        simpa [Real.sqrt_inv, inv_mul_eq_div] using hratio
      have hinv_m : ((d l.castSucc : ℝ)⁻¹).sqrt ≤ 1 / Real.sqrt (minHiddenWidth d) := by
        rw [Real.sqrt_inv, one_div]
        exact inv_anti₀ hm_pos (Real.sqrt_le_sqrt
          (by exact_mod_cast minHiddenWidth_le l.castSucc (by simp [hl_pos]) (by simp)))
      have htri : ‖(θ₀ l).weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x l - ntkAdjPre ρ d θ₀ x l) +
            (θ l - θ₀ l).weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x l)‖ ≤
          Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) *
              (Gdiff / Real.sqrt (minHiddenWidth d)) + R * Gmax := by
        have t1 : ‖(θ₀ l).weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x l - ntkAdjPre ρ d θ₀ x l)‖ ≤
            Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) *
              (Gdiff / Real.sqrt (minHiddenWidth d)) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hW0 hdiff_adj (norm_nonneg _) (by positivity))
        have t2 : ‖(θ l - θ₀ l).weightᵀ.toEuclideanLin.toContinuousLinearMap
              (ntkAdjPre ρ d θ x l)‖ ≤ R * Gmax :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hWd hG (norm_nonneg _) hR)
        exact (norm_add_le _ _).trans (add_le_add t1 t2)
      calc ((d l.castSucc : ℝ)⁻¹).sqrt * _
          ≤ ((d l.castSucc : ℝ)⁻¹).sqrt *
              (Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) *
                (Gdiff / Real.sqrt (minHiddenWidth d)) + R * Gmax) :=
            mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
        _ = Λ₀ * (((d l.castSucc : ℝ)⁻¹).sqrt *
              Real.sqrt (max (d l.castSucc : ℝ) (d l.succ))) *
              (Gdiff / Real.sqrt (minHiddenWidth d)) +
              ((d l.castSucc : ℝ)⁻¹).sqrt * (R * Gmax) := by ring
        _ ≤ Λ₀ * κ * (Gdiff / Real.sqrt (minHiddenWidth d)) +
              (1 / Real.sqrt (minHiddenWidth d)) * (R * Gmax) := by
            gcongr
        _ = (Λ₀ * κ * Gdiff + R * Gmax) / Real.sqrt (minHiddenWidth d) := by ring
    have htri : ‖(ntkBackVec ρ d θ x l).ofLp‖ ≤
        ‖(ntkBackVec ρ d θ₀ x l).ofLp‖ + ‖(ntkBackVec ρ d θ x l - ntkBackVec ρ d θ₀ x l).ofLp‖ := by
      have heq : (ntkBackVec ρ d θ x l).ofLp =
          (ntkBackVec ρ d θ₀ x l).ofLp + (ntkBackVec ρ d θ x l - ntkBackVec ρ d θ₀ x l).ofLp := by
        ext q; simp
      calc ‖(ntkBackVec ρ d θ x l).ofLp‖
          = ‖(ntkBackVec ρ d θ₀ x l).ofLp +
              (ntkBackVec ρ d θ x l - ntkBackVec ρ d θ₀ x l).ofLp‖ := congrArg norm heq
        _ ≤ ‖(ntkBackVec ρ d θ₀ x l).ofLp‖ +
              ‖(ntkBackVec ρ d θ x l - ntkBackVec ρ d θ₀ x l).ofLp‖ := norm_add_le _ _
    have hinf_norm := (norm_toLp_ofLp_le (ntkBackVec ρ d θ x l - ntkBackVec ρ d θ₀ x l)).trans
      hback_sub
    calc ‖(ntkBackVec ρ d θ x l).ofLp‖
        ≤ γ₀ / Real.sqrt (minHiddenWidth d) +
            (Λ₀ * κ * Gdiff + R * Gmax) / Real.sqrt (minHiddenWidth d) :=
          htri.trans (add_le_add (hwc.2 l) hinf_norm)
      _ = (γ₀ + Λ₀ * κ * Gdiff + R * Gmax) / Real.sqrt (minHiddenWidth d) := by ring

end InternalBounds

end NeuralNetwork
