module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenHessianIP

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Enriched Continuity and Energy Error Estimate for Broken-Hessian IPDG

This module proves enriched continuity of `biharmonicIPBilinear`, the global Hermite--Taylor
broken-polynomial interpolant error bound, and the optimal `O(h^{μ - 2})` DG energy error
estimate `exists_dgBiharmonic_energy_error_le`.

## Main declarations

* `exists_biharmonicIPBilinear_cont_on_poly`
* `exists_clamped_hermiteInterpolant_approx`
* `dgBiharmonicNormSq_sub_le`
* `exists_dgBiharmonic_energy_error_le`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Polynomial

namespace NumericalAnalysis.DiscontinuousGalerkin

private lemma cs_node_sum_sq {M : ℕ} (f g : Fin M → ℝ) (w : Fin M → ℝ) (hw : ∀ n, 0 < w n) :
    (∑ n : Fin M, f n * g n) ^ 2 ≤
      (∑ n : Fin M, (w n)⁻¹ * (f n) ^ 2) * (∑ n : Fin M, w n * (g n) ^ 2) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun n ↦ Real.sqrt (w n)⁻¹ * f n) (fun n ↦ Real.sqrt (w n) * g n)
  have hterm : ∀ n, (Real.sqrt (w n)⁻¹ * f n) * (Real.sqrt (w n) * g n) = f n * g n := fun n ↦ by
    have hpos := hw n
    rw [show (Real.sqrt (w n)⁻¹ * f n) * (Real.sqrt (w n) * g n) =
        (Real.sqrt (w n)⁻¹ * Real.sqrt (w n)) * (f n * g n) by ring,
      ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', Real.sqrt_one, one_mul]
  have hsq1 : ∀ n, (Real.sqrt (w n)⁻¹ * f n) ^ 2 = (w n)⁻¹ * (f n) ^ 2 := fun n ↦ by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hw n).le)]
  have hsq2 : ∀ n, (Real.sqrt (w n) * g n) ^ 2 = w n * (g n) ^ 2 := fun n ↦ by
    rw [mul_pow, Real.sq_sqrt (hw n).le]
  simp_rw [hterm, hsq1, hsq2] at h1
  exact h1

/-- **Continuity of `biharmonicIPBilinear hx ε σ₀ σ₁`** in the enriched norm
`dgEnrichedNormSq`:
for `w ∈ BrokenHs hx s` and `v ∈ BrokenHsPolySpace hx s k`,
`(B_h^ε(w, v))^2 ≤ C_cont * (dgBiharmonicNormSq w + ∑_n (h_n^3 {w'''}^2 + h_n {w''}^2))`
`* dgBiharmonicNormSq v`. -/
lemma exists_biharmonicIPBilinear_cont_on_poly {k : ℕ} (ε : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    ∃ C_cont > 0, ∀ {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (_hs : 7 / 2 < s)
      (w : BrokenHs hx s) (v : BrokenHsPolySpace hx s k),
      (biharmonicIPBilinear hx ε σ₀ σ₁ w v.1) ^ 2 ≤
        C_cont *
          (dgBiharmonicNormSq hx σ₀ σ₁ w +
            ∑ n : Fin (N + 1),
              ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n w) ^ 2 +
                nodeLengthScale hx n * (nodeAvg hx 2 n w) ^ 2)) *
          dgBiharmonicNormSq hx σ₀ σ₁ v.1 := by
  obtain ⟨C₁, hC₁_pos, havg3⟩ := exists_sum_nodeAvg_sq_le_volume (k := k) (m := 1) le_rfl
  obtain ⟨C₀, hC₀_pos, havg2⟩ := exists_sum_nodeAvg_sq_le_volume (k := k) (m := 0) (Nat.zero_le 1)
  set K_sum := 1 + 1 / σ₀ + (1 / σ₀) * (ε ^ 2 * C₁) + 1 / σ₁ + (1 / σ₁) * (ε ^ 2 * C₀) + 2
  refine ⟨7 * K_sum, by positivity, fun {N} _ {a b x} hx {s} hs w v ↦ ?_⟩
  rw [biharmonicIPBilinear_apply]
  set S_vol := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t *
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t
  set S_30 := ∑ n : Fin (N + 1), nodeAvg hx 3 n w * nodeJump hx 0 n v.1
  set S_03 := ∑ n : Fin (N + 1), nodeAvg hx 3 n v.1 * nodeJump hx 0 n w
  set S_21 := ∑ n : Fin (N + 1), nodeAvg hx 2 n w * nodeJump hx 1 n v.1
  set S_12 := ∑ n : Fin (N + 1), nodeAvg hx 2 n v.1 * nodeJump hx 1 n w
  set S_j0 := ∑ n : Fin (N + 1),
    σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w * nodeJump hx 0 n v.1)
  set S_j1 := ∑ n : Fin (N + 1),
    σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w * nodeJump hx 1 n v.1)
  have hB_eq : S_vol +
      (∑ n : Fin (N + 1),
        (nodeAvg hx 3 n w * nodeJump hx 0 n v.1 - ε * (nodeAvg hx 3 n v.1 * nodeJump hx 0 n w))) -
      (∑ n : Fin (N + 1),
        (nodeAvg hx 2 n w * nodeJump hx 1 n v.1 - ε * (nodeAvg hx 2 n v.1 * nodeJump hx 1 n w))) +
      (∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w * nodeJump hx 0 n v.1) +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w * nodeJump hx 1 n v.1))) =
      S_vol + S_30 + (-ε * S_03) + (-S_21) + (ε * S_12) + S_j0 + S_j1 := by
    simp only [S_vol, S_30, S_03, S_21, S_12, S_j0, S_j1, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hB_eq]
  set Iw := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t) ^ 2
  set Iv := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2
  set J0w := ∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w) ^ 2
  set J1w := ∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w) ^ 2
  set J0v := ∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2
  set J1v := ∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2
  set A3w := ∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n w) ^ 2
  set A2w := ∑ n : Fin (N + 1), nodeLengthScale hx n * (nodeAvg hx 2 n w) ^ 2
  have hIw_nn : 0 ≤ Iw := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hIv_nn : 0 ≤ Iv := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hJ0w_nn : 0 ≤ J0w := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hJ1w_nn : 0 ≤ J1w := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hJ0v_nn : 0 ≤ J0v := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hJ1v_nn : 0 ≤ J1v := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hA3w_nn : 0 ≤ A3w := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hA2w_nn : 0 ≤ A2w := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  set Mw := dgBiharmonicNormSq hx σ₀ σ₁ w +
    ∑ n : Fin (N + 1),
      ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n w) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n w) ^ 2)
  set Mv := dgBiharmonicNormSq hx σ₀ σ₁ v.1
  have hMw_nn : 0 ≤ Mw := add_nonneg (dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le w)
    (Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity)
  have hMv_nn : 0 ≤ Mv := dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le v.1
  have hMw_split : Mw = Iw + σ₀ * J0w + σ₁ * J1w + A3w + A2w := by
    dsimp only [Mw, Iw, J0w, J1w, A3w, A2w]
    rw [dgBiharmonicNormSq_def]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring
  have hMv_split : Mv = Iv + σ₀ * J0v + σ₁ * J1v := by
    dsimp only [Mv, Iv, J0v, J1v]
    rw [dgBiharmonicNormSq_def]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring
  have hIw_le : Iw ≤ Mw := by
    have hm0 := mul_nonneg hσ₀.le hJ0w_nn
    have hm1 := mul_nonneg hσ₁.le hJ1w_nn
    linarith only [hMw_split, hm0, hm1, hA3w_nn, hA2w_nn]
  have hJ0w_le : J0w ≤ (1 / σ₀) * Mw := by
    rw [one_div_mul_eq_div, le_div_iff₀ hσ₀, mul_comm]
    have hm1 := mul_nonneg hσ₁.le hJ1w_nn
    linarith only [hMw_split, hIw_nn, hm1, hA3w_nn, hA2w_nn]
  have hJ1w_le : J1w ≤ (1 / σ₁) * Mw := by
    rw [one_div_mul_eq_div, le_div_iff₀ hσ₁, mul_comm]
    have hm0 := mul_nonneg hσ₀.le hJ0w_nn
    linarith only [hMw_split, hIw_nn, hm0, hA3w_nn, hA2w_nn]
  have hA3w_le : A3w ≤ Mw := by
    have hm0 := mul_nonneg hσ₀.le hJ0w_nn
    have hm1 := mul_nonneg hσ₁.le hJ1w_nn
    linarith only [hMw_split, hIw_nn, hm0, hm1, hA2w_nn]
  have hA2w_le : A2w ≤ Mw := by
    have hm0 := mul_nonneg hσ₀.le hJ0w_nn
    have hm1 := mul_nonneg hσ₁.le hJ1w_nn
    linarith only [hMw_split, hIw_nn, hm0, hm1, hA3w_nn]
  have hIv_le : Iv ≤ Mv := by
    have hm0 := mul_nonneg hσ₀.le hJ0v_nn
    have hm1 := mul_nonneg hσ₁.le hJ1v_nn
    linarith only [hMv_split, hm0, hm1]
  have hJ0v_le : J0v ≤ (1 / σ₀) * Mv := by
    rw [one_div_mul_eq_div, le_div_iff₀ hσ₀, mul_comm]
    have hm1 := mul_nonneg hσ₁.le hJ1v_nn
    linarith only [hMv_split, hIv_nn, hm1]
  have hJ1v_le : J1v ≤ (1 / σ₁) * Mv := by
    rw [one_div_mul_eq_div, le_div_iff₀ hσ₁, mul_comm]
    have hm0 := mul_nonneg hσ₀.le hJ0v_nn
    linarith only [hMv_split, hIv_nn, hm0]
  have hSvol_sq : S_vol ^ 2 ≤ Iw * Iv := by
    have hcell : ∀ i : Fin N,
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2 ≤
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t) ^ 2) *
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2) := by
      intro i
      set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1
      set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1
      have hcs := abs_real_inner_le_norm dw dv
      rw [L2.inner_def] at hcs
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow] at hsq
      have hnw : ‖dw‖ ^ 2 = ∫ t in Ioo (x i.castSucc) (x i.succ), (dw t) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq dw).symm
      have hnv : ‖dv‖ ^ 2 = ∫ t in Ioo (x i.castSucc) (x i.succ), (dv t) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq dv).symm
      have hint_eq : (∫ t in Ioo (x i.castSucc) (x i.succ), dw t * dv t) =
          ∫ t in Ioo (x i.castSucc) (x i.succ), inner ℝ (dw t) (dv t) :=
        integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [real_inner_comm]; rfl)
      rw [← hint_eq] at hsq
      rw [← hnw, ← hnv]
      exact hsq
    have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i ↦ Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t) ^ 2))
      (fun i ↦ Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2))
    have habs_le : |S_vol| ≤ ∑ i : Fin N,
        Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t) ^ 2) *
        Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hsq := hcell i
      rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (sq_le_sq.mp (hsq.trans_eq (Real.sq_sqrt (mul_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _))).symm)).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))
    have hsq_s := (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans hsum_cs
    rw [sq_abs] at hsq_s
    refine hsq_s.trans_eq ?_
    simp only [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), Iw, Iv]
  have hS30_sq : S_30 ^ 2 ≤ A3w * J0v := by
    have h := cs_node_sum_sq (fun n ↦ nodeAvg hx 3 n w) (fun n ↦ nodeJump hx 0 n v.1)
      (fun n ↦ (nodeLengthScale hx n)⁻¹ ^ 3)
      (fun n ↦ pow_pos (inv_pos.mpr (nodeLengthScale_pos hx n)) 3)
    have hinv_eq : ∀ n, ((nodeLengthScale hx n)⁻¹ ^ 3)⁻¹ = (nodeLengthScale hx n) ^ 3 := fun n ↦ by
      rw [← inv_pow, inv_inv]
    simpa [S_30, A3w, J0v, hinv_eq] using h
  have hS03_sq : (-ε * S_03) ^ 2 ≤ J0w * (ε ^ 2 * C₁ * Iv) := by
    have h := cs_node_sum_sq (fun n ↦ nodeJump hx 0 n w) (fun n ↦ nodeAvg hx 3 n v.1)
      (fun n ↦ (nodeLengthScale hx n) ^ 3) (fun n ↦ pow_pos (nodeLengthScale_pos hx n) 3)
    have hinv_eq : ∀ n, ((nodeLengthScale hx n) ^ 3)⁻¹ = (nodeLengthScale hx n)⁻¹ ^ 3 := fun n ↦ by
      rw [inv_pow]
    have h03 : S_03 ^ 2 ≤ J0w * (C₁ * Iv) := by
      have hsum : (∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n v.1) ^ 2) ≤
          C₁ * Iv := by
        simpa [Iv] using havg3 hx hs v
      have hS_eq : S_03 = ∑ n : Fin (N + 1), nodeJump hx 0 n w * nodeAvg hx 3 n v.1 :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hJ_eq : J0w = ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3)⁻¹ *
          (nodeJump hx 0 n w) ^ 2 := Finset.sum_congr rfl fun n _ ↦ by rw [hinv_eq]
      rw [hS_eq, hJ_eq]
      exact h.trans (mul_le_mul_of_nonneg_left hsum (by
        rw [← hJ_eq]; exact hJ0w_nn))
    rw [mul_pow, neg_sq]
    have h1 := mul_le_mul_of_nonneg_left h03 (sq_nonneg ε)
    linarith [show ε ^ 2 * (J0w * (C₁ * Iv)) = J0w * (ε ^ 2 * C₁ * Iv) by ring]
  have hS21_sq : (-S_21) ^ 2 ≤ A2w * J1v := by
    rw [neg_sq]
    have h := cs_node_sum_sq (fun n ↦ nodeAvg hx 2 n w) (fun n ↦ nodeJump hx 1 n v.1)
      (fun n ↦ (nodeLengthScale hx n)⁻¹) (fun n ↦ inv_pos.mpr (nodeLengthScale_pos hx n))
    simpa [S_21, A2w, J1v] using h
  have hS12_sq : (ε * S_12) ^ 2 ≤ J1w * (ε ^ 2 * C₀ * Iv) := by
    have h := cs_node_sum_sq (fun n ↦ nodeJump hx 1 n w) (fun n ↦ nodeAvg hx 2 n v.1)
      (fun n ↦ nodeLengthScale hx n) (fun n ↦ nodeLengthScale_pos hx n)
    have h12 : S_12 ^ 2 ≤ J1w * (C₀ * Iv) := by
      have hsum : (∑ n : Fin (N + 1), nodeLengthScale hx n * (nodeAvg hx 2 n v.1) ^ 2) ≤
          C₀ * Iv := by
        simpa [Iv] using havg2 hx hs v
      have hS_eq : S_12 = ∑ n : Fin (N + 1), nodeJump hx 1 n w * nodeAvg hx 2 n v.1 :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hJ_eq : J1w = ∑ n : Fin (N + 1),
          (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w) ^ 2 := rfl
      rw [hS_eq, hJ_eq]
      exact h.trans (mul_le_mul_of_nonneg_left hsum hJ1w_nn)
    rw [mul_pow]
    have h1 := mul_le_mul_of_nonneg_left h12 (sq_nonneg ε)
    linarith [show ε ^ 2 * (J1w * (C₀ * Iv)) = J1w * (ε ^ 2 * C₀ * Iv) by ring]
  have hSj0_sq : S_j0 ^ 2 ≤ (σ₀ * J0w) * (σ₀ * J0v) := by
    have hS : S_j0 = σ₀ * ∑ n : Fin (N + 1),
        (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w * nodeJump hx 0 n v.1) := by
      dsimp [S_j0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ n : Fin (N + 1),
        (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w * nodeJump hx 0 n v.1)) ^ 2 ≤
        J0w * J0v := by
      have h' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N + 1)))
        (fun n ↦ Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n w)
        (fun n ↦ Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n v.1)
      have ht : ∑ n : Fin (N + 1),
          (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n w) *
            (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n v.1) =
          ∑ n : Fin (N + 1),
            (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w * nodeJump hx 0 n v.1) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have := nodeLengthScale_pos hx n
        rw [show (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n w) *
            (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n v.1) =
            (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3)) ^ 2 *
              (nodeJump hx 0 n w * nodeJump hx 0 n v.1) by ring,
          Real.sq_sqrt (by positivity)]
      have hs1 : ∑ n : Fin (N + 1),
          (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n w) ^ 2 = J0w := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have := nodeLengthScale_pos hx n
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hs2 : ∑ n : Fin (N + 1),
          (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n v.1) ^ 2 = J0v := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have := nodeLengthScale_pos hx n
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rwa [ht, hs1, hs2] at h'
    rw [hS, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg σ₀)
    linarith [show σ₀ ^ 2 * (J0w * J0v) = (σ₀ * J0w) * (σ₀ * J0v) by ring]
  have hSj1_sq : S_j1 ^ 2 ≤ (σ₁ * J1w) * (σ₁ * J1v) := by
    have hS : S_j1 = σ₁ * ∑ n : Fin (N + 1),
        (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w * nodeJump hx 1 n v.1) := by
      dsimp [S_j1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ n : Fin (N + 1),
        (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w * nodeJump hx 1 n v.1)) ^ 2 ≤
        J1w * J1v := by
      have h' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N + 1)))
        (fun n ↦ Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n w)
        (fun n ↦ Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n v.1)
      have ht : ∑ n : Fin (N + 1),
          (Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n w) *
            (Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n v.1) =
          ∑ n : Fin (N + 1),
            (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w * nodeJump hx 1 n v.1) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have := nodeLengthScale_pos hx n
        rw [show (Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n w) *
            (Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n v.1) =
            (Real.sqrt (nodeLengthScale hx n)⁻¹) ^ 2 *
              (nodeJump hx 1 n w * nodeJump hx 1 n v.1) by ring,
          Real.sq_sqrt (by positivity)]
      have hs1 : ∑ n : Fin (N + 1),
          (Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n w) ^ 2 = J1w := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have := nodeLengthScale_pos hx n
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hs2 : ∑ n : Fin (N + 1),
          (Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n v.1) ^ 2 = J1v := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have := nodeLengthScale_pos hx n
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rwa [ht, hs1, hs2] at h'
    rw [hS, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg σ₁)
    linarith [show σ₁ ^ 2 * (J1w * J1v) = (σ₁ * J1w) * (σ₁ * J1v) by ring]
  have h7 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ,
      (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇) ^ 2 ≤
        7 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2 + a₇ ^ 2) :=
    fun a₁ a₂ a₃ a₄ a₅ a₆ a₇ ↦ by
      have hid : 7 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2 + a₇ ^ 2) -
          (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇) ^ 2 =
          (a₁ - a₂) ^ 2 + (a₁ - a₃) ^ 2 + (a₁ - a₄) ^ 2 + (a₁ - a₅) ^ 2 + (a₁ - a₆) ^ 2 +
          (a₁ - a₇) ^ 2 + (a₂ - a₃) ^ 2 + (a₂ - a₄) ^ 2 + (a₂ - a₅) ^ 2 + (a₂ - a₆) ^ 2 +
          (a₂ - a₇) ^ 2 + (a₃ - a₄) ^ 2 + (a₃ - a₅) ^ 2 + (a₃ - a₆) ^ 2 + (a₃ - a₇) ^ 2 +
          (a₄ - a₅) ^ 2 + (a₄ - a₆) ^ 2 + (a₄ - a₇) ^ 2 + (a₅ - a₆) ^ 2 + (a₅ - a₇) ^ 2 +
          (a₆ - a₇) ^ 2 := by ring
      have hnn : 0 ≤ 7 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2 + a₇ ^ 2) -
          (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇) ^ 2 := by rw [hid]; positivity
      linarith only [hnn]
  have h1 : S_vol ^ 2 ≤ Mw * Mv :=
    hSvol_sq.trans (mul_le_mul hIw_le hIv_le hIv_nn hMw_nn)
  have h2 : S_30 ^ 2 ≤ (1 / σ₀) * (Mw * Mv) :=
    hS30_sq.trans ((mul_le_mul hA3w_le hJ0v_le hJ0v_nn hMw_nn).trans_eq (by ring))
  have h3 : (-ε * S_03) ^ 2 ≤ (1 / σ₀ * (ε ^ 2 * C₁)) * (Mw * Mv) :=
    hS03_sq.trans ((mul_le_mul hJ0w_le
      (mul_le_mul_of_nonneg_left hIv_le (by positivity))
      (mul_nonneg (by positivity) hIv_nn) (by positivity)).trans_eq (by ring))
  have h4 : (-S_21) ^ 2 ≤ (1 / σ₁) * (Mw * Mv) :=
    hS21_sq.trans ((mul_le_mul hA2w_le hJ1v_le hJ1v_nn hMw_nn).trans_eq (by ring))
  have h5 : (ε * S_12) ^ 2 ≤ (1 / σ₁ * (ε ^ 2 * C₀)) * (Mw * Mv) :=
    hS12_sq.trans ((mul_le_mul hJ1w_le
      (mul_le_mul_of_nonneg_left hIv_le (by positivity))
      (mul_nonneg (by positivity) hIv_nn) (by positivity)).trans_eq (by ring))
  have hσ0w : σ₀ * J0w ≤ Mw := by
    have hm1 := mul_nonneg hσ₁.le hJ1w_nn
    linarith only [hMw_split, hIw_nn, hm1, hA3w_nn, hA2w_nn]
  have hσ0v : σ₀ * J0v ≤ Mv := by
    have hm1 := mul_nonneg hσ₁.le hJ1v_nn
    linarith only [hMv_split, hIv_nn, hm1]
  have hσ1w : σ₁ * J1w ≤ Mw := by
    have hm0 := mul_nonneg hσ₀.le hJ0w_nn
    linarith only [hMw_split, hIw_nn, hm0, hA3w_nn, hA2w_nn]
  have hσ1v : σ₁ * J1v ≤ Mv := by
    have hm0 := mul_nonneg hσ₀.le hJ0v_nn
    linarith only [hMv_split, hIv_nn, hm0]
  have h6 : S_j0 ^ 2 ≤ Mw * Mv :=
    hSj0_sq.trans (mul_le_mul hσ0w hσ0v (mul_nonneg hσ₀.le hJ0v_nn) hMw_nn)
  have h7t : S_j1 ^ 2 ≤ Mw * Mv :=
    hSj1_sq.trans (mul_le_mul hσ1w hσ1v (mul_nonneg hσ₁.le hJ1v_nn) hMw_nn)
  have hprod : S_vol ^ 2 + S_30 ^ 2 + (-ε * S_03) ^ 2 + (-S_21) ^ 2 + (ε * S_12) ^ 2 +
      S_j0 ^ 2 + S_j1 ^ 2 ≤ K_sum * (Mw * Mv) := by
    have hK_eq : Mw * Mv + 1 / σ₀ * (Mw * Mv) + 1 / σ₀ * (ε ^ 2 * C₁) * (Mw * Mv) +
        1 / σ₁ * (Mw * Mv) + 1 / σ₁ * (ε ^ 2 * C₀) * (Mw * Mv) + Mw * Mv + Mw * Mv =
        K_sum * (Mw * Mv) := by
      dsimp only [K_sum]; ring
    linarith only [h1, h2, h3, h4, h5, h6, h7t, hK_eq]
  calc (S_vol + S_30 + (-ε * S_03) + (-S_21) + (ε * S_12) + S_j0 + S_j1) ^ 2
      ≤ 7 * (S_vol ^ 2 + S_30 ^ 2 + (-ε * S_03) ^ 2 + (-S_21) ^ 2 + (ε * S_12) ^ 2 +
          S_j0 ^ 2 + S_j1 ^ 2) := h7 ..
    _ ≤ 7 * (K_sum * (Mw * Mv)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 7 * K_sum * Mw * Mv := by ring

private lemma wkpIntervalDerivStep_restrictL {a b c d : ℝ} (hca : a ≤ c) (hdb : d ≤ b) :
    ∀ (k : ℕ) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)),
      wkpIntervalDerivStep c d k
        (TauCeti.Wkp.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
          Ioo_subset_Ioo hca hdb) (k + 1) u) =
        TauCeti.Wkp.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
          Ioo_subset_Ioo hca hdb) k (wkpIntervalDerivStep a b k u) := by
  intro k u
  let hU : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ := Ioo_subset_Ioo hca hdb
  apply TauCeti.Wkp.ext k; apply Lp.ext
  have hw1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩
      (TauCeti.Wkp.value (k + 1) (TauCeti.Wkp.restrictL hU (k + 1) u))
      (TauCeti.Wkp.value k (wkpIntervalDerivStep c d k (TauCeti.Wkp.restrictL hU (k + 1) u))) 1 :=
    hasWeakLineDerivOn_wkpIntervalDerivStep c d k (TauCeti.Wkp.restrictL hU (k + 1) u)
  have hw2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩
      (TauCeti.Wkp.value (k + 1) u)
      (TauCeti.Wkp.value k (wkpIntervalDerivStep a b k u)) 1 :=
    (hasWeakLineDerivOn_wkpIntervalDerivStep a b k u).mono hU
  have hv_ae := TauCeti.Wkp.value_restrictL_ae hU (k + 1) u
  have hd_ae := TauCeti.Wkp.value_restrictL_ae hU k (wkpIntervalDerivStep a b k u)
  exact ((hw1.congr_ae hv_ae).ae_eq hw2).trans hd_ae.symm

/-- Iterated weak derivative `wkpIntervalDeriv` commutes a.e. with subinterval restriction
`TauCeti.Wkp.restrictL` on `(c, d) ⊆ (a, b)`. -/
lemma wkpIntervalDeriv_restrictL_ae {a b c d : ℝ} (hca : a ≤ c) (hdb : d ≤ b) :
    ∀ (m j : ℕ) (_ : j ≤ m) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m),
      (wkpIntervalDeriv c d m j
        (TauCeti.Wkp.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
          Ioo_subset_Ioo hca hdb) m u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)]
        wkpIntervalDeriv a b m j u
  | m, 0, _, u => by
      rw [wkpIntervalDeriv_zero, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply]
      exact TauCeti.Wkp.value_restrictL_ae (Ioo_subset_Ioo hca hdb) m u
  | m + 1, j + 1, hjm, u => by
      rw [wkpIntervalDeriv_succ_succ, wkpIntervalDeriv_succ_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        wkpIntervalDerivStep_restrictL hca hdb m u]
      exact wkpIntervalDeriv_restrictL_ae hca hdb m j (Nat.le_of_succ_le_succ hjm) _

/-- Open mesh cells `Ioo (x i.castSucc) (x i.succ)` of a strict interval subdivision are pairwise
disjoint. -/
lemma cell_disjoint {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) :
    Pairwise fun i j : Fin N ↦ Disjoint (Ioo (x i.castSucc) (x i.succ))
      (Ioo (x j.castSucc) (x j.succ)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro t hti htj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      rw [Fin.lt_def] at hlt; omega
    exact lt_irrefl t ((hti.2.trans_le (hx.isIntervalSubdivision.monotone hle)).trans htj.1)
  · have hle : j.succ ≤ i.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      rw [Fin.lt_def] at hgt; omega
    exact lt_irrefl t ((htj.2.trans_le (hx.isIntervalSubdivision.monotone hle)).trans hti.1)

/-- Each open mesh cell `Ioo (x i.castSucc) (x i.succ)` is contained in `Ioo a b`. -/
lemma cell_subset_Ioo {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) :
    Ioo (x i.castSucc) (x i.succ) ⊆ Ioo a b :=
  Ioo_subset_Ioo
    (hx.isIntervalSubdivision.apply_zero ▸ hx.isIntervalSubdivision.monotone (Fin.zero_le _))
    (hx.isIntervalSubdivision.apply_last ▸ hx.isIntervalSubdivision.monotone (Fin.le_last _))

/-- Sum of cell integrals over a strict subdivision equals the integral over the union of open
cells. -/
lemma sum_setIntegral_Ioo_eq_biUnion {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioo a b) volume) :
    ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ), f t =
      ∫ t in ⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ), f t := by
  classical
  have hsub : ∀ S : Finset (Fin N),
      ∑ i ∈ S, ∫ t in Ioo (x i.castSucc) (x i.succ), f t =
        ∫ t in ⋃ i ∈ S, Ioo (x i.castSucc) (x i.succ), f t := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
        rw [Finset.sum_insert hj, ih, Finset.set_biUnion_insert]
        have hdisj : Disjoint (Ioo (x j.castSucc) (x j.succ))
            (⋃ i ∈ s, Ioo (x i.castSucc) (x i.succ)) := by
          rw [Set.disjoint_iUnion₂_right]
          intro i hi
          exact cell_disjoint hx (fun heq ↦ hj (heq ▸ hi))
        have hj_int : IntegrableOn f (Ioo (x j.castSucc) (x j.succ)) volume :=
          hf_int.mono_set (cell_subset_Ioo hx j)
        have hs_int : IntegrableOn f (⋃ i ∈ s, Ioo (x i.castSucc) (x i.succ)) volume :=
          hf_int.mono_set (Set.iUnion₂_subset fun i _ ↦ cell_subset_Ioo hx i)
        exact (setIntegral_union hdisj (MeasurableSet.biUnion (Finset.countable_toSet s)
          fun _ _ ↦ measurableSet_Ioo) hj_int hs_int).symm
  simpa only [Finset.mem_univ, iUnion_true] using hsub Finset.univ

/-- Sum of cell integrals of a nonnegative function is bounded above by its integral on
`Ioo a b`. -/
lemma sum_setIntegral_Ioo_subdivision_le {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (hf_int : IntegrableOn f (Ioo a b) volume) :
    ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ), f t ≤ ∫ t in Ioo a b, f t := by
  rw [sum_setIntegral_Ioo_eq_biUnion hx hf_int]
  exact setIntegral_mono_set hf_int (ae_of_all _ hf_nn)
    (iUnion_subset (cell_subset_Ioo hx)).eventuallySubset

private lemma slobodeckijEnergy1D_congr_ae_local {σ a b : ℝ} {u v : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    FiniteElement.slobodeckijEnergy1D σ a b u = FiniteElement.slobodeckijEnergy1D σ a b v := by
  rw [FiniteElement.slobodeckijEnergy1D_def, FiniteElement.slobodeckijEnergy1D_def]
  refine lintegral_congr_ae (huv.mono fun t ht ↦ ?_)
  refine lintegral_congr_ae (huv.mono fun y hy ↦ ?_)
  dsimp only; rw [ht, hy]

/-- Superadditivity of the 1D Gagliardo--Slobodeckij seminorm energy across mesh cells. -/
lemma sum_slobodeckijEnergy1D_subdivision_le {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {σ : ℝ} (g : ℝ → ℝ) :
    ∑ i : Fin N, FiniteElement.slobodeckijEnergy1D σ (x i.castSucc) (x i.succ) g ≤
      FiniteElement.slobodeckijEnergy1D σ a b g := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun t y ↦
    ‖g t - g y‖ₑ ^ 2 / ENNReal.ofReal (|t - y| ^ (1 + 2 * σ))
  have hdisj_outer := cell_disjoint hx
  have hcell_le : ∀ i : Fin N,
      FiniteElement.slobodeckijEnergy1D σ (x i.castSucc) (x i.succ) g ≤
        ∫⁻ t in Ioo (x i.castSucc) (x i.succ), ∫⁻ y in Ioo a b, F t y := by
    intro i
    rw [FiniteElement.slobodeckijEnergy1D_def]
    exact lintegral_mono fun t ↦ lintegral_mono_set (cell_subset_Ioo hx i)
  have hsum_le : ∑ i : Fin N, FiniteElement.slobodeckijEnergy1D σ (x i.castSucc) (x i.succ) g ≤
      ∑ i : Fin N, ∫⁻ t in Ioo (x i.castSucc) (x i.succ), ∫⁻ y in Ioo a b, F t y :=
    Finset.sum_le_sum fun i _ ↦ hcell_le i
  refine hsum_le.trans ?_
  have houter : (∑ i : Fin N, ∫⁻ t in Ioo (x i.castSucc) (x i.succ), ∫⁻ y in Ioo a b, F t y) =
      ∫⁻ t in ⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ), ∫⁻ y in Ioo a b, F t y := by
    rw [← lintegral_biUnion_finset (s := (Finset.univ : Finset (Fin N)))
      (fun i _ j _ hij ↦ hdisj_outer hij) (fun _ _ ↦ measurableSet_Ioo)]
    simp only [Finset.mem_univ, iUnion_true]
  rw [houter, FiniteElement.slobodeckijEnergy1D_def]
  exact lintegral_mono_set (iUnion_subset (cell_subset_Ioo hx))

private lemma intervalHsRestrict_wkp_eq {a b c d : ℝ} (hca : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    {s : ℝ} (hs : 1 / 2 < s) (u : IntervalHs a b s) :
    (intervalHsRestrict hca hdb s u).1 =
      TauCeti.Wkp.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
        Ioo_subset_Ioo hca hdb) ⌊s⌋₊ u.1 := by
  have hab : a < b := lt_of_le_of_lt hca (lt_of_lt_of_le hcd hdb)
  have hs0 : 0 ≤ s := by linarith
  have hj0 : ((0 : ℕ) : ℝ) + 1 / 2 < s := by push_cast; linarith
  let hU : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ := Ioo_subset_Ioo hca hdb
  apply TauCeti.Wkp.ext ⌊s⌋₊; apply Lp.ext
  have hae1 := wkpIntervalDeriv_ae_eq_intervalHsTrace hcd hs0 hj0 (intervalHsRestrict hca hdb s u)
  rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at hae1
  have hae2 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hca hdb)
    (wkpIntervalDeriv_ae_eq_intervalHsTrace hab hs0 hj0 u)
  rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at hae2
  have hae3 := TauCeti.Wkp.value_restrictL_ae hU ⌊s⌋₊ u.1
  filter_upwards [hae1, hae2, hae3, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht3 htI
  have ht_cd : t ∈ Icc c d := Ioo_subset_Icc_self htI
  have ht_ab : t ∈ Icc a b := ⟨hca.trans ht_cd.1, ht_cd.2.trans hdb⟩
  have htr : intervalHsTrace hcd 0 (intervalHsRestrict hca hdb s u) (projIcc c d hcd.le t) =
      intervalHsTrace hab 0 u (projIcc a b hab.le t) := by
    rw [intervalHsTrace_intervalHsRestrict hca hcd hdb hs0 hj0 u]
    congr 1; ext
    simp [projIcc_of_mem hcd.le ht_cd, projIcc_of_mem hab.le ht_ab]
  exact ht1.trans (htr.trans (ht2.symm.trans ht3.symm))

/-- Subadditivity of squared `IntervalHs` norms over mesh cells for `brokenHsOfGlobal`. -/
lemma sum_intervalHsNormSq_brokenCell_le {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 1 / 2 < s)
    (u : IntervalHs a b s) :
    ∑ i : Fin N, intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s u)) ≤
      intervalHsNormSq u := by
  have hcell_val : ∀ i : Fin N,
      intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s u)) =
        (∑ j ∈ Finset.range (⌊s⌋₊ + 1),
          ∫ t in Ioo (x i.castSucc) (x i.succ),
            (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t) ^ 2) +
        if Int.fract s = 0 then 0
        else (FiniteElement.slobodeckijEnergy1D (Int.fract s) (x i.castSucc) (x i.succ)
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal := by
    intro i
    have hwkp_eq := intervalHsRestrict_wkp_eq
      (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
      (hx.apply_castSucc_lt_succ i)
      (hx.isIntervalSubdivision.mem_Icc i.succ).2 hs u
    rw [brokenCell_brokenHsOfGlobal, intervalHsNormSq_def, hwkp_eq]
    have hnorm : ‖TauCeti.Wkp.restrictL
        (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
          Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
            (hx.isIntervalSubdivision.mem_Icc i.succ).2) ⌊s⌋₊ u.1‖ ^ 2 =
        ∑ j ∈ Finset.range (⌊s⌋₊ + 1),
          ∫ t in Ioo (x i.castSucc) (x i.succ), (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t) ^ 2 := by
      rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ ⌊s⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hae_restr := wkpIntervalDeriv_restrictL_ae
        (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hx.isIntervalSubdivision.mem_Icc i.succ).2 ⌊s⌋₊ j hjm u.1
      set d_cell := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j
        (TauCeti.Wkp.restrictL
          (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
            Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
              (hx.isIntervalSubdivision.mem_Icc i.succ).2) ⌊s⌋₊ u.1)
      have hsq_eq : ‖d_cell‖ ^ 2 =
          ∫ t in Ioo (x i.castSucc) (x i.succ), (d_cell t) ^ 2 := by
        have h := (Lp.integral_norm_sq_eq_norm_sq d_cell).symm
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hsq_eq]
      exact integral_congr_ae (hae_restr.mono fun t ht ↦ by
        have hd_eq : (d_cell : ℝ → ℝ) t = wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t := ht
        change (d_cell t) ^ 2 = (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t) ^ 2
        rw [hd_eq])
    rw [hnorm]
    congr 1
    split_ifs with h0
    · rfl
    · have hae_top := wkpIntervalDeriv_restrictL_ae (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hx.isIntervalSubdivision.mem_Icc i.succ).2 ⌊s⌋₊ ⌊s⌋₊ le_rfl u.1
      exact congrArg ENNReal.toReal (slobodeckijEnergy1D_congr_ae_local hae_top)
  simp_rw [hcell_val, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hsum_wkp : (∑ j ∈ Finset.range (⌊s⌋₊ + 1),
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ), (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t) ^ 2) ≤
      ‖u.1‖ ^ 2 := by
    rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set dj := wkpIntervalDeriv a b ⌊s⌋₊ j u.1
    have hsq_eq : ‖dj‖ ^ 2 = ∫ t in Ioo a b, (dj t) ^ 2 := by
      have h := (Lp.integral_norm_sq_eq_norm_sq dj).symm
      simpa [Real.norm_eq_abs, sq_abs] using h
    rw [hsq_eq]
    exact sum_setIntegral_Ioo_subdivision_le hx (fun _ ↦ sq_nonneg _)
      (Lp.memLp dj).integrable_sq
  have hsum_slob : (∑ i : Fin N, if Int.fract s = 0 then (0 : ℝ) else
      (FiniteElement.slobodeckijEnergy1D (Int.fract s) (x i.castSucc) (x i.succ)
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal) ≤
      if Int.fract s = 0 then 0 else
        (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal := by
    by_cases h0 : Int.fract s = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hE_lt : FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1) < ⊤ :=
        (mem_intervalHsSubmodule_iff.mp u.2).resolve_left h0
      have h_cell_ne : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          FiniteElement.slobodeckijEnergy1D (Int.fract s) (x i.castSucc) (x i.succ)
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1) ≠ ⊤ := fun i hi ↦ by
        have hle := Finset.single_le_sum
          (f := fun j : Fin N ↦ FiniteElement.slobodeckijEnergy1D (Int.fract s)
            (x j.castSucc) (x j.succ) (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1))
          (fun _ _ ↦ bot_le) hi
        have hE_sub := sum_slobodeckijEnergy1D_subdivision_le hx (σ := Int.fract s)
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)
        exact ((hle.trans hE_sub).trans_lt hE_lt).ne
      rw [← ENNReal.toReal_sum h_cell_ne]
      exact ENNReal.toReal_mono hE_lt.ne (sum_slobodeckijEnergy1D_subdivision_le hx _)
  rw [intervalHsNormSq_def]
  exact add_le_add hsum_wkp hsum_slob

/-- **Global Hermite--Taylor broken-polynomial interpolant `Π_h u ∈ BrokenHsPolySpace hx s k`** for
`u ∈ IntervalHs a b s` (`s > 7/2`, `k ≥ 3`) with homogeneous clamped boundary values: satisfies
`[Π_h u(x_n)] = 0` and `[(Π_h u)'(x_n)] = 0` at every mesh node `x_0, …, x_N`, and optimal
`O(h^{μ - 2})` enriched DG approximation error (`μ = min((k : ℝ) + 1, s)`). -/
lemma exists_clamped_hermiteInterpolant_approx {k : ℕ} (hk : 3 ≤ k) {s : ℝ}
    (hs : 7 / 2 < s) (σ₀ σ₁ : ℝ) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C_int > 0, ∀ {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b) (u : IntervalHs a b s),
      intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
        ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0 →
      intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
        ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0 →
      intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
        ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0 →
      intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
        ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0 →
      ∃ Iu : BrokenHsPolySpace hx s k,
        (∀ n : Fin (N + 1), nodeJump hx 0 n (brokenHsOfGlobal hx s u - Iu.1) = 0) ∧
        (∀ n : Fin (N + 1), nodeJump hx 1 n (brokenHsOfGlobal hx s u - Iu.1) = 0) ∧
        dgBiharmonicNormSq hx σ₀ σ₁ (brokenHsOfGlobal hx s u - Iu.1) +
          ∑ n : Fin (N + 1),
            ((nodeLengthScale hx n) ^ 3 *
                (nodeAvg hx 3 n (brokenHsOfGlobal hx s u - Iu.1)) ^ 2 +
              nodeLengthScale hx n *
                (nodeAvg hx 2 n (brokenHsOfGlobal hx s u - Iu.1)) ^ 2) ≤
          C_int * (meshSize hx) ^ (2 * (μ - 2)) * intervalHsNormSq u := by
  intro μ
  obtain ⟨C_loc, hCloc_pos, happrox⟩ := exists_hermiteTaylorPoly_approx hk hs
  refine ⟨5 * C_loc, by positivity,
    fun {N} _ {a b x} hx u hua0 hub0 hua1 hub1 ↦ ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hcell_poly : ∀ i : Fin N, ∃ P ∈ Polynomial.degreeLE ℝ k,
      P.eval (x i.castSucc) = intervalHsTrace (hx.apply_castSucc_lt_succ i) 0
        (brokenCell hx i (brokenHsOfGlobal hx s u))
        ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ ∧
      P.eval (x i.succ) = intervalHsTrace (hx.apply_castSucc_lt_succ i) 0
        (brokenCell hx i (brokenHsOfGlobal hx s u))
        ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ ∧
      P.derivative.eval (x i.castSucc) = intervalHsTrace (hx.apply_castSucc_lt_succ i) 1
        (brokenCell hx i (brokenHsOfGlobal hx s u))
        ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ ∧
      P.derivative.eval (x i.succ) = intervalHsTrace (hx.apply_castSucc_lt_succ i) 1
        (brokenCell hx i (brokenHsOfGlobal hx s u))
        ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ ∧
      (∀ j ≤ 3,
        ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j
            (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t -
            (Polynomial.derivative^[j] P).eval t) ^ 2 ≤
          C_loc * (cellWidth hx i) ^ (2 * (μ - (j : ℝ))) *
            intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s u))) ∧
      (∀ j ≤ 3, ∀ p : Icc (x i.castSucc) (x i.succ),
        (intervalHsTrace (hx.apply_castSucc_lt_succ i) j
          (brokenCell hx i (brokenHsOfGlobal hx s u)) p -
          (Polynomial.derivative^[j] P).eval p.1) ^ 2 ≤
          C_loc * (cellWidth hx i) ^ (2 * (μ - (j : ℝ)) - 1) *
            intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s u))) :=
    fun i ↦ happrox (hx.apply_castSucc_lt_succ i) (brokenCell hx i (brokenHsOfGlobal hx s u))
  choose P hP_deg hPa hPb hPda hPdb hP_L2 hP_tr using hcell_poly
  let P_tup : Fin N → Polynomial.degreeLE ℝ k := fun i ↦ ⟨P i, hP_deg i⟩
  let Iu := brokenPolyOfTuple hx s k P_tup
  let e := brokenHsOfGlobal hx s u - Iu.1
  have htr_eq0 : ∀ (j : ℕ) (_ : j ≤ 1) (i : Fin N),
      brokenCellTrace hx j i Iu.1
          ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ =
        brokenCellTrace hx j i (brokenHsOfGlobal hx s u)
          ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ := by
    intro j hj i
    have hj_s : (j : ℝ) + 1 / 2 < s := by
      have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      linarith
    rw [brokenCellTrace_brokenPolyOfTuple hx hs0 hj_s,
      brokenCellTrace_def, LinearMap.comp_apply]
    interval_cases j
    · exact hPa i
    · exact hPda i
  have htr_eq1 : ∀ (j : ℕ) (_ : j ≤ 1) (i : Fin N),
      brokenCellTrace hx j i Iu.1 ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ =
        brokenCellTrace hx j i (brokenHsOfGlobal hx s u)
          ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ := by
    intro j hj i
    have hj_s : (j : ℝ) + 1 / 2 < s := by
      have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      linarith
    rw [brokenCellTrace_brokenPolyOfTuple hx hs0 hj_s,
      brokenCellTrace_def, LinearMap.comp_apply]
    interval_cases j
    · exact hPb i
    · exact hPdb i
  have hjump_Iu : ∀ (j : ℕ) (_ : j ≤ 1) (n : Fin (N + 1)),
      nodeJump hx j n Iu.1 = nodeJump hx j n (brokenHsOfGlobal hx s u) := by
    intro j hj n
    rw [nodeJump_def hx s j n]
    split_ifs with hn0 hnN
    · simp only [LinearMap.neg_apply, brokenTraceRight_apply]
      rw [htr_eq0 j hj]
    · simp only [LinearMap.sub_apply, brokenTraceLeft_apply, brokenTraceRight_apply]
      rw [htr_eq1 j hj, htr_eq0 j hj]
    · simp only [brokenTraceLeft_apply]
      rw [htr_eq1 j hj]
  have hj0_e : ∀ n : Fin (N + 1), nodeJump hx 0 n e = 0 := fun n ↦ by
    dsimp [e]; rw [map_sub, hjump_Iu 0 (by omega), sub_self]
  have hj1_e : ∀ n : Fin (N + 1), nodeJump hx 1 n e = 0 := fun n ↦ by
    dsimp [e]; rw [map_sub, hjump_Iu 1 (by omega), sub_self]
  refine ⟨Iu, hj0_e, hj1_e, ?_⟩
  have hμ_ge : 2 ≤ μ := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact le_min (by linarith) (by linarith)
  have he_vol : ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i e).1 t) ^ 2 ≤
      C_loc * (meshSize hx) ^ (2 * (μ - 2)) *
        ∑ i : Fin N, intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hae_e : (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i e).1 :
        ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        fun t ↦ wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
          (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t -
          (Polynomial.derivative^[2] (P i)).eval t := by
      dsimp [e]
      rw [map_sub, Submodule.coe_sub, map_sub]
      filter_upwards [Lp.coeFn_sub
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
            (brokenCell hx i (brokenHsOfGlobal hx s u)).1)
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i Iu.1).1),
        wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 (j := 2) (by norm_num; linarith) P_tup i]
        with t ht1 ht2
      have ht1' : (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
          (brokenCell hx i (brokenHsOfGlobal hx s u)).1 -
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i Iu.1).1) t =
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
            (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t -
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i Iu.1).1 t := ht1
      have ht2' : wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
          (brokenCell hx i Iu.1).1 t = (Polynomial.derivative^[2] (P i)).eval t := ht2
      rw [ht1', ht2']; rfl
    have hint_eq : ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i e).1 t) ^ 2 =
        ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
            (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t -
            (Polynomial.derivative^[2] (P i)).eval t) ^ 2 :=
      integral_congr_ae (hae_e.mono fun t ht ↦ by
        change (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i e).1 t) ^ 2 = _
        rw [ht])
    rw [hint_eq]
    refine (hP_L2 i 2 (by omega)).trans ?_
    have hcw_le : (cellWidth hx i) ^ (2 * (μ - 2)) ≤ (meshSize hx) ^ (2 * (μ - 2)) :=
      Real.rpow_le_rpow (cellWidth_pos hx i).le (cellWidth_le_meshSize hx i) (by linarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcw_le hCloc_pos.le)
      (intervalHsNormSq_nonneg _)
  let I_u : Fin N → ℝ := fun i ↦ intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s u))
  have hIu_nn : ∀ i, 0 ≤ I_u i := fun i ↦ intervalHsNormSq_nonneg _
  have havg_bound : ∀ (m : ℕ) (_ : m ≤ 1),
      ∑ n : Fin (N + 1),
        (nodeLengthScale hx n) ^ (1 + 2 * m) * (nodeAvg hx (2 + m) n e) ^ 2 ≤
      2 * C_loc * (meshSize hx) ^ (2 * (μ - 2)) * ∑ i : Fin N, I_u i := by
    intro m hm
    have hj_m : ((2 + m : ℕ) : ℝ) + 1 / 2 < s := by
      have : (m : ℝ) ≤ 1 := by exact_mod_cast hm
      push_cast; linarith
    have hcell_pt : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
        (brokenCellTrace hx (2 + m) i e p) ^ 2 ≤
          C_loc * (cellWidth hx i) ^ (2 * (μ - ((2 + m : ℕ) : ℝ)) - 1) * I_u i := by
      intro i p
      dsimp [e]
      rw [map_sub, ContinuousMap.sub_apply, brokenCellTrace_brokenPolyOfTuple hx hs0 hj_m,
        brokenCellTrace_def, LinearMap.comp_apply]
      exact hP_tr i (2 + m) (by omega) p
    have hnode : ∀ n : Fin (N + 1),
        (nodeLengthScale hx n) ^ (1 + 2 * m) * (nodeAvg hx (2 + m) n e) ^ 2 ≤
          C_loc * (meshSize hx) ^ (2 * (μ - 2)) *
            ((if hn0 : n.1 = 0 then 0 else I_u ⟨n.1 - 1, by have := n.2; omega⟩) +
              (if hnN : n.1 < N then I_u ⟨n.1, hnN⟩ else 0)) := by
      intro n
      have hscale_exp : ∀ (i : Fin N), nodeLengthScale hx n ≤ cellWidth hx i →
          (nodeLengthScale hx n) ^ (1 + 2 * m) *
            (cellWidth hx i) ^ (2 * (μ - ((2 + m : ℕ) : ℝ)) - 1) ≤
          (meshSize hx) ^ (2 * (μ - 2)) := by
        intro i hle
        have hn_pos := nodeLengthScale_pos hx n
        have hcw_pos := cellWidth_pos hx i
        have hm_le : (nodeLengthScale hx n) ^ (1 + 2 * m) ≤ (cellWidth hx i) ^ (1 + 2 * m) :=
          pow_le_pow_left₀ hn_pos.le hle _
        have hmul1 : (nodeLengthScale hx n) ^ (1 + 2 * m) *
            (cellWidth hx i) ^ (2 * (μ - ((2 + m : ℕ) : ℝ)) - 1) ≤
            (cellWidth hx i) ^ ((1 + 2 * m : ℕ) : ℝ) *
              (cellWidth hx i) ^ (2 * (μ - ((2 + m : ℕ) : ℝ)) - 1) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg hcw_pos.le _)
        have hcombine : (cellWidth hx i) ^ ((1 + 2 * m : ℕ) : ℝ) *
            (cellWidth hx i) ^ (2 * (μ - ((2 + m : ℕ) : ℝ)) - 1) =
            (cellWidth hx i) ^ (2 * (μ - 2)) := by
          rw [← Real.rpow_add hcw_pos]; congr 1; push_cast; ring
        have hmesh : (cellWidth hx i) ^ (2 * (μ - 2)) ≤ (meshSize hx) ^ (2 * (μ - 2)) :=
          Real.rpow_le_rpow hcw_pos.le (cellWidth_le_meshSize hx i) (by linarith)
        exact (hmul1.trans_eq hcombine).trans hmesh
      rw [nodeAvg_def hx s (2 + m) n]
      split_ifs with hn0 hnN
      · have h_idx_eq : (⟨0, NeZero.pos N⟩ : Fin N) = ⟨n.1, hnN⟩ := Fin.ext hn0.symm
        have hle_scale : nodeLengthScale hx n ≤ cellWidth hx ⟨n.1, hnN⟩ := by
          rw [nodeLengthScale_def]; simp only [hn0, ↓reduceDIte]; rw [h_idx_eq]
        rw [brokenTraceRight_apply]
        have h1 := hcell_pt ⟨n.1, hnN⟩ ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc,
          left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
        have hn_pos := nodeLengthScale_pos hx n
        have hmul : (nodeLengthScale hx n) ^ (1 + 2 * m) *
            ((brokenCellTrace hx (2 + m) ⟨n.1, hnN⟩ e)
              ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc,
                left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩) ^ 2 ≤
            C_loc * ((nodeLengthScale hx n) ^ (1 + 2 * m) *
              (cellWidth hx ⟨n.1, hnN⟩) ^ (2 * (μ - ((2 + m : ℕ) : ℝ)) - 1)) *
              I_u ⟨n.1, hnN⟩ := by
          have h := mul_le_mul_of_nonneg_left h1 (pow_nonneg hn_pos.le (1 + 2 * m))
          linarith [h]
        have hterm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hscale_exp ⟨n.1, hnN⟩ hle_scale) hCloc_pos.le)
          (hIu_nn ⟨n.1, hnN⟩)
        rw [zero_add]
        exact hmul.trans hterm
      · exfalso; exact hnN (hn0 ▸ NeZero.pos N)
      · let iL : Fin N := ⟨n.1 - 1, by omega⟩
        have hnN' : n.1 < N := by omega
        let iR : Fin N := ⟨n.1, hnN'⟩
        have hle_L : nodeLengthScale hx n ≤ cellWidth hx iL := by
          rw [nodeLengthScale_def]
          simp only [hn0, ↓reduceDIte, hnN']
          exact min_le_left _ _
        have hle_R : nodeLengthScale hx n ≤ cellWidth hx iR := by
          rw [nodeLengthScale_def]
          simp only [hn0, ↓reduceDIte, hnN']
          exact min_le_right _ _
        simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
        have havg_sq : (1 / 2 * (brokenTraceLeft hx (2 + m) n (Nat.pos_of_ne_zero hn0) e +
            brokenTraceRight hx (2 + m) n hnN' e)) ^ 2 ≤
            1 / 2 * (brokenTraceLeft hx (2 + m) n (Nat.pos_of_ne_zero hn0) e) ^ 2 +
            1 / 2 * (brokenTraceRight hx (2 + m) n hnN' e) ^ 2 := by
          set xL := brokenTraceLeft hx (2 + m) n (Nat.pos_of_ne_zero hn0) e
          set xR := brokenTraceRight hx (2 + m) n hnN' e
          nlinarith [sq_nonneg (xL - xR)]
        rw [brokenTraceLeft_apply, brokenTraceRight_apply] at havg_sq
        have hL1 := hcell_pt iL ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩
        have hR1 := hcell_pt iR ⟨x iR.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iR).le⟩
        have hn_pos := nodeLengthScale_pos hx n
        have hL2 : (nodeLengthScale hx n) ^ (1 + 2 * m) *
            ((brokenCellTrace hx (2 + m) iL e)
              ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩) ^ 2 ≤
            C_loc * (meshSize hx) ^ (2 * (μ - 2)) * I_u iL := by
          have hm : (nodeLengthScale hx n) ^ (1 + 2 * m) *
              ((brokenCellTrace hx (2 + m) iL e)
                ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩) ^ 2 ≤
              C_loc * ((nodeLengthScale hx n) ^ (1 + 2 * m) *
                (cellWidth hx iL) ^ (2 * (μ - ((2 + m : ℕ) : ℝ)) - 1)) * I_u iL := by
            have h := mul_le_mul_of_nonneg_left hL1 (pow_nonneg hn_pos.le (1 + 2 * m))
            linarith [h]
          have ht := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hscale_exp iL hle_L) hCloc_pos.le) (hIu_nn iL)
          linarith
        have hR2 : (nodeLengthScale hx n) ^ (1 + 2 * m) *
            ((brokenCellTrace hx (2 + m) iR e)
              ⟨x iR.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iR).le⟩) ^ 2 ≤
            C_loc * (meshSize hx) ^ (2 * (μ - 2)) * I_u iR := by
          have hm : (nodeLengthScale hx n) ^ (1 + 2 * m) *
              ((brokenCellTrace hx (2 + m) iR e)
                ⟨x iR.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ iR).le⟩) ^ 2 ≤
              C_loc * ((nodeLengthScale hx n) ^ (1 + 2 * m) *
                (cellWidth hx iR) ^ (2 * (μ - ((2 + m : ℕ) : ℝ)) - 1)) * I_u iR := by
            have h := mul_le_mul_of_nonneg_left hR1 (pow_nonneg hn_pos.le (1 + 2 * m))
            linarith [h]
          have ht := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hscale_exp iR hle_R) hCloc_pos.le) (hIu_nn iR)
          linarith
        have havg_mul := mul_le_mul_of_nonneg_left havg_sq (pow_nonneg hn_pos.le (1 + 2 * m))
        have hhalf_le : 1 / 2 * (C_loc * (meshSize hx) ^ (2 * (μ - 2)) * I_u iL) +
            1 / 2 * (C_loc * (meshSize hx) ^ (2 * (μ - 2)) * I_u iR) ≤
            C_loc * (meshSize hx) ^ (2 * (μ - 2)) * (I_u iL + I_u iR) := by
          have hnnL : 0 ≤ C_loc * (meshSize hx) ^ (2 * (μ - 2)) * I_u iL :=
            mul_nonneg (mul_nonneg hCloc_pos.le (Real.rpow_nonneg (meshSize_pos hx).le _))
              (hIu_nn iL)
          have hnnR : 0 ≤ C_loc * (meshSize hx) ^ (2 * (μ - 2)) * I_u iR :=
            mul_nonneg (mul_nonneg hCloc_pos.le (Real.rpow_nonneg (meshSize_pos hx).le _))
              (hIu_nn iR)
          linarith
        rw [brokenTraceLeft_apply, brokenTraceRight_apply]
        dsimp only [iL, iR] at hL2 hR2 hhalf_le
        nlinarith
      · have hn_eq : n.1 = N := by have := n.2; omega
        let iL : Fin N := ⟨N - 1, by have := NeZero.pos N; omega⟩
        have heq_idx : (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N) = iL :=
          Fin.ext (by dsimp [iL]; omega)
        have hnN' : ¬n.1 < N := by omega
        have hle_scale : nodeLengthScale hx n ≤ cellWidth hx iL := by
          rw [nodeLengthScale_def]
          simp only [hn0, ↓reduceDIte, hnN']
          exact le_rfl
        rw [brokenTraceLeft_apply]
        have h1 := hcell_pt ⟨n.1 - 1, by omega⟩ ⟨x (⟨n.1 - 1, by omega⟩ : Fin N).succ,
          right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
        rw [heq_idx] at h1 ⊢
        have hn_pos := nodeLengthScale_pos hx n
        have hmul : (nodeLengthScale hx n) ^ (1 + 2 * m) *
            ((brokenCellTrace hx (2 + m) iL e)
              ⟨x iL.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ iL).le⟩) ^ 2 ≤
            C_loc * ((nodeLengthScale hx n) ^ (1 + 2 * m) *
              (cellWidth hx iL) ^ (2 * (μ - ((2 + m : ℕ) : ℝ)) - 1)) * I_u iL := by
          have h := mul_le_mul_of_nonneg_left h1 (pow_nonneg hn_pos.le (1 + 2 * m))
          linarith [h]
        have hterm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hscale_exp iL hle_scale) hCloc_pos.le) (hIu_nn iL)
        rw [add_zero]
        have hL_eq : (⟨n.1 - 1, by omega⟩ : Fin N) = iL := heq_idx
        dsimp only [iL] at hmul hterm
        linarith
    have hsum_L : (∑ n : Fin (N + 1),
        if hn0 : n.1 = 0 then (0 : ℝ) else I_u ⟨n.1 - 1, by have := n.2; omega⟩) =
        ∑ i : Fin N, I_u i := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel, Fin.eta]
    have hsum_R : (∑ n : Fin (N + 1),
        if hnN : n.1 < N then I_u ⟨n.1, hnN⟩ else 0) = ∑ i : Fin N, I_u i := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
        lt_self_iff_false, add_zero]
    calc ∑ n : Fin (N + 1),
          (nodeLengthScale hx n) ^ (1 + 2 * m) * (nodeAvg hx (2 + m) n e) ^ 2
        ≤ ∑ n : Fin (N + 1),
            C_loc * (meshSize hx) ^ (2 * (μ - 2)) *
              ((if hn0 : n.1 = 0 then 0 else I_u ⟨n.1 - 1, by have := n.2; omega⟩) +
                (if hnN : n.1 < N then I_u ⟨n.1, hnN⟩ else 0)) :=
          Finset.sum_le_sum fun n _ ↦ hnode n
      _ = 2 * C_loc * (meshSize hx) ^ (2 * (μ - 2)) * ∑ i : Fin N, I_u i := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_L, hsum_R]; ring
  have havg3 := havg_bound 1 le_rfl
  have havg2 := havg_bound 0 (Nat.zero_le 1)
  simp only [Nat.reduceAdd, mul_one, pow_one, mul_zero, add_zero] at havg3 havg2
  have hdg_e : dgBiharmonicNormSq hx σ₀ σ₁ e =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i e).1 t) ^ 2 := by
    rw [dgBiharmonicNormSq_def]
    have hpen0 : (∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n e) ^ 2 +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n e) ^ 2)) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hj0_e n, hj1_e n]; ring
    rw [hpen0, add_zero]
  have hsum_Iu : ∑ i : Fin N, I_u i ≤ intervalHsNormSq u :=
    sum_intervalHsNormSq_brokenCell_le hx (by linarith) u
  have hsum_avg : ∑ n : Fin (N + 1),
      ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n e) ^ 2) ≤
      4 * C_loc * (meshSize hx) ^ (2 * (μ - 2)) * ∑ i : Fin N, I_u i := by
    rw [Finset.sum_add_distrib]; linarith
  have htot : dgBiharmonicNormSq hx σ₀ σ₁ e +
      ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n e) ^ 2) ≤
      5 * C_loc * (meshSize hx) ^ (2 * (μ - 2)) * ∑ i : Fin N, I_u i := by
    rw [hdg_e]; linarith
  exact htot.trans (mul_le_mul_of_nonneg_left hsum_Iu
    (mul_nonneg (by positivity) (Real.rpow_nonneg (meshSize_pos hx).le _)))

/-- Triangle-square bound for `dgBiharmonicNormSq`:
`dgBiharmonicNormSq hx σ₀ σ₁ (v - w) ≤ 2 * dgBiharmonicNormSq v + 2 * dgBiharmonicNormSq w`. -/
lemma dgBiharmonicNormSq_sub_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {σ₀ σ₁ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁)
    {s : ℝ} (v w : BrokenHs hx s) :
    dgBiharmonicNormSq hx σ₀ σ₁ (v - w) ≤
      2 * dgBiharmonicNormSq hx σ₀ σ₁ v + 2 * dgBiharmonicNormSq hx σ₀ σ₁ w := by
  rw [dgBiharmonicNormSq_def, dgBiharmonicNormSq_def, dgBiharmonicNormSq_def]
  have hvol : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i (v - w)).1 t) ^ 2) ≤
      2 * (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2) +
      2 * (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1
    set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1
    have hae : (fun t ↦ (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
        (brokenCell hx i (v - w)).1 t) ^ 2) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        fun t ↦ (dv t - dw t) ^ 2 := by
      rw [map_sub, Submodule.coe_sub, map_sub]
      filter_upwards [Lp.coeFn_sub dv dw] with t ht
      change (dv - dw : Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) t ^ 2 =
        (dv t - dw t) ^ 2
      rw [ht, Pi.sub_apply]
    have hpt : ∀ t, (dv t - dw t) ^ 2 ≤ 2 * (dv t) ^ 2 + 2 * (dw t) ^ 2 := fun t ↦ by
      nlinarith [sq_nonneg (dv t + dw t)]
    rw [integral_congr_ae hae]
    have hint_le := setIntegral_mono_on ((Lp.memLp dv).sub (Lp.memLp dw)).integrable_sq
      (((Lp.memLp dv).integrable_sq.const_mul 2).add
        ((Lp.memLp dw).integrable_sq.const_mul 2))
      measurableSet_Ioo (fun t _ ↦ hpt t)
    refine hint_le.trans_eq ?_
    change ∫ t in Ioo (x i.castSucc) (x i.succ), (2 * (dv t) ^ 2 + 2 * (dw t) ^ 2) = _
    rw [integral_add ((Lp.memLp dv).integrable_sq.const_mul 2)
      ((Lp.memLp dw).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
  have hpen : (∑ n : Fin (N + 1),
      (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n (v - w)) ^ 2 +
        σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n (v - w)) ^ 2)) ≤
      2 * (∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v) ^ 2 +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v) ^ 2)) +
      2 * (∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w) ^ 2 +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hn_pos := nodeLengthScale_pos hx n
    have hc0 : 0 ≤ σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 := by positivity
    have hc1 : 0 ≤ σ₁ * (nodeLengthScale hx n)⁻¹ := by positivity
    rw [map_sub, map_sub]
    have hs0 : (nodeJump hx 0 n v - nodeJump hx 0 n w) ^ 2 ≤
        2 * (nodeJump hx 0 n v) ^ 2 + 2 * (nodeJump hx 0 n w) ^ 2 := by
      nlinarith [sq_nonneg (nodeJump hx 0 n v + nodeJump hx 0 n w)]
    have hs1 : (nodeJump hx 1 n v - nodeJump hx 1 n w) ^ 2 ≤
        2 * (nodeJump hx 1 n v) ^ 2 + 2 * (nodeJump hx 1 n w) ^ 2 := by
      nlinarith [sq_nonneg (nodeJump hx 1 n v + nodeJump hx 1 n w)]
    nlinarith
  linarith

/-- **Optimal `O(h^{μ - 2})` DG energy error estimate** (`s ≥ 4`, `k ≥ 3`,
`μ = min((k : ℝ) + 1, s)`): for every coercivity-admissible `(ε, σ₀, σ₁)` (`σ₀, σ₁ > 0`,
`α ‖v‖_{DG}^2 ≤ B_h^ε(v, v)` on `BrokenHsPolySpace hx s k`), there exists `C > 0` depending only on
`(k, ε, σ₀, σ₁, α, s)` such that
`dgBiharmonicNormSq hx σ₀ σ₁ (brokenHsOfGlobal hx s u - u_h.1) ≤`
`  C * (meshSize hx) ^ (2 * (μ - 2)) * intervalHsNormSq u`. -/
theorem exists_dgBiharmonic_energy_error_le {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 4 ≤ s)
    (ε : ℝ) {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b) (v : BrokenHsPolySpace hx s k),
      α * dgBiharmonicNormSq hx σ₀ σ₁ v.1 ≤ biharmonicIPBilinear hx ε σ₀ σ₁ v.1 v.1) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b) (u : IntervalHs a b s),
      intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
        ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0 →
      intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 u
        ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0 →
      intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
        ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0 →
      intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 u
        ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0 →
      ∀ u_h : BrokenHsPolySpace hx s k,
      (∀ v_h : BrokenHsPolySpace hx s k,
        biharmonicIPBilinear hx ε σ₀ σ₁ u_h.1 v_h.1 =
          ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4
              (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t * v_h.1.1 t) →
      dgBiharmonicNormSq hx σ₀ σ₁ (brokenHsOfGlobal hx s u - u_h.1) ≤
        C * (meshSize hx) ^ (2 * (μ - 2)) * intervalHsNormSq u := by
  intro μ
  have hs72 : 7 / 2 < s := by linarith
  obtain ⟨C_cont, hCcont_pos, hcont⟩ :=
    exists_biharmonicIPBilinear_cont_on_poly (k := k) ε hσ₀ hσ₁
  obtain ⟨C_int, hCint_pos, hinterp⟩ :=
    exists_clamped_hermiteInterpolant_approx (k := k) hk hs72 σ₀ σ₁
  refine ⟨(2 + 2 * C_cont / α ^ 2) * C_int, by positivity,
    fun {N} _ {a b x} hx u hua0 hub0 hua1 hub1 u_h huh ↦ ?_⟩
  obtain ⟨Iu, _, _, he_int⟩ := hinterp hx u hua0 hub0 hua1 hub1
  set e_int := brokenHsOfGlobal hx s u - Iu.1
  set e_disc : BrokenHsPolySpace hx s k := Iu - u_h
  have hdiff : brokenHsOfGlobal hx s u - u_h.1 = e_int - (-e_disc.1) := by
    dsimp [e_int, e_disc]; abel
  have hgal := biharmonicIPBilinear_galerkin_orthogonality hx ε σ₀ σ₁ hs u hua0 hub0 hua1 hub1
    u_h huh e_disc
  have heq_disc : biharmonicIPBilinear hx ε σ₀ σ₁ e_disc.1 e_disc.1 =
      biharmonicIPBilinear hx ε σ₀ σ₁ e_int (-e_disc.1) := by
    have hsum_e : brokenHsOfGlobal hx s u - u_h.1 = e_int + e_disc.1 := by
      dsimp [e_int, e_disc]; abel
    rw [hsum_e, map_add, LinearMap.add_apply] at hgal
    rw [map_neg]; linarith
  have hco := hcoerc hx e_disc
  have hct := hcont hx hs72 e_int e_disc
  have hsq_co : (α * dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1) ^ 2 ≤
      (biharmonicIPBilinear hx ε σ₀ σ₁ e_disc.1 e_disc.1) ^ 2 := by
    have hnn : 0 ≤ α * dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1 :=
      mul_nonneg hα.le (dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le e_disc.1)
    exact pow_le_pow_left₀ hnn hco 2
  rw [heq_disc, map_neg, neg_sq] at hsq_co
  have hdg_disc_le : dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1 ≤
      (C_cont / α ^ 2) *
        (dgBiharmonicNormSq hx σ₀ σ₁ e_int +
          ∑ n : Fin (N + 1),
            ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
              nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2)) := by
    set E := dgBiharmonicNormSq hx σ₀ σ₁ e_int +
      ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2)
    have hE_nn : 0 ≤ E := add_nonneg (dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le e_int)
      (Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity)
    set D := dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1
    have hD_nn : 0 ≤ D := dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le e_disc.1
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · rw [← hD0]; positivity
    · have h1 : α ^ 2 * D ^ 2 ≤ C_cont * E * D := by
        simpa [mul_pow, D, E] using hsq_co.trans hct
      have h2 : α ^ 2 * D ≤ C_cont * E := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hα)]
      linarith
  have hsplit := dgBiharmonicNormSq_sub_le hx hσ₀.le hσ₁.le e_int (-e_disc.1)
  have hneg_norm :
      dgBiharmonicNormSq hx σ₀ σ₁ (-e_disc.1) = dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1 := by
    rw [dgBiharmonicNormSq_def, dgBiharmonicNormSq_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
      rw [map_neg, Submodule.coe_neg, map_neg]
      filter_upwards [Lp.coeFn_neg
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i e_disc.1).1)]
        with t ht
      change (-wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i e_disc.1).1 :
        Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) t ^ 2 = _
      rw [ht, Pi.neg_apply, neg_sq]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [map_neg]
  rw [← hdiff, hneg_norm] at hsplit
  have he_int_le : dgBiharmonicNormSq hx σ₀ σ₁ e_int ≤
      dgBiharmonicNormSq hx σ₀ σ₁ e_int +
        ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
          nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2) :=
    le_add_of_nonneg_right
      (Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity)
  have hcomb : dgBiharmonicNormSq hx σ₀ σ₁ (brokenHsOfGlobal hx s u - u_h.1) ≤
      (2 + 2 * C_cont / α ^ 2) *
        (dgBiharmonicNormSq hx σ₀ σ₁ e_int +
          ∑ n : Fin (N + 1),
            ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
              nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2)) := by
    set E_int := dgBiharmonicNormSq hx σ₀ σ₁ e_int +
      ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2)
    have hmul : 2 * dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1 ≤ 2 * (C_cont / α ^ 2) * E_int := by
      linarith only [hdg_disc_le]
    have htot_eq : 2 * E_int + 2 * (C_cont / α ^ 2) * E_int = (2 + 2 * C_cont / α ^ 2) * E_int := by
      ring
    linarith only [hsplit, he_int_le, hmul, htot_eq]
  exact hcomb.trans ((mul_le_mul_of_nonneg_left he_int (by positivity)).trans_eq (by ring))


end NumericalAnalysis.DiscontinuousGalerkin
