/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonMartingale

/-!
# Two-Scale Block Averaging for the Discrete Dyson Tangent Propagator

This file proves the quantitative two-scale block averaging theorem `two_scale_block_averaging`,
showing that on the noncollision trajectory event for `dysonChain`, choosing first the macro-step
count `J` large and then the micro-block size `B` large makes the `L¹` entrywise discrepancy
between the exact tangent propagator `dysonTangentProp` over `J * B` micro-steps and the
macro-step Dyson semigroup `dysonProp (fun j ↦ dysonRate (z^{(j * B)})) h 0 J` arbitrarily small.

The proof decomposes each macro-block `Q_blk - E₀ ^ B` via exact matrix telescoping into:
1. An adapted mean-zero martingale increment whose `L²` norm is `O(h / √B)` by coordinate
   orthogonality on `dysonChainMeasure`.
2. A pointwise remainder combining second-order diagonal perturbation (`O((h/B)^{3/2} R_G^3)`),
   within-block rate freezing (`O(h * r_win)`), and semigroup Euler error (`O(h^2 / B)`).
3. Uniform-in-`B` block-window displacement bounds from `prob_dysonChain_block_window_compl_le`.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate Topology
open scoped Matrix.Norms.L2Operator

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 5: Main two-scale block averaging theorem -/

section TwoScaleAveraging

private lemma inv_sq_sub_inv_sq_le {x y r_gap r_win : ℝ}
    (hrg : 0 < r_gap) (hrw : 0 ≤ r_win) (hx : r_gap ≤ |x|) (hy : r_gap ≤ |y|)
    (hxy : |x - y| ≤ 2 * r_win) :
    |(x ^ 2)⁻¹ - (y ^ 2)⁻¹| ≤ 8 * r_win / r_gap ^ 3 := by
  have hx_ne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hx; linarith
  have hy_ne : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
  have heq : (x ^ 2)⁻¹ - (y ^ 2)⁻¹ = (y - x) * (y + x) / (x ^ 2 * y ^ 2) := by
    field_simp [hx_ne, hy_ne]; ring
  rw [heq, abs_div, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y))]
  have h1 : |y - x| ≤ 2 * r_win := by rw [abs_sub_comm]; exact hxy
  have h2 : |y + x| ≤ |y| + |x| := abs_add_le y x
  have h3 : (|y| + |x|) / (x ^ 2 * y ^ 2) ≤ 2 / r_gap ^ 3 := by
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_ne_zero hx_ne) (sq_pos_of_ne_zero hy_ne))
      (pow_pos hrg 3)]
    have hxa : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hya : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [hxa, hya]
    have h1' : |y| * r_gap ^ 3 ≤ |x| ^ 2 * |y| ^ 2 := by
      have : r_gap ^ 3 ≤ |x| ^ 2 * |y| := by
        calc r_gap ^ 3 = r_gap ^ 2 * r_gap := by ring
          _ ≤ |x| ^ 2 * |y| := mul_le_mul (pow_le_pow_left₀ hrg.le hx 2) hy hrg.le (sq_nonneg _)
      nlinarith [abs_nonneg y]
    have h2' : |x| * r_gap ^ 3 ≤ |x| ^ 2 * |y| ^ 2 := by
      have : r_gap ^ 3 ≤ |x| * |y| ^ 2 := by
        calc r_gap ^ 3 = r_gap * r_gap ^ 2 := by ring
          _ ≤ |x| * |y| ^ 2 :=
              mul_le_mul hx (pow_le_pow_left₀ hrg.le hy 2) (sq_nonneg _) (abs_nonneg _)
      nlinarith [abs_nonneg x]
    linarith only [h1', h2']
  calc |y - x| * |y + x| / (x ^ 2 * y ^ 2)
      = |y - x| * (|y + x| / (x ^ 2 * y ^ 2)) := by ring
    _ ≤ (2 * r_win) * ((|y| + |x|) / (x ^ 2 * y ^ 2)) :=
        mul_le_mul h1 (div_le_div_of_nonneg_right h2 (mul_nonneg (sq_nonneg x) (sq_nonneg y)))
          (div_nonneg (abs_nonneg _) (mul_nonneg (sq_nonneg x) (sq_nonneg y))) (by positivity)
    _ ≤ (2 * r_win) * (2 / r_gap ^ 3) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 4 * (r_win / r_gap ^ 3) := by ring
    _ ≤ 8 * r_win / r_gap ^ 3 := by
        rw [show 8 * r_win / r_gap ^ 3 = 8 * (r_win / r_gap ^ 3) by ring]
        have hnn : 0 ≤ r_win / r_gap ^ 3 := by positivity
        linarith only [hnn]

/-- Single-step off-diagonal remainder bound on the good event (`gap ≥ r_gap`, `‖H‖ ≤ R_G`,
within-block displacement `≤ r_win`). -/
private lemma single_step_offdiag_rem_le {N : ℕ} (hN : 1 ≤ N)
    {δ h_sub r_gap r_win R_G : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hh_pos : 0 < h_sub) (hh_half : h_sub ≤ 1 / 2)
    (hδ_eq : δ = 1 - Real.exp (-h_sub))
    (hrg : 0 < r_gap) (hrw : 0 ≤ r_win) (hRG : 0 ≤ R_G)
    (hsmall : Real.sqrt δ * R_G ≤ Real.sqrt (1 - δ) * r_gap / 8)
    {z₀ z : Fin N → ℝ} {g_step : Fin N × Fin N → ℝ}
    (hgap0 : ∀ p q : Fin N, p < q → r_gap ≤ z₀ q - z₀ p)
    (hgap : ∀ p q : Fin N, p < q → r_gap ≤ z q - z p)
    (hdisp : ∀ p : Fin N, |z p - z₀ p| ≤ r_win)
    (hH_bd : ‖gaussianEnsemble 2 N g_step‖ ≤ R_G)
    {p q : Fin N} (hpq : q ≠ p) :
    let H := gaussianEnsemble 2 N g_step
    let Q := dysonStepKernel (matrixOUMix δ (diagReal z) g_step)
      (isHermitian_matrixOUMix δ (isHermitian_diagReal z) g_step)
    let E₀ := dysonStepMat h_sub (dysonRate z₀)
    let D_pq : ℝ := (δ / (1 - δ)) * (‖H q p‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q) ^ 2
    |Q p q - E₀ p q - D_pq| ≤
      512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 +
      h_sub ^ 2 / r_gap ^ 2 +
      8 * h_sub * r_win / r_gap ^ 3 +
      4 * h_sub ^ 2 / r_gap ^ 4 := by
  intro H Q E₀ D_pq
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have h1d_pos : 0 < 1 - δ := by linarith
  have ha_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1d_pos
  have hb_nn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
  have hM_def : matrixOUMix δ (diagReal z) g_step =
      ((Real.sqrt (1 - δ) : ℝ) : ℂ) • diagReal z + ((Real.sqrt δ : ℝ) : ℂ) • H :=
    matrixOUMix_def δ (diagReal z) g_step
  set M := ((Real.sqrt (1 - δ) : ℝ) : ℂ) • diagReal z + ((Real.sqrt δ : ℝ) : ℂ) • H
  have hH_herm : H.IsHermitian := isHermitian_gaussianEnsemble 2 N g_step
  have hM_herm : M.IsHermitian :=
    ((isHermitian_diagReal z).smul (Complex.conj_ofReal _)).add
      (hH_herm.smul (Complex.conj_ofReal _))
  obtain ⟨U, hU⟩ := exists_unitary_eq_conj_diagReal_eigAsc hM_herm
  have hsmall_H : Real.sqrt δ * ‖H‖ ≤ Real.sqrt (1 - δ) * r_gap / 8 :=
    (mul_le_mul_of_nonneg_left hH_bd hb_nn).trans hsmall
  have hpert := (second_order_diag_perturbation hH_herm ha_pos hb_nn hrg hgap hsmall_H hU).1 p q hpq
  -- Prove `StrictMono (eigAsc M hM_herm)` via Weyl so `Q p q = ‖U.1 q p‖^2`.
  have hstrict_M : StrictMono (eigAsc M hM_herm) := by
    intro u v huv
    have hz_mono : Monotone z := fun a b hab ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · linarith [hgap a b hlt, hrg]
    have hax_eq : eigAsc (((Real.sqrt (1 - δ) : ℝ) : ℂ) • diagReal z)
        ((isHermitian_diagReal z).smul (Complex.conj_ofReal (Real.sqrt (1 - δ)))) =
        fun a ↦ Real.sqrt (1 - δ) * z a := by
      have heq : ((Real.sqrt (1 - δ) : ℝ) : ℂ) • diagReal z =
          diagReal (fun a ↦ Real.sqrt (1 - δ) * z a) := by
        ext i j; simp only [Matrix.smul_apply, smul_eq_mul, diagReal_apply]
        split_ifs <;> push_cast <;> ring
      have hsub : ∀ {B₁ B₂ : Matrix (Fin N) (Fin N) ℂ} (h1 : B₁.IsHermitian) (h2 : B₂.IsHermitian),
          B₁ = B₂ → eigAsc B₁ h1 = eigAsc B₂ h2 := by rintro B₁ _ h1 h2 rfl; rfl
      rw [hsub _ (isHermitian_diagReal _) heq]
      exact eigAsc_diagReal_of_monotone fun a b hab ↦
        mul_le_mul_of_nonneg_left (hz_mono hab) ha_pos.le
    have hweyl : ∀ a : Fin N, |eigAsc M hM_herm a - Real.sqrt (1 - δ) * z a| ≤
        Real.sqrt δ * ‖H‖ := fun a ↦ by
      have h1 := abs_eigAsc_sub_le_norm hM_herm
        ((isHermitian_diagReal z).smul (Complex.conj_ofReal (Real.sqrt (1 - δ)))) a
      rw [hax_eq] at h1
      have hd : M - ((Real.sqrt (1 - δ) : ℝ) : ℂ) • diagReal z =
          ((Real.sqrt δ : ℝ) : ℂ) • H := by dsimp only [M]; abel
      rw [hd, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb_nn] at h1
      exact h1
    have hu := (abs_le.mp (hweyl u)).2
    have hv := (abs_le.mp (hweyl v)).1
    have hgap_uv : Real.sqrt (1 - δ) * r_gap ≤ Real.sqrt (1 - δ) * (z v - z u) :=
      mul_le_mul_of_nonneg_left (hgap u v huv) ha_pos.le
    nlinarith only [hu, hv, hgap_uv, hsmall_H, ha_pos, hrg]
  have hQ_eq : Q p q = ‖U.1 q p‖ ^ 2 := by
    dsimp only [Q]
    have hsub : ∀ {B₁ B₂ : Matrix (Fin N) (Fin N) ℂ} (h1 : B₁.IsHermitian) (h2 : B₂.IsHermitian),
        B₁ = B₂ → dysonStepKernel B₁ h1 p q = dysonStepKernel B₂ h2 p q := by
      rintro B₁ _ h1 h2 rfl; rfl
    rw [hsub _ hM_herm hM_def]
    exact dysonStepKernel_eq_norm_sq hM_herm hU hstrict_M p q
  have hba_sq : (Real.sqrt δ / Real.sqrt (1 - δ)) ^ 2 = δ / (1 - δ) := by
    rw [div_pow, Real.sq_sqrt hδ0.le, Real.sq_sqrt h1d_pos.le]
  rw [← hQ_eq, hba_sq] at hpert
  -- Bound the cubic term `128 * (√δ * ‖H‖)^3 / (√(1 - δ) * r_gap)^3`.
  have hδ_le_h : δ ≤ h_sub := by rw [hδ_eq]; linarith [Real.add_one_le_exp (-h_sub)]
  have h1_term : |Q p q - (δ / (1 - δ)) * ‖H q p‖ ^ 2 / (z p - z q) ^ 2| ≤
      512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 := by
    refine hpert.trans ?_
    have hnum : (Real.sqrt δ * ‖H‖) ^ 3 ≤ h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3 := by
      have h1 : Real.sqrt δ * ‖H‖ ≤ Real.sqrt h_sub * R_G :=
        mul_le_mul (Real.sqrt_le_sqrt hδ_le_h) hH_bd (norm_nonneg _) (Real.sqrt_nonneg _)
      have h2 := pow_le_pow_left₀ (mul_nonneg hb_nn (norm_nonneg _)) h1 3
      rw [mul_pow (Real.sqrt h_sub) R_G 3] at h2
      have h3 : Real.sqrt h_sub ^ 3 = h_sub ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]; norm_num
      rwa [h3] at h2
    have hden : (1 / 4 : ℝ) * r_gap ^ 3 ≤ (Real.sqrt (1 - δ) * r_gap) ^ 3 := by
      rw [mul_pow]
      have hsq : (1 / 4 : ℝ) ≤ Real.sqrt (1 - δ) ^ 3 := by
        have h1 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
        have h2 : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (1 - δ) := Real.sqrt_le_sqrt h1
        have h3 : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
          have hsq' : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
          calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (1 / 2 : ℝ) := Real.sqrt_le_sqrt hsq'
        have h4 : (1 / 2 : ℝ) ≤ Real.sqrt (1 - δ) := h3.trans h2
        have hsq2 : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt h1d_pos.le
        have hcube : Real.sqrt (1 - δ) ^ 3 = (1 - δ) * Real.sqrt (1 - δ) := by
          rw [pow_succ', hsq2]; ring
        nlinarith
      exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hrg.le 3)
    calc 128 * (Real.sqrt δ * ‖H‖) ^ 3 / (Real.sqrt (1 - δ) * r_gap) ^ 3
        ≤ 128 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / ((1 / 4 : ℝ) * r_gap ^ 3) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
            (by positivity) hden
      _ = 512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 := by
          field_simp [hrg.ne']; ring
  -- Bound `|δ / (1 - δ) - h_sub| ≤ h_sub ^ 2`.
  have hratio_eq : δ / (1 - δ) = Real.exp h_sub - 1 := by
    rw [hδ_eq, sub_sub_cancel, sub_div, div_self (Real.exp_pos _).ne', one_div, ← Real.exp_neg,
      neg_neg]
  obtain ⟨hexp_ge, hexp_le⟩ := exp_sub_one_sub_le hh_pos.le hh_half
  have hgap_abs : ∀ {w : Fin N → ℝ}, (∀ a b : Fin N, a < b → r_gap ≤ w b - w a) →
      r_gap ≤ |w p - w q| := fun hw ↦ by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · rw [abs_of_pos (lt_of_lt_of_le hrg (hw q p hlt))]; exact hw q p hlt
    · rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hrg (hw p q hgt))]; exact hw p q hgt
  have h2_term : |(δ / (1 - δ) - h_sub) * dysonRate z p q| ≤ h_sub ^ 2 / r_gap ^ 2 := by
    rw [abs_mul, hratio_eq, abs_of_nonneg hexp_ge, abs_of_nonneg (dysonRate_nonneg z p q)]
    have hr_le : dysonRate z p q ≤ (r_gap ^ 2)⁻¹ := by
      rw [dysonRate_of_ne z (Ne.symm hpq)]
      have hsq : r_gap ^ 2 ≤ (N : ℝ) * (z p - z q) ^ 2 := by
        calc r_gap ^ 2 = 1 * r_gap ^ 2 := (one_mul _).symm
          _ ≤ (N : ℝ) * |z p - z q| ^ 2 :=
              mul_le_mul hN_ge1 (pow_le_pow_left₀ hrg.le (hgap_abs hgap) 2)
                (sq_nonneg _) hN_pos.le
          _ = (N : ℝ) * (z p - z q) ^ 2 := by rw [sq_abs]
      exact inv_anti₀ (sq_pos_of_pos hrg) hsq
    calc (Real.exp h_sub - 1 - h_sub) * dysonRate z p q
        ≤ h_sub ^ 2 * (r_gap ^ 2)⁻¹ :=
          mul_le_mul hexp_le hr_le (dysonRate_nonneg z p q) (sq_nonneg _)
      _ = h_sub ^ 2 / r_gap ^ 2 := div_eq_mul_inv _ _ |>.symm
  -- Bound `|h_sub * (dysonRate z p q - dysonRate z₀ p q)| ≤ 8 * h_sub * r_win / r_gap^3`.
  have h3_term : |h_sub * (dysonRate z p q - dysonRate z₀ p q)| ≤
      8 * h_sub * r_win / r_gap ^ 3 := by
    rw [abs_mul, abs_of_pos hh_pos]
    have hdiff_rate : |dysonRate z p q - dysonRate z₀ p q| ≤ 8 * r_win / r_gap ^ 3 := by
      rw [dysonRate_of_ne z (Ne.symm hpq), dysonRate_of_ne z₀ (Ne.symm hpq)]
      rw [mul_inv, mul_inv, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      have hinv := inv_sq_sub_inv_sq_le hrg hrw (hgap_abs hgap) (hgap_abs hgap0) (by
        have heq : (z p - z q) - (z₀ p - z₀ q) = (z p - z₀ p) - (z q - z₀ q) := by ring
        rw [heq]; exact (abs_sub _ _).trans (by linarith [hdisp p, hdisp q]))
      have hNinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN_ge1
      exact (mul_le_mul hNinv hinv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc h_sub * |dysonRate z p q - dysonRate z₀ p q|
        ≤ h_sub * (8 * r_win / r_gap ^ 3) := mul_le_mul_of_nonneg_left hdiff_rate hh_pos.le
      _ = 8 * h_sub * r_win / r_gap ^ 3 := by ring
  -- Bound `|E₀ p q - h_sub * dysonRate z₀ p q| ≤ 4 * h_sub^2 / r_gap^4`.
  have h4_term : |E₀ p q - h_sub * dysonRate z₀ p q| ≤ 4 * h_sub ^ 2 / r_gap ^ 4 := by
    have hB_sum : ∀ u : Fin N, ∑ v ∈ Finset.univ.erase u, dysonRate z₀ u v ≤ (r_gap ^ 2)⁻¹ := by
      intro u
      calc ∑ v ∈ Finset.univ.erase u, dysonRate z₀ u v
          ≤ ∑ v ∈ Finset.univ.erase u, ((N : ℝ) * r_gap ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
            rw [dysonRate_of_ne z₀ huv]
            have huv_gap : r_gap ≤ |z₀ u - z₀ v| := by
              rcases lt_or_gt_of_ne huv with hlt | hgt
              · rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hrg (hgap0 u v hlt))]
                exact hgap0 u v hlt
              · rw [abs_of_pos (lt_of_lt_of_le hrg (hgap0 v u hgt))]; exact hgap0 v u hgt
            exact inv_anti₀ (mul_pos hN_pos (sq_pos_of_pos hrg))
              (mul_le_mul_of_nonneg_left
                (by rw [← sq_abs (z₀ u - z₀ v)]; exact pow_le_pow_left₀ hrg.le huv_gap 2)
                hN_pos.le)
        _ ≤ ∑ _v : Fin N, ((N : ℝ) * r_gap ^ 2)⁻¹ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = (r_gap ^ 2)⁻¹ := by simp; field_simp [hN_pos.ne']
    have htay := dysonStepMat_sub_one_sub_smul_le (dysonRate_nonneg z₀) hh_pos.le
      (by positivity : 0 ≤ (r_gap ^ 2)⁻¹) zero_le_one hB_sum
      (f := Pi.single q (1 : ℝ)) (fun v ↦ by
        simp only [Pi.single_apply]; split_ifs <;> norm_num) p
    have he1 : (dysonStepMat h_sub (dysonRate z₀) *ᵥ Pi.single q (1 : ℝ)) p = E₀ p q := by
      simp [E₀, Matrix.mulVec, dotProduct, Pi.single_apply]
    have he2 : (Pi.single q (1 : ℝ) : Fin N → ℝ) p = 0 := by simp [hpq.symm]
    have he3 : (dysonGenerator (dysonRate z₀) *ᵥ Pi.single q (1 : ℝ)) p = dysonRate z₀ p q := by
      rw [dysonGenerator_mulVec]; simp [Pi.single_apply, hpq.symm]
    rw [he1, he2, he3, sub_zero] at htay
    refine htay.trans_eq ?_
    field_simp [hrg.ne']
  -- Combine all four pieces cleanly.
  have hsplit : Q p q - E₀ p q - D_pq =
      (Q p q - (δ / (1 - δ)) * ‖H q p‖ ^ 2 / (z p - z q) ^ 2) +
      (δ / (1 - δ) - h_sub) * dysonRate z p q +
      h_sub * (dysonRate z p q - dysonRate z₀ p q) -
      (E₀ p q - h_sub * dysonRate z₀ p q) := by
    have hrate_eq : dysonRate z p q = ((N : ℝ) * (z p - z q) ^ 2)⁻¹ := by
      rw [dysonRate_of_ne z (Ne.symm hpq)]
    dsimp only [D_pq]; rw [hrate_eq, mul_inv]; ring
  rw [hsplit]
  have htri : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    calc |a + b + c - d| ≤ |a + b + c| + |d| := abs_sub _ _
      _ ≤ |a + b| + |c| + |d| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |a| + |b| + |c| + |d| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
  exact (htri _ _ _ _).trans (by linarith only [h1_term, h2_term, h3_term, h4_term])

/-- Noncollision event at step `k` with gap `r_gap` for `dysonChain`. -/
private def blockGapSet {N J B : ℕ} (δ_micro r_gap : ℝ) (x₀ : Fin N → ℝ) (k : ℕ) :
    Set (Fin (J * B) → Fin N × Fin N → ℝ) :=
  {g | ∀ p q : Fin N, p < q →
    r_gap ≤ dysonChain δ_micro (extendNoise g) x₀ k q -
      dysonChain δ_micro (extendNoise g) x₀ k p}

/-- Predictable martingale coefficient for step `m` inside macro-block `j`. -/
private noncomputable def blockMartCoeff {N J B : ℕ} (δ_micro h_sub r_gap : ℝ) (x₀ : Fin N → ℝ)
    (j : Fin J) (a b p q : Fin N) (m : Fin B)
    (g : Fin (J * B) → Fin N × Fin N → ℝ) : ℝ :=
  Set.indicator (blockGapSet (J := J) (B := B) δ_micro r_gap x₀ (j.val * B + m.val))
    (fun g' ↦
      let z₀ := dysonChain δ_micro (extendNoise g') x₀ (j.val * B)
      let zm := dysonChain δ_micro (extendNoise g') x₀ (j.val * B + m.val)
      let E₀ := dysonStepMat h_sub (dysonRate z₀)
      let Qm := dysonTangentProp δ_micro (extendNoise g') x₀ (j.val * B) (j.val * B + m.val)
      (E₀ ^ (B - 1 - m.val)) a p * (δ_micro / (1 - δ_micro)) / (zm p - zm q) ^ 2 *
        (Qm q b - Qm p b)) g

/-- Block-level off-diagonal martingale sum `M_term j a b p q g`. -/
private noncomputable def blockMartTerm {N J B : ℕ} (δ_micro h_sub r_gap : ℝ) (x₀ : Fin N → ℝ)
    (j : Fin J) (a b p q : Fin N) (g : Fin (J * B) → Fin N × Fin N → ℝ) : ℝ :=
  ∑ m : Fin B, blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m g *
    (‖gaussianEnsemble 2 N (g ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩) q p‖ ^ 2 -
      (N : ℝ)⁻¹)

private lemma measurableSet_blockGapSet {N J B : ℕ} (δ_micro r_gap : ℝ) (x₀ : Fin N → ℝ) (k : ℕ) :
    MeasurableSet (blockGapSet (J := J) (B := B) δ_micro r_gap x₀ k) := by
  have heq : blockGapSet (J := J) (B := B) δ_micro r_gap x₀ k =
      ⋂ p : Fin N, ⋂ q : Fin N, ⋂ (_ : p < q),
        {g : Fin (J * B) → Fin N × Fin N → ℝ |
          r_gap ≤ dysonChain δ_micro (extendNoise g) x₀ k q -
            dysonChain δ_micro (extendNoise g) x₀ k p} := by
    ext g; simp [blockGapSet]
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun q ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const
      (((measurable_pi_apply q).comp (measurable_dysonChain (J * B) δ_micro x₀ k)).sub
        ((measurable_pi_apply p).comp (measurable_dysonChain (J * B) δ_micro x₀ k)))

private lemma blockGapSet_adapt {N J B : ℕ} (δ_micro r_gap : ℝ) (x₀ : Fin N → ℝ) (k : ℕ)
    (g₁ g₂ : Fin (J * B) → Fin N × Fin N → ℝ)
    (h12 : ∀ r : Fin (J * B), r.val < k → g₁ r = g₂ r) :
    g₁ ∈ blockGapSet (J := J) (B := B) δ_micro r_gap x₀ k ↔
      g₂ ∈ blockGapSet (J := J) (B := B) δ_micro r_gap x₀ k := by
  have hdc : dysonChain δ_micro (extendNoise g₁) x₀ k =
      dysonChain δ_micro (extendNoise g₂) x₀ k := by
    refine dysonChain_congr_lt δ_micro x₀ k fun r hr ↦ ?_
    by_cases hlt : r < J * B
    · rw [extendNoise_of_lt _ hlt, extendNoise_of_lt _ hlt]; exact h12 ⟨r, hlt⟩ hr
    · rw [extendNoise_of_ge _ (not_lt.mp hlt), extendNoise_of_ge _ (not_lt.mp hlt)]
  simp only [blockGapSet, Set.mem_ofPred_eq, hdc]

private lemma measurable_blockMartCoeff {N J B : ℕ} {δ_micro h_sub r_gap : ℝ}
    (hhsub_pos : 0 < h_sub) (x₀ : Fin N → ℝ) (j : Fin J) (a b p q : Fin N) (m : Fin B) :
    Measurable (blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m) := by
  refine Measurable.indicator ?_ (measurableSet_blockGapSet _ _ _ _)
  have hE_meas : Measurable (fun g : Fin (J * B) → Fin N × Fin N → ℝ ↦
      (dysonStepMat h_sub (dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j.val * B))) ^
        (B - 1 - m.val)) a p) := by
    have hpow_eq : ∀ g : Fin (J * B) → Fin N × Fin N → ℝ,
        (dysonStepMat h_sub (dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j.val * B))) ^
          (B - 1 - m.val)) a p =
        dysonStepMat (((B - 1 - m.val : ℕ) : ℝ) * h_sub)
          (dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j.val * B))) a p := fun g ↦ by
      rw [dysonStepMat_pow_eq]
    simp_rw [hpow_eq]
    exact measurable_dysonStepMat_of_nonneg (by positivity)
      (fun g ↦ dysonRate_nonneg _)
      (fun u v ↦ measurable_dysonRate (measurable_dysonChain (J * B) δ_micro x₀ _) u v) a p
  have hzm_meas : Measurable (fun g : Fin (J * B) → Fin N × Fin N → ℝ ↦
      (dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p -
       dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) q) ^ 2) :=
    (((measurable_pi_apply p).comp (measurable_dysonChain (J * B) δ_micro x₀ _)).sub
      ((measurable_pi_apply q).comp (measurable_dysonChain (J * B) δ_micro x₀ _))).pow_const 2
  have hQ_meas : Measurable (fun g : Fin (J * B) → Fin N × Fin N → ℝ ↦
      dysonTangentProp δ_micro (extendNoise g) x₀ (j.val * B) (j.val * B + m.val) q b -
      dysonTangentProp δ_micro (extendNoise g) x₀ (j.val * B) (j.val * B + m.val) p b) :=
    (measurable_dysonTangentProp δ_micro x₀ _ _ q b).sub
      (measurable_dysonTangentProp δ_micro x₀ _ _ p b)
  exact ((hE_meas.mul measurable_const).div hzm_meas).mul hQ_meas

private lemma abs_blockMartCoeff_le {N J B : ℕ} {δ_micro h_sub r_gap : ℝ}
    (hδ_pos : 0 < δ_micro) (hδ_half : δ_micro ≤ 1 / 2)
    (hhsub_pos : 0 < h_sub) (hratio_le : δ_micro / (1 - δ_micro) ≤ 2 * h_sub)
    (hr_gap : 0 < r_gap) (x₀ : Fin N → ℝ)
    (j : Fin J) (a b p q : Fin N) (hqp : q ≠ p) (m : Fin B)
    (g : Fin (J * B) → Fin N × Fin N → ℝ) :
    |blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m g| ≤ 2 * h_sub / r_gap ^ 2 := by
  dsimp only [blockMartCoeff]
  by_cases hg : g ∈ blockGapSet (J := J) (B := B) δ_micro r_gap x₀ (j.val * B + m.val)
  · rw [Set.indicator_of_mem hg]
    set z₀ := dysonChain δ_micro (extendNoise g) x₀ (j.val * B)
    set zm := dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val)
    set Qm := dysonTangentProp δ_micro (extendNoise g) x₀ (j.val * B) (j.val * B + m.val)
    have hE_nn : 0 ≤ (dysonStepMat h_sub (dysonRate z₀) ^ (B - 1 - m.val)) a p := by
      rw [dysonStepMat_pow_eq]
      exact dysonStepMat_nonneg (by positivity) (dysonRate_nonneg z₀) a p
    have hE_le1 : (dysonStepMat h_sub (dysonRate z₀) ^ (B - 1 - m.val)) a p ≤ 1 := by
      rw [dysonStepMat_pow_eq]
      calc dysonStepMat (((B - 1 - m.val : ℕ) : ℝ) * h_sub) (dysonRate z₀) a p
          ≤ ∑ c : Fin N, dysonStepMat (((B - 1 - m.val : ℕ) : ℝ) * h_sub)
              (dysonRate z₀) a c :=
            Finset.single_le_sum (fun c _ ↦ dysonStepMat_nonneg (by positivity)
              (dysonRate_nonneg z₀) a c) (Finset.mem_univ p)
        _ = 1 := dysonStepMat_row_sum _ _ a
    have hQ_le1 : |Qm q b - Qm p b| ≤ 1 := by
      have h1 := dysonTangentProp_nonneg δ_micro (extendNoise g) x₀ (j.val * B)
        (j.val * B + m.val) q b
      have h2 := dysonTangentProp_nonneg δ_micro (extendNoise g) x₀ (j.val * B)
        (j.val * B + m.val) p b
      have h3 : Qm q b ≤ 1 :=
        (Finset.single_le_sum (fun c _ ↦ dysonTangentProp_nonneg _ _ _ _ _ q c)
          (Finset.mem_univ b)).trans_eq (dysonTangentProp_row_sum _ _ _ _ _ q)
      have h4 : Qm p b ≤ 1 :=
        (Finset.single_le_sum (fun c _ ↦ dysonTangentProp_nonneg _ _ _ _ _ p c)
          (Finset.mem_univ b)).trans_eq (dysonTangentProp_row_sum _ _ _ _ _ p)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hgap_pq : r_gap ^ 2 ≤ (zm p - zm q) ^ 2 := by
      rw [← sq_abs (zm p - zm q)]
      refine pow_le_pow_left₀ hr_gap.le ?_ 2
      rcases lt_or_gt_of_ne hqp with hlt | hgt
      · rw [abs_of_pos (lt_of_lt_of_le hr_gap (hg q p hlt))]; exact hg q p hlt
      · rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hr_gap (hg p q hgt))]; exact hg p q hgt
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hE_nn,
      abs_of_nonneg (div_nonneg hδ_pos.le (by linarith)), abs_of_nonneg (sq_nonneg _)]
    calc (dysonStepMat h_sub (dysonRate z₀) ^ (B - 1 - m.val)) a p *
          (δ_micro / (1 - δ_micro)) / (zm p - zm q) ^ 2 * |Qm q b - Qm p b|
        ≤ 1 * (2 * h_sub) / r_gap ^ 2 * 1 :=
          mul_le_mul (div_le_div₀ (by positivity)
            (mul_le_mul hE_le1 hratio_le (div_nonneg hδ_pos.le (by linarith only [hδ_half]))
              zero_le_one)
            (sq_pos_of_pos hr_gap) hgap_pq) hQ_le1 (abs_nonneg _) (by positivity)
      _ = 2 * h_sub / r_gap ^ 2 := by ring
  · rw [Set.indicator_of_notMem hg, abs_zero]; positivity

private lemma dysonStepMatChain_congr_step {N : ℕ} (δ : ℝ) (g₁ g₂ : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k : ℕ)
    (hz : dysonChain δ g₁ x₀ k = dysonChain δ g₂ x₀ k) (hg : g₁ k = g₂ k) :
    dysonStepMatChain δ g₁ x₀ k = dysonStepMatChain δ g₂ x₀ k := by
  have haux : ∀ {x₁ x₂ : Fin N → ℝ} {γ₁ γ₂ : Fin N × Fin N → ℝ},
      x₁ = x₂ → γ₁ = γ₂ →
      Matrix.of (dysonStepKernel (matrixOUMix δ (diagReal x₁) γ₁)
        (isHermitian_matrixOUMix δ (isHermitian_diagReal x₁) γ₁)) =
      Matrix.of (dysonStepKernel (matrixOUMix δ (diagReal x₂) γ₂)
        (isHermitian_matrixOUMix δ (isHermitian_diagReal x₂) γ₂)) := by
    rintro _ _ _ _ rfl rfl; rfl
  ext u v
  rw [dysonStepMatChain_eq, dysonStepMatChain_eq]
  exact congrFun (congrFun (haux hz hg) u) v

private lemma dysonTangentProp_congr_block {N J B : ℕ} (δ_micro : ℝ)
    (x₀ : Fin N → ℝ) (j : Fin J) (m : Fin B)
    (g₁ g₂ : Fin (J * B) → Fin N × Fin N → ℝ)
    (h12 : ∀ r : Fin (J * B), r.val < j.val * B + m.val → g₁ r = g₂ r) :
    dysonTangentProp δ_micro (extendNoise g₁) x₀ (j.val * B) (j.val * B + m.val) =
      dysonTangentProp δ_micro (extendNoise g₂) x₀ (j.val * B) (j.val * B + m.val) := by
  have hcongr_k : ∀ k ≤ j.val * B + m.val,
      dysonChain δ_micro (extendNoise g₁) x₀ k =
        dysonChain δ_micro (extendNoise g₂) x₀ k := fun k hk ↦ by
    refine dysonChain_congr_lt δ_micro x₀ k fun r hr ↦ ?_
    have hr_lt : r < J * B := by nlinarith [j.isLt, m.isLt]
    rw [extendNoise_of_lt _ hr_lt, extendNoise_of_lt _ hr_lt]
    exact h12 ⟨r, hr_lt⟩ (lt_of_lt_of_le hr hk)
  have hstep : ∀ s ≤ m.val,
      dysonTangentProp δ_micro (extendNoise g₁) x₀ (j.val * B) (j.val * B + s) =
      dysonTangentProp δ_micro (extendNoise g₂) x₀ (j.val * B) (j.val * B + s) := by
    intro s; induction s with
    | zero =>
      intro _
      simp only [Nat.add_zero, dysonTangentProp_self]
    | succ r ih =>
      intro hr_le
      have hle : j.val * B ≤ j.val * B + r := Nat.le_add_right _ _
      rw [← Nat.add_assoc, dysonTangentProp_succ_right δ_micro _ x₀ hle,
        dysonTangentProp_succ_right δ_micro _ x₀ hle]
      have hr_lt : j.val * B + r < J * B := by nlinarith [j.isLt, m.isLt]
      have hgr : extendNoise g₁ (j.val * B + r) = extendNoise g₂ (j.val * B + r) := by
        rw [extendNoise_of_lt _ hr_lt, extendNoise_of_lt _ hr_lt]
        exact h12 ⟨j.val * B + r, hr_lt⟩
          (by change j.val * B + r < j.val * B + m.val; omega)
      exact congrArg₂ (· * ·)
        (dysonStepMatChain_congr_step δ_micro _ _ x₀ (j.val * B + r)
          (hcongr_k (j.val * B + r) (by omega)) hgr)
        (ih (Nat.le_of_succ_le hr_le))
  exact hstep m.val le_rfl

private lemma blockMartCoeff_adapt {N J B : ℕ} (δ_micro h_sub r_gap : ℝ)
    (x₀ : Fin N → ℝ) (j : Fin J) (a b p q : Fin N) (m : Fin B)
    (g₁ g₂ : Fin (J * B) → Fin N × Fin N → ℝ)
    (h12 : ∀ r : Fin (J * B), r.val < j.val * B + m.val → g₁ r = g₂ r) :
    blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m g₁ =
      blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m g₂ := by
  have hge := blockGapSet_adapt δ_micro r_gap x₀ (j.val * B + m.val) g₁ g₂ h12
  have hcongr_k : ∀ k ≤ j.val * B + m.val,
      dysonChain δ_micro (extendNoise g₁) x₀ k =
        dysonChain δ_micro (extendNoise g₂) x₀ k := fun k hk ↦ by
    refine dysonChain_congr_lt δ_micro x₀ k fun r hr ↦ ?_
    have hr_lt : r < J * B := by nlinarith [j.isLt, m.isLt]
    rw [extendNoise_of_lt _ hr_lt, extendNoise_of_lt _ hr_lt]
    exact h12 ⟨r, hr_lt⟩ (lt_of_lt_of_le hr hk)
  have hQ_eq := dysonTangentProp_congr_block δ_micro x₀ j m g₁ g₂ h12
  have hfun_eq : ∀ {z₀₁ z₀₂ zm₁ zm₂ : Fin N → ℝ} {Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ},
      z₀₁ = z₀₂ → zm₁ = zm₂ → Q₁ = Q₂ →
      (dysonStepMat h_sub (dysonRate z₀₁) ^ (B - 1 - m.val)) a p *
        (δ_micro / (1 - δ_micro)) / (zm₁ p - zm₁ q) ^ 2 * (Q₁ q b - Q₁ p b) =
      (dysonStepMat h_sub (dysonRate z₀₂) ^ (B - 1 - m.val)) a p *
        (δ_micro / (1 - δ_micro)) / (zm₂ p - zm₂ q) ^ 2 * (Q₂ q b - Q₂ p b) := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  dsimp only [blockMartCoeff]
  by_cases hg : g₁ ∈ blockGapSet (J := J) (B := B) δ_micro r_gap x₀ (j.val * B + m.val)
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hge.mp hg)]
    exact hfun_eq (hcongr_k (j.val * B) (Nat.le_add_right _ _))
      (hcongr_k (j.val * B + m.val) le_rfl) hQ_eq
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt hge.mpr hg)]

/-- Measurability, uniform bound, and adaptedness of `blockMartCoeff`. -/
private lemma blockMartCoeff_spec {N J B : ℕ} {δ_micro h_sub r_gap : ℝ}
    (hδ_pos : 0 < δ_micro) (hδ_half : δ_micro ≤ 1 / 2)
    (hhsub_pos : 0 < h_sub) (hratio_le : δ_micro / (1 - δ_micro) ≤ 2 * h_sub)
    (hr_gap : 0 < r_gap) (x₀ : Fin N → ℝ)
    (j : Fin J) (a b p q : Fin N) (hqp : q ≠ p) (m : Fin B) :
    Measurable (blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m) ∧
    (∀ g, |blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m g| ≤ 2 * h_sub / r_gap ^ 2) ∧
    (∀ g₁ g₂, (∀ r : Fin (J * B), r.val < j.val * B + m.val → g₁ r = g₂ r) →
      blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m g₁ =
        blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m g₂) :=
  ⟨measurable_blockMartCoeff hhsub_pos x₀ j a b p q m,
    abs_blockMartCoeff_le hδ_pos hδ_half hhsub_pos hratio_le hr_gap x₀ j a b p q hqp m,
    blockMartCoeff_adapt δ_micro h_sub r_gap x₀ j a b p q m⟩

/-- Integrability and `L¹` bound for each block-level martingale term `blockMartTerm`. -/
private lemma blockMartTerm_integrable_and_l1_le {N J B : ℕ} (hN : 1 ≤ N) (hB1 : 1 ≤ B)
    {δ_micro h r_gap : ℝ} (hδ_pos : 0 < δ_micro) (hδ_half : δ_micro ≤ 1 / 2)
    (hh_pos : 0 < h) (hratio_le : δ_micro / (1 - δ_micro) ≤ 2 * (h / (B : ℝ)))
    (hr_gap : 0 < r_gap) (x₀ : Fin N → ℝ)
    (j : Fin J) (a b p q : Fin N) (hqp : q ≠ p) :
    let h_sub : ℝ := h / (B : ℝ)
    let R_G : ℝ := (B : ℝ) ^ ((1 : ℝ) / 8)
    Integrable (fun g ↦ |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|)
      (dysonChainMeasure N (J * B)) ∧
    ∫ g, |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g| ∂dysonChainMeasure N (J * B) ≤
      (2 * h / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹ := by
  intro h_sub R_G
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
  have hB_ge1 : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr hB1
  have hhsub_pos : 0 < h_sub := div_pos hh_pos hB_pos
  have hRG_pos : 0 < R_G := Real.rpow_pos_of_pos hB_pos _
  have hspec := fun m : Fin B ↦ blockMartCoeff_spec hδ_pos hδ_half hhsub_pos hratio_le hr_gap x₀
    j a b p q hqp m
  have hψ_lp := memLp_norm_sq_gaussianEnsemble_two_sub hqp
  refine ⟨?_, ?_⟩
  · have hlp : MemLp (blockMartTerm δ_micro h_sub r_gap x₀ j a b p q) 2
        (dysonChainMeasure N (J * B)) := by
      refine memLp_finsetSum Finset.univ fun m _ ↦ ?_
      have hmp := measurePreserving_eval (fun _ : Fin (J * B) ↦ gaussianMatrixMeasure N)
        ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩
      have hψc := hψ_lp.comp_measurePreserving hmp
      refine (hψc.const_mul (2 * h_sub / r_gap ^ 2)).mono
        ((hspec m).1.aestronglyMeasurable.mul hψc.aestronglyMeasurable) (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * h_sub / r_gap ^ 2)]
      exact mul_le_mul_of_nonneg_right ((hspec m).2.1 g) (abs_nonneg _)
    exact (hlp.integrable one_le_two).abs
  · have hψ_zero : ∫ x, (‖gaussianEnsemble 2 N x q p‖ ^ 2 - (N : ℝ)⁻¹)
        ∂gaussianMatrixMeasure N = 0 := by
      have hi1 : Integrable (fun x ↦ ‖gaussianEnsemble 2 N x q p‖ ^ 2)
          (gaussianMatrixMeasure N) :=
        ((hψ_lp.integrable one_le_two).add (integrable_const ((N : ℝ)⁻¹))).congr
          (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
      rw [integral_sub hi1 (integrable_const _),
        integral_norm_sq_gaussianEnsemble_two_ne hN hqp, integral_const, probReal_univ,
        one_smul, sub_self]
    have hψ_sq := integral_sq_norm_sq_gaussianEnsemble_two_sub_le hN hqp
    have hcs := integral_abs_adapted_sum_le (k₀ := j.val * B) (L := B) (by nlinarith [j.isLt])
      (blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q) (by positivity) (by positivity)
      (fun m ↦ (hspec m).1) (fun m g ↦ (hspec m).2.1 g) (fun m g₁ g₂ h12 ↦ (hspec m).2.2 g₁ g₂ h12)
      hψ_lp hψ_zero hψ_sq
    refine hcs.trans ?_
    have heq_sq : (B : ℝ) * (2 * h_sub / r_gap ^ 2) ^ 2 * (2 / (N : ℝ) ^ 2) =
        ((2 * h / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * (Real.sqrt (B : ℝ))⁻¹) ^ 2 := by
      dsimp only [h_sub]
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hB_pos.le, Real.sq_sqrt (by positivity)]
      field_simp [hB_pos.ne', hr_gap.ne', hN_pos.ne']
    rw [heq_sq, Real.sqrt_sq (by positivity)]
    have hinv_le : (Real.sqrt (B : ℝ))⁻¹ ≤ R_G⁻¹ := by
      refine inv_anti₀ hRG_pos ?_
      dsimp only [R_G]; rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hB_ge1 (by norm_num)
    exact mul_le_mul_of_nonneg_left hinv_le (by positivity)

/-- Pointwise telescoping & remainder bound on the good event `Good \ (Bad_win ∪ Bad_H)`. -/
private lemma block_telescoping_pointwise_le {N J B : ℕ} (hN : 1 ≤ N) (hJ1 : 1 ≤ J) (hB1 : 1 ≤ B)
    {h_tot r_gap r_win : ℝ} (hhtot_pos : 0 < h_tot) (hr_gap : 0 < r_gap) (hrw_pos : 0 < r_win)
    (hh_half : h_tot / (J : ℝ) ≤ 1 / 2)
    (hsmall_RG : Real.sqrt (1 - Real.exp (-(h_tot / (J : ℝ) / (B : ℝ)))) *
        (B : ℝ) ^ ((1 : ℝ) / 8) ≤
      Real.sqrt (1 - (1 - Real.exp (-(h_tot / (J : ℝ) / (B : ℝ))))) * r_gap / 8)
    (x₀ : Fin N → ℝ) (g : Fin (J * B) → Fin N × Fin N → ℝ)
    (hg_good : ∀ k ≤ J * B, ∀ p q : Fin N, p < q →
      r_gap ≤ dysonChain (1 - Real.exp (-(h_tot / (J : ℝ) / (B : ℝ)))) (extendNoise g) x₀ k q -
        dysonChain (1 - Real.exp (-(h_tot / (J : ℝ) / (B : ℝ)))) (extendNoise g) x₀ k p)
    (hnb_win : ∀ j < J, ∀ m ≤ B, ∀ p : Fin N,
      |dysonChain (1 - Real.exp (-(h_tot / (J : ℝ) / (B : ℝ)))) (extendNoise g) x₀ (j * B + m) p -
        dysonChain (1 - Real.exp (-(h_tot / (J : ℝ) / (B : ℝ)))) (extendNoise g) x₀ (j * B) p| ≤
        r_win)
    (hnb_H : ∀ k : Fin (J * B), ‖gaussianEnsemble 2 N (g k)‖ ≤ (B : ℝ) ^ ((1 : ℝ) / 8)) :
    let h : ℝ := h_tot / (J : ℝ)
    let h_sub : ℝ := h / (B : ℝ)
    let δ_micro : ℝ := 1 - Real.exp (-h_sub)
    let R_G : ℝ := (B : ℝ) ^ ((1 : ℝ) / 8)
    ∑ a : Fin N, ∑ b : Fin N,
      |dysonTangentProp δ_micro (extendNoise g) x₀ 0 (J * B) a b -
       dysonProp (fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j * B)))
         h 0 J a b| ≤
      (∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
        |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
      2 * (N : ℝ) ^ 2 * h_tot *
        (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹ + h / r_gap ^ 2 * R_G⁻¹ +
         8 * r_win / r_gap ^ 3 + 4 * h / r_gap ^ 4 * R_G⁻¹) := by
  intro h h_sub δ_micro R_G
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
  have hB_ge1 : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr hB1
  have hh_pos : 0 < h := div_pos hhtot_pos hJ_pos
  have hhsub_pos : 0 < h_sub := div_pos hh_pos hB_pos
  have hhsub_half : h_sub ≤ 1 / 2 := (div_le_self hh_pos.le hB_ge1).trans hh_half
  have hδ_pos : 0 < δ_micro := by
    dsimp only [δ_micro]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hhsub_pos)]
  have hδ_le_hsub : δ_micro ≤ h_sub := by
    dsimp only [δ_micro]; linarith [Real.add_one_le_exp (-h_sub)]
  have hδ_half : δ_micro ≤ 1 / 2 := hδ_le_hsub.trans hhsub_half
  have hRG_pos : 0 < R_G := Real.rpow_pos_of_pos hB_pos _
  rw [dysonTangentProp_mul_eq_matProd, dysonProp_eq_matProd]
  have htele := stochastic_prod_sub_le
    (fun j ↦ dysonTangentProp δ_micro (extendNoise g) x₀ (j * B) ((j + 1) * B))
    (fun j ↦ dysonStepMat h (dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j * B))))
    (fun j a b ↦ dysonTangentProp_nonneg _ _ _ _ _ a b)
    (fun j a ↦ dysonTangentProp_row_sum _ _ _ _ _ a)
    (fun j a b ↦ dysonStepMat_nonneg hh_pos.le (dysonRate_nonneg _) a b)
    (fun j b ↦ dysonStepMat_col_sum h (dysonRate_symm _) b) J
  refine htele.trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  have hblk_le : ∀ j : Fin J,
      ∑ a : Fin N, ∑ b : Fin N,
        |dysonTangentProp δ_micro (extendNoise g) x₀ (j.val * B) ((j.val + 1) * B) a b -
         dysonStepMat h (dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j.val * B))) a b| ≤
      (∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
        |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
      2 * (N : ℝ) ^ 2 * h *
        (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹ + h / r_gap ^ 2 * R_G⁻¹ +
         8 * r_win / r_gap ^ 3 + 4 * h / r_gap ^ 4 * R_G⁻¹) := by
    intro j
    set z₀ := dysonChain δ_micro (extendNoise g) x₀ (j.val * B)
    set E₀ := dysonStepMat h_sub (dysonRate z₀)
    have hE₀_pow : E₀ ^ B = dysonStepMat h (dysonRate z₀) := by
      dsimp only [E₀]; rw [dysonStepMat_pow_eq]; congr 1
      dsimp only [h_sub]; exact mul_div_cancel₀ h hB_pos.ne'
    have hblk_eq : dysonTangentProp δ_micro (extendNoise g) x₀ (j.val * B) ((j.val + 1) * B) =
        matProd (fun m ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + m)) B := by
      have : (j.val + 1) * B = j.val * B + B := by ring
      rw [this, dysonTangentProp_block_eq_matProd]
    rw [hblk_eq, ← hE₀_pow]
    have hmat_tele := matProd_sub_pow_eq
      (fun m ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + m)) E₀ B
    let D_mat : Fin B → Matrix (Fin N) (Fin N) ℝ := fun m ↦ Matrix.of fun p q ↦
      if q = p then
        -∑ r ∈ Finset.univ.erase p,
          (δ_micro / (1 - δ_micro)) *
            (‖gaussianEnsemble 2 N
              (g ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩) r p‖ ^ 2 - (N : ℝ)⁻¹) /
            (dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p -
             dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) r) ^ 2
      else
        (δ_micro / (1 - δ_micro)) *
          (‖gaussianEnsemble 2 N (g ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩) q p‖ ^ 2 -
            (N : ℝ)⁻¹) /
          (dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p -
           dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) q) ^ 2
    let R_mat : Fin B → Matrix (Fin N) (Fin N) ℝ := fun m ↦
      dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) - E₀ - D_mat m
    have hsplit_ab : ∀ a b : Fin N,
        (matProd (fun m ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + m)) B -
          E₀ ^ B) a b =
        (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
          blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g) +
        ∑ m : Fin B,
          (E₀ ^ (B - 1 - m.val) * R_mat m *
            matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
              m.val) a b := fun a b ↦ by
      rw [hmat_tele, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range]
      have hstep_m : ∀ m : Fin B,
          (E₀ ^ (B - 1 - m.val) *
            (dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) - E₀) *
            matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
              m.val) a b =
          (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
            blockMartCoeff δ_micro h_sub r_gap x₀ j a b p q m g *
            (‖gaussianEnsemble 2 N (g ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩)
              q p‖ ^ 2 - (N : ℝ)⁻¹)) +
          (E₀ ^ (B - 1 - m.val) * R_mat m *
            matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
              m.val) a b := fun m ↦ by
        have hQR : dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) - E₀ =
            D_mat m + R_mat m := by dsimp only [R_mat]; abel
        rw [hQR, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        congr 1
        set Qm := matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
          m.val
        have hQm_eq : Qm = dysonTangentProp δ_micro (extendNoise g) x₀ (j.val * B)
            (j.val * B + m.val) := (dysonTangentProp_block_eq_matProd _ _ _ _ _).symm
        have hgap_m : g ∈ blockGapSet (J := J) (B := B) δ_micro r_gap x₀ (j.val * B + m.val) :=
          hg_good (j.val * B + m.val) (by nlinarith [j.isLt, m.isLt])
        have hLHS : (E₀ ^ (B - 1 - m.val) * D_mat m * Qm) a b =
            ∑ p : Fin N, (E₀ ^ (B - 1 - m.val)) a p *
              ∑ q : Fin N, D_mat m p q * Qm q b := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hLHS]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
        have hdiag_D : D_mat m p p = -∑ q ∈ Finset.univ.erase p, D_mat m p q := by
          simp only [D_mat, Matrix.of_apply, ite_true]
          congr 1
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          simp only [Finset.ne_of_mem_erase hq, ↓reduceIte]
        rw [hdiag_D, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp : q ≠ p := Finset.ne_of_mem_erase hq
        simp only [D_mat, Matrix.of_apply, hqp, ↓reduceIte, blockMartCoeff,
          Set.indicator_of_mem hgap_m, ← hQm_eq]
        ring
      simp_rw [hstep_m, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      rfl
    have hrem_m : ∀ m : Fin B,
        ∑ a : Fin N, ∑ b : Fin N,
          |(E₀ ^ (B - 1 - m.val) * R_mat m *
            matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
              m.val) a b| ≤
        2 * (N : ℝ) ^ 2 *
          (512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 +
           h_sub ^ 2 / r_gap ^ 2 + 8 * h_sub * r_win / r_gap ^ 3 +
           4 * h_sub ^ 2 / r_gap ^ 4) := fun m ↦ by
      have hA_nn : ∀ a p, 0 ≤ (E₀ ^ (B - 1 - m.val)) a p := fun a p ↦ by
        dsimp only [E₀]; rw [dysonStepMat_pow_eq]
        exact dysonStepMat_nonneg (by positivity) (dysonRate_nonneg z₀) a p
      have hA_col : ∀ p, ∑ a : Fin N, (E₀ ^ (B - 1 - m.val)) a p = 1 := fun p ↦ by
        dsimp only [E₀]; rw [dysonStepMat_pow_eq]
        exact dysonStepMat_col_sum _ (dysonRate_symm z₀) p
      have hC_nn : ∀ q b, 0 ≤ matProd
          (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r)) m.val q b := by
        intro q b; rw [← dysonTangentProp_block_eq_matProd]
        exact dysonTangentProp_nonneg _ _ _ _ _ q b
      have hC_row : ∀ q, ∑ b : Fin N, matProd
          (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r)) m.val q b = 1 := by
        intro q; rw [← dysonTangentProp_block_eq_matProd]
        exact dysonTangentProp_row_sum _ _ _ _ _ q
      refine (sum_abs_mul_mul_le hA_nn hA_col hC_nn hC_row).trans ?_
      have hrow_zero : ∀ p : Fin N, ∑ q : Fin N, R_mat m p q = 0 := fun p ↦ by
        simp only [R_mat, Matrix.sub_apply, Finset.sum_sub_distrib,
          dysonStepMatChain_row_sum, E₀, dysonStepMat_row_sum, sub_self, zero_sub, neg_eq_zero]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
        simp only [D_mat, Matrix.of_apply, ite_true]
        have hrest : ∑ q ∈ Finset.univ.erase p,
            (if q = p then
              -∑ r ∈ Finset.univ.erase p,
                (δ_micro / (1 - δ_micro)) *
                  (‖gaussianEnsemble 2 N (g ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩)
                    r p‖ ^ 2 - (N : ℝ)⁻¹) /
                  (dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p -
                   dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) r) ^ 2
            else
              (δ_micro / (1 - δ_micro)) *
                (‖gaussianEnsemble 2 N (g ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩)
                  q p‖ ^ 2 - (N : ℝ)⁻¹) /
                (dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p -
                 dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) q) ^ 2) =
            ∑ r ∈ Finset.univ.erase p,
              (δ_micro / (1 - δ_micro)) *
                (‖gaussianEnsemble 2 N (g ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩)
                  r p‖ ^ 2 - (N : ℝ)⁻¹) /
                (dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p -
                 dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) r) ^ 2 :=
          Finset.sum_congr rfl fun q hq ↦ by simp only [Finset.ne_of_mem_erase hq, ↓reduceIte]
        rw [hrest, neg_add_cancel]
      have hdiag_le : ∀ p : Fin N,
          ∑ q : Fin N, |R_mat m p q| ≤ 2 * ∑ q ∈ Finset.univ.erase p, |R_mat m p q| := fun p ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
        have hpp : R_mat m p p = -∑ q ∈ Finset.univ.erase p, R_mat m p q := by
          have hz := hrow_zero p
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)] at hz
          linarith
        have habs : |R_mat m p p| ≤ ∑ q ∈ Finset.univ.erase p, |R_mat m p q| := by
          rw [hpp, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
        linarith
      have hidx_lt : j.val * B + m.val < J * B := by nlinarith [j.isLt, m.isLt]
      have hH_le : ‖gaussianEnsemble 2 N (extendNoise g (j.val * B + m.val))‖ ≤ R_G := by
        rw [extendNoise_of_lt _ hidx_lt]; exact hnb_H ⟨j.val * B + m.val, hidx_lt⟩
      have hdisp_m : ∀ p : Fin N,
          |dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p - z₀ p| ≤ r_win :=
        fun p ↦ hnb_win j.val j.isLt m.val m.isLt.le p
      have hoff_le : ∀ (p q : Fin N), q ≠ p →
          |R_mat m p q| ≤
            512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 +
            h_sub ^ 2 / r_gap ^ 2 + 8 * h_sub * r_win / r_gap ^ 3 +
            4 * h_sub ^ 2 / r_gap ^ 4 := fun p q hqp ↦ by
        have h1 := single_step_offdiag_rem_le hN hδ_pos hδ_half hhsub_pos hhsub_half rfl
          hr_gap hrw_pos.le hRG_pos.le hsmall_RG
          (hg_good (j.val * B) (by nlinarith [j.isLt]))
          (hg_good (j.val * B + m.val) hidx_lt.le) hdisp_m hH_le hqp
        have heq_R : R_mat m p q =
            dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p q - E₀ p q -
            (δ_micro / (1 - δ_micro)) *
              (‖gaussianEnsemble 2 N (extendNoise g (j.val * B + m.val)) q p‖ ^ 2 - (N : ℝ)⁻¹) /
              (dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p -
               dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) q) ^ 2 := by
          simp only [R_mat, Matrix.sub_apply, D_mat, Matrix.of_apply, hqp, ↓reduceIte,
            extendNoise_of_lt _ hidx_lt]
        rw [heq_R, dysonStepMatChain_eq]; exact h1
      calc ∑ p : Fin N, ∑ q : Fin N, |R_mat m p q|
          ≤ ∑ p : Fin N, (2 * ∑ q ∈ Finset.univ.erase p, |R_mat m p q|) :=
            Finset.sum_le_sum fun p _ ↦ hdiag_le p
        _ ≤ ∑ _p : Fin N, (2 * ∑ _q : Fin N,
              (512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 +
               h_sub ^ 2 / r_gap ^ 2 + 8 * h_sub * r_win / r_gap ^ 3 +
               4 * h_sub ^ 2 / r_gap ^ 4)) := by
            refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (by norm_num)
            calc ∑ q ∈ Finset.univ.erase p, |R_mat m p q|
                ≤ ∑ q ∈ Finset.univ.erase p, _ :=
                  Finset.sum_le_sum fun q hq ↦ hoff_le p q (Finset.ne_of_mem_erase hq)
              _ ≤ ∑ _q : Fin N, _ :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = 2 * (N : ℝ) ^ 2 *
              (512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 +
               h_sub ^ 2 / r_gap ^ 2 + 8 * h_sub * r_win / r_gap ^ 3 +
               4 * h_sub ^ 2 / r_gap ^ 4) := by simp; ring
    have hB_scale : (B : ℝ) * (2 * (N : ℝ) ^ 2 *
          (512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 +
           h_sub ^ 2 / r_gap ^ 2 + 8 * h_sub * r_win / r_gap ^ 3 +
           4 * h_sub ^ 2 / r_gap ^ 4)) ≤
        2 * (N : ℝ) ^ 2 * h *
          (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹ + h / r_gap ^ 2 * R_G⁻¹ +
           8 * r_win / r_gap ^ 3 + 4 * h / r_gap ^ 4 * R_G⁻¹) := by
      have hBinv : (B : ℝ)⁻¹ ≤ R_G⁻¹ := by
        refine inv_anti₀ hRG_pos ?_
        dsimp only [R_G]
        calc (B : ℝ) ^ ((1 : ℝ) / 8) ≤ (B : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hB_ge1 (by norm_num)
          _ = B := Real.rpow_one _
      have hcub : (B : ℝ) * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) = h * Real.sqrt h * R_G⁻¹ := by
        dsimp only [h_sub, R_G]
        rw [Real.div_rpow hh_pos.le hB_pos.le, Real.sqrt_eq_rpow]
        have h1 : h ^ ((3 : ℝ) / 2) = h * h ^ ((1 : ℝ) / 2) := by
          conv_rhs => arg 1; rw [← Real.rpow_one h]
          rw [← Real.rpow_add hh_pos]; norm_num
        have h2 : (B : ℝ) * (((B : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ((B : ℝ) ^ ((1 : ℝ) / 8)) ^ 3) =
            ((B : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, ← Real.rpow_neg hB_pos.le,
            ← Real.rpow_neg hB_pos.le]
          conv_lhs => arg 1; rw [← Real.rpow_one (B : ℝ)]
          rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]; norm_num
        rw [h1]; calc (B : ℝ) * (h * h ^ ((1 : ℝ) / 2) / (B : ℝ) ^ ((3 : ℝ) / 2) *
              ((B : ℝ) ^ ((1 : ℝ) / 8)) ^ 3)
            = h * h ^ ((1 : ℝ) / 2) * ((B : ℝ) * (((B : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
                ((B : ℝ) ^ ((1 : ℝ) / 8)) ^ 3)) := by ring
          _ = h * h ^ ((1 : ℝ) / 2) * ((B : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by rw [h2]
      have hBh : (B : ℝ) * h_sub = h := mul_div_cancel₀ h hB_pos.ne'
      have hBh2 : (B : ℝ) * h_sub ^ 2 = h ^ 2 * (B : ℝ)⁻¹ := by
        dsimp only [h_sub]; field_simp [hB_pos.ne']
      have hterm1 : (B : ℝ) * (512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3) =
          h * (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹) := by
        calc _ = 512 * ((B : ℝ) * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3)) / r_gap ^ 3 := by ring
          _ = 512 * (h * Real.sqrt h * R_G⁻¹) / r_gap ^ 3 := by rw [hcub]
          _ = h * (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹) := by ring
      have hterm2 : (B : ℝ) * (h_sub ^ 2 / r_gap ^ 2) ≤ h * (h / r_gap ^ 2 * R_G⁻¹) := by
        calc _ = h * (h / r_gap ^ 2 * (B : ℝ)⁻¹) := by rw [← mul_div_assoc, hBh2]; ring
          _ ≤ h * (h / r_gap ^ 2 * R_G⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hBinv (by positivity)) hh_pos.le
      have hterm3 : (B : ℝ) * (8 * h_sub * r_win / r_gap ^ 3) = h * (8 * r_win / r_gap ^ 3) := by
        calc _ = ((B : ℝ) * h_sub) * (8 * r_win / r_gap ^ 3) := by ring
          _ = h * (8 * r_win / r_gap ^ 3) := by rw [hBh]
      have hterm4 : (B : ℝ) * (4 * h_sub ^ 2 / r_gap ^ 4) ≤ h * (4 * h / r_gap ^ 4 * R_G⁻¹) := by
        calc _ = h * (4 * h / r_gap ^ 4 * (B : ℝ)⁻¹) := by
              calc _ = 4 * ((B : ℝ) * h_sub ^ 2) / r_gap ^ 4 := by ring
                _ = 4 * (h ^ 2 * (B : ℝ)⁻¹) / r_gap ^ 4 := by rw [hBh2]
                _ = h * (4 * h / r_gap ^ 4 * (B : ℝ)⁻¹) := by ring
          _ ≤ h * (4 * h / r_gap ^ 4 * R_G⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hBinv (by positivity)) hh_pos.le
      have hsum_B : (B : ℝ) * (512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 +
            h_sub ^ 2 / r_gap ^ 2 + 8 * h_sub * r_win / r_gap ^ 3 + 4 * h_sub ^ 2 / r_gap ^ 4) ≤
          h * (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹ + h / r_gap ^ 2 * R_G⁻¹ +
            8 * r_win / r_gap ^ 3 + 4 * h / r_gap ^ 4 * R_G⁻¹) := by
        simp only [mul_add]; linarith only [hterm1, hterm2, hterm3, hterm4]
      calc (B : ℝ) * (2 * (N : ℝ) ^ 2 * _) = (2 * (N : ℝ) ^ 2) * ((B : ℝ) * _) := by ring
        _ ≤ (2 * (N : ℝ) ^ 2) * (h * _) := mul_le_mul_of_nonneg_left hsum_B (by positivity)
        _ = 2 * (N : ℝ) ^ 2 * h * _ := by ring
    calc ∑ a : Fin N, ∑ b : Fin N,
          |(matProd (fun m ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + m)) B -
            E₀ ^ B) a b|
        ≤ ∑ a : Fin N, ∑ b : Fin N,
            ((∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
                |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
             ∑ m : Fin B, |(E₀ ^ (B - 1 - m.val) * R_mat m *
              matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
                m.val) a b|) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [hsplit_ab a b]
          refine (abs_add_le _ _).trans (add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _))
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = (∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
            |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
          ∑ m : Fin B, ∑ a : Fin N, ∑ b : Fin N,
            |(E₀ ^ (B - 1 - m.val) * R_mat m *
              matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
                m.val) a b| := by
          simp only [Finset.sum_add_distrib]
          congr 1
          calc ∑ a : Fin N, ∑ b : Fin N, ∑ m : Fin B,
                |(E₀ ^ (B - 1 - m.val) * R_mat m *
                  matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
                    m.val) a b|
              = ∑ a : Fin N, ∑ m : Fin B, ∑ b : Fin N,
                |(E₀ ^ (B - 1 - m.val) * R_mat m *
                  matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
                    m.val) a b| := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
            _ = ∑ m : Fin B, ∑ a : Fin N, ∑ b : Fin N,
                |(E₀ ^ (B - 1 - m.val) * R_mat m *
                  matProd (fun r ↦ dysonStepMatChain δ_micro (extendNoise g) x₀ (j.val * B + r))
                    m.val) a b| := Finset.sum_comm
      _ ≤ (∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
            |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
          ∑ _m : Fin B, (2 * (N : ℝ) ^ 2 *
            (512 * (h_sub ^ ((3 : ℝ) / 2) * R_G ^ 3) / r_gap ^ 3 +
             h_sub ^ 2 / r_gap ^ 2 + 8 * h_sub * r_win / r_gap ^ 3 +
             4 * h_sub ^ 2 / r_gap ^ 4)) :=
          add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ hrem_m m)
      _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact add_le_add le_rfl hB_scale
  calc ∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N,
        |dysonTangentProp δ_micro (extendNoise g) x₀ (j.val * B) ((j.val + 1) * B) a b -
         dysonStepMat h (dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j.val * B))) a b|
      ≤ ∑ j : Fin J, ((∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
          |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
          2 * (N : ℝ) ^ 2 * h *
            (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹ + h / r_gap ^ 2 * R_G⁻¹ +
             8 * r_win / r_gap ^ 3 + 4 * h / r_gap ^ 4 * R_G⁻¹)) :=
        Finset.sum_le_sum fun j _ ↦ hblk_le j
    _ = (∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
          |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
        2 * (N : ℝ) ^ 2 * h_tot *
          (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹ + h / r_gap ^ 2 * R_G⁻¹ +
           8 * r_win / r_gap ^ 3 + 4 * h / r_gap ^ 4 * R_G⁻¹) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        congr 1; dsimp only [h]; field_simp [hJ_pos.ne']

/-- **Two-scale block averaging theorem**: for fixed `(N, t₁, r_gap, η_err, M_bd)`, choosing the
macro-step count `J` sufficiently large and then the micro-block size `B` sufficiently large makes
the `L¹` discrepancy between the exact tangent propagator `dysonTangentProp` and the macro-step
Dyson semigroup `dysonProp` at most `η_err` on the noncollision event. -/
theorem two_scale_block_averaging {N : ℕ} (hN : 1 ≤ N)
    {t₁ r_gap η_err M_bd : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ ≤ 1 / 4)
    (hr_gap : 0 < r_gap) (hη : 0 < η_err) (hM : 0 ≤ M_bd) :
    ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
        let h : ℝ := -Real.log (1 - t₁) / (J : ℝ)
        let δ_micro : ℝ := 1 - Real.exp (-(h / (B : ℝ)))
        ∀ x₀ : Fin N → ℝ, Monotone x₀ → (∀ p : Fin N, |x₀ p| ≤ M_bd) →
          let Good : Set (Fin (J * B) → Fin N × Fin N → ℝ) :=
            {g | ∀ k ≤ J * B, ∀ p q : Fin N, p < q →
              r_gap ≤ dysonChain δ_micro (extendNoise g) x₀ k q -
                dysonChain δ_micro (extendNoise g) x₀ k p}
          ∫ g, (if g ∈ Good then
            ∑ a : Fin N, ∑ b : Fin N,
              |dysonTangentProp δ_micro (extendNoise g) x₀ 0 (J * B) a b -
               dysonProp (fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j * B)))
                 h 0 J a b|
            else 0) ∂dysonChainMeasure N (J * B) ≤ η_err := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hlog_ge, hlog_le⟩ := neg_log_one_sub_bounds ht₁0 ht₁1
  set h_tot : ℝ := -Real.log (1 - t₁)
  have hhtot_pos : 0 < h_tot := lt_of_lt_of_le ht₁0 hlog_ge
  have hhtot_half : h_tot ≤ 1 / 2 := by linarith
  set r_win : ℝ := η_err * r_gap ^ 3 / (96 * (N : ℝ) ^ 2 * h_tot)
  have hrw_pos : 0 < r_win := by positivity
  have hR_tend : Tendsto (fun R : ℝ ↦
      2 * (N : ℝ) ^ 2 * Real.exp (-(R ^ 2) / (4 * (N : ℝ) * h_tot))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(R ^ 2) / (4 * (N : ℝ) * h_tot))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h1 : Tendsto (fun R : ℝ ↦ (R ^ 2) / (4 * (N : ℝ) * h_tot)) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
      exact (tendsto_neg_atTop_atBot.comp h1).congr fun R ↦ by
        simp only [Function.comp_apply, neg_div]
    simpa only [mul_zero] using hexp.const_mul (2 * (N : ℝ) ^ 2)
  obtain ⟨R_traj, hRt_ge1, hRt_tail⟩ : ∃ R_traj : ℝ, 1 ≤ R_traj ∧
      2 * (N : ℝ) ^ 2 * Real.exp (-(R_traj ^ 2) / (4 * (N : ℝ) * h_tot)) ≤
        η_err / (24 * (N : ℝ)) := by
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hR_tend) (η_err / (24 * (N : ℝ))) (by positivity)
    refine ⟨max 1 R₁, le_max_left _ _, ?_⟩
    have h1 := hR₁ (max 1 R₁) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1; exact h1.le
  have hRt_pos : 0 < R_traj := lt_of_lt_of_le zero_lt_one hRt_ge1
  set c_w : ℝ := (r_win / 2) ^ 2 / (4 * (N : ℝ) * h_tot)
  have hcw_pos : 0 < c_w := by positivity
  have hJ_tend : Tendsto (fun J : ℕ ↦
      (J : ℝ) * (2 * (N : ℝ) ^ 2 * Real.exp (-(c_w * (J : ℝ))))) atTop (𝓝 0) := by
    have hnn : ∀ J : ℕ, 0 ≤ (J : ℝ) * (2 * (N : ℝ) ^ 2 * Real.exp (-(c_w * (J : ℝ)))) :=
      fun _ ↦ by positivity
    have hdom : ∀ᶠ J : ℕ in atTop,
        (J : ℝ) * (2 * (N : ℝ) ^ 2 * Real.exp (-(c_w * (J : ℝ)))) ≤
          (4 * (N : ℝ) ^ 2 / c_w ^ 2) / (J : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with J hJ
      have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
      have h1 : (c_w * (J : ℝ)) ^ 2 / 2 ≤ Real.exp (c_w * (J : ℝ)) := by
        have hq := Real.quadratic_le_exp_of_nonneg (x := c_w * (J : ℝ)) (by positivity)
        have hnn_cj : 0 ≤ c_w * (J : ℝ) := by positivity
        linarith
      have hexp_inv : Real.exp (-(c_w * (J : ℝ))) ≤ 2 / (c_w * (J : ℝ)) ^ 2 := by
        rw [Real.exp_neg, le_div_iff₀ (by positivity : (0 : ℝ) < (c_w * (J : ℝ)) ^ 2),
          inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith
      calc (J : ℝ) * (2 * (N : ℝ) ^ 2 * Real.exp (-(c_w * (J : ℝ))))
          ≤ (J : ℝ) * (2 * (N : ℝ) ^ 2 * (2 / (c_w * (J : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_inv (by positivity)) hJ_pos.le
        _ = (4 * (N : ℝ) ^ 2 / c_w ^ 2) / (J : ℝ) := by
            field_simp [hJ_pos.ne', hcw_pos.ne']; ring
    exact squeeze_zero' (Eventually.of_forall hnn) hdom
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  obtain ⟨J₁, hJ₁⟩ := (Metric.tendsto_atTop.mp hJ_tend) (η_err / (24 * (N : ℝ))) (by positivity)
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (2 * h_tot * (Real.sqrt (N : ℝ) * M_bd + R_traj) / r_win)
  refine ⟨max 1 (max J₁ J₂), le_max_left _ _, fun J hJ_ge ↦ ?_⟩
  have hJ1 : 1 ≤ J := le_trans (le_max_left _ _) hJ_ge
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
  set h : ℝ := h_tot / (J : ℝ)
  have hh_pos : 0 < h := div_pos hhtot_pos hJ_pos
  have hh_half : h ≤ 1 / 2 := by
    dsimp only [h]; rw [div_le_iff₀ hJ_pos]
    have h1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    nlinarith
  have hB_small : Tendsto (fun B : ℕ ↦
      Real.sqrt (h / (B : ℝ)) * (B : ℝ) ^ ((1 : ℝ) / 8)) atTop (𝓝 0) := by
    have heq : ∀ B : ℕ, 1 ≤ B →
        Real.sqrt (h / (B : ℝ)) * (B : ℝ) ^ ((1 : ℝ) / 8) =
        Real.sqrt h * ((B : ℝ) ^ ((3 : ℝ) / 8))⁻¹ := fun B hB ↦ by
      have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
      rw [Real.sqrt_div hh_pos.le, div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv,
        Real.sqrt_eq_rpow (B : ℝ), ← Real.rpow_neg hB_pos.le, ← Real.rpow_add hB_pos,
        ← Real.rpow_neg hB_pos.le]
      congr 2; norm_num
    refine (Tendsto.congr' (Filter.eventually_atTop.mpr ⟨1, fun B hB ↦ (heq B hB).symm⟩) ?_)
    have hlim : Tendsto (fun B : ℕ ↦ ((B : ℝ) ^ ((3 : ℝ) / 8))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using hlim.const_mul (Real.sqrt h)
  have hB_tail : Tendsto (fun B : ℕ ↦
      ((J * B : ℕ) : ℝ) * ((Real.sqrt 2) ^ (N ^ 2) *
        Real.exp (-((N : ℝ) * ((B : ℝ) ^ ((1 : ℝ) / 8)) ^ 2) / 4))) atTop (𝓝 0) := by
    have hpow : ∀ B : ℕ, ((B : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (B : ℝ) ^ ((1 : ℝ) / 4) := fun B ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg B)]; norm_num
    simp_rw [hpow]
    have hexp : Tendsto (fun B : ℕ ↦
        (B : ℝ) * Real.exp (-(((N : ℝ) / 4) * (B : ℝ) ^ ((1 : ℝ) / 4)))) atTop (𝓝 0) := by
      have hnn : ∀ B : ℕ, 0 ≤ (B : ℝ) * Real.exp (-(((N : ℝ) / 4) * (B : ℝ) ^ ((1 : ℝ) / 4))) :=
        fun _ ↦ by positivity
      have hdom : ∀ᶠ B : ℕ in atTop,
          (B : ℝ) * Real.exp (-(((N : ℝ) / 4) * (B : ℝ) ^ ((1 : ℝ) / 4))) ≤
            ((Nat.factorial 8 : ℝ) / ((N : ℝ) / 4) ^ 8) / (B : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with B hB
        have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
        set u_val : ℝ := ((N : ℝ) / 4) * (B : ℝ) ^ ((1 : ℝ) / 4)
        have hu_pos : 0 < u_val := by positivity
        have hpow8 : u_val ^ 8 / (Nat.factorial 8 : ℝ) ≤ Real.exp u_val := by
          have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 9
          exact (Finset.single_le_sum (f := fun k ↦ u_val ^ k / (Nat.factorial k : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 8 < 9))).trans hsum
        have hexp_inv : Real.exp (-u_val) ≤ (Nat.factorial 8 : ℝ) / u_val ^ 8 := by
          rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos 8), inv_mul_le_iff₀ (Real.exp_pos u_val)]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial 8 : ℝ))).mp hpow8
          linarith
        have hu8 : u_val ^ 8 = ((N : ℝ) / 4) ^ 8 * (B : ℝ) ^ 2 := by
          dsimp only [u_val]; rw [mul_pow, ← Real.rpow_natCast ((B : ℝ) ^ ((1 : ℝ) / 4)) 8,
            ← Real.rpow_mul hB_pos.le]
          norm_num
        calc (B : ℝ) * Real.exp (-u_val)
            ≤ (B : ℝ) * ((Nat.factorial 8 : ℝ) / u_val ^ 8) :=
              mul_le_mul_of_nonneg_left hexp_inv hB_pos.le
          _ = ((Nat.factorial 8 : ℝ) / ((N : ℝ) / 4) ^ 8) / (B : ℝ) := by
              rw [hu8]; field_simp [hB_pos.ne', hN_pos.ne']
      exact squeeze_zero' (Eventually.of_forall hnn) hdom
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have heq : ∀ B : ℕ, ((J * B : ℕ) : ℝ) * ((Real.sqrt 2) ^ (N ^ 2) *
          Real.exp (-((N : ℝ) * (B : ℝ) ^ ((1 : ℝ) / 4)) / 4)) =
        ((J : ℝ) * (Real.sqrt 2) ^ (N ^ 2)) *
          ((B : ℝ) * Real.exp (-(((N : ℝ) / 4) * (B : ℝ) ^ ((1 : ℝ) / 4)))) := fun B ↦ by
      have hexp_eq : -((N : ℝ) * (B : ℝ) ^ ((1 : ℝ) / 4)) / 4 =
          -(((N : ℝ) / 4) * (B : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      rw [Nat.cast_mul, hexp_eq]; ring
    simp_rw [heq]
    simpa only [mul_zero] using hexp.const_mul ((J : ℝ) * (Real.sqrt 2) ^ (N ^ 2))
  have hB_pow : Tendsto (fun B : ℕ ↦ ((B : ℝ) ^ ((1 : ℝ) / 8))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨B₁, hB₁⟩ := (Metric.tendsto_atTop.mp hB_small) (Real.sqrt (1 / 2 : ℝ) * r_gap / 8)
    (by positivity)
  obtain ⟨B₂, hB₂⟩ := (Metric.tendsto_atTop.mp hB_tail) (η_err / (12 * (N : ℝ))) (by positivity)
  set C_B : ℝ := 2 * (N : ℝ) ^ 4 * (2 * h_tot / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) +
    2 * (N : ℝ) ^ 2 * h_tot * (512 * Real.sqrt h / r_gap ^ 3 + h / r_gap ^ 2 +
      4 * h / r_gap ^ 4) + 1
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  obtain ⟨B₃, hB₃⟩ := (Metric.tendsto_atTop.mp hB_pow) (η_err / (3 * C_B)) (by positivity)
  refine ⟨max 1 (max B₁ (max B₂ B₃)), le_max_left _ _, fun B hB_ge ↦ ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB_ge
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
  have hB_ge1 : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr hB1
  set δ_micro : ℝ := 1 - Real.exp (-(h / (B : ℝ)))
  set h_sub : ℝ := h / (B : ℝ)
  have hhsub_pos : 0 < h_sub := div_pos hh_pos hB_pos
  have hhsub_half : h_sub ≤ 1 / 2 := (div_le_self hh_pos.le hB_ge1).trans hh_half
  have hδ_pos : 0 < δ_micro := by
    dsimp only [δ_micro]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hhsub_pos)]
  have hδ_le_hsub : δ_micro ≤ h_sub := by
    dsimp only [δ_micro]; linarith [Real.add_one_le_exp (-h_sub)]
  have hδ_half : δ_micro ≤ 1 / 2 := hδ_le_hsub.trans hhsub_half
  have h1d_ge_half : (1 / 2 : ℝ) ≤ 1 - δ_micro := by linarith
  have hratio_le : δ_micro / (1 - δ_micro) ≤ 2 * h_sub := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  set R_G : ℝ := (B : ℝ) ^ ((1 : ℝ) / 8)
  have hRG_pos : 0 < R_G := Real.rpow_pos_of_pos hB_pos _
  have hsmall_RG : Real.sqrt δ_micro * R_G ≤ Real.sqrt (1 - δ_micro) * r_gap / 8 := by
    have h1 := hB₁ B (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    calc Real.sqrt δ_micro * R_G
        ≤ Real.sqrt h_sub * R_G :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hδ_le_hsub) hRG_pos.le
      _ ≤ Real.sqrt (1 / 2 : ℝ) * r_gap / 8 := h1.le
      _ ≤ Real.sqrt (1 - δ_micro) * r_gap / 8 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1d_ge_half) hr_gap.le) (by norm_num)
  have hBpow_le : R_G⁻¹ ≤ η_err / (3 * C_B) := by
    have h1 := hB₃ B (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) hB_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1; exact h1.le
  intro _ _ x₀ hx₀ hx₀_bd Good
  let Bad_win : Set (Fin (J * B) → Fin N × Fin N → ℝ) :=
    {g | ∃ j < J, ∃ m ≤ B, ∃ p : Fin N,
      r_win < |dysonChain δ_micro (extendNoise g) x₀ (j * B + m) p -
        dysonChain δ_micro (extendNoise g) x₀ (j * B) p|}
  let Bad_H : Set (Fin (J * B) → Fin N × Fin N → ℝ) :=
    {g | ∃ k : Fin (J * B), R_G < ‖gaussianEnsemble 2 N (g k)‖}
  have hGood_meas : MeasurableSet Good := by
    have heq : Good = ⋂ k : Fin (J * B + 1),
        blockGapSet (J := J) (B := B) δ_micro r_gap x₀ k.val := by
      ext g; simp only [Good, blockGapSet, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun hk k ↦ hk k.val (Nat.lt_succ_iff.mp k.isLt),
        fun hk k hle ↦ hk ⟨k, Nat.lt_succ_of_le hle⟩⟩
    rw [heq]; exact MeasurableSet.iInter fun k ↦ measurableSet_blockGapSet _ _ _ _
  have hBad_win_meas : MeasurableSet Bad_win := by
    have heq : Bad_win = ⋃ j : Fin J, ⋃ m : Fin (B + 1), ⋃ p : Fin N,
        {g : Fin (J * B) → Fin N × Fin N → ℝ |
          r_win < |dysonChain δ_micro (extendNoise g) x₀ (j.val * B + m.val) p -
            dysonChain δ_micro (extendNoise g) x₀ (j.val * B) p|} := by
      ext g; simp only [Bad_win, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj, m, hm, p, hgt⟩
        exact ⟨⟨j, hj⟩, ⟨m, Nat.lt_succ_of_le hm⟩, p, hgt⟩
      · rintro ⟨j, m, p, hgt⟩
        exact ⟨j.val, j.isLt, m.val, Nat.lt_succ_iff.mp m.isLt, p, hgt⟩
    rw [heq]
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const ?_
    exact continuous_abs.measurable.comp
      (((measurable_pi_apply p).comp
          (measurable_dysonChain (J * B) δ_micro x₀ (j.val * B + m.val))).sub
        ((measurable_pi_apply p).comp (measurable_dysonChain (J * B) δ_micro x₀ (j.val * B))))
  have hBad_H_meas : MeasurableSet Bad_H := by
    have heq : Bad_H = ⋃ k : Fin (J * B),
        {g : Fin (J * B) → Fin N × Fin N → ℝ | R_G < ‖gaussianEnsemble 2 N (g k)‖} := by
      ext g; simp [Bad_H]
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const
      (continuous_norm.measurable.comp
        ((measurable_gaussianEnsemble_two N).comp (measurable_pi_apply k)))
  have hP_win : (dysonChainMeasure N (J * B)).real Bad_win ≤ η_err / (12 * (N : ℝ)) := by
    have hdrift : h * (Real.sqrt (N : ℝ) * M_bd + R_traj) ≤ r_win / 2 := by
      have hJ_gt : 2 * h_tot * (Real.sqrt (N : ℝ) * M_bd + R_traj) / r_win < (J : ℝ) :=
        lt_of_lt_of_le hJ₂ (Nat.cast_le.mpr
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hJ_ge))
      dsimp only [h]; rw [div_mul_eq_mul_div, div_le_iff₀ hJ_pos]
      rw [div_lt_iff₀ hrw_pos] at hJ_gt; linarith
    have hbw := prob_dysonChain_block_window_compl_le hN hJ1 hB1 ht₁0 ht₁1 hM hRt_pos hrw_pos
      hx₀ hx₀_bd hdrift
    dsimp only at hbw
    have hJ_t := hJ₁ J (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJ_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hJ_t
    have heq_exp : -((r_win / 2) ^ 2) / (4 * (N : ℝ) * (h_tot / (J : ℝ))) = -(c_w * (J : ℝ)) := by
      dsimp only [c_w]; field_simp [hJ_pos.ne', hN_pos.ne', hhtot_pos.ne']
    rw [heq_exp] at hbw
    change (dysonChainMeasure N (J * B)).real Bad_win ≤ _ at hbw
    dsimp only [h_tot] at hRt_tail
    have hhalf : η_err / (24 * (N : ℝ)) + η_err / (24 * (N : ℝ)) = η_err / (12 * (N : ℝ)) := by
      ring
    linarith only [hbw, hRt_tail, hJ_t, hhalf]
  have hP_H : (dysonChainMeasure N (J * B)).real Bad_H ≤ η_err / (12 * (N : ℝ)) := by
    have hsub : Bad_H = ⋃ k : Fin (J * B),
        (fun g : Fin (J * B) → Fin N × Fin N → ℝ ↦ g k) ⁻¹'
          {x | R_G < ‖gaussianEnsemble 2 N x‖} := by ext g; simp [Bad_H]
    rw [hsub]
    have h1 := measureReal_iUnion_fintype_le (μ := dysonChainMeasure N (J * B))
      (fun k : Fin (J * B) ↦ (fun g : Fin (J * B) → Fin N × Fin N → ℝ ↦ g k) ⁻¹'
        {x | R_G < ‖gaussianEnsemble 2 N x‖})
    have hmeas_x : MeasurableSet {x : Fin N × Fin N → ℝ | R_G < ‖gaussianEnsemble 2 N x‖} :=
      measurableSet_lt measurable_const
        (continuous_norm.measurable.comp (measurable_gaussianEnsemble_two N))
    have hterm : ∀ k : Fin (J * B),
        (dysonChainMeasure N (J * B)).real
          ((fun g : Fin (J * B) → Fin N × Fin N → ℝ ↦ g k) ⁻¹'
            {x | R_G < ‖gaussianEnsemble 2 N x‖}) ≤
          (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) * R_G ^ 2) / 4) := fun k ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin (J * B) ↦ gaussianMatrixMeasure N) k
      rw [Measure.real, dysonChainMeasure_def, hmp.measure_preimage hmeas_x.nullMeasurableSet]
      exact prob_opNorm_gaussianEnsemble_two_gt_le hN hRG_pos.le
    have htail_B := hB₂ B (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) hB_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htail_B
    calc _ ≤ ∑ _k : Fin (J * B),
            ((Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) * R_G ^ 2) / 4)) :=
          h1.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = ((J * B : ℕ) : ℝ) * ((Real.sqrt 2) ^ (N ^ 2) *
            Real.exp (-((N : ℝ) * R_G ^ 2) / 4)) := by simp
      _ ≤ η_err / (12 * (N : ℝ)) := htail_B.le
  set rem_tot : ℝ := 2 * (N : ℝ) ^ 2 * h_tot *
    (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹ + h / r_gap ^ 2 * R_G⁻¹ +
     8 * r_win / r_gap ^ 3 + 4 * h / r_gap ^ 4 * R_G⁻¹)
  let target : (Fin (J * B) → Fin N × Fin N → ℝ) → ℝ := fun g ↦
    if g ∈ Good then
      ∑ a : Fin N, ∑ b : Fin N,
        |dysonTangentProp δ_micro (extendNoise g) x₀ 0 (J * B) a b -
         dysonProp (fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j * B)))
           h 0 J a b|
    else 0
  let dom : (Fin (J * B) → Fin N × Fin N → ℝ) → ℝ := fun g ↦
    (∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
      |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
    rem_tot +
    Bad_win.indicator (fun _ ↦ 2 * (N : ℝ)) g +
    Bad_H.indicator (fun _ ↦ 2 * (N : ℝ)) g
  have htriv_bd : ∀ g : Fin (J * B) → Fin N × Fin N → ℝ, target g ≤ 2 * (N : ℝ) := fun g ↦ by
    dsimp only [target]
    split_ifs
    · calc ∑ a : Fin N, ∑ b : Fin N,
            |dysonTangentProp δ_micro (extendNoise g) x₀ 0 (J * B) a b -
             dysonProp (fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j * B)))
               h 0 J a b|
          ≤ ∑ a : Fin N, ∑ b : Fin N,
              (dysonTangentProp δ_micro (extendNoise g) x₀ 0 (J * B) a b +
               dysonProp (fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j * B)))
                 h 0 J a b) := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
            exact (abs_sub _ _).trans (add_le_add
              (le_of_eq (abs_of_nonneg (dysonTangentProp_nonneg _ _ _ _ _ a b)))
              (le_of_eq (abs_of_nonneg (dysonProp_nonneg hh_pos.le
                (fun _ ↦ dysonRate_nonneg _) _ _ a b))))
        _ = ∑ a : Fin N, ((1 : ℝ) + 1) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_add_distrib, dysonTangentProp_row_sum, dysonProp_row_sum]
        _ = 2 * (N : ℝ) := by simp; ring
    · positivity
  have hpt_dom : ∀ g : Fin (J * B) → Fin N × Fin N → ℝ, target g ≤ dom g := fun g ↦ by
    have hM_nn : 0 ≤ ∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N,
        ∑ q ∈ Finset.univ.erase p, |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrem_nn : 0 ≤ rem_tot := by dsimp only [rem_tot]; positivity
    have hbw_nn : 0 ≤ Bad_win.indicator (fun _ ↦ 2 * (N : ℝ)) g :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) g
    have hbH_nn : 0 ≤ Bad_H.indicator (fun _ ↦ 2 * (N : ℝ)) g :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) g
    dsimp only [dom]
    by_cases hgd : g ∈ Good
    · by_cases hbw : g ∈ Bad_win
      · rw [Set.indicator_of_mem hbw]; linarith only [htriv_bd g, hM_nn, hrem_nn, hbH_nn]
      · by_cases hbH : g ∈ Bad_H
        · rw [Set.indicator_of_mem hbH]; linarith only [htriv_bd g, hM_nn, hrem_nn, hbw_nn]
        · have h1 := block_telescoping_pointwise_le hN hJ1 hB1 hhtot_pos hr_gap hrw_pos hh_half
            hsmall_RG x₀ g hgd
            (fun j hj m hm p ↦ by
              by_contra hgt; push Not at hgt; exact hbw ⟨j, hj, m, hm, p, hgt⟩)
            (fun k ↦ by by_contra hgt; push Not at hgt; exact hbH ⟨k, hgt⟩)
          dsimp only [target]; simp only [hgd, ↓reduceIte]
          linarith only [h1, hbw_nn, hbH_nn]
    · dsimp only [target]; simp only [hgd, ↓reduceIte]
      linarith only [hM_nn, hrem_nn, hbw_nn, hbH_nn]
  have htarget_int : Integrable target (dysonChainMeasure N (J * B)) := by
    have hmeas : Measurable target := by
      refine Measurable.ite hGood_meas ?_ measurable_const
      refine Finset.measurable_sum Finset.univ fun a _ ↦
        Finset.measurable_sum Finset.univ fun b _ ↦ continuous_abs.measurable.comp ?_
      exact (measurable_dysonTangentProp δ_micro x₀ 0 (J * B) a b).sub
        (measurable_dysonProp_of_nonneg hh_pos.le (fun g _ ↦ dysonRate_nonneg _)
          (fun j u v ↦ measurable_dysonRate (measurable_dysonChain (J * B) δ_micro x₀ _) u v)
          (Nat.zero_le J) a b)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * (N : ℝ)) (ae_of_all _ fun g ↦ ?_)
    have hnn : 0 ≤ target g := by
      dsimp only [target]; split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      · exact le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact htriv_bd g
  have hM_spec := fun (j : Fin J) a b p q hqp ↦
    blockMartTerm_integrable_and_l1_le hN hB1 hδ_pos hδ_half hh_pos hratio_le hr_gap x₀
      j a b p q hqp
  have hMsum_int : Integrable (fun g ↦ ∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N,
      ∑ q ∈ Finset.univ.erase p, |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|)
      (dysonChainMeasure N (J * B)) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun p _ ↦
        integrable_finsetSum _ fun q hq ↦ (hM_spec j a b p q (Finset.ne_of_mem_erase hq)).1
  have hbw_int : Integrable (fun g ↦ Bad_win.indicator (fun _ ↦ 2 * (N : ℝ)) g)
      (dysonChainMeasure N (J * B)) := (integrable_const _).indicator hBad_win_meas
  have hbH_int : Integrable (fun g ↦ Bad_H.indicator (fun _ ↦ 2 * (N : ℝ)) g)
      (dysonChainMeasure N (J * B)) := (integrable_const _).indicator hBad_H_meas
  have hdom_int : Integrable dom (dysonChainMeasure N (J * B)) :=
    ((hMsum_int.add (integrable_const rem_tot)).add hbw_int).add hbH_int
  have hMsum_le : ∫ g, (∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N,
        ∑ q ∈ Finset.univ.erase p, |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|)
      ∂dysonChainMeasure N (J * B) ≤
      (N : ℝ) ^ 4 * (2 * h_tot / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹ := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun p _ ↦
        integrable_finsetSum _ fun q hq ↦ (hM_spec j a b p q (Finset.ne_of_mem_erase hq)).1]
    calc ∑ j : Fin J, ∫ g, (∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N,
            ∑ q ∈ Finset.univ.erase p, |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|)
          ∂dysonChainMeasure N (J * B)
        ≤ ∑ _j : Fin J, ((N : ℝ) ^ 4 *
            ((2 * h / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q hq ↦
              (hM_spec j a b p q (Finset.ne_of_mem_erase hq)).1]
          calc ∑ a : Fin N, ∫ g, _ ∂dysonChainMeasure N (J * B)
              ≤ ∑ _a : Fin N, ∑ _b : Fin N, ∑ _p : Fin N, ∑ _q : Fin N,
                  ((2 * h / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹) := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun p _ ↦
                  integrable_finsetSum _ fun q hq ↦
                    (hM_spec j a b p q (Finset.ne_of_mem_erase hq)).1]
                refine Finset.sum_le_sum fun b _ ↦ ?_
                rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q hq ↦
                  (hM_spec j a b p q (Finset.ne_of_mem_erase hq)).1]
                refine Finset.sum_le_sum fun p _ ↦ ?_
                rw [integral_finsetSum _ fun q hq ↦
                  (hM_spec j a b p q (Finset.ne_of_mem_erase hq)).1]
                calc ∑ q ∈ Finset.univ.erase p,
                      ∫ g, |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|
                        ∂dysonChainMeasure N (J * B)
                    ≤ ∑ q ∈ Finset.univ.erase p,
                        ((2 * h / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹) :=
                      Finset.sum_le_sum fun q hq ↦
                        (hM_spec j a b p q (Finset.ne_of_mem_erase hq)).2
                  _ ≤ ∑ _q : Fin N, _ :=
                      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
            _ = (N : ℝ) ^ 4 * ((2 * h / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹) := by
                simp; ring
      _ = (N : ℝ) ^ 4 * (2 * h_tot / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [h]; field_simp [hJ_pos.ne']
  have hbudget : (N : ℝ) ^ 4 * (2 * h_tot / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹ +
      rem_tot + (dysonChainMeasure N (J * B)).real Bad_win * (2 * (N : ℝ)) +
      (dysonChainMeasure N (J * B)).real Bad_H * (2 * (N : ℝ)) ≤ η_err := by
    have h1 : 2 * (N : ℝ) ^ 2 * h_tot * (8 * r_win / r_gap ^ 3) = η_err / 6 := by
      dsimp only [r_win]; field_simp [hN_pos.ne', hhtot_pos.ne', hr_gap.ne']; ring
    have h2 : (N : ℝ) ^ 4 * (2 * h_tot / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹ +
        2 * (N : ℝ) ^ 2 * h_tot *
          (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹ + h / r_gap ^ 2 * R_G⁻¹ +
           4 * h / r_gap ^ 4 * R_G⁻¹) ≤ η_err / 3 := by
      have hle_CB : (N : ℝ) ^ 4 * (2 * h_tot / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) +
          2 * (N : ℝ) ^ 2 * h_tot *
            (512 * Real.sqrt h / r_gap ^ 3 + h / r_gap ^ 2 + 4 * h / r_gap ^ 4) ≤ C_B := by
        dsimp only [C_B]
        have hnn : 0 ≤ (N : ℝ) ^ 4 * (2 * h_tot / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) := by
          positivity
        linarith
      calc _ = ((N : ℝ) ^ 4 * (2 * h_tot / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) +
            2 * (N : ℝ) ^ 2 * h_tot *
              (512 * Real.sqrt h / r_gap ^ 3 + h / r_gap ^ 2 + 4 * h / r_gap ^ 4)) * R_G⁻¹ := by
            ring
        _ ≤ C_B * (η_err / (3 * C_B)) := mul_le_mul hle_CB hBpow_le (by positivity) hCB_pos.le
        _ = η_err / 3 := by field_simp [hCB_pos.ne']
    have h3 : (dysonChainMeasure N (J * B)).real Bad_win * (2 * (N : ℝ)) ≤ η_err / 6 := by
      calc _ ≤ (η_err / (12 * (N : ℝ))) * (2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hP_win (by positivity)
        _ = η_err / 6 := by field_simp [hN_pos.ne']; ring
    have h4 : (dysonChainMeasure N (J * B)).real Bad_H * (2 * (N : ℝ)) ≤ η_err / 6 := by
      calc _ ≤ (η_err / (12 * (N : ℝ))) * (2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hP_H (by positivity)
        _ = η_err / 6 := by field_simp [hN_pos.ne']; ring
    have hrem_split : rem_tot = 2 * (N : ℝ) ^ 2 * h_tot *
          (512 * Real.sqrt h / r_gap ^ 3 * R_G⁻¹ + h / r_gap ^ 2 * R_G⁻¹ +
           4 * h / r_gap ^ 4 * R_G⁻¹) +
        2 * (N : ℝ) ^ 2 * h_tot * (8 * r_win / r_gap ^ 3) := by dsimp only [rem_tot]; ring
    rw [hrem_split, h1]; linarith only [h2, h3, h4, hη]
  change ∫ g, target g ∂dysonChainMeasure N (J * B) ≤ η_err
  calc ∫ g, target g ∂dysonChainMeasure N (J * B)
      ≤ ∫ g, dom g ∂dysonChainMeasure N (J * B) := integral_mono htarget_int hdom_int hpt_dom
    _ = (∫ g, (∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N,
          ∑ q ∈ Finset.univ.erase p, |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|)
          ∂dysonChainMeasure N (J * B)) +
        rem_tot +
        (dysonChainMeasure N (J * B)).real Bad_win * (2 * (N : ℝ)) +
        (dysonChainMeasure N (J * B)).real Bad_H * (2 * (N : ℝ)) := by
        dsimp only [dom]
        have h12 : Integrable (fun g ↦ (∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N,
            ∑ q ∈ Finset.univ.erase p, |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
            rem_tot) (dysonChainMeasure N (J * B)) := hMsum_int.add (integrable_const rem_tot)
        have h123 : Integrable (fun g ↦ (∑ j : Fin J, ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N,
            ∑ q ∈ Finset.univ.erase p, |blockMartTerm δ_micro h_sub r_gap x₀ j a b p q g|) +
            rem_tot + Bad_win.indicator (fun _ ↦ 2 * (N : ℝ)) g)
            (dysonChainMeasure N (J * B)) := h12.add hbw_int
        rw [integral_add h123 hbH_int, integral_add h12 hbw_int,
          integral_add hMsum_int (integrable_const rem_tot),
          integral_const, probReal_univ, one_smul,
          integral_indicator_const _ hBad_win_meas, smul_eq_mul,
          integral_indicator_const _ hBad_H_meas, smul_eq_mul]
    _ ≤ (N : ℝ) ^ 4 * (2 * h_tot / r_gap ^ 2) * Real.sqrt (2 / (N : ℝ) ^ 2) * R_G⁻¹ +
        rem_tot + (dysonChainMeasure N (J * B)).real Bad_win * (2 * (N : ℝ)) +
        (dysonChainMeasure N (J * B)).real Bad_H * (2 * (N : ℝ)) :=
        add_le_add (add_le_add (add_le_add hMsum_le le_rfl) le_rfl) le_rfl
    _ ≤ η_err := hbudget

end TwoScaleAveraging

end ProbabilityTheory

end
