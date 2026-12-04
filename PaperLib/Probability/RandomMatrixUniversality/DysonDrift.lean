/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonTrajectory

/-!
# Dyson Chain Conditioned Rigidity, Noncollision, and Principal-Value Drift

This file provides three key analytic ingredients for the Dyson Brownian motion relaxation:
1. Conditioned GUE trajectory bulk rigidity via Markov's inequality in `lintegral`
   (`prob_dysonChain_gue_fine_rigidity_conditioned`).
2. Uniform-in-`K` trajectory noncollision bound `O_{N, δ₀, M}(r₀^{1/4})` for `dysonChain`
   (`prob_dysonChain_noncollision_compl_le`), using near-cubic level repulsion and matrix OU
   window oscillation bounds with zero logarithmic factors.
3. Deterministic `O(1)` bulk far-field principal-value drift bound
   (`abs_principal_value_sum_le_of_rigidity`), proved from the fundamental theorem of calculus
   for the semicircle CDF and elementary Lipschitz continuity of `stdSemicircleDensity`.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Conditioned GUE rigidity and uniform-in-`K` noncollision -/

section
open scoped Matrix.Norms.Frobenius

private lemma prob_close_eigAsc_matrixOUMix_le_uniform_5_2 {N : ℕ}
    {δ₀ M : ℝ} (hδ₀ : 0 < δ₀) (_hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian),
      beyFrobSq A ≤ M →
      (∀ a b : Fin N, a < b → δ₀ ≤ eigAsc A hA b - eigAsc A hA a) →
      ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        (gaussianMatrixMeasure N).real
          {g | ∃ a b : Fin N, a < b ∧
            eigAsc (matrixOUMix u A g) (isHermitian_matrixOUMix u hA g) b -
            eigAsc (matrixOUMix u A g) (isHermitian_matrixOUMix u hA g) a ≤ r} ≤
          C * r ^ ((5 : ℝ) / 2) := by
  obtain ⟨C, hC, hrep⟩ := PaperLib.Probability.prob_close_eigAsc_gaussianInterp_le_uniform
    (N := N) hδ₀ (Real.sqrt_nonneg M) (by norm_num : (5 / 2 : ℝ) < 3)
  refine ⟨C, hC, fun A hA hAM hgap u hu r hr ↦ ?_⟩
  have hnorm : ‖A‖ ≤ Real.sqrt M := by
    rw [Matrix.frobenius_norm_def]
    simpa [frobNormSq_def, Real.sqrt_eq_rpow, Real.rpow_two] using Real.sqrt_le_sqrt hAM
  simpa only [matrixOUMix_def] using
    hrep A hA hnorm hgap u ⟨hu.1, hu.2.trans (by norm_num)⟩ r hr

end

section DysonConditionedAndNoncollision

open scoped Matrix.Norms.L2Operator

/-- **Conditioned GUE trajectory bulk rigidity**: for `κ' ∈ (0, 1/2)`, `ε > 0`, and `D > 0`,
there exists `N₀ ≥ 1` such that for all `N ≥ N₀`, all `K : ℕ`, and all `δ ∈ (0, 1/2]` with
`K * δ ≤ 1`, outside an initial-GUE event of probability at most `N ^ (-D)`, the conditional
trajectory failure probability under `dysonChainMeasure N K` is at most `N ^ (-D)`. -/
theorem prob_dysonChain_gue_fine_rigidity_conditioned
    {κ' ε D : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ (K : ℕ) (δ : ℝ),
      0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 →
      (gaussianMatrixMeasure N).real
        {g₀ | (N : ℝ) ^ (-D) < (dysonChainMeasure N K).real
          {g | ¬ ∀ k ≤ K, ∀ a : Fin N,
            κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
            |dysonChain δ (extendNoise g)
                (eigAsc (gaussianEnsemble 2 N g₀) (isHermitian_gaussianEnsemble 2 N g₀)) k a -
              semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε)}} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀, hjoint⟩ :=
    prob_dysonChain_gue_fine_rigidity_compl_le hκ' hε (by linarith : 0 < 2 * D)
  refine ⟨N₀, hN₀, fun N hN K δ hδ0 hδ1 hKδ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let E : Set ((Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ)) :=
    {p | ¬ ∀ k ≤ K, ∀ a : Fin N,
      κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
      |dysonChain δ (extendNoise p.2)
          (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) k a -
        semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε)}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ k : Fin (K + 1), ⋃ a : Fin N,
        ⋃ (_ : κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) ∧ (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ)),
          {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) |
            (N : ℝ) ^ (-1 + ε) <
              |dysonChain δ (extendNoise p.2)
                  (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1))
                  k.val a -
                semicircleClassicalLocation N a.rev|} := by
      ext p; simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
      push Not
      constructor
      · rintro ⟨k, hk, a, ha1, ha2, hgt⟩
        exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, a, ⟨ha1, ha2⟩, hgt⟩
      · rintro ⟨k, a, ⟨ha1, ha2⟩, hgt⟩
        exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, a, ha1, ha2, hgt⟩
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((measurable_pi_apply a).comp (measurable_dysonChain_prod N K δ k.val)).sub_const _))
  let φ : (Fin N × Fin N → ℝ) → ℝ≥0∞ := fun g₀ ↦ dysonChainMeasure N K (Prod.mk g₀ ⁻¹' E)
  let c : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) ^ (-D))
  have hc_pos : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hN_pos _
  have hsub : {g₀ : Fin N × Fin N → ℝ |
      (N : ℝ) ^ (-D) < (dysonChainMeasure N K).real (Prod.mk g₀ ⁻¹' E)} ⊆
      {g₀ | c ≤ φ g₀} := by
    intro g₀ hg₀
    simp only [Set.mem_ofPred_eq, Measure.real] at hg₀ ⊢
    calc c = ENNReal.ofReal ((N : ℝ) ^ (-D)) := rfl
      _ ≤ ENNReal.ofReal (φ g₀).toReal := ENNReal.ofReal_le_ofReal hg₀.le
      _ = φ g₀ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hmarkov : c * gaussianMatrixMeasure N {g₀ | c ≤ φ g₀} ≤
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) E := by
    rw [Measure.prod_apply hE_meas]
    exact mul_meas_ge_le_lintegral₀ (measurable_measure_prodMk_left hE_meas).aemeasurable c
  have hjb : ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) E ≤
      ENNReal.ofReal ((N : ℝ) ^ (-(2 * D))) := by
    have h1 := hjoint N hN K δ hδ0 hδ1 hKδ
    have hne : ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) E ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal h1
  have htot := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmarkov.trans hjb)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hN_pos _).le] at htot
  have hsq : (N : ℝ) ^ (-(2 * D)) = (N : ℝ) ^ (-D) * (N : ℝ) ^ (-D) := by
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  rw [hsq] at htot
  have hle : (gaussianMatrixMeasure N).real {g₀ | c ≤ φ g₀} ≤ (N : ℝ) ^ (-D) := by
    have hcancel := le_of_mul_le_mul_left htot hc_pos
    exact hcancel
  exact (measureReal_mono hsub).trans hle

private lemma frobNormSq_diagReal_eq {N : ℕ} (x : Fin N → ℝ) :
    beyFrobSq (diagReal x) = ∑ a : Fin N, (x a) ^ 2 := by
  rw [frobNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [diagReal_apply]
  · intro j _ hji; simp [diagReal_apply, hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma frobNormSq_smul_real {N : ℕ} (α : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    beyFrobSq (((α : ℝ) : ℂ) • A) = α ^ 2 * beyFrobSq A := by
  simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

private lemma measurable_frobNormSq {N : ℕ} : Measurable (beyFrobSq (N := N)) := by
  have heq : (beyFrobSq (N := N)) = fun A ↦ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
    ext A; exact frobNormSq_def A
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).norm).pow_const 2

private lemma one_sub_mul_le_pow_drift {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    push_cast; nlinarith

private lemma exp_neg_mul_rpow_le {c r : ℝ} (hc : 0 < c) (hr0 : 0 < r) :
    Real.exp (-(c * r ^ (-(1 : ℝ) / 4))) ≤
      ((Nat.factorial 10 : ℝ) / c ^ 10) * r ^ ((5 : ℝ) / 2) := by
  set x : ℝ := c * r ^ (-(1 : ℝ) / 4)
  have hx_pos : 0 < x := mul_pos hc (Real.rpow_pos_of_pos hr0 _)
  have h1 : x ^ 10 / (Nat.factorial 10 : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le 10
  have hfac_pos : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by exact_mod_cast Nat.factorial_pos 10
  have h2 : Real.exp (-x) ≤ (Nat.factorial 10 : ℝ) / x ^ 10 := by
    rw [Real.exp_neg, ← one_div]
    rw [div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx_pos 10), one_mul]
    exact ((div_le_iff₀ hfac_pos).mp h1).trans_eq (mul_comm _ _)
  have hx10 : x ^ 10 = c ^ 10 * r ^ (-(5 : ℝ) / 2) := by
    dsimp only [x]
    rw [mul_pow, ← Real.rpow_natCast (r ^ (-(1 : ℝ) / 4)) 10, ← Real.rpow_mul hr0.le]
    congr 2; norm_num
  have hdiv : (Nat.factorial 10 : ℝ) / x ^ 10 =
      ((Nat.factorial 10 : ℝ) / c ^ 10) * r ^ ((5 : ℝ) / 2) := by
    rw [hx10, div_mul_eq_div_div, div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_neg hr0.le]; congr 1; norm_num
  exact h2.trans_eq hdiv

/-- Deterministic window propagation for strict eigenvalue separation `> r₀` along
`matrixOUChain`. -/
private lemma noncollision_window_det {N : ℕ} {M δ r₀ : ℝ}
    (hM : 0 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1)
    {g : ℕ → Fin N × Fin N → ℝ} {A₀ : Matrix (Fin N) (Fin N) ℂ} (hA₀ : A₀.IsHermitian)
    {k₀ m : ℕ}
    (hmδ : (m : ℝ) * δ ≤ r₀ ^ ((9 : ℝ) / 4) / max 2 (4 * (Real.sqrt (2 * M) + Real.sqrt 2)))
    (hgap : ∀ a b : Fin N, a < b →
      2 * r₀ < eigAsc (matrixOUChain δ g A₀ k₀) (isHermitian_matrixOUChain δ g hA₀ k₀) b -
        eigAsc (matrixOUChain δ g A₀ k₀) (isHermitian_matrixOUChain δ g hA₀ k₀) a)
    (hfrob : beyFrobSq (matrixOUChain δ g A₀ k₀) ≤ 2 * M + 2 * (r₀ ^ (-(1 : ℝ) / 8)) ^ 2)
    (hnoise : ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
      ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) • gaussianEnsemble 2 N (g (k₀ + j))‖ ≤
      r₀ / 4) :
    ∀ a b : Fin N, a < b →
      r₀ < eigAsc (matrixOUChain δ g A₀ (k₀ + m)) (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) b -
        eigAsc (matrixOUChain δ g A₀ (k₀ + m)) (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) a := by
  set B_w : ℝ := max 2 (4 * (Real.sqrt (2 * M) + Real.sqrt 2))
  set R_f : ℝ := r₀ ^ (-(1 : ℝ) / 8)
  have hRf_ge1 : 1 ≤ R_f := by
    have h1 : r₀ ^ ((1 : ℝ) / 8) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
    have hpos : 0 < r₀ ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hr0 _
    dsimp only [R_f]
    rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by norm_num, Real.rpow_neg hr0.le]
    exact one_le_inv₀ hpos |>.mpr h1
  have hRf_pos : 0 < R_f := lt_of_lt_of_le zero_lt_one hRf_ge1
  have hnorm_k₀ : ‖matrixOUChain δ g A₀ k₀‖ ≤ (Real.sqrt (2 * M) + Real.sqrt 2) * R_f := by
    have hrt1 : Real.sqrt (2 * M + 2 * R_f ^ 2) ≤ Real.sqrt (2 * M) + Real.sqrt (2 * R_f ^ 2) := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * M + 2 * R_f ^ 2),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * M),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * R_f ^ 2),
        Real.sqrt_nonneg (2 * M), Real.sqrt_nonneg (2 * R_f ^ 2),
        Real.sqrt_nonneg (2 * M + 2 * R_f ^ 2)]
    have hrt2 : Real.sqrt (2 * R_f ^ 2) = Real.sqrt 2 * R_f := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hRf_pos.le]
    calc ‖matrixOUChain δ g A₀ k₀‖ ≤ Real.sqrt (beyFrobSq _) := norm_le_sqrt_frobNormSq _
      _ ≤ Real.sqrt (2 * M + 2 * R_f ^ 2) := Real.sqrt_le_sqrt hfrob
      _ ≤ Real.sqrt (2 * M) + Real.sqrt 2 * R_f := hrt1.trans_eq (by rw [hrt2])
      _ ≤ (Real.sqrt (2 * M) + Real.sqrt 2) * R_f := by
          have hnn : 0 ≤ Real.sqrt (2 * M) := Real.sqrt_nonneg _
          nlinarith only [hRf_ge1, hnn]
  have hdiff_mat : matrixOUChain δ g A₀ (k₀ + m) - matrixOUChain δ g A₀ k₀ =
      ((Real.sqrt (1 - δ) ^ m - 1 : ℝ) : ℂ) • matrixOUChain δ g A₀ k₀ +
      ((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
        ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) • gaussianEnsemble 2 N (g (k₀ + j)) := by
    rw [matrixOUChain_add_eq]
    ext u v; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hS_pos : 0 < Real.sqrt (2 * M) + Real.sqrt 2 :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num))
  have hBw_ge : 4 * (Real.sqrt (2 * M) + Real.sqrt 2) ≤ B_w := le_max_right _ _
  have hBw_pos : 0 < B_w := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hdrift_le : ‖((Real.sqrt (1 - δ) ^ m - 1 : ℝ) : ℂ) • matrixOUChain δ g A₀ k₀‖ ≤ r₀ / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |Real.sqrt (1 - δ) ^ m - 1| * ‖matrixOUChain δ g A₀ k₀‖ ≤
        (r₀ ^ ((9 : ℝ) / 4) / B_w) * ((Real.sqrt (2 * M) + Real.sqrt 2) * R_f) :=
      mul_le_mul ((one_sub_sqrt_pow_le hδ0.le (by linarith only [hδ1]) m).trans hmδ)
        hnorm_k₀ (norm_nonneg _) (by positivity)
    have hprod_rpow : r₀ ^ ((9 : ℝ) / 4) * R_f ≤ r₀ := by
      dsimp only [R_f]
      rw [← Real.rpow_add hr0]
      calc r₀ ^ ((9 : ℝ) / 4 + -(1 : ℝ) / 8)
          ≤ r₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num)
        _ = r₀ := Real.rpow_one r₀
    have hdiv_le : (Real.sqrt (2 * M) + Real.sqrt 2) / B_w ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hBw_pos (by norm_num)]; linarith only [hBw_ge]
    have hrew : (r₀ ^ ((9 : ℝ) / 4) / B_w) * ((Real.sqrt (2 * M) + Real.sqrt 2) * R_f) =
        ((Real.sqrt (2 * M) + Real.sqrt 2) / B_w) * (r₀ ^ ((9 : ℝ) / 4) * R_f) := by ring
    calc |Real.sqrt (1 - δ) ^ m - 1| * ‖matrixOUChain δ g A₀ k₀‖
        ≤ ((Real.sqrt (2 * M) + Real.sqrt 2) / B_w) * (r₀ ^ ((9 : ℝ) / 4) * R_f) := by
          rwa [hrew] at h1
      _ ≤ (1 / 4 : ℝ) * r₀ :=
          mul_le_mul hdiv_le hprod_rpow (by positivity) (by norm_num)
      _ = r₀ / 4 := by ring
  have hnorm_diff : ‖matrixOUChain δ g A₀ (k₀ + m) - matrixOUChain δ g A₀ k₀‖ ≤ r₀ / 2 := by
    rw [hdiff_mat]
    exact (norm_add_le _ _).trans (by linarith only [hdrift_le, hnoise])
  intro a b hab
  have hwa := (abs_eigAsc_sub_le_norm
    (isHermitian_matrixOUChain δ g hA₀ (k₀ + m))
    (isHermitian_matrixOUChain δ g hA₀ k₀) a).trans hnorm_diff
  have hwb := (abs_eigAsc_sub_le_norm
    (isHermitian_matrixOUChain δ g hA₀ (k₀ + m))
    (isHermitian_matrixOUChain δ g hA₀ k₀) b).trans hnorm_diff
  have ha_hi := (abs_le.mp hwa).2
  have hb_lo := (abs_le.mp hwb).1
  have hgb := hgap a b hab
  linarith only [ha_hi, hb_lo, hgb]

/-- **Uniform-in-`K` trajectory noncollision bound for `dysonChain`**:
for any `N`, minimum initial gap `δ₀ > 0`, and squared-norm bound `M ≥ 0`, there is a constant
`C = C(N, δ₀, M) > 0` such that for EVERY monotone initial configuration `x₀` with
`∑ a, (x₀ a)^2 ≤ M` and initial gaps `≥ δ₀`, EVERY `K : ℕ`, EVERY `δ ∈ (0, 1/2]` with
`K * δ ≤ 1/2`, and EVERY `r₀ ∈ (0, 1]`,
`P(¬ ∀ k ≤ K, ∀ a < b, r₀ < dysonChain δ · x₀ k b - dysonChain δ · x₀ k a) ≤ C * r₀ ^ (1/4)`. -/
theorem prob_dysonChain_noncollision_compl_le {N : ℕ} {δ₀ M : ℝ}
    (hδ₀ : 0 < δ₀) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ (x₀ : Fin N → ℝ), Monotone x₀ → (∑ a : Fin N, (x₀ a) ^ 2 ≤ M) →
      (∀ a b : Fin N, a < b → δ₀ ≤ x₀ b - x₀ a) →
      ∀ (K : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 / 2 →
      ∀ r₀ ∈ Set.Ioc (0 : ℝ) 1,
        (dysonChainMeasure N K).real
          {g | ¬ ∀ k ≤ K, ∀ a b : Fin N, a < b →
            r₀ < dysonChain δ (extendNoise g) x₀ k b -
              dysonChain δ (extendNoise g) x₀ k a} ≤ C * r₀ ^ ((1 : ℝ) / 4) := by
  by_cases hN2 : 2 ≤ N
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
    obtain ⟨C_rep, hCrep_pos, hrep⟩ :=
      prob_close_eigAsc_matrixOUMix_le_uniform_5_2 (N := N) hδ₀ hM
    set B_w : ℝ := max 2 (4 * (Real.sqrt (2 * M) + Real.sqrt 2))
    have hBw_ge2 : 2 ≤ B_w := le_max_left _ _
    have hBw_pos : 0 < B_w := lt_of_lt_of_le (by norm_num) hBw_ge2
    set c_noise : ℝ := B_w / (64 * (N : ℝ))
    have hcnoise_pos : 0 < c_noise := by positivity
    set C_frob : ℝ := (Real.sqrt 2) ^ (N ^ 2) * ((Nat.factorial 10 : ℝ) / (1 / 4 : ℝ) ^ 10)
    set C_noise : ℝ := 2 * (N : ℝ) ^ 2 * ((Nat.factorial 10 : ℝ) / c_noise ^ 10)
    set C_big : ℝ := max (2 ^ ((1 : ℝ) / 4))
      ((B_w + 1) * (C_rep * (2 : ℝ) ^ ((5 : ℝ) / 2) + C_frob + C_noise))
    refine ⟨C_big, lt_of_lt_of_le (by positivity) (le_max_left _ _),
      fun x₀ hx₀ hMx₀ hgapx₀ K δ hδ0 hδ1 hKδ r₀ ⟨hr0, hr1⟩ ↦ ?_⟩
    by_cases hr_big : 1 / 2 < r₀
    · have h1 : (dysonChainMeasure N K).real
          {g | ¬ ∀ k ≤ K, ∀ a b : Fin N, a < b →
            r₀ < dysonChain δ (extendNoise g) x₀ k b -
              dysonChain δ (extendNoise g) x₀ k a} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq
          (by rw [Measure.real, measure_univ, ENNReal.toReal_one])
      have h2 : (1 : ℝ) ≤ 2 ^ ((1 : ℝ) / 4) * r₀ ^ ((1 : ℝ) / 4) := by
        rw [← Real.mul_rpow (by norm_num) hr0.le]
        exact Real.one_le_rpow (by linarith only [hr_big]) (by norm_num)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_pos_of_pos hr0 _).le))
    · push Not at hr_big
      let A₀ : Matrix (Fin N) (Fin N) ℂ := diagReal x₀
      have hA₀ : A₀.IsHermitian := isHermitian_diagReal x₀
      have hA₀_eig : eigAsc A₀ hA₀ = x₀ := eigAsc_diagReal_of_monotone hx₀
      have hA₀_frob : beyFrobSq A₀ ≤ M := by
        dsimp only [A₀]; rwa [frobNormSq_diagReal_eq]
      have hA₀_gap : ∀ a b : Fin N, a < b → δ₀ ≤ eigAsc A₀ hA₀ b - eigAsc A₀ hA₀ a := by
        simpa only [hA₀_eig] using hgapx₀
      let BadTr : Set (Fin (K + 1) → Fin N → ℝ) :=
        {tr | ∃ k : Fin (K + 1), ∃ a b : Fin N, a < b ∧ tr k b - tr k a ≤ r₀}
      have hBadTr_meas : MeasurableSet BadTr := by
        have heq : BadTr = ⋃ k : Fin (K + 1), ⋃ a : Fin N, ⋃ b : Fin N, ⋃ (_ : a < b),
            {tr : Fin (K + 1) → Fin N → ℝ | tr k b - tr k a ≤ r₀} := by
          ext tr; simp only [BadTr, Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨k, a, b, hab, hle⟩; exact ⟨k, a, b, hab, hle⟩
          · rintro ⟨k, a, b, hab, hle⟩; exact ⟨k, a, b, hab, hle⟩
        rw [heq]
        refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun a ↦
          MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦ ?_
        have hmb : Measurable (fun tr : Fin (K + 1) → Fin N → ℝ ↦ tr k b) :=
          (measurable_pi_apply b).comp (measurable_pi_apply k)
        have hma : Measurable (fun tr : Fin (K + 1) → Fin N → ℝ ↦ tr k a) :=
          (measurable_pi_apply a).comp (measurable_pi_apply k)
        exact measurableSet_le (hmb.sub hma) measurable_const
      let F_dys : (Fin K → Fin N × Fin N → ℝ) → Fin (K + 1) → Fin N → ℝ :=
        fun g k ↦ dysonChain δ (extendNoise g) x₀ k.val
      let F_ou : (Fin K → Fin N × Fin N → ℝ) → Fin (K + 1) → Fin N → ℝ :=
        fun g k ↦ eigAsc (matrixOUChain δ (extendNoise g) A₀ k.val)
          (isHermitian_matrixOUChain δ (extendNoise g) hA₀ k.val)
      have hF_dys_meas : Measurable F_dys :=
        measurable_pi_iff.mpr fun k ↦ measurable_dysonChain K δ x₀ k.val
      have hF_ou_meas : Measurable F_ou :=
        measurable_pi_iff.mpr fun k ↦ measurable_eigAsc_matrixOUChain K δ hA₀ k.val
      have hlaw_eq : (dysonChainMeasure N K) (F_dys ⁻¹' BadTr) =
          (dysonChainMeasure N K) (F_ou ⁻¹' BadTr) := by
        have hmap := congrArg (fun ν ↦ ν BadTr)
          (map_dysonChain_eq_map_eigAsc_matrixOUChain δ hA₀ K)
        have hF_dys_eq : F_dys = fun g (k : Fin (K + 1)) ↦
            dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) k.val := by
          ext g k a; simp only [F_dys, hA₀_eig]
        rw [hF_dys_eq]
        rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_dysonChain K δ _ k.val)
            hBadTr_meas,
          Measure.map_apply hF_ou_meas hBadTr_meas] at hmap
        exact hmap
      have hset_eq : {g : Fin K → Fin N × Fin N → ℝ |
          ¬ ∀ k ≤ K, ∀ a b : Fin N, a < b →
            r₀ < dysonChain δ (extendNoise g) x₀ k b -
              dysonChain δ (extendNoise g) x₀ k a} = F_dys ⁻¹' BadTr := by
        ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, BadTr, F_dys]
        push Not
        constructor
        · rintro ⟨k, hk, a, b, hab, hle⟩
          exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, a, b, hab, hle⟩
        · rintro ⟨k, a, b, hab, hle⟩
          exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, a, b, hab, hle⟩
      rw [hset_eq, Measure.real, hlaw_eq]
      let μ := dysonChainMeasure N K
      have hu_mem : ∀ k ≤ K, 1 - (1 - δ) ^ k ∈ Set.Icc (0 : ℝ) (1 / 2) := fun k hk ↦ by
        have hpow_le : (1 - δ) ^ k ≤ 1 :=
          pow_le_one₀ (by linarith only [hδ1]) (by linarith only [hδ0])
        have hbern := one_sub_mul_le_pow_drift (by linarith only [hδ1]) k
        have hkδ : (k : ℝ) * δ ≤ (K : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ0.le
        exact ⟨by linarith only [hpow_le], by linarith only [hbern, hkδ, hKδ]⟩
      have hgap_step : ∀ k ≤ K, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
          μ.real {g | ∃ a b : Fin N, a < b ∧
            eigAsc (matrixOUChain δ (extendNoise g) A₀ k)
              (isHermitian_matrixOUChain δ _ hA₀ k) b -
            eigAsc (matrixOUChain δ (extendNoise g) A₀ k)
              (isHermitian_matrixOUChain δ _ hA₀ k) a ≤ r} ≤
          C_rep * r ^ ((5 : ℝ) / 2) := by
        intro k hk r hr
        let S : Set (Matrix (Fin N) (Fin N) ℂ) :=
          {B | ∃ hB : B.IsHermitian, ∃ a b : Fin N, a < b ∧ eigAsc B hB b - eigAsc B hB a ≤ r}
        let hmap := map_matrixOUChain_eq_matrixOUMix hδ0.le (by linarith only [hδ1]) A₀ hk
        have hS_meas : MeasurableSet S := by
          let H : Set (Matrix (Fin N) (Fin N) ℂ) := {B | B.IsHermitian}
          have hH_meas : MeasurableSet H := by
            have h1 : H = ⋂ i : Fin N, ⋂ j : Fin N,
                {B : Matrix (Fin N) (Fin N) ℂ | star (B j i) = B i j} := by
              ext B; simp only [H, Set.mem_ofPred_eq, Set.mem_iInter]
              exact ⟨fun h i j ↦ by
                  have hij := congrFun (congrFun h i) j
                  simpa [Matrix.conjTranspose_apply] using hij,
                fun h ↦ by ext i j; simpa [Matrix.conjTranspose_apply] using h i j⟩
            rw [h1]
            exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
              measurableSet_eq_fun
                (continuous_star.measurable.comp
                  ((measurable_pi_apply i).comp (measurable_pi_apply j)))
                ((measurable_pi_apply j).comp (measurable_pi_apply i))
          let symMat : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ :=
            fun B ↦ (((1 / 2 : ℝ) : ℂ) • (B + Bᴴ))
          have hsymH : ∀ B : Matrix (Fin N) (Fin N) ℂ, (symMat B).IsHermitian := fun B ↦ by
            simp [symMat, Matrix.IsHermitian, Matrix.conjTranspose_smul,
              Matrix.conjTranspose_add, add_comm]
          have hS_eq : S = ⋃ a : Fin N, ⋃ b : Fin N, ⋃ (_ : a < b),
              (H ∩ {B : Matrix (Fin N) (Fin N) ℂ |
                eigAsc (symMat B) (hsymH B) b - eigAsc (symMat B) (hsymH B) a ≤ r}) := by
            ext B
            simp only [S, H, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
            have hsym (hB : B.IsHermitian) : symMat B = B := by
              dsimp only [symMat]; rw [hB.eq]; ext i j; simp; ring
            have hsub_e : ∀ {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian)
                (hY : Y.IsHermitian), X = Y → eigAsc X hX = eigAsc Y hY := by
              rintro X _ hX hY rfl; rfl
            constructor
            · rintro ⟨hB, a, b, hab, hle⟩
              refine ⟨a, b, hab, hB, ?_⟩
              have heq := hsub_e (hsymH B) hB (hsym hB)
              rwa [heq]
            · rintro ⟨a, b, hab, hB, hle⟩
              refine ⟨hB, a, b, hab, ?_⟩
              have heq := hsub_e (hsymH B) hB (hsym hB)
              rwa [heq] at hle
          rw [hS_eq]
          refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
            MeasurableSet.iUnion fun _ ↦ hH_meas.inter ?_
          have hmeas_sym : Measurable symMat := by
            rw [Matrix.measurable_iff]; intro i j
            simp only [symMat, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
              smul_eq_mul]
            have h1 : Measurable (fun x : Matrix (Fin N) (Fin N) ℂ ↦ x i j) :=
              (measurable_pi_apply j).comp (measurable_pi_apply i)
            have h2 : Measurable (fun x : Matrix (Fin N) (Fin N) ℂ ↦ star (x j i)) :=
              continuous_star.measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply j))
            exact measurable_const.mul (h1.add h2)
          have hmeas_e := measurable_eigAsc_of_measurable hmeas_sym hsymH
          exact measurableSet_le
            (((measurable_pi_apply b).comp hmeas_e).sub ((measurable_pi_apply a).comp hmeas_e))
            measurable_const
        have hm_ou : Measurable (fun g : Fin N × Fin N → ℝ ↦
            matrixOUMix (1 - (1 - δ) ^ k) A₀ g) := by
          rw [Matrix.measurable_iff]; intro i j
          simp only [matrixOUMix_apply]
          exact measurable_const.add
            (measurable_const.mul (measurable_gaussianEnsemble_two_apply N i j))
        have hlaw := congrArg (fun ν ↦ ν S) hmap
        rw [Measure.map_apply (measurable_matrixOUChain K δ A₀ k) hS_meas,
          Measure.map_apply hm_ou hS_meas] at hlaw
        have hpre1 : {g : Fin K → Fin N × Fin N → ℝ | ∃ a b : Fin N, a < b ∧
            eigAsc (matrixOUChain δ (extendNoise g) A₀ k)
              (isHermitian_matrixOUChain δ _ hA₀ k) b -
            eigAsc (matrixOUChain δ (extendNoise g) A₀ k)
              (isHermitian_matrixOUChain δ _ hA₀ k) a ≤ r} =
            (fun g ↦ matrixOUChain δ (extendNoise g) A₀ k) ⁻¹' S := by
          ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
          exact ⟨fun h ↦ ⟨isHermitian_matrixOUChain δ _ hA₀ k, h⟩, fun ⟨_, h⟩ ↦ h⟩
        have hpre2 : (fun g ↦ matrixOUMix (1 - (1 - δ) ^ k) A₀ g) ⁻¹' S =
            {g | ∃ a b : Fin N, a < b ∧
              eigAsc (matrixOUMix (1 - (1 - δ) ^ k) A₀ g)
                (isHermitian_matrixOUMix _ hA₀ g) b -
              eigAsc (matrixOUMix (1 - (1 - δ) ^ k) A₀ g)
                (isHermitian_matrixOUMix _ hA₀ g) a ≤ r} := by
          ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨isHermitian_matrixOUMix _ hA₀ g, h⟩⟩
        rw [hpre1, Measure.real, hlaw, hpre2]
        exact hrep A₀ hA₀ hA₀_frob hA₀_gap (1 - (1 - δ) ^ k) (hu_mem k hk) r hr
      set R_f : ℝ := r₀ ^ (-(1 : ℝ) / 8)
      have hfrob_step : ∀ k ≤ K,
          μ.real {g | 2 * M + 2 * R_f ^ 2 <
            beyFrobSq (matrixOUChain δ (extendNoise g) A₀ k)} ≤
          C_frob * r₀ ^ ((5 : ℝ) / 2) := by
        intro k hk
        let S_f : Set (Matrix (Fin N) (Fin N) ℂ) := {B | 2 * M + 2 * R_f ^ 2 < beyFrobSq B}
        have hSf_meas : MeasurableSet S_f :=
          measurableSet_lt measurable_const measurable_frobNormSq
        have hm_ou : Measurable (fun g : Fin N × Fin N → ℝ ↦
            matrixOUMix (1 - (1 - δ) ^ k) A₀ g) := by
          rw [Matrix.measurable_iff]; intro i j
          simp only [matrixOUMix_apply]
          exact measurable_const.add
            (measurable_const.mul (measurable_gaussianEnsemble_two_apply N i j))
        have hlaw := congrArg (fun ν ↦ ν S_f)
          (map_matrixOUChain_eq_matrixOUMix hδ0.le (by linarith only [hδ1]) A₀ hk)
        rw [Measure.map_apply (measurable_matrixOUChain K δ A₀ k) hSf_meas,
          Measure.map_apply hm_ou hSf_meas] at hlaw
        have hsub_f : (fun g ↦ matrixOUMix (1 - (1 - δ) ^ k) A₀ g) ⁻¹' S_f ⊆
            {g | R_f ^ 2 < beyFrobSq (gueMat g)} := by
          intro g hg
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_f] at hg ⊢
          set u : ℝ := 1 - (1 - δ) ^ k
          have ⟨hu0, hu1⟩ := hu_mem k hk
          have heq : matrixOUMix u A₀ g =
              ((Real.sqrt (1 - u) : ℝ) : ℂ) • A₀ +
                ((Real.sqrt u / Real.sqrt N : ℝ) : ℂ) • gueMat g := by
            rw [matrixOUMix_def, gaussianEnsemble_two_eq_smul_gueMat, smul_smul]
            congr 1; simp only [← Complex.ofReal_mul, div_eq_mul_inv]
          have h1 := frobNormSq_add_smul_le (((Real.sqrt (1 - u) : ℝ) : ℂ) • A₀) (gueMat g)
            (Real.sqrt u / Real.sqrt N)
          rw [← heq, frobNormSq_smul_real, Real.sq_sqrt (by linarith only [hu1]),
            div_pow, Real.sq_sqrt hu0, Real.sq_sqrt hN_pos.le] at h1
          have h2 : (1 - u) * beyFrobSq A₀ ≤ M := by
            have hnn : 0 ≤ beyFrobSq A₀ := by
              rw [frobNormSq_def]
              exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
            nlinarith only [hu0, hnn, hA₀_frob]
          have h3 : (u / (N : ℝ)) * beyFrobSq (gueMat g) ≤ beyFrobSq (gueMat g) := by
            have hdiv : u / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith only [hu1, hN_ge1])
            have hnn : 0 ≤ beyFrobSq (gueMat g) := by
              rw [frobNormSq_def]
              exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
            nlinarith only [hdiv, hnn]
          linarith only [hg, h1, h2, h3]
        change μ.real ((fun g ↦ matrixOUChain δ (extendNoise g) A₀ k) ⁻¹' S_f) ≤ _
        rw [Measure.real, hlaw]
        have hpb := (measureReal_mono hsub_f).trans (prob_frobNormSq_gueMat_gt_le (N := N) R_f)
        have hRf_sq : -(R_f ^ 2) / 4 = -((1 / 4 : ℝ) * r₀ ^ (-(1 : ℝ) / 4)) := by
          dsimp only [R_f]
          rw [← Real.rpow_natCast (r₀ ^ (-(1 : ℝ) / 8)) 2, ← Real.rpow_mul hr0.le]
          ring_nf
        rw [hRf_sq] at hpb
        exact hpb.trans (by
          have hexp := exp_neg_mul_rpow_le (c := (1 / 4 : ℝ)) (by norm_num) hr0
          dsimp only [C_frob]
          have hnn : 0 ≤ (Real.sqrt 2) ^ (N ^ 2) := by positivity
          calc (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((1 / 4 : ℝ) * r₀ ^ (-(1 : ℝ) / 4)))
              ≤ (Real.sqrt 2) ^ (N ^ 2) *
                  (((Nat.factorial 10 : ℝ) / (1 / 4 : ℝ) ^ 10) * r₀ ^ ((5 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left hexp hnn
            _ = _ := by ring)
      set w : ℝ := r₀ ^ ((9 : ℝ) / 4) / B_w
      have hw_pos : 0 < w := by positivity
      have hw_le_half : w ≤ 1 / 2 := by
        dsimp only [w]
        rw [div_le_iff₀ hBw_pos]
        have hle1 : r₀ ^ ((9 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
        linarith only [hle1, hBw_ge2]
      have hr_pow_ge1 : 1 ≤ r₀ ^ (-(9 : ℝ) / 4) := by
        have h1 : r₀ ^ ((9 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
        have hpos : 0 < r₀ ^ ((9 : ℝ) / 4) := Real.rpow_pos_of_pos hr0 _
        rw [show (-(9 : ℝ) / 4) = -((9 : ℝ) / 4) by norm_num, Real.rpow_neg hr0.le]
        exact one_le_inv₀ hpos |>.mpr h1
      have hmul_rpow : r₀ ^ (-(9 : ℝ) / 4) * r₀ ^ ((5 : ℝ) / 2) = r₀ ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hr0]; congr 1; norm_num
      by_cases hwδ : w < δ
      · have hK_lt : (K : ℝ) < B_w * r₀ ^ (-(9 : ℝ) / 4) := by
          have h1 : (K : ℝ) * w ≤ (K : ℝ) * δ :=
            mul_le_mul_of_nonneg_left hwδ.le (Nat.cast_nonneg _)
          have h2 : (K : ℝ) * w ≤ 1 / 2 := h1.trans hKδ
          have h3 : (K : ℝ) ≤ (1 / 2) / w := (le_div_iff₀ hw_pos).mpr h2
          have h4 : (1 / 2) / w = (B_w / 2) * r₀ ^ (-(9 : ℝ) / 4) := by
            dsimp only [w]
            rw [div_div_eq_mul_div, show (-(9 : ℝ) / 4) = -((9 : ℝ) / 4) by norm_num,
              Real.rpow_neg hr0.le, div_eq_mul_inv]
            ring
          rw [h4] at h3
          have hpos : 0 < B_w * r₀ ^ (-(9 : ℝ) / 4) := by positivity
          linarith only [h3, hpos]
        have hsub : F_ou ⁻¹' BadTr ⊆ ⋃ k : Fin (K + 1),
            {g | ∃ a b : Fin N, a < b ∧
              eigAsc (matrixOUChain δ (extendNoise g) A₀ k.val)
                (isHermitian_matrixOUChain δ _ hA₀ k.val) b -
              eigAsc (matrixOUChain δ (extendNoise g) A₀ k.val)
                (isHermitian_matrixOUChain δ _ hA₀ k.val) a ≤ r₀} := by
          intro g hg; rcases hg with ⟨k, a, b, hab, hle⟩
          exact Set.mem_iUnion.mpr ⟨k, a, b, hab, hle⟩
        calc (μ (F_ou ⁻¹' BadTr)).toReal
            = μ.real (F_ou ⁻¹' BadTr) := rfl
          _ ≤ μ.real (⋃ k : Fin (K + 1), _) := measureReal_mono hsub
          _ ≤ ∑ k : Fin (K + 1), μ.real _ := measureReal_iUnion_fintype_le _
          _ ≤ ∑ _k : Fin (K + 1), C_rep * r₀ ^ ((5 : ℝ) / 2) :=
              Finset.sum_le_sum fun k _ ↦ hgap_step k.val (Nat.lt_succ_iff.mp k.isLt) r₀ ⟨hr0, hr1⟩
          _ = ((K + 1 : ℕ) : ℝ) * (C_rep * r₀ ^ ((5 : ℝ) / 2)) := by simp
          _ ≤ ((B_w + 1) * r₀ ^ (-(9 : ℝ) / 4)) * (C_rep * r₀ ^ ((5 : ℝ) / 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              push_cast; linarith only [hK_lt, hr_pow_ge1]
          _ = ((B_w + 1) * C_rep) * r₀ ^ ((1 : ℝ) / 4) := by
              rw [show ((B_w + 1) * r₀ ^ (-(9 : ℝ) / 4)) * (C_rep * r₀ ^ ((5 : ℝ) / 2)) =
                ((B_w + 1) * C_rep) * (r₀ ^ (-(9 : ℝ) / 4) * r₀ ^ ((5 : ℝ) / 2)) by ring,
                hmul_rpow]
          _ ≤ C_big * r₀ ^ ((1 : ℝ) / 4) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hr0 _).le
              refine le_trans ?_ (le_max_right _ _)
              have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) :=
                Real.one_le_rpow (by norm_num) (by norm_num)
              have hnn1 : 0 ≤ C_frob := by positivity
              have hnn2 : 0 ≤ C_noise := by positivity
              exact mul_le_mul_of_nonneg_left
                (by nlinarith only [hCrep_pos, h2ge1, hnn1, hnn2]) (by linarith only [hBw_pos])
      · push Not at hwδ
        let L : ℕ := Nat.floor (w / δ)
        have hL_ge1 : 1 ≤ L :=
          Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ((one_le_div hδ0).mpr hwδ)).ne'
        have hLδ_le : (L : ℝ) * δ ≤ w := (le_div_iff₀ hδ0).mp (Nat.floor_le (by positivity))
        have hLδ_ge : w / 2 ≤ (L : ℝ) * δ := by
          have hlt : w / δ < (L : ℝ) + 1 := Nat.lt_floor_add_one _
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
          have hmul := (div_le_iff₀ hδ0).mp (show w / δ ≤ 2 * (L : ℝ) by linarith only [hlt, hL1])
          linarith only [hmul]
        let Q : ℕ := K / L
        have hQ_le : (Q : ℝ) ≤ B_w * r₀ ^ (-(9 : ℝ) / 4) := by
          have hreal : (Q : ℝ) * (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.div_mul_le_self K L
          have hQL : (Q : ℝ) * ((L : ℝ) * δ) ≤ (K : ℝ) * δ := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hreal hδ0.le
          have h1 : (Q : ℝ) * (w / 2) ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_left hLδ_ge (Nat.cast_nonneg _)).trans (hQL.trans hKδ)
          have h2 : (Q : ℝ) * w ≤ 1 := by linarith only [h1]
          have h3 : (Q : ℝ) ≤ 1 / w := (le_div_iff₀ hw_pos).mpr h2
          have h4 : 1 / w = B_w * r₀ ^ (-(9 : ℝ) / 4) := by
            dsimp only [w]
            rw [one_div_div, div_eq_mul_inv, show (-(9 : ℝ) / 4) = -((9 : ℝ) / 4) by norm_num,
              Real.rpow_neg hr0.le]
          exact h3.trans_eq h4
        let BadWin : Fin (Q + 1) → Set (Fin K → Fin N × Fin N → ℝ) := fun q ↦
          let k₀ := q.val * L
          let Lq := min L (K - k₀)
          {g | ∃ a b : Fin N, a < b ∧
            eigAsc (matrixOUChain δ (extendNoise g) A₀ k₀)
              (isHermitian_matrixOUChain δ _ hA₀ k₀) b -
            eigAsc (matrixOUChain δ (extendNoise g) A₀ k₀)
              (isHermitian_matrixOUChain δ _ hA₀ k₀) a ≤ 2 * r₀} ∪
          {g | 2 * M + 2 * R_f ^ 2 < beyFrobSq (matrixOUChain δ (extendNoise g) A₀ k₀)} ∪
          {g | ∃ m ≤ Lq,
            r₀ / 4 < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
              ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                gaussianEnsemble 2 N (extendNoise g (k₀ + j))‖}
        have hsub : F_ou ⁻¹' BadTr ⊆ ⋃ q : Fin (Q + 1), BadWin q := by
          intro g hg
          by_contra hnot
          simp only [Set.mem_iUnion, not_exists] at hnot
          rcases hg with ⟨k, a, b, hab, hle⟩
          have hk_le : k.val ≤ K := Nat.lt_succ_iff.mp k.isLt
          let q : Fin (Q + 1) := ⟨k.val / L, Nat.lt_succ_of_le (Nat.div_le_div_right hk_le)⟩
          have hgood := hnot q
          simp only [BadWin, Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and,
            not_le, not_lt] at hgood
          rcases hgood with ⟨⟨hgap_q, hfrob_q⟩, hnoise_q⟩
          let k₀ : ℕ := q.val * L
          let m : ℕ := k.val % L
          have hkm : k₀ + m = k.val := by
            dsimp only [k₀, m, q]; rw [mul_comm]; exact Nat.div_add_mod k.val L
          have hm_le : m ≤ min L (K - k₀) := le_min (Nat.mod_lt k.val (by omega)).le (by omega)
          have hmδ : (m : ℝ) * δ ≤ w := by
            have hmL : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans hm_le (min_le_left _ _)
            exact (mul_le_mul_of_nonneg_right hmL hδ0.le).trans hLδ_le
          have htot := noncollision_window_det hM hδ0 hδ1 hr0 hr1 hA₀ hmδ hgap_q hfrob_q
            (hnoise_q m hm_le) a b hab
          have hsub_e : ∀ {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian)
              (hY : Y.IsHermitian), X = Y → eigAsc X hX = eigAsc Y hY := by
            rintro X _ hX hY rfl; rfl
          have hsame : F_ou g k = eigAsc
              (matrixOUChain δ (extendNoise g) A₀ (k₀ + m))
              (isHermitian_matrixOUChain δ _ hA₀ (k₀ + m)) :=
            hsub_e _ _ (congrArg (matrixOUChain δ (extendNoise g) A₀) hkm.symm)
          rw [hsame] at hle
          exact not_lt_of_ge hle htot
        have hwin_bd : ∀ q : Fin (Q + 1),
            μ.real (BadWin q) ≤
              (C_rep * (2 : ℝ) ^ ((5 : ℝ) / 2) + C_frob + C_noise) * r₀ ^ ((5 : ℝ) / 2) := by
          intro q
          let k₀ : ℕ := q.val * L
          let Lq : ℕ := min L (K - k₀)
          have hk₀_le : k₀ ≤ K :=
            (Nat.mul_le_mul_right L (Nat.lt_succ_iff.mp q.isLt)).trans (Nat.div_mul_le_self K L)
          have h1 : μ.real {g | ∃ a b : Fin N, a < b ∧
              eigAsc (matrixOUChain δ (extendNoise g) A₀ k₀)
                (isHermitian_matrixOUChain δ _ hA₀ k₀) b -
              eigAsc (matrixOUChain δ (extendNoise g) A₀ k₀)
                (isHermitian_matrixOUChain δ _ hA₀ k₀) a ≤ 2 * r₀} ≤
              C_rep * (2 : ℝ) ^ ((5 : ℝ) / 2) * r₀ ^ ((5 : ℝ) / 2) := by
            have hr2 : 2 * r₀ ∈ Set.Ioc (0 : ℝ) 1 :=
              ⟨by linarith only [hr0], by linarith only [hr_big]⟩
            have h := hgap_step k₀ hk₀_le (2 * r₀) hr2
            rwa [Real.mul_rpow (by norm_num) hr0.le, ← mul_assoc] at h
          have h2 := hfrob_step k₀ hk₀_le
          have h3 : μ.real {g | ∃ m ≤ Lq,
              r₀ / 4 < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
                ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                  gaussianEnsemble 2 N (extendNoise g (k₀ + j))‖} ≤
              C_noise * r₀ ^ ((5 : ℝ) / 2) := by
            by_cases hLq0 : Lq = 0
            · have hempty : {g : Fin K → Fin N × Fin N → ℝ | ∃ m ≤ Lq,
                  r₀ / 4 < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
                    ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                      gaussianEnsemble 2 N (extendNoise g (k₀ + j))‖} = ∅ := by
                ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
                  not_exists, not_and, hLq0, Nat.le_zero]
                rintro m rfl
                simp only [Finset.range_zero, Finset.sum_empty, smul_zero, norm_zero, not_lt]
                linarith only [hr0]
              rw [hempty, measureReal_empty]; positivity
            · have hLq_ge1 : 1 ≤ Lq := Nat.one_le_iff_ne_zero.mpr hLq0
              have hk₀Lq : k₀ + Lq ≤ K := by dsimp only [Lq]; omega
              have hLqδ_le : (Lq : ℝ) * δ ≤ w := by
                have hle : (Lq : ℝ) ≤ (L : ℝ) := by exact_mod_cast min_le_left L (K - k₀)
                exact (mul_le_mul_of_nonneg_right hle hδ0.le).trans hLδ_le
              have hpb := prob_matrixOUChain_noise_window_gt_le (N := N) (by omega) hLq_ge1
                hk₀Lq hδ0 (hLqδ_le.trans hw_le_half) (by positivity : 0 < r₀ / 4)
              rw [neg_div] at hpb
              have hexp_le : Real.exp (-((r₀ / 4) ^ 2 / (4 * (N : ℝ) * (Lq : ℝ) * δ))) ≤
                  Real.exp (-(c_noise * r₀ ^ (-(1 : ℝ) / 4))) := by
                refine Real.exp_le_exp.mpr (neg_le_neg ?_)
                have hden_le : 4 * (N : ℝ) * (Lq : ℝ) * δ ≤ 4 * (N : ℝ) * w := by
                  rw [mul_assoc (4 * (N : ℝ))]
                  exact mul_le_mul_of_nonneg_left hLqδ_le (by positivity)
                have hdiv_ge : (r₀ / 4) ^ 2 / (4 * (N : ℝ) * w) ≤
                    (r₀ / 4) ^ 2 / (4 * (N : ℝ) * (Lq : ℝ) * δ) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
                have heq : (r₀ / 4) ^ 2 / (4 * (N : ℝ) * w) =
                    c_noise * r₀ ^ (-(1 : ℝ) / 4) := by
                  dsimp only [w, c_noise]
                  have hr2 : r₀ ^ 2 / r₀ ^ ((9 : ℝ) / 4) = r₀ ^ (-(1 : ℝ) / 4) := by
                    rw [← Real.rpow_natCast r₀ 2, ← Real.rpow_sub hr0]; congr 1; norm_num
                  calc (r₀ / 4) ^ 2 / (4 * (N : ℝ) * (r₀ ^ ((9 : ℝ) / 4) / B_w))
                      = (B_w / (64 * (N : ℝ))) * (r₀ ^ 2 / r₀ ^ ((9 : ℝ) / 4)) := by
                        field_simp [hN_pos.ne', hBw_pos.ne',
                          (Real.rpow_pos_of_pos hr0 _).ne']; ring
                    _ = B_w / (64 * (N : ℝ)) * r₀ ^ (-(1 : ℝ) / 4) := by rw [hr2]
                linarith only [hdiv_ge, heq]
              have hpoly := exp_neg_mul_rpow_le hcnoise_pos hr0
              calc μ.real _ ≤ 2 * (N : ℝ) ^ 2 *
                    Real.exp (-((r₀ / 4) ^ 2 / (4 * (N : ℝ) * (Lq : ℝ) * δ))) := hpb
                _ ≤ 2 * (N : ℝ) ^ 2 *
                    (((Nat.factorial 10 : ℝ) / c_noise ^ 10) * r₀ ^ ((5 : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_left (hexp_le.trans hpoly) (by positivity)
                _ = C_noise * r₀ ^ ((5 : ℝ) / 2) := by dsimp only [C_noise]; ring
          dsimp only [BadWin]
          exact (measureReal_union_le _ _).trans (add_le_add
            ((measureReal_union_le _ _).trans (add_le_add h1 h2)) h3) |>.trans_eq (by ring)
        calc (μ (F_ou ⁻¹' BadTr)).toReal
            = μ.real (F_ou ⁻¹' BadTr) := rfl
          _ ≤ μ.real (⋃ q : Fin (Q + 1), BadWin q) := measureReal_mono hsub
          _ ≤ ∑ q : Fin (Q + 1), μ.real (BadWin q) := measureReal_iUnion_fintype_le _
          _ ≤ ∑ _q : Fin (Q + 1),
                (C_rep * (2 : ℝ) ^ ((5 : ℝ) / 2) + C_frob + C_noise) * r₀ ^ ((5 : ℝ) / 2) :=
              Finset.sum_le_sum fun q _ ↦ hwin_bd q
          _ = ((Q + 1 : ℕ) : ℝ) *
                ((C_rep * (2 : ℝ) ^ ((5 : ℝ) / 2) + C_frob + C_noise) * r₀ ^ ((5 : ℝ) / 2)) := by
              simp
          _ ≤ ((B_w + 1) * r₀ ^ (-(9 : ℝ) / 4)) *
                ((C_rep * (2 : ℝ) ^ ((5 : ℝ) / 2) + C_frob + C_noise) * r₀ ^ ((5 : ℝ) / 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              push_cast; linarith only [hQ_le, hr_pow_ge1]
          _ = ((B_w + 1) * (C_rep * (2 : ℝ) ^ ((5 : ℝ) / 2) + C_frob + C_noise)) *
                r₀ ^ ((1 : ℝ) / 4) := by
              rw [show ((B_w + 1) * r₀ ^ (-(9 : ℝ) / 4)) *
                  ((C_rep * (2 : ℝ) ^ ((5 : ℝ) / 2) + C_frob + C_noise) * r₀ ^ ((5 : ℝ) / 2)) =
                ((B_w + 1) * (C_rep * (2 : ℝ) ^ ((5 : ℝ) / 2) + C_frob + C_noise)) *
                  (r₀ ^ (-(9 : ℝ) / 4) * r₀ ^ ((5 : ℝ) / 2)) by ring, hmul_rpow]
          _ ≤ C_big * r₀ ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hr0 _).le
  · refine ⟨1, zero_lt_one, fun x₀ _ _ _ K δ _ _ _ r₀ ⟨hr0, _⟩ ↦ ?_⟩
    have hempty : {g : Fin K → Fin N × Fin N → ℝ |
        ¬ ∀ k ≤ K, ∀ a b : Fin N, a < b →
          r₀ < dysonChain δ (extendNoise g) x₀ k b -
            dysonChain δ (extendNoise g) x₀ k a} = ∅ := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro k _ a b hab; omega
    rw [hempty, measureReal_empty]; positivity

end DysonConditionedAndNoncollision

/-! ### Section 2: Bulk far-field principal-value drift bound -/

section PrincipalValueDrift

private lemma cdf_semicircle_sub_le_pv {a b : ℝ} (hab : a ≤ b) :
    cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a ≤ (b - a) / Real.pi := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (cdf (semicircleReal 0 1)) (stdSemicircleDensity x) x :=
    fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_stdSemicircleDensity.intervalIntegrable a b)]
  calc ∫ x in a..b, stdSemicircleDensity x
      ≤ ∫ _x in a..b, Real.pi⁻¹ :=
        intervalIntegral.integral_mono_on hab
          (continuous_stdSemicircleDensity.intervalIntegrable a b) intervalIntegrable_const
          fun x _ ↦ stdSemicircleDensity_le_inv_pi x
    _ = (b - a) / Real.pi := by
        rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

private lemma cdf_semicircle_sub_ge_pv {κ a b : ℝ}
    (ha : -2 + κ ≤ a) (hb : b ≤ 2 - κ) (hab : a ≤ b) :
    stdSemicircleDensity (2 - κ) * (b - a) ≤
      cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (cdf (semicircleReal 0 1)) (stdSemicircleDensity x) x :=
    fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_stdSemicircleDensity.intervalIntegrable a b)]
  calc stdSemicircleDensity (2 - κ) * (b - a)
      = ∫ _x in a..b, stdSemicircleDensity (2 - κ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in a..b, stdSemicircleDensity x := by
          refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (continuous_stdSemicircleDensity.intervalIntegrable a b) fun x hx ↦ ?_
          rw [stdSemicircleDensity_def, stdSemicircleDensity_def]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
          have h1 : |x| ≤ 2 - κ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have h2 : |x| ^ 2 ≤ (2 - κ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2; linarith

/-- Elementary Lipschitz bound for `stdSemicircleDensity` on the bulk interval `[-2 + κ, 2 - κ]`. -/
theorem stdSemicircleDensity_lipschitz_on_bulk {κ : ℝ} (hκ0 : 0 < κ) (hκ2 : κ < 2)
    {a b : ℝ} (ha : a ∈ Set.Icc (-2 + κ) (2 - κ)) (hb : b ∈ Set.Icc (-2 + κ) (2 - κ)) :
    |stdSemicircleDensity a - stdSemicircleDensity b| ≤
      (1 / (Real.pi * Real.sqrt (κ * (4 - κ)))) * |a - b| := by
  have ha_abs : |a| ≤ 2 - κ := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  have hb_abs : |b| ≤ 2 - κ := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
  have ha_sq : κ * (4 - κ) ≤ 4 - a ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg a) ha_abs 2
    rw [sq_abs] at h; nlinarith
  have hb_sq : κ * (4 - κ) ≤ 4 - b ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg b) hb_abs 2
    rw [sq_abs] at h; nlinarith
  have hrad_pos : 0 < κ * (4 - κ) := mul_pos hκ0 (by linarith)
  have hrt_a : Real.sqrt (κ * (4 - κ)) ≤ Real.sqrt (4 - a ^ 2) := Real.sqrt_le_sqrt ha_sq
  have hrt_b : Real.sqrt (κ * (4 - κ)) ≤ Real.sqrt (4 - b ^ 2) := Real.sqrt_le_sqrt hb_sq
  have hsum_ge : 2 * Real.sqrt (κ * (4 - κ)) ≤ Real.sqrt (4 - a ^ 2) + Real.sqrt (4 - b ^ 2) := by
    linarith
  have hsum_pos : 0 < Real.sqrt (4 - a ^ 2) + Real.sqrt (4 - b ^ 2) :=
    lt_of_lt_of_le (by positivity) hsum_ge
  have hdiff_sq : (Real.sqrt (4 - a ^ 2) - Real.sqrt (4 - b ^ 2)) *
      (Real.sqrt (4 - a ^ 2) + Real.sqrt (4 - b ^ 2)) = (b - a) * (a + b) := by
    have h1 : Real.sqrt (4 - a ^ 2) ^ 2 = 4 - a ^ 2 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (4 - b ^ 2) ^ 2 = 4 - b ^ 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have hrt_diff : |Real.sqrt (4 - a ^ 2) - Real.sqrt (4 - b ^ 2)| ≤
      (2 / Real.sqrt (κ * (4 - κ))) * |a - b| := by
    have habs : |Real.sqrt (4 - a ^ 2) - Real.sqrt (4 - b ^ 2)| *
        (Real.sqrt (4 - a ^ 2) + Real.sqrt (4 - b ^ 2)) = |b - a| * |a + b| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff_sq, abs_mul]
    have hab_le : |a + b| ≤ 4 := by
      calc |a + b| ≤ |a| + |b| := abs_add_le a b
        _ ≤ (2 - κ) + (2 - κ) := add_le_add ha_abs hb_abs
        _ ≤ 4 := by linarith
    have hmul : |Real.sqrt (4 - a ^ 2) - Real.sqrt (4 - b ^ 2)| *
        (2 * Real.sqrt (κ * (4 - κ))) ≤ 4 * |a - b| := by
      calc |Real.sqrt (4 - a ^ 2) - Real.sqrt (4 - b ^ 2)| * (2 * Real.sqrt (κ * (4 - κ)))
          ≤ |Real.sqrt (4 - a ^ 2) - Real.sqrt (4 - b ^ 2)| *
              (Real.sqrt (4 - a ^ 2) + Real.sqrt (4 - b ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
        _ = |b - a| * |a + b| := habs
        _ = |a - b| * |a + b| := by rw [abs_sub_comm]
        _ ≤ |a - b| * 4 := mul_le_mul_of_nonneg_left hab_le (abs_nonneg _)
        _ = 4 * |a - b| := mul_comm _ _
    have hdiv := (le_div_iff₀ (show (0 : ℝ) < 2 * Real.sqrt (κ * (4 - κ)) by positivity)).mpr hmul
    exact hdiv.trans_eq (by ring)
  rw [stdSemicircleDensity_def, stdSemicircleDensity_def, ← mul_sub, abs_mul,
    abs_of_pos (show (0 : ℝ) < (2 * Real.pi)⁻¹ by positivity)]
  calc (2 * Real.pi)⁻¹ * |Real.sqrt (4 - a ^ 2) - Real.sqrt (4 - b ^ 2)|
      ≤ (2 * Real.pi)⁻¹ * ((2 / Real.sqrt (κ * (4 - κ))) * |a - b|) :=
        mul_le_mul_of_nonneg_left hrt_diff (by positivity)
    _ = (1 / (Real.pi * Real.sqrt (κ * (4 - κ)))) * |a - b| := by
        field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hrad_pos).ne']

/-- **Uniform-in-`h` symmetric principal-value cancellation for semicircle quantiles**:
for any `κ ∈ (0, 2)` and any `u, h` such that `u - h, u + h ∈ (0, 1)` and their quantiles lie
in `[-2 + κ, 2 - κ]`,
`|(γ(u) - γ(u + h))⁻¹ + (γ(u) - γ(u - h))⁻¹| ≤ 2 / (π³ √(κ (4 - κ)) ρ(2 - κ)³)`. -/
theorem semicircle_quantile_pair_cancellation_le {κ u h : ℝ}
    (hκ0 : 0 < κ) (hκ2 : κ < 2) (hh : 0 < h)
    (hu_lo : u - h ∈ Set.Ioo (0 : ℝ) 1) (hu_hi : u + h ∈ Set.Ioo (0 : ℝ) 1)
    (hγ_lo : semicircleQuantile (u - h) ∈ Set.Icc (-2 + κ) (2 - κ))
    (hγ_hi : semicircleQuantile (u + h) ∈ Set.Icc (-2 + κ) (2 - κ)) :
    |(semicircleQuantile u - semicircleQuantile (u + h))⁻¹ +
      (semicircleQuantile u - semicircleQuantile (u - h))⁻¹| ≤
      2 / (Real.pi ^ 3 * Real.sqrt (κ * (4 - κ)) * stdSemicircleDensity (2 - κ) ^ 3) := by
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu_lo.1], by linarith [hu_hi.2]⟩
  set γ₀ := semicircleQuantile u
  set γ_p := semicircleQuantile (u + h)
  set γ_m := semicircleQuantile (u - h)
  set cρ := stdSemicircleDensity (2 - κ)
  set C_L := 1 / (Real.pi * Real.sqrt (κ * (4 - κ)))
  have hcρ_pos : 0 < cρ := stdSemicircleDensity_pos_iff.mpr ⟨by linarith, by linarith⟩
  have hCL_pos : 0 < C_L := by
    dsimp only [C_L]; exact div_pos one_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by nlinarith)))
  have hlt_m : γ_m < γ₀ := strictMonoOn_semicircleQuantile hu_lo hu (by linarith)
  have hlt_p : γ₀ < γ_p := strictMonoOn_semicircleQuantile hu hu_hi (by linarith)
  have hγ₀_mem : γ₀ ∈ Set.Icc (-2 + κ) (2 - κ) :=
    ⟨le_trans hγ_lo.1 hlt_m.le, le_trans hlt_p.le hγ_hi.2⟩
  have hcdf_p : cdf (semicircleReal 0 1) γ_p - cdf (semicircleReal 0 1) γ₀ = h := by
    rw [cdf_semicircleQuantile hu_hi, cdf_semicircleQuantile hu]; ring
  have hcdf_m : cdf (semicircleReal 0 1) γ₀ - cdf (semicircleReal 0 1) γ_m = h := by
    rw [cdf_semicircleQuantile hu, cdf_semicircleQuantile hu_lo]; ring
  have hdp_lo : Real.pi * h ≤ γ_p - γ₀ := by
    have h1 := cdf_semicircle_sub_le_pv hlt_p.le
    rw [hcdf_p, le_div_iff₀ Real.pi_pos] at h1; linarith
  have hdm_lo : Real.pi * h ≤ γ₀ - γ_m := by
    have h1 := cdf_semicircle_sub_le_pv hlt_m.le
    rw [hcdf_m, le_div_iff₀ Real.pi_pos] at h1; linarith
  have hdp_hi : γ_p - γ₀ ≤ h / cρ := by
    have h1 := cdf_semicircle_sub_ge_pv hγ₀_mem.1 hγ_hi.2 hlt_p.le
    rw [hcdf_p] at h1; exact (le_div_iff₀ hcρ_pos).mpr (by linarith)
  have hdm_hi : γ₀ - γ_m ≤ h / cρ := by
    have h1 := cdf_semicircle_sub_ge_pv hγ_lo.1 hγ₀_mem.2 hlt_m.le
    rw [hcdf_m] at h1; exact (le_div_iff₀ hcρ_pos).mpr (by linarith)
  have hint_p : ∫ t in γ₀..γ_p, stdSemicircleDensity t = h := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x)
      (continuous_stdSemicircleDensity.intervalIntegrable _ _), hcdf_p]
  have hint_m : ∫ t in γ_m..γ₀, stdSemicircleDensity t = h := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x)
      (continuous_stdSemicircleDensity.intervalIntegrable _ _), hcdf_m]
  have hrem_p : |∫ t in γ₀..γ_p, (stdSemicircleDensity t - stdSemicircleDensity γ₀)| ≤
      C_L * (γ_p - γ₀) ^ 2 := by
    have hcont : Continuous (fun t ↦ stdSemicircleDensity t - stdSemicircleDensity γ₀) :=
      continuous_stdSemicircleDensity.sub continuous_const
    calc |∫ t in γ₀..γ_p, (stdSemicircleDensity t - stdSemicircleDensity γ₀)|
        ≤ ∫ t in γ₀..γ_p, |stdSemicircleDensity t - stdSemicircleDensity γ₀| :=
          intervalIntegral.abs_integral_le_integral_abs hlt_p.le
      _ ≤ ∫ _t in γ₀..γ_p, C_L * (γ_p - γ₀) := by
          refine intervalIntegral.integral_mono_on hlt_p.le
            (hcont.abs.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
          have ht_mem : t ∈ Set.Icc (-2 + κ) (2 - κ) :=
            ⟨le_trans hγ₀_mem.1 ht.1, le_trans ht.2 hγ_hi.2⟩
          calc |stdSemicircleDensity t - stdSemicircleDensity γ₀|
              ≤ C_L * |t - γ₀| := stdSemicircleDensity_lipschitz_on_bulk hκ0 hκ2 ht_mem hγ₀_mem
            _ ≤ C_L * (γ_p - γ₀) := by
                refine mul_le_mul_of_nonneg_left ?_ hCL_pos.le
                rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      _ = C_L * (γ_p - γ₀) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hrem_m : |∫ t in γ_m..γ₀, (stdSemicircleDensity t - stdSemicircleDensity γ₀)| ≤
      C_L * (γ₀ - γ_m) ^ 2 := by
    have hcont : Continuous (fun t ↦ stdSemicircleDensity t - stdSemicircleDensity γ₀) :=
      continuous_stdSemicircleDensity.sub continuous_const
    calc |∫ t in γ_m..γ₀, (stdSemicircleDensity t - stdSemicircleDensity γ₀)|
        ≤ ∫ t in γ_m..γ₀, |stdSemicircleDensity t - stdSemicircleDensity γ₀| :=
          intervalIntegral.abs_integral_le_integral_abs hlt_m.le
      _ ≤ ∫ _t in γ_m..γ₀, C_L * (γ₀ - γ_m) := by
          refine intervalIntegral.integral_mono_on hlt_m.le
            (hcont.abs.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
          have ht_mem : t ∈ Set.Icc (-2 + κ) (2 - κ) :=
            ⟨le_trans hγ_lo.1 ht.1, le_trans ht.2 hγ₀_mem.2⟩
          calc |stdSemicircleDensity t - stdSemicircleDensity γ₀|
              ≤ C_L * |t - γ₀| := stdSemicircleDensity_lipschitz_on_bulk hκ0 hκ2 ht_mem hγ₀_mem
            _ ≤ C_L * (γ₀ - γ_m) := by
                refine mul_le_mul_of_nonneg_left ?_ hCL_pos.le
                rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
      _ = C_L * (γ₀ - γ_m) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hdiff_id : stdSemicircleDensity γ₀ * ((γ_p - γ₀) - (γ₀ - γ_m)) =
      (∫ t in γ_m..γ₀, (stdSemicircleDensity t - stdSemicircleDensity γ₀)) -
      (∫ t in γ₀..γ_p, (stdSemicircleDensity t - stdSemicircleDensity γ₀)) := by
    have hp : ∫ t in γ₀..γ_p, (stdSemicircleDensity t - stdSemicircleDensity γ₀) =
        h - stdSemicircleDensity γ₀ * (γ_p - γ₀) := by
      rw [intervalIntegral.integral_sub (continuous_stdSemicircleDensity.intervalIntegrable _ _)
        intervalIntegrable_const, hint_p, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hm : ∫ t in γ_m..γ₀, (stdSemicircleDensity t - stdSemicircleDensity γ₀) =
        h - stdSemicircleDensity γ₀ * (γ₀ - γ_m) := by
      rw [intervalIntegral.integral_sub (continuous_stdSemicircleDensity.intervalIntegrable _ _)
        intervalIntegrable_const, hint_m, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hp, hm]; ring
  have hρ₀_ge : cρ ≤ stdSemicircleDensity γ₀ := by
    dsimp only [cρ]; rw [stdSemicircleDensity_def, stdSemicircleDensity_def]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have h1 : |γ₀| ≤ 2 - κ := abs_le.mpr ⟨by linarith [hγ₀_mem.1], hγ₀_mem.2⟩
    have h2 := pow_le_pow_left₀ (abs_nonneg γ₀) h1 2
    rw [sq_abs] at h2; linarith
  have hnum_le : |(γ_p - γ₀) - (γ₀ - γ_m)| ≤ (2 * C_L / cρ ^ 3) * h ^ 2 := by
    have h1 : stdSemicircleDensity γ₀ * |(γ_p - γ₀) - (γ₀ - γ_m)| ≤
        2 * C_L * (h / cρ) ^ 2 := by
      rw [← abs_of_pos (lt_of_lt_of_le hcρ_pos hρ₀_ge), ← abs_mul, hdiff_id]
      have htri := abs_sub
        (∫ t in γ_m..γ₀, (stdSemicircleDensity t - stdSemicircleDensity γ₀))
        (∫ t in γ₀..γ_p, (stdSemicircleDensity t - stdSemicircleDensity γ₀))
      have hsq_p : (γ_p - γ₀) ^ 2 ≤ (h / cρ) ^ 2 := pow_le_pow_left₀ (by linarith) hdp_hi 2
      have hsq_m : (γ₀ - γ_m) ^ 2 ≤ (h / cρ) ^ 2 := pow_le_pow_left₀ (by linarith) hdm_hi 2
      have hCL_nn := hCL_pos.le
      nlinarith only [htri, hrem_p, hrem_m, hsq_p, hsq_m, hCL_nn]
    have h2 : |(γ_p - γ₀) - (γ₀ - γ_m)| * cρ ≤ 2 * C_L * (h / cρ) ^ 2 := by
      rw [mul_comm]; exact le_trans (mul_le_mul_of_nonneg_right hρ₀_ge (abs_nonneg _)) h1
    have h3 := (le_div_iff₀ hcρ_pos).mpr h2
    exact h3.trans_eq (by field_simp [hcρ_pos.ne'])
  have hpair_eq : (γ₀ - γ_p)⁻¹ + (γ₀ - γ_m)⁻¹ =
      ((γ_p - γ₀) - (γ₀ - γ_m)) / ((γ_p - γ₀) * (γ₀ - γ_m)) := by
    have hne1 : γ₀ - γ_p ≠ 0 := by linarith
    have hne2 : γ₀ - γ_m ≠ 0 := by linarith
    have hne3 : γ_p - γ₀ ≠ 0 := by linarith
    field_simp [hne1, hne2, hne3]; ring
  rw [hpair_eq, abs_div, abs_of_pos (mul_pos (sub_pos.mpr hlt_p) (sub_pos.mpr hlt_m))]
  have hden_ge : (Real.pi * h) ^ 2 ≤ (γ_p - γ₀) * (γ₀ - γ_m) := by
    have hpi_nn : 0 ≤ Real.pi * h := by positivity
    rw [sq]; exact mul_le_mul hdp_lo hdm_lo hpi_nn (sub_pos.mpr hlt_p).le
  calc |(γ_p - γ₀) - (γ₀ - γ_m)| / ((γ_p - γ₀) * (γ₀ - γ_m))
      ≤ ((2 * C_L / cρ ^ 3) * h ^ 2) / ((Real.pi * h) ^ 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 2 / (Real.pi ^ 3 * Real.sqrt (κ * (4 - κ)) * cρ ^ 3) := by
        dsimp only [C_L]
        have hrad_pos : 0 < Real.sqrt (κ * (4 - κ)) := Real.sqrt_pos.mpr (by nlinarith)
        field_simp [hh.ne', Real.pi_pos.ne', hcρ_pos.ne', hrad_pos.ne']

private lemma sum_inv_sq_Ioc_le {L : ℕ} (hL : 1 ≤ L) (K : ℕ) :
    ∑ m ∈ Finset.Ioc L K, ((m : ℝ) ^ 2)⁻¹ ≤ (L : ℝ)⁻¹ := by
  induction K with
  | zero =>
    have hempty : Finset.Ioc L 0 = ∅ := by ext m; simp
    rw [hempty, Finset.sum_empty]; positivity
  | succ K ih =>
    by_cases hLK : L ≤ K
    · have htel : ∑ m ∈ Finset.Ioc L (K + 1), (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) =
          (L : ℝ)⁻¹ - ((K + 1 : ℕ) : ℝ)⁻¹ := by
        clear ih
        induction K with
        | zero => omega
        | succ r ihr =>
          by_cases hLr : L ≤ r
          · rw [Finset.sum_Ioc_succ_top (by omega : L ≤ r + 1), ihr hLr]
            simp only [Nat.add_sub_cancel]; ring
          · have hreq : L = r + 1 := by omega
            subst hreq
            have hsing : Finset.Ioc (r + 1) (r + 1 + 1) = {r + 2} := by
              ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
            rw [hsing, Finset.sum_singleton]
            rfl
      have hterm : ∀ m ∈ Finset.Ioc L (K + 1),
          ((m : ℝ) ^ 2)⁻¹ ≤ ((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ := by
        intro m hm
        have hm2 : 2 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hm_pos : (0 : ℝ) < m := by positivity
        have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m); simpa using this
        rw [inv_sub_inv hm1_pos.ne' hm_pos.ne', hcast,
          show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring, one_div]
        refine inv_anti₀ (mul_pos (by linarith) hm_pos) ?_
        nlinarith
      calc ∑ m ∈ Finset.Ioc L (K + 1), ((m : ℝ) ^ 2)⁻¹
          ≤ ∑ m ∈ Finset.Ioc L (K + 1), (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) :=
            Finset.sum_le_sum hterm
        _ = (L : ℝ)⁻¹ - ((K + 1 : ℕ) : ℝ)⁻¹ := htel
        _ ≤ (L : ℝ)⁻¹ := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (K + 1))]
    · have hempty : Finset.Ioc L (K + 1) = ∅ := by ext m; simp; omega
      rw [hempty, Finset.sum_empty]; positivity

/-- **Deterministic `O(1)` bulk far-field principal-value drift bound**:
for any `κ' ∈ (0, 1/2)`, there exist `C > 0` and `N₀ ≥ 1` such that for all `N ≥ N₀`, every
monotone vector `z : Fin N → ℝ` satisfying bulk rigidity `|z a - γ_a| ≤ δ` on
`[κ'/2 · N, (1 - κ'/2) · N]` with `δ ≤ κ' / 16` and `N * δ ≤ L / 4` (`1 ≤ L`), and every bulk
index `x` with `κ' N ≤ x + 1 ≤ (1 - κ') N`,
`|(N : ℝ)⁻¹ * ∑_{y : |y - x| > L} (z x - z y)⁻¹| ≤ C`. -/
theorem abs_principal_value_sum_le_of_rigidity {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (z : Fin N → ℝ), Monotone z →
      ∀ (δ : ℝ), 0 ≤ δ → δ ≤ κ' / 16 →
      (∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
        (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
        |z a - semicircleClassicalLocation N a.rev| ≤ δ) →
      ∀ (L : ℕ), 1 ≤ L → (N : ℝ) * δ ≤ (L : ℝ) / 4 →
      ∀ (x : Fin N), κ' * (N : ℝ) ≤ (x.val : ℝ) + 1 →
        (x.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
        |(N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter
            (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ))),
            (z x - z y)⁻¹| ≤ C := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ'_half : κ' < 1 / 2 := hκ'.2
  set q_lo : ℝ := semicircleQuantile (κ' / 4)
  have hu_qlo : κ' / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hqlo_mem : q_lo ∈ Set.Ioo (-2 : ℝ) 2 := semicircleQuantile_mem_Ioo hu_qlo
  have hqlo_neg : q_lo < 0 := by
    have h0 : semicircleQuantile (1 / 2) = 0 := by
      have h := semicircleQuantile_one_sub (u := 1 / 2) ⟨by norm_num, by norm_num⟩
      norm_num at h; linarith
    rw [← h0]; exact strictMonoOn_semicircleQuantile hu_qlo ⟨by norm_num, by norm_num⟩ (by linarith)
  set κ : ℝ := 2 + q_lo
  have hκ0 : 0 < κ := by dsimp only [κ]; linarith [hqlo_mem.1]
  have hκ2 : κ < 2 := by dsimp only [κ]; linarith [hqlo_neg]
  set cρ : ℝ := stdSemicircleDensity (2 - κ)
  have hcρ_pos : 0 < cρ := stdSemicircleDensity_pos_iff.mpr ⟨by linarith, by linarith⟩
  set C_sc : ℝ := 2 / (Real.pi ^ 3 * Real.sqrt (κ * (4 - κ)) * cρ ^ 3)
  have hCsc_pos : 0 < C_sc := by
    dsimp only [C_sc]
    have hrad : 0 < Real.sqrt (κ * (4 - κ)) := Real.sqrt_pos.mpr (by nlinarith)
    positivity
  set C_tot : ℝ := 8 / κ' + C_sc + 1 / 2
  obtain ⟨N_κ, hN_κ⟩ := exists_nat_gt (16 / κ')
  refine ⟨C_tot, by positivity, max 16 N_κ, le_trans (by omega) (le_max_left _ _),
    fun N hN z hz δ hδ0 hδ_cap hrig L hL hNδ x hx1 hx2 ↦ ?_⟩
  have hN_ge16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hκN : 16 ≤ κ' * (N : ℝ) := by
    have h1 : 16 / κ' < (N : ℝ) :=
      lt_of_lt_of_le hN_κ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))
    exact ((div_lt_iff₀ hκ'_pos).mp h1).le.trans_eq (mul_comm _ _)
  let K_sym : ℕ := Nat.floor ((κ' / 4) * (N : ℝ))
  have hKsym_le : (K_sym : ℝ) ≤ (κ' / 4) * (N : ℝ) := Nat.floor_le (by positivity)
  have hKsym_ge : (κ' / 8) * (N : ℝ) ≤ (K_sym : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((κ' / 4) * (N : ℝ))
    linarith only [hlt, hκN]
  have hKsym_pos : 1 ≤ K_sym := by
    have h2 : (2 : ℝ) ≤ (K_sym : ℝ) := by linarith only [hKsym_ge, hκN]
    exact_mod_cast (show (1 : ℝ) ≤ (K_sym : ℝ) by linarith only [h2])
  have hx_sub_ge : ∀ m ≤ K_sym, (κ' / 2) * (N : ℝ) ≤ ((x.val - m : ℕ) : ℝ) + 1 := by
    intro m hm
    have hm_le_x : m ≤ x.val := by
      have hm_r : (m : ℝ) ≤ (κ' / 4) * (N : ℝ) := le_trans (Nat.cast_le.mpr hm) hKsym_le
      have hx_r : (m : ℝ) ≤ (x.val : ℝ) := by linarith only [hm_r, hx1, hκN]
      exact_mod_cast hx_r
    rw [Nat.cast_sub hm_le_x]
    have hm_r : (m : ℝ) ≤ (κ' / 4) * (N : ℝ) := le_trans (Nat.cast_le.mpr hm) hKsym_le
    linarith only [hm_r, hx1, hκN]
  have hx_add_lt : ∀ m ≤ K_sym, x.val + m < N ∧
      ((x.val + m : ℕ) : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by
    intro m hm
    have hm_r : (m : ℝ) ≤ (κ' / 4) * (N : ℝ) := le_trans (Nat.cast_le.mpr hm) hKsym_le
    have hhi : ((x.val + m : ℕ) : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by
      push_cast; linarith only [hm_r, hx2, hκN]
    have hlt_r : ((x.val + m : ℕ) : ℝ) < (N : ℝ) := by linarith only [hhi, hκN]
    exact ⟨by exact_mod_cast hlt_r, hhi⟩
  have hγ_eq : ∀ a : Fin N, semicircleClassicalLocation N a.rev =
      semicircleQuantile (((a.val : ℝ) + 1 / 2) / (N : ℝ)) := fun a ↦ by
    have hrev : (a.rev.val : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
      rw [Fin.val_rev, Nat.cast_sub a.isLt, Nat.cast_succ]; ring
    rw [semicircleClassicalLocation_def, hrev]
    congr 1; field_simp [hN_pos.ne']; ring
  have hγ_mem : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      (((a.val : ℝ) + 1 / 2) / (N : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      semicircleClassicalLocation N a.rev ∈ Set.Icc (-2 + κ) (2 - κ) := by
    intro a ha1 ha2
    have hu_lo : κ' / 4 ≤ ((a.val : ℝ) + 1 / 2) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; linarith only [ha1, hκN]
    have hu_hi : ((a.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 - κ' / 4 := by
      rw [div_le_iff₀ hN_pos]; linarith only [ha2, hκN]
    have hu_mem : ((a.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith only [hu_lo, hκ'_pos], by linarith only [hu_hi, hκ'_pos]⟩
    refine ⟨hu_mem, ?_, ?_⟩
    · rw [hγ_eq]
      have h1 := strictMonoOn_semicircleQuantile.monotoneOn hu_qlo hu_mem hu_lo
      dsimp only [κ, q_lo] at h1 ⊢; linarith only [h1]
    · rw [hγ_eq]
      have h1 := strictMonoOn_semicircleQuantile.monotoneOn hu_mem
        ⟨by linarith only [hκ'_pos, hκ'_half], by linarith only [hκ'_pos]⟩ hu_hi
      rw [semicircleQuantile_one_sub hu_qlo] at h1
      dsimp only [κ, q_lo] at h1 ⊢; linarith only [h1]
  let S_tot := Finset.univ.filter
    (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ)))
  let S_mid := S_tot.filter (fun y : Fin N ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ K_sym)
  let S_out := S_tot.filter (fun y : Fin N ↦ ¬ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ K_sym)
  have hsum_split : ∑ y ∈ S_tot, (z x - z y)⁻¹ =
      (∑ y ∈ S_mid, (z x - z y)⁻¹) + ∑ y ∈ S_out, (z x - z y)⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not S_tot _ _).symm
  -- Outer band bound: |y - x| > K_sym
  have hout_bd : |(N : ℝ)⁻¹ * ∑ y ∈ S_out, (z x - z y)⁻¹| ≤ 8 / κ' := by
    have hterm : ∀ y ∈ S_out, |(z x - z y)⁻¹| ≤ 8 / κ' := by
      intro y hy
      have hy_gt : K_sym < Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) :=
        not_le.mp (Finset.mem_filter.mp hy).2
      have hpi_ge2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      by_cases hyx : x.val < y.val
      · have hxm_lt := (hx_add_lt K_sym le_rfl).1
        let x_hi : Fin N := ⟨x.val + K_sym, hxm_lt⟩
        have hle_y : x_hi ≤ y := by
          change x.val + K_sym ≤ y.val; omega
        have hzy : z x_hi ≤ z y := hz hle_y
        have hxhi_lo : (κ' / 2) * (N : ℝ) ≤ (x_hi.val : ℝ) + 1 := by
          change (κ' / 2) * (N : ℝ) ≤ ((x.val + K_sym : ℕ) : ℝ) + 1
          push_cast; linarith only [hx1, hκN]
        have hrx := hrig x (by linarith only [hx1, hκN]) (by linarith only [hx2, hκN])
        have hrhi := hrig x_hi hxhi_lo (hx_add_lt K_sym le_rfl).2
        have hγ_gap : κ' / 4 ≤ semicircleClassicalLocation N x_hi.rev -
            semicircleClassicalLocation N x.rev := by
          have h1 := (hγ_mem x (by linarith only [hx1, hκN]) (by linarith only [hx2, hκN])).1
          have h2 := (hγ_mem x_hi hxhi_lo (hx_add_lt K_sym le_rfl).2).1
          have hlt_u : ((x.val : ℝ) + 1 / 2) / (N : ℝ) < ((x_hi.val : ℝ) + 1 / 2) / (N : ℝ) := by
            refine div_lt_div_of_pos_right ?_ hN_pos
            change (x.val : ℝ) + 1 / 2 < ((x.val + K_sym : ℕ) : ℝ) + 1 / 2
            push_cast; linarith [Nat.cast_pos (α := ℝ).mpr hKsym_pos]
          have hlt_γ := strictMonoOn_semicircleQuantile h1 h2 hlt_u
          have hcdf := cdf_semicircle_sub_le_pv hlt_γ.le
          rw [cdf_semicircleQuantile h2, cdf_semicircleQuantile h1, le_div_iff₀ Real.pi_pos] at hcdf
          have hdu : ((x_hi.val : ℝ) + 1 / 2) / (N : ℝ) - ((x.val : ℝ) + 1 / 2) / (N : ℝ) =
              (K_sym : ℝ) / (N : ℝ) := by
            change (((x.val + K_sym : ℕ) : ℝ) + 1 / 2) / (N : ℝ) -
                ((x.val : ℝ) + 1 / 2) / (N : ℝ) = _
            push_cast; field_simp [hN_pos.ne']; ring
          rw [hdu] at hcdf
          rw [hγ_eq x_hi, hγ_eq x]
          have hdiv_ge : κ' / 8 ≤ (K_sym : ℝ) / (N : ℝ) :=
            (le_div_iff₀ hN_pos).mpr (by linarith only [hKsym_ge])
          nlinarith only [hcdf, hdiv_ge, hpi_ge2, hκ'_pos]
        have hgap_z : κ' / 8 ≤ z y - z x := by
          have h1 := (abs_le.mp hrx).2
          have h2 := (abs_le.mp hrhi).1
          linarith only [hzy, h1, h2, hγ_gap, hδ_cap]
        rw [abs_inv, abs_of_neg (by linarith only [hgap_z, hκ'_pos]), neg_sub]
        exact (inv_anti₀ (by positivity) hgap_z).trans_eq (by field_simp [hκ'_pos.ne'])
      · have hle_x : K_sym ≤ x.val := by omega
        let x_lo : Fin N := ⟨x.val - K_sym, by omega⟩
        have hy_le : y ≤ x_lo := by
          change y.val ≤ x.val - K_sym; omega
        have hzy : z y ≤ z x_lo := hz hy_le
        have hrx := hrig x (by linarith only [hx1, hκN]) (by linarith only [hx2, hκN])
        have hrlo := hrig x_lo (hx_sub_ge K_sym le_rfl) (by
          change ((x.val - K_sym : ℕ) : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
          rw [Nat.cast_sub hle_x]; linarith only [hx2, hκN])
        have hγ_gap : κ' / 4 ≤ semicircleClassicalLocation N x.rev -
            semicircleClassicalLocation N x_lo.rev := by
          have h1 := (hγ_mem x (by linarith only [hx1, hκN]) (by linarith only [hx2, hκN])).1
          have h2 := (hγ_mem x_lo (hx_sub_ge K_sym le_rfl) (by
            change ((x.val - K_sym : ℕ) : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
            rw [Nat.cast_sub hle_x]; linarith only [hx2, hκN])).1
          have hlt_u : ((x_lo.val : ℝ) + 1 / 2) / (N : ℝ) < ((x.val : ℝ) + 1 / 2) / (N : ℝ) := by
            refine div_lt_div_of_pos_right ?_ hN_pos
            change ((x.val - K_sym : ℕ) : ℝ) + 1 / 2 < (x.val : ℝ) + 1 / 2
            rw [Nat.cast_sub hle_x]; linarith [Nat.cast_pos (α := ℝ).mpr hKsym_pos]
          have hlt_γ := strictMonoOn_semicircleQuantile h2 h1 hlt_u
          have hcdf := cdf_semicircle_sub_le_pv hlt_γ.le
          rw [cdf_semicircleQuantile h1, cdf_semicircleQuantile h2, le_div_iff₀ Real.pi_pos] at hcdf
          have hdu : ((x.val : ℝ) + 1 / 2) / (N : ℝ) - ((x_lo.val : ℝ) + 1 / 2) / (N : ℝ) =
              (K_sym : ℝ) / (N : ℝ) := by
            change ((x.val : ℝ) + 1 / 2) / (N : ℝ) -
                (((x.val - K_sym : ℕ) : ℝ) + 1 / 2) / (N : ℝ) = _
            rw [Nat.cast_sub hle_x]; field_simp [hN_pos.ne']; ring
          rw [hdu] at hcdf
          rw [hγ_eq x, hγ_eq x_lo]
          have hdiv_ge : κ' / 8 ≤ (K_sym : ℝ) / (N : ℝ) :=
            (le_div_iff₀ hN_pos).mpr (by linarith only [hKsym_ge])
          nlinarith only [hcdf, hdiv_ge, hpi_ge2, hκ'_pos]
        have hgap_z : κ' / 8 ≤ z x - z y := by
          have h1 := (abs_le.mp hrx).1
          have h2 := (abs_le.mp hrlo).2
          linarith only [hzy, h1, h2, hγ_gap, hδ_cap]
        rw [abs_inv, abs_of_pos (by linarith only [hgap_z, hκ'_pos])]
        exact (inv_anti₀ (by positivity) hgap_z).trans_eq (by field_simp [hκ'_pos.ne'])
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    calc (N : ℝ)⁻¹ * |∑ y ∈ S_out, (z x - z y)⁻¹|
        ≤ (N : ℝ)⁻¹ * ∑ y ∈ S_out, |(z x - z y)⁻¹| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _y ∈ S_out, (8 / κ') :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = ((S_out.card : ℝ) / (N : ℝ)) * (8 / κ') := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (8 / κ') := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one hN_pos]
          exact_mod_cast (S_out.card_le_univ.trans_eq (Fintype.card_fin N))
      _ = 8 / κ' := one_mul _
  -- Symmetric middle band: L < |y - x| ≤ K_sym
  have hmid_bd : |(N : ℝ)⁻¹ * ∑ y ∈ S_mid, (z x - z y)⁻¹| ≤ C_sc + 1 / 2 := by
    let S_hi := S_mid.filter (fun y : Fin N ↦ x.val < y.val)
    let S_lo := S_mid.filter (fun y : Fin N ↦ ¬ x.val < y.val)
    have hsplit_mid : ∑ y ∈ S_mid, (z x - z y)⁻¹ =
        (∑ y ∈ S_hi, (z x - z y)⁻¹) + ∑ y ∈ S_lo, (z x - z y)⁻¹ :=
      (Finset.sum_filter_add_sum_filter_not S_mid _ _).symm
    have hsum_hi : ∑ y ∈ S_hi, (z x - z y)⁻¹ =
        ∑ m ∈ (Finset.Ioc L K_sym).attach,
          (z x - z ⟨x.val + m.val, (hx_add_lt m.val (Finset.mem_Ioc.mp m.2).2).1⟩)⁻¹ := by
      refine (Finset.sum_bij
        (fun (m : {m // m ∈ Finset.Ioc L K_sym}) _ ↦
          (⟨x.val + m.val, (hx_add_lt m.val (Finset.mem_Ioc.mp m.2).2).1⟩ : Fin N))
        ?_ ?_ ?_ ?_).symm
      · intro m _
        have hm := Finset.mem_Ioc.mp m.2
        simp only [S_hi, S_mid, S_tot, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiff : Int.natAbs (((x.val + m.val : ℕ) : ℤ) - (x.val : ℤ)) = m.val := by omega
        exact ⟨⟨by rw [hdiff]; exact hm.1, by rw [hdiff]; exact hm.2⟩, by omega⟩
      · intro a _ b _ hab
        ext; have := congrArg Fin.val hab; dsimp at this; omega
      · intro y hy
        simp only [S_hi, S_mid, S_tot, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hmem : y.val - x.val ∈ Finset.Ioc L K_sym := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        exact ⟨⟨y.val - x.val, hmem⟩, Finset.mem_univ _,
          by ext; change x.val + (y.val - x.val) = y.val; omega⟩
      · intro m _; rfl
    have hsum_lo : ∑ y ∈ S_lo, (z x - z y)⁻¹ =
        ∑ m ∈ (Finset.Ioc L K_sym).attach,
          (z x - z ⟨x.val - m.val, by omega⟩)⁻¹ := by
      refine (Finset.sum_bij
        (fun (m : {m // m ∈ Finset.Ioc L K_sym}) _ ↦ (⟨x.val - m.val, by omega⟩ : Fin N))
        ?_ ?_ ?_ ?_).symm
      · intro m _
        have hm := Finset.mem_Ioc.mp m.2
        have hm_le_x : m.val ≤ x.val := by
          have hm_r : (m.val : ℝ) ≤ (κ' / 4) * (N : ℝ) :=
            le_trans (Nat.cast_le.mpr hm.2) hKsym_le
          have hx_r : (m.val : ℝ) ≤ (x.val : ℝ) := by linarith only [hm_r, hx1, hκN]
          exact_mod_cast hx_r
        simp only [S_lo, S_mid, S_tot, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiff : Int.natAbs (((x.val - m.val : ℕ) : ℤ) - (x.val : ℤ)) = m.val := by omega
        exact ⟨⟨by rw [hdiff]; exact hm.1, by rw [hdiff]; exact hm.2⟩, by omega⟩
      · intro a _ b _ hab
        have ha := Finset.mem_Ioc.mp a.2
        have hb := Finset.mem_Ioc.mp b.2
        have ha_le : a.val ≤ x.val := by
          have hr : (a.val : ℝ) ≤ (κ' / 4) * (N : ℝ) := le_trans (Nat.cast_le.mpr ha.2) hKsym_le
          exact_mod_cast (show (a.val : ℝ) ≤ (x.val : ℝ) by linarith only [hr, hx1, hκN])
        have hb_le : b.val ≤ x.val := by
          have hr : (b.val : ℝ) ≤ (κ' / 4) * (N : ℝ) := le_trans (Nat.cast_le.mpr hb.2) hKsym_le
          exact_mod_cast (show (b.val : ℝ) ≤ (x.val : ℝ) by linarith only [hr, hx1, hκN])
        ext; have := congrArg Fin.val hab; dsimp at this; omega
      · intro y hy
        simp only [S_lo, S_mid, S_tot, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hmem : x.val - y.val ∈ Finset.Ioc L K_sym := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        exact ⟨⟨x.val - y.val, hmem⟩, Finset.mem_univ _,
          by ext; change x.val - (x.val - y.val) = y.val; omega⟩
      · intro m _; rfl
    rw [hsplit_mid, hsum_hi, hsum_lo, ← Finset.sum_add_distrib]
    have hpair_bd : ∀ m : {m // m ∈ Finset.Ioc L K_sym},
        |(z x - z ⟨x.val + m.val, (hx_add_lt m.val (Finset.mem_Ioc.mp m.2).2).1⟩)⁻¹ +
          (z x - z ⟨x.val - m.val, by omega⟩)⁻¹| ≤
          C_sc + 2 * (N : ℝ) ^ 2 * δ * ((m.val : ℝ) ^ 2)⁻¹ := by
      intro m
      have hm := Finset.mem_Ioc.mp m.2
      let xp : Fin N := ⟨x.val + m.val, (hx_add_lt m.val hm.2).1⟩
      let xm : Fin N := ⟨x.val - m.val, by omega⟩
      have hm_le_x : m.val ≤ x.val := by
        have hr : (m.val : ℝ) ≤ (κ' / 4) * (N : ℝ) := le_trans (Nat.cast_le.mpr hm.2) hKsym_le
        exact_mod_cast (show (m.val : ℝ) ≤ (x.val : ℝ) by linarith only [hr, hx1, hκN])
      have hxp_b : (κ' / 2) * (N : ℝ) ≤ (xp.val : ℝ) + 1 ∧
          (xp.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) :=
        ⟨by
          change (κ' / 2) * (N : ℝ) ≤ ((x.val + m.val : ℕ) : ℝ) + 1
          push_cast; linarith only [hx1, hκN], (hx_add_lt m.val hm.2).2⟩
      have hxm_b : (κ' / 2) * (N : ℝ) ≤ (xm.val : ℝ) + 1 ∧
          (xm.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) :=
        ⟨hx_sub_ge m.val hm.2, by
          change ((x.val - m.val : ℕ) : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
          rw [Nat.cast_sub hm_le_x]; linarith only [hx2, hκN]⟩
      set γ₀ := semicircleClassicalLocation N x.rev
      set γ_p := semicircleClassicalLocation N xp.rev
      set γ_m := semicircleClassicalLocation N xm.rev
      set ux := ((x.val : ℝ) + 1 / 2) / (N : ℝ)
      set h := (m.val : ℝ) / (N : ℝ)
      have hh_pos : 0 < h := by
        dsimp only [h]; exact div_pos (Nat.cast_pos.mpr (by omega)) hN_pos
      have hup_eq : ((xp.val : ℝ) + 1 / 2) / (N : ℝ) = ux + h := by
        dsimp only [ux, h, xp]; push_cast; field_simp [hN_pos.ne']; ring
      have hum_eq : ((xm.val : ℝ) + 1 / 2) / (N : ℝ) = ux - h := by
        dsimp only [ux, h, xm]; rw [Nat.cast_sub hm_le_x]; field_simp [hN_pos.ne']; ring
      have hγ₀_eq : γ₀ = semicircleQuantile ux := hγ_eq x
      have hγp_eq : γ_p = semicircleQuantile (ux + h) := by rw [← hup_eq]; exact hγ_eq xp
      have hγm_eq : γ_m = semicircleQuantile (ux - h) := by rw [← hum_eq]; exact hγ_eq xm
      have hsc_pair : |(γ₀ - γ_p)⁻¹ + (γ₀ - γ_m)⁻¹| ≤ C_sc := by
        rw [hγ₀_eq, hγp_eq, hγm_eq]
        have hmp := hγ_mem xp hxp_b.1 hxp_b.2
        have hmm := hγ_mem xm hxm_b.1 hxm_b.2
        rw [hup_eq] at hmp; rw [hum_eq] at hmm
        rw [hγ_eq xp, hup_eq] at hmp; rw [hγ_eq xm, hum_eq] at hmm
        exact semicircle_quantile_pair_cancellation_le hκ0 hκ2 hh_pos hmm.1 hmp.1 hmm.2 hmp.2
      have hinv_diff : ∀ (y : Fin N),
          |z y - semicircleClassicalLocation N y.rev| ≤ δ →
          2 * h ≤ |γ₀ - semicircleClassicalLocation N y.rev| →
          |(z x - z y)⁻¹ - (γ₀ - semicircleClassicalLocation N y.rev)⁻¹| ≤
            (N : ℝ) ^ 2 * δ * ((m.val : ℝ) ^ 2)⁻¹ := by
        intro y hry hgap_γ
        have hrx := hrig x (by linarith only [hx1, hκN]) (by linarith only [hx2, hκN])
        have hdiff_le : |(z x - z y) - (γ₀ - semicircleClassicalLocation N y.rev)| ≤ 2 * δ := by
          have heq : (z x - z y) - (γ₀ - semicircleClassicalLocation N y.rev) =
              (z x - γ₀) - (z y - semicircleClassicalLocation N y.rev) := by ring
          rw [heq]
          exact (abs_sub _ _).trans (by linarith only [hrx, hry])
        have h2δ_le : 2 * δ ≤ h / 2 := by
          dsimp only [h]
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hN_pos]
          have hmL : (L : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast hm.1.le
          linarith only [hNδ, hmL]
        have hgap_z : h ≤ |z x - z y| := by
          have htri := abs_sub_abs_le_abs_sub (γ₀ - semicircleClassicalLocation N y.rev) (z x - z y)
          rw [abs_sub_comm (γ₀ - semicircleClassicalLocation N y.rev) (z x - z y)] at htri
          linarith only [htri, hdiff_le, hgap_γ, h2δ_le, hh_pos]
        have hne_z : z x - z y ≠ 0 := abs_pos.mp (lt_of_lt_of_le hh_pos hgap_z)
        have hne_γ : γ₀ - semicircleClassicalLocation N y.rev ≠ 0 :=
          abs_pos.mp (lt_of_lt_of_le (by linarith only [hh_pos]) hgap_γ)
        have heq_inv : (z x - z y)⁻¹ - (γ₀ - semicircleClassicalLocation N y.rev)⁻¹ =
            ((γ₀ - semicircleClassicalLocation N y.rev) - (z x - z y)) /
              ((z x - z y) * (γ₀ - semicircleClassicalLocation N y.rev)) := by
          field_simp [hne_z, hne_γ]
        rw [heq_inv, abs_div, abs_mul, abs_sub_comm]
        have hden_ge : 2 * h ^ 2 ≤ |z x - z y| * |γ₀ - semicircleClassicalLocation N y.rev| := by
          nlinarith only [hgap_z, hgap_γ, hh_pos]
        calc |(z x - z y) - (γ₀ - semicircleClassicalLocation N y.rev)| /
              (|z x - z y| * |γ₀ - semicircleClassicalLocation N y.rev|)
            ≤ (2 * δ) / (2 * h ^ 2) :=
              div_le_div₀ (by linarith only [hδ0]) hdiff_le (by positivity) hden_ge
          _ = (N : ℝ) ^ 2 * δ * ((m.val : ℝ) ^ 2)⁻¹ := by
              dsimp only [h]
              have hm_ne : (m.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
              field_simp [hN_pos.ne', hm_ne]
      have hpi_ge2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hgap_p : 2 * h ≤ |γ₀ - γ_p| := by
        have hmp := hγ_mem xp hxp_b.1 hxp_b.2; rw [hup_eq] at hmp
        have hmx := hγ_mem x (by linarith only [hx1, hκN]) (by linarith only [hx2, hκN])
        have hlt := strictMonoOn_semicircleQuantile hmx.1 hmp.1 (by linarith only [hh_pos])
        have hcdf := cdf_semicircle_sub_le_pv hlt.le
        rw [cdf_semicircleQuantile hmp.1, cdf_semicircleQuantile hmx.1,
          le_div_iff₀ Real.pi_pos] at hcdf
        rw [hγ₀_eq, hγp_eq, abs_of_neg (by linarith only [hlt]), neg_sub]
        nlinarith only [hcdf, hpi_ge2, hh_pos]
      have hgap_m : 2 * h ≤ |γ₀ - γ_m| := by
        have hmm := hγ_mem xm hxm_b.1 hxm_b.2; rw [hum_eq] at hmm
        have hmx := hγ_mem x (by linarith only [hx1, hκN]) (by linarith only [hx2, hκN])
        have hlt := strictMonoOn_semicircleQuantile hmm.1 hmx.1 (by linarith only [hh_pos])
        have hcdf := cdf_semicircle_sub_le_pv hlt.le
        rw [cdf_semicircleQuantile hmx.1, cdf_semicircleQuantile hmm.1,
          le_div_iff₀ Real.pi_pos] at hcdf
        rw [hγ₀_eq, hγm_eq, abs_of_pos (by linarith only [hlt])]
        nlinarith only [hcdf, hpi_ge2, hh_pos]
      have hdp := hinv_diff xp (hrig xp hxp_b.1 hxp_b.2) hgap_p
      have hdm := hinv_diff xm (hrig xm hxm_b.1 hxm_b.2) hgap_m
      have hdecomp : (z x - z xp)⁻¹ + (z x - z xm)⁻¹ =
          ((γ₀ - γ_p)⁻¹ + (γ₀ - γ_m)⁻¹) +
          ((z x - z xp)⁻¹ - (γ₀ - γ_p)⁻¹) + ((z x - z xm)⁻¹ - (γ₀ - γ_m)⁻¹) := by ring
      rw [hdecomp]
      have htri := (abs_add_le
          (((γ₀ - γ_p)⁻¹ + (γ₀ - γ_m)⁻¹) + ((z x - z xp)⁻¹ - (γ₀ - γ_p)⁻¹))
          ((z x - z xm)⁻¹ - (γ₀ - γ_m)⁻¹)).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [htri, hsc_pair, hdp, hdm]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    let term : {m // m ∈ Finset.Ioc L K_sym} → ℝ := fun m ↦
      (z x - z ⟨x.val + m.val, (hx_add_lt m.val (Finset.mem_Ioc.mp m.2).2).1⟩)⁻¹ +
        (z x - z ⟨x.val - m.val, by omega⟩)⁻¹
    calc (N : ℝ)⁻¹ * |∑ m ∈ (Finset.Ioc L K_sym).attach, term m|
        ≤ (N : ℝ)⁻¹ * ∑ m ∈ (Finset.Ioc L K_sym).attach, |term m| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ m ∈ (Finset.Ioc L K_sym).attach,
            (C_sc + 2 * (N : ℝ) ^ 2 * δ * ((m.val : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hpair_bd m) (by positivity)
      _ = (N : ℝ)⁻¹ * ∑ m ∈ Finset.Ioc L K_sym,
            (C_sc + 2 * (N : ℝ) ^ 2 * δ * ((m : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_attach (Finset.Ioc L K_sym)
            (fun m ↦ C_sc + 2 * (N : ℝ) ^ 2 * δ * ((m : ℝ) ^ 2)⁻¹)]
      _ = (((Finset.Ioc L K_sym).card : ℝ) / (N : ℝ)) * C_sc +
            2 * ((N : ℝ) * δ) * ∑ m ∈ Finset.Ioc L K_sym, ((m : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [hN_pos.ne']
      _ ≤ 1 * C_sc + 2 * ((L : ℝ) / 4) * (L : ℝ)⁻¹ := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_right ?_ hCsc_pos.le
            rw [div_le_one hN_pos]
            have hcard : (Finset.Ioc L K_sym).card ≤ N := by
              rw [Nat.card_Ioc]
              have hK_lt : K_sym ≤ N := by
                have h1 : (K_sym : ℝ) ≤ (N : ℝ) := by
                  nlinarith only [hKsym_le, hκ'_half, hN_pos]
                exact_mod_cast h1
              omega
            exact_mod_cast hcard
          · refine mul_le_mul (by linarith only [hNδ]) (sum_inv_sq_Ioc_le hL K_sym)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = C_sc + 1 / 2 := by
          have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
          field_simp [hL_ne]; ring
  rw [hsum_split, mul_add]
  exact (abs_add_le _ _).trans (by dsimp only [C_tot]; linarith only [hmid_bd, hout_bd])

end PrincipalValueDrift

end ProbabilityTheory

end
