/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.RawPolyAsymptotic
public import PaperLib.NumberTheory.LSeries.SelbergCubicMoments

import PaperLib.NumberTheory.LSeries.LocalSigmaMoments
import PaperLib.NumberTheory.LSeries.RawPolyMoments
import all PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import all PaperLib.NumberTheory.LSeries.CubicPerron
import all PaperLib.NumberTheory.LSeries.DirichletPolyMoments
import all PaperLib.NumberTheory.LSeries.RawPolyMoments

/-!
# Moment Approximation of `S₁(t)` by Prime-Power Cosine Polynomials

This module combines:
1. The cubic-smoothed critical-strip bound (`exists_pointwise_strip_cubic_logDeriv_bound`), the
   zero-density moment bound for `selbergLocalSigma` (`exists_selbergLocalSigma_moment_le`), and
   Dirichlet/cosine polynomial moment bounds (`SelbergCubicMoments`) to prove
   `∫_U^{2U} |S₁(t) - c₀ - P_{⌊U^η⌋}(t)|^{2q} dt ≪_q U / (log U)^{2q}`;
2. The shifted prime-power cosine polynomial asymptotic
   (`exists_shifted_selbergRawPoly_moment_asymptotic`) at `q = 1` and `q = l` to establish
   Selberg's dyadic `[U, 2U]` even-moment asymptotic for `t ↦ Complex.selbergS1 t + a`
   (`exists_dyadic_selbergS1_even_moment`).

## Main results

- `PaperLib.LSeries.exists_selbergS1_sub_rawPoly_moment_le`: `2q`-th moment bound for
  `Complex.selbergS1 t - selbergConstOffset - selbergRawPoly ⌊U ^ η⌋₊ t`.
- `PaperLib.LSeries.exists_dyadic_selbergS1_even_moment`: dyadic `[U, 2U]` asymptotic with
  `O(U / Real.log U)` error for `∫_U^{2U} |Complex.selbergS1 t + a|^{2l} dt`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, §§6–7 (Lemmas 17–18 and Theorem 9).
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §§14.23–14.24.
-/

public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Metric Real Set Topology
open scoped Interval

namespace PaperLib.LSeries

/-! ### 1. Elementary Convexity, Logarithm Thresholds, and Zero-Ordinate Avoidance -/

private lemma pos_and_one_le_log_of_ge_hundred {U : ℝ} (hU : 100 ≤ U) :
    0 < U ∧ 1 ≤ Real.log U ∧ 0 < Real.log U := by
  have hU_pos : 0 < U := by linarith
  have hexp1 : Real.exp 1 ≤ 100 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hlog1 : 1 ≤ Real.log U :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (hexp1.trans hU))
  exact ⟨hU_pos, hlog1, by linarith⟩

private lemma young_pow_succ_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    ((m : ℝ) + 1) * a ^ m * b ≤ (m : ℝ) * a ^ (m + 1) + b ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_left ih ha
    have hmono : a ^ (k + 1) * b + a * b ^ (k + 1) ≤ a ^ (k + 2) + b ^ (k + 2) := by
      have hdiff : 0 ≤ (a ^ (k + 1) - b ^ (k + 1)) * (a - b) := by
        rcases le_total a b with hab | hba
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_left₀ ha hab _)) (sub_nonpos.mpr hab)
        · exact mul_nonneg
            (sub_nonneg.mpr (pow_le_pow_left₀ hb hba _)) (sub_nonneg.mpr hba)
      have hexp : (a ^ (k + 1) - b ^ (k + 1)) * (a - b) =
          (a ^ (k + 2) + b ^ (k + 2)) - (a ^ (k + 1) * b + a * b ^ (k + 1)) := by
        simp only [pow_succ]; ring
      linarith
    push_cast at hmul ⊢
    have h1 : a * (((k : ℝ) + 1) * a ^ k * b) = ((k : ℝ) + 1) * a ^ (k + 1) * b := by
      rw [pow_succ']; ring
    have h2 : a * ((k : ℝ) * a ^ (k + 1) + b ^ (k + 1)) =
        (k : ℝ) * a ^ (k + 2) + a * b ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']; ring
    rw [h1, h2] at hmul
    linarith

private lemma sum_mul_pow_le {ι : Type*} (s : Finset ι) {w f : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * f i) ^ p ≤
      (∑ i ∈ s, w i) ^ (p - 1) * ∑ i ∈ s, w i * f i ^ p := by
  set W : ℝ := ∑ i ∈ s, w i
  set S : ℝ := ∑ i ∈ s, w i * f i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hf i hi)
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · have hS0 : S = 0 := le_antisymm
      (by
        have hw0 : ∀ i ∈ s, w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
        exact (Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]).le)
      hS_nn
    rw [hS0, zero_pow (by omega : p ≠ 0)]
    exact mul_nonneg (pow_nonneg hW_nn _)
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (pow_nonneg (hf i hi) _))
  · set m : ℕ := p - 1
    have hp_eq : p = m + 1 := by omega
    rw [hp_eq]
    have hterm : ∀ i ∈ s,
        w i * (((m : ℝ) + 1) * (S / W) ^ m * f i) ≤
          w i * ((m : ℝ) * (S / W) ^ (m + 1) + f i ^ (m + 1)) := fun i hi ↦
      mul_le_mul_of_nonneg_left (young_pow_succ_le (div_nonneg hS_nn hW_pos.le) (hf i hi) m)
        (hw i hi)
    have hsum := Finset.sum_le_sum hterm
    have hlhs : ∑ i ∈ s, w i * (((m : ℝ) + 1) * (S / W) ^ m * f i) =
        ((m : ℝ) + 1) * (S / W) ^ m * S := by
      dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : ∑ i ∈ s, w i * ((m : ℝ) * (S / W) ^ (m + 1) + f i ^ (m + 1)) =
        (m : ℝ) * (S / W) ^ (m + 1) * W + ∑ i ∈ s, w i * f i ^ (m + 1) := by
      have h1 : ∀ i ∈ s, w i * ((m : ℝ) * (S / W) ^ (m + 1) + f i ^ (m + 1)) =
          ((m : ℝ) * (S / W) ^ (m + 1)) * w i + w i * f i ^ (m + 1) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlhs, hrhs] at hsum
    have hdiv_eq : S ^ (m + 1) / W ^ m ≤ ∑ i ∈ s, w i * f i ^ (m + 1) := by
      have hcancel : (S / W) ^ (m + 1) * W = (S / W) ^ m * S := by
        rw [pow_succ (S / W) m, mul_assoc, div_mul_cancel₀ S hW_pos.ne']
      have ha : ((m : ℝ) + 1) * (S / W) ^ m * S - (m : ℝ) * (S / W) ^ (m + 1) * W =
          S ^ (m + 1) / W ^ m := by
        rw [mul_assoc (m : ℝ), hcancel, ← mul_assoc, div_pow, pow_succ S m]
        ring
      linarith [hsum, ha]
    exact (mul_comm _ (W ^ m)) ▸ (div_le_iff₀ (pow_pos hW_pos m)).mp hdiv_eq

private lemma sum_range_half_pow_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private lemma intervalIntegrable_abs_selbergS1_add_pow_aux (a : ℝ) (l : ℕ) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IntervalIntegrable (fun t : ℝ ↦ |Complex.selbergS1 t + a| ^ (2 * l)) volume c d :=
  ContinuousOn.intervalIntegrable
    ((((Complex.continuousOn_selbergS1.add continuousOn_const).abs).pow (2 * l)).mono
      fun _ hx ↦ (le_min hc hd).trans hx.1)

private lemma abs_selbergS1_le_of_mem_Icc_two_mul {U U_thr t : ℝ} (hU : 100 ≤ U)
    (hU_lt : U ≤ U_thr) (ht : t ∈ Set.Icc U (2 * U)) :
    |Complex.selbergS1 t| ≤
      |Complex.selbergS1 10| + 2 * U_thr * (5 * Real.log (2 * U_thr) + 23) := by
  have ht_ge10 : 10 ≤ t := by linarith [ht.1]
  have ht_le_2Uthr : t ≤ 2 * U_thr := by linarith [ht.2]
  have h10_nn : (0 : ℝ) ≤ 10 := by norm_num
  have ht0 : 0 ≤ t := by linarith
  have hcnt : (Set.univ : Set Complex.ZetaZeroIdx).Countable := by
    have hunion : (Set.univ : Set Complex.ZetaZeroIdx) =
        ⋃ n : ℕ, {i : Complex.ZetaZeroIdx |
          (Complex.zetaZeroVal i).im ∈ Set.Icc (-(n : ℝ)) (n : ℝ)} := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge |(Complex.zetaZeroVal i).im|
      exact ⟨n, neg_le_of_abs_le hn, (le_abs_self _).trans hn⟩
    rw [hunion]
    exact Set.countable_iUnion fun n ↦
      (Complex.finite_zetaZeroIdx_im_mem_Icc (-(n : ℝ)) n).countable
  have havoid_ae : ∀ᵐ u : ℝ ∂volume,
      ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ u := by
    have hZ_null : volume ((fun i : Complex.ZetaZeroIdx ↦ (Complex.zetaZeroVal i).im) ''
        Set.univ) = 0 := (hcnt.image _).measure_zero volume
    rw [ae_iff]
    convert hZ_null using 2
    ext u
    simp
  have hae_bd : ∀ᵐ u : ℝ ∂volume.restrict (Set.Icc 10 t),
      |Complex.backlundS u| ≤ 5 * Real.log t + 23 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae havoid_ae] with u hu havoid
    have hlog_le : Real.log u ≤ Real.log t := Real.log_le_log (by linarith [hu.1]) hu.2
    linarith [Complex.abs_backlundS_le_of_ge_ten hu.1 havoid]
  have hint_S := Complex.intervalIntegrable_backlundS h10_nn ht0
  have hsub : |Complex.selbergS1 t - Complex.selbergS1 10| ≤
      (t - 10) * (5 * Real.log t + 23) := by
    rw [Complex.selbergS1_sub_selbergS1 h10_nn ht0]
    exact (intervalIntegral.abs_integral_le_integral_abs ht_ge10).trans
      ((intervalIntegral.integral_mono_ae_restrict ht_ge10 hint_S.norm
        intervalIntegrable_const hae_bd).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]))
  have htri : |Complex.selbergS1 t| ≤
      |Complex.selbergS1 t - Complex.selbergS1 10| + |Complex.selbergS1 10| := by
    simpa only [sub_add_cancel] using
      abs_add_le (Complex.selbergS1 t - Complex.selbergS1 10) (Complex.selbergS1 10)
  have hlog_le : Real.log t ≤ Real.log (2 * U_thr) :=
    Real.log_le_log (by linarith) ht_le_2Uthr
  have hmul : (t - 10) * (5 * Real.log t + 23) ≤
      2 * U_thr * (5 * Real.log (2 * U_thr) + 23) :=
    mul_le_mul (by linarith) (by linarith)
      (by linarith [Real.log_nonneg (by linarith : 1 ≤ t)]) (by linarith)
  linarith

private lemma ae_avoid_abs_im_zeta_zero :
    ∀ᵐ t : ℝ ∂volume, 0 < t → ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ t := by
  let E_set : Set ℝ :=
    ⋃ n : ℕ, (((RiemannZeta.zetaZerosInClosedBall 0 (n : ℝ)).image
      (fun ρ : ℂ ↦ |ρ.im|) : Finset ℝ) : Set ℝ)
  have hcnt : E_set.Countable :=
    Set.countable_iUnion fun n ↦ (Finset.finite_toSet _).countable
  filter_upwards [compl_mem_ae_iff.mpr (hcnt.measure_zero volume)] with t ht ht_pos ρ hζ heq
  apply ht
  obtain ⟨n, hn⟩ := exists_nat_ge ‖ρ‖
  have hρ1 : ρ ≠ 1 := fun h1 ↦ by
    rw [h1, one_im, abs_zero] at heq
    linarith
  have hmem : ρ ∈ RiemannZeta.zetaZerosInClosedBall 0 (n : ℝ) :=
    RiemannZeta.mem_zetaZerosInClosedBall.mpr
      ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hn,
        (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ⟩
  exact Set.mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ρ, hmem, heq⟩)⟩

/-! ### 2. High-Moment Bound for `selbergS1 - selbergConstOffset - selbergRawPoly` -/

private lemma selbergS1_sub_cubicFullApprox_eq_strip_integral {x t : ℝ} (ht : 11 ≤ t)
    (havoid : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ t) :
    Complex.selbergS1 t - selbergConstOffset - selbergCubicFullApprox x t =
      (1 / Real.pi) *
        ∫ σ in (1 / 2 : ℝ)..2,
          (σ - 1 / 2) *
            ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
              (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
                ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
                  (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re) := by
  have hs1 := selbergS1_eq_offset_add_integral_add_tail ht havoid
  have hζ_nz : ∀ σ : ℝ, riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun σ h0 ↦
    havoid _ h0 (by simp; linarith)
  have hc_ld : Continuous (fun σ : ℝ ↦
      (σ - 1 / 2) * (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re) := by
    refine (by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul
      (Complex.continuous_re.comp (Continuous.neg ?_))
    rw [continuous_iff_continuousAt]
    intro σ
    have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have han : AnalyticAt ℂ riemannZeta ((σ : ℂ) + (t : ℂ) * I) :=
      (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ hne1
    have hld : ContinuousAt (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * I) :=
      han.deriv.continuousAt.div han.continuousAt (hζ_nz σ)
    have hg : Continuous (fun w : ℝ ↦ (w : ℂ) + (t : ℂ) * I) := by fun_prop
    exact ContinuousAt.comp (g := logDeriv riemannZeta)
      (f := fun w : ℝ ↦ (w : ℂ) + (t : ℂ) * I) hld hg.continuousAt
  have hterm_re : ∀ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊, ∀ σ : ℝ,
      (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re =
        selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
          (n : ℝ) ^ (-σ) * Real.cos (t * Real.log (n : ℝ)) := by
    intro n hn σ
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_mul_inv, ← Complex.cpow_neg,
      show -((σ : ℂ) + (t : ℂ) * I) = -(σ : ℂ) + -(Complex.I * (t : ℂ)) by ring,
      Complex.cpow_add _ _ hn_ne,
      show (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le],
      ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_natCast_cpow_neg_I_mul (by omega)]
  have hc_term : ∀ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊, Continuous (fun σ : ℝ ↦
      (σ - 1 / 2) *
        (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re) := fun n hn ↦ by
    have hrw : (fun σ : ℝ ↦ (σ - 1 / 2) *
          (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re) =
        fun σ : ℝ ↦ (σ - 1 / 2) * (selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
          (n : ℝ) ^ (-σ) * Real.cos (t * Real.log (n : ℝ))) := by
      ext σ; rw [hterm_re n hn σ]
    rw [hrw]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by linarith [(Finset.mem_Icc.mp hn).1] : 0 < n)
    have hrpow_exp : (fun σ : ℝ ↦ (σ - 1 / 2) *
          (selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
            (n : ℝ) ^ (-σ) * Real.cos (t * Real.log (n : ℝ)))) =
        fun σ : ℝ ↦ (σ - 1 / 2) *
          (selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
            Real.exp (Real.log (n : ℝ) * (-σ)) * Real.cos (t * Real.log (n : ℝ))) := by
      ext σ; rw [Real.rpow_def_of_pos hn_pos]
    rw [hrpow_exp]
    fun_prop
  have hc_D : Continuous (fun σ : ℝ ↦
      (σ - 1 / 2) *
        (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
          ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re) := by
    have hrw : (fun σ : ℝ ↦ (σ - 1 / 2) *
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re) =
        fun σ : ℝ ↦ ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊, (σ - 1 / 2) *
          (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re := by
      ext σ; rw [Complex.re_sum, Finset.mul_sum]
    rw [hrw]
    exact continuous_finsetSum _ hc_term
  have hsum_int :
      ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
        selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
          (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) *
          Real.cos (t * Real.log (n : ℝ)) =
      ∫ σ in (1 / 2 : ℝ)..2,
        (σ - 1 / 2) *
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re := by
    have hrw_rhs : (fun σ : ℝ ↦ (σ - 1 / 2) *
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re) =
        fun σ : ℝ ↦ ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊, (σ - 1 / 2) *
          (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re := by
      ext σ; rw [Complex.re_sum, Finset.mul_sum]
    rw [intervalIntegral.integral_congr fun σ _ ↦ congrFun hrw_rhs σ,
      intervalIntegral.integral_finsetSum fun n hn ↦
        (hc_term n hn).intervalIntegrable (μ := volume) _ _]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hrw_n : (fun σ : ℝ ↦ (σ - 1 / 2) *
          (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re) =
        fun σ : ℝ ↦ (selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
            Real.cos (t * Real.log (n : ℝ))) *
          ((σ - 1 / 2) * (n : ℝ) ^ (-σ)) := by
      ext σ; rw [hterm_re n hn σ]; ring
    rw [intervalIntegral.integral_congr fun σ _ ↦ congrFun hrw_n σ,
      intervalIntegral.integral_const_mul]
    ring
  rw [hs1, selbergCubicFullApprox_def, hsum_int]
  have hsub_int := intervalIntegral.integral_sub
    (hc_ld.intervalIntegrable (μ := volume) (1 / 2) 2)
    (hc_D.intervalIntegrable (μ := volume) (1 / 2) 2)
  have hcongr : (∫ σ in (1 / 2 : ℝ)..2,
        (σ - 1 / 2) *
          ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
            (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
              ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
                (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re)) =
      (∫ σ in (1 / 2 : ℝ)..2,
        (σ - 1 / 2) * (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re) -
      (∫ σ in (1 / 2 : ℝ)..2,
        (σ - 1 / 2) *
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
               (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re) := by
    rw [← hsub_int]
    exact intervalIntegral.integral_congr fun σ _ ↦ by ring
  rw [hcongr]
  ring

private lemma selbergS1_sub_cubicFullApprox_pow_ae_le {q : ℕ} (hq : 1 ≤ q) {C_strip η U : ℝ}
    (hC_strip : 0 < C_strip)
    (hstrip : ∀ T : ℝ, 100 ≤ T → ∀ x ∈ Set.Icc (Real.exp 16) (T ^ (1 / 6 : ℝ)),
      ∀ t ∈ Set.Icc T (2 * T), (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) →
        |∫ σ in (1 / 2 : ℝ)..2,
            (σ - 1 / 2) *
              ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
                (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
                  ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
                    (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re)| ≤
          C_strip * (1 / Real.log x +
            (selbergLocalSigma T x t - 1 / 2) ^ 2 * Real.log T +
            (selbergLocalSigma T x t - 1 / 2) ^ 2 *
              x ^ (8 * (selbergLocalSigma T x t - 1 / 2)) *
              (∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖)))
    (hη0 : 0 < η) (hη_12 : η ≤ 1 / 12) (hU : 100 ≤ U) (hexp_le_U : Real.exp (32 / η) ≤ U) :
    ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc U (2 * U)),
      |Complex.selbergS1 t - selbergConstOffset - selbergCubicFullApprox (U ^ η) t| ^ (2 * q) ≤
        (4 : ℝ) ^ (2 * q) * C_strip ^ (2 * q) *
          ((7 / Real.log (U ^ η)) ^ (2 * q) +
            (Real.log U) ^ (2 * q) * (selbergLocalSigma U (U ^ η) t - 1 / 2) ^ (4 * q) +
            (2 : ℝ) ^ (2 * q - 1) *
              ∑ k ∈ Finset.range (⌊6 * Real.log U⌋₊ + 1), (1 / 2 : ℝ) ^ k *
                (((Real.log U) ^ (6 * q) / 2) *
                    ((selbergLocalSigma U (U ^ η) t - 1 / 2) ^ (8 * q) *
                      (U ^ η) ^ ((32 * q : ℝ) * (selbergLocalSigma U (U ^ η) t - 1 / 2))) +
                  (1 / (2 * (Real.log U) ^ (6 * q))) *
                    ‖selbergCubicTaylorPoly (U ^ η) k t‖ ^ (2 * (2 * q)))) := by
  obtain ⟨hU_pos, _, hlogU_pos⟩ := pos_and_one_le_log_of_ge_hundred hU
  have hsqrt_U : Real.log U ≤ U ^ (1 / 2 : ℝ) := by
    have hy_ge : 10 ≤ U ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt U := Real.sqrt_le_sqrt (by linarith)
    have hly := Real.log_le_sub_one_of_pos (by linarith : 0 < U ^ (1 / 2 : ℝ) / 2)
    rw [Real.log_div (by linarith) two_ne_zero, Real.log_rpow hU_pos] at hly
    have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    linarith
  set x : ℝ := U ^ η
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hU_pos η
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow (by linarith) hη0.le
  have hlogx_eq : Real.log x = η * Real.log U := Real.log_rpow hU_pos η
  have hlogx_ge32 : 32 ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_le_U
    rw [Real.log_exp, div_le_iff₀ hη0] at h1
    linarith [hlogx_eq]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_exp16 : Real.exp 16 ≤ x := by
    rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hx_ge4 : 4 ≤ x := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ zero_le_two he1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    exact he2.trans ((Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 16)).trans hx_exp16)
  have hx_U6 : x ≤ U ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (hη_12.trans (by norm_num))
  set M_tr : ℕ := ⌊6 * Real.log U⌋₊ + 1
  set S_wt : ℝ := (Real.log U) ^ (6 * q)
  have hS_wt_pos : 0 < S_wt := pow_pos hlogU_pos _
  let u₁_fn : ℝ → ℝ := fun t ↦ selbergLocalSigma U x t - 1 / 2
  let E₁ : ℝ → ℝ := fun t ↦ Complex.selbergS1 t - selbergConstOffset - selbergCubicFullApprox x t
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ae_avoid_abs_im_zeta_zero] with t ⟨ht_gt, ht_le⟩ havoid_raw
  have havoid_abs := havoid_raw (by linarith : 0 < t)
  have havoid_im : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t := fun ρ hζ h_eq ↦
    havoid_abs ρ hζ (by rw [h_eq, abs_of_pos (by linarith)])
  have hstrip_eq := selbergS1_sub_cubicFullApprox_eq_strip_integral (x := x)
    (by linarith : 11 ≤ t) havoid_abs
  have hstrip_bd := hstrip U hU x ⟨hx_exp16, hx_U6⟩ t ⟨ht_gt.le, ht_le⟩ havoid_im
  have hpi_le1 : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
  have hE1_le1 : |E₁ t| ≤
      C_strip * (1 / Real.log x + u₁_fn t ^ 2 * Real.log U +
        u₁_fn t ^ 2 * x ^ (8 * u₁_fn t) *
          (∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖)) := by
    dsimp only [E₁]
    rw [hstrip_eq, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hpi_le1).trans hstrip_bd
  have htsum_sp := ((summable_half_pow_mul_norm_selbergCubicTaylorPoly
    (by linarith : 2 ≤ x) t).sum_add_tsum_nat_add M_tr).symm
  have hQ_crude : ∀ k : ℕ, ‖selbergCubicTaylorPoly x k t‖ ≤ 3 * U := fun k ↦ by
    have h1 := norm_selbergCubicTaylorPoly_le_sum (by linarith : 2 ≤ x) k t
    have h2 : ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊, ArithmeticFunction.vonMangoldt n ≤
        (⌊x ^ 3⌋₊ : ℝ) * Real.log (x ^ 3) := by
      calc ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊, ArithmeticFunction.vonMangoldt n
          ≤ ∑ _n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊, Real.log (x ^ 3) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn_pos : (0 : ℝ) < (n : ℝ) := by
              exact_mod_cast (by linarith [(Finset.mem_Icc.mp hn).1] : 0 < n)
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log hn_pos
                ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
                  (Nat.floor_le (pow_nonneg hx_pos.le 3))))
        _ ≤ (⌊x ^ 3⌋₊ : ℝ) * Real.log (x ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (one_le_pow₀ hx_ge1))
            exact_mod_cast (by omega : ⌊x ^ 3⌋₊ + 1 - 2 ≤ ⌊x ^ 3⌋₊)
    have h3 : (⌊x ^ 3⌋₊ : ℝ) * Real.log (x ^ 3) ≤ 3 * U := by
      have hfl : (⌊x ^ 3⌋₊ : ℝ) ≤ U ^ (1 / 4 : ℝ) := by
        refine (Nat.floor_le (pow_nonneg hx_pos.le 3)).trans ?_
        calc (U ^ η) ^ (3 : ℕ) = U ^ (η * (3 : ℕ)) :=
              (Real.rpow_mul_natCast hU_pos.le η 3).symm
          _ ≤ U ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by push_cast; linarith [hη_12])
      have hlx3 : Real.log (x ^ 3) ≤ 3 * U ^ (1 / 2 : ℝ) := by
        rw [Real.log_pow, Nat.cast_ofNat, hlogx_eq]
        have hη1 : η ≤ 1 := hη_12.trans (by norm_num)
        calc 3 * (η * Real.log U)
            ≤ 3 * (1 * U ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hη1 hsqrt_U hlogU_pos.le zero_le_one) (by norm_num)
          _ = 3 * U ^ (1 / 2 : ℝ) := by ring
      have hprod : U ^ (1 / 4 : ℝ) * U ^ (1 / 2 : ℝ) ≤ U := by
        rw [← Real.rpow_add hU_pos]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
          (Real.rpow_one U)
      calc (⌊x ^ 3⌋₊ : ℝ) * Real.log (x ^ 3)
          ≤ U ^ (1 / 4 : ℝ) * (3 * U ^ (1 / 2 : ℝ)) :=
            mul_le_mul hfl hlx3 (Real.log_nonneg (one_le_pow₀ hx_ge1))
              (Real.rpow_nonneg hU_pos.le _)
        _ = 3 * (U ^ (1 / 4 : ℝ) * U ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 3 * U := mul_le_mul_of_nonneg_left hprod (by norm_num)
    exact h1.trans (h2.trans h3)
  have hhalf_M : (1 / 2 : ℝ) ^ M_tr ≤ U ^ (-3 : ℝ) := by
    have hM_ge : 6 * Real.log U ≤ (M_tr : ℝ) := by
      dsimp [M_tr]; push_cast; linarith [Nat.lt_floor_add_one (6 * Real.log U)]
    have h12_exp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
      have := Real.exp_le_exp.mpr half_le_log_two
      rwa [Real.exp_log zero_lt_two] at this
    calc (1 / 2 : ℝ) ^ M_tr
        ≤ (Real.exp (-(1 / 2 : ℝ))) ^ M_tr := pow_le_pow_left₀ (by norm_num) h12_exp M_tr
      _ = Real.exp (-(M_tr : ℝ) / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-3 * Real.log U) := Real.exp_le_exp.mpr (by linarith)
      _ = U ^ (-3 : ℝ) := by
          rw [Real.rpow_def_of_pos hU_pos]; congr 1; ring
  have htail_bd : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + M_tr) *
      ‖selbergCubicTaylorPoly x (k + M_tr) t‖) ≤ 6 * U ^ (-2 : ℝ) := by
    have hs_tail : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + M_tr) *
        ‖selbergCubicTaylorPoly x (k + M_tr) t‖) :=
      (summable_half_pow_mul_norm_selbergCubicTaylorPoly (by linarith) t).comp_injective
        (add_left_injective M_tr)
    have hgeom_2 : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
      convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) using 1
      norm_num
    have hs_dom := hgeom_2.summable.mul_left ((1 / 2 : ℝ) ^ M_tr * (3 * U))
    calc (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + M_tr) * ‖selbergCubicTaylorPoly x (k + M_tr) t‖)
        ≤ ∑' k : ℕ, ((1 / 2 : ℝ) ^ M_tr * (3 * U)) * (1 / 2 : ℝ) ^ k :=
          hs_tail.tsum_le_tsum (fun k ↦ by
            rw [pow_add]
            calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ M_tr *
                  ‖selbergCubicTaylorPoly x (k + M_tr) t‖
                ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ M_tr * (3 * U) :=
                  mul_le_mul_of_nonneg_left (hQ_crude _)
                    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
              _ = ((1 / 2 : ℝ) ^ M_tr * (3 * U)) * (1 / 2 : ℝ) ^ k := by ring) hs_dom
      _ = ((1 / 2 : ℝ) ^ M_tr * (3 * U)) * 2 := by rw [tsum_mul_left, hgeom_2.tsum_eq]
      _ ≤ (U ^ (-3 : ℝ) * (3 * U)) * 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hhalf_M (by linarith)) zero_le_two
      _ = 6 * U ^ (-2 : ℝ) := by
          have hU_add : U ^ (-3 : ℝ) * U = U ^ (-2 : ℝ) := by
            have h1 : U = Real.exp (Real.log U) := (Real.exp_log hU_pos).symm
            conv_lhs => rhs; rw [h1]
            rw [Real.rpow_def_of_pos hU_pos, Real.rpow_def_of_pos hU_pos, ← Real.exp_add]
            congr 1; ring
          calc (U ^ (-3 : ℝ) * (3 * U)) * 2 = 6 * (U ^ (-3 : ℝ) * U) := by ring
            _ = 6 * U ^ (-2 : ℝ) := by rw [hU_add]
  obtain ⟨hlb_u, hlt_u, _⟩ := selbergLocalSigma_bounds (T := U) hx_exp16 t
  have hu_pos : 0 < u₁_fn t :=
    lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 8) hlogx_pos)
      (by dsimp [u₁_fn]; linarith [hlb_u])
  have hu_lt1 : u₁_fn t < 1 := by dsimp [u₁_fn]; linarith
  have hu_tail : u₁_fn t ^ 2 * x ^ (8 * u₁_fn t) *
      (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + M_tr) * ‖selbergCubicTaylorPoly x (k + M_tr) t‖) ≤
      6 / Real.log x := by
    have hx8_le : u₁_fn t ^ 2 * x ^ (8 * u₁_fn t) ≤ U := by
      have h1 : u₁_fn t ^ 2 ≤ 1 := pow_le_one₀ hu_pos.le hu_lt1.le
      have h2 : x ^ (8 * u₁_fn t) ≤ U := by
        dsimp [x]
        rw [← Real.rpow_mul hU_pos.le]
        have hexp_le1 : η * (8 * u₁_fn t) ≤ 1 := by
          have hm8 : η * (8 * u₁_fn t) ≤ (1 / 12) * (8 * 1) :=
            mul_le_mul hη_12 (by linarith [hu_lt1]) (by linarith [hu_pos]) (by norm_num)
          linarith
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le1).trans_eq
          (Real.rpow_one U)
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hx_pos.le _) zero_le_one).trans_eq (one_mul U)
    have hlogx_le_U : Real.log x ≤ U := by
      rw [hlogx_eq]
      have hη1 : η ≤ 1 := hη_12.trans (by norm_num)
      have hlogU_U : Real.log U ≤ U := (Real.log_le_sub_one_of_pos hU_pos).trans (by linarith)
      exact (mul_le_of_le_one_left hlogU_pos.le hη1).trans hlogU_U
    calc u₁_fn t ^ 2 * x ^ (8 * u₁_fn t) * _
        ≤ U * (6 * U ^ (-2 : ℝ)) :=
          mul_le_mul hx8_le htail_bd
            (tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _))
            hU_pos.le
      _ = 6 / U := by
          rw [Real.rpow_neg hU_pos.le, Real.rpow_two, sq, mul_inv_rev]
          calc U * (6 * (U⁻¹ * U⁻¹)) = 6 * U⁻¹ * (U * U⁻¹) := by ring
            _ = 6 / U := by rw [mul_inv_cancel₀ hU_pos.ne', mul_one, div_eq_mul_inv]
      _ ≤ 6 / Real.log x := div_le_div_of_nonneg_left (by norm_num) hlogx_pos hlogx_le_U
  set S_fin : ℝ := ∑ k ∈ Finset.range M_tr,
    (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖
  have hS_fin_nn : 0 ≤ S_fin :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _)
  have hE1_le2 : |E₁ t| ≤ C_strip *
      (7 / Real.log x + u₁_fn t ^ 2 * Real.log U +
        u₁_fn t ^ 2 * x ^ (8 * u₁_fn t) * S_fin) := by
    rw [htsum_sp] at hE1_le1
    have hsum_in : 1 / Real.log x + u₁_fn t ^ 2 * Real.log U +
        u₁_fn t ^ 2 * x ^ (8 * u₁_fn t) *
          (S_fin + ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + M_tr) *
            ‖selbergCubicTaylorPoly x (k + M_tr) t‖) ≤
        7 / Real.log x + u₁_fn t ^ 2 * Real.log U +
          u₁_fn t ^ 2 * x ^ (8 * u₁_fn t) * S_fin := by
      rw [mul_add]
      have : 1 / Real.log x + 6 / Real.log x = 7 / Real.log x := by ring
      linarith [hu_tail]
    exact hE1_le1.trans (mul_le_mul_of_nonneg_left hsum_in hC_strip.le)
  have hpow3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (a + b + c) ^ (2 * q) ≤ (4 : ℝ) ^ (2 * q) * (a ^ (2 * q) + b ^ (2 * q) + c ^ (2 * q)) :=
    fun a b c ha hb hc ↦ by
      have h1 := add_pow_le_two_pow_mul (add_nonneg ha hb) hc (2 * q)
      have h2 := add_pow_le_two_pow_mul ha hb (2 * q)
      have h22 : (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * q) = (4 : ℝ) ^ (2 * q) := by
        rw [← mul_pow]; norm_num
      have h1_le_2 : c ^ (2 * q) ≤ (2 : ℝ) ^ (2 * q) * c ^ (2 * q) :=
        le_mul_of_one_le_left (pow_nonneg hc _) (one_le_pow₀ (by norm_num))
      calc (a + b + c) ^ (2 * q)
          ≤ (2 : ℝ) ^ (2 * q) * ((a + b) ^ (2 * q) + c ^ (2 * q)) := h1
        _ ≤ (2 : ℝ) ^ (2 * q) *
              ((2 : ℝ) ^ (2 * q) * (a ^ (2 * q) + b ^ (2 * q)) +
                (2 : ℝ) ^ (2 * q) * c ^ (2 * q)) :=
            mul_le_mul_of_nonneg_left (add_le_add h2 h1_le_2) (pow_nonneg zero_le_two _)
        _ = (4 : ℝ) ^ (2 * q) * (a ^ (2 * q) + b ^ (2 * q) + c ^ (2 * q)) := by
            rw [← mul_add, ← mul_assoc, h22, add_assoc]
  have hholder : S_fin ^ (2 * q) ≤
      (2 : ℝ) ^ (2 * q - 1) * ∑ k ∈ Finset.range M_tr,
        (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖ ^ (2 * q) := by
    have hh := sum_mul_pow_le (Finset.range M_tr)
      (w := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
      (f := fun k : ℕ ↦ ‖selbergCubicTaylorPoly x k t‖)
      (fun _ _ ↦ pow_nonneg (by norm_num) _) (fun _ _ ↦ norm_nonneg _) (by omega : 1 ≤ 2 * q)
    have hgeom_le2 : ∑ k ∈ Finset.range M_tr, (1 / 2 : ℝ) ^ k ≤ 2 :=
      sum_range_half_pow_le_two M_tr
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by norm_num) _) hgeom_le2 _)
      (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (norm_nonneg _) _)))
  have h3rd : (u₁_fn t ^ 2 * x ^ (8 * u₁_fn t) * S_fin) ^ (2 * q) ≤
      (2 : ℝ) ^ (2 * q - 1) *
        ∑ k ∈ Finset.range M_tr, (1 / 2 : ℝ) ^ k *
          ((S_wt / 2) * (u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) +
            (1 / (2 * S_wt)) * ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q))) := by
    have hp_u : (u₁_fn t ^ 2) ^ (2 * q) = u₁_fn t ^ (4 * q) := by
      rw [← pow_mul]; congr 1; ring
    have hp_x : (x ^ (8 * u₁_fn t)) ^ (2 * q) = x ^ ((16 * q : ℝ) * u₁_fn t) := by
      rw [← Real.rpow_mul_natCast hx_pos.le]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, hp_u, hp_x]
    calc u₁_fn t ^ (4 * q) * x ^ ((16 * q : ℝ) * u₁_fn t) * S_fin ^ (2 * q)
        ≤ u₁_fn t ^ (4 * q) * x ^ ((16 * q : ℝ) * u₁_fn t) *
            ((2 : ℝ) ^ (2 * q - 1) * ∑ k ∈ Finset.range M_tr,
              (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖ ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left hholder
            (mul_nonneg (pow_nonneg hu_pos.le _) (Real.rpow_nonneg hx_pos.le _))
      _ = (2 : ℝ) ^ (2 * q - 1) * ∑ k ∈ Finset.range M_tr,
            (1 / 2 : ℝ) ^ k *
              ((u₁_fn t ^ (4 * q) * x ^ ((16 * q : ℝ) * u₁_fn t)) *
                ‖selbergCubicTaylorPoly x k t‖ ^ (2 * q)) := by
          rw [← mul_assoc, mul_comm (u₁_fn t ^ (4 * q) * _) ((2 : ℝ) ^ _), mul_assoc,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (pow_nonneg zero_le_two _)
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
          set A_u : ℝ := u₁_fn t ^ (4 * q) * x ^ ((16 * q : ℝ) * u₁_fn t)
          set B_k : ℝ := ‖selbergCubicTaylorPoly x k t‖ ^ (2 * q)
          have hsq_A : A_u ^ 2 = u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t) := by
            dsimp [A_u]
            rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hx_pos.le]
            congr 1
            · congr 1; ring
            · congr 1; push_cast; ring
          have hsq_B : B_k ^ 2 = ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q)) := by
            dsimp [B_k]; rw [← pow_mul, mul_comm (2 * q) 2]
          rw [← hsq_A, ← hsq_B]
          have ham : 2 * S_wt * (A_u * B_k) ≤ S_wt ^ 2 * A_u ^ 2 + B_k ^ 2 := by
            have hsq0 : 0 ≤ (S_wt * A_u - B_k) ^ 2 := sq_nonneg _
            have hexp : (S_wt * A_u - B_k) ^ 2 =
                (S_wt ^ 2 * A_u ^ 2 + B_k ^ 2) - 2 * S_wt * (A_u * B_k) := by ring
            linarith
          calc A_u * B_k = (2 * S_wt * (A_u * B_k)) / (2 * S_wt) := by
                rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hS_wt_pos.ne')]
            _ ≤ (S_wt ^ 2 * A_u ^ 2 + B_k ^ 2) / (2 * S_wt) :=
                div_le_div_of_nonneg_right ham (mul_nonneg zero_le_two hS_wt_pos.le)
            _ = (S_wt / 2) * A_u ^ 2 + (1 / (2 * S_wt)) * B_k ^ 2 := by
                rw [add_div, sq S_wt, mul_assoc S_wt S_wt, mul_comm (2 : ℝ) S_wt,
                  mul_div_mul_left _ _ hS_wt_pos.ne']
                ring
  have hpow_E1 := pow_le_pow_left₀ (abs_nonneg _) hE1_le2 (2 * q)
  rw [mul_pow] at hpow_E1
  have hmid_pow : (u₁_fn t ^ 2 * Real.log U) ^ (2 * q) =
      (Real.log U) ^ (2 * q) * u₁_fn t ^ (4 * q) := by
    rw [mul_pow, ← pow_mul, show 2 * (2 * q) = 4 * q by ring, mul_comm]
  calc |E₁ t| ^ (2 * q)
      ≤ C_strip ^ (2 * q) *
          ((4 : ℝ) ^ (2 * q) * ((7 / Real.log x) ^ (2 * q) +
            (u₁_fn t ^ 2 * Real.log U) ^ (2 * q) +
            (u₁_fn t ^ 2 * x ^ (8 * u₁_fn t) * S_fin) ^ (2 * q))) :=
        hpow_E1.trans (mul_le_mul_of_nonneg_left
          (hpow3 _ _ _ (div_nonneg (by norm_num) hlogx_pos.le)
            (mul_nonneg (sq_nonneg _) hlogU_pos.le)
            (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx_pos.le _)) hS_fin_nn))
          (pow_nonneg hC_strip.le _))
    _ ≤ _ := by
        rw [hmid_pow, ← mul_assoc, mul_comm (C_strip ^ (2 * q)) ((4 : ℝ) ^ (2 * q))]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h3rd)
          (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hC_strip.le _))

/-- **High even-moment bound for `Complex.selbergS1 - selbergConstOffset - selbergRawPoly`**:
for every `q ≥ 1`, there exists `η₁ > 0` such that for every `0 < η ≤ η₁`, there exists `C > 0`
satisfying
`∫ t in U..(2 * U), |Complex.selbergS1 t - selbergConstOffset - selbergRawPoly ⌊U ^ η⌋₊ t| ^ (2 * q)
  ≤ C * U / (Real.log U) ^ (2 * q)` for all `100 ≤ U`. -/
theorem exists_selbergS1_sub_rawPoly_moment_le {q : ℕ} (hq : 1 ≤ q) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ {η : ℝ}, 0 < η → η ≤ η₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 100 ≤ U →
        (∫ t in U..(2 * U),
          |Complex.selbergS1 t - selbergConstOffset -
            selbergRawPoly ⌊U ^ η⌋₊ t| ^ (2 * q)) ≤
          C * U / (Real.log U) ^ (2 * q) := by
  obtain ⟨C_strip, hC_strip, hstrip⟩ := exists_pointwise_strip_cubic_logDeriv_bound
  obtain ⟨η_loc1, hη_loc1, hloc1⟩ :=
    exists_selbergLocalSigma_moment_le (m := 4 * q) (by omega) (B := 0) le_rfl
  obtain ⟨η_loc2, hη_loc2, hloc2⟩ :=
    exists_selbergLocalSigma_moment_le (m := 8 * q) (by omega) (B := (32 * q : ℝ)) (by positivity)
  obtain ⟨C_tay, hC_tay, htay⟩ :=
    exists_selbergCubicTaylorPoly_moment_le (q := 2 * q) (by omega)
  obtain ⟨C_full, hC_full, hfull⟩ := exists_selbergCubicFullApprox_sub_raw_moment_le hq
  let η₁ : ℝ := min (1 / (12 * (q : ℝ))) (min η_loc1 η_loc2)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hη₁_pos : 0 < η₁ := lt_min (by positivity) (lt_min hη_loc1 hη_loc2)
  refine ⟨η₁, hη₁_pos, fun {η} hη0 hη_hi ↦ ?_⟩
  have hη_12q : η ≤ 1 / (12 * (q : ℝ)) := hη_hi.trans (min_le_left _ _)
  have hη_12 : η ≤ 1 / 12 := hη_12q.trans
    (one_div_le_one_div_of_le (by norm_num) (by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith))
  obtain ⟨C_L1, hC_L1, hL1_bd⟩ :=
    hloc1 hη0 (hη_hi.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨C_L2, hC_L2, hL2_bd⟩ :=
    hloc2 hη0 (hη_hi.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let U_thr : ℝ := max 100 (Real.exp (32 / η))
  have hU_thr_ge100 : 100 ≤ U_thr := le_max_left 100 _
  let M_sm : ℝ := |Complex.selbergS1 10| + 2 * U_thr * (5 * Real.log (2 * U_thr) + 23) +
    |selbergConstOffset| + 4 * U_thr + 1
  let C_sm : ℝ := M_sm ^ (2 * q) * (Real.log U_thr) ^ (2 * q) + 1
  let C_e1 : ℝ := (4 : ℝ) ^ (2 * q) * C_strip ^ (2 * q) *
    ((7 / η) ^ (2 * q) + C_L1 +
      (2 : ℝ) ^ (2 * q) * ((1 / 2 : ℝ) * C_L2 + (1 / 2 : ℝ) * C_tay)) + 1
  let C_big : ℝ := (2 : ℝ) ^ (2 * q) * (C_e1 + C_full / η ^ (2 * q)) + 1
  let C_fin : ℝ := max C_big C_sm + 1
  have hC_fin_pos : 0 < C_fin := by
    have : 0 < C_big := by dsimp [C_big, C_e1]; positivity
    exact lt_of_lt_of_le this ((le_max_left _ _).trans (by dsimp [C_fin]; linarith))
  refine ⟨C_fin, hC_fin_pos, fun U hU ↦ ?_⟩
  obtain ⟨hU_pos, hlogU_ge1, hlogU_pos⟩ := pos_and_one_le_log_of_ge_hundred hU
  have hsqrt_U : Real.log U ≤ U ^ (1 / 2 : ℝ) := by
    have hy_ge : 10 ≤ U ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt U := Real.sqrt_le_sqrt (by linarith)
    have hly := Real.log_le_sub_one_of_pos (by linarith : 0 < U ^ (1 / 2 : ℝ) / 2)
    rw [Real.log_div (by linarith) two_ne_zero, Real.log_rpow hU_pos] at hly
    have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    linarith
  set x : ℝ := U ^ η
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hU_pos η
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow (by linarith) hη0.le
  let E_tot : ℝ → ℝ := fun t ↦
    Complex.selbergS1 t - selbergConstOffset - selbergRawPoly ⌊x⌋₊ t
  have hc_Etot : ContinuousOn (fun t : ℝ ↦ |E_tot t| ^ (2 * q)) (Set.Ici 0) :=
    (((Complex.continuousOn_selbergS1.sub continuousOn_const).sub
      (continuous_selbergRawPoly ⌊x⌋₊).continuousOn).abs).pow (2 * q)
  have hint_Etot : IntervalIntegrable (fun t : ℝ ↦ |E_tot t| ^ (2 * q)) volume U (2 * U) :=
    (hc_Etot.mono fun y hy ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact le_trans (by linarith) hy.1).intervalIntegrable
  by_cases hU_big : U_thr ≤ U
  · have hexp_le_U : Real.exp (32 / η) ≤ U := (le_max_right 100 _).trans hU_big
    have hlogx_eq : Real.log x = η * Real.log U := by
      dsimp [x]; rw [Real.log_rpow hU_pos, mul_comm]
    have hlogx_ge32 : 32 ≤ Real.log x := by
      have h1 := Real.log_le_log (Real.exp_pos _) hexp_le_U
      rw [Real.log_exp, div_le_iff₀ hη0] at h1
      linarith [hlogx_eq]
    have hlogx_pos : 0 < Real.log x := by linarith
    have hx_exp16 : Real.exp 16 ≤ x := by
      rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have hx_ge4 : 4 ≤ x := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ zero_le_two he1 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      exact he2.trans ((Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 16)).trans hx_exp16)
    have hx_U6 : x ≤ U ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (hη_12.trans (by norm_num))
    have hx_6q_le_U : x ^ (3 * (2 * q)) ≤ U := by
      calc (U ^ η) ^ (3 * (2 * q))
          = U ^ (η * ((3 * (2 * q) : ℕ) : ℝ)) :=
            (Real.rpow_mul_natCast hU_pos.le η (3 * (2 * q))).symm
        _ ≤ U ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have hm := (le_div_iff₀ (by positivity : 0 < 12 * (q : ℝ))).mp hη_12q
            push_cast; linarith
        _ = U := Real.rpow_one U
    have hx_3q_le_U : x ^ (3 * q) ≤ U :=
      (pow_le_pow_right₀ hx_ge1 (by omega : 3 * q ≤ 3 * (2 * q))).trans hx_6q_le_U
    let E₁ : ℝ → ℝ := fun t ↦
      Complex.selbergS1 t - selbergConstOffset - selbergCubicFullApprox x t
    let E₂ : ℝ → ℝ := fun t ↦ selbergCubicFullApprox x t - selbergRawPoly ⌊x⌋₊ t
    have hc_E1 : ContinuousOn (fun t : ℝ ↦ |E₁ t| ^ (2 * q)) (Set.Ici 0) :=
      (((Complex.continuousOn_selbergS1.sub continuousOn_const).sub
        (continuous_selbergCubicFullApprox x).continuousOn).abs).pow (2 * q)
    have hint_E1 : IntervalIntegrable (fun t : ℝ ↦ |E₁ t| ^ (2 * q)) volume U (2 * U) :=
      (hc_E1.mono fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact le_trans (by linarith) hy.1).intervalIntegrable
    have hint_E2 : IntervalIntegrable (fun t : ℝ ↦ |E₂ t| ^ (2 * q)) volume U (2 * U) :=
      Continuous.intervalIntegrable
        ((((continuous_selbergCubicFullApprox x).sub (continuous_selbergRawPoly ⌊x⌋₊)).abs).pow
          (2 * q)) (μ := volume) U (2 * U)
    set M_tr : ℕ := ⌊6 * Real.log U⌋₊ + 1
    set S_wt : ℝ := (Real.log U) ^ (6 * q)
    have hS_wt_pos : 0 < S_wt := by dsimp [S_wt]; positivity
    let u₁_fn : ℝ → ℝ := fun t ↦ selbergLocalSigma U x t - 1 / 2
    let R_dom : ℝ → ℝ := fun t ↦
      (4 : ℝ) ^ (2 * q) * C_strip ^ (2 * q) *
        ((7 / Real.log x) ^ (2 * q) +
          (Real.log U) ^ (2 * q) * u₁_fn t ^ (4 * q) +
          (2 : ℝ) ^ (2 * q - 1) *
            ∑ k ∈ Finset.range M_tr, (1 / 2 : ℝ) ^ k *
              ((S_wt / 2) * (u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) +
                (1 / (2 * S_wt)) * ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q))))
    have hae_E1 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc U (2 * U)),
        |E₁ t| ^ (2 * q) ≤ R_dom t :=
      selbergS1_sub_cubicFullApprox_pow_ae_le hq hC_strip hstrip hη0 hη_12 hU hexp_le_U
    have hint_u4 : IntervalIntegrable (fun t : ℝ ↦ u₁_fn t ^ (4 * q)) volume U (2 * U) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hm : Measurable (fun t : ℝ ↦ u₁_fn t ^ (4 * q)) :=
        ((measurable_selbergLocalSigma U x).sub measurable_const).pow_const (4 * q)
      exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        hm.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          obtain ⟨hlb, hlt, _⟩ := selbergLocalSigma_bounds (T := U) hx_exp16 t
          have h0 : 0 ≤ u₁_fn t := by
            dsimp [u₁_fn]; linarith [div_pos (by norm_num : (0 : ℝ) < 8) hlogx_pos]
          have h1 : u₁_fn t ≤ 1 := by dsimp [u₁_fn]; linarith
          rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
          exact pow_le_one₀ h0 h1)
    have hint_u8 : IntervalIntegrable
        (fun t : ℝ ↦ u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) volume U (2 * U) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hm1 : Measurable u₁_fn := (measurable_selbergLocalSigma U x).sub measurable_const
      have hm : Measurable (fun t : ℝ ↦ u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) :=
        (hm1.pow_const (8 * q)).mul (measurable_const.pow (hm1.const_mul (32 * q : ℝ)))
      exact (integrableOn_const (C := x ^ (32 * q : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        hm.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          obtain ⟨hlb, hlt, _⟩ := selbergLocalSigma_bounds (T := U) hx_exp16 t
          have h0 : 0 ≤ u₁_fn t := by
            dsimp [u₁_fn]; linarith [div_pos (by norm_num : (0 : ℝ) < 8) hlogx_pos]
          have h1 : u₁_fn t ≤ 1 := by dsimp [u₁_fn]; linarith
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h0 _) (Real.rpow_nonneg hx_pos.le _))]
          calc u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)
              ≤ 1 * x ^ ((32 * q : ℝ) * 1) :=
                mul_le_mul (pow_le_one₀ h0 h1)
                  (Real.rpow_le_rpow_of_exponent_le hx_ge1
                    (mul_le_mul_of_nonneg_left h1 (by positivity)))
                  (Real.rpow_nonneg hx_pos.le _) zero_le_one
            _ = x ^ (32 * q : ℝ) := by rw [one_mul, mul_one])
    have hint_k : ∀ k : ℕ, IntervalIntegrable
        (fun t : ℝ ↦ (1 / 2 : ℝ) ^ k *
          ((S_wt / 2) * (u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) +
            (1 / (2 * S_wt)) * ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q))))
        volume U (2 * U) := fun k ↦
      ((hint_u8.const_mul (S_wt / 2)).add
        ((Continuous.intervalIntegrable
          ((continuous_selbergCubicTaylorPoly x k).norm.pow (2 * (2 * q)))
          (μ := volume) U (2 * U)).const_mul (1 / (2 * S_wt)))).const_mul _
    have hint_sum_k : IntervalIntegrable
        (fun t : ℝ ↦ ∑ k ∈ Finset.range M_tr, (1 / 2 : ℝ) ^ k *
          ((S_wt / 2) * (u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) +
            (1 / (2 * S_wt)) * ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q))))
        volume U (2 * U) := by
      let fk : ℕ → ℝ → ℝ := fun k t ↦ (1 / 2 : ℝ) ^ k *
        ((S_wt / 2) * (u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) +
          (1 / (2 * S_wt)) * ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q)))
      have hfn : (fun t : ℝ ↦ ∑ k ∈ Finset.range M_tr, fk k t) =
          ∑ k ∈ Finset.range M_tr, fk k := by
        ext t; rw [Finset.sum_apply]
      exact hfn ▸ IntervalIntegrable.sum (Finset.range M_tr) fun k _ ↦ hint_k k
    have hint_Rdom : IntervalIntegrable R_dom volume U (2 * U) :=
      ((intervalIntegrable_const.add (hint_u4.const_mul ((Real.log U) ^ (2 * q)))).add
        (hint_sum_k.const_mul ((2 : ℝ) ^ (2 * q - 1)))).const_mul
        ((4 : ℝ) ^ (2 * q) * C_strip ^ (2 * q))
    have hE1_int_le : (∫ t in U..(2 * U), |E₁ t| ^ (2 * q)) ≤
        C_e1 * U / (Real.log U) ^ (2 * q) := by
      have hm_ae : (∫ t in U..(2 * U), |E₁ t| ^ (2 * q)) ≤ ∫ t in U..(2 * U), R_dom t := by
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        exact MeasureTheory.integral_mono_ae hint_E1.1 hint_Rdom.1 hae_E1
      dsimp only [R_dom] at hm_ae
      have h1_2 : IntervalIntegrable
          (fun t : ℝ ↦ (7 / Real.log x) ^ (2 * q) + (Real.log U) ^ (2 * q) * u₁_fn t ^ (4 * q))
          volume U (2 * U) :=
        intervalIntegrable_const.add (hint_u4.const_mul _)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add h1_2 (hint_sum_k.const_mul _),
        intervalIntegral.integral_add intervalIntegrable_const (hint_u4.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k] at hm_ae
      have hu4_val : (Real.log U) ^ (2 * q) * (∫ t in U..(2 * U), u₁_fn t ^ (4 * q)) ≤
          C_L1 * U / (Real.log U) ^ (2 * q) := by
        have hb := hL1_bd U hU
        simp only [zero_mul, Real.rpow_zero, mul_one] at hb
        calc (Real.log U) ^ (2 * q) * (∫ t in U..(2 * U), u₁_fn t ^ (4 * q))
            ≤ (Real.log U) ^ (2 * q) * (C_L1 * U / (Real.log U) ^ (4 * q)) :=
              mul_le_mul_of_nonneg_left hb (pow_nonneg hlogU_pos.le _)
          _ = C_L1 * U / (Real.log U) ^ (2 * q) := by
              rw [show 4 * q = 2 * q + 2 * q by ring, pow_add, ← div_div,
                mul_comm ((Real.log U) ^ (2 * q)),
                div_mul_cancel₀ _ (pow_ne_zero (2 * q) hlogU_pos.ne')]
      have hk_each : ∀ k : ℕ,
          (∫ t in U..(2 * U),
            ((S_wt / 2) * (u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) +
              (1 / (2 * S_wt)) * ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q)))) ≤
            ((1 / 2 : ℝ) * C_L2 + (1 / 2 : ℝ) * C_tay) * U / (Real.log U) ^ (2 * q) := fun k ↦ by
        have hint_tay_k : IntervalIntegrable
            (fun t : ℝ ↦ ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q))) volume U (2 * U) :=
          Continuous.intervalIntegrable
            ((continuous_selbergCubicTaylorPoly x k).norm.pow (2 * (2 * q)))
            (μ := volume) U (2 * U)
        rw [intervalIntegral.integral_add (hint_u8.const_mul _) (hint_tay_k.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hb2 := hL2_bd U hU
        have hbt := htay (by linarith : 2 ≤ x) hx_6q_le_U k
        have hlogx_pow : (Real.log x) ^ (2 * (2 * q)) ≤ (Real.log U) ^ (4 * q) := by
          rw [hlogx_eq, show 2 * (2 * q) = 4 * q by ring]
          refine pow_le_pow_left₀ (mul_nonneg hη0.le hlogU_pos.le) ?_ (4 * q)
          have hη1 : η ≤ 1 := hη_12.trans (by norm_num)
          exact mul_le_of_le_one_left hlogU_pos.le hη1
        have hp1 : (S_wt / 2) * (∫ t in U..(2 * U),
              u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) ≤
            ((1 / 2 : ℝ) * C_L2) * U / (Real.log U) ^ (2 * q) := by
          calc (S_wt / 2) * _ ≤ (S_wt / 2) * (C_L2 * U / (Real.log U) ^ (8 * q)) :=
                mul_le_mul_of_nonneg_left hb2 (by positivity)
            _ = ((1 / 2 : ℝ) * C_L2) * U / (Real.log U) ^ (2 * q) := by
                dsimp [S_wt]
                rw [eq_div_iff (pow_ne_zero (2 * q) hlogU_pos.ne'),
                  show 8 * q = 6 * q + 2 * q by ring, pow_add, ← div_div, mul_assoc,
                  div_mul_cancel₀ _ (pow_ne_zero (2 * q) hlogU_pos.ne')]
                calc ((Real.log U) ^ (6 * q) / 2) * (C_L2 * U / (Real.log U) ^ (6 * q))
                    = (1 / 2 : ℝ) * C_L2 * U *
                        ((Real.log U) ^ (6 * q) / (Real.log U) ^ (6 * q)) := by ring
                  _ = ((1 / 2 : ℝ) * C_L2) * U := by
                      rw [div_self (pow_ne_zero (6 * q) hlogU_pos.ne')]; ring
        have hp2 : (1 / (2 * S_wt)) * (∫ t in U..(2 * U),
              ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q))) ≤
            ((1 / 2 : ℝ) * C_tay) * U / (Real.log U) ^ (2 * q) := by
          calc (1 / (2 * S_wt)) * _
              ≤ (1 / (2 * S_wt)) * (C_tay * U * (Real.log U) ^ (4 * q)) :=
                mul_le_mul_of_nonneg_left
                  (hbt.trans (mul_le_mul_of_nonneg_left hlogx_pow (by positivity)))
                  (by positivity)
            _ = ((1 / 2 : ℝ) * C_tay) * U / (Real.log U) ^ (2 * q) := by
                dsimp [S_wt]
                rw [show 6 * q = 4 * q + 2 * q by ring, pow_add]
                calc (1 / (2 * ((Real.log U) ^ (4 * q) * (Real.log U) ^ (2 * q)))) *
                      (C_tay * U * (Real.log U) ^ (4 * q))
                    = (1 / 2 : ℝ) * ((C_tay * U * (Real.log U) ^ (4 * q)) /
                        ((Real.log U) ^ (4 * q) * (Real.log U) ^ (2 * q))) := by ring
                  _ = ((1 / 2 : ℝ) * C_tay) * U / (Real.log U) ^ (2 * q) := by
                      rw [mul_comm ((Real.log U) ^ (4 * q)) ((Real.log U) ^ (2 * q)),
                        mul_div_mul_right _ _ (pow_ne_zero (4 * q) hlogU_pos.ne')]
                      ring
        exact (add_le_add hp1 hp2).trans_eq (by rw [← add_div, ← add_mul])
      have hsum_k_int :
          (2 : ℝ) ^ (2 * q - 1) *
            ∑ k ∈ Finset.range M_tr,
              ∫ t in U..(2 * U),
                (1 / 2 : ℝ) ^ k *
                  ((S_wt / 2) * (u₁_fn t ^ (8 * q) * x ^ ((32 * q : ℝ) * u₁_fn t)) +
                    (1 / (2 * S_wt)) * ‖selbergCubicTaylorPoly x k t‖ ^ (2 * (2 * q))) ≤
          (2 : ℝ) ^ (2 * q) * (((1 / 2 : ℝ) * C_L2 + (1 / 2 : ℝ) * C_tay) * U /
            (Real.log U) ^ (2 * q)) := by
        have hgeom_le2 : ∑ k ∈ Finset.range M_tr, (1 / 2 : ℝ) ^ k ≤ 2 :=
          sum_range_half_pow_le_two M_tr
        have hpow_sp : (2 : ℝ) ^ (2 * q - 1) * 2 = (2 : ℝ) ^ (2 * q) := by
          rw [← pow_succ, show 2 * q - 1 + 1 = 2 * q by omega]
        calc (2 : ℝ) ^ (2 * q - 1) * ∑ k ∈ Finset.range M_tr, _
            ≤ (2 : ℝ) ^ (2 * q - 1) * ∑ k ∈ Finset.range M_tr,
                (1 / 2 : ℝ) ^ k *
                  (((1 / 2 : ℝ) * C_L2 + (1 / 2 : ℝ) * C_tay) * U / (Real.log U) ^ (2 * q)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
              rw [intervalIntegral.integral_const_mul]
              exact mul_le_mul_of_nonneg_left (hk_each k) (by positivity)
          _ = (2 : ℝ) ^ (2 * q - 1) * (∑ k ∈ Finset.range M_tr, (1 / 2 : ℝ) ^ k) *
                (((1 / 2 : ℝ) * C_L2 + (1 / 2 : ℝ) * C_tay) * U / (Real.log U) ^ (2 * q)) := by
              rw [← Finset.sum_mul, ← mul_assoc]
          _ ≤ (2 : ℝ) ^ (2 * q - 1) * 2 *
                (((1 / 2 : ℝ) * C_L2 + (1 / 2 : ℝ) * C_tay) * U / (Real.log U) ^ (2 * q)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hgeom_le2 (by positivity)) (by positivity)
          _ = _ := by rw [hpow_sp]
      have hconst_7 : (2 * U - U) * (7 / Real.log x) ^ (2 * q) =
          (7 / η) ^ (2 * q) * U / (Real.log U) ^ (2 * q) := by
        rw [show 2 * U - U = U by ring, hlogx_eq, div_mul_eq_div_div, div_pow]
        ring
      rw [hconst_7] at hm_ae
      calc (∫ t in U..(2 * U), |E₁ t| ^ (2 * q))
          ≤ (4 : ℝ) ^ (2 * q) * C_strip ^ (2 * q) *
              ((7 / η) ^ (2 * q) * U / (Real.log U) ^ (2 * q) +
                C_L1 * U / (Real.log U) ^ (2 * q) +
                (2 : ℝ) ^ (2 * q) * (((1 / 2 : ℝ) * C_L2 + (1 / 2 : ℝ) * C_tay) * U /
                  (Real.log U) ^ (2 * q))) :=
            hm_ae.trans (mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add le_rfl hu4_val) hsum_k_int) (by positivity))
        _ ≤ C_e1 * U / (Real.log U) ^ (2 * q) := by
            rw [← mul_div_assoc ((2 : ℝ) ^ (2 * q)), ← add_div, ← add_div, ← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlogU_pos.le _)
            have hdist : (4 : ℝ) ^ (2 * q) * C_strip ^ (2 * q) *
                ((7 / η) ^ (2 * q) * U + C_L1 * U +
                  (2 : ℝ) ^ (2 * q) * (((1 / 2 : ℝ) * C_L2 + (1 / 2 : ℝ) * C_tay) * U)) =
                ((4 : ℝ) ^ (2 * q) * C_strip ^ (2 * q) *
                  ((7 / η) ^ (2 * q) + C_L1 +
                    (2 : ℝ) ^ (2 * q) * ((1 / 2 : ℝ) * C_L2 + (1 / 2 : ℝ) * C_tay))) * U := by
              ring
            rw [hdist]
            exact mul_le_mul_of_nonneg_right (by dsimp [C_e1]; linarith) hU_pos.le
    have hE2_int_le : (∫ t in U..(2 * U), |E₂ t| ^ (2 * q)) ≤
        (C_full / η ^ (2 * q)) * U / (Real.log U) ^ (2 * q) := by
      have hf := hfull hx_ge4 hx_3q_le_U
      calc (∫ t in U..(2 * U), |E₂ t| ^ (2 * q))
          ≤ C_full * U / (Real.log x) ^ (2 * q) := hf
        _ = (C_full / η ^ (2 * q)) * U / (Real.log U) ^ (2 * q) := by
            rw [hlogx_eq, mul_pow, ← div_div]
            ring
    have hcomb_int : (∫ t in U..(2 * U), |E_tot t| ^ (2 * q)) ≤
        (2 : ℝ) ^ (2 * q) * ((∫ t in U..(2 * U), |E₁ t| ^ (2 * q)) +
          ∫ t in U..(2 * U), |E₂ t| ^ (2 * q)) := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : U ≤ 2 * U)
        hint_Etot ((hint_E1.add hint_E2).const_mul ((2 : ℝ) ^ (2 * q)))
        fun t _ ↦ by
          have hsum_e : E_tot t = E₁ t + E₂ t := by dsimp [E_tot, E₁, E₂]; ring
          rw [hsum_e]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) (2 * q)).trans
            (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) (2 * q))
      rwa [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hint_E1 hint_E2] at hm
    calc (∫ t in U..(2 * U), |E_tot t| ^ (2 * q))
        ≤ (2 : ℝ) ^ (2 * q) *
            (C_e1 * U / (Real.log U) ^ (2 * q) +
              (C_full / η ^ (2 * q)) * U / (Real.log U) ^ (2 * q)) :=
          hcomb_int.trans (mul_le_mul_of_nonneg_left (add_le_add hE1_int_le hE2_int_le)
            (by positivity))
      _ ≤ C_big * U / (Real.log U) ^ (2 * q) := by
          rw [← add_div, ← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlogU_pos.le _)
          have hdist : (2 : ℝ) ^ (2 * q) * (C_e1 * U + C_full / η ^ (2 * q) * U) =
              ((2 : ℝ) ^ (2 * q) * (C_e1 + C_full / η ^ (2 * q))) * U := by ring
          rw [hdist]
          exact mul_le_mul_of_nonneg_right (by dsimp [C_big]; linarith) hU_pos.le
      _ ≤ C_fin * U / (Real.log U) ^ (2 * q) := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlogU_pos.le _)
          exact mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (by dsimp [C_fin]; linarith)) hU_pos.le
  · push Not at hU_big
    have hpt_sm : ∀ t ∈ Set.Icc U (2 * U), |E_tot t| ≤ M_sm := fun t ht ↦ by
      have hs1_bd := abs_selbergS1_le_of_mem_Icc_two_mul hU hU_big.le ht
      have hN_le : (⌊x⌋₊ : ℝ) ≤ U_thr := by
        refine (Nat.floor_le hx_pos.le).trans ?_
        calc U ^ η ≤ U ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
              (hη_12.trans (by norm_num))
          _ = U := Real.rpow_one U
          _ ≤ U_thr := hU_big.le
      have hraw_bd : |selbergRawPoly ⌊x⌋₊ t| ≤ 4 * U_thr := by
        rw [selbergRawPoly_def]
        calc |∑ n ∈ Finset.Icc 2 ⌊x⌋₊, _|
            ≤ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (2 : ℝ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
              have hn2 := (Finset.mem_Icc.mp hn).1
              have hrc : (1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
                  ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ)) = selbergRawCoeff n := by
                dsimp [selbergRawCoeff]; simp [hn2]
              rw [hrc, abs_mul, abs_of_nonneg (selbergRawCoeff_nonneg n)]
              exact (mul_le_of_le_one_right (selbergRawCoeff_nonneg n)
                (Real.abs_cos_le_one _)).trans (selbergRawCoeff_le_two n)
          _ ≤ 4 * U_thr := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
              have : ((⌊x⌋₊ + 1 - 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
                exact_mod_cast (by omega : ⌊x⌋₊ + 1 - 2 ≤ ⌊x⌋₊)
              linarith
      dsimp [E_tot, M_sm]
      have ha := abs_sub (Complex.selbergS1 t - selbergConstOffset) (selbergRawPoly ⌊x⌋₊ t)
      have hb := abs_sub (Complex.selbergS1 t) selbergConstOffset
      linarith
    have hlog_pow_le : (Real.log U) ^ (2 * q) ≤ (Real.log U_thr) ^ (2 * q) :=
      pow_le_pow_left₀ hlogU_pos.le (Real.log_le_log hU_pos hU_big.le) (2 * q)
    have hlog_Uthr_pos : 0 < Real.log U_thr := Real.log_pos (by linarith)
    calc (∫ t in U..(2 * U), |E_tot t| ^ (2 * q))
        ≤ ∫ _t in U..(2 * U), M_sm ^ (2 * q) :=
          intervalIntegral.integral_mono_on (μ := volume) (by linarith) hint_Etot
            intervalIntegrable_const fun t ht ↦
              pow_le_pow_left₀ (abs_nonneg _) (hpt_sm t ht) (2 * q)
      _ = M_sm ^ (2 * q) * U := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (C_sm / (Real.log U_thr) ^ (2 * q)) * U := by
          refine mul_le_mul_of_nonneg_right ?_ hU_pos.le
          rw [le_div_iff₀ (pow_pos hlog_Uthr_pos _)]
          dsimp [C_sm]; linarith
      _ ≤ (C_sm / (Real.log U) ^ (2 * q)) * U := by
          have hM_sm_nn : 0 ≤ M_sm := by
            dsimp [M_sm]
            have h1 := abs_nonneg (Complex.selbergS1 10)
            have h2 := abs_nonneg selbergConstOffset
            have h3 := Real.log_nonneg (by linarith [hU_thr_ge100] : (1 : ℝ) ≤ 2 * U_thr)
            have h4 : 0 ≤ 2 * U_thr * (5 * Real.log (2 * U_thr) + 23) :=
              mul_nonneg (by linarith [hU_thr_ge100]) (by linarith)
            linarith [hU_thr_ge100]
          have hCs_nn : 0 ≤ C_sm :=
            add_nonneg (mul_nonneg (pow_nonneg hM_sm_nn _) (pow_nonneg hlog_Uthr_pos.le _))
              zero_le_one
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hCs_nn (pow_pos hlogU_pos _) hlog_pow_le) hU_pos.le
      _ ≤ C_fin * U / (Real.log U) ^ (2 * q) := by
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlogU_pos.le _)
          exact mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (by dsimp [C_fin]; linarith)) hU_pos.le

/-! ### 3. Dyadic `[U, 2U]` Even-Moment Asymptotic for Shifted `selbergS1` -/

private lemma abs_pow_even_sub_le (x y : ℝ) {l : ℕ} (_hl : 1 ≤ l) :
    |(|x + y| ^ (2 * l) - |x| ^ (2 * l))| ≤
      (2 * l : ℝ) * (((2 : ℝ) ^ (2 * l - 1) + 1) * (|y| * |x| ^ (2 * l - 1)) +
        (2 : ℝ) ^ (2 * l - 1) * |y| ^ (2 * l)) := by
  have hmvt_nat : ∀ (n : ℕ) (u v : ℝ), 0 ≤ u → u ≤ v →
      v ^ n - u ^ n ≤ (n : ℝ) * (v - u) * v ^ (n - 1) := by
    intro n u v hu huv
    induction n with
    | zero => simp
    | succ k ih =>
      rcases k with _ | k
      · simp
      · have hv : 0 ≤ v := hu.trans huv
        have hsplit : v ^ (k + 2) - u ^ (k + 2) =
            v * (v ^ (k + 1) - u ^ (k + 1)) + (v - u) * u ^ (k + 1) := by ring
        have h1 : v * (v ^ (k + 1) - u ^ (k + 1)) ≤
            v * (((k + 1 : ℕ) : ℝ) * (v - u) * v ^ k) :=
          mul_le_mul_of_nonneg_left ih hv
        have h2 : (v - u) * u ^ (k + 1) ≤ (v - u) * v ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv (k + 1)) (sub_nonneg.mpr huv)
        rw [hsplit, Nat.add_sub_cancel]
        push_cast at h1 ⊢
        calc v * (v ^ (k + 1) - u ^ (k + 1)) + (v - u) * u ^ (k + 1)
            ≤ v * (((k : ℝ) + 1) * (v - u) * v ^ k) + (v - u) * v ^ (k + 1) :=
              add_le_add h1 h2
          _ = ((k : ℝ) + 1 + 1) * (v - u) * v ^ (k + 1) := by rw [pow_succ]; ring
  have h1 : |(|x + y| ^ (2 * l) - |x| ^ (2 * l))| ≤
      (2 * l : ℝ) * |y| * (|x + y| ^ (2 * l - 1) + |x| ^ (2 * l - 1)) := by
    rcases le_total |x + y| |x| with hle | hge
    · rw [abs_sub_comm (|x + y| ^ _),
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hle _))]
      have hm := hmvt_nat (2 * l) |x + y| |x| (abs_nonneg _) hle
      push_cast at hm
      have hdiff : |x| - |x + y| ≤ |y| := by
        have := abs_sub_abs_le_abs_sub x (x + y)
        rw [show x - (x + y) = -y by ring, abs_neg] at this
        linarith
      calc |x| ^ (2 * l) - |x + y| ^ (2 * l)
          ≤ (2 * l : ℝ) * (|x| - |x + y|) * |x| ^ (2 * l - 1) := hm
        _ ≤ (2 * l : ℝ) * |y| * (|x + y| ^ (2 * l - 1) + |x| ^ (2 * l - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by positivity))
              (by linarith [pow_nonneg (abs_nonneg (x + y)) (2 * l - 1)])
              (by positivity) (by positivity)
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hge _))]
      have hm := hmvt_nat (2 * l) |x| |x + y| (abs_nonneg _) hge
      push_cast at hm
      have hdiff : |x + y| - |x| ≤ |y| := by linarith [abs_add_le x y]
      calc |x + y| ^ (2 * l) - |x| ^ (2 * l)
          ≤ (2 * l : ℝ) * (|x + y| - |x|) * |x + y| ^ (2 * l - 1) := hm
        _ ≤ (2 * l : ℝ) * |y| * (|x + y| ^ (2 * l - 1) + |x| ^ (2 * l - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by positivity))
              (by linarith [pow_nonneg (abs_nonneg x) (2 * l - 1)])
              (by positivity) (by positivity)
  have hxy_pow : |x + y| ^ (2 * l - 1) ≤
      (2 : ℝ) ^ (2 * l - 1) * (|x| ^ (2 * l - 1) + |y| ^ (2 * l - 1)) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) _).trans
      (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) _)
  have hmul_y : |y| * |y| ^ (2 * l - 1) = |y| ^ (2 * l) := by
    rw [← pow_succ', show 2 * l - 1 + 1 = 2 * l by omega]
  calc |(|x + y| ^ (2 * l) - |x| ^ (2 * l))|
      ≤ (2 * l : ℝ) * |y| *
          ((2 : ℝ) ^ (2 * l - 1) * (|x| ^ (2 * l - 1) + |y| ^ (2 * l - 1)) +
            |x| ^ (2 * l - 1)) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add hxy_pow le_rfl) (by positivity))
    _ = (2 * l : ℝ) * (((2 : ℝ) ^ (2 * l - 1) + 1) * (|y| * |x| ^ (2 * l - 1)) +
          (2 : ℝ) ^ (2 * l - 1) * (|y| * |y| ^ (2 * l - 1))) := by ring
    _ = _ := by rw [hmul_y]

/-- **Dyadic `[U, 2U]` even-moment asymptotic for `Complex.selbergS1 t + a`**: for every real shift
`a : ℝ` and every `1 ≤ l`, there exist `M_inf > 0` and `C > 0` such that for all `100 ≤ U`,
`|(∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)) - M_inf * U| ≤ C * U / Real.log U`. -/
theorem exists_dyadic_selbergS1_even_moment (a : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    ∃ M_inf C : ℝ, 0 < M_inf ∧ 0 < C ∧ ∀ U : ℝ, 100 ≤ U →
      |(∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)) - M_inf * U| ≤
        C * U / Real.log U := by
  set b : ℝ := selbergConstOffset + a
  obtain ⟨η_1, hη_1, hsub_1⟩ := exists_selbergS1_sub_rawPoly_moment_le (q := 1) le_rfl
  obtain ⟨η_l, hη_l, hsub_l⟩ := exists_selbergS1_sub_rawPoly_moment_le (q := l) hl
  obtain ⟨C_mom, hC_mom, hmom⟩ :=
    exists_shifted_selbergRawPoly_uniform_even_moment b (2 * l - 1)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  let η : ℝ := min (1 / (8 * (l : ℝ))) (min η_1 η_l)
  have hη0 : 0 < η := lt_min (by positivity) (lt_min hη_1 hη_l)
  have hη_8l : η ≤ 1 / (8 * (l : ℝ)) := min_le_left _ _
  obtain ⟨C_e1, hC_e1, he1_bd⟩ :=
    hsub_1 hη0 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨C_el, hC_el, hel_bd⟩ :=
    hsub_l hη0 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M_inf, C_asym, hM_pos, hC_asym, hasym⟩ :=
    exists_shifted_selbergRawPoly_moment_asymptotic b hl hη0 hη_8l
  let U_thr : ℝ := max 100 (Real.exp (2 / η))
  let M_sm : ℝ := |Complex.selbergS1 10| + 2 * U_thr * (5 * Real.log (2 * U_thr) + 23) + |a| + 1
  let C_sm : ℝ := (M_sm ^ (2 * l) + M_inf) * Real.log U_thr + 1
  let C_diff : ℝ := (2 * l : ℝ) *
    (((2 : ℝ) ^ (2 * l - 1) + 1) * (C_e1 / 2 + C_mom / 2) + (2 : ℝ) ^ (2 * l - 1) * C_el) +
    C_asym + 1
  let C_fin : ℝ := max C_diff C_sm + 1
  have hC_fin_pos : 0 < C_fin := by
    have : 0 < C_diff := by dsimp [C_diff]; positivity
    exact lt_of_lt_of_le this ((le_max_left _ _).trans (by dsimp [C_fin]; linarith))
  refine ⟨M_inf, C_fin, hM_pos, hC_fin_pos, fun U hU ↦ ?_⟩
  obtain ⟨hU_pos, hlogU_ge1, hlogU_pos⟩ := pos_and_one_le_log_of_ge_hundred hU
  by_cases hU_big : U_thr ≤ U
  · have hexp_le : Real.exp (2 / η) ≤ U := (le_max_right 100 _).trans hU_big
    set N : ℕ := ⌊U ^ η⌋₊
    have hN_ge2 : 2 ≤ N := by
      have hlog_Uη : 2 ≤ Real.log U * η := by
        have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
        rw [Real.log_exp, div_le_iff₀ hη0] at h1
        linarith
      have hUη_ge2 : 2 ≤ U ^ η := by
        rw [Real.rpow_def_of_pos hU_pos]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
        exact he1.trans (Real.exp_le_exp.mpr (by linarith))
      exact Nat.le_floor hUη_ge2
    have hN_pow_U : (N : ℝ) ^ (2 * (2 * l - 1)) ≤ U := by
      have hN_le : (N : ℝ) ≤ U ^ η := Nat.floor_le (by positivity)
      calc (N : ℝ) ^ (2 * (2 * l - 1))
          ≤ (U ^ η) ^ (2 * (2 * l - 1)) := pow_le_pow_left₀ (by positivity) hN_le _
        _ = U ^ (η * ((2 * (2 * l - 1) : ℕ) : ℝ)) :=
            (Real.rpow_mul_natCast hU_pos.le η _).symm
        _ ≤ U ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have hle_nat : 2 * (2 * l - 1) ≤ 8 * l := by omega
            have hle_r : ((2 * (2 * l - 1) : ℕ) : ℝ) ≤ 8 * (l : ℝ) := by exact_mod_cast hle_nat
            calc η * ((2 * (2 * l - 1) : ℕ) : ℝ)
                ≤ (1 / (8 * (l : ℝ))) * (8 * (l : ℝ)) :=
                  mul_le_mul hη_8l hle_r (Nat.cast_nonneg _) (by positivity)
              _ = 1 := one_div_mul_cancel (by positivity)
        _ = U := Real.rpow_one U
    let f_N : ℝ → ℝ := fun t ↦ b + selbergRawPoly N t
    let E_N : ℝ → ℝ := fun t ↦ Complex.selbergS1 t - selbergConstOffset - selbergRawPoly N t
    have hint_S1 : IntervalIntegrable (fun t : ℝ ↦ |Complex.selbergS1 t + a| ^ (2 * l))
        volume U (2 * U) :=
      intervalIntegrable_abs_selbergS1_add_pow_aux a l (by linarith) (by linarith)
    have hint_fN : IntervalIntegrable (fun t : ℝ ↦ |f_N t| ^ (2 * l)) volume U (2 * U) :=
      Continuous.intervalIntegrable
        (((continuous_const.add (continuous_selbergRawPoly N)).abs).pow (2 * l))
        (μ := volume) U (2 * U)
    have hint_fNm : IntervalIntegrable (fun t : ℝ ↦ |f_N t| ^ (2 * (2 * l - 1)))
        volume U (2 * U) :=
      Continuous.intervalIntegrable
        (((continuous_const.add (continuous_selbergRawPoly N)).abs).pow (2 * (2 * l - 1)))
        (μ := volume) U (2 * U)
    have hc_EN_on : ContinuousOn E_N (Set.Ici 0) :=
      (Complex.continuousOn_selbergS1.sub continuousOn_const).sub
        (continuous_selbergRawPoly N).continuousOn
    have hint_EN2 : IntervalIntegrable (fun t : ℝ ↦ |E_N t| ^ 2) volume U (2 * U) :=
      (((hc_EN_on.abs).pow 2).mono fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact le_trans (by linarith) hy.1).intervalIntegrable
    have hint_EN2l : IntervalIntegrable (fun t : ℝ ↦ |E_N t| ^ (2 * l)) volume U (2 * U) :=
      (((hc_EN_on.abs).pow (2 * l)).mono fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact le_trans (by linarith) hy.1).intervalIntegrable
    set L : ℝ := Real.log U
    have hL_pos : 0 < L := hlogU_pos
    have hpt_diff : ∀ t : ℝ,
        |(|Complex.selbergS1 t + a| ^ (2 * l) - |f_N t| ^ (2 * l))| ≤
          (2 * l : ℝ) * (((2 : ℝ) ^ (2 * l - 1) + 1) *
              ((L / 2) * |E_N t| ^ 2 + (1 / (2 * L)) * |f_N t| ^ (2 * (2 * l - 1))) +
            (2 : ℝ) ^ (2 * l - 1) * |E_N t| ^ (2 * l)) := fun t ↦ by
      have hsum_id : Complex.selbergS1 t + a = f_N t + E_N t := by
        dsimp [f_N, E_N, b]; ring
      rw [hsum_id]
      have h1 := abs_pow_even_sub_le (f_N t) (E_N t) hl
      have ham : |E_N t| * |f_N t| ^ (2 * l - 1) ≤
          (L / 2) * |E_N t| ^ 2 + (1 / (2 * L)) * |f_N t| ^ (2 * (2 * l - 1)) := by
        have hsq : (|f_N t| ^ (2 * l - 1)) ^ 2 = |f_N t| ^ (2 * (2 * l - 1)) := by
          rw [← pow_mul, mul_comm (2 * l - 1) 2]
        rw [← hsq]
        have h2L : 2 * L * (|E_N t| * |f_N t| ^ (2 * l - 1)) ≤
            L ^ 2 * |E_N t| ^ 2 + (|f_N t| ^ (2 * l - 1)) ^ 2 := by
          have hsq0 : 0 ≤ (L * |E_N t| - |f_N t| ^ (2 * l - 1)) ^ 2 := sq_nonneg _
          have hexp : (L * |E_N t| - |f_N t| ^ (2 * l - 1)) ^ 2 =
              (L ^ 2 * |E_N t| ^ 2 + (|f_N t| ^ (2 * l - 1)) ^ 2) -
                2 * L * (|E_N t| * |f_N t| ^ (2 * l - 1)) := by ring
          linarith
        calc |E_N t| * |f_N t| ^ (2 * l - 1)
            = (2 * L * (|E_N t| * |f_N t| ^ (2 * l - 1))) / (2 * L) := by
              rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hL_pos.ne')]
          _ ≤ (L ^ 2 * |E_N t| ^ 2 + (|f_N t| ^ (2 * l - 1)) ^ 2) / (2 * L) :=
              div_le_div_of_nonneg_right h2L (by positivity)
          _ = (L / 2) * |E_N t| ^ 2 + (1 / (2 * L)) * (|f_N t| ^ (2 * l - 1)) ^ 2 := by
              rw [add_div, sq L, mul_assoc L L, mul_comm (2 : ℝ) L,
                mul_div_mul_left _ _ hL_pos.ne']
              ring
      exact h1.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left ham (by positivity)) le_rfl) (by positivity))
    have hint_diff : |(∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)) -
          ∫ t in U..(2 * U), |f_N t| ^ (2 * l)| ≤
        ((2 * l : ℝ) * (((2 : ℝ) ^ (2 * l - 1) + 1) * (C_e1 / 2 + C_mom / 2) +
          (2 : ℝ) ^ (2 * l - 1) * C_el)) * U / L := by
      rw [← intervalIntegral.integral_sub hint_S1 hint_fN]
      have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun t : ℝ ↦ |Complex.selbergS1 t + a| ^ (2 * l) - |f_N t| ^ (2 * l))
        (by linarith : U ≤ 2 * U)
      have hint_abs_diff : IntervalIntegrable
          (fun t : ℝ ↦ |(|Complex.selbergS1 t + a| ^ (2 * l) - |f_N t| ^ (2 * l))|)
          volume U (2 * U) :=
        (hint_S1.sub hint_fN).norm
      have hint_mid := ((hint_EN2.const_mul (L / 2)).add
        (hint_fNm.const_mul (1 / (2 * L)))).const_mul ((2 : ℝ) ^ (2 * l - 1) + 1)
      have hint_rhs := (hint_mid.add (hint_EN2l.const_mul ((2 : ℝ) ^ (2 * l - 1)))).const_mul
        (2 * l : ℝ)
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : U ≤ 2 * U)
        hint_abs_diff hint_rhs fun t _ ↦ hpt_diff t
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hint_mid (hint_EN2l.const_mul _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hint_EN2.const_mul _) (hint_fNm.const_mul _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hm
      have hb_e1 : (∫ t in U..(2 * U), |E_N t| ^ 2) ≤ C_e1 * U / L ^ 2 := by
        simpa [E_N, N, L] using he1_bd U hU
      have hb_el : (∫ t in U..(2 * U), |E_N t| ^ (2 * l)) ≤ C_el * U / L := by
        have h1 : (∫ t in U..(2 * U), |E_N t| ^ (2 * l)) ≤ C_el * U / L ^ (2 * l) := by
          simpa [E_N, N, L] using hel_bd U hU
        exact h1.trans (div_le_div_of_nonneg_left (by positivity) hL_pos
          (by simpa using pow_le_pow_right₀ hlogU_ge1 (by omega : 1 ≤ 2 * l)))
      have hb_mom : (∫ t in U..(2 * U), |f_N t| ^ (2 * (2 * l - 1))) ≤ C_mom * U :=
        hmom hN_ge2 hN_pow_U
      calc |(∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l) - |f_N t| ^ (2 * l))|
          ≤ (2 * l : ℝ) * (((2 : ℝ) ^ (2 * l - 1) + 1) *
              ((L / 2) * (C_e1 * U / L ^ 2) + (1 / (2 * L)) * (C_mom * U)) +
            (2 : ℝ) ^ (2 * l - 1) * (C_el * U / L)) :=
            (habs.trans hm).trans (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left hb_e1 (by positivity))
                  (mul_le_mul_of_nonneg_left hb_mom (by positivity))) (by positivity))
                (mul_le_mul_of_nonneg_left hb_el (by positivity))) (by positivity))
        _ = ((2 * l : ℝ) * (((2 : ℝ) ^ (2 * l - 1) + 1) * (C_e1 / 2 + C_mom / 2) +
              (2 : ℝ) ^ (2 * l - 1) * C_el)) * U / L := by
            field_simp [hL_pos.ne']
    have hb_asym := hasym U hU
    have htri : |(∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)) - M_inf * U| ≤
        |(∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)) -
            ∫ t in U..(2 * U), |f_N t| ^ (2 * l)| +
          |(∫ t in U..(2 * U), |f_N t| ^ (2 * l)) - M_inf * U| := by
      calc |(∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)) - M_inf * U|
          = |((∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)) -
              ∫ t in U..(2 * U), |f_N t| ^ (2 * l)) +
              ((∫ t in U..(2 * U), |f_N t| ^ (2 * l)) - M_inf * U)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    calc |(∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)) - M_inf * U|
        ≤ ((2 * l : ℝ) * (((2 : ℝ) ^ (2 * l - 1) + 1) * (C_e1 / 2 + C_mom / 2) +
              (2 : ℝ) ^ (2 * l - 1) * C_el)) * U / L +
            C_asym * U / L :=
          htri.trans (add_le_add hint_diff hb_asym)
      _ ≤ C_diff * U / L := by
          dsimp [C_diff]
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hlogU_pos.le
          linarith
      _ ≤ C_fin * U / L := by
          refine div_le_div_of_nonneg_right ?_ hlogU_pos.le
          exact mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (by dsimp [C_fin]; linarith)) hU_pos.le
  · push Not at hU_big
    have hU_thr_ge100 : 100 ≤ U_thr := le_max_left 100 _
    have hpt_sm : ∀ t ∈ Set.Icc U (2 * U), |Complex.selbergS1 t + a| ≤ M_sm :=
      fun t ht ↦ by
        have hs1_bd := abs_selbergS1_le_of_mem_Icc_two_mul hU hU_big.le ht
        have ha_tri := abs_add_le (Complex.selbergS1 t) a
        dsimp [M_sm]
        linarith
    have hint_S1 : IntervalIntegrable (fun t : ℝ ↦ |Complex.selbergS1 t + a| ^ (2 * l))
        volume U (2 * U) :=
      intervalIntegrable_abs_selbergS1_add_pow_aux a l (by linarith) (by linarith)
    have hnn_int : 0 ≤ ∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ pow_nonneg (abs_nonneg _) _
    have hint_le : |∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)| ≤
        M_sm ^ (2 * l) * U := by
      rw [abs_of_nonneg hnn_int]
      calc (∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l))
          ≤ ∫ _t in U..(2 * U), M_sm ^ (2 * l) :=
            intervalIntegral.integral_mono_on (μ := volume) (by linarith) hint_S1
              intervalIntegrable_const fun t ht ↦
                pow_le_pow_left₀ (abs_nonneg _) (hpt_sm t ht) (2 * l)
        _ = M_sm ^ (2 * l) * U := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hlog_le : Real.log U ≤ Real.log U_thr := Real.log_le_log hU_pos hU_big.le
    have hlog_Uthr_pos : 0 < Real.log U_thr := Real.log_pos (by linarith)
    calc |(∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)) - M_inf * U|
        ≤ |∫ t in U..(2 * U), |Complex.selbergS1 t + a| ^ (2 * l)| + M_inf * U :=
          (abs_sub _ _).trans (by rw [abs_of_pos (mul_pos hM_pos hU_pos)])
      _ ≤ (M_sm ^ (2 * l) + M_inf) * U := by linarith
      _ ≤ (C_sm / Real.log U_thr) * U := by
          refine mul_le_mul_of_nonneg_right ?_ hU_pos.le
          rw [le_div_iff₀ hlog_Uthr_pos]
          dsimp [C_sm]; linarith
      _ ≤ (C_sm / Real.log U) * U := by
          have hM_sm_nn : 0 ≤ M_sm := by
            dsimp [M_sm]
            have h1 := abs_nonneg (Complex.selbergS1 10)
            have h2 := abs_nonneg a
            have h3 := Real.log_nonneg (by linarith [hU_thr_ge100] : (1 : ℝ) ≤ 2 * U_thr)
            have h4 : 0 ≤ 2 * U_thr * (5 * Real.log (2 * U_thr) + 23) :=
              mul_nonneg (by linarith [hU_thr_ge100]) (by linarith)
            linarith [hU_thr_ge100]
          have hCs_nn : 0 ≤ C_sm :=
            add_nonneg (mul_nonneg (add_nonneg (pow_nonneg hM_sm_nn _) hM_pos.le)
              hlog_Uthr_pos.le) zero_le_one
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hCs_nn hlogU_pos hlog_le) hU_pos.le
      _ ≤ C_fin * U / Real.log U := by
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hlogU_pos.le
          exact mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (by dsimp [C_fin]; linarith)) hU_pos.le

end PaperLib.LSeries
