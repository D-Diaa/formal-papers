module

public import PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosTrunc
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.NumberTheory.SelbergDelange.DivisorAsymptotics
import PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosLevelM
import PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosPackage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Final Analytic Transfer and Riesz Differencing for Koukoulopoulos's Theorem

This module completes the direct proof of Koukoulopoulos's uniform asymptotic theorem for
multiplicative functions under standard Lean axioms by combining:
1. the uniform Euler-product, derivative, vertical-strip, and limit-coefficient package from
   `PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosPackage`;
2. the level-$m$ Perron--keyhole--Hankel bounds from
   `PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosLevelM`;
3. fourfold positive/negative real and imaginary decomposition against the majorant $\tau_K$
   ($K = \lceil 3k \rceil + 1$) and geometric Riesz differencing descent from level $m$ to $0$.

## Main declarations

- `PaperLib.koukoulopoulos_multiplicative_asymptotic_aux`
-/

public section

open Filter Finset Complex MeasureTheory
open scoped Topology

namespace PaperLib

/-! ### Linearity of Real Riesz Means and Inductive Differencing Descent -/

private lemma continuousOn_rieszMean_succ (f : ℕ → ℝ) (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ContinuousOn (ArithmeticFunction.rieszMean f (k + 1)) (Set.Icc 0 M) := by
  induction k with
  | zero =>
    have heq : Set.EqOn (ArithmeticFunction.rieszMean f 1)
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, f n * max 0 (x - (n : ℝ))) (Set.Icc 0 M) := by
      intro x hx
      rw [ArithmeticFunction.rieszMean_one_eq_sum f hx.1]
      have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊M⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono hx.2)
      dsimp only
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.1).mp (Finset.mem_Icc.mp hn).2
        rw [max_eq_right (sub_nonneg.mpr hnx)]
      · intro n hn hnot
        have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hgt : x < (n : ℝ) := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_Icc.mpr ⟨h1, (Nat.le_floor_iff hx.1).mpr hle⟩)
        rw [max_eq_left (sub_nonpos.mpr hgt.le), mul_zero]
    have hcont : Continuous (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, f n * max 0 (x - (n : ℝ))) := by
      induction (Finset.Icc 1 ⌊M⌋₊) using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact (continuous_const.mul
          (continuous_const.max (continuous_id.sub continuous_const))).add ih
    exact hcont.continuousOn.congr heq
  | succ k ih =>
    have hint : IntervalIntegrable (ArithmeticFunction.rieszMean f (k + 1)) volume 0 M :=
      (ih.mono (by rw [Set.uIcc_of_le hM])).intervalIntegrable
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [Set.uIcc_of_le hM]; exact ⟨le_rfl, hM⟩)
    rw [Set.uIcc_of_le hM] at hprim
    exact hprim.congr fun b _ ↦ ArithmeticFunction.rieszMean_succ f (k + 1) b

private lemma rieszMean_linear (a b : ℕ → ℝ) (c₁ c₂ : ℝ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ArithmeticFunction.rieszMean (fun n ↦ c₁ * a n + c₂ * b n) r x =
      c₁ * ArithmeticFunction.rieszMean a r x + c₂ * ArithmeticFunction.rieszMean b r x := by
  induction r generalizing x with
  | zero =>
    simp only [ArithmeticFunction.rieszMean_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
  | succ r ih =>
    cases r with
    | zero =>
      rw [ArithmeticFunction.rieszMean_one_eq_sum _ hx,
        ArithmeticFunction.rieszMean_one_eq_sum _ hx,
        ArithmeticFunction.rieszMean_one_eq_sum _ hx,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    | succ r =>
      rw [ArithmeticFunction.rieszMean_succ, ArithmeticFunction.rieszMean_succ,
        ArithmeticFunction.rieszMean_succ]
      have hcongr : (∫ t in (0 : ℝ)..x,
            ArithmeticFunction.rieszMean (fun n ↦ c₁ * a n + c₂ * b n) (r + 1) t) =
          ∫ t in (0 : ℝ)..x,
            (c₁ * ArithmeticFunction.rieszMean a (r + 1) t +
              c₂ * ArithmeticFunction.rieszMean b (r + 1) t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hx] at ht
        exact ih ht.1
      have hint_a : IntervalIntegrable (ArithmeticFunction.rieszMean a (r + 1)) volume 0 x :=
        ((continuousOn_rieszMean_succ a r hx).mono (by rw [Set.uIcc_of_le hx])).intervalIntegrable
      have hint_b : IntervalIntegrable (ArithmeticFunction.rieszMean b (r + 1)) volume 0 x :=
        ((continuousOn_rieszMean_succ b r hx).mono (by rw [Set.uIcc_of_le hx])).intervalIntegrable
      rw [hcongr, intervalIntegral.integral_add (hint_a.const_mul c₁) (hint_b.const_mul c₂),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private def descentConst (C_m C_D C_B : ℝ) : ℕ → ℝ
  | 0 => C_m
  | d + 1 => 2 * descentConst C_m C_D C_B d + C_D + C_B

private lemma descentConst_pos {C_m C_D C_B : ℝ} (hCm : 0 < C_m) (hCD : 0 < C_D) (hCB : 0 < C_B)
    (d : ℕ) : 0 < descentConst C_m C_D C_B d := by
  induction d with
  | zero => exact hCm
  | succ d ih => simp only [descentConst]; linarith

private lemma riesz_differencing_descent {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {m : ℕ} {K_r : ℝ} {E_step D_step : ℕ → ℝ}
    (hE_step : ∀ r, E_step (r + 1) = 2 * E_step r + K_r)
    (hD_step : ∀ r, D_step r = E_step r + K_r)
    {M R : ℕ → ℝ → ℝ} {x L W C_m C_D C_B : ℝ}
    (hx : 0 < x) (hL : 1 ≤ L) (hW : 0 < W) (_hCm : 0 < C_m) (hCD : 0 < C_D) (_hCB : 0 < C_B)
    (rad : ℕ → ℝ) (hrad0 : rad 0 = 0)
    (hrad_succ : ∀ r, rad (r + 1) = rad r + x / L ^ (D_step r))
    (hrad_le : rad m ≤ x / 4)
    (hlevel_m : ∀ y ∈ Set.Icc (x - rad m) (x + rad m),
      |ArithmeticFunction.rieszMean a m y - M m y| ≤
        C_m * x ^ (m + 1) * W * L ^ (-E_step m))
    (hderiv_step : ∀ r < m, ∀ t ∈ Set.Icc (x - rad m) (x + rad m),
      HasDerivAt (M (r + 1)) (M r t + R r t) t ∧
      DifferentiableAt ℝ (M r) t ∧
      |deriv (M r) t| ≤ C_D * x ^ r * W * L ^ (K_r - 1) ∧
      |R r t| ≤ C_B * x ^ (r + 1) * W * L ^ (-E_step r)) :
    |ArithmeticFunction.rieszMean a 0 x - M 0 x| ≤
      descentConst C_m C_D C_B m * x * W * L ^ (-E_step 0) := by
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hrad_mono : Monotone rad := monotone_nat_of_le_succ fun r ↦ by
    rw [hrad_succ]; linarith [div_pos hx (Real.rpow_pos_of_pos hL_pos (D_step r))]
  have hstep : ∀ d ≤ m, ∀ y ∈ Set.Icc (x - rad (m - d)) (x + rad (m - d)),
      |ArithmeticFunction.rieszMean a (m - d) y - M (m - d) y| ≤
        descentConst C_m C_D C_B d * x ^ (m - d + 1) * W * L ^ (-E_step (m - d)) := by
    intro d
    induction d with
    | zero =>
      intro _ y hy
      simpa [descentConst] using hlevel_m y hy
    | succ d ih =>
      intro hd y hy
      set r := m - (d + 1)
      have hr_lt : r < m := by omega
      have hsucc : r + 1 = m - d := by omega
      let h : ℝ := x / L ^ (D_step r)
      have hh_pos : 0 < h := div_pos hx (Real.rpow_pos_of_pos hL_pos _)
      have hsub_r1 : Set.Icc (y - h) (y + h) ⊆ Set.Icc (x - rad (r + 1)) (x + rad (r + 1)) := by
        intro t ht
        rw [hrad_succ r]
        exact ⟨by linarith [hy.1, ht.1], by linarith [hy.2, ht.2]⟩
      have hsub_m : Set.Icc (x - rad (r + 1)) (x + rad (r + 1)) ⊆
          Set.Icc (x - rad m) (x + rad m) := by
        intro t ht
        have hrm : rad (r + 1) ≤ rad m := hrad_mono (by omega)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hh_le_y : h ≤ y := by
        have hrad_r_nn : 0 ≤ rad r := hrad0 ▸ hrad_mono (Nat.zero_le r)
        have h1 : h ≤ rad (r + 1) := by rw [hrad_succ r]; linarith
        have h2 : rad (r + 1) ≤ rad m := hrad_mono (by omega)
        have h3 : x - rad m ≤ y := (hsub_m (hsub_r1 ⟨by linarith, by linarith⟩)).1
        linarith
      have hE_succ : ∀ z ∈ Set.Icc (y - h) (y + h),
          |ArithmeticFunction.rieszMean a (r + 1) z - M (r + 1) z| ≤
            descentConst C_m C_D C_B d * x ^ (r + 2) * W * L ^ (-E_step (r + 1)) := by
        intro z hz
        have h1 := ih (by omega) z (hsucc ▸ hsub_r1 hz)
        rwa [← hsucc] at h1
      have hdiff := abs_rieszMean_sub_le_of_succ ha r hh_pos hh_le_y (by positivity)
        (fun t ht ↦ (hderiv_step r hr_lt t (hsub_m (hsub_r1 ht))).1)
        (fun t ht ↦ ⟨(hderiv_step r hr_lt t (hsub_m (hsub_r1 ht))).2.1,
          (hderiv_step r hr_lt t (hsub_m (hsub_r1 ht))).2.2.1⟩)
        (fun t ht ↦ (hderiv_step r hr_lt t (hsub_m (hsub_r1 ht))).2.2.2)
        (hE_succ (y - h) ⟨le_rfl, by linarith⟩)
        (hE_succ y ⟨by linarith, by linarith⟩)
        (hE_succ (y + h) ⟨by linarith, le_rfl⟩)
      have hterm1 :
          2 * (descentConst C_m C_D C_B d * x ^ (r + 2) * W * L ^ (-E_step (r + 1))) / h =
            2 * descentConst C_m C_D C_B d * x ^ (r + 1) * W * L ^ (-E_step r) := by
        dsimp only [h]
        rw [div_div_eq_mul_div, show x ^ (r + 2) = x ^ (r + 1) * x by rw [pow_succ]]
        have hpow : L ^ (-E_step (r + 1)) * L ^ (D_step r) = L ^ (-E_step r) := by
          rw [← Real.rpow_add hL_pos, hE_step r, hD_step r]; congr 1; ring
        calc 2 * (descentConst C_m C_D C_B d * (x ^ (r + 1) * x) * W *
              L ^ (-E_step (r + 1))) * L ^ (D_step r) / x
          _ = 2 * descentConst C_m C_D C_B d * x ^ (r + 1) * W *
              (L ^ (-E_step (r + 1)) * L ^ (D_step r)) * (x / x) := by ring
          _ = 2 * descentConst C_m C_D C_B d * x ^ (r + 1) * W * L ^ (-E_step r) := by
              rw [hpow, div_self hx.ne', mul_one]
      have hterm2 : h * (C_D * x ^ r * W * L ^ (K_r - 1)) ≤
          C_D * x ^ (r + 1) * W * L ^ (-E_step r) := by
        dsimp only [h]
        have hpow : L ^ (K_r - 1) / L ^ (D_step r) ≤ L ^ (-E_step r) := by
          rw [← Real.rpow_sub hL_pos]
          refine Real.rpow_le_rpow_of_exponent_le hL ?_
          rw [hD_step r]; linarith
        calc x / L ^ (D_step r) * (C_D * x ^ r * W * L ^ (K_r - 1))
          _ = C_D * (x ^ r * x) * W * (L ^ (K_r - 1) / L ^ (D_step r)) := by ring
          _ = C_D * x ^ (r + 1) * W * (L ^ (K_r - 1) / L ^ (D_step r)) := by rw [pow_succ]
          _ ≤ C_D * x ^ (r + 1) * W * L ^ (-E_step r) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      calc |ArithmeticFunction.rieszMean a r y - M r y|
        _ ≤ 2 * (descentConst C_m C_D C_B d * x ^ (r + 2) * W * L ^ (-E_step (r + 1))) / h +
            h * (C_D * x ^ r * W * L ^ (K_r - 1)) +
            C_B * x ^ (r + 1) * W * L ^ (-E_step r) := hdiff
        _ ≤ 2 * descentConst C_m C_D C_B d * x ^ (r + 1) * W * L ^ (-E_step r) +
            C_D * x ^ (r + 1) * W * L ^ (-E_step r) +
            C_B * x ^ (r + 1) * W * L ^ (-E_step r) := by linarith
        _ = descentConst C_m C_D C_B (d + 1) * x ^ (r + 1) * W * L ^ (-E_step r) := by
            simp only [descentConst]; ring
  have h0 := hstep m le_rfl x
    (by rw [Nat.sub_self, hrad0, sub_zero, add_zero]; exact ⟨le_rfl, le_rfl⟩)
  simpa [Nat.sub_self, pow_one] using h0

/-! ### Fourfold Descent Recombination and Large-`x` Bound -/

private lemma main_term_trunc_swap_bound
    {k ε C_H C_Γ C_diff A₀ Q x X : ℝ} {N J : ℕ} {f : ArithmeticFunction ℂ} {α : ℂ} {c : ℕ → ℂ}
    (hε : 0 < ε) (hCH : 0 < C_H) (hCΓ : 0 < C_Γ) (hCdiff : 0 < C_diff)
    (hN_ge : J ≤ N) (hQ : 2 < Q) (hx_pos : 0 < x)
    (hlogx_ge1 : 1 ≤ Real.log x) (hlogx_le_X : Real.log x ≤ Real.log X)
    (hQ_logx : (Real.log Q) ^ (1 + ε) ≤ Real.log x)
    (hA₀_ge : (N : ℝ) + (J : ℝ) + 4 ≤ A₀)
    (hΓ_α : ∀ j ≤ N, ‖(Complex.Gamma (α - (j : ℂ)))⁻¹‖ ≤ C_Γ)
    (hH_tc : ∀ j ≤ N, ‖taylorCoeff (hTrunc α f 0 X) j‖ ≤ C_H * (Real.log Q) ^ (2 * k + (j : ℝ)))
    (hdiff_c : ∀ j ≤ N, ‖taylorCoeff (hTrunc α f 0 X) j - c j‖ ≤
      C_diff * (Real.log Q) ^ (2 * k + (j : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1)) :
    ‖sdMainTerm (taylorCoeff (hTrunc α f 0 X)) α 0 N x -
        (x : ℂ) * ∑ j ∈ Finset.range J,
          c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))‖ ≤
      ((N : ℝ) + 1) * C_H * C_Γ * x * (Real.log Q) ^ (2 * k + (J : ℝ)) /
          (Real.log x) ^ ((J : ℝ) + 1 - α.re) +
        (J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J * x * (Real.log Q) ^ (2 * k + (J : ℝ)) /
          (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ_pos : 0 < Real.log Q := hlog2.trans (Real.log_lt_log zero_lt_two hQ)
  let W : ℝ := (Real.log Q) ^ (2 * k + (J : ℝ))
  have hW_pos : 0 < W := Real.rpow_pos_of_pos hlogQ_pos _
  let S_tc : ℂ := (x : ℂ) * ∑ j ∈ Finset.range J,
    taylorCoeff (hTrunc α f 0 X) j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
      Complex.Gamma (α - (j : ℂ))
  let S_c : ℂ := (x : ℂ) * ∑ j ∈ Finset.range J,
    c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))
  have htrunc_bd : ‖sdMainTerm (taylorCoeff (hTrunc α f 0 X)) α 0 N x - S_tc‖ ≤
      ((N : ℝ) + 1) * C_H * C_Γ * x * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
    have hsub_eq : sdMainTerm (taylorCoeff (hTrunc α f 0 X)) α 0 N x - S_tc =
        (x : ℂ) * ∑ j ∈ Finset.Ico J (N + 1),
          taylorCoeff (hTrunc α f 0 X) j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
            Complex.Gamma (α - (j : ℂ)) := by
      dsimp only [S_tc]
      rw [sdMainTerm_def, pow_one, ← mul_sub, ← Finset.sum_Ico_eq_sub _ (by omega : J ≤ N + 1)]
    rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have hsum_le : ‖∑ j ∈ Finset.Ico J (N + 1),
          taylorCoeff (hTrunc α f 0 X) j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
            Complex.Gamma (α - (j : ℂ))‖ ≤
        ((N : ℝ) + 1) * C_H * C_Γ * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.Ico J (N + 1),
            ‖taylorCoeff (hTrunc α f 0 X) j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
              Complex.Gamma (α - (j : ℂ))‖
        _ ≤ ∑ _j ∈ Finset.Ico J (N + 1),
              (C_H * C_Γ * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_ge : J ≤ j := (Finset.mem_Ico.mp hj).1
            have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
            rw [div_eq_mul_inv, norm_mul, norm_mul,
              Complex.norm_cpow_eq_rpow_re_of_pos hlogx_pos]
            have hre : (α - (j : ℂ) - 1).re = α.re - (j : ℝ) - 1 := by simp
            rw [hre]
            have htc : ‖taylorCoeff (hTrunc α f 0 X) j‖ ≤
                C_H * W * (Real.log x) ^ (((j : ℝ) - (J : ℝ)) / (1 + ε)) := by
              have h1 := hH_tc j hj_le
              have hsplit : (Real.log Q) ^ (2 * k + (j : ℝ)) =
                  W * (Real.log Q) ^ ((j : ℝ) - (J : ℝ)) := by
                dsimp only [W]; rw [← Real.rpow_add hlogQ_pos]; congr 1; ring
              rw [hsplit] at h1
              exact h1.trans (by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (rpow_log_Q_transfer hQ hε hlogx_ge1 hQ_logx
                    (sub_nonneg.mpr (Nat.cast_le.mpr hj_ge))) hW_pos.le) hCH.le)
            have hexp : ((j : ℝ) - (J : ℝ)) / (1 + ε) + (α.re - (j : ℝ) - 1) ≤
                -((J : ℝ) + 1 - α.re) := by
              have h1 : ((j : ℝ) - (J : ℝ)) / (1 + ε) ≤ (j : ℝ) - (J : ℝ) :=
                div_le_self (sub_nonneg.mpr (Nat.cast_le.mpr hj_ge)) (by linarith)
              linarith
            have hG := hΓ_α j hj_le
            calc ‖taylorCoeff (hTrunc α f 0 X) j‖ * (Real.log x) ^ (α.re - (j : ℝ) - 1) *
                  ‖(Complex.Gamma (α - (j : ℂ)))⁻¹‖
              _ ≤ (C_H * W * (Real.log x) ^ (((j : ℝ) - (J : ℝ)) / (1 + ε))) *
                    (Real.log x) ^ (α.re - (j : ℝ) - 1) * C_Γ :=
                  mul_le_mul (mul_le_mul_of_nonneg_right htc (Real.rpow_nonneg hlogx_pos.le _))
                    hG (norm_nonneg _) (by positivity)
              _ = C_H * C_Γ * W *
                    ((Real.log x) ^ (((j : ℝ) - (J : ℝ)) / (1 + ε)) *
                      (Real.log x) ^ (α.re - (j : ℝ) - 1)) := by ring
              _ = C_H * C_Γ * W *
                    (Real.log x) ^ (((j : ℝ) - (J : ℝ)) / (1 + ε) + (α.re - (j : ℝ) - 1)) := by
                  rw [← Real.rpow_add hlogx_pos]
              _ ≤ C_H * C_Γ * W * (Real.log x) ^ (-((J : ℝ) + 1 - α.re)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hexp) (by positivity)
              _ = C_H * C_Γ * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
                  rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv]
        _ ≤ ((N : ℝ) + 1) * (C_H * C_Γ * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : (Finset.Ico J (N + 1)).card ≤ N + 1 := by rw [Nat.card_Ico]; omega
            exact_mod_cast hcard
        _ = ((N : ℝ) + 1) * C_H * C_Γ * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by ring
    calc x * ‖∑ j ∈ Finset.Ico J (N + 1), _‖
      _ ≤ x * (((N : ℝ) + 1) * C_H * C_Γ * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re)) :=
          mul_le_mul_of_nonneg_left hsum_le hx_pos.le
      _ = ((N : ℝ) + 1) * C_H * C_Γ * x * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by ring
  have hswap_bd : ‖S_tc - S_c‖ ≤
      (J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J * x * W /
        (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
    have hsub_eq : S_tc - S_c = (x : ℂ) * ∑ j ∈ Finset.range J,
        (taylorCoeff (hTrunc α f 0 X) j - c j) * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
          Complex.Gamma (α - (j : ℂ)) := by
      dsimp only [S_tc, S_c]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have hL2_ge1 : (1 : ℝ) ≤ 1 / Real.log 2 := by
      rw [one_le_div hlog2]
      have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact ((Real.log_lt_log zero_lt_two this).trans_eq (Real.log_exp 1)).le
    have hsum_le : ‖∑ j ∈ Finset.range J,
          (taylorCoeff (hTrunc α f 0 X) j - c j) * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
            Complex.Gamma (α - (j : ℂ))‖ ≤
        (J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J * W /
          (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range J,
            ‖(taylorCoeff (hTrunc α f 0 X) j - c j) * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
              Complex.Gamma (α - (j : ℂ))‖
        _ ≤ ∑ _j ∈ Finset.range J,
              (C_diff * C_Γ * (1 / Real.log 2) ^ J * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < J := Finset.mem_range.mp hj
            have hj_le : j ≤ N := by omega
            rw [div_eq_mul_inv, norm_mul, norm_mul,
              Complex.norm_cpow_eq_rpow_re_of_pos hlogx_pos]
            have hre : (α - (j : ℂ) - 1).re = α.re - (j : ℝ) - 1 := by simp
            rw [hre]
            have hA_ge : 0 ≤ A₀ - (j : ℝ) - 1 := by
              have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj_le; linarith
            have hd := hdiff_c j hj_le
            have hQup := rpow_log_Q_mono_up (k := k) hQ hj_lt.le
            rw [← one_div, max_eq_right hL2_ge1] at hQup
            have hlog_inv : (Real.log x) ^ (A₀ - (j : ℝ) - 1) ≤
                (Real.log X) ^ (A₀ - (j : ℝ) - 1) :=
              Real.rpow_le_rpow hlogx_pos.le hlogx_le_X hA_ge
            have hd2 : ‖taylorCoeff (hTrunc α f 0 X) j - c j‖ ≤
                C_diff * (1 / Real.log 2) ^ J * W / (Real.log x) ^ (A₀ - (j : ℝ) - 1) := by
              refine hd.trans ?_
              calc C_diff * (Real.log Q) ^ (2 * k + (j : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1)
                _ ≤ C_diff * ((1 / Real.log 2) ^ J * W) / (Real.log x) ^ (A₀ - (j : ℝ) - 1) :=
                    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hQup hCdiff.le)
                      (Real.rpow_pos_of_pos hlogx_pos _) hlog_inv
                _ = C_diff * (1 / Real.log 2) ^ J * W / (Real.log x) ^ (A₀ - (j : ℝ) - 1) := by
                    ring
            have hpow_comb : (Real.log x) ^ (α.re - (j : ℝ) - 1) /
                (Real.log x) ^ (A₀ - (j : ℝ) - 1) ≤ 1 / (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
              rw [← Real.rpow_sub hlogx_pos, one_div, ← Real.rpow_neg hlogx_pos.le]
              refine Real.rpow_le_rpow_of_exponent_le hlogx_ge1 ?_
              have : (J : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge; linarith
            have hG := hΓ_α j hj_le
            calc ‖taylorCoeff (hTrunc α f 0 X) j - c j‖ * (Real.log x) ^ (α.re - (j : ℝ) - 1) *
                  ‖(Complex.Gamma (α - (j : ℂ)))⁻¹‖
              _ ≤ (C_diff * (1 / Real.log 2) ^ J * W / (Real.log x) ^ (A₀ - (j : ℝ) - 1)) *
                    (Real.log x) ^ (α.re - (j : ℝ) - 1) * C_Γ :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hd2 (Real.rpow_nonneg hlogx_pos.le _))
                    hG (norm_nonneg _) (by positivity)
              _ = C_diff * C_Γ * (1 / Real.log 2) ^ J * W *
                    ((Real.log x) ^ (α.re - (j : ℝ) - 1) / (Real.log x) ^ (A₀ - (j : ℝ) - 1)) := by
                  ring
              _ ≤ C_diff * C_Γ * (1 / Real.log 2) ^ J * W *
                    (1 / (Real.log x) ^ ((J : ℝ) + 1 - α.re)) :=
                  mul_le_mul_of_nonneg_left hpow_comb (by positivity)
              _ = C_diff * C_Γ * (1 / Real.log 2) ^ J * W /
                    (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by ring
        _ = (J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J * W /
              (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    calc x * ‖∑ j ∈ Finset.range J, _‖
      _ ≤ x * ((J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J * W /
            (Real.log x) ^ ((J : ℝ) + 1 - α.re)) := mul_le_mul_of_nonneg_left hsum_le hx_pos.le
      _ = (J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J * x * W /
            (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by ring
  calc ‖sdMainTerm (taylorCoeff (hTrunc α f 0 X)) α 0 N x - S_c‖
    _ = ‖(sdMainTerm (taylorCoeff (hTrunc α f 0 X)) α 0 N x - S_tc) + (S_tc - S_c)‖ := by ring_nf
    _ ≤ ‖sdMainTerm (taylorCoeff (hTrunc α f 0 X)) α 0 N x - S_tc‖ + ‖S_tc - S_c‖ :=
        norm_add_le _ _
    _ ≤ _ := add_le_add htrunc_bd hswap_bd

private lemma koukoulopoulos_large_x_descent
    {k ε C_H C_zK C_Γ C_diff C_m1 C_m2 A₀ : ℝ} {m N J K : ℕ}
    {E_step D_step : ℕ → ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hCH : 0 < C_H) (hCzK : 0 < C_zK) (hCΓ : 0 < C_Γ)
    (hCdiff : 0 < C_diff) (hCm1 : 0 < C_m1) (hCm2 : 0 < C_m2)
    (hK : 1 ≤ K) (h3k_le : 3 * k ≤ (K : ℝ)) (hN_ge : J ≤ N)
    (hE0 : (J : ℝ) + 1 + (K : ℝ) + 2 ≤ E_step 0)
    (hE_step : ∀ r, E_step (r + 1) = 2 * E_step r + (K : ℝ))
    (hD_step : ∀ r, D_step r = E_step r + (K : ℝ))
    (hE_mono : Monotone E_step)
    (hN_eps : E_step m + 2 + (K : ℝ) + 2 ≤ ((N - J : ℕ) : ℝ) * ε / (1 + ε))
    (hN_EK : E_step m + 2 + (K : ℝ) ≤ (N : ℝ))
    (hA₀_ge : (N : ℝ) + E_step 0 + 4 ≤ A₀)
    {Q x : ℝ} {f : ArithmeticFunction ℂ} {α : ℂ} {c : ℕ → ℂ}
    (hQ : 2 < Q) (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    (hx_exp8 : Real.exp 8 ≤ 2 * x)
    (hQ_x : Real.exp ((Real.log Q) ^ (1 + ε)) ≤ x)
    (hrad_cond : ((m : ℝ) + 1) / (Real.log (2 * x) / 2) ^ (D_step 0) ≤ 1 / 4)
    (hΓ_α : ∀ j ≤ N + 1, ‖(Complex.Gamma (α - (j : ℂ)))⁻¹‖ ≤ C_Γ)
    (hΓ_K : ∀ j ≤ N + 1, ‖(Complex.Gamma ((K : ℂ) - (j : ℂ)))⁻¹‖ ≤ C_Γ)
    (hH_anal : ∀ r ≤ m, AnalyticAt ℂ (hTrunc α f r (2 * x)) 1)
    (hH_tc : ∀ r ≤ m, ∀ j ≤ N,
      ‖taylorCoeff (hTrunc α f r (2 * x)) j‖ ≤ C_H * (Real.log Q) ^ (2 * k + (j : ℝ)))
    (hZ_anal : ∀ r ≤ m, AnalyticAt ℂ (zetaFactor (K : ℂ) r) 1)
    (hZ_tc : ∀ r ≤ m, ∀ j ≤ N, ‖taylorCoeff (zetaFactor (K : ℂ) r) j‖ ≤ C_zK)
    (hdiff_c : ∀ j ≤ N,
      ‖taylorCoeff (hTrunc α f 0 (2 * x)) j - c j‖ ≤
        C_diff * (Real.log Q) ^ (2 * k + (j : ℝ)) / (Real.log (2 * x)) ^ (A₀ - (j : ℝ) - 1))
    (hlev_f : ∀ y ∈ Set.Icc (x / 2) (2 * x),
      ‖rieszMeanC (fTrunc f α (2 * x) ·) m y -
          sdMainTerm (taylorCoeff (hTrunc α f m (2 * x))) α m N y‖ ≤
        C_m1 * (2 * x) ^ (m + 1) * (Real.log Q) ^ (2 * k + (J : ℝ)) *
          (Real.log (2 * x)) ^ (-(E_step m + 2)))
    (hlev_τ : ∀ y ∈ Set.Icc (x / 2) (2 * x),
      ‖rieszMeanC (ArithmeticFunction.divisorPow (K : ℂ) ·) m y -
          sdMainTerm (taylorCoeff (zetaFactor (K : ℂ) m)) (K : ℂ) m N y‖ ≤
        C_m2 * (2 * x) ^ (m + 1) * (Real.log Q) ^ (2 * k + (J : ℝ)) *
          (Real.log (2 * x)) ^ (-(E_step m + 2))) :
    let C_m := (C_m1 + C_m2) * (2 : ℝ) ^ (m + 1)
    let C_D := ((m : ℝ) + 2) * C_Γ * (2 : ℝ) ^ m * ((N : ℝ) + 1) *
      (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) *
      (C_H * (1 / Real.log 2) ^ J + C_zK * (1 / Real.log 2) ^ (2 * k + (J : ℝ)))
    let C_B := C_Γ * (2 : ℝ) ^ (m + 1 + N + 2) *
      (C_H + C_zK * (1 / Real.log 2) ^ (2 * k + (J : ℝ)))
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
        (x : ℂ) * ∑ j ∈ Finset.range J,
          c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))‖ ≤
      (4 * descentConst C_m C_D C_B m +
        ((N : ℝ) + 1) * C_H * C_Γ +
        (J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J) *
        x * (Real.log Q) ^ (2 * k + (J : ℝ)) /
          (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
  intro C_m C_D C_B
  set X : ℝ := 2 * x
  have hX_pos : 0 < X := (Real.exp_pos 8).trans_le hx_exp8
  have hx_pos : 0 < x := by linarith
  have hlogX_ge8 : (8 : ℝ) ≤ Real.log X := by
    rw [← Real.log_exp 8]; exact Real.log_le_log (Real.exp_pos 8) hx_exp8
  have hlog2_lt1 : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (Real.log_lt_log zero_lt_two this).trans_eq (Real.log_exp 1)
  have hlogx_ge_half : Real.log X / 2 ≤ Real.log x := by
    have h1 : Real.log X = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
    linarith
  have hlogx_ge4 : (4 : ℝ) ≤ Real.log x := by linarith
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogX_le : Real.log X ≤ 2 * Real.log x := by linarith
  have hlogx_le_X : Real.log x ≤ Real.log X := Real.log_le_log hx_pos (by linarith)
  have hQ_logx : (Real.log Q) ^ (1 + ε) ≤ Real.log x := by
    rw [← Real.log_exp ((Real.log Q) ^ (1 + ε))]
    exact Real.log_le_log (Real.exp_pos _) hQ_x
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ_pos : 0 < Real.log Q := hlog2.trans (Real.log_lt_log zero_lt_two hQ)
  have hα_K : ‖α‖ ≤ (K : ℝ) := hα.trans (by linarith)
  have hα_re_le : α.re ≤ (K : ℝ) := (Complex.re_le_norm α).trans hα_K
  have hα_re_ge : -(K : ℝ) ≤ α.re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm α).trans hα_K)).1]
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hE0_pos : 0 < E_step 0 := by linarith [Nat.cast_nonneg (α := ℝ) J]
  have hD_mono : Monotone D_step := fun a b hab ↦ by
    rw [hD_step, hD_step]; linarith [hE_mono hab]
  have hD0_pos : 0 < D_step 0 := by rw [hD_step]; linarith
  let W : ℝ := (Real.log Q) ^ (2 * k + (J : ℝ))
  have hW_pos : 0 < W := Real.rpow_pos_of_pos hlogQ_pos _
  -- Geometric step radii
  let rad : ℕ → ℝ := Nat.rec 0 (fun r acc ↦ acc + x / (Real.log x) ^ (D_step r))
  have hrad0 : rad 0 = 0 := rfl
  have hrad_succ : ∀ r, rad (r + 1) = rad r + x / (Real.log x) ^ (D_step r) := fun _ ↦ rfl
  have hrad_le_x4 : rad m ≤ x / 4 := by
    have hrad_bd : ∀ r, rad r ≤ (r : ℝ) * (x / (Real.log x) ^ (D_step 0)) := by
      intro r
      induction r with
      | zero => simp [hrad0]
      | succ r ih =>
        rw [hrad_succ]
        have h1 : (Real.log x) ^ (D_step 0) ≤ (Real.log x) ^ (D_step r) :=
          Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (hD_mono (Nat.zero_le r))
        have h2 : x / (Real.log x) ^ (D_step r) ≤ x / (Real.log x) ^ (D_step 0) :=
          div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hlogx_pos _) h1
        push_cast; linarith
    have hpow_le : (Real.log X / 2) ^ (D_step 0) ≤ (Real.log x) ^ (D_step 0) :=
      Real.rpow_le_rpow (by linarith) hlogx_ge_half hD0_pos.le
    calc rad m
      _ ≤ (m : ℝ) * (x / (Real.log x) ^ (D_step 0)) := hrad_bd m
      _ ≤ ((m : ℝ) + 1) * (x / (Real.log X / 2) ^ (D_step 0)) :=
          mul_le_mul (by linarith)
            (div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos (by linarith) _) hpow_le)
            (by positivity) (by positivity)
      _ = x * (((m : ℝ) + 1) / (Real.log X / 2) ^ (D_step 0)) := by ring
      _ ≤ x * (1 / 4) := mul_le_mul_of_nonneg_left hrad_cond hx_pos.le
      _ = x / 4 := by ring
  have hIcc_sub : Set.Icc (x - rad m) (x + rad m) ⊆ Set.Icc (x / 2) (2 * x) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Main terms and boundary remainders for `fTrunc` and `τ_K`
  let M_f : ℕ → ℝ → ℂ := fun r y ↦ sdMainTerm (taylorCoeff (hTrunc α f r X)) α r N y
  let M_τ : ℕ → ℝ → ℂ := fun r y ↦ sdMainTerm (taylorCoeff (zetaFactor (K : ℂ) r)) (K : ℂ) r N y
  let R_f : ℕ → ℝ → ℂ := fun r y ↦
    taylorCoeff (hTrunc α f (r + 1) X) N * (y : ℂ) ^ (r + 1) *
      (Real.log y : ℂ) ^ (α - ((N + 1 : ℕ) : ℂ) - 1) / Complex.Gamma (α - ((N + 1 : ℕ) : ℂ))
  let R_τ : ℕ → ℝ → ℂ := fun r y ↦
    taylorCoeff (zetaFactor (K : ℂ) (r + 1)) N * (y : ℂ) ^ (r + 1) *
      (Real.log y : ℂ) ^ ((K : ℂ) - ((N + 1 : ℕ) : ℂ) - 1) /
        Complex.Gamma ((K : ℂ) - ((N + 1 : ℕ) : ℂ))
  have hlogt_bounds : ∀ t ∈ Set.Icc (x / 2) (2 * x),
      Real.exp 1 ≤ t ∧ 1 < t ∧ Real.log x / 2 ≤ Real.log t ∧ Real.log t ≤ 2 * Real.log x := by
    intro t ht
    have ht_pos : 0 < t := (by positivity : (0 : ℝ) < x / 2).trans_le ht.1
    have hlogt_lo : Real.log x / 2 ≤ Real.log t := by
      have h1 : Real.log (x / 2) ≤ Real.log t := Real.log_le_log (by positivity) ht.1
      rw [Real.log_div hx_pos.ne' (by norm_num)] at h1; linarith
    have hlogt_hi : Real.log t ≤ 2 * Real.log x :=
      (Real.log_le_log ht_pos ht.2).trans hlogX_le
    have hte : Real.exp 1 ≤ t := by
      rw [← Real.exp_log ht_pos]; exact Real.exp_le_exp.mpr (by linarith)
    exact ⟨hte, (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hte, hlogt_lo, hlogt_hi⟩
  -- Derivative recurrences for `M_f` and `M_τ`
  have hrec_f : ∀ r < m, ∀ t ∈ Set.Icc (x / 2) (2 * x),
      HasDerivAt (M_f (r + 1)) (M_f r t + R_f r t) t := by
    intro r hr t ht
    have heq : hTrunc α f r X =ᶠ[𝓝 (1 : ℂ)]
        fun s ↦ (((r + 2 : ℕ) : ℂ) + (s - 1)) * hTrunc α f (r + 1) X s := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      have hre : (1 / 2 : ℝ) < s.re := by
        have hd : ‖s - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have := (abs_lt.mp ((Complex.abs_re_le_norm (s - 1)).trans_lt hd)).1
        rw [Complex.sub_re, Complex.one_re] at this; linarith
      refine hTrunc_recurrence α f r X fun h0 ↦ ?_
      have hre0 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre0
      linarith [Nat.cast_nonneg (α := ℝ) (r + 1)]
    have htc := taylorCoeff_recurrence (hH_anal (r + 1) (by omega)) heq
    exact hasDerivAt_sdMainTerm htc.1 htc.2 (hlogt_bounds t ht).2.1
  have hrec_τ : ∀ r < m, ∀ t ∈ Set.Icc (x / 2) (2 * x),
      HasDerivAt (M_τ (r + 1)) (M_τ r t + R_τ r t) t := by
    intro r hr t ht
    have heq : zetaFactor (K : ℂ) r =ᶠ[𝓝 (1 : ℂ)]
        fun s ↦ (((r + 2 : ℕ) : ℂ) + (s - 1)) * zetaFactor (K : ℂ) (r + 1) s := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      have hre : (1 / 2 : ℝ) < s.re := by
        have hd : ‖s - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have := (abs_lt.mp ((Complex.abs_re_le_norm (s - 1)).trans_lt hd)).1
        rw [Complex.sub_re, Complex.one_re] at this; linarith
      refine zetaFactor_recurrence (K : ℂ) r fun h0 ↦ ?_
      have hre0 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre0
      linarith [Nat.cast_nonneg (α := ℝ) (r + 1)]
    have htc := taylorCoeff_recurrence (hZ_anal (r + 1) (by omega)) heq
    exact hasDerivAt_sdMainTerm htc.1 htc.2 (hlogt_bounds t ht).2.1
  -- Combined derivative norm bound on `[x / 2, 2 * x]`
  have hderiv_bd : ∀ r < m, ∀ t ∈ Set.Icc (x / 2) (2 * x),
      ‖deriv (M_f r) t‖ + ‖deriv (M_τ r) t‖ ≤
        C_D * x ^ r * W * (Real.log x) ^ ((K : ℝ) - 1) := by
    intro r hr t ht
    obtain ⟨ht_e, _, hlogt_lo, hlogt_hi⟩ := hlogt_bounds t ht
    have hlogt_pos : 0 < Real.log t := by linarith
    have ht_pow : t ^ r ≤ (2 : ℝ) ^ m * x ^ r := by
      calc t ^ r ≤ (2 * x) ^ r := pow_le_pow_left₀ ((Real.exp_pos 1).le.trans ht_e) ht.2 r
        _ = (2 : ℝ) ^ r * x ^ r := mul_pow 2 x r
        _ ≤ (2 : ℝ) ^ m * x ^ r :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr.le) (by positivity)
    have hr2_le : ((r : ℝ) + 2) ≤ ((m : ℝ) + 2) := by
      have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr.le; linarith
    have hdf := norm_deriv_sdMainTerm_le (b := taylorCoeff (hTrunc α f r X)) (α := α)
      (r := r) (N := N) hCΓ.le ht_e hΓ_α
    have hdτ := norm_deriv_sdMainTerm_le (b := taylorCoeff (zetaFactor (K : ℂ) r)) (α := (K : ℂ))
      (r := r) (N := N) hCΓ.le ht_e hΓ_K
    have hsum_f : ∑ j ∈ Finset.range (N + 1),
          ‖taylorCoeff (hTrunc α f r X) j‖ * (Real.log t) ^ (α.re - (j : ℝ) - 1) ≤
        ((N : ℝ) + 1) * (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_H * (1 / Real.log 2) ^ J *
          W * (Real.log x) ^ ((K : ℝ) - 1) := by
      calc ∑ j ∈ Finset.range (N + 1),
            ‖taylorCoeff (hTrunc α f r X) j‖ * (Real.log t) ^ (α.re - (j : ℝ) - 1)
        _ ≤ ∑ _j ∈ Finset.range (N + 1),
              ((2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_H * (1 / Real.log 2) ^ J *
                W * (Real.log x) ^ ((K : ℝ) - 1)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have htc := hH_tc r hr.le j hj_le
            have hQu := rpow_log_Q_unified (k := k) (J := J) (j := j) hQ hε hlogx_ge1 hQ_logx
            set d : ℝ := max 0 ((j : ℝ) - (J : ℝ))
            have hd_nn : 0 ≤ d := le_max_left _ _
            have hd_le_j : d ≤ (j : ℝ) :=
              max_le (Nat.cast_nonneg j) (by linarith [Nat.cast_nonneg (α := ℝ) J])
            have hd_le_N : d ≤ (N : ℝ) := hd_le_j.trans (Nat.cast_le.mpr hj_le)
            set e : ℝ := (K : ℝ) - 1 - d
            have hpow_t : (Real.log t) ^ (α.re - (j : ℝ) - 1) ≤
                (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * (Real.log x) ^ e := by
              have h1 : (Real.log t) ^ (α.re - (j : ℝ) - 1) ≤ (Real.log t) ^ e :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              rcases le_or_gt 0 e with he | he
              · have h2 : (Real.log t) ^ e ≤ (2 * Real.log x) ^ e :=
                  Real.rpow_le_rpow hlogt_pos.le hlogt_hi he
                rw [Real.mul_rpow (by norm_num) hlogx_pos.le] at h2
                have h2e : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (by linarith [Nat.cast_nonneg (α := ℝ) N])
                exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h2e
                  (Real.rpow_nonneg hlogx_pos.le _)))
              · have h2 : (Real.log t) ^ e ≤ (Real.log x / 2) ^ e :=
                  Real.rpow_le_rpow_of_nonpos (by linarith) hlogt_lo he.le
                rw [Real.div_rpow hlogx_pos.le (by norm_num), div_eq_mul_inv,
                  ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h2
                have h2e : (2 : ℝ) ^ (-e) ≤ (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h2e
                  (Real.rpow_nonneg hlogx_pos.le _)))
            have hexp : d / (1 + ε) + e ≤ (K : ℝ) - 1 := by
              have h1 : d / (1 + ε) ≤ d := div_le_self hd_nn (by linarith)
              linarith
            calc ‖taylorCoeff (hTrunc α f r X) j‖ * (Real.log t) ^ (α.re - (j : ℝ) - 1)
              _ ≤ (C_H * ((1 / Real.log 2) ^ J * W * (Real.log x) ^ (d / (1 + ε)))) *
                    ((2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * (Real.log x) ^ e) :=
                  mul_le_mul (htc.trans (mul_le_mul_of_nonneg_left hQu hCH.le)) hpow_t
                    (Real.rpow_nonneg hlogt_pos.le _) (by positivity)
              _ = (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_H * (1 / Real.log 2) ^ J * W *
                    ((Real.log x) ^ (d / (1 + ε)) * (Real.log x) ^ e) := by ring
              _ = (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_H * (1 / Real.log 2) ^ J * W *
                    (Real.log x) ^ (d / (1 + ε) + e) := by rw [← Real.rpow_add hlogx_pos]
              _ ≤ (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_H * (1 / Real.log 2) ^ J * W *
                    (Real.log x) ^ ((K : ℝ) - 1) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hexp) (by positivity)
        _ = ((N : ℝ) + 1) * (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_H * (1 / Real.log 2) ^ J *
              W * (Real.log x) ^ ((K : ℝ) - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hsum_τ : ∑ j ∈ Finset.range (N + 1),
          ‖taylorCoeff (zetaFactor (K : ℂ) r) j‖ * (Real.log t) ^ (((K : ℂ)).re - (j : ℝ) - 1) ≤
        ((N : ℝ) + 1) * (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_zK *
          (1 / Real.log 2) ^ (2 * k + (J : ℝ)) * W * (Real.log x) ^ ((K : ℝ) - 1) := by
      have h1Q := one_le_inv_log2_mul_log_Q (J := J) hk hQ
      calc ∑ j ∈ Finset.range (N + 1),
            ‖taylorCoeff (zetaFactor (K : ℂ) r) j‖ * (Real.log t) ^ (((K : ℂ)).re - (j : ℝ) - 1)
        _ ≤ ∑ _j ∈ Finset.range (N + 1),
              ((2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_zK * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) *
                W * (Real.log x) ^ ((K : ℝ) - 1)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have htc := hZ_tc r hr.le j hj_le
            have hpow_t : (Real.log t) ^ (((K : ℂ)).re - (j : ℝ) - 1) ≤
                (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * (Real.log x) ^ ((K : ℝ) - 1) := by
              rw [Complex.natCast_re]
              have h1 : (Real.log t) ^ ((K : ℝ) - (j : ℝ) - 1) ≤ (Real.log t) ^ ((K : ℝ) - 1) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith)
                  (by linarith [Nat.cast_nonneg (α := ℝ) j])
              have h2 : (Real.log t) ^ ((K : ℝ) - 1) ≤ (2 * Real.log x) ^ ((K : ℝ) - 1) :=
                Real.rpow_le_rpow hlogt_pos.le hlogt_hi (by linarith)
              rw [Real.mul_rpow (by norm_num) hlogx_pos.le] at h2
              have h2e : (2 : ℝ) ^ ((K : ℝ) - 1) ≤ (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by linarith [Nat.cast_nonneg (α := ℝ) N])
              exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h2e
                (Real.rpow_nonneg hlogx_pos.le _)))
            calc ‖taylorCoeff (zetaFactor (K : ℂ) r) j‖ *
                  (Real.log t) ^ (((K : ℂ)).re - (j : ℝ) - 1)
              _ ≤ C_zK * ((2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * (Real.log x) ^ ((K : ℝ) - 1)) :=
                  mul_le_mul htc hpow_t (Real.rpow_nonneg hlogt_pos.le _) hCzK.le
              _ = (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_zK * 1 * (Real.log x) ^ ((K : ℝ) - 1) := by
                  ring
              _ ≤ (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_zK *
                    ((1 / Real.log 2) ^ (2 * k + (J : ℝ)) * W) * (Real.log x) ^ ((K : ℝ) - 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1Q (by positivity))
                    (Real.rpow_nonneg hlogx_pos.le _)
              _ = (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_zK * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) *
                    W * (Real.log x) ^ ((K : ℝ) - 1) := by ring
        _ = ((N : ℝ) + 1) * (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) * C_zK *
              (1 / Real.log 2) ^ (2 * k + (J : ℝ)) * W * (Real.log x) ^ ((K : ℝ) - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hcoeff_le : ((r : ℝ) + 2) * C_Γ * t ^ r ≤ ((m : ℝ) + 2) * C_Γ * (2 : ℝ) ^ m * x ^ r := by
      calc ((r : ℝ) + 2) * C_Γ * t ^ r
        _ ≤ ((m : ℝ) + 2) * C_Γ * ((2 : ℝ) ^ m * x ^ r) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr2_le hCΓ.le) ht_pow (by positivity)
              (by positivity)
        _ = ((m : ℝ) + 2) * C_Γ * (2 : ℝ) ^ m * x ^ r := by ring
    have h1 := hdf.trans (mul_le_mul hcoeff_le hsum_f
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
    have h2 := hdτ.trans (mul_le_mul hcoeff_le hsum_τ
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
    dsimp only [C_D]; linarith
  -- Combined boundary remainder bound on `[x / 2, 2 * x]`
  have hrem_bd : ∀ r < m, ∀ t ∈ Set.Icc (x / 2) (2 * x),
      ‖R_f r t‖ + ‖R_τ r t‖ ≤ C_B * x ^ (r + 1) * W * (Real.log x) ^ (-E_step r) := by
    intro r hr t ht
    obtain ⟨ht_e, _, hlogt_lo, _⟩ := hlogt_bounds t ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht_e
    have hlogt_pos : 0 < Real.log t := by linarith
    have ht_pow : t ^ (r + 1) ≤ (2 : ℝ) ^ (m + 1) * x ^ (r + 1) := by
      calc t ^ (r + 1) ≤ (2 * x) ^ (r + 1) := pow_le_pow_left₀ ht_pos.le ht.2 (r + 1)
        _ = (2 : ℝ) ^ (r + 1) * x ^ (r + 1) := mul_pow 2 x (r + 1)
        _ ≤ (2 : ℝ) ^ (m + 1) * x ^ (r + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    have hlogt_neg : (Real.log t) ^ ((K : ℝ) - ((N + 1 : ℕ) : ℝ) - 1) ≤
        (2 : ℝ) ^ (N + 2) * (Real.log x) ^ ((K : ℝ) - (N : ℝ) - 2) := by
      have hexp_eq : (K : ℝ) - ((N + 1 : ℕ) : ℝ) - 1 = (K : ℝ) - (N : ℝ) - 2 := by
        push_cast; ring
      rw [hexp_eq]
      have hneg : (K : ℝ) - (N : ℝ) - 2 ≤ 0 := by linarith [hE_mono (Nat.zero_le m)]
      have h1 : (Real.log t) ^ ((K : ℝ) - (N : ℝ) - 2) ≤
          (Real.log x / 2) ^ ((K : ℝ) - (N : ℝ) - 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hlogt_lo hneg
      rw [Real.div_rpow hlogx_pos.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h1
      have h2 : (2 : ℝ) ^ (-((K : ℝ) - (N : ℝ) - 2)) ≤ (2 : ℝ) ^ (N + 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (N + 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlogx_pos.le _))
    have hRf_bd : ‖R_f r t‖ ≤
        C_Γ * (2 : ℝ) ^ (m + 1 + N + 2) * C_H * x ^ (r + 1) * W * (Real.log x) ^ (-E_step r) := by
      dsimp only [R_f]
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, Complex.norm_cpow_eq_rpow_re_of_pos hlogt_pos]
      have hre : (α - ((N + 1 : ℕ) : ℂ) - 1).re = α.re - ((N + 1 : ℕ) : ℝ) - 1 := by simp
      rw [hre]
      have htc : ‖taylorCoeff (hTrunc α f (r + 1) X) N‖ ≤
          C_H * W * (Real.log x) ^ (((N - J : ℕ) : ℝ) / (1 + ε)) := by
        have h1 := hH_tc (r + 1) (by omega) N le_rfl
        have hsplit : (Real.log Q) ^ (2 * k + (N : ℝ)) =
            W * (Real.log Q) ^ ((N - J : ℕ) : ℝ) := by
          dsimp only [W]; rw [← Real.rpow_add hlogQ_pos, Nat.cast_sub hN_ge]; congr 1; ring
        rw [hsplit] at h1
        exact h1.trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (rpow_log_Q_transfer hQ hε hlogx_ge1 hQ_logx (Nat.cast_nonneg _)) hW_pos.le) hCH.le)
      have hlog_α : (Real.log t) ^ (α.re - ((N + 1 : ℕ) : ℝ) - 1) ≤
          (2 : ℝ) ^ (N + 2) * (Real.log x) ^ ((K : ℝ) - (N : ℝ) - 2) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hlogt_neg
      have hG := hΓ_α (N + 1) le_rfl
      have hexp_le : ((N - J : ℕ) : ℝ) / (1 + ε) + ((K : ℝ) - (N : ℝ) - 2) ≤ -E_step r := by
        have hsub : ((N - J : ℕ) : ℝ) = (N : ℝ) - (J : ℝ) := Nat.cast_sub hN_ge
        have h1 : ((N - J : ℕ) : ℝ) / (1 + ε) - ((N : ℝ) - (J : ℝ)) =
            -(((N - J : ℕ) : ℝ) * ε / (1 + ε)) := by
          rw [hsub]; field_simp [show (1 : ℝ) + ε ≠ 0 by linarith]; ring
        have hEr : E_step r ≤ E_step m := hE_mono hr.le
        linarith [Nat.cast_nonneg (α := ℝ) J]
      calc ‖taylorCoeff (hTrunc α f (r + 1) X) N‖ * t ^ (r + 1) *
            (Real.log t) ^ (α.re - ((N + 1 : ℕ) : ℝ) - 1) *
            ‖(Complex.Gamma (α - ((N + 1 : ℕ) : ℂ)))⁻¹‖
        _ ≤ (C_H * W * (Real.log x) ^ (((N - J : ℕ) : ℝ) / (1 + ε))) *
              ((2 : ℝ) ^ (m + 1) * x ^ (r + 1)) *
              ((2 : ℝ) ^ (N + 2) * (Real.log x) ^ ((K : ℝ) - (N : ℝ) - 2)) * C_Γ :=
            mul_le_mul (mul_le_mul (mul_le_mul htc ht_pow (by positivity) (by positivity))
              hlog_α (Real.rpow_nonneg hlogt_pos.le _) (by positivity)) hG
              (norm_nonneg _) (by positivity)
        _ = C_Γ * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (N + 2)) * C_H * x ^ (r + 1) * W *
              ((Real.log x) ^ (((N - J : ℕ) : ℝ) / (1 + ε)) *
                (Real.log x) ^ ((K : ℝ) - (N : ℝ) - 2)) := by ring
        _ = C_Γ * (2 : ℝ) ^ (m + 1 + N + 2) * C_H * x ^ (r + 1) * W *
              (Real.log x) ^ (((N - J : ℕ) : ℝ) / (1 + ε) + ((K : ℝ) - (N : ℝ) - 2)) := by
            rw [← pow_add, ← Real.rpow_add hlogx_pos, show m + 1 + (N + 2) = m + 1 + N + 2 by omega]
        _ ≤ C_Γ * (2 : ℝ) ^ (m + 1 + N + 2) * C_H * x ^ (r + 1) * W *
              (Real.log x) ^ (-E_step r) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hexp_le)
              (by positivity)
    have hRτ_bd : ‖R_τ r t‖ ≤
        C_Γ * (2 : ℝ) ^ (m + 1 + N + 2) * (C_zK * (1 / Real.log 2) ^ (2 * k + (J : ℝ))) *
          x ^ (r + 1) * W * (Real.log x) ^ (-E_step r) := by
      dsimp only [R_τ]
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, Complex.norm_cpow_eq_rpow_re_of_pos hlogt_pos]
      have hre : ((K : ℂ) - ((N + 1 : ℕ) : ℂ) - 1).re = (K : ℝ) - ((N + 1 : ℕ) : ℝ) - 1 := by simp
      rw [hre]
      have htc := hZ_tc (r + 1) (by omega) N le_rfl
      have hG := hΓ_K (N + 1) le_rfl
      have h1Q := one_le_inv_log2_mul_log_Q (J := J) hk hQ
      have hexp_le : (K : ℝ) - (N : ℝ) - 2 ≤ -E_step r := by linarith [hE_mono hr.le]
      calc ‖taylorCoeff (zetaFactor (K : ℂ) (r + 1)) N‖ * t ^ (r + 1) *
            (Real.log t) ^ ((K : ℝ) - ((N + 1 : ℕ) : ℝ) - 1) *
            ‖(Complex.Gamma ((K : ℂ) - ((N + 1 : ℕ) : ℂ)))⁻¹‖
        _ ≤ C_zK * ((2 : ℝ) ^ (m + 1) * x ^ (r + 1)) *
              ((2 : ℝ) ^ (N + 2) * (Real.log x) ^ ((K : ℝ) - (N : ℝ) - 2)) * C_Γ :=
            mul_le_mul (mul_le_mul (mul_le_mul htc ht_pow (by positivity) hCzK.le)
              hlogt_neg (Real.rpow_nonneg hlogt_pos.le _) (by positivity)) hG
              (norm_nonneg _) (by positivity)
        _ = C_Γ * (2 : ℝ) ^ (m + 1 + N + 2) * C_zK * x ^ (r + 1) * 1 *
              (Real.log x) ^ ((K : ℝ) - (N : ℝ) - 2) := by rw [pow_add]; ring
        _ ≤ C_Γ * (2 : ℝ) ^ (m + 1 + N + 2) * C_zK * x ^ (r + 1) *
              ((1 / Real.log 2) ^ (2 * k + (J : ℝ)) * W) * (Real.log x) ^ (-E_step r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1Q (by positivity))
              (Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hexp_le)
              (Real.rpow_nonneg hlogx_pos.le _) (by positivity)
        _ = C_Γ * (2 : ℝ) ^ (m + 1 + N + 2) * (C_zK * (1 / Real.log 2) ^ (2 * k + (J : ℝ))) *
              x ^ (r + 1) * W * (Real.log x) ^ (-E_step r) := by ring
    dsimp only [C_B]; linarith
  -- Unified descent runner for any projection `L ∈ {reCLM, imCLM}` and sign `s ∈ {1, -1}`
  have hrun : ∀ (proj : ℂ →L[ℝ] ℝ) (sgn : ℝ),
      |sgn| = 1 →
      (∀ z : ℂ, |proj z| ≤ ‖z‖) →
      (∀ y : ℝ, ArithmeticFunction.rieszMean (fun n ↦ proj (fTrunc f α X n)) m y =
        proj (rieszMeanC (fTrunc f α X ·) m y)) →
      |ArithmeticFunction.rieszMean
          (fun n ↦ (1 / 2 : ℝ) * ArithmeticFunction.divisorPow (K : ℝ) n +
            (sgn / 2) * proj (fTrunc f α X n)) 0 x -
        ((1 / 2 : ℝ) * (M_τ 0 x).re + (sgn / 2) * proj (M_f 0 x))| ≤
        descentConst C_m C_D C_B m * x * W * (Real.log x) ^ (-E_step 0) := by
    intro proj sgn hsgn hproj_bd hproj_riesz
    have ha_nn : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) * ArithmeticFunction.divisorPow (K : ℝ) n +
        (sgn / 2) * proj (fTrunc f α X n) := by
      intro n
      have h1 : |proj (fTrunc f α X n)| ≤ ArithmeticFunction.divisorPow (K : ℝ) n :=
        (hproj_bd _).trans ((norm_fTrunc_le hk hf hα X n).trans
          (ArithmeticFunction.divisorPow_mono_left (by positivity) h3k_le n))
      have h2 : |sgn * proj (fTrunc f α X n)| ≤ ArithmeticFunction.divisorPow (K : ℝ) n := by
        rw [abs_mul, hsgn, one_mul]; exact h1
      linarith [(abs_le.mp h2).1]
    have hCm_pos : 0 < C_m := by positivity
    have hCD_pos : 0 < C_D := by positivity
    have hCB_pos : 0 < C_B := by positivity
    let Mc : ℕ → ℝ → ℝ := fun r y ↦ (1 / 2 : ℝ) * (M_τ r y).re + (sgn / 2) * proj (M_f r y)
    let Rc : ℕ → ℝ → ℝ := fun r y ↦ (1 / 2 : ℝ) * (R_τ r y).re + (sgn / 2) * proj (R_f r y)
    refine riesz_differencing_descent (M := Mc) (R := Rc) ha_nn hE_step hD_step hx_pos hlogx_ge1
      hW_pos hCm_pos hCD_pos hCB_pos rad hrad0 hrad_succ hrad_le_x4 ?_ ?_
    · intro y hy
      have hy_Icc := hIcc_sub hy
      have hy_nn : 0 ≤ y := (by positivity : (0 : ℝ) ≤ x / 2).trans hy_Icc.1
      rw [rieszMean_linear _ _ _ _ m hy_nn, hproj_riesz y]
      have hτ_re :
          ArithmeticFunction.rieszMean (fun n ↦ ArithmeticFunction.divisorPow (K : ℝ) n) m y =
            (rieszMeanC (ArithmeticFunction.divisorPow (K : ℂ) ·) m y).re := by
        rw [rieszMeanC_re]
        congr 1; ext n
        rw [show (K : ℂ) = ((K : ℝ) : ℂ) by simp, ← ArithmeticFunction.ofReal_divisorPow,
          Complex.ofReal_re]
      rw [hτ_re]
      have hrew : (1 / 2 : ℝ) * (rieszMeanC (ArithmeticFunction.divisorPow (K : ℂ) ·) m y).re +
            sgn / 2 * proj (rieszMeanC (fTrunc f α X ·) m y) - Mc m y =
          (1 / 2 : ℝ) * (rieszMeanC (ArithmeticFunction.divisorPow (K : ℂ) ·) m y - M_τ m y).re +
            (sgn / 2) * proj (rieszMeanC (fTrunc f α X ·) m y - M_f m y) := by
        dsimp only [Mc]; rw [Complex.sub_re, map_sub]; ring
      rw [hrew]
      have hlogX_Em : (Real.log X) ^ (-(E_step m + 2)) ≤ (Real.log x) ^ (-E_step m) := by
        have h1 : (Real.log X) ^ (-(E_step m + 2)) ≤ (Real.log x) ^ (-(E_step m + 2)) :=
          Real.rpow_le_rpow_of_nonpos hlogx_pos hlogx_le_X
            (by linarith [hE_mono (Nat.zero_le m)])
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by linarith))
      have h1 : |(1 / 2 : ℝ) * (rieszMeanC (ArithmeticFunction.divisorPow (K : ℂ) ·) m y -
            M_τ m y).re| ≤
          C_m2 * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * W * (Real.log x) ^ (-E_step m) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hnorm := (Complex.abs_re_le_norm _).trans (hlev_τ y hy_Icc)
        calc (1 / 2 : ℝ) * |(rieszMeanC (ArithmeticFunction.divisorPow (K : ℂ) ·) m y -
                M_τ m y).re|
          _ ≤ 1 * (C_m2 * (2 * x) ^ (m + 1) * W * (Real.log X) ^ (-(E_step m + 2))) :=
              mul_le_mul (by norm_num) hnorm (abs_nonneg _) (by positivity)
          _ = C_m2 * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * W * (Real.log X) ^ (-(E_step m + 2)) := by
              rw [mul_pow]; ring
          _ ≤ C_m2 * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * W * (Real.log x) ^ (-E_step m) :=
              mul_le_mul_of_nonneg_left hlogX_Em (by positivity)
      have h2 : |(sgn / 2) * proj (rieszMeanC (fTrunc f α X ·) m y - M_f m y)| ≤
          C_m1 * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * W * (Real.log x) ^ (-E_step m) := by
        rw [abs_mul, abs_div, hsgn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hnorm := (hproj_bd _).trans (hlev_f y hy_Icc)
        calc (1 / 2 : ℝ) * |proj (rieszMeanC (fTrunc f α X ·) m y - M_f m y)|
          _ ≤ 1 * (C_m1 * (2 * x) ^ (m + 1) * W * (Real.log X) ^ (-(E_step m + 2))) :=
              mul_le_mul (by norm_num) hnorm (abs_nonneg _) (by positivity)
          _ = C_m1 * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * W * (Real.log X) ^ (-(E_step m + 2)) := by
              rw [mul_pow]; ring
          _ ≤ C_m1 * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * W * (Real.log x) ^ (-E_step m) :=
              mul_le_mul_of_nonneg_left hlogX_Em (by positivity)
      calc |(1 / 2 : ℝ) * (rieszMeanC (ArithmeticFunction.divisorPow (K : ℂ) ·) m y - M_τ m y).re +
              (sgn / 2) * proj (rieszMeanC (fTrunc f α X ·) m y - M_f m y)|
        _ ≤ _ + _ := abs_add_le _ _
        _ ≤ C_m2 * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * W * (Real.log x) ^ (-E_step m) +
            C_m1 * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * W * (Real.log x) ^ (-E_step m) :=
            add_le_add h1 h2
        _ = C_m * x ^ (m + 1) * W * (Real.log x) ^ (-E_step m) := by dsimp only [C_m]; ring
    · intro r hr t ht
      have ht_Icc := hIcc_sub ht
      have ht1 := (hlogt_bounds t ht_Icc).2.1
      have hd_rec : HasDerivAt (Mc (r + 1)) (Mc r t + Rc r t) t := by
        have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hrec_τ r hr t ht_Icc)).const_mul
          (1 / 2 : ℝ)
        have h2 := (proj.hasFDerivAt.comp_hasDerivAt t (hrec_f r hr t ht_Icc)).const_mul (sgn / 2)
        refine (h1.add h2).congr_deriv ?_
        dsimp only [Mc, Rc, Complex.reCLM_apply]
        rw [Complex.add_re, map_add]; ring
      have hd_τ_self := hasDerivAt_sdMainTerm_self
        (taylorCoeff (zetaFactor (K : ℂ) r)) (K : ℂ) r N ht1
      have hd_f_self := hasDerivAt_sdMainTerm_self
        (taylorCoeff (hTrunc α f r X)) α r N ht1
      have hd_c_self : HasDerivAt (Mc r)
          ((1 / 2 : ℝ) * (deriv (M_τ r) t).re + (sgn / 2) * proj (deriv (M_f r) t)) t := by
        have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_τ_self).const_mul (1 / 2 : ℝ)
        have h2 := (proj.hasFDerivAt.comp_hasDerivAt t hd_f_self).const_mul (sgn / 2)
        refine (h1.add h2).congr_deriv ?_
        rw [hd_τ_self.deriv, hd_f_self.deriv]; rfl
      refine ⟨hd_rec, hd_c_self.differentiableAt, ?_, ?_⟩
      · rw [hd_c_self.deriv]
        have h1 : |(1 / 2 : ℝ) * (deriv (M_τ r) t).re| ≤ ‖deriv (M_τ r) t‖ := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [Complex.abs_re_le_norm (deriv (M_τ r) t), norm_nonneg (deriv (M_τ r) t)]
        have h2 : |(sgn / 2) * proj (deriv (M_f r) t)| ≤ ‖deriv (M_f r) t‖ := by
          rw [abs_mul, abs_div, hsgn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hproj_bd (deriv (M_f r) t), norm_nonneg (deriv (M_f r) t)]
        exact (abs_add_le _ _).trans (by linarith [hderiv_bd r hr t ht_Icc])
      · dsimp only [Rc]
        have h1 : |(1 / 2 : ℝ) * (R_τ r t).re| ≤ ‖R_τ r t‖ := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [Complex.abs_re_le_norm (R_τ r t), norm_nonneg (R_τ r t)]
        have h2 : |(sgn / 2) * proj (R_f r t)| ≤ ‖R_f r t‖ := by
          rw [abs_mul, abs_div, hsgn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hproj_bd (R_f r t), norm_nonneg (R_f r t)]
        exact (abs_add_le _ _).trans (by linarith [hrem_bd r hr t ht_Icc])
  -- Execute the 4 descents and recombine at `r = 0, y = x`
  have h1 := hrun Complex.reCLM 1 (by norm_num) Complex.abs_re_le_norm
    (fun y ↦ (rieszMeanC_re (fTrunc f α X ·) m y).symm)
  have h2 := hrun Complex.reCLM (-1) (by norm_num) Complex.abs_re_le_norm
    (fun y ↦ (rieszMeanC_re (fTrunc f α X ·) m y).symm)
  have h3 := hrun Complex.imCLM 1 (by norm_num) Complex.abs_im_le_norm
    (fun y ↦ (rieszMeanC_im (fTrunc f α X ·) m y).symm)
  have h4 := hrun Complex.imCLM (-1) (by norm_num) Complex.abs_im_le_norm
    (fun y ↦ (rieszMeanC_im (fTrunc f α X ·) m y).symm)
  simp only [Complex.reCLM_apply] at h1 h2
  simp only [Complex.imCLM_apply] at h3 h4
  have hf_eq_sum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fTrunc f α X n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hn).2
    exact (fTrunc_eq_of_le f α (by linarith : (n : ℝ) ≤ X)).symm
  have hre_diff : |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - M_f 0 x).re| ≤
      2 * descentConst C_m C_D C_B m * x * W * (Real.log x) ^ (-E_step 0) := by
    have heq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - M_f 0 x).re =
        (ArithmeticFunction.rieszMean
          (fun n ↦ (1 / 2 : ℝ) * ArithmeticFunction.divisorPow (K : ℝ) n +
            (1 / 2 : ℝ) * (fTrunc f α X n).re) 0 x -
          ((1 / 2 : ℝ) * (M_τ 0 x).re + (1 / 2 : ℝ) * (M_f 0 x).re)) -
        (ArithmeticFunction.rieszMean
          (fun n ↦ (1 / 2 : ℝ) * ArithmeticFunction.divisorPow (K : ℝ) n +
            (-1 / 2 : ℝ) * (fTrunc f α X n).re) 0 x -
          ((1 / 2 : ℝ) * (M_τ 0 x).re + (-1 / 2 : ℝ) * (M_f 0 x).re)) := by
      rw [hf_eq_sum, Complex.sub_re, Complex.re_sum]
      simp only [ArithmeticFunction.rieszMean_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [h1, h2])
  have him_diff : |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - M_f 0 x).im| ≤
      2 * descentConst C_m C_D C_B m * x * W * (Real.log x) ^ (-E_step 0) := by
    have heq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - M_f 0 x).im =
        (ArithmeticFunction.rieszMean
          (fun n ↦ (1 / 2 : ℝ) * ArithmeticFunction.divisorPow (K : ℝ) n +
            (1 / 2 : ℝ) * (fTrunc f α X n).im) 0 x -
          ((1 / 2 : ℝ) * (M_τ 0 x).re + (1 / 2 : ℝ) * (M_f 0 x).im)) -
        (ArithmeticFunction.rieszMean
          (fun n ↦ (1 / 2 : ℝ) * ArithmeticFunction.divisorPow (K : ℝ) n +
            (-1 / 2 : ℝ) * (fTrunc f α X n).im) 0 x -
          ((1 / 2 : ℝ) * (M_τ 0 x).re + (-1 / 2 : ℝ) * (M_f 0 x).im)) := by
      rw [hf_eq_sum, Complex.sub_im, Complex.im_sum]
      simp only [ArithmeticFunction.rieszMean_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [h3, h4])
  have hlevel0 : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - M_f 0 x‖ ≤
      4 * descentConst C_m C_D C_B m * x * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
    have hnorm := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre_diff him_diff)
    have hpow : (Real.log x) ^ (-E_step 0) ≤ 1 / (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by
      rw [one_div, ← Real.rpow_neg hlogx_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by linarith)
    have hCm_pos : 0 < C_m := by positivity
    have hCD_pos : 0 < C_D := by positivity
    have hCB_pos : 0 < C_B := by positivity
    have hd_pos := descentConst_pos hCm_pos hCD_pos hCB_pos m
    calc ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - M_f 0 x‖
      _ ≤ 4 * descentConst C_m C_D C_B m * x * W * (Real.log x) ^ (-E_step 0) := by linarith
      _ ≤ 4 * descentConst C_m C_D C_B m * x * W * (1 / (Real.log x) ^ ((J : ℝ) + 1 - α.re)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 4 * descentConst C_m C_D C_B m * x * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by ring
  -- Truncate `M_f 0 x` from `range (N + 1)` to `range J` and swap `taylorCoeff` to `c`
  let S_c : ℂ := (x : ℂ) * ∑ j ∈ Finset.range J,
    c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))
  have hts_bd : ‖M_f 0 x - S_c‖ ≤
      ((N : ℝ) + 1) * C_H * C_Γ * x * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) +
        (J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J * x * W /
          (Real.log x) ^ ((J : ℝ) + 1 - α.re) :=
    main_term_trunc_swap_bound hε hCH hCΓ hCdiff hN_ge hQ hx_pos hlogx_ge1 hlogx_le_X hQ_logx
      (by linarith) (fun j hj ↦ hΓ_α j (by omega)) (hH_tc 0 (Nat.zero_le m)) hdiff_c
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - S_c‖
    _ = ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - M_f 0 x) + (M_f 0 x - S_c)‖ := by ring_nf
    _ ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - M_f 0 x‖ + ‖M_f 0 x - S_c‖ := norm_add_le _ _
    _ ≤ 4 * descentConst C_m C_D C_B m * x * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) +
        (((N : ℝ) + 1) * C_H * C_Γ * x * W / (Real.log x) ^ ((J : ℝ) + 1 - α.re) +
          (J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J * x * W /
            (Real.log x) ^ ((J : ℝ) + 1 - α.re)) := add_le_add hlevel0 hts_bd
    _ = _ := by ring

/-! ### Main Theorem (`PaperLib.koukoulopoulos_multiplicative_asymptotic_aux`) -/

/-- Auxiliary direct proof of Koukoulopoulos's uniform asymptotic theorem for multiplicative
functions under standard Lean axioms (assuming `‖α‖ ≤ k`, which follows unconditionally from the
prime-sum hypothesis via `ArithmeticFunction.norm_le_of_prime_log_sum_asymptotic`). -/
theorem koukoulopoulos_multiplicative_asymptotic_aux {k : ℝ} (hk : 0 < k)
    (J : ℕ) (hJ : 1 ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ {B_prime : ℝ}, 0 < B_prime →
        ∃ C_err C_coeff : ℝ, 0 < C_err ∧ 0 < C_coeff ∧
          ∀ {Q : ℝ}, 2 < Q →
          ∀ (f : ArithmeticFunction ℂ) (α : ℂ),
            f.IsMultiplicative →
            (∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) →
            ‖α‖ ≤ k →
            (∀ y : ℝ, Q ≤ y →
              ‖(∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)‖ ≤
                B_prime * y / (Real.log y) ^ A₀) →
            ∃ c : ℕ → ℂ,
              Tendsto (fun M : ℕ ↦ ∏ p ∈ Nat.primesLE M, localCofactor α f p 1)
                atTop (𝓝 (c 0)) ∧
              (∀ j < J, ‖c j‖ ≤ C_coeff * (Real.log Q) ^ ((j : ℝ) + 2 * k)) ∧
              (∀ x : ℝ, Real.exp ((Real.log Q) ^ (1 + ε)) ≤ x →
                ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
                    (x : ℂ) * ∑ j ∈ Finset.range J,
                      c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
                        Complex.Gamma (α - (j : ℂ))‖ ≤
                  C_err * x * (Real.log Q) ^ (2 * k + (J : ℝ)) /
                    (Real.log x) ^ ((J : ℝ) + 1 - α.re)) := by
  -- 1. Non-circular parameter selection depending solely on `(k, J, ε)`
  let K : ℕ := ⌈3 * k⌉₊ + 1
  have hK : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have h3k_le : 3 * k ≤ (K : ℝ) := by
    have h1 : 3 * k ≤ (⌈3 * k⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈3 * k⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  obtain ⟨ρ₀, c₀, C_ζ, hρ₀, _, hc₀, hCζ_pos, _, hlogζ_strip⟩ := exists_norm_logZetaOne_le
  let m : ℕ := ⌈(K : ℝ) * C_ζ + (K : ℝ)⌉₊ + 2
  have hm_ge2 : 2 ≤ m := Nat.le_add_left 2 _
  have hm_bd : (K : ℝ) * C_ζ + (K : ℝ) + 2 ≤ (m : ℝ) := by
    have h1 : (K : ℝ) * C_ζ + (K : ℝ) ≤ (⌈(K : ℝ) * C_ζ + (K : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [m]; push_cast; linarith
  let E_step : ℕ → ℝ := Nat.rec ((J : ℝ) + 1 + (K : ℝ) + 2) (fun _ acc ↦ 2 * acc + (K : ℝ))
  let D_step : ℕ → ℝ := fun r ↦ E_step r + (K : ℝ)
  have hE0 : (J : ℝ) + 1 + (K : ℝ) + 2 ≤ E_step 0 := le_rfl
  have hE_step : ∀ r, E_step (r + 1) = 2 * E_step r + (K : ℝ) := fun _ ↦ rfl
  have hD_step : ∀ r, D_step r = E_step r + (K : ℝ) := fun _ ↦ rfl
  have hE_pos : ∀ r, 0 < E_step r := by
    intro r; induction r with
    | zero => change 0 < (J : ℝ) + 1 + (K : ℝ) + 2; positivity
    | succ r ih => rw [hE_step]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hE_mono : Monotone E_step := monotone_nat_of_le_succ fun r ↦ by
    rw [hE_step]; linarith [hE_pos r, Nat.cast_nonneg (α := ℝ) K]
  let E_need : ℝ := E_step m + 2
  have hEneed_pos : 0 < E_need := by linarith [hE_pos m]
  let N : ℕ := J + ⌈(E_need + (K : ℝ) + 2) * (1 + ε) / ε⌉₊
  have hN_ge : J ≤ N := Nat.le_add_right J _
  have hN_eps : E_need + (K : ℝ) + 2 ≤ ((N - J : ℕ) : ℝ) * ε / (1 + ε) := by
    have hsub : N - J = ⌈(E_need + (K : ℝ) + 2) * (1 + ε) / ε⌉₊ := Nat.add_sub_cancel_left _ _
    rw [hsub]
    have h1 : (E_need + (K : ℝ) + 2) * (1 + ε) / ε ≤
        (⌈(E_need + (K : ℝ) + 2) * (1 + ε) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hε.le (by linarith : (0 : ℝ) ≤ 1 + ε))
    rw [div_mul_div_cancel₀ hε.ne', mul_div_cancel_right₀ _ (by linarith : (1 : ℝ) + ε ≠ 0)] at h2
    rwa [mul_div_assoc]
  have hN_EK : E_need + (K : ℝ) ≤ (N : ℝ) := by
    have hlt : ε / (1 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1 : ((N - J : ℕ) : ℝ) * ε / (1 + ε) ≤ ((N - J : ℕ) : ℝ) := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg _)).trans_eq (mul_one _)
    have h2 : ((N - J : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N J)
    linarith
  let B : ℝ := max 2 (E_need + (K : ℝ) + 2 * Real.exp 1 * k + 2)
  have hB_ge1 : 1 ≤ B := le_trans (by norm_num) (le_max_left _ _)
  have hB_ge : E_need + (K : ℝ) + 2 * Real.exp 1 * k + 2 ≤ B := le_max_right _ _
  let C₀ : ℝ := 4 * (2 * Real.exp 1 * k + B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ) +
    E_need + (K : ℝ) + (N : ℝ) + 2) + 4
  have hC₀_ge1 : 1 ≤ C₀ := by
    dsimp only [C₀]
    have : 0 ≤ 2 * Real.exp 1 * k + B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ) +
        E_need + (K : ℝ) + (N : ℝ) + 2 := by positivity
    linarith
  have hC₀_ge : 4 * (2 * Real.exp 1 * k + B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ) +
      E_need + (K : ℝ) + (N : ℝ) + 2) ≤ C₀ := by dsimp only [C₀]; linarith
  let A₀ : ℝ := max (2 * (B + C₀ + (N : ℝ) + 1) + 10) ((N : ℝ) + E_step 0 + 4)
  have hA₀_pos : 0 < A₀ := by
    have : 0 < 2 * (B + C₀ + (N : ℝ) + 1) + 10 := by positivity
    exact this.trans_le (le_max_left _ _)
  -- 2. Auxiliary uniform analytic constants independent of `B_prime`
  obtain ⟨C_rem, C_trunc, hCrem_pos, hCtrunc_pos, hPerron⟩ :=
    norm_rieszMeanC_sub_sdMainTerm_le (K : ℝ) (Nat.cast_nonneg K) m N (by omega : 1 ≤ m)
  obtain ⟨C_Γ, hCΓ_pos, hCΓ⟩ :=
    exists_norm_inv_Gamma_le_on_closedBall ((K : ℝ) + (N : ℝ) + 2)
  obtain ⟨K_div, hKdiv_pos, hKdiv⟩ := ArithmeticFunction.exists_sum_Icc_divisorPow_le hk
  choose ρ_z C_zr hρz_pos _ hCzr_pos hCzr using
    fun r : ℕ ↦ exists_zetaFactor_deriv_bound (by exact_mod_cast hK : (0 : ℝ) < (K : ℝ)) r (N + 1)
  have hne_m : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  let ρ_zmin : ℝ := (Finset.range (m + 1)).inf' hne_m ρ_z
  have hρzmin_pos : 0 < ρ_zmin := (Finset.lt_inf'_iff hne_m).mpr fun r _ ↦ hρz_pos r
  let C_zK : ℝ := 1 + ∑ r ∈ Finset.range (m + 1), C_zr r
  have hCzK_pos : 0 < C_zK := by
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.range (m + 1)) ↦ (hCzr_pos r).le]
  have hCzK_ge : ∀ r ≤ m, C_zr r ≤ C_zK := fun r hr ↦ by
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (m + 1)) ↦ (hCzr_pos i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    linarith
  obtain ⟨X_tr, hXtr_exp8, hXtr⟩ := exists_X_large_transfer (D₀ := D_step 0)
    (lt_min hρ₀ hρzmin_pos) hc₀ hC₀_ge1 hB_ge1
    (by rw [hD_step]; linarith [hE_pos 0, Nat.cast_nonneg (α := ℝ) K]) m
  -- 3. Produce `A₀` and build `(C_err, C_coeff)` for any `B_prime > 0`
  refine ⟨A₀, hA₀_pos, fun {B_prime} hBp ↦ ?_⟩
  obtain ⟨X_min, C_H, C_strip, C_coeff, C_diff, _, hCH_pos, hCstrip_pos, hCcoeff_pos,
      hCdiff_pos, hPkg⟩ :=
    exists_hTrunc_uniform_package (C₀ := C₀) (A₀ := A₀) hk hε (by linarith) hB_ge1 m N
      (le_max_left _ _) hBp
  let X₀ : ℝ := max (max X_min X_tr) (Real.exp 8)
  have hX₀_ge_e : Real.exp 1 ≤ X₀ :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 8)).trans (le_max_right _ _)
  have hlogX₀_ge1 : (1 : ℝ) ≤ Real.log X₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hX₀_ge_e
  let C_m1 : ℝ := C_rem * C_H * (2 : ℝ) ^ (N + 2) +
    C_trunc * ((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J +
    Real.exp 2 * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) +
    Real.exp 2 * C_strip * Real.exp ((K : ℝ) * Real.pi) *
      (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J +
    C_strip * (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
      (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J
  let C_m2 : ℝ := (C_rem * C_zK * (2 : ℝ) ^ (N + 2) +
    C_trunc * ((N : ℝ) + 1) * C_zK +
    Real.exp 2 +
    Real.exp 2 * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) +
    (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ))) *
    (1 / Real.log 2) ^ (2 * k + (J : ℝ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCm1_pos : 0 < C_m1 := by positivity
  have hCm2_pos : 0 < C_m2 := by positivity
  let C_m : ℝ := (C_m1 + C_m2) * (2 : ℝ) ^ (m + 1)
  let C_D : ℝ := ((m : ℝ) + 2) * C_Γ * (2 : ℝ) ^ m * ((N : ℝ) + 1) *
    (2 : ℝ) ^ ((K : ℝ) + (N : ℝ)) *
    (C_H * (1 / Real.log 2) ^ J + C_zK * (1 / Real.log 2) ^ (2 * k + (J : ℝ)))
  let C_B : ℝ := C_Γ * (2 : ℝ) ^ (m + 1 + N + 2) *
    (C_H + C_zK * (1 / Real.log 2) ^ (2 * k + (J : ℝ)))
  let C_large : ℝ := 4 * descentConst C_m C_D C_B m +
    ((N : ℝ) + 1) * C_H * C_Γ + (J : ℝ) * C_diff * C_Γ * (1 / Real.log 2) ^ J
  let l_min : ℝ := (Real.log 2) ^ (1 + ε)
  have hlmin_pos : 0 < l_min := Real.rpow_pos_of_pos hlog2 _
  have hlmin_le1 : l_min ≤ 1 := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact ((Real.log_lt_log zero_lt_two this).trans_eq (Real.log_exp 1)).le
    exact Real.rpow_le_one hlog2.le hlog2_le1 (by linarith)
  let M_log : ℝ := max (l_min ^ (-(k + (J : ℝ) + 2))) ((Real.log X₀) ^ (k + (J : ℝ) + 2))
  have hMlog_pos : 0 < M_log :=
    (Real.rpow_pos_of_pos hlmin_pos _).trans_le (le_max_left _ _)
  let C_small : ℝ := (K_div * (1 + Real.log X₀) ^ k * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) +
    (J : ℝ) * C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ) * M_log
  let C_err : ℝ := max C_large C_small + 1
  have hCerr_pos : 0 < C_err := by
    have hCl_pos : 0 < C_large := by
      have := descentConst_pos (by positivity : 0 < C_m) (by positivity : 0 < C_D)
        (by positivity : 0 < C_B) m
      positivity
    linarith [le_max_left C_large C_small]
  refine ⟨C_err, C_coeff, hCerr_pos, hCcoeff_pos, fun {Q} hQ f α hmul hf hα hprime ↦ ?_⟩
  obtain ⟨c, hc_prod, hc_bd, hX_pkg⟩ := hPkg hQ f α hmul hf hα hprime
  refine ⟨c, hc_prod, fun j hj ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := hc_bd j (by omega : j ≤ N)
    rwa [add_comm (2 * k) (j : ℝ)] at h1
  · have hα_K : ‖α‖ ≤ (K : ℝ) := hα.trans (by linarith)
    have hΓ_α : ∀ j ≤ N + 1, ‖(Complex.Gamma (α - (j : ℂ)))⁻¹‖ ≤ C_Γ := by
      intro j hj
      refine hCΓ (α - (j : ℂ)) ?_
      calc ‖α - (j : ℂ)‖ ≤ ‖α‖ + ‖(j : ℂ)‖ := norm_sub_le _ _
        _ = ‖α‖ + (j : ℝ) := by rw [Complex.norm_natCast]
        _ ≤ (K : ℝ) + (N : ℝ) + 2 := by
            have : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hj
            linarith
    have hΓ_K : ∀ j ≤ N + 1, ‖(Complex.Gamma ((K : ℂ) - (j : ℂ)))⁻¹‖ ≤ C_Γ := by
      intro j hj
      refine hCΓ ((K : ℂ) - (j : ℂ)) ?_
      calc ‖(K : ℂ) - (j : ℂ)‖ ≤ ‖(K : ℂ)‖ + ‖(j : ℂ)‖ := norm_sub_le _ _
        _ = (K : ℝ) + (j : ℝ) := by rw [Complex.norm_natCast, Complex.norm_natCast]
        _ ≤ (K : ℝ) + (N : ℝ) + 2 := by
            have : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hj
            linarith
    have hlogQ_pos : 0 < Real.log Q := hlog2.trans (Real.log_lt_log zero_lt_two hQ)
    have hW_pos : 0 < (Real.log Q) ^ (2 * k + (J : ℝ)) := Real.rpow_pos_of_pos hlogQ_pos _
    have hx_gt1 : 1 < x :=
      (Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hlogQ_pos _)).trans_le hx
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
    rcases le_or_gt X₀ x with hx_big | hx_small
    · -- Case 1: Large `x ≥ X₀`
      set X : ℝ := 2 * x
      have hX_ge_x : x ≤ X := by linarith
      have hX_ge_X₀ : X₀ ≤ X := hx_big.trans hX_ge_x
      have hX_ge_min : max X_min (Real.exp ((Real.log Q) ^ (1 + ε))) ≤ X :=
        max_le (((le_max_left X_min X_tr).trans (le_max_left _ _)).trans hX_ge_X₀)
          (hx.trans hX_ge_x)
      have hX_ge_tr : X_tr ≤ X :=
        ((le_max_right X_min X_tr).trans (le_max_left _ _)).trans hX_ge_X₀
      have hX_exp8 : Real.exp 8 ≤ X := (le_max_right _ _).trans hX_ge_X₀
      obtain ⟨hδ_pos, h4δ_le, hH_ball, hstrip, hdiff_raw⟩ := hX_pkg X hX_ge_min
      obtain ⟨hT_ge5, hll_ge1, _, hδ_le_min, h4log_lt, hrad_cond⟩ := hXtr X hX_ge_tr
      have hδ_le_rT : C₀ * Real.log (Real.log X) / Real.log X ≤
          min (ρ₀ / 2) (c₀ / Real.log ((Real.log X) ^ B + 5)) :=
        hδ_le_min.trans (min_le_min_right _ (div_le_div_of_nonneg_right (min_le_left _ _)
          (by norm_num)))
      have hδ_le_ρz : ∀ r ≤ m, C₀ * Real.log (Real.log X) / Real.log X ≤ ρ_z r := fun r hr ↦ by
        have h1 : C₀ * Real.log (Real.log X) / Real.log X ≤ ρ_zmin / 2 :=
          hδ_le_min.trans ((min_le_left _ _).trans
            (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
        have h2 : ρ_zmin ≤ ρ_z r :=
          Finset.inf'_le ρ_z (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
        linarith
      have hK_norm : ‖(K : ℂ)‖ ≤ (K : ℝ) := by rw [Complex.norm_natCast]
      have hlev_f : ∀ y ∈ Set.Icc (x / 2) (2 * x),
          ‖rieszMeanC (fTrunc f α X ·) m y -
              sdMainTerm (taylorCoeff (hTrunc α f m X)) α m N y‖ ≤
            C_m1 * X ^ (m + 1) * (Real.log Q) ^ (2 * k + (J : ℝ)) *
              (Real.log X) ^ (-E_need) := fun y hy ↦
        riesz_level_m_fTrunc_bound hk hε hC₀_ge1 hB_ge1 hCζ_pos hCH_pos hCstrip_pos
          hCrem_pos hCtrunc_pos hEneed_pos hK h3k_le hm_ge2 hm_bd hN_ge hN_eps hB_ge hC₀_ge
          hlogζ_strip hPerron hQ hmul hf hα hX_exp8 (hx.trans hX_ge_x)
          (by linarith [hy.1]) hy.2 hT_ge5 hll_ge1 hδ_pos h4δ_le hδ_le_rT h4log_lt
          (hH_ball m le_rfl).1 (hH_ball m le_rfl).2 hstrip
      have hlev_τ : ∀ y ∈ Set.Icc (x / 2) (2 * x),
          ‖rieszMeanC (ArithmeticFunction.divisorPow (K : ℂ) ·) m y -
              sdMainTerm (taylorCoeff (zetaFactor (K : ℂ) m)) (K : ℂ) m N y‖ ≤
            C_m2 * X ^ (m + 1) * (Real.log Q) ^ (2 * k + (J : ℝ)) *
              (Real.log X) ^ (-E_need) := fun y hy ↦
        riesz_level_m_divisorPow_bound hk hC₀_ge1 hB_ge1 hCζ_pos hCzK_pos hCrem_pos hCtrunc_pos
          hEneed_pos hK hm_ge2 hm_bd hN_EK hB_ge hC₀_ge hlogζ_strip hPerron hQ hX_exp8
          (by linarith [hy.1]) hy.2 hT_ge5 hll_ge1 hδ_pos h4δ_le hδ_le_rT h4log_lt
          ((hCzr m hK_norm).1.mono (Metric.closedBall_subset_closedBall (hδ_le_ρz m le_rfl)))
          (fun s hs j hj ↦ ((hCzr m hK_norm).2 s
            (Metric.closedBall_subset_closedBall (hδ_le_ρz m le_rfl) hs) j hj).trans
            (hCzK_ge m le_rfl))
      have hH_tc : ∀ r ≤ m, ∀ j ≤ N,
          ‖taylorCoeff (hTrunc α f r X) j‖ ≤ C_H * (Real.log Q) ^ (2 * k + (j : ℝ)) := by
        intro r hr j hj
        rw [taylorCoeff_def, norm_div, Complex.norm_natCast]
        have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        exact (div_le_self (norm_nonneg _) hfac1).trans
          ((hH_ball r hr).2 1 (Metric.mem_closedBall_self hδ_pos.le) j (by omega))
      have hZ_tc : ∀ r ≤ m, ∀ j ≤ N, ‖taylorCoeff (zetaFactor (K : ℂ) r) j‖ ≤ C_zK := by
        intro r hr j hj
        rw [taylorCoeff_def, norm_div, Complex.norm_natCast]
        have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        exact (div_le_self (norm_nonneg _) hfac1).trans
          (((hCzr r hK_norm).2 1 (Metric.mem_closedBall_self (hρz_pos r).le) j (by omega)).trans
            (hCzK_ge r hr))
      have hdesc := koukoulopoulos_large_x_descent (A₀ := A₀) hk hε hCH_pos hCzK_pos hCΓ_pos
        hCdiff_pos hCm1_pos hCm2_pos hK h3k_le hN_ge hE0 hE_step hD_step hE_mono hN_eps hN_EK
        (le_max_right _ _) hQ hf hα hX_exp8 hx hrad_cond hΓ_α hΓ_K
        (fun r hr ↦ (hH_ball r hr).1 1 (Metric.mem_closedBall_self hδ_pos.le))
        hH_tc
        (fun r hr ↦ (hCzr r hK_norm).1 1 (Metric.mem_closedBall_self (hρz_pos r).le))
        hZ_tc
        (fun j hj ↦ by rw [taylorCoeff_def]; exact hdiff_raw j hj)
        hlev_f hlev_τ
      refine hdesc.trans ?_
      have hCle : C_large ≤ C_err := by dsimp only [C_err]; linarith [le_max_left C_large C_small]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hx_pos.le) hW_pos.le)
        (Real.rpow_nonneg hlogx_pos.le _)
    · -- Case 2: Compact small-`x` range `exp((log Q)^(1 + ε)) ≤ x < X₀`
      have hlogx_lo : l_min ≤ Real.log x := by
        have h1 : Real.log 2 ≤ Real.log Q := (Real.log_lt_log zero_lt_two hQ).le
        have h2 : l_min ≤ (Real.log Q) ^ (1 + ε) :=
          Real.rpow_le_rpow hlog2.le h1 (by linarith)
        have h3 : (Real.log Q) ^ (1 + ε) ≤ Real.log x := by
          rw [← Real.log_exp ((Real.log Q) ^ (1 + ε))]
          exact Real.log_le_log (Real.exp_pos _) hx
        exact h2.trans h3
      have hlogx_hi : Real.log x ≤ Real.log X₀ := Real.log_le_log hx_pos hx_small.le
      have hpow_Mlog : ∀ p : ℝ, -(k + (J : ℝ) + 2) ≤ p → p ≤ k + (J : ℝ) + 2 →
          (Real.log x) ^ p ≤ M_log := by
        intro p hp_lo hp_hi
        rcases le_total (Real.log x) 1 with h1 | h1
        · calc (Real.log x) ^ p
            _ ≤ (Real.log x) ^ (-(k + (J : ℝ) + 2)) :=
                Real.rpow_le_rpow_of_exponent_ge hlogx_pos h1 hp_lo
            _ ≤ l_min ^ (-(k + (J : ℝ) + 2)) :=
                Real.rpow_le_rpow_of_nonpos hlmin_pos hlogx_lo
                  (by linarith [Nat.cast_nonneg (α := ℝ) J])
            _ ≤ M_log := le_max_left _ _
        · calc (Real.log x) ^ p
            _ ≤ (Real.log x) ^ (k + (J : ℝ) + 2) :=
                Real.rpow_le_rpow_of_exponent_le h1 hp_hi
            _ ≤ (Real.log X₀) ^ (k + (J : ℝ) + 2) :=
                Real.rpow_le_rpow hlogx_pos.le hlogx_hi (by positivity)
            _ ≤ M_log := le_max_right _ _
      have hsum_f_bd : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
          K_div * (1 + Real.log X₀) ^ k * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) * x *
            (Real.log Q) ^ (2 * k + (J : ℝ)) := by
        have h1Q := one_le_inv_log2_mul_log_Q (J := J) hk hQ
        have hdiv := hKdiv x hx_gt1.le
        have hlog1 : (1 + Real.log x) ^ k ≤ (1 + Real.log X₀) ^ k :=
          Real.rpow_le_rpow (by linarith) (by linarith) hk.le
        calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.divisorPow k n :=
              Finset.sum_le_sum fun n _ ↦ hf n
          _ ≤ K_div * x * (1 + Real.log x) ^ k := hdiv
          _ ≤ K_div * x * (1 + Real.log X₀) ^ k :=
              mul_le_mul_of_nonneg_left hlog1 (by positivity)
          _ = K_div * (1 + Real.log X₀) ^ k * 1 * x := by ring
          _ ≤ K_div * (1 + Real.log X₀) ^ k *
                ((1 / Real.log 2) ^ (2 * k + (J : ℝ)) * (Real.log Q) ^ (2 * k + (J : ℝ))) * x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1Q (by positivity)) hx_pos.le
          _ = K_div * (1 + Real.log X₀) ^ k * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) * x *
                (Real.log Q) ^ (2 * k + (J : ℝ)) := by ring
      have hmain_bd : ‖(x : ℂ) * ∑ j ∈ Finset.range J,
            c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))‖ ≤
          (J : ℝ) * C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ * x *
            (Real.log Q) ^ (2 * k + (J : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
        have hsum_le : ‖∑ j ∈ Finset.range J,
              c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))‖ ≤
            (J : ℝ) * C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ *
              (Real.log Q) ^ (2 * k + (J : ℝ)) := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ j ∈ Finset.range J,
                ‖c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))‖
            _ ≤ ∑ _j ∈ Finset.range J,
                  (C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ *
                    (Real.log Q) ^ (2 * k + (J : ℝ))) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj_lt : j < J := Finset.mem_range.mp hj
                rw [div_eq_mul_inv, norm_mul, norm_mul,
                  Complex.norm_cpow_eq_rpow_re_of_pos hlogx_pos]
                have hre : (α - (j : ℂ) - 1).re = α.re - (j : ℝ) - 1 := by simp
                rw [hre]
                have hα_re_bd := abs_le.mp ((Complex.abs_re_le_norm α).trans hα)
                have hM := hpow_Mlog (α.re - (j : ℝ) - 1)
                  (by have : (j : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hj_lt.le; linarith)
                  (by linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) J])
                have hQup := rpow_log_Q_mono_up (k := k) hQ hj_lt.le
                have hL2_ge1 : (1 : ℝ) ≤ 1 / Real.log 2 := by
                  rw [one_le_div (Real.log_pos one_lt_two)]
                  have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                  exact ((Real.log_lt_log zero_lt_two this).trans_eq (Real.log_exp 1)).le
                rw [← one_div, max_eq_right hL2_ge1] at hQup
                have hcj := (hc_bd j (by omega : j ≤ N)).trans
                  (mul_le_mul_of_nonneg_left hQup hCcoeff_pos.le)
                have hG := hΓ_α j (by omega)
                calc ‖c j‖ * (Real.log x) ^ (α.re - (j : ℝ) - 1) *
                      ‖(Complex.Gamma (α - (j : ℂ)))⁻¹‖
                  _ ≤ (C_coeff * ((1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)))) *
                        M_log * C_Γ :=
                      mul_le_mul (mul_le_mul hcj hM (Real.rpow_nonneg hlogx_pos.le _)
                        (by positivity)) hG (norm_nonneg _) (by positivity)
                  _ = C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ *
                        (Real.log Q) ^ (2 * k + (J : ℝ)) := by ring
            _ = (J : ℝ) * C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ *
                  (Real.log Q) ^ (2 * k + (J : ℝ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        calc x * ‖∑ j ∈ Finset.range J, _‖
          _ ≤ x * ((J : ℝ) * C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ *
                (Real.log Q) ^ (2 * k + (J : ℝ))) := mul_le_mul_of_nonneg_left hsum_le hx_pos.le
          _ = (J : ℝ) * C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ * x *
                (Real.log Q) ^ (2 * k + (J : ℝ)) := by ring
      have hα_re_bd := abs_le.mp ((Complex.abs_re_le_norm α).trans hα)
      have hM_den : (Real.log x) ^ ((J : ℝ) + 1 - α.re) ≤ M_log :=
        hpow_Mlog ((J : ℝ) + 1 - α.re)
          (by linarith [Nat.cast_nonneg (α := ℝ) J]) (by linarith)
      have h1_le_M : (1 : ℝ) ≤ M_log / (Real.log x) ^ ((J : ℝ) + 1 - α.re) :=
        (one_le_div (Real.rpow_pos_of_pos hlogx_pos _)).mpr hM_den
      have hCle : C_small ≤ C_err := by dsimp only [C_err]; linarith [le_max_right C_large C_small]
      calc ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
              (x : ℂ) * ∑ j ∈ Finset.range J,
                c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))‖
        _ ≤ ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ +
              ‖(x : ℂ) * ∑ j ∈ Finset.range J,
                c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))‖ :=
            norm_sub_le _ _
        _ ≤ (K_div * (1 + Real.log X₀) ^ k * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) +
              (J : ℝ) * C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ) *
              x * (Real.log Q) ^ (2 * k + (J : ℝ)) * 1 := by linarith [hsum_f_bd, hmain_bd]
        _ ≤ (K_div * (1 + Real.log X₀) ^ k * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) +
              (J : ℝ) * C_coeff * (1 / Real.log 2) ^ J * M_log * C_Γ) *
              x * (Real.log Q) ^ (2 * k + (J : ℝ)) *
              (M_log / (Real.log x) ^ ((J : ℝ) + 1 - α.re)) :=
            mul_le_mul_of_nonneg_left h1_le_M (by positivity)
        _ = C_small * x * (Real.log Q) ^ (2 * k + (J : ℝ)) /
              (Real.log x) ^ ((J : ℝ) + 1 - α.re) := by dsimp only [C_small]; ring
        _ ≤ C_err * x * (Real.log Q) ^ (2 * k + (J : ℝ)) /
              (Real.log x) ^ ((J : ℝ) + 1 - α.re) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hx_pos.le) hW_pos.le)
              (Real.rpow_nonneg hlogx_pos.le _)

end PaperLib
