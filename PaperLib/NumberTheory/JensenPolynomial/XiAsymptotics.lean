module

public import PaperLib.Analysis.SpecialFunctions.StirlingAppell
public import PaperLib.NumberTheory.JensenPolynomial.XiMoments
public import PaperLib.NumberTheory.JensenPolynomial.XiSaddleSmooth

/-!
# Saddle-Point and Stirling Asymptotics for Riemann Xi Moments

This module combines the exact integral representation of the Riemann $\xi$-Taylor coefficients
`riemannXiGamma`, the all-orders saddle-point expansion of `riemannThetaMoment`, the smooth
derivative calculus of `XiSaddleSmooth`, and the shifted Appell--Stirling expansion of $\log \Gamma$
to establish:

* Exact Gamma--saddle factorization `riemannXiGamma_eq_comb_mul_prefactor` and all-orders
  saddle-ratio truncation `isBigO_xiSaddleRatioComb_sub_xiCombSmooth`.
* Two-term saddle-point and Stirling approximations `riemannXiGammaHat` and `riemannXiStirlingExpr`
  for `riemannXiGamma` with $O\bigl((L(2n - 2) + 1)^2 / n^2\bigr)$ and $O(n^{-(2 - \varepsilon)})$
  relative error.
* Sign and asymptotic properties of the normalization parameters `riemannXiDeltaSq`,
  `riemannXiDelta`, and `riemannXiShiftA`, including `riemannXiDeltaSq 6 < 0` and
  `0 < riemannXiDelta n` for all $n \ge 7$.

## Main Definitions

* `riemannThetaMomentHat`: two-term saddle-point approximation to `riemannThetaMoment`.
* `riemannXiGammaHat`: two-term saddle-point approximation to `riemannXiGamma`.
* `riemannXiStirlingExpr`: explicit Stirling--saddle approximation to `riemannXiGamma`.
* `riemannXiDeltaSq`, `riemannXiDelta`, `riemannXiShiftA`: renormalization parameters for the
  Jensen polynomials of `riemannXiGamma`.

## Main Results

* `isBigO_riemannXiGamma_div_hat`, `isBigO_riemannXiGamma_div_hat_rpow`: relative error of
  `riemannXiGammaHat`.
* `isBigO_riemannXiGamma_div_stirling`, `isBigO_riemannXiGamma_div_stirling_rpow`: relative error
  of `riemannXiStirlingExpr`.
* `riemannXiDeltaSq_six_lt_zero`, `riemannXiDeltaSq_pos`, `riemannXiDelta_pos`: exact sign
  transition of `riemannXiDeltaSq` between $n = 6$ and $n \ge 7$.
* `tendsto_two_mul_mul_riemannXiDelta_sq`, `tendsto_riemannXiDelta_zero`: asymptotic scale of
  `riemannXiDelta`.
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped Polynomial

/-! ### 1. Exact Saddle-Series Factorization of `riemannXiGamma` -/

/-- Two-term saddle-point approximation to `riemannThetaMoment`:
$\widehat{F}(x) = \mathrm{riemannThetaPrefactor}(x)\,\bigl(1 + b_1(L(x)) / x\bigr)$. -/
noncomputable def riemannThetaMomentHat (x : ℝ) : ℝ :=
  riemannThetaPrefactor x * (1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x)

/-- Definitional formula for `riemannThetaMomentHat`. -/
theorem riemannThetaMomentHat_def (x : ℝ) :
    riemannThetaMomentHat x =
      riemannThetaPrefactor x * (1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x) :=
  rfl

/-- Two-term saddle-point approximation to `riemannXiGamma`:
$\widehat{\gamma}(n) = \frac{n!}{(2n)!}\,2^{6 - 2n}\,\binom{2n}{2}\,\widehat{F}(2n - 2)$. -/
noncomputable def riemannXiGammaHat (n : ℕ) : ℝ :=
  ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) * (2 : ℝ) ^ (6 - (2 * n : ℤ)) *
    ((2 * n).choose 2 : ℝ) * riemannThetaMomentHat ((2 * n - 2 : ℕ) : ℝ)

/-- Definitional formula for `riemannXiGammaHat`. -/
theorem riemannXiGammaHat_def (n : ℕ) :
    riemannXiGammaHat n =
      ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) * (2 : ℝ) ^ (6 - (2 * n : ℤ)) *
        ((2 * n).choose 2 : ℝ) * riemannThetaMomentHat ((2 * n - 2 : ℕ) : ℝ) :=
  rfl

/-- At `n = 0`, `riemannXiGammaHat 0 = 0` since `Nat.choose 0 2 = 0`. -/
@[simp]
theorem riemannXiGammaHat_zero : riemannXiGammaHat 0 = 0 := by
  rw [riemannXiGammaHat_def]
  simp

/-- Explicit Stirling--saddle approximation to `riemannXiGamma` at $\tilde{n} = 2n - 2$. -/
noncomputable def riemannXiStirlingExpr (n : ℕ) : ℝ :=
  let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  let L : ℝ := riemannThetaSaddleL tn
  let K : ℝ := riemannThetaSaddleK tn
  (Real.exp ((n : ℝ) - 2) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * (1 + 1 / (12 * (n : ℝ))) * L ^ tn) /
    ((2 : ℝ) ^ (tn - 3) * tn ^ (tn + 1 / 2) * (1 + 1 / (12 * tn))) *
    Real.sqrt (2 * Real.pi / K) * Real.exp (L / 4 - tn / L + 3 / 4) *
    (1 + riemannThetaAsympCoeff 1 L / tn)

/-- Definitional formula for `riemannXiStirlingExpr`. -/
theorem riemannXiStirlingExpr_def (n : ℕ) :
    riemannXiStirlingExpr n =
      let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
      let L : ℝ := riemannThetaSaddleL tn
      let K : ℝ := riemannThetaSaddleK tn
      (Real.exp ((n : ℝ) - 2) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * (1 + 1 / (12 * (n : ℝ))) *
          L ^ tn) /
        ((2 : ℝ) ^ (tn - 3) * tn ^ (tn + 1 / 2) * (1 + 1 / (12 * tn))) *
        Real.sqrt (2 * Real.pi / K) * Real.exp (L / 4 - tn / L + 3 / 4) *
        (1 + riemannThetaAsympCoeff 1 L / tn) :=
  rfl

private lemma choose_two_two_mul_eq {m : ℕ} (hm : 2 ≤ m) :
    32 * ((2 * m).choose 2 : ℝ) =
      16 * (((2 * m - 2 : ℕ) : ℝ) + 1) * (((2 * m - 2 : ℕ) : ℝ) + 2) := by
  have hch : (2 * m).choose 2 = m * (2 * m - 1) := by
    rw [Nat.choose_two_right]
    have h1 : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega)]
  have htn : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hch, Nat.cast_mul, hm1, htn]
  ring

private lemma factorial_comb_prefactor_eq {m : ℕ} (hm : 2 ≤ m) :
    ((m.factorial : ℝ) / ((2 * m).factorial : ℝ)) *
        (32 * ((2 * m).choose 2 : ℝ) / (2 : ℝ) ^ (2 * m - 1)) =
      (Real.Gamma ((m : ℝ) + 1)) /
        (Real.Gamma (((2 * m - 2 : ℕ) : ℝ) + 1) *
          (2 : ℝ) ^ (((2 * m - 2 : ℕ) : ℝ) - 3)) := by
  have hfac2 : (2 * m).factorial = (2 * m) * ((2 * m - 1) * (2 * m - 2).factorial) := by
    conv_lhs => rw [show 2 * m = (2 * m - 2) + 2 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ]
    have h1 : 2 * m - 2 + 1 + 1 = 2 * m := by omega
    have h2 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    rw [h1, h2]
  have hch : 32 * ((2 * m).choose 2 : ℝ) = 16 * (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) := by
    rw [choose_two_two_mul_eq hm, Nat.cast_sub (by omega)]
    push_cast; ring
  have hm1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hpow2 : (2 : ℝ) ^ (2 * m - 1) = 16 * (2 : ℝ) ^ (((2 * m - 2 : ℕ) : ℝ) - 3) := by
    have hexp : ((2 * m - 1 : ℕ) : ℝ) = 4 + (((2 * m - 2 : ℕ) : ℝ) - 3) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [← Real.rpow_natCast (2 : ℝ) (2 * m - 1), hexp, Real.rpow_add two_pos]
    norm_num
  rw [Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, hfac2, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, hm1, hch, hpow2]
  have h2m_ne : (2 : ℝ) * (m : ℝ) ≠ 0 := by positivity
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m1_ne : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have h2m1_ne' : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  have hfac_ne : (((2 * m - 2).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrpow_ne : (2 : ℝ) ^ (((2 * m - 2 : ℕ) : ℝ) - 3) ≠ 0 :=
    (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp [h2m_ne, h2m1_ne, h2m1_ne', hfac_ne, hrpow_ne]
  ring

/-- Exact factorization of `riemannXiGamma m` ($m \ge 2$) into the Gamma--power combinatorial
factor, `riemannThetaPrefactor (2m - 2)`, and the exact saddle-ratio combination. -/
theorem riemannXiGamma_eq_comb_mul_prefactor {m : ℕ} (hm : 2 ≤ m) :
    let x : ℝ := ((2 * m - 2 : ℕ) : ℝ)
    riemannXiGamma m =
      (Real.Gamma ((m : ℝ) + 1) /
          (Real.Gamma (x + 1) * (2 : ℝ) ^ (x - 3))) *
        riemannThetaPrefactor x *
        (riemannThetaMoment x / riemannThetaPrefactor x -
          xiPrefactorRatioTwo x *
            (riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2))) := by
  intro x
  have hx_pos : 0 < x := by
    dsimp [x]; exact Nat.cast_pos.mpr (by omega)
  have hx2_eq : ((2 * m : ℕ) : ℝ) = x + 2 := by
    dsimp [x]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [riemannXiGamma_eq_riemannThetaMoment (by omega), hx2_eq]
  have hpre_ne : riemannThetaPrefactor x ≠ 0 := (riemannThetaPrefactor_pos hx_pos).ne'
  have hpre2_ne : riemannThetaPrefactor (x + 2) ≠ 0 :=
    (riemannThetaPrefactor_pos (by linarith)).ne'
  have hcomb := factorial_comb_prefactor_eq hm
  have hch := choose_two_two_mul_eq hm
  dsimp only [x] at hpre_ne hpre2_ne ⊢
  rw [xiPrefactorRatioTwo_def]
  set A : ℝ := (m.factorial : ℝ) / ((2 * m).factorial : ℝ)
  set C32 : ℝ := 32 * ((2 * m).choose 2 : ℝ)
  set P2 : ℝ := (2 : ℝ) ^ (2 * m - 1)
  have hC32 : C32 = 16 * (((2 * m - 2 : ℕ) : ℝ) + 1) * (((2 * m - 2 : ℕ) : ℝ) + 2) := hch
  have hC32_ne : C32 ≠ 0 := by rw [hC32]; positivity
  have hP2_ne : P2 ≠ 0 := by positivity
  calc
    A * ((C32 * riemannThetaMoment ((2 * m - 2 : ℕ) : ℝ) -
        riemannThetaMoment (((2 * m - 2 : ℕ) : ℝ) + 2)) / P2)
      = (A * (C32 / P2)) * riemannThetaPrefactor ((2 * m - 2 : ℕ) : ℝ) *
          (riemannThetaMoment ((2 * m - 2 : ℕ) : ℝ) /
              riemannThetaPrefactor ((2 * m - 2 : ℕ) : ℝ) -
            (riemannThetaPrefactor (((2 * m - 2 : ℕ) : ℝ) + 2) /
                (C32 * riemannThetaPrefactor ((2 * m - 2 : ℕ) : ℝ))) *
              (riemannThetaMoment (((2 * m - 2 : ℕ) : ℝ) + 2) /
                riemannThetaPrefactor (((2 * m - 2 : ℕ) : ℝ) + 2))) := by
          field_simp [hP2_ne, hC32_ne, hpre_ne, hpre2_ne]
    _ = _ := by rw [hcomb, ← hC32]

/-- All-orders asymptotic approximation of the saddle-ratio combination by `xiCombSmooth M`. -/
theorem isBigO_xiSaddleRatioComb_sub_xiCombSmooth (M : ℕ) :
    (fun x : ℝ ↦
      (riemannThetaMoment x / riemannThetaPrefactor x -
        xiPrefactorRatioTwo x *
          (riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2))) -
        xiCombSmooth M x) =O[atTop]
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)) := by
  have hmain := isBigO_riemannThetaMoment_asymp M
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hmain
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hC₁
  obtain ⟨X_L, hX_L⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C₁| + |C₁| * Real.exp 2 * (2 : ℝ) ^ (M + 3), ?_⟩
  filter_upwards [eventually_ge_atTop (max (max X₁ X_L) 16)] with x hx
  have hx1 : X₁ ≤ x := (le_max_left X₁ X_L).trans ((le_max_left _ 16).trans hx)
  have hxL : X_L ≤ x := (le_max_right X₁ X_L).trans ((le_max_left _ 16).trans hx)
  have hx16 : 16 ≤ x := (le_max_right _ 16).trans hx
  have hx_pos : 0 < x := by linarith
  have hL4 : 4 ≤ riemannThetaSaddleL x := hX_L x hxL
  have hL_pos : 0 < riemannThetaSaddleL x := by linarith
  have hb1 := hX₁ x hx1
  have hb2 := hX₁ (x + 2) (by linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb1
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (by have := riemannThetaSaddleL_pos (by linarith : 0 < x + 2); positivity)]
      at hb2
  have hC₁_le : C₁ ≤ |C₁| := le_abs_self C₁
  have hb1' : |riemannThetaMoment x / riemannThetaPrefactor x - xiThetaSeriesTrunc M x| ≤
      |C₁| * ((riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)) := by
    rw [xiThetaSeriesTrunc_def]
    exact hb1.trans (mul_le_mul_of_nonneg_right hC₁_le (by positivity))
  have hL2_le : riemannThetaSaddleL (x + 2) + 1 ≤ 2 * (riemannThetaSaddleL x + 1) := by
    have := riemannThetaSaddleL_lt_add_one_of_le_two_mul hx_pos (by linarith : 0 < x + 2)
      (by linarith)
    linarith
  have hL2_pos : 0 < riemannThetaSaddleL (x + 2) := riemannThetaSaddleL_pos (by linarith)
  have hrat_le : |xiPrefactorRatioTwo x| ≤
      Real.exp 2 * (2 : ℝ) ^ 2 * (riemannThetaSaddleL x + 1) ^ 2 / x ^ 2 := by
    rw [xiPrefactorRatioTwo_def, abs_of_pos (div_pos (riemannThetaPrefactor_pos (by linarith))
      (by have := riemannThetaPrefactor_pos hx_pos; positivity))]
    have hpre := riemannThetaPrefactor_add_two_div_le hx16 hL4
    have hden : x ^ 2 ≤ 16 * (x + 1) * (x + 2) := by nlinarith
    have hnum_le : riemannThetaPrefactor (x + 2) / riemannThetaPrefactor x ≤
        Real.exp 2 * (2 : ℝ) ^ 2 * (riemannThetaSaddleL x + 1) ^ 2 := by
      refine hpre.trans ?_
      have h2 : riemannThetaSaddleL (x + 2) ≤ 2 * (riemannThetaSaddleL x + 1) := by linarith
      calc
        Real.exp 2 * (riemannThetaSaddleL (x + 2)) ^ 2
          ≤ Real.exp 2 * (2 * (riemannThetaSaddleL x + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL2_pos.le h2 2) (Real.exp_pos 2).le
        _ = Real.exp 2 * (2 : ℝ) ^ 2 * (riemannThetaSaddleL x + 1) ^ 2 := by ring
    calc
      riemannThetaPrefactor (x + 2) / (16 * (x + 1) * (x + 2) * riemannThetaPrefactor x)
        = (riemannThetaPrefactor (x + 2) / riemannThetaPrefactor x) /
            (16 * (x + 1) * (x + 2)) := by
            rw [div_div, mul_comm (riemannThetaPrefactor x)]
      _ ≤ (Real.exp 2 * (2 : ℝ) ^ 2 * (riemannThetaSaddleL x + 1) ^ 2) / x ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden
  have hrat_le1 : |xiPrefactorRatioTwo x| ≤ Real.exp 2 := by
    refine hrat_le.trans ?_
    have hln : 2 * (riemannThetaSaddleL x + 1) ≤ x := by
      have hspec := riemannThetaSaddleL_spec hx_pos
      have hexp := Real.add_one_le_exp (riemannThetaSaddleL x)
      have hpe : 3 * (riemannThetaSaddleL x + 1) ≤
          Real.pi * Real.exp (riemannThetaSaddleL x) :=
        mul_le_mul Real.pi_gt_three.le hexp (by linarith) Real.pi_pos.le
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc
      Real.exp 2 * (2 : ℝ) ^ 2 * (riemannThetaSaddleL x + 1) ^ 2
        = Real.exp 2 * (2 * (riemannThetaSaddleL x + 1)) ^ 2 := by ring
      _ ≤ Real.exp 2 * x ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hln 2) (Real.exp_pos 2).le
  have hb2' : |riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2) -
        xiThetaSeriesTrunc M (x + 2)| ≤
      |C₁| * (2 : ℝ) ^ (M + 3) * ((riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)) := by
    rw [xiThetaSeriesTrunc_def]
    have hpowL : (riemannThetaSaddleL (x + 2) + 1) ^ (M + 1) ≤
        (2 : ℝ) ^ (M + 1) * (riemannThetaSaddleL x + 1) ^ (M + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hL2_le (M + 1)
    have hpowx : x ^ (M + 1) ≤ (x + 2) ^ (M + 1) :=
      pow_le_pow_left₀ hx_pos.le (by linarith) (M + 1)
    have hstep := hb2.trans (mul_le_mul_of_nonneg_right hC₁_le (by positivity))
    refine hstep.trans ?_
    calc
      |C₁| * ((riemannThetaSaddleL (x + 2) + 1) ^ (M + 1) / (x + 2) ^ (M + 1))
        ≤ |C₁| * (((2 : ℝ) ^ (M + 1) * (riemannThetaSaddleL x + 1) ^ (M + 1)) / x ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hpowL (by positivity) hpowx)
            (abs_nonneg C₁)
      _ = (2 : ℝ) ^ (M + 1) * (|C₁| * ((riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1))) := by
          ring
      _ ≤ |C₁| * (2 : ℝ) ^ (M + 3) * ((riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)) := by
          have h2le : (2 : ℝ) ^ (M + 1) ≤ (2 : ℝ) ^ (M + 3) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact (mul_le_mul_of_nonneg_right h2le (by positivity)).trans_eq (by ring)
  rw [xiCombSmooth_def, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    show (riemannThetaMoment x / riemannThetaPrefactor x -
        xiPrefactorRatioTwo x * (riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2))) -
      (xiThetaSeriesTrunc M x - xiPrefactorRatioTwo x * xiThetaSeriesTrunc M (x + 2)) =
      (riemannThetaMoment x / riemannThetaPrefactor x - xiThetaSeriesTrunc M x) -
      xiPrefactorRatioTwo x *
        (riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2) -
          xiThetaSeriesTrunc M (x + 2)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hmul : |xiPrefactorRatioTwo x| *
        |riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2) -
          xiThetaSeriesTrunc M (x + 2)| ≤
      Real.exp 2 *
        (|C₁| * (2 : ℝ) ^ (M + 3) *
          ((riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1))) :=
    mul_le_mul hrat_le1 hb2' (abs_nonneg _) (Real.exp_pos 2).le
  linarith

/-! ### 2. Two-Term Saddle and Stirling Approximations -/

/-- Polylogarithmic-to-power asymptotic bound `(L(2n - 2) + 1)^A / n^k = O(n^{-(k - ε)})`. -/
theorem polylog_two_mul_sub_two_div_pow_isBigO (A k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A / (n : ℝ) ^ k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k : ℝ) - ε))) := by
  have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / (2 * (max A 1 : ℝ)) by positivity)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(4 : ℝ) ^ max A 1, ?_⟩
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, hcast.eventually (hlog.bound one_pos)] with n hn4 hln
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  set B : ℕ := max A 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have htn_ge4 : (4 : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 4 ≤ 2 * n - 2 by omega)
  have htn_le : ((2 * n - 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hL_pos : 0 < riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) :=
    riemannThetaSaddleL_pos (by linarith)
  have hL_lt : riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) < Real.log (2 * (n : ℝ)) :=
    (riemannThetaSaddleL_lt_log htn_ge4).trans_le
      (Real.log_le_log (by linarith) htn_le)
  have hlog2 : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul two_ne_zero hn_pos.ne']
    have : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast (show 2 ≤ n by omega))
    linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hn1), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hln
  have hLB : riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1 ≤
      4 * (n : ℝ) ^ (ε / (2 * (B : ℝ))) := by
    have h1 := Real.one_le_rpow hn1 (show (0 : ℝ) ≤ ε / (2 * (B : ℝ)) by positivity)
    have hBeq : (B : ℝ) = max (A : ℝ) 1 := by dsimp [B]; push_cast; rfl
    rw [hBeq] at h1 ⊢
    linarith
  have hpowA : (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A ≤
      (4 : ℝ) ^ B * (n : ℝ) ^ (ε / 2) := by
    have h1 : (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A ≤
        (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ B :=
      pow_le_pow_right₀ (by linarith) (le_max_left A 1)
    have h2 : (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ B ≤
        (4 * (n : ℝ) ^ (ε / (2 * (B : ℝ)))) ^ B :=
      pow_le_pow_left₀ (by linarith) hLB B
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
    calc
      (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A
        ≤ (4 * (n : ℝ) ^ (ε / (2 * (B : ℝ)))) ^ B := h1.trans h2
      _ = (4 : ℝ) ^ B * (n : ℝ) ^ (ε / 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
            show ε / (2 * (B : ℝ)) * (B : ℝ) = ε / 2 by field_simp [hB_ne]]
  have heps : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  calc
    (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A / (n : ℝ) ^ k
      ≤ ((4 : ℝ) ^ B * (n : ℝ) ^ ε) / (n : ℝ) ^ k :=
        div_le_div_of_nonneg_right
          (hpowA.trans (mul_le_mul_of_nonneg_left heps (by positivity))) (by positivity)
    _ = (4 : ℝ) ^ B * (n : ℝ) ^ (-((k : ℝ) - ε)) := by
        rw [mul_div_assoc, ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_sub hn_pos,
          show ε - (k : ℝ) = -((k : ℝ) - ε) by ring]

/-- Two-term saddle-point asymptotic for `riemannXiGamma`:
$\gamma(n) / \widehat{\gamma}(n) - 1 = O\bigl((L(2n - 2) + 1)^2 / n^2\bigr)$. -/
theorem isBigO_riemannXiGamma_div_hat :
    (fun n : ℕ ↦ riemannXiGamma n / riemannXiGammaHat n - 1) =O[atTop]
      (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
  have hrem := isBigO_xiSaddleRatioComb_sub_xiCombSmooth 1
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hrem
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hC₁
  obtain ⟨X_L, hX_L⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
  obtain ⟨C_b, hC_b, hb_bd⟩ := exists_abs_riemannThetaAsympCoeff_le 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C₁| + Real.exp 2 * 4 * (1 + C_b), ?_⟩
  have hcast : Tendsto (fun n : ℕ ↦ ((2 * n - 2 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil B + 2)] with n hn
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : ((Nat.ceil B : ℕ) : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  filter_upwards [eventually_ge_atTop 10,
    hcast.eventually (eventually_ge_atTop (max X₁ X_L))] with n hn10 htn_ge
  set x : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  have hx_ge18 : (18 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega)
  have hx_ge_n : (n : ℝ) ≤ x := by
    dsimp [x]; rw [Nat.cast_sub (by omega)]; push_cast
    linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]
  have hx_pos : 0 < x := by linarith
  have hL4 : 4 ≤ riemannThetaSaddleL x := hX_L x ((le_max_right X₁ X_L).trans htn_ge)
  have hL_pos : 0 < riemannThetaSaddleL x := by linarith
  have hb1_nn : 0 ≤ riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) := by
    rw [riemannThetaAsympCoeff_one]; positivity
  have hhat_eq : riemannXiGammaHat n =
      (Real.Gamma ((n : ℝ) + 1) / (Real.Gamma (x + 1) * (2 : ℝ) ^ (x - 3))) *
        riemannThetaPrefactor x * (1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x) := by
    rw [riemannXiGammaHat_def, riemannThetaMomentHat_def]
    have hcomb := factorial_comb_prefactor_eq (show 2 ≤ n by omega)
    have hpow : (2 : ℝ) ^ (6 - (2 * n : ℤ)) * ((2 * n).choose 2 : ℝ) =
        32 * ((2 * n).choose 2 : ℝ) / (2 : ℝ) ^ (2 * n - 1) := by
      rw [show (6 - (2 * n : ℤ)) = 5 - ((2 * n - 1 : ℕ) : ℤ) by omega,
        zpow_sub₀ two_ne_zero, zpow_natCast]
      norm_num; ring
    calc
      ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) * (2 : ℝ) ^ (6 - (2 * n : ℤ)) *
          ((2 * n).choose 2 : ℝ) *
          (riemannThetaPrefactor x * (1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x))
        = (((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
            (32 * ((2 * n).choose 2 : ℝ) / (2 : ℝ) ^ (2 * n - 1))) *
            riemannThetaPrefactor x *
            (1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x) := by
            rw [← hpow]; ring
      _ = _ := by rw [hcomb]
  have hpref_pos : 0 < (Real.Gamma ((n : ℝ) + 1) / (Real.Gamma (x + 1) * (2 : ℝ) ^ (x - 3))) *
      riemannThetaPrefactor x :=
    mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos two_pos _)))
      (riemannThetaPrefactor_pos hx_pos)
  have h1b_ge1 : 1 ≤ 1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x := by
    linarith [div_nonneg hb1_nn hx_pos.le]
  rw [riemannXiGamma_eq_comb_mul_prefactor (by omega), hhat_eq,
    mul_div_mul_left _ _ hpref_pos.ne']
  have hxi1 : xiThetaSeriesTrunc 1 x =
      1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x := by
    rw [xiThetaSeriesTrunc_def, Finset.sum_range_succ, Finset.sum_range_one,
      riemannThetaAsympCoeff_zero, pow_zero, div_one, pow_one]
  set S_ex : ℝ := riemannThetaMoment x / riemannThetaPrefactor x -
    xiPrefactorRatioTwo x * (riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2))
  have hnum_split : S_ex / (1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x) - 1 =
      ((S_ex - xiCombSmooth 1 x) - xiPrefactorRatioTwo x * xiThetaSeriesTrunc 1 (x + 2)) /
        (1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x) := by
    rw [xiCombSmooth_def, hxi1, div_sub_one (by positivity)]; ring
  rw [hnum_split, Real.norm_eq_abs, abs_div,
    abs_of_pos (by linarith : 0 < 1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x),
    Real.norm_of_nonneg (by positivity)]
  have hdiv_le : |S_ex - xiCombSmooth 1 x - xiPrefactorRatioTwo x * xiThetaSeriesTrunc 1 (x + 2)| /
        (1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x) ≤
      |S_ex - xiCombSmooth 1 x| + |xiPrefactorRatioTwo x| * |xiThetaSeriesTrunc 1 (x + 2)| := by
    refine (div_le_self (abs_nonneg _) h1b_ge1).trans ?_
    exact (abs_sub _ _).trans (by rw [abs_mul])
  have hb_rem := hX₁ x ((le_max_left X₁ X_L).trans htn_ge)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb_rem
  have hb_rem' : |S_ex - xiCombSmooth 1 x| ≤ |C₁| * ((riemannThetaSaddleL x + 1) ^ 2 / x ^ 2) :=
    hb_rem.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
  have hL2_pos := riemannThetaSaddleL_pos (by linarith : 0 < x + 2)
  have hL2_le : riemannThetaSaddleL (x + 2) ≤ 2 * (riemannThetaSaddleL x + 1) := by
    have := riemannThetaSaddleL_lt_add_one_of_le_two_mul hx_pos
      (by linarith : 0 < x + 2) (by linarith : x + 2 ≤ 2 * x)
    linarith
  have hrat_bd : |xiPrefactorRatioTwo x| ≤
      Real.exp 2 * 4 * ((riemannThetaSaddleL x + 1) ^ 2 / x ^ 2) := by
    rw [xiPrefactorRatioTwo_def, abs_of_pos (div_pos (riemannThetaPrefactor_pos (by linarith))
      (by have := riemannThetaPrefactor_pos hx_pos; positivity))]
    have hpre := riemannThetaPrefactor_add_two_div_le (by linarith) hL4
    have hden : x ^ 2 ≤ 16 * (x + 1) * (x + 2) := by nlinarith
    calc
      riemannThetaPrefactor (x + 2) / (16 * (x + 1) * (x + 2) * riemannThetaPrefactor x)
        = (riemannThetaPrefactor (x + 2) / riemannThetaPrefactor x) /
            (16 * (x + 1) * (x + 2)) := by rw [div_div, mul_comm (riemannThetaPrefactor x)]
      _ ≤ (Real.exp 2 * (2 * (riemannThetaSaddleL x + 1)) ^ 2) / x ^ 2 :=
          div_le_div₀ (by positivity)
            (hpre.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL2_pos.le hL2_le 2)
              (Real.exp_pos 2).le))
            (by positivity) hden
      _ = Real.exp 2 * 4 * ((riemannThetaSaddleL x + 1) ^ 2 / x ^ 2) := by ring
  have htr_bd : |xiThetaSeriesTrunc 1 (x + 2)| ≤ 1 + C_b := by
    rw [xiThetaSeriesTrunc_def, Finset.sum_range_succ, Finset.sum_range_one,
      riemannThetaAsympCoeff_zero, pow_zero, div_one, pow_one]
    have hb2 := hb_bd (riemannThetaSaddleL (x + 2)) hL2_pos.le
    rw [pow_one] at hb2
    have hL2_le_x2 : riemannThetaSaddleL (x + 2) + 1 ≤ x + 2 := by
      have hspec2 := riemannThetaSaddleL_spec (by linarith : 0 < x + 2)
      have hexp2 := Real.add_one_le_exp (riemannThetaSaddleL (x + 2))
      have hpe2 : 3 * (riemannThetaSaddleL (x + 2) + 1) ≤
          Real.pi * Real.exp (riemannThetaSaddleL (x + 2)) :=
        mul_le_mul Real.pi_gt_three.le hexp2 (by linarith) Real.pi_pos.le
      nlinarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_div, abs_of_pos (by linarith : 0 < x + 2)]
    have h1 : |riemannThetaAsympCoeff 1 (riemannThetaSaddleL (x + 2))| / (x + 2) ≤
        C_b * ((riemannThetaSaddleL (x + 2) + 1) / (x + 2)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hb2 (by linarith)
    have h2 : (riemannThetaSaddleL (x + 2) + 1) / (x + 2) ≤ 1 :=
      (div_le_one (by linarith)).mpr hL2_le_x2
    nlinarith
  have hx_sq : (riemannThetaSaddleL x + 1) ^ 2 / x ^ 2 ≤
      (riemannThetaSaddleL x + 1) ^ 2 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hx_ge_n 2)
  calc
    |S_ex - xiCombSmooth 1 x - xiPrefactorRatioTwo x * xiThetaSeriesTrunc 1 (x + 2)| /
        (1 + riemannThetaAsympCoeff 1 (riemannThetaSaddleL x) / x)
      ≤ |C₁| * ((riemannThetaSaddleL x + 1) ^ 2 / x ^ 2) +
          (Real.exp 2 * 4 * ((riemannThetaSaddleL x + 1) ^ 2 / x ^ 2)) * (1 + C_b) :=
        hdiv_le.trans
          (add_le_add hb_rem' (mul_le_mul hrat_bd htr_bd (abs_nonneg _) (by positivity)))
    _ = (|C₁| + Real.exp 2 * 4 * (1 + C_b)) * ((riemannThetaSaddleL x + 1) ^ 2 / x ^ 2) := by ring
    _ ≤ (|C₁| + Real.exp 2 * 4 * (1 + C_b)) * ((riemannThetaSaddleL x + 1) ^ 2 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hx_sq (by positivity)

/-- Power-saving corollary $\gamma(n) / \widehat{\gamma}(n) = 1 + O(n^{-(2 - \varepsilon)})$ for
every $\varepsilon > 0$. -/
theorem isBigO_riemannXiGamma_div_hat_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ riemannXiGamma n / riemannXiGammaHat n - 1) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((2 : ℝ) - ε))) :=
  isBigO_riemannXiGamma_div_hat.trans (polylog_two_mul_sub_two_div_pow_isBigO 2 2 hε)

private lemma exists_gamma_succ_div_stirling_one :
    ∃ x₀ C : ℝ, 1 ≤ x₀ ∧ 0 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x →
      |Real.Gamma (x + 1) /
          (Real.sqrt (2 * Real.pi) * x ^ (x + 1 / 2) * Real.exp (-x) * (1 + 1 / (12 * x))) - 1| ≤
        C / x ^ 2 := by
  obtain ⟨w₀, C₀, hw₀, hC₀, hst⟩ :=
    Real.exists_abs_log_Gamma_add_sub_stirlingAppellApprox_le 1 (isCompact_singleton (x := (1 : ℝ)))
  let x₀ : ℝ := max (max w₀ 2) (C₀ + 1)
  refine ⟨x₀, 2 * (C₀ + 1),
    by dsimp [x₀]; linarith [le_max_right w₀ 2, le_max_left (max w₀ 2) (C₀ + 1)],
    by positivity, fun x hx ↦ ?_⟩
  have hxw : w₀ ≤ x := ((le_max_left w₀ 2).trans (le_max_left _ _)).trans hx
  have hx2 : 2 ≤ x := ((le_max_right w₀ 2).trans (le_max_left _ _)).trans hx
  have hxC : C₀ + 1 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hb := (hst x hxw 1 (Set.mem_singleton 1)).2
  have happrox : Real.stirlingAppellApprox 1 x 1 =
      (x + 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 + 1 / (12 * x) := by
    rw [Real.stirlingAppellApprox_def, Finset.Icc_self, Finset.sum_singleton, bernoulliFun_two]
    ring
  rw [happrox] at hb
  have h12 : |1 / (12 * x)| ≤ 1 / 2 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; linarith
  have hln12 := Real.abs_log_one_add_sub_logTaylorPoly_le 1 h12
  have hlt1 : Real.logTaylorPoly 1 (1 / (12 * x)) = 1 / (12 * x) := by
    rw [Real.logTaylorPoly_def, Finset.Icc_self, Finset.sum_singleton]; ring
  rw [hlt1, abs_of_pos (by positivity : 0 < 1 / (12 * x))] at hln12
  have hln12' : |Real.log (1 + 1 / (12 * x)) - 1 / (12 * x)| ≤ 1 / x ^ 2 := by
    refine hln12.trans ?_
    rw [div_pow, mul_pow, one_pow, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num,
      show 1 + 1 = 2 by rfl]
    have hsq_pos : 0 < x ^ 2 := by positivity
    rw [show 2 * (1 / (12 ^ 2 * x ^ 2)) / 2 = (1 / 144 : ℝ) * (1 / x ^ 2) by ring]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  set S_bin : ℝ := Real.sqrt (2 * Real.pi) * x ^ (x + 1 / 2) * Real.exp (-x) * (1 + 1 / (12 * x))
  have hS_pos : 0 < S_bin := by dsimp [S_bin]; positivity
  have hlog_S : Real.log S_bin =
      (x + 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 +
        Real.log (1 + 1 / (12 * x)) := by
    dsimp [S_bin]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_rpow hx_pos, Real.log_exp]
    ring
  set r : ℝ := Real.log (Real.Gamma (x + 1) / S_bin)
  have hr_eq : r = (Real.log (Real.Gamma (x + 1)) -
        ((x + 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 + 1 / (12 * x))) -
      (Real.log (1 + 1 / (12 * x)) - 1 / (12 * x)) := by
    dsimp [r]
    rw [Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne' hS_pos.ne', hlog_S]; ring
  have hr_bd : |r| ≤ (C₀ + 1) / x ^ 2 := by
    rw [hr_eq]
    exact (abs_sub _ _).trans ((add_le_add hb hln12').trans_eq (by ring))
  have hr1 : |r| ≤ 1 := by
    refine hr_bd.trans ((div_le_one (by positivity)).mpr ?_)
    nlinarith
  have hexp_r : Real.exp r = Real.Gamma (x + 1) / S_bin :=
    Real.exp_log (div_pos (Real.Gamma_pos_of_pos (by positivity)) hS_pos)
  rw [← hexp_r]
  exact (Real.abs_exp_sub_one_le hr1).trans ((mul_le_mul_of_nonneg_left hr_bd zero_le_two).trans_eq
    (by ring))

private lemma isBigO_riemannXiGammaHat_div_stirling :
    (fun n : ℕ ↦ riemannXiGammaHat n / riemannXiStirlingExpr n - 1) =O[atTop]
      (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
  obtain ⟨x₀, C_g, hx₀, hC_g, hgam⟩ := exists_gamma_succ_div_stirling_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * C_g + 4 * C_g, ?_⟩
  filter_upwards [eventually_ge_atTop (Nat.ceil (max x₀ (2 * C_g)) + 4)] with n hn
  have hn_ge : max x₀ (2 * C_g) + 3 ≤ (n : ℝ) := by
    have h1 : max x₀ (2 * C_g) ≤ (Nat.ceil (max x₀ (2 * C_g)) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (max x₀ (2 * C_g)) + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at h2; linarith
  have hnx₀ : x₀ ≤ (n : ℝ) := (le_max_left x₀ (2 * C_g)).trans (by linarith)
  have hnCg : 2 * C_g + 2 ≤ (n : ℝ) := by
    linarith [le_max_right x₀ (2 * C_g)]
  set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  have htn_eq : tn = 2 * (n : ℝ) - 2 := by dsimp [tn]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have htn_ge_n : (n : ℝ) ≤ tn := by linarith
  have htn_pos : 0 < tn := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := riemannThetaSaddleL tn
  set K : ℝ := riemannThetaSaddleK tn
  have hL : 0 < L := riemannThetaSaddleL_pos htn_pos
  have hK : 0 < K := (riemannThetaSaddleK_bounds htn_pos).1
  have hpre_eq : riemannThetaPrefactor tn =
      L ^ tn * Real.sqrt (2 * Real.pi / K) * Real.exp (L / 4 - tn / L + 3 / 4) := by
    rw [riemannThetaPrefactor_def]
    change Real.sqrt (2 * Real.pi) * (L ^ (tn + 1) / Real.sqrt ((1 + L) * tn - 3 / 4 * L ^ 2)) *
        Real.exp (L / 4 - tn / L + 3 / 4) = _
    have hdisc : (1 + L) * tn - 3 / 4 * L ^ 2 = L ^ 2 * K := by
      have hk := riemannThetaSaddleK_eq_div htn_pos
      have hL_ne : riemannThetaSaddleL tn ≠ 0 := hL.ne'
      field_simp [hL_ne] at hk
      dsimp only [L, K]; linarith
    rw [hdisc, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le, Real.rpow_add_one hL.ne' tn,
      Real.sqrt_div (by positivity)]
    have hL_ne : L ≠ 0 := hL.ne'
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    field_simp [hL_ne, hsK]
  set B_fn : ℝ → ℝ := fun y ↦
    Real.sqrt (2 * Real.pi) * y ^ (y + 1 / 2) * Real.exp (-y) * (1 + 1 / (12 * y))
  have hBn_pos : 0 < B_fn (n : ℝ) := by dsimp [B_fn]; positivity
  have hBtn_pos : 0 < B_fn tn := by dsimp [B_fn]; positivity
  have hhat_eq : riemannXiGammaHat n =
      (Real.Gamma ((n : ℝ) + 1) / (Real.Gamma (tn + 1) * (2 : ℝ) ^ (tn - 3))) *
        riemannThetaPrefactor tn * (1 + riemannThetaAsympCoeff 1 L / tn) := by
    rw [riemannXiGammaHat_def, riemannThetaMomentHat_def]
    have hcomb := factorial_comb_prefactor_eq (show 2 ≤ n by omega)
    have hpow : (2 : ℝ) ^ (6 - (2 * n : ℤ)) * ((2 * n).choose 2 : ℝ) =
        32 * ((2 * n).choose 2 : ℝ) / (2 : ℝ) ^ (2 * n - 1) := by
      rw [show (6 - (2 * n : ℤ)) = 5 - ((2 * n - 1 : ℕ) : ℤ) by omega,
        zpow_sub₀ two_ne_zero, zpow_natCast]
      norm_num; ring
    calc
      ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) * (2 : ℝ) ^ (6 - (2 * n : ℤ)) *
          ((2 * n).choose 2 : ℝ) *
          (riemannThetaPrefactor tn * (1 + riemannThetaAsympCoeff 1 L / tn))
        = (((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
            (32 * ((2 * n).choose 2 : ℝ) / (2 : ℝ) ^ (2 * n - 1))) *
            riemannThetaPrefactor tn * (1 + riemannThetaAsympCoeff 1 L / tn) := by
            rw [← hpow]; ring
      _ = _ := by dsimp only [tn] at hcomb ⊢; rw [hcomb]
  have hst_eq : riemannXiStirlingExpr n =
      (B_fn (n : ℝ) / (B_fn tn * (2 : ℝ) ^ (tn - 3))) *
        riemannThetaPrefactor tn * (1 + riemannThetaAsympCoeff 1 L / tn) := by
    rw [riemannXiStirlingExpr_def]
    dsimp only [B_fn]
    change (Real.exp ((n : ℝ) - 2) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * (1 + 1 / (12 * (n : ℝ))) *
          L ^ tn) /
        ((2 : ℝ) ^ (tn - 3) * tn ^ (tn + 1 / 2) * (1 + 1 / (12 * tn))) *
        Real.sqrt (2 * Real.pi / K) * Real.exp (L / 4 - tn / L + 3 / 4) *
        (1 + riemannThetaAsympCoeff 1 L / tn) = _
    rw [hpre_eq]
    have hexp_diff : Real.exp ((n : ℝ) - 2) = Real.exp (-(n : ℝ)) / Real.exp (-tn) := by
      rw [← Real.exp_sub, htn_eq]; congr 1; ring
    rw [hexp_diff]
    have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp_tn : Real.exp (-tn) ≠ 0 := (Real.exp_pos _).ne'
    have h2pow : (2 : ℝ) ^ (tn - 3) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have htn_pow : tn ^ (tn + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos htn_pos _).ne'
    have h12tn : 1 + 1 / (12 * tn) ≠ 0 := by positivity
    field_simp [hs2pi, hexp_tn, h2pow, htn_pow, h12tn]
  have hb1_nn : 0 ≤ riemannThetaAsympCoeff 1 L := by rw [riemannThetaAsympCoeff_one]; positivity
  have htail_pos : 0 < riemannThetaPrefactor tn * (1 + riemannThetaAsympCoeff 1 L / tn) :=
    mul_pos (riemannThetaPrefactor_pos htn_pos) (by positivity)
  set u₁ : ℝ := Real.Gamma ((n : ℝ) + 1) / B_fn (n : ℝ)
  set u₂ : ℝ := Real.Gamma (tn + 1) / B_fn tn
  have hu₁_bd : |u₁ - 1| ≤ C_g / (n : ℝ) ^ 2 := hgam (n : ℝ) hnx₀
  have hu₂_bd : |u₂ - 1| ≤ C_g / tn ^ 2 := hgam tn (hnx₀.trans htn_ge_n)
  have hu₂_bd' : |u₂ - 1| ≤ C_g / (n : ℝ) ^ 2 :=
    hu₂_bd.trans (div_le_div_of_nonneg_left hC_g (by positivity)
      (pow_le_pow_left₀ hn_pos.le htn_ge_n 2))
  have hu₂_half : (1 / 2 : ℝ) ≤ u₂ := by
    have : |u₂ - 1| ≤ 1 / 2 := by
      refine hu₂_bd'.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [(abs_le.mp this).1]
  have hquot : riemannXiGammaHat n / riemannXiStirlingExpr n = u₁ / u₂ := by
    rw [hhat_eq, hst_eq]
    have h2p : (2 : ℝ) ^ (tn - 3) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hGtn : Real.Gamma (tn + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpre_ne : riemannThetaPrefactor tn ≠ 0 := (riemannThetaPrefactor_pos htn_pos).ne'
    have h1b_ne : 1 + riemannThetaAsympCoeff 1 L / tn ≠ 0 := by positivity
    dsimp [u₁, u₂]
    field_simp [hBn_pos.ne', hBtn_pos.ne', h2p, hGtn, hpre_ne, h1b_ne]
  rw [hquot, div_sub_one (by linarith),
    show u₁ - u₂ = (u₁ - 1) - (u₂ - 1) by ring,
    Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < u₂),
    Real.norm_of_nonneg (by positivity)]
  have h1_le_L : 1 ≤ (L + 1) ^ 2 := one_le_pow₀ (by linarith)
  calc
    |(u₁ - 1) - (u₂ - 1)| / u₂
      ≤ (C_g / (n : ℝ) ^ 2 + C_g / (n : ℝ) ^ 2) / (1 / 2) :=
        div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add hu₁_bd hu₂_bd'))
          (by norm_num) hu₂_half
    _ = (4 * C_g) * (1 / (n : ℝ) ^ 2) := by ring
    _ ≤ (4 * C_g + 4 * C_g) * ((L + 1) ^ 2 / (n : ℝ) ^ 2) :=
        mul_le_mul (by linarith) (div_le_div_of_nonneg_right h1_le_L (by positivity))
          (by positivity) (by positivity)

/-- Stirling--saddle asymptotic for `riemannXiGamma`:
$\gamma(n) / \mathrm{riemannXiStirlingExpr}(n) - 1 = O\bigl((L(2n - 2) + 1)^2 / n^2\bigr)$. -/
theorem isBigO_riemannXiGamma_div_stirling :
    (fun n : ℕ ↦ riemannXiGamma n / riemannXiStirlingExpr n - 1) =O[atTop]
      (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
  have hhat_st := isBigO_riemannXiGammaHat_div_stirling
  have h1 := isBigO_riemannXiGamma_div_hat
  have ht_st : Tendsto (fun n : ℕ ↦ riemannXiGammaHat n / riemannXiStirlingExpr n) atTop (𝓝 1) := by
    have ho : (fun n : ℕ ↦ riemannXiGammaHat n / riemannXiStirlingExpr n - 1) =o[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine (hhat_st.trans (polylog_two_mul_sub_two_div_pow_isBigO 2 2 one_pos)).trans_isLittleO ?_
      rw [Asymptotics.isLittleO_one_iff]
      refine ((tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
      change (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ (-((2 : ℝ) - 1))
      congr 1; norm_num
    have ht0 := ho.tendsto_div_nhds_zero
    simp only [div_one] at ht0
    simpa using ht0.add_const (1 : ℝ)
  have hbdd : (fun n : ℕ ↦ riemannXiGammaHat n / riemannXiStirlingExpr n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [(tendsto_order.mp ht_st).1 0 one_pos,
      (tendsto_order.mp ht_st).2 2 (by norm_num)] with n hlo hhi
    rw [Real.norm_of_nonneg hlo.le, norm_one, mul_one]
    exact hhi.le
  have hmul1 := h1.mul hbdd
  simp only [mul_one] at hmul1
  have hprod := hmul1.add hhat_st
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 4] with n hn4
  have hhat_pos : 0 < riemannXiGammaHat n := by
    rw [riemannXiGammaHat_def, riemannThetaMomentHat_def]
    have htn_pos : (0 : ℝ) < ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hL_pos := riemannThetaSaddleL_pos htn_pos
    have hb1_nn : 0 ≤ riemannThetaAsympCoeff 1 (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ)) := by
      rw [riemannThetaAsympCoeff_one]; positivity
    have hch_pos : 0 < ((2 * n).choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ 2 * n by omega)
    have hpre_pos := riemannThetaPrefactor_pos htn_pos
    have hfac1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hfac2 : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * n))
    have h2z : (0 : ℝ) < (2 : ℝ) ^ (6 - (2 * n : ℤ)) := zpow_pos two_pos _
    positivity
  field_simp [hhat_pos.ne']
  ring

/-- Power-saving Stirling--saddle asymptotic
$\gamma(n) / \mathrm{riemannXiStirlingExpr}(n) = 1 + O(n^{-(2 - \varepsilon)})$. -/
theorem isBigO_riemannXiGamma_div_stirling_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ riemannXiGamma n / riemannXiStirlingExpr n - 1) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((2 : ℝ) - ε))) :=
  isBigO_riemannXiGamma_div_stirling.trans (polylog_two_mul_sub_two_div_pow_isBigO 2 2 hε)

/-! ### 3. Explicit Renormalization Sequences `riemannXiDelta` and `riemannXiShiftA` -/

/-- Squared scale parameter
$\delta(n)^2 = \frac{1}{\tilde{n}} - \frac{2}{L(\tilde{n})^2 K(\tilde{n})}$
with $\tilde{n} = 2n - 2$. -/
noncomputable def riemannXiDeltaSq (n : ℕ) : ℝ :=
  let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  let L : ℝ := riemannThetaSaddleL tn
  let K : ℝ := riemannThetaSaddleK tn
  1 / tn - 2 / (L ^ 2 * K)

/-- Definitional formula for `riemannXiDeltaSq`. -/
theorem riemannXiDeltaSq_def (n : ℕ) :
    riemannXiDeltaSq n =
      let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
      let L : ℝ := riemannThetaSaddleL tn
      let K : ℝ := riemannThetaSaddleK tn
      1 / tn - 2 / (L ^ 2 * K) :=
  rfl

/-- Scale parameter
$\delta(n) = \sqrt{\frac{1}{\tilde{n}} - \frac{2}{L(\tilde{n})^2 K(\tilde{n})}}$. -/
noncomputable def riemannXiDelta (n : ℕ) : ℝ :=
  Real.sqrt (riemannXiDeltaSq n)

/-- Definitional formula for `riemannXiDelta`. -/
theorem riemannXiDelta_def (n : ℕ) :
    riemannXiDelta n = Real.sqrt (riemannXiDeltaSq n) :=
  rfl

/-- Logarithmic shift parameter
$A(n) = \log\bigl(\frac{n L^2}{4 \tilde{n}^2}\bigr) + \frac{L - 1}{L^2 K} +
  \frac{\tilde{n}(L + 2)}{L^4 K^2}$ with $\tilde{n} = 2n - 2$. -/
noncomputable def riemannXiShiftA (n : ℕ) : ℝ :=
  let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  let L : ℝ := riemannThetaSaddleL tn
  let K : ℝ := riemannThetaSaddleK tn
  Real.log ((n : ℝ) * L ^ 2 / (4 * tn ^ 2)) + (L - 1) / (L ^ 2 * K) +
    tn * (L + 2) / (L ^ 4 * K ^ 2)

/-- Definitional formula for `riemannXiShiftA`. -/
theorem riemannXiShiftA_def (n : ℕ) :
    riemannXiShiftA n =
      let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
      let L : ℝ := riemannThetaSaddleL tn
      let K : ℝ := riemannThetaSaddleK tn
      Real.log ((n : ℝ) * L ^ 2 / (4 * tn ^ 2)) + (L - 1) / (L ^ 2 * K) +
        tn * (L + 2) / (L ^ 4 * K ^ 2) :=
  rfl

private lemma riemannXiDeltaSq_eq_quot {n : ℕ} (hn : 2 ≤ n) :
    let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
    let L : ℝ := riemannThetaSaddleL tn
    let K : ℝ := riemannThetaSaddleK tn
    riemannXiDeltaSq n = ((L - 1) * tn - 3 / 4 * L ^ 2) / (tn * L ^ 2 * K) := by
  intro tn L K
  have htn : 0 < tn := by dsimp [tn]; exact Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := riemannThetaSaddleL_pos htn
  have hK : 0 < K := (riemannThetaSaddleK_bounds htn).1
  have hdisc : L ^ 2 * K = (1 + L) * tn - 3 / 4 * L ^ 2 := by
    have hk := riemannThetaSaddleK_eq_div htn
    have hL_ne : riemannThetaSaddleL tn ≠ 0 := hL.ne'
    field_simp [hL_ne] at hk
    dsimp only [L, K]; linarith
  rw [riemannXiDeltaSq_def]
  change 1 / tn - 2 / (L ^ 2 * K) = _
  have htn_ne : tn ≠ 0 := htn.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hK_ne : K ≠ 0 := hK.ne'
  rw [div_sub_div _ _ htn_ne (by positivity)]
  congr 1
  · linarith
  · ring

/-- At $n = 6$ ($\tilde{n} = 10$), `riemannXiDeltaSq 6 < 0` (so the formal square root
$\sqrt{1/\tilde{n} - 2/(L^2 K)}$ is non-real over $\mathbb{C}$). -/
theorem riemannXiDeltaSq_six_lt_zero : riemannXiDeltaSq 6 < 0 := by
  have hquot := riemannXiDeltaSq_eq_quot (n := 6) (by omega)
  have h10 : ((2 * 6 - 2 : ℕ) : ℝ) = 10 := by norm_num
  set L : ℝ := riemannThetaSaddleL 10
  set K : ℝ := riemannThetaSaddleK 10
  have hL_pos : 0 < L := riemannThetaSaddleL_pos (by norm_num)
  have hK_pos : 0 < K := (riemannThetaSaddleK_bounds (by norm_num)).1
  have hmap : 10 < riemannThetaSaddleMap (21 / 20) := by
    rw [riemannThetaSaddleMap_def]
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 20) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
    have hpi := Real.pi_gt_d4
    nlinarith
  have hL_lt : L < 21 / 20 := by
    have hlt := strictMonoOn_riemannThetaSaddleL (show (0 : ℝ) < 10 by norm_num)
      (lt_trans (by norm_num) hmap) hmap
    rwa [riemannThetaSaddleL_map (by norm_num)] at hlt
  dsimp only at hquot
  rw [hquot, h10]
  change ((L - 1) * 10 - 3 / 4 * L ^ 2) / (10 * L ^ 2 * K) < 0
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  nlinarith

/-- For every $n \ge 7$ ($\tilde{n} \ge 12$), `0 < riemannXiDeltaSq n`. -/
theorem riemannXiDeltaSq_pos {n : ℕ} (hn : 7 ≤ n) : 0 < riemannXiDeltaSq n := by
  have hquot := riemannXiDeltaSq_eq_quot (n := n) (by omega)
  set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  set L : ℝ := riemannThetaSaddleL tn
  set K : ℝ := riemannThetaSaddleK tn
  have htn_ge12 : (12 : ℝ) ≤ tn := by dsimp [tn]; exact_mod_cast (by omega)
  have htn_pos : 0 < tn := by linarith
  have hL_pos : 0 < L := riemannThetaSaddleL_pos htn_pos
  have hK_pos : 0 < K := (riemannThetaSaddleK_bounds htn_pos).1
  have hmap_11 : riemannThetaSaddleMap (11 / 10) < 12 := by
    rw [riemannThetaSaddleMap_def]
    have he_half : Real.exp (11 / 20) < 7 / 4 := by
      have hb := Real.exp_bound (x := (11 / 20 : ℝ)) (by norm_num) (n := 3) (by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 20)] at hb
      linarith [(abs_le.mp hb).2]
    have he11 : Real.exp (11 / 10) < (7 / 4) ^ 2 := by
      rw [show (11 / 10 : ℝ) = 11 / 20 + 11 / 20 by ring, Real.exp_add]
      nlinarith [Real.exp_pos (11 / 20)]
    have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
    nlinarith [Real.exp_pos (11 / 10), Real.pi_pos]
  have hL12_gt : 11 / 10 < riemannThetaSaddleL 12 := by
    have hlt := strictMonoOn_riemannThetaSaddleL
      (show 0 < riemannThetaSaddleMap (11 / 10) by
        rw [riemannThetaSaddleMap_def]; positivity)
      (by norm_num : (0 : ℝ) < 12) hmap_11
    rwa [riemannThetaSaddleL_map (by norm_num)] at hlt
  have hL_gt : 11 / 10 < L :=
    hL12_gt.trans_le (strictMonoOn_riemannThetaSaddleL.monotoneOn
      (by norm_num : (0 : ℝ) < 12) htn_pos htn_ge12)
  have hspec := riemannThetaSaddleL_spec htn_pos
  have hexp_ge : 1 + 11 / 10 + (11 / 10) ^ 2 / 2 ≤ Real.exp L := by
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
    have h2 : Real.exp (11 / 10) ≤ Real.exp L := Real.exp_le_exp.mpr hL_gt.le
    linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hnum_eq : (L - 1) * tn - 3 / 4 * L ^ 2 = L * ((L - 1) * (Real.pi * Real.exp L) - 3 / 4) := by
    dsimp only [L] at hspec ⊢
    linear_combination (L - 1) * hspec.symm
  dsimp only at hquot
  rw [hquot]
  change 0 < ((L - 1) * tn - 3 / 4 * L ^ 2) / (tn * L ^ 2 * K)
  refine div_pos ?_ (by positivity)
  rw [hnum_eq]
  refine mul_pos hL_pos ?_
  have hpie : 3 * (1 + 11 / 10 + (11 / 10) ^ 2 / 2) ≤ Real.pi * Real.exp L :=
    mul_le_mul hpi.le hexp_ge (by norm_num) Real.pi_pos.le
  nlinarith

/-- For every $n \ge 7$, `0 < riemannXiDelta n`. -/
theorem riemannXiDelta_pos {n : ℕ} (hn : 7 ≤ n) : 0 < riemannXiDelta n :=
  Real.sqrt_pos.mpr (riemannXiDeltaSq_pos hn)

/-- Asymptotic equivalence `((2 * n - 2 : ℕ) : ℝ) * riemannXiDeltaSq n → 1` as $n \to \infty$. -/
theorem tendsto_two_mul_sub_two_mul_riemannXiDeltaSq :
    Tendsto (fun n : ℕ ↦ ((2 * n - 2 : ℕ) : ℝ) * riemannXiDeltaSq n) atTop (𝓝 1) := by
  have hcast : Tendsto (fun n : ℕ ↦ ((2 * n - 2 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil B + 2)] with n hn
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : ((Nat.ceil B : ℕ) : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hL_lim : Tendsto (fun n : ℕ ↦ riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_riemannThetaSaddleL_atTop.comp hcast
  have hinv_zero : Tendsto (fun n : ℕ ↦ 2 * (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hL_lim).const_mul (2 : ℝ)
  have hrem_zero : Tendsto
      (fun n : ℕ ↦ 2 * ((2 * n - 2 : ℕ) : ℝ) /
        ((riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ)) ^ 2 *
          riemannThetaSaddleK ((2 * n - 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hinv_zero
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have htn : (0 : ℝ) < ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hL := riemannThetaSaddleL_pos htn
      have hK := (riemannThetaSaddleK_bounds htn).1
      positivity
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have htn : (0 : ℝ) < ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hL := riemannThetaSaddleL_pos htn
      have hKb := riemannThetaSaddleK_bounds htn
      have hK_pos := hKb.1
      have hLK : ((2 * n - 2 : ℕ) : ℝ) <
          riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) *
            riemannThetaSaddleK ((2 * n - 2 : ℕ) : ℝ) :=
        (div_lt_iff₀' hL).mp hKb.2.1
      rw [div_le_iff₀ (by positivity)]
      calc
        2 * ((2 * n - 2 : ℕ) : ℝ)
          ≤ 2 * (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) *
              riemannThetaSaddleK ((2 * n - 2 : ℕ) : ℝ)) := by linarith
        _ = 2 * (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ))⁻¹ *
              ((riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ)) ^ 2 *
                riemannThetaSaddleK ((2 * n - 2 : ℕ) : ℝ)) := by
            field_simp [hL.ne']
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hrem_zero
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have htn_ne : (((2 * n - 2 : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (show 2 * n - 2 ≠ 0 by omega)
  rw [riemannXiDeltaSq_def]
  dsimp only
  rw [mul_sub, mul_one_div_cancel htn_ne, mul_div_assoc', mul_comm _ 2]

/-- `2 * n * (riemannXiDelta n) ^ 2 → 1` as $n \to \infty$. -/
theorem tendsto_two_mul_mul_riemannXiDelta_sq :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * (riemannXiDelta n) ^ 2) atTop (𝓝 1) := by
  have h1 := tendsto_two_mul_sub_two_mul_riemannXiDeltaSq
  have hrat : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - 1)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
      exact (tendsto_inv_atTop_zero.comp ht).congr fun _ ↦ (one_div _).symm
    have hadd := tendsto_const_nhds (x := (1 : ℝ)).add hinv
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp [hne]; ring
  have hmul := hrat.mul h1
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with n hn7
  have hpos := (riemannXiDeltaSq_pos hn7).le
  have htn_ne : (((2 * n - 2 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (by omega)
  rw [riemannXiDelta_def, Real.sq_sqrt hpos]
  field_simp [htn_ne]

/-- `riemannXiDelta n → 0` as $n \to \infty$. -/
theorem tendsto_riemannXiDelta_zero : Tendsto riemannXiDelta atTop (𝓝 0) := by
  have h1 := tendsto_two_mul_mul_riemannXiDelta_sq
  have h2 : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ))⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
    exact tendsto_inv_atTop_zero.comp ht
  have hsq : Tendsto (fun n : ℕ ↦ (riemannXiDelta n) ^ 2) atTop (𝓝 0) := by
    have hm := h2.mul h1
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hne : 2 * (n : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hsqrt := ( Real.continuous_sqrt.continuousAt (x := 0) ).tendsto.comp hsq
  rw [Function.comp_def, Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with n hn7
  exact Real.sqrt_sq (riemannXiDelta_pos hn7).le

/-- Polylogarithmic inverse-power sequences `(L(2n - 2) + 1)^A / n^k` are `o((riemannXiDelta n)^m)`
whenever `m < 2 * k`. -/
theorem polylog_div_pow_isLittleO_riemannXiDelta_pow (A k m : ℕ)
    (hk : m < 2 * k) :
    (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A / (n : ℝ) ^ k) =o[atTop]
      (fun n : ℕ ↦ (riemannXiDelta n) ^ m) := by
  have hε : (0 : ℝ) < (1 / 4 : ℝ) := by norm_num
  have hO := polylog_two_mul_sub_two_div_pow_isBigO A k hε
  refine hO.trans_isLittleO ?_
  have hdel_lb : ∀ᶠ n : ℕ in atTop, (4 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ riemannXiDelta n := by
    have h1 := (tendsto_order.mp tendsto_two_mul_mul_riemannXiDelta_sq).1 (1 / 2) (by norm_num)
    filter_upwards [eventually_ge_atTop 7, h1] with n hn7 hgt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega)
    have hdel_pos := riemannXiDelta_pos hn7
    have hsq_ge : (4 * (n : ℝ))⁻¹ ≤ (riemannXiDelta n) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have hsq_rt := Real.sqrt_le_sqrt hsq_ge
    rw [Real.sqrt_sq hdel_pos.le] at hsq_rt
    refine le_trans ?_ hsq_rt
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 7] with n hn7 h0
    exact absurd h0 (pow_pos (riemannXiDelta_pos hn7) m).ne')]
  have hexp_neg : (0 : ℝ) < (k : ℝ) - 1 / 4 - (m : ℝ) / 2 := by
    have hmk : (m : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ ((m : ℝ) / 2) *
      (n : ℝ) ^ (-((k : ℝ) - 1 / 4 - (m : ℝ) / 2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp_neg).comp tendsto_natCast_atTop_atTop).const_mul
      ((4 : ℝ) ^ ((m : ℝ) / 2))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 7, hdel_lb] with n hn7 hlb
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega)
  have hdel_pos := riemannXiDelta_pos hn7
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hn_pos.le _) (by positivity))]
  have hpow_lb : ((4 * (n : ℝ)) ^ (-(1 / 2 : ℝ))) ^ m ≤ (riemannXiDelta n) ^ m :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hlb m
  calc
    (n : ℝ) ^ (-((k : ℝ) - 1 / 4)) / (riemannXiDelta n) ^ m
      ≤ (n : ℝ) ^ (-((k : ℝ) - 1 / 4)) / ((4 * (n : ℝ)) ^ (-(1 / 2 : ℝ))) ^ m :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (by positivity) hpow_lb
    _ = (4 : ℝ) ^ ((m : ℝ) / 2) * (n : ℝ) ^ (-((k : ℝ) - 1 / 4 - (m : ℝ) / 2)) := by
        rw [← Real.rpow_natCast ((4 * (n : ℝ)) ^ _), ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by norm_num) hn_pos.le, div_mul_eq_div_div,
          div_eq_mul_inv _ ((4 : ℝ) ^ _), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          mul_comm ((n : ℝ) ^ _) ((4 : ℝ) ^ _), mul_div_assoc, ← Real.rpow_sub hn_pos]
        congr 2 <;> ring

end
