module

public import PaperLib.NumberTheory.JensenPolynomial.ThetaWindow

/-!
# All-Orders Saddle-Point Asymptotics for Riemann's Theta Moment $F(x)$

This module establishes the complete all-orders saddle-point asymptotic expansion for Riemann's
theta moment integral
$$F(x) = \int_1^\infty (\log t)^x\,t^{-3/4}\,\psi(t)\,dt \qquad (x \to +\infty)$$
in terms of the unique positive root $L = L(x)$ of $L(\pi e^L + 3/4) = x$, the saddle-point
prefactor `riemannThetaPrefactor x`, and the constructive rational functions
$b_k \in \mathbb{Q}(L)$ (`riemannThetaAsympRat k` / `riemannThetaAsympCoeff k`):
$$\frac{F(x)}{\mathrm{riemannThetaPrefactor}(x)} =
  \sum_{k = 0}^M \frac{b_k(L(x))}{x^k} + O\!\left(\frac{(L(x) + 1)^{M + 1}}{x^{M + 1}}\right)
  \qquad (\forall M \in \mathbb{N}).$$

## Main Results

* `isBigO_riemannThetaMoment_asymp`: sharp polylogarithmic all-orders remainder bound
  $O\bigl((L(x) + 1)^{M + 1} / x^{M + 1}\bigr)$ for every $M \in \mathbb{N}$.
* `isLittleO_riemannThetaMoment_asymp`: little-$o$ asymptotic form
  $o\bigl((L(x) + 1)^M / x^M\bigr)$ for every $M \in \mathbb{N}$.
* `isBigO_riemannThetaMoment_asymp_rpow`: power-saving remainder form
  $O\bigl(x^{-(M + 1 - \varepsilon)}\bigr)$ for every $M \in \mathbb{N}$ and $\varepsilon > 0$.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Polynomial

/-! ### 1. Gaussian Window Reduction to Even-Moment Sums -/

private lemma saddleExpBivarCoeff_two_mul_eq_zero_of_lt {i s d : ℕ} (h : 2 * i < 3 * s) :
    saddleExpBivarCoeff (2 * i) s d = 0 := by
  rw [saddleExpBivarCoeff_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hms : m < s
  · rw [saddlePhasePowCoeff_s_gt hms, mul_zero]
  · rw [saddlePhasePowCoeff_eq_zero_of_lt (by omega : 2 * i < 3 * m), mul_zero]

private lemma intervalIntegrable_exp_saddlePhaseFun {x : ℝ}
    (hL4 : 4 ≤ riemannThetaSaddleL x) (hη_pos : 0 < x ^ (-(2 / 5 : ℝ)))
    (heta_le : x ^ (-(2 / 5 : ℝ)) ≤ 1 / 4) :
    IntervalIntegrable (fun u ↦ Real.exp (saddlePhaseFun x u)) volume
      (-(x ^ (-(2 / 5 : ℝ)))) (x ^ (-(2 / 5 : ℝ))) := by
  set η : ℝ := x ^ (-(2 / 5 : ℝ))
  set L : ℝ := riemannThetaSaddleL x
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by linarith)]
  intro u hu
  have hu1 : 0 < 1 + u := by linarith [hu.1, heta_le]
  have hln_bd : |Real.log (1 + u)| ≤ 2 * |u| := by
    simpa [Real.logTaylorPoly_zero] using
      Real.abs_log_one_add_sub_logTaylorPoly_le 0
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have h1eps : 0 < 1 + L⁻¹ * Real.log (1 + u) := by
    have hu_abs : |u| ≤ η := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    have h1 : |L⁻¹ * Real.log (1 + u)| ≤ 1 / 4 * (1 / 2) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul ((inv_anti₀ (by norm_num) hL4).trans_eq (by norm_num))
        (hln_bd.trans (by linarith)) (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp h1).1]
  have hfn_eq : (fun t ↦ Real.exp (saddlePhaseFun x t)) =
      fun t ↦ Real.exp (x * Real.log (1 + L⁻¹ * Real.log (1 + t)) -
        3 / 4 * Real.log (1 + t) - L⁻¹ * x * t + 3 / 4 * t) :=
    funext (fun t ↦ by rw [saddlePhaseFun_def])
  rw [hfn_eq]
  refine (Real.continuous_exp.continuousAt.comp ?_).continuousWithinAt
  refine (((continuousAt_const.mul ?_).sub
    (continuousAt_const.mul ((Real.continuousAt_log hu1.ne').comp_of_eq
      (continuousAt_const.add continuousAt_id) rfl))).sub
    (continuousAt_const.mul continuousAt_id)).add (continuousAt_const.mul continuousAt_id)
  exact (Real.continuousAt_log h1eps.ne').comp_of_eq
    (continuousAt_const.add (continuousAt_const.mul
      ((Real.continuousAt_log hu1.ne').comp_of_eq
        (continuousAt_const.add continuousAt_id) rfl))) rfl

private lemma exp_saddlePhaseFun_sub_truncExpPoly_le (N : ℕ) {x C_ph C_P : ℝ}
    (hx1 : 1 ≤ x) (hC_ph : 0 ≤ C_ph) (hC_P : 0 ≤ C_P)
    (_hL4 : 4 ≤ riemannThetaSaddleL x) (heta_le : x ^ (-(2 / 5 : ℝ)) ≤ 1 / 4)
    (hP_lt1 : C_P * (x + 1) * x ^ (-(6 / 5 : ℝ)) < 1)
    (hr_lt1 : C_ph * (x + 1) * (x ^ (-(2 / 5 : ℝ))) ^ (6 * N + 7) < 1)
    (hph_bd : ∀ {u : ℝ}, |u| ≤ 1 / 4 →
      |saddlePhaseFun x u - (-(riemannThetaSaddleK x * u ^ 2 / 2) +
          (saddlePhasePolyR (6 * N + 6) x (riemannThetaSaddleL x)⁻¹).eval u)| ≤
        C_ph * (x + 1) * |u| ^ (6 * N + 7))
    (hP_bd : ∀ {u : ℝ}, |u| ≤ 1 / 2 →
      |(saddlePhasePolyR (6 * N + 6) x (riemannThetaSaddleL x)⁻¹).eval u| ≤
        C_P * (x + 1) * |u| ^ 3)
    {u : ℝ} (hu : u ∈ Ioc (-(x ^ (-(2 / 5 : ℝ)))) (x ^ (-(2 / 5 : ℝ)))) :
    ‖Real.exp (saddlePhaseFun x u) -
        (Polynomial.truncExpPoly (6 * N + 6)
          (saddlePhasePolyR (6 * N + 6) x (riemannThetaSaddleL x)⁻¹)).eval u *
          Real.exp (-(riemannThetaSaddleK x * u ^ 2 / 2))‖ ≤
      ((4 * Real.exp 1 * C_ph + 2 * (2 * C_P) ^ (6 * N + 7)) * (1 / x ^ (N + 1))) *
        Real.exp (-(riemannThetaSaddleK x * u ^ 2 / 2)) := by
  have hx_pos : 0 < x := by linarith
  let D : ℕ := 6 * N + 6
  let J : ℕ := 6 * N + 6
  set η : ℝ := x ^ (-(2 / 5 : ℝ))
  set K : ℝ := riemannThetaSaddleK x
  set P : ℝ[X] := saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹
  set Q : ℝ[X] := Polynomial.truncExpPoly J P
  have hu_abs : |u| ≤ η := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have hu4 : |u| ≤ 1 / 4 := hu_abs.trans heta_le
  let r : ℝ := saddlePhaseFun x u - (-(K * u ^ 2 / 2) + P.eval u)
  have hrew : Real.exp (saddlePhaseFun x u) - Q.eval u * Real.exp (-(K * u ^ 2 / 2)) =
      (Real.exp (P.eval u + r) - Q.eval u) * Real.exp (-(K * u ^ 2 / 2)) := by
    have hph_eq : saddlePhaseFun x u = (P.eval u + r) + -(K * u ^ 2 / 2) := by dsimp [r]; ring
    rw [hph_eq, Real.exp_add]; ring
  rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hP_u : |P.eval u| ≤ C_P * (x + 1) * η ^ 3 :=
    (hP_bd (hu4.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu_abs 3) (by positivity))
  have hη3 : η ^ 3 = x ^ (-(6 / 5 : ℝ)) := by
    dsimp [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hP_le1 : |P.eval u| ≤ 1 := by rw [hη3] at hP_u; linarith
  have hr_u : |r| ≤ C_ph * (x + 1) * η ^ (6 * N + 7) :=
    (hph_bd hu4).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg u) hu_abs (6 * N + 7)) (by positivity))
  have htr := Real.abs_exp_add_sub_eval_truncExpPoly_le J P u r hP_le1 (by linarith)
  have hr_pow : C_ph * (x + 1) * η ^ (6 * N + 7) ≤ 2 * C_ph * (1 / x ^ (N + 1)) := by
    have hexp_le : x * η ^ (6 * N + 7) ≤ 1 / x ^ (N + 1) := by
      dsimp [η]
      calc
        x * (x ^ (-(2 / 5 : ℝ))) ^ (6 * N + 7)
          = x ^ (1 : ℝ) * x ^ (-(2 / 5 : ℝ) * ((6 * N + 7 : ℕ) : ℝ)) := by
            rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        _ = x ^ (1 + -(2 / 5 : ℝ) * ((6 * N + 7 : ℕ) : ℝ)) := by rw [← Real.rpow_add hx_pos]
        _ ≤ x ^ (-((N + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
        _ = 1 / x ^ (N + 1) := by rw [Real.rpow_neg hx_pos.le, Real.rpow_natCast, one_div]
    calc
      C_ph * (x + 1) * η ^ (6 * N + 7) ≤ C_ph * (2 * x) * η ^ (6 * N + 7) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC_ph) (by positivity)
      _ = 2 * C_ph * (x * η ^ (6 * N + 7)) := by ring
      _ ≤ 2 * C_ph * (1 / x ^ (N + 1)) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hP_pow : |P.eval u| ^ (J + 1) / ((J + 1).factorial : ℝ) ≤
      (2 * C_P) ^ (J + 1) * (1 / x ^ (N + 1)) := by
    have h1 : |P.eval u| ≤ 2 * C_P * x ^ (-(1 / 5 : ℝ)) := by
      rw [hη3] at hP_u
      have hx_p : x * x ^ (-(6 / 5 : ℝ)) = x ^ (-(1 / 5 : ℝ)) := by
        calc
          x * x ^ (-(6 / 5 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(6 / 5 : ℝ)) := by rw [Real.rpow_one]
          _ = x ^ (-(1 / 5 : ℝ)) := by rw [← Real.rpow_add hx_pos]; norm_num
      calc
        |P.eval u| ≤ C_P * (2 * x) * x ^ (-(6 / 5 : ℝ)) :=
          hP_u.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hC_P) (by positivity))
        _ = 2 * C_P * x ^ (-(1 / 5 : ℝ)) := by rw [← hx_p]; ring
    have hpowJ : |P.eval u| ^ (J + 1) ≤ (2 * C_P) ^ (J + 1) * (1 / x ^ (N + 1)) := by
      calc
        |P.eval u| ^ (J + 1) ≤ (2 * C_P * x ^ (-(1 / 5 : ℝ))) ^ (J + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 (J + 1)
        _ = (2 * C_P) ^ (J + 1) * (x ^ (-(1 / 5 : ℝ))) ^ (J + 1) := mul_pow _ _ _
        _ ≤ (2 * C_P) ^ (J + 1) * (1 / x ^ (N + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc
              (x ^ (-(1 / 5 : ℝ))) ^ (J + 1)
                = x ^ (-(1 / 5 : ℝ) * ((J + 1 : ℕ) : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
              _ ≤ x ^ (-((N + 1 : ℕ) : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [J]; push_cast; linarith)
              _ = 1 / x ^ (N + 1) := by rw [Real.rpow_neg hx_pos.le, Real.rpow_natCast, one_div]
    exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (J + 1))).trans hpowJ
  have hcomb : 2 * Real.exp 1 * |r| + 2 * |P.eval u| ^ (J + 1) / ((J + 1).factorial : ℝ) ≤
      2 * Real.exp 1 * (2 * C_ph * (1 / x ^ (N + 1))) +
        2 * ((2 * C_P) ^ (J + 1) * (1 / x ^ (N + 1))) := by
    rw [mul_div_assoc]
    have he1 : 0 ≤ 2 * Real.exp 1 := by positivity
    linarith [mul_le_mul_of_nonneg_left (hr_u.trans hr_pow) he1, hP_pow]
  exact htr.trans (hcomb.trans_eq (by dsimp [J]; ring))

private lemma isBigO_saddleWindow_sub_truncExpPoly (N : ℕ) :
    let D := 6 * N + 6
    let J := 6 * N + 6
    (fun x : ℝ ↦
      (Real.exp (riemannThetaSaddleL x) *
        riemannThetaLeadIntegrand x (Real.exp (riemannThetaSaddleL x)) *
        ∫ u in (-(x ^ (-(2 / 5 : ℝ))))..(x ^ (-(2 / 5 : ℝ))),
          Real.exp (saddlePhaseFun x u)) /
        riemannThetaPrefactor x -
      (∫ u in (-(x ^ (-(2 / 5 : ℝ))))..(x ^ (-(2 / 5 : ℝ))),
        (Polynomial.truncExpPoly J
          (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹)).eval u *
          Real.exp (-(riemannThetaSaddleK x * u ^ 2 / 2))) /
        Real.sqrt (2 * Real.pi / riemannThetaSaddleK x)) =O[atTop]
      (fun x : ℝ ↦ 1 / x ^ (N + 1)) := by
  intro D J
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
  obtain ⟨C_ph, hC_ph, hph_bd⟩ := exists_abs_saddlePhaseFun_sub_le D (by omega)
  obtain ⟨C_P, hC_P, hP_bd⟩ := exists_saddlePhasePolyR_bounds D
  have hP_t0 : Tendsto (fun x : ℝ ↦ C_P * (x + 1) * x ^ (-(6 / 5 : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).add
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6 / 5))).const_mul C_P
    rw [add_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx1 : x * x ^ (-(6 / 5 : ℝ)) = x ^ (-(1 / 5 : ℝ)) := by
      calc
        x * x ^ (-(6 / 5 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(6 / 5 : ℝ)) := by rw [Real.rpow_one]
        _ = x ^ (-(1 / 5 : ℝ)) := by rw [← Real.rpow_add hx]; norm_num
    rw [← hx1]; ring
  have hr_t0 : Tendsto (fun x : ℝ ↦ C_ph * (x + 1) * (x ^ (-(2 / 5 : ℝ))) ^ (D + 1))
      atTop (𝓝 0) := by
    have hexp_neg : 0 < (2 : ℝ) / 5 * ((D + 1 : ℕ) : ℝ) - 1 := by
      dsimp [D]; push_cast; linarith
    have h1 := (tendsto_rpow_neg_atTop hexp_neg).const_mul (2 * C_ph)
    rw [mul_zero] at h1
    exact squeeze_zero' (by filter_upwards [eventually_ge_atTop 1] with _ _; positivity)
      (by
        filter_upwards [eventually_ge_atTop 1] with x hx1
        have hx0 : 0 < x := by linarith
        rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]
        have hlin : x + 1 ≤ 2 * x := by linarith
        calc
          C_ph * (x + 1) * x ^ (-(2 / 5 : ℝ) * ((D + 1 : ℕ) : ℝ))
            ≤ C_ph * (2 * x) * x ^ (-(2 / 5 : ℝ) * ((D + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hC_ph) (by positivity)
          _ = 2 * C_ph * (x ^ (1 : ℝ) * x ^ (-(2 / 5 : ℝ) * ((D + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_one]; ring
          _ = 2 * C_ph * x ^ (-((2 / 5 : ℝ) * ((D + 1 : ℕ) : ℝ) - 1)) := by
              rw [← Real.rpow_add hx0]; congr 2; ring) h1
  have heta4 : ∀ᶠ x : ℝ in atTop, x ^ (-(2 / 5 : ℝ)) ≤ 1 / 4 := by
    filter_upwards [(tendsto_order.mp (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5))).2
      (1 / 4) (by norm_num)] with x hx
    exact hx.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * Real.exp 1 * C_ph + 2 * (2 * C_P) ^ (J + 1), ?_⟩
  filter_upwards [eventually_ge_atTop (max X₀ 16), (tendsto_order.mp hP_t0).2 1 one_pos,
    (tendsto_order.mp hr_t0).2 1 one_pos, heta4] with x hx hP_lt1 hr_lt1 heta_le
  have hx16 : 16 ≤ x := (le_max_right X₀ 16).trans hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L : ℝ := riemannThetaSaddleL x
  set a : ℝ := Real.exp L
  set η : ℝ := x ^ (-(2 / 5 : ℝ))
  set K : ℝ := riemannThetaSaddleK x
  set P : ℝ[X] := saddlePhasePolyR D x L⁻¹
  set Q : ℝ[X] := Polynomial.truncExpPoly J P
  have hL4 : 4 ≤ L := hX₀ x ((le_max_left X₀ 16).trans hx)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hx_pos _
  have hK_pos : 0 < K := (riemannThetaSaddleK_bounds hx_pos).1
  have hint_ph := intervalIntegrable_exp_saddlePhaseFun hL4 hη_pos heta_le
  have hint_Q : IntervalIntegrable (fun u ↦ Q.eval u * Real.exp (-(K * u ^ 2 / 2)))
      volume (-η) η := (Q.continuous.mul (by fun_prop)).intervalIntegrable (-η) η
  have hpre_eq := riemannThetaPrefactor_eq_saddle_peak hx_pos
  have hfa_pos : 0 < a * riemannThetaLeadIntegrand x a := by
    rw [riemannThetaLeadIntegrand_def]; dsimp [a]; rw [Real.log_exp]; positivity
  have hnorm_lhs : (a * riemannThetaLeadIntegrand x a *
        ∫ u in (-η)..η, Real.exp (saddlePhaseFun x u)) / riemannThetaPrefactor x -
      (∫ u in (-η)..η, Q.eval u * Real.exp (-(K * u ^ 2 / 2))) /
        Real.sqrt (2 * Real.pi / K) =
      (∫ u in (-η)..η,
        (Real.exp (saddlePhaseFun x u) - Q.eval u * Real.exp (-(K * u ^ 2 / 2)))) /
        Real.sqrt (2 * Real.pi / K) := by
    rw [← hpre_eq]
    dsimp [L, a, K]
    have hne : Real.exp (riemannThetaSaddleL x) *
        riemannThetaLeadIntegrand x (Real.exp (riemannThetaSaddleL x)) ≠ 0 := hfa_pos.ne'
    rw [mul_div_mul_left _ _ hne, ← sub_div, intervalIntegral.integral_sub hint_ph hint_Q]
  rw [hnorm_lhs, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi / K)),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / x ^ (N + 1))]
  let errBound : ℝ := (4 * Real.exp 1 * C_ph + 2 * (2 * C_P) ^ (J + 1)) * (1 / x ^ (N + 1))
  have hpt_err : ∀ u ∈ Ioc (-η) η,
      ‖Real.exp (saddlePhaseFun x u) - Q.eval u * Real.exp (-(K * u ^ 2 / 2))‖ ≤
        errBound * Real.exp (-(K * u ^ 2 / 2)) := fun u hu ↦
    exp_saddlePhaseFun_sub_truncExpPoly_le N hx1 hC_ph hC_P hL4 heta_le hP_lt1 hr_lt1
      (hph_bd hx_pos hL4)
      (fun {u} hu2 ↦ (hP_bd hx_pos.le (by positivity)
        ((inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ L)).trans_eq inv_one)).2
          (hu2.trans (by norm_num))) hu
  have hcont_g : Continuous (fun u : ℝ ↦ Real.exp (-(K * u ^ 2 / 2))) := by fun_prop
  have hint_g : IntervalIntegrable
      (fun u ↦ errBound * Real.exp (-(K * u ^ 2 / 2))) volume (-η) η :=
    (hcont_g.intervalIntegrable (-η) η).const_mul errBound
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le (hab := by linarith)
    (Eventually.of_forall hpt_err) hint_g
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hint_le
  have hgauss0 := Real.intervalIntegral_abs_pow_mul_exp_neg_half_sq_le hK_pos hη_pos.le 0
  simp only [pow_zero, one_mul, mul_one] at hgauss0
  have hgm0 : Real.gaussianAbsMoment 0 = Real.sqrt (2 * Real.pi) := by
    rw [Real.gaussianAbsMoment_def]
    simpa using Real.integral_pow_two_mul_exp_neg_half_sq 0
  rw [hgm0, ← Real.sqrt_div (by positivity)] at hgauss0
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  exact hint_le.trans (mul_le_mul_of_nonneg_left hgauss0 (by dsimp [errBound]; positivity))

private lemma truncExpPoly_tail_integral_le (N : ℕ) {C_Q : ℕ → ℝ}
    (hC_Q_nn : ∀ i, 0 ≤ C_Q i)
    (hC_Q : ∀ i, ∀ {x a : ℝ}, 1 ≤ x → 0 ≤ a → a ≤ 1 →
      |(Polynomial.truncExpPoly (6 * N + 6)
          (saddlePhasePolyR (6 * N + 6) x a)).coeff (2 * i)| ≤
        C_Q i * x ^ ((2 * i) / 3))
    {x : ℝ} (hx16 : 16 ≤ x) (hL4 : 4 ≤ riemannThetaSaddleL x)
    (hln_10 : ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 10 : ℝ)‖) :
    let D := 6 * N + 6
    let J := 6 * N + 6
    let K_max := J * D
    let K := riemannThetaSaddleK x
    let η := x ^ (-(2 / 5 : ℝ))
    let Q := Polynomial.truncExpPoly J (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹)
    (Real.exp (-(K * η ^ 2 / 4)) *
        ∑ i ∈ Finset.range (K_max + 1),
          |Q.coeff (2 * i)| * Real.gaussianTailConst (2 * i) / (Real.sqrt K * K ^ i)) /
        Real.sqrt (2 * Real.pi / K) ≤
      (∑ i ∈ Finset.range (K_max + 1), C_Q i * Real.gaussianTailConst (2 * i)) *
        x ^ K_max * Real.exp (-(1 / 4) * x ^ (1 / 10 : ℝ)) := by
  intro D J K_max K η Q
  let C_tail : ℝ := ∑ i ∈ Finset.range (K_max + 1), C_Q i * Real.gaussianTailConst (2 * i)
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L : ℝ := riemannThetaSaddleL x
  have hKb := riemannThetaSaddleK_bounds hx_pos
  have hK_pos : 0 < K := hKb.1
  have hK_ge1 : 1 ≤ K := by
    have hL_lt := riemannThetaSaddleL_lt_log (by linarith : 4 ≤ x)
    have hln_le : Real.log x < x := by
      have := Real.add_one_le_exp (Real.log x)
      rw [Real.exp_log hx_pos] at this; linarith
    have : 1 ≤ x / L := (one_le_div (by positivity)).mpr (by linarith)
    linarith [hKb.2.1]
  have hsK_pos : 0 < Real.sqrt (2 * Real.pi / K) := Real.sqrt_pos.mpr (by positivity)
  have hK_eta : x ^ (1 / 10 : ℝ) ≤ K * η ^ 2 := by
    have hη2 : η ^ 2 = x ^ (-(4 / 5 : ℝ)) := by
      dsimp [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hη2]
    have hL_le_10 : L ≤ x ^ (1 / 10 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hln_10
      exact (riemannThetaSaddleL_lt_log (by linarith : 4 ≤ x)).le.trans hln_10
    have hprod : x ^ (1 / 10 : ℝ) * x ^ (1 / 10 : ℝ) * x ^ (4 / 5 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    have h1 : x ^ (1 / 10 : ℝ) ≤ (x / L) * x ^ (-(4 / 5 : ℝ)) := by
      rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      nlinarith [Real.rpow_pos_of_pos hx_pos (1 / 10 : ℝ),
        Real.rpow_pos_of_pos hx_pos (4 / 5 : ℝ)]
    exact h1.trans (mul_le_mul_of_nonneg_right hKb.2.1.le (by positivity))
  have hexp_le : Real.exp (-(K * η ^ 2 / 4)) ≤ Real.exp (-(1 / 4) * x ^ (1 / 10 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsum_t : (∑ i ∈ Finset.range (K_max + 1),
        |Q.coeff (2 * i)| * Real.gaussianTailConst (2 * i) / (Real.sqrt K * K ^ i)) /
      Real.sqrt (2 * Real.pi / K) ≤ C_tail * x ^ K_max := by
    rw [Real.sqrt_div (by positivity), div_div_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    dsimp [C_tail]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : (2 * i) / 3 ≤ K_max := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega
    have hQi := hC_Q i hx1 (by positivity)
      ((inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ L)).trans_eq inv_one)
    have hsK_ne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
    have hrew : (|Q.coeff (2 * i)| * Real.gaussianTailConst (2 * i) / (Real.sqrt K * K ^ i) *
        Real.sqrt K) / Real.sqrt (2 * Real.pi) =
        (|Q.coeff (2 * i)| * Real.gaussianTailConst (2 * i)) /
          (K ^ i * Real.sqrt (2 * Real.pi)) := by field_simp [hsK_ne]
    rw [hrew]
    have hden_ge1 : 1 ≤ K ^ i * Real.sqrt (2 * Real.pi) := by
      have h1 : 1 ≤ K ^ i := one_le_pow₀ hK_ge1
      have h2 : 1 ≤ Real.sqrt (2 * Real.pi) :=
        (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
      nlinarith
    exact (div_le_self (mul_nonneg (abs_nonneg _) (Real.gaussianTailConst_nonneg _))
      hden_ge1).trans (by
        have hxp : x ^ ((2 * i) / 3) ≤ x ^ K_max := pow_le_pow_right₀ hx1 hi_le
        have htc := Real.gaussianTailConst_nonneg (2 * i)
        calc
          |Q.coeff (2 * i)| * Real.gaussianTailConst (2 * i)
            ≤ (C_Q i * x ^ ((2 * i) / 3)) * Real.gaussianTailConst (2 * i) :=
              mul_le_mul_of_nonneg_right hQi htc
          _ ≤ (C_Q i * x ^ K_max) * Real.gaussianTailConst (2 * i) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxp (hC_Q_nn i)) htc
          _ = C_Q i * Real.gaussianTailConst (2 * i) * x ^ K_max := by ring)
  calc
    (Real.exp (-(K * η ^ 2 / 4)) * ∑ i ∈ Finset.range (K_max + 1),
        |Q.coeff (2 * i)| * Real.gaussianTailConst (2 * i) / (Real.sqrt K * K ^ i)) /
        Real.sqrt (2 * Real.pi / K)
      = Real.exp (-(K * η ^ 2 / 4)) *
          ((∑ i ∈ Finset.range (K_max + 1),
            |Q.coeff (2 * i)| * Real.gaussianTailConst (2 * i) / (Real.sqrt K * K ^ i)) /
            Real.sqrt (2 * Real.pi / K)) := mul_div_assoc _ _ _
    _ ≤ Real.exp (-(1 / 4) * x ^ (1 / 10 : ℝ)) * (C_tail * x ^ K_max) :=
        mul_le_mul hexp_le hsum_t
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg
            (mul_nonneg (abs_nonneg _) (Real.gaussianTailConst_nonneg _)) (by positivity))
            hsK_pos.le) (by positivity)
    _ = C_tail * x ^ K_max * Real.exp (-(1 / 4) * x ^ (1 / 10 : ℝ)) := by ring

private lemma truncExpPoly_sub_evenMomentSum_pt_bound (N : ℕ) {C_Q : ℕ → ℝ}
    (hC_Q_nn : ∀ i, 0 ≤ C_Q i)
    (hC_Q : ∀ i, ∀ {x a : ℝ}, 1 ≤ x → 0 ≤ a → a ≤ 1 →
      |(Polynomial.truncExpPoly (6 * N + 6)
          (saddlePhasePolyR (6 * N + 6) x a)).coeff (2 * i)| ≤
        C_Q i * x ^ ((2 * i) / 3))
    {x : ℝ} (hx16 : 16 ≤ x) (hL4 : 4 ≤ riemannThetaSaddleL x)
    (hln_10 : ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 10 : ℝ)‖) :
    let D := 6 * N + 6
    let J := 6 * N + 6
    let K_max := J * D
    |(∫ u in (-(x ^ (-(2 / 5 : ℝ))))..(x ^ (-(2 / 5 : ℝ))),
        (Polynomial.truncExpPoly J
          (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹)).eval u *
          Real.exp (-(riemannThetaSaddleK x * u ^ 2 / 2))) /
        Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) -
      ∑ i ∈ Finset.range (3 * N + 1),
        Real.gaussianEvenMoment i *
          ((Polynomial.truncExpPoly J
              (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹)).coeff (2 * i) /
            (riemannThetaSaddleK x) ^ i)| ≤
    (∑ i ∈ Finset.Icc (3 * N + 1) K_max, Real.gaussianEvenMoment i * C_Q i) *
        ((riemannThetaSaddleL x + 1) ^ K_max / x ^ (N + 1)) +
      (∑ i ∈ Finset.range (K_max + 1), C_Q i * Real.gaussianTailConst (2 * i)) *
        x ^ K_max * Real.exp (-(1 / 4) * x ^ (1 / 10 : ℝ)) := by
  intro D J K_max
  let C_high : ℝ := ∑ i ∈ Finset.Icc (3 * N + 1) K_max, Real.gaussianEvenMoment i * C_Q i
  let C_tail : ℝ := ∑ i ∈ Finset.range (K_max + 1), C_Q i * Real.gaussianTailConst (2 * i)
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L : ℝ := riemannThetaSaddleL x
  have hL_pos : 0 < L := by linarith
  set η : ℝ := x ^ (-(2 / 5 : ℝ))
  set K : ℝ := riemannThetaSaddleK x
  set P : ℝ[X] := saddlePhasePolyR D x L⁻¹
  set Q : ℝ[X] := Polynomial.truncExpPoly J P
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hx_pos _
  have hKb := riemannThetaSaddleK_bounds hx_pos
  have hK_pos : 0 < K := hKb.1
  have hK_ge1 : 1 ≤ K := by
    have hL_lt := riemannThetaSaddleL_lt_log (by linarith : 4 ≤ x)
    have hln_le : Real.log x < x := by
      have := Real.add_one_le_exp (Real.log x)
      rw [Real.exp_log hx_pos] at this; linarith
    have : 1 ≤ x / L := (one_le_div (by positivity)).mpr (by linarith)
    linarith [hKb.2.1]
  have hQ_deg : Q.natDegree ≤ 2 * K_max + 1 := by
    have hdegP : P.natDegree ≤ D := by
      dsimp [P]; rw [saddlePhasePolyR_def]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun r hr ↦
        (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.mp hr).2⟩
    dsimp [Q]; rw [Polynomial.truncExpPoly_def]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
    dsimp only [Function.comp_def]
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hdegP).trans
      (by dsimp [K_max]; omega)
  have hE2 := Real.abs_intervalIntegral_poly_eval_mul_exp_neg_half_sq_sub_le hK_pos hη_pos.le
    K_max Q hQ_deg
  have hsK_pos : 0 < Real.sqrt (2 * Real.pi / K) := Real.sqrt_pos.mpr (by positivity)
  have hE2_div : |(∫ u in (-η)..η, Q.eval u * Real.exp (-(K * u ^ 2 / 2))) /
        Real.sqrt (2 * Real.pi / K) -
      ∑ i ∈ Finset.range (K_max + 1), Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i)| ≤
    (Real.exp (-(K * η ^ 2 / 4)) *
      ∑ i ∈ Finset.range (K_max + 1),
        |Q.coeff (2 * i)| * Real.gaussianTailConst (2 * i) / (Real.sqrt K * K ^ i)) /
      Real.sqrt (2 * Real.pi / K) := by
    rw [← mul_div_cancel_left₀ (∑ i ∈ Finset.range (K_max + 1), _) hsK_pos.ne',
      ← sub_div, abs_div, abs_of_pos hsK_pos]
    exact div_le_div_of_nonneg_right hE2 hsK_pos.le
  have hsplit_K : (∑ i ∈ Finset.range (K_max + 1),
        Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i)) =
      (∑ i ∈ Finset.range (3 * N + 1),
        Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i)) +
      (∑ i ∈ Finset.Icc (3 * N + 1) K_max,
        Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i)) := by
    have hK_ge : 3 * N + 1 ≤ K_max := by
      change 3 * N + 1 ≤ (6 * N + 6) * (6 * N + 6); nlinarith
    have hu : Finset.range (K_max + 1) =
        Finset.range (3 * N + 1) ∪ Finset.Icc (3 * N + 1) K_max := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hu, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun i1 hi1 i2 hi2 ↦ by
      have := Finset.mem_range.mp hi1; have := (Finset.mem_Icc.mp hi2).1; omega)]
  have hhigh_i : |∑ i ∈ Finset.Icc (3 * N + 1) K_max,
        Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i)| ≤
      C_high * ((L + 1) ^ K_max / x ^ (N + 1)) := by
    dsimp [C_high]; rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi_b := Finset.mem_Icc.mp hi
    rw [abs_mul, abs_of_pos (Real.gaussianEvenMoment_pos i), abs_div,
      abs_of_pos (pow_pos hK_pos i), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.gaussianEvenMoment_pos i).le
    have hQi := hC_Q i hx1 (by positivity)
      ((inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ L)).trans_eq inv_one)
    have hKi_ge : (x / L) ^ i ≤ K ^ i := pow_le_pow_left₀ (by positivity) hKb.2.1.le i
    calc
      |Q.coeff (2 * i)| / K ^ i
        ≤ (C_Q i * x ^ ((2 * i) / 3)) / (x / L) ^ i :=
          div_le_div₀ (mul_nonneg (hC_Q_nn i) (by positivity)) hQi (by positivity) hKi_ge
      _ = C_Q i * (L ^ i / x ^ (i - (2 * i) / 3)) := by
          rw [div_pow, div_div_eq_mul_div]
          have hx_sp : x ^ i = x ^ ((2 * i) / 3) * x ^ (i - (2 * i) / 3) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hx_sp]
          have hx_ne : x ^ ((2 * i) / 3) ≠ 0 := by positivity
          field_simp [hx_ne]
      _ ≤ C_Q i * ((L + 1) ^ K_max / x ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity : 0 ≤ (L + 1) ^ K_max)
            ((pow_le_pow_left₀ hL_pos.le (by linarith : L ≤ L + 1) i).trans
              (pow_le_pow_right₀ (by linarith) hi_b.2)) (by positivity : 0 < x ^ (N + 1))
            (pow_le_pow_right₀ hx1 (by omega : N + 1 ≤ i - (2 * i) / 3))) (hC_Q_nn i)
  have htail_bd : (Real.exp (-(K * η ^ 2 / 4)) *
        ∑ i ∈ Finset.range (K_max + 1),
          |Q.coeff (2 * i)| * Real.gaussianTailConst (2 * i) / (Real.sqrt K * K ^ i)) /
        Real.sqrt (2 * Real.pi / K) ≤
      C_tail * x ^ K_max * Real.exp (-(1 / 4) * x ^ (1 / 10 : ℝ)) :=
    truncExpPoly_tail_integral_le N hC_Q_nn hC_Q hx16 hL4 hln_10
  have htri := abs_sub_le
    ((∫ u in (-η)..η, Q.eval u * Real.exp (-(K * u ^ 2 / 2))) / Real.sqrt (2 * Real.pi / K))
    (∑ i ∈ Finset.range (K_max + 1), Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i))
    (∑ i ∈ Finset.range (3 * N + 1), Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i))
  have hsub_eq : (∑ i ∈ Finset.range (K_max + 1),
        Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i)) -
      (∑ i ∈ Finset.range (3 * N + 1),
        Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i)) =
      ∑ i ∈ Finset.Icc (3 * N + 1) K_max,
        Real.gaussianEvenMoment i * (Q.coeff (2 * i) / K ^ i) := by
    rw [hsplit_K]; ring
  rw [hsub_eq] at htri
  dsimp [C_high, C_tail, L] at hhigh_i htail_bd ⊢
  linarith

private lemma exists_polylog_isBigO_truncExpPoly_sub_evenMomentSum (N : ℕ) :
    let D := 6 * N + 6
    let J := 6 * N + 6
    ∃ A : ℕ,
      (fun x : ℝ ↦
        (∫ u in (-(x ^ (-(2 / 5 : ℝ))))..(x ^ (-(2 / 5 : ℝ))),
          (Polynomial.truncExpPoly J
            (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹)).eval u *
            Real.exp (-(riemannThetaSaddleK x * u ^ 2 / 2))) /
          Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) -
        ∑ i ∈ Finset.range (3 * N + 1),
          Real.gaussianEvenMoment i *
            ((Polynomial.truncExpPoly J
                (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹)).coeff (2 * i) /
              (riemannThetaSaddleK x) ^ i)) =O[atTop]
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ A / x ^ (N + 1)) := by
  intro D J
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
  choose C_Q hC_Q_nn hC_Q using
    fun i ↦ exists_truncExpPoly_saddlePhasePolyR_coeff_bound D J (2 * i)
  have hlog_o := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  let K_max : ℕ := J * D
  refine ⟨K_max, ?_⟩
  let C_high : ℝ := ∑ i ∈ Finset.Icc (3 * N + 1) K_max, Real.gaussianEvenMoment i * C_Q i
  let C_tail : ℝ := ∑ i ∈ Finset.range (K_max + 1), C_Q i * Real.gaussianTailConst (2 * i)
  have hbound : ∀ᶠ x : ℝ in atTop,
      |(∫ u in (-(x ^ (-(2 / 5 : ℝ))))..(x ^ (-(2 / 5 : ℝ))),
          (Polynomial.truncExpPoly J
            (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹)).eval u *
            Real.exp (-(riemannThetaSaddleK x * u ^ 2 / 2))) /
          Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) -
        ∑ i ∈ Finset.range (3 * N + 1),
          Real.gaussianEvenMoment i *
            ((Polynomial.truncExpPoly J
                (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹)).coeff (2 * i) /
              (riemannThetaSaddleK x) ^ i)| ≤
      C_high * ((riemannThetaSaddleL x + 1) ^ K_max / x ^ (N + 1)) +
        C_tail * x ^ K_max * Real.exp (-(1 / 4) * x ^ (1 / 10 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max X₀ 16), hlog_o.bound one_pos] with x hx hln_10
    exact truncExpPoly_sub_evenMomentSum_pt_bound N hC_Q_nn hC_Q
      ((le_max_right X₀ 16).trans hx) (hX₀ x ((le_max_left X₀ 16).trans hx)) hln_10
  have hC_high_nn : 0 ≤ C_high := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Real.gaussianEvenMoment_pos i).le (hC_Q_nn i)
  have hC_tail_nn : 0 ≤ C_tail := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hC_Q_nn i) (Real.gaussianTailConst_nonneg _)
  have h1 : (fun x : ℝ ↦ C_high * ((riemannThetaSaddleL x + 1) ^ K_max / x ^ (N + 1))) =O[atTop]
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ K_max / x ^ (N + 1)) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left C_high
  have h2 : (fun x : ℝ ↦ C_tail * x ^ K_max * Real.exp (-(1 / 4) * x ^ (1 / 10 : ℝ))) =O[atTop]
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ K_max / x ^ (N + 1)) := by
    have hexp_O := isBigO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 10) (K_max + N + 1)
    refine (((Asymptotics.isBigO_refl (fun x : ℝ ↦ C_tail * x ^ K_max) atTop).mul hexp_O).trans ?_)
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_tail, ?_⟩
    filter_upwards [eventually_ge_atTop (max X₀ 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right X₀ 1).trans hx)
    have hL_nn : 0 ≤ riemannThetaSaddleL x := (riemannThetaSaddleL_pos hx_pos).le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show K_max + N + 1 = K_max + (N + 1) by omega, pow_add]
    have hxK : x ^ K_max * (1 / (x ^ K_max * x ^ (N + 1))) = 1 / x ^ (N + 1) := by
      have hne : x ^ K_max ≠ 0 := by positivity
      field_simp [hne]
    rw [mul_assoc C_tail, hxK]
    refine mul_le_mul_of_nonneg_left ?_ hC_tail_nn
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by linarith)) (by positivity)
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (h1.add h2)
  filter_upwards [hbound, eventually_ge_atTop (max X₀ 1)] with x hbx hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right X₀ 1).trans hx)
  have hL_nn : 0 ≤ riemannThetaSaddleL x := (riemannThetaSaddleL_pos hx_pos).le
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  simpa [neg_mul] using hbx

/-! ### 2. Negative-Binomial Expansion of $K(x)^{-i}$ and Assembly of Rational Series -/

private lemma negBinom_k_slice_eq_asympCoeff {N k : ℕ} (hkN : k ≤ N) {x L : ℝ}
    (hx : 0 < x) (hL : 0 < L) :
    (∑ i ∈ Finset.range (3 * N + 1),
      Real.gaussianEvenMoment i *
        ∑ s ∈ Finset.range (i + 1),
          if i ≤ k + s then
            let t := k + s - i
            (∑ d ∈ Finset.range (2 * i + 1),
              (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) *
              ((saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
                (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ k)))
          else 0) =
      riemannThetaAsympCoeff k L / x ^ k := by
  have hsub_i : Finset.range (3 * k + 1) ⊆ Finset.range (3 * N + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub_i (fun i _ hi_not ↦ by
    have hik : 3 * k < i := by rw [Finset.mem_range] at hi_not; omega
    have hs0 : (∑ s ∈ Finset.range (i + 1),
        if i ≤ k + s then
          let t := k + s - i
          (∑ d ∈ Finset.range (2 * i + 1),
            (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) *
            ((saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
              (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ k)))
        else 0) = 0 := Finset.sum_eq_zero fun s _ ↦ by
      split_ifs with hiks
      · have hd0 : (∑ d ∈ Finset.range (2 * i + 1),
            (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) = 0 :=
          Finset.sum_eq_zero fun d _ ↦ by
            rw [saddleExpBivarCoeff_two_mul_eq_zero_of_lt (by omega : 2 * i < 3 * s)]; simp
        rw [hd0, zero_mul]
      · rfl
    rw [hs0, mul_zero])]
  rw [riemannThetaAsympCoeff_def, riemannThetaAsympNum_def, Polynomial.map_sum,
    Polynomial.eval_finsetSum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub_s : Finset.range (min i (2 * k) + 1) ⊆ Finset.range (i + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_left i (2 * k)))
  rw [← Finset.sum_subset hsub_s (fun s hs hs_not ↦ by
    have hs_gt : 2 * k < s := by
      rw [Finset.mem_range] at hs hs_not
      have : min i (2 * k) < s := by omega
      omega
    split_ifs with hiks
    · have hd0 : (∑ d ∈ Finset.range (2 * i + 1),
          (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) = 0 :=
        Finset.sum_eq_zero fun d _ ↦ by
          rw [saddleExpBivarCoeff_two_mul_eq_zero_of_lt (by omega : 2 * i < 3 * s)]; simp
      rw [hd0, zero_mul]
    · rfl)]
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.map_sum, Polynomial.eval_finsetSum]
  have hgm : Real.gaussianEvenMoment i =
      (algebraMap ℚ ℝ (((2 * i).factorial : ℚ) / ((2 : ℚ) ^ i * (i.factorial : ℚ)))) := by
    rw [Real.gaussianEvenMoment_def]; simp only [eq_ratCast]; push_cast; rfl
  rw [hgm, mul_div_assoc, mul_div_assoc]
  congr 1
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ min i (2 * k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  split_ifs with hiks
  · set t : ℕ := k + s - i
    have hit_le : i + t ≤ 3 * k := by omega
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_monomial,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial]
    have hd_pow : (∑ d ∈ Finset.range (2 * i + 1),
          (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) * L ^ (2 * i) =
        ∑ d ∈ Finset.range (2 * i + 1),
          (algebraMap ℚ ℝ (saddleExpBivarCoeff (2 * i) s d)) * L ^ (2 * i - d) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_le : d ≤ 2 * i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hL_sp : L ^ (2 * i) = L ^ d * L ^ (2 * i - d) := by
        rw [← pow_add, Nat.add_sub_of_le hd_le]
      rw [hL_sp, inv_pow]
      have hLd_ne : L ^ d ≠ 0 := pow_ne_zero d hL.ne'
      simp only [eq_ratCast]
      field_simp [hLd_ne]
    have hLp1_sp : (L + 1) ^ (3 * k) = (L + 1) ^ (i + t) * (L + 1) ^ (3 * k - (i + t)) := by
      rw [← pow_add, Nat.add_sub_of_le hit_le]
    have hL2 : L ^ (2 * (i + t)) = L ^ (2 * i) * L ^ (2 * t) := by
      rw [Nat.mul_add, pow_add]
    rw [hL2, show (∑ d ∈ Finset.range (2 * i + 1),
          (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) *
          ((saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
            (L ^ (2 * i) * L ^ (2 * t) / ((L + 1) ^ (i + t) * x ^ k))) =
        ((saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t) *
          ((∑ d ∈ Finset.range (2 * i + 1),
            (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) * L ^ (2 * i)) *
          L ^ (2 * t) / ((L + 1) ^ (i + t) * x ^ k) by ring,
      hd_pow, hLp1_sp]
    have hden1 : (L + 1) ^ (i + t) ≠ 0 := by positivity
    have hden2 : (L + 1) ^ (3 * k - (i + t)) ≠ 0 := by positivity
    have hx_ne : x ^ k ≠ 0 := pow_ne_zero k hx.ne'
    simp only [eq_ratCast]
    push_cast
    field_simp [hden1, hden2, hx_ne]
  · simp

private noncomputable def negBinomFullSum (N : ℕ) (x L : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (3 * N + 1),
    Real.gaussianEvenMoment i *
      ∑ s ∈ Finset.range (i + 1),
        (∑ d ∈ Finset.range (2 * i + 1),
          (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) *
        ∑ t ∈ Finset.range (N + 1),
          (saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
            (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ (i - s + t)))

private noncomputable def negBinomLowSum (N : ℕ) (x L : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (3 * N + 1),
    Real.gaussianEvenMoment i *
      ∑ s ∈ Finset.range (i + 1),
        (∑ d ∈ Finset.range (2 * i + 1),
          (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) *
        ∑ t ∈ Finset.range (N + 1),
          if i - s + t ≤ N then
            (saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
              (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ (i - s + t)))
          else 0

private lemma evenMomentSum_negBinom_low_eq_asympSum (N : ℕ) {x L : ℝ} (hx : 0 < x) (hL : 0 < L) :
    negBinomLowSum N x L =
      ∑ k ∈ Finset.range (N + 1), riemannThetaAsympCoeff k L / x ^ k := by
  dsimp only [negBinomLowSum]
  have hinner_t : ∀ i ≤ 3 * N, ∀ s ≤ i,
      (∑ t ∈ Finset.range (N + 1),
        if i - s + t ≤ N then
          (saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
            (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ (i - s + t)))
        else 0) =
      ∑ k ∈ Finset.range (N + 1),
        if i ≤ k + s then
          let t := k + s - i
          (saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
            (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ k))
        else 0 := by
    intro i _ s hsi
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ ↦ i - s + t)
      (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega)
      (fun t₁ _ t₂ _ h ↦ by omega)
      (fun k hk ↦ ⟨k + s - i, by
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega, by
        simp only [Finset.mem_filter] at hk; omega⟩)
      (fun t _ ↦ by
        have ht_eq : i - s + t + s - i = t := by omega
        dsimp only; rw [ht_eq])
  trans ∑ k ∈ Finset.range (N + 1),
    ∑ i ∈ Finset.range (3 * N + 1),
      Real.gaussianEvenMoment i *
        ∑ s ∈ Finset.range (i + 1),
          if i ≤ k + s then
            let t := k + s - i
            (∑ d ∈ Finset.range (2 * i + 1),
              (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) *
              ((saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
                (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ k)))
          else 0
  · trans ∑ i ∈ Finset.range (3 * N + 1),
      ∑ k ∈ Finset.range (N + 1),
        Real.gaussianEvenMoment i *
          ∑ s ∈ Finset.range (i + 1),
            if i ≤ k + s then
              let t := k + s - i
              (∑ d ∈ Finset.range (2 * i + 1),
                (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) *
                ((saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
                  (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ k)))
            else 0
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      trans ∑ s ∈ Finset.range (i + 1),
        ∑ k ∈ Finset.range (N + 1),
          if i ≤ k + s then
            let t := k + s - i
            (∑ d ∈ Finset.range (2 * i + 1),
              (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) *
              ((saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
                (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ k)))
          else 0
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [hinner_t i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      · exact Finset.sum_comm
    · exact Finset.sum_comm
  · exact Finset.sum_congr rfl fun k hk ↦
      negBinom_k_slice_eq_asympCoeff (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hx hL

private lemma evenMomentTerm_sub_negBinomTerm_eq (N i : ℕ) {x : ℝ}
    (hx_pos : 0 < x) (hL_pos : 0 < riemannThetaSaddleL x) :
    let L := riemannThetaSaddleL x
    let K := riemannThetaSaddleK x
    let v : ℝ := 3 * L ^ 2 / (4 * (L + 1) * x)
    Real.gaussianEvenMoment i *
        ((∑ s ∈ Finset.range (i + 1),
          (∑ d ∈ Finset.range (2 * i + 1),
            (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) * x ^ s) / K ^ i) -
      Real.gaussianEvenMoment i *
        ∑ s ∈ Finset.range (i + 1),
          (∑ d ∈ Finset.range (2 * i + 1),
            (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) *
          ∑ t ∈ Finset.range (N + 1),
            (saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
              (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ (i - s + t))) =
    Real.gaussianEvenMoment i *
      ((∑ s ∈ Finset.range (i + 1),
        (∑ d ∈ Finset.range (2 * i + 1),
          (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) *
          (x ^ s * (L ^ 2 / ((L + 1) * x)) ^ i)) *
        (((1 + (-v)) ^ i)⁻¹ - Real.invPowTaylorPoly i N (-v))) := by
  intro L K v
  have hK_inv : ∀ i : ℕ, K ^ i = (((L + 1) * x / L ^ 2) * (1 - v)) ^ i := fun i ↦ by
    congr 1; dsimp [K, v, L]; rw [riemannThetaSaddleK_eq_div hx_pos]
    have hL_ne : riemannThetaSaddleL x ≠ 0 := hL_pos.ne'
    have hLp1_ne : riemannThetaSaddleL x + 1 ≠ 0 := by positivity
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp [hL_ne, hLp1_ne, hx_ne]; ring
  have hinv_poly_eq : ∀ i : ℕ,
      Real.invPowTaylorPoly i N (-v) =
        ∑ t ∈ Finset.range (N + 1),
          (saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t * (L ^ 2 / ((L + 1) * x)) ^ t := by
    intro i
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · rw [Real.invPowTaylorPoly_zero_left, Finset.sum_eq_single 0
        (fun t _ ht0 ↦ by rw [saddleNegBinomRat_def]; simp [ht0])
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ N))))]
      simp [saddleNegBinomRat_def]
    · rw [Real.invPowTaylorPoly_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hrat : (saddleNegBinomRat i t : ℝ) = ((i + t - 1).choose t : ℝ) := by
        rw [saddleNegBinomRat_def]; simp only [hi_pos.ne', ↓reduceIte]
        push_cast; congr 2; omega
      have hsign : (-1 : ℝ) ^ t * (-v) ^ t = v ^ t := by
        rw [← mul_pow, show (-1 : ℝ) * -v = v by ring]
      have hv_eq : v = (3 / 4 : ℝ) * (L ^ 2 / ((L + 1) * x)) := by
        dsimp [v]
        have hLp1 : L + 1 ≠ 0 := by positivity
        field_simp [hLp1, hx_pos.ne']
      rw [hrat, show (-1 : ℝ) ^ t * ↑((i + t - 1).choose t) * (-v) ^ t =
        ↑((i + t - 1).choose t) * ((-1 : ℝ) ^ t * (-v) ^ t) by ring, hsign, hv_eq, mul_pow]
      ring
  have hKi_inv : (K ^ i)⁻¹ = (L ^ 2 / ((L + 1) * x)) ^ i * ((1 - v) ^ i)⁻¹ := by
    rw [hK_inv i, mul_pow, mul_inv, ← inv_pow, inv_div]
  have hrew_i : Real.gaussianEvenMoment i *
        ((∑ s ∈ Finset.range (i + 1),
          (∑ d ∈ Finset.range (2 * i + 1),
            (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) * x ^ s) / K ^ i) -
      Real.gaussianEvenMoment i *
        ∑ s ∈ Finset.range (i + 1),
          (∑ d ∈ Finset.range (2 * i + 1),
            (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) *
          ∑ t ∈ Finset.range (N + 1),
            (saddleNegBinomRat i t : ℝ) * (3 / 4 : ℝ) ^ t *
              (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ (i - s + t))) =
    Real.gaussianEvenMoment i *
      ((∑ s ∈ Finset.range (i + 1),
        (∑ d ∈ Finset.range (2 * i + 1),
          (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) *
          (x ^ s * (L ^ 2 / ((L + 1) * x)) ^ i)) *
        (((1 + (-v)) ^ i)⁻¹ - Real.invPowTaylorPoly i N (-v))) := by
    rw [← mul_sub]
    congr 1
    rw [div_eq_mul_inv, hKi_inv, hinv_poly_eq i, show 1 + -v = 1 - v by ring, mul_sub,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ by ring
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsi : s ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hx_sp : x ^ i = x ^ s * x ^ (i - s) := by rw [← pow_add, Nat.add_sub_of_le hsi]
      rw [div_pow (L ^ 2), div_pow (L ^ 2), mul_pow (L + 1) x, mul_pow (L + 1) x, hx_sp,
        pow_add x (i - s) t, Nat.mul_add 2 i t, pow_add L (2 * i) (2 * t), pow_mul L 2 i,
        pow_mul L 2 t, pow_add (L + 1) i t]
      have hxs_ne : x ^ s ≠ 0 := by positivity
      have hxis_ne : x ^ (i - s) ≠ 0 := by positivity
      have hxt_ne : x ^ t ≠ 0 := by positivity
      have hLi : (L + 1) ^ i ≠ 0 := by positivity
      have hLt : (L + 1) ^ t ≠ 0 := by positivity
      field_simp [hxs_ne, hxis_ne, hxt_ne, hLi, hLt]
  exact hrew_i

private lemma evenMomentSum_sub_negBinomApprox_le (N : ℕ) {C_inv : ℕ → ℝ}
    (hC_inv_nn : ∀ i, 0 ≤ C_inv i)
    (hC_inv : ∀ i, ∀ {u : ℝ}, |u| ≤ 1 / 2 →
      |((1 + u) ^ i)⁻¹ - Real.invPowTaylorPoly i N u| ≤ C_inv i * |u| ^ (N + 1))
    {x : ℝ} (hx1 : 1 ≤ x) (hL4 : 4 ≤ riemannThetaSaddleL x)
    (hv_le_half : |-(3 * (riemannThetaSaddleL x) ^ 2 / (4 * (riemannThetaSaddleL x + 1) * x))| ≤
      1 / 2) :
    let D := 6 * N + 6
    let J := 6 * N + 6
    let L := riemannThetaSaddleL x
    let B_s : ℕ → ℕ → ℝ := fun i s ↦
      ∑ d ∈ Finset.range (2 * i + 1), |(saddleExpBivarCoeff (2 * i) s d : ℝ)|
    |(∑ i ∈ Finset.range (3 * N + 1),
        Real.gaussianEvenMoment i *
          ((Polynomial.truncExpPoly J (saddlePhasePolyR D x L⁻¹)).coeff (2 * i) /
            (riemannThetaSaddleK x) ^ i)) -
      negBinomFullSum N x L| ≤
    (∑ i ∈ Finset.range (3 * N + 1),
      Real.gaussianEvenMoment i * (∑ s ∈ Finset.range (i + 1), B_s i s) * C_inv i) *
      ((L + 1) ^ (8 * N + 2) / x ^ (N + 1)) := by
  intro D J L B_s
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < L := by linarith
  set K : ℝ := riemannThetaSaddleK x
  set Q : ℝ[X] := Polynomial.truncExpPoly J (saddlePhasePolyR D x L⁻¹)
  let v : ℝ := 3 * L ^ 2 / (4 * (L + 1) * x)
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hv_le_Lx : v ≤ (L + 1) / x := by
    dsimp [v]; rw [div_le_div_iff₀ (by positivity) hx_pos]; nlinarith
  have hQ_coeff : ∀ i ≤ 3 * N, Q.coeff (2 * i) =
      ∑ s ∈ Finset.range (i + 1),
        (∑ d ∈ Finset.range (2 * i + 1),
          (saddleExpBivarCoeff (2 * i) s d : ℝ) * (L⁻¹) ^ d) * x ^ s := by
    intro i hi; dsimp [Q]
    rw [truncExpPoly_saddlePhasePolyR_coeff_eq (by dsimp [D]; omega) (by dsimp [J]; omega)]
    have hsub : Finset.range (i + 1) ⊆ Finset.range (2 * i + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub (fun s _ hs_not ↦ by
      have his : i < s := by rw [Finset.mem_range] at hs_not; omega
      exact Finset.sum_eq_zero fun d _ ↦ by
        rw [saddleExpBivarCoeff_two_mul_eq_zero_of_lt (by omega : 2 * i < 3 * s)]; simp)]
    exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
  dsimp only [negBinomFullSum]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ 3 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hQ_coeff i hi_le]
  have hrew_i := evenMomentTerm_sub_negBinomTerm_eq N i hx_pos hL_pos
  rw [hrew_i, abs_mul, abs_of_pos (Real.gaussianEvenMoment_pos i), abs_mul]
  have hinv_err : |((1 + -v) ^ i)⁻¹ - Real.invPowTaylorPoly i N (-v)| ≤
      C_inv i * ((L + 1) / x) ^ (N + 1) := by
    have h1 := hC_inv i hv_le_half
    dsimp [v, L] at h1 ⊢
    exact h1.trans (by
      rw [abs_neg, abs_of_pos hv_pos]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_pos.le hv_le_Lx (N + 1)) (hC_inv_nn i))
  have hsum_s_bd : |∑ s ∈ Finset.range (i + 1),
      (∑ d ∈ Finset.range (2 * i + 1),
        (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) *
        (x ^ s * (L ^ 2 / ((L + 1) * x)) ^ i)| ≤
      (∑ s ∈ Finset.range (i + 1), B_s i s) * (L + 1) ^ i := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
    have hsi : s ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [abs_mul, abs_of_pos (by positivity : 0 < x ^ s * (L ^ 2 / ((L + 1) * x)) ^ i)]
    have hd_bd : |∑ d ∈ Finset.range (2 * i + 1),
        (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d| ≤ B_s i s := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
      rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hL_pos)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (by positivity)
          ((inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ L)).trans_eq inv_one))
    have hxL_bd : x ^ s * (L ^ 2 / ((L + 1) * x)) ^ i ≤ (L + 1) ^ i := by
      have h1 : x ^ s ≤ x ^ i := pow_le_pow_right₀ hx1 hsi
      have h2 : L ^ 2 ≤ (L + 1) ^ 2 := pow_le_pow_left₀ hL_pos.le (by linarith) 2
      calc
        x ^ s * (L ^ 2 / ((L + 1) * x)) ^ i
          ≤ x ^ i * (((L + 1) ^ 2 / ((L + 1) * x)) ^ i) :=
            mul_le_mul h1 (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right h2 (by positivity)) i) (by positivity) (by positivity)
        _ = (L + 1) ^ i := by
            have hsimp : (L + 1) ^ 2 / ((L + 1) * x) = (L + 1) / x := by
              have hne : L + 1 ≠ 0 := by positivity
              field_simp [hne]
            rw [hsimp, div_pow, mul_div_cancel₀ _ (by positivity)]
    exact mul_le_mul hd_bd hxL_bd (by positivity) (by dsimp [B_s]; positivity)
  calc
    Real.gaussianEvenMoment i *
        (|∑ s ∈ Finset.range (i + 1),
            (∑ d ∈ Finset.range (2 * i + 1),
              (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d) *
              (x ^ s * (L ^ 2 / ((L + 1) * x)) ^ i)| *
          |((1 + -v) ^ i)⁻¹ - Real.invPowTaylorPoly i N (-v)|)
      ≤ Real.gaussianEvenMoment i *
          (((∑ s ∈ Finset.range (i + 1), B_s i s) * (L + 1) ^ i) *
            (C_inv i * ((L + 1) / x) ^ (N + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsum_s_bd hinv_err (abs_nonneg _) (by dsimp [B_s]; positivity))
          (Real.gaussianEvenMoment_pos i).le
    _ = Real.gaussianEvenMoment i * (∑ s ∈ Finset.range (i + 1), B_s i s) * C_inv i *
          ((L + 1) ^ (i + N + 1) / x ^ (N + 1)) := by
        rw [div_pow, pow_add]; ring
    _ ≤ Real.gaussianEvenMoment i * (∑ s ∈ Finset.range (i + 1), B_s i s) * C_inv i *
          ((L + 1) ^ (8 * N + 2) / x ^ (N + 1)) := by
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
            (by positivity)) ?_
        exact mul_nonneg (mul_nonneg (Real.gaussianEvenMoment_pos i).le
          (Finset.sum_nonneg fun _ _ ↦ by dsimp [B_s]; positivity)) (hC_inv_nn i)

private lemma negBinomApprox_sub_low_le (N : ℕ) {x L : ℝ} (hx1 : 1 ≤ x) (hL4 : 4 ≤ L) :
    let B_s : ℕ → ℕ → ℝ := fun i s ↦
      ∑ d ∈ Finset.range (2 * i + 1), |(saddleExpBivarCoeff (2 * i) s d : ℝ)|
    |negBinomFullSum N x L - negBinomLowSum N x L| ≤
    (∑ i ∈ Finset.range (3 * N + 1),
      Real.gaussianEvenMoment i * ∑ s ∈ Finset.range (i + 1),
        B_s i s * ∑ t ∈ Finset.range (N + 1), |(saddleNegBinomRat i t : ℝ)|) *
      ((L + 1) ^ (8 * N + 2) / x ^ (N + 1)) := by
  intro B_s
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < L := by linarith
  dsimp only [negBinomFullSum, negBinomLowSum]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ 3 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← mul_sub, abs_mul, abs_of_pos (Real.gaussianEvenMoment_pos i), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.gaussianEvenMoment_pos i).le
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  have hd_bd : |∑ d ∈ Finset.range (2 * i + 1),
      (saddleExpBivarCoeff (2 * i) s d : ℝ) * L⁻¹ ^ d| ≤ B_s i s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hL_pos)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (by positivity)
        ((inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ L)).trans_eq inv_one))
  refine mul_le_mul hd_bd ?_ (abs_nonneg _) (by dsimp [B_s]; positivity)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
  have ht_le : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  split_ifs with hleN
  · rw [sub_self, abs_zero]; positivity
  · rw [sub_zero, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 / 4 : ℝ) ^ t),
      abs_of_pos (by positivity :
        (0 : ℝ) < L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ (i - s + t)))]
    have h34 : (3 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hfrac : L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ (i - s + t)) ≤
        (L + 1) ^ (8 * N + 2) / x ^ (N + 1) := by
      have hnum : L ^ (2 * (i + t)) ≤ (L + 1) ^ (i + t) * (L + 1) ^ (8 * N + 2) := by
        calc
          L ^ (2 * (i + t)) ≤ (L + 1) ^ (2 * (i + t)) :=
            pow_le_pow_left₀ hL_pos.le (by linarith) _
          _ = (L + 1) ^ (i + t) * (L + 1) ^ (i + t) := by rw [Nat.two_mul, pow_add]
          _ ≤ (L + 1) ^ (i + t) * (L + 1) ^ (8 * N + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
      have hden : (L + 1) ^ (i + t) * x ^ (N + 1) ≤
          (L + 1) ^ (i + t) * x ^ (i - s + t) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
      calc
        L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ (i - s + t))
          ≤ ((L + 1) ^ (i + t) * (L + 1) ^ (8 * N + 2)) /
              ((L + 1) ^ (i + t) * x ^ (N + 1)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (L + 1) ^ (8 * N + 2) / x ^ (N + 1) := mul_div_mul_left _ _ (by positivity)
    calc
      |(saddleNegBinomRat i t : ℝ)| * (3 / 4 : ℝ) ^ t *
          (L ^ (2 * (i + t)) / ((L + 1) ^ (i + t) * x ^ (i - s + t)))
        ≤ |(saddleNegBinomRat i t : ℝ)| * 1 * ((L + 1) ^ (8 * N + 2) / x ^ (N + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h34 (abs_nonneg _)) hfrac
            (by positivity) (by positivity)
      _ = |(saddleNegBinomRat i t : ℝ)| * ((L + 1) ^ (8 * N + 2) / x ^ (N + 1)) := by ring

private lemma exists_polylog_isBigO_evenMomentSum_sub_asymp (N : ℕ) :
    let D := 6 * N + 6
    let J := 6 * N + 6
    ∃ A : ℕ,
      (fun x : ℝ ↦
        (∑ i ∈ Finset.range (3 * N + 1),
          Real.gaussianEvenMoment i *
            ((Polynomial.truncExpPoly J
                (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹)).coeff (2 * i) /
              (riemannThetaSaddleK x) ^ i)) -
        ∑ k ∈ Finset.range (N + 1),
          riemannThetaAsympCoeff k (riemannThetaSaddleL x) / x ^ k) =O[atTop]
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ A / x ^ (N + 1)) := by
  intro D J
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
  choose C_inv hC_inv_nn hC_inv using
    fun i ↦ Real.exists_abs_one_add_inv_pow_sub_invPowTaylorPoly_le i N
  have hv_t0 : Tendsto (fun x : ℝ ↦ (3 : ℝ) * Real.log x / (4 * x)) atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).const_mul (3 / 4 : ℝ)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_one]; ring
  let B_s : ℕ → ℕ → ℝ := fun i s ↦
    ∑ d ∈ Finset.range (2 * i + 1), |(saddleExpBivarCoeff (2 * i) s d : ℝ)|
  let C_rem1 : ℝ := ∑ i ∈ Finset.range (3 * N + 1),
    Real.gaussianEvenMoment i * (∑ s ∈ Finset.range (i + 1), B_s i s) * C_inv i
  let C_rem2 : ℝ := ∑ i ∈ Finset.range (3 * N + 1),
    Real.gaussianEvenMoment i * ∑ s ∈ Finset.range (i + 1),
      B_s i s * ∑ t ∈ Finset.range (N + 1), |(saddleNegBinomRat i t : ℝ)|
  refine ⟨8 * N + 2, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_rem1 + C_rem2, ?_⟩
  filter_upwards [eventually_ge_atTop (max X₀ 16),
    (tendsto_order.mp hv_t0).2 (1 / 2) (by norm_num)] with x hx hv_lt
  have hx16 : 16 ≤ x := (le_max_right X₀ 16).trans hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L : ℝ := riemannThetaSaddleL x
  have hL4 : 4 ≤ L := hX₀ x ((le_max_left X₀ 16).trans hx)
  have hL_pos : 0 < L := by linarith
  have hL_lt : L < Real.log x := riemannThetaSaddleL_lt_log (by linarith)
  have hv_le_half : |-(3 * L ^ 2 / (4 * (L + 1) * x))| ≤ 1 / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    have h1 : 3 * L ^ 2 / (4 * (L + 1) * x) ≤ 3 * L / (4 * x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : 3 * L / (4 * x) < 3 * Real.log x / (4 * x) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    linarith
  rw [← evenMomentSum_negBinom_low_eq_asympSum N hx_pos hL_pos,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hrem1 := evenMomentSum_sub_negBinomApprox_le N hC_inv_nn hC_inv hx1 hL4 hv_le_half
  have hrem2 := negBinomApprox_sub_low_le N hx1 hL4
  have htri := abs_sub_le
    (∑ i ∈ Finset.range (3 * N + 1),
      Real.gaussianEvenMoment i *
        ((Polynomial.truncExpPoly J (saddlePhasePolyR D x L⁻¹)).coeff (2 * i) /
          (riemannThetaSaddleK x) ^ i))
    (negBinomFullSum N x L)
    (negBinomLowSum N x L)
  linarith

/-! ### 3. Main Theorems: Sharp All-Orders Saddle-Point Expansion for $F(x)$ -/

private lemma exists_polylog_isBigO_riemannThetaMoment_asymp (N : ℕ) :
    ∃ A : ℕ,
      (fun x : ℝ ↦
        riemannThetaMoment x / riemannThetaPrefactor x -
          ∑ k ∈ Finset.range (N + 1),
            riemannThetaAsympCoeff k (riemannThetaSaddleL x) / x ^ k) =O[atTop]
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ A / x ^ (N + 1)) := by
  obtain ⟨A₁, hO₃⟩ := exists_polylog_isBigO_truncExpPoly_sub_evenMomentSum N
  obtain ⟨A₂, hO₄⟩ := exists_polylog_isBigO_evenMomentSum_sub_asymp N
  let A := max A₁ A₂
  refine ⟨A, ?_⟩
  have h1_to_A : (fun x : ℝ ↦ 1 / x ^ (N + 1)) =O[atTop]
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ A / x ^ (N + 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by linarith)) (by positivity)
  have hmono_A : ∀ B ≤ A,
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ B / x ^ (N + 1)) =O[atTop]
        (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ A / x ^ (N + 1)) := fun B hBA ↦ by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) hBA) (by positivity)
  have hO₁ := (isBigO_riemannThetaMoment_sub_leadMoment N).trans h1_to_A
  have hO₂ := (isBigO_leadMoment_sub_saddleWindow N).trans h1_to_A
  have hO₂b := (isBigO_saddleWindow_sub_truncExpPoly N).trans h1_to_A
  have hO₃' := hO₃.trans (hmono_A A₁ (le_max_left A₁ A₂))
  have hO₄' := hO₄.trans (hmono_A A₂ (le_max_right A₁ A₂))
  refine (((hO₁.add hO₂).add hO₂b).add hO₃' |>.add hO₄').congr_left fun x ↦ ?_
  ring

private lemma tendsto_polylog_saddleL_div_rpow_zero (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ A / x ^ δ) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le (Nat.zero_le A) with rfl | hA_pos
  · refine (tendsto_rpow_neg_atTop hδ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [Real.rpow_neg hx.le]
  · have hlog_o := isLittleO_log_rpow_atTop (show 0 < δ / (2 * (A : ℝ)) by positivity)
    have h1 := tendsto_rpow_neg_atTop (show 0 < δ / 2 by positivity) |>.const_mul ((2 : ℝ) ^ A)
    rw [mul_zero] at h1
    refine squeeze_zero' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      have := riemannThetaSaddleL_pos hx
      positivity) (by
      filter_upwards [eventually_ge_atTop 4, hlog_o.bound one_pos] with x hx4 hln
      have hx0 : 0 < x := by linarith
      have hx1 : 1 ≤ x := by linarith
      have hL_lt := riemannThetaSaddleL_lt_log hx4
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hln
      have hLA : riemannThetaSaddleL x + 1 ≤ 2 * x ^ (δ / (2 * (A : ℝ))) := by
        have hge1 : 1 ≤ x ^ (δ / (2 * (A : ℝ))) := Real.one_le_rpow hx1 (by positivity)
        linarith
      calc
        (riemannThetaSaddleL x + 1) ^ A / x ^ δ
          ≤ (2 * x ^ (δ / (2 * (A : ℝ)))) ^ A / x ^ δ :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by linarith [riemannThetaSaddleL_pos hx0]) hLA A) (by positivity)
        _ = (2 : ℝ) ^ A * x ^ (-(δ / 2)) := by
            rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]
            have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
            rw [show δ / (2 * (A : ℝ)) * (A : ℝ) = δ / 2 by field_simp [hA_ne],
              mul_div_assoc, ← Real.rpow_sub hx0]
            congr 2; ring) h1

/-- **All-Orders Saddle-Point Asymptotic Expansion for $F(x)$**:
for every $M \in \mathbb{N}$,
$$\frac{\mathrm{riemannThetaMoment}(x)}{\mathrm{riemannThetaPrefactor}(x)} -
  \sum_{k = 0}^M \frac{\mathrm{riemannThetaAsympCoeff}\,k\,(\mathrm{riemannThetaSaddleL}\,x)}{x^k}
  = O\!\left(\frac{(\mathrm{riemannThetaSaddleL}\,x + 1)^{M + 1}}{x^{M + 1}}\right)$$
as $x \to +\infty$. -/
theorem isBigO_riemannThetaMoment_asymp (M : ℕ) :
    (fun x : ℝ ↦
      riemannThetaMoment x / riemannThetaPrefactor x -
        ∑ k ∈ Finset.range (M + 1),
          riemannThetaAsympCoeff k (riemannThetaSaddleL x) / x ^ k) =O[atTop]
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)) := by
  obtain ⟨A, hO_next⟩ := exists_polylog_isBigO_riemannThetaMoment_asymp (M + 1)
  obtain ⟨C_b, hC_b, hb_le⟩ := exists_abs_riemannThetaAsympCoeff_le (M + 1)
  have hnext_small :
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ A / x ^ (M + 2)) =O[atTop]
        (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)) := by
    have ht0 := tendsto_polylog_saddleL_div_rpow_zero A one_pos
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp ht0).2 1 one_pos] with x hx hlt1
    have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx
    rw [Real.rpow_one] at hlt1
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show M + 2 = (M + 1) + 1 by omega, pow_succ, ← div_div, div_eq_mul_inv]
    have h1 : (riemannThetaSaddleL x + 1) ^ A / x ^ (M + 1) * x⁻¹ =
        ((riemannThetaSaddleL x + 1) ^ A / x) * (1 / x ^ (M + 1)) := by ring
    rw [h1]
    calc
      ((riemannThetaSaddleL x + 1) ^ A / x) * (1 / x ^ (M + 1))
        ≤ 1 * ((riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)) :=
          mul_le_mul hlt1.le
            (div_le_div_of_nonneg_right (one_le_pow₀ (by linarith)) (by positivity))
            (by positivity) zero_le_one
      _ = (riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1) := one_mul _
  have hterm_O :
      (fun x : ℝ ↦ riemannThetaAsympCoeff (M + 1) (riemannThetaSaddleL x) / x ^ (M + 1)) =O[atTop]
        (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_b, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < x ^ (M + 1)),
      Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hb_le _ hL.le) (by positivity)
  refine ((hO_next.trans hnext_small).add hterm_O).congr_left fun x ↦ ?_
  rw [Finset.sum_range_succ (n := M + 1)]
  ring

/-- Little-$o$ form of the all-orders saddle-point expansion of `riemannThetaMoment`. -/
theorem isLittleO_riemannThetaMoment_asymp (M : ℕ) :
    (fun x : ℝ ↦
      riemannThetaMoment x / riemannThetaPrefactor x -
        ∑ k ∈ Finset.range (M + 1),
          riemannThetaAsympCoeff k (riemannThetaSaddleL x) / x ^ k) =o[atTop]
      (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ M / x ^ M) := by
  refine (isBigO_riemannThetaMoment_asymp M).trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with x hx h0
    have hL := riemannThetaSaddleL_pos hx
    exact absurd h0 (by positivity))]
  have ht0 := tendsto_polylog_saddleL_div_rpow_zero 1 one_pos
  refine ht0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx
  rw [Real.rpow_one, pow_one, pow_succ, pow_succ]
  have hLM_ne : (riemannThetaSaddleL x + 1) ^ M ≠ 0 := by positivity
  have hxM_ne : x ^ M ≠ 0 := by positivity
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp [hLM_ne, hxM_ne, hx_ne]

/-- Power-saving remainder form $O\bigl(x^{-(M + 1 - \varepsilon)}\bigr)$ ($\varepsilon > 0$) of
the all-orders saddle-point expansion of `riemannThetaMoment`. -/
theorem isBigO_riemannThetaMoment_asymp_rpow (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦
      riemannThetaMoment x / riemannThetaPrefactor x -
        ∑ k ∈ Finset.range (M + 1),
          riemannThetaAsympCoeff k (riemannThetaSaddleL x) / x ^ k) =O[atTop]
      (fun x : ℝ ↦ x ^ (-((M + 1 : ℝ) - ε))) := by
  refine (isBigO_riemannThetaMoment_asymp M).trans ?_
  have ht0 := tendsto_polylog_saddleL_div_rpow_zero (M + 1) hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp ht0).2 1 one_pos] with x hx hlt1
  have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx
  rw [one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  have hrew : x ^ (-((M + 1 : ℝ) - ε)) = x ^ ε / x ^ (M + 1) := by
    rw [show -((M + 1 : ℝ) - ε) = ε - ((M + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_sub hx, Real.rpow_natCast]
  rw [hrew]
  have hle : (riemannThetaSaddleL x + 1) ^ (M + 1) ≤ x ^ ε :=
    (div_le_one (Real.rpow_pos_of_pos hx ε)).mp hlt1.le
  exact div_le_div_of_nonneg_right hle (by positivity)

/-- Leading asymptotic equivalence `riemannThetaMoment x / riemannThetaPrefactor x → 1` as
`x → +∞`. -/
theorem tendsto_riemannThetaMoment_div_prefactor :
    Tendsto (fun x : ℝ ↦ riemannThetaMoment x / riemannThetaPrefactor x) atTop (𝓝 1) := by
  have ho : (fun x : ℝ ↦ riemannThetaMoment x / riemannThetaPrefactor x - 1) =o[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine (isLittleO_riemannThetaMoment_asymp 0).congr'
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ by simp)
    dsimp only
    rw [Finset.range_one, Finset.sum_singleton, riemannThetaAsympCoeff_zero, pow_zero, div_one]
  have ht := ho.tendsto_div_nhds_zero
  simp only [div_one] at ht
  simpa using ht.add_const (1 : ℝ)

end
