/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Asymptotics

import Mathlib.Analysis.PSeriesComplex
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.MellinTransform.UpperTail
import TauCeti.NumberTheory.AbelSummation
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Kalmár's $\Omega$-Theorem for Ordered Factorizations

This module proves the existence of off-real complex roots of $\zeta(s) = 2$ arbitrarily close to
the critical line $\mathrm{Re}(s) = \rho$ (where $\rho$ is Kalmár's constant `Real.kalmarConstant`)
via Dirichlet's simultaneous Diophantine approximation theorem and Rouché's theorem, and combines
these roots with analytic continuation of the upper Mellin integral of the remainder term to
establish **Kalmár's $\Omega$-theorem**: no power-saving error bound $O(x^{\rho - \varepsilon})$
with $\varepsilon > 0$ holds in Kalmár's asymptotic formula, proved under standard Lean axioms.

## Main results

- `PaperLib.Real.exists_riemannZeta_eq_two_re_gt`: for every $\varepsilon > 0$, there exists
  $s \in \mathbb{C}$ with $\rho - \varepsilon < \mathrm{Re}(s)$, $s \ne \rho$, and $\zeta(s) = 2$.
- `PaperLib.Real.not_exists_pos_kalmarSum_sub_isBigO`: there is no $\varepsilon > 0$ such that
  $G(x) - C_\rho x^\rho = O(x^{\rho - \varepsilon})$ as $x \to \infty$.

## References

* L. Kalmár, *Über die mittlere Anzahl der Produktdarstellungen der Zahlen (Erste Mitteilung)*
  (1931), Acta Sci. Math. (Szeged) 5, 95--107.
* E. Hille, *A problem in "Factorisatio Numerorum"* (1936), Acta Arith. 2, 134--144.
* [E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*][Titchmarsh1986] (1986), 2nd ed.,
  Oxford University Press, Oxford, Chapter XI, ISBN 0-19-853369-1.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (1995), Cambridge
  Studies in Advanced Mathematics 46, Cambridge University Press, Cambridge, Chapter II.1,
  ISBN 0-521-41261-7.

## Tags

Kalmár's constant, ordered factorizations, Omega theorem, Riemann zeta function, Rouché's theorem
-/

public section

open Filter Set Finset
open scoped Topology _root_.Real

namespace PaperLib.Real

open _root_.Real (kalmarConstant one_lt_kalmarConstant riemannZeta_kalmarConstant
  deriv_riemannZeta_kalmarConstant_re_lt_zero kalmarSum kalmarSum_def kalmarSum_isBigO_rpow
  kalmarAsympConst riemannZeta_ne_two_of_le_re_ne rpow_nonneg rpow_le_rpow_of_exponent_le
  rpow_le_one_of_one_le_of_nonpos rpow_pos_of_pos log log_pos pi pi_pos
  norm_exp_I_mul_ofReal_sub_one_le)

/-! ### 1. Rouché and Dirichlet existence of solutions `ζ(s) = 2` near `Re s = ρ` -/

private lemma summable_nat_add_one_cpow_neg {w : ℂ} (hw : 1 < w.re) :
    Summable fun n : ℕ ↦ ((n : ℂ) + 1) ^ (-w) :=
  ((summable_nat_add_iff 1).2 ((Complex.summable_one_div_nat_cpow).mpr hw)).congr fun n ↦ by
    push_cast; rw [one_div, Complex.cpow_neg]

private lemma norm_one_sub_cpow_neg_I_mul_le (n : ℕ) (t : ℝ) :
    ‖(1 : ℂ) - ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq <| by
    rw [norm_one, Complex.norm_natCast_cpow_of_pos (by omega)]; norm_num

private lemma riemannZeta_sub_shift_norm_le {w : ℂ} {σ₀ M : ℝ} (hσ₀ : 1 < σ₀) (hw_re : σ₀ ≤ w.re)
    (N : ℕ) (t : ℝ) (htail_lt : 2 * ∑' n : ℕ, ((N + n + 2 : ℕ) : ℝ) ^ (-σ₀) < M) :
    ‖(riemannZeta w - 2) - (riemannZeta (w + Complex.I * t) - 2)‖ <
      (∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-σ₀) *
        ‖1 - ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖) + M := by
  have hw1 : 1 < w.re := hσ₀.trans_le hw_re
  have hwt1 : 1 < (w + Complex.I * t).re := by simpa using hw1
  have hsum_σ₀ : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (-σ₀) :=
    ((summable_nat_add_iff 1).2
      (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hσ₀).summable).congr fun n ↦ by
      push_cast; ring_nf
  have hdiff_eq : (riemannZeta w - 2) - (riemannZeta (w + Complex.I * t) - 2) =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) ^ (-w) * (1 - ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw1, zeta_eq_tsum_one_div_nat_add_one_cpow hwt1]
    have hsw := summable_nat_add_one_cpow_neg hw1
    have hswt := summable_nat_add_one_cpow_neg hwt1
    simp_rw [one_div, ← Complex.cpow_neg]
    rw [sub_sub_sub_cancel_right, ← hsw.tsum_sub hswt, ← (hsw.sub hswt).sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Complex.one_cpow, sub_self,
      zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [show ((n + 1 : ℕ) : ℂ) + 1 = ((n + 2 : ℕ) : ℂ) by push_cast; ring,
      show -(w + Complex.I * t) = -w + (-Complex.I * t) by ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (by omega)), ← mul_one_sub]
  have hbound_summ : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) ^ (-σ₀) * ‖1 - ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖ :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _))
      (fun n ↦ by
        rw [mul_comm (((n + 2 : ℕ) : ℝ) ^ (-σ₀))]
        exact mul_le_mul_of_nonneg_right (norm_one_sub_cpow_neg_I_mul_le n t)
          (rpow_nonneg (Nat.cast_nonneg _) _))
      (hsum_σ₀.mul_left 2)
  have hnorm_le_term (n : ℕ) : ‖((n + 2 : ℕ) : ℂ) ^ (-w) *
      (1 - ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t))‖ ≤
        ((n + 2 : ℕ) : ℝ) ^ (-σ₀) * ‖1 - ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖ := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 2))
        (by linarith [hw_re]))
      (norm_nonneg _)
  have hnorm_summ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le_term hbound_summ
  have hsplit_le : ‖(riemannZeta w - 2) - (riemannZeta (w + Complex.I * t) - 2)‖ ≤
      (∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-σ₀) *
        ‖1 - ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖) +
      ∑' n : ℕ, ((N + n + 2 : ℕ) : ℝ) ^ (-σ₀) *
        ‖1 - ((N + n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖ := by
    rw [hdiff_eq]
    have h1 := (norm_tsum_le_tsum_norm hnorm_summ).trans
      (hnorm_summ.tsum_le_tsum hnorm_le_term hbound_summ)
    rw [← hbound_summ.sum_add_tsum_nat_add N] at h1
    exact h1.trans_eq (by congr 1; exact tsum_congr fun n ↦ by rw [add_comm n N])
  have hsumm2 : Summable fun n : ℕ ↦ 2 * ((N + n + 2 : ℕ) : ℝ) ^ (-σ₀) :=
    (((summable_nat_add_iff N).2 hsum_σ₀).mul_left 2).congr fun n ↦ by rw [add_comm n N]
  have hterm_le (n : ℕ) : ((N + n + 2 : ℕ) : ℝ) ^ (-σ₀) *
      ‖1 - ((N + n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖ ≤ 2 * ((N + n + 2 : ℕ) : ℝ) ^ (-σ₀) := by
    rw [mul_comm (((N + n + 2 : ℕ) : ℝ) ^ (-σ₀))]
    exact mul_le_mul_of_nonneg_right (norm_one_sub_cpow_neg_I_mul_le (N + n) t)
      (rpow_nonneg (Nat.cast_nonneg _) _)
  have htail : ∑' n : ℕ, ((N + n + 2 : ℕ) : ℝ) ^ (-σ₀) *
      ‖1 - ((N + n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖ < M :=
    (((Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)
      (norm_nonneg _)) hterm_le hsumm2).tsum_le_tsum hterm_le hsumm2).trans_eq
      tsum_mul_left).trans_lt htail_lt
  exact hsplit_le.trans_lt (add_lt_add_right htail _)

private lemma exists_sphere_lower_riemannZeta_sub_two {ε : ℝ} (hε : 0 < ε) :
    ∃ r m : ℝ, 0 < r ∧ r < ε ∧ r < kalmarConstant - 1 ∧ r ≤ 1 / 4 ∧ 0 < m ∧
      ∀ w ∈ Metric.sphere (kalmarConstant : ℂ) r, m ≤ ‖riemannZeta w - 2‖ := by
  let ρ : ℂ := (kalmarConstant : ℂ)
  let L : ℂ := deriv riemannZeta ρ
  have hρ1 : ρ ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    simp only [ρ, Complex.ofReal_re, Complex.one_re] at hre
    linarith [hre, one_lt_kalmarConstant]
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr fun h0 ↦
    deriv_riemannZeta_kalmarConstant_re_lt_zero.ne (by simpa [L] using congrArg Complex.re h0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ w in 𝓝 ρ,
      ‖(riemannZeta w - 2) - L * (w - ρ)‖ ≤ (‖L‖ / 2) * ‖w - ρ‖ from
    (((differentiableAt_riemannZeta hρ1).hasDerivAt.sub_const 2).hasFDerivAt.isLittleO.bound
      (half_pos hL_pos)).mono fun w hw ↦ by
      simpa [ρ, riemannZeta_kalmarConstant, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, mul_comm L] using hw)
  let r : ℝ := min (δ / 2) (min (ε / 2) (min ((kalmarConstant - 1) / 2) (1 / 4)))
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos)
    (lt_min (half_pos hε) (lt_min (half_pos (sub_pos.mpr one_lt_kalmarConstant)) (by norm_num)))
  have hr_lt_ε : r < ε :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hr_lt_ρ : r < kalmarConstant - 1 := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
      (half_lt_self (sub_pos.mpr one_lt_kalmarConstant))))
  have hr_le_quarter : r ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let m : ℝ := (‖L‖ / 2) * r
  refine ⟨r, m, hr_pos, hr_lt_ε, hr_lt_ρ, hr_le_quarter, mul_pos (half_pos hL_pos) hr_pos, ?_⟩
  intro w hw
  have hw_dist : ‖w - ρ‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
  have hrem := hδ (by
    rw [Metric.mem_ball, dist_eq_norm, hw_dist]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  change ‖(riemannZeta w - 2) - L * (w - ρ)‖ ≤ (‖L‖ / 2) * ‖w - ρ‖ at hrem
  rw [hw_dist, norm_sub_rev] at hrem
  have hrev := norm_sub_norm_le (L * (w - ρ)) (riemannZeta w - 2)
  rw [norm_mul, hw_dist] at hrev
  linarith [hrem, hrev, show m = (‖L‖ / 2) * r from rfl]

private lemma dirichlet_head_sum_lt {σ₀ m Q : ℝ} {N : ℕ} (hσ₀ : 1 < σ₀) (hm_pos : 0 < m)
    (hQ_gt1 : 1 < Q) (hQ_ge : 4 * π * ((N : ℝ) + 1) / m ≤ Q)
    (x : Fin N → ℤ) (t : ℝ)
    (hdir : ∀ i : Fin N, |x i - (log ((i.1 + 2 : ℕ) : ℝ) / (2 * π)) * t| ≤ Q⁻¹) :
    ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-σ₀) *
      ‖1 - ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖ < m / 2 := by
  have hterm : ∀ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-σ₀) *
      ‖1 - ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t)‖ ≤ m / (2 * ((N : ℝ) + 1)) := fun n hn ↦ by
    have hn_lt : n < N := Finset.mem_range.1 hn
    have hn_pos : (0 : ℝ) < (n + 2 : ℕ) := Nat.cast_pos.2 (by omega)
    let θ : ℝ := 2 * π * (x ⟨n, hn_lt⟩ : ℝ) - t * log ((n + 2 : ℕ) : ℝ)
    have hcpow_eq :
        ((n + 2 : ℕ) : ℂ) ^ (-Complex.I * t) = Complex.exp (Complex.I * θ) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
        ← Complex.ofReal_natCast (n + 2), ← Complex.ofReal_log hn_pos.le,
        show ↑(log ↑(n + 2)) * (-Complex.I * ↑t) =
          Complex.I * (θ : ℂ) - Complex.I * (2 * π * (x ⟨n, hn_lt⟩ : ℂ))
          by simp only [θ]; push_cast; ring, Complex.exp_sub,
        show Complex.exp (Complex.I * (2 * π * (x ⟨n, hn_lt⟩ : ℂ))) = 1 by
          simpa [mul_comm, mul_assoc, mul_left_comm] using
            Complex.exp_int_mul_two_pi_mul_I (x ⟨n, hn_lt⟩), div_one]
    have hθ_le : |θ| ≤ 2 * π / Q := by
      rw [show θ = 2 * π * ((x ⟨n, hn_lt⟩ : ℝ) - log ((n + 2 : ℕ) : ℝ) / (2 * π) * t)
          by simp only [θ]; field_simp [pi_pos.ne'],
        abs_mul, abs_of_pos (by positivity : 0 < 2 * π), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hdir ⟨n, hn_lt⟩) (by positivity)
    have hpiQ : 2 * π / Q ≤ m / (2 * ((N : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (zero_lt_one.trans hQ_gt1) (by positivity)]
      rw [div_le_iff₀ hm_pos] at hQ_ge
      linarith [hQ_ge]
    have hnorm_θ : ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ≤ |θ| :=
      (norm_sub_rev (1 : ℂ) _).trans_le (by
        simpa [Real.norm_eq_abs] using norm_exp_I_mul_ofReal_sub_one_le (x := θ))
    exact (mul_le_mul_of_nonneg_right (rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (by omega : 1 ≤ n + 2)) (by linarith [hσ₀])) (norm_nonneg _)).trans
      (by rw [hcpow_eq, one_mul]; exact hnorm_θ.trans (hθ_le.trans hpiQ))
  refine (Finset.sum_le_sum hterm).trans_lt ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (mul_lt_mul_of_pos_right (lt_add_one (N : ℝ))
    (div_pos hm_pos (by positivity))).trans_eq (by field_simp)

/-- **Bohr–Landau / Kalmár vertical-strip density of `ζ(s) = 2`**: for every `ε > 0`, there
exists `s ≠ Real.kalmarConstant` with `Real.kalmarConstant - ε < s.re` and `riemannZeta s = 2`. -/
theorem exists_riemannZeta_eq_two_re_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℂ, kalmarConstant - ε < s.re ∧ s ≠ (kalmarConstant : ℂ) ∧ riemannZeta s = 2 := by
  -- Step 1: Construct a radius `r` and uniform lower bound `m ≤ ‖ζ(w) - 2‖` on `|w - ρ| = r`.
  let ρ : ℂ := (kalmarConstant : ℂ)
  obtain ⟨r, m, hr_pos, hr_lt_ε, hr_lt_ρ, hr_le_quarter, hm_pos, hsph_lower⟩ :=
    exists_sphere_lower_riemannZeta_sub_two hε
  -- Step 2: Choose tail cutoff `N` and apply simultaneous Dirichlet approximation.
  let σ₀ : ℝ := kalmarConstant - r
  have hσ₀_gt1 : 1 < σ₀ := by linarith [hr_lt_ρ]
  have hsum_σ₀ : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (-σ₀) :=
    ((summable_nat_add_iff 1).2
      (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hσ₀_gt1).summable).congr fun n ↦ by
      push_cast; ring_nf
  have htail_lim :
      Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ((N + n + 2 : ℕ) : ℝ) ^ (-σ₀)) atTop (𝓝 0) := by
    have heq (N : ℕ) : ∑' n : ℕ, ((N + n + 2 : ℕ) : ℝ) ^ (-σ₀) =
        (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ₀)) -
          ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-σ₀) := by
      have hsp := hsum_σ₀.sum_add_tsum_nat_add N
      rw [show ∑' n : ℕ, ((N + n + 2 : ℕ) : ℝ) ^ (-σ₀) =
          ∑' n : ℕ, ((n + N + 2 : ℕ) : ℝ) ^ (-σ₀) from tsum_congr fun n ↦ by rw [add_comm N n]]
      linarith [hsp]
    simp_rw [heq]; simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ₀))).sub
        hsum_σ₀.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (htail_lim.eventually (eventually_lt_nhds (by positivity : 0 < m / 4))).exists
  let Q : ℝ := max 2 (4 * π * ((N : ℝ) + 1) / m)
  have hQ_gt1 : 1 < Q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨x, y, hy_pos, _, hdir⟩ := TauCeti.simultaneous_dirichlet
    (fun i : Fin N ↦ log ((i.1 + 2 : ℕ) : ℝ) / (2 * π)) hQ_gt1
  -- Step 3: Verify analyticity and the Rouché inequality on the shifted disc `D(ρ + i t, r)`.
  let t : ℝ := (y : ℝ)
  let c : ℂ := ρ + Complex.I * t
  let f : ℂ → ℂ := fun z ↦ riemannZeta z - 2
  let g : ℂ → ℂ := fun z ↦ riemannZeta (z - Complex.I * t) - 2
  have hcb_re : ∀ z ∈ Metric.closedBall c r, 1 < z.re := fun z hz ↦ by
    have hre : (z - c).re = z.re - kalmarConstant := by simp [c, ρ]
    linarith [hr_lt_ρ, abs_le.mp (hre ▸ (Complex.abs_re_le_norm (z - c)).trans
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz))]
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall c r) := fun z hz ↦
    (analyticOn_riemannZeta z fun h1 ↦ by
      have hz_re := hcb_re z hz
      rw [h1, Complex.one_re] at hz_re
      exact lt_irrefl 1 hz_re).sub analyticAt_const
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall c r) := fun z hz ↦ by
    have hc := (analyticOn_riemannZeta (z - Complex.I * t) fun h1 ↦ by
      have hre : (z - Complex.I * t).re = z.re := by simp
      have hz_re := hcb_re z hz
      rw [← hre, h1, Complex.one_re] at hz_re
      exact lt_irrefl 1 hz_re).comp_sub (Complex.I * t)
    rw [sub_add_cancel] at hc
    exact hc.fun_sub analyticAt_const
  have hrouche : ∀ z ∈ Metric.sphere c r, ‖g z - f z‖ < ‖g z‖ := fun z hz ↦ by
    let w : ℂ := z - Complex.I * t
    have hw_sph : w ∈ Metric.sphere ρ r := by
      rw [Metric.mem_sphere] at hz ⊢
      simpa [w, c, sub_sub] using hz
    have hw_re : σ₀ ≤ w.re := by
      have hre : (w - ρ).re = w.re - kalmarConstant := by simp [ρ]
      linarith [abs_le.mp (hre ▸ (Complex.abs_re_le_norm (w - ρ)).trans
        (by simpa [dist_eq_norm] using (Metric.mem_sphere.mp hw_sph).le))]
    have hnorm_lt := riemannZeta_sub_shift_norm_le (M := m / 2) hσ₀_gt1 hw_re N t
      (by linarith [mul_lt_mul_of_pos_left hN (by norm_num : (0 : ℝ) < 2)])
    have hhead := dirichlet_head_sum_lt hσ₀_gt1 hm_pos hQ_gt1
      (le_max_right 2 (4 * π * ((N : ℝ) + 1) / m)) x t hdir
    have hdiff_eq :
        ‖g z - f z‖ = ‖(riemannZeta w - 2) - (riemannZeta (w + Complex.I * t) - 2)‖ := by
      simp [f, g, w]
    have hlt : ‖g z - f z‖ < m := by linarith [hdiff_eq, hnorm_lt, hhead]
    exact hlt.trans_le (hsph_lower w hw_sph)
  -- Step 4: Extract a root `s ∈ D(c, r)` of `ζ(s) = 2` and verify `Re(s) > ρ - ε` and `s ≠ ρ`.
  obtain ⟨s, hs_ball, hs_zero⟩ := (TauCeti.rouche_exists_eq_zero_iff hg_an hf_an hrouche).mp
    ⟨c, Metric.mem_ball_self hr_pos, by
      simp only [g, c, add_sub_cancel_right, ρ, riemannZeta_kalmarConstant, sub_self]⟩
  have hs_norm : ‖s - c‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs_ball
  have h1 : |s.re - kalmarConstant| < r :=
    (by simpa [c, ρ] using Complex.abs_re_le_norm (s - c) :
      |s.re - kalmarConstant| ≤ ‖s - c‖).trans_lt hs_norm
  have h2 : |s.im - t| < r :=
    (by simpa [c, ρ] using Complex.abs_im_le_norm (s - c) :
      |s.im - t| ≤ ‖s - c‖).trans_lt hs_norm
  refine ⟨s, by linarith [(abs_lt.mp h1).1, hr_lt_ε], ?_, sub_eq_zero.mp hs_zero⟩
  intro hsr
  have him : s.im = 0 := by rw [hsr]; simp
  have ht_ge : 1 ≤ t := by
    change (1 : ℝ) ≤ (y : ℝ)
    exact_mod_cast (by have := hy_pos; omega : (1 : ℤ) ≤ y)
  linarith [(abs_lt.mp h2).1, him, ht_ge, hr_le_quarter]

/-! ### 2. Kalmár's Ω-theorem via Mellin continuation -/

private lemma locallyIntegrableOn_kalmarRemainder :
    MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ ↦ ((kalmarSum t - kalmarAsympConst * t ^ kalmarConstant : ℝ) : ℂ))
      (Ici 1) := by
  have hsum_loc : MeasureTheory.LocallyIntegrableOn (fun t : ℝ ↦ (kalmarSum t : ℂ)) (Ici 1) := by
    refine ((TauCeti.locallyIntegrableOn_sum_Icc_natFloor
      (fun k ↦ (ArithmeticFunction.orderedFactorization k : ℂ)) 1).mono_set
        (Ici_subset_Ici.mpr zero_le_one)).congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t _
    simp only [kalmarSum_def]; push_cast; rfl
  have hpow_loc : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ ↦ ((kalmarAsympConst * t ^ kalmarConstant : ℝ) : ℂ)) (Ici 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul continuousOn_const
      (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (zero_lt_one.trans_le (Set.mem_Ici.mp ht)).ne'))).locallyIntegrableOn
      measurableSet_Ici
  exact (hsum_loc.sub hpow_loc).congr (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma kalmarRemainder_identity_of_lt_re {r : ℝ} (hr_lt_ρ : r < kalmarConstant)
    (heFun_top :
      (fun t : ℝ ↦ ((kalmarSum t - kalmarAsympConst * t ^ kalmarConstant : ℝ) : ℂ)) =O[atTop]
        fun t : ℝ ↦ t ^ r)
    {s : ℂ} (hs : kalmarConstant < s.re) :
    s - (kalmarConstant : ℂ) =
      (2 - riemannZeta s) * ((s - (kalmarConstant : ℂ)) * s *
        (∫ t in Ioi (1 : ℝ),
          ((kalmarSum t - kalmarAsympConst * t ^ kalmarConstant : ℝ) : ℂ) *
            (t : ℂ) ^ (-(s + 1))) + (kalmarAsympConst : ℂ) * s) := by
  let ρ : ℝ := kalmarConstant
  let C : ℝ := kalmarAsympConst
  let eFun : ℝ → ℂ := fun t ↦ ((kalmarSum t - C * t ^ ρ : ℝ) : ℂ)
  have hL := ArithmeticFunction.LSeries_orderedFactorization_eq hs
  have hL_int := LSeries_eq_mul_integral
    (fun n ↦ (ArithmeticFunction.orderedFactorization n : ℂ))
    (zero_le_one.trans one_lt_kalmarConstant.le) hs
    (ArithmeticFunction.LSeriesSummable_orderedFactorization hs)
    ((Complex.isBigO_ofReal_left.mpr (kalmarSum_isBigO_rpow.comp_tendsto
      tendsto_natCast_atTop_atTop)).congr'
      (Filter.Eventually.of_forall fun n ↦ by simp) EventuallyEq.rfl)
  have heFun_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ eFun t * (t : ℂ) ^ (-(s + 1)))
      (Ioi 1) :=
    TauCeti.integrableOn_mul_cpow_of_isBigO locallyIntegrableOn_kalmarRemainder heFun_top
      (hr_lt_ρ.trans hs)
  have hlt_exp : ((ρ : ℂ) - s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith [hs]
  have hne_ρ : s - (ρ : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [hre, hs]
  have hpow_val : ∫ t in Ioi (1 : ℝ), (C : ℂ) * (t : ℂ) ^ ((ρ : ℂ) - s - 1) =
      (C : ℂ) / (s - (ρ : ℂ)) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_cpow_of_lt hlt_exp zero_lt_one,
      Complex.ofReal_one, Complex.one_cpow,
      show (ρ : ℂ) - s - 1 + 1 = -(s - (ρ : ℂ)) by ring]
    field_simp [hne_ρ]
  have hsplit_int : ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊,
        (ArithmeticFunction.orderedFactorization k : ℂ)) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Ioi (1 : ℝ), eFun t * (t : ℂ) ^ (-(s + 1))) + (C : ℂ) / (s - (ρ : ℂ)) := by
    rw [← hpow_val, ← MeasureTheory.integral_add heFun_int
      ((integrableOn_Ioi_cpow_of_lt hlt_exp zero_lt_one).const_mul _)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht])
    simp only [eFun, kalmarSum_def]; push_cast
    rw [Complex.ofReal_cpow (by linarith [ht]),
      show (ρ : ℂ) - s - 1 = (ρ : ℂ) + (-(s + 1)) by ring, Complex.cpow_add _ _ ht0]
    ring
  rw [hL_int, hsplit_int] at hL
  have hne_ζ : 2 - riemannZeta s ≠ 0 := sub_ne_zero.mpr
    (riemannZeta_ne_two_of_le_re_ne hs.le fun h0 ↦ hne_ρ (by rw [h0, sub_self])).symm
  have hmul2 := congrArg ((s - (ρ : ℂ)) * ·)
    (show (2 - riemannZeta s) *
        (s * ((∫ t in Ioi (1 : ℝ), eFun t * (t : ℂ) ^ (-(s + 1))) + (C : ℂ) / (s - (ρ : ℂ)))) = 1
      by rw [hL, mul_one_div_cancel hne_ζ])
  rw [mul_one, show (s - (ρ : ℂ)) * ((2 - riemannZeta s) *
      (s * ((∫ t in Ioi (1 : ℝ), eFun t * (t : ℂ) ^ (-(s + 1))) + (C : ℂ) / (s - (ρ : ℂ))))) =
      (2 - riemannZeta s) *
        ((s - (ρ : ℂ)) * s * (∫ t in Ioi (1 : ℝ), eFun t * (t : ℂ) ^ (-(s + 1))) + (C : ℂ) * s)
      by field_simp [hne_ρ]] at hmul2
  exact hmul2.symm

/-- **Kalmár's Ω-theorem**: no power saving `O(x ^ (kalmarConstant - ε))` with `ε > 0` holds in
Kalmár's asymptotic formula. -/
theorem not_exists_pos_kalmarSum_sub_isBigO :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      (fun x : ℝ ↦ kalmarSum x - kalmarAsympConst * x ^ kalmarConstant) =O[atTop]
        fun x : ℝ ↦ x ^ (kalmarConstant - ε) := by
  rintro ⟨ε, hε, hO⟩
  -- Step 1: Shrink `ε` to `δ > 0` so `r := ρ - δ ∈ (1, ρ)` and the remainder is `O(t ^ r)`.
  let ρ : ℝ := kalmarConstant
  let C : ℝ := kalmarAsympConst
  let δ : ℝ := min ε ((ρ - 1) / 2)
  let r : ℝ := ρ - δ
  have hδ : 0 < δ := lt_min hε (half_pos (sub_pos.mpr one_lt_kalmarConstant))
  have hr_gt1 : 1 < r := by
    linarith [min_le_right ε ((ρ - 1) / 2), one_lt_kalmarConstant]
  have hr_lt_ρ : r < ρ := by linarith [hδ]
  have hre_le : ρ - ε ≤ r := by linarith [min_le_left ε ((ρ - 1) / 2)]
  let eFun : ℝ → ℂ := fun t ↦ ((kalmarSum t - C * t ^ ρ : ℝ) : ℂ)
  have heFun_top : eFun =O[atTop] fun t : ℝ ↦ t ^ r := by
    have hO' : (fun t : ℝ ↦ kalmarSum t - C * t ^ ρ) =O[atTop] fun t : ℝ ↦ t ^ r :=
      hO.trans (Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [one_mul, Real.norm_of_nonneg (rpow_nonneg (by linarith [ht]) _),
          Real.norm_of_nonneg (rpow_nonneg (by linarith [ht]) _)]
        exact rpow_le_rpow_of_exponent_le ht hre_le))
    exact Complex.isBigO_ofReal_left.mpr hO'
  -- Step 2: Analytically continue the upper Mellin integral of `eFun` to `{Re(s) > r}`.
  let mellinTail : ℂ → ℂ := fun s ↦ ∫ t in Ioi (1 : ℝ), eFun t * (t : ℂ) ^ (-(s + 1))
  have hmellin_diff : DifferentiableOn ℂ mellinTail {s : ℂ | r < s.re} :=
    TauCeti.differentiableOn_integral_mul_cpow_of_isBigO heFun_top
  have hU_open : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG1_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ s - (ρ : ℂ)) {s : ℂ | r < s.re} :=
    (differentiableOn_id.sub_const _).analyticOnNhd hU_open
  have hG2_an : AnalyticOnNhd ℂ
      (fun s : ℂ ↦ (2 - riemannZeta s) * ((s - (ρ : ℂ)) * s * mellinTail s + (C : ℂ) * s))
      {s : ℂ | r < s.re} := by
    have hz_diff : DifferentiableOn ℂ (fun s : ℂ ↦ 2 - riemannZeta s) {s : ℂ | r < s.re} :=
      fun s hs ↦ ((differentiableAt_const (2 : ℂ)).sub (differentiableAt_riemannZeta fun h1 ↦ by
        have hlt : r < s.re := Set.mem_ofPred_eq.mp hs
        rw [h1, Complex.one_re] at hlt
        linarith [hr_gt1, hlt])).differentiableWithinAt
    exact (hz_diff.mul ((((differentiableOn_id.sub_const _).mul differentiableOn_id).mul
      hmellin_diff).add ((differentiableOn_const _).mul
        differentiableOn_id))).analyticOnNhd hU_open
  -- Step 3: Match the identity on `{Re(s) > ρ}` and extend to `{Re(s) > r}` by analyticity.
  have heq_nhd : (fun s : ℂ ↦ s - (ρ : ℂ)) =ᶠ[𝓝 ((ρ + 1 : ℝ) : ℂ)] fun s : ℂ ↦
      (2 - riemannZeta s) * ((s - (ρ : ℂ)) * s * mellinTail s + (C : ℂ) * s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : ρ < ((ρ + 1 : ℝ) : ℂ).re)] with s hs
    exact kalmarRemainder_identity_of_lt_re hr_lt_ρ heFun_top hs
  have heqOn := hG1_an.eqOn_of_preconnected_of_eventuallyEq hG2_an
    (convex_halfSpace_re_gt r).isPreconnected
    (by change r < ((ρ + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith [hr_lt_ρ]) heq_nhd
  -- Step 4: Evaluate at a complex root `s₀` of `ζ(s₀) = 2` with `Re(s₀) > r` and `s₀ ≠ ρ`.
  obtain ⟨s₀, hs₀_re, hs₀_ne, hs₀_zeta⟩ := exists_riemannZeta_eq_two_re_gt hδ
  have hcontr : s₀ - (ρ : ℂ) =
      (2 - riemannZeta s₀) * ((s₀ - (ρ : ℂ)) * s₀ * mellinTail s₀ + (C : ℂ) * s₀) :=
    heqOn (by simpa [r] using hs₀_re)
  rw [hs₀_zeta, sub_self, zero_mul, sub_eq_zero] at hcontr
  exact hs₀_ne hcontr

end PaperLib.Real
