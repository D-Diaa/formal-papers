module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Alzer's Two-Sided Incomplete Gamma Inequality

This module establishes Alzer's two-sided exponential-power bounds for the regularized upper
incomplete Gamma function `Real.regularizedUpperGamma` at positive integer shape parameters
$n \ge 1$ (`Alzer 1997`, *Math. Comp.* **66**, 771–778, Theorem 1):
$$
  1 - (1 - e^{-x})^n \le Q(n, x) \le 1 - (1 - e^{-\eta_n x})^n
  \qquad (n \ge 1,\ x \ge 0),
$$
where $\eta_n = (n!)^{-1/n}$ (`Real.alzerScale n`, with `Real.alzerScale 0 = 1` via `1 / 0 = 0`).
Equivalently, for every $n \in \mathbb{N}$ and $x \ge 0$, the Poisson upper-tail sum
$e^{-x} \sum_{k=0}^{n-1} x^k / k!$ is sandwiched between $1 - (1 - e^{-x})^n$ and
$1 - (1 - e^{-\eta_n x})^n$, with exact equality when $n = 0$, $n = 1$, or $x = 0$ (and
$\eta_n < 1$ whenever $n \ge 2$; this module proves the non-strict bounds).

## Main declarations

- `Real.alzerScale`: the Alzer exponential scaling factor $\eta_n = (n!)^{-1/n}$, with unfolding
  lemma `Real.alzerScale_def` and positivity/range bounds `Real.alzerScale_pos`,
  `Real.alzerScale_lt_one`, `Real.alzerScale_le_one`, `Real.alzerScale_rpow_natCast`.
- `Real.one_sub_one_sub_exp_pow_le_regularizedUpperGamma`: lower bound
  $1 - (1 - e^{-x})^n \le Q(n, x)$ for $n \ge 1$ and $x \ge 0$.
- `Real.regularizedUpperGamma_le_one_sub_one_sub_exp_pow`: upper bound
  $Q(n, x) \le 1 - (1 - e^{-\eta_n x})^n$ for $n \ge 1$ and $x \ge 0$.
- `Real.one_sub_one_sub_exp_pow_le_exp_mul_sum_div_factorial`,
  `Real.exp_mul_sum_div_factorial_le_one_sub_one_sub_exp_pow`: finite Poisson tail sum form for
  all $n \in \mathbb{N}$ and $x \ge 0$.
- `Real.alzer_gamma_equality_one`, `Real.alzer_gamma_strict_two`: exact equality at $n = 1$
  and non-degeneracy witness (`alzerScale 2 < 1` with both bounds) at $n = 2, x = 1$.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Alzer exponential scaling factor -/

/-- The Alzer exponential scaling constant `η_n = (n!) ^ (-1 / n)` for `n : ℕ`. -/
@[expose] public def alzerScale (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)) ^ (-(1 / (n : ℝ)))

/-- Definitional unfolding of `Real.alzerScale`. -/
public theorem alzerScale_def (n : ℕ) :
    alzerScale n = ((n.factorial : ℝ)) ^ (-(1 / (n : ℝ))) :=
  rfl

/-- At `n = 0`, `Real.alzerScale 0 = 1`. -/
@[simp, grind =]
public theorem alzerScale_zero : alzerScale 0 = 1 := by
  simp [alzerScale_def]

/-- At `n = 1`, `Real.alzerScale 1 = 1`. -/
@[simp, grind =]
public theorem alzerScale_one : alzerScale 1 = 1 := by
  simp [alzerScale_def]

/-- `Real.alzerScale n` is strictly positive for every `n : ℕ`. -/
public theorem alzerScale_pos (n : ℕ) : 0 < alzerScale n := by
  rw [alzerScale_def]
  exact rpow_pos_of_pos (Nat.cast_pos.2 (Nat.factorial_pos n)) _

/-- Raising `Real.alzerScale n` to the `n`-th power recovers `(n!)⁻¹` for `1 ≤ n`. -/
public theorem alzerScale_rpow_natCast {n : ℕ} (hn : 1 ≤ n) :
    alzerScale n ^ n = ((n.factorial : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  rw [alzerScale_def, ← rpow_natCast, ← rpow_mul hfac_pos.le]
  have hexp : -(1 / (n : ℝ)) * (n : ℝ) = (-1 : ℝ) := by field_simp [hn_pos.ne']
  rw [hexp, rpow_neg_one]

/-- For every `n ≥ 2`, `Real.alzerScale n < 1`. -/
public theorem alzerScale_lt_one {n : ℕ} (hn : 2 ≤ n) : alzerScale n < 1 := by
  have h1 : 1 ≤ n := by omega
  have hfac_gt : (1 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast Nat.one_lt_factorial.2 (by omega : 1 < n)
  by_contra hge
  push Not at hge
  have hpow : (1 : ℝ) ≤ alzerScale n ^ n := one_le_pow₀ hge
  rw [alzerScale_rpow_natCast h1] at hpow
  have hinv : ((n.factorial : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hfac_gt
  linarith

/-- For every `n : ℕ`, `Real.alzerScale n ≤ 1`. -/
public theorem alzerScale_le_one (n : ℕ) : alzerScale n ≤ 1 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · exact (alzerScale_lt_one hn).le

/-! ### Elementary calculus helpers on `(0, ∞)` -/

private lemma strictAntiOn_one_sub_exp_neg_div :
    StrictAntiOn (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · refine ContinuousOn.div
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
      continuousOn_id fun x hx ↦ (mem_Ioi.1 hx).ne'
  · intro x hx
    rw [interior_Ioi, mem_Ioi] at hx
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) / t)
        ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
        simpa using ((hasDerivAt_neg x).exp).const_sub (1 : ℝ)
      exact hnum.div (hasDerivAt_id x) hx.ne'
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hx)
    have hexp_gt : x + 1 < Real.exp x := by linarith [add_one_lt_exp hx.ne']
    have hmul : Real.exp (-x) * (x + 1) < Real.exp (-x) * Real.exp x :=
      mul_lt_mul_of_pos_left hexp_gt (exp_pos (-x))
    rw [← exp_add, neg_add_cancel, exp_zero] at hmul
    linarith

private lemma exp_add_exp_neg_sub_two_gt_sq {u : ℝ} (hu : 0 < u) :
    u ^ 2 < Real.exp u + Real.exp (-u) - 2 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (Real.exp (-t) * (Real.exp t - 1) ^ 2) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp s - Real.exp (-s) - 2 * s)
        (Real.exp t - Real.exp (-t) * (-1) - 2) t :=
      ((Real.hasDerivAt_exp t).sub ((hasDerivAt_neg t).exp)).sub hlin
    convert h1 using 1
    have hmul : Real.exp (-t) * Real.exp t = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    calc Real.exp (-t) * (Real.exp t - 1) ^ 2
        = Real.exp (-t) * Real.exp t * Real.exp t - 2 * (Real.exp (-t) * Real.exp t) +
            Real.exp (-t) := by ring
      _ = Real.exp t - Real.exp (-t) * -1 - 2 := by rw [hmul]; ring
  have hψ_mono : StrictMonoOn ψ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hψ_deriv t).deriv]
    refine mul_pos (exp_pos (-t)) (sq_pos_of_ne_zero ?_)
    linarith [one_lt_exp_iff.2 ht]
  have ht2 : 0 < u / 2 := half_pos hu
  have hψ_pos : ψ 0 < ψ (u / 2) := hψ_mono (mem_Ici.2 le_rfl) (mem_Ici.2 ht2.le) ht2
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hsinh : u < Real.exp (u / 2) - Real.exp (-(u / 2)) := by
    dsimp [ψ] at hψ_pos hψ0
    linarith
  have hsq : u ^ 2 < (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := by
    nlinarith
  have hexp1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← exp_add]; ring_nf
  have hexp2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
    rw [← exp_add]; ring_nf
  have hexp3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  calc u ^ 2 < (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := hsq
    _ = Real.exp (u / 2) * Real.exp (u / 2) +
          Real.exp (-(u / 2)) * Real.exp (-(u / 2)) -
          2 * (Real.exp (u / 2) * Real.exp (-(u / 2))) := by ring
    _ = Real.exp u + Real.exp (-u) - 2 := by rw [hexp1, hexp2, hexp3]; ring

private lemma strictAntiOn_inv_sub_inv_exp_sub_one :
    StrictAntiOn (fun u : ℝ ↦ 1 / u - 1 / (Real.exp u - 1)) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · refine ContinuousOn.sub
      (continuousOn_const.div continuousOn_id fun u hu ↦ (mem_Ioi.1 hu).ne')
      (continuousOn_const.div (Real.continuous_exp.sub continuous_const).continuousOn fun u hu ↦ ?_)
    have hu' : 0 < u := mem_Ioi.1 hu
    linarith [one_lt_exp_iff.2 hu']
  · intro u hu
    rw [interior_Ioi, mem_Ioi] at hu
    have heu : 0 < Real.exp u - 1 := by linarith [one_lt_exp_iff.2 hu]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / u ^ 2) u := by
      simpa [one_div, neg_div] using hasDerivAt_inv hu.ne'
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / (Real.exp t - 1))
        (-Real.exp u / (Real.exp u - 1) ^ 2) u := by
      have hden : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1) (Real.exp u) u :=
        (Real.hasDerivAt_exp u).sub_const 1
      convert hden.inv heu.ne' using 1
      ext t; exact one_div _
    rw [show (fun u ↦ 1 / u - 1 / (Real.exp u - 1)) =
      (fun t ↦ 1 / t) - (fun t ↦ 1 / (Real.exp t - 1)) by rfl, (hd1.sub hd2).deriv]
    have hnum_neg : u ^ 2 * Real.exp u - (Real.exp u - 1) ^ 2 < 0 := by
      have hcosh := exp_add_exp_neg_sub_two_gt_sq hu
      have hmul := mul_lt_mul_of_pos_left hcosh (exp_pos u)
      have hexp1 : Real.exp u * Real.exp (-u) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      have hid : Real.exp u * (Real.exp u + Real.exp (-u) - 2) = (Real.exp u - 1) ^ 2 := by
        calc Real.exp u * (Real.exp u + Real.exp (-u) - 2)
            = Real.exp u ^ 2 + Real.exp u * Real.exp (-u) - 2 * Real.exp u := by ring
          _ = (Real.exp u - 1) ^ 2 := by rw [hexp1]; ring
      linarith
    have hcomb : -1 / u ^ 2 - -Real.exp u / (Real.exp u - 1) ^ 2 =
        (u ^ 2 * Real.exp u - (Real.exp u - 1) ^ 2) / (u ^ 2 * (Real.exp u - 1) ^ 2) := by
      field_simp [hu.ne', heu.ne']
      ring
    rw [hcomb]
    exact div_neg_of_neg_of_pos hnum_neg (mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos heu))

private lemma antitoneOn_of_eventually_nonpos_of_tendsto_zero {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0)
    (hf_deriv : ∀ t > 0, HasDerivAt f (f' t) t)
    (hf_lim : Tendsto f atTop (𝓝 0))
    (h_tail : ∀ x₀ > 0, f' x₀ ≤ 0 → StrictAntiOn f (Ici x₀)) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hf0]
  · by_contra hlt
    push Not at hlt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hx_pos
      (hf_cont.mono Icc_subset_Ici_self) fun t ht ↦ hf_deriv t ht.1
    have hc_neg : f' c ≤ 0 := by
      have : (f x - f 0) / (x - 0) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    have hanti : StrictAntiOn f (Ici c) := h_tail c hc_mem.1 hc_neg
    have hfx_le : ∀ t ≥ x, f t ≤ f x := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hxt
      · exact le_rfl
      · exact (hanti (mem_Ici.2 hc_mem.2.le) (mem_Ici.2 (hc_mem.2.le.trans ht)) hxt).le
    have hlim_le : 0 ≤ f x :=
      le_of_tendsto hf_lim (eventually_ge_atTop x |>.mono fun t ht ↦ hfx_le t ht)
    linarith

/-! ### Alzer's two-sided inequalities -/

/-- **Alzer's lower bound** (`Alzer 1997`, Theorem 1): for every positive integer `n ≥ 1` and
`x ≥ 0`, `1 - (1 - exp (-x)) ^ n ≤ Real.regularizedUpperGamma n x`. -/
public theorem one_sub_one_sub_exp_pow_le_regularizedUpperGamma
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-x)) ^ n ≤ regularizedUpperGamma n x := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : regularizedUpperGamma (1 : ℕ) x = Real.exp (-x) := by
      simpa using regularizedUpperGamma_one_left hx
    rw [h1]
    ring_nf
    exact le_rfl
  · have hn_ne : n ≠ 0 := by omega
    let g : ℝ → ℝ := fun t ↦ regularizedUpperGamma n t - (1 - (1 - Real.exp (-t)) ^ n)
    let g' : ℝ → ℝ := fun t ↦ Real.exp (-t) *
      ((n : ℝ) * (1 - Real.exp (-t)) ^ (n - 1) - t ^ (n - 1) / ((n - 1).factorial : ℝ))
    have hg_cont : ContinuousOn g (Ici 0) :=
      ((continuous_regularizedUpperGamma (n : ℝ)).sub
        (continuous_const.sub
          ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n))).continuousOn
    have hg0 : g 0 = 0 := by
      simp [g, hn_ne, regularizedUpperGamma_zero_right (Nat.cast_pos.2 hn)]
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 - (1 - Real.exp (-t)) ^ n) atTop (𝓝 (1 - (1 - 0) ^ n)) :=
        tendsto_const_nhds.sub
          ((tendsto_const_nhds.sub (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).pow n)
      simpa [g] using (tendsto_regularizedUpperGamma_atTop (n : ℝ)).sub h1
    have h_deriv : ∀ t > 0, HasDerivAt g (g' t) t := by
      intro t ht
      have hQ := hasDerivAt_regularizedUpperGamma (Nat.cast_pos.2 hn) ht
      have hγ : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
        have hn1 : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
          have hsub : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
          exact_mod_cast hsub
        rw [hn1, Real.Gamma_nat_eq_factorial]
      have hB : HasDerivAt (fun s : ℝ ↦ 1 - (1 - Real.exp (-s)) ^ n)
          (-((n : ℝ) * (1 - Real.exp (-t)) ^ (n - 1) * Real.exp (-t))) t := by
        have hinner : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
          simpa using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)
        simpa [mul_assoc] using (hinner.pow n).const_sub (1 : ℝ)
      convert hQ.sub hB using 1
      have hpow : (t ^ ((n : ℝ) - 1)) = t ^ (n - 1) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hn, rpow_natCast]
      dsimp [g']
      rw [hγ, hpow]
      ring
    suffices hgoal : 0 ≤ g x by
      dsimp [g] at hgoal
      linarith
    refine antitoneOn_of_eventually_nonpos_of_tendsto_zero hg_cont hg0 h_deriv hg_lim
      (fun x₀ hx₀ hgx₀ ↦ ?_) x hx
    have hfac_x₀ : (n : ℝ) * (1 - Real.exp (-x₀)) ^ (n - 1) ≤
        x₀ ^ (n - 1) / ((n - 1).factorial : ℝ) := by
      have hsub := nonpos_of_mul_nonpos_right hgx₀ (exp_pos (-x₀))
      linarith
    refine strictAntiOn_of_deriv_neg (convex_Ici x₀)
      (hg_cont.mono (Ici_subset_Ici.2 hx₀.le)) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    have ht_pos : 0 < t := hx₀.trans ht
    rw [(h_deriv t ht_pos).deriv]
    dsimp [g']
    refine mul_neg_of_pos_of_neg (exp_pos (-t)) ?_
    have hq_lt : (1 - Real.exp (-t)) / t < (1 - Real.exp (-x₀)) / x₀ :=
      strictAntiOn_one_sub_exp_neg_div hx₀ ht_pos ht
    have hq_nonneg : 0 ≤ (1 - Real.exp (-t)) / t :=
      div_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (by linarith))) ht_pos.le
    have hpow_lt : ((1 - Real.exp (-t)) / t) ^ (n - 1) < ((1 - Real.exp (-x₀)) / x₀) ^ (n - 1) :=
      pow_lt_pow_left₀ hq_lt hq_nonneg (by omega : n - 1 ≠ 0)
    have hfac_eq : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred hn_ne
    have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
      Nat.cast_pos.2 (Nat.factorial_pos (n - 1))
    have hbound_x₀ : ((1 - Real.exp (-x₀)) / x₀) ^ (n - 1) ≤ ((n.factorial : ℝ))⁻¹ := by
      rw [div_pow, div_le_iff₀ (pow_pos hx₀ (n - 1))]
      rw [le_div_iff₀ hfac_pos] at hfac_x₀
      have hmul : (n : ℝ) * ((n - 1).factorial : ℝ) * (1 - Real.exp (-x₀)) ^ (n - 1) ≤
          x₀ ^ (n - 1) := by linarith
      rw [hfac_eq] at hmul
      have hfacn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
      calc (1 - Real.exp (-x₀)) ^ (n - 1)
          = ((n.factorial : ℝ))⁻¹ * ((n.factorial : ℝ) * (1 - Real.exp (-x₀)) ^ (n - 1)) := by
              field_simp [hfacn_pos.ne']
        _ ≤ ((n.factorial : ℝ))⁻¹ * x₀ ^ (n - 1) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hfacn_pos.le)
    have hbound_t : ((1 - Real.exp (-t)) / t) ^ (n - 1) < ((n.factorial : ℝ))⁻¹ :=
      hpow_lt.trans_le hbound_x₀
    rw [div_pow, div_lt_iff₀ (pow_pos ht_pos (n - 1))] at hbound_t
    have hfacn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
    have hmul_t : (n.factorial : ℝ) * (1 - Real.exp (-t)) ^ (n - 1) < t ^ (n - 1) := by
      calc (n.factorial : ℝ) * (1 - Real.exp (-t)) ^ (n - 1)
          < (n.factorial : ℝ) * (((n.factorial : ℝ))⁻¹ * t ^ (n - 1)) :=
              mul_lt_mul_of_pos_left hbound_t hfacn_pos
        _ = t ^ (n - 1) := by field_simp [hfacn_pos.ne']
    rw [← hfac_eq] at hmul_t
    rw [sub_neg, lt_div_iff₀ hfac_pos]
    linarith

/-- **Alzer's upper bound** (`Alzer 1997`, Theorem 1): for every positive integer `n ≥ 1` and
`x ≥ 0`, `Real.regularizedUpperGamma n x ≤ 1 - (1 - exp (-Real.alzerScale n * x)) ^ n`. -/
public theorem regularizedUpperGamma_le_one_sub_one_sub_exp_pow
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    regularizedUpperGamma n x ≤ 1 - (1 - Real.exp (-alzerScale n * x)) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : regularizedUpperGamma (1 : ℕ) x = Real.exp (-x) := by
      simpa using regularizedUpperGamma_one_left hx
    rw [h1, alzerScale_one]
    ring_nf
    exact le_rfl
  · have hn_ne : n ≠ 0 := by omega
    let η : ℝ := alzerScale n
    have hη_pos : 0 < η := alzerScale_pos n
    have hη_lt_one : η < 1 := alzerScale_lt_one hn2
    let h : ℝ → ℝ := fun t ↦ (1 - (1 - Real.exp (-η * t)) ^ n) - regularizedUpperGamma n t
    let h' : ℝ → ℝ := fun t ↦
      t ^ (n - 1) * Real.exp (-t) / ((n - 1).factorial : ℝ) -
        (n : ℝ) * η * (1 - Real.exp (-η * t)) ^ (n - 1) * Real.exp (-η * t)
    have hh_cont : ContinuousOn h (Ici 0) :=
      ((continuous_const.sub ((continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow n)).sub
        (continuous_regularizedUpperGamma (n : ℝ))).continuousOn
    have hh0 : h 0 = 0 := by
      simp [h, hn_ne, regularizedUpperGamma_zero_right (Nat.cast_pos.2 hn)]
    have hh_lim : Tendsto h atTop (𝓝 0) := by
      have h_atBot : Tendsto (fun t : ℝ ↦ -η * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hη_pos) tendsto_id
      have h1 : Tendsto (fun t : ℝ ↦ 1 - (1 - Real.exp (-η * t)) ^ n) atTop (𝓝 (1 - (1 - 0) ^ n)) :=
        tendsto_const_nhds.sub
          ((tendsto_const_nhds.sub (tendsto_exp_atBot.comp h_atBot)).pow n)
      simpa [h] using h1.sub (tendsto_regularizedUpperGamma_atTop (n : ℝ))
    have hγ : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
      have hn1 : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have hsub : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
        exact_mod_cast hsub
      rw [hn1, Real.Gamma_nat_eq_factorial]
    have h_deriv : ∀ t > 0, HasDerivAt h (h' t) t := by
      intro t ht
      have hQ := hasDerivAt_regularizedUpperGamma (Nat.cast_pos.2 hn) ht
      have hB : HasDerivAt (fun s : ℝ ↦ 1 - (1 - Real.exp (-η * s)) ^ n)
          (-((n : ℝ) * (1 - Real.exp (-η * t)) ^ (n - 1) * (-Real.exp (-η * t) * (-η)))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -η * s) (-η) t := by
          simpa using (hasDerivAt_id t).const_mul (-η)
        have hinner : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-η * s))
            (-(Real.exp (-η * t) * (-η))) t :=
          (hlin.exp).const_sub (1 : ℝ)
        simpa [mul_assoc] using (hinner.pow n).const_sub (1 : ℝ)
      convert hB.sub hQ using 1
      have hpow : (t ^ ((n : ℝ) - 1)) = t ^ (n - 1) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hn, rpow_natCast]
      dsimp [h']
      rw [hγ, hpow]
      ring
    -- Log-ratio function `φ(u) = (n - 1) * log (u / (1 - exp (-u))) - ((1 - η) / η) * u`
    let c : ℝ := (1 - η) / η
    let φ : ℝ → ℝ := fun u ↦ (n - 1 : ℝ) * Real.log (u / (1 - Real.exp (-u))) - c * u
    let φ' : ℝ → ℝ := fun u ↦ (n - 1 : ℝ) * (1 / u - 1 / (Real.exp u - 1)) - c
    have hφ_deriv : ∀ u > 0, HasDerivAt φ (φ' u) u := by
      intro u hu
      have hden_pos : 0 < 1 - Real.exp (-u) := sub_pos.2 (exp_lt_one_iff.2 (by linarith))
      have hq_pos : 0 < u / (1 - Real.exp (-u)) := div_pos hu hden_pos
      have hden_d : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-u)) u := by
        simpa using ((hasDerivAt_neg u).exp).const_sub (1 : ℝ)
      have hq_d : HasDerivAt (fun s : ℝ ↦ s / (1 - Real.exp (-s)))
          ((1 * (1 - Real.exp (-u)) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u :=
        (hasDerivAt_id u).div hden_d hden_pos.ne'
      have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (s / (1 - Real.exp (-s))))
          (((1 * (1 - Real.exp (-u)) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) /
            (u / (1 - Real.exp (-u)))) u :=
        hq_d.log hq_pos.ne'
      have hc_d : HasDerivAt (fun s : ℝ ↦ c * s) c u := by
        simpa using (hasDerivAt_id u).const_mul c
      convert (hlog_d.const_mul ((n : ℝ) - 1)).sub hc_d using 1
      have heu_pos : 0 < Real.exp u - 1 := by linarith [one_lt_exp_iff.2 hu]
      have hstep1 : ((1 * (1 - Real.exp (-u)) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) /
          (u / (1 - Real.exp (-u))) = 1 / u - Real.exp (-u) / (1 - Real.exp (-u)) := by
        field_simp [hu.ne', hden_pos.ne']
      have hstep2 : Real.exp (-u) / (1 - Real.exp (-u)) = 1 / (Real.exp u - 1) := by
        rw [div_eq_div_iff hden_pos.ne' heu_pos.ne']
        have h1 : Real.exp u * Real.exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        linarith [show Real.exp (-u) * (Real.exp u - 1) =
          Real.exp u * Real.exp (-u) - Real.exp (-u) by ring]
      dsimp [φ']
      rw [hstep1, hstep2]
    have hφ_anti : StrictAntiOn φ' (Ioi 0) := by
      intro u₁ hu₁ u₂ hu₂ hlt
      dsimp [φ']
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      linarith [mul_lt_mul_of_pos_left (strictAntiOn_inv_sub_inv_exp_sub_one hu₁ hu₂ hlt) hn1_pos]
    have hφ_lim0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
      have hq_lim : Tendsto (fun u : ℝ ↦ u / (1 - Real.exp (-u))) (𝓝[>] 0) (𝓝 1) := by
        have hd0 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) 1 0 := by
          simpa using ((hasDerivAt_neg (0 : ℝ)).exp).const_sub (1 : ℝ)
        have hslope : Tendsto (fun u : ℝ ↦ (u⁻¹ • ((1 - Real.exp (-u)) - 0))) (𝓝[≠] 0) (𝓝 1) := by
          simpa using hd0.tendsto_slope_zero
        have hinv : Tendsto (fun u : ℝ ↦ (u⁻¹ • ((1 - Real.exp (-u)) - 0))⁻¹)
            (𝓝[≠] 0) (𝓝 (1 : ℝ)⁻¹) :=
          hslope.inv₀ one_ne_zero
        have hnhds : Tendsto (fun u : ℝ ↦ (u⁻¹ • ((1 - Real.exp (-u)) - 0))⁻¹)
            (𝓝[>] 0) (𝓝 1) := by
          simpa using hinv.mono_left (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt h)
        refine hnhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu_pos : 0 < u := mem_Ioi.1 hu
        simp only [sub_zero, smul_eq_mul]
        field_simp [hu_pos.ne']
      have hlog_lim : Tendsto (fun u : ℝ ↦ Real.log (u / (1 - Real.exp (-u)))) (𝓝[>] 0) (𝓝 0) := by
        have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hq_lim
        simpa [Function.comp_def, Real.log_one] using hcomp
      have hc_lim : Tendsto (fun u : ℝ ↦ c * u) (𝓝[>] 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun u : ℝ ↦ c * u) 0 :=
          (continuous_const.mul continuous_id).continuousAt
        have h0 : Tendsto (fun u : ℝ ↦ c * u) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      simpa [φ] using (hlog_lim.const_mul ((n : ℝ) - 1)).sub hc_lim
    -- Bridge between sign of `h' t` and sign of `φ (η * t)` for `t > 0`
    have h_ratio_bridge : ∀ t > 0,
        0 < (n : ℝ) * η * (1 - Real.exp (-η * t)) ^ (n - 1) * Real.exp (-η * t) ∧
        (t ^ (n - 1) * Real.exp (-t) / ((n - 1).factorial : ℝ)) /
          ((n : ℝ) * η * (1 - Real.exp (-η * t)) ^ (n - 1) * Real.exp (-η * t)) =
        Real.exp (φ (η * t)) := by
      intro t ht
      have hu : 0 < η * t := mul_pos hη_pos ht
      have hden_pos : 0 < 1 - Real.exp (-(η * t)) := sub_pos.2 (exp_lt_one_iff.2 (by linarith))
      have hq_pos : 0 < (η * t) / (1 - Real.exp (-(η * t))) := div_pos hu hden_pos
      have hfac_eq : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred hn_ne
      have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
        Nat.cast_pos.2 (Nat.factorial_pos (n - 1))
      have hηn : (n.factorial : ℝ) * η ^ n = 1 := by
        dsimp [η]
        rw [alzerScale_rpow_natCast hn]
        have hfacn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
        field_simp [hfacn_pos.ne']
      refine ⟨?_, ?_⟩
      · have h1 : 0 < 1 - Real.exp (-η * t) := by
          convert hden_pos using 2; ring_nf
        positivity
      · have hexp_φ : Real.exp (φ (η * t)) =
            ((η * t) / (1 - Real.exp (-(η * t)))) ^ (n - 1) * Real.exp (-c * (η * t)) := by
          dsimp [φ]
          rw [Real.exp_sub, mul_comm ((n : ℝ) - 1), Real.exp_mul, Real.exp_log hq_pos,
            div_eq_mul_inv, ← Real.exp_neg, ← Nat.cast_one, ← Nat.cast_sub hn, rpow_natCast,
            Nat.cast_one, neg_mul]
        rw [hexp_φ]
        have hneg_eq : -η * t = -(η * t) := by ring
        have hc_eq : -c * (η * t) = -(1 - η) * t := by
          dsimp [c]; field_simp [hη_pos.ne']
        rw [hneg_eq, hc_eq]
        have hexp_split : Real.exp (-t) = Real.exp (-(1 - η) * t) * Real.exp (-(η * t)) := by
          rw [← exp_add]; congr 1; ring
        rw [hexp_split, div_pow]
        have hpow_split : (η * t) ^ (n - 1) * η = η ^ n * t ^ (n - 1) := by
          have hpow1 : η ^ (n - 1) * η = η ^ n := by
            conv_rhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm, pow_succ]
          calc (η * t) ^ (n - 1) * η = (η ^ (n - 1) * η) * t ^ (n - 1) := by ring
            _ = η ^ n * t ^ (n - 1) := by rw [hpow1]
        field_simp [hfac_pos.ne', hden_pos.ne', (exp_pos (-(η * t))).ne', hη_pos.ne']
        have h1 : t ^ (n - 1) = t ^ (n - 1) * ((n.factorial : ℝ) * η ^ n) := by rw [hηn, mul_one]
        calc t ^ (n - 1)
            = t ^ (n - 1) * ((n.factorial : ℝ) * η ^ n) := h1
          _ = ((n : ℝ) * ((n - 1).factorial : ℝ)) * (η ^ n * t ^ (n - 1)) := by
              rw [hfac_eq]; ring
          _ = ((n : ℝ) * ((n - 1).factorial : ℝ)) * ((η * t) ^ (n - 1) * η) := by
              rw [hpow_split]
          _ = η * ((n - 1).factorial : ℝ) * (n : ℝ) * (η * t) ^ (n - 1) := by ring
    have h_sign : ∀ t > 0, (h' t ≤ 0 ↔ φ (η * t) ≤ 0) := by
      intro t ht
      obtain ⟨hB_pos, hratio⟩ := h_ratio_bridge t ht
      dsimp [h']
      rw [sub_nonpos, ← div_le_one hB_pos, hratio, Real.exp_le_one_iff]
    have h_sign_lt : ∀ t > 0, (h' t < 0 ↔ φ (η * t) < 0) := by
      intro t ht
      obtain ⟨hB_pos, hratio⟩ := h_ratio_bridge t ht
      dsimp [h']
      rw [sub_neg, ← div_lt_one hB_pos, hratio, Real.exp_lt_one_iff]
    suffices hgoal : 0 ≤ h x by
      dsimp [h] at hgoal
      linarith
    refine antitoneOn_of_eventually_nonpos_of_tendsto_zero hh_cont hh0 h_deriv hh_lim
      (fun x₀ hx₀ hhx₀ ↦ ?_) x hx
    have hφ_x₀ : φ (η * x₀) ≤ 0 := (h_sign x₀ hx₀).1 hhx₀
    refine strictAntiOn_of_deriv_neg (convex_Ici x₀)
      (hh_cont.mono (Ici_subset_Ici.2 hx₀.le)) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    have ht_pos : 0 < t := hx₀.trans ht
    rw [(h_deriv t ht_pos).deriv]
    by_contra hnonneg
    push Not at hnonneg
    have hφ_t_ge : 0 ≤ φ (η * t) := by
      by_contra hlt_φ
      push Not at hlt_φ
      have hlt_h' := (h_sign_lt t ht_pos).2 hlt_φ
      linarith
    set u₀ : ℝ := η * x₀
    set u₂ : ℝ := η * t
    have hu₀_pos : 0 < u₀ := mul_pos hη_pos hx₀
    have hu₀_lt_u₂ : u₀ < u₂ := mul_lt_mul_of_pos_left ht hη_pos
    have hφ_cont_on : ∀ a b, 0 < a → a < b → ContinuousOn φ (Icc a b) := by
      intro a b ha _ s hs
      exact (hφ_deriv s (ha.trans_le hs.1)).continuousAt.continuousWithinAt
    have hφ_deriv_on : ∀ a b, 0 < a → a < b → ∀ s ∈ Ioo a b, HasDerivAt φ (φ' s) s := by
      intro a b ha _ s hs
      exact hφ_deriv s (ha.trans hs.1)
    have hsec : ∀ u₁ ∈ Ioo (0 : ℝ) u₀,
        (φ u₂ - φ u₀) / (u₂ - u₀) < (φ u₀ - φ u₁) / (u₀ - u₁) := by
      intro u₁ hu₁
      obtain ⟨c₁, hc₁, hdc₁⟩ :=
        exists_hasDerivAt_eq_slope φ φ' hu₁.2 (hφ_cont_on u₁ u₀ hu₁.1 hu₁.2)
          (hφ_deriv_on u₁ u₀ hu₁.1 hu₁.2)
      obtain ⟨c₂, hc₂, hdc₂⟩ :=
        exists_hasDerivAt_eq_slope φ φ' hu₀_lt_u₂ (hφ_cont_on u₀ u₂ hu₀_pos hu₀_lt_u₂)
          (hφ_deriv_on u₀ u₂ hu₀_pos hu₀_lt_u₂)
      have hder_lt : φ' c₂ < φ' c₁ :=
        hφ_anti (hu₁.1.trans hc₁.1) (hu₀_pos.trans hc₂.1) (hc₁.2.trans hc₂.1)
      linarith
    have hlim_rhs : Tendsto (fun u₁ : ℝ ↦ (φ u₀ - φ u₁) / (u₀ - u₁)) (𝓝[>] 0)
        (𝓝 (φ u₀ / u₀)) := by
      have hdiv : Tendsto (fun u₁ : ℝ ↦ (φ u₀ - φ u₁) / (u₀ - u₁)) (𝓝[>] 0)
          (𝓝 ((φ u₀ - 0) / (u₀ - 0))) :=
        Tendsto.div ((tendsto_const_nhds (x := φ u₀)).sub hφ_lim0)
          ((tendsto_const_nhds (x := u₀)).sub
            (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
          (sub_ne_zero.2 hu₀_pos.ne')
      rwa [sub_zero, sub_zero] at hdiv
    have hsec_half := hsec (u₀ / 2) ⟨half_pos hu₀_pos, half_lt_self hu₀_pos⟩
    have hlim_le_half : (φ u₀ - φ (u₀ / 2)) / (u₀ - u₀ / 2) ≤ φ u₀ / u₀ := by
      refine ge_of_tendsto hlim_rhs ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hu₀_pos)] with u₁ hu₁
      obtain ⟨d₁, hd₁, hdd₁⟩ :=
        exists_hasDerivAt_eq_slope φ φ' hu₁.2 (hφ_cont_on u₁ (u₀ / 2) hu₁.1 hu₁.2)
          (hφ_deriv_on u₁ (u₀ / 2) hu₁.1 hu₁.2)
      obtain ⟨d₂, hd₂, hdd₂⟩ :=
        exists_hasDerivAt_eq_slope φ φ' (half_lt_self hu₀_pos)
          (hφ_cont_on (u₀ / 2) u₀ (half_pos hu₀_pos) (half_lt_self hu₀_pos))
          (hφ_deriv_on (u₀ / 2) u₀ (half_pos hu₀_pos) (half_lt_self hu₀_pos))
      have hder_lt : φ' d₂ < φ' d₁ :=
        hφ_anti (hu₁.1.trans hd₁.1) ((half_pos hu₀_pos).trans hd₂.1) (hd₁.2.trans hd₂.1)
      have hsl : (φ u₀ - φ (u₀ / 2)) / (u₀ - u₀ / 2) < (φ (u₀ / 2) - φ u₁) / (u₀ / 2 - u₁) := by
        linarith
      have h1 : 0 < u₀ / 2 - u₁ := sub_pos.2 hu₁.2
      have h2 : 0 < u₀ - u₀ / 2 := sub_pos.2 (half_lt_self hu₀_pos)
      rw [div_lt_div_iff₀ h2 h1] at hsl
      rw [div_le_div_iff₀ h2 (sub_pos.2 (hu₁.2.trans (half_lt_self hu₀_pos)))]
      have hspan : u₀ - u₁ = (u₀ - u₀ / 2) + (u₀ / 2 - u₁) := by ring
      rw [hspan]
      nlinarith
    have hstrict_slope : (φ u₂ - φ u₀) / (u₂ - u₀) < φ u₀ / u₀ :=
      hsec_half.trans_le hlim_le_half
    have hrhs_nonpos : φ u₀ / u₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hφ_x₀ hu₀_pos.le
    have hlhs_nonneg : 0 ≤ (φ u₂ - φ u₀) / (u₂ - u₀) :=
      div_nonneg (by linarith) (sub_pos.2 hu₀_lt_u₂).le
    linarith

/-! ### Finite Poisson upper-tail sum form -/

/-- Lower Alzer inequality expressed directly on the finite Poisson upper-tail sum
`exp (-x) * ∑ k ∈ Finset.range n, x ^ k / k!` for every `n : ℕ` and `x ≥ 0`. -/
public theorem one_sub_one_sub_exp_pow_le_exp_mul_sum_div_factorial
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-x)) ^ n ≤
      Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← regularizedUpperGamma_natCast hn.ne' hx]
    exact one_sub_one_sub_exp_pow_le_regularizedUpperGamma hn hx

/-- Upper Alzer inequality expressed directly on the finite Poisson upper-tail sum
`exp (-x) * ∑ k ∈ Finset.range n, x ^ k / k!` for every `n : ℕ` and `x ≥ 0`. -/
public theorem exp_mul_sum_div_factorial_le_one_sub_one_sub_exp_pow
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) ≤
      1 - (1 - Real.exp (-alzerScale n * x)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← regularizedUpperGamma_natCast hn.ne' hx]
    exact regularizedUpperGamma_le_one_sub_one_sub_exp_pow hn hx

/-! ### Special cases -/

/-- At `n = 1`, both Alzer bounds coincide with `exp (-x)`. -/
public theorem alzer_gamma_equality_one {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-x)) ^ 1 = regularizedUpperGamma 1 x ∧
      regularizedUpperGamma 1 x = 1 - (1 - Real.exp (-alzerScale 1 * x)) ^ 1 := by
  rw [regularizedUpperGamma_one_left hx, alzerScale_one]
  constructor <;> ring_nf

/-- At `n = 2` and `x = 1`, both Alzer inequalities hold and `alzerScale 2 < 1`. -/
public theorem alzer_gamma_strict_two :
    alzerScale 2 < 1 ∧
      1 - (1 - Real.exp (-1)) ^ 2 ≤ regularizedUpperGamma 2 1 ∧
      regularizedUpperGamma 2 1 ≤ 1 - (1 - Real.exp (-alzerScale 2 * 1)) ^ 2 :=
  ⟨alzerScale_lt_one le_rfl,
    one_sub_one_sub_exp_pow_le_regularizedUpperGamma (by norm_num) zero_le_one,
    regularizedUpperGamma_le_one_sub_one_sub_exp_pow (by norm_num) zero_le_one⟩

end Real

end
