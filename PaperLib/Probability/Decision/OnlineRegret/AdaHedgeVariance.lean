module

public import PaperLib.Probability.Decision.OnlineRegret.AdaHedge

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Second-Order Variance Bounds for AdaHedge

This module establishes the second-order loss-variance external regret bound of de Rooij, van Erven,
Grünwald, and Koolen (2014) for the parameter-free AdaHedge forecaster defined in
`PaperLib.Probability.Decision.OnlineRegret.AdaHedge`.

## Main declarations

- `ProbabilityTheory.expertLossVariance`, `ProbabilityTheory.expertLossVariance_def`,
  `ProbabilityTheory.expertLossVariance_nonneg`, `ProbabilityTheory.expertLossVariance_eq_sub_sq`,
  `ProbabilityTheory.expertLossVariance_le_of_mem_Icc`: round-wise loss variance under a finite
  probability mass function, expansion identity, and Popoviciu range bound.
- `ProbabilityTheory.neg_log_pmf_exp_add_mean_le_variance`: one-round Bernstein-type mixability
  gap bound for an arbitrary `PMF` and learning rate $\eta > 0$ on $[0, 1]$-valued losses.
- `ProbabilityTheory.adaHedgeMixGap_le_of_variance`: one-round mixability gap bound for
  AdaHedge in terms of `expertLossVariance` when $\Delta > 0$ and $|E| > 1$.
- `ProbabilityTheory.adaHedgeCumGap_le_variance`,
  `ProbabilityTheory.externalRegret_adaHedge_le_variance`: second-order variance bounds on the
  cumulative mixability gap $\Delta_T$ and external regret of `adaHedgeForecaster`.
- `ProbabilityTheory.exists_adaHedge_variance_witness`: two-expert non-vacuity witness on `Fin 2`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Expert Loss Variance -/

section ExpertLossVariance

variable {E : Type*}

/-- Round-wise loss variance
$\mathrm{Var}_p(\ell) = \sum_{e \in E} p(e)\,(\ell(e) - \sum_{e' \in E} p(e')\,\ell(e'))^2$
of a loss vector $\ell : E \to \mathbb{R}$ under a finite distribution $p : \mathrm{PMF}\,E$. -/
noncomputable def expertLossVariance [Fintype E] (p : PMF E) (ℓ : E → ℝ) : ℝ :=
  ∑ e : E, (p e).toReal * (ℓ e - ∑ e' : E, (p e').toReal * ℓ e') ^ 2

/-- Definitional unfolding of `ProbabilityTheory.expertLossVariance`. -/
lemma expertLossVariance_def [Fintype E] (p : PMF E) (ℓ : E → ℝ) :
    expertLossVariance p ℓ =
      ∑ e : E, (p e).toReal * (ℓ e - ∑ e' : E, (p e').toReal * ℓ e') ^ 2 := by
  unfold expertLossVariance; rfl

/-- `expertLossVariance` is always nonnegative. -/
lemma expertLossVariance_nonneg [Fintype E] (p : PMF E) (ℓ : E → ℝ) :
    0 ≤ expertLossVariance p ℓ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Algebraic expansion
$\mathrm{Var}_p(\ell) = \sum_{e \in E} p(e)\,\ell(e)^2 - (\sum_{e \in E} p(e)\,\ell(e))^2$. -/
lemma expertLossVariance_eq_sub_sq [Fintype E] (p : PMF E) (ℓ : E → ℝ) :
    expertLossVariance p ℓ =
      (∑ e : E, (p e).toReal * ℓ e ^ 2) - (∑ e : E, (p e).toReal * ℓ e) ^ 2 := by
  set μ := ∑ e : E, (p e).toReal * ℓ e
  have hterm : ∀ e : E, (p e).toReal * (ℓ e - μ) ^ 2 =
      (p e).toReal * ℓ e ^ 2 - 2 * μ * ((p e).toReal * ℓ e) + μ ^ 2 * (p e).toReal := fun e ↦ by
    ring
  calc
    expertLossVariance p ℓ =
        ∑ e : E, ((p e).toReal * ℓ e ^ 2 - 2 * μ * ((p e).toReal * ℓ e) + μ ^ 2 * (p e).toReal) :=
      Finset.sum_congr rfl fun e _ ↦ hterm e
    _ = (∑ e : E, (p e).toReal * ℓ e ^ 2) - 2 * μ * (∑ e : E, (p e).toReal * ℓ e) +
        μ ^ 2 * (∑ e : E, (p e).toReal) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ e : E, (p e).toReal * ℓ e ^ 2) - μ ^ 2 := by
      rw [p.sum_toReal_eq_one]
      change (∑ e : E, (p e).toReal * ℓ e ^ 2) - 2 * μ * μ + μ ^ 2 * 1 =
        (∑ e : E, (p e).toReal * ℓ e ^ 2) - μ ^ 2
      ring

/-- Popoviciu variance bound: whenever $\ell(e) \in [a, b]$ for all $e \in E$,
$\mathrm{Var}_p(\ell) \le (b - a)^2 / 4$. -/
theorem expertLossVariance_le_of_mem_Icc [Fintype E] (p : PMF E) {a b : ℝ} {ℓ : E → ℝ}
    (hℓ : ∀ e, ℓ e ∈ Set.Icc a b) :
    expertLossVariance p ℓ ≤ (b - a) ^ 2 / 4 := by
  rw [expertLossVariance_eq_sub_sq]
  set μ := ∑ e : E, (p e).toReal * ℓ e
  have hpt : ∀ e : E, (p e).toReal * ℓ e ^ 2 ≤ (p e).toReal * ((a + b) * ℓ e - a * b) := by
    intro e
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    nlinarith [(hℓ e).1, (hℓ e).2]
  have hsum : ∑ e : E, (p e).toReal * ℓ e ^ 2 ≤ (a + b) * μ - a * b := by
    calc
      ∑ e : E, (p e).toReal * ℓ e ^ 2 ≤
          ∑ e : E, (p e).toReal * ((a + b) * ℓ e - a * b) := Finset.sum_le_sum fun e _ ↦ hpt e
      _ = (a + b) * (∑ e : E, (p e).toReal * ℓ e) - a * b * (∑ e : E, (p e).toReal) := by
        rw [show (∑ e : E, (p e).toReal * ((a + b) * ℓ e - a * b)) =
            ∑ e : E, ((a + b) * ((p e).toReal * ℓ e) - (a * b) * (p e).toReal) from
          Finset.sum_congr rfl fun e _ ↦ by ring]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (a + b) * μ - a * b := by rw [p.sum_toReal_eq_one, mul_one]
  nlinarith [sq_nonneg (μ - (a + b) / 2)]

end ExpertLossVariance

/-! ### Bernstein Mixability Inequality and Second-Order Variance Bound -/

section AdaHedgeVarianceBound

variable {E : Type*}

private lemma pmf_exp_sum_pos [Fintype E] (p : PMF E) (g : E → ℝ) :
    0 < ∑ e : E, (p e).toReal * Real.exp (g e) := by
  obtain ⟨e₀, he₀⟩ := p.support_nonempty
  exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    ⟨e₀, Finset.mem_univ e₀, mul_pos
      (ENNReal.toReal_pos ((PMF.mem_support_iff p e₀).mp he₀) (p.apply_ne_top e₀))
      (Real.exp_pos _)⟩

private lemma exp_neg_le_one_sub_add_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let g : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
  have hg_diff : Differentiable ℝ g := by fun_prop
  have hg_deriv : ∀ s : ℝ, deriv g s = -1 + s + Real.exp (-s) := fun s ↦ by
    have h1 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
      ((hasDerivAt_pow 2 s).div_const 2)
    have h2 := ((hasDerivAt_id s).neg).exp
    have hd : HasDerivAt g (0 - 1 + (2 : ℕ) * s ^ (2 - 1) / 2 - Real.exp (-s) * -1) s :=
      (h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [g, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, id_eq])
    exact hd.deriv.trans (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun s _ ↦ ?_
    rw [hg_deriv]
    linarith [Real.add_one_le_exp (-s)]
  have hg0 : g 0 ≤ g y := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  dsimp only [g] at hg0
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at hg0
  linarith

private lemma exp_le_quadratic_on_unit {η t : ℝ} (hη : 0 < η) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (η * t) ≤ 1 + η * t + (Real.exp η - 1 - η) * t ^ 2 := by
  rcases ht0.eq_or_lt with rfl | ht0_lt
  · simp
  rcases ht1.eq_or_lt with rfl | ht1_lt
  · simp
  by_contra hlt
  push Not at hlt
  let c := Real.exp η - 1 - η
  let f : ℝ → ℝ := fun s ↦ 1 + η * s + c * s ^ 2 - Real.exp (η * s)
  let df : ℝ → ℝ := fun s ↦ η + 2 * c * s - η * Real.exp (η * s)
  let d2f : ℝ → ℝ := fun s ↦ 2 * c - η ^ 2 * Real.exp (η * s)
  have hf_diff : Differentiable ℝ f := by fun_prop
  have hdf_diff : Differentiable ℝ df := by fun_prop
  have hf_deriv : ∀ s : ℝ, deriv f s = df s := fun s ↦ by
    have h1 := ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul η)).add
      ((hasDerivAt_pow 2 s).const_mul c)
    have h2 := ((hasDerivAt_id s).const_mul η).exp
    have hd : HasDerivAt f (0 + η * 1 + c * ((2 : ℕ) * s ^ (2 - 1)) -
        Real.exp (η * s) * (η * 1)) s :=
      (h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp only [f, Pi.sub_apply, Pi.add_apply, id_eq])
    exact hd.deriv.trans (by dsimp only [df]; ring)
  have hdf_deriv : ∀ s : ℝ, deriv df s = d2f s := fun s ↦ by
    have h1 := (hasDerivAt_const s η).add ((hasDerivAt_id s).const_mul (2 * c))
    have h2 := (((hasDerivAt_id s).const_mul η).exp).const_mul η
    have hd : HasDerivAt df (0 + 2 * c * 1 - η * (Real.exp (η * s) * (η * 1))) s :=
      (h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [df, Pi.sub_apply, Pi.add_apply, id_eq])
    exact hd.deriv.trans (by simp only [d2f]; ring)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f, c]
  have hft : f t < 0 := sub_lt_zero.mpr hlt
  obtain ⟨c1, hc1, hslope1⟩ := exists_deriv_eq_slope f ht0_lt hf_diff.continuous.continuousOn
    hf_diff.differentiableOn
  obtain ⟨c2, hc2, hslope2⟩ := exists_deriv_eq_slope f ht1_lt hf_diff.continuous.continuousOn
    hf_diff.differentiableOn
  have hdc1 : df c1 < 0 := by
    rw [← hf_deriv, hslope1, hf0, sub_zero]
    exact div_neg_of_neg_of_pos hft (sub_pos.mpr ht0_lt)
  have hdc2 : 0 < df c2 := by
    rw [← hf_deriv, hslope2, hf1, zero_sub]
    exact div_pos (neg_pos.mpr hft) (sub_pos.mpr ht1_lt)
  have hc1_pos : 0 < c1 := hc1.1
  have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
  obtain ⟨d1, hd1, h2slope1⟩ := exists_deriv_eq_slope df hc1_pos hdf_diff.continuous.continuousOn
    hdf_diff.differentiableOn
  obtain ⟨d2, hd2, h2slope2⟩ := exists_deriv_eq_slope df hc12 hdf_diff.continuous.continuousOn
    hdf_diff.differentiableOn
  have hdf0 : df 0 = 0 := by simp [df]
  have hd2_1 : d2f d1 < 0 := by
    rw [← hdf_deriv, h2slope1, hdf0, sub_zero]
    exact div_neg_of_neg_of_pos hdc1 (sub_pos.mpr hc1_pos)
  have hd2_2 : 0 < d2f d2 := by
    rw [← hdf_deriv, h2slope2]
    exact div_pos (sub_pos.mpr (lt_trans hdc1 hdc2)) (sub_pos.mpr hc12)
  have hd12 : d1 < d2 := lt_trans hd1.2 hd2.1
  have hexp_lt : Real.exp (η * d1) < Real.exp (η * d2) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hd12 hη)
  have hsq_pos : 0 < η ^ 2 := sq_pos_of_pos hη
  dsimp only [d2f] at hd2_1 hd2_2
  nlinarith

private lemma exp_neg_mul_le_quadratic {η x : ℝ} (hη : 0 < η) (hx : -1 ≤ x) :
    Real.exp (-η * x) ≤ 1 - η * x + (Real.exp η - 1 - η) * x ^ 2 := by
  rcases le_or_gt x 0 with hx_le | hx_pos
  · have h := exp_le_quadratic_on_unit hη (neg_nonneg.mpr hx_le) (by linarith)
    convert h using 2 <;> ring
  · have hy : 0 ≤ η * x := mul_nonneg hη.le hx_pos.le
    have h1 := exp_neg_le_one_sub_add_half_sq hy
    have h0 : ∑ i ∈ Finset.range 3, η ^ i / (i.factorial : ℝ) = 1 + η + η ^ 2 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      norm_num
    have hexp_sum : 1 + η + η ^ 2 / 2 ≤ Real.exp η := h0 ▸ Real.sum_le_exp_of_nonneg hη.le 3
    have hcoeff : η ^ 2 / 2 ≤ Real.exp η - 1 - η := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x)
    have hrew : -η * x = -(η * x) := by ring
    have hsq : (η * x) ^ 2 / 2 = η ^ 2 / 2 * x ^ 2 := by ring
    rw [hrew]
    linarith

/-- **One-round Bernstein-type variance bound**: for $\eta > 0$ and losses $\ell(e) \in [0, 1]$,
$\sum_e p(e)\,\ell(e) + \eta^{-1} \ln \sum_e p(e) e^{-\eta \ell(e)} \le
\frac{e^\eta - 1 - \eta}{\eta}\,\mathrm{Var}_p(\ell)$. -/
theorem neg_log_pmf_exp_add_mean_le_variance [Fintype E] (p : PMF E) {ℓ : E → ℝ}
    (hℓ : ∀ e, ℓ e ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η) :
    (∑ e : E, (p e).toReal * ℓ e) +
        Real.log (∑ e : E, (p e).toReal * Real.exp (-η * ℓ e)) / η ≤
      ((Real.exp η - 1 - η) / η) * expertLossVariance p ℓ := by
  set μ := ∑ e : E, (p e).toReal * ℓ e
  set x : E → ℝ := fun e ↦ ℓ e - μ
  have hμ_le : μ ≤ 1 := by
    calc
      μ ≤ ∑ e : E, (p e).toReal * 1 :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hℓ e).2 ENNReal.toReal_nonneg
      _ = 1 := by simp [p.sum_toReal_eq_one]
  have hx_ge : ∀ e : E, -1 ≤ x e := fun e ↦ by dsimp only [x]; linarith [(hℓ e).1]
  have hx_mean : ∑ e : E, (p e).toReal * x e = 0 := by
    dsimp only [x]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    exact sub_self μ
  have hZ_factor : (∑ e : E, (p e).toReal * Real.exp (-η * ℓ e)) =
      Real.exp (-η * μ) * ∑ e : E, (p e).toReal * Real.exp (-η * x e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hexp : Real.exp (-η * ℓ e) = Real.exp (-η * μ) * Real.exp (-η * x e) := by
      rw [← Real.exp_add]; congr 1; dsimp only [x]; ring
    rw [hexp]; ring
  have hZx_pos : 0 < ∑ e : E, (p e).toReal * Real.exp (-η * x e) :=
    pmf_exp_sum_pos p (fun e ↦ -η * x e)
  have hlog_eq : Real.log (∑ e : E, (p e).toReal * Real.exp (-η * ℓ e)) =
      -η * μ + Real.log (∑ e : E, (p e).toReal * Real.exp (-η * x e)) := by
    rw [hZ_factor, Real.log_mul (Real.exp_pos _).ne' hZx_pos.ne', Real.log_exp]
  have hZx_le : ∑ e : E, (p e).toReal * Real.exp (-η * x e) ≤
      1 + (Real.exp η - 1 - η) * expertLossVariance p ℓ := by
    calc
      ∑ e : E, (p e).toReal * Real.exp (-η * x e) ≤
          ∑ e : E, (p e).toReal * (1 - η * x e + (Real.exp η - 1 - η) * x e ^ 2) :=
        Finset.sum_le_sum fun e _ ↦
          mul_le_mul_of_nonneg_left (exp_neg_mul_le_quadratic hη (hx_ge e)) ENNReal.toReal_nonneg
      _ = (∑ e : E, (p e).toReal) - η * (∑ e : E, (p e).toReal * x e) +
          (Real.exp η - 1 - η) * expertLossVariance p ℓ := by
        rw [expertLossVariance_def]
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one,
          Finset.mul_sum]
        congr 1
        · congr 1
          exact Finset.sum_congr rfl fun e _ ↦ by ring
        · exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ = 1 + (Real.exp η - 1 - η) * expertLossVariance p ℓ := by
        rw [p.sum_toReal_eq_one, hx_mean, mul_zero, sub_zero]
  have hlog_le : Real.log (∑ e : E, (p e).toReal * Real.exp (-η * x e)) ≤
      (Real.exp η - 1 - η) * expertLossVariance p ℓ := by
    linarith [Real.log_le_sub_one_of_pos hZx_pos]
  rw [hlog_eq, add_div]
  have hleft : μ + ((-η * μ) / η +
      Real.log (∑ e : E, (p e).toReal * Real.exp (-η * x e)) / η) =
      Real.log (∑ e : E, (p e).toReal * Real.exp (-η * x e)) / η := by
    field_simp [hη.ne']
    ring
  rw [hleft]
  calc
    Real.log (∑ e : E, (p e).toReal * Real.exp (-η * x e)) / η ≤
        ((Real.exp η - 1 - η) * expertLossVariance p ℓ) / η :=
      div_le_div_of_nonneg_right hlog_le hη.le
    _ = ((Real.exp η - 1 - η) / η) * expertLossVariance p ℓ := by ring

/-- **One-round AdaHedge variance bound**: when $\Delta > 0$, $|E| > 1$, and $\ell(e) \in [0, 1]$,
$\delta(\Delta, L, \ell) \le \frac{e^\eta - 1 - \eta}{\eta}\,\mathrm{Var}_{p_{\Delta, L}}(\ell)$
with $\eta = (\ln |E|) / \Delta$. -/
theorem adaHedgeMixGap_le_of_variance [Fintype E] [Nonempty E] {Δ : ℝ} (hΔ : 0 < Δ)
    (hcard : 1 < Fintype.card E) (L : E → ℝ) {ℓ : E → ℝ} (hℓ : ∀ e, ℓ e ∈ Set.Icc (0 : ℝ) 1) :
    let η := Real.log (Fintype.card E) / Δ
    adaHedgeMixGap Δ L ℓ ≤
      ((Real.exp η - 1 - η) / η) * expertLossVariance (adaHedgeDist Δ L) ℓ := by
  intro η
  have hη : 0 < η := div_pos (Real.log_pos (by exact_mod_cast hcard)) hΔ
  have hcond : ¬ (Δ ≤ 0 ∨ Fintype.card E ≤ 1) := by push Not; exact ⟨hΔ, hcard⟩
  rw [adaHedgeMixGap_def, adaHedgeHedgeLoss_def, adaHedgeMixLoss_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  have h1 := neg_log_pmf_exp_add_mean_le_variance (adaHedgeDist Δ L) hℓ hη
  have hmean : ∑ e : E, (adaHedgeDist Δ L e).toReal * ℓ e = ∑ e : E, adaHedgeWeight Δ L e * ℓ e :=
    Finset.sum_congr rfl fun e _ ↦ by rw [adaHedgeDist_apply_toReal]
  have hexp : ∑ e : E, (adaHedgeDist Δ L e).toReal * Real.exp (-η * ℓ e) =
      ∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * ℓ e) :=
    Finset.sum_congr rfl fun e _ ↦ by rw [adaHedgeDist_apply_toReal]
  have hmix : -(1 / η) * Real.log (∑ e : E, adaHedgeWeight Δ L e * Real.exp (-η * ℓ e)) =
      -(Real.log (∑ e : E, (adaHedgeDist Δ L e).toReal * Real.exp (-η * ℓ e)) / η) := by
    rw [hexp]; ring
  dsimp only [η] at h1 hmix ⊢
  rw [← hmean, hmix, sub_neg_eq_add]
  exact h1

private lemma exp_sub_one_sub_le_cubic {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 3 / 2) :
    Real.exp η - 1 - η ≤ η ^ 2 / 2 + η ^ 3 / 3 := by
  set y := η / 2
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hy1 : y ≤ 1 := by dsimp only [y]; linarith
  have hb : Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * 5 / 96 := by
    have h := Real.exp_bound' hy0 hy1 (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp_sq : Real.exp η = Real.exp y ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [y]; ring
  have hsq_le : Real.exp y ^ 2 ≤
      (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * 5 / 96) ^ 2 := by
    have hnn : 0 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * 5 / 96 := by positivity
    nlinarith [Real.exp_pos y]
  have hpoly : (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * 5 / 96) ^ 2 ≤
      1 + 2 * y + 2 * y ^ 2 + 8 / 3 * y ^ 3 := by
    have hy2 : y ^ 2 ≤ y := by nlinarith
    have hy3 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have hy4 : y ^ 4 ≤ y ^ 3 := by nlinarith
    have hy5 : y ^ 5 ≤ y ^ 3 := by nlinarith
    have hy6 : y ^ 6 ≤ y ^ 3 := by nlinarith
    have hy7 : y ^ 7 ≤ y ^ 3 := by nlinarith
    have hy8 : y ^ 8 ≤ y ^ 3 := by nlinarith
    nlinarith
  have hηy : η = 2 * y := by dsimp only [y]; ring
  rw [hexp_sq, hηy]
  linarith

private lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 < 8 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hlt : Real.exp (2 / 3) < 2 := by
    by_contra hge
    push Not at hge
    have hpow : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    have harg : (3 : ℕ) * ((2 : ℝ) / 3) = 2 := by norm_num
    rw [harg] at hpow
    linarith
  calc
    (2 : ℝ) / 3 = Real.log (Real.exp (2 / 3)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hlt

private lemma adaHedgeCumGap_eq_zero_of_card_eq_one [Fintype E] [Nonempty E]
    (hcard : Fintype.card E = 1) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    adaHedgeCumGap ℓ t = 0 := by
  have hsub : Subsingleton E := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  obtain ⟨e₀⟩ := ‹Nonempty E›
  induction t with
  | zero => exact adaHedgeCumGap_zero ℓ
  | succ t ih =>
    rw [adaHedgeCumGap_succ, ih, zero_add, adaHedgeMixGap_def, adaHedgeHedgeLoss_def,
      adaHedgeMixLoss_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl le_rfl) h]
    have hw_sum := sum_adaHedgeWeight_eq_one (0 : ℝ) (cumExpertLoss ℓ t)
    have hwt_e0 : adaHedgeWeight (0 : ℝ) (cumExpertLoss ℓ t) e₀ = 1 := by
      rwa [Finset.sum_eq_single e₀ (fun b _ hb ↦ absurd (Subsingleton.elim b e₀) hb)
        (fun h ↦ absurd (Finset.mem_univ e₀) h)] at hw_sum
    have hhedge : ∑ e : E, adaHedgeWeight (0 : ℝ) (cumExpertLoss ℓ t) e * ℓ t e = ℓ t e₀ := by
      rw [Finset.sum_eq_single e₀ (fun b _ hb ↦ absurd (Subsingleton.elim b e₀) hb)
        (fun h ↦ absurd (Finset.mem_univ e₀) h), hwt_e0, one_mul]
    have hmix : (adaHedgeLeaders (cumExpertLoss ℓ t)).inf'
        (adaHedgeLeaders_nonempty _) (ℓ t) = ℓ t e₀ := by
      obtain ⟨e₁, he₁⟩ := adaHedgeLeaders_nonempty (cumExpertLoss ℓ t)
      exact le_antisymm (Subsingleton.elim e₁ e₀ ▸ Finset.inf'_le (ℓ t) he₁)
        (Finset.le_inf' _ _ fun c _ ↦ (congrArg (ℓ t) (Subsingleton.elim c e₀)).ge)
    linarith

private lemma adaHedgePotential_step_variance [Fintype E] [Nonempty E] {ℓ : ℕ → E → ℝ} {t : ℕ}
    (hℓ : ∀ e, ℓ t e ∈ Set.Icc (0 : ℝ) 1) (hE : 2 ≤ Fintype.card E)
    (hΔ_gt : (2 / 3 : ℝ) * Real.log (Fintype.card E) < adaHedgeCumGap ℓ t) :
    (adaHedgeCumGap ℓ (t + 1) - (2 / 3 : ℝ) * Real.log (Fintype.card E)) ^ 2 ≤
      (adaHedgeCumGap ℓ t - (2 / 3 : ℝ) * Real.log (Fintype.card E)) ^ 2 +
        Real.log (Fintype.card E) * expertLossVariance (adaHedgeForecaster ℓ t) (ℓ t) := by
  set L := Real.log (Fintype.card E)
  set Δ := adaHedgeCumGap ℓ t
  set δ := adaHedgeMixGap Δ (cumExpertLoss ℓ t) (ℓ t)
  set v := expertLossVariance (adaHedgeForecaster ℓ t) (ℓ t)
  have hL_gt : (2 / 3 : ℝ) < L := by
    have hlog2 : Real.log 2 ≤ L :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hE)
    linarith [two_thirds_lt_log_two]
  have hL_pos : 0 < L := by linarith
  have hΔ_pos : 0 < Δ := by linarith
  have hδ_nn : 0 ≤ δ := adaHedgeMixGap_nonneg Δ (cumExpertLoss ℓ t) (ℓ t)
  have hv_nn : 0 ≤ v := expertLossVariance_nonneg _ _
  have hv_le : v ≤ 1 / 4 := by
    have h := expertLossVariance_le_of_mem_Icc (adaHedgeForecaster ℓ t) hℓ
    norm_num at h
    exact h
  set η := L / Δ
  have hη_pos : 0 < η := div_pos hL_pos hΔ_pos
  have hη_lt : η < 3 / 2 := by
    rw [show η = L / Δ from rfl, div_lt_iff₀ hΔ_pos]
    linarith
  have hδ_rate : δ ≤ ((Real.exp η - 1 - η) / η) * v := by
    dsimp only [δ, η, Δ, v]
    rw [adaHedgeForecaster_def]
    exact adaHedgeMixGap_le_of_variance hΔ_pos (by omega : 1 < Fintype.card E)
      (cumExpertLoss ℓ t) hℓ
  have hexp_cub := exp_sub_one_sub_le_cubic hη_pos.le hη_lt.le
  have hrate_bound : (Real.exp η - 1 - η) / η ≤ L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2) := by
    calc
      (Real.exp η - 1 - η) / η ≤ (η ^ 2 / 2 + η ^ 3 / 3) / η :=
        div_le_div_of_nonneg_right hexp_cub hη_pos.le
      _ = η / 2 + η ^ 2 / 3 := by field_simp [hη_pos.ne']
      _ = L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2) := by dsimp only [η]; ring
  have hδ_bound : δ ≤ (L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2)) * v :=
    hδ_rate.trans (mul_le_mul_of_nonneg_right hrate_bound hv_nn)
  have hδ_crude : δ ≤ L / (4 * Δ) := by
    have h1 : L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2) ≤ L / Δ := by
      have hsub : L / Δ - (L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2)) =
          L / (6 * Δ ^ 2) * (3 * Δ - 2 * L) := by field_simp [hΔ_pos.ne']; ring
      have hpos : 0 < L / (6 * Δ ^ 2) * (3 * Δ - 2 * L) :=
        mul_pos (div_pos hL_pos (by positivity)) (by linarith)
      linarith
    calc
      δ ≤ (L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2)) * v := hδ_bound
      _ ≤ (L / Δ) * (1 / 4) := mul_le_mul h1 hv_le hv_nn (div_nonneg hL_pos.le hΔ_pos.le)
      _ = L / (4 * Δ) := by ring
  have hlin_pos : 0 < 2 * Δ - 4 / 3 * L := by linarith
  have hstep_sq : (Δ + δ - 2 / 3 * L) ^ 2 - (Δ - 2 / 3 * L) ^ 2 ≤
      (2 * Δ - 4 / 3 * L + L / (4 * Δ)) * ((L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2)) * v) := by
    have hid : (Δ + δ - 2 / 3 * L) ^ 2 - (Δ - 2 / 3 * L) ^ 2 = (2 * Δ - 4 / 3 * L + δ) * δ := by
      ring
    rw [hid]
    exact mul_le_mul (by linarith) hδ_bound hδ_nn (by positivity)
  have hprod_le : (2 * Δ - 4 / 3 * L + L / (4 * Δ)) * (L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2)) ≤ L := by
    have hdiff : L - (2 * Δ - 4 / 3 * L + L / (4 * Δ)) * (L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2)) =
        L ^ 2 / (36 * Δ ^ 3) * (16 * L * Δ - 9 / 2 * Δ - 3 * L) := by
      field_simp [hΔ_pos.ne']; ring
    have hinner : 0 < 16 * L * Δ - 9 / 2 * Δ - 3 * L := by nlinarith
    have hpos : 0 < L ^ 2 / (36 * Δ ^ 3) * (16 * L * Δ - 9 / 2 * Δ - 3 * L) :=
      mul_pos (div_pos (sq_pos_of_pos hL_pos) (by positivity)) hinner
    linarith
  rw [adaHedgeCumGap_succ]
  change (Δ + δ - 2 / 3 * L) ^ 2 ≤ (Δ - 2 / 3 * L) ^ 2 + L * v
  have hmul_v : (2 * Δ - 4 / 3 * L + L / (4 * Δ)) * ((L / (2 * Δ) + L ^ 2 / (3 * Δ ^ 2)) * v) ≤
      L * v := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hprod_le hv_nn
  linarith

/-- **Second-order variance bound on the cumulative mixability gap**: for losses in $[0, 1]$,
$\Delta_T \le \sqrt{\ln |E| \sum_{t < T} \mathrm{Var}_{p_t}(\ell_t)} + \frac{2}{3}\ln |E| + 1$. -/
theorem adaHedgeCumGap_le_variance [Fintype E] [Nonempty E] {T : ℕ} {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc (0 : ℝ) 1) :
    adaHedgeCumGap ℓ T ≤
      Real.sqrt (Real.log (Fintype.card E) *
        ∑ t ∈ Finset.range T, expertLossVariance (adaHedgeForecaster ℓ t) (ℓ t)) +
      (2 / 3 : ℝ) * Real.log (Fintype.card E) + 1 := by
  set L := Real.log (Fintype.card E)
  have hL_nn : 0 ≤ L := Real.log_natCast_nonneg _
  by_cases hcard1 : Fintype.card E = 1
  · rw [adaHedgeCumGap_eq_zero_of_card_eq_one hcard1 ℓ T]
    have hsqrt_nn : 0 ≤ Real.sqrt (L *
        ∑ t ∈ Finset.range T, expertLossVariance (adaHedgeForecaster ℓ t) (ℓ t)) :=
      Real.sqrt_nonneg _
    linarith
  have hE : 2 ≤ Fintype.card E := by have := Fintype.card_pos (α := E); omega
  let V : ℕ → ℝ := fun t ↦
    ∑ s ∈ Finset.range t, expertLossVariance (adaHedgeForecaster ℓ s) (ℓ s)
  have hinv : ∀ t ≤ T, adaHedgeCumGap ℓ t ≤ (2 / 3 : ℝ) * L ∨
      (adaHedgeCumGap ℓ t - (2 / 3 : ℝ) * L) ^ 2 ≤ L * V t + 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      left
      rw [adaHedgeCumGap_zero]
      linarith
    | succ t ih =>
      intro hst
      have ht : t < T := Nat.lt_of_succ_le hst
      rcases le_or_gt (adaHedgeCumGap ℓ (t + 1)) ((2 / 3 : ℝ) * L) with hle | hgt
      · exact Or.inl hle
      · right
        have hgap1 : adaHedgeMixGap (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) (ℓ t) ≤ 1 := by
          have h := adaHedgeMixGap_le_sub (adaHedgeCumGap ℓ t) (cumExpertLoss ℓ t) (hℓ t ht)
          linarith
        rcases ih ht.le with ht_le | _
        · have hsub_nn : 0 ≤ adaHedgeCumGap ℓ (t + 1) - (2 / 3 : ℝ) * L := by linarith
          have hsub_le : adaHedgeCumGap ℓ (t + 1) - (2 / 3 : ℝ) * L ≤ 1 := by
            rw [adaHedgeCumGap_succ]; linarith
          have hsq1 : (adaHedgeCumGap ℓ (t + 1) - (2 / 3 : ℝ) * L) ^ 2 ≤ 1 := by nlinarith
          have hV_nn : 0 ≤ V (t + 1) :=
            Finset.sum_nonneg fun s _ ↦ expertLossVariance_nonneg _ _
          exact hsq1.trans (le_add_of_nonneg_left (mul_nonneg hL_nn hV_nn))
        · rcases le_or_gt (adaHedgeCumGap ℓ t) ((2 / 3 : ℝ) * L) with ht_le2 | hgt_prev
          · have hsub_nn : 0 ≤ adaHedgeCumGap ℓ (t + 1) - (2 / 3 : ℝ) * L := by linarith
            have hsub_le : adaHedgeCumGap ℓ (t + 1) - (2 / 3 : ℝ) * L ≤ 1 := by
              rw [adaHedgeCumGap_succ]; linarith
            have hsq1 : (adaHedgeCumGap ℓ (t + 1) - (2 / 3 : ℝ) * L) ^ 2 ≤ 1 := by nlinarith
            have hV_nn : 0 ≤ V (t + 1) :=
              Finset.sum_nonneg fun s _ ↦ expertLossVariance_nonneg _ _
            exact hsq1.trans (le_add_of_nonneg_left (mul_nonneg hL_nn hV_nn))
          · have hstep := adaHedgePotential_step_variance (hℓ t ht) hE hgt_prev
            have hVs : V (t + 1) = V t + expertLossVariance (adaHedgeForecaster ℓ t) (ℓ t) :=
              Finset.sum_range_succ _ t
            rw [hVs]
            nlinarith
  rcases hinv T le_rfl with hle | hsq
  · have hsqrt_nn : 0 ≤ Real.sqrt (L * V T) := Real.sqrt_nonneg _
    linarith
  · have hV_nn : 0 ≤ V T := Finset.sum_nonneg fun s _ ↦ expertLossVariance_nonneg _ _
    have hLV_nn : 0 ≤ L * V T := mul_nonneg hL_nn hV_nn
    have hsub_le : adaHedgeCumGap ℓ T - (2 / 3 : ℝ) * L ≤ Real.sqrt (L * V T + 1) :=
      Real.le_sqrt_of_sq_le hsq
    have hsqrt_le : Real.sqrt (L * V T + 1) ≤ Real.sqrt (L * V T) + 1 := by
      have hsq_rhs : L * V T + 1 ≤ (Real.sqrt (L * V T) + 1) ^ 2 := by
        nlinarith [Real.sq_sqrt hLV_nn, Real.sqrt_nonneg (L * V T)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_rhs⟩
    linarith

/-- **Second-order variance external regret bound for AdaHedge** (de Rooij, van Erven, Grünwald,
and Koolen 2014): on losses $\ell_t(e) \in [0, 1]$, external regret satisfies
$\mathrm{Regret}_T \le 2\sqrt{\ln |E| \sum_{t < T} \mathrm{Var}_{p_t}(\ell_t)} +
\frac{4}{3}\ln |E| + 2$. -/
theorem externalRegret_adaHedge_le_variance [Fintype E] [Nonempty E] {T : ℕ} {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc (0 : ℝ) 1) :
    externalRegret ℓ (adaHedgeForecaster ℓ) T ≤
      2 * Real.sqrt (Real.log (Fintype.card E) *
        ∑ t ∈ Finset.range T, expertLossVariance (adaHedgeForecaster ℓ t) (ℓ t)) +
      (4 / 3 : ℝ) * Real.log (Fintype.card E) + 2 := by
  have h1 := externalRegret_adaHedge_le_two_mul_cumMixGap ℓ T
  have h2 := adaHedgeCumGap_le_variance hℓ
  linarith

/-- Non-vacuity witness on `Fin 2`: there exists a $[0, 1]$-valued loss sequence with positive
round-$0$ variance and positive cumulative mixability gap $\Delta_2 > 0$ satisfying
`externalRegret_adaHedge_le_variance`. -/
theorem exists_adaHedge_variance_witness :
    ∃ ℓ : ℕ → Fin 2 → ℝ,
      (∀ t < 2, ∀ e : Fin 2, ℓ t e ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < expertLossVariance (adaHedgeForecaster ℓ 0) (ℓ 0) ∧
      0 < adaHedgeCumGap ℓ 2 ∧
      externalRegret ℓ (adaHedgeForecaster ℓ) 2 ≤
        2 * Real.sqrt (Real.log (Fintype.card (Fin 2)) *
          ∑ t ∈ Finset.range 2, expertLossVariance (adaHedgeForecaster ℓ t) (ℓ t)) +
        (4 / 3 : ℝ) * Real.log (Fintype.card (Fin 2)) + 2 := by
  let ℓ : ℕ → Fin 2 → ℝ := fun _ e ↦ if e = 0 then 0 else 1
  have hℓ : ∀ t < 2, ∀ e : Fin 2, ℓ t e ∈ Set.Icc (0 : ℝ) 1 := fun _ _ e ↦ by
    fin_cases e <;> simp [ℓ]
  have hvar0 : expertLossVariance (adaHedgeForecaster ℓ 0) (ℓ 0) = 1 / 4 := by
    rw [adaHedgeForecaster_zero, expertLossVariance_eq_sub_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ℓ]
    norm_num
  have hΔ1 : adaHedgeCumGap ℓ 1 = 1 / 2 := by
    have hL0 : cumExpertLoss ℓ 0 = 0 := funext (cumExpertLoss_zero ℓ)
    have hm0 : (adaHedgeLeaders (0 : Fin 2 → ℝ)).inf'
        (adaHedgeLeaders_nonempty _) (ℓ 0) = 0 :=
      le_antisymm ((Finset.inf'_le (ℓ 0) (by simp : (0 : Fin 2) ∈ adaHedgeLeaders 0)).trans_eq
          (by simp [ℓ]))
        (Finset.le_inf' _ _ fun e _ ↦ by fin_cases e <;> simp [ℓ])
    rw [adaHedgeCumGap_succ, adaHedgeCumGap_zero, zero_add, hL0, adaHedgeMixGap_def,
      adaHedgeHedgeLoss_def, adaHedgeMixLoss_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl le_rfl) h, hm0, sub_zero, Fin.sum_univ_two,
      adaHedgeWeight_of_nonpos_of_mem le_rfl (by simp),
      adaHedgeWeight_of_nonpos_of_mem le_rfl (by simp), adaHedgeLeaders_zero]
    simp [ℓ]
  have hΔ2 : 0 < adaHedgeCumGap ℓ 2 := by
    rw [adaHedgeCumGap_succ, hΔ1]
    linarith [adaHedgeMixGap_nonneg (1 / 2) (cumExpertLoss ℓ 1) (ℓ 1)]
  refine ⟨ℓ, hℓ, by linarith, hΔ2, externalRegret_adaHedge_le_variance hℓ⟩

end AdaHedgeVarianceBound

end ProbabilityTheory
