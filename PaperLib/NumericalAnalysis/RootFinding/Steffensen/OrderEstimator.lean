module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Approximated Computational Order of Convergence (ACOC)

Asymptotic convergence-order theory for the root-independent Approximated Computational Order of
Convergence (ACOC) estimator (Cordero and Torregrosa, 2007) on scalar sequences
$x : \mathbb{N} \to \mathbb{R}$:
$$\hat{p}_n =
  \frac{\ln(|x_{n+1} - x_n| / |x_n - x_{n-1}|)}{\ln(|x_n - x_{n-1}| / |x_{n-1} - x_{n-2}|)}.$$

## Main declarations

- **Estimator and algebraic invariances**: `PaperLib.NumericalAnalysis.acocOrder`,
  `PaperLib.NumericalAnalysis.acocOrder_def`, `PaperLib.NumericalAnalysis.acocOrder_const`,
  `PaperLib.NumericalAnalysis.acocOrder_add_const`, `PaperLib.NumericalAnalysis.acocOrder_smul`.
- **Asymptotic order recovery**: `PaperLib.NumericalAnalysis.tendsto_acocOrder_of_rpow`,
  `PaperLib.NumericalAnalysis.tendsto_acocOrder_two`,
  `PaperLib.NumericalAnalysis.tendsto_acocOrder_one_of_linear`,
  `PaperLib.NumericalAnalysis.tendsto_acocOrder_silverRatio`.
- **Concrete witnesses**: `PaperLib.NumericalAnalysis.tendsto_acocOrder_geom_half`,
  `PaperLib.NumericalAnalysis.tendsto_acocOrder_quad_two_pow`.
-/

public section

namespace PaperLib.NumericalAnalysis

open Filter Topology

section DefinitionAndInvariances

/-- Approximated Computational Order of Convergence (ACOC) estimator for a scalar sequence
$x : \mathbb{N} \to \mathbb{R}$ at step $n \in \mathbb{N}$:
$$\hat{p}_n =
  \frac{\ln(|x_{n+1} - x_n| / |x_n - x_{n-1}|)}{\ln(|x_n - x_{n-1}| / |x_{n-1} - x_{n-2}|)}.$$ -/
noncomputable def acocOrder (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (|x (n + 1) - x n| / |x n - x (n - 1)|) /
    Real.log (|x n - x (n - 1)| / |x (n - 1) - x (n - 2)|)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.acocOrder`. -/
lemma acocOrder_def (x : ℕ → ℝ) (n : ℕ) :
    acocOrder x n =
      Real.log (|x (n + 1) - x n| / |x n - x (n - 1)|) /
        Real.log (|x n - x (n - 1)| / |x (n - 1) - x (n - 2)|) := by rfl

/-- On a constant sequence, `PaperLib.NumericalAnalysis.acocOrder` evaluates to `0` by
totalization of division and `Real.log` at `0`. -/
@[simp]
theorem acocOrder_const (c : ℝ) (n : ℕ) :
    acocOrder (fun _ ↦ c) n = 0 := by
  simp [acocOrder]

/-- Translation invariance of `PaperLib.NumericalAnalysis.acocOrder` under adding a constant
offset. -/
theorem acocOrder_add_const (x : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    acocOrder (fun k ↦ x k + c) n = acocOrder x n := by
  simp only [acocOrder, add_sub_add_right_eq_sub]

/-- Nonzero scalar scale invariance of `PaperLib.NumericalAnalysis.acocOrder`. -/
theorem acocOrder_smul (x : ℕ → ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    acocOrder (fun k ↦ c * x k) n = acocOrder x n := by
  simp only [acocOrder, ← mul_sub, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

end DefinitionAndInvariances

section AsymptoticConvergence

private lemma tendsto_log_abs_sub_atBot {x : ℕ → ℝ} {xStar : ℝ}
    (hx : Tendsto x atTop (nhds xStar)) (hne : ∀ᶠ n in atTop, x n ≠ xStar) :
    Tendsto (fun n ↦ Real.log |x n - xStar|) atTop atBot := by
  have he_lim : Tendsto (fun n ↦ |x n - xStar|) atTop (nhds 0) := by
    simpa using (hx.sub_const xStar).abs
  have he_pos : ∀ᶠ n in atTop, 0 < |x n - xStar| :=
    hne.mono fun _ hn ↦ abs_pos.mpr (sub_ne_zero.mpr hn)
  exact Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ he_lim he_pos)

private lemma stepLog_eventuallyEq {x : ℕ → ℝ} {xStar : ℝ}
    (hne : ∀ᶠ n in atTop, x n ≠ xStar)
    (hratio : Tendsto (fun n ↦ |x (n + 1) - xStar| / |x n - xStar|) atTop (nhds 0)) :
    (∀ᶠ n in atTop,
      Real.log (|x (n + 1) - x n| / |x n - x (n - 1)|) =
        Real.log ((|x (n + 1) - x n| / |x n - xStar|) /
          (|x n - x (n - 1)| / |x (n - 1) - xStar|)) +
          (Real.log |x n - xStar| - Real.log |x (n - 1) - xStar|)) ∧
    Tendsto (fun n ↦ Real.log ((|x (n + 1) - x n| / |x n - xStar|) /
      (|x n - x (n - 1)| / |x (n - 1) - xStar|))) atTop (nhds 0) := by
  let q : ℕ → ℝ := fun n ↦ |x (n + 1) - x n| / |x n - xStar|
  have hd_ne : ∀ᶠ n in atTop, x n - xStar ≠ 0 :=
    hne.mono fun _ hn ↦ sub_ne_zero.mpr hn
  have hd_ratio : Tendsto (fun n ↦ (x (n + 1) - xStar) / (x n - xStar)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    convert hratio using 1
    ext n
    simp [abs_div]
  have hq_lim : Tendsto q atTop (nhds 1) := by
    have hq_sub : Tendsto (fun n ↦ |(x (n + 1) - xStar) / (x n - xStar) - 1|) atTop (nhds 1) := by
      simpa using (hd_ratio.sub_const 1).abs
    refine hq_sub.congr' (hd_ne.mono fun n hn ↦ ?_)
    have hsub : (x (n + 1) - xStar) / (x n - xStar) - 1 = (x (n + 1) - x n) / (x n - xStar) := by
      rw [div_sub_one hn]
      ring_nf
    rw [hsub, abs_div]
  have hq_prev : Tendsto (fun n ↦ q (n - 1)) atTop (nhds 1) :=
    hq_lim.comp (tendsto_sub_atTop_nat 1)
  have hq_div : Tendsto (fun n ↦ q n / q (n - 1)) atTop (nhds 1) := by
    convert hq_lim.div hq_prev one_ne_zero using 1
    simp
  have hr_lim : Tendsto (fun n ↦ Real.log (q n / q (n - 1))) atTop (nhds 0) := by
    convert (Real.continuousAt_log one_ne_zero).tendsto.comp hq_div
    · rfl
    · exact Real.log_one.symm
  have hr_lim' :
      Tendsto (fun n ↦ Real.log ((|x (n + 1) - x n| / |x n - xStar|) /
        (|x n - x (n - 1)| / |x (n - 1) - xStar|))) atTop (nhds 0) := by
    refine hr_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simp only [q, Nat.sub_add_cancel hn1]
  refine ⟨?_, hr_lim'⟩
  have hq_pos : ∀ᶠ n in atTop, 0 < q n :=
    hq_lim.eventually (eventually_gt_nhds zero_lt_one)
  have hq_prev_pos : ∀ᶠ n in atTop, 0 < q (n - 1) :=
    hq_prev.eventually (eventually_gt_nhds zero_lt_one)
  have he_pos : ∀ᶠ n in atTop, 0 < |x n - xStar| :=
    hd_ne.mono fun _ hn ↦ abs_pos.mpr hn
  have he_prev_pos : ∀ᶠ n in atTop, 0 < |x (n - 1) - xStar| :=
    (tendsto_sub_atTop_nat 1).eventually he_pos
  filter_upwards [eventually_ge_atTop 1, he_pos, he_prev_pos, hq_pos, hq_prev_pos] with
    n hn1 hen hen1 hqn hqn1
  have hq_prev_eq : q (n - 1) = |x n - x (n - 1)| / |x (n - 1) - xStar| := by
    simp only [q, Nat.sub_add_cancel hn1]
  have hnum_eq : |x (n + 1) - x n| = q n * |x n - xStar| := by
    simp only [q]
    exact (div_mul_cancel₀ _ hen.ne').symm
  have hden_eq : |x n - x (n - 1)| = q (n - 1) * |x (n - 1) - xStar| := by
    rw [hq_prev_eq]
    exact (div_mul_cancel₀ _ hen1.ne').symm
  have hdiv_eq :
      |x (n + 1) - x n| / |x n - x (n - 1)| =
        (q n / q (n - 1)) * (|x n - xStar| / |x (n - 1) - xStar|) := by
    rw [hnum_eq, hden_eq]
    ring
  rw [hdiv_eq, Real.log_mul (div_pos hqn hqn1).ne' (div_pos hen hen1).ne',
    Real.log_div hen.ne' hen1.ne', ← hq_prev_eq]

private lemma tendsto_acocOrder_of_log_ratio {x : ℕ → ℝ} {xStar p : ℝ}
    (hp : 1 < p) (hx : Tendsto x atTop (nhds xStar)) (hne : ∀ᶠ n in atTop, x n ≠ xStar)
    (hratio : Tendsto (fun n ↦ |x (n + 1) - xStar| / |x n - xStar|) atTop (nhds 0))
    (hlog : Tendsto (fun n ↦ Real.log |x (n + 1) - xStar| / Real.log |x n - xStar|)
      atTop (nhds p)) :
    Tendsto (acocOrder x) atTop (nhds p) := by
  let L : ℕ → ℝ := fun n ↦ Real.log |x n - xStar|
  let r : ℕ → ℝ := fun n ↦
    Real.log ((|x (n + 1) - x n| / |x n - xStar|) / (|x n - x (n - 1)| / |x (n - 1) - xStar|))
  obtain ⟨hstep, hr_lim⟩ := stepLog_eventuallyEq hne hratio
  have hstep_prev : ∀ᶠ n in atTop,
      Real.log (|x n - x (n - 1)| / |x (n - 1) - x (n - 2)|) =
        r (n - 1) + (L (n - 1) - L (n - 2)) := by
    filter_upwards [eventually_ge_atTop 2, (tendsto_sub_atTop_nat 1).eventually hstep] with
      n hn2 hn_prev
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    have h2 : n - 1 - 1 = n - 2 := rfl
    simpa only [r, L, h1, h2] using hn_prev
  have hL_bot : Tendsto L atTop atBot := tendsto_log_abs_sub_atBot hx hne
  have hL_inv : Tendsto (fun n ↦ (L n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atBot_zero.comp hL_bot
  have hL_prev_inv : Tendsto (fun n ↦ (L (n - 1))⁻¹) atTop (nhds 0) :=
    hL_inv.comp (tendsto_sub_atTop_nat 1)
  have hL_ne : ∀ᶠ n in atTop, L n ≠ 0 :=
    (hL_bot.eventually (eventually_lt_atBot 0)).mono fun _ h ↦ ne_of_lt h
  have hL_prev_ne : ∀ᶠ n in atTop, L (n - 1) ≠ 0 :=
    (tendsto_sub_atTop_nat 1).eventually hL_ne
  have hr_prev : Tendsto (fun n ↦ r (n - 1)) atTop (nhds 0) :=
    hr_lim.comp (tendsto_sub_atTop_nat 1)
  have hL_ratio1 : Tendsto (fun n ↦ L n / L (n - 1)) atTop (nhds p) := by
    refine (hlog.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simp only [L, Function.comp_apply, Nat.sub_add_cancel hn1]
  have hL_ratio2 : Tendsto (fun n ↦ L (n - 2) / L (n - 1)) atTop (nhds p⁻¹) := by
    have h_shift : Tendsto (fun n ↦ L (n - 1) / L (n - 2)) atTop (nhds p) := by
      refine (hlog.comp (tendsto_sub_atTop_nat 2)).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have h1 : n - 2 + 1 = n - 1 := by omega
      simp only [L, Function.comp_apply, h1]
    simpa only [inv_div] using h_shift.inv₀ (by linarith)
  have hnum_lim :
      Tendsto (fun n ↦ r n * (L (n - 1))⁻¹ + (L n / L (n - 1) - 1))
        atTop (nhds (0 * 0 + (p - 1))) :=
    (hr_lim.mul hL_prev_inv).add (hL_ratio1.sub_const 1)
  have hden_lim :
      Tendsto (fun n ↦ r (n - 1) * (L (n - 1))⁻¹ + (1 - L (n - 2) / L (n - 1)))
        atTop (nhds (0 * 0 + (1 - p⁻¹))) :=
    (hr_prev.mul hL_prev_inv).add (tendsto_const_nhds.sub hL_ratio2)
  have hden_ne : (0 : ℝ) * 0 + (1 - p⁻¹) ≠ 0 := by
    rw [mul_zero, zero_add, sub_ne_zero]
    exact ne_of_gt (inv_lt_one_of_one_lt₀ hp)
  have hquot_lim :
      Tendsto
        (fun n ↦
          (r n * (L (n - 1))⁻¹ + (L n / L (n - 1) - 1)) /
            (r (n - 1) * (L (n - 1))⁻¹ + (1 - L (n - 2) / L (n - 1))))
        atTop (nhds p) := by
    have hlim_eq : ((0 : ℝ) * 0 + (p - 1)) / ((0 : ℝ) * 0 + (1 - p⁻¹)) = p := by
      have hp0 : p ≠ 0 := by linarith
      have hp1 : p - 1 ≠ 0 := by linarith
      rw [mul_zero, zero_add, zero_add]
      field_simp
    convert hnum_lim.div hden_lim hden_ne
    exact hlim_eq.symm
  refine hquot_lim.congr' ?_
  filter_upwards [hstep, hstep_prev, hL_prev_ne] with n hn_num hn_den hLn1
  rw [acocOrder_def, hn_num, hn_den]
  change
    (r n * (L (n - 1))⁻¹ + (L n / L (n - 1) - 1)) /
      (r (n - 1) * (L (n - 1))⁻¹ + (1 - L (n - 2) / L (n - 1))) =
    (r n + (L n - L (n - 1))) / (r (n - 1) + (L (n - 1) - L (n - 2)))
  field_simp

/-- If a sequence $x_n \to x^*$ ($x_n \ne x^*$) satisfies $|x_{n+1} - x^*| / |x_n - x^*|^p \to C$
with $p > 1$ and $C > 0$, then `PaperLib.NumericalAnalysis.acocOrder x n` converges to $p$. -/
theorem tendsto_acocOrder_of_rpow {x : ℕ → ℝ} {xStar p C : ℝ}
    (hp : 1 < p) (hC : 0 < C)
    (hx : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hne : ∀ᶠ n in Filter.atTop, x n ≠ xStar)
    (hrate : Filter.Tendsto (fun n ↦ |x (n + 1) - xStar| / |x n - xStar| ^ p)
      Filter.atTop (nhds C)) :
    Filter.Tendsto (acocOrder x) Filter.atTop (nhds p) := by
  have he_lim : Tendsto (fun n ↦ |x n - xStar|) atTop (nhds 0) := by
    simpa using (hx.sub_const xStar).abs
  have he_pos : ∀ᶠ n in atTop, 0 < |x n - xStar| :=
    hne.mono fun _ hn ↦ abs_pos.mpr (sub_ne_zero.mpr hn)
  have he_next_pos : ∀ᶠ n in atTop, 0 < |x (n + 1) - xStar| :=
    (tendsto_add_atTop_nat 1).eventually he_pos
  have hratio : Tendsto (fun n ↦ |x (n + 1) - xStar| / |x n - xStar|) atTop (nhds 0) := by
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp
    have hrpow_lim : Tendsto (fun n ↦ |x n - xStar| ^ (p - 1)) atTop (nhds 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (p - 1)) 0 :=
        Real.continuousAt_rpow_const 0 (p - 1) (Or.inr hp_sub.le)
      convert hcont.tendsto.comp he_lim
      · rfl
      · exact (Real.zero_rpow hp_sub.ne').symm
    have hmul_lim :
        Tendsto (fun n ↦ (|x (n + 1) - xStar| / |x n - xStar| ^ p) * |x n - xStar| ^ (p - 1))
          atTop (nhds 0) := by
      simpa using hrate.mul hrpow_lim
    refine hmul_lim.congr' (he_pos.mono fun n hn ↦ ?_)
    have hrpow_add : |x n - xStar| ^ p = |x n - xStar| * |x n - xStar| ^ (p - 1) := by
      have h1 : (1 : ℝ) + (p - 1) = p := by ring
      conv_lhs => rw [← h1, Real.rpow_add hn, Real.rpow_one]
    have hrpow_ne : |x n - xStar| ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hn (p - 1)).ne'
    rw [hrpow_add]
    field_simp
  have hlog :
      Tendsto (fun n ↦ Real.log |x (n + 1) - xStar| / Real.log |x n - xStar|)
        atTop (nhds p) := by
    have hlog_rate :
        Tendsto (fun n ↦ Real.log (|x (n + 1) - xStar| / |x n - xStar| ^ p))
          atTop (nhds (Real.log C)) :=
      (Real.continuousAt_log hC.ne').tendsto.comp hrate
    have hlog_diff :
        Tendsto (fun n ↦ Real.log |x (n + 1) - xStar| - p * Real.log |x n - xStar|)
          atTop (nhds (Real.log C)) := by
      refine hlog_rate.congr' ?_
      filter_upwards [he_pos, he_next_pos] with n hen hen1
      rw [Real.log_div hen1.ne' (Real.rpow_pos_of_pos hen p).ne', Real.log_rpow hen]
    have hL_bot : Tendsto (fun n ↦ Real.log |x n - xStar|) atTop atBot :=
      tendsto_log_abs_sub_atBot hx hne
    have hL_inv : Tendsto (fun n ↦ (Real.log |x n - xStar|)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atBot_zero.comp hL_bot
    have hL_ne : ∀ᶠ n in atTop, Real.log |x n - xStar| ≠ 0 :=
      (hL_bot.eventually (eventually_lt_atBot 0)).mono fun _ h ↦ ne_of_lt h
    have hsub_lim :
        Tendsto (fun n ↦ Real.log |x (n + 1) - xStar| / Real.log |x n - xStar| - p)
          atTop (nhds 0) := by
      have hmul :
          Tendsto
            (fun n ↦ (Real.log |x (n + 1) - xStar| - p * Real.log |x n - xStar|) *
              (Real.log |x n - xStar|)⁻¹)
            atTop (nhds 0) := by
        simpa using hlog_diff.mul hL_inv
      refine hmul.congr' (hL_ne.mono fun n hLn ↦ ?_)
      field_simp
    simpa using hsub_lim.add_const p
  exact tendsto_acocOrder_of_log_ratio hp hx hne hratio hlog

/-- Quadratic convergence specialization ($p = 2$) of
`PaperLib.NumericalAnalysis.tendsto_acocOrder_of_rpow`. -/
theorem tendsto_acocOrder_two {x : ℕ → ℝ} {xStar C : ℝ}
    (hC : 0 < C)
    (hx : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hne : ∀ᶠ n in Filter.atTop, x n ≠ xStar)
    (hrate : Filter.Tendsto (fun n ↦ |x (n + 1) - xStar| / |x n - xStar| ^ 2)
      Filter.atTop (nhds C)) :
    Filter.Tendsto (acocOrder x) Filter.atTop (nhds 2) := by
  have hrate' :
      Tendsto (fun n ↦ |x (n + 1) - xStar| / |x n - xStar| ^ (2 : ℝ)) atTop (nhds C) := by
    simpa only [Real.rpow_two] using hrate
  exact tendsto_acocOrder_of_rpow one_lt_two hC hx hne hrate'

/-- Linear convergence ($p = 1$) recovery for `PaperLib.NumericalAnalysis.acocOrder`: if
$(x_{n+1} - x^*) / (x_n - x^*) \to c$ with $0 < |c| < 1$ and $x_n \ne x^*$, then
`PaperLib.NumericalAnalysis.acocOrder x n` converges to `1`. -/
theorem tendsto_acocOrder_one_of_linear {x : ℕ → ℝ} {xStar c : ℝ}
    (hc0 : c ≠ 0) (hc1 : |c| < 1)
    (hne : ∀ᶠ n in Filter.atTop, x n ≠ xStar)
    (hrate : Filter.Tendsto (fun n ↦ (x (n + 1) - xStar) / (x n - xStar))
      Filter.atTop (nhds c)) :
    Filter.Tendsto (acocOrder x) Filter.atTop (nhds 1) := by
  let q : ℕ → ℝ := fun n ↦ (x (n + 1) - xStar) / (x n - xStar)
  have hc_sub_ne : c - 1 ≠ 0 := by
    intro h
    have hc_eq : c = 1 := sub_eq_zero.mp h
    rw [hc_eq, abs_one] at hc1
    exact lt_irrefl 1 hc1
  have hq_prev : Tendsto (fun n ↦ q (n - 1)) atTop (nhds c) :=
    hrate.comp (tendsto_sub_atTop_nat 1)
  have hq_prev_sub_ne : ∀ᶠ n in atTop, q (n - 1) - 1 ≠ 0 :=
    (hq_prev.sub_const 1).eventually_ne hc_sub_ne
  have hd_ne : ∀ᶠ n in atTop, x n - xStar ≠ 0 :=
    hne.mono fun _ hn ↦ sub_ne_zero.mpr hn
  have hd_prev_ne : ∀ᶠ n in atTop, x (n - 1) - xStar ≠ 0 :=
    (tendsto_sub_atTop_nat 1).eventually hd_ne
  have hratio_lim :
      Tendsto (fun n ↦ |x (n + 1) - x n| / |x n - x (n - 1)|) atTop (nhds |c|) := by
    have halg :
        Tendsto (fun n ↦ |(q n - 1) / (q (n - 1) - 1) * q (n - 1)|) atTop (nhds |c|) := by
      have h1 :
          Tendsto (fun n ↦ (q n - 1) / (q (n - 1) - 1) * q (n - 1))
            atTop (nhds ((c - 1) / (c - 1) * c)) :=
        ((hrate.sub_const 1).div (hq_prev.sub_const 1) hc_sub_ne).mul hq_prev
      rw [div_self hc_sub_ne, one_mul] at h1
      exact h1.abs
    refine halg.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hd_ne, hd_prev_ne, hq_prev_sub_ne] with
      n hn1 hdn hdn1 hqn1
    have hsub_n : x (n + 1) - x n = (q n - 1) * (x n - xStar) := by
      simp only [q]
      field_simp
      ring
    have hsub_prev : x n - x (n - 1) = (q (n - 1) - 1) * (x (n - 1) - xStar) := by
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      simp only [q, h1]
      field_simp
      ring
    have hq_prev_eq : x n - xStar = q (n - 1) * (x (n - 1) - xStar) := by
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      simp only [q, h1]
      exact (div_mul_cancel₀ _ hdn1).symm
    rw [hsub_n, hsub_prev, hq_prev_eq, ← abs_div]
    congr 1
    field_simp
  have hratio_prev :
      Tendsto (fun n ↦ |x n - x (n - 1)| / |x (n - 1) - x (n - 2)|) atTop (nhds |c|) := by
    refine (hratio_lim.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    have h2 : n - 1 - 1 = n - 2 := rfl
    simp only [Function.comp_apply, h1, h2]
  have habs_ne : |c| ≠ 0 := abs_ne_zero.mpr hc0
  have hlog_num :
      Tendsto (fun n ↦ Real.log (|x (n + 1) - x n| / |x n - x (n - 1)|))
        atTop (nhds (Real.log |c|)) :=
    (Real.continuousAt_log habs_ne).tendsto.comp hratio_lim
  have hlog_den :
      Tendsto (fun n ↦ Real.log (|x n - x (n - 1)| / |x (n - 1) - x (n - 2)|))
        atTop (nhds (Real.log |c|)) :=
    (Real.continuousAt_log habs_ne).tendsto.comp hratio_prev
  have hlog_ne : Real.log |c| ≠ 0 :=
    (Real.log_neg (abs_pos.mpr hc0) hc1).ne
  convert hlog_num.div hlog_den hlog_ne
  · ext n
    rfl
  · exact (div_self hlog_ne).symm

private lemma tendsto_silverRatio_of_rec {u : ℕ → ℝ}
    (hu_pos : ∀ᶠ n in atTop, 0 < u n)
    (hrec : Tendsto (fun n ↦ u (n + 1) - 2 - (u n)⁻¹) atTop (nhds 0)) :
    Tendsto u atTop (nhds (1 + Real.sqrt 2)) := by
  let α : ℝ := 1 + Real.sqrt 2
  have hsqrt2_gt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hα_gt : 2 < α := by linarith
  have : 0 < α := by linarith
  have hα_fixed : α = 2 + α⁻¹ := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hpoly : α ^ 2 = 2 * α + 1 := by
      dsimp only [α]
      linear_combination hsq
    field_simp
    linarith [hpoly]
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hu_pos
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hrec (1 / 2) (by norm_num)
  let M : ℕ := max M₀ M₁
  have hu_ge : ∀ n, M + 1 ≤ n → 3 / 2 ≤ u n := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hk : M ≤ k := by omega
    have hk0 : 0 < u k := hM₀ k (le_trans (le_max_left _ _) hk)
    have hk1 : |u (k + 1) - 2 - (u k)⁻¹| < 1 / 2 := by
      simpa [Real.dist_eq] using hM₁ k (le_trans (le_max_right _ _) hk)
    have hlow : -(1 / 2 : ℝ) < u (k + 1) - 2 - (u k)⁻¹ := (abs_lt.mp hk1).1
    have hinv_pos : 0 < (u k)⁻¹ := inv_pos.mpr hk0
    linarith
  have hcontract : ∀ n, M + 1 ≤ n →
      |u (n + 1) - α| ≤ (1 / 3 : ℝ) * |u n - α| + |u (n + 1) - 2 - (u n)⁻¹| := by
    intro n hn
    have hun : 3 / 2 ≤ u n := hu_ge n hn
    have : 0 < u n := by linarith
    have hid :
        u (n + 1) - α = (α - u n) / (α * u n) + (u (n + 1) - 2 - (u n)⁻¹) := by
      conv_lhs => rw [hα_fixed]
      field_simp
      ring
    have hprod_ge : 3 ≤ α * u n := by nlinarith
    have hdiv_le : |α - u n| / |α * u n| ≤ (1 / 3 : ℝ) * |u n - α| := by
      rw [abs_of_pos (by linarith : 0 < α * u n), abs_sub_comm]
      have h1 : |u n - α| / (α * u n) ≤ |u n - α| / 3 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hprod_ge
      linarith
    calc
      |u (n + 1) - α|
          = |(α - u n) / (α * u n) + (u (n + 1) - 2 - (u n)⁻¹)| := by rw [hid]
      _ ≤ |(α - u n) / (α * u n)| + |u (n + 1) - 2 - (u n)⁻¹| := abs_add_le _ _
      _ = |α - u n| / |α * u n| + |u (n + 1) - 2 - (u n)⁻¹| := by rw [abs_div]
      _ ≤ (1 / 3 : ℝ) * |u n - α| + |u (n + 1) - 2 - (u n)⁻¹| := by gcongr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hrec (ε / 3) (by linarith)
  let N : ℕ := max (M + 1) N₁
  let B : ℝ := |u N - α|
  have hiter : ∀ k : ℕ, |u (N + k) - α| ≤ (1 / 3 : ℝ) ^ k * B + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul, B]
      linarith
    | succ k ih =>
      have hNk_ge_M : M + 1 ≤ N + k := by omega
      have hNk_ge_N1 : N₁ ≤ N + k := by omega
      have hδ : |u (N + k + 1) - 2 - (u (N + k))⁻¹| < ε / 3 := by
        simpa [Real.dist_eq] using hN₁ (N + k) hNk_ge_N1
      calc
        |u (N + (k + 1)) - α|
            = |u (N + k + 1) - α| := by ring_nf
        _ ≤ (1 / 3 : ℝ) * |u (N + k) - α| + |u (N + k + 1) - 2 - (u (N + k))⁻¹| :=
            hcontract (N + k) hNk_ge_M
        _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ k * B + ε / 2) + ε / 3 := by
            gcongr
        _ = (1 / 3 : ℝ) ^ (k + 1) * B + ε / 2 := by ring
  have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k * B) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.mul_const B
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 2) (by linarith)
  refine ⟨N + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, (Nat.add_sub_cancel' (by omega)).symm⟩
  have hk : K ≤ k := by omega
  have hk_pow : (1 / 3 : ℝ) ^ k * B < ε / 2 := by
    have hB_nonneg : 0 ≤ B := abs_nonneg _
    have hnonneg : 0 ≤ (1 / 3 : ℝ) ^ k * B := mul_nonneg (pow_nonneg (by norm_num) k) hB_nonneg
    have h1 : |(1 / 3 : ℝ) ^ k * B - 0| < ε / 2 := hK k hk
    rwa [sub_zero, abs_of_nonneg hnonneg] at h1
  rw [Real.dist_eq]
  linarith [hiter k]

/-- Two-step superlinear convergence (silver ratio $1 + \sqrt{2}$, characteristic of Secant-type
and derivative-free memory methods satisfying
$|x_{n+1} - x^*| / (|x_n - x^*|^2 |x_{n-1} - x^*|) \to C > 0$):
`PaperLib.NumericalAnalysis.acocOrder x n` converges to $1 + \sqrt{2}$. -/
theorem tendsto_acocOrder_silverRatio {x : ℕ → ℝ} {xStar C : ℝ}
    (hC : 0 < C)
    (hx : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hne : ∀ᶠ n in Filter.atTop, x n ≠ xStar)
    (hrate : Filter.Tendsto
      (fun n ↦ |x (n + 1) - xStar| / (|x n - xStar| ^ 2 * |x (n - 1) - xStar|))
      Filter.atTop (nhds C)) :
    Filter.Tendsto (acocOrder x) Filter.atTop (nhds (1 + Real.sqrt 2)) := by
  have he_lim : Tendsto (fun n ↦ |x n - xStar|) atTop (nhds 0) := by
    simpa using (hx.sub_const xStar).abs
  have he_prev_lim : Tendsto (fun n ↦ |x (n - 1) - xStar|) atTop (nhds 0) :=
    he_lim.comp (tendsto_sub_atTop_nat 1)
  have he_pos : ∀ᶠ n in atTop, 0 < |x n - xStar| :=
    hne.mono fun _ hn ↦ abs_pos.mpr (sub_ne_zero.mpr hn)
  have he_next_pos : ∀ᶠ n in atTop, 0 < |x (n + 1) - xStar| :=
    (tendsto_add_atTop_nat 1).eventually he_pos
  have he_prev_pos : ∀ᶠ n in atTop, 0 < |x (n - 1) - xStar| :=
    (tendsto_sub_atTop_nat 1).eventually he_pos
  have hratio : Tendsto (fun n ↦ |x (n + 1) - xStar| / |x n - xStar|) atTop (nhds 0) := by
    have hmul :
        Tendsto
          (fun n ↦ (|x (n + 1) - xStar| / (|x n - xStar| ^ 2 * |x (n - 1) - xStar|)) *
            (|x n - xStar| * |x (n - 1) - xStar|))
          atTop (nhds 0) := by
      simpa using hrate.mul (he_lim.mul he_prev_lim)
    refine hmul.congr' ?_
    filter_upwards [he_pos, he_prev_pos] with n hen hen1
    field_simp
  let L : ℕ → ℝ := fun n ↦ Real.log |x n - xStar|
  let u : ℕ → ℝ := fun n ↦ L (n + 1) / L n
  have hL_bot : Tendsto L atTop atBot := tendsto_log_abs_sub_atBot hx hne
  have hL_inv : Tendsto (fun n ↦ (L n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atBot_zero.comp hL_bot
  have hL_neg : ∀ᶠ n in atTop, L n < 0 :=
    hL_bot.eventually (eventually_lt_atBot 0)
  have hL_ne : ∀ᶠ n in atTop, L n ≠ 0 :=
    hL_neg.mono fun _ h ↦ ne_of_lt h
  have hu_pos : ∀ᶠ n in atTop, 0 < u n := by
    filter_upwards [hL_neg, (tendsto_add_atTop_nat 1).eventually hL_neg] with n hn hn1
    exact div_pos_of_neg_of_neg hn1 hn
  have hlog_rate :
      Tendsto (fun n ↦ Real.log (|x (n + 1) - xStar| / (|x n - xStar| ^ 2 * |x (n - 1) - xStar|)))
        atTop (nhds (Real.log C)) :=
    (Real.continuousAt_log hC.ne').tendsto.comp hrate
  have hlog_diff :
      Tendsto (fun n ↦ L (n + 1) - (2 * L n + L (n - 1))) atTop (nhds (Real.log C)) := by
    refine hlog_rate.congr' ?_
    filter_upwards [he_pos, he_next_pos, he_prev_pos] with n hen hen1 hen_prev
    have hden_pos : 0 < |x n - xStar| ^ 2 * |x (n - 1) - xStar| :=
      mul_pos (sq_pos_of_pos hen) hen_prev
    rw [Real.log_div hen1.ne' hden_pos.ne',
      Real.log_mul (sq_pos_of_pos hen).ne' hen_prev.ne', Real.log_pow]
    simp only [L, Nat.cast_ofNat]
  have hrec_n :
      Tendsto (fun n ↦ L (n + 1) / L n - 2 - L (n - 1) / L n) atTop (nhds 0) := by
    have hmul :
        Tendsto (fun n ↦ (L (n + 1) - (2 * L n + L (n - 1))) * (L n)⁻¹) atTop (nhds 0) := by
      simpa using hlog_diff.mul hL_inv
    refine hmul.congr' (hL_ne.mono fun n hLn ↦ ?_)
    field_simp
    ring
  have hrec_u : Tendsto (fun n ↦ u (n + 1) - 2 - (u n)⁻¹) atTop (nhds 0) := by
    refine (hrec_n.comp (tendsto_add_atTop_nat 1)).congr' ?_
    filter_upwards with n
    simp only [u, Function.comp_apply, Nat.add_sub_cancel]
    rw [inv_div]
  have hu_lim : Tendsto u atTop (nhds (1 + Real.sqrt 2)) :=
    tendsto_silverRatio_of_rec hu_pos hrec_u
  have hp_gt : 1 < 1 + Real.sqrt 2 := by
    linarith [Real.sqrt_pos.mpr two_pos]
  exact tendsto_acocOrder_of_log_ratio hp_gt hx hne hratio hu_lim

end AsymptoticConvergence

section Witnesses

/-- Concrete linear-convergence witness: on the geometric sequence $x_n = (1/2)^n$,
`PaperLib.NumericalAnalysis.acocOrder` converges to `1`. -/
theorem tendsto_acocOrder_geom_half :
    Filter.Tendsto (acocOrder fun n ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 1) := by
  refine tendsto_acocOrder_one_of_linear (xStar := 0) (c := 1 / 2)
    (by norm_num) (by norm_num)
    (Eventually.of_forall fun n ↦ pow_ne_zero n (by norm_num)) ?_
  have hconst : (fun n ↦ ((1 / 2 : ℝ) ^ (n + 1) - 0) / ((1 / 2 : ℝ) ^ n - 0)) =
      fun _ ↦ (1 / 2 : ℝ) := by
    ext n
    rw [sub_zero, sub_zero, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n (by norm_num))]
  rw [hconst]
  exact tendsto_const_nhds

/-- Concrete quadratic-convergence witness: on the doubly-exponential sequence
$x_n = (1/2)^{2^n}$, `PaperLib.NumericalAnalysis.acocOrder` converges to `2`. -/
theorem tendsto_acocOrder_quad_two_pow :
    Filter.Tendsto (acocOrder fun n ↦ (1 / 2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 2) := by
  have hpow2 : Tendsto (fun n : ℕ ↦ (2 : ℕ) ^ n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun n hn ↦ le_trans hn (Nat.lt_pow_self (by norm_num : 1 < 2)).le⟩
  have hx : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ (2 ^ n)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hpow2
  have hne : ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ (2 ^ n) ≠ 0 :=
    Eventually.of_forall fun n ↦ pow_ne_zero _ (by norm_num)
  have hrate :
      Tendsto (fun n ↦ |(1 / 2 : ℝ) ^ (2 ^ (n + 1)) - 0| / |(1 / 2 : ℝ) ^ (2 ^ n) - 0| ^ 2)
        atTop (nhds 1) := by
    have hconst :
        (fun n ↦ |(1 / 2 : ℝ) ^ (2 ^ (n + 1)) - 0| / |(1 / 2 : ℝ) ^ (2 ^ n) - 0| ^ 2) =
          fun _ ↦ (1 : ℝ) := by
      ext n
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 ^ n) := pow_pos (by norm_num) _
      have hpow : (1 / 2 : ℝ) ^ (2 ^ (n + 1)) = ((1 / 2 : ℝ) ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [sub_zero, sub_zero, hpow, abs_of_pos (sq_pos_of_pos hpos), abs_of_pos hpos,
        div_self (sq_pos_of_pos hpos).ne']
    rw [hconst]
    exact tendsto_const_nhds
  exact tendsto_acocOrder_two one_pos hx hne hrate

end Witnesses

end PaperLib.NumericalAnalysis
