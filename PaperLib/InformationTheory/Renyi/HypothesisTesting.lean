module

public import PaperLib.InformationTheory.Renyi.Divergence

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hypothesis Testing Relative Entropy and Rényi Divergence Bounds

Defines the hypothesis testing relative entropy (smooth min-relative entropy)
$D_h^\varepsilon(P \Vert Q) \in [0, \infty]$ on general measurable spaces, proves its boundary,
monotonicity, test-event, and self-divergence API, establishes the Cooney–Mosonyi–Wilde Rényi
bound and max-divergence bound unconditionally in $[0, \infty]$, and provides non-degenerate
Bernoulli witnesses on `Bool`. All theorems are proved under standard Lean axioms.

## Main declarations

* `InformationTheory.hypothesisTestingDiv`, `InformationTheory.hypothesisTestingDiv_def`:
  smooth min-relative entropy $D_h^\varepsilon(P \Vert Q) \in [0, \infty]$.
* `InformationTheory.hypothesisTestingDiv_of_neg`,
  `InformationTheory.hypothesisTestingDiv_eq_top_of_measureReal_univ_le`,
  `InformationTheory.hypothesisTestingDiv_eq_top_of_one_le`, `hypothesisTestingDiv_zero_right`,
  `hypothesisTestingDiv_mono`, `hypothesisTestingDiv_antitone_right`: boundary & monotonicity API.
* `InformationTheory.le_hypothesisTestingDiv_of_test`, `ofReal_le_hypothesisTestingDiv_of_le_exp`,
  `ofReal_le_hypothesisTestingDiv_of_test`, `hypothesisTestingDiv_self_le`,
  `hypothesisTestingDiv_self_zero`: test-event bounds and self-divergence.
* `InformationTheory.hypothesisTestingDiv_le_renyiDiv_add`, `hypothesisTestingDiv_le_maxDiv_add`,
  `hypothesisTestingDiv_zero_le_maxDiv`: Cooney–Mosonyi–Wilde and max-divergence bounds.
* `InformationTheory.exists_bool_hypothesisTestingDiv_pos_lt_top`,
  `exists_bool_hypothesisTestingDiv_strictMono_eps`,
  `exists_bool_hypothesisTestingDiv_lt_renyiDiv_top`: non-degenerate Bernoulli witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section DefinitionsAndBasic

variable {α : Type*} [MeasurableSpace α]

/-- **Hypothesis testing relative entropy** (smooth min-relative entropy)
$D_h^\varepsilon(P \Vert Q) =
\bigl(-\log \inf \{ Q(s) \mid s \text{ measurable},\; P_{\mathrm{real}}(s^c) \le \varepsilon
\}\bigr)^+$. -/
@[expose]
noncomputable def hypothesisTestingDiv (ε : ℝ) (P Q : Measure α) : ℝ≥0∞ :=
  (-ENNReal.log (⨅ (s : Set α) (_ : MeasurableSet s) (_ : P.real sᶜ ≤ ε), Q s)).toENNReal

/-- Definitional unfolding of `hypothesisTestingDiv`. -/
theorem hypothesisTestingDiv_def (ε : ℝ) (P Q : Measure α) :
    hypothesisTestingDiv ε P Q =
      (-ENNReal.log
        (⨅ (s : Set α) (_ : MeasurableSet s) (_ : P.real sᶜ ≤ ε), Q s)).toENNReal :=
  (rfl)

private lemma iInf_ht_le {ε : ℝ} {P Q : Measure α} {s : Set α}
    (hs : MeasurableSet s) (hP : P.real sᶜ ≤ ε) :
    (⨅ (t : Set α) (_ : MeasurableSet t) (_ : P.real tᶜ ≤ ε), Q t) ≤ Q s :=
  iInf_le_of_le s (iInf_le_of_le hs (iInf_le _ hP))

private lemma le_iInf_ht {ε : ℝ} {P Q : Measure α} {c : ℝ≥0∞}
    (hc : ∀ s : Set α, MeasurableSet s → P.real sᶜ ≤ ε → c ≤ Q s) :
    c ≤ ⨅ (s : Set α) (_ : MeasurableSet s) (_ : P.real sᶜ ≤ ε), Q s :=
  le_iInf fun s ↦ le_iInf fun hs ↦ le_iInf fun hP ↦ hc s hs hP

private lemma hypothesisTestingDiv_le_ofReal_of_forall {ε B : ℝ} {P Q : Measure α}
    (hpoint : ∀ s : Set α, MeasurableSet s → P.real sᶜ ≤ ε →
      ENNReal.ofReal (Real.exp (-B)) ≤ Q s) :
    hypothesisTestingDiv ε P Q ≤ ENNReal.ofReal B := by
  have h1 := EReal.neg_le_neg_iff.2 (ENNReal.log_monotone (le_iInf_ht hpoint))
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos (-B)), Real.log_exp, ← EReal.coe_neg, neg_neg] at h1
  rw [hypothesisTestingDiv_def]
  simpa [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal h1

/-- When $\varepsilon < 0$, no measurable set satisfies $P_{\mathrm{real}}(s^c) \le \varepsilon$,
so $D_h^\varepsilon(P \Vert Q) = 0$. -/
theorem hypothesisTestingDiv_of_neg {ε : ℝ} (hε : ε < 0) (P Q : Measure α) :
    hypothesisTestingDiv ε P Q = 0 := by
  have htop : (⨅ (s : Set α) (_ : MeasurableSet s) (_ : P.real sᶜ ≤ ε), Q s) = ⊤ :=
    top_unique (le_iInf_ht fun _ _ hP ↦ absurd (measureReal_nonneg.trans hP) hε.not_ge)
  rw [hypothesisTestingDiv_def, htop, ENNReal.log_top, EReal.neg_top, EReal.toENNReal_bot]

/-- Whenever $P_{\mathrm{real}}(\Omega) \le \varepsilon$, the empty test set is feasible and
$D_h^\varepsilon(P \Vert Q) = \infty$. -/
theorem hypothesisTestingDiv_eq_top_of_measureReal_univ_le {ε : ℝ} {P : Measure α}
    (hP : P.real Set.univ ≤ ε) (Q : Measure α) :
    hypothesisTestingDiv ε P Q = ∞ := by
  have hzero : (⨅ (s : Set α) (_ : MeasurableSet s) (_ : P.real sᶜ ≤ ε), Q s) = 0 :=
    le_antisymm (by simpa using iInf_ht_le (Q := Q) MeasurableSet.empty (by simpa using hP))
      bot_le
  rw [hypothesisTestingDiv_def, hzero, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]

/-- For a probability measure $P$ and $\varepsilon \ge 1$, $D_h^\varepsilon(P \Vert Q) = \infty$.
-/
theorem hypothesisTestingDiv_eq_top_of_one_le {ε : ℝ} (hε : 1 ≤ ε) (P Q : Measure α)
    [IsProbabilityMeasure P] :
    hypothesisTestingDiv ε P Q = ∞ :=
  hypothesisTestingDiv_eq_top_of_measureReal_univ_le (by simpa using hε) Q

/-- Against the zero measure, $D_h^\varepsilon(P \Vert 0) = \infty$ for all $\varepsilon \ge 0$. -/
@[simp]
theorem hypothesisTestingDiv_zero_right {ε : ℝ} (hε : 0 ≤ ε) (P : Measure α) :
    hypothesisTestingDiv ε P 0 = ∞ := by
  have hzero :
      (⨅ (s : Set α) (_ : MeasurableSet s) (_ : P.real sᶜ ≤ ε), (0 : Measure α) s) = 0 :=
    le_antisymm
      (by simpa using iInf_ht_le (Q := (0 : Measure α)) MeasurableSet.univ (by simpa using hε))
      bot_le
  rw [hypothesisTestingDiv_def, hzero, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]

/-- Monotonicity of $D_h^\varepsilon(P \Vert Q)$ in the error threshold $\varepsilon$. -/
theorem hypothesisTestingDiv_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (P Q : Measure α) :
    hypothesisTestingDiv ε₁ P Q ≤ hypothesisTestingDiv ε₂ P Q := by
  rw [hypothesisTestingDiv_def, hypothesisTestingDiv_def]
  exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone
    (le_iInf_ht fun _ hs hP ↦ iInf_ht_le hs (hP.trans hε))))

/-- Antitonicity of $D_h^\varepsilon(P \Vert Q)$ in the second measure $Q$. -/
theorem hypothesisTestingDiv_antitone_right (ε : ℝ) (P : Measure α) {Q₁ Q₂ : Measure α}
    (hQ : Q₁ ≤ Q₂) :
    hypothesisTestingDiv ε P Q₂ ≤ hypothesisTestingDiv ε P Q₁ := by
  rw [hypothesisTestingDiv_def, hypothesisTestingDiv_def]
  exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone
    (le_iInf_ht fun s hs hP ↦ (iInf_ht_le (Q := Q₁) hs hP).trans (hQ s))))

/-- Test-event lower bound: `P.real sᶜ ≤ ε` and `Q s ≤ c` imply `(-log c)⁺ ≤ D_h^ε(P ‖ Q)`. -/
theorem le_hypothesisTestingDiv_of_test {ε : ℝ} {P Q : Measure α} {s : Set α} {c : ℝ≥0∞}
    (hs : MeasurableSet s) (hP : P.real sᶜ ≤ ε) (hQ : Q s ≤ c) :
    (-ENNReal.log c).toENNReal ≤ hypothesisTestingDiv ε P Q := by
  rw [hypothesisTestingDiv_def]
  exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2
    (ENNReal.log_monotone ((iInf_ht_le hs hP).trans hQ)))

/-- Exponential-tail test-event lower bound without finiteness assumptions on $Q$. -/
theorem ofReal_le_hypothesisTestingDiv_of_le_exp {ε r : ℝ} {P Q : Measure α} {s : Set α}
    (hs : MeasurableSet s) (hP : P.real sᶜ ≤ ε)
    (hQ : Q s ≤ ENNReal.ofReal (Real.exp (-r))) :
    ENNReal.ofReal r ≤ hypothesisTestingDiv ε P Q := by
  have h := le_hypothesisTestingDiv_of_test hs hP hQ
  rwa [ENNReal.log_ofReal_of_pos (Real.exp_pos (-r)), Real.log_exp, ← EReal.coe_neg, neg_neg,
    EReal.real_coe_toENNReal] at h

/-- Real test-event lower bound for finite measures: $Q_{\mathrm{real}}(s) \le e^{-r}$ gives
$\mathrm{ofReal}(r) \le D_h^\varepsilon(P \Vert Q)$. -/
theorem ofReal_le_hypothesisTestingDiv_of_test {ε r : ℝ} {P Q : Measure α}
    [IsFiniteMeasure Q] {s : Set α} (hs : MeasurableSet s) (hP : P.real sᶜ ≤ ε)
    (hQ : Q.real s ≤ Real.exp (-r)) :
    ENNReal.ofReal r ≤ hypothesisTestingDiv ε P Q := by
  refine ofReal_le_hypothesisTestingDiv_of_le_exp hs hP ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q s)]; exact ENNReal.ofReal_le_ofReal hQ

private lemma ofReal_one_sub_le_of_compl_le {P : Measure α} [IsProbabilityMeasure P]
    {ε : ℝ} {s : Set α} (hs : MeasurableSet s) (hP : P.real sᶜ ≤ ε) :
    ENNReal.ofReal (1 - ε) ≤ P s := by
  rw [measureReal_def, prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hP
  rw [← ENNReal.ofReal_toReal (measure_ne_top P s)]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Self-divergence upper bound for a probability measure $P$ and $\varepsilon < 1$:
$D_h^\varepsilon(P \Vert P) \le \log \frac{1}{1 - \varepsilon}$. -/
theorem hypothesisTestingDiv_self_le {ε : ℝ} (hε : ε < 1) (P : Measure α)
    [IsProbabilityMeasure P] :
    hypothesisTestingDiv ε P P ≤ ENNReal.ofReal (Real.log (1 / (1 - ε))) := by
  by_cases hε₀ : 0 ≤ ε
  · refine hypothesisTestingDiv_le_ofReal_of_forall fun s hs hP ↦ ?_
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log (sub_pos.2 hε)]
    exact ofReal_one_sub_le_of_compl_le hs hP
  · rw [hypothesisTestingDiv_of_neg (not_le.1 hε₀)]; exact bot_le

/-- For any probability measure $P$, $D_h^0(P \Vert P) = 0$. -/
@[simp, grind =]
theorem hypothesisTestingDiv_self_zero (P : Measure α) [IsProbabilityMeasure P] :
    hypothesisTestingDiv 0 P P = 0 := by
  simpa using hypothesisTestingDiv_self_le (P := P) zero_lt_one

private lemma hypothesisTestingDiv_le_renyiDiv_add_of_ne_top
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {a ε : ℝ} (ha : 1 < a) (hε₁ : ε < 1) (hfin : renyiDiv (ENNReal.ofReal a) P Q ≠ ⊤) :
    hypothesisTestingDiv ε P Q ≤
      renyiDiv (ENNReal.ofReal a) P Q +
        ENNReal.ofReal ((a / (a - 1)) * Real.log (1 / (1 - ε))) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have ha_sub : 0 < a - 1 := sub_pos.2 ha
  have h1ε_pos : 0 < 1 - ε := sub_pos.2 hε₁
  have hα₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha₀).ne'
  have hα₁ : ENNReal.ofReal a ≠ 1 :=
    fun h ↦ ha.ne' (by simpa [ha₀.le] using congrArg ENNReal.toReal h)
  have hPQ : P ≪ Q := by
    by_contra hnot
    rw [renyiDiv_ofReal ha₀ ha.ne' P Q, hellingerIntegral_of_one_lt_of_not_ac ha hnot,
      ENNReal.log_top, EReal.coe_mul_top_of_pos (by exact_mod_cast inv_pos.2 ha_sub),
      EReal.toENNReal_top] at hfin
    exact hfin rfl
  have hH_eq := hellingerIntegral_of_one_lt_of_ac ha hPQ
  set q : ℝ := a / (a - 1)
  have hq_pos : 0 < q := div_pos ha₀ ha_sub
  have hconj : a.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨ha, ?_⟩
    dsimp only [q]; field_simp [ha₀.ne', ha_sub.ne']; ring
  set R : ℝ := (renyiDiv (ENNReal.ofReal a) P Q).toReal
  have hrenyi_coe : renyiDiv (ENNReal.ofReal a) P Q = ENNReal.ofReal R :=
    (ENNReal.ofReal_toReal hfin).symm
  have hH_exp : hellingerIntegral a P Q = ENNReal.ofReal (Real.exp ((a - 1) * R)) := by
    have hexp := exp_mul_renyiDiv (μ := P) (ν := Q) hα₀ hα₁ ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal ha₀.le, show (renyiDiv (ENNReal.ofReal a) P Q : EReal) = (R : EReal)
      from by rw [hrenyi_coe, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg],
      ← EReal.coe_mul, EReal.exp_coe] at hexp
    exact hexp.symm
  set B : ℝ := R + (a / (a - 1)) * Real.log (1 / (1 - ε))
  have hpoint : ∀ s : Set α, MeasurableSet s → P.real sᶜ ≤ ε →
      ENNReal.ofReal (Real.exp (-B)) ≤ Q s := by
    intro s hs hP_compl
    have h1q : (fun x ↦ s.indicator (1 : α → ℝ≥0∞) x ^ q) = s.indicator 1 := by
      funext x; by_cases hx : x ∈ s <;> simp [hx, hq_pos]
    have hInd_le : ∫⁻ x, s.indicator (P.rnDeriv Q) x ^ a ∂Q ≤ ∫⁻ x, P.rnDeriv Q x ^ a ∂Q :=
      lintegral_mono fun x ↦ by by_cases hx : x ∈ s <;> simp [hx, ENNReal.zero_rpow_of_pos ha₀]
    have hholder : P s ≤ (hellingerIntegral a P Q) ^ (1 / a) * (Q s) ^ (1 / q) := calc
      P s = ∫⁻ x in s, P.rnDeriv Q x ∂Q := (Measure.setLIntegral_rnDeriv' hPQ hs).symm
      _ = ∫⁻ x, s.indicator (P.rnDeriv Q) x * s.indicator 1 x ∂Q := by
        rw [← lintegral_indicator hs]
        exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
      _ ≤ (∫⁻ x, s.indicator (P.rnDeriv Q) x ^ a ∂Q) ^ (1 / a) *
            (∫⁻ x, s.indicator (1 : α → ℝ≥0∞) x ^ q ∂Q) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq Q hconj
          ((Measure.measurable_rnDeriv P Q).indicator hs).aemeasurable
          (measurable_const.indicator hs).aemeasurable
      _ ≤ (hellingerIntegral a P Q) ^ (1 / a) * (Q s) ^ (1 / q) := by
        rw [hH_eq, h1q, lintegral_indicator_one hs]; gcongr
    have hpow_a : ENNReal.ofReal (1 - ε) ^ a ≤ hellingerIntegral a P Q * (Q s) ^ (a - 1) := calc
      ENNReal.ofReal (1 - ε) ^ a ≤ (P s) ^ a :=
        ENNReal.rpow_le_rpow (ofReal_one_sub_le_of_compl_le hs hP_compl) ha₀.le
      _ ≤ ((hellingerIntegral a P Q) ^ (1 / a) * (Q s) ^ (1 / q)) ^ a :=
        ENNReal.rpow_le_rpow hholder ha₀.le
      _ = hellingerIntegral a P Q * (Q s) ^ (a - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel ha₀.ne', ENNReal.rpow_one]
        congr 2; dsimp only [q]; field_simp [ha₀.ne', ha_sub.ne']
    rw [hH_exp, ← ENNReal.ofReal_toReal (measure_ne_top Q s), ENNReal.ofReal_rpow_of_pos h1ε_pos,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha_sub.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ENNReal.toReal_nonneg _))] at hpow_a
    have hrpow : Real.exp (-B) ^ (a - 1) ≤ Q.real s ^ (a - 1) := by
      have hexp_eq : Real.exp (-B) ^ (a - 1) = Real.exp (-((a - 1) * R)) * (1 - ε) ^ a := by
        rw [← Real.exp_mul, Real.rpow_def_of_pos h1ε_pos, ← Real.exp_add]
        congr 1; dsimp only [B]; rw [one_div, Real.log_inv]; field_simp [ha_sub.ne']; ring
      rw [hexp_eq, Real.exp_neg]; exact (inv_mul_le_iff₀ (Real.exp_pos _)).2 hpow_a
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q s)]
    exact ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_iff (Real.exp_pos _).le ENNReal.toReal_nonneg ha_sub).1 hrpow)
  refine (hypothesisTestingDiv_le_ofReal_of_forall hpoint).trans ?_
  rw [hrenyi_coe]; exact ENNReal.ofReal_add_le

/-- **Cooney–Mosonyi–Wilde inequality**: for probability measures $P, Q$, order $\alpha > 1$,
and $\varepsilon \in [0, 1)$,
$D_h^\varepsilon(P \Vert Q) \le D_\alpha(P \Vert Q) + \frac{\alpha}{\alpha - 1}\log
\frac{1}{1 - \varepsilon}$ in $[0, \infty]$ without finiteness assumptions. -/
theorem hypothesisTestingDiv_le_renyiDiv_add (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {a ε : ℝ} (ha : 1 < a) (_hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    hypothesisTestingDiv ε P Q ≤
      renyiDiv (ENNReal.ofReal a) P Q +
        ENNReal.ofReal ((a / (a - 1)) * Real.log (1 / (1 - ε))) := by
  by_cases hfin : renyiDiv (ENNReal.ofReal a) P Q = ⊤
  · simp [hfin]
  · exact hypothesisTestingDiv_le_renyiDiv_add_of_ne_top P Q ha hε₁ hfin

/-- **Max-divergence upper bound**: for probability measures $P, Q$ and $\varepsilon \in [0, 1)$,
$D_h^\varepsilon(P \Vert Q) \le D_\infty(P \Vert Q) + \log \frac{1}{1 - \varepsilon}$. -/
theorem hypothesisTestingDiv_le_maxDiv_add (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (_hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    hypothesisTestingDiv ε P Q ≤ maxDiv P Q + ENNReal.ofReal (Real.log (1 / (1 - ε))) := by
  by_cases hfin : maxDiv P Q = ⊤
  · simp [hfin]
  · have hdom : P ≤ EReal.exp (maxDiv P Q : EReal) • Q := (maxDiv_le_iff hfin).1 le_rfl
    set R : ℝ := (maxDiv P Q).toReal
    have hmax_coe : maxDiv P Q = ENNReal.ofReal R := (ENNReal.ofReal_toReal hfin).symm
    have hM_eq : EReal.exp (maxDiv P Q : EReal) = ENNReal.ofReal (Real.exp R) := by
      rw [hmax_coe, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.exp_coe]
    set B : ℝ := R + Real.log (1 / (1 - ε))
    have hpoint : ∀ s : Set α, MeasurableSet s → P.real sᶜ ≤ ε →
        ENNReal.ofReal (Real.exp (-B)) ≤ Q s := by
      intro s hs hP_compl
      have hQs := (ofReal_one_sub_le_of_compl_le hs hP_compl).trans (hdom s)
      rw [hM_eq, _root_.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top Q s),
        ← ENNReal.ofReal_mul (Real.exp_pos R).le, ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (Real.exp_pos R).le ENNReal.toReal_nonneg)] at hQs
      have hB : Real.exp (-B) = Real.exp (-R) * (1 - ε) := by
        dsimp only [B]
        rw [one_div, Real.log_inv, neg_add, neg_neg, Real.exp_add, Real.exp_log (sub_pos.2 hε₁)]
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q s)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hB, Real.exp_neg]; exact (inv_mul_le_iff₀ (Real.exp_pos R)).2 hQs
    refine (hypothesisTestingDiv_le_ofReal_of_forall hpoint).trans ?_
    rw [hmax_coe]; exact ENNReal.ofReal_add_le

/-- Zero-error hypothesis testing relative entropy is bounded above by max-divergence:
$D_h^0(P \Vert Q) \le D_\infty(P \Vert Q)$. -/
theorem hypothesisTestingDiv_zero_le_maxDiv (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hypothesisTestingDiv 0 P Q ≤ maxDiv P Q := by
  simpa using hypothesisTestingDiv_le_maxDiv_add P Q le_rfl zero_lt_one

end DefinitionsAndBasic

section BernoulliWitnesses

private noncomputable def uniformBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma uniformBool_isProbability : IsProbabilityMeasure uniformBool := ⟨by
  simp only [uniformBool, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

private lemma uniformBool_singleton (b : Bool) : uniformBool {b} = 2⁻¹ := by
  cases b <;> simp [uniformBool, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton _)]

private lemma ennreal_exp_neg_log_two : ENNReal.ofReal (Real.exp (-Real.log 2)) = 2⁻¹ := by
  rw [Real.exp_neg, Real.exp_log zero_lt_two, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

/-- Non-vacuity and sharpness witnesses on `Bool`:
1. Distinct $P \ne Q$ with $D_h^\varepsilon(P \Vert Q) = \log 2 \in (0, \infty)$ for
   $\varepsilon \in [0, 1)$ and $D_h^0(P \Vert Q) = D_\infty(P \Vert Q)$.
2. Mutually singular $P, Q$ with $D_h^\varepsilon(P \Vert Q) = \infty$ for $\varepsilon \ge 0$. -/
theorem exists_bool_hypothesisTestingDiv_pos_lt_top :
    (∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
      0 < hypothesisTestingDiv 0 P Q ∧ hypothesisTestingDiv 0 P Q < ∞ ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
        hypothesisTestingDiv ε P Q = ENNReal.ofReal (Real.log 2)) ∧
      hypothesisTestingDiv 0 P Q = maxDiv P Q) ∧
    (∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      ∀ ε : ℝ, 0 ≤ ε → hypothesisTestingDiv ε P Q = ∞) := by
  refine ⟨?_, ?_⟩
  · let P : Measure Bool := Measure.dirac true
    have hQ := uniformBool_isProbability
    have hne : P ≠ uniformBool := fun heq ↦ by
      have hf := congrArg (fun m : Measure Bool ↦ m {false}) heq
      rw [show P {false} = 0 by simp [P], uniformBool_singleton false] at hf
      exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hf.symm
    have heval : ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
        hypothesisTestingDiv ε P uniformBool = ENNReal.ofReal (Real.log 2) := by
      intro ε hε₀ hε₁
      refine le_antisymm (hypothesisTestingDiv_le_ofReal_of_forall fun s hs hPs ↦ ?_) ?_
      · have htrue : true ∈ s := by
          by_contra hnot
          have hmem : true ∈ sᶜ := hnot
          have h1 : P.real sᶜ = 1 := by
            simp [P, measureReal_def, Measure.dirac_apply' _ hs.compl, hmem]
          linarith
        rw [ennreal_exp_neg_log_two, ← uniformBool_singleton true]
        exact measure_mono (Set.singleton_subset_iff.2 htrue)
      · refine ofReal_le_hypothesisTestingDiv_of_le_exp (s := {true})
          (MeasurableSet.singleton true) (by simp [P, measureReal_def, hε₀]) ?_
        rw [ennreal_exp_neg_log_two, uniformBool_singleton true]
    have hval0 := heval 0 le_rfl zero_lt_one
    have hmax_le : maxDiv P uniformBool ≤ ENNReal.ofReal (Real.log 2) := by
      rw [maxDiv_le_ofReal_iff (Real.log_nonneg one_le_two), Real.exp_log zero_lt_two,
        ENNReal.ofReal_ofNat, Measure.le_iff]
      intro s _
      simp only [P, uniformBool, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
      calc Measure.dirac true s
        _ = 2 * (2⁻¹ * Measure.dirac true s) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * (2⁻¹ * Measure.dirac true s + 2⁻¹ * Measure.dirac false s) :=
          mul_le_mul_right le_self_add 2
    exact ⟨P, uniformBool, inferInstance, hQ, hne,
      hval0.symm ▸ ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two),
      hval0.symm ▸ ENNReal.ofReal_lt_top, heval,
      le_antisymm (hypothesisTestingDiv_zero_le_maxDiv P uniformBool) (hval0 ▸ hmax_le)⟩
  · refine ⟨Measure.dirac true, Measure.dirac false, inferInstance, inferInstance, fun ε hε ↦ ?_⟩
    exact top_unique <| by
      simpa using le_hypothesisTestingDiv_of_test (ε := ε) (P := Measure.dirac true)
        (Q := Measure.dirac false) (s := {true}) (c := 0) (MeasurableSet.singleton true)
        (by simp [measureReal_def, hε]) (by simp)

/-- Strict monotonicity in $\varepsilon$ and sharpness of `hypothesisTestingDiv_self_le` on
`uniformBool`: $D_h^0(P \Vert P) = 0 < \log 2 = D_h^{1/2}(P \Vert P)$. -/
theorem exists_bool_hypothesisTestingDiv_strictMono_eps :
    ∃ P : Measure Bool, IsProbabilityMeasure P ∧
      hypothesisTestingDiv 0 P P = 0 ∧
      hypothesisTestingDiv (1 / 2) P P = ENNReal.ofReal (Real.log 2) ∧
      hypothesisTestingDiv 0 P P < hypothesisTestingDiv (1 / 2) P P := by
  have hP := uniformBool_isProbability
  have h0 : hypothesisTestingDiv 0 uniformBool uniformBool = 0 :=
    hypothesisTestingDiv_self_zero uniformBool
  have hhalf : hypothesisTestingDiv (1 / 2) uniformBool uniformBool =
      ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ?_ (ofReal_le_hypothesisTestingDiv_of_le_exp (s := {true})
      (MeasurableSet.singleton true) ?_
      (by rw [ennreal_exp_neg_log_two, uniformBool_singleton true]))
    · have h := hypothesisTestingDiv_self_le (P := uniformBool) (by norm_num : (1 / 2 : ℝ) < 1)
      rwa [show (1 / (1 - (1 / 2 : ℝ))) = 2 by norm_num] at h
    · rw [show ({true}ᶜ : Set Bool) = {false} by ext b; cases b <;> simp,
        measureReal_def, uniformBool_singleton false]; norm_num
  refine ⟨uniformBool, hP, h0, hhalf, ?_⟩
  rw [h0, hhalf]; exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)

/-- Non-trivial infinite-Rényi regime witness on `Bool`: probability measures with
$D_h^0(P \Vert Q) = 0 < \infty$ while $D_\alpha(P \Vert Q) = \infty$ for all $\alpha > 1$. -/
theorem exists_bool_hypothesisTestingDiv_lt_renyiDiv_top :
    ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      hypothesisTestingDiv 0 P Q = 0 ∧
      ∀ a : ℝ, 1 < a → renyiDiv (ENNReal.ofReal a) P Q = ∞ := by
  let Q : Measure Bool := Measure.dirac true
  have hP := uniformBool_isProbability
  have h0 : hypothesisTestingDiv 0 uniformBool Q = 0 := by
    refine le_antisymm ?_ bot_le
    have hinf : (1 : ℝ≥0∞) ≤
        ⨅ (s : Set Bool) (_ : MeasurableSet s) (_ : uniformBool.real sᶜ ≤ 0), Q s := by
      refine le_iInf_ht fun s hs hPs ↦ ?_
      have h0' : uniformBool sᶜ = 0 := by
        have h' : uniformBool.real sᶜ = 0 := le_antisymm hPs measureReal_nonneg
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h'
        exact h'.resolve_right (measure_ne_top uniformBool sᶜ)
      have htrue : true ∈ s := by
        by_contra hnot
        have hge : (2⁻¹ : ℝ≥0∞) ≤ uniformBool sᶜ := (uniformBool_singleton true).symm.trans_le
          (measure_mono (Set.singleton_subset_iff.2 hnot))
        exact (lt_of_lt_of_le (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) hge).ne' h0'
      simp [Q, Measure.dirac_apply' _ hs, htrue]
    rw [hypothesisTestingDiv_def]
    exact (EReal.toENNReal_of_nonpos (EReal.neg_le_zero.2 (ENNReal.zero_le_log_iff.2 hinf))).le
  refine ⟨uniformBool, Q, hP, inferInstance, h0, fun a ha ↦ ?_⟩
  have hnot_ac : ¬ uniformBool ≪ Q := fun hac ↦ by
    have hP0 := hac (show Q {false} = 0 by simp [Q])
    rw [uniformBool_singleton false] at hP0
    exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hP0
  rw [renyiDiv_ofReal (zero_lt_one.trans ha) ha.ne' uniformBool Q,
    hellingerIntegral_of_one_lt_of_not_ac ha hnot_ac, ENNReal.log_top,
    EReal.coe_mul_top_of_pos (by exact_mod_cast inv_pos.2 (sub_pos.2 ha)), EReal.toENNReal_top]

end BernoulliWitnesses

end InformationTheory
