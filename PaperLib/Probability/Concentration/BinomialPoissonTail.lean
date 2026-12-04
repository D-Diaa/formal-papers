module

public import PaperLib.Probability.Concentration.Bennett
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-! # Binomial and Poisson Concentration Tails

This module proves explicit Bernstein-type and logarithmic-factor concentration bounds for
`ProbabilityTheory.binomial` and `ProbabilityTheory.poissonMeasure` by reducing independent
Bernoulli sums to `PaperLib.Probability.Concentration.Bennett` and combining the upper and
lower Poisson Bennett and sub-Gaussian tail bounds.

## Main declarations

- `ProbabilityTheory.binomial_real_abs_sub_ge_le`,
  `ProbabilityTheory.HasLaw.measureReal_abs_sub_ge_le_of_binomial`: two-sided Bernstein tail
  inequalities for `binomial n p` and random variables with binomial law.
- `ProbabilityTheory.binomialLogConcConst`, `ProbabilityTheory.binomialLogConcConst_def`,
  `ProbabilityTheory.binomialLogConcConst_pos`: explicit positive constant depending only on the
  exponent `c` for `1 - n ^ (-c)` concentration intervals.
- `ProbabilityTheory.binomial_real_mem_Icc_of_log`: concentration of `binomial n p` around `n * p`
  with radius `binomialLogConcConst c * √(n * p) * Real.log n` when `n ^ ε ≤ n * p`.
- `ProbabilityTheory.poissonMeasure_real_abs_sub_ge_le`,
  `ProbabilityTheory.HasLaw.measureReal_abs_sub_ge_le_of_poissonMeasure`: two-sided
  Bernstein/Chernoff tail inequalities `2 * exp (-t ^ 2 / (2 * (t + r)))` for `poissonMeasure r`
  and Poisson-distributed random variables.
- `ProbabilityTheory.poissonMeasure_real_mem_Icc_of_log`: concentration of `poissonMeasure r`
  around `r` with radius `binomialLogConcConst c * √r * Real.log n` when `n ^ ε ≤ r`.
- `ProbabilityTheory.exists_nontrivial_binomial_poisson_tail_witness`: non-degenerate finite witness
  jointly verifying positivity of `binomialLogConcConst 1` and all four concentration bounds.

## Axioms

Proved entirely from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace ProbabilityTheory

section BinomialTails

private theorem ae_mem_pair_bernoulli_nat (p : unitInterval) :
    ∀ᵐ x : ℕ ∂Ber((1 : ℕ), 0, p), x = 0 ∨ x = 1 := by
  have h0 : Ber((1 : ℕ), 0, p) ({0, 1} : Set ℕ)ᶜ = 0 := by
    rw [bernoulliMeasure_def]
    simp
  rw [ae_iff]
  convert h0 using 2
  ext x
  simp [not_or]

private theorem hasLaw_sum_bernoulli_pi (n : ℕ) (p : unitInterval) :
    HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) (binomial n p)
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) := by
  have hpi : iIndepFun (fun i (ω : Fin n → ℕ) ↦ ω i)
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw : ∀ i : Fin n, HasLaw (fun ω : Fin n → ℕ ↦ ω i) Ber((1 : ℕ), 0, p)
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := by
        simpa using (MeasureTheory.measurePreserving_eval
          (fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) i).map_eq }
  simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hpi hlaw

private theorem memLp_centered_eval_bernoulli (n : ℕ) (p : unitInterval) (i : Fin n) :
    MemLp (fun ω : Fin n → ℕ ↦ (ω i : ℝ) - (p : ℝ)) 2
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) := by
  have hmeas : Measurable fun ω : Fin n → ℕ ↦ (ω i : ℝ) - (p : ℝ) :=
    (measurable_from_top.comp (measurable_pi_apply i)).sub_const _
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 ?_
  have hae : ∀ᵐ ω : Fin n → ℕ ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)),
      ω i = 0 ∨ ω i = 1 :=
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) i).quasiMeasurePreserving.ae
      (ae_mem_pair_bernoulli_nat p)
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs]
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  rcases hω with h0 | h1
  · simp only [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hp0]
    exact hp1
  · simp only [h1, Nat.cast_one, abs_of_nonneg (sub_nonneg.mpr hp1)]
    linarith

private theorem memLp_cast_eval_bernoulli (n : ℕ) (p : unitInterval) (i : Fin n) :
    MemLp (fun ω : Fin n → ℕ ↦ (ω i : ℝ)) 2
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) := by
  have hmeas : Measurable fun ω : Fin n → ℕ ↦ (ω i : ℝ) :=
    measurable_from_top.comp (measurable_pi_apply i)
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 ?_
  have hae : ∀ᵐ ω : Fin n → ℕ ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)),
      ω i = 0 ∨ ω i = 1 :=
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) i).quasiMeasurePreserving.ae
      (ae_mem_pair_bernoulli_nat p)
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs]
  rcases hω with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem integral_centered_eval_bernoulli (n : ℕ) (p : unitInterval) (i : Fin n) :
    ∫ ω : Fin n → ℕ, ((ω i : ℝ) - (p : ℝ))
      ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) = 0 := by
  let P := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
  have hcast := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i
  have hint1 : ∫ ω : Fin n → ℕ, (ω i : ℝ) ∂P = (p : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hcast
  have hint_id : Integrable (fun ω : Fin n → ℕ ↦ (ω i : ℝ)) P :=
    (memLp_cast_eval_bernoulli n p i).integrable one_le_two
  rw [integral_sub hint_id (integrable_const (p : ℝ)), integral_const]
  simp [P, hint1]

private theorem integral_sq_centered_eval_bernoulli (n : ℕ) (p : unitInterval) (i : Fin n) :
    ∫ ω : Fin n → ℕ, ((ω i : ℝ) - (p : ℝ)) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) = (p : ℝ) * (1 - (p : ℝ)) := by
  let P := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
  have hcast := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i
  have hint1 : ∫ ω : Fin n → ℕ, (ω i : ℝ) ∂P = (p : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hcast
  have hvar : Var[fun ω : Fin n → ℕ ↦ (ω i : ℝ); P] = (p : ℝ) * (1 - (p : ℝ)) :=
    TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure hcast
  have hmem := memLp_cast_eval_bernoulli n p i
  have hv_eq : Var[fun ω : Fin n → ℕ ↦ (ω i : ℝ); P] =
      ∫ ω, ((ω i : ℝ) - P[fun ω : Fin n → ℕ ↦ (ω i : ℝ)]) ^ 2 ∂P :=
    variance_eq_integral hmem.aemeasurable
  rw [hv_eq, hint1] at hvar
  exact hvar

/-- **Bernstein tail inequality for the binomial distribution**: for `n : ℕ`, `p : unitInterval`,
and `t ≥ 0`, `(binomial n p).real {k | t ≤ |k - n * p|} ≤ 2 * exp (-t² / (2 * (n*p*(1-p) + t/3)))`.
-/
theorem binomial_real_abs_sub_ge_le (n : ℕ) (p : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    (binomial n p).real {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + t / 3))) := by
  let P := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
  let Y : Fin n → (Fin n → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ) - (p : ℝ)
  have hsum_law := hasLaw_sum_bernoulli_pi n p
  have hmeas_set : MeasurableSet {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} :=
    MeasurableSet.of_discrete
  have hmap_eq : (binomial n p).real {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} =
      P.real {ω : Fin n → ℕ | t ≤ |∑ i : Fin n, Y i ω|} := by
    rw [← hsum_law.map_eq, measureReal_def,
      Measure.map_apply_of_aemeasurable hsum_law.aemeasurable hmeas_set, ← measureReal_def]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
  rw [hmap_eq]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact (measureReal_le_one).trans (by norm_num)
  have hpi : iIndepFun Y P :=
    (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp (fun i (k : ℕ) ↦ (k : ℝ) - (p : ℝ))
      (fun _ ↦ measurable_from_top)
  have hY_memLp : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (Y i) 2 P := fun i _ ↦
    memLp_centered_eval_bernoulli n p i
  have hY_aemeas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Y i) P := fun i hi ↦
    (hY_memLp i hi).aestronglyMeasurable.aemeasurable
  have hY_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), P[Y i] = 0 := fun i _ ↦
    integral_centered_eval_bernoulli n p i
  have hY_bdd : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, |Y i ω| ≤ 1 := by
    intro i _
    have hae : ∀ᵐ ω ∂P, ω i = 0 ∨ ω i = 1 :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) i).quasiMeasurePreserving.ae
        (ae_mem_pair_bernoulli_nat p)
    filter_upwards [hae] with ω hω
    have hp0 : (0 : ℝ) ≤ p := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    rcases hω with h0 | h1
    · simp only [Y, h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hp0]
      exact hp1
    · simp only [Y, h1, Nat.cast_one, abs_of_nonneg (sub_nonneg.mpr hp1)]
      linarith
  have hv_eq : ∑ i : Fin n, ∫ ω, Y i ω ^ 2 ∂P = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    simp_rw [show ∀ i : Fin n, ∫ ω, Y i ω ^ 2 ∂P = (p : ℝ) * (1 - (p : ℝ)) from
      fun i ↦ integral_sq_centered_eval_bernoulli n p i]
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hv_nonneg : 0 ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hp0 : (0 : ℝ) ≤ p := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    positivity
  rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
  · have hsum_v0 : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Y i ω ^ 2 ∂P = 0 := by
      rw [hv_eq, ← hv0]
    have hup := hpi.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hY_memLp hsum_v0 ht_pos
    have hneg_ind : iIndepFun (fun i ω ↦ -Y i ω) P :=
      hpi.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
    have hneg_memLp : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (fun ω ↦ -Y i ω) 2 P :=
      fun i hi ↦ (hY_memLp i hi).neg
    have hneg_v0 : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (-Y i ω) ^ 2 ∂P = 0 := by
      simpa only [neg_sq] using hsum_v0
    have hlow := hneg_ind.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      hneg_memLp hneg_v0 ht_pos
    simp only [Finset.sum_neg_distrib] at hlow
    have hle : P.real {ω : Fin n → ℕ | t ≤ |∑ i : Fin n, Y i ω|} ≤
        P.real {ω : Fin n → ℕ | t ≤ ∑ i : Fin n, Y i ω} +
          P.real {ω : Fin n → ℕ | t ≤ -∑ i : Fin n, Y i ω} :=
      TauCeti.measureReal_le_abs_le_add
    rw [hup, hlow, add_zero] at hle
    exact hle.trans (by positivity)
  · have hv_pos' : 0 < ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Y i ω ^ 2 ∂P := by
      rw [hv_eq]
      exact hv_pos
    have hben := hpi.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      hY_aemeas hY_mean hY_bdd zero_lt_one hv_pos' ht_pos.le
    have hcmp := exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one hv_pos' ht_pos.le
    rw [hv_eq] at hben hcmp
    have hfinal : 2 * Real.exp (-((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / (1 : ℝ) ^ 2) *
        bennettRate (1 * t / ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))) ≤
        2 * Real.exp (-t ^ 2 / (2 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + 1 * t / 3))) :=
      mul_le_mul_of_nonneg_left hcmp (by norm_num)
    simpa only [one_pow, div_one, one_mul] using hben.trans hfinal

/-- **HasLaw wrapper for the binomial Bernstein tail inequality**. -/
theorem HasLaw.measureReal_abs_sub_ge_le_of_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X (binomial n p) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + t / 3))) := by
  have hmeas : MeasurableSet {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} :=
    MeasurableSet.of_discrete
  have heq : P.real {ω | t ≤ |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|} =
      (binomial n p).real {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} := by
    rw [← hX.map_eq]
    simp only [measureReal_def, Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas]
    rfl
  rw [heq]
  exact binomial_real_abs_sub_ge_le n p ht

end BinomialTails

section LogConcentration

/-- Explicit constant `C(c)` for two-sided logarithmic concentration at confidence `1 - n ^ (-c)`.
-/
def binomialLogConcConst (c : ℝ) : ℝ :=
  4 * (max c 0 + 1) + 4 * √((max c 0 + 1) / Real.log 2)

/-- Unfolding formula for `binomialLogConcConst c`. -/
theorem binomialLogConcConst_def (c : ℝ) :
    binomialLogConcConst c =
      4 * (max c 0 + 1) + 4 * √((max c 0 + 1) / Real.log 2) := by rfl

/-- Positivity of `binomialLogConcConst c` for every `c : ℝ`. -/
theorem binomialLogConcConst_pos (c : ℝ) : 0 < binomialLogConcConst c := by
  rw [binomialLogConcConst_def]
  have hc1 : 0 < max c 0 + 1 := by positivity
  have hs : 0 ≤ 4 * √((max c 0 + 1) / Real.log 2) := by positivity
  linarith

private theorem two_mul_exp_bernstein_log_le {n : ℕ} (hn2 : 2 ≤ n) {μ v : ℝ}
    (hμ1 : 1 ≤ μ) (hv0 : 0 ≤ v) (hvμ : v ≤ μ) (c : ℝ) :
    2 * Real.exp (-(binomialLogConcConst c * √μ * Real.log n) ^ 2 /
        (2 * (v + binomialLogConcConst c * √μ * Real.log n))) ≤ (n : ℝ) ^ (-c) := by
  set C : ℝ := binomialLogConcConst c
  set t : ℝ := C * √μ * Real.log n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2_real
  have hlogn_pos : 0 < Real.log n := hlog2_pos.trans_le hlog2_le
  have hC_pos : 0 < C := binomialLogConcConst_pos c
  have hsqrt_ge : 1 ≤ √μ := Real.one_le_sqrt.mpr hμ1
  have ht_pos : 0 < t := mul_pos (mul_pos hC_pos (lt_of_lt_of_le zero_lt_one hsqrt_ge)) hlogn_pos
  have hden_pos : 0 < 2 * (v + t) := by linarith
  have hc'0 : 0 ≤ max c 0 := le_max_right c 0
  have hc'1_pos : 0 < max c 0 + 1 := by linarith
  have hC1 : 4 * (max c 0 + 1) ≤ C := by
    dsimp only [C]
    rw [binomialLogConcConst_def]
    linarith [show 0 ≤ 4 * √((max c 0 + 1) / Real.log 2) by positivity]
  have hC2 : 4 * √((max c 0 + 1) / Real.log 2) ≤ C := by
    dsimp only [C]
    rw [binomialLogConcConst_def]
    linarith [show 0 ≤ 4 * (max c 0 + 1) by positivity]
  have hbound_μ : (max c 0 + 1) * Real.log n ≤ t ^ 2 / (2 * (μ + t)) := by
    rcases le_or_gt t μ with htμ | hμt
    · have hden : 2 * (μ + t) ≤ 4 * μ := by linarith
      have hden_μ : 0 < 2 * (μ + t) := by linarith
      have hsq_μ : √μ ^ 2 = μ := Real.sq_sqrt (by linarith)
      have hstep1 : t ^ 2 / (4 * μ) ≤ t ^ 2 / (2 * (μ + t)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) hden_μ hden
      have hC_sq : (max c 0 + 1) / Real.log 2 ≤ C ^ 2 / 4 := by
        have hsqrt_sq : √((max c 0 + 1) / Real.log 2) ^ 2 = (max c 0 + 1) / Real.log 2 :=
          Real.sq_sqrt (div_nonneg hc'1_pos.le hlog2_pos.le)
        have h16 : 16 * ((max c 0 + 1) / Real.log 2) ≤ C ^ 2 := by
          calc
            16 * ((max c 0 + 1) / Real.log 2)
              = (4 * √((max c 0 + 1) / Real.log 2)) ^ 2 := by rw [mul_pow, hsqrt_sq]; ring
            _ ≤ C ^ 2 := sq_le_sq'
              (by linarith [show 0 ≤ 4 * √((max c 0 + 1) / Real.log 2) by positivity]) hC2
        linarith [show 0 ≤ (max c 0 + 1) / Real.log 2 by positivity]
      have hlog_sq : Real.log 2 * Real.log n ≤ Real.log n ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hlog2_le hlogn_pos.le
      have halg : t ^ 2 / (4 * μ) = (C ^ 2 / 4) * Real.log n ^ 2 := by
        dsimp only [t]
        have hμ_ne : μ ≠ 0 := by linarith
        calc
          (C * √μ * Real.log n) ^ 2 / (4 * μ)
            = (C ^ 2 * √μ ^ 2 * Real.log n ^ 2) / (4 * μ) := by ring
          _ = (C ^ 2 * μ * Real.log n ^ 2) / (4 * μ) := by rw [hsq_μ]
          _ = (C ^ 2 / 4) * Real.log n ^ 2 := by field_simp [hμ_ne]
      refine le_trans ?_ hstep1
      rw [halg]
      calc
        (max c 0 + 1) * Real.log n
          = ((max c 0 + 1) / Real.log 2) * (Real.log 2 * Real.log n) := by
              field_simp [hlog2_pos.ne']
        _ ≤ (C ^ 2 / 4) * Real.log n ^ 2 :=
            mul_le_mul hC_sq hlog_sq (mul_nonneg hlog2_pos.le hlogn_pos.le)
              (div_nonneg (sq_nonneg C) (by norm_num))
    · have hden : 2 * (μ + t) ≤ 4 * t := by linarith
      have hden_μ : 0 < 2 * (μ + t) := by linarith
      have hstep1 : t ^ 2 / (4 * t) ≤ t ^ 2 / (2 * (μ + t)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) hden_μ hden
      have halg : t ^ 2 / (4 * t) = (C / 4) * √μ * Real.log n := by
        dsimp only [t]
        have ht_ne : t ≠ 0 := ht_pos.ne'
        field_simp [ht_ne]
      refine le_trans ?_ hstep1
      rw [halg]
      have hC4 : max c 0 + 1 ≤ C / 4 := by linarith
      have hmul1 : (max c 0 + 1) * 1 ≤ (C / 4) * √μ :=
        mul_le_mul hC4 hsqrt_ge zero_le_one (div_nonneg hC_pos.le (by norm_num))
      simpa only [mul_one] using mul_le_mul_of_nonneg_right hmul1 hlogn_pos.le
  have hbound_v : c * Real.log n + Real.log 2 ≤ t ^ 2 / (2 * (v + t)) := by
    have hv_le : t ^ 2 / (2 * (μ + t)) ≤ t ^ 2 / (2 * (v + t)) :=
      div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)
    have hc_le : c * Real.log n + Real.log 2 ≤ (max c 0 + 1) * Real.log n := by
      have h1 : c * Real.log n ≤ max c 0 * Real.log n :=
        mul_le_mul_of_nonneg_right (le_max_left c 0) hlogn_pos.le
      linarith
    exact hc_le.trans (hbound_μ.trans hv_le)
  have hexp : Real.exp (-t ^ 2 / (2 * (v + t))) ≤
      Real.exp (-(c * Real.log n + Real.log 2)) := by
    rw [neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hbound_v)
  have hrhs : 2 * Real.exp (-(c * Real.log n + Real.log 2)) = (n : ℝ) ^ (-c) := by
    rw [show -(c * Real.log n + Real.log 2) = Real.log n * (-c) + (-Real.log 2) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_def_of_pos hn_pos (-c)]
    ring
  calc
    2 * Real.exp (-t ^ 2 / (2 * (v + t)))
      ≤ 2 * Real.exp (-(c * Real.log n + Real.log 2)) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = (n : ℝ) ^ (-c) := hrhs

/-- **Logarithmic concentration interval for `binomial n p`**: whenever `1 ≤ n`, `0 < ε`, and
`n ^ ε ≤ n * p`, with probability at least `1 - n ^ (-c)` we have
`X ∈ [n * p ± binomialLogConcConst c * √(n * p) * log n]`. -/
theorem binomial_real_mem_Icc_of_log {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    {ε : ℝ} (hε : 0 < ε) (hnp : (n : ℝ) ^ ε ≤ (n : ℝ) * (p : ℝ)) (c : ℝ) :
    1 - (n : ℝ) ^ (-c) ≤
      (binomial n p).real
        {k : ℕ | (k : ℝ) ∈ Set.Icc
          ((n : ℝ) * (p : ℝ) - binomialLogConcConst c * √((n : ℝ) * (p : ℝ)) * Real.log n)
          ((n : ℝ) * (p : ℝ) + binomialLogConcConst c * √((n : ℝ) * (p : ℝ)) * Real.log n)} := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp only [Nat.cast_one, Real.one_rpow, sub_self]
    exact measureReal_nonneg
  have hn2 : 2 ≤ n := hn1
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  set v : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  set t : ℝ := binomialLogConcConst c * √μ * Real.log n
  have h1le_n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hμ1 : 1 ≤ μ :=
    (Real.one_le_rpow h1le_n hε.le).trans hnp
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hv0 : 0 ≤ v := by positivity
  have hvμ : v ≤ μ := by
    dsimp only [v, μ]
    nlinarith [show 0 ≤ (n : ℝ) * (p : ℝ) by positivity]
  have ht_pos : 0 < t := by
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    have hsqrt_pos : 0 < √μ := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hμ1)
    exact mul_pos (mul_pos (binomialLogConcConst_pos c) hsqrt_pos) hlog_pos
  have htail := binomial_real_abs_sub_ge_le n p ht_pos.le
  have hexp_le : Real.exp (-t ^ 2 / (2 * (v + t / 3))) ≤ Real.exp (-t ^ 2 / (2 * (v + t))) := by
    rw [neg_div, neg_div]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by linarith [hv0, ht_pos]) (by linarith)
  have hbern_le : (binomial n p).real {k : ℕ | t ≤ |(k : ℝ) - μ|} ≤ (n : ℝ) ^ (-c) :=
    htail.trans ((mul_le_mul_of_nonneg_left hexp_le (by norm_num)).trans
      (two_mul_exp_bernstein_log_le hn2 hμ1 hv0 hvμ c))
  have hset_eq : {k : ℕ | (k : ℝ) ∈ Set.Icc (μ - t) (μ + t)}ᶜ = {k : ℕ | t < |(k : ℝ) - μ|} := by
    ext k
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le,
      lt_abs, lt_sub_iff_add_lt]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hsub : {k : ℕ | t < |(k : ℝ) - μ|} ⊆ {k : ℕ | t ≤ |(k : ℝ) - μ|} :=
    fun k (hk : t < |(k : ℝ) - μ|) ↦ le_of_lt hk
  have huniv : (binomial n p).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hcompl : 1 - (binomial n p).real {k : ℕ | (k : ℝ) ∈ Set.Icc (μ - t) (μ + t)} ≤
      (n : ℝ) ^ (-c) := by
    rw [← huniv, ← measureReal_compl MeasurableSet.of_discrete, hset_eq]
    exact (measureReal_mono hsub).trans hbern_le
  linarith

end LogConcentration

section PoissonTails

/-- **Two-sided Bernstein/Chernoff tail inequality for the Poisson distribution**: for any rate
`r : ℝ≥0` and `t ≥ 0`, `(poissonMeasure r).real {k | t ≤ |k - r|} ≤ 2 * exp (-t² / (2*(t + r)))`.
-/
theorem poissonMeasure_real_abs_sub_ge_le (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (poissonMeasure r).real {k : ℕ | t ≤ |(k : ℝ) - (r : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (t + (r : ℝ)))) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact (measureReal_le_one).trans (by norm_num)
  rcases eq_zero_or_pos r with rfl | hr
  · have hmeas : MeasurableSet {k : ℕ | t ≤ |(k : ℝ) - ((0 : ℝ≥0) : ℝ)|} :=
      MeasurableSet.of_discrete
    have hnot : 0 ∉ {k : ℕ | t ≤ |(k : ℝ) - ((0 : ℝ≥0) : ℝ)|} := by
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, NNReal.coe_zero, sub_zero, abs_zero]
      exact not_le_of_gt ht_pos
    rw [TauCeti.Probability.poissonMeasure_zero, measureReal_def,
      Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hnot]
    simp only [ENNReal.toReal_zero]
    positivity
  have hup : (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * (t + (r : ℝ)))) := by
    have h1 := poissonMeasure_real_sub_ge_le hr ht
    have h2 := exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one (NNReal.coe_pos.mpr hr) ht
    have h3 : Real.exp (-t ^ 2 / (2 * ((r : ℝ) + t / 3))) ≤
        Real.exp (-t ^ 2 / (2 * (t + (r : ℝ)))) := by
      rw [neg_div, neg_div]
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      exact div_le_div_of_nonneg_left (sq_nonneg t) (by linarith [NNReal.coe_pos.mpr hr])
        (by linarith)
    have h2' : Real.exp (-(r : ℝ) * bennettRate (t / (r : ℝ))) ≤
        Real.exp (-t ^ 2 / (2 * ((r : ℝ) + t / 3))) := by
      simpa only [one_pow, div_one, one_mul] using h2
    exact h1.trans (h2'.trans h3)
  have hlow : (poissonMeasure r).real {k : ℕ | t ≤ -((k : ℝ) - (r : ℝ))} ≤
      Real.exp (-t ^ 2 / (2 * (t + (r : ℝ)))) := by
    have heq : {k : ℕ | t ≤ -((k : ℝ) - (r : ℝ))} = {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [heq]
    rcases lt_trichotomy t (r : ℝ) with hlt | heqr | hgt
    · have h1 := poissonMeasure_real_sub_le_neg_le_exp_sq hr ht hlt
      have h2 : Real.exp (-t ^ 2 / (2 * (r : ℝ))) ≤ Real.exp (-t ^ 2 / (2 * (t + (r : ℝ)))) := by
        rw [neg_div, neg_div]
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        exact div_le_div_of_nonneg_left (sq_nonneg t) (by linarith [NNReal.coe_pos.mpr hr])
          (by linarith)
      exact h1.trans h2
    · rw [heqr, poissonMeasure_real_sub_le_neg_self r]
      refine Real.exp_le_exp.mpr ?_
      have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
      calc
        -(r : ℝ) ≤ -(r : ℝ) / 4 := by linarith
        _ = -(r : ℝ) ^ 2 / (2 * ((r : ℝ) + (r : ℝ))) := by field_simp [hr_ne]; ring
    · have hempty : {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      rw [hempty, measureReal_empty]
      positivity
  have hcomb : (poissonMeasure r).real {k : ℕ | t ≤ |(k : ℝ) - (r : ℝ)|} ≤
      (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} +
        (poissonMeasure r).real {k : ℕ | t ≤ -((k : ℝ) - (r : ℝ))} :=
    TauCeti.measureReal_le_abs_le_add
  exact hcomb.trans ((add_le_add hup hlow).trans_eq (by ring))

/-- **HasLaw wrapper for the Poisson two-sided Bernstein/Chernoff tail inequality**. -/
theorem HasLaw.measureReal_abs_sub_ge_le_of_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(X ω : ℝ) - (r : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (t + (r : ℝ)))) := by
  have hmeas : MeasurableSet {k : ℕ | t ≤ |(k : ℝ) - (r : ℝ)|} := MeasurableSet.of_discrete
  have heq : P.real {ω | t ≤ |(X ω : ℝ) - (r : ℝ)|} =
      (poissonMeasure r).real {k : ℕ | t ≤ |(k : ℝ) - (r : ℝ)|} := by
    rw [← hX.map_eq]
    simp only [measureReal_def, Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas]
    rfl
  rw [heq]
  exact poissonMeasure_real_abs_sub_ge_le r ht

/-- **Logarithmic concentration interval for `poissonMeasure r`**: whenever `1 ≤ n`, `0 < ε`,
and `n ^ ε ≤ r`, with probability at least `1 - n ^ (-c)` we have
`X ∈ [r ± binomialLogConcConst c * √r * log n]`. -/
theorem poissonMeasure_real_mem_Icc_of_log {n : ℕ} (hn : 1 ≤ n) {r : ℝ≥0}
    {ε : ℝ} (hε : 0 < ε) (hr : (n : ℝ) ^ ε ≤ (r : ℝ)) (c : ℝ) :
    1 - (n : ℝ) ^ (-c) ≤
      (poissonMeasure r).real
        {k : ℕ | (k : ℝ) ∈ Set.Icc
          ((r : ℝ) - binomialLogConcConst c * √(r : ℝ) * Real.log n)
          ((r : ℝ) + binomialLogConcConst c * √(r : ℝ) * Real.log n)} := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp only [Nat.cast_one, Real.one_rpow, sub_self]
    exact measureReal_nonneg
  have hn2 : 2 ≤ n := hn1
  set μ : ℝ := (r : ℝ)
  set t : ℝ := binomialLogConcConst c * √μ * Real.log n
  have h1le_n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hμ1 : 1 ≤ μ := (Real.one_le_rpow h1le_n hε.le).trans hr
  have ht0 : 0 ≤ t := by
    have := Real.log_nonneg h1le_n
    exact mul_nonneg (mul_nonneg (binomialLogConcConst_pos c).le (Real.sqrt_nonneg _)) this
  have htail := poissonMeasure_real_abs_sub_ge_le r ht0
  have htail' : (poissonMeasure r).real {k : ℕ | t ≤ |(k : ℝ) - μ|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (μ + t))) := by
    simpa only [add_comm μ t] using htail
  have hbern_le : (poissonMeasure r).real {k : ℕ | t ≤ |(k : ℝ) - μ|} ≤ (n : ℝ) ^ (-c) :=
    htail'.trans (two_mul_exp_bernstein_log_le hn2 hμ1 (by linarith) le_rfl c)
  have hset_eq : {k : ℕ | (k : ℝ) ∈ Set.Icc (μ - t) (μ + t)}ᶜ = {k : ℕ | t < |(k : ℝ) - μ|} := by
    ext k
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le,
      lt_abs, lt_sub_iff_add_lt]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hsub : {k : ℕ | t < |(k : ℝ) - μ|} ⊆ {k : ℕ | t ≤ |(k : ℝ) - μ|} :=
    fun k (hk : t < |(k : ℝ) - μ|) ↦ le_of_lt hk
  have huniv : (poissonMeasure r).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hcompl : 1 - (poissonMeasure r).real {k : ℕ | (k : ℝ) ∈ Set.Icc (μ - t) (μ + t)} ≤
      (n : ℝ) ^ (-c) := by
    rw [← huniv, ← measureReal_compl MeasurableSet.of_discrete, hset_eq]
    exact (measureReal_mono hsub).trans hbern_le
  linarith

end PoissonTails

section Witnesses

/-- Non-degenerate finite witness verifying joint satisfiability and nontrivial bounds for
`binomial_real_abs_sub_ge_le`, `poissonMeasure_real_abs_sub_ge_le`,
`binomial_real_mem_Icc_of_log`, and `poissonMeasure_real_mem_Icc_of_log`. -/
theorem exists_nontrivial_binomial_poisson_tail_witness :
    0 < binomialLogConcConst 1 ∧
      (binomial 4 ⟨1 / 2, by norm_num⟩).real {k : ℕ | (1 : ℝ) ≤ |(k : ℝ) - 4 * (1 / 2)|} ≤
        2 * Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 * (1 / 2 : ℝ) * (1 - 1 / 2) + 1 / 3))) ∧
      (poissonMeasure 2).real {k : ℕ | (1 : ℝ) ≤ |(k : ℝ) - 2|} ≤
        2 * Real.exp (-(1 : ℝ) ^ 2 / (2 * (1 + 2))) ∧
      1 - (4 : ℝ) ^ (-(1 : ℝ)) ≤
        (binomial 4 ⟨1 / 2, by norm_num⟩).real
          {k : ℕ | (k : ℝ) ∈ Set.Icc
            (4 * (1 / 2 : ℝ) - binomialLogConcConst 1 * √(4 * (1 / 2 : ℝ)) * Real.log 4)
            (4 * (1 / 2 : ℝ) + binomialLogConcConst 1 * √(4 * (1 / 2 : ℝ)) * Real.log 4)} ∧
      1 - (4 : ℝ) ^ (-(1 : ℝ)) ≤
        (poissonMeasure 2).real
          {k : ℕ | (k : ℝ) ∈ Set.Icc
            ((2 : ℝ) - binomialLogConcConst 1 * √2 * Real.log 4)
            ((2 : ℝ) + binomialLogConcConst 1 * √2 * Real.log 4)} := by
  have h1 : 0 < binomialLogConcConst 1 := binomialLogConcConst_pos 1
  have h2 := binomial_real_abs_sub_ge_le 4 ⟨1 / 2, by norm_num⟩ (t := 1) zero_le_one
  have h3 := poissonMeasure_real_abs_sub_ge_le 2 (t := 1) zero_le_one
  have h4 := binomial_real_mem_Icc_of_log (n := 4) (by norm_num) (p := ⟨1 / 2, by norm_num⟩)
    (ε := 1 / 2) (by norm_num) (by norm_num) 1
  have h5 := poissonMeasure_real_mem_Icc_of_log (n := 4) (by norm_num) (r := 2)
    (ε := 1 / 2) (by norm_num) (by norm_num) 1
  exact ⟨h1, h2, h3, h4, h5⟩

end Witnesses

end ProbabilityTheory
