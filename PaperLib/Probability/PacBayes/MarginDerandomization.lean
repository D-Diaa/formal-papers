module

public import PaperLib.Probability.PacBayes.Basic
public import Mathlib.Probability.ConditionalProbability

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# PAC-Bayes Margin Derandomization and Heterogeneous-Sample Generalization Bounds

Relative-entropy conditioning inequalities, independent heterogeneous-sample Hoeffding–McAllester
PAC-Bayes concentration, multi-class margin loss perturbation stability, and the
McAllester–Neyshabur–Bhojanapalli–Srebro PAC-Bayes margin derandomization theorem under standard
Lean axioms.

Given a measurable hypothesis space `ℋ`, a prior probability measure `P` on `ℋ`, and a posterior
probability measure `Q` on `ℋ` assigning probability at least `1 / 2` to a measurable region `A`
around a deterministic predictor `w` on which multi-class scores deviate by at most `γ / 4`,
conditioning `Q` onto `A` yields a probability measure `Q[|A]` supported on `A` whose relative
entropy `(klDiv (Q[|A]) P).toReal` is controlled linearly in `(klDiv Q P).toReal`. Combining this
conditioning step with two-sided PAC-Bayes concentration for independent (not necessarily
identically distributed) observations converts randomized PAC-Bayes bounds at margin `γ / 2` into
high-probability generalization bounds for deterministic predictors comparing population zero-one
classification risk (`marginLoss 0`) against empirical margin risk (`marginLoss γ`). A finite-prior
union bound extends the guarantee simultaneously across finite families of priors.

## Main declarations

* `ProbabilityTheory.klDiv_cond_ne_top`, `ProbabilityTheory.toReal_klDiv_cond_le`,
  `ProbabilityTheory.toReal_klDiv_cond_le_of_one_half_le`: finiteness and linear relative-entropy
  upper bounds under conditioning `Q[|A]` on a positive-probability measurable event.
* `ProbabilityTheory.indepPopExpectation`, `ProbabilityTheory.indepPopExpectation_def`,
  `ProbabilityTheory.indepPopExpectation_apply`,
  `ProbabilityTheory.indepPopExpectation_const_measure`: sample-averaged population expectation
  across an independent heterogeneous family `𝒟 : Fin n → Measure α`.
* `ProbabilityTheory.pacBayes_hoeffding_indep_fixed_temp`,
  `ProbabilityTheory.pacBayes_hoeffding_indep_sqrt`: fixed-temperature and temperature-free dyadic
  square-root Hoeffding–McAllester PAC-Bayes inequalities for independent heterogeneous samples.
* `ProbabilityTheory.marginLoss`, `ProbabilityTheory.marginLoss_def`,
  `ProbabilityTheory.marginLoss_apply`, `ProbabilityTheory.marginLoss_eq_one_iff`,
  `ProbabilityTheory.marginLoss_eq_zero_iff`, `ProbabilityTheory.marginLoss_eq_one_iff_le_sup'`,
  `ProbabilityTheory.marginLoss_mem_Icc`, `ProbabilityTheory.marginLoss_mono`,
  `ProbabilityTheory.measurable_uncurry_marginLoss`,
  `ProbabilityTheory.marginLoss_zero_le_half_of_abs_sub_le`,
  `ProbabilityTheory.marginLoss_half_le_of_abs_sub_le`: multi-class ramp/indicator margin loss,
  maximum-competitor characterization, measurability, monotonicity, and `ℓ_∞` score-perturbation
  transfer inequalities.
* `ProbabilityTheory.pacBayes_perturbed_margin_bound`: high-probability margin generalization
  bound for randomized predictors over independent heterogeneous samples.
* `ProbabilityTheory.pacBayes_margin_derandomization`,
  `ProbabilityTheory.pacBayes_margin_derandomization_family`: single-prior and finite-family
  PAC-Bayes margin derandomization bounds for deterministic multi-class predictors (McAllester,
  COLT 2003; Neyshabur, Bhojanapalli, and Srebro, ICLR 2018).
* `ProbabilityTheory.toReal_klDiv_cond_dirac_mix_exact`,
  `ProbabilityTheory.exists_marginDerandomization_nontrivial_witness`: exact conditional KL
  attainment identity showing sharpness of the `-log (Q.real A)` term and a concrete multi-class
  heterogeneous-sample non-vacuity witness.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Relative Entropy Under Conditioning on a Positive-Probability Event -/

section ConditionalKL

private lemma measure_ne_zero_of_measureReal_pos {ℋ : Type*} [MeasurableSpace ℋ]
    {Q : Measure ℋ} {A : Set ℋ} (hQA : 0 < Q.real A) : Q A ≠ 0 := by
  intro h0
  simp [Measure.real, h0] at hQA

/-- Conditioning a probability measure `Q` on a measurable event `A` of positive `Q`-probability
preserves finiteness of Kullback–Leibler divergence with respect to `P`. -/
theorem klDiv_cond_ne_top {ℋ : Type*} [MeasurableSpace ℋ]
    {Q P : Measure ℋ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {A : Set ℋ} (hA : MeasurableSet A) (hQA : 0 < Q.real A) (hkl : klDiv Q P ≠ ∞) :
    klDiv (Q[|A]) P ≠ ∞ :=
  InformationTheory.klDiv_cond_ne_top hA (measure_ne_zero_of_measureReal_pos hQA) hkl

/-- **Conditional relative-entropy upper bound**: for probability measures `Q` and `P` with
`klDiv Q P ≠ ∞` and any measurable event `A` with `0 < Q.real A`,
`(klDiv (Q[|A]) P).toReal ≤ (klDiv Q P).toReal / Q.real A + 1 - Real.log (Q.real A)`. -/
theorem toReal_klDiv_cond_le {ℋ : Type*} [MeasurableSpace ℋ]
    {Q P : Measure ℋ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {A : Set ℋ} (hA : MeasurableSet A) (hQA : 0 < Q.real A) (hkl : klDiv Q P ≠ ∞) :
    (klDiv (Q[|A]) P).toReal ≤
      (klDiv Q P).toReal / Q.real A + 1 - Real.log (Q.real A) := by
  have h1 := InformationTheory.toReal_klDiv_cond_le (μ := P) hA
    (measure_ne_zero_of_measureReal_pos hQA) hkl
  have hPA_nn : 0 ≤ P.real A / Q.real A := div_nonneg measureReal_nonneg hQA.le
  rw [div_eq_inv_mul]
  linarith

/-- **Half-mass conditional relative-entropy bound**: if `1 / 2 ≤ Q.real A` for a measurable event
`A` and `klDiv Q P ≠ ∞`, then
`(klDiv (Q[|A]) P).toReal ≤ 2 * (klDiv Q P).toReal + 1 + Real.log 2`. -/
theorem toReal_klDiv_cond_le_of_one_half_le {ℋ : Type*} [MeasurableSpace ℋ]
    {Q P : Measure ℋ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {A : Set ℋ} (hA : MeasurableSet A) (hQA : 1 / 2 ≤ Q.real A) (hkl : klDiv Q P ≠ ∞) :
    (klDiv (Q[|A]) P).toReal ≤ 2 * (klDiv Q P).toReal + 1 + Real.log 2 := by
  have hQA_pos : 0 < Q.real A := by linarith
  have hbase := toReal_klDiv_cond_le hA hQA_pos hkl
  have hkl_nn : 0 ≤ (klDiv Q P).toReal := ENNReal.toReal_nonneg
  have hdiv : (klDiv Q P).toReal / Q.real A ≤ 2 * (klDiv Q P).toReal := by
    rw [div_le_iff₀ hQA_pos]
    nlinarith
  have hlog : -Real.log (Q.real A) ≤ Real.log 2 := by
    have hlog_ge : Real.log (1 / 2 : ℝ) ≤ Real.log (Q.real A) :=
      Real.log_le_log (by norm_num) hQA
    rw [one_div, Real.log_inv] at hlog_ge
    linarith
  linarith

end ConditionalKL

/-! ### 2. Independent Heterogeneous-Sample Hoeffding–McAllester PAC-Bayes Bounds -/

section IndepHoeffding

/-- Sample-averaged population expectation `(n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, g z ∂(𝒟 i)` of an
observable `g : α → ℝ` across a finite family of sample distributions `𝒟 : Fin n → Measure α`. -/
def indepPopExpectation {α : Type*} [MeasurableSpace α] {n : ℕ}
    (𝒟 : Fin n → Measure α) (g : α → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, g z ∂(𝒟 i)

theorem indepPopExpectation_def {α : Type*} [MeasurableSpace α] {n : ℕ}
    (𝒟 : Fin n → Measure α) :
    indepPopExpectation 𝒟 = fun g : α → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, g z ∂(𝒟 i) := by
  rfl

@[simp, grind =]
theorem indepPopExpectation_apply {α : Type*} [MeasurableSpace α] {n : ℕ}
    (𝒟 : Fin n → Measure α) (g : α → ℝ) :
    indepPopExpectation 𝒟 g = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, g z ∂(𝒟 i) := by
  rfl

theorem indepPopExpectation_zero {α : Type*} [MeasurableSpace α] {n : ℕ}
    (𝒟 : Fin n → Measure α) :
    indepPopExpectation 𝒟 (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [indepPopExpectation_apply]

theorem indepPopExpectation_const_measure {α : Type*} [MeasurableSpace α] {n : ℕ} (hn : 0 < n)
    (P_X : Measure α) (g : α → ℝ) :
    indepPopExpectation (fun _ : Fin n ↦ P_X) g = ∫ z, g z ∂P_X := by
  rw [indepPopExpectation_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

theorem indepPopExpectation_mono {α : Type*} [MeasurableSpace α] {n : ℕ}
    (𝒟 : Fin n → Measure α) {f g : α → ℝ}
    (hf : ∀ i, Integrable f (𝒟 i)) (hg : ∀ i, Integrable g (𝒟 i))
    (hfg : ∀ z, f z ≤ g z) :
    indepPopExpectation 𝒟 f ≤ indepPopExpectation 𝒟 g := by
  rw [indepPopExpectation_apply, indepPopExpectation_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact integral_mono (hf i) (hg i) hfg

private lemma abs_sub_le_of_mem_Icc {x y a b : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |x - y| ≤ b - a :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma empiricalExpectation_mem_Icc {α : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → α) {f : α → ℝ} {a b : ℝ} (hf : ∀ z, f z ∈ Set.Icc a b) :
    empiricalExpectation x f ∈ Set.Icc a b := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_inv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [empiricalExpectation_def, Fintype.card_fin]
  constructor
  · have hsum : (n : ℝ) * a ≤ ∑ i : Fin n, f (x i) := by
      calc (n : ℝ) * a = ∑ _ : Fin n, a := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, f (x i) := Finset.sum_le_sum fun i _ ↦ (hf (x i)).1
    calc a = (n : ℝ)⁻¹ * ((n : ℝ) * a) := (inv_mul_cancel_left₀ hn_ne a).symm
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := mul_le_mul_of_nonneg_left hsum hn_inv_nn
  · have hsum : ∑ i : Fin n, f (x i) ≤ (n : ℝ) * b := by
      calc ∑ i : Fin n, f (x i) ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ ↦ (hf (x i)).2
        _ = (n : ℝ) * b := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * b) :=
          mul_le_mul_of_nonneg_left hsum hn_inv_nn
      _ = b := inv_mul_cancel_left₀ hn_ne b

private lemma integral_mem_Icc_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf_meas : Measurable f) {a b : ℝ} (hf_bdd : ∀ z, f z ∈ Set.Icc a b) :
    ∫ z, f z ∂μ ∈ Set.Icc a b := by
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max |a| |b|)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le_max_abs_abs (hf_bdd z).1 (hf_bdd z).2)
  constructor
  · calc a = ∫ _ : α, a ∂μ := by simp
      _ ≤ ∫ z, f z ∂μ := integral_mono (integrable_const a) hf_int fun z ↦ (hf_bdd z).1
  · calc ∫ z, f z ∂μ ≤ ∫ _ : α, b ∂μ :=
          integral_mono hf_int (integrable_const b) fun z ↦ (hf_bdd z).2
      _ = b := by simp

private lemma indepPopExpectation_mem_Icc {α : Type*} [MeasurableSpace α] {n : ℕ} (hn : 0 < n)
    (𝒟 : Fin n → Measure α) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : α → ℝ} (hf_meas : Measurable f) {a b : ℝ} (hf_bdd : ∀ z, f z ∈ Set.Icc a b) :
    indepPopExpectation 𝒟 f ∈ Set.Icc a b := by
  have hmem : ∀ i : Fin n, ∫ z, f z ∂(𝒟 i) ∈ Set.Icc a b := fun i ↦
    integral_mem_Icc_of_prob (𝒟 i) hf_meas hf_bdd
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_inv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [indepPopExpectation_apply]
  constructor
  · have hsum : (n : ℝ) * a ≤ ∑ i : Fin n, ∫ z, f z ∂(𝒟 i) := by
      calc (n : ℝ) * a = ∑ _ : Fin n, a := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, ∫ z, f z ∂(𝒟 i) := Finset.sum_le_sum fun i _ ↦ (hmem i).1
    calc a = (n : ℝ)⁻¹ * ((n : ℝ) * a) := (inv_mul_cancel_left₀ hn_ne a).symm
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, f z ∂(𝒟 i) :=
        mul_le_mul_of_nonneg_left hsum hn_inv_nn
  · have hsum : ∑ i : Fin n, ∫ z, f z ∂(𝒟 i) ≤ (n : ℝ) * b := by
      calc ∑ i : Fin n, ∫ z, f z ∂(𝒟 i) ≤ ∑ _ : Fin n, b :=
            Finset.sum_le_sum fun i _ ↦ (hmem i).2
        _ = (n : ℝ) * b := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, f z ∂(𝒟 i) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * b) :=
          mul_le_mul_of_nonneg_left hsum hn_inv_nn
      _ = b := inv_mul_cancel_left₀ hn_ne b

private lemma measurable_indepPopExpectation_kernel {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α] {n : ℕ}
    (𝒟 : Fin n → Measure α) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L)) :
    Measurable (fun h ↦ indepPopExpectation 𝒟 (L h)) := by
  simp_rw [indepPopExpectation_apply]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (StronglyMeasurable.integral_prod_right (ν := 𝒟 i) hL.stronglyMeasurable).measurable)

private lemma measurable_empiricalExpectation_kernel {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α]
    {n : ℕ} {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L)) (x : Fin n → α) :
    Measurable (fun h ↦ empiricalExpectation x (L h)) := by
  simp_rw [empiricalExpectation_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hL.comp (measurable_id.prodMk measurable_const))

private lemma measurable_uncurry_indepPop_sub_empirical {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α] {n : ℕ}
    (𝒟 : Fin n → Measure α) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L)) :
    Measurable (Function.uncurry fun (h : ℋ) (x : Fin n → α) ↦
      indepPopExpectation 𝒟 (L h) - empiricalExpectation x (L h)) := by
  refine (measurable_indepPopExpectation_kernel 𝒟 hL).comp measurable_fst |>.sub ?_
  simp_rw [empiricalExpectation_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hL.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

private lemma integral_indepPop_sub_empirical_eq {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α] {n : ℕ} (hn : 0 < n)
    (𝒟 : Fin n → Measure α) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    {a b : ℝ} (hL_bdd : ∀ h z, L h z ∈ Set.Icc a b)
    (Q : Measure ℋ) [IsProbabilityMeasure Q] (x : Fin n → α) :
    ∫ h, (indepPopExpectation 𝒟 (L h) - empiricalExpectation x (L h)) ∂Q =
      (∫ h, indepPopExpectation 𝒟 (L h) ∂Q) - ∫ h, empiricalExpectation x (L h) ∂Q := by
  have hpop_mem : ∀ h, indepPopExpectation 𝒟 (L h) ∈ Set.Icc a b := fun h ↦
    indepPopExpectation_mem_Icc hn 𝒟 (hL.comp (measurable_const.prodMk measurable_id)) (hL_bdd h)
  have hemp_mem : ∀ h, empiricalExpectation x (L h) ∈ Set.Icc a b := fun h ↦
    empiricalExpectation_mem_Icc hn x (hL_bdd h)
  have hpop_int : Integrable (fun h ↦ indepPopExpectation 𝒟 (L h)) Q :=
    Integrable.of_bound (measurable_indepPopExpectation_kernel 𝒟 hL).aestronglyMeasurable
      (max |a| |b|) (Filter.Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hpop_mem h).1 (hpop_mem h).2)
  have hemp_int : Integrable (fun h ↦ empiricalExpectation x (L h)) Q :=
    Integrable.of_bound (measurable_empiricalExpectation_kernel hL x).aestronglyMeasurable
      (max |a| |b|) (Filter.Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hemp_mem h).1 (hemp_mem h).2)
  exact integral_sub hpop_int hemp_int

private lemma integral_exp_indepPop_sub_empirical_le {α : Type*} [MeasurableSpace α]
    {n : ℕ} (hn : 0 < n) (𝒟 : Fin n → Measure α) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : α → ℝ} (hf_meas : Measurable f) {a b : ℝ} (hf_bdd : ∀ z, f z ∈ Set.Icc a b)
    (v : ℝ) :
    ∫ x : Fin n → α,
      Real.exp (v * (indepPopExpectation 𝒟 f - empiricalExpectation x f))
      ∂(Measure.pi 𝒟) ≤ Real.exp (v ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ))) := by
  let Pn : Measure (Fin n → α) := Measure.pi 𝒟
  let m : Fin n → ℝ := fun i ↦ ∫ y, f y ∂(𝒟 i)
  let Y : Fin n → (Fin n → α) → ℝ := fun i x ↦ m i - f (x i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    measurable_const.sub (hf_meas.comp (measurable_pi_apply i))
  have hindep : iIndepFun Y Pn :=
    (iIndepFun_pi (μ := 𝒟) (fun _ ↦ aemeasurable_id)).comp
      (fun i z ↦ m i - f z) (fun i ↦ measurable_const.sub hf_meas)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfun_eq : (fun x : Fin n → α ↦
      Real.exp (v * (indepPopExpectation 𝒟 f - empiricalExpectation x f))) =
      fun x ↦ Real.exp ((v / (n : ℝ)) * (∑ i : Fin n, Y i) x) := by
    ext x
    rw [Finset.sum_apply]
    congr 1
    simp only [Y, m, indepPopExpectation_apply, empiricalExpectation_def, Fintype.card_fin,
      Finset.sum_sub_distrib]
    field_simp
  rw [hfun_eq]
  change mgf (∑ i : Fin n, Y i) Pn (v / (n : ℝ)) ≤
    Real.exp (v ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ)))
  rw [iIndepFun.mgf_sum hindep hY_meas Finset.univ]
  have hid : ∀ i : Fin n, IdentDistrib (Y i) (fun z ↦ m i - f z) Pn (𝒟 i) := fun i ↦
    ⟨(hY_meas i).aemeasurable, (measurable_const.sub hf_meas).aemeasurable, by
      refine (Measure.map_map (measurable_const.sub hf_meas) (measurable_pi_apply i)).symm.trans ?_
      rw [(measurePreserving_eval 𝒟 i).map_eq]
      rfl⟩
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      mgf (Y i) Pn (v / (n : ℝ)) ≤ Real.exp ((v / (n : ℝ)) ^ 2 * (b - a) ^ 2 / 8) := by
    intro i _
    rw [mgf_congr_of_identDistrib (Y i) (fun z ↦ m i - f z) (hid i)]
    change ∫ z, Real.exp ((v / (n : ℝ)) * (m i - f z)) ∂(𝒟 i) ≤
      Real.exp ((v / (n : ℝ)) ^ 2 * (b - a) ^ 2 / 8)
    have heq : (fun z ↦ Real.exp ((v / (n : ℝ)) * (m i - f z))) =
        fun z ↦ Real.exp ((v / (n : ℝ)) * m i) * Real.exp ((-v / (n : ℝ)) * f z) := by
      ext z; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul]
    have hhoef := InformationTheory.integral_exp_mul_le_of_mem_Icc (P := 𝒟 i)
      hf_meas.aemeasurable (Filter.Eventually.of_forall hf_bdd) (-v / (n : ℝ))
    calc Real.exp ((v / (n : ℝ)) * m i) * ∫ z, Real.exp ((-v / (n : ℝ)) * f z) ∂(𝒟 i)
        ≤ Real.exp ((v / (n : ℝ)) * m i) *
            Real.exp ((-v / (n : ℝ)) * m i + (-v / (n : ℝ)) ^ 2 * (b - a) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hhoef (Real.exp_pos _).le
      _ = Real.exp ((v / (n : ℝ)) ^ 2 * (b - a) ^ 2 / 8) := by
          rw [← Real.exp_add]; congr 1; ring
  calc ∏ i : Fin n, mgf (Y i) Pn (v / (n : ℝ))
      ≤ ∏ _ : Fin n, Real.exp ((v / (n : ℝ)) ^ 2 * (b - a) ^ 2 / 8) := by
        gcongr with i hi
        · exact fun _ _ ↦ mgf_nonneg
        · exact hterm i hi
    _ = Real.exp ((n : ℝ) * ((v / (n : ℝ)) ^ 2 * (b - a) ^ 2 / 8)) := by
        rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
    _ = Real.exp (v ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ))) := by
        congr 1; field_simp

/-- **Fixed-temperature Hoeffding–McAllester PAC-Bayes inequality for independent heterogeneous
samples**: for any finite family of sample probability measures `𝒟 : Fin n → Measure α` (`0 < n`),
bounded jointly measurable loss `L : ℋ → α → ℝ` taking values in `[a, b]`, inverse temperature
`lam > 0`, and confidence `δ > 0`, with `Measure.pi 𝒟`-probability at least `1 - δ` over
`x : Fin n → α`, simultaneously for every probability measure `Q` on `ℋ` with `klDiv Q P ≠ ∞`,
`|∫ h, indepPopExpectation 𝒟 (L h) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
  ((klDiv Q P).toReal + Real.log (2 / δ)) / lam + lam * (b - a) ^ 2 / (8 * n)`. -/
theorem pacBayes_hoeffding_indep_fixed_temp
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (𝒟 : Fin n → Measure α) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    {a b : ℝ} (hL_bdd : ∀ h z, L h z ∈ Set.Icc a b)
    {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi 𝒟).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        |∫ h, indepPopExpectation 𝒟 (L h) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
          ((klDiv Q P).toReal + Real.log (2 / δ)) / lam + lam * (b - a) ^ 2 / (8 * (n : ℝ)) := by
  let Pn : Measure (Fin n → α) := Measure.pi 𝒟
  let Δ : ℋ → (Fin n → α) → ℝ := fun h x ↦
    indepPopExpectation 𝒟 (L h) - empiricalExpectation x (L h)
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    measurable_uncurry_indepPop_sub_empirical 𝒟 hL
  have hL_h_meas : ∀ h, Measurable (L h) := fun h ↦
    hL.comp (measurable_const.prodMk measurable_id)
  have hΔ_bdd : ∀ h x, |Δ h x| ≤ b - a := fun h x ↦
    abs_sub_le_of_mem_Icc (indepPopExpectation_mem_Icc hn 𝒟 (hL_h_meas h) (hL_bdd h))
      (empiricalExpectation_mem_Icc hn x (hL_bdd h))
  let psi : ℝ := lam ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ))
  have hpsi_pos : ∀ h, ∫ x, Real.exp (lam * Δ h x) ∂Pn ≤ Real.exp psi := fun h ↦
    integral_exp_indepPop_sub_empirical_le hn 𝒟 (hL_h_meas h) (hL_bdd h) lam
  have hpsi_neg : ∀ h, ∫ x, Real.exp (-lam * Δ h x) ∂Pn ≤ Real.exp psi := fun h ↦ by
    refine (integral_exp_indepPop_sub_empirical_le hn 𝒟 (hL_h_meas h) (hL_bdd h) (-lam)).trans_eq
      ?_
    dsimp [psi]; ring_nf
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_master_abs_exponential P hΔ_meas hΔ_bdd hlam hpsi_pos hpsi_neg hδ0
  refine ⟨E, hE_meas, hE_prob, fun x hx Q _ hkl ↦ ?_⟩
  have hbd := hE_bd x hx Q hkl
  dsimp [Δ, psi] at hbd
  rw [integral_indepPop_sub_empirical_eq hn 𝒟 hL hL_bdd Q x] at hbd
  refine hbd.trans_eq ?_
  field_simp [hlam.ne']; ring

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {δ : ℝ} (hcompl : μ.real sᶜ ≤ δ) : 1 - δ ≤ μ.real s := by
  have h : μ.real sᶜ = 1 - μ.real s := by rw [measureReal_compl hs, probReal_univ]
  linarith

private lemma one_lt_log_four_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 < Real.log (4 / δ) := by
  have hexp1 : Real.exp 1 ≤ 3 := by
    have hq := Real.exp_le_one_add_add_sq_div_of_le (le_refl (1 : ℝ)) zero_le_one
      (by norm_num : (1 : ℝ) < 3)
    linarith
  have hlt : Real.exp 1 < 4 / δ := by
    have h4 : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hlt

private lemma nat_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; linarith

private lemma exists_dyadic_index_and_log_le {K δ : ℝ} (hK : 0 ≤ K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let L₀ := Real.log (4 / δ)
    let A := K + L₀
    let r := Real.sqrt (A / L₀)
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ r ∧ r ≤ (2 : ℝ) ^ (k + 1) ∧
      K + Real.log (2 / (δ / 2 ^ (k + 1))) ≤ 2 * A := by
  classical
  intro L₀ A r
  have hL₀_gt : 1 < L₀ := one_lt_log_four_div hδ0 hδ1
  have hL₀_pos : 0 < L₀ := zero_lt_one.trans hL₀_gt
  have hL₀_le_A : L₀ ≤ A := le_add_of_nonneg_left hK
  have hA_gt : 1 < A := hL₀_gt.trans_le hL₀_le_A
  have hA_pos : 0 < A := zero_lt_one.trans hA_gt
  have hr_ge : 1 ≤ r := by
    dsimp [r]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hL₀_pos).mpr hL₀_le_A)
  have hr_sq : r ^ 2 = A / L₀ := Real.sq_sqrt (div_nonneg hA_pos.le hL₀_pos.le)
  have hex : ∃ m : ℕ, r < (2 : ℝ) ^ m := pow_unbounded_of_one_lt r one_lt_two
  let m₀ := Nat.find hex
  have hm₀_gt : r < (2 : ℝ) ^ m₀ := Nat.find_spec hex
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm₀_gt; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
  have hk_lt : k < m₀ := by omega
  have hk_le : (2 : ℝ) ^ k ≤ r := le_of_not_gt (Nat.find_min hex hk_lt)
  have hk_ge : r ≤ (2 : ℝ) ^ (k + 1) := by rw [hk] at hm₀_gt; exact le_of_lt hm₀_gt
  refine ⟨k, hk_le, hk_ge, ?_⟩
  have hk_le_A : (k : ℝ) ≤ A := by
    have hk1 : (k : ℝ) ≤ r := (nat_le_two_pow k).trans hk_le
    have hk2 : r ≤ r ^ 2 := by nlinarith
    have hk3 : A / L₀ ≤ A := div_le_self hA_pos.le hL₀_gt.le
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) hexp1
  have h2div : 2 / (δ / 2 ^ (k + 1)) = (2 : ℝ) ^ k * (4 / δ) := by
    simp only [div_eq_mul_inv, pow_succ, mul_inv, inv_inv]; ring
  rw [h2div, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hkmul : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  dsimp [A, L₀]
  linarith

private lemma exists_iInter_measureReal_ge_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (E : ℕ → Set Ω) (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_prob : ∀ k, 1 - δ / 2 ^ (k + 1) ≤ μ.real (E k)) :
    MeasurableSet (⋂ k, E k) ∧ 1 - δ ≤ μ.real (⋂ k, E k) := by
  refine ⟨MeasurableSet.iInter hE_meas,
    one_sub_le_measureReal_of_compl_le (MeasurableSet.iInter hE_meas) ?_⟩
  have hk_compl : ∀ k, μ.real (E k)ᶜ ≤ δ / 2 ^ (k + 1) := fun k ↦ by
    rw [measureReal_compl (hE_meas k), probReal_univ]
    linarith [hE_prob k]
  have hterm_nn : ∀ k : ℕ, 0 ≤ δ / 2 ^ (k + 1) := fun k ↦ by positivity
  have hterm_eq : (fun k : ℕ ↦ δ / 2 ^ (k + 1)) = fun k : ℕ ↦ (δ / 2) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [one_div_pow, pow_succ]; ring
  have hsumm : Summable (fun k : ℕ ↦ δ / 2 ^ (k + 1)) := by
    rw [hterm_eq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_eq : ∑' k : ℕ, δ / 2 ^ (k + 1) = δ := by
    rw [hterm_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hμ_compl : μ (⋂ k, E k)ᶜ ≤ ENNReal.ofReal δ := by
    rw [Set.compl_iInter]
    calc μ (⋃ k, (E k)ᶜ) ≤ ∑' k, μ (E k)ᶜ := measure_iUnion_le _
      _ = ∑' k, ENNReal.ofReal (μ.real (E k)ᶜ) := by
          refine tsum_congr fun k ↦ ?_
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ ≤ ∑' k, ENNReal.ofReal (δ / 2 ^ (k + 1)) :=
          tsum_le_tsum (fun k ↦ ENNReal.ofReal_le_ofReal (hk_compl k))
      _ = ENNReal.ofReal (∑' k, δ / 2 ^ (k + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm).symm
      _ = ENNReal.ofReal δ := by rw [htsum_eq]
  exact ENNReal.toReal_le_of_le_ofReal hδ0 hμ_compl

/-- **Universal-constant square-root Hoeffding–McAllester PAC-Bayes inequality for independent
heterogeneous samples**: for `0 < n`, sample distributions `𝒟 : Fin n → Measure α`, bounded jointly
measurable loss `L : ℋ → α → ℝ` taking values in `[a, b]`, and `δ ∈ (0, 1]`, with
`Measure.pi 𝒟`-probability at least `1 - δ`, simultaneously for every probability measure `Q` on
`ℋ` with `klDiv Q P ≠ ∞`,
`|∫ h, indepPopExpectation 𝒟 (L h) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
  2 * (b - a) * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / δ)) / (2 * n))`. -/
theorem pacBayes_hoeffding_indep_sqrt
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (𝒟 : Fin n → Measure α) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    {a b : ℝ} (hL_bdd : ∀ h z, L h z ∈ Set.Icc a b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi 𝒟).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        |∫ h, indepPopExpectation 𝒟 (L h) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
          2 * (b - a) * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / δ)) / (2 * (n : ℝ))) := by
  obtain ⟨h₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  obtain ⟨z₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (𝒟 ⟨0, hn⟩)
  have hab : a ≤ b := (hL_bdd h₀ z₀).1.trans (hL_bdd h₀ z₀).2
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨E, hE_meas, hE_prob, _⟩ :=
      pacBayes_hoeffding_indep_fixed_temp P hn 𝒟 hL hL_bdd zero_lt_one hδ0
    refine ⟨E, hE_meas, hE_prob, fun x _ Q _ _ ↦ ?_⟩
    have hL_eq : ∀ h z, L h z = a := fun h z ↦ le_antisymm (hL_bdd h z).2 (hL_bdd h z).1
    have hpop_eq : (fun h ↦ indepPopExpectation 𝒟 (L h)) = fun _ ↦ a := by
      ext h
      rw [indepPopExpectation_apply]
      simp_rw [hL_eq h, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
    have hemp_eq : (fun h ↦ empiricalExpectation x (L h)) = fun _ ↦ a := by
      ext h
      rw [empiricalExpectation_def, Fintype.card_fin]
      simp_rw [hL_eq h]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
    rw [hpop_eq, hemp_eq, sub_self, abs_zero, sub_self, mul_zero, zero_mul]
  · let D : ℝ := b - a
    have hD_pos : 0 < D := sub_pos.mpr hab_lt
    let L₀ : ℝ := Real.log (4 / δ)
    have hL₀_pos : 0 < L₀ := zero_lt_one.trans (one_lt_log_four_div hδ0 hδ1)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let lam₀ : ℝ := 4 * Real.sqrt (2 * (n : ℝ) * L₀) / D
    have hlam₀_pos : 0 < lam₀ := by positivity
    let lam : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * lam₀
    let δk : ℕ → ℝ := fun k ↦ δ / 2 ^ (k + 1)
    have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by positivity
    have hδk_pos : ∀ k, 0 < δk k := fun k ↦ by positivity
    choose E hE_meas hE_prob hE_bd using fun k : ℕ ↦
      pacBayes_hoeffding_indep_fixed_temp P hn 𝒟 hL hL_bdd (hlam_pos k) (hδk_pos k)
    obtain ⟨hE_int_meas, hE_int_prob⟩ :=
      exists_iInter_measureReal_ge_one_sub hδ0.le E hE_meas hE_prob
    refine ⟨⋂ k, E k, hE_int_meas, hE_int_prob, fun x hx Q _ hkl ↦ ?_⟩
    let K : ℝ := (klDiv Q P).toReal
    have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
    let A : ℝ := K + L₀
    have hA_pos : 0 < A := hL₀_pos.trans_le (le_add_of_nonneg_left hK_nn)
    let r : ℝ := Real.sqrt (A / L₀)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hA_pos hL₀_pos)
    obtain ⟨k, hk_le, hk_ge, hlog_bd⟩ := exists_dyadic_index_and_log_le hK_nn hδ0 hδ1
    have hrlam₀ : r * lam₀ = 4 * Real.sqrt (2 * (n : ℝ) * A) / D := by
      dsimp [lam₀, r]
      have hsqrt_eq : Real.sqrt (A / L₀) * Real.sqrt (2 * (n : ℝ) * L₀) =
          Real.sqrt (2 * (n : ℝ) * A) := by
        rw [← Real.sqrt_mul (div_nonneg hA_pos.le hL₀_pos.le)]
        congr 1; field_simp
      calc Real.sqrt (A / L₀) * (4 * Real.sqrt (2 * (n : ℝ) * L₀) / D)
          = 4 * (Real.sqrt (A / L₀) * Real.sqrt (2 * (n : ℝ) * L₀)) / D := by ring
        _ = 4 * Real.sqrt (2 * (n : ℝ) * A) / D := by rw [hsqrt_eq]
    have hS_eq : D * Real.sqrt (A / (2 * (n : ℝ))) =
        D * Real.sqrt (2 * (n : ℝ) * A) / (2 * (n : ℝ)) := by
      have h1 : Real.sqrt (A / (2 * (n : ℝ))) = Real.sqrt (2 * (n : ℝ) * A) / (2 * (n : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
          ← Real.sqrt_div (by positivity)]
        congr 1; field_simp; rw [Real.sq_sqrt (by positivity)]
      rw [h1]; ring
    have hterm1 : (K + Real.log (2 / δk k)) / lam k ≤ D * Real.sqrt (A / (2 * (n : ℝ))) := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc (K + Real.log (2 / δk k)) / lam k
          ≤ (2 * A) / ((2 : ℝ) ^ k * lam₀) :=
            div_le_div_of_nonneg_right hlog_bd (hlam_pos k).le
        _ = (2 * A * r) / ((2 : ℝ) ^ k * r * lam₀) := by field_simp
        _ ≤ (2 * A * (2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k * r * lam₀) := by gcongr
        _ = (4 * A) / (r * lam₀) := by rw [pow_succ']; field_simp; norm_num
        _ = D * A / Real.sqrt (2 * (n : ℝ) * A) := by rw [hrlam₀]; field_simp
        _ = D * Real.sqrt (2 * (n : ℝ) * A) / (2 * (n : ℝ)) := by
            field_simp; rw [Real.sq_sqrt (by positivity)]
        _ = D * Real.sqrt (A / (2 * (n : ℝ))) := hS_eq.symm
    have hterm2 : lam k * D ^ 2 / (8 * (n : ℝ)) ≤ D * Real.sqrt (A / (2 * (n : ℝ))) := by
      calc lam k * D ^ 2 / (8 * (n : ℝ))
          = ((2 : ℝ) ^ k * lam₀) * D ^ 2 / (8 * (n : ℝ)) := rfl
        _ ≤ (r * lam₀) * D ^ 2 / (8 * (n : ℝ)) := by gcongr
        _ = (4 * Real.sqrt (2 * (n : ℝ) * A) / D) * D ^ 2 / (8 * (n : ℝ)) := by rw [hrlam₀]
        _ = D * Real.sqrt (2 * (n : ℝ) * A) / (2 * (n : ℝ)) := by field_simp; ring
        _ = D * Real.sqrt (A / (2 * (n : ℝ))) := hS_eq.symm
    have hbound_k := hE_bd k x (Set.mem_iInter.mp hx k) Q hkl
    change |∫ h, indepPopExpectation 𝒟 (L h) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
      (K + Real.log (2 / δk k)) / lam k + lam k * D ^ 2 / (8 * (n : ℝ)) at hbound_k
    linarith

end IndepHoeffding

/-! ### 3. Multi-Class Margin Loss and Score-Perturbation Stability -/

section MarginLoss

/-- Multi-class margin indicator loss at margin `γ : ℝ` for a score function `f : ℋ → X → Y → ℝ`,
hypothesis `h : ℋ`, and labeled example `z : X × Y`: equals `1` if some competing class `j ≠ z.2`
satisfies `f h z.1 z.2 ≤ f h z.1 j + γ`, and `0` otherwise. -/
def marginLoss {ℋ X Y : Type*} (γ : ℝ) (f : ℋ → X → Y → ℝ) (h : ℋ) (z : X × Y) : ℝ := by
  classical
  exact if ∃ j : Y, j ≠ z.2 ∧ f h z.1 z.2 ≤ f h z.1 j + γ then 1 else 0

theorem marginLoss_def {ℋ X Y : Type*} (γ : ℝ) (f : ℋ → X → Y → ℝ) :
    marginLoss γ f = fun h z ↦ by
      classical
      exact if ∃ j : Y, j ≠ z.2 ∧ f h z.1 z.2 ≤ f h z.1 j + γ then 1 else 0 := by
  rfl

@[simp, grind =]
theorem marginLoss_apply {ℋ X Y : Type*} (γ : ℝ) (f : ℋ → X → Y → ℝ) (h : ℋ) (z : X × Y) :
    marginLoss γ f h z = by
      classical
      exact if ∃ j : Y, j ≠ z.2 ∧ f h z.1 z.2 ≤ f h z.1 j + γ then 1 else 0 := by
  rfl

theorem marginLoss_eq_one_iff {ℋ X Y : Type*} (γ : ℝ) (f : ℋ → X → Y → ℝ)
    (h : ℋ) (z : X × Y) :
    marginLoss γ f h z = 1 ↔ ∃ j : Y, j ≠ z.2 ∧ f h z.1 z.2 ≤ f h z.1 j + γ := by
  classical
  rw [marginLoss_apply]
  split_ifs with hex
  · simp [hex]
  · simp [hex]

theorem marginLoss_eq_zero_iff {ℋ X Y : Type*} (γ : ℝ) (f : ℋ → X → Y → ℝ)
    (h : ℋ) (z : X × Y) :
    marginLoss γ f h z = 0 ↔ ∀ j : Y, j ≠ z.2 → f h z.1 j + γ < f h z.1 z.2 := by
  classical
  rw [marginLoss_apply]
  split_ifs with hex
  · constructor
    · intro h10; norm_num at h10
    · intro hall
      rcases hex with ⟨j, hj, hle⟩
      exact absurd (hall j hj) (not_lt.mpr hle)
  · push Not at hex
    simpa only [true_iff] using hex

/-- When the finite class set `Y` has at least two elements (`[Nontrivial Y]`), a margin violation
`marginLoss γ f h z = 1` is equivalent to `f h z.1 z.2 ≤ max_{j ≠ z.2} f h z.1 j + γ`. -/
theorem marginLoss_eq_one_iff_le_sup' {ℋ X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (γ : ℝ) (f : ℋ → X → Y → ℝ) (h : ℋ) (z : X × Y) :
    marginLoss γ f h z = 1 ↔
      f h z.1 z.2 ≤
        (Finset.univ.erase z.2).sup'
          (by
            obtain ⟨j, hj⟩ := exists_ne z.2
            exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩)
          (fun j ↦ f h z.1 j) + γ := by
  have hne : (Finset.univ.erase z.2).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne z.2
    exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
  rw [marginLoss_eq_one_iff]
  constructor
  · rintro ⟨j, hj, hle⟩
    have hj_mem : j ∈ Finset.univ.erase z.2 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hsup : f h z.1 j ≤ (Finset.univ.erase z.2).sup' hne (fun k ↦ f h z.1 k) :=
      Finset.le_sup' (fun k ↦ f h z.1 k) hj_mem
    linarith
  · intro hle
    obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ f h z.1 k)
    refine ⟨j, (Finset.mem_erase.mp hj_mem).1, ?_⟩
    linarith

/-- The multi-class margin loss takes values in `[0, 1]`. -/
theorem marginLoss_mem_Icc {ℋ X Y : Type*} (γ : ℝ) (f : ℋ → X → Y → ℝ)
    (h : ℋ) (z : X × Y) :
    marginLoss γ f h z ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [marginLoss_apply]
  split_ifs <;> simp

/-- Monotonicity of `marginLoss` in the margin threshold `γ`: larger margins penalize at least as
many examples. -/
theorem marginLoss_mono {ℋ X Y : Type*} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (f : ℋ → X → Y → ℝ) (h : ℋ) (z : X × Y) :
    marginLoss γ₁ f h z ≤ marginLoss γ₂ f h z := by
  classical
  rw [marginLoss_apply, marginLoss_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · rcases h1 with ⟨j, hj, hle⟩
    exact False.elim (h2 ⟨j, hj, by linarith⟩)
  · norm_num
  · exact le_rfl

/-- Joint measurability of `Function.uncurry (marginLoss γ f)` on `ℋ × (X × Y)` whenever the label
set `Y` is countable with measurable singletons and each class score `(h, x) ↦ f h x j` is jointly
measurable. -/
theorem measurable_uncurry_marginLoss {ℋ X Y : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]
    (γ : ℝ) {f : ℋ → X → Y → ℝ}
    (hf : ∀ j : Y, Measurable (fun p : ℋ × X ↦ f p.1 p.2 j)) :
    Measurable (Function.uncurry (marginLoss γ f)) := by
  classical
  let S : Set (ℋ × (X × Y)) :=
    ⋃ j : Y, ⋃ k : Y,
      ({p : ℋ × (X × Y) | p.2.2 = k} ∩ {p : ℋ × (X × Y) | j ≠ k}) ∩
        {p : ℋ × (X × Y) | f p.1 p.2.1 k ≤ f p.1 p.2.1 j + γ}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦ ?_
    have h1 : MeasurableSet {p : ℋ × (X × Y) | p.2.2 = k} :=
      (measurable_snd.comp measurable_snd) (measurableSet_singleton k)
    have h2 : MeasurableSet {p : ℋ × (X × Y) | j ≠ k} :=
      MeasurableSet.const (j ≠ k)
    have hfk : Measurable (fun p : ℋ × (X × Y) ↦ f p.1 p.2.1 k) :=
      (hf k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hfj : Measurable (fun p : ℋ × (X × Y) ↦ f p.1 p.2.1 j + γ) :=
      ((hf j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
        measurable_const
    exact (h1.inter h2).inter (measurableSet_le hfk hfj)
  have heq : Function.uncurry (marginLoss γ f) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨h, z⟩
    have hmem : (h, z) ∈ S ↔ ∃ j : Y, j ≠ z.2 ∧ f h z.1 z.2 ≤ f h z.1 j + γ := by
      simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, k, ⟨⟨rfl, hjk⟩, hle⟩⟩
        exact ⟨j, hjk, hle⟩
      · rintro ⟨j, hjk, hle⟩
        exact ⟨j, z.2, ⟨⟨rfl, hjk⟩, hle⟩⟩
    rw [Function.uncurry_apply_pair, marginLoss_apply]
    split_ifs with hex
    · exact (Set.indicator_of_mem (hmem.mpr hex) (fun _ ↦ (1 : ℝ))).symm
    · exact (Set.indicator_of_notMem (mt hmem.mp hex) (fun _ ↦ (1 : ℝ))).symm
  rw [heq]
  exact measurable_const.indicator hS_meas

/-- **Perturbation transfer from zero margin to half margin**: if all class scores of `h'` and `h`
at `z.1` differ by at most `γ / 4`, then `marginLoss 0 f h z ≤ marginLoss (γ / 2) f h' z`. -/
theorem marginLoss_zero_le_half_of_abs_sub_le {ℋ X Y : Type*}
    {γ : ℝ} {f : ℋ → X → Y → ℝ} {h h' : ℋ} {z : X × Y}
    (hpert : ∀ j : Y, |f h' z.1 j - f h z.1 j| ≤ γ / 4) :
    marginLoss 0 f h z ≤ marginLoss (γ / 2) f h' z := by
  classical
  rw [marginLoss_apply, marginLoss_apply]
  split_ifs with h0 hhalf
  · exact le_rfl
  · rcases h0 with ⟨j, hj, hle⟩
    have hy := (abs_le.mp (hpert z.2)).2
    have hj_bd := (abs_le.mp (hpert j)).1
    exact False.elim (hhalf ⟨j, hj, by linarith⟩)
  · norm_num
  · exact le_rfl

/-- **Perturbation transfer from half margin to full margin**: if all class scores of `h'` and `h`
at `z.1` differ by at most `γ / 4`, then `marginLoss (γ / 2) f h' z ≤ marginLoss γ f h z`. -/
theorem marginLoss_half_le_of_abs_sub_le {ℋ X Y : Type*}
    {γ : ℝ} {f : ℋ → X → Y → ℝ} {h h' : ℋ} {z : X × Y}
    (hpert : ∀ j : Y, |f h' z.1 j - f h z.1 j| ≤ γ / 4) :
    marginLoss (γ / 2) f h' z ≤ marginLoss γ f h z := by
  classical
  rw [marginLoss_apply, marginLoss_apply]
  split_ifs with hhalf hfull
  · exact le_rfl
  · rcases hhalf with ⟨j, hj, hle⟩
    have hy := (abs_le.mp (hpert z.2)).1
    have hj_bd := (abs_le.mp (hpert j)).2
    exact False.elim (hfull ⟨j, hj, by linarith⟩)
  · norm_num
  · exact le_rfl

end MarginLoss

/-! ### 4. PAC-Bayes Perturbed Margin Bound and Margin Derandomization -/

section MarginDerandomization

private lemma log_two_le_three_quarters : Real.log 2 ≤ 3 / 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp (3 / 4) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)
    norm_num at hq
    linarith
  rw [← Real.log_exp (3 / 4)]
  exact Real.log_le_log (by norm_num) h1

private lemma log_twelve_ge_two : (2 : ℝ) ≤ Real.log 12 := by
  have hexp1 : Real.exp 1 ≤ 3 := by
    have hq := Real.exp_le_one_add_add_sq_div_of_le (le_refl (1 : ℝ)) zero_le_one
      (by norm_num : (1 : ℝ) < 3)
    linarith
  have hexp2 : Real.exp 2 ≤ 12 := by
    have heq : (2 : ℝ) = 1 + 1 := by norm_num
    rw [heq, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  rw [← Real.log_exp 2]
  exact Real.log_le_log (Real.exp_pos 2) hexp2

private lemma derandomization_sqrt_const_le {K D δ : ℝ}
    (hK : 0 ≤ K) (hD : 2 ≤ D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * Real.sqrt (((2 * K + 1 + Real.log 2) + Real.log (4 / δ)) / (2 * D)) ≤
      4 * Real.sqrt ((K + Real.log (6 * D / δ)) / (D - 1)) := by
  have hD_pos : 0 < D := by linarith
  have hDm1_pos : 0 < D - 1 := by linarith
  have hlog2 : Real.log 2 ≤ 3 / 4 := log_two_le_three_quarters
  have hlog12 : (2 : ℝ) ≤ Real.log 12 := log_twelve_ge_two
  have hlog_inv_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog4 : Real.log (4 / δ) = 2 * Real.log 2 + Real.log (1 / δ) := by
    have heq : (4 : ℝ) / δ = (2 : ℝ) ^ 2 * (1 / δ) := by ring
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  have h6D : 12 / δ ≤ 6 * D / δ := by
    refine div_le_div_of_nonneg_right ?_ hδ0.le
    linarith
  have hlog6D : 2 + Real.log (1 / δ) ≤ Real.log (6 * D / δ) := by
    have h12 : Real.log (12 / δ) = Real.log 12 + Real.log (1 / δ) := by
      have heq : (12 : ℝ) / δ = 12 * (1 / δ) := by ring
      rw [heq, Real.log_mul (by norm_num) (by positivity)]
    have hle : Real.log (12 / δ) ≤ Real.log (6 * D / δ) :=
      Real.log_le_log (by positivity) h6D
    linarith
  have hnum_le : 2 * ((2 * K + 1 + Real.log 2) + Real.log (4 / δ)) ≤
      16 * (K + Real.log (6 * D / δ)) := by
    rw [hlog4]
    linarith
  have hlhs_eq : 2 * Real.sqrt (((2 * K + 1 + Real.log 2) + Real.log (4 / δ)) / (2 * D)) =
      Real.sqrt (2 * ((2 * K + 1 + Real.log 2) + Real.log (4 / δ)) / D) := by
    calc 2 * Real.sqrt (((2 * K + 1 + Real.log 2) + Real.log (4 / δ)) / (2 * D))
        = Real.sqrt (2 ^ 2) *
            Real.sqrt (((2 * K + 1 + Real.log 2) + Real.log (4 / δ)) / (2 * D)) := by
              rw [Real.sqrt_sq zero_le_two]
      _ = Real.sqrt (2 ^ 2 * (((2 * K + 1 + Real.log 2) + Real.log (4 / δ)) / (2 * D))) :=
            (Real.sqrt_mul (sq_nonneg 2) _).symm
      _ = Real.sqrt (2 * ((2 * K + 1 + Real.log 2) + Real.log (4 / δ)) / D) := by
            congr 1; field_simp
  have hrhs_eq : 4 * Real.sqrt ((K + Real.log (6 * D / δ)) / (D - 1)) =
      Real.sqrt (16 * (K + Real.log (6 * D / δ)) / (D - 1)) := by
    have h4 : (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h4, ← Real.sqrt_mul (sq_nonneg 4)]
    congr 1; ring
  rw [hlhs_eq, hrhs_eq]
  refine Real.sqrt_le_sqrt ?_
  have hrhs_num_nn : 0 ≤ 16 * (K + Real.log (6 * D / δ)) := by linarith
  calc 2 * ((2 * K + 1 + Real.log 2) + Real.log (4 / δ)) / D
      ≤ 16 * (K + Real.log (6 * D / δ)) / D :=
        div_le_div_of_nonneg_right hnum_le hD_pos.le
    _ ≤ 16 * (K + Real.log (6 * D / δ)) / (D - 1) :=
        div_le_div_of_nonneg_left hrhs_num_nn hDm1_pos (by linarith)

private lemma perturbed_sqrt_const_le {K D δ : ℝ}
    (hK : 0 ≤ K) (hD : 2 ≤ D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * Real.sqrt ((K + Real.log (4 / δ)) / (2 * D)) ≤
      4 * Real.sqrt ((K + Real.log (6 * D / δ)) / (D - 1)) := by
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two).trans
    (derandomization_sqrt_const_le hK hD hδ0 hδ1)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  linarith

/-- **Randomized-predictor PAC-Bayes margin bound**: for `2 ≤ D`, independent sample distributions
`𝒟 : Fin D → Measure (X × Y)`, margin `γ ≥ 0`, and confidence `δ ∈ (0, 1]`, with
`Measure.pi 𝒟`-probability at least `1 - δ` over `S : Fin D → X × Y`, simultaneously for every
posterior `Q` with `klDiv Q P ≠ ∞`,
`∫ h, indepPopExpectation 𝒟 (marginLoss 0 f h) ∂Q ≤
  ∫ h, empiricalExpectation S (marginLoss γ f h) ∂Q +
    4 * Real.sqrt (((klDiv Q P).toReal + Real.log (6 * D / δ)) / (D - 1))`. -/
theorem pacBayes_perturbed_margin_bound
    {ℋ X Y : Type*} [MeasurableSpace ℋ] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {D : ℕ} (hD : 2 ≤ D) (𝒟 : Fin D → Measure (X × Y)) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : ℋ → X → Y → ℝ} (hf : ∀ j : Y, Measurable (fun p : ℋ × X ↦ f p.1 p.2 j))
    {γ : ℝ} (hγ : 0 ≤ γ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin D → X × Y), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi 𝒟).real E ∧
      ∀ S ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        ∫ h, indepPopExpectation 𝒟 (marginLoss 0 f h) ∂Q ≤
          ∫ h, empiricalExpectation S (marginLoss γ f h) ∂Q +
            4 * Real.sqrt (((klDiv Q P).toReal + Real.log (6 * (D : ℝ) / δ)) / ((D : ℝ) - 1)) := by
  have hD_pos : 0 < D := by omega
  have hL0_meas : Measurable (Function.uncurry (marginLoss 0 f)) :=
    measurable_uncurry_marginLoss 0 hf
  have hLγ_meas : Measurable (Function.uncurry (marginLoss γ f)) :=
    measurable_uncurry_marginLoss γ hf
  have hL0_bdd : ∀ h z, marginLoss 0 f h z ∈ Set.Icc (0 : ℝ) 1 := marginLoss_mem_Icc 0 f
  have hLγ_bdd : ∀ h z, marginLoss γ f h z ∈ Set.Icc (0 : ℝ) 1 := marginLoss_mem_Icc γ f
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_hoeffding_indep_sqrt P hD_pos 𝒟 hL0_meas hL0_bdd hδ0 hδ1
  refine ⟨E, hE_meas, hE_prob, fun S hS Q _ hkl ↦ ?_⟩
  have hconc := hE_bd S hS Q hkl
  rw [sub_zero, mul_one] at hconc
  have h1 : ∫ h, indepPopExpectation 𝒟 (marginLoss 0 f h) ∂Q ≤
      ∫ h, empiricalExpectation S (marginLoss 0 f h) ∂Q +
        2 * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / δ)) / (2 * (D : ℝ))) := by
    linarith [(abs_le.mp hconc).2]
  have hemp0_int : Integrable (fun h ↦ empiricalExpectation S (marginLoss 0 f h)) Q :=
    Integrable.of_bound (measurable_empiricalExpectation_kernel hL0_meas S).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun h ↦ by
        have hm := empiricalExpectation_mem_Icc hD_pos S (hL0_bdd h)
        rw [Real.norm_of_nonneg hm.1]; exact hm.2)
  have hempγ_int : Integrable (fun h ↦ empiricalExpectation S (marginLoss γ f h)) Q :=
    Integrable.of_bound (measurable_empiricalExpectation_kernel hLγ_meas S).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun h ↦ by
        have hm := empiricalExpectation_mem_Icc hD_pos S (hLγ_bdd h)
        rw [Real.norm_of_nonneg hm.1]; exact hm.2)
  have hemp_mono : ∫ h, empiricalExpectation S (marginLoss 0 f h) ∂Q ≤
      ∫ h, empiricalExpectation S (marginLoss γ f h) ∂Q :=
    integral_mono hemp0_int hempγ_int fun h ↦
      empiricalExpectation_mono fun i ↦ marginLoss_mono hγ f h (S i)
  have hD_real : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hconst := perturbed_sqrt_const_le (K := (klDiv Q P).toReal) ENNReal.toReal_nonneg
    hD_real hδ0 hδ1
  linarith

private lemma ae_all_fst_mem_of_pi {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {D : ℕ} (𝒟 : Fin D → Measure (X × Y)) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {X₀ : Set X} (hX₀_meas : MeasurableSet X₀)
    (hX₀_supp : ∀ i : Fin D, ∀ᵐ z ∂(𝒟 i), z.1 ∈ X₀) :
    MeasurableSet {S : Fin D → X × Y | ∀ i : Fin D, (S i).1 ∈ X₀} ∧
      (Measure.pi 𝒟).real {S : Fin D → X × Y | ∀ i : Fin D, (S i).1 ∈ X₀} = 1 := by
  let F : Set (Fin D → X × Y) := Set.univ.pi fun _ : Fin D ↦ X₀ ×ˢ (Set.univ : Set Y)
  have hF_eq : {S : Fin D → X × Y | ∀ i : Fin D, (S i).1 ∈ X₀} = F := by
    ext S; simp [F]
  rw [hF_eq]
  have hF_meas : MeasurableSet F :=
    MeasurableSet.univ_pi fun _ ↦ hX₀_meas.prod MeasurableSet.univ
  refine ⟨hF_meas, ?_⟩
  have hi_eq : ∀ i : Fin D, 𝒟 i (X₀ ×ˢ Set.univ) = 1 := fun i ↦ by
    have hmeas_prod : MeasurableSet (X₀ ×ˢ (Set.univ : Set Y)) :=
      hX₀_meas.prod MeasurableSet.univ
    have hcompl0 : 𝒟 i (X₀ ×ˢ (Set.univ : Set Y))ᶜ = 0 := by
      have hae_i := hX₀_supp i
      rw [ae_iff] at hae_i
      convert hae_i using 2
      ext z; simp
    have hadd := measure_add_measure_compl (μ := 𝒟 i) hmeas_prod
    rw [hcompl0, add_zero, measure_univ] at hadd
    exact hadd
  have hpi_eq : Measure.pi 𝒟 F = 1 := by
    rw [Measure.pi_pi]
    simp [hi_eq]
  simp [Measure.real, hpi_eq]

/-- **PAC-Bayes margin derandomization inequality (McAllester 2003; Neyshabur, Bhojanapalli, and
Srebro 2018)**: let `2 ≤ D`, let `𝒟 : Fin D → Measure (X × Y)` be independent sample distributions
supported on a measurable input domain `X₀ ⊆ X` (`∀ i, ∀ᵐ z ∂(𝒟 i), z.1 ∈ X₀`), let `P` be a prior
probability measure on `ℋ`, and let `γ : ℝ` and `δ ∈ (0, 1]`. Then there exists a measurable event
`E ⊆ (Fin D → X × Y)` with `(Measure.pi 𝒟).real E ≥ 1 - δ` (on which every sample satisfies
`∀ i, (S i).1 ∈ X₀`) such that simultaneously for every sample `S ∈ E`, every deterministic
predictor `w : ℋ`, every posterior probability measure `Q` on `ℋ` with `klDiv Q P ≠ ∞`, and every
measurable high-probability perturbation region `A ⊆ ℋ` satisfying `1 / 2 ≤ Q.real A` and
`∀ h ∈ A, ∀ x ∈ X₀, ∀ j : Y, |f h x j - f w x j| ≤ γ / 4`,
`indepPopExpectation 𝒟 (marginLoss 0 f w) ≤
  empiricalExpectation S (marginLoss γ f w) +
    4 * Real.sqrt (((klDiv Q P).toReal + Real.log (6 * D / δ)) / (D - 1))`. -/
theorem pacBayes_margin_derandomization
    {ℋ X Y : Type*} [MeasurableSpace ℋ] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {D : ℕ} (hD : 2 ≤ D) (𝒟 : Fin D → Measure (X × Y)) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {X₀ : Set X} (hX₀_meas : MeasurableSet X₀)
    (hX₀_supp : ∀ i : Fin D, ∀ᵐ z ∂(𝒟 i), z.1 ∈ X₀)
    {f : ℋ → X → Y → ℝ} (hf : ∀ j : Y, Measurable (fun p : ℋ × X ↦ f p.1 p.2 j))
    {γ : ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin D → X × Y), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi 𝒟).real E ∧
      (∀ S ∈ E, ∀ i : Fin D, (S i).1 ∈ X₀) ∧
      ∀ S ∈ E, ∀ (w : ℋ) (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        ∀ (A : Set ℋ), MeasurableSet A → 1 / 2 ≤ Q.real A →
          (∀ h ∈ A, ∀ x ∈ X₀, ∀ j : Y, |f h x j - f w x j| ≤ γ / 4) →
          indepPopExpectation 𝒟 (marginLoss 0 f w) ≤
            empiricalExpectation S (marginLoss γ f w) +
              4 * Real.sqrt
                (((klDiv Q P).toReal + Real.log (6 * (D : ℝ) / δ)) / ((D : ℝ) - 1)) := by
  have hD_pos : 0 < D := by omega
  have hLhalf_meas : Measurable (Function.uncurry (marginLoss (γ / 2) f)) :=
    measurable_uncurry_marginLoss (γ / 2) hf
  have hLhalf_bdd : ∀ h z, marginLoss (γ / 2) f h z ∈ Set.Icc (0 : ℝ) 1 :=
    marginLoss_mem_Icc (γ / 2) f
  obtain ⟨E₀, hE₀_meas, hE₀_prob, hE₀_bd⟩ :=
    pacBayes_hoeffding_indep_sqrt P hD_pos 𝒟 hLhalf_meas hLhalf_bdd hδ0 hδ1
  obtain ⟨hF_meas, hF_prob⟩ := ae_all_fst_mem_of_pi 𝒟 hX₀_meas hX₀_supp
  let F : Set (Fin D → X × Y) := {S | ∀ i : Fin D, (S i).1 ∈ X₀}
  refine ⟨E₀ ∩ F, hE₀_meas.inter hF_meas, ?_, fun S hS ↦ hS.2, ?_⟩
  · refine one_sub_le_measureReal_of_compl_le (hE₀_meas.inter hF_meas) ?_
    have hc0 : (Measure.pi 𝒟).real E₀ᶜ ≤ δ := by
      rw [measureReal_compl hE₀_meas, probReal_univ]; linarith
    have hcF : (Measure.pi 𝒟).real Fᶜ = 0 := by
      rw [measureReal_compl hF_meas, probReal_univ, hF_prob, sub_self]
    rw [Set.compl_inter]
    exact (measureReal_union_le E₀ᶜ Fᶜ).trans (by linarith)
  · rintro S ⟨hS₀, hSF⟩ w Q _ hkl A hA_meas hA_prob hA_pert
    have hQA_pos : 0 < Q.real A := by linarith
    have hQA_ne : Q A ≠ 0 := measure_ne_zero_of_measureReal_pos hQA_pos
    have hQcond_prob : IsProbabilityMeasure (Q[|A]) := cond_isProbabilityMeasure hQA_ne
    have hkl_cond : klDiv (Q[|A]) P ≠ ∞ := klDiv_cond_ne_top hA_meas hQA_pos hkl
    have hkl_cond_le : (klDiv (Q[|A]) P).toReal ≤ 2 * (klDiv Q P).toReal + 1 + Real.log 2 :=
      toReal_klDiv_cond_le_of_one_half_le hA_meas hA_prob hkl
    have hconc := @hE₀_bd S hS₀ (Q[|A]) hQcond_prob hkl_cond
    rw [sub_zero, mul_one] at hconc
    have hmid : ∫ h, indepPopExpectation 𝒟 (marginLoss (γ / 2) f h) ∂(Q[|A]) ≤
        ∫ h, empiricalExpectation S (marginLoss (γ / 2) f h) ∂(Q[|A]) +
          2 * Real.sqrt (((klDiv (Q[|A]) P).toReal + Real.log (4 / δ)) / (2 * (D : ℝ))) := by
      linarith [(abs_le.mp hconc).2]
    have hL0_w_meas : Measurable (marginLoss 0 f w) :=
      (measurable_uncurry_marginLoss 0 hf).comp (measurable_const.prodMk measurable_id)
    have hLhalf_h_meas : ∀ h : ℋ, Measurable (marginLoss (γ / 2) f h) := fun h ↦
      hLhalf_meas.comp (measurable_const.prodMk measurable_id)
    have hL0_w_int : ∀ i, Integrable (marginLoss 0 f w) (𝒟 i) := fun i ↦
      Integrable.of_bound hL0_w_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by
          have hm := marginLoss_mem_Icc 0 f w z
          rw [Real.norm_of_nonneg hm.1]; exact hm.2)
    have hLhalf_h_int : ∀ (h : ℋ) (i : Fin D), Integrable (marginLoss (γ / 2) f h) (𝒟 i) :=
      fun h i ↦ Integrable.of_bound (hLhalf_h_meas h).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by
          have hm := hLhalf_bdd h z
          rw [Real.norm_of_nonneg hm.1]; exact hm.2)
    have hpop_pt : ∀ h ∈ A,
        indepPopExpectation 𝒟 (marginLoss 0 f w) ≤
          indepPopExpectation 𝒟 (marginLoss (γ / 2) f h) := by
      intro h hhA
      rw [indepPopExpectation_apply, indepPopExpectation_apply]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg D))
      refine integral_mono_ae (hL0_w_int i) (hLhalf_h_int h i) ?_
      filter_upwards [hX₀_supp i] with z hz
      exact marginLoss_zero_le_half_of_abs_sub_le fun j ↦ hA_pert h hhA z.1 hz j
    have hemp_pt : ∀ h ∈ A,
        empiricalExpectation S (marginLoss (γ / 2) f h) ≤
          empiricalExpectation S (marginLoss γ f w) := by
      intro h hhA
      refine empiricalExpectation_mono fun i ↦ ?_
      exact marginLoss_half_le_of_abs_sub_le fun j ↦ hA_pert h hhA (S i).1 (hSF i) j
    have hpop_cond_int : Integrable (fun h ↦ indepPopExpectation 𝒟 (marginLoss (γ / 2) f h))
        (Q[|A]) :=
      Integrable.of_bound
        (measurable_indepPopExpectation_kernel 𝒟 hLhalf_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun h ↦ by
          have hm := indepPopExpectation_mem_Icc hD_pos 𝒟 (hLhalf_h_meas h) (hLhalf_bdd h)
          rw [Real.norm_of_nonneg hm.1]; exact hm.2)
    have hemp_cond_int : Integrable (fun h ↦ empiricalExpectation S (marginLoss (γ / 2) f h))
        (Q[|A]) :=
      Integrable.of_bound
        (measurable_empiricalExpectation_kernel hLhalf_meas S).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun h ↦ by
          have hm := empiricalExpectation_mem_Icc hD_pos S (hLhalf_bdd h)
          rw [Real.norm_of_nonneg hm.1]; exact hm.2)
    have hlhs_le : indepPopExpectation 𝒟 (marginLoss 0 f w) ≤
        ∫ h, indepPopExpectation 𝒟 (marginLoss (γ / 2) f h) ∂(Q[|A]) := by
      have hconst : indepPopExpectation 𝒟 (marginLoss 0 f w) =
          ∫ _ : ℋ, indepPopExpectation 𝒟 (marginLoss 0 f w) ∂(Q[|A]) := by
        rw [integral_const, @probReal_univ _ _ (Q[|A]) hQcond_prob, smul_eq_mul, one_mul]
      rw [hconst]
      exact integral_mono_ae (integrable_const _) hpop_cond_int
        (ae_cond_of_forall_mem hA_meas hpop_pt)
    have hrhs_le : ∫ h, empiricalExpectation S (marginLoss (γ / 2) f h) ∂(Q[|A]) ≤
        empiricalExpectation S (marginLoss γ f w) := by
      have hconst : empiricalExpectation S (marginLoss γ f w) =
          ∫ _ : ℋ, empiricalExpectation S (marginLoss γ f w) ∂(Q[|A]) := by
        rw [integral_const, @probReal_univ _ _ (Q[|A]) hQcond_prob, smul_eq_mul, one_mul]
      rw [hconst]
      exact integral_mono_ae hemp_cond_int (integrable_const _)
        (ae_cond_of_forall_mem hA_meas hemp_pt)
    have hsqrt_mono :
        2 * Real.sqrt (((klDiv (Q[|A]) P).toReal + Real.log (4 / δ)) / (2 * (D : ℝ))) ≤
          2 * Real.sqrt (((2 * (klDiv Q P).toReal + 1 + Real.log 2) + Real.log (4 / δ)) /
            (2 * (D : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hD_real : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have hconst_le := derandomization_sqrt_const_le (K := (klDiv Q P).toReal)
      ENNReal.toReal_nonneg hD_real hδ0 hδ1
    linarith

/-- **Finite-prior union-bound PAC-Bayes margin derandomization**: given `1 ≤ M` prior probability
measures `P : Fin M → Measure ℋ`, union-bounding `pacBayes_margin_derandomization` at confidence
`δ / M` yields a single measurable event `E` of `Measure.pi 𝒟`-probability at least `1 - δ`
holding simultaneously across all prior indices `k : Fin M`, all deterministic predictors `w : ℋ`,
and all posteriors `Q` with `klDiv Q (P k) ≠ ∞`, replacing `6 * D / δ` by `6 * M * D / δ`. -/
theorem pacBayes_margin_derandomization_family
    {ℋ X Y : Type*} [MeasurableSpace ℋ] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]
    {M : ℕ} (hM : 1 ≤ M) (P : Fin M → Measure ℋ) [∀ k, IsProbabilityMeasure (P k)]
    {D : ℕ} (hD : 2 ≤ D) (𝒟 : Fin D → Measure (X × Y)) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {X₀ : Set X} (hX₀_meas : MeasurableSet X₀)
    (hX₀_supp : ∀ i : Fin D, ∀ᵐ z ∂(𝒟 i), z.1 ∈ X₀)
    {f : ℋ → X → Y → ℝ} (hf : ∀ j : Y, Measurable (fun p : ℋ × X ↦ f p.1 p.2 j))
    {γ : ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin D → X × Y), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi 𝒟).real E ∧
      (∀ S ∈ E, ∀ i : Fin D, (S i).1 ∈ X₀) ∧
      ∀ S ∈ E, ∀ (k : Fin M) (w : ℋ) (Q : Measure ℋ) [IsProbabilityMeasure Q],
        klDiv Q (P k) ≠ ∞ →
        ∀ (A : Set ℋ), MeasurableSet A → 1 / 2 ≤ Q.real A →
          (∀ h ∈ A, ∀ x ∈ X₀, ∀ j : Y, |f h x j - f w x j| ≤ γ / 4) →
          indepPopExpectation 𝒟 (marginLoss 0 f w) ≤
            empiricalExpectation S (marginLoss γ f w) +
              4 * Real.sqrt
                (((klDiv Q (P k)).toReal + Real.log (6 * (M : ℝ) * (D : ℝ) / δ)) /
                  ((D : ℝ) - 1)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hδM_pos : 0 < δ / (M : ℝ) := div_pos hδ0 hM_pos
  have hδM_le1 : δ / (M : ℝ) ≤ 1 := (div_le_self hδ0.le hM_ge1).trans hδ1
  choose Ek hEk_meas hEk_prob hEk_supp hEk_bd using fun k : Fin M ↦
    pacBayes_margin_derandomization (P k) hD 𝒟 hX₀_meas hX₀_supp hf hδM_pos hδM_le1
  let E : Set (Fin D → X × Y) := ⋂ k : Fin M, Ek k
  have hE_meas : MeasurableSet E := MeasurableSet.iInter hEk_meas
  have hE_prob : 1 - δ ≤ (Measure.pi 𝒟).real E := by
    refine one_sub_le_measureReal_of_compl_le hE_meas ?_
    have hk_compl : ∀ k : Fin M, (Measure.pi 𝒟).real (Ek k)ᶜ ≤ δ / (M : ℝ) := fun k ↦ by
      rw [measureReal_compl (hEk_meas k), probReal_univ]
      linarith [hEk_prob k]
    have hcompl_eq : Eᶜ = ⋃ k ∈ (Finset.univ : Finset (Fin M)), (Ek k)ᶜ := by
      ext S; simp [E]
    rw [hcompl_eq]
    calc (Measure.pi 𝒟).real (⋃ k ∈ (Finset.univ : Finset (Fin M)), (Ek k)ᶜ)
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin M)), (Measure.pi 𝒟).real (Ek k)ᶜ :=
          measureReal_biUnion_finset_le Finset.univ fun k ↦ (Ek k)ᶜ
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin M)), (δ / (M : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hk_compl k
      _ = δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ δ hM_pos.ne']
  have hk0 : Fin M := ⟨0, by omega⟩
  refine ⟨E, hE_meas, hE_prob, fun S hS ↦ hEk_supp hk0 S (Set.mem_iInter.mp hS hk0), ?_⟩
  intro S hS k w Q _ hkl A hA_meas hA_prob hA_pert
  have hbd := hEk_bd k S (Set.mem_iInter.mp hS k) w Q hkl A hA_meas hA_prob hA_pert
  have hdiv_eq : 6 * (D : ℝ) / (δ / (M : ℝ)) = 6 * (M : ℝ) * (D : ℝ) / δ := by
    field_simp
  rwa [hdiv_eq] at hbd

end MarginDerandomization

/-! ### 5. Conditional KL Sharpness and Multi-Class Non-Vacuity Witness -/

section SharpnessAndWitness

private lemma isProbabilityMeasure_twoPoint_bool {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure (p • Measure.dirac true + q • Measure.dirac false) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, hpq, ENNReal.coe_one]

/-- **Exact conditional relative-entropy attainment on two-point Bernoulli laws**: when `P = Q` is
the Bernoulli measure `p • dirac true + (1 - p) • dirac false` with `p ∈ (0, 1]`, conditioning on
`A = {true}` yields `(klDiv (Q[|{true}]) P).toReal = -Real.log p`, matching the logarithmic penalty
`-Real.log (Q.real A)` in `toReal_klDiv_cond_le` at `(klDiv Q P).toReal = 0`. -/
theorem toReal_klDiv_cond_dirac_mix_exact {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let Q : Measure Bool := p • Measure.dirac true + (1 - p) • Measure.dirac false
    (klDiv (Q[|({true} : Set Bool)]) Q).toReal = -Real.log (p : ℝ) := by
  intro Q
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_twoPoint_bool (add_tsub_cancel_of_le hp1)
  have hQ_true : Q ({true} : Set Bool) = (p : ℝ≥0∞) := by simp [Q]
  have hQ_real : Q.real ({true} : Set Bool) = (p : ℝ) := by simp [Measure.real, hQ_true]
  have hQ_ne : Q ({true} : Set Bool) ≠ 0 := by simp [hQ_true, hp0.ne']
  have hkl_fin : klDiv Q Q ≠ ∞ := by simp
  rw [InformationTheory.toReal_klDiv_cond (MeasurableSet.singleton true) hQ_ne hkl_fin]
  have hllr_zero : ∫ x in ({true} : Set Bool), llr Q Q x ∂Q = 0 := by
    have hae : ∀ᵐ x ∂(Q.restrict ({true} : Set Bool)), llr Q Q x = 0 :=
      ae_restrict_of_ae (llr_self Q)
    rw [integral_congr_ae hae, integral_zero]
  rw [hQ_real, hllr_zero, mul_zero, add_zero]

/-- **Intended-domain non-vacuity witness**: on a 3-class classification problem (`Y = Fin 3`) with
real inputs (`X = ℝ`, bounded domain `X₀ = Set.Icc (-1) 1`), non-i.i.d. heterogeneous sample
distributions `𝒟 : Fin 4 → Measure (ℝ × Fin 3)` (`𝒟 0 ≠ 𝒟 1`), continuous score family
`f : Bool → ℝ → Fin 3 → ℝ`, non-uniform prior `P` and posterior `Q` (`P ≠ Q`, `0 < klDiv Q P < ∞`)
assigning mass `2 / 3 ≥ 1 / 2` to `A = {true}`, margin `γ = 1`, and confidence `δ = 1 / 4`, all
hypotheses of `pacBayes_margin_derandomization` hold jointly and yield a nonempty high-probability
sample event. -/
theorem exists_marginDerandomization_nontrivial_witness :
    ∃ (P Q : Measure Bool) (𝒟 : Fin 4 → Measure (ℝ × Fin 3)) (f : Bool → ℝ → Fin 3 → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (∀ i, IsProbabilityMeasure (𝒟 i)) ∧ 𝒟 0 ≠ 𝒟 1 ∧
      P ≠ Q ∧ klDiv Q P ≠ ∞ ∧ 0 < (klDiv Q P).toReal ∧
      (∀ j : Fin 3, Measurable (fun p : Bool × ℝ ↦ f p.1 p.2 j)) ∧
      1 / 2 ≤ Q.real ({true} : Set Bool) ∧
      (∀ h ∈ ({true} : Set Bool), ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ j : Fin 3,
        |f h x j - f true x j| ≤ (1 : ℝ) / 4) ∧
      ∃ E : Set (Fin 4 → ℝ × Fin 3), MeasurableSet E ∧
        3 / 4 ≤ (Measure.pi 𝒟).real E ∧ E.Nonempty ∧
        ∀ S ∈ E,
          indepPopExpectation 𝒟 (marginLoss 0 f true) ≤
            empiricalExpectation S (marginLoss 1 f true) +
              4 * Real.sqrt
                (((klDiv Q P).toReal + Real.log (6 * (4 : ℝ) / (1 / 4))) / ((4 : ℝ) - 1)) := by
  let P : Measure Bool := (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
  let Q : Measure Bool := (2 / 3 : ℝ≥0) • Measure.dirac true + (1 / 3 : ℝ≥0) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hPQ_ne : P ≠ Q := by
    intro heq
    have h1 := congr_arg (fun m : Measure Bool ↦ m.real {true}) heq
    simp [P, Q, Measure.real] at h1
    norm_num at h1
  have hP_pos : ∀ b : Bool, P {b} ≠ 0 := fun b ↦ by cases b <;> simp [P]
  have hkl_ne_top : klDiv Q P ≠ ∞ := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hP_pos]
    exact ENNReal.ofReal_ne_top
  have hkl_pos : 0 < (klDiv Q P).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ hPQ_ne ?_) hkl_ne_top
    exact (klDiv_eq_zero_iff.mp h0).symm
  let z₀ : ℝ × Fin 3 := (1 / 2, 0)
  let z₁ : ℝ × Fin 3 := (-1 / 2, 1)
  let 𝒟 : Fin 4 → Measure (ℝ × Fin 3) := fun i ↦
    if i.val = 0 then Measure.dirac z₀ else Measure.dirac z₁
  have h𝒟_prob : ∀ i, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    dsimp [𝒟]; split_ifs <;> infer_instance
  have h𝒟_het : 𝒟 0 ≠ 𝒟 1 := by
    intro heq
    have h1 := congr_arg (fun m : Measure (ℝ × Fin 3) ↦ m ({z₀} : Set (ℝ × Fin 3))) heq
    have hne : z₁ ≠ z₀ := by
      intro hz
      have h2 : (1 : Fin 3) = 0 := congr_arg Prod.snd hz
      exact absurd (congr_arg Fin.val h2) (by decide)
    simp [𝒟, Measure.dirac_apply' _ (MeasurableSet.singleton z₀), hne] at h1
  have hX₀_meas : MeasurableSet (Set.Icc (-1 : ℝ) 1) := measurableSet_Icc
  have hX₀_supp : ∀ i : Fin 4, ∀ᵐ z ∂(𝒟 i), z.1 ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    dsimp [𝒟]
    split_ifs <;> simp [z₀, z₁] <;> norm_num
  let f : Bool → ℝ → Fin 3 → ℝ := fun h x j ↦
    if h then (if j.val = 0 then x else -x) else 0
  have hf_meas : ∀ j : Fin 3, Measurable (fun p : Bool × ℝ ↦ f p.1 p.2 j) := by
    intro j
    have heq : (fun p : Bool × ℝ ↦ f p.1 p.2 j) =
        ({p : Bool × ℝ | p.1 = true}).indicator
          (fun p : Bool × ℝ ↦ if j.val = 0 then p.2 else -p.2) := by
      ext ⟨b, x⟩
      cases b <;> simp [f]
    rw [heq]
    refine Measurable.indicator ?_ (measurable_fst (measurableSet_singleton true))
    split_ifs
    · exact measurable_snd
    · exact measurable_snd.neg
  have hQ_half : 1 / 2 ≤ Q.real ({true} : Set Bool) := by
    simp [Q, Measure.real]; norm_num
  have hpert : ∀ h ∈ ({true} : Set Bool), ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ j : Fin 3,
      |f h x j - f true x j| ≤ (1 : ℝ) / 4 := by
    intro h hh x _ j
    rw [Set.mem_singleton_iff.mp hh, sub_self, abs_zero]
    norm_num
  obtain ⟨E, hE_meas, hE_prob, _, hE_bd⟩ :=
    @pacBayes_margin_derandomization Bool ℝ (Fin 3) _ _ _ _ _ P hP_prob 4 (by norm_num) 𝒟 h𝒟_prob
      (Set.Icc (-1 : ℝ) 1) hX₀_meas hX₀_supp f hf_meas 1 (1 / 4) (by norm_num)
      (by norm_num)
  have hE_prob' : 3 / 4 ≤ (Measure.pi 𝒟).real E := by linarith
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hE_prob'
    norm_num at hE_prob'
  refine ⟨P, Q, 𝒟, f, hP_prob, hQ_prob, h𝒟_prob, h𝒟_het, hPQ_ne, hkl_ne_top, hkl_pos,
    hf_meas, hQ_half, hpert, E, hE_meas, hE_prob', hE_ne, ?_⟩
  intro S hS
  exact @hE_bd S hS true Q hQ_prob hkl_ne_top ({true} : Set Bool)
    (MeasurableSet.singleton true) hQ_half hpert

end SharpnessAndWitness

end ProbabilityTheory
