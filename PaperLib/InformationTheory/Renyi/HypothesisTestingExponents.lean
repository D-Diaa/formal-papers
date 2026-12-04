module

public import PaperLib.InformationTheory.Renyi.LogHellingerCGF

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.StrongLaw

/-!
# Asymptotic Hypothesis-Testing Error Exponents and Stein's Lemma

Product-measure tensorization of Hellinger generating functions, canonical operational and
variational definitions of binary hypothesis-testing error exponents (Chernoff, Stein, Hoeffding,
and Han–Kobayashi), i.i.d. weak laws of large numbers on finite product spaces, and Stein's
lemma (both asymptotic convergence and direct/strong-converse exponent equalities).

## Main definitions

* `PaperLib.InformationTheory.IsRandomizedTest`, `PaperLib.InformationTheory.typeOneError`,
  `PaperLib.InformationTheory.typeTwoError`, `PaperLib.InformationTheory.negLogProb`,
  `PaperLib.InformationTheory.chernoffExponent`, `PaperLib.InformationTheory.minTypeTwoError`,
  `PaperLib.InformationTheory.steinExponent`,
  `PaperLib.InformationTheory.strongConverseSteinExponent`,
  `PaperLib.InformationTheory.hoeffdingExponent`,
  `PaperLib.InformationTheory.hanKobayashiExponent`,
  `PaperLib.InformationTheory.hoeffdingPrimal`, `PaperLib.InformationTheory.hoeffdingDual`,
  `PaperLib.InformationTheory.hanKobayashiPrimal`, `PaperLib.InformationTheory.hanKobayashiDual`,
  `PaperLib.InformationTheory.criticalThreshold`, `PaperLib.InformationTheory.orderInfDiv`,
  `PaperLib.InformationTheory.limitingTiltedMeasure`: randomized hypothesis tests, error
  probabilities, operational exponents, primal/dual variational programs, critical threshold $r_0$,
  order-infinity divergence $D_\infty(P \Vert Q)$, and limiting conditional law $P_{-\infty}$.

## Main results

* `PaperLib.InformationTheory.hellingerMGF_pi`, `PaperLib.InformationTheory.logHellingerCGF_pi`,
  `PaperLib.InformationTheory.lintegral_pi_eq_lintegral_prod_rnDeriv`: tensorization of the
  Hellinger MGF, log-Hellinger CGF, and Radon–Nikodym product densities across `Fin n → Y`.
* `PaperLib.InformationTheory.tendsto_pi_measure_sum_le`,
  `PaperLib.InformationTheory.tendsto_pi_measure_le_sum`,
  `PaperLib.InformationTheory.tendsto_pi_measure_abs_sub_le`,
  `PaperLib.InformationTheory.ae_rnDeriv_ne_zero_ne_top_pi`: weak law of large numbers and
  positive-finite likelihood-ratio support on finite i.i.d. product spaces `Fin n → Y`.
* `PaperLib.InformationTheory.tendsto_minTypeTwoError_eq_klDiv`,
  `PaperLib.InformationTheory.steinExponent_eq_klDiv`,
  `PaperLib.InformationTheory.strongConverseSteinExponent_eq_klDiv`: Stein's lemma and strong
  converse.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley-Interscience, 2006,
  DOI `10.1002/047174882x`.
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, Springer, 2009,
  DOI `10.1007/978-3-642-03311-7`.
* T. S. Han, *Information-Spectrum Methods in Information Theory*, Springer, 2003,
  DOI `10.1007/978-3-662-12066-8`.
* H. Chernoff, *A Measure of Asymptotic Efficiency for Tests of a Hypothesis Based on the sum
  of Observations*, Ann. Math. Stat., 1952, DOI `10.1214/aoms/1177729330`.
* W. Hoeffding, *Asymptotically Optimal Tests for Multinomial Distributions*, Ann. Math. Stat.,
  1965, DOI `10.1214/aoms/1177700150`.
* T. S. Han and K. Kobayashi, *The strong converse theorem for hypothesis testing*,
  IEEE Trans. Inform. Theory, 1989, DOI `10.1109/18.42188`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Real InformationTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Product-measure Hellinger MGF and CGF -/

section ProductMGF

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

private lemma hellingerMGF_map_measurableEquiv (s : ℝ) (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (e : Y ≃ᵐ Z) :
    hellingerMGF s (P.map e) (Q.map e) = hellingerMGF s P Q := by
  rcases le_or_gt 0 s with hs0 | hs0
  · rcases le_or_gt s 1 with hs1 | hs1
    · refine le_antisymm ?_ (hellingerMGF_le_map P Q hs0 hs1 e.measurable)
      calc hellingerMGF s (P.map e) (Q.map e)
          ≤ hellingerMGF s ((P.map e).map e.symm) ((Q.map e).map e.symm) :=
            hellingerMGF_le_map _ _ hs0 hs1 e.symm.measurable
        _ = hellingerMGF s P Q := by simp
    · refine le_antisymm (hellingerMGF_map_le P Q (Or.inr hs1) e.measurable) ?_
      calc hellingerMGF s P Q
          = hellingerMGF s ((P.map e).map e.symm) ((Q.map e).map e.symm) := by simp
        _ ≤ hellingerMGF s (P.map e) (Q.map e) :=
            hellingerMGF_map_le _ _ (Or.inr hs1) e.symm.measurable
  · refine le_antisymm (hellingerMGF_map_le P Q (Or.inl hs0) e.measurable) ?_
    calc hellingerMGF s P Q
        = hellingerMGF s ((P.map e).map e.symm) ((Q.map e).map e.symm) := by simp
      _ ≤ hellingerMGF s (P.map e) (Q.map e) :=
          hellingerMGF_map_le _ _ (Or.inl hs0) e.symm.measurable

private lemma pi_succ_eq_map_prod {n : ℕ} (P : Measure Y) [IsProbabilityMeasure P] :
    (Measure.pi fun _ : Fin (n + 1) ↦ P) =
      (P.prod (Measure.pi fun _ : Fin n ↦ P)).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0).symm := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0).symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have he : e ⁻¹' (Set.univ.pi s) = s 0 ×ˢ Set.univ.pi (fun i : Fin n ↦ s i.succ) := by
    ext ⟨y, x⟩
    simp only [e, mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    refine ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa using h i.succ⟩, fun ⟨h0, hsucc⟩ i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simpa using h0
    | succ j => simpa using hsucc j
  rw [Measure.map_apply e.measurable (.univ_pi hs), he, Measure.prod_prod, Measure.pi_pi,
    Fin.prod_univ_succ]

/-- Tensorization of `hellingerMGF` across finite i.i.d. product spaces `Fin n → Y`. -/
theorem hellingerMGF_pi (n : ℕ) (s : ℝ) (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hellingerMGF s (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) =
      hellingerMGF s P Q ^ n := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty, hellingerMGF_self, measure_univ, pow_zero]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0).symm
    rw [pi_succ_eq_map_prod P, pi_succ_eq_map_prod Q, hellingerMGF_map_measurableEquiv _ _ _ e,
      hellingerMGF_prod, ih, mul_comm, ← pow_succ]

/-- Tensorization of `logHellingerCGF` across finite i.i.d. product spaces `Fin n → Y`. -/
theorem logHellingerCGF_pi (n : ℕ) (s : ℝ) (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    logHellingerCGF s (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) =
      n * logHellingerCGF s P Q := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Measure.pi_of_empty, Measure.pi_of_empty, logHellingerCGF_self, Nat.cast_zero, zero_mul]
  rw [logHellingerCGF_def, hellingerMGF_pi]
  rcases eq_or_ne (hellingerMGF s P Q) 0 with h0 | h0
  · simp [h0, hn, logHellingerCGF_def]
  rcases eq_or_ne (hellingerMGF s P Q) ⊤ with htop | htop
  · simp [htop, hn, logHellingerCGF_def]
  rw [ENNReal.toReal_pow, Real.log_pow, logHellingerCGF_def]

/-- Radon–Nikodym product change-of-variables identity on finite i.i.d. product spaces
`Fin n → Y` when $P \ll Q$. -/
theorem lintegral_pi_eq_lintegral_prod_rnDeriv (n : ℕ) {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {h : (Fin n → Y) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(Measure.pi fun _ : Fin n ↦ P) =
      ∫⁻ x, (∏ i : Fin n, P.rnDeriv Q (x i)) * h x ∂(Measure.pi fun _ : Fin n ↦ Q) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
    simp
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0).symm
    have hme : Measurable e := e.measurable
    have hmprod : Measurable (fun z : Fin (n + 1) → Y ↦
        (∏ i : Fin (n + 1), P.rnDeriv Q (z i)) * h z) :=
      (Finset.univ.measurable_prod fun i _ ↦
        (Measure.measurable_rnDeriv P Q).comp (measurable_pi_apply i)).mul hh
    rw [pi_succ_eq_map_prod P, pi_succ_eq_map_prod Q, lintegral_map hh hme,
      lintegral_map hmprod hme]
    have hprod_eq : ∀ y : Y, ∀ x : Fin n → Y,
        (∏ i : Fin (n + 1), P.rnDeriv Q (e (y, x) i)) * h (e (y, x)) =
          P.rnDeriv Q y * ((∏ i : Fin n, P.rnDeriv Q (x i)) * h (e (y, x))) := fun y x ↦ by
      change (∏ i : Fin (n + 1), P.rnDeriv Q (@Fin.insertNth n (fun _ ↦ Y) 0 y x i)) *
          h (e (y, x)) = _
      rw [Fin.prod_univ_succ]
      simp [mul_assoc]
    simp_rw [hprod_eq]
    rw [lintegral_prod (fun z : Y × (Fin n → Y) ↦ h (e z)) (by fun_prop),
      lintegral_prod (fun z : Y × (Fin n → Y) ↦
        P.rnDeriv Q z.1 * ((∏ i : Fin n, P.rnDeriv Q (z.2 i)) * h (e z))) (by fun_prop)]
    have h_inner : ∀ y : Y,
        (∫⁻ x : Fin n → Y, h (e (y, x)) ∂(Measure.pi fun _ : Fin n ↦ P)) =
          ∫⁻ x : Fin n → Y, (∏ i : Fin n, P.rnDeriv Q (x i)) * h (e (y, x))
            ∂(Measure.pi fun _ : Fin n ↦ Q) :=
      fun y ↦ ih (hh.comp (hme.comp measurable_prodMk_left))
    simp_rw [h_inner]
    have h_pull : ∀ y : Y,
        (∫⁻ x : Fin n → Y, P.rnDeriv Q y * ((∏ i : Fin n, P.rnDeriv Q (x i)) * h (e (y, x)))
          ∂(Measure.pi fun _ : Fin n ↦ Q)) =
        P.rnDeriv Q y * ∫⁻ x : Fin n → Y, (∏ i : Fin n, P.rnDeriv Q (x i)) * h (e (y, x))
          ∂(Measure.pi fun _ : Fin n ↦ Q) :=
      fun y ↦ lintegral_const_mul _ (by fun_prop)
    simp_rw [h_pull]
    refine (lintegral_rnDeriv_mul hPQ ?_).symm
    exact ((Finset.univ.measurable_prod fun i _ ↦
      (Measure.measurable_rnDeriv P Q).comp (measurable_pi_apply i)).comp measurable_snd
      |>.mul (hh.comp hme)).lintegral_prod_right'.aemeasurable

end ProductMGF

/-! ### Canonical definitions of randomized tests and asymptotic exponents -/

section Definitions

variable {Y : Type*} [MeasurableSpace Y]

/-- A **randomized hypothesis test** on a measurable space $Y$ is a measurable function
$T : Y \to \mathbb{R}$ taking values in $[0, 1]$, where $T(y)$ represents the probability of
accepting the null hypothesis upon observing $y$. -/
@[expose]
def IsRandomizedTest (T : Y → ℝ) : Prop :=
  Measurable T ∧ ∀ y, T y ∈ Icc (0 : ℝ) 1

/-- Definitional unfolding of `IsRandomizedTest`. -/
theorem isRandomizedTest_def (T : Y → ℝ) :
    IsRandomizedTest T ↔ Measurable T ∧ ∀ y, T y ∈ Icc (0 : ℝ) 1 := Iff.rfl

@[simp]
theorem isRandomizedTest_const [Nonempty Y] (c : ℝ) :
    IsRandomizedTest (fun _ : Y ↦ c) ↔ c ∈ Icc (0 : ℝ) 1 := by
  simp [isRandomizedTest_def, measurable_const]

theorem isRandomizedTest_const_of_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsRandomizedTest (fun _ : Y ↦ c) :=
  ⟨measurable_const, fun _ ↦ hc⟩

theorem isRandomizedTest_indicator {s : Set Y} (hs : MeasurableSet s) :
    IsRandomizedTest (s.indicator fun _ ↦ (1 : ℝ)) := by
  refine ⟨measurable_const.indicator hs, fun y ↦ ?_⟩
  by_cases hy : y ∈ s <;> simp [hy]

theorem IsRandomizedTest.one_sub {T : Y → ℝ} (hT : IsRandomizedTest T) :
    IsRandomizedTest (fun y ↦ 1 - T y) :=
  ⟨measurable_const.sub hT.1, fun y ↦
    ⟨sub_nonneg.2 (hT.2 y).2, sub_le_self 1 (hT.2 y).1⟩⟩

/-- The **type-I error probability** $\alpha(T; P) = \mathrm{E}_P[1 - T]$ (false rejection of the
null hypothesis $P$). -/
@[expose]
noncomputable def typeOneError (P : Measure Y) (T : Y → ℝ) : ℝ :=
  ∫ y, 1 - T y ∂P

/-- Definitional unfolding of `typeOneError`. -/
theorem typeOneError_def (P : Measure Y) (T : Y → ℝ) :
    typeOneError P T = ∫ y, 1 - T y ∂P := rfl

/-- The **type-II error probability** $\beta(T; Q) = \mathrm{E}_Q[T]$ (false acceptance of the
null hypothesis under the alternative $Q$). -/
@[expose]
noncomputable def typeTwoError (Q : Measure Y) (T : Y → ℝ) : ℝ :=
  ∫ y, T y ∂Q

/-- Definitional unfolding of `typeTwoError`. -/
theorem typeTwoError_def (Q : Measure Y) (T : Y → ℝ) :
    typeTwoError Q T = ∫ y, T y ∂Q := rfl

@[simp]
theorem typeOneError_const (P : Measure Y) [IsProbabilityMeasure P] (c : ℝ) :
    typeOneError P (fun _ ↦ c) = 1 - c := by
  simp [typeOneError_def]

@[simp]
theorem typeTwoError_const (Q : Measure Y) [IsProbabilityMeasure Q] (c : ℝ) :
    typeTwoError Q (fun _ ↦ c) = c := by
  simp [typeTwoError_def]

@[simp, grind =]
theorem typeOneError_indicator (P : Measure Y) {s : Set Y} (hs : MeasurableSet s) :
    typeOneError P (s.indicator fun _ ↦ (1 : ℝ)) = (P sᶜ).toReal := by
  rw [typeOneError_def]
  have hpt : (fun y ↦ 1 - s.indicator (fun _ ↦ (1 : ℝ)) y) = sᶜ.indicator (fun _ ↦ 1) := by
    ext y; by_cases hy : y ∈ s <;> simp [hy]
  rw [hpt, integral_indicator_const _ hs.compl, smul_eq_mul, mul_one, measureReal_def]

@[simp, grind =]
theorem typeTwoError_indicator (Q : Measure Y) {s : Set Y} (hs : MeasurableSet s) :
    typeTwoError Q (s.indicator fun _ ↦ (1 : ℝ)) = (Q s).toReal := by
  rw [typeTwoError_def, integral_indicator_const _ hs, smul_eq_mul, mul_one, measureReal_def]

theorem typeOneError_eq_one_sub (P : Measure Y) [IsProbabilityMeasure P]
    {T : Y → ℝ} (hT : IsRandomizedTest T) :
    typeOneError P T = 1 - ∫ y, T y ∂P := by
  rw [typeOneError_def, integral_sub (integrable_const 1)
    (Integrable.of_mem_Icc 0 1 hT.1.aemeasurable (ae_of_all _ hT.2))]
  simp

theorem one_sub_typeOneError (P : Measure Y) [IsProbabilityMeasure P]
    {T : Y → ℝ} (hT : IsRandomizedTest T) :
    1 - typeOneError P T = ∫ y, T y ∂P := by
  rw [typeOneError_eq_one_sub P hT, sub_sub_cancel]

theorem typeOneError_nonneg (P : Measure Y) {T : Y → ℝ} (hT : IsRandomizedTest T) :
    0 ≤ typeOneError P T :=
  integral_nonneg fun y ↦ sub_nonneg.2 (hT.2 y).2

theorem typeOneError_le_one (P : Measure Y) [IsProbabilityMeasure P]
    {T : Y → ℝ} (hT : IsRandomizedTest T) :
    typeOneError P T ≤ 1 := by
  rw [typeOneError_eq_one_sub P hT]
  exact sub_le_self 1 (integral_nonneg fun y ↦ (hT.2 y).1)

theorem typeTwoError_nonneg (Q : Measure Y) {T : Y → ℝ} (hT : IsRandomizedTest T) :
    0 ≤ typeTwoError Q T :=
  integral_nonneg fun y ↦ (hT.2 y).1

theorem typeTwoError_le_one (Q : Measure Y) [IsProbabilityMeasure Q]
    {T : Y → ℝ} (hT : IsRandomizedTest T) :
    typeTwoError Q T ≤ 1 := by
  rw [typeTwoError_def]
  exact (integral_mono (Integrable.of_mem_Icc 0 1 hT.1.aemeasurable (ae_of_all _ hT.2))
    (integrable_const 1) fun y ↦ (hT.2 y).2).trans_eq (by simp)

/-- Extended negative logarithm $-\log p \in [0, \infty]$ of a probability $p \in \mathbb{R}$,
mapping $p \le 0$ to $\top$, $p \in (0, 1]$ to $\mathrm{ENNReal.ofReal}(-\log p)$, and $p \ge 1$
to $0$. -/
@[expose]
noncomputable def negLogProb (p : ℝ) : ℝ≥0∞ :=
  if p ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log p)

/-- Definitional unfolding of `negLogProb`. -/
theorem negLogProb_def (p : ℝ) :
    negLogProb p = if p ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log p) := rfl

@[simp, grind =]
theorem negLogProb_of_nonpos {p : ℝ} (hp : p ≤ 0) : negLogProb p = ⊤ := by
  rw [negLogProb_def, ite_eq_left hp]

theorem negLogProb_of_pos {p : ℝ} (hp : 0 < p) :
    negLogProb p = ENNReal.ofReal (-Real.log p) := by
  rw [negLogProb_def, ite_eq_right (not_le.2 hp)]

@[simp, grind =]
theorem negLogProb_of_one_le {p : ℝ} (hp : 1 ≤ p) : negLogProb p = 0 := by
  rw [negLogProb_of_pos (zero_lt_one.trans_le hp), ENNReal.ofReal_eq_zero, neg_nonpos]
  exact Real.log_nonneg hp

theorem negLogProb_anti : Antitone negLogProb := by
  intro p q hpq
  rcases le_or_gt q 0 with hq | hq
  · rw [negLogProb_of_nonpos (hpq.trans hq), negLogProb_of_nonpos hq]
  · rcases le_or_gt p 0 with hp | hp
    · rw [negLogProb_of_nonpos hp]; exact le_top
    · rw [negLogProb_of_pos hp, negLogProb_of_pos hq]
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hp hpq))

@[simp, grind =]
theorem negLogProb_exp_neg (x : ℝ) : negLogProb (Real.exp (-x)) = ENNReal.ofReal x := by
  rw [negLogProb_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]

theorem negLogProb_mul {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    negLogProb (p * q) = negLogProb p + negLogProb q := by
  rcases hp0.eq_or_lt with rfl | hp
  · simp
  rcases hq0.eq_or_lt with rfl | hq
  · simp
  rw [negLogProb_of_pos (mul_pos hp hq), negLogProb_of_pos hp, negLogProb_of_pos hq,
    Real.log_mul hp.ne' hq.ne', neg_add,
    ENNReal.ofReal_add (neg_nonneg.2 (Real.log_nonpos hp.le hp1))
      (neg_nonneg.2 (Real.log_nonpos hq.le hq1))]

theorem negLogProb_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    negLogProb (p ^ n) = n * negLogProb p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, negLogProb_mul (pow_nonneg hp0 n) (pow_le_one₀ hp0 hp1) hp0 hp1, ih,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- The **Chernoff error exponent** (Chernoff information) $C(P, Q) \in [0, \infty]$ of $P$ and
$Q$. -/
@[expose]
noncomputable def chernoffExponent (P Q : Measure Y) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ *
    ⨆ (T : (Fin n → Y) → ℝ) (_ : IsRandomizedTest T),
      negLogProb (typeOneError (Measure.pi fun _ ↦ P) T +
        typeTwoError (Measure.pi fun _ ↦ Q) T)) Filter.atTop

/-- Definitional unfolding of `chernoffExponent`. -/
theorem chernoffExponent_def (P Q : Measure Y) :
    chernoffExponent P Q = Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ *
      ⨆ (T : (Fin n → Y) → ℝ) (_ : IsRandomizedTest T),
        negLogProb (typeOneError (Measure.pi fun _ ↦ P) T +
          typeTwoError (Measure.pi fun _ ↦ Q) T)) Filter.atTop := rfl

/-- The **minimum type-II error probability** $\beta_n^*(\varepsilon \mid P \Vert Q) \in [0, 1]$
at blocklength $n$ and type-I error level $\varepsilon$. -/
@[expose]
noncomputable def minTypeTwoError (n : ℕ) (ε : ℝ) (P Q : Measure Y) : ℝ :=
  sInf {b : ℝ | ∃ T : (Fin n → Y) → ℝ, IsRandomizedTest T ∧
    typeOneError (Measure.pi fun _ ↦ P) T ≤ ε ∧
    typeTwoError (Measure.pi fun _ ↦ Q) T = b}

/-- Definitional unfolding of `minTypeTwoError`. -/
theorem minTypeTwoError_def (n : ℕ) (ε : ℝ) (P Q : Measure Y) :
    minTypeTwoError n ε P Q = sInf {b : ℝ | ∃ T : (Fin n → Y) → ℝ, IsRandomizedTest T ∧
      typeOneError (Measure.pi fun _ ↦ P) T ≤ ε ∧
      typeTwoError (Measure.pi fun _ ↦ Q) T = b} := rfl

private lemma bddBelow_minTypeTwoError_set (n : ℕ) (ε : ℝ) (P Q : Measure Y) :
    BddBelow {b : ℝ | ∃ T : (Fin n → Y) → ℝ, IsRandomizedTest T ∧
      typeOneError (Measure.pi fun _ ↦ P) T ≤ ε ∧
      typeTwoError (Measure.pi fun _ ↦ Q) T = b} :=
  ⟨0, by rintro b ⟨T, hT, -, rfl⟩; exact typeTwoError_nonneg _ hT⟩

private lemma nonempty_minTypeTwoError_set (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    {b : ℝ | ∃ T : (Fin n → Y) → ℝ, IsRandomizedTest T ∧
      typeOneError (Measure.pi fun _ ↦ P) T ≤ ε ∧
      typeTwoError (Measure.pi fun _ ↦ Q) T = b}.Nonempty :=
  ⟨1, fun _ ↦ 1, isRandomizedTest_const_of_mem ⟨zero_le_one, le_rfl⟩,
    by simpa using hε, by simp⟩

theorem minTypeTwoError_le {n : ℕ} {ε : ℝ} {P Q : Measure Y} {T : (Fin n → Y) → ℝ}
    (hT : IsRandomizedTest T) (hα : typeOneError (Measure.pi fun _ ↦ P) T ≤ ε) :
    minTypeTwoError n ε P Q ≤ typeTwoError (Measure.pi fun _ ↦ Q) T :=
  csInf_le (bddBelow_minTypeTwoError_set n ε P Q) ⟨T, hT, hα, rfl⟩

theorem le_minTypeTwoError {n : ℕ} {ε c : ℝ} (hε : 0 ≤ ε)
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hc : ∀ T : (Fin n → Y) → ℝ, IsRandomizedTest T →
      typeOneError (Measure.pi fun _ ↦ P) T ≤ ε →
      c ≤ typeTwoError (Measure.pi fun _ ↦ Q) T) :
    c ≤ minTypeTwoError n ε P Q :=
  le_csInf (nonempty_minTypeTwoError_set n hε P Q) <| by
    rintro b ⟨T, hT, hα, rfl⟩; exact hc T hT hα

theorem minTypeTwoError_nonneg (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ minTypeTwoError n ε P Q :=
  le_minTypeTwoError hε fun _ hT _ ↦ typeTwoError_nonneg _ hT

theorem minTypeTwoError_le_one (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    minTypeTwoError n ε P Q ≤ 1 := by
  have h := minTypeTwoError_le (n := n) (P := P) (Q := Q)
    (isRandomizedTest_const_of_mem ⟨zero_le_one, le_rfl⟩) (by simpa using hε)
  simpa using h

/-- The **direct Stein exponent** $B(P \Vert Q) \in [0, \infty]$. -/
@[expose]
noncomputable def steinExponent (P Q : Measure Y) : ℝ≥0∞ :=
  ⨅ ε ∈ Ioo (0 : ℝ) 1,
    Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q)) Filter.atTop

/-- Definitional unfolding of `steinExponent`. -/
theorem steinExponent_def (P Q : Measure Y) :
    steinExponent P Q = ⨅ ε ∈ Ioo (0 : ℝ) 1,
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q))
        Filter.atTop := rfl

/-- The **strong-converse Stein exponent** $B^*(P \Vert Q) \in [0, \infty]$. -/
@[expose]
noncomputable def strongConverseSteinExponent (P Q : Measure Y) : ℝ≥0∞ :=
  ⨆ ε ∈ Ioo (0 : ℝ) 1,
    Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q)) Filter.atTop

/-- Definitional unfolding of `strongConverseSteinExponent`. -/
theorem strongConverseSteinExponent_def (P Q : Measure Y) :
    strongConverseSteinExponent P Q = ⨆ ε ∈ Ioo (0 : ℝ) 1,
      Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q))
        Filter.atTop := rfl

/-- The **Hoeffding error exponent** $B_e(r \mid P \Vert Q) \in [0, \infty]$ at target type-II
decay rate $r$. -/
@[expose]
noncomputable def hoeffdingExponent (r : ℝ) (P Q : Measure Y) : ℝ≥0∞ :=
  ⨆ (T : ∀ n : ℕ, (Fin n → Y) → ℝ) (_ : ∀ n, IsRandomizedTest (T n))
    (_ : ENNReal.ofReal r ≤ Filter.liminf (fun n : ℕ ↦
      (n : ℝ≥0∞)⁻¹ * negLogProb (typeTwoError (Measure.pi fun _ ↦ Q) (T n))) Filter.atTop),
    Filter.liminf (fun n : ℕ ↦
      (n : ℝ≥0∞)⁻¹ * negLogProb (typeOneError (Measure.pi fun _ ↦ P) (T n))) Filter.atTop

/-- Definitional unfolding of `hoeffdingExponent`. -/
theorem hoeffdingExponent_def (r : ℝ) (P Q : Measure Y) :
    hoeffdingExponent r P Q =
      ⨆ (T : ∀ n : ℕ, (Fin n → Y) → ℝ) (_ : ∀ n, IsRandomizedTest (T n))
        (_ : ENNReal.ofReal r ≤ Filter.liminf (fun n : ℕ ↦
          (n : ℝ≥0∞)⁻¹ * negLogProb (typeTwoError (Measure.pi fun _ ↦ Q) (T n)))
          Filter.atTop),
        Filter.liminf (fun n : ℕ ↦
          (n : ℝ≥0∞)⁻¹ * negLogProb (typeOneError (Measure.pi fun _ ↦ P) (T n)))
          Filter.atTop := rfl

/-- The **Han–Kobayashi strong-converse exponent** $B_e^*(r \mid P \Vert Q) \in [0, \infty]$ at
target type-II decay rate $r$. -/
@[expose]
noncomputable def hanKobayashiExponent (r : ℝ) (P Q : Measure Y) : ℝ≥0∞ :=
  ⨅ (T : ∀ n : ℕ, (Fin n → Y) → ℝ) (_ : ∀ n, IsRandomizedTest (T n))
    (_ : ENNReal.ofReal r ≤ Filter.liminf (fun n : ℕ ↦
      (n : ℝ≥0∞)⁻¹ * negLogProb (typeTwoError (Measure.pi fun _ ↦ Q) (T n))) Filter.atTop),
    Filter.liminf (fun n : ℕ ↦
      (n : ℝ≥0∞)⁻¹ * negLogProb (1 - typeOneError (Measure.pi fun _ ↦ P) (T n))) Filter.atTop

/-- Definitional unfolding of `hanKobayashiExponent`. -/
theorem hanKobayashiExponent_def (r : ℝ) (P Q : Measure Y) :
    hanKobayashiExponent r P Q =
      ⨅ (T : ∀ n : ℕ, (Fin n → Y) → ℝ) (_ : ∀ n, IsRandomizedTest (T n))
        (_ : ENNReal.ofReal r ≤ Filter.liminf (fun n : ℕ ↦
          (n : ℝ≥0∞)⁻¹ * negLogProb (typeTwoError (Measure.pi fun _ ↦ Q) (T n)))
          Filter.atTop),
        Filter.liminf (fun n : ℕ ↦
          (n : ℝ≥0∞)⁻¹ * negLogProb (1 - typeOneError (Measure.pi fun _ ↦ P) (T n)))
          Filter.atTop := rfl

/-- The **primal Hoeffding variational divergence**
$\inf\{D(R \Vert P) : R \in \mathcal{P}(Y),\; D(R \Vert Q) \le r\}$. -/
@[expose]
noncomputable def hoeffdingPrimal (r : ℝ) (P Q : Measure Y) : ℝ≥0∞ :=
  ⨅ (R : Measure Y) (_ : IsProbabilityMeasure R) (_ : klDiv R Q ≤ ENNReal.ofReal r),
    klDiv R P

/-- Definitional unfolding of `hoeffdingPrimal`. -/
theorem hoeffdingPrimal_def (r : ℝ) (P Q : Measure Y) :
    hoeffdingPrimal r P Q =
      ⨅ (R : Measure Y) (_ : IsProbabilityMeasure R) (_ : klDiv R Q ≤ ENNReal.ofReal r),
        klDiv R P := rfl

/-- The **dual Hoeffding parametric supremum**
$\sup_{0 \le s < 1} \frac{-\phi(s \mid P \Vert Q) - s r}{1 - s}$ in $[0, \infty]$. -/
@[expose]
noncomputable def hoeffdingDual (r : ℝ) (P Q : Measure Y) : ℝ≥0∞ :=
  ⨆ s ∈ Ico (0 : ℝ) 1,
    if hellingerMGF s P Q = 0 then ⊤
    else ENNReal.ofReal ((-logHellingerCGF s P Q - s * r) / (1 - s))

/-- Definitional unfolding of `hoeffdingDual`. -/
theorem hoeffdingDual_def (r : ℝ) (P Q : Measure Y) :
    hoeffdingDual r P Q = ⨆ s ∈ Ico (0 : ℝ) 1,
      if hellingerMGF s P Q = 0 then ⊤
      else ENNReal.ofReal ((-logHellingerCGF s P Q - s * r) / (1 - s)) := rfl

/-- The **penalized primal Han–Kobayashi variational divergence**
$\inf_{R \in \mathcal{P}(Y)} \{D(R \Vert P) + \max(0, r - D(R \Vert Q))\}$. -/
@[expose]
noncomputable def hanKobayashiPrimal (r : ℝ) (P Q : Measure Y) : ℝ≥0∞ :=
  ⨅ (R : Measure Y) (_ : IsProbabilityMeasure R),
    klDiv R P + (ENNReal.ofReal r - klDiv R Q)

/-- Definitional unfolding of `hanKobayashiPrimal`. -/
theorem hanKobayashiPrimal_def (r : ℝ) (P Q : Measure Y) :
    hanKobayashiPrimal r P Q = ⨅ (R : Measure Y) (_ : IsProbabilityMeasure R),
      klDiv R P + (ENNReal.ofReal r - klDiv R Q) := rfl

/-- The **dual Han–Kobayashi parametric supremum**
$\sup_{s \le 0} \frac{-\phi(s \mid P \Vert Q) - s r}{1 - s}$ in $[0, \infty]$. -/
@[expose]
noncomputable def hanKobayashiDual (r : ℝ) (P Q : Measure Y) : ℝ≥0∞ :=
  ⨆ s ∈ Iic (0 : ℝ),
    if hellingerMGF s P Q = 0 then ⊤
    else if hellingerMGF s P Q = ⊤ then 0
    else ENNReal.ofReal ((-logHellingerCGF s P Q - s * r) / (1 - s))

/-- Definitional unfolding of `hanKobayashiDual`. -/
theorem hanKobayashiDual_def (r : ℝ) (P Q : Measure Y) :
    hanKobayashiDual r P Q = ⨆ s ∈ Iic (0 : ℝ),
      if hellingerMGF s P Q = 0 then ⊤
      else if hellingerMGF s P Q = ⊤ then 0
      else ENNReal.ofReal ((-logHellingerCGF s P Q - s * r) / (1 - s)) := rfl

/-- The **critical Han–Kobayashi threshold** $r_0 = \sup_{s < 0} D(P_s \Vert Q) \in [0, \infty]$. -/
@[expose]
noncomputable def criticalThreshold (P Q : Measure Y) : ℝ≥0∞ :=
  ⨆ s ∈ Iio (0 : ℝ), klDiv (tiltedMeasure s P Q) Q

/-- Definitional unfolding of `criticalThreshold`. -/
theorem criticalThreshold_def (P Q : Measure Y) :
    criticalThreshold P Q = ⨆ s ∈ Iio (0 : ℝ), klDiv (tiltedMeasure s P Q) Q := rfl

/-- The **order-infinity divergence** $D_\infty(P \Vert Q) \in [0, \infty]$, coinciding with
`maxDiv P Q` and $-\lim_{s \to -\infty} \phi(s \mid P \Vert Q)/s$. -/
@[expose]
noncomputable def orderInfDiv (P Q : Measure Y) : ℝ≥0∞ :=
  maxDiv P Q

/-- Definitional unfolding of `orderInfDiv`. -/
theorem orderInfDiv_def (P Q : Measure Y) : orderInfDiv P Q = maxDiv P Q := rfl

@[simp, grind =]
theorem orderInfDiv_eq_maxDiv (P Q : Measure Y) : orderInfDiv P Q = maxDiv P Q := rfl

/-- The **limiting conditional law** $P_{-\infty}(\cdot) = P(\cdot \cap A_{\max}) / P(A_{\max})$
on the essential-supremum attainment locus $A_{\max} = \{y : \frac{dP}{dQ}(y) = M\}$. -/
@[expose]
noncomputable def limitingTiltedMeasure (P Q : Measure Y) : Measure Y :=
  (P {y | P.rnDeriv Q y = essSup (P.rnDeriv Q) P})⁻¹ •
    P.restrict {y | P.rnDeriv Q y = essSup (P.rnDeriv Q) P}

/-- Definitional unfolding of `limitingTiltedMeasure`. -/
theorem limitingTiltedMeasure_def (P Q : Measure Y) :
    limitingTiltedMeasure P Q =
      (P {y | P.rnDeriv Q y = essSup (P.rnDeriv Q) P})⁻¹ •
        P.restrict {y | P.rnDeriv Q y = essSup (P.rnDeriv Q) P} := rfl

end Definitions

/-! ### Weak law of large numbers on product spaces and Stein's lemma -/

section SteinLemma

variable {Y : Type*} [MeasurableSpace Y]

private lemma map_infinitePi_fin (P : Measure Y) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ P).map (fun ω (i : Fin n) ↦ ω i.1) =
      Measure.pi fun _ : Fin n ↦ P := by
  classical
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (fun (ω : ℕ → Y) (i : Fin n) ↦ ω i.1) ⁻¹' (Set.univ.pi s) =
      Set.pi (Finset.range n : Set ℕ)
        (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range]
    exact ⟨fun h k hk ↦ by simpa [hk] using h ⟨k, hk⟩,
      fun h ⟨k, hk⟩ ↦ by simpa [hk] using h k hk⟩
  rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.1) (.univ_pi hs),
    hpre, Measure.infinitePi_pi _ (fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [hk, hs ⟨k, hk⟩])]
  rw [← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ P (if hk : k < n then s ⟨k, hk⟩ else univ))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

/-- Lower-tail weak law of large numbers on finite i.i.d. product spaces `Fin n → Y`:
for $f \in L^1(P)$ and $a < \mathrm{E}_P[f]$,
$P^{\otimes n}(\frac{1}{n}\sum_{i=1}^n f(X_i) \le a) \to 0$. -/
theorem tendsto_pi_measure_sum_le (P : Measure Y) [IsProbabilityMeasure P]
    {f : Y → ℝ} (hmf : Measurable f) (hint : Integrable f P) {a : ℝ}
    (ha : a < ∫ y, f y ∂P) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ P) {x : Fin n → Y | (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ a})
      atTop (𝓝 0) := by
  set μ : Measure (ℕ → Y) := Measure.infinitePi fun _ : ℕ ↦ P
  let u : ℕ → (ℕ → Y) → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (ω i)
  have hmu : ∀ n, Measurable (u n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hmf.comp (measurable_pi_apply i))
  have hpi : ∀ n, (Measure.pi fun _ : Fin n ↦ P)
      {x : Fin n → Y | (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ a} = μ {ω | u n ω ≤ a} := fun n ↦ by
    have hms : MeasurableSet
        {x : Fin n → Y | (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ a} :=
      measurableSet_le (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        hmf.comp (measurable_pi_apply i))) measurable_const
    rw [← map_infinitePi_fin P n,
      Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.1) hms]
    congr 1; ext ω
    simp [u, Fin.sum_univ_eq_sum_range (fun k ↦ f (ω k))]
  simp_rw [hpi]
  let B : ℕ → Set (ℕ → Y) := fun N ↦ ⋂ n ≥ N, {ω | a < u n ω}
  have hB_mono : Monotone B := fun m n hmn ↦
    Set.iInter₂_mono' fun k hk ↦ ⟨k, hmn.trans hk, Subset.rfl⟩
  have hB_meas_set : ∀ N, MeasurableSet (B N) := fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt measurable_const (hmu n)
  have hae : ∀ᵐ ω ∂μ, ω ∈ ⋃ N, B N := by
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi P hint] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.eventually (Ioi_mem_nhds ha))
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn ↦ hN n hn⟩
  have hUnion : μ (⋃ N, B N) = 1 := by
    have hcompl : μ (⋃ N, B N)ᶜ = 0 := ae_iff.1 (hae.mono fun _ h ↦ h)
    have hadd := measure_add_measure_compl (μ := μ) (MeasurableSet.iUnion hB_meas_set)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have htend : Tendsto (fun N ↦ 1 - μ (B N)) atTop (𝓝 0) := by
    have htU : Tendsto (fun N ↦ μ (B N)) atTop (𝓝 1) := by
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop hB_mono
    have huN : Tendsto (fun N ↦ 1 - (μ (B N)).toReal) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub ((ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htU)
    rw [sub_self] at huN
    have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp huN
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B N)), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ bot_le) fun n ↦ ?_
  have hsub : {ω | u n ω ≤ a} ⊆ (B n)ᶜ := fun ω (hω : u n ω ≤ a) hBn ↦
    not_lt_of_ge hω (Set.mem_iInter₂.1 hBn n le_rfl)
  refine (measure_mono hsub).trans ?_
  rw [measure_compl (hB_meas_set n) (measure_ne_top μ _), measure_univ]

/-- Upper-tail weak law of large numbers on finite i.i.d. product spaces `Fin n → Y`:
for $f \in L^1(P)$ and $\mathrm{E}_P[f] < b$,
$P^{\otimes n}(\frac{1}{n}\sum_{i=1}^n f(X_i) \ge b) \to 0$. -/
theorem tendsto_pi_measure_le_sum (P : Measure Y) [IsProbabilityMeasure P]
    {f : Y → ℝ} (hmf : Measurable f) (hint : Integrable f P) {b : ℝ}
    (hb : ∫ y, f y ∂P < b) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ P) {x : Fin n → Y | b ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)})
      atTop (𝓝 0) := by
  have hb' : -b < ∫ y, (-f) y ∂P := by
    change -b < ∫ y, -f y ∂P
    rw [integral_neg]
    exact neg_lt_neg hb
  have h := tendsto_pi_measure_sum_le P hmf.neg hint.neg hb'
  convert h using 3 with n
  ext x
  simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]

/-- Two-sided weak law of large numbers on finite i.i.d. product spaces `Fin n → Y`:
for $f \in L^1(P)$ and $\delta > 0$,
$P^{\otimes n}\bigl(\bigl|\frac{1}{n}\sum_{i=1}^n f(X_i) - \mathrm{E}_P[f]\bigr| \ge \delta\bigr)
\to 0$. -/
theorem tendsto_pi_measure_abs_sub_le (P : Measure Y) [IsProbabilityMeasure P]
    {f : Y → ℝ} (hmf : Measurable f) (hint : Integrable f P) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ P)
        {x : Fin n → Y | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂P|})
      atTop (𝓝 0) := by
  set m := ∫ y, f y ∂P
  have h1 := tendsto_pi_measure_sum_le P hmf hint (sub_lt_self m hδ)
  have h2 := tendsto_pi_measure_le_sum P hmf hint (lt_add_of_pos_right m hδ)
  have ht : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ P) {x : Fin n → Y | (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ m - δ} +
      (Measure.pi fun _ : Fin n ↦ P) {x : Fin n → Y | m + δ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)})
      atTop (𝓝 0) := by simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) fun n ↦ ?_
  refine (measure_mono
    (s := {x : Fin n → Y | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - m|})
    (t := {x : Fin n → Y | (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ m - δ} ∪
      {x : Fin n → Y | m + δ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)})
    fun x hx ↦ ?_).trans (measure_union_le _ _)
  change δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - m| at hx
  rcases le_abs.1 hx with h | h
  · exact Or.inr (show m + δ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) from by dsimp [m]; linarith)
  · exact Or.inl (show (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ m - δ from by dsimp [m]; linarith)

private lemma klFun_anti_Icc {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    klFun y ≤ klFun x := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp only [klFun, zero_mul, sub_zero]
    have hmul : y * Real.log y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxy (Real.log_nonpos hxy hy1)
    linarith
  · have hypos : 0 < y := hxpos.trans_le hxy
    have h1 : 0 ≤ (y - x) * (-Real.log y) :=
      mul_nonneg (sub_nonneg.2 hxy) (neg_nonneg.2 (Real.log_nonpos hypos.le hy1))
    have h2 : 0 ≤ x * ((y / x - 1) - Real.log (y / x)) :=
      mul_nonneg hxpos.le (sub_nonneg.2 (Real.log_le_sub_one_of_pos (div_pos hypos hxpos)))
    rw [Real.log_div hypos.ne' hxpos.ne'] at h2
    have hid : klFun x - klFun y =
        (y - x) * (-Real.log y) + x * ((y / x - 1) - (Real.log y - Real.log x)) := by
      simp only [klFun]
      field_simp [hxpos.ne']
      ring
    linarith

private lemma klFun_mono_Ici {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) : klFun x ≤ klFun y := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hypos : 0 < y := hxpos.trans_le hxy
  have h1 : 0 ≤ (y - x) * Real.log x := mul_nonneg (sub_nonneg.2 hxy) (Real.log_nonneg hx1)
  have h2 : 0 ≤ y * ((x / y - 1) - Real.log (x / y)) :=
    mul_nonneg hypos.le (sub_nonneg.2 (Real.log_le_sub_one_of_pos (div_pos hxpos hypos)))
  rw [Real.log_div hxpos.ne' hypos.ne'] at h2
  have hid : klFun y - klFun x =
      (y - x) * Real.log x + y * ((x / y - 1) - (Real.log x - Real.log y)) := by
    simp only [klFun]
    field_simp [hypos.ne']
    ring
  linarith

private lemma klFun_min_exp_le {u K : ℝ} (hu : 0 < u) (hK : 0 < K) :
    klFun (min u (Real.exp K)) ≤ u * min (Real.log u) K + 1 - min u (Real.exp K) := by
  simp only [klFun]
  rcases le_total u (Real.exp K) with h | h
  · have hlog : Real.log u ≤ K := (Real.log_le_iff_le_exp hu).2 h
    rw [min_eq_left h, min_eq_left hlog]
  · have hlog : K ≤ Real.log u := (Real.le_log_iff_exp_le hu).2 h
    rw [min_eq_right h, min_eq_right hlog, Real.log_exp]
    have hmul : Real.exp K * K ≤ u * K := mul_le_mul_of_nonneg_right h hK.le
    linarith

private lemma abs_mul_min_log_le {u K : ℝ} (hu : 0 < u) (hK : 0 < K) :
    |u * min (Real.log u) K| ≤ K * u + 1 := by
  rcases le_total 1 u with hu1 | hu1
  · have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hmin0 : 0 ≤ min (Real.log u) K := le_min hlog0 hK.le
    rw [abs_of_nonneg (mul_nonneg hu.le hmin0), mul_comm u]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le).trans
      (le_add_of_nonneg_right zero_le_one)
  · have hlog0 : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
    rw [min_eq_left (hlog0.trans hK.le), abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.le hlog0),
      ← mul_neg, ← Real.log_inv]
    have hinv : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hu)
    have hmul : u * Real.log u⁻¹ ≤ u * (u⁻¹ - 1) := mul_le_mul_of_nonneg_left hinv hu.le
    rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at hmul
    linarith [mul_nonneg hK.le hu.le]

private lemma integrable_klFun_min_exp {Q : Measure Y} [IsFiniteMeasure Q]
    {u : Y → ℝ} (hmu : Measurable u) (hu0 : ∀ y, 0 ≤ u y)
    (K : ℕ) : Integrable (fun y ↦ klFun (min (u y) (Real.exp K))) Q := by
  refine Integrable.of_bound (measurable_klFun.comp (hmu.min measurable_const)).aestronglyMeasurable
    (max (klFun 0) (klFun (Real.exp K)) + 1) (ae_of_all _ fun y ↦ ?_)
  have h0 : 0 ≤ min (u y) (Real.exp K) := le_min (hu0 y) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (klFun_nonneg h0)]
  rcases le_total (min (u y) (Real.exp K)) 1 with hu1 | hu1
  · exact (klFun_anti_Icc le_rfl h0 hu1).trans
      (by linarith [le_max_left (klFun 0) (klFun (Real.exp K))])
  · exact (klFun_mono_Ici hu1 (min_le_right _ _)).trans
      (by linarith [le_max_right (klFun 0) (klFun (Real.exp K))])

private lemma exists_integrable_trunc_llr_gt {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {r : ℝ}
    (hr : ENNReal.ofReal r < klDiv P Q) :
    ∃ g : Y → ℝ, Measurable g ∧ Integrable g P ∧ r < ∫ y, g y ∂P ∧
      ∀ y, P.rnDeriv Q y ≠ 0 → P.rnDeriv Q y ≠ ⊤ →
        ENNReal.ofReal (Real.exp (g y)) ≤ P.rnDeriv Q y := by
  classical
  let f : Y → ℝ≥0∞ := P.rnDeriv Q
  have hmf : Measurable f := Measure.measurable_rnDeriv P Q
  let u : Y → ℝ := fun y ↦ (f y).toReal
  have hmu : Measurable u := hmf.ennreal_toReal
  have hu_int : Integrable u Q := Measure.integrable_toReal_rnDeriv
  have hu_mean : ∫ y, u y ∂Q = 1 := by
    rw [integral_toReal hmf.aemeasurable (Measure.rnDeriv_lt_top P Q),
      Measure.lintegral_rnDeriv hPQ, measure_univ, ENNReal.toReal_one]
  let uK : ℕ → Y → ℝ := fun K y ↦ min (u y) (Real.exp K)
  have h_kl_tendsto : Tendsto (fun K : ℕ ↦ ∫⁻ y, ENNReal.ofReal (klFun (uK K y)) ∂Q)
      atTop (𝓝 (klDiv P Q)) := by
    rw [klDiv_eq_lintegral_klFun_of_ac hPQ]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun K ↦ (measurable_klFun.comp (hmu.min measurable_const)).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun y m n hmn ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · dsimp only [uK]
      rcases le_total (u y) (Real.exp m) with hm | hm
      · rw [min_eq_left hm, min_eq_left (hm.trans (Real.exp_le_exp.2 (Nat.cast_le.2 hmn)))]
      · rw [min_eq_right hm]
        rcases le_total (u y) (Real.exp n) with hn | hn
        · rw [min_eq_left hn]
          exact klFun_mono_Ici (Real.one_le_exp (Nat.cast_nonneg m)) hm
        · rw [min_eq_right hn]
          exact klFun_mono_Ici (Real.one_le_exp (Nat.cast_nonneg m))
            (Real.exp_le_exp.2 (Nat.cast_le.2 hmn))
    · filter_upwards [Measure.rnDeriv_lt_top P Q] with y hy
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (u y)
      have hmin : Tendsto (fun K : ℕ ↦ uK K y) atTop (𝓝 (u y)) :=
        tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ min_eq_left
          ((hK₀.le.trans (Nat.cast_le.2 hK)).trans ((Real.add_one_le_exp K).trans' (by linarith)))
      exact (ENNReal.continuous_ofReal.comp continuous_klFun).continuousAt.tendsto.comp hmin
  have h_uK_tendsto : Tendsto (fun K : ℕ ↦ ∫ y, uK K y ∂Q) atTop (𝓝 1) := by
    rw [← hu_mean]
    refine tendsto_integral_of_dominated_convergence u
      (fun K ↦ (hmu.min measurable_const).aestronglyMeasurable) hu_int
      (fun K ↦ ae_of_all _ fun y ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (le_min ENNReal.toReal_nonneg (Real.exp_pos _).le)]
      exact min_le_left _ _
    · filter_upwards [Measure.rnDeriv_lt_top P Q] with y hy
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (u y)
      exact tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ min_eq_left
        ((hK₀.le.trans (Nat.cast_le.2 hK)).trans ((Real.add_one_le_exp K).trans' (by linarith)))
  obtain ⟨m, hm_gt, hm_lt⟩ : ∃ m : ℝ, r < m ∧ ENNReal.ofReal m < klDiv P Q := by
    rcases eq_or_ne (klDiv P Q) ⊤ with htop | htop
    · exact ⟨max r 0 + 1, by linarith [le_max_left r 0], by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < (klDiv P Q).toReal := ENNReal.toReal_pos
        (fun h0 ↦ not_lt_of_ge bot_le (h0 ▸ hr)) htop
      have hr_lt : r < (klDiv P Q).toReal := by
        rcases le_or_gt r 0 with hr0 | hr0
        · exact hr0.trans_lt hpos
        · exact (ENNReal.ofReal_lt_ofReal_iff hpos).1 (by rwa [ENNReal.ofReal_toReal htop])
      have hof : ENNReal.ofReal ((r + (klDiv P Q).toReal) / 2) <
          ENNReal.ofReal (klDiv P Q).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)
      rw [ENNReal.ofReal_toReal htop] at hof
      exact ⟨(r + (klDiv P Q).toReal) / 2, by linarith, hof⟩
  have h_ev_m : ∀ᶠ K : ℕ in atTop, m < ∫ y, klFun (uK K y) ∂Q := by
    filter_upwards [h_kl_tendsto.eventually (Ioi_mem_nhds hm_lt)] with K hK
    have hintK := integrable_klFun_min_exp (Q := Q) hmu (fun _ ↦ ENNReal.toReal_nonneg) K
    rw [← ofReal_integral_eq_lintegral_ofReal hintK
      (ae_of_all _ fun y ↦ klFun_nonneg (le_min ENNReal.toReal_nonneg (Real.exp_pos _).le))] at hK
    exact lt_of_not_ge fun hle ↦ not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hK
  obtain ⟨K, hKm, hKu, hK1⟩ : ∃ K : ℕ,
      m < ∫ y, klFun (uK K y) ∂Q ∧ 1 - (m - r) < ∫ y, uK K y ∂Q ∧ 1 ≤ K := by
    obtain ⟨K, hK⟩ := ((h_ev_m.and (h_uK_tendsto.eventually
      (Ioi_mem_nhds (sub_lt_self 1 (sub_pos.2 hm_gt))))).and (eventually_ge_atTop 1)).exists
    exact ⟨K, hK.1.1, hK.1.2, hK.2⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK1
  let g : Y → ℝ := fun y ↦ if f y ≠ 0 ∧ f y ≠ ⊤ then min (Real.log (u y)) K else 0
  have hmg : Measurable g :=
    Measurable.ite ((measurableSet_eq_fun hmf measurable_const).compl.inter
      (measurableSet_eq_fun hmf measurable_const).compl)
      (hmu.log.min measurable_const) measurable_const
  have hae_P : ∀ᵐ y ∂P, f y ≠ 0 ∧ f y ≠ ⊤ := by
    have hP0 : P {y | f y = 0} = 0 := by
      rw [← Measure.setLIntegral_rnDeriv' hPQ (measurableSet_eq_fun hmf measurable_const)]
      exact (setLIntegral_congr_fun (measurableSet_eq_fun hmf measurable_const)
        (fun y hy ↦ hy)).trans lintegral_zero
    refine (ae_iff.2 (by simpa using hP0)).and (hPQ.ae_le ?_)
    filter_upwards [Measure.rnDeriv_lt_top P Q] with y hy
    exact hy.ne
  have hint_prod : Integrable (fun y ↦ u y * g y) Q := by
    refine ((hu_int.const_mul K).add (integrable_const 1)).mono'
      (hmu.mul hmg).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hy : f y ≠ 0 ∧ f y ≠ ⊤
    · simp only [g, ite_eq_left hy]
      exact abs_mul_min_log_le (ENNReal.toReal_pos hy.1 hy.2) hKpos
    · simp only [g, ite_eq_right hy, mul_zero, abs_zero]
      exact add_nonneg (mul_nonneg hKpos.le ENNReal.toReal_nonneg) zero_le_one
  have hint_g : Integrable g P := by
    rw [← Measure.withDensity_rnDeriv_eq P Q hPQ,
      integrable_withDensity_iff hmf (Measure.rnDeriv_lt_top P Q)]
    refine hint_prod.congr (ae_of_all _ fun y ↦ ?_)
    simp [u, mul_comm]
  have hmean_g : ∫ y, g y ∂P = ∫ y, u y * g y ∂Q := by
    rw [← Measure.withDensity_rnDeriv_eq P Q hPQ,
      integral_withDensity_eq_integral_toReal_smul hmf (Measure.rnDeriv_lt_top P Q)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [u, smul_eq_mul]
  have hle_pt : ∀ᵐ y ∂Q, klFun (uK K y) ≤ u y * g y + 1 - uK K y := by
    filter_upwards [Measure.rnDeriv_lt_top P Q] with y hytop
    rcases eq_or_ne (f y) 0 with hy0 | hy0
    · have hu0 : u y = 0 := by simp [u, hy0]
      have huk0 : uK K y = 0 := by simp [uK, hu0, (Real.exp_pos _).le]
      simp [hu0, huk0, klFun]
    · have hy : f y ≠ 0 ∧ f y ≠ ⊤ := ⟨hy0, hytop.ne⟩
      simp only [uK, g, ite_eq_left hy]
      exact klFun_min_exp_le (ENNReal.toReal_pos hy.1 hy.2) hKpos
  have hint_klK := integrable_klFun_min_exp (Q := Q) hmu (fun _ ↦ ENNReal.toReal_nonneg) K
  have hint_uK : Integrable (uK K) Q :=
    hu_int.mono' (hmu.min measurable_const).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (le_min ENNReal.toReal_nonneg (Real.exp_pos _).le)]
      exact min_le_left _ _)
  have hint_rhs : Integrable (fun y ↦ u y * g y + 1 - uK K y) Q :=
    (hint_prod.add (integrable_const 1)).sub hint_uK
  have hint_le : ∫ y, klFun (uK K y) ∂Q ≤
      (∫ y, u y * g y ∂Q) + 1 - ∫ y, uK K y ∂Q := by
    refine (integral_mono_ae hint_klK hint_rhs hle_pt).trans_eq ?_
    rw [integral_sub (f := fun y ↦ u y * g y + 1) (g := uK K)
        (hint_prod.add (integrable_const 1)) hint_uK,
      integral_add (f := fun y ↦ u y * g y) (g := fun _ ↦ (1 : ℝ))
        hint_prod (integrable_const 1),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← hmean_g] at hint_le
  refine ⟨g, hmg, hint_g, by linarith, fun y hy0 hytop ↦ ?_⟩
  have hy : f y ≠ 0 ∧ f y ≠ ⊤ := ⟨hy0, hytop⟩
  simp only [g, ite_eq_left hy]
  have hpos : 0 < u y := ENNReal.toReal_pos hy0 hytop
  have hexp : Real.exp (min (Real.log (u y)) K) ≤ u y :=
    (Real.exp_le_exp.2 (min_le_left _ _)).trans_eq (Real.exp_log hpos)
  exact (ENNReal.ofReal_le_ofReal hexp).trans_eq (ENNReal.ofReal_toReal hytop)

/-- On finite i.i.d. product spaces `Fin n → Y` with $P \ll Q$, all coordinate Radon–Nikodym
derivatives $(dP/dQ)(X_i)$ are $P^{\otimes n}$-almost surely positive and finite. -/
theorem ae_rnDeriv_ne_zero_ne_top_pi (n : ℕ) {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P),
      ∀ i : Fin n, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ⊤ := by
  have hP0 : P {y | P.rnDeriv Q y = 0} = 0 := by
    rw [← Measure.setLIntegral_rnDeriv' hPQ (measurableSet_eq_fun (Measure.measurable_rnDeriv P Q)
      measurable_const)]
    exact (setLIntegral_congr_fun (measurableSet_eq_fun (Measure.measurable_rnDeriv P Q)
      measurable_const) (fun y hy ↦ hy)).trans lintegral_zero
  have hae_good : ∀ᵐ y ∂P, P.rnDeriv Q y ≠ 0 ∧ P.rnDeriv Q y ≠ ⊤ :=
    (ae_iff.2 (by simpa using hP0)).and (hPQ.ae_le (by
      filter_upwards [Measure.rnDeriv_lt_top P Q] with y hy; exact hy.ne))
  exact ae_all_iff.2 fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hae_good

private lemma liminf_stein_ge_of_lt {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (hε0 : 0 < ε) {r : ℝ}
    (hr : ENNReal.ofReal r < klDiv P Q) :
    ENNReal.ofReal r ≤ Filter.liminf
      (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q)) Filter.atTop := by
  rcases le_or_gt r 0 with hr0 | hr0
  · simp [ENNReal.ofReal_of_nonpos hr0]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  by_cases hPQ : P ≪ Q
  · obtain ⟨g, hmg, hint_g, hmean_g, hexp_le⟩ := exists_integrable_trunc_llr_gt hPQ hr
    obtain ⟨r', hr_lt, hr'_lt⟩ := exists_between hmean_g
    let A : ∀ n : ℕ, Set (Fin n → Y) := fun n ↦
      (⋂ i : Fin n, {x : Fin n → Y | P.rnDeriv Q (x i) ≠ 0} ∩
        {x : Fin n → Y | P.rnDeriv Q (x i) ≠ ⊤}) ∩
        {x : Fin n → Y | r' < (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i)}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
      (MeasurableSet.iInter fun i : Fin n ↦
        (measurableSet_eq_fun ((Measure.measurable_rnDeriv P Q).comp (measurable_pi_apply i))
          measurable_const).compl.inter
        (measurableSet_eq_fun ((Measure.measurable_rnDeriv P Q).comp (measurable_pi_apply i))
          measurable_const).compl).inter
      (measurableSet_lt measurable_const (measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ hmg.comp (measurable_pi_apply i))))
    have hα_tendsto : Tendsto (fun n : ℕ ↦
        typeOneError (Measure.pi fun _ ↦ P) ((A n).indicator fun _ ↦ (1 : ℝ))) atTop (𝓝 0) := by
      have h_wlln := tendsto_pi_measure_sum_le P hmg hint_g hr'_lt
      have h_tr : Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin n ↦ P)
          {x : Fin n → Y | (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i) ≤ r'}).toReal) atTop (𝓝 0) :=
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_wlln
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tr
        (fun n ↦ typeOneError_nonneg _ (isRandomizedTest_indicator (hA_meas n))) fun n ↦ ?_
      rw [typeOneError_indicator _ (hA_meas n)]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      refine measure_mono_ae ((ae_rnDeriv_ne_zero_ne_top_pi n hPQ).mono fun x hx hxA ↦ ?_)
      simp only [mem_compl_iff, A, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq, not_and,
        not_lt] at hxA
      exact hxA (fun i ↦ hx i)
    filter_upwards [hα_tendsto.eventually (Iic_mem_nhds hε0), eventually_ge_atTop 1] with n hnα hn1
    have hmin_le : minTypeTwoError n ε P Q ≤
        typeTwoError (Measure.pi fun _ ↦ Q) ((A n).indicator fun _ ↦ (1 : ℝ)) :=
      minTypeTwoError_le (isRandomizedTest_indicator (hA_meas n)) hnα
    have hβ_le : (Measure.pi fun _ : Fin n ↦ Q) (A n) ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * r')) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      have hmeas_eq : (Measure.pi fun _ : Fin n ↦ Q) (A n) =
          ∫⁻ x, (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(Measure.pi fun _ : Fin n ↦ Q) := by
        simp [hA_meas n]
      rw [hmeas_eq]
      have h_pt : ∀ x : Fin n → Y, (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ) * r')) *
            ((∏ i : Fin n, P.rnDeriv Q (x i)) * (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) := by
        intro x
        by_cases hx : x ∈ A n
        · simp only [indicator_of_mem hx, mul_one]
          have hgood := hx.1
          have hsum := hx.2
          simp only [mem_iInter, mem_inter_iff, Set.mem_ofPred_eq] at hgood
          dsimp only [Set.mem_ofPred_eq] at hsum
          have hsum' : (n : ℝ) * r' < ∑ i : Fin n, g (x i) := by
            rwa [inv_mul_eq_div, lt_div_iff₀' hn_pos] at hsum
          have hexp_prod : ENNReal.ofReal (Real.exp ((n : ℝ) * r')) ≤
              ∏ i : Fin n, P.rnDeriv Q (x i) := by
            calc ENNReal.ofReal (Real.exp ((n : ℝ) * r'))
                ≤ ENNReal.ofReal (Real.exp (∑ i : Fin n, g (x i))) :=
                  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hsum'.le)
              _ = ∏ i : Fin n, ENNReal.ofReal (Real.exp (g (x i))) := by
                  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
              _ ≤ ∏ i : Fin n, P.rnDeriv Q (x i) :=
                  Finset.prod_le_prod fun i _ ↦ hexp_le (x i) (hgood i).1 (hgood i).2
          calc (1 : ℝ≥0∞)
              = ENNReal.ofReal (Real.exp (-(n : ℝ) * r')) *
                  ENNReal.ofReal (Real.exp ((n : ℝ) * r')) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
                simp
            _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * r')) * ∏ i : Fin n, P.rnDeriv Q (x i) :=
                mul_le_mul_of_nonneg_left hexp_prod zero_le
        · simp [indicator_of_notMem hx]
      have hm_ind : Measurable (fun x : Fin n → Y ↦
          (∏ i : Fin n, P.rnDeriv Q (x i)) * (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) :=
        (Finset.univ.measurable_prod fun i _ ↦
          (Measure.measurable_rnDeriv P Q).comp (measurable_pi_apply i)).mul
          (measurable_const.indicator (hA_meas n))
      calc ∫⁻ x, (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(Measure.pi fun _ : Fin n ↦ Q)
          ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(n : ℝ) * r')) *
              ((∏ i : Fin n, P.rnDeriv Q (x i)) * (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
              ∂(Measure.pi fun _ : Fin n ↦ Q) := lintegral_mono h_pt
        _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * r')) *
              ∫⁻ x, (∏ i : Fin n, P.rnDeriv Q (x i)) * (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
              ∂(Measure.pi fun _ : Fin n ↦ Q) := lintegral_const_mul _ hm_ind
        _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * r')) *
              ∫⁻ x, (A n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(Measure.pi fun _ : Fin n ↦ P) := by
            rw [← lintegral_pi_eq_lintegral_prod_rnDeriv n hPQ
              (measurable_const.indicator (hA_meas n))]
        _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * r')) * 1 := by
            rw [lintegral_indicator (hA_meas n)]
            simpa using mul_le_mul_of_nonneg_left (prob_le_one (μ := Measure.pi fun _ : Fin n ↦ P)
              (s := A n)) zero_le
        _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * r')) := mul_one _
    have hmin_real : minTypeTwoError n ε P Q ≤ Real.exp (-(n : ℝ) * r') := by
      refine hmin_le.trans ?_
      rw [typeTwoError_indicator _ (hA_meas n), ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1
        (by simpa [ENNReal.ofReal_toReal (measure_ne_top _ _)] using hβ_le)
    have hneg : ENNReal.ofReal ((n : ℝ) * r') ≤ negLogProb (minTypeTwoError n ε P Q) := by
      calc ENNReal.ofReal ((n : ℝ) * r')
          = negLogProb (Real.exp (-(n : ℝ) * r')) := by rw [neg_mul, negLogProb_exp_neg]
        _ ≤ negLogProb (minTypeTwoError n ε P Q) := negLogProb_anti hmin_real
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast] at hneg
    calc ENNReal.ofReal r
        ≤ ENNReal.ofReal r' := ENNReal.ofReal_le_ofReal hr_lt.le
      _ = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ENNReal.ofReal r') := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega))
            (ENNReal.natCast_ne_top n), one_mul]
      _ ≤ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q) :=
          mul_le_mul_of_nonneg_left hneg zero_le
  · have hnot : ¬ ∀ s, Q s = 0 → P s = 0 := fun h ↦ hPQ fun _ hs ↦ h _ hs
    push Not at hnot
    obtain ⟨B₀, hQB₀, hPB₀⟩ := hnot
    obtain ⟨B, hB₀B, hB_meas, hQB⟩ := exists_measurable_superset_of_null hQB₀
    have hPB_pos : 0 < P B := lt_of_lt_of_le (pos_iff_ne_zero.2 hPB₀) (measure_mono hB₀B)
    let A : ∀ n : ℕ, Set (Fin n → Y) := fun n ↦ ⋃ i : Fin n, (fun x : Fin n → Y ↦ x i) ⁻¹' B
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
      MeasurableSet.iUnion fun i ↦ hB_meas.preimage (measurable_pi_apply i)
    have hβ_zero : ∀ n,
        typeTwoError (Measure.pi fun _ ↦ Q) ((A n).indicator fun _ ↦ (1 : ℝ)) = 0 := by
      intro n
      rw [typeTwoError_indicator _ (hA_meas n)]
      have hQn : (Measure.pi fun _ : Fin n ↦ Q) (A n) = 0 :=
        measure_iUnion_null fun i ↦ by
          rw [← Measure.map_apply (measurable_pi_apply i) hB_meas,
            (measurePreserving_eval (fun _ : Fin n ↦ Q) i).map_eq, hQB]
      simp [hQn]
    have hα_tendsto : Tendsto (fun n : ℕ ↦
        typeOneError (Measure.pi fun _ ↦ P) ((A n).indicator fun _ ↦ (1 : ℝ))) atTop (𝓝 0) := by
      have h_pow : Tendsto (fun n : ℕ ↦ ((P Bᶜ).toReal) ^ n) atTop (𝓝 0) := by
        refine tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg ?_
        have hlt : P Bᶜ < 1 := by
          rw [← measure_univ (μ := P), ← measure_add_measure_compl hB_meas, add_comm]
          calc P Bᶜ = P Bᶜ + 0 := (add_zero _).symm
            _ < P Bᶜ + P B := ENNReal.add_lt_add_left (measure_ne_top P Bᶜ) hPB_pos
        simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
      refine h_pow.congr fun n ↦ ?_
      rw [typeOneError_indicator _ (hA_meas n)]
      have hcompl : (A n)ᶜ = Set.univ.pi fun _ : Fin n ↦ Bᶜ := by
        ext x; simp [A]
      rw [hcompl, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow]
    filter_upwards [hα_tendsto.eventually (Iic_mem_nhds hε0), eventually_ge_atTop 1] with n hnα hn1
    have hmin_le : minTypeTwoError n ε P Q ≤ 0 :=
      (minTypeTwoError_le (isRandomizedTest_indicator (hA_meas n)) hnα).trans_eq (hβ_zero n)
    rw [negLogProb_of_nonpos hmin_le,
      ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))]
    exact le_top

private lemma limsup_stein_le {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Filter.limsup
      (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q)) Filter.atTop ≤
      klDiv P Q := by
  rcases eq_or_ne (klDiv P Q) ⊤ with htop | htop
  · rw [htop]; exact le_top
  obtain ⟨hPQ, hint_llr⟩ := klDiv_ne_top_iff.1 htop
  have hkl_eq : ∫ y, llr P Q y ∂P = (klDiv P Q).toReal := by
    rw [toReal_klDiv hPQ hint_llr]; simp
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set r : ℝ := (klDiv P Q).toReal + (δ : ℝ) / 2
  have hr_gt : ∫ y, llr P Q y ∂P < r := by
    dsimp only [r]; rw [hkl_eq]; linarith [NNReal.coe_pos.2 hδ]
  have h_wlln := tendsto_pi_measure_le_sum P (measurable_llr P Q) hint_llr hr_gt
  have h1ε : 0 < (1 - ε) / 2 := by linarith
  have h_ev_wlln : ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n ↦ P)
        {x : Fin n → Y | r ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i)} ≤
        ENNReal.ofReal ((1 - ε) / 2) :=
    h_wlln.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 h1ε))
  have h_ev_log : ∀ᶠ n : ℕ in atTop,
      -Real.log ((1 - ε) / 2) / n ≤ (δ : ℝ) / 2 := by
    have ht : Tendsto (fun n : ℕ ↦ -Real.log ((1 - ε) / 2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact ht.eventually (Iic_mem_nhds (by positivity))
  have h_limsup : Filter.limsup
      (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q)) Filter.atTop ≤
      ENNReal.ofReal (r + (δ : ℝ) / 2) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h_ev_wlln, h_ev_log, eventually_ge_atTop 1] with n hn_wlln hn_log hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    let B : Set (Fin n → Y) := {x : Fin n → Y | (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i) < r}
    let B' : Set (Fin n → Y) := B ∩
      (⋂ i : Fin n, {x : Fin n → Y | P.rnDeriv Q (x i) ≠ 0} ∩
        {x : Fin n → Y | P.rnDeriv Q (x i) ≠ ⊤})
    have hB_meas : MeasurableSet B := measurableSet_lt (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ (measurable_llr P Q).comp (measurable_pi_apply i)))
      measurable_const
    have hB'_meas : MeasurableSet B' := hB_meas.inter
      (MeasurableSet.iInter fun i : Fin n ↦
        (measurableSet_eq_fun ((Measure.measurable_rnDeriv P Q).comp (measurable_pi_apply i))
          measurable_const).compl.inter
        (measurableSet_eq_fun ((Measure.measurable_rnDeriv P Q).comp (measurable_pi_apply i))
          measurable_const).compl)
    have hcompl_eq : Bᶜ = {x : Fin n → Y | r ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i)} := by
      ext x; simp [B]
    have h_low : (1 - ε) / 2 * Real.exp (-(n : ℝ) * r) ≤ minTypeTwoError n ε P Q := by
      refine le_minTypeTwoError hε0 fun T hT _ ↦ ?_
      have hint_T : Integrable T (Measure.pi fun _ : Fin n ↦ P) :=
        Integrable.of_mem_Icc 0 1 hT.1.aemeasurable (ae_of_all _ hT.2)
      have h1_sub : 1 - ε ≤ ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ P) := by
        rw [← one_sub_typeOneError _ hT]; linarith
      have hsplit : ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ P) =
          (∫ x in B, T x ∂(Measure.pi fun _ : Fin n ↦ P)) +
          (∫ x in Bᶜ, T x ∂(Measure.pi fun _ : Fin n ↦ P)) :=
        (integral_add_compl hB_meas hint_T).symm
      have hBc_le : ∫ x in Bᶜ, T x ∂(Measure.pi fun _ : Fin n ↦ P) ≤ (1 - ε) / 2 := by
        have h1 : ∫ x in Bᶜ, T x ∂(Measure.pi fun _ : Fin n ↦ P) ≤
            ∫ _ in Bᶜ, (1 : ℝ) ∂(Measure.pi fun _ : Fin n ↦ P) :=
          setIntegral_mono_on hint_T.integrableOn (integrableOn_const (C := (1 : ℝ))) hB_meas.compl
            fun x _ ↦ (hT.2 x).2
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h1
        refine h1.trans ?_
        rw [hcompl_eq, ← ENNReal.toReal_ofReal h1ε.le]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hn_wlln
      have hB_ge : (1 - ε) / 2 ≤ ∫ x in B, T x ∂(Measure.pi fun _ : Fin n ↦ P) := by linarith
      have h_pt : ∀ x : Fin n → Y,
          (∏ i : Fin n, P.rnDeriv Q (x i)) * B'.indicator (fun z ↦ ENNReal.ofReal (T z)) x ≤
            ENNReal.ofReal (Real.exp ((n : ℝ) * r)) * ENNReal.ofReal (T x) := by
        intro x
        by_cases hx : x ∈ B'
        · have hxB : (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i) < r := hx.1
          have hgood := hx.2
          rw [indicator_of_mem hx]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          simp only [mem_iInter, mem_inter_iff, Set.mem_ofPred_eq] at hgood
          have hsum : ∑ i : Fin n, llr P Q (x i) < (n : ℝ) * r := by
            rwa [inv_mul_eq_div, div_lt_iff₀' hn_pos] at hxB
          have hprod_eq : ∏ i : Fin n, P.rnDeriv Q (x i) =
              ENNReal.ofReal (Real.exp (∑ i : Fin n, llr P Q (x i))) := by
            rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [llr_def, Real.exp_log (ENNReal.toReal_pos (hgood i).1 (hgood i).2),
              ENNReal.ofReal_toReal (hgood i).2]
          rw [hprod_eq]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hsum.le)
        · simp [indicator_of_notMem hx]
      have hB_enn : ENNReal.ofReal ((1 - ε) / 2) ≤
          ENNReal.ofReal (Real.exp ((n : ℝ) * r)) *
            ENNReal.ofReal (typeTwoError (Measure.pi fun _ ↦ Q) T) := by
        calc ENNReal.ofReal ((1 - ε) / 2)
            ≤ ENNReal.ofReal (∫ x in B, T x ∂(Measure.pi fun _ : Fin n ↦ P)) :=
              ENNReal.ofReal_le_ofReal hB_ge
          _ = ∫⁻ x in B, ENNReal.ofReal (T x) ∂(Measure.pi fun _ : Fin n ↦ P) :=
              ofReal_integral_eq_lintegral_ofReal hint_T.integrableOn
                (ae_of_all _ fun x ↦ (hT.2 x).1)
          _ = ∫⁻ x, B'.indicator (fun z ↦ ENNReal.ofReal (T z)) x
                ∂(Measure.pi fun _ : Fin n ↦ P) := by
              rw [← lintegral_indicator hB_meas]
              refine lintegral_congr_ae ((ae_rnDeriv_ne_zero_ne_top_pi n hPQ).mono fun x hx ↦ ?_)
              by_cases hxB : x ∈ B
              · have hxB' : x ∈ B' := ⟨hxB, by simpa using hx⟩
                rw [indicator_of_mem hxB, indicator_of_mem hxB']
              · have hxnot : x ∉ B' := fun h ↦ hxB h.1
                rw [indicator_of_notMem hxB, indicator_of_notMem hxnot]
          _ = ∫⁻ x, (∏ i : Fin n, P.rnDeriv Q (x i)) *
                B'.indicator (fun z ↦ ENNReal.ofReal (T z)) x
                ∂(Measure.pi fun _ : Fin n ↦ Q) :=
              lintegral_pi_eq_lintegral_prod_rnDeriv n hPQ (hT.1.ennreal_ofReal.indicator hB'_meas)
          _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * r)) * ENNReal.ofReal (T x)
                ∂(Measure.pi fun _ : Fin n ↦ Q) := lintegral_mono h_pt
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * r)) *
                ∫⁻ x, ENNReal.ofReal (T x) ∂(Measure.pi fun _ : Fin n ↦ Q) :=
              lintegral_const_mul _ hT.1.ennreal_ofReal
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * r)) *
                ENNReal.ofReal (typeTwoError (Measure.pi fun _ ↦ Q) T) := by
              have hint_Q : Integrable T (Measure.pi fun _ : Fin n ↦ Q) :=
                Integrable.of_mem_Icc 0 1 hT.1.aemeasurable (ae_of_all _ hT.2)
              rw [typeTwoError_def,
                ofReal_integral_eq_lintegral_ofReal hint_Q (ae_of_all _ fun x ↦ (hT.2 x).1)]
      have hβ_nn : 0 ≤ typeTwoError (Measure.pi fun _ ↦ Q) T :=
        integral_nonneg fun x ↦ (hT.2 x).1
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le hβ_nn)] at hB_enn
      calc (1 - ε) / 2 * Real.exp (-(n : ℝ) * r)
          = (1 - ε) / 2 * (Real.exp ((n : ℝ) * r))⁻¹ := by rw [← Real.exp_neg]; ring_nf
        _ ≤ typeTwoError (Measure.pi fun _ ↦ Q) T := by
            rw [mul_inv_le_iff₀ (Real.exp_pos _), mul_comm]
            exact hB_enn
    have hneg_le : negLogProb (minTypeTwoError n ε P Q) ≤
        ENNReal.ofReal ((n : ℝ) * (r + (δ : ℝ) / 2)) := by
      have hpos_low : 0 < (1 - ε) / 2 * Real.exp (-(n : ℝ) * r) :=
        mul_pos h1ε (Real.exp_pos _)
      refine (negLogProb_anti h_low).trans ?_
      rw [negLogProb_of_pos hpos_low,
        Real.log_mul h1ε.ne' (Real.exp_pos _).ne', Real.log_exp]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : -Real.log ((1 - ε) / 2) ≤ (n : ℝ) * ((δ : ℝ) / 2) := by
        rwa [div_le_iff₀' hn_pos] at hn_log
      linarith
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast] at hneg_le
    calc (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q)
        ≤ (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ENNReal.ofReal (r + (δ : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hneg_le zero_le
      _ = ENNReal.ofReal (r + (δ : ℝ) / 2) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega))
            (ENNReal.natCast_ne_top n), one_mul]
  refine h_limsup.trans ?_
  have hr_eq : r + (δ : ℝ) / 2 = (klDiv P Q).toReal + (δ : ℝ) := by simp [r]; ring
  rw [hr_eq, ENNReal.ofReal_add ENNReal.toReal_nonneg δ.coe_nonneg,
    ENNReal.ofReal_toReal htop, ENNReal.ofReal_coe_nnreal]

/-- **Stein's lemma (asymptotic rate convergence)**: for any probability measures $P, Q$ and any
type-I error threshold $\varepsilon \in (0, 1)$,
$\lim_{n \to \infty} \frac{1}{n} \mathrm{negLogProb}(\beta_n^*(\varepsilon \mid P \Vert Q)) =
D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem tendsto_minTypeTwoError_eq_klDiv (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q))
      Filter.atTop (𝓝 (klDiv P Q)) := by
  let u : ℕ → ℝ≥0∞ := fun n ↦ (n : ℝ≥0∞)⁻¹ * negLogProb (minTypeTwoError n ε P Q)
  change Tendsto u Filter.atTop (𝓝 (klDiv P Q))
  have hge : klDiv P Q ≤ Filter.liminf u Filter.atTop := by
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨r, -, hcr, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
    exact hcr.trans_le (liminf_stein_ge_of_lt hε.1 hr_lt)
  have htop_le : Filter.limsup u Filter.atTop ≤ klDiv P Q := limsup_stein_le hε.1.le hε.2
  exact tendsto_of_le_liminf_of_limsup_le hge htop_le

/-- **Direct Stein exponent theorem**: for any probability measures $P, Q$,
$B(P \Vert Q) = D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem steinExponent_eq_klDiv (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    steinExponent P Q = klDiv P Q := by
  rw [steinExponent_def]
  refine le_antisymm ?_
    (le_iInf₂ fun ε hε ↦ (tendsto_minTypeTwoError_eq_klDiv P Q hε).liminf_eq.ge)
  have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  exact (iInf₂_le (1 / 2 : ℝ) hmem).trans_eq
    (tendsto_minTypeTwoError_eq_klDiv P Q hmem).liminf_eq

/-- **Strong-converse Stein exponent theorem**: for any probability measures $P, Q$,
$B^*(P \Vert Q) = D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem strongConverseSteinExponent_eq_klDiv (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    strongConverseSteinExponent P Q = klDiv P Q := by
  rw [strongConverseSteinExponent_def]
  refine le_antisymm
    (iSup₂_le fun ε hε ↦ (tendsto_minTypeTwoError_eq_klDiv P Q hε).limsup_eq.le) ?_
  have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  exact le_iSup₂_of_le (1 / 2 : ℝ) hmem
    (tendsto_minTypeTwoError_eq_klDiv P Q hmem).limsup_eq.ge

end SteinLemma

end PaperLib.InformationTheory
