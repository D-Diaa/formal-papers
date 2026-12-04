module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Order.Partition.Finpartition
public import TauCeti.Probability.Process.PathLaw.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Binary Hypothesis Testing, the Chernoff–Stein Exponent, and Ergodic Likelihood-Ratio Tests

Non-asymptotic and asymptotic binary hypothesis testing on finite alphabets and one-sided shift
spaces under standard Lean axioms:

- `InformationTheory.pmfMissError`, `InformationTheory.pmfFalseAlarm`,
  `InformationTheory.optFalseAlarm`, `InformationTheory.llrAcceptSet`, and
  `InformationTheory.llr_falseAlarm_le_exp_neg`: Type-I/Type-II error probabilities, conservation
  under identical laws, finite Neyman–Pearson attainment, and exponential false-alarm decay.
- `InformationTheory.klDiv_toMeasure_ne_top_iff`, `InformationTheory.toReal_klDiv_toMeasure`,
  `InformationTheory.eventually_optFalseAlarm_pi_le_exp`,
  `InformationTheory.eventually_mul_exp_le_optFalseAlarm_pi`, and
  `InformationTheory.chernoff_stein_exponent`: the Chernoff–Stein exponent `KL(p ‖ q)`.
- `InformationTheory.prefixPMF`, `InformationTheory.backwardCondProb`,
  `InformationTheory.ae_tendsto_prefix_llr_of_backward_cond`,
  `InformationTheory.ae_tendsto_prefix_llr_infinitePi`,
  `InformationTheory.tendsto_klDiv_prefixPMF_infinitePi_div`,
  `InformationTheory.ergodic_llr_test_errors_tendsto`,
  `InformationTheory.ergodic_llr_test_infinitePi_errors_tendsto`,
  `InformationTheory.ergodic_shift_infinitePi`, and
  `InformationTheory.exists_bool_bernoulli_stein_witness`: Barron's relative-entropy ergodic
  theorem, ergodic likelihood-ratio testing, and Bernoulli shift witnesses on `Bool`.

## Main declarations

- `InformationTheory.pmfMissError`, `InformationTheory.pmfFalseAlarm`,
  `InformationTheory.optFalseAlarm`, `InformationTheory.llrAcceptSet`
- `InformationTheory.llr_falseAlarm_le_exp_neg`, `InformationTheory.chernoff_stein_exponent`
- `InformationTheory.prefixPMF`, `InformationTheory.backwardCondProb`,
  `InformationTheory.ae_tendsto_prefix_llr_of_backward_cond`,
  `InformationTheory.ae_tendsto_prefix_llr_infinitePi`,
  `InformationTheory.ergodic_llr_test_errors_tendsto`
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace InformationTheory

section FalseAlarmGeneral

variable {X : Type*}

/-- Type-II false-alarm probability $\sum_{x \in A} Q(x)$ under a reference law $Q$. -/
noncomputable def pmfFalseAlarm (Q : PMF X) (A : Finset X) : ℝ := ∑ x ∈ A, (Q x).toReal

/-- Definitional expansion of `pmfFalseAlarm`. -/
lemma pmfFalseAlarm_def (Q : PMF X) (A : Finset X) :
    pmfFalseAlarm Q A = ∑ x ∈ A, (Q x).toReal := by rfl

/-- The empty acceptance region incurs zero false-alarm error. -/
@[simp, grind =] lemma pmfFalseAlarm_empty (Q : PMF X) : pmfFalseAlarm Q ∅ = 0 := by
  simp [pmfFalseAlarm_def]

/-- False-alarm probability is nonnegative. -/
lemma pmfFalseAlarm_nonneg (Q : PMF X) (A : Finset X) : 0 ≤ pmfFalseAlarm Q A :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- False-alarm probability is at most $1$. -/
lemma pmfFalseAlarm_le_one (Q : PMF X) (A : Finset X) : pmfFalseAlarm Q A ≤ 1 := by
  rw [pmfFalseAlarm_def, ← ENNReal.toReal_sum fun x _ ↦ Q.apply_ne_top x]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (((sum_le_tsum A).trans_eq Q.tsum_coe).trans_eq ENNReal.ofReal_one.symm)

/-- False-alarm probability is monotone in the acceptance region $A$. -/
lemma pmfFalseAlarm_mono (Q : PMF X) : Monotone (pmfFalseAlarm Q) :=
  fun _ _ hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ ENNReal.toReal_nonneg

end FalseAlarmGeneral

section BinaryTestingFintype

variable {X : Type*} [Fintype X]

/-- Accepting the entire finite space $X$ incurs false-alarm error $1$. -/
@[simp, grind =] lemma pmfFalseAlarm_univ (Q : PMF X) : pmfFalseAlarm Q Finset.univ = 1 :=
  PMF.sum_toReal_eq_one Q

/-- Type-I miss probability $\sum_{x \notin A} P(x)$ under $P$ for an acceptance set $A$. -/
noncomputable def pmfMissError (P : PMF X) (A : Finset X) : ℝ := by
  classical exact ∑ x ∈ Aᶜ, (P x).toReal

/-- Complement-sum representation of `pmfMissError` for any `DecidableEq X` instance. -/
lemma pmfMissError_def [DecidableEq X] (P : PMF X) (A : Finset X) :
    pmfMissError P A = ∑ x ∈ Aᶜ, (P x).toReal := by
  unfold pmfMissError; congr 1; ext x; simp

/-- Conservation of total probability between miss error and acceptance mass under $P$. -/
theorem pmfMissError_add_sum_eq_one (P : PMF X) (A : Finset X) :
    pmfMissError P A + ∑ x ∈ A, (P x).toReal = 1 := by
  classical rw [pmfMissError_def, Finset.sum_compl_add_sum, PMF.sum_toReal_eq_one]

/-- Expresses `pmfMissError` as $1 - \sum_{x \in A} P(x)$. -/
theorem pmfMissError_eq_one_sub (P : PMF X) (A : Finset X) :
    pmfMissError P A = 1 - ∑ x ∈ A, (P x).toReal := by
  linarith [pmfMissError_add_sum_eq_one P A]

/-- Accepting the entire space $X$ incurs zero miss error. -/
@[simp, grind =] lemma pmfMissError_univ (P : PMF X) : pmfMissError P Finset.univ = 0 := by
  rw [pmfMissError_eq_one_sub, PMF.sum_toReal_eq_one, sub_self]

/-- Accepting the empty set incurs miss error $1$. -/
@[simp, grind =] lemma pmfMissError_empty (P : PMF X) : pmfMissError P ∅ = 1 := by
  rw [pmfMissError_eq_one_sub, Finset.sum_empty, sub_zero]

/-- Miss error is nonnegative. -/
lemma pmfMissError_nonneg (P : PMF X) (A : Finset X) : 0 ≤ pmfMissError P A := by
  classical rw [pmfMissError_def]; exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Miss error is at most $1$. -/
lemma pmfMissError_le_one (P : PMF X) (A : Finset X) : pmfMissError P A ≤ 1 := by
  linarith [pmfMissError_add_sum_eq_one P A,
    Finset.sum_nonneg fun (x : X) (_ : x ∈ A) ↦ ENNReal.toReal_nonneg (a := P x)]

/-- Enlarging the acceptance region $A$ decreases or preserves miss error. -/
lemma pmfMissError_antitone (P : PMF X) : Antitone (pmfMissError P) := fun A B hAB ↦ by
  rw [pmfMissError_eq_one_sub, pmfMissError_eq_one_sub]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hAB
    fun (x : X) _ _ ↦ ENNReal.toReal_nonneg (a := P x)
  linarith

/-- Identical-law impossibility: when $P = Q$, miss and false-alarm errors sum to $1$. -/
@[simp, grind =] theorem pmfMissError_add_pmfFalseAlarm_self (P : PMF X) (A : Finset X) :
    pmfMissError P A + pmfFalseAlarm P A = 1 := pmfMissError_add_sum_eq_one P A

/-- Optimal Type-II false-alarm probability $\beta^*(P, Q, \alpha)$ at miss level $\alpha$. -/
noncomputable def optFalseAlarm (P Q : PMF X) (α : ℝ) : ℝ :=
  sInf (pmfFalseAlarm Q '' {A : Finset X | pmfMissError P A ≤ α})

/-- Definitional expansion of `optFalseAlarm`. -/
lemma optFalseAlarm_def (P Q : PMF X) (α : ℝ) :
    optFalseAlarm P Q α = sInf (pmfFalseAlarm Q '' {A : Finset X | pmfMissError P A ≤ α}) := by rfl

/-- On a finite alphabet, for $\alpha \ge 0$, `optFalseAlarm P Q α` is attained by a set $A$. -/
theorem exists_isLeast_optFalseAlarm (P Q : PMF X) {α : ℝ} (hα : 0 ≤ α) :
    ∃ A : Finset X, pmfMissError P A ≤ α ∧ pmfFalseAlarm Q A = optFalseAlarm P Q α ∧
      IsLeast (pmfFalseAlarm Q '' {B : Finset X | pmfMissError P B ≤ α})
        (optFalseAlarm P Q α) := by
  classical
  let S : Set ℝ := pmfFalseAlarm Q '' {B : Finset X | pmfMissError P B ≤ α}
  have hl : IsLeast S (sInf S) :=
    (Set.Finite.isClosed (Set.toFinite S)).isLeast_csInf
      ⟨pmfFalseAlarm Q Finset.univ, Finset.univ, by simp [hα], rfl⟩
      ⟨0, fun _ ⟨B, _, hB⟩ ↦ hB ▸ pmfFalseAlarm_nonneg Q B⟩
  rcases hl.1 with ⟨A, hA, hQA⟩; exact ⟨A, hA, hQA, hl⟩

/-- Any acceptance region $A$ with miss error at most $\alpha$ upper-bounds `optFalseAlarm`. -/
lemma optFalseAlarm_le_of_pmfMissError_le (P Q : PMF X) {α : ℝ} {A : Finset X}
    (hA : pmfMissError P A ≤ α) : optFalseAlarm P Q α ≤ pmfFalseAlarm Q A := by
  have hα := (pmfMissError_nonneg P A).trans hA
  exact (exists_isLeast_optFalseAlarm P Q hα).choose_spec.2.2.2 ⟨A, hA, rfl⟩

/-- Universal lower-bound characterization of `optFalseAlarm P Q α` for $\alpha \ge 0$. -/
theorem le_optFalseAlarm_iff (P Q : PMF X) {α c : ℝ} (hα : 0 ≤ α) :
    c ≤ optFalseAlarm P Q α ↔ ∀ A : Finset X, pmfMissError P A ≤ α → c ≤ pmfFalseAlarm Q A := by
  obtain ⟨A₀, hA₀, hQA₀, hl⟩ := exists_isLeast_optFalseAlarm P Q hα
  exact ⟨fun hc A hA ↦ hc.trans (hl.2 ⟨A, hA, rfl⟩), fun h ↦ hQA₀ ▸ h A₀ hA₀⟩

/-- `optFalseAlarm` is nonnegative for all $\alpha \in \mathbb{R}$. -/
lemma optFalseAlarm_nonneg (P Q : PMF X) (α : ℝ) : 0 ≤ optFalseAlarm P Q α :=
  Real.sInf_nonneg fun _ ⟨A, _, hA⟩ ↦ hA ▸ pmfFalseAlarm_nonneg Q A

/-- `optFalseAlarm` is bounded above by $1$ for all $\alpha \in \mathbb{R}$. -/
lemma optFalseAlarm_le_one (P Q : PMF X) (α : ℝ) : optFalseAlarm P Q α ≤ 1 := by
  by_cases hα : 0 ≤ α
  · simpa using optFalseAlarm_le_of_pmfMissError_le P Q (A := Finset.univ) (by simp [hα])
  · have hemp : (pmfFalseAlarm Q '' {A : Finset X | pmfMissError P A ≤ α}) = ∅ := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨A, hA, _⟩ ↦ hα ((pmfMissError_nonneg P A).trans hA)
    rw [optFalseAlarm_def, hemp, Real.sInf_empty]; exact zero_le_one

/-- When $P = Q$ and $\alpha \ge 0$, $\beta^*(P, P, \alpha) \ge 1 - \alpha$. -/
theorem optFalseAlarm_self_ge (P : PMF X) {α : ℝ} (hα : 0 ≤ α) : 1 - α ≤ optFalseAlarm P P α :=
  (le_optFalseAlarm_iff P P hα).mpr fun A hA ↦ by
    linarith [pmfMissError_add_pmfFalseAlarm_self P A]

/-- If $\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$ and $0 \le \alpha < 1$, then
$\beta^*(P, Q, \alpha) > 0$. -/
theorem optFalseAlarm_pos {P Q : PMF X} (hPQ : ∀ x ∈ P.support, Q x ≠ 0) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) : 0 < optFalseAlarm P Q α := by
  obtain ⟨A, hA, hQA, -⟩ := exists_isLeast_optFalseAlarm P Q hα0
  rw [← hQA, pmfFalseAlarm_def]
  have hsumP : 0 < ∑ x ∈ A, (P x).toReal := by linarith [pmfMissError_add_sum_eq_one P A]
  obtain ⟨x, hxA, hxP⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hsumP
  have hxs : x ∈ P.support := (PMF.mem_support_iff P x).mpr fun h0 ↦ by simp [h0] at hxP
  exact (ENNReal.toReal_pos (hPQ x hxs) (Q.apply_ne_top x)).trans_le
    (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hxA)

/-- Log-likelihood-ratio acceptance set $\{x \in X : e^\tau Q(x) < P(x)\}$. -/
noncomputable def llrAcceptSet (P Q : PMF X) (τ : ℝ) : Finset X := by
  classical exact Finset.univ.filter fun x ↦ Real.exp τ * (Q x).toReal < (P x).toReal

/-- Definitional expansion of `llrAcceptSet`. -/
lemma llrAcceptSet_def (P Q : PMF X) (τ : ℝ) :
    llrAcceptSet P Q τ =
      by classical exact Finset.univ.filter fun x ↦ Real.exp τ * (Q x).toReal < (P x).toReal := by
  rfl

/-- Membership characterization for `llrAcceptSet`. -/
@[simp, grind =] lemma mem_llrAcceptSet_iff {P Q : PMF X} {τ : ℝ} {x : X} :
    x ∈ llrAcceptSet P Q τ ↔ Real.exp τ * (Q x).toReal < (P x).toReal := by
  unfold llrAcceptSet; classical simp

/-- Change-of-measure false-alarm bound $Q(\{x : e^\tau Q(x) < P(x)\}) \le e^{-\tau}$. -/
theorem llr_falseAlarm_le_exp_neg (P Q : PMF X) (τ : ℝ) :
    pmfFalseAlarm Q (llrAcceptSet P Q τ) ≤ Real.exp (-τ) := by
  rw [pmfFalseAlarm_def]
  have hpt : ∀ x ∈ llrAcceptSet P Q τ,
      (Q x).toReal ≤ Real.exp (-τ) * (P x).toReal := fun x hx ↦ by
    have hmul := mul_le_mul_of_nonneg_left (mem_llrAcceptSet_iff.mp hx).le (Real.exp_pos (-τ)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  calc ∑ x ∈ llrAcceptSet P Q τ, (Q x).toReal
      ≤ ∑ x ∈ llrAcceptSet P Q τ, Real.exp (-τ) * (P x).toReal := Finset.sum_le_sum hpt
    _ = Real.exp (-τ) * ∑ x ∈ llrAcceptSet P Q τ, (P x).toReal := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-τ) * ∑ x : X, (P x).toReal :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg) (Real.exp_pos _).le
    _ = Real.exp (-τ) := by rw [PMF.sum_toReal_eq_one, mul_one]

end BinaryTestingFintype

section FiniteKLFinite

variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- On a finite measurable singleton space, `klDiv p.toMeasure q.toMeasure ≠ ⊤` holds if and only
if $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$. -/
theorem klDiv_toMeasure_ne_top_iff (p q : PMF X) :
    klDiv p.toMeasure q.toMeasure ≠ ⊤ ↔ ∀ x ∈ p.support, q x ≠ 0 := by
  rw [klDiv_ne_top_iff]
  refine ⟨fun ⟨hac, _⟩ x hx hq0 ↦ ?_, fun hsupp ↦ ⟨?_, Integrable.of_finite⟩⟩
  · have hq_m : q.toMeasure {x} = 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hq0]
    have hp_m : p.toMeasure {x} = 0 := hac hq_m
    rw [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp_m
    exact (p.mem_support_iff x).mp hx hp_m
  · refine Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_
    rw [p.toMeasure_apply_eq_zero_iff hs, Set.disjoint_left]; intro x hxp hxs
    refine hsupp x hxp ?_
    rw [← q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    exact measure_mono_null (Set.singleton_subset_iff.mpr hxs) hqs

private lemma pi_llr_eq_sum_of_toReal_ne_zero {p q : PMF X}
    (hkl : klDiv p.toMeasure q.toMeasure ≠ ⊤) {n : ℕ} {u : Fin n → X}
    (hu : (PMF.pi (fun _ : Fin n ↦ p) u).toReal ≠ 0) :
    0 < (PMF.pi (fun _ : Fin n ↦ p) u).toReal ∧ 0 < (PMF.pi (fun _ : Fin n ↦ q) u).toReal ∧
      Real.log ((PMF.pi (fun _ : Fin n ↦ p) u).toReal / (PMF.pi (fun _ : Fin n ↦ q) u).toReal) =
        ∑ i : Fin n, Real.log ((p (u i)).toReal / (q (u i)).toReal) := by
  have hsupp := (klDiv_toMeasure_ne_top_iff p q).mp hkl
  have hp_ne : PMF.pi (fun _ : Fin n ↦ p) u ≠ 0 := fun h0 ↦ hu (by simp [h0])
  have hi_p (i : Fin n) : p (u i) ≠ 0 := by
    have hm : u ∈ (PMF.pi fun _ : Fin n ↦ p).support := (PMF.mem_support_iff _ _).mpr hp_ne
    rw [PMF.support_pi] at hm; exact (p.mem_support_iff _).mp (hm i (Set.mem_univ i))
  have hi_q (i : Fin n) : q (u i) ≠ 0 := hsupp (u i) ((p.mem_support_iff _).mpr (hi_p i))
  have hq_ne : PMF.pi (fun _ : Fin n ↦ q) u ≠ 0 := by
    rw [PMF.pi_apply]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hi_q i
  refine ⟨ENNReal.toReal_pos hp_ne (PMF.apply_ne_top _ _),
    ENNReal.toReal_pos hq_ne (PMF.apply_ne_top _ _), ?_⟩
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.prod_div_distrib, Real.log_prod fun i _ ↦ div_ne_zero
      (ENNReal.toReal_pos (hi_p i) (p.apply_ne_top _)).ne'
      (ENNReal.toReal_pos (hi_q i) (q.apply_ne_top _)).ne']

end FiniteKLFinite

section ChernoffStein

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Explicit finite-sum formula for `(klDiv p.toMeasure q.toMeasure).toReal` when finite. -/
theorem toReal_klDiv_toMeasure {p q : PMF X} (hkl : klDiv p.toMeasure q.toMeasure ≠ ⊤) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ x : X, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  have hac := (klDiv_ne_top_iff.mp hkl).1
  have hsupp := (klDiv_toMeasure_ne_top_iff p q).mp hkl
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp_r : p.toMeasure.real {x} = (p x).toReal := by
    rw [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x)]
  have hq_r : q.toMeasure.real {x} = (q x).toReal := by
    rw [Measure.real, q.toMeasure_apply_singleton x (measurableSet_singleton x)]
  rw [smul_eq_mul, hp_r]
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hqx : q.toMeasure {x} ≠ 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
      exact hsupp x ((p.mem_support_iff x).mpr hpx)
    rw [Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure x hqx
      (measure_ne_top _ _), hp_r, hq_r]

private lemma sum_pi_centered_sq {Y : Type*} [Fintype Y] {w d : Y → ℝ}
    (hw : ∑ x : Y, w x = 1) (hd : ∑ x : Y, w x * d x = 0) (n : ℕ) :
    ∑ u : Fin n → Y, (∏ i : Fin n, w (u i)) * (∑ i : Fin n, d (u i)) ^ 2 =
      (n : ℝ) * ∑ x : Y, w x * (d x) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ Y), Fintype.sum_prod_type]
    have hp1 : ∑ v : Fin n → Y, ∏ j : Fin n, w (v j) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Y) ↦ w x)]; simp [hw]
    have hstep (a : Y) (v : Fin n → Y) :
        (∏ i : Fin (n + 1), w (Fin.consEquiv (fun _ ↦ Y) (a, v) i)) *
          (∑ i : Fin (n + 1), d (Fin.consEquiv (fun _ ↦ Y) (a, v) i)) ^ 2 =
        (w a * (d a) ^ 2) * (∏ j : Fin n, w (v j)) +
          (w a * d a) * (2 * ((∏ j : Fin n, w (v j)) * ∑ j : Fin n, d (v j))) +
          w a * ((∏ j : Fin n, w (v j)) * (∑ j : Fin n, d (v j)) ^ 2) := by
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]; ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, mul_one, ih,
      ← Finset.sum_mul, hd, zero_mul, hw, one_mul, Nat.cast_add, Nat.cast_one]; ring

private lemma pmf_pi_chebyshev {Y : Type*} [Fintype Y] (p : PMF Y) (f : Y → ℝ)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (S : Finset (Fin n → Y))
    (hS : ∀ u ∈ S, (PMF.pi (fun _ : Fin n ↦ p) u).toReal ≠ 0 →
      (n : ℝ) * ε ≤ |(∑ i : Fin n, f (u i)) - (n : ℝ) * ∑ x : Y, (p x).toReal * f x|) :
    ∑ u ∈ S, (PMF.pi (fun _ : Fin n ↦ p) u).toReal ≤
      (∑ x : Y, (p x).toReal * (f x - ∑ y : Y, (p y).toReal * f y) ^ 2) / ((n : ℝ) * ε ^ 2) := by
  let μ : ℝ := ∑ x : Y, (p x).toReal * f x
  let v : ℝ := ∑ x : Y, (p x).toReal * (f x - μ) ^ 2
  have hw : ∑ x : Y, (p x).toReal = 1 := PMF.sum_toReal_eq_one p
  have hd : ∑ x : Y, (p x).toReal * (f x - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]; exact sub_self μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt : ∀ u ∈ S, (PMF.pi (fun _ : Fin n ↦ p) u).toReal * ((n : ℝ) * ε) ^ 2 ≤
      (∏ i : Fin n, (p (u i)).toReal) * (∑ i : Fin n, (f (u i) - μ)) ^ 2 := fun u hu ↦ by
    have hprod : (PMF.pi (fun _ : Fin n ↦ p) u).toReal = ∏ i : Fin n, (p (u i)).toReal := by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
    by_cases h0 : (PMF.pi (fun _ : Fin n ↦ p) u).toReal = 0
    · rw [← hprod, h0, zero_mul, zero_mul]
    · rw [← hprod]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hsub : ∑ i : Fin n, (f (u i) - μ) = (∑ i : Fin n, f (u i)) - (n : ℝ) * μ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsub, ← sq_abs ((∑ i : Fin n, f (u i)) - (n : ℝ) * μ)]
      exact pow_le_pow_left₀ (by positivity) (hS u hu h0) 2
  have hsum_le : (∑ u ∈ S, (PMF.pi (fun _ : Fin n ↦ p) u).toReal) * ((n : ℝ) * ε) ^ 2 ≤
      (n : ℝ) * v := by
    calc (∑ u ∈ S, (PMF.pi (fun _ : Fin n ↦ p) u).toReal) * ((n : ℝ) * ε) ^ 2
        = ∑ u ∈ S, (PMF.pi (fun _ : Fin n ↦ p) u).toReal * ((n : ℝ) * ε) ^ 2 :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ u ∈ S, (∏ i : Fin n, (p (u i)).toReal) * (∑ i : Fin n, (f (u i) - μ)) ^ 2 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ u : Fin n → Y, (∏ i : Fin n, (p (u i)).toReal) * (∑ i : Fin n, (f (u i) - μ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (sq_nonneg _)
      _ = (n : ℝ) * v := sum_pi_centered_sq hw hd n
  rw [le_div_iff₀ (by positivity)]
  calc (∑ u ∈ S, (PMF.pi (fun _ : Fin n ↦ p) u).toReal) * ((n : ℝ) * ε ^ 2)
      = ((∑ u ∈ S, (PMF.pi (fun _ : Fin n ↦ p) u).toReal) * ((n : ℝ) * ε) ^ 2) / (n : ℝ) := by
          field_simp [hn_pos.ne']
    _ ≤ ((n : ℝ) * v) / (n : ℝ) := div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ = v := mul_div_cancel_left₀ v hn_pos.ne'

/-- **Chernoff–Stein achievability upper bound**: for $\alpha > 0$ and $\varepsilon > 0$,
$\beta^*(p^{\otimes n}, q^{\otimes n}, \alpha) \le e^{-n(D - \varepsilon)}$ eventually. -/
theorem eventually_optFalseAlarm_pi_le_exp {p q : PMF X}
    (hkl : klDiv p.toMeasure q.toMeasure ≠ ⊤) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      optFalseAlarm (PMF.pi fun _ : Fin n ↦ p) (PMF.pi fun _ : Fin n ↦ q) α ≤
        Real.exp (-(n : ℝ) * ((klDiv p.toMeasure q.toMeasure).toReal - ε)) := by
  let D : ℝ := (klDiv p.toMeasure q.toMeasure).toReal
  let f : X → ℝ := fun x ↦ Real.log ((p x).toReal / (q x).toReal)
  have hmean : ∑ x : X, (p x).toReal * f x = D := (toReal_klDiv_toMeasure hkl).symm
  let v : ℝ := ∑ x : X, (p x).toReal * (f x - ∑ y : X, (p y).toReal * f y) ^ 2
  have hv0 : Tendsto (fun n : ℕ ↦ v / ((n : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (v / ε ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 ((v / ε ^ 2) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring
  filter_upwards [eventually_ge_atTop 1, hv0.eventually (ge_mem_nhds hα)] with n hn hvn
  classical
  let Pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ p
  let Qₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ q
  let Aₙ : Finset (Fin n → X) := llrAcceptSet Pₙ Qₙ ((n : ℝ) * (D - ε))
  have hmiss : pmfMissError Pₙ Aₙ ≤ α := by
    rw [pmfMissError_def]
    refine (pmf_pi_chebyshev p f hn hε Aₙᶜ fun u hu hPu0 ↦ ?_).trans hvn
    have hnot : ¬ Real.exp ((n : ℝ) * (D - ε)) * (Qₙ u).toReal < (Pₙ u).toReal := by
      simpa [Aₙ, mem_llrAcceptSet_iff] using Finset.mem_compl.mp hu
    obtain ⟨hPu_pos, hQu_pos, hlog⟩ := pi_llr_eq_sum_of_toReal_ne_zero hkl hPu0
    have hdiv_le := (div_le_iff₀ hQu_pos).mpr (not_lt.mp hnot)
    have hlog_le : ∑ i : Fin n, f (u i) ≤ (n : ℝ) * (D - ε) := by
      have := Real.log_le_log (div_pos hPu_pos hQu_pos) hdiv_le
      rwa [Real.log_exp, hlog] at this
    rw [hmean]
    exact (by linarith : (n : ℝ) * ε ≤ -((∑ i : Fin n, f (u i)) - (n : ℝ) * D)).trans
      (neg_le_abs _)
  calc optFalseAlarm Pₙ Qₙ α
      ≤ pmfFalseAlarm Qₙ Aₙ := optFalseAlarm_le_of_pmfMissError_le Pₙ Qₙ hmiss
    _ ≤ Real.exp (-((n : ℝ) * (D - ε))) := llr_falseAlarm_le_exp_neg Pₙ Qₙ ((n : ℝ) * (D - ε))
    _ = Real.exp (-(n : ℝ) * (D - ε)) := by ring_nf

/-- **Chernoff–Stein converse lower bound**: for $\alpha \in [0, 1)$ and $\varepsilon > 0$,
$\frac{1 - \alpha}{2} e^{-n(D + \varepsilon)} \le \beta^*(p^{\otimes n}, q^{\otimes n}, \alpha)$
eventually. -/
theorem eventually_mul_exp_le_optFalseAlarm_pi {p q : PMF X}
    (hkl : klDiv p.toMeasure q.toMeasure ≠ ⊤) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((1 - α) / 2) * Real.exp (-(n : ℝ) * ((klDiv p.toMeasure q.toMeasure).toReal + ε)) ≤
        optFalseAlarm (PMF.pi fun _ : Fin n ↦ p) (PMF.pi fun _ : Fin n ↦ q) α := by
  let D : ℝ := (klDiv p.toMeasure q.toMeasure).toReal
  let f : X → ℝ := fun x ↦ Real.log ((p x).toReal / (q x).toReal)
  have hmean : ∑ x : X, (p x).toReal * f x = D := (toReal_klDiv_toMeasure hkl).symm
  let v : ℝ := ∑ x : X, (p x).toReal * (f x - ∑ y : X, (p y).toReal * f y) ^ 2
  have hv0 : Tendsto (fun n : ℕ ↦ v / ((n : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (v / ε ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 ((v / ε ^ 2) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring
  have hhalf : 0 < (1 - α) / 2 := by linarith
  filter_upwards [eventually_ge_atTop 1, hv0.eventually (ge_mem_nhds hhalf)] with n hn hvn
  classical
  let Pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ p
  let Qₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ q
  rw [le_optFalseAlarm_iff Pₙ Qₙ hα0]; intro A hA
  let Bₙ : Finset (Fin n → X) :=
    Finset.univ.filter fun u ↦ (Pₙ u).toReal ≠ 0 ∧ ∑ i : Fin n, f (u i) ≤ (n : ℝ) * (D + ε)
  have hBc_le : ∑ u ∈ Bₙᶜ, (Pₙ u).toReal ≤ (1 - α) / 2 := by
    refine (pmf_pi_chebyshev p f hn hε Bₙᶜ fun u hu hPu0 ↦ ?_).trans hvn
    have hnot : ¬ ((Pₙ u).toReal ≠ 0 ∧ ∑ i : Fin n, f (u i) ≤ (n : ℝ) * (D + ε)) := by
      simpa [Bₙ] using Finset.mem_compl.mp hu
    have hgt : (n : ℝ) * (D + ε) < ∑ i : Fin n, f (u i) := lt_of_not_ge (not_and.mp hnot hPu0)
    rw [hmean]
    exact (by linarith : (n : ℝ) * ε ≤ (∑ i : Fin n, f (u i)) - (n : ℝ) * D).trans (le_abs_self _)
  have hsplit := (Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := Bₙ))
    (f := fun u ↦ (Pₙ u).toReal)).symm
  have hdiff_le : ∑ u ∈ A \ (A ∩ Bₙ), (Pₙ u).toReal ≤ ∑ u ∈ Bₙᶜ, (Pₙ u).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl] at hu ⊢; tauto)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hinter_ge : (1 - α) / 2 ≤ ∑ u ∈ A ∩ Bₙ, (Pₙ u).toReal := by
    linarith [pmfMissError_add_sum_eq_one Pₙ A]
  have hpt_Q : ∀ u ∈ A ∩ Bₙ,
      Real.exp (-(n : ℝ) * (D + ε)) * (Pₙ u).toReal ≤ (Qₙ u).toReal := fun u hu ↦ by
    obtain ⟨hPu0, hsum_le⟩ : (Pₙ u).toReal ≠ 0 ∧ ∑ i : Fin n, f (u i) ≤ (n : ℝ) * (D + ε) := by
      simpa [Bₙ] using (Finset.mem_inter.mp hu).2
    obtain ⟨hPu_pos, hQu_pos, hlog⟩ := pi_llr_eq_sum_of_toReal_ne_zero hkl hPu0
    have hexp_le : (Pₙ u).toReal / (Qₙ u).toReal ≤ Real.exp ((n : ℝ) * (D + ε)) := by
      rw [← Real.exp_log (div_pos hPu_pos hQu_pos), hlog]; exact Real.exp_le_exp.mpr hsum_le
    have hmul2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hQu_pos).mp hexp_le)
      (Real.exp_pos (-(n : ℝ) * (D + ε))).le
    rwa [← mul_assoc, ← Real.exp_add, show -(n : ℝ) * (D + ε) + (n : ℝ) * (D + ε) = 0 by ring,
      Real.exp_zero, one_mul] at hmul2
  calc ((1 - α) / 2) * Real.exp (-(n : ℝ) * (D + ε))
      ≤ (∑ u ∈ A ∩ Bₙ, (Pₙ u).toReal) * Real.exp (-(n : ℝ) * (D + ε)) :=
        mul_le_mul_of_nonneg_right hinter_ge (Real.exp_pos _).le
    _ = ∑ u ∈ A ∩ Bₙ, Real.exp (-(n : ℝ) * (D + ε)) * (Pₙ u).toReal := by
        rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ u ∈ A ∩ Bₙ, (Qₙ u).toReal := Finset.sum_le_sum hpt_Q
    _ ≤ pmfFalseAlarm Qₙ A := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- **Chernoff–Stein Lemma**: for any $p, q$ with `klDiv p.toMeasure q.toMeasure ≠ ⊤` and any
$\alpha \in (0, 1)$, $-\frac{1}{n}\log \beta^*(p^{\otimes n}, q^{\otimes n}, \alpha) \to
\mathrm{KL}(p \Vert q)$. -/
theorem chernoff_stein_exponent (p q : PMF X) (hkl : klDiv p.toMeasure q.toMeasure ≠ ⊤)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      -(1 / (n : ℝ)) * Real.log (optFalseAlarm (PMF.pi fun _ : Fin n ↦ p)
        (PMF.pi fun _ : Fin n ↦ q) α))
      atTop (𝓝 (klDiv p.toMeasure q.toMeasure).toReal) := by
  let D : ℝ := (klDiv p.toMeasure q.toMeasure).toReal
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hhalf : 0 < (1 - α) / 2 := by linarith [hα.2]
  have hc0 : Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log ((1 - α) / 2)) atTop (𝓝 0) := by
    simpa [one_div, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_const_nhds (x := -Real.log ((1 - α) / 2))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and <|
    (hc0.eventually (gt_mem_nhds hδ2)).and <|
      (eventually_optFalseAlarm_pi_le_exp hkl hα.1 hδ2).and
        (eventually_mul_exp_le_optFalseAlarm_pi hkl hα.1.le hα.2 hδ2)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hcn, hup, hlo⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set βₙ : ℝ := optFalseAlarm (PMF.pi fun _ : Fin n ↦ p) (PMF.pi fun _ : Fin n ↦ q) α
  have hlo_pos : 0 < ((1 - α) / 2) * Real.exp (-(n : ℝ) * (D + δ / 2)) := by positivity
  have hlog_up : Real.log βₙ ≤ -(n : ℝ) * (D - δ / 2) :=
    (Real.log_le_log (hlo_pos.trans_le hlo) hup).trans_eq (Real.log_exp _)
  have hlog_lo : Real.log ((1 - α) / 2) + (-(n : ℝ) * (D + δ / 2)) ≤ Real.log βₙ := by
    have := Real.log_le_log hlo_pos hlo
    rwa [Real.log_mul hhalf.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hmul_up : (n : ℝ)⁻¹ * Real.log βₙ ≤ -(D - δ / 2) :=
    (mul_le_mul_of_nonneg_left hlog_up (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])
  have hmul_lo : (n : ℝ)⁻¹ * Real.log ((1 - α) / 2) - (D + δ / 2) ≤ (n : ℝ)⁻¹ * Real.log βₙ := by
    have := mul_le_mul_of_nonneg_left hlog_lo (inv_nonneg.mpr hn_pos.le)
    rwa [show (n : ℝ)⁻¹ * (Real.log ((1 - α) / 2) + (-(n : ℝ) * (D + δ / 2))) =
      (n : ℝ)⁻¹ * Real.log ((1 - α) / 2) - (D + δ / 2) by field_simp [hn_pos.ne']; ring] at this
  rw [one_div] at hcn ⊢; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end ChernoffStein

section PrefixLaws

open TauCeti.Probability

variable {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The $n$-letter prefix PMF on `Fin n → X` induced by $P$ via `prefixProj X n`. -/
noncomputable def prefixPMF (P : Measure (ℕ → X)) [IsProbabilityMeasure P] (n : ℕ) :
    PMF (Fin n → X) :=
  (P.map (prefixProj X n)).toPMF

/-- Definitional expansion of `prefixPMF`. -/
lemma prefixPMF_def (P : Measure (ℕ → X)) [IsProbabilityMeasure P] (n : ℕ) :
    prefixPMF P n = (P.map (prefixProj X n)).toPMF := by rfl

/-- Pointwise cylinder evaluation of `prefixPMF`. -/
@[simp, grind =] lemma prefixPMF_apply (P : Measure (ℕ → X)) [IsProbabilityMeasure P]
    (n : ℕ) (u : Fin n → X) : prefixPMF P n u = P (prefixProj X n ⁻¹' {u}) := by
  rw [prefixPMF_def, Measure.toPMF_apply,
    Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton u)]

/-- Real-valued cylinder evaluation of `prefixPMF`. -/
@[grind =] lemma prefixPMF_toReal_apply (P : Measure (ℕ → X)) [IsProbabilityMeasure P]
    (n : ℕ) (u : Fin n → X) : (prefixPMF P n u).toReal = P.real (prefixProj X n ⁻¹' {u}) := by
  rw [prefixPMF_apply, Measure.real]

/-- Converting `prefixPMF P n` to a measure recovers `P.map (prefixProj X n)`. -/
@[simp, grind =] lemma prefixPMF_toMeasure (P : Measure (ℕ → X)) [IsProbabilityMeasure P]
    (n : ℕ) : (prefixPMF P n).toMeasure = P.map (prefixProj X n) := by
  rw [prefixPMF_def, Measure.toPMF_toMeasure]

/-- The $n$-letter prefix PMF of `Measure.infinitePi (fun _ ↦ q.toMeasure)` is `PMF.pi`. -/
@[simp] theorem prefixPMF_infinitePi (q : PMF X) (n : ℕ) :
    prefixPMF (Measure.infinitePi fun _ : ℕ ↦ q.toMeasure) n = PMF.pi fun _ : Fin n ↦ q := by
  ext u; rw [prefixPMF_apply, PMF.pi_apply]
  have hpre : prefixProj X n ⁻¹' {u} =
      (Finset.range n : Set ℕ).pi fun j ↦ if h : j < n then {u ⟨j, h⟩} else Set.univ := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    refine ⟨fun hw j hj ↦ ?_, fun hw ↦ funext fun i ↦ ?_⟩
    · rw [dite_eq_left_of_eq_true (eq_true hj)]; exact congrFun hw ⟨j, hj⟩
    · have hi := hw i.val i.isLt; rwa [dite_eq_left_of_eq_true (eq_true i.isLt)] at hi
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ q.toMeasure) (fun j _ ↦ by
      split_ifs; exacts [measurableSet_singleton _, MeasurableSet.univ]),
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hd : (if h : i.val < n then ({u ⟨i.val, h⟩} : Set X) else Set.univ) = {u i} :=
    dite_eq_left_of_eq_true (eq_true i.isLt)
  rw [hd, q.toMeasure_apply_singleton _ (measurableSet_singleton _)]

/-- Backward conditional probability $Q^{(k+1)}(\omega_0^k) / Q^{(k)}(\omega_1^k)$. -/
noncomputable def backwardCondProb (Q : Measure (ℕ → X)) [IsProbabilityMeasure Q]
    (k : ℕ) (ω : ℕ → X) : ℝ :=
  (prefixPMF Q (k + 1) (prefixProj X (k + 1) ω)).toReal /
    (prefixPMF Q k (prefixProj X k (shift X ω))).toReal

/-- Definitional expansion of `backwardCondProb`. -/
lemma backwardCondProb_def (Q : Measure (ℕ → X)) [IsProbabilityMeasure Q]
    (k : ℕ) (ω : ℕ → X) :
    backwardCondProb Q k ω = (prefixPMF Q (k + 1) (prefixProj X (k + 1) ω)).toReal /
      (prefixPMF Q k (prefixProj X k (shift X ω))).toReal := by rfl

private lemma prod_backwardCondProb_eq (Q : Measure (ℕ → X)) [IsProbabilityMeasure Q] :
    ∀ (n : ℕ) {ω : ℕ → X},
      (∀ m t : ℕ, 0 < (prefixPMF Q m (prefixProj X m ((shift X)^[t] ω))).toReal) →
      ∏ t ∈ Finset.range n, backwardCondProb Q (n - 1 - t) ((shift X)^[t] ω) =
        (prefixPMF Q n (prefixProj X n ω)).toReal
  | 0, ω, _ => by
      have huniv : prefixProj X 0 ⁻¹' {prefixProj X 0 ω} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ funext fun i ↦ i.elim0
      simp [huniv]
  | n + 1, ω, hpos => by
      rw [Finset.prod_range_succ']
      have htail : (∏ k ∈ Finset.range n,
            backwardCondProb Q (n + 1 - 1 - (k + 1)) ((shift X)^[k + 1] ω)) =
          ∏ k ∈ Finset.range n, backwardCondProb Q (n - 1 - k) ((shift X)^[k] (shift X ω)) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [show n + 1 - 1 - (k + 1) = n - 1 - k by omega, Function.iterate_succ_apply]
      have hpos' (m t : ℕ) :
          0 < (prefixPMF Q m (prefixProj X m ((shift X)^[t] (shift X ω)))).toReal := by
        rw [← Function.iterate_succ_apply]; exact hpos m (t + 1)
      rw [htail, prod_backwardCondProb_eq Q n hpos']
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Function.iterate_zero, id_eq,
        backwardCondProb_def]
      exact mul_div_cancel₀ _ (hpos n 1).ne'

end PrefixLaws

section ErgodicHelpers

open TauCeti.Probability

private lemma measurable_comp_prefixProj {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (n : ℕ) (g : (Fin n → X) → ℝ) :
    Measurable (fun ω : ℕ → X ↦ g (prefixProj X n ω)) := by
  cases nonempty_fintype X
  have heq : (fun ω : ℕ → X ↦ g (prefixProj X n ω)) =
      fun ω ↦ ∑ u : Fin n → X, (prefixProj X n ⁻¹' {u}).indicator (fun _ ↦ g u) ω := by
    ext ω; rw [Finset.sum_eq_single (prefixProj X n ω)]
    · exact (Set.indicator_of_mem (Set.mem_singleton _) _).symm
    · exact fun u _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne (Eq.symm h)) _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [heq]; exact Finset.measurable_sum Finset.univ fun u _ ↦
    measurable_const.indicator ((measurableSet_singleton u).preimage (measurable_prefixProj n))

private lemma integral_comp_prefixProj {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure (ℕ → X)) [IsProbabilityMeasure P]
    (n : ℕ) (g : (Fin n → X) → ℝ) :
    ∫ ω, g (prefixProj X n ω) ∂P = ∑ u : Fin n → X, (prefixPMF P n u).toReal * g u := by
  have heq : (fun ω : ℕ → X ↦ g (prefixProj X n ω)) =
      fun ω ↦ ∑ u : Fin n → X, (prefixProj X n ⁻¹' {u}).indicator (fun _ ↦ g u) ω := by
    ext ω; rw [Finset.sum_eq_single (prefixProj X n ω)]
    · exact (Set.indicator_of_mem (Set.mem_singleton _) _).symm
    · exact fun u _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne (Eq.symm h)) _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hm (u : Fin n → X) : MeasurableSet (prefixProj X n ⁻¹' {u}) :=
    (measurableSet_singleton u).preimage (measurable_prefixProj n)
  rw [heq, integral_finsetSum Finset.univ fun u _ ↦ (integrable_const (g u)).indicator (hm u)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_indicator_const _ (hm u), smul_eq_mul, prefixPMF_toReal_apply]

private lemma ae_prefixPMF_pos {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure (ℕ → X)) [IsProbabilityMeasure P] (n : ℕ) :
    have : Countable X := Finite.to_countable
    ∀ᵐ ω ∂P, 0 < (prefixPMF P n (prefixProj X n ω)).toReal := by
  cases nonempty_fintype X; classical
  have : Countable X := Finite.to_countable
  let Z : Finset (Fin n → X) := Finset.univ.filter fun u ↦ prefixPMF P n u = 0
  have hsub : {ω : ℕ → X | ¬ 0 < (prefixPMF P n (prefixProj X n ω)).toReal} ⊆
      ⋃ u ∈ Z, prefixProj X n ⁻¹' {u} := fun ω hω ↦ by
    have h0 : (prefixPMF P n (prefixProj X n ω)).toReal = 0 :=
      le_antisymm (not_lt.mp hω) ENNReal.toReal_nonneg
    have hp0 : prefixPMF P n (prefixProj X n ω) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (PMF.apply_ne_top _ _)
    exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩, rfl⟩
  refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le Z _).trans_eq
    (Finset.sum_eq_zero fun u hu ↦ ?_)))
  rw [← prefixPMF_apply]; exact (Finset.mem_filter.mp hu).2

private lemma mem_parts_dynamicalRefinement_coordZero {X : Type*} [Finite X] [Nonempty X] :
    ∀ (n : ℕ) (ω : ℕ → X), prefixProj X n ⁻¹' {prefixProj X n ω} ∈
      ((Finpartition.ofFibers (fun ω' : ℕ → X ↦ ω' 0)).dynamicalRefinement (shift X) n).parts
  | 0, ω => by
      have huniv : (Set.univ : Set (ℕ → X)) ≠ ⊥ :=
        Set.nonempty_iff_ne_empty.mp ⟨fun _ ↦ Classical.arbitrary X, Set.mem_univ _⟩
      have heq : prefixProj X 0 ⁻¹' {prefixProj X 0 ω} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ funext fun i ↦ i.elim0
      rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top huniv, heq]
      exact Finset.mem_singleton_self _
  | n + 1, ω => by
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
        Set.bot_eq_empty, Finset.mem_image]
      refine ⟨Set.nonempty_iff_ne_empty.mp ⟨ω, rfl⟩,
        ((fun ω' : ℕ → X ↦ ω' 0) ⁻¹' {ω 0},
          shift X ⁻¹' (prefixProj X n ⁻¹' {prefixProj X n (shift X ω)})),
        Finset.mem_product.mpr ⟨Finpartition.mem_ofFibers_parts.mpr ⟨ω, rfl⟩,
          Finpartition.mem_parts_preimage_iff.mpr
            ⟨Set.nonempty_iff_ne_empty.mp ⟨ω, rfl⟩, _,
              mem_parts_dynamicalRefinement_coordZero n (shift X ω), rfl⟩⟩, ?_⟩
      ext ω'; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun ⟨h0, htail⟩ ↦ funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun htail j) i,
        fun hall ↦ ⟨congrFun hall 0, funext fun j ↦ congrFun hall j.succ⟩⟩

private lemma infoFun_dynamicalRefinement_coordZero_eq {X : Type*} [Finite X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure (ℕ → X))
    [IsProbabilityMeasure P] (n : ℕ) (ω : ℕ → X) :
    have : Countable X := Finite.to_countable
    infoFun P ((Finpartition.ofFibers (fun ω' : ℕ → X ↦ ω' 0)).dynamicalRefinement (shift X) n)
      ω = -Real.log (prefixPMF P n (prefixProj X n ω)).toReal := by
  dsimp only; have : Countable X := Finite.to_countable
  rw [infoFun_apply_of_mem P (mem_parts_dynamicalRefinement_coordZero n ω) (Set.mem_singleton _),
    prefixPMF_toReal_apply]

private lemma tendsto_cesaro_mean {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, a k) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at ha ⊢; intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  let C : ℝ := ∑ k ∈ Finset.range N, |a k - L|
  have hC0 : Tendsto (fun n : ℕ ↦ C * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hC0.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max (max N M) 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans ((le_max_left _ 1).trans hn)
  have hnM : M ≤ n := (le_max_right N M).trans ((le_max_left _ 1).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right _ 1).trans hn)
  have hdiff : (1 / (n : ℝ)) * (∑ k ∈ Finset.range n, a k) - L =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (a k - L) := by
    rw [one_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have htail : ∑ k ∈ Finset.Ico N n, |a k - L| ≤ (n : ℝ) * (ε / 2) :=
    (Finset.sum_le_sum fun k hk ↦ by
      simpa [Real.dist_eq] using (hN k (Finset.mem_Ico.mp hk).1).le).trans (by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      gcongr; exact Nat.cast_le.mpr (Nat.sub_le n N))
  have hle : (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (a k - L)| ≤ C * (n : ℝ)⁻¹ + ε / 2 := by
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (a k - L)|
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a k - L| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ = C * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico N n, |a k - L| := by
          rw [← Finset.sum_range_add_sum_Ico _ hnN, mul_add, mul_comm C]
      _ ≤ C * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * ((n : ℝ) * (ε / 2)) := by gcongr
      _ = C * (n : ℝ)⁻¹ + ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  linarith [hM n hnM]

private lemma ergodic_ae_tendsto_triangular_average {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Ergodic T μ)
    {r : ℕ → Ω → ℝ} (hr_meas : ∀ k : ℕ, Measurable (r k))
    {r₀ W₀ : Ω → ℝ} (hr₀_meas : Measurable r₀) (hW₀_int : Integrable W₀ μ)
    (hW₀_nn : ∀ ω, 0 ≤ W₀ ω)
    (hdom : ∀ᵐ ω ∂μ, |r₀ ω| ≤ W₀ ω ∧ ∀ k : ℕ, |r k ω| ≤ W₀ ω)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ r k ω) atTop (𝓝 (r₀ ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, r (n - 1 - t) (T^[t] ω))
      atTop (𝓝 (∫ ω', r₀ ω' ∂μ)) := by
  have hr₀_int : Integrable r₀ μ := hW₀_int.mono' hr₀_meas.aestronglyMeasurable
    (by filter_upwards [hdom] with ω hω; rw [Real.norm_eq_abs]; exact hω.1)
  let gEnn : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ⨆ m : ℕ, ENNReal.ofReal |r (N + m) ω - r₀ ω|
  let g : ℕ → Ω → ℝ := fun N ω ↦ (gEnn N ω).toReal
  have hg_meas (N : ℕ) : Measurable (g N) := ENNReal.measurable_toReal.comp <|
    Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hr_meas (N + m)).sub hr₀_meas))
  have hg_bound (N : ℕ) : ∀ᵐ ω ∂μ, ‖g N ω‖ ≤ 2 * W₀ ω := by
    filter_upwards [hdom] with ω ⟨h0, hk⟩
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity [hW₀_nn ω]) <| iSup_le fun m ↦
      ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans
        ((add_le_add (hk (N + m)) h0).trans_eq (two_mul _).symm))
  have hg_int (N : ℕ) : Integrable (g N) μ :=
    (hW₀_int.const_mul 2).mono' (hg_meas N).aestronglyMeasurable (hg_bound N)
  have hg_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ g N ω) atTop (𝓝 0) := by
    filter_upwards [hconv] with ω hω; rw [Metric.tendsto_atTop] at hω ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hω (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : gEnn n ω ≤ ENNReal.ofReal (ε / 2) := iSup_le fun m ↦
      ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using (hN (n + m) (by omega)).le)
    linarith [ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle]
  have hg_int0 : Tendsto (fun N : ℕ ↦ ∫ ω, g N ω ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω ↦ 2 * W₀ ω) (fun N ↦ (hg_meas N).aestronglyMeasurable)
      (hW₀_int.const_mul 2) hg_bound hg_tendsto
  have hdom_all : ∀ᵐ ω ∂μ, ∀ t : ℕ, |r₀ (T^[t] ω)| ≤ W₀ (T^[t] ω) ∧
      ∀ k : ℕ, |r k (T^[t] ω)| ≤ W₀ (T^[t] ω) :=
    ae_all_iff.mpr fun t ↦ (hT.toMeasurePreserving.iterate t).quasiMeasurePreserving.ae hdom
  filter_upwards [hdom_all, hT.ae_tendsto_birkhoffAverage_integral hr₀_int,
    hT.ae_tendsto_birkhoffAverage_integral hW₀_int,
    ae_all_iff.mpr fun N ↦ hT.ae_tendsto_birkhoffAverage_integral (hg_int N)]
    with ω hωdom hωr₀ hωW₀ hωg
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN_int⟩ := eventually_atTop.mp
    (hg_int0.eventually (gt_mem_nhds (by linarith : 0 < ε / 6)))
  have hgN_lt : ∫ x, g N x ∂μ < ε / 6 := hN_int N le_rfl
  have htail0 : Tendsto (fun n : ℕ ↦ 2 * (birkhoffAverage ℝ T W₀ n ω -
      (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T W₀ (n - N) ω)) atTop (𝓝 0) := by
    have hrat : Tendsto (fun n : ℕ ↦ ((n - N : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (N : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 (1 - (N : ℝ) * 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      rw [mul_zero, sub_zero] at h1; refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
      rw [Nat.cast_sub hnN, sub_div, div_self hn_pos.ne', div_eq_mul_inv]
    have hsub := hωW₀.sub (hrat.mul (hωW₀.comp (tendsto_sub_atTop_nat N)))
    rw [one_mul, sub_self] at hsub; simpa using tendsto_const_nhds.mul hsub
  obtain ⟨M, hM⟩ := eventually_atTop.mp <| (eventually_ge_atTop (N + 1)).and <|
    (hωr₀.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 3))).and <|
      ((hωg N).eventually (gt_mem_nhds (by linarith : ∫ x, g N x ∂μ < ε / 3))).and
        (htail0.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
  refine ⟨M, fun n hn ↦ ?_⟩
  obtain ⟨hnN1, hr₀_cl, hg_cl, htail_cl⟩ := hM n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnN : n - N ≤ n := Nat.sub_le n N
  have hhead : ∑ t ∈ Finset.range (n - N), |r (n - 1 - t) (T^[t] ω) - r₀ (T^[t] ω)| ≤
      ∑ t ∈ Finset.range n, g N (T^[t] ω) := by
    refine (Finset.sum_le_sum fun t ht ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN)
        fun _ _ _ ↦ ENNReal.toReal_nonneg)
    obtain ⟨h0t, hkt⟩ := hωdom t
    have htop : gEnn N (T^[t] ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal
        ((abs_sub _ _).trans ((add_le_add (hkt (N + m)) h0t).trans_eq (two_mul _).symm)))
    have hidx : n - 1 - t = N + (n - 1 - N - t) := by have := Finset.mem_range.mp ht; omega
    rw [hidx]
    simpa [g, abs_nonneg] using ENNReal.toReal_mono htop
      (le_iSup (fun m ↦ ENNReal.ofReal |r (N + m) (T^[t] ω) - r₀ (T^[t] ω)|) _)
  have htail_s : ∑ t ∈ Finset.Ico (n - N) n, |r (n - 1 - t) (T^[t] ω) - r₀ (T^[t] ω)| ≤
      2 * (∑ t ∈ Finset.range n, W₀ (T^[t] ω) - ∑ t ∈ Finset.range (n - N), W₀ (T^[t] ω)) := by
    rw [sub_eq_of_eq_add' (Finset.sum_range_add_sum_Ico _ hnN).symm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    obtain ⟨h0t, hkt⟩ := hωdom t
    exact (abs_sub _ _).trans ((add_le_add (hkt _) h0t).trans_eq (two_mul _).symm)
  have hbW_sub : (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T W₀ (n - N) ω =
      (1 / (n : ℝ)) * ∑ t ∈ Finset.range (n - N), W₀ (T^[t] ω) := by
    have hm_pos : (0 : ℝ) < (n - N : ℕ) := Nat.cast_pos.mpr (by omega)
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_eq_one_div]
    field_simp [hn_pos.ne', hm_pos.ne']
  have herr : |(1 / (n : ℝ)) * (∑ t ∈ Finset.range n, r (n - 1 - t) (T^[t] ω)) -
        birkhoffAverage ℝ T r₀ n ω| ≤
      birkhoffAverage ℝ T (g N) n ω + 2 * (birkhoffAverage ℝ T W₀ n ω -
        (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T W₀ (n - N) ω) := by
    have hba (h : Ω → ℝ) : birkhoffAverage ℝ T h n ω =
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, h (T^[t] ω) := by
      simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [hba r₀, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
    calc (1 / (n : ℝ)) * |∑ t ∈ Finset.range n, (r (n - 1 - t) (T^[t] ω) - r₀ (T^[t] ω))|
        ≤ (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, |r (n - 1 - t) (T^[t] ω) - r₀ (T^[t] ω)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hn_pos.le)
      _ ≤ (1 / (n : ℝ)) * (∑ t ∈ Finset.range n, g N (T^[t] ω) +
            2 * (∑ t ∈ Finset.range n, W₀ (T^[t] ω) -
              ∑ t ∈ Finset.range (n - N), W₀ (T^[t] ω))) := by
          rw [← Finset.sum_range_add_sum_Ico _ hnN]
          exact mul_le_mul_of_nonneg_left (add_le_add hhead htail_s)
            (one_div_nonneg.mpr hn_pos.le)
      _ = _ := by rw [hba (g N), hba W₀, hbW_sub]; ring
  rw [Real.dist_eq] at hr₀_cl ⊢
  calc |(1 / (n : ℝ)) * (∑ t ∈ Finset.range n, r (n - 1 - t) (T^[t] ω)) - ∫ ω', r₀ ω' ∂μ|
      ≤ |(1 / (n : ℝ)) * (∑ t ∈ Finset.range n, r (n - 1 - t) (T^[t] ω)) -
            birkhoffAverage ℝ T r₀ n ω| +
          |birkhoffAverage ℝ T r₀ n ω - ∫ ω', r₀ ω' ∂μ| := abs_sub_le _ _ _
    _ < (ε / 3 + ε / 3) + ε / 3 :=
          add_lt_add_of_le_of_lt (herr.trans (add_le_add hg_cl.le htail_cl.le)) hr₀_cl
    _ = ε := by ring

end ErgodicHelpers

section BarronGeneral

open TauCeti.Probability

/-- **Barron's Relative-Entropy Ergodic Theorem (general backward-conditional form)**: if $P$ is
shift-ergodic, $\mathrm{supp}(P^{(n)}) \subseteq \mathrm{supp}(Q^{(n)})$ for all $n$,
`backwardCondProb Q k` converges $P$-a.e., and the conditional LLR envelope is dominated in
$L^1(P)$, then $\bar{D} = \lim_{n\to\infty} \frac{1}{n}\mathrm{KL}(P^{(n)} \Vert Q^{(n)}) \ge 0$
exists and $\frac{1}{n}\log(P^{(n)}(\omega_0^{n-1}) / Q^{(n)}(\omega_0^{n-1})) \to \bar{D}$
$P$-a.e. -/
theorem ae_tendsto_prefix_llr_of_backward_cond {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {P Q : Measure (ℕ → X)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : Ergodic (shift X) P)
    (hsupp : ∀ n : ℕ, ∀ u ∈ (have := Finite.to_countable (α := X); prefixPMF P n).support,
      (have := Finite.to_countable (α := X); prefixPMF Q n) u ≠ 0)
    {qInf W : (ℕ → X) → ℝ}
    (hq : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
      (have := Finite.to_countable (α := X); backwardCondProb Q k ω)) atTop (𝓝 (qInf ω)))
    (hW_int : Integrable W P)
    (hW : ∀ᵐ ω ∂P, ∀ k : ℕ, |Real.log
      ((have := Finite.to_countable (α := X); backwardCondProb P k ω) /
        (have := Finite.to_countable (α := X); backwardCondProb Q k ω))| ≤ W ω) :
    have : Countable X := Finite.to_countable
    ∃ barD : ℝ, 0 ≤ barD ∧
      Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) * (klDiv (prefixPMF P n).toMeasure (prefixPMF Q n).toMeasure).toReal)
        atTop (𝓝 barD) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) * Real.log ((prefixPMF P n (prefixProj X n ω)).toReal /
          (prefixPMF Q n (prefixProj X n ω)).toReal)) atTop (𝓝 barD) := by
  cases nonempty_fintype X
  have : Countable X := Finite.to_countable
  obtain ⟨ω₀, -⟩ : (Set.univ : Set (ℕ → X)).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    one_ne_zero ((measure_univ (μ := P)).symm.trans (by rw [hemp, measure_empty]))
  have : Nonempty X := ⟨ω₀ 0⟩
  let π₀ : Finpartition (Set.univ : Set (ℕ → X)) := Finpartition.ofFibers fun ω ↦ ω 0
  have hπ₀ : ∀ A ∈ π₀.parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0) hA
  let r : ℕ → (ℕ → X) → ℝ := fun k ω ↦ Real.log (backwardCondProb P k ω / backwardCondProb Q k ω)
  have hb_meas (μ : Measure (ℕ → X)) [IsProbabilityMeasure μ] (k : ℕ) :
      Measurable (backwardCondProb μ k) := by
    change Measurable (fun ω ↦ (prefixPMF μ (k + 1) (prefixProj X (k + 1) ω)).toReal /
      (prefixPMF μ k (prefixProj X k (shift X ω))).toReal)
    exact (measurable_comp_prefixProj (k + 1) (fun u ↦ (prefixPMF μ (k + 1) u).toReal)).div
      ((measurable_comp_prefixProj k (fun v ↦ (prefixPMF μ k v).toReal)).comp measurable_shift)
  have hr_meas (k : ℕ) : Measurable (r k) :=
    Real.measurable_log.comp ((hb_meas P k).div (hb_meas Q k))
  have hposP : ∀ᵐ ω ∂P, ∀ m t : ℕ,
      0 < (prefixPMF P m (prefixProj X m ((shift X)^[t] ω))).toReal :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun t ↦
      (hP.toMeasurePreserving.iterate t).quasiMeasurePreserving.ae (ae_prefixPMF_pos P m)
  have hposQ {ω : ℕ → X}
      (hω : ∀ m t : ℕ, 0 < (prefixPMF P m (prefixProj X m ((shift X)^[t] ω))).toReal) (m t : ℕ) :
      0 < (prefixPMF Q m (prefixProj X m ((shift X)^[t] ω))).toReal := by
    have hp_ne : prefixPMF P m (prefixProj X m ((shift X)^[t] ω)) ≠ 0 := fun h0 ↦ by
      have h := hω m t; rw [h0, ENNReal.toReal_zero] at h; exact lt_irrefl 0 h
    exact ENNReal.toReal_pos
      (hsupp m _ ((PMF.mem_support_iff _ _).mpr hp_ne)) (PMF.apply_ne_top _ _)
  have hcond_eq (k : ℕ) : condInfoFun (futureSigma (shift X) π₀ k) P π₀ =ᵐ[P]
      fun ω ↦ -Real.log (backwardCondProb P k ω) := by
    have h1 := hP.toMeasurePreserving.infoFun_dynamicalRefinement_ae_eq hπ₀ (k + 1)
    have h2 := hP.toMeasurePreserving.quasiMeasurePreserving.ae
      (hP.toMeasurePreserving.infoFun_dynamicalRefinement_ae_eq hπ₀ k)
    filter_upwards [h1, h2, hposP] with ω hω1 hω2 hωpos
    rw [infoFun_dynamicalRefinement_coordZero_eq] at hω1 hω2
    rw [Finset.sum_range_succ'] at hω1
    have htail : (∑ j ∈ Finset.range k,
          condInfoFun (futureSigma (shift X) π₀ (k + 1 - 1 - (j + 1))) P π₀
            ((shift X)^[j + 1] ω)) =
        ∑ j ∈ Finset.range k, condInfoFun (futureSigma (shift X) π₀ (k - 1 - j)) P π₀
          ((shift X)^[j] (shift X ω)) := Finset.sum_congr rfl fun j _ ↦ by
      rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, Function.iterate_succ_apply]
    rw [htail, ← hω2] at hω1
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Function.iterate_zero, id_eq] at hω1
    have hp0 : 0 < (prefixPMF P (k + 1) (prefixProj X (k + 1) ω)).toReal := hωpos (k + 1) 0
    have hp1 : 0 < (prefixPMF P k (prefixProj X k (shift X ω))).toReal := hωpos k 1
    rw [backwardCondProb_def, Real.log_div hp0.ne' hp1.ne']; linarith
  let cInf : (ℕ → X) → ℝ := condInfoFun (⨆ k : ℕ, futureSigma (shift X) π₀ k) P π₀
  let rInf : (ℕ → X) → ℝ := fun ω ↦ -cInf ω - Real.log (qInf ω)
  have hr_conv : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ r k ω) atTop (𝓝 (rInf ω)) := by
    filter_upwards [ae_tendsto_condInfoFun_futureSigma measurable_shift hπ₀,
      ae_all_iff.mpr hcond_eq, hq, hW, hposP] with ω hωc hωeq hωq hωW hωpos
    have hbP_pos (k : ℕ) : 0 < backwardCondProb P k ω := by
      rw [backwardCondProb_def]
      exact div_pos
        (hωpos (k + 1) 0 : 0 < (prefixPMF P (k + 1) (prefixProj X (k + 1) ω)).toReal)
        (hωpos k 1 : 0 < (prefixPMF P k (prefixProj X k (shift X ω))).toReal)
    have hbQ_pos (k : ℕ) : 0 < backwardCondProb Q k ω := by
      rw [backwardCondProb_def]
      exact div_pos
        (hposQ hωpos (k + 1) 0 : 0 < (prefixPMF Q (k + 1) (prefixProj X (k + 1) ω)).toReal)
        (hposQ hωpos k 1 : 0 < (prefixPMF Q k (prefixProj X k (shift X ω))).toReal)
    have hlogP : Tendsto (fun k : ℕ ↦ Real.log (backwardCondProb P k ω)) atTop (𝓝 (-cInf ω)) :=
      ((hωc.congr hωeq).neg).congr fun _ ↦ neg_neg _
    have hp_conv : Tendsto (fun k : ℕ ↦ backwardCondProb P k ω) atTop (𝓝 (Real.exp (-cInf ω))) :=
      ((Real.continuous_exp.tendsto (-cInf ω)).comp hlogP).congr fun k ↦
        Real.exp_log (hbP_pos k)
    have hq_lo (k : ℕ) : backwardCondProb P k ω * Real.exp (-W ω) ≤ backwardCondProb Q k ω := by
      have hexp := Real.exp_le_exp.mpr ((le_abs_self _).trans (hωW k))
      rw [Real.exp_log (div_pos (hbP_pos k) (hbQ_pos k)), div_le_iff₀ (hbQ_pos k)] at hexp
      have hm := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-W ω)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_comm] at hm
    have hqInf_pos : 0 < qInf ω :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos (-cInf ω)) (Real.exp_pos (-W ω))) <|
        le_of_tendsto_of_tendsto (hp_conv.mul tendsto_const_nhds) hωq (Eventually.of_forall hq_lo)
    have hlim : Real.log (Real.exp (-cInf ω) / qInf ω) = rInf ω := by
      rw [Real.log_div (Real.exp_pos _).ne' hqInf_pos.ne', Real.log_exp]
    exact hlim ▸ (Real.continuousAt_log (div_pos (Real.exp_pos _) hqInf_pos).ne').tendsto.comp
      (hp_conv.div hωq hqInf_pos.ne')
  have hr_aesm : AEStronglyMeasurable rInf P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hr_meas k).aestronglyMeasurable) hr_conv
  let r₀ : (ℕ → X) → ℝ := hr_aesm.mk rInf
  let W₀ : (ℕ → X) → ℝ := fun ω ↦ max 0 (hW_int.aestronglyMeasurable.mk W ω)
  have hW₀_int : Integrable W₀ P :=
    (integrable_zero _ _ _).sup (hW_int.congr hW_int.aestronglyMeasurable.ae_eq_mk)
  have hdom₀ : ∀ᵐ ω ∂P, |r₀ ω| ≤ W₀ ω ∧ ∀ k : ℕ, |r k ω| ≤ W₀ ω := by
    filter_upwards [hr_conv, hr_aesm.ae_eq_mk, hW, hW_int.aestronglyMeasurable.ae_eq_mk]
      with ω hωc hωr hωW hωWmk
    have hk_le (k : ℕ) : |r k ω| ≤ W₀ ω :=
      (hωW k).trans (by dsimp [W₀]; rw [← hωWmk]; exact le_max_right 0 _)
    refine ⟨?_, hk_le⟩
    change |hr_aesm.mk rInf ω| ≤ W₀ ω
    rw [← hωr]
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hωc)
      (Eventually.of_forall hk_le)
  have hr₀_conv : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ r k ω) atTop (𝓝 (r₀ ω)) := by
    filter_upwards [hr_conv, hr_aesm.ae_eq_mk] with ω h1 h2
    change Tendsto (fun k : ℕ ↦ r k ω) atTop (𝓝 (hr_aesm.mk rInf ω))
    rwa [← h2]
  let barD : ℝ := ∫ ω, r₀ ω ∂P
  have htelesc (n : ℕ) :
      (fun ω : ℕ → X ↦ Real.log ((prefixPMF P n (prefixProj X n ω)).toReal /
        (prefixPMF Q n (prefixProj X n ω)).toReal)) =ᵐ[P]
        fun ω ↦ ∑ t ∈ Finset.range n, r (n - 1 - t) ((shift X)^[t] ω) := by
    filter_upwards [hposP] with ω hωpos
    have hbP_pos (t : ℕ) : 0 < backwardCondProb P (n - 1 - t) ((shift X)^[t] ω) := by
      rw [backwardCondProb_def, ← Function.iterate_succ_apply' (shift X) t ω]
      exact div_pos (hωpos (n - 1 - t + 1) t) (hωpos (n - 1 - t) (t + 1))
    have hbQ_pos (t : ℕ) : 0 < backwardCondProb Q (n - 1 - t) ((shift X)^[t] ω) := by
      rw [backwardCondProb_def, ← Function.iterate_succ_apply' (shift X) t ω]
      exact div_pos (hposQ hωpos (n - 1 - t + 1) t) (hposQ hωpos (n - 1 - t) (t + 1))
    rw [← prod_backwardCondProb_eq P n hωpos, ← prod_backwardCondProb_eq Q n (hposQ hωpos),
      ← Finset.prod_div_distrib,
      Real.log_prod fun t _ ↦ (div_pos (hbP_pos t) (hbQ_pos t)).ne']
  have hae_llr : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * Real.log ((prefixPMF P n (prefixProj X n ω)).toReal /
        (prefixPMF Q n (prefixProj X n ω)).toReal)) atTop (𝓝 barD) := by
    filter_upwards [ergodic_ae_tendsto_triangular_average hP hr_meas
      hr_aesm.stronglyMeasurable_mk.measurable hW₀_int (fun _ ↦ le_max_left 0 _) hdom₀ hr₀_conv,
      ae_all_iff.mpr htelesc] with ω h1 h2
    exact h1.congr fun n ↦ congrArg ((1 / (n : ℝ)) * ·) (h2 n).symm
  have hkl_tendsto : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * (klDiv (prefixPMF P n).toMeasure (prefixPMF Q n).toMeasure).toReal)
      atTop (𝓝 barD) := by
    have hr_int (k : ℕ) : Integrable (r k) P := hW₀_int.mono' (hr_meas k).aestronglyMeasurable
      (by filter_upwards [hdom₀] with ω hω; rw [Real.norm_eq_abs]; exact hω.2 k)
    have hint_rk : Tendsto (fun k : ℕ ↦ ∫ ω, r k ω ∂P) atTop (𝓝 barD) :=
      tendsto_integral_of_dominated_convergence W₀ (fun k ↦ (hr_meas k).aestronglyMeasurable)
        hW₀_int (fun k ↦ by filter_upwards [hdom₀] with ω hω; rw [Real.norm_eq_abs]; exact hω.2 k)
        hr₀_conv
    refine (tendsto_cesaro_mean hint_rk).congr fun n ↦ ?_
    have hinv (t : ℕ) : ∫ ω, r (n - 1 - t) ((shift X)^[t] ω) ∂P = ∫ ω, r (n - 1 - t) ω ∂P := by
      have hmp := hP.toMeasurePreserving.iterate t
      rw [← integral_map hmp.aemeasurable (hr_meas (n - 1 - t)).aestronglyMeasurable, hmp.map_eq]
    have hcomp_int (t : ℕ) : Integrable (fun ω ↦ r (n - 1 - t) ((shift X)^[t] ω)) P :=
      ((hP.toMeasurePreserving.iterate t).integrable_comp
        (hr_meas (n - 1 - t)).aestronglyMeasurable).mpr (hr_int (n - 1 - t))
    rw [toReal_klDiv_toMeasure ((klDiv_toMeasure_ne_top_iff _ _).mpr (hsupp n)),
      ← integral_comp_prefixProj P n
        (fun u ↦ Real.log ((prefixPMF P n u).toReal / (prefixPMF Q n u).toReal)),
      integral_congr_ae (htelesc n),
      integral_finsetSum (Finset.range n) fun t _ ↦ hcomp_int t]
    simp_rw [hinv]; rw [Finset.sum_range_reflect (fun k ↦ ∫ ω, r k ω ∂P) n]
  exact ⟨barD, ge_of_tendsto hkl_tendsto (Eventually.of_forall fun _ ↦ by positivity),
    hkl_tendsto, hae_llr⟩

end BarronGeneral

section ErgodicTestingFintype

open TauCeti.Probability

variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

private lemma coordZero_log_observable (P : Measure (ℕ → X)) [IsProbabilityMeasure P]
    (q : PMF X) :
    Measurable (fun ω : ℕ → X ↦ -Real.log (q (ω 0)).toReal) ∧
      Integrable (fun ω : ℕ → X ↦ -Real.log (q (ω 0)).toReal) P ∧
      (∫ ω, -Real.log (q (ω 0)).toReal ∂P =
        -(∑ x : X, P.real {ω : ℕ → X | ω 0 = x} * Real.log (q x).toReal)) := by
  have hφ_eq : (fun ω : ℕ → X ↦ -Real.log (q (ω 0)).toReal) = fun ω ↦
      ∑ x : X, ({ω' : ℕ → X | ω' 0 = x}).indicator (fun _ ↦ -Real.log (q x).toReal) ω := by
    ext ω; rw [Finset.sum_eq_single (ω 0)]
    · have hmem : ω ∈ {ω' : ℕ → X | ω' 0 = ω 0} := rfl
      rw [Set.indicator_of_mem hmem]
    · intro x _ hne
      have hnot : ω ∉ {ω' : ℕ → X | ω' 0 = x} := fun h ↦ hne (Eq.symm h)
      exact Set.indicator_of_notMem hnot _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hm (x : X) : MeasurableSet {ω' : ℕ → X | ω' 0 = x} :=
    (measurableSet_singleton x).preimage (measurable_pi_apply 0)
  refine ⟨by rw [hφ_eq]; exact Finset.measurable_sum Finset.univ fun x _ ↦
      measurable_const.indicator (hm x),
    by rw [hφ_eq]; exact integrable_finsetSum Finset.univ fun x _ ↦
      (integrable_const _).indicator (hm x), ?_⟩
  rw [hφ_eq, integral_finsetSum Finset.univ fun x _ ↦ (integrable_const _).indicator (hm x),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator_const _ (hm x), smul_eq_mul, mul_neg]

/-- **Barron's Relative-Entropy Ergodic Theorem for Memoryless Product References**: when $P$ is
shift-ergodic and $Q = q^{\otimes \mathbb{N}}$ with `∀ x, q x ≠ 0`, the normalized prefix LLR
converges $P$-a.e. to $-\sum_{x \in X} P(\omega_0 = x)\log q(x) - h_P(\sigma, \pi_0)$. -/
theorem ae_tendsto_prefix_llr_infinitePi {P : Measure (ℕ → X)} [IsProbabilityMeasure P]
    (hP : Ergodic (shift X) P) {q : PMF X} (hq : ∀ x : X, q x ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * Real.log ((prefixPMF P n (prefixProj X n ω)).toReal /
        (prefixPMF (Measure.infinitePi fun _ : ℕ ↦ q.toMeasure) n (prefixProj X n ω)).toReal))
      atTop (𝓝 (-(∑ x : X, P.real {ω : ℕ → X | ω 0 = x} * Real.log (q x).toReal) -
        dynamicalPartitionEntropy (shift X) P (Finpartition.ofFibers fun ω : ℕ → X ↦ ω 0))) := by
  obtain ⟨ω₀, -⟩ : (Set.univ : Set (ℕ → X)).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    one_ne_zero ((measure_univ (μ := P)).symm.trans (by rw [hemp, measure_empty]))
  have : Nonempty X := ⟨ω₀ 0⟩
  have hπ₀ : ∀ A ∈ (Finpartition.ofFibers fun ω : ℕ → X ↦ ω 0).parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0) hA
  obtain ⟨_, hφ_int, hφ_val⟩ := coordZero_log_observable P q
  filter_upwards [hP.ae_tendsto_infoFun_dynamicalRefinement_div hπ₀,
    hP.ae_tendsto_birkhoffAverage_integral hφ_int,
    ae_all_iff.mpr fun n ↦ ae_prefixPMF_pos P n] with ω hωsmb hωbirk hωpos
  rw [hφ_val] at hωbirk
  refine (hωbirk.sub hωsmb).congr fun n ↦ ?_
  let Q : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ q.toMeasure
  have hQ_pos (i : Fin n) : 0 < (q (ω i.val)).toReal :=
    ENNReal.toReal_pos (hq (ω i.val)) (q.apply_ne_top _)
  have hQ_prod : (prefixPMF Q n (prefixProj X n ω)).toReal =
      ∏ i : Fin n, (q (ω i.val)).toReal := by
    rw [prefixPMF_infinitePi, PMF.pi_apply, ENNReal.toReal_prod]; rfl
  have hQ_ppos : 0 < (prefixPMF Q n (prefixProj X n ω)).toReal :=
    hQ_prod ▸ Finset.prod_pos fun i _ ↦ hQ_pos i
  have hbirk : birkhoffAverage ℝ (shift X) (fun ω' ↦ -Real.log (q (ω' 0)).toReal) n ω =
      (1 / (n : ℝ)) * (-Real.log (prefixPMF Q n (prefixProj X n ω)).toReal) := by
    rw [hQ_prod, Real.log_prod fun i _ ↦ (hQ_pos i).ne', ← Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k ↦ -Real.log (q (ω k)).toReal) n]
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_eq_one_div]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [shift_iterate_apply, zero_add]
  change birkhoffAverage ℝ (shift X) _ n ω -
      (1 / (n : ℝ)) * infoFun P _ ω =
    (1 / (n : ℝ)) * Real.log ((prefixPMF P n (prefixProj X n ω)).toReal /
      (prefixPMF Q n (prefixProj X n ω)).toReal)
  rw [hbirk, infoFun_dynamicalRefinement_coordZero_eq, Real.log_div (hωpos n).ne' hQ_ppos.ne']
  ring

/-- Convergence of $\frac{1}{n}\mathrm{KL}(P^{(n)} \Vert q^{\otimes n})$ for any shift-preserving
law $P$ against a positive-mass memoryless reference $q^{\otimes \mathbb{N}}$. -/
theorem tendsto_klDiv_prefixPMF_infinitePi_div {P : Measure (ℕ → X)} [IsProbabilityMeasure P]
    (hP : MeasurePreserving (shift X) P P) {q : PMF X} (hq : ∀ x : X, q x ≠ 0) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      (klDiv (prefixPMF P n).toMeasure
        (prefixPMF (Measure.infinitePi fun _ : ℕ ↦ q.toMeasure) n).toMeasure).toReal)
      atTop (𝓝 (-(∑ x : X, P.real {ω : ℕ → X | ω 0 = x} * Real.log (q x).toReal) -
        dynamicalPartitionEntropy (shift X) P (Finpartition.ofFibers fun ω : ℕ → X ↦ ω 0))) := by
  obtain ⟨ω₀, -⟩ : (Set.univ : Set (ℕ → X)).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    one_ne_zero ((measure_univ (μ := P)).symm.trans (by rw [hemp, measure_empty]))
  have : Nonempty X := ⟨ω₀ 0⟩
  let π₀ : Finpartition (Set.univ : Set (ℕ → X)) := Finpartition.ofFibers fun ω ↦ ω 0
  have hπ₀ : ∀ A ∈ π₀.parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0) hA
  obtain ⟨hφ_meas, hφ_int, hφ_val⟩ := coordZero_log_observable P q
  refine (tendsto_const_nhds.sub (hP.tendsto_partitionEntropy_div hπ₀)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  let Q : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ q.toMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hkl_ne : klDiv (prefixPMF P n).toMeasure (prefixPMF Q n).toMeasure ≠ ⊤ :=
    (klDiv_toMeasure_ne_top_iff _ _).mpr fun u _ ↦ by
      rw [prefixPMF_infinitePi, PMF.pi_apply, Finset.prod_ne_zero_iff]; exact fun i _ ↦ hq (u i)
  have hpart : partitionEntropy P (π₀.dynamicalRefinement (shift X) n) =
      -∑ u : Fin n → X, (prefixPMF P n u).toReal * Real.log (prefixPMF P n u).toReal := by
    have hinfo : infoFun P (π₀.dynamicalRefinement (shift X) n) =
        fun ω ↦ -Real.log (prefixPMF P n (prefixProj X n ω)).toReal :=
      funext (infoFun_dynamicalRefinement_coordZero_eq P n)
    rw [← integral_infoFun_eq_partitionEntropy P
      (fun _ hB ↦ π₀.measurableSet_of_mem_dynamicalRefinement hπ₀ measurable_shift n hB),
      hinfo, integral_comp_prefixProj P n (fun u ↦ -Real.log (prefixPMF P n u).toReal),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_neg _ _
  have hcross : ∑ u : Fin n → X, (prefixPMF P n u).toReal * (-Real.log (prefixPMF Q n u).toReal) =
      -(n : ℝ) * ∑ x : X, P.real {ω : ℕ → X | ω 0 = x} * Real.log (q x).toReal := by
    rw [← integral_comp_prefixProj P n (fun u ↦ -Real.log (prefixPMF Q n u).toReal)]
    have hpt (ω : ℕ → X) : -Real.log (prefixPMF Q n (prefixProj X n ω)).toReal =
        ∑ i : Fin n, (-Real.log (q ((shift X)^[i.val] ω 0)).toReal) := by
      have hQ_pos (i : Fin n) : 0 < (q (ω i.val)).toReal :=
        ENNReal.toReal_pos (hq (ω i.val)) (q.apply_ne_top _)
      have hQp : (prefixPMF Q n (prefixProj X n ω)).toReal =
          ∏ i : Fin n, (q (ω i.val)).toReal := by
        rw [prefixPMF_infinitePi, PMF.pi_apply, ENNReal.toReal_prod]; rfl
      rw [hQp, Real.log_prod fun i _ ↦ (hQ_pos i).ne', ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [shift_iterate_apply, zero_add]
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((hP.iterate i.val).integrable_comp hφ_meas.aestronglyMeasurable).mpr hφ_int]
    have hinv (i : Fin n) :
        ∫ ω, -Real.log (q ((shift X)^[i.val] ω 0)).toReal ∂P =
          ∫ ω, -Real.log (q (ω 0)).toReal ∂P := by
      have hmp := hP.iterate i.val
      change ∫ ω, (fun ω' ↦ -Real.log (q (ω' 0)).toReal) ((shift X)^[i.val] ω) ∂P = _
      rw [← integral_map hmp.aemeasurable hφ_meas.aestronglyMeasurable, hmp.map_eq]
    simp_rw [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hφ_val]
    ring
  have hkl_eq : (klDiv (prefixPMF P n).toMeasure (prefixPMF Q n).toMeasure).toReal =
      -(n : ℝ) * (∑ x : X, P.real {ω : ℕ → X | ω 0 = x} * Real.log (q x).toReal) -
        partitionEntropy P (π₀.dynamicalRefinement (shift X) n) := by
    rw [toReal_klDiv_toMeasure hkl_ne, hpart, ← hcross]
    have hterm (u : Fin n → X) :
        (prefixPMF P n u).toReal *
            Real.log ((prefixPMF P n u).toReal / (prefixPMF Q n u).toReal) =
          (prefixPMF P n u).toReal * Real.log (prefixPMF P n u).toReal +
            (prefixPMF P n u).toReal * (-Real.log (prefixPMF Q n u).toReal) := by
      by_cases hPu : (prefixPMF P n u).toReal = 0
      · rw [hPu, zero_mul, zero_mul, zero_mul, add_zero]
      · have hQu : 0 < (prefixPMF Q n u).toReal := by
          rw [prefixPMF_infinitePi, PMF.pi_apply, ENNReal.toReal_prod]
          exact Finset.prod_pos fun i _ ↦ ENNReal.toReal_pos (hq (u i)) (q.apply_ne_top _)
        rw [Real.log_div hPu hQu.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib]; ring
  change _ = (1 / (n : ℝ)) * (klDiv (prefixPMF P n).toMeasure (prefixPMF Q n).toMeasure).toReal
  rw [hkl_eq]; field_simp [hn_pos.ne']

/-- **Ergodic Log-Likelihood-Ratio Hypothesis Testing**: under $P$-a.e. convergence of the
normalized prefix LLR to $\bar{D} > 0$, any threshold rate $\tau \in (0, \bar{D})$ achieves
$Q^{(n)}(A_n) \le e^{-n\tau}$ and $P^{(n)}(A_n^c) \to 0$. -/
theorem ergodic_llr_test_errors_tendsto {P Q : Measure (ℕ → X)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {barD : ℝ}
    (hllr : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * Real.log ((prefixPMF P n (prefixProj X n ω)).toReal /
        (prefixPMF Q n (prefixProj X n ω)).toReal)) atTop (𝓝 barD))
    {τ : ℝ} (hτ0 : 0 < τ) (hτD : τ < barD) :
    (∀ n : ℕ,
      pmfFalseAlarm (prefixPMF Q n)
        (llrAcceptSet (prefixPMF P n) (prefixPMF Q n) ((n : ℝ) * τ)) ≤
        Real.exp (-(n : ℝ) * τ)) ∧
    Tendsto (fun n : ℕ ↦
      pmfMissError (prefixPMF P n)
        (llrAcceptSet (prefixPMF P n) (prefixPMF Q n) ((n : ℝ) * τ))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
      pmfMissError (prefixPMF P n)
        (llrAcceptSet (prefixPMF P n) (prefixPMF Q n) ((n : ℝ) * τ)) +
        pmfFalseAlarm (prefixPMF Q n)
          (llrAcceptSet (prefixPMF P n) (prefixPMF Q n) ((n : ℝ) * τ))) atTop (𝓝 0) := by
  have hfa (n : ℕ) : pmfFalseAlarm (prefixPMF Q n)
      (llrAcceptSet (prefixPMF P n) (prefixPMF Q n) ((n : ℝ) * τ)) ≤ Real.exp (-(n : ℝ) * τ) := by
    simpa [neg_mul] using llr_falseAlarm_le_exp_neg (prefixPMF P n) (prefixPMF Q n) ((n : ℝ) * τ)
  have hmiss : Tendsto (fun n : ℕ ↦ pmfMissError (prefixPMF P n)
      (llrAcceptSet (prefixPMF P n) (prefixPMF Q n) ((n : ℝ) * τ))) atTop (𝓝 0) := by
    classical
    let Aₙ (n : ℕ) : Finset (Fin n → X) :=
      llrAcceptSet (prefixPMF P n) (prefixPMF Q n) ((n : ℝ) * τ)
    let g (n : ℕ) (ω : ℕ → X) : ℝ := if prefixProj X n ω ∈ Aₙ n then 0 else 1
    have hg_meas (n : ℕ) : Measurable (g n) :=
      measurable_comp_prefixProj n (fun u ↦ if u ∈ Aₙ n then 0 else 1)
    have hg_int_eq (n : ℕ) : ∫ ω, g n ω ∂P = pmfMissError (prefixPMF P n) (Aₙ n) := by
      rw [integral_comp_prefixProj P n (fun u ↦ if u ∈ Aₙ n then 0 else 1), pmfMissError_def,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ Aₙ n)]
      have h1 : ∑ u ∈ Finset.univ.filter (fun u ↦ u ∈ Aₙ n),
          (prefixPMF P n u).toReal * (if u ∈ Aₙ n then (0 : ℝ) else 1) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      have h2 : Finset.univ.filter (fun u ↦ u ∉ Aₙ n) = (Aₙ n)ᶜ := by ext u; simp
      rw [h1, zero_add, h2]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hnot : u ∉ Aₙ n := Finset.mem_compl.mp hu; simp [hnot]
    have hg_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖g n ω‖ ≤ (1 : ℝ) :=
      Eventually.of_forall fun ω ↦ by dsimp only [g]; split_ifs <;> simp
    have hg_ae0 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ g n ω) atTop (𝓝 0) := by
      filter_upwards [hllr, ae_all_iff.mpr fun n ↦ ae_prefixPMF_pos P n] with ω hωllr hωpos
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hωllr.eventually (lt_mem_nhds hτD)] with n hn1 hgt
      have hmem : prefixProj X n ω ∈ Aₙ n := by
        rw [mem_llrAcceptSet_iff]
        by_cases hQ0 : (prefixPMF Q n (prefixProj X n ω)).toReal = 0
        · rw [hQ0, mul_zero]; exact hωpos n
        · have hQ_p : 0 < (prefixPMF Q n (prefixProj X n ω)).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ0)
          have hn_p : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          have hmul := mul_lt_mul_of_pos_left hgt hn_p
          rw [← mul_assoc, one_div, mul_inv_cancel₀ hn_p.ne', one_mul] at hmul
          exact (lt_div_iff₀ hQ_p).mp ((Real.lt_log_iff_exp_lt (div_pos (hωpos n) hQ_p)).mp hmul)
      simp [g, hmem]
    simpa only [hg_int_eq, integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ ↦ (1 : ℝ)) (fun n ↦ (hg_meas n).aestronglyMeasurable) (integrable_const 1)
      hg_bound hg_ae0
  have hfa0 : Tendsto (fun n : ℕ ↦ pmfFalseAlarm (prefixPMF Q n)
      (llrAcceptSet (prefixPMF P n) (prefixPMF Q n) ((n : ℝ) * τ))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * τ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <|
        (Filter.tendsto_neg_atTop_atBot.comp
          (Tendsto.atTop_mul_const hτ0 tendsto_natCast_atTop_atTop)).congr fun n ↦ by
            simp [Function.comp_apply, neg_mul]
    exact squeeze_zero (fun _ ↦ pmfFalseAlarm_nonneg _ _) hfa hexp0
  exact ⟨hfa, hmiss, by simpa using hmiss.add hfa0⟩

/-- Ergodic hypothesis-testing corollary against a positive-mass memoryless reference
$Q = q^{\otimes \mathbb{N}}$. -/
theorem ergodic_llr_test_infinitePi_errors_tendsto {P : Measure (ℕ → X)} [IsProbabilityMeasure P]
    (hP : Ergodic (shift X) P) {q : PMF X} (hq : ∀ x : X, q x ≠ 0) {τ : ℝ} (hτ0 : 0 < τ)
    (hτD : τ < -(∑ x : X, P.real {ω : ℕ → X | ω 0 = x} * Real.log (q x).toReal) -
      dynamicalPartitionEntropy (shift X) P (Finpartition.ofFibers fun ω : ℕ → X ↦ ω 0)) :
    (∀ n : ℕ, pmfFalseAlarm (prefixPMF (Measure.infinitePi fun _ : ℕ ↦ q.toMeasure) n)
      (llrAcceptSet (prefixPMF P n)
        (prefixPMF (Measure.infinitePi fun _ : ℕ ↦ q.toMeasure) n) ((n : ℝ) * τ)) ≤
      Real.exp (-(n : ℝ) * τ)) ∧
    Tendsto (fun n : ℕ ↦ pmfMissError (prefixPMF P n)
      (llrAcceptSet (prefixPMF P n)
        (prefixPMF (Measure.infinitePi fun _ : ℕ ↦ q.toMeasure) n) ((n : ℝ) * τ))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ pmfMissError (prefixPMF P n)
      (llrAcceptSet (prefixPMF P n)
        (prefixPMF (Measure.infinitePi fun _ : ℕ ↦ q.toMeasure) n) ((n : ℝ) * τ)) +
      pmfFalseAlarm (prefixPMF (Measure.infinitePi fun _ : ℕ ↦ q.toMeasure) n)
        (llrAcceptSet (prefixPMF P n)
          (prefixPMF (Measure.infinitePi fun _ : ℕ ↦ q.toMeasure) n) ((n : ℝ) * τ))) atTop (𝓝 0) :=
  ergodic_llr_test_errors_tendsto (ae_tendsto_prefix_llr_infinitePi hP hq) hτ0 hτD

end ErgodicTestingFintype

section BernoulliShiftAndWitnesses

/-- Kolmogorov's zero-one law implies shift-ergodicity of any infinite product probability measure
`Measure.infinitePi (fun _ ↦ p)`. -/
theorem ergodic_shift_infinitePi {X : Type*} [MeasurableSpace X] (p : Measure X)
    [IsProbabilityMeasure p] : Ergodic (TauCeti.Probability.shift X)
      (Measure.infinitePi fun _ : ℕ ↦ p) := by
  open TauCeti.Probability in
  let μ : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ p
  refine Ergodic.of_preimage_eq (measurePreserving_shift_infinitePi p) fun s hs hshift ↦ ?_
  let m : ℕ → MeasurableSpace (ℕ → X) :=
    fun k ↦ MeasurableSpace.comap (fun ω : ℕ → X ↦ ω k) ‹MeasurableSpace X›
  have hindep : ProbabilityTheory.iIndep m μ :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ p) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id
  have hiter (k : ℕ) : ((shift X)^[k]) ⁻¹' s = s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hshift]
  have htail : MeasurableSet[Filter.limsup m atTop] s := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    refine MeasurableSpace.measurableSet_iInf.mpr fun k ↦ ?_
    rw [← hiter k]
    have hms : @Measurable (ℕ → X) (ℕ → X) (⨆ n ≥ k, m n) MeasurableSpace.pi ((shift X)^[k]) :=
      (@measurable_pi_iff (ℕ → X) ℕ (fun _ ↦ X) (⨆ n ≥ k, m n) _ _).mpr fun j ↦ by
        have hle : m (j + k) ≤ ⨆ n ≥ k, m n :=
          le_iSup₂_of_le (j + k) (Nat.le_add_left k j) le_rfl
        have hc : @Measurable (ℕ → X) X (⨆ n ≥ k, m n) ‹MeasurableSpace X›
            (fun ω : ℕ → X ↦ ω (j + k)) :=
          @Measurable.mono (ℕ → X) X (m (j + k)) (⨆ n ≥ k, m n)
            ‹MeasurableSpace X› ‹MeasurableSpace X› _ (Measurable.of_comap_le le_rfl) hle le_rfl
        simpa only [funext fun ω ↦ shift_iterate_apply k j ω] using hc
    exact hms hs
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ,
    prob_compl_eq_zero_iff₀ hs.nullMeasurableSet]
  exact ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun k ↦ le_iSup m k) hindep htail

/-- Concrete `[Nontrivial]` binary hypothesis-testing witness on `Bool` comparing
$\mathrm{Ber}(3/4)$ against $\mathrm{Ber}(1/2)$. -/
theorem exists_bool_bernoulli_stein_witness :
    ∃ (p q : PMF Bool), Nontrivial Bool ∧
      klDiv p.toMeasure q.toMeasure ≠ ⊤ ∧
      0 < (klDiv p.toMeasure q.toMeasure).toReal ∧
      optFalseAlarm p q (1 / 4) = 1 / 2 ∧
      Tendsto (fun n : ℕ ↦
        -(1 / (n : ℝ)) * Real.log (optFalseAlarm (PMF.pi fun _ : Fin n ↦ p)
          (PMF.pi fun _ : Fin n ↦ q) (1 / 4)))
        atTop (𝓝 (klDiv p.toMeasure q.toMeasure).toReal) ∧
      Ergodic (TauCeti.Probability.shift Bool) (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) := by
  have hp1 : ((3 / 4 : ℝ≥0) : ℝ≥0∞) + ((1 / 4 : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]; exact_mod_cast (by norm_num : (3 / 4 : ℝ≥0) + 1 / 4 = 1)
  have hq1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]; exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
  let p : PMF Bool := PMF.ofFintype (fun b ↦ if b then ((3 / 4 : ℝ≥0) : ℝ≥0∞)
    else ((1 / 4 : ℝ≥0) : ℝ≥0∞)) (by rw [Fintype.sum_bool]; exact hp1)
  let q : PMF Bool := PMF.ofFintype (fun _ ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞))
    (by rw [Fintype.sum_bool]; exact hq1)
  have hp_t : (p true).toReal = 3 / 4 := by simp [p]
  have hq_v (b : Bool) : (q b).toReal = 1 / 2 := by simp [q]
  have hkl_ne : klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
    (klDiv_toMeasure_ne_top_iff p q).mpr fun b _ ↦ by simp [q]
  have hpq_ne : p.toMeasure ≠ q.toMeasure := by
    rw [Ne, PMF.toMeasure_inj]; intro heq
    have htrue := congrArg (fun r : PMF Bool ↦ (r true).toReal) heq
    rw [hp_t, hq_v true] at htrue; norm_num at htrue
  have hkl_pos : 0 < (klDiv p.toMeasure q.toMeasure).toReal :=
    ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hpq_ne) hkl_ne
  have hopt : optFalseAlarm p q (1 / 4) = 1 / 2 := by
    refine le_antisymm ?_ ((le_optFalseAlarm_iff p q (by norm_num)).mpr fun A hA ↦ ?_)
    · have hmiss : pmfMissError p {true} ≤ 1 / 4 := by
        rw [pmfMissError_eq_one_sub, Finset.sum_singleton, hp_t]; norm_num
      exact (optFalseAlarm_le_of_pmfMissError_le p q hmiss).trans_eq
        (by rw [pmfFalseAlarm_def, Finset.sum_singleton, hq_v true])
    · have hne : A ≠ ∅ := fun hemp ↦ by rw [hemp, pmfMissError_empty] at hA; norm_num at hA
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact (hq_v b).symm.trans_le (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hb)
  exact ⟨p, q, inferInstance, hkl_ne, hkl_pos, hopt,
    chernoff_stein_exponent p q hkl_ne ⟨by norm_num, by norm_num⟩,
    ergodic_shift_infinitePi p.toMeasure⟩

end BernoulliShiftAndWitnesses

end InformationTheory
