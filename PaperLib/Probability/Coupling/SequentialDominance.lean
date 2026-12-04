module

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Sequential Stochastic Dominance for Finite Sums and Multiplicative Chernoff Bounds

This module formalizes sequential (adapted prefix-conditional) stochastic dominance for finite sums
of real random variables (Frieze and Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2016, §23.9) and its specialization to sequential `{0, 1}` Bernoulli trials with
multiplicative Chernoff tail bounds:

* **General sequential real-sum dominance**: if `X : Fin n → Ω → ℝ` consists of measurable random
  variables with countable range on `(Ω, P)` and `Y : Fin n → Ω' → ℝ` consists of mutually
  independent measurable random variables on `(Ω', Q)`, and on every positive-probability prefix
  fiber `{ω | ∀ j < k, X j ω = x j}` the conditional upper tail of `X k` dominates the marginal
  upper tail of `Y k`, then the sum `∑ i, X i` stochastically dominates `∑ i, Y i` on `ℝ` (with
  closed and open upper/lower tail inequalities, plus the dual upper-bound direction).
* **Sequential Bernoulli dominance and multiplicative Chernoff bounds**: if `X : Fin n → Ω → Bool`
  satisfies `(p : ℝ) ≤ (P[|prefix]).real {ω | X k ω = true}` on every positive-probability Boolean
  prefix, then `∑ i, (X i ω).toNat` stochastically dominates `Bin(n, p)` (realized on
  `bernoulliHomMeasure (Fin n) p`) and satisfies the Bennett-rate (`δ ∈ [0, 1)`) and universal
  quadratic (`δ ≥ 0`, both `≤` and `<`) multiplicative Chernoff lower-tail bounds, together with
  dual upper-tail Chernoff bounds under `(P[|prefix]).real {ω | X k ω = true} ≤ (p : ℝ)`.
* **Finite `PMF` specializations and sharpness witnesses**: measure-free `PMF` wrappers on finite
  sample spaces `[Fintype Ω]`, a genuinely non-independent correlated 2-step Markov witness on
  `Fin 2 → Bool` dominating `Bin(2, 1/2)`, and a sharpness counterexample refuting sum dominance
  when conditional dominance fails on a single prefix despite both marginals dominating `Ber(1/2)`.

## Main declarations

* `ProbabilityTheory.isStochasticallyDominated_map_sum_of_prefix_cond_ge`,
  `ProbabilityTheory.measureReal_sum_ge_of_prefix_cond_ge`,
  `ProbabilityTheory.measureReal_sum_gt_of_prefix_cond_ge`,
  `ProbabilityTheory.measureReal_sum_lt_of_prefix_cond_ge`,
  `ProbabilityTheory.measureReal_sum_le_of_prefix_cond_ge`,
  `ProbabilityTheory.isStochasticallyDominated_map_sum_of_prefix_cond_le`,
  `ProbabilityTheory.measureReal_sum_ge_le_of_prefix_cond_le`,
  `ProbabilityTheory.measureReal_sum_gt_le_of_prefix_cond_le`: general sequential real-sum
  stochastic dominance in both directions.
* `ProbabilityTheory.hasLaw_sum_toNat_bernoulliHomMeasure`,
  `ProbabilityTheory.isStochasticallyDominated_sum_bool_of_prefix_cond_ge`,
  `ProbabilityTheory.measureReal_sum_bool_le_binomial_of_prefix_cond_ge`,
  `ProbabilityTheory.measureReal_sum_bool_le_exp_bennettRate_of_prefix_cond_ge`,
  `ProbabilityTheory.measureReal_sum_bool_le_exp_of_prefix_cond_ge`,
  `ProbabilityTheory.measureReal_sum_bool_lt_le_exp_of_prefix_cond_ge`,
  `ProbabilityTheory.measureReal_sum_bool_ge_le_exp_of_prefix_cond_le`,
  `ProbabilityTheory.measureReal_sum_bool_ge_le_exp_div_three_of_prefix_cond_le`: sequential
  Bernoulli sum dominance and multiplicative Chernoff lower/upper tail bounds.
* `ProbabilityTheory.pmf_sum_ge_of_prefix_cond_ge`,
  `ProbabilityTheory.pmf_sum_bool_le_exp_of_prefix_cond_ge`,
  `ProbabilityTheory.pmf_sum_bool_lt_le_exp_of_prefix_cond_ge`: finite `PMF` specializations.
* `ProbabilityTheory.exists_correlated_sequential_bernoulli_dominance_witness`,
  `ProbabilityTheory.exists_prefix_failure_not_stochastically_dominated`: non-vacuity and
  single-prefix sharpness witnesses.
-/

public section

open MeasureTheory Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Hybrid telescoping and general sequential real-sum dominance -/

section SequentialRealDominance

private def hybridSum {Ω Ω' : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (Y : Fin n → Ω' → ℝ)
    (m : ℕ) (p : Ω × Ω') : ℝ :=
  ∑ i : Fin n, if i.1 < m then X i p.1 else Y i p.2

private def prefixSum {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (k : Fin n) (ω : Ω) : ℝ :=
  ∑ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω

private def suffixSum {Ω' : Type*} {n : ℕ} (Y : Fin n → Ω' → ℝ) (k : Fin n) (ω' : Ω') : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.1 < i.1), Y i ω'

private lemma measurable_hybridSum {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (m : ℕ) :
    Measurable (hybridSum X Y m) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  by_cases hi : i.1 < m
  · simp only [hi, ↓reduceIte]
    exact (hX i).comp measurable_fst
  · simp only [hi, ↓reduceIte]
    exact (hY i).comp measurable_snd

private lemma measurable_suffixSum {Ω' : Type*} [MeasurableSpace Ω']
    {n : ℕ} {Y : Fin n → Ω' → ℝ} (hY : ∀ i, Measurable (Y i)) (k : Fin n) :
    Measurable (suffixSum Y k) :=
  Finset.measurable_sum _ fun i _ ↦ hY i

private lemma hybridSum_eq_split {Ω Ω' : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (Y : Fin n → Ω' → ℝ) (k : Fin n) (m : ℕ) (hm_lt : ∀ i : Fin n, i.1 < k.1 → i.1 < m)
    (hm_gt : ∀ i : Fin n, k.1 < i.1 → ¬ i.1 < m) (p : Ω × Ω') :
    hybridSum X Y m p =
      prefixSum X k p.1 + (if k.1 < m then X k p.1 else Y k p.2) + suffixSum Y k p.2 := by
  unfold hybridSum prefixSum suffixSum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k.1)]
  have hpref : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k.1),
        if i.1 < m then X i p.1 else Y i p.2) =
      ∑ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ p.1 := by
    symm
    refine Finset.sum_bij (fun (j : Fin k.1) _ ↦ (⟨j.1, j.2.trans k.2⟩ : Fin n))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)
    have hj : j.1 < m := hm_lt ⟨j.1, j.2.trans k.2⟩ j.2
    simp [hj]
  have hk_mem : k ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_irrefl _⟩
  rw [hpref, ← Finset.add_sum_erase _ _ hk_mem]
  have herase : (Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k.1)).erase k =
      Finset.univ.filter (fun i : Fin n ↦ k.1 < i.1) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [herase]
  have hsuff : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.1 < i.1),
        if i.1 < m then X i p.1 else Y i p.2) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.1 < i.1), Y i p.2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hni : ¬ i.1 < m := hm_gt i (Finset.mem_filter.mp hi).2
    simp [hni]
  rw [hsuff, add_assoc]

private lemma prod_fiber_hybridSum_curr {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (k : Fin n) (x : Fin k.1 → ℝ) (t : ℝ) :
    (P.prod Q) (({ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} ×ˢ Set.univ) ∩
        {p | t ≤ hybridSum X Y k.1 p}) =
      P {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} *
        ∫⁻ ω', Q {ω₁' | t - (∑ j : Fin k.1, x j) - suffixSum Y k ω' ≤ Y k ω₁'} ∂Q := by
  let F : Set Ω := {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}
  let c : ℝ := ∑ j : Fin k.1, x j
  let S : Ω' → ℝ := suffixSum Y k
  have hset : (F ×ˢ Set.univ) ∩ {p : Ω × Ω' | t ≤ hybridSum X Y k.1 p} =
      F ×ˢ {ω' : Ω' | t - c ≤ Y k ω' + S ω'} := by
    ext ⟨ω, ω'⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq]
    refine ⟨fun ⟨hω, ht⟩ ↦ ⟨hω, ?_⟩, fun ⟨hω, ht⟩ ↦ ⟨hω, ?_⟩⟩
    · rw [hybridSum_eq_split X Y k k.1 (fun _ h ↦ h) (fun _ h ↦ by omega)] at ht
      simp only [Nat.lt_irrefl, ↓reduceIte] at ht
      have hpref : prefixSum X k ω = c := Finset.sum_congr rfl fun j _ ↦ hω j
      linarith
    · rw [hybridSum_eq_split X Y k k.1 (fun _ h ↦ h) (fun _ h ↦ by omega)]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      have hpref : prefixSum X k ω = c := Finset.sum_congr rfl fun j _ ↦ hω j
      linarith
  rw [hset, Measure.prod_prod]
  congr 1
  have hk_not : k ∉ Finset.univ.filter (fun i : Fin n ↦ k.1 < i.1) := by simp
  have hindep : IndepFun (Y k) S Q := by
    have hS_eq : S = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.1 < i.1), Y i := by
      ext ω'; simp [S, suffixSum]
    rw [hS_eq]
    exact (hY_indep.indepFun_finsetSum_of_notMem hY hk_not).symm
  have hS_meas : Measurable S := measurable_suffixSum hY k
  have hB_meas : MeasurableSet {q : ℝ × ℝ | t - c ≤ q.1 + q.2} :=
    measurableSet_le measurable_const (measurable_fst.add measurable_snd)
  have hmap_eq : Q.map (fun ω' ↦ (Y k ω', S ω')) = (Q.prod Q).map (Prod.map (Y k) S) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hY k).aemeasurable hS_meas.aemeasurable).mp hindep,
      Measure.map_prod_map Q Q (hY k) hS_meas]
  have hQ_eq : Q {ω' | t - c ≤ Y k ω' + S ω'} =
      (Q.prod Q) {p : Ω' × Ω' | t - c ≤ Y k p.1 + S p.2} := by
    have h1 : Q {ω' | t - c ≤ Y k ω' + S ω'} =
        (Q.map (fun ω' ↦ (Y k ω', S ω'))) {q : ℝ × ℝ | t - c ≤ q.1 + q.2} :=
      (Measure.map_apply ((hY k).prodMk hS_meas) hB_meas).symm
    have h2 : (Q.prod Q) {p : Ω' × Ω' | t - c ≤ Y k p.1 + S p.2} =
        ((Q.prod Q).map (Prod.map (Y k) S)) {q : ℝ × ℝ | t - c ≤ q.1 + q.2} :=
      (Measure.map_apply ((hY k).prodMap hS_meas) hB_meas).symm
    rw [h1, h2, hmap_eq]
  have hE_meas : MeasurableSet {p : Ω' × Ω' | t - c ≤ Y k p.1 + S p.2} :=
    hB_meas.preimage ((hY k).prodMap hS_meas)
  rw [hQ_eq, Measure.prod_apply_symm hE_meas]
  refine lintegral_congr fun ω' ↦ ?_
  congr 1; ext ω₁'; simp only [mem_preimage, mem_ofPred_eq]; constructor <;> intro h <;> linarith

private lemma prod_fiber_hybridSum_succ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (k : Fin n) (x : Fin k.1 → ℝ) (t : ℝ) :
    (P.prod Q) (({ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} ×ˢ Set.univ) ∩
        {p | t ≤ hybridSum X Y (k.1 + 1) p}) =
      P {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} *
        ∫⁻ ω', (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}])
          {ω | t - (∑ j : Fin k.1, x j) - suffixSum Y k ω' ≤ X k ω} ∂Q := by
  let F : Set Ω := {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}
  let c : ℝ := ∑ j : Fin k.1, x j
  let S : Ω' → ℝ := suffixSum Y k
  have hF_meas : MeasurableSet F := by
    have hF_eq : F = ⋂ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ⁻¹' {x j} := by
      ext ω; simp [F]
    rw [hF_eq]
    exact MeasurableSet.iInter fun j ↦ hX _ (measurableSet_singleton _)
  let E : Set (Ω × Ω') := {p | t - c ≤ X k p.1 + S p.2}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (((hX k).comp measurable_fst).add ((measurable_suffixSum hY k).comp measurable_snd))
  have hset : (F ×ˢ Set.univ) ∩ {p : Ω × Ω' | t ≤ hybridSum X Y (k.1 + 1) p} =
      (F ×ˢ Set.univ) ∩ E := by
    ext ⟨ω, ω'⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq, E]
    refine ⟨fun ⟨hω, ht⟩ ↦ ⟨hω, ?_⟩, fun ⟨hω, ht⟩ ↦ ⟨hω, ?_⟩⟩
    · rw [hybridSum_eq_split X Y k (k.1 + 1) (fun _ h ↦ by omega) (fun _ h ↦ by omega)] at ht
      simp only [Nat.lt_succ_self, ↓reduceIte] at ht
      have hpref : prefixSum X k ω = c := Finset.sum_congr rfl fun j _ ↦ hω j
      linarith
    · rw [hybridSum_eq_split X Y k (k.1 + 1) (fun _ h ↦ by omega) (fun _ h ↦ by omega)]
      simp only [Nat.lt_succ_self, ↓reduceIte]
      have hpref : prefixSum X k ω = c := Finset.sum_congr rfl fun j _ ↦ hω j
      linarith
  rw [hset]
  by_cases hPF : P F = 0
  · have hzero : (P.prod Q) ((F ×ˢ Set.univ) ∩ E) = 0 :=
      measure_mono_null Set.inter_subset_left (by simp [Measure.prod_prod, hPF])
    rw [hzero, hPF, zero_mul]
  · have _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hPF
    have hprod_cond : P F * ((P[|F]).prod Q) E = (P.prod Q) ((F ×ˢ Set.univ) ∩ E) := by
      rw [Measure.prod_apply hE_meas, cond, lintegral_smul_measure, smul_eq_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel hPF (measure_ne_top P F), one_mul,
        ← lintegral_indicator hF_meas,
        Measure.prod_apply ((hF_meas.prod MeasurableSet.univ).inter hE_meas)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ F
      · rw [Set.indicator_of_mem hω]
        congr 1; ext ω'; simp [hω]
      · rw [Set.indicator_of_notMem hω]
        have hemp : Prod.mk ω ⁻¹' ((F ×ˢ Set.univ) ∩ E) = ∅ := by ext ω'; simp [hω]
        rw [hemp, measure_empty]
    rw [← hprod_cond, Measure.prod_apply_symm hE_meas]
    congr 1
    refine lintegral_congr fun ω' ↦ ?_
    congr 1; ext ω; simp only [mem_preimage, mem_ofPred_eq, E]
    constructor <;> intro h <;> linarith

private lemma tsum_fiber_prod_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω')
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hX_cnt : ∀ i, (Set.range (X i)).Countable) (k : Fin n)
    {E : Set (Ω × Ω')} (hE : MeasurableSet E) :
    (P.prod Q) E =
      ∑' b : (∀ j : Fin k.1, Set.range (X ⟨j.1, j.2.trans k.2⟩)),
        (P.prod Q)
          (({ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = (b j).1} ×ˢ Set.univ) ∩ E) := by
  let _ : ∀ j : Fin k.1, Countable (Set.range (X ⟨j.1, j.2.trans k.2⟩)) :=
    fun j ↦ (hX_cnt _).to_subtype
  let F : (∀ j : Fin k.1, Set.range (X ⟨j.1, j.2.trans k.2⟩)) → Set Ω :=
    fun b ↦ {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = (b j).1}
  have hF_meas : ∀ b, MeasurableSet ((F b ×ˢ (Set.univ : Set Ω')) ∩ E) := fun b ↦ by
    have hFb : MeasurableSet (F b) := by
      have heq : F b = ⋂ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ⁻¹' {(b j).1} := by
        ext ω; simp [F]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ hX _ (measurableSet_singleton _)
    exact (hFb.prod MeasurableSet.univ).inter hE
  have hdisj : Pairwise fun b₁ b₂ ↦
      Disjoint ((F b₁ ×ˢ (Set.univ : Set Ω')) ∩ E) ((F b₂ ×ˢ (Set.univ : Set Ω')) ∩ E) := by
    intro b₁ b₂ hbne
    rw [Set.disjoint_iff]
    rintro ⟨ω, ω'⟩ ⟨⟨⟨h₁, _⟩, _⟩, ⟨⟨h₂, _⟩, _⟩⟩
    refine hbne (funext fun j ↦ Subtype.ext ?_)
    exact (h₁ j).symm.trans (h₂ j)
  have hcov : (⋃ b, (F b ×ˢ (Set.univ : Set Ω')) ∩ E) = E := by
    ext ⟨ω, ω'⟩
    simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨_, _, hpE⟩ ↦ hpE,
      fun hpE ↦ ⟨fun j ↦ ⟨X ⟨j.1, j.2.trans k.2⟩ ω, Set.mem_range_self ω⟩, fun _ ↦ rfl, hpE⟩⟩
  conv_lhs => rw [← hcov]
  exact measure_iUnion hdisj hF_meas

private lemma measure_sum_ge_of_prefix_cond_ge_aux {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ, Q.real {ω' | t ≤ Y k ω'} ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω})
    (t : ℝ) :
    Q {ω' | t ≤ ∑ i : Fin n, Y i ω'} ≤ P {ω | t ≤ ∑ i : Fin n, X i ω} := by
  have hstep : ∀ m : ℕ, m ≤ n →
      (P.prod Q) {p | t ≤ hybridSum X Y 0 p} ≤ (P.prod Q) {p | t ≤ hybridSum X Y m p} := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      refine (ih (Nat.le_of_succ_le hm)).trans ?_
      let k : Fin n := ⟨m, hm⟩
      have hm₀ : MeasurableSet {p : Ω × Ω' | t ≤ hybridSum X Y k.1 p} :=
        measurableSet_le measurable_const (measurable_hybridSum hX hY k.1)
      have hm₁ : MeasurableSet {p : Ω × Ω' | t ≤ hybridSum X Y (k.1 + 1) p} :=
        measurableSet_le measurable_const (measurable_hybridSum hX hY (k.1 + 1))
      rw [show m = k.1 from rfl,
        tsum_fiber_prod_eq P Q hX hX_range k hm₀,
        tsum_fiber_prod_eq P Q hX hX_range k hm₁]
      refine tsum_le_tsum fun b ↦ ?_
      rw [prod_fiber_hybridSum_curr hY hY_indep k (fun j ↦ (b j).1) t,
        prod_fiber_hybridSum_succ hX hY k (fun j ↦ (b j).1) t]
      let F : Set Ω := {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = (b j).1}
      by_cases hPF : P F = 0
      · simp [F, hPF]
      · refine mul_le_mul_right (lintegral_mono fun ω' ↦ ?_) (P F)
        have _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hPF
        have hPF_pos : 0 < P.real F :=
          ENNReal.toReal_pos hPF (measure_ne_top P F)
        have hreal := hdom k (fun j ↦ (b j).1) hPF_pos
          (t - (∑ j : Fin k.1, (b j).1) - suffixSum Y k ω')
        rwa [measureReal_def, measureReal_def,
          ENNReal.toReal_le_toReal (measure_ne_top Q _) (measure_ne_top (P[|F]) _)] at hreal
  have h0 : (P.prod Q) {p | t ≤ hybridSum X Y 0 p} = Q {ω' | t ≤ ∑ i : Fin n, Y i ω'} := by
    have heq : {p : Ω × Ω' | t ≤ hybridSum X Y 0 p} =
        Set.univ ×ˢ {ω' : Ω' | t ≤ ∑ i : Fin n, Y i ω'} := by
      ext ⟨ω, ω'⟩; simp [hybridSum]
    rw [heq, Measure.prod_prod, measure_univ, one_mul]
  have hn : (P.prod Q) {p | t ≤ hybridSum X Y n p} = P {ω | t ≤ ∑ i : Fin n, X i ω} := by
    have heq : {p : Ω × Ω' | t ≤ hybridSum X Y n p} =
        {ω : Ω | t ≤ ∑ i : Fin n, X i ω} ×ˢ Set.univ := by
      ext ⟨ω, ω'⟩; simp [hybridSum, Fin.is_lt]
    rw [heq, Measure.prod_prod, measure_univ, mul_one]
  exact h0 ▸ hn ▸ hstep n le_rfl

private lemma measure_sum_ge_le_of_prefix_cond_le_aux {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ,
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω} ≤
          Q.real {ω' | t ≤ Y k ω'})
    (t : ℝ) :
    P {ω | t ≤ ∑ i : Fin n, X i ω} ≤ Q {ω' | t ≤ ∑ i : Fin n, Y i ω'} := by
  have hstep : ∀ m : ℕ, m ≤ n →
      (P.prod Q) {p | t ≤ hybridSum X Y m p} ≤ (P.prod Q) {p | t ≤ hybridSum X Y 0 p} := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      refine le_trans ?_ (ih (Nat.le_of_succ_le hm))
      let k : Fin n := ⟨m, hm⟩
      have hm₀ : MeasurableSet {p : Ω × Ω' | t ≤ hybridSum X Y k.1 p} :=
        measurableSet_le measurable_const (measurable_hybridSum hX hY k.1)
      have hm₁ : MeasurableSet {p : Ω × Ω' | t ≤ hybridSum X Y (k.1 + 1) p} :=
        measurableSet_le measurable_const (measurable_hybridSum hX hY (k.1 + 1))
      rw [show m = k.1 from rfl,
        tsum_fiber_prod_eq P Q hX hX_range k hm₁,
        tsum_fiber_prod_eq P Q hX hX_range k hm₀]
      refine tsum_le_tsum fun b ↦ ?_
      rw [prod_fiber_hybridSum_succ hX hY k (fun j ↦ (b j).1) t,
        prod_fiber_hybridSum_curr hY hY_indep k (fun j ↦ (b j).1) t]
      let F : Set Ω := {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = (b j).1}
      by_cases hPF : P F = 0
      · simp [F, hPF]
      · refine mul_le_mul_right (lintegral_mono fun ω' ↦ ?_) (P F)
        have _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hPF
        have hPF_pos : 0 < P.real F :=
          ENNReal.toReal_pos hPF (measure_ne_top P F)
        have hreal := hdom k (fun j ↦ (b j).1) hPF_pos
          (t - (∑ j : Fin k.1, (b j).1) - suffixSum Y k ω')
        rwa [measureReal_def, measureReal_def,
          ENNReal.toReal_le_toReal (measure_ne_top (P[|F]) _) (measure_ne_top Q _)] at hreal
  have h0 : (P.prod Q) {p | t ≤ hybridSum X Y 0 p} = Q {ω' | t ≤ ∑ i : Fin n, Y i ω'} := by
    have heq : {p : Ω × Ω' | t ≤ hybridSum X Y 0 p} =
        Set.univ ×ˢ {ω' : Ω' | t ≤ ∑ i : Fin n, Y i ω'} := by
      ext ⟨ω, ω'⟩; simp [hybridSum]
    rw [heq, Measure.prod_prod, measure_univ, one_mul]
  have hn : (P.prod Q) {p | t ≤ hybridSum X Y n p} = P {ω | t ≤ ∑ i : Fin n, X i ω} := by
    have heq : {p : Ω × Ω' | t ≤ hybridSum X Y n p} =
        {ω : Ω | t ≤ ∑ i : Fin n, X i ω} ×ˢ Set.univ := by
      ext ⟨ω, ω'⟩; simp [hybridSum, Fin.is_lt]
    rw [heq, Measure.prod_prod, measure_univ, mul_one]
  exact hn ▸ h0 ▸ hstep n le_rfl

/-- **Sequential stochastic dominance for finite sums of real random variables**: if each `X i` is
measurable with countable range on `(Ω, P)`, `(Y i)` are mutually independent measurable real
random variables on `(Ω', Q)`, and on every positive-probability prefix fiber
`{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}` the conditional upper tail of `X k`
dominates the marginal upper tail of `Y k`, then the pushforward law of `∑ i, X i` under `P`
stochastically dominates that of `∑ i, Y i` under `Q`. -/
theorem isStochasticallyDominated_map_sum_of_prefix_cond_ge {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ, Q.real {ω' | t ≤ Y k ω'} ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω}) :
    IsStochasticallyDominated
      (Q.map (fun ω' ↦ ∑ i : Fin n, Y i ω')) (P.map (fun ω ↦ ∑ i : Fin n, X i ω)) := by
  have hmX : Measurable (fun ω : Ω ↦ ∑ i : Fin n, X i ω) :=
    Finset.measurable_sum _ fun i _ ↦ hX i
  have hmY : Measurable (fun ω' : Ω' ↦ ∑ i : Fin n, Y i ω') :=
    Finset.measurable_sum _ fun i _ ↦ hY i
  let _ : IsProbabilityMeasure (Q.map (fun ω' ↦ ∑ i : Fin n, Y i ω')) :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i : Fin n, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  rw [isStochasticallyDominated_iff_Ici_le]
  intro t
  rw [Measure.map_apply hmY measurableSet_Ici, Measure.map_apply hmX measurableSet_Ici]
  exact measure_sum_ge_of_prefix_cond_ge_aux hX hX_range hY hY_indep hdom t

/-- **Closed upper-tail sequential dominance for real sums**: under prefix-conditional upper-tail
dominance of `X` over mutually independent `Y`,
`Q.real {ω' | t ≤ ∑ i, Y i ω'} ≤ P.real {ω | t ≤ ∑ i, X i ω}` for all `t : ℝ`. -/
theorem measureReal_sum_ge_of_prefix_cond_ge {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ, Q.real {ω' | t ≤ Y k ω'} ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω})
    (t : ℝ) :
    Q.real {ω' | t ≤ ∑ i : Fin n, Y i ω'} ≤ P.real {ω | t ≤ ∑ i : Fin n, X i ω} := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _)
    (measure_sum_ge_of_prefix_cond_ge_aux hX hX_range hY hY_indep hdom t)

/-- **Strict upper-tail sequential dominance for real sums**: under prefix-conditional upper-tail
dominance of `X` over mutually independent `Y`,
`Q.real {ω' | t < ∑ i, Y i ω'} ≤ P.real {ω | t < ∑ i, X i ω}` for all `t : ℝ`. -/
theorem measureReal_sum_gt_of_prefix_cond_ge {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ, Q.real {ω' | t ≤ Y k ω'} ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω})
    (t : ℝ) :
    Q.real {ω' | t < ∑ i : Fin n, Y i ω'} ≤ P.real {ω | t < ∑ i : Fin n, X i ω} := by
  have hmX : Measurable (fun ω : Ω ↦ ∑ i : Fin n, X i ω) :=
    Finset.measurable_sum _ fun i _ ↦ hX i
  have hmY : Measurable (fun ω' : Ω' ↦ ∑ i : Fin n, Y i ω') :=
    Finset.measurable_sum _ fun i _ ↦ hY i
  let _ : IsProbabilityMeasure (Q.map (fun ω' ↦ ∑ i : Fin n, Y i ω')) :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i : Fin n, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  have hst := isStochasticallyDominated_map_sum_of_prefix_cond_ge hX hX_range hY hY_indep hdom
  have hIoi := (isStochasticallyDominated_iff_Ioi_le _ _).mp hst t
  rw [Measure.map_apply hmY measurableSet_Ioi, Measure.map_apply hmX measurableSet_Ioi] at hIoi
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _) hIoi

/-- **Strict lower-tail sequential dominance for real sums**: under prefix-conditional upper-tail
dominance of `X` over mutually independent `Y`,
`P.real {ω | ∑ i, X i ω < t} ≤ Q.real {ω' | ∑ i, Y i ω' < t}` for all `t : ℝ`. -/
theorem measureReal_sum_lt_of_prefix_cond_ge {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ, Q.real {ω' | t ≤ Y k ω'} ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω})
    (t : ℝ) :
    P.real {ω | ∑ i : Fin n, X i ω < t} ≤ Q.real {ω' | ∑ i : Fin n, Y i ω' < t} := by
  have hmX : MeasurableSet {ω : Ω | t ≤ ∑ i : Fin n, X i ω} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ hX i)
  have hmY : MeasurableSet {ω' : Ω' | t ≤ ∑ i : Fin n, Y i ω'} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ hY i)
  have hcX : {ω : Ω | ∑ i : Fin n, X i ω < t} = {ω : Ω | t ≤ ∑ i : Fin n, X i ω}ᶜ := by
    ext ω; simp
  have hcY : {ω' : Ω' | ∑ i : Fin n, Y i ω' < t} = {ω' : Ω' | t ≤ ∑ i : Fin n, Y i ω'}ᶜ := by
    ext ω'; simp
  rw [hcX, hcY, probReal_compl_eq_one_sub hmX, probReal_compl_eq_one_sub hmY]
  linarith [measureReal_sum_ge_of_prefix_cond_ge hX hX_range hY hY_indep hdom t]

/-- **Closed lower-tail sequential dominance for real sums**: under prefix-conditional upper-tail
dominance of `X` over mutually independent `Y`,
`P.real {ω | ∑ i, X i ω ≤ t} ≤ Q.real {ω' | ∑ i, Y i ω' ≤ t}` for all `t : ℝ`. -/
theorem measureReal_sum_le_of_prefix_cond_ge {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ, Q.real {ω' | t ≤ Y k ω'} ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω})
    (t : ℝ) :
    P.real {ω | ∑ i : Fin n, X i ω ≤ t} ≤ Q.real {ω' | ∑ i : Fin n, Y i ω' ≤ t} := by
  have hmX : MeasurableSet {ω : Ω | t < ∑ i : Fin n, X i ω} :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ hX i)
  have hmY : MeasurableSet {ω' : Ω' | t < ∑ i : Fin n, Y i ω'} :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ hY i)
  have hcX : {ω : Ω | ∑ i : Fin n, X i ω ≤ t} = {ω : Ω | t < ∑ i : Fin n, X i ω}ᶜ := by
    ext ω; simp
  have hcY : {ω' : Ω' | ∑ i : Fin n, Y i ω' ≤ t} = {ω' : Ω' | t < ∑ i : Fin n, Y i ω'}ᶜ := by
    ext ω'; simp
  rw [hcX, hcY, probReal_compl_eq_one_sub hmX, probReal_compl_eq_one_sub hmY]
  linarith [measureReal_sum_gt_of_prefix_cond_ge hX hX_range hY hY_indep hdom t]

/-- **Dual upper-bound sequential stochastic dominance for real sums**: if on every
positive-probability prefix fiber the conditional upper tail of `X k` is bounded above by the
marginal upper tail of `Y k`, then the pushforward law of `∑ i, Y i` under `Q` stochastically
dominates that of `∑ i, X i` under `P`. -/
theorem isStochasticallyDominated_map_sum_of_prefix_cond_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ,
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω} ≤
          Q.real {ω' | t ≤ Y k ω'}) :
    IsStochasticallyDominated
      (P.map (fun ω ↦ ∑ i : Fin n, X i ω)) (Q.map (fun ω' ↦ ∑ i : Fin n, Y i ω')) := by
  have hmX : Measurable (fun ω : Ω ↦ ∑ i : Fin n, X i ω) :=
    Finset.measurable_sum _ fun i _ ↦ hX i
  have hmY : Measurable (fun ω' : Ω' ↦ ∑ i : Fin n, Y i ω') :=
    Finset.measurable_sum _ fun i _ ↦ hY i
  let _ : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i : Fin n, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (Q.map (fun ω' ↦ ∑ i : Fin n, Y i ω')) :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).mpr inferInstance
  rw [isStochasticallyDominated_iff_Ici_le]
  intro t
  rw [Measure.map_apply hmX measurableSet_Ici, Measure.map_apply hmY measurableSet_Ici]
  exact measure_sum_ge_le_of_prefix_cond_le_aux hX hX_range hY hY_indep hdom t

/-- **Dual closed upper-tail sequential bound for real sums**: under prefix-conditional upper-tail
majorization of `X` by mutually independent `Y`,
`P.real {ω | t ≤ ∑ i, X i ω} ≤ Q.real {ω' | t ≤ ∑ i, Y i ω'}` for all `t : ℝ`. -/
theorem measureReal_sum_ge_le_of_prefix_cond_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ,
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω} ≤
          Q.real {ω' | t ≤ Y k ω'})
    (t : ℝ) :
    P.real {ω | t ≤ ∑ i : Fin n, X i ω} ≤ Q.real {ω' | t ≤ ∑ i : Fin n, Y i ω'} := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top Q _)
    (measure_sum_ge_le_of_prefix_cond_le_aux hX hX_range hY hY_indep hdom t)

/-- **Dual strict upper-tail sequential bound for real sums**: under prefix-conditional upper-tail
majorization of `X` by mutually independent `Y`,
`P.real {ω | t < ∑ i, X i ω} ≤ Q.real {ω' | t < ∑ i, Y i ω'}` for all `t : ℝ`. -/
theorem measureReal_sum_gt_le_of_prefix_cond_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ,
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω} ≤
          Q.real {ω' | t ≤ Y k ω'})
    (t : ℝ) :
    P.real {ω | t < ∑ i : Fin n, X i ω} ≤ Q.real {ω' | t < ∑ i : Fin n, Y i ω'} := by
  have hmX : Measurable (fun ω : Ω ↦ ∑ i : Fin n, X i ω) :=
    Finset.measurable_sum _ fun i _ ↦ hX i
  have hmY : Measurable (fun ω' : Ω' ↦ ∑ i : Fin n, Y i ω') :=
    Finset.measurable_sum _ fun i _ ↦ hY i
  let _ : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i : Fin n, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (Q.map (fun ω' ↦ ∑ i : Fin n, Y i ω')) :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).mpr inferInstance
  have hst := isStochasticallyDominated_map_sum_of_prefix_cond_le hX hX_range hY hY_indep hdom
  have hIoi := (isStochasticallyDominated_iff_Ioi_le _ _).mp hst t
  rw [Measure.map_apply hmX measurableSet_Ioi, Measure.map_apply hmY measurableSet_Ioi] at hIoi
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top Q _) hIoi

end SequentialRealDominance

/-! ### 2. Sequential Bernoulli dominance and multiplicative Chernoff tail bounds -/

section SequentialBernoulliChernoff

private lemma setOf_le_bool_toNat_real {α : Type*} (B : α → Bool) (t : ℝ) :
    {a : α | t ≤ ((B a).toNat : ℝ)} =
      if t ≤ 0 then Set.univ else if t ≤ 1 then {a : α | B a = true} else ∅ := by
  split_ifs with ht0 ht1
  · ext a
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ht0.trans (Nat.cast_nonneg _)
  · ext a
    cases hBa : B a
    · simp only [hBa, Bool.toNat_false, Nat.cast_zero, mem_ofPred_eq, Bool.false_eq_true, iff_false]
      linarith
    · simp only [hBa, Bool.toNat_true, Nat.cast_one, mem_ofPred_eq, iff_true]
      exact ht1
  · ext a
    cases hBa : B a
    · simp only [hBa, Bool.toNat_false, Nat.cast_zero, mem_ofPred_eq, mem_empty_iff_false,
        iff_false]
      linarith
    · simp only [hBa, Bool.toNat_true, Nat.cast_one, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      linarith

private lemma bool_toNat_real_inj {b₁ b₂ : Bool} (h : ((b₁.toNat : ℕ) : ℝ) = (b₂.toNat : ℝ)) :
    b₁ = b₂ := by
  have hnat : b₁.toNat = b₂.toNat := Nat.cast_inj.mp h
  cases b₁ <;> cases b₂ <;> simp_all

private lemma countable_range_bool_toNat_real {Ω : Type*} (B : Ω → Bool) :
    (Set.range (fun ω : Ω ↦ ((B ω).toNat : ℝ))).Countable := by
  refine ((Set.finite_singleton (0 : ℝ)).insert 1).countable.mono ?_
  rintro _ ⟨ω, rfl⟩
  cases B ω <;> simp

private lemma bernoulli_step_ge_of_true_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Bool}
    {n : ℕ} (p : Fin n → unitInterval) (k : Fin n)
    (htrue : (p k : ℝ) ≤ μ.real {ω | B ω = true}) (t : ℝ) :
    (bernoulliProdMeasure p).real {ω' | t ≤ ((ω' k).toNat : ℝ)} ≤
      μ.real {ω | t ≤ ((B ω).toNat : ℝ)} := by
  rw [setOf_le_bool_toNat_real (fun ω' : Fin n → Bool ↦ ω' k) t, setOf_le_bool_toNat_real B t]
  split_ifs with ht0 ht1
  · simp
  · simpa [bernoulliProdMeasure_real_eval_true] using htrue
  · simp

private lemma bernoulli_step_le_of_true_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Bool}
    {n : ℕ} (p : Fin n → unitInterval) (k : Fin n)
    (htrue : μ.real {ω | B ω = true} ≤ (p k : ℝ)) (t : ℝ) :
    μ.real {ω | t ≤ ((B ω).toNat : ℝ)} ≤
      (bernoulliProdMeasure p).real {ω' | t ≤ ((ω' k).toNat : ℝ)} := by
  rw [setOf_le_bool_toNat_real B t, setOf_le_bool_toNat_real (fun ω' : Fin n → Bool ↦ ω' k) t]
  split_ifs with ht0 ht1
  · simp
  · simpa [bernoulliProdMeasure_real_eval_true] using htrue
  · simp

/-- On `Fin n → Bool` equipped with `bernoulliHomMeasure (Fin n) p`, the coordinate count
`ω' ↦ ∑ i : Fin n, (ω' i).toNat` has binomial law `Bin(n, p)`. -/
theorem hasLaw_sum_toNat_bernoulliHomMeasure (n : ℕ) (p : unitInterval) :
    HasLaw (fun ω' : Fin n → Bool ↦ ∑ i : Fin n, (ω' i).toNat)
      Bin(n, p) (bernoulliHomMeasure (Fin n) p) := by
  have hindep : iIndepFun (fun (i : Fin n) (ω' : Fin n → Bool) ↦ (ω' i).toNat)
      (bernoulliHomMeasure (Fin n) p) := by
    rw [bernoulliHomMeasure_def]
    exact (iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin n ↦ p)).comp
      (fun _ ↦ Bool.toNat) (fun _ ↦ measurable_of_countable _)
  have hcoord : ∀ i : Fin n, HasLaw (fun ω' : Fin n → Bool ↦ (ω' i).toNat)
      Ber((1 : ℕ), 0, p) (bernoulliHomMeasure (Fin n) p) := fun i ↦ by
    refine ⟨((measurable_of_countable Bool.toNat).comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [bernoulliHomMeasure_def]
    have hcomp : (fun ω' : Fin n → Bool ↦ (ω' i).toNat) = Bool.toNat ∘ (fun ω' ↦ ω' i) := rfl
    rw [hcomp, ← Measure.map_map (measurable_of_countable Bool.toNat) (measurable_pi_apply i),
      map_eval_bernoulliProdMeasure,
      map_bernoulliMeasure' true false (measurable_of_countable Bool.toNat) p]
    rfl
  simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hcoord

private lemma exists_bool_prefix_eq_of_measureReal_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → Bool} {k : Fin n} {x : Fin k.1 → ℝ}
    (hx_pos : 0 < P.real {ω | ∀ j : Fin k.1, ((X ⟨j.1, j.2.trans k.2⟩ ω).toNat : ℝ) = x j}) :
    ∃ b : Fin k.1 → Bool,
      {ω : Ω | ∀ j : Fin k.1, ((X ⟨j.1, j.2.trans k.2⟩ ω).toNat : ℝ) = x j} =
        {ω : Ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} ∧
      P {ω : Ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} ≠ 0 := by
  have hne :
      ({ω : Ω | ∀ j : Fin k.1, ((X ⟨j.1, j.2.trans k.2⟩ ω).toNat : ℝ) = x j}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hx_pos
    exact lt_irrefl 0 hx_pos
  rcases hne with ⟨ω₀, hω₀⟩
  let b : Fin k.1 → Bool := fun j ↦ X ⟨j.1, j.2.trans k.2⟩ ω₀
  have hF_eq : {ω : Ω | ∀ j : Fin k.1, ((X ⟨j.1, j.2.trans k.2⟩ ω).toNat : ℝ) = x j} =
      {ω : Ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} := by
    ext ω
    exact ⟨fun h j ↦ bool_toNat_real_inj ((h j).trans (hω₀ j).symm),
      fun h j ↦ by simp [h j, b, hω₀ j]⟩
  refine ⟨b, hF_eq, fun h0 ↦ ?_⟩
  rw [hF_eq] at hx_pos
  simp [measureReal_def, h0] at hx_pos

/-- **Sequential inhomogeneous Bernoulli sum dominance**: if `X : Fin n → Ω → Bool` consists of
measurable Boolean indicators satisfying `(p k : ℝ) ≤ (P[|prefix]).real {ω | X k ω = true}` on
every positive-probability Boolean prefix, then `∑ i, ((X i ω).toNat : ℝ)` under `P`
stochastically dominates the independent Bernoulli sum under `bernoulliProdMeasure p`. -/
theorem isStochasticallyDominated_sum_bool_of_prefix_cond_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → Bool}
    {p : Fin n → unitInterval} (hX : ∀ i, Measurable (X i))
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} →
      (p k : ℝ) ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]).real {ω | X k ω = true}) :
    IsStochasticallyDominated
      ((bernoulliProdMeasure p).map (fun ω' : Fin n → Bool ↦ ∑ i : Fin n, ((ω' i).toNat : ℝ)))
      (P.map (fun ω : Ω ↦ ∑ i : Fin n, ((X i ω).toNat : ℝ))) := by
  let Xr : Fin n → Ω → ℝ := fun i ω ↦ ((X i ω).toNat : ℝ)
  let Yr : Fin n → (Fin n → Bool) → ℝ := fun i ω' ↦ ((ω' i).toNat : ℝ)
  have hXr : ∀ i, Measurable (Xr i) := fun i ↦
    (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))).comp (hX i)
  have hYr : ∀ i, Measurable (Yr i) := fun i ↦
    (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))).comp (measurable_pi_apply i)
  have hYr_indep : iIndepFun Yr (bernoulliProdMeasure p) :=
    (iIndepFun_eval_bernoulliProdMeasure p).comp
      (fun _ (b : Bool) ↦ (b.toNat : ℝ)) (fun _ ↦ measurable_of_countable _)
  refine isStochasticallyDominated_map_sum_of_prefix_cond_ge hXr
    (fun i ↦ countable_range_bool_toNat_real (X i)) hYr hYr_indep fun k x hx_pos t ↦ ?_
  rcases exists_bool_prefix_eq_of_measureReal_pos hx_pos with ⟨b, hF_eq, hPF⟩
  rw [hF_eq] at hx_pos ⊢
  let _ : IsProbabilityMeasure (P[|{ω : Ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]) :=
    cond_isProbabilityMeasure hPF
  exact bernoulli_step_ge_of_true_ge p k (hdom k b hx_pos) t

private lemma measureReal_sum_bool_le_bernoulliHomMeasure_of_prefix_cond_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} (hX : ∀ i, Measurable (X i))
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} →
      (p : ℝ) ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]).real {ω | X k ω = true})
    (t : ℝ) :
    P.real {ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) ≤ t} ≤
      (bernoulliHomMeasure (Fin n) p).real
        {ω' : Fin n → Bool | (∑ i : Fin n, ((ω' i).toNat : ℝ)) ≤ t} := by
  have hXr : ∀ i, Measurable (fun ω : Ω ↦ ((X i ω).toNat : ℝ)) := fun i ↦
    (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))).comp (hX i)
  have hYr : ∀ i, Measurable (fun ω' : Fin n → Bool ↦ ((ω' i).toNat : ℝ)) := fun i ↦
    (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))).comp (measurable_pi_apply i)
  have hYr_indep : iIndepFun (fun (i : Fin n) (ω' : Fin n → Bool) ↦ ((ω' i).toNat : ℝ))
      (bernoulliHomMeasure (Fin n) p) := by
    rw [bernoulliHomMeasure_def]
    exact (iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin n ↦ p)).comp
      (fun _ (b : Bool) ↦ (b.toNat : ℝ)) (fun _ ↦ measurable_of_countable _)
  refine measureReal_sum_le_of_prefix_cond_ge hXr
    (fun i ↦ countable_range_bool_toNat_real (X i)) hYr hYr_indep (fun k x hx_pos s ↦ ?_) t
  rcases exists_bool_prefix_eq_of_measureReal_pos hx_pos with ⟨b, hF_eq, hPF⟩
  rw [hF_eq] at hx_pos ⊢
  let _ : IsProbabilityMeasure (P[|{ω : Ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]) :=
    cond_isProbabilityMeasure hPF
  rw [bernoulliHomMeasure_def]
  exact bernoulli_step_ge_of_true_ge (fun _ : Fin n ↦ p) k (hdom k b hx_pos) s

/-- **Sequential Bernoulli cumulative binomial bound**: if `X : Fin n → Ω → Bool` satisfies
`(p : ℝ) ≤ (P[|prefix]).real {ω | X k ω = true}` on every positive-probability Boolean prefix,
then `P.real {ω | ∑ i, (X i ω).toNat ≤ m} ≤ Bin(n, p).real (Set.Iic m)` for every `m : ℕ`. -/
theorem measureReal_sum_bool_le_binomial_of_prefix_cond_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} (hX : ∀ i, Measurable (X i))
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} →
      (p : ℝ) ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]).real {ω | X k ω = true})
    (m : ℕ) :
    P.real {ω | ∑ i : Fin n, (X i ω).toNat ≤ m} ≤ Bin(n, p).real (Set.Iic m) := by
  have hcast_X : {ω : Ω | ∑ i : Fin n, (X i ω).toNat ≤ m} =
      {ω : Ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) ≤ (m : ℝ)} := by
    ext ω; simp [← Nat.cast_sum]
  have hcast_Y : {ω' : Fin n → Bool | (∑ i : Fin n, ((ω' i).toNat : ℝ)) ≤ (m : ℝ)} =
      {ω' : Fin n → Bool | ∑ i : Fin n, (ω' i).toNat ≤ m} := by
    ext ω'; simp [← Nat.cast_sum]
  rw [hcast_X]
  refine (measureReal_sum_bool_le_bernoulliHomMeasure_of_prefix_cond_ge hX hdom m).trans_eq ?_
  rw [hcast_Y,
    (hasLaw_sum_toNat_bernoulliHomMeasure n p).measureReal_eq (p := fun k : ℕ ↦ k ≤ m)
      measurableSet_Iic,
    Set.Iic_def]

/-- **Sequential Bernoulli Bennett-rate lower-tail Chernoff bound**: if `X : Fin n → Ω → Bool`
satisfies `(p : ℝ) ≤ (P[|prefix]).real {ω | X k ω = true}` on every positive-probability Boolean
prefix, then for every `δ ∈ [0, 1)`,
`P.real {ω | (∑ i, ((X i ω).toNat : ℝ)) ≤ (1 - δ) * (p * n)} ≤
  exp (-(p * n) * bennettRate (-δ))`. -/
theorem measureReal_sum_bool_le_exp_bennettRate_of_prefix_cond_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} {δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} →
      (p : ℝ) ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]).real {ω | X k ω = true})
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} ≤
      Real.exp (-((p : ℝ) * (n : ℝ)) * bennettRate (-δ)) := by
  refine (measureReal_sum_bool_le_bernoulliHomMeasure_of_prefix_cond_ge hX hdom _).trans ?_
  simp_rw [← Nat.cast_sum]
  exact measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial
    (hasLaw_sum_toNat_bernoulliHomMeasure n p) hδ0 hδ1

/-- **Sequential Bernoulli quadratic lower-tail multiplicative Chernoff bound** (Frieze–Karoński
§23.9): if `X : Fin n → Ω → Bool` satisfies `(p : ℝ) ≤ (P[|prefix]).real {ω | X k ω = true}` on
every positive-probability Boolean prefix, then unconditionally for every `δ ≥ 0`,
`P.real {ω | (∑ i, ((X i ω).toNat : ℝ)) ≤ (1 - δ) * (p * n)} ≤ exp (-(p * n) * δ ^ 2 / 2)`. -/
theorem measureReal_sum_bool_le_exp_of_prefix_cond_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} {δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} →
      (p : ℝ) ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]).real {ω | X k ω = true})
    (hδ : 0 ≤ δ) :
    P.real {ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} ≤
      Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / 2) := by
  refine (measureReal_sum_bool_le_bernoulliHomMeasure_of_prefix_cond_ge hX hdom _).trans ?_
  simp_rw [← Nat.cast_sum]
  exact measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    (hasLaw_sum_toNat_bernoulliHomMeasure n p) hδ

/-- **Strict lower-tail sequential Bernoulli multiplicative Chernoff bound**: if
`X : Fin n → Ω → Bool` satisfies `(p : ℝ) ≤ (P[|prefix]).real {ω | X k ω = true}` on every
positive-probability Boolean prefix, then for every `δ ≥ 0`,
`P.real {ω | (∑ i, ((X i ω).toNat : ℝ)) < (1 - δ) * (p * n)} ≤ exp (-(p * n) * δ ^ 2 / 2)`. -/
theorem measureReal_sum_bool_lt_le_exp_of_prefix_cond_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} {δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} →
      (p : ℝ) ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]).real {ω | X k ω = true})
    (hδ : 0 ≤ δ) :
    P.real {ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) < (1 - δ) * ((p : ℝ) * (n : ℝ))} ≤
      Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / 2) := by
  have hsub : {ω : Ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) < (1 - δ) * ((p : ℝ) * (n : ℝ))} ⊆
      {ω : Ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  exact (measureReal_mono hsub).trans (measureReal_sum_bool_le_exp_of_prefix_cond_ge hX hdom hδ)

private lemma measureReal_sum_bool_ge_bernoulliHomMeasure_of_prefix_cond_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} (hX : ∀ i, Measurable (X i))
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} →
      (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]).real {ω | X k ω = true} ≤
        (p : ℝ))
    (t : ℝ) :
    P.real {ω | t ≤ ∑ i : Fin n, ((X i ω).toNat : ℝ)} ≤
      (bernoulliHomMeasure (Fin n) p).real
        {ω' : Fin n → Bool | t ≤ ∑ i : Fin n, ((ω' i).toNat : ℝ)} := by
  have hXr : ∀ i, Measurable (fun ω : Ω ↦ ((X i ω).toNat : ℝ)) := fun i ↦
    (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))).comp (hX i)
  have hYr : ∀ i, Measurable (fun ω' : Fin n → Bool ↦ ((ω' i).toNat : ℝ)) := fun i ↦
    (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))).comp (measurable_pi_apply i)
  have hYr_indep : iIndepFun (fun (i : Fin n) (ω' : Fin n → Bool) ↦ ((ω' i).toNat : ℝ))
      (bernoulliHomMeasure (Fin n) p) := by
    rw [bernoulliHomMeasure_def]
    exact (iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin n ↦ p)).comp
      (fun _ (b : Bool) ↦ (b.toNat : ℝ)) (fun _ ↦ measurable_of_countable _)
  refine measureReal_sum_ge_le_of_prefix_cond_le hXr
    (fun i ↦ countable_range_bool_toNat_real (X i)) hYr hYr_indep (fun k x hx_pos s ↦ ?_) t
  rcases exists_bool_prefix_eq_of_measureReal_pos hx_pos with ⟨b, hF_eq, hPF⟩
  rw [hF_eq] at hx_pos ⊢
  let _ : IsProbabilityMeasure (P[|{ω : Ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]) :=
    cond_isProbabilityMeasure hPF
  rw [bernoulliHomMeasure_def]
  exact bernoulli_step_le_of_true_le (fun _ : Fin n ↦ p) k (hdom k b hx_pos) s

/-- **Sequential Bernoulli rational upper-tail multiplicative Chernoff bound**: if
`X : Fin n → Ω → Bool` satisfies `(P[|prefix]).real {ω | X k ω = true} ≤ (p : ℝ)` on every
positive-probability Boolean prefix, then for every `δ ≥ 0`,
`P.real {ω | (1 + δ) * (p * n) ≤ ∑ i, ((X i ω).toNat : ℝ)} ≤
  exp (-(p * n) * δ ^ 2 / (2 + 2 * δ / 3))`. -/
theorem measureReal_sum_bool_ge_le_exp_of_prefix_cond_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} {δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} →
      (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]).real {ω | X k ω = true} ≤
        (p : ℝ))
    (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((p : ℝ) * (n : ℝ)) ≤ ∑ i : Fin n, ((X i ω).toNat : ℝ)} ≤
      Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  refine (measureReal_sum_bool_ge_bernoulliHomMeasure_of_prefix_cond_le hX hdom _).trans ?_
  simp_rw [← Nat.cast_sum]
  exact measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial
    (hasLaw_sum_toNat_bernoulliHomMeasure n p) hδ

/-- **Sequential Bernoulli `δ ^ 2 / 3` upper-tail multiplicative Chernoff bound**: if
`X : Fin n → Ω → Bool` satisfies `(P[|prefix]).real {ω | X k ω = true} ≤ (p : ℝ)` on every
positive-probability Boolean prefix, then for every `δ ∈ [0, 1]`,
`P.real {ω | (1 + δ) * (p * n) ≤ ∑ i, ((X i ω).toNat : ℝ)} ≤ exp (-(p * n) * δ ^ 2 / 3)`. -/
theorem measureReal_sum_bool_ge_le_exp_div_three_of_prefix_cond_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} {δ : ℝ} (hX : ∀ i, Measurable (X i))
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j} →
      (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}]).real {ω | X k ω = true} ≤
        (p : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ((p : ℝ) * (n : ℝ)) ≤ ∑ i : Fin n, ((X i ω).toNat : ℝ)} ≤
      Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / 3) := by
  refine (measureReal_sum_bool_ge_bernoulliHomMeasure_of_prefix_cond_le hX hdom _).trans ?_
  simp_rw [← Nat.cast_sum]
  exact measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
    (hasLaw_sum_toNat_bernoulliHomMeasure n p) hδ0 hδ1

end SequentialBernoulliChernoff

/-! ### 3. Finite discrete `PMF` specializations -/

section FinitePMFSequentialDominance

private lemma pmf_toOuterMeasure_toReal_eq_filter_sum {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (q : Ω → Prop) [DecidablePred q] :
    (μ.toOuterMeasure {ω : Ω | q ω}).toReal = ∑ ω with q ω, (μ ω).toReal := by
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum fun ω _ ↦ (Set.indicator_le_self _ _ ω).trans_lt (μ.apply_lt_top ω) |>.ne]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hq : q ω <;> simp [hq]

/-- **Finite `PMF` sequential real-sum dominance**: on any finite type `Ω` equipped with
`μ : PMF Ω` (without requiring a `MeasurableSpace Ω` instance), if `Y : Fin n → Ω' → ℝ` are
mutually independent on `(Ω', Q)` and on every positive-probability prefix of `X : Fin n → Ω → ℝ`
we have `Q.real {t ≤ Y k} * μ(prefix) ≤ μ(prefix ∧ t ≤ X k)`, then
`Q.real {t ≤ ∑ i, Y i} ≤ μ{t ≤ ∑ i, X i}` for every `t : ℝ`. -/
theorem pmf_sum_ge_of_prefix_cond_ge {Ω Ω' : Type*} [Finite Ω] [MeasurableSpace Ω']
    (μ : PMF Ω) {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < (μ.toOuterMeasure {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}).toReal →
      ∀ t : ℝ,
        Q.real {ω' | t ≤ Y k ω'} *
          (μ.toOuterMeasure {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}).toReal ≤
        (μ.toOuterMeasure
          {ω | (∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j) ∧ t ≤ X k ω}).toReal)
    (t : ℝ) :
    Q.real {ω' | t ≤ ∑ i : Fin n, Y i ω'} ≤
      (μ.toOuterMeasure {ω | t ≤ ∑ i : Fin n, X i ω}).toReal := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let P : Measure Ω := μ.toMeasure
  have hP_eq : ∀ s : Set Ω, P.real s = (μ.toOuterMeasure s).toReal := fun s ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply μ MeasurableSet.of_discrete]
  rw [← hP_eq]
  refine measureReal_sum_ge_of_prefix_cond_ge (P := P)
    (fun _ ↦ Measurable.of_discrete) (fun i ↦ Set.countable_range (X i)) hY hY_indep
    (fun k x hx_pos s ↦ ?_) t
  rw [hP_eq] at hx_pos
  have hmul := hdom k x hx_pos s
  let F : Set Ω := {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}
  have hcond : (P[|F]).real {ω | s ≤ X k ω} =
      P.real (F ∩ {ω | s ≤ X k ω}) / P.real F := by
    rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  rw [hcond, le_div_iff₀ (by rwa [hP_eq])]
  simpa [F, Set.inter_def, hP_eq] using hmul

/-- **Finite `PMF` sequential Bernoulli lower-tail Chernoff bound (`≤`)**: on any finite sample
space `Ω` with `μ : PMF Ω`, if `X : Fin n → Ω → Bool` satisfies
`p * ∑_{prefix} μ(ω) ≤ ∑_{prefix ∧ X k ω = true} μ(ω)` on every positive-mass Boolean prefix, then
for every `δ ≥ 0`,
`μ{∑ i, (X i ω).toNat ≤ (1 - δ) p n} ≤ exp (-(p * n) * δ ^ 2 / 2)`. -/
theorem pmf_sum_bool_le_exp_of_prefix_cond_ge {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} {δ : ℝ}
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < (∑ ω with ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j, (μ ω).toReal) →
      (p : ℝ) * (∑ ω with ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j, (μ ω).toReal) ≤
        ∑ ω with (∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j) ∧ X k ω = true, (μ ω).toReal)
    (hδ : 0 ≤ δ) :
    (μ.toOuterMeasure
      {ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))}).toReal ≤
      Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / 2) := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let P : Measure Ω := μ.toMeasure
  have hP_eq : ∀ s : Set Ω, P.real s = (μ.toOuterMeasure s).toReal := fun s ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply μ MeasurableSet.of_discrete]
  rw [← hP_eq]
  refine measureReal_sum_bool_le_exp_of_prefix_cond_ge (P := P)
    (fun _ ↦ Measurable.of_discrete) (fun k b hb_pos ↦ ?_) hδ
  rw [hP_eq, pmf_toOuterMeasure_toReal_eq_filter_sum] at hb_pos
  have hmul := hdom k b hb_pos
  let F : Set Ω := {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j}
  have hcond : (P[|F]).real {ω | X k ω = true} =
      P.real (F ∩ {ω | X k ω = true}) / P.real F := by
    rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have hPF_eq : P.real F = ∑ ω with ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j, (μ ω).toReal :=
    (hP_eq F).trans (pmf_toOuterMeasure_toReal_eq_filter_sum μ _)
  have hPI_eq : P.real (F ∩ {ω | X k ω = true}) =
      ∑ ω with (∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j) ∧ X k ω = true, (μ ω).toReal :=
    (hP_eq _).trans (pmf_toOuterMeasure_toReal_eq_filter_sum μ _)
  rw [hcond, hPF_eq, hPI_eq, le_div_iff₀ hb_pos]
  exact hmul

/-- **Finite `PMF` sequential Bernoulli strict lower-tail Chernoff bound (`<`)**: under the same
prefix-conditional dominance hypothesis on `(Ω, μ)`, for every `δ ≥ 0`,
`μ{∑ i, (X i ω).toNat < (1 - δ) p n} ≤ exp (-(p * n) * δ ^ 2 / 2)`. -/
theorem pmf_sum_bool_lt_le_exp_of_prefix_cond_ge {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {n : ℕ} {X : Fin n → Ω → Bool} {p : unitInterval} {δ : ℝ}
    (hdom : ∀ (k : Fin n) (b : Fin k.1 → Bool),
      0 < (∑ ω with ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j, (μ ω).toReal) →
      (p : ℝ) * (∑ ω with ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j, (μ ω).toReal) ≤
        ∑ ω with (∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = b j) ∧ X k ω = true, (μ ω).toReal)
    (hδ : 0 ≤ δ) :
    (μ.toOuterMeasure
      {ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) < (1 - δ) * ((p : ℝ) * (n : ℝ))}).toReal ≤
      Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / 2) := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  have hsub : {ω : Ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) < (1 - δ) * ((p : ℝ) * (n : ℝ))} ⊆
      {ω : Ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  have hmono : μ.toOuterMeasure
      {ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) < (1 - δ) * ((p : ℝ) * (n : ℝ))} ≤
      μ.toOuterMeasure
        {ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} :=
    μ.toOuterMeasure.mono hsub
  have htop : μ.toOuterMeasure
      {ω | (∑ i : Fin n, ((X i ω).toNat : ℝ)) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} ≠ ⊤ := by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply μ MeasurableSet.of_discrete]
    exact measure_ne_top μ.toMeasure _
  exact (ENNReal.toReal_mono htop hmono).trans (pmf_sum_bool_le_exp_of_prefix_cond_ge μ hdom hδ)

end FinitePMFSequentialDominance

/-! ### 4. Correlated non-vacuity witness and single-prefix failure sharpness -/

section WitnessesAndSharpness

private lemma sum_fin_two_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    (∑ ω : Fin 2 → Bool, g ω) =
      g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  rw [← (piFinTwoEquiv fun _ ↦ Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hpair : ∀ a b : Bool, (piFinTwoEquiv fun _ ↦ Bool).symm (a, b) = ![a, b] := by
    intro a b; ext i; fin_cases i <;> rfl
  simp only [hpair]
  ac_rfl

private noncomputable def correlatedTwoStepNNMass (ω : Fin 2 → Bool) : ℝ≥0 :=
  match ω 0, ω 1 with
  | false, false => 1 / 8
  | false, true => 2 / 8
  | true, false => 1 / 8
  | true, true => 4 / 8

private noncomputable def correlatedTwoStepMass (ω : Fin 2 → Bool) : ℝ≥0∞ :=
  (correlatedTwoStepNNMass ω : ℝ≥0∞)

private lemma hasSum_correlatedTwoStepMass : HasSum correlatedTwoStepMass 1 := by
  suffices (∑ ω : Fin 2 → Bool, correlatedTwoStepMass ω) = 1 by
    exact this ▸ hasSum_fintype correlatedTwoStepMass
  have hsum_nn : (∑ ω : Fin 2 → Bool, correlatedTwoStepNNMass ω) = 1 := by
    rw [sum_fin_two_bool]
    dsimp only [correlatedTwoStepNNMass, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ← hsum_nn]
  push_cast
  rfl

private noncomputable def correlatedTwoStepPMF : PMF (Fin 2 → Bool) :=
  ⟨correlatedTwoStepMass, hasSum_correlatedTwoStepMass⟩

private noncomputable def correlatedTwoStepMeasure : Measure (Fin 2 → Bool) :=
  correlatedTwoStepPMF.toMeasure

private lemma isProbabilityMeasure_correlatedTwoStepMeasure :
    IsProbabilityMeasure correlatedTwoStepMeasure := by
  unfold correlatedTwoStepMeasure; infer_instance

private lemma correlatedTwoStepMeasure_real_apply (A : Set (Fin 2 → Bool)) :
    correlatedTwoStepMeasure.real A =
      ∑ ω : Fin 2 → Bool, A.indicator (fun ω ↦ (correlatedTwoStepNNMass ω : ℝ)) ω := by
  have hA : MeasurableSet A := DiscreteMeasurableSpace.forall_measurableSet A
  rw [measureReal_def, correlatedTwoStepMeasure,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hcoe : (correlatedTwoStepPMF ω : ℝ≥0∞) = (correlatedTwoStepNNMass ω : ℝ≥0∞) := rfl
    by_cases hω : ω ∈ A <;> simp [hω, hcoe]
  · intro ω _
    exact ((Set.indicator_le_self _ _ ω).trans_lt (correlatedTwoStepPMF.apply_lt_top ω)).ne

/-- **Correlated non-independent sequential Bernoulli witness**: on the nontrivial configuration
space `Fin 2 → Bool`, there exists a probability measure `P` under which the coordinates `ω ↦ ω 0`
and `ω ↦ ω 1` are genuinely dependent (`¬ IndepFun`), yet satisfy sequential conditional dominance
over `p = 1/2` on every prefix (`P(X_0 = 1) = 5/8 ≥ 1/2`, `P(X_1 = 1 | X_0 = 0) = 2/3 ≥ 1/2`,
`P(X_1 = 1 | X_0 = 1) = 4/5 ≥ 1/2`), strictly improve the zero-hit lower tail (`1/8 < 1/4`), and
satisfy the multiplicative Chernoff bound at `δ = 1/2`. -/
theorem exists_correlated_sequential_bernoulli_dominance_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P) (p : unitInterval),
      Nontrivial (Fin 2 → Bool) ∧ (p : ℝ) = 1 / 2 ∧
      ¬ IndepFun (fun ω ↦ ω 0) (fun ω ↦ ω 1) P ∧
      (∀ (k : Fin 2) (b : Fin k.1 → Bool),
        0 < P.real {ω | ∀ j : Fin k.1, ω ⟨j.1, j.2.trans k.2⟩ = b j} →
        (p : ℝ) ≤
          (P[|{ω | ∀ j : Fin k.1, ω ⟨j.1, j.2.trans k.2⟩ = b j}]).real {ω | ω k = true}) ∧
      P.real {ω | ∑ i : Fin 2, (ω i).toNat ≤ 0} < Bin(2, p).real (Set.Iic 0) ∧
      P.real {ω | (∑ i : Fin 2, ((ω i).toNat : ℝ)) ≤ (1 - 1 / 2) * ((p : ℝ) * (2 : ℝ))} ≤
        Real.exp (-((p : ℝ) * (2 : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let _ : IsProbabilityMeasure correlatedTwoStepMeasure :=
    isProbabilityMeasure_correlatedTwoStepMeasure
  have heval : ∀ (q : (Fin 2 → Bool) → Prop) [DecidablePred q],
      correlatedTwoStepMeasure.real {ω | q ω} =
        (if q ![false, false] then (1 / 8 : ℝ) else 0) +
        (if q ![false, true] then (2 / 8 : ℝ) else 0) +
        (if q ![true, false] then (1 / 8 : ℝ) else 0) +
        (if q ![true, true] then (4 / 8 : ℝ) else 0) := fun q _ ↦ by
    rw [correlatedTwoStepMeasure_real_apply, sum_fin_two_bool]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, correlatedTwoStepNNMass,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    norm_num [add_assoc]
  have hcond_eval : ∀ (F G : Set (Fin 2 → Bool)),
      0 < correlatedTwoStepMeasure.real F →
      (correlatedTwoStepMeasure[|F]).real G =
        correlatedTwoStepMeasure.real (F ∩ G) / correlatedTwoStepMeasure.real F := by
    intro F G _
    have hF : MeasurableSet F := DiscreteMeasurableSpace.forall_measurableSet F
    rw [measureReal_def, cond_apply hF, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have hdom : ∀ (k : Fin 2) (b : Fin k.1 → Bool),
      0 < correlatedTwoStepMeasure.real {ω | ∀ j : Fin k.1, ω ⟨j.1, j.2.trans k.2⟩ = b j} →
      (p : ℝ) ≤
        (correlatedTwoStepMeasure[|{ω | ∀ j : Fin k.1, ω ⟨j.1, j.2.trans k.2⟩ = b j}]).real
          {ω | ω k = true} := by
    intro k b hpos
    rw [hcond_eval _ _ hpos, le_div_iff₀ hpos]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.val_zero, IsEmpty.forall_iff, Set.ofPred_true, Set.univ_inter]
      change (p : ℝ) * correlatedTwoStepMeasure.real {ω | True} ≤
        correlatedTwoStepMeasure.real {ω | ω 0 = true}
      rw [heval (fun _ ↦ True), heval (fun ω ↦ ω 0 = true)]
      norm_num [p]
    · simp only [Fin.mk_one, Fin.val_one]
      have hb0 : ∀ ω : Fin 2 → Bool, (∀ j : Fin 1, ω ⟨j.1, by omega⟩ = b j) ↔ ω 0 = b 0 := by
        intro ω; refine ⟨fun h ↦ h 0, fun h j ↦ ?_⟩; fin_cases j; exact h
      simp_rw [hb0]
      change (p : ℝ) * correlatedTwoStepMeasure.real {ω | ω 0 = b 0} ≤
        correlatedTwoStepMeasure.real {ω | ω 0 = b 0 ∧ ω 1 = true}
      cases hb : b 0 <;> rw [heval, heval] <;> norm_num [p, hb]
  refine ⟨correlatedTwoStepMeasure, inferInstance, p, ⟨![false, false], ![true, true], by decide⟩,
    rfl, ?_, hdom, ?_, ?_⟩
  · intro hind
    have hm1 : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
    have hprod_enn :=
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) ({true} : Set Bool) ({true} : Set Bool)
        hm1 hm1
    have hprod : correlatedTwoStepMeasure.real {ω | ω 0 = true ∧ ω 1 = true} =
        correlatedTwoStepMeasure.real {ω | ω 0 = true} *
          correlatedTwoStepMeasure.real {ω | ω 1 = true} := by
      simpa [measureReal_def, ENNReal.toReal_mul, Set.preimage, Set.inter_def] using
        congrArg ENNReal.toReal hprod_enn
    rw [heval, heval, heval] at hprod
    norm_num at hprod
  · rw [heval]
    norm_num [Fin.sum_univ_two, binomial_real_Iic_eq_sum, Finset.sum_range_succ, p]
  · exact measureReal_sum_bool_le_exp_of_prefix_cond_ge
      (fun i ↦ measurable_pi_apply i) hdom (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- **Single-prefix failure sharpness counterexample**: on `Fin 2 → Bool` at `p = 1/2`, the
comonotonic law `(1/2) δ_{(false, false)} + (1/2) δ_{(true, true)}` satisfies both marginal lower
bounds `P(X_0 = true) = 1/2 ≥ p` and `P(X_1 = true) = 1/2 ≥ p` as well as conditional dominance on
the prefix `X_0 = true` (`P(X_1 = true | X_0 = true) = 1 ≥ p`), but fails conditional dominance on
the single positive-mass prefix `X_0 = false` (`P(X_1 = true | X_0 = false) = 0 < p`), causing the
lower tail `P(X_0 + X_1 ≤ 0) = 1/2` to strictly exceed `Bin(2, 1/2)(Iic 0) = 1/4`. -/
theorem exists_prefix_failure_not_stochastically_dominated :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P) (p : unitInterval),
      (p : ℝ) = 1 / 2 ∧
      (p : ℝ) ≤ P.real {ω | ω 0 = true} ∧
      (p : ℝ) ≤ P.real {ω | ω 1 = true} ∧
      0 < P.real {ω | ω 0 = true} ∧
      (p : ℝ) ≤ (P[|{ω | ω 0 = true}]).real {ω | ω 1 = true} ∧
      0 < P.real {ω | ω 0 = false} ∧
      (P[|{ω | ω 0 = false}]).real {ω | ω 1 = true} < (p : ℝ) ∧
      Bin(2, p).real (Set.Iic 0) < P.real {ω | ∑ i : Fin 2, (ω i).toNat ≤ 0} := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let fn : (Fin 2 → Bool) → ℝ≥0 := fun ω ↦ if ω 0 = ω 1 then 1 / 2 else 0
  let f : (Fin 2 → Bool) → ℝ≥0∞ := fun ω ↦ (fn ω : ℝ≥0∞)
  have hf_sum : HasSum f 1 := by
    suffices (∑ ω : Fin 2 → Bool, f ω) = 1 by
      exact this ▸ hasSum_fintype f
    have hsum_nn : (∑ ω : Fin 2 → Bool, fn ω) = 1 := by
      rw [sum_fin_two_bool]
      dsimp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ← hsum_nn]
    push_cast
    rfl
  let μ : PMF (Fin 2 → Bool) := ⟨f, hf_sum⟩
  let P : Measure (Fin 2 → Bool) := μ.toMeasure
  have hP_eval : ∀ (q : (Fin 2 → Bool) → Prop) [DecidablePred q],
      P.real {ω | q ω} =
        (if q ![false, false] then (1 / 2 : ℝ) else 0) +
        (if q ![true, true] then (1 / 2 : ℝ) else 0) := fun q _ ↦ by
    have hA : MeasurableSet {ω : Fin 2 → Bool | q ω} :=
      DiscreteMeasurableSpace.forall_measurableSet _
    have hsum_ind : (∑ ω : Fin 2 → Bool,
          ({ω : Fin 2 → Bool | q ω}.indicator (fun ω ↦ μ ω) ω).toReal) =
        ∑ ω : Fin 2 → Bool,
          {ω : Fin 2 → Bool | q ω}.indicator (fun ω ↦ (fn ω : ℝ)) ω := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hμ : (μ ω : ℝ≥0∞) = (fn ω : ℝ≥0∞) := rfl
      by_cases hω : q ω <;> simp [hω, hμ]
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply μ hA,
      PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum fun ω _ ↦
        ((Set.indicator_le_self _ _ ω).trans_lt (μ.apply_lt_top ω)).ne,
      hsum_ind, sum_fin_two_bool]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, fn,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    norm_num
  have hcond_eval : ∀ (F G : Set (Fin 2 → Bool)),
      (P[|F]).real G = P.real (F ∩ G) / P.real F := fun F G ↦ by
    have hF : MeasurableSet F := DiscreteMeasurableSpace.forall_measurableSet F
    rw [measureReal_def, cond_apply hF, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  refine ⟨P, inferInstance, p, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP_eval]; norm_num [p]
  · rw [hP_eval]; norm_num [p]
  · rw [hP_eval]; norm_num
  · rw [hcond_eval]
    change (p : ℝ) ≤ P.real {ω | ω 0 = true ∧ ω 1 = true} / P.real {ω | ω 0 = true}
    rw [hP_eval, hP_eval]; norm_num [p]
  · rw [hP_eval]; norm_num
  · rw [hcond_eval]
    change P.real {ω | ω 0 = false ∧ ω 1 = true} / P.real {ω | ω 0 = false} < (p : ℝ)
    rw [hP_eval, hP_eval]; norm_num [p]
  · rw [hP_eval]
    norm_num [Fin.sum_univ_two, binomial_real_Iic_eq_sum, Finset.sum_range_succ, p]

end WitnessesAndSharpness

end ProbabilityTheory
