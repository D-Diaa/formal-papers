module

public import PaperLib.Statistics.Sequential.UpperConfidenceBound
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Thompson Sampling Pull-Count Decomposition and Tightness

This module establishes the finite-time expected pull-count decomposition for Thompson sampling
policies with respect to a filtration, its specialization to argmax policies driven by conditionally
independent posterior scores, and an explicit Bernoulli sharpness witness showing that the additive
`+ 1` remainder cannot be omitted.

## Main declarations

- `ProbabilityTheory.thompsonSampling_pullCount_le_of_condExp`: expected pull-count upper bound
  for any adapted selection policy satisfying conditional exploration and exploitation bounds.
- `ProbabilityTheory.thompsonSampling_pullCount_le`: argmax posterior-score specialization
  deriving the conditional exploration inequality from `CondIndepSet`.
- `ProbabilityTheory.not_thompsonSampling_pullCount_le_without_one`: counterexample on `ℕ → Bool`
  showing that dropping `+ 1` from the bound fails even when all hypotheses hold.
- `ProbabilityTheory.exists_thompsonSampling_pullCount_witness`: non-vacuity and sharpness witness
  satisfying all hypotheses of `ProbabilityTheory.thompsonSampling_pullCount_le` with `1 = 0+0+1`.

`\label{stat:ts:sec}`, adapting T. Lattimore and C. Szepesvári (*Bandit Algorithms*, Cambridge
University Press, 2020, Ch. 36, Theorem 36.2, with the repaired `+ 1` exploitation-tail term):

- `\label{stat:ts:thm-condexp}`: `thompsonSampling_pullCount_le_of_condExp`.
- `\label{stat:ts:thm-argmax}`: `thompsonSampling_pullCount_le`.
- `\label{stat:ts:prop-counterexample}`: `not_thompsonSampling_pullCount_le_without_one`.
- `\label{stat:ts:prop-witness}`: `exists_thompsonSampling_pullCount_witness`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Helper lemmas for pull counts and adapted measurability -/

section Helpers

private lemma armPullCount_measurable {Ω A : Type*} [MeasurableSpace Ω] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) {play : ℕ → Ω → A}
    (hplay : ∀ t, Measurable[ℱ (t + 1)] (play t)) (t : ℕ) (a : A) :
    Measurable[ℱ t] (fun ω ↦ armPullCount play t a ω) := by
  induction t with
  | zero => simp only [armPullCount_zero]; exact measurable_const
  | succ t ih =>
    simp_rw [armPullCount_succ]
    exact (ih.mono (ℱ.mono (Nat.le_succ t)) le_rfl).add
      (Measurable.ite ((measurableSet_singleton a).preimage (hplay t))
        measurable_const measurable_const)

private lemma measurable_eval_nat {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ q, Measurable (f q)) {k : Ω → ℕ} (hk : Measurable k) :
    Measurable (fun ω ↦ f (k ω) ω) := by
  intro s hs
  rw [show (fun ω ↦ f (k ω) ω) ⁻¹' s = ⋃ q : ℕ, (k ⁻¹' {q} ∩ (f q) ⁻¹' s) from by ext; simp]
  exact MeasurableSet.iUnion fun q ↦
    ((measurableSet_singleton q).preimage hk).inter (hs.preimage (hf q))

private lemma sum_armPullCount_comp_le {Ω A : Type*} [DecidableEq A]
    (play : ℕ → Ω → A) (a : A) (n : ℕ) (ω : Ω) {g : ℕ → ℝ} (hg : ∀ q < n, 0 ≤ g q) :
    ∑ t ∈ Finset.range n, (if play t ω = a then g (armPullCount play t a ω) else 0) ≤
      ∑ q ∈ Finset.range n, g q := by
  let S : Finset ℕ := (Finset.range n).filter (fun t ↦ play t ω = a)
  rw [← Finset.sum_filter]
  change ∑ t ∈ S, g (armPullCount play t a ω) ≤ ∑ q ∈ Finset.range n, g q
  have hinj : Set.InjOn (fun t ↦ armPullCount play t a ω) (S : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hlt_pull : ∀ t₁ t₂, t₁ < t₂ → play t₁ ω = a →
        armPullCount play t₁ a ω < armPullCount play t₂ a ω := fun t₁ t₂ hlt h₁ ↦
      (by rw [armPullCount_succ, ite_eq_left_iff.mpr fun h ↦ absurd h₁ h]; omega :
        armPullCount play t₁ a ω < armPullCount play (t₁ + 1) a ω).trans_le
        (armPullCount_mono play a ω hlt)
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq (hlt_pull t₁ t₂ hlt (Finset.mem_filter.mp ht₁).2).ne
    · rfl
    · exact absurd heq.symm (hlt_pull t₂ t₁ hgt (Finset.mem_filter.mp ht₂).2).ne
  rw [← Finset.sum_image (f := g) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_)
    fun q hq _ ↦ hg q (Finset.mem_range.mp hq)
  rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
  exact Finset.mem_range.mpr ((armPullCount_le play t a ω).trans_lt
    (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))

private lemma integral_armPullCount_eq_sum {Ω A : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {play : ℕ → Ω → A} (hplay : ∀ t, Measurable (play t))
    (n : ℕ) (a : A) :
    ∫ ω, (armPullCount play n a ω : ℝ) ∂P =
      ∑ t ∈ Finset.range n, P.real {ω | play t ω = a} := by
  have h_eq : (fun ω ↦ (armPullCount play n a ω : ℝ)) =
      fun ω ↦ ∑ t ∈ Finset.range n, ({ω' | play t ω' = a}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    induction n with
    | zero => simp
    | succ k ih =>
      rw [armPullCount_succ, Nat.cast_add, ih, Finset.sum_range_succ]
      by_cases hk : play k ω = a <;> simp [Set.indicator, hk]
  have hset : ∀ t, MeasurableSet {ω | play t ω = a} :=
    fun t ↦ (measurableSet_singleton a).preimage (hplay t)
  rw [h_eq, integral_finsetSum _ fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hset t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_indicator (hset t), setIntegral_const, smul_eq_mul, mul_one]

end Helpers

/-! ### Conditional-expectation pull-count decomposition -/

section PullCountBounds

/-- Finite-time expected pull-count bound for an adapted bandit selection rule satisfying
conditional exploration and exploitation bounds relative to a filtration `ℱ`. -/
theorem thompsonSampling_pullCount_le_of_condExp
    {Ω A : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    {play : ℕ → Ω → A} (hplay_meas : ∀ t, Measurable[ℱ (t + 1)] (play t))
    {H : A → ℕ → Ω → ℝ} (hH_meas : ∀ a q, Measurable (H a q))
    {opt i : A} {n : ℕ}
    (hH_opt_pos : ∀ q ω, 0 < H opt q ω)
    (hH_opt_le : ∀ q ω, H opt q ω ≤ 1)
    (hH_opt_int : ∀ q < n, Integrable (fun ω ↦ (H opt q ω)⁻¹) P)
    {E : ℕ → A → Set Ω} (hE_meas : ∀ t a, MeasurableSet (E t a))
    (h_explore : ∀ t < n, P.real ({ω | play t ω = i} ∩ E t i) ≤
      ∫ ω, ((H opt (armPullCount play t opt ω) ω)⁻¹ - 1) *
        (if play t ω = opt then 1 else 0) ∂P)
    (h_exploit : ∀ t < n, P[(E t i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
      fun ω ↦ H i (armPullCount play t i ω) ω) :
    ∫ ω, (armPullCount play n i ω : ℝ) ∂P ≤
      (∫ ω, ∑ q ∈ Finset.range n, ((H opt q ω)⁻¹ - 1) ∂P) +
        (∫ ω, ∑ q ∈ Finset.range n, (if (1 : ℝ) / n < H i q ω then (1 : ℝ) else 0) ∂P) + 1 := by
  have hplay_mΩ : ∀ t, Measurable (play t) := fun t ↦ (hplay_meas t).mono (ℱ.le (t + 1)) le_rfl
  let Fopt : Ω → ℝ := fun ω ↦ ∑ q ∈ Finset.range n, ((H opt q ω)⁻¹ - 1)
  let Fi : Ω → ℝ := fun ω ↦
    ∑ q ∈ Finset.range n, (if (1 : ℝ) / n < H i q ω then (1 : ℝ) else 0)
  have hFopt_int : Integrable Fopt P := integrable_finsetSum _ fun q hq ↦
    (hH_opt_int q (Finset.mem_range.mp hq)).sub (integrable_const 1)
  have hFi_int : Integrable Fi P := integrable_finsetSum _ fun q _ ↦
    (integrable_const (1 : ℝ)).mono' (Measurable.ite (measurableSet_lt measurable_const
      (hH_meas i q)) measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  let G : ℕ → Ω → ℝ := fun t ω ↦
    ((H opt (armPullCount play t opt ω) ω)⁻¹ - 1) * (if play t ω = opt then 1 else 0)
  let K : ℕ → Ω → ℝ := fun t ω ↦
    if play t ω = i then (if (1 : ℝ) / n < H i (armPullCount play t i ω) ω then (1 : ℝ) else 0)
    else 0
  have hinv_nonneg : ∀ q ω, 0 ≤ (H opt q ω)⁻¹ - 1 := fun q ω ↦
    sub_nonneg.mpr ((one_le_inv₀ (hH_opt_pos q ω)).mpr (hH_opt_le q ω))
  have hG_int : ∀ t < n, Integrable (G t) P := fun t ht ↦ by
    have hpull_m : Measurable (fun ω ↦ armPullCount play t opt ω) :=
      (armPullCount_measurable ℱ hplay_meas t opt).mono (ℱ.le t) le_rfl
    have hG_m : Measurable (G t) :=
      (((measurable_eval_nat (hH_meas opt) hpull_m).inv).sub measurable_const).mul
        (Measurable.ite ((measurableSet_singleton opt).preimage (hplay_mΩ t))
          measurable_const measurable_const)
    refine hFopt_int.mono' hG_m.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hG_nn : 0 ≤ G t ω := mul_nonneg (hinv_nonneg _ _) (by split_ifs <;> norm_num)
    have hG_le : G t ω ≤ (H opt (armPullCount play t opt ω) ω)⁻¹ - 1 := by
      dsimp only [G]; split_ifs <;> simp [hinv_nonneg]
    rw [Real.norm_of_nonneg hG_nn]
    exact hG_le.trans (Finset.single_le_sum (fun q _ ↦ hinv_nonneg q ω)
      (Finset.mem_range.mpr ((armPullCount_le play t opt ω).trans_lt ht)))
  have hK_int : ∀ t < n, Integrable (K t) P := fun t _ ↦ by
    have hpull_m : Measurable (fun ω ↦ armPullCount play t i ω) :=
      (armPullCount_measurable ℱ hplay_meas t i).mono (ℱ.le t) le_rfl
    have hK_m : Measurable (K t) :=
      Measurable.ite ((measurableSet_singleton i).preimage (hplay_mΩ t))
        (Measurable.ite (measurableSet_lt measurable_const
          (measurable_eval_nat (hH_meas i) hpull_m)) measurable_const measurable_const)
        measurable_const
    refine (integrable_const (1 : ℝ)).mono' hK_m.aestronglyMeasurable ?_
    filter_upwards with ω; dsimp only [K]; split_ifs <;> norm_num
  have hstep : ∀ t < n, P.real {ω | play t ω = i} ≤
      (∫ ω, G t ω ∂P) + (∫ ω, K t ω ∂P) + (1 : ℝ) / n := fun t ht ↦ by
    let At : Set Ω := {ω | play t ω = i}
    have hAt_m : MeasurableSet At := (measurableSet_singleton i).preimage (hplay_mΩ t)
    have hEt_m : MeasurableSet (E t i) := hE_meas t i
    let Yt : Ω → ℝ := P[(E t i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]
    let St' : Set Ω := {ω | Yt ω ≤ (1 : ℝ) / n}
    have hSt'_mF : MeasurableSet[ℱ t] St' :=
      measurableSet_le (stronglyMeasurable_condExp (m := ℱ t)).measurable measurable_const
    have hSt'_m : MeasurableSet St' := ℱ.le t _ hSt'_mF
    have hsplit1 : P.real At = P.real (At ∩ E t i) + P.real (At ∩ (E t i)ᶜ) :=
      (measureReal_inter_add_sdiff (s := At) hEt_m).symm
    have hsplit2 : P.real (At ∩ (E t i)ᶜ) =
        P.real ((At ∩ (E t i)ᶜ) ∩ St') + P.real ((At ∩ (E t i)ᶜ) \ St') :=
      (measureReal_inter_add_sdiff (s := At ∩ (E t i)ᶜ) hSt'_m).symm
    have hp2 : P.real ((At ∩ (E t i)ᶜ) \ St') ≤ ∫ ω, K t ω ∂P := by
      have hae_eq : (At ∩ St'ᶜ).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] K t := by
        filter_upwards [h_exploit t ht] with ω hω
        have hY_eq : Yt ω = H i (armPullCount play t i ω) ω := hω
        dsimp only [At, St', K]
        by_cases hmem : ω ∈ {ω | play t ω = i} ∩ {ω | Yt ω ≤ (1 : ℝ) / n}ᶜ
        · rw [Set.indicator_of_mem hmem]
          have h1 : play t ω = i := hmem.1
          have h2 : (1 : ℝ) / n < H i (armPullCount play t i ω) ω := hY_eq ▸ not_le.mp hmem.2
          simp only [h1, ↓reduceIte, h2]
        · rw [Set.indicator_of_notMem hmem]
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and,
            not_not, hY_eq] at hmem
          split_ifs with h1 h2
          · exact absurd (hmem h1) (not_le.mpr h2)
          · rfl
          · rfl
      calc
        P.real ((At ∩ (E t i)ᶜ) \ St') ≤ P.real (At ∩ St'ᶜ) :=
          measureReal_mono fun ω hω ↦ ⟨hω.1.1, hω.2⟩
        _ = ∫ ω, (At ∩ St'ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [integral_indicator (hAt_m.inter hSt'_m.compl),
            setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ ω, K t ω ∂P := integral_congr_ae hae_eq
    have hp3 : P.real ((At ∩ (E t i)ᶜ) ∩ St') ≤ (1 : ℝ) / n := by
      have hint_ind : Integrable ((E t i)ᶜ.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator hEt_m.compl
      calc
        P.real ((At ∩ (E t i)ᶜ) ∩ St') ≤ P.real (St' ∩ (E t i)ᶜ) :=
          measureReal_mono fun ω hω ↦ ⟨hω.2, hω.1.2⟩
        _ = ∫ ω in St', (E t i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [setIntegral_indicator hEt_m.compl, setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ ω in St', Yt ω ∂P := (setIntegral_condExp (ℱ.le t) hint_ind hSt'_mF).symm
        _ ≤ ∫ _ in St', ((1 : ℝ) / n) ∂P :=
          setIntegral_mono_on integrable_condExp.integrableOn integrableOn_const hSt'_m fun _ h ↦ h
        _ ≤ (1 : ℝ) / n := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (by positivity)
            ((measureReal_mono (μ := P) (Set.subset_univ St')).trans_eq probReal_univ)
    linarith [hsplit1, hsplit2, h_explore t ht, hp2, hp3]
  rw [integral_armPullCount_eq_sum hplay_mΩ n i]
  have hsum_step := Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  simp only [Finset.sum_add_distrib] at hsum_step
  have hG_le : ∑ t ∈ Finset.range n, ∫ ω, G t ω ∂P ≤ ∫ ω, Fopt ω ∂P := by
    rw [← integral_finsetSum _ fun t ht ↦ hG_int t (Finset.mem_range.mp ht)]
    refine integral_mono (integrable_finsetSum _ fun t ht ↦ hG_int t (Finset.mem_range.mp ht))
      hFopt_int fun ω ↦ ?_
    rw [show (∑ t ∈ Finset.range n, G t ω) = ∑ t ∈ Finset.range n,
        if play t ω = opt then ((H opt (armPullCount play t opt ω) ω)⁻¹ - 1) else 0 from
      Finset.sum_congr rfl fun t _ ↦ by dsimp only [G]; split_ifs <;> simp]
    exact sum_armPullCount_comp_le play opt n ω fun q _ ↦ hinv_nonneg q ω
  have hK_le : ∑ t ∈ Finset.range n, ∫ ω, K t ω ∂P ≤ ∫ ω, Fi ω ∂P := by
    rw [← integral_finsetSum _ fun t ht ↦ hK_int t (Finset.mem_range.mp ht)]
    refine integral_mono (integrable_finsetSum _ fun t ht ↦ hK_int t (Finset.mem_range.mp ht))
      hFi_int fun ω ↦ sum_armPullCount_comp_le play i n ω
        (g := fun q ↦ if (1 : ℝ) / n < H i q ω then (1 : ℝ) else 0)
        fun q _ ↦ by split_ifs <;> norm_num
  have h_one : ∑ _t ∈ Finset.range n, ((1 : ℝ) / n) ≤ 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn <;>
      [simp; rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')]]
  linarith [hsum_step, hG_le, hK_le, h_one]

/-- Finite-time expected pull-count bound for an argmax posterior-score policy on a standard Borel
space, deriving the conditional exploration inequality from `CondIndepSet`. -/
theorem thompsonSampling_pullCount_le
    {Ω A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [Countable A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    {play : ℕ → Ω → A} (hplay_meas : ∀ t, Measurable[ℱ (t + 1)] (play t))
    {score : ℕ → A → Ω → ℝ} (hscore_meas : ∀ t a, Measurable (score t a))
    {c : ℝ}
    (play_argmax : ∀ t ω a, score t a ω ≤ score t (play t ω) ω)
    {opt i : A} {n : ℕ}
    (play_opt_of_gt : ∀ t ω, (∀ a ≠ opt, score t a ω ≤ c) → c < score t opt ω → play t ω = opt)
    {H : A → ℕ → Ω → ℝ} (hH_meas : ∀ a q, Measurable (H a q))
    (hH_opt_pos : ∀ q ω, 0 < H opt q ω)
    (hH_opt_le : ∀ q ω, H opt q ω ≤ 1)
    (hH_opt_int : ∀ q < n, Integrable (fun ω ↦ (H opt q ω)⁻¹) P)
    (hH_opt_cond : ∀ t, P[{ω | c < score t opt ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
      fun ω ↦ H opt (armPullCount play t opt ω) ω)
    (hH_i_cond : ∀ t, P[{ω | c < score t i ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
      fun ω ↦ H i (armPullCount play t i ω) ω)
    (hCI : ∀ t, CondIndepSet (ℱ t) (ℱ.le t)
      {ω | c < score t opt ω} {ω | ∀ a ≠ opt, score t a ω ≤ c} P) :
    ∫ ω, (armPullCount play n i ω : ℝ) ∂P ≤
      (∫ ω, ∑ q ∈ Finset.range n, ((H opt q ω)⁻¹ - 1) ∂P) +
        (∫ ω, ∑ q ∈ Finset.range n, (if (1 : ℝ) / n < H i q ω then (1 : ℝ) else 0) ∂P) + 1 := by
  let E : ℕ → A → Set Ω := fun t a ↦ {ω | score t a ω ≤ c}
  have hE_meas : ∀ t a, MeasurableSet (E t a) := fun t a ↦
    measurableSet_le (hscore_meas t a) measurable_const
  have h_exploit : ∀ t < n, P[(E t i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
      fun ω ↦ H i (armPullCount play t i ω) ω := fun t _ ↦ by
    simpa [show (E t i)ᶜ = {ω | c < score t i ω} from by ext; simp [E, not_le]] using hH_i_cond t
  have h_explore : ∀ t < n, P.real ({ω | play t ω = i} ∩ E t i) ≤
      ∫ ω, ((H opt (armPullCount play t opt ω) ω)⁻¹ - 1) *
        (if play t ω = opt then 1 else 0) ∂P := fun t ht ↦ by
    let B : Set Ω := {ω | c < score t opt ω}
    let M : Set Ω := {ω | ∀ a ≠ opt, score t a ω ≤ c}
    have hB_m : MeasurableSet B := measurableSet_lt measurable_const (hscore_meas t opt)
    have hM_m : MeasurableSet M :=
      (show M = ⋂ a : {a : A // a ≠ opt}, {ω | score t a.1 ω ≤ c} from by ext; simp [M]) ▸
        MeasurableSet.iInter fun a ↦ measurableSet_le (hscore_meas t a.1) measurable_const
    have hsub_M : {ω | play t ω = i} ∩ E t i ⊆ M ∩ Bᶜ := fun ω hω ↦
      ⟨fun a _ ↦ (hω.1 ▸ play_argmax t ω a).trans hω.2,
        fun hlt ↦ not_lt.mpr ((hω.1 ▸ play_argmax t ω opt).trans hω.2) hlt⟩
    let pt : Ω → ℝ := P[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]
    let qt : Ω → ℝ := P[M.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]
    have hCI_t : P[(B ∩ M).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P] pt * qt :=
      (condIndepSet_iff (ℱ t) (ℱ.le t) B M hB_m hM_m P).mp (hCI t)
    have hint_BM : Integrable ((B ∩ M).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hB_m.inter hM_m)
    have hind_sub : (Bᶜ ∩ M).indicator (fun _ ↦ (1 : ℝ)) =
        M.indicator (fun _ ↦ (1 : ℝ)) - (B ∩ M).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hBω : ω ∈ B <;> by_cases hMω : ω ∈ M <;> simp [Set.indicator, hBω, hMω]
    have hce_BcM : P[(Bᶜ ∩ M).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
        fun ω ↦ (1 - pt ω) * qt ω := by
      rw [hind_sub]
      filter_upwards [condExp_sub ((integrable_const (1 : ℝ)).indicator hM_m) hint_BM (ℱ t),
        hCI_t] with ω hsub hprod
      change P[(M.indicator (fun _ ↦ (1 : ℝ)) -
          (B ∩ M).indicator (fun _ ↦ (1 : ℝ))) | ℱ t] ω = (1 - pt ω) * qt ω
      rw [hsub, Pi.sub_apply, hprod, Pi.mul_apply]; ring
    have hP_MBc : P.real (M ∩ Bᶜ) = ∫ ω, (1 - pt ω) * qt ω ∂P := by
      rw [Set.inter_comm]
      calc
        P.real (Bᶜ ∩ M) = ∫ ω, (Bᶜ ∩ M).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [integral_indicator (hB_m.compl.inter hM_m), setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ ω, P[(Bᶜ ∩ M).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω ∂P :=
          (integral_condExp (ℱ.le t)).symm
        _ = ∫ ω, (1 - pt ω) * qt ω ∂P := integral_congr_ae hce_BcM
    let Wt' : Ω → ℝ := fun ω ↦ (pt ω)⁻¹ - 1
    let Wt : Ω → ℝ := fun ω ↦ (H opt (armPullCount play t opt ω) ω)⁻¹ - 1
    have hWt_nn : ∀ ω, 0 ≤ Wt ω := fun ω ↦
      sub_nonneg.mpr ((one_le_inv₀ (hH_opt_pos _ _)).mpr (hH_opt_le _ _))
    have hWt'_sm : StronglyMeasurable[ℱ t] Wt' :=
      (((stronglyMeasurable_condExp (m := ℱ t)).measurable.inv).sub
        measurable_const).stronglyMeasurable
    have hWt'_ae : Wt' =ᵐ[P] Wt :=
      hH_opt_cond t |>.mono fun ω hω ↦ by dsimp only [Wt', Wt, pt]; rw [hω]
    have hWt_int : Integrable Wt P := by
      have hWt_m : Measurable Wt := ((measurable_eval_nat (hH_meas opt)
        ((armPullCount_measurable ℱ hplay_meas t opt).mono (ℱ.le t) le_rfl)).inv).sub
        measurable_const
      refine (integrable_finsetSum _ fun q hq ↦ (hH_opt_int q
        (Finset.mem_range.mp hq)).sub (integrable_const 1)).mono' hWt_m.aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (hWt_nn ω)]
      exact Finset.single_le_sum (f := fun q ↦ (H opt q ω)⁻¹ - 1)
        (fun q _ ↦ sub_nonneg.mpr ((one_le_inv₀ (hH_opt_pos q ω)).mpr (hH_opt_le q ω)))
        (Finset.mem_range.mpr ((armPullCount_le play t opt ω).trans_lt ht))
    have hprod_int : Integrable (Wt' * (B ∩ M).indicator (fun _ ↦ (1 : ℝ))) P := by
      rw [show Wt' * (B ∩ M).indicator (fun _ ↦ (1 : ℝ)) =
          fun ω ↦ ((B ∩ M).indicator (fun _ ↦ (1 : ℝ)) ω) * Wt' ω from by
        ext ω; rw [Pi.mul_apply, mul_comm]]
      refine (hWt_int.congr hWt'_ae.symm).bdd_mul (c := (1 : ℝ)) hint_BM.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ B ∩ M <;> simp [Set.indicator, hω]
    have hprod_ae : (fun ω ↦ (1 - pt ω) * qt ω) =ᵐ[P]
        (Wt' * P[(B ∩ M).indicator (fun _ ↦ (1 : ℝ)) | ℱ t]) := by
      filter_upwards [hH_opt_cond t, hCI_t] with ω hpt_eq hprod
      have hpt_pos : 0 < pt ω := by dsimp only [pt]; rw [hpt_eq]; exact hH_opt_pos _ _
      rw [Pi.mul_apply, hprod, Pi.mul_apply]; dsimp only [Wt']; field_simp [hpt_pos.ne']
    have hint_eq : ∫ ω, (1 - pt ω) * qt ω ∂P =
        ∫ ω, Wt ω * (B ∩ M).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
      (integral_congr_ae hprod_ae).trans
        ((integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
          hWt'_sm hprod_int hint_BM).symm).trans
          ((integral_condExp (ℱ.le t)).trans
            (integral_congr_ae (hWt'_ae.mono fun ω hω ↦ by simp [hω]))))
    have hRHS_int : Integrable (fun ω ↦ Wt ω * (if play t ω = opt then (1 : ℝ) else 0)) P := by
      refine hWt_int.mono' (hWt_int.aestronglyMeasurable.mul (Measurable.ite
        ((measurableSet_singleton opt).preimage ((hplay_meas t).mono (ℱ.le (t + 1)) le_rfl))
        measurable_const measurable_const).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hWt_nn ω)]; split_ifs <;> [simp; simpa using hWt_nn ω]
    have hmono_BM : ∫ ω, Wt ω * (B ∩ M).indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤
        ∫ ω, Wt ω * (if play t ω = opt then (1 : ℝ) else 0) ∂P := by
      refine integral_mono (hprod_int.congr (hWt'_ae.mono fun ω hω ↦ by simp [hω]))
        hRHS_int fun ω ↦ mul_le_mul_of_nonneg_left ?_ (hWt_nn ω)
      by_cases hBM : ω ∈ B ∩ M
      · simp [Set.indicator_of_mem hBM, play_opt_of_gt t ω hBM.2 hBM.1]
      · simp only [Set.indicator_of_notMem hBM]; split_ifs <;> norm_num
    exact (measureReal_mono hsub_M).trans_eq hP_MBc |>.trans_eq hint_eq |>.trans hmono_BM
  exact thompsonSampling_pullCount_le_of_condExp ℱ hplay_meas hH_meas
    hH_opt_pos hH_opt_le hH_opt_int hE_meas h_explore h_exploit

end PullCountBounds

/-! ### Sharpness witness and counterexample without `+ 1` -/

section Counterexample

private noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)

private instance instIsProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := by
  dsimp only [coinMeasure]; infer_instance

private noncomputable def coinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq t := ⨆ s ∈ {s : ℕ | s < t},
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω s) inferInstance
  mono' _ _ hst := biSup_mono fun _ hs ↦ lt_of_lt_of_le hs hst
  le' _ := iSup₂_le fun s _ ↦ (measurable_pi_apply s).comap_le

private def cePlay (t : ℕ) (ω : ℕ → Bool) : Fin 2 := if ω t then 1 else 0

private noncomputable def ceScore (t : ℕ) (a : Fin 2) (ω : ℕ → Bool) : ℝ :=
  if a = 0 then 1 else if ω t then 2 else -1

private noncomputable def ceH (a : Fin 2) (_ : ℕ) (_ : ℕ → Bool) : ℝ :=
  if a = 0 then 1 else 1 / 2

private lemma cePlay_measurable (t : ℕ) : Measurable[coinFiltration (t + 1)] (cePlay t) := by
  have hle : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t) inferInstance ≤
      coinFiltration (t + 1) :=
    le_biSup (fun s ↦ MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω s) inferInstance)
      (Nat.lt_succ_self t)
  exact (measurable_of_countable fun b : Bool ↦ if b then (1 : Fin 2) else 0).comp
    ((measurable_iff_comap_le.mpr le_rfl).mono hle le_rfl)

private lemma ceScore_measurable (t : ℕ) (a : Fin 2) : Measurable (ceScore t a) := by
  by_cases ha : a = 0
  · rw [show ceScore t a = fun _ ↦ (1 : ℝ) from by ext ω; simp [ceScore, ha]]
    exact measurable_const
  · rw [show ceScore t a = (fun b : Bool ↦ if b then (2 : ℝ) else -1) ∘ (fun ω ↦ ω t) from by
      ext ω; simp [ceScore, ha]]
    exact (measurable_of_countable _).comp (measurable_pi_apply t)

private lemma ceH_measurable (a : Fin 2) (q : ℕ) : Measurable (ceH a q) :=
  measurable_const (a := if a = 0 then (1 : ℝ) else 1 / 2)

private lemma coinMeasure_true_real (t : ℕ) :
    coinMeasure.real {ω : ℕ → Bool | ω t = true} = 1 / 2 := by
  have hmap : coinMeasure.map (fun ω : ℕ → Bool ↦ ω t) =
      bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ :=
    Measure.infinitePi_map_eval _ t
  rw [Measure.real_def, show {ω : ℕ → Bool | ω t = true} = (fun ω ↦ ω t) ⁻¹' {true} from rfl,
    ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton true), hmap,
    bernoulliMeasure_apply _ (measurableSet_singleton true)]
  simp

private lemma ce_cond_opt (t : ℕ) :
    coinMeasure[{ω | (0 : ℝ) < ceScore t 0 ω}.indicator (fun _ ↦ (1 : ℝ)) |
        coinFiltration t] =ᵐ[coinMeasure]
      fun ω ↦ ceH 0 (armPullCount cePlay t 0 ω) ω := by
  simpa [show {ω : ℕ → Bool | (0 : ℝ) < ceScore t 0 ω} = Set.univ from by ext; simp [ceScore],
    show (Set.univ : Set (ℕ → Bool)).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) from by
      ext; simp, ceH] using
    Filter.EventuallyEq.of_eq (condExp_const (coinFiltration.le t) (1 : ℝ) (μ := coinMeasure))

private lemma ce_cond_one (t : ℕ) :
    coinMeasure[{ω | (0 : ℝ) < ceScore t 1 ω}.indicator (fun _ ↦ (1 : ℝ)) |
        coinFiltration t] =ᵐ[coinMeasure]
      fun ω ↦ ceH 1 (armPullCount cePlay t 1 ω) ω := by
  have hset : {ω : ℕ → Bool | (0 : ℝ) < ceScore t 1 ω} = {ω | ω t = true} := by
    ext ω; cases h : ω t <;> simp [ceScore, h]
  let m : ℕ → MeasurableSpace (ℕ → Bool) := fun s ↦
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω s) inferInstance
  have hiInd : iIndepFun (fun s (ω : ℕ → Bool) ↦ ω s) coinMeasure :=
    iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hind_sig : Indep (m t) (coinFiltration t) coinMeasure := by
    have hdisj : Disjoint ({t} : Set ℕ) {s : ℕ | s < t} :=
      Set.disjoint_singleton_left.mpr (lt_irrefl t)
    simpa [coinFiltration, iSup_singleton] using
      indep_iSup_of_disjoint (fun s ↦ (measurable_pi_apply s).comap_le) hiInd hdisj
  have hsm : StronglyMeasurable[m t]
      (({ω : ℕ → Bool | ω t = true}).indicator (fun _ ↦ (1 : ℝ))) :=
    ((measurable_const).indicator ((measurableSet_singleton true).preimage
      (measurable_iff_comap_le.mpr le_rfl))).stronglyMeasurable
  have hce := condExp_indep_eq ((measurable_pi_apply t).comap_le) (coinFiltration.le t)
    hsm hind_sig
  have hint : ∫ ω, ({ω' : ℕ → Bool | ω' t = true}).indicator (fun _ ↦ (1 : ℝ)) ω ∂coinMeasure =
      1 / 2 := by
    rw [integral_indicator (s := {ω' : ℕ → Bool | ω' t = true})
        ((measurableSet_singleton true).preimage (measurable_pi_apply t)),
      setIntegral_const, smul_eq_mul, mul_one, coinMeasure_true_real t]
  rw [hset]
  filter_upwards [hce] with ω hω
  rw [hω, hint]; simp [ceH]

private lemma ce_condIndep (t : ℕ) :
    CondIndepSet (coinFiltration t) (coinFiltration.le t)
      {ω | (0 : ℝ) < ceScore t 0 ω} {ω | ∀ a ≠ (0 : Fin 2), ceScore t a ω ≤ 0} coinMeasure := by
  let B : Set (ℕ → Bool) := {ω | (0 : ℝ) < ceScore t 0 ω}
  let M : Set (ℕ → Bool) := {ω | ∀ a ≠ (0 : Fin 2), ceScore t a ω ≤ 0}
  have hBuniv : B = Set.univ := by ext ω; simp [B, ceScore]
  have hMm : MeasurableSet M :=
    (show M = ⋂ a : {a : Fin 2 // a ≠ 0}, {ω | ceScore t a.1 ω ≤ 0} from by ext; simp [M]) ▸
      MeasurableSet.iInter fun a ↦ measurableSet_le (ceScore_measurable t a.1) measurable_const
  rw [condIndepSet_iff (coinFiltration t) (coinFiltration.le t) B M
    (hBuniv ▸ MeasurableSet.univ) hMm coinMeasure]
  have h1 : coinMeasure[B.indicator (fun _ ↦ (1 : ℝ)) | coinFiltration t] =ᵐ[coinMeasure]
      fun _ ↦ (1 : ℝ) := by
    rw [hBuniv, show (Set.univ : Set (ℕ → Bool)).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)
      from by ext; simp]
    exact Filter.EventuallyEq.of_eq (condExp_const (coinFiltration.le t) (1 : ℝ))
  filter_upwards [h1] with ω hω
  rw [Pi.mul_apply, hω, one_mul, hBuniv, Set.univ_inter]

private lemma cePlay_argmax (t : ℕ) (ω : ℕ → Bool) (a : Fin 2) :
    ceScore t a ω ≤ ceScore t (cePlay t ω) ω := by
  fin_cases a <;> cases h : ω t <;> simp [ceScore, cePlay, h]

private lemma cePlay_opt_of_gt (t : ℕ) (ω : ℕ → Bool)
    (hle : ∀ a ≠ (0 : Fin 2), ceScore t a ω ≤ 0) (_ : 0 < ceScore t 0 ω) : cePlay t ω = 0 := by
  have h1 := hle 1 (by decide)
  cases h : ω t <;> simp [ceScore, cePlay, h] at h1 ⊢; linarith

private lemma ce_eval_integrals :
    (∫ ω, (armPullCount cePlay 2 1 ω : ℝ) ∂coinMeasure = 1) ∧
    (∫ ω, ∑ q ∈ Finset.range 2, ((ceH 0 q ω)⁻¹ - 1) ∂coinMeasure = 0) ∧
    (∫ ω, ∑ q ∈ Finset.range 2,
      (if (1 : ℝ) / (2 : ℕ) < ceH 1 q ω then (1 : ℝ) else 0) ∂coinMeasure = 0) := by
  refine ⟨?_, by simp [ceH], by simp [ceH]⟩
  rw [integral_armPullCount_eq_sum
    (fun t ↦ (cePlay_measurable t).mono (coinFiltration.le (t + 1)) le_rfl) 2 1]
  have hset : ∀ t, {ω : ℕ → Bool | cePlay t ω = 1} = {ω : ℕ → Bool | ω t = true} := fun t ↦ by
    ext ω; cases h : ω t <;> simp [cePlay, h]
  rw [Finset.sum_range_succ, Finset.sum_range_one, hset 0, hset 1,
    coinMeasure_true_real 0, coinMeasure_true_real 1]
  norm_num

/-- Counterexample on `ℕ → Bool` showing that omitting `+ 1` from
`ProbabilityTheory.thompsonSampling_pullCount_le` yields a false inequality even when every
hypothesis is satisfied (`1 ≤ 0 + 0` fails). -/
theorem not_thompsonSampling_pullCount_le_without_one :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ inferInstance) (play : ℕ → (ℕ → Bool) → Fin 2)
      (score : ℕ → Fin 2 → (ℕ → Bool) → ℝ) (H : Fin 2 → ℕ → (ℕ → Bool) → ℝ)
      (c : ℝ) (opt i : Fin 2) (n : ℕ),
      (∀ t, Measurable[ℱ (t + 1)] (play t)) ∧
      (∀ t a, Measurable (score t a)) ∧
      (∀ t ω a, score t a ω ≤ score t (play t ω) ω) ∧
      (∀ t ω, (∀ a ≠ opt, score t a ω ≤ c) → c < score t opt ω → play t ω = opt) ∧
      (∀ a q, Measurable (H a q)) ∧
      (∀ q ω, 0 < H opt q ω) ∧
      (∀ q ω, H opt q ω ≤ 1) ∧
      (∀ q < n, Integrable (fun ω ↦ (H opt q ω)⁻¹) P) ∧
      (∀ t, P[{ω | c < score t opt ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
        fun ω ↦ H opt (armPullCount play t opt ω) ω) ∧
      (∀ t, P[{ω | c < score t i ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
        fun ω ↦ H i (armPullCount play t i ω) ω) ∧
      (∀ t, CondIndepSet (ℱ t) (ℱ.le t) {ω | c < score t opt ω}
        {ω | ∀ a ≠ opt, score t a ω ≤ c} P) ∧
      i ≠ opt ∧
      ¬ (∫ ω, (armPullCount play n i ω : ℝ) ∂P ≤
        (∫ ω, ∑ q ∈ Finset.range n, ((H opt q ω)⁻¹ - 1) ∂P) +
          ∫ ω, ∑ q ∈ Finset.range n, (if (1 : ℝ) / n < H i q ω then (1 : ℝ) else 0) ∂P) := by
  rcases ce_eval_integrals with ⟨hL, hR1, hR2⟩
  exact ⟨coinMeasure, inferInstance, coinFiltration, cePlay, ceScore, ceH, 0, 0, 1, 2,
    cePlay_measurable, ceScore_measurable, cePlay_argmax, cePlay_opt_of_gt, ceH_measurable,
    fun _ _ ↦ by simp [ceH], fun _ _ ↦ by simp [ceH], fun _ _ ↦ by simp [ceH],
    ce_cond_opt, ce_cond_one, ce_condIndep, by decide, by rw [hL, hR1, hR2]; norm_num⟩

/-- Non-vacuity and sharpness witness for `ProbabilityTheory.thompsonSampling_pullCount_le`
achieving exact equality `1 = 0 + 0 + 1` at horizon `n = 2` on `ℕ → Bool`. -/
theorem exists_thompsonSampling_pullCount_witness :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ inferInstance) (play : ℕ → (ℕ → Bool) → Fin 2)
      (score : ℕ → Fin 2 → (ℕ → Bool) → ℝ) (H : Fin 2 → ℕ → (ℕ → Bool) → ℝ)
      (c : ℝ) (opt i : Fin 2) (n : ℕ),
      (∀ t, Measurable[ℱ (t + 1)] (play t)) ∧
      (∀ t a, Measurable (score t a)) ∧
      (∀ t ω a, score t a ω ≤ score t (play t ω) ω) ∧
      (∀ t ω, (∀ a ≠ opt, score t a ω ≤ c) → c < score t opt ω → play t ω = opt) ∧
      (∀ a q, Measurable (H a q)) ∧
      (∀ q ω, 0 < H opt q ω) ∧
      (∀ q ω, H opt q ω ≤ 1) ∧
      (∀ q < n, Integrable (fun ω ↦ (H opt q ω)⁻¹) P) ∧
      (∀ t, P[{ω | c < score t opt ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
        fun ω ↦ H opt (armPullCount play t opt ω) ω) ∧
      (∀ t, P[{ω | c < score t i ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
        fun ω ↦ H i (armPullCount play t i ω) ω) ∧
      (∀ t, CondIndepSet (ℱ t) (ℱ.le t) {ω | c < score t opt ω}
        {ω | ∀ a ≠ opt, score t a ω ≤ c} P) ∧
      i ≠ opt ∧
      ∫ ω, (armPullCount play n i ω : ℝ) ∂P = 1 ∧
      (∫ ω, ∑ q ∈ Finset.range n, ((H opt q ω)⁻¹ - 1) ∂P) = 0 ∧
      (∫ ω, ∑ q ∈ Finset.range n, (if (1 : ℝ) / n < H i q ω then (1 : ℝ) else 0) ∂P) = 0 ∧
      ∫ ω, (armPullCount play n i ω : ℝ) ∂P =
        (∫ ω, ∑ q ∈ Finset.range n, ((H opt q ω)⁻¹ - 1) ∂P) +
          (∫ ω, ∑ q ∈ Finset.range n, (if (1 : ℝ) / n < H i q ω then (1 : ℝ) else 0) ∂P) + 1 := by
  rcases ce_eval_integrals with ⟨hL, hR1, hR2⟩
  exact ⟨coinMeasure, inferInstance, coinFiltration, cePlay, ceScore, ceH, 0, 0, 1, 2,
    cePlay_measurable, ceScore_measurable, cePlay_argmax, cePlay_opt_of_gt, ceH_measurable,
    fun _ _ ↦ by simp [ceH], fun _ _ ↦ by simp [ceH], fun _ _ ↦ by simp [ceH],
    ce_cond_opt, ce_cond_one, ce_condIndep, by decide, hL, hR1, hR2,
    by rw [hL, hR1, hR2]; norm_num⟩

end Counterexample

end ProbabilityTheory
