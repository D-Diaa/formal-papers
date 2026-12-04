module

public import PaperLib.Probability.Process.BalancedAllocation.NoisyChoice

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balanced Allocation Processes: Noisy Comparison Reductions and Two-Choice Rank Law

Embedding of noiseless two-choice, greedy-bounded, myopic, and `(1 + β)`-choice balanced allocation
processes into the general probabilistic noisy comparison framework `IsNoisyComp`, together with
the exact rank-order conditional expectation identities for any noiseless two-choice process
regardless of tie-breaking rule.

## Main declarations

- `ProbabilityTheory.BalancedAllocation.greedyBoundedNoiseProb`,
  `ProbabilityTheory.BalancedAllocation.myopicNoiseProb`, and
  `ProbabilityTheory.BalancedAllocation.onePlusBetaNoiseProb`: comparison accuracy profiles for
  greedy-bounded, myopic, and `(1 + β)`-choice models, with range and monotonicity lemmas.
- `ProbabilityTheory.BalancedAllocation.IsOnePlusBeta`: the `(1 + β)`-choice balanced allocation
  model (`β ∈ [0, 1]`) as a constant-accuracy noisy comparison process with profile `1 / 2 + β / 2`.
- `ProbabilityTheory.BalancedAllocation.IsTwoChoice.isNoisyComp`,
  `ProbabilityTheory.BalancedAllocation.IsTwoChoice.isOnePlusBeta_one`,
  `ProbabilityTheory.BalancedAllocation.IsGreedyBounded.isNoisyComp`, and
  `ProbabilityTheory.BalancedAllocation.IsMyopicComp.isNoisyComp`: reductions embedding noiseless
  two-choice, greedy-bounded, and myopic models into `IsNoisyComp`.
- `ProbabilityTheory.BalancedAllocation.IsTwoChoice.condExp_load_apply` and
  `ProbabilityTheory.BalancedAllocation.IsTwoChoice.condExp_normLoad_apply`: exact one-step
  conditional expectation formulas for observables of the chosen bin's load and normalized load
  under any noiseless two-choice process, governed by `twoChoiceProbVec n`.
-/

open MeasureTheory Finset

namespace ProbabilityTheory.BalancedAllocation

noncomputable section

/-! ### Private conditional-expectation and combinatorial helpers -/

private theorem condExp_finset_sum {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (μ[f i | m]) ω := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht
      have hfun : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = f a + (fun ω ↦ ∑ i ∈ t, f i ω) := by
        ext ω; simp [Finset.sum_insert ha]
      rw [hfun]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (condExp_const (m := m) (μ := μ) hm (0 : ℝ)).eventuallyEq
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + (fun ω ↦ ∑ i ∈ s, f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hfun]
    filter_upwards [condExp_add (m := m) (μ := μ) hfa (hint_sum s hfs), ih hfs] with ω h1 h2
    simp only [Pi.add_apply, Finset.sum_insert ha] at h1 ⊢
    rw [h1, h2]

private theorem integrable_samples_ind {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (t : ℕ) (i₁ i₂ : Fin n) :
    Integrable (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0) μ := by
  have hm1 : Measurable (P.sample₁ t) := (P.measurable_sample₁ t).mono (ℱ.le (t + 1)) le_rfl
  have hm2 : Measurable (P.sample₂ t) := (P.measurable_sample₂ t).mono (ℱ.le (t + 1)) le_rfl
  have hset : MeasurableSet {ω | P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂} :=
    (measurableSet_eq_fun hm1 measurable_const).inter (measurableSet_eq_fun hm2 measurable_const)
  have hsm : StronglyMeasurable
      (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0) :=
    (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 ?_
  filter_upwards with ω
  split_ifs <;> norm_num

private theorem integrable_loadFun_mul_samples {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (t : ℕ) (i₁ i₂ : Fin n) (F : (Fin n → ℕ) → ℝ) :
    Integrable (fun ω ↦ F (P.load t ω) *
      (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0)) μ := by
  have hF_int := P.integrable_comp_load t F
  have hF_sm := (P.stronglyMeasurable_comp_load t F).mono (ℱ.le t)
  have hm1 : Measurable (P.sample₁ t) := (P.measurable_sample₁ t).mono (ℱ.le (t + 1)) le_rfl
  have hm2 : Measurable (P.sample₂ t) := (P.measurable_sample₂ t).mono (ℱ.le (t + 1)) le_rfl
  have hset : MeasurableSet {ω | P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂} :=
    (measurableSet_eq_fun hm1 measurable_const).inter (measurableSet_eq_fun hm2 measurable_const)
  have hind_sm : StronglyMeasurable
      (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0) :=
    (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
  refine hF_int.norm.mono' (hF_sm.mul hind_sm).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [norm_mul]
  split_ifs <;> simp

private theorem condExp_loadFun_mul_samples {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (t : ℕ) (i₁ i₂ : Fin n) (F : (Fin n → ℕ) → ℝ) :
    μ[fun ω ↦ F (P.load t ω) *
        (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0) | ℱ t] =ᵐ[μ]
      fun ω ↦ F (P.load t ω) / ((n : ℝ) ^ 2) := by
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ t) (μ := μ)
    (P.stronglyMeasurable_comp_load t F)
    (integrable_loadFun_mul_samples P t i₁ i₂ F)
    (integrable_samples_ind P t i₁ i₂)
  filter_upwards [hpull, P.condExp_samples t i₁ i₂] with ω h1 h2
  have h1' : (μ[fun ω' ↦ F (P.load t ω') *
        (if P.sample₁ t ω' = i₁ ∧ P.sample₂ t ω' = i₂ then (1 : ℝ) else 0) | ℱ t]) ω =
      F (P.load t ω) *
        (μ[fun ω' ↦ if P.sample₁ t ω' = i₁ ∧ P.sample₂ t ω' = i₂ then (1 : ℝ) else 0 | ℱ t])
          ω := h1
  rw [h1', h2, mul_one_div]

private theorem abs_sub_natCast_of_lt {a b : ℕ} (h : a < b) :
    |(a : ℝ) - (b : ℝ)| = ((b - a : ℕ) : ℝ) := by
  have hle : a ≤ b := le_of_lt h
  have hsub : (a : ℝ) - (b : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hle)
  rw [abs_of_nonpos hsub, neg_sub, Nat.cast_sub hle]

private theorem card_filter_max_eq {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ max p.1 p.2 = i)).card = 2 * (i : ℕ) + 1 := by
  let S₁ : Finset (Fin n × Fin n) := Finset.Iic i ×ˢ {i}
  let S₂ : Finset (Fin n × Fin n) := {i} ×ˢ Finset.Iio i
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_Iic, Finset.mem_singleton,
      Finset.mem_Iio] at hp1 hp2
    exact (ne_of_lt hp2.2) hp1.2
  have hunion : Finset.univ.filter (fun p : Fin n × Fin n ↦ max p.1 p.2 = i) = S₁ ∪ S₂ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂,
      Finset.mem_product, Finset.mem_Iic, Finset.mem_singleton, Finset.mem_Iio]
    constructor
    · intro hmax
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab] at hmax
        left; exact ⟨hmax ▸ hab, hmax⟩
      · rw [max_eq_left hba] at hmax
        subst hmax
        rcases eq_or_lt_of_le hba with rfl | hlt
        · left; exact ⟨le_rfl, rfl⟩
        · right; exact ⟨rfl, hlt⟩
    · rintro (⟨ha, rfl⟩ | ⟨rfl, hb⟩)
      · exact max_eq_right ha
      · exact max_eq_left (le_of_lt hb)
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  simp only [S₁, S₂, Finset.card_product, Finset.card_singleton, mul_one, one_mul,
    Fin.card_Iic, Fin.card_Iio]
  omega

private theorem sum_min_div_sq_eq_twoChoice {n : ℕ} (x : Fin n → ℕ) (F : ℕ → ℝ) :
    ∑ p : Fin n × Fin n, F (min (x p.1) (x p.2)) / ((n : ℝ) ^ 2) =
      ∑ i : Fin n, twoChoiceProbVec n i * F (x (rankPerm x i)) := by
  have hanti : Antitone (fun k : Fin n ↦ x (rankPerm x k)) := fun k₁ k₂ hle ↦
    Nat.cast_le.mp (antitone_comp_rankPerm x hle)
  have hmin : ∀ k₁ k₂ : Fin n,
      min (x (rankPerm x k₁)) (x (rankPerm x k₂)) = x (rankPerm x (max k₁ k₂)) := by
    intro k₁ k₂
    rcases le_total k₁ k₂ with h | h
    · rw [max_eq_right h, min_eq_right (hanti h)]
    · rw [max_eq_left h, min_eq_left (hanti h)]
  rw [← Finset.sum_div]
  have hreindex : ∑ p : Fin n × Fin n, F (min (x p.1) (x p.2)) =
      ∑ k : Fin n × Fin n, F (x (rankPerm x (max k.1 k.2))) := by
    let e : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr (rankPerm x) (rankPerm x)
    rw [← Equiv.sum_comp e (fun p : Fin n × Fin n ↦ F (min (x p.1) (x p.2)))]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    simp only [e, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hmin]
  rw [hreindex]
  have hfiber : ∑ k : Fin n × Fin n, F (x (rankPerm x (max k.1 k.2))) =
      ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ max p.1 p.2 = i),
        F (x (rankPerm x (max k.1 k.2))) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hfiber, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have hinner :
      ∑ k ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ max p.1 p.2 = i),
        F (x (rankPerm x (max k.1 k.2))) =
      ((2 * (i : ℕ) + 1 : ℕ) : ℝ) * F (x (rankPerm x i)) := by
    have hcongr :
        ∑ k ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ max p.1 p.2 = i),
          F (x (rankPerm x (max k.1 k.2))) =
        ∑ _k ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ max p.1 p.2 = i),
          F (x (rankPerm x i)) := by
      refine Finset.sum_congr rfl (fun k hk ↦ ?_)
      rw [(Finset.mem_filter.mp hk).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_max_eq i]
  rw [hinner, twoChoiceProbVec_apply, mul_div_right_comm]
  push_cast
  rfl

public section

/-! ### Comparison accuracy profiles and the `(1 + β)`-choice model -/

/-- Comparison accuracy profile of the `g`-greedy-bounded model: `0` when the load difference
`δ` is at most `g`, and `1` when `δ > g`. -/
def greedyBoundedNoiseProb (g : ℝ) (δ : ℕ) : ℝ :=
  if (δ : ℝ) ≤ g then 0 else 1

theorem greedyBoundedNoiseProb_def (g : ℝ) :
    greedyBoundedNoiseProb g = fun δ : ℕ ↦ if (δ : ℝ) ≤ g then 0 else 1 := by rfl

@[simp]
theorem greedyBoundedNoiseProb_apply (g : ℝ) (δ : ℕ) :
    greedyBoundedNoiseProb g δ = if (δ : ℝ) ≤ g then 0 else 1 := by rfl

/-- The greedy-bounded accuracy profile takes values in `[0, 1]`. -/
theorem greedyBoundedNoiseProb_mem_Icc (g : ℝ) (δ : ℕ) :
    greedyBoundedNoiseProb g δ ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [greedyBoundedNoiseProb_apply, Set.mem_Icc]
  split_ifs <;> norm_num

/-- The greedy-bounded accuracy profile is monotonically non-decreasing in load separation. -/
theorem greedyBoundedNoiseProb_monotone (g : ℝ) : Monotone (greedyBoundedNoiseProb g) := by
  intro δ₁ δ₂ hδ
  simp only [greedyBoundedNoiseProb_apply]
  have hcast : (δ₁ : ℝ) ≤ (δ₂ : ℝ) := Nat.cast_le.mpr hδ
  split_ifs <;> linarith

/-- Comparison accuracy profile of the `g`-myopic comparison model: `1 / 2` when the load
difference `δ` is at most `g`, and `1` when `δ > g`. -/
def myopicNoiseProb (g : ℝ) (δ : ℕ) : ℝ :=
  if (δ : ℝ) ≤ g then 1 / 2 else 1

theorem myopicNoiseProb_def (g : ℝ) :
    myopicNoiseProb g = fun δ : ℕ ↦ if (δ : ℝ) ≤ g then 1 / 2 else 1 := by rfl

@[simp]
theorem myopicNoiseProb_apply (g : ℝ) (δ : ℕ) :
    myopicNoiseProb g δ = if (δ : ℝ) ≤ g then 1 / 2 else 1 := by rfl

/-- The myopic accuracy profile takes values in `[0, 1]`. -/
theorem myopicNoiseProb_mem_Icc (g : ℝ) (δ : ℕ) :
    myopicNoiseProb g δ ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [myopicNoiseProb_apply, Set.mem_Icc]
  split_ifs <;> norm_num

/-- The myopic accuracy profile is monotonically non-decreasing in load separation. -/
theorem myopicNoiseProb_monotone (g : ℝ) : Monotone (myopicNoiseProb g) := by
  intro δ₁ δ₂ hδ
  simp only [myopicNoiseProb_apply]
  have hcast : (δ₁ : ℝ) ≤ (δ₂ : ℝ) := Nat.cast_le.mpr hδ
  split_ifs <;> linarith

/-- Constant comparison accuracy profile `1 / 2 + β / 2` of the `(1 + β)`-choice allocation model
(with `β ∈ [0, 1]`), interpolating between one-choice (`β = 0`, accuracy `1 / 2`) and noiseless
two-choice (`β = 1`, accuracy `1`). -/
def onePlusBetaNoiseProb (β : ℝ) (_δ : ℕ) : ℝ :=
  1 / 2 + β / 2

theorem onePlusBetaNoiseProb_def (β : ℝ) :
    onePlusBetaNoiseProb β = fun _ : ℕ ↦ 1 / 2 + β / 2 := by rfl

@[simp]
theorem onePlusBetaNoiseProb_apply (β : ℝ) (δ : ℕ) :
    onePlusBetaNoiseProb β δ = 1 / 2 + β / 2 := by rfl

/-- For `β ∈ [0, 1]`, the `(1 + β)`-choice accuracy profile takes values in `[0, 1]`. -/
theorem onePlusBetaNoiseProb_mem_Icc {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (δ : ℕ) :
    onePlusBetaNoiseProb β δ ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [onePlusBetaNoiseProb_apply, Set.mem_Icc] at hβ ⊢
  constructor <;> linarith

/-- The `(1 + β)`-choice accuracy profile is constant, hence monotonically non-decreasing. -/
theorem onePlusBetaNoiseProb_monotone (β : ℝ) : Monotone (onePlusBetaNoiseProb β) := by
  intro _ _ _
  simp only [onePlusBetaNoiseProb_apply, le_rfl]

/-- The `(1 + β)`-choice allocation model (`β ∈ [0, 1]`): a noisy comparison process with constant
accuracy `1 / 2 + β / 2`, equivalently applying two-choice with probability `β` and one-choice
with probability `1 - β`. -/
def IsOnePlusBeta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (β : ℝ) : Prop :=
  β ∈ Set.Icc (0 : ℝ) 1 ∧ IsNoisyComp P (onePlusBetaNoiseProb β)

theorem isOnePlusBeta_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (β : ℝ) :
    IsOnePlusBeta P β ↔ β ∈ Set.Icc (0 : ℝ) 1 ∧ IsNoisyComp P (onePlusBetaNoiseProb β) := by rfl

@[simp]
theorem isOnePlusBeta_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : TwoSampleProcess μ ℱ n) (β : ℝ) :
    IsOnePlusBeta P β ↔ β ∈ Set.Icc (0 : ℝ) 1 ∧ IsNoisyComp P (onePlusBetaNoiseProb β) := by rfl

/-! ### Noisy-comparison embedding theorems -/

section Embeddings

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}

/-- Every noiseless two-choice process is a noisy comparison process with constant accuracy `1`. -/
theorem IsTwoChoice.isNoisyComp {P : TwoSampleProcess μ ℱ n} [IsFiniteMeasure μ]
    (hP : IsTwoChoice P) : IsNoisyComp P (fun _ ↦ 1) := by
  rw [isTwoChoice_def] at hP
  rw [isNoisyComp_def]
  refine ⟨monotone_const, fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
  · intro t i₁ i₂
    have hpt : (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
          P.load t ω i₁ < P.load t ω i₂ ∧ P.ballBin t ω = i₁ then (1 : ℝ) else 0) =
        fun ω ↦ (if P.load t ω i₁ < P.load t ω i₂ then (1 : ℝ) else 0) *
          (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0) := by
      ext ω
      by_cases hs : P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂
      · by_cases hlt : P.load t ω i₁ < P.load t ω i₂
        · have hb : P.ballBin t ω = i₁ := by
            have hmin := hP t ω
            rw [hs.1, hs.2, min_eq_left (le_of_lt hlt)] at hmin
            rcases P.ballBin_mem_samples t ω with h | h
            · exact h.trans hs.1
            · exfalso
              rw [h, hs.2] at hmin
              omega
          simp [hs, hlt, hb]
        · simp [hlt]
      · have hnot : ¬ (P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load t ω i₁ < P.load t ω i₂ ∧ P.ballBin t ω = i₁) :=
          fun h ↦ hs ⟨h.1, h.2.1⟩
        simp [hs, hnot]
    rw [hpt]
    filter_upwards [condExp_loadFun_mul_samples P t i₁ i₂
      (fun x ↦ if x i₁ < x i₂ then (1 : ℝ) else 0)] with ω hω
    rw [hω]
    split_ifs <;> simp
  · intro t i₁ i₂
    have hpt : (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
          P.load t ω i₂ < P.load t ω i₁ ∧ P.ballBin t ω = i₂ then (1 : ℝ) else 0) =
        fun ω ↦ (if P.load t ω i₂ < P.load t ω i₁ then (1 : ℝ) else 0) *
          (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0) := by
      ext ω
      by_cases hs : P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂
      · by_cases hlt : P.load t ω i₂ < P.load t ω i₁
        · have hb : P.ballBin t ω = i₂ := by
            have hmin := hP t ω
            rw [hs.1, hs.2, min_eq_right (le_of_lt hlt)] at hmin
            rcases P.ballBin_mem_samples t ω with h | h
            · exfalso
              rw [h, hs.1] at hmin
              omega
            · exact h.trans hs.2
          simp [hs, hlt, hb]
        · simp [hlt]
      · have hnot : ¬ (P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load t ω i₂ < P.load t ω i₁ ∧ P.ballBin t ω = i₂) :=
          fun h ↦ hs ⟨h.1, h.2.1⟩
        simp [hs, hnot]
    rw [hpt]
    filter_upwards [condExp_loadFun_mul_samples P t i₁ i₂
      (fun x ↦ if x i₂ < x i₁ then (1 : ℝ) else 0)] with ω hω
    rw [hω]
    split_ifs <;> simp

/-- Every noiseless two-choice process is a `(1 + β)`-choice process with `β = 1`. -/
theorem IsTwoChoice.isOnePlusBeta_one {P : TwoSampleProcess μ ℱ n} [IsFiniteMeasure μ]
    (hP : IsTwoChoice P) : IsOnePlusBeta P 1 := by
  rw [isOnePlusBeta_def]
  have h1 : onePlusBetaNoiseProb 1 = fun _ ↦ 1 := by
    ext δ
    simp only [onePlusBetaNoiseProb_apply]
    norm_num
  rw [h1]
  exact ⟨⟨by norm_num, le_rfl⟩, hP.isNoisyComp⟩

/-- Every `g`-greedy-bounded process is a noisy comparison process with profile
`greedyBoundedNoiseProb g`. -/
theorem IsGreedyBounded.isNoisyComp {P : TwoSampleProcess μ ℱ n} [IsFiniteMeasure μ]
    {g : ℝ} (hP : IsGreedyBounded P g) : IsNoisyComp P (greedyBoundedNoiseProb g) := by
  rw [isGreedyBounded_def] at hP
  rw [isNoisyComp_def]
  refine ⟨greedyBoundedNoiseProb_monotone g, greedyBoundedNoiseProb_mem_Icc g, ?_, ?_⟩
  · intro t i₁ i₂
    have hpt : (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
          P.load t ω i₁ < P.load t ω i₂ ∧ P.ballBin t ω = i₁ then (1 : ℝ) else 0) =
        fun ω ↦ (if P.load t ω i₁ < P.load t ω i₂ then
            greedyBoundedNoiseProb g (P.load t ω i₂ - P.load t ω i₁) else 0) *
          (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0) := by
      ext ω
      by_cases hs : P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂
      · by_cases hlt : P.load t ω i₁ < P.load t ω i₂
        · have habs := abs_sub_natCast_of_lt hlt
          have hgb := hP t ω
          rw [hs.1, hs.2, habs] at hgb
          by_cases hle : ((P.load t ω i₂ - P.load t ω i₁ : ℕ) : ℝ) ≤ g
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), max_eq_right (le_of_lt hlt)] at hgb
            have hne : P.ballBin t ω ≠ i₁ := by
              intro hb
              rw [hb] at hgb
              omega
            simp [hs, hlt, hne, hle]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle), min_eq_left (le_of_lt hlt)] at hgb
            have hb : P.ballBin t ω = i₁ := by
              rcases P.ballBin_mem_samples t ω with h | h
              · exact h.trans hs.1
              · exfalso
                rw [h, hs.2] at hgb
                omega
            simp [hs, hlt, hb, hle]
        · simp [hlt]
      · have hnot : ¬ (P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load t ω i₁ < P.load t ω i₂ ∧ P.ballBin t ω = i₁) :=
          fun h ↦ hs ⟨h.1, h.2.1⟩
        simp [hs, hnot]
    rw [hpt]
    filter_upwards [condExp_loadFun_mul_samples P t i₁ i₂
      (fun x ↦ if x i₁ < x i₂ then greedyBoundedNoiseProb g (x i₂ - x i₁) else 0)] with ω hω
    rw [hω]
    split_ifs <;> simp
  · intro t i₁ i₂
    have hpt : (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
          P.load t ω i₂ < P.load t ω i₁ ∧ P.ballBin t ω = i₂ then (1 : ℝ) else 0) =
        fun ω ↦ (if P.load t ω i₂ < P.load t ω i₁ then
            greedyBoundedNoiseProb g (P.load t ω i₁ - P.load t ω i₂) else 0) *
          (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0) := by
      ext ω
      by_cases hs : P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂
      · by_cases hlt : P.load t ω i₂ < P.load t ω i₁
        · have habs : |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| =
              ((P.load t ω i₁ - P.load t ω i₂ : ℕ) : ℝ) := by
            rw [abs_sub_comm, abs_sub_natCast_of_lt hlt]
          have hgb := hP t ω
          rw [hs.1, hs.2, habs] at hgb
          by_cases hle : ((P.load t ω i₁ - P.load t ω i₂ : ℕ) : ℝ) ≤ g
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), max_eq_left (le_of_lt hlt)] at hgb
            have hne : P.ballBin t ω ≠ i₂ := by
              intro hb
              rw [hb] at hgb
              omega
            simp [hs, hlt, hne, hle]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle), min_eq_right (le_of_lt hlt)] at hgb
            have hb : P.ballBin t ω = i₂ := by
              rcases P.ballBin_mem_samples t ω with h | h
              · exfalso
                rw [h, hs.1] at hgb
                omega
              · exact h.trans hs.2
            simp [hs, hlt, hb, hle]
        · simp [hlt]
      · have hnot : ¬ (P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load t ω i₂ < P.load t ω i₁ ∧ P.ballBin t ω = i₂) :=
          fun h ↦ hs ⟨h.1, h.2.1⟩
        simp [hs, hnot]
    rw [hpt]
    filter_upwards [condExp_loadFun_mul_samples P t i₁ i₂
      (fun x ↦ if x i₂ < x i₁ then greedyBoundedNoiseProb g (x i₁ - x i₂) else 0)] with ω hω
    rw [hω]
    split_ifs <;> simp

/-- Every `g`-myopic comparison process is a noisy comparison process with profile
`myopicNoiseProb g`. -/
theorem IsMyopicComp.isNoisyComp {P : TwoSampleProcess μ ℱ n} [IsFiniteMeasure μ]
    {g : ℝ} (hP : IsMyopicComp P g) : IsNoisyComp P (myopicNoiseProb g) := by
  rw [isMyopicComp_def] at hP
  rcases hP with ⟨hAdv, hMyo₁, hMyo₂⟩
  rw [isAdvComp_def] at hAdv
  rw [isNoisyComp_def]
  refine ⟨myopicNoiseProb_monotone g, myopicNoiseProb_mem_Icc g, ?_, ?_⟩
  · intro t i₁ i₂
    by_cases hne : i₁ = i₂
    · subst hne
      have hzero : (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₁ ∧
            P.load t ω i₁ < P.load t ω i₁ ∧ P.ballBin t ω = i₁ then (1 : ℝ) else 0) =
          fun _ ↦ (0 : ℝ) := by
        ext ω; simp
      rw [hzero]
      filter_upwards [(condExp_const (m := ℱ t) (μ := μ) (ℱ.le t) (0 : ℝ)).eventuallyEq] with ω hω
      rw [hω]
      simp
    · let fA : Ω → ℝ := fun ω ↦
        (if P.load t ω i₁ < P.load t ω i₂ then (1 : ℝ) else 0) *
          (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₁
          then (1 : ℝ) else 0)
      let fB : Ω → ℝ := fun ω ↦
        (if P.load t ω i₁ < P.load t ω i₂ ∧
            g < |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| then (1 : ℝ) else 0) *
          (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0)
      have hdecomp : (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load t ω i₁ < P.load t ω i₂ ∧ P.ballBin t ω = i₁ then (1 : ℝ) else 0) =
          fA + fB := by
        ext ω
        simp only [Pi.add_apply, fA, fB]
        by_cases hlt : P.load t ω i₁ < P.load t ω i₂
        · by_cases hle : |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g
          · have hng : ¬ g < |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| := not_lt.mpr hle
            by_cases hs : P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧ P.ballBin t ω = i₁
            · simp [hlt, hle, hng, hs.1, hs.2.1, hs.2.2]
            · simp only [hlt, hle, hng, ↓reduceIte, one_mul, zero_mul, add_zero, and_false]
          · have hgt : g < |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| := lt_of_not_ge hle
            by_cases hs : P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂
            · have hb : P.ballBin t ω = i₁ := by
                have hmin := hAdv t ω (by rw [hs.1, hs.2]; exact hgt)
                rw [hs.1, hs.2, min_eq_left (le_of_lt hlt)] at hmin
                rcases P.ballBin_mem_samples t ω with h | h
                · exact h.trans hs.1
                · exfalso
                  rw [h, hs.2] at hmin
                  omega
              simp [hlt, hle, hgt, hs.1, hs.2, hb]
            · simp only [hlt, hle, hgt, ↓reduceIte, one_mul, zero_add, and_false, false_and]
              rw [ite_eq_right (fun h ↦ hs ⟨h.1, h.2.1⟩), ite_eq_right hs, mul_zero]
        · simp [hlt]
      have hm1 : Measurable (P.sample₁ t) := (P.measurable_sample₁ t).mono (ℱ.le (t + 1)) le_rfl
      have hm2 : Measurable (P.sample₂ t) := (P.measurable_sample₂ t).mono (ℱ.le (t + 1)) le_rfl
      have hmb : Measurable (P.ballBin t) := (P.measurable_ballBin t).mono (ℱ.le (t + 1)) le_rfl
      have hset_diff : MeasurableSet
          {ω | |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g} := by
        have hm_d : Measurable (fun ω ↦ |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)|) :=
          ((measurable_of_countable (fun x : Fin n → ℕ ↦ |(x i₁ : ℝ) - (x i₂ : ℝ)|)).comp
            (P.measurable_load t)).mono (ℱ.le t) le_rfl
        exact measurableSet_le hm_d measurable_const
      have hset_myo : MeasurableSet {ω | P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
          |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₁} :=
        (measurableSet_eq_fun hm1 measurable_const).inter
          ((measurableSet_eq_fun hm2 measurable_const).inter
            (hset_diff.inter (measurableSet_eq_fun hmb measurable_const)))
      have hsm_myo : StronglyMeasurable (fun ω ↦
          if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₁
          then (1 : ℝ) else 0) :=
        (Measurable.ite hset_myo measurable_const measurable_const).stronglyMeasurable
      have hint_myo : Integrable (fun ω ↦
          if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₁
          then (1 : ℝ) else 0) μ := by
        refine Integrable.of_bound hsm_myo.aestronglyMeasurable 1 ?_
        filter_upwards with ω
        split_ifs <;> norm_num
      have hsm_lt : StronglyMeasurable[ℱ t]
          (fun ω ↦ if P.load t ω i₁ < P.load t ω i₂ then (1 : ℝ) else 0) :=
        P.stronglyMeasurable_comp_load t (fun x ↦ if x i₁ < x i₂ then (1 : ℝ) else 0)
      have hint_A : Integrable fA μ := by
        refine Integrable.of_bound ((hsm_lt.mono (ℱ.le t)).mul hsm_myo).aestronglyMeasurable 1 ?_
        filter_upwards with ω
        simp only [fA, norm_mul]
        split_ifs <;> norm_num
      have hint_B : Integrable fB μ :=
        integrable_loadFun_mul_samples P t i₁ i₂
          (fun x ↦ if x i₁ < x i₂ ∧ g < |(x i₁ : ℝ) - (x i₂ : ℝ)| then (1 : ℝ) else 0)
      have hpull_A := condExp_mul_of_stronglyMeasurable_left (m := ℱ t) (μ := μ)
        hsm_lt hint_A hint_myo
      have hce_B := condExp_loadFun_mul_samples P t i₁ i₂
        (fun x ↦ if x i₁ < x i₂ ∧ g < |(x i₁ : ℝ) - (x i₂ : ℝ)| then (1 : ℝ) else 0)
      rw [hdecomp]
      filter_upwards [condExp_add (m := ℱ t) hint_A hint_B, hpull_A, hMyo₁ t i₁ i₂ hne, hce_B]
        with ω hadd hA hM hB
      have hadd' : (μ[fA + fB | ℱ t]) ω = (μ[fA | ℱ t]) ω + (μ[fB | ℱ t]) ω := hadd
      have hA' : (μ[fA | ℱ t]) ω =
          (if P.load t ω i₁ < P.load t ω i₂ then (1 : ℝ) else 0) *
            (μ[fun ω' ↦ if P.sample₁ t ω' = i₁ ∧ P.sample₂ t ω' = i₂ ∧
              |(P.load t ω' i₁ : ℝ) - (P.load t ω' i₂ : ℝ)| ≤ g ∧ P.ballBin t ω' = i₁
            then (1 : ℝ) else 0 | ℱ t]) ω := hA
      rw [hadd', hA', hM, hB]
      by_cases hlt : P.load t ω i₁ < P.load t ω i₂
      · have habs := abs_sub_natCast_of_lt hlt
        simp only [hlt, habs, ↓reduceIte, one_mul, true_and, myopicNoiseProb_apply]
        by_cases hle : ((P.load t ω i₂ - P.load t ω i₁ : ℕ) : ℝ) ≤ g
        · have hng : ¬ g < ((P.load t ω i₂ - P.load t ω i₁ : ℕ) : ℝ) := not_lt.mpr hle
          simp only [hle, hng, ↓reduceIte, zero_div, add_zero]
          rw [div_div]
        · have hgt : g < ((P.load t ω i₂ - P.load t ω i₁ : ℕ) : ℝ) := lt_of_not_ge hle
          simp only [hle, hgt, ↓reduceIte, zero_add]
      · simp [hlt]
  · intro t i₁ i₂
    by_cases hne : i₁ = i₂
    · subst hne
      have hzero : (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₁ ∧
            P.load t ω i₁ < P.load t ω i₁ ∧ P.ballBin t ω = i₁ then (1 : ℝ) else 0) =
          fun _ ↦ (0 : ℝ) := by
        ext ω; simp
      rw [hzero]
      filter_upwards [(condExp_const (m := ℱ t) (μ := μ) (ℱ.le t) (0 : ℝ)).eventuallyEq] with ω hω
      rw [hω]
      simp
    · let fA : Ω → ℝ := fun ω ↦
        (if P.load t ω i₂ < P.load t ω i₁ then (1 : ℝ) else 0) *
          (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₂
          then (1 : ℝ) else 0)
      let fB : Ω → ℝ := fun ω ↦
        (if P.load t ω i₂ < P.load t ω i₁ ∧
            g < |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| then (1 : ℝ) else 0) *
          (if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ then (1 : ℝ) else 0)
      have hdecomp : (fun ω ↦ if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            P.load t ω i₂ < P.load t ω i₁ ∧ P.ballBin t ω = i₂ then (1 : ℝ) else 0) =
          fA + fB := by
        ext ω
        simp only [Pi.add_apply, fA, fB]
        by_cases hlt : P.load t ω i₂ < P.load t ω i₁
        · by_cases hle : |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g
          · have hng : ¬ g < |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| := not_lt.mpr hle
            by_cases hs : P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧ P.ballBin t ω = i₂
            · simp [hlt, hle, hng, hs.1, hs.2.1, hs.2.2]
            · simp only [hlt, hle, hng, ↓reduceIte, one_mul, zero_mul, add_zero, and_false]
          · have hgt : g < |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| := lt_of_not_ge hle
            by_cases hs : P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂
            · have hb : P.ballBin t ω = i₂ := by
                have hmin := hAdv t ω (by rw [hs.1, hs.2]; exact hgt)
                rw [hs.1, hs.2, min_eq_right (le_of_lt hlt)] at hmin
                rcases P.ballBin_mem_samples t ω with h | h
                · exfalso
                  rw [h, hs.1] at hmin
                  omega
                · exact h.trans hs.2
              simp [hlt, hle, hgt, hs.1, hs.2, hb]
            · simp only [hlt, hle, hgt, ↓reduceIte, one_mul, zero_add, and_false, false_and]
              rw [ite_eq_right (fun h ↦ hs ⟨h.1, h.2.1⟩), ite_eq_right hs, mul_zero]
        · simp [hlt]
      have hm1 : Measurable (P.sample₁ t) := (P.measurable_sample₁ t).mono (ℱ.le (t + 1)) le_rfl
      have hm2 : Measurable (P.sample₂ t) := (P.measurable_sample₂ t).mono (ℱ.le (t + 1)) le_rfl
      have hmb : Measurable (P.ballBin t) := (P.measurable_ballBin t).mono (ℱ.le (t + 1)) le_rfl
      have hset_diff : MeasurableSet
          {ω | |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g} := by
        have hm_d : Measurable (fun ω ↦ |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)|) :=
          ((measurable_of_countable (fun x : Fin n → ℕ ↦ |(x i₁ : ℝ) - (x i₂ : ℝ)|)).comp
            (P.measurable_load t)).mono (ℱ.le t) le_rfl
        exact measurableSet_le hm_d measurable_const
      have hset_myo : MeasurableSet {ω | P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
          |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₂} :=
        (measurableSet_eq_fun hm1 measurable_const).inter
          ((measurableSet_eq_fun hm2 measurable_const).inter
            (hset_diff.inter (measurableSet_eq_fun hmb measurable_const)))
      have hsm_myo : StronglyMeasurable (fun ω ↦
          if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₂
          then (1 : ℝ) else 0) :=
        (Measurable.ite hset_myo measurable_const measurable_const).stronglyMeasurable
      have hint_myo : Integrable (fun ω ↦
          if P.sample₁ t ω = i₁ ∧ P.sample₂ t ω = i₂ ∧
            |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| ≤ g ∧ P.ballBin t ω = i₂
          then (1 : ℝ) else 0) μ := by
        refine Integrable.of_bound hsm_myo.aestronglyMeasurable 1 ?_
        filter_upwards with ω
        split_ifs <;> norm_num
      have hsm_lt : StronglyMeasurable[ℱ t]
          (fun ω ↦ if P.load t ω i₂ < P.load t ω i₁ then (1 : ℝ) else 0) :=
        P.stronglyMeasurable_comp_load t (fun x ↦ if x i₂ < x i₁ then (1 : ℝ) else 0)
      have hint_A : Integrable fA μ := by
        refine Integrable.of_bound ((hsm_lt.mono (ℱ.le t)).mul hsm_myo).aestronglyMeasurable 1 ?_
        filter_upwards with ω
        simp only [fA, norm_mul]
        split_ifs <;> norm_num
      have hint_B : Integrable fB μ :=
        integrable_loadFun_mul_samples P t i₁ i₂
          (fun x ↦ if x i₂ < x i₁ ∧ g < |(x i₁ : ℝ) - (x i₂ : ℝ)| then (1 : ℝ) else 0)
      have hpull_A := condExp_mul_of_stronglyMeasurable_left (m := ℱ t) (μ := μ)
        hsm_lt hint_A hint_myo
      have hce_B := condExp_loadFun_mul_samples P t i₁ i₂
        (fun x ↦ if x i₂ < x i₁ ∧ g < |(x i₁ : ℝ) - (x i₂ : ℝ)| then (1 : ℝ) else 0)
      rw [hdecomp]
      filter_upwards [condExp_add (m := ℱ t) hint_A hint_B, hpull_A, hMyo₂ t i₁ i₂ hne, hce_B]
        with ω hadd hA hM hB
      have hadd' : (μ[fA + fB | ℱ t]) ω = (μ[fA | ℱ t]) ω + (μ[fB | ℱ t]) ω := hadd
      have hA' : (μ[fA | ℱ t]) ω =
          (if P.load t ω i₂ < P.load t ω i₁ then (1 : ℝ) else 0) *
            (μ[fun ω' ↦ if P.sample₁ t ω' = i₁ ∧ P.sample₂ t ω' = i₂ ∧
              |(P.load t ω' i₁ : ℝ) - (P.load t ω' i₂ : ℝ)| ≤ g ∧ P.ballBin t ω' = i₂
            then (1 : ℝ) else 0 | ℱ t]) ω := hA
      rw [hadd', hA', hM, hB]
      by_cases hlt : P.load t ω i₂ < P.load t ω i₁
      · have habs : |(P.load t ω i₁ : ℝ) - (P.load t ω i₂ : ℝ)| =
            ((P.load t ω i₁ - P.load t ω i₂ : ℕ) : ℝ) := by
          rw [abs_sub_comm, abs_sub_natCast_of_lt hlt]
        simp only [hlt, habs, ↓reduceIte, one_mul, true_and, myopicNoiseProb_apply]
        by_cases hle : ((P.load t ω i₁ - P.load t ω i₂ : ℕ) : ℝ) ≤ g
        · have hng : ¬ g < ((P.load t ω i₁ - P.load t ω i₂ : ℕ) : ℝ) := not_lt.mpr hle
          simp only [hle, hng, ↓reduceIte, zero_div, add_zero]
          rw [div_div]
        · have hgt : g < ((P.load t ω i₁ - P.load t ω i₂ : ℕ) : ℝ) := lt_of_not_ge hle
          simp only [hle, hgt, ↓reduceIte, zero_add]
      · simp [hlt]

/-! ### Exact rank-distribution conditional expectation for noiseless two-choice -/

/-- Exact one-step conditional expectation formula for any observable of the chosen bin's load
under a noiseless two-choice process (valid regardless of tie-breaking): the chosen load has the
canonical `twoChoiceProbVec n` rank distribution. -/
theorem IsTwoChoice.condExp_load_apply [IsFiniteMeasure μ]
    {P : TwoSampleProcess μ ℱ n} (hP : IsTwoChoice P) (t : ℕ) (F : ℕ → ℝ) :
    μ[fun ω ↦ F (P.load t ω (P.ballBin t ω)) | ℱ t] =ᵐ[μ]
      fun ω ↦ ∑ i : Fin n, twoChoiceProbVec n i * F (P.load t ω (rankPerm (P.load t ω) i)) := by
  rw [isTwoChoice_def] at hP
  have hdecomp : (fun ω ↦ F (P.load t ω (P.ballBin t ω))) =
      fun ω ↦ ∑ p : Fin n × Fin n,
        F (min (P.load t ω p.1) (P.load t ω p.2)) *
          (if P.sample₁ t ω = p.1 ∧ P.sample₂ t ω = p.2 then (1 : ℝ) else 0) := by
    ext ω
    rw [hP t ω, Finset.sum_eq_single (P.sample₁ t ω, P.sample₂ t ω)]
    · simp
    · intro p _ hp
      have hnot : ¬ (P.sample₁ t ω = p.1 ∧ P.sample₂ t ω = p.2) := by
        rintro ⟨h1, h2⟩
        exact hp (Prod.ext h1.symm h2.symm)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp]
  have hint : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      Integrable (fun ω ↦ F (min (P.load t ω p.1) (P.load t ω p.2)) *
        (if P.sample₁ t ω = p.1 ∧ P.sample₂ t ω = p.2 then (1 : ℝ) else 0)) μ :=
    fun p _ ↦ integrable_loadFun_mul_samples P t p.1 p.2 (fun x ↦ F (min (x p.1) (x p.2)))
  have hsum := condExp_finset_sum (μ := μ) (ℱ.le t) Finset.univ hint
  have hterm : ∀ p : Fin n × Fin n,
      μ[fun ω ↦ F (min (P.load t ω p.1) (P.load t ω p.2)) *
        (if P.sample₁ t ω = p.1 ∧ P.sample₂ t ω = p.2 then (1 : ℝ) else 0) | ℱ t] =ᵐ[μ]
      fun ω ↦ F (min (P.load t ω p.1) (P.load t ω p.2)) / ((n : ℝ) ^ 2) :=
    fun p ↦ condExp_loadFun_mul_samples P t p.1 p.2 (fun x ↦ F (min (x p.1) (x p.2)))
  filter_upwards [hsum, ae_all_iff.mpr hterm] with ω h1 h2
  rw [h1, Finset.sum_congr rfl (fun p _ ↦ h2 p), sum_min_div_sq_eq_twoChoice]

/-- Exact one-step conditional expectation formula for any observable of the chosen bin's
normalized load under a noiseless two-choice process (valid regardless of tie-breaking). -/
theorem IsTwoChoice.condExp_normLoad_apply [IsFiniteMeasure μ]
    {P : TwoSampleProcess μ ℱ n} (hP : IsTwoChoice P) (t : ℕ) (F : ℝ → ℝ) :
    μ[fun ω ↦ F (P.normLoad t ω (P.ballBin t ω)) | ℱ t] =ᵐ[μ]
      fun ω ↦ ∑ i : Fin n, twoChoiceProbVec n i * F (P.sortedLoad t ω i) := by
  let G : ℕ → ℝ := fun m ↦ F ((m : ℝ) - (t : ℝ) / (n : ℝ))
  have hlhs : (fun ω ↦ F (P.normLoad t ω (P.ballBin t ω))) =
      fun ω ↦ G (P.load t ω (P.ballBin t ω)) := by
    ext ω
    simp only [AllocationProcess.normLoad_def, normalizedLoad_apply, G]
  rw [hlhs]
  filter_upwards [hP.condExp_load_apply t G] with ω hω
  rw [hω]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simp only [AllocationProcess.sortedLoad_def, sortedNormalizedLoad_eq_comp_rankPerm,
    Function.comp_apply, normalizedLoad_apply, G]

end Embeddings

end

end

end ProbabilityTheory.BalancedAllocation
