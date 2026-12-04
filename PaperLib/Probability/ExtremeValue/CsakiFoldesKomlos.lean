module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Csáki–Földes–Komlós Finite Stationary Block Lemma

Finite-sample conditional avoidance and exponential avoidance bounds for stationary,
block-measurable sequences of rare events over an independent sequence of random variables,
following Csáki, Földes, and Komlós (1987), "Limit theorems for Erdős–Rényi type problems",
*Studia Sci. Math. Hungar.* 22, 321–332.

## Main declarations
* `ProbabilityTheory.blockAvoidance` (`\label{cfk:def-block-avoidance}`), `_def`, `_of_le`,
  `_succ_left`, `_subset_of_le`, `measurableSet_blockAvoidance`.
* `ProbabilityTheory.measure_inter_compl_eq_of_stationary`, `measureReal_blockAvoidance_eq`
  (`\label{cfk:prop-stationarity}`).
* `ProbabilityTheory.csakiFoldesKomlos_cond_bound` (`\label{cfk:thm-cond-bound}`).
* `ProbabilityTheory.csakiFoldesKomlos_avoidance_bound` (`\label{cfk:thm-avoidance-bound}`).
* `ProbabilityTheory.csakiFoldesKomlos_finite`, `csakiFoldesKomlos_finite_of_lt_min`
  (`\label{cfk:thm-finite}`).
* `ProbabilityTheory.csakiFoldesKomlos_iIndep_base`,
  `csakiFoldesKomlos_counterexample_periodic` (`\label{cfk:prop-base-sharpness}`).
-/

public section

open MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

universe u v

section BlockAvoidance

variable {Ω : Type*}

/-- The event that none of the events `A i` occur for indices `i ∈ [a, b)`. -/
@[expose]
def blockAvoidance (A : ℕ → Set Ω) (a b : ℕ) : Set Ω := ⋂ i ∈ Finset.Ico a b, (A i)ᶜ

/-- Definitional unfolding of `blockAvoidance`. -/
theorem blockAvoidance_def (A : ℕ → Set Ω) (a b : ℕ) :
    blockAvoidance A a b = ⋂ i ∈ Finset.Ico a b, (A i)ᶜ := rfl

/-- An empty index interval `[a, b)` with `b ≤ a` yields the whole sample space. -/
@[simp, grind =]
theorem blockAvoidance_of_le (A : ℕ → Set Ω) {a b : ℕ} (hba : b ≤ a) :
    blockAvoidance A a b = univ := by simp [blockAvoidance, Finset.Ico_eq_empty_of_le hba]

/-- Splitting off the left endpoint `a < b` from `blockAvoidance A a b`. -/
theorem blockAvoidance_succ_left (A : ℕ → Set Ω) {a b : ℕ} (hab : a < b) :
    blockAvoidance A a b = (A a)ᶜ ∩ blockAvoidance A (a + 1) b := by
  ext ω; simp only [blockAvoidance_def, mem_iInter, Finset.mem_Ico, mem_inter_iff]
  refine ⟨fun h ↦ ⟨h a ⟨le_rfl, hab⟩, fun i hi ↦ h i ⟨by omega, hi.2⟩⟩, fun ⟨ha, hrest⟩ i hi ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hi.1 with rfl | hlt
  · exact ha
  · exact hrest i ⟨hlt, hi.2⟩

/-- Shrinking the avoidance window enlarges the avoidance event. -/
theorem blockAvoidance_subset_of_le (A : ℕ → Set Ω) {a a' b b' : ℕ}
    (ha : a ≤ a') (hb : b' ≤ b) : blockAvoidance A a b ⊆ blockAvoidance A a' b' := by
  intro ω hω; simp only [blockAvoidance_def, mem_iInter, Finset.mem_Ico] at hω ⊢
  exact fun i hi ↦ hω i ⟨ha.trans hi.1, hi.2.trans_le hb⟩

private lemma measurableSet_blockAvoidance_blockSigma {α : Type*} [MeasurableSpace α]
    {X : ℕ → Ω → α} {m : ℕ} {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[blockSigma X (Set.Ico n (n + m))] (A n))
    {s : Set ℕ} {a b : ℕ} (hs : ∀ i ∈ Finset.Ico a b, Set.Ico i (i + m) ⊆ s) :
    MeasurableSet[blockSigma X s] (blockAvoidance A a b) := by
  rw [blockAvoidance_def]
  exact Finset.measurableSet_biInter _ fun i hi ↦ (blockSigma_mono (hs i hi) (A i) (hA i)).compl

private lemma measurableSet_blockSigma_Ico_zero {α : Type*} [MeasurableSpace α]
    {X : ℕ → Ω → α} {n m r : ℕ} {S : Set Ω} (hr : n + m ≤ r)
    (hS : MeasurableSet[blockSigma X (Set.Ico n (n + m))] S) :
    MeasurableSet[blockSigma X (Set.Ico 0 r)] S :=
  blockSigma_mono (fun x hx ↦ Set.mem_Ico.mpr
    ⟨Nat.zero_le _, by have := (Set.mem_Ico.mp hx).2; omega⟩) S hS

private lemma measurableSet_blockAvoidance_Ico_zero {α : Type*} [MeasurableSpace α]
    {X : ℕ → Ω → α} {m : ℕ} {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[blockSigma X (Set.Ico n (n + m))] (A n))
    (a b : ℕ) {r : ℕ} (hr : b + m ≤ r) :
    MeasurableSet[blockSigma X (Set.Ico 0 r)] (blockAvoidance A a b) :=
  measurableSet_blockAvoidance_blockSigma hA fun i hi x hx ↦ by
    simp only [Finset.mem_Ico, mem_Ico] at hi hx ⊢; omega

private lemma measurableSet_blockAvoidance_Ici {α : Type*} [MeasurableSpace α]
    {X : ℕ → Ω → α} {m : ℕ} {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[blockSigma X (Set.Ico n (n + m))] (A n))
    {r : ℕ} (a b : ℕ) (hra : r ≤ a) :
    MeasurableSet[blockSigma X (Set.Ici r)] (blockAvoidance A a b) :=
  measurableSet_blockAvoidance_blockSigma hA fun i hi x hx ↦ by
    simp only [Finset.mem_Ico, mem_Ico, mem_Ici] at hi hx ⊢; omega

end BlockAvoidance

section StationarityAndBlocks

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every `blockAvoidance A a b` is measurable when each `A n` is measurable. -/
theorem measurableSet_blockAvoidance {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (a b : ℕ) : MeasurableSet (blockAvoidance A a b) := by
  rw [blockAvoidance_def]; exact Finset.measurableSet_biInter _ fun i _ ↦ (hA i).compl

/-- Shift-invariance of mixed finite intersections of events and complements under stationarity
of finite intersections. -/
theorem measure_inter_compl_eq_of_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i))
    (s t : Finset ℕ) (d : ℕ) :
    P ((⋂ i ∈ s, A (i + d)) ∩ (⋂ j ∈ t, (A (j + d))ᶜ)) =
      P ((⋂ i ∈ s, A i) ∩ (⋂ j ∈ t, (A j)ᶜ)) := by
  induction t using Finset.induction_on generalizing s with
  | empty => simpa using hstat s d
  | @insert a t ha ih =>
    have hsplit (u : Finset ℕ) (k : ℕ) :
        P ((⋂ i ∈ u, A (i + k)) ∩ (⋂ j ∈ t, (A (j + k))ᶜ)) =
          P ((⋂ i ∈ insert a u, A (i + k)) ∩ (⋂ j ∈ t, (A (j + k))ᶜ)) +
            P ((⋂ i ∈ u, A (i + k)) ∩ (⋂ j ∈ insert a t, (A (j + k))ᶜ)) := by
      rw [show (⋂ i ∈ insert a u, A (i + k)) ∩ (⋂ j ∈ t, (A (j + k))ᶜ) =
            ((⋂ i ∈ u, A (i + k)) ∩ (⋂ j ∈ t, (A (j + k))ᶜ)) ∩ A (a + k) by
          ext ω; simp [and_left_comm, and_comm],
        show (⋂ i ∈ u, A (i + k)) ∩ (⋂ j ∈ insert a t, (A (j + k))ᶜ) =
            ((⋂ i ∈ u, A (i + k)) ∩ (⋂ j ∈ t, (A (j + k))ᶜ)) \ A (a + k) by
          ext ω; simp only [Finset.mem_insert, iInter_iInter_eq_or_left, mem_inter_iff,
            mem_iInter, mem_compl_iff, Set.mem_sdiff]; tauto,
        measure_inter_add_sdiff _ (hA (a + k))]
    have h₁ := hsplit s d; have h₂ := hsplit s 0; simp only [add_zero] at h₂
    rw [ih s, ih (insert a s)] at h₁
    exact (ENNReal.add_right_inj (measure_ne_top P _)).mp (h₁.symm.trans h₂)

/-- Shift invariance of `P.real (blockAvoidance A a b)` for `a ≤ b`. -/
theorem measureReal_blockAvoidance_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i))
    {a b : ℕ} (hab : a ≤ b) :
    P.real (blockAvoidance A a b) = P.real (blockAvoidance A 0 (b - a)) := by
  rw [Measure.real, Measure.real,
    show blockAvoidance A a b =
        (⋂ i ∈ (∅ : Finset ℕ), A (i + a)) ∩ (⋂ j ∈ Finset.Ico 0 (b - a), (A (j + a))ᶜ) by
      ext ω; simp only [blockAvoidance_def, Finset.notMem_empty, iInter_of_empty, iInter_univ,
        univ_inter, mem_iInter, Finset.mem_Ico]
      refine ⟨fun h j hj ↦ h (j + a) ⟨by omega, by omega⟩, fun h i hi ↦ ?_⟩
      simpa [Nat.sub_add_cancel hi.1] using h (i - a) ⟨Nat.zero_le _, by omega⟩,
    show blockAvoidance A 0 (b - a) =
        (⋂ i ∈ (∅ : Finset ℕ), A i) ∩ (⋂ j ∈ Finset.Ico 0 (b - a), (A j)ᶜ) by
      simp [blockAvoidance_def],
    measure_inter_compl_eq_of_stationary hA hstat ∅ (Finset.Ico 0 (b - a)) a]

private lemma one_sub_mul_le_measureReal_blockAvoidance {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} (hAm : ∀ n, MeasurableSet (A n))
    (hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i)) (n : ℕ) :
    1 - (n : ℝ) * P.real (A 0) ≤ P.real (blockAvoidance A 0 n) := by
  have hsum : ∑ i ∈ Finset.Ico 0 n, P.real (A i) = (n : ℝ) * P.real (A 0) := by
    rw [Finset.sum_congr rfl fun i _ ↦ by
        simpa [Measure.real] using congrArg ENNReal.toReal (hstat {0} i),
      Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]; rfl
  have hsdiff := measureReal_sdiff (μ := P) (subset_univ (blockAvoidance A 0 n)ᶜ)
    (measurableSet_blockAvoidance hAm 0 n).compl
  rw [show univ \ (blockAvoidance A 0 n)ᶜ = blockAvoidance A 0 n by ext ω; simp, probReal_univ,
    show (blockAvoidance A 0 n)ᶜ = ⋃ i ∈ Finset.Ico 0 n, A i by simp [blockAvoidance_def]] at hsdiff
  linarith [measureReal_biUnion_finset_le (μ := P) (Finset.Ico 0 n) A]

private lemma measureReal_inter_blockAvoidance_le_add_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {E : Set Ω} {a k b : ℕ} :
    P.real (E ∩ blockAvoidance A a k) ≤
      P.real (E ∩ blockAvoidance A a b) + ∑ i ∈ Finset.Ico k b, P.real (E ∩ A i) := by
  have hcov : E ∩ blockAvoidance A a k ⊆
      (E ∩ blockAvoidance A a b) ∪ ⋃ i ∈ Finset.Ico k b, (E ∩ A i) := by
    intro ω ⟨hEω, hBkω⟩; by_cases hBbω : ω ∈ blockAvoidance A a b
    · exact Or.inl ⟨hEω, hBbω⟩
    · simp only [blockAvoidance_def, mem_iInter, Finset.mem_Ico, mem_compl_iff, not_forall]
        at hBkω hBbω
      obtain ⟨i, ⟨hia, hib⟩, hnotA⟩ := hBbω; have hAiω : ω ∈ A i := Classical.not_not.mp hnotA
      exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_Ico.mpr ⟨by
        by_contra hlt; exact hBkω i ⟨hia, by omega⟩ hAiω, hib⟩, hEω, hAiω⟩)
  linarith [measureReal_mono (μ := P) hcov (measure_ne_top P _),
    measureReal_union_le (μ := P) (E ∩ blockAvoidance A a b) (⋃ i ∈ Finset.Ico k b, (E ∩ A i)),
    measureReal_biUnion_finset_le (μ := P) (Finset.Ico k b) (fun i ↦ E ∩ A i)]

private lemma measureReal_inter_eq_mul_of_blockSigma {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α}
    (hX : iIndepFun X P) (hXm : ∀ n, Measurable (X n)) (r : ℕ) {E₁ E₂ : Set Ω}
    (hE₁ : MeasurableSet[blockSigma X (Set.Ico 0 r)] E₁)
    (hE₂ : MeasurableSet[blockSigma X (Set.Ici r)] E₂) :
    P.real (E₁ ∩ E₂) = P.real E₁ * P.real E₂ := by
  have hmul : P (E₁ ∩ E₂) = P E₁ * P E₂ := by
    simpa using (indep_blockSigma_of_disjoint hX hXm (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [mem_Ico, mem_Ici] at hx₁ hx₂; omega)) E₁ E₂ hE₁ hE₂
  simp only [Measure.real, hmul, ENNReal.toReal_mul]

private lemma measureReal_blockAvoidance_step_diff_le {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    (hX : iIndepFun X P) (hXm : ∀ n, Measurable (X n)) {m : ℕ} (hm : 1 ≤ m)
    {A : ℕ → Set Ω} (hAm : ∀ n, MeasurableSet (A n))
    (hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i))
    (hA : ∀ n, MeasurableSet[blockSigma X (Set.Ico n (n + m))] (A n)) (t N : ℕ) :
    P.real (blockAvoidance A (t + 1) N) - P.real (blockAvoidance A t N) ≤
      P.real (A 0) * P.real (blockAvoidance A (t + m) N) := by
  let B := blockAvoidance A; change P.real (B (t + 1) N) - P.real (B t N) ≤ _
  rcases le_or_gt N t with hNt | htN
  · simp only [B, blockAvoidance_of_le A hNt, blockAvoidance_of_le A (by omega : N ≤ t + 1),
      sub_self]; positivity
  · have hind := measureReal_inter_eq_mul_of_blockSigma hX hXm (t + m)
      (measurableSet_blockSigma_Ico_zero le_rfl (hA t))
      (measurableSet_blockAvoidance_Ici hA (t + m) N le_rfl)
    have hmeq : P.real (B t N) = P.real (B (t + 1) N) - P.real (B (t + 1) N ∩ A t) := by
      rw [show B t N = B (t + 1) N \ (B (t + 1) N ∩ A t) by
          dsimp [B]; rw [blockAvoidance_succ_left A htN]; ext ω; simp [and_comm],
        measureReal_sdiff (μ := P) inter_subset_left
          ((measurableSet_blockAvoidance hAm (t + 1) N).inter (hAm t))]
    have hm1 : P.real (B (t + 1) N ∩ A t) ≤ P.real (A 0) * P.real (B (t + m) N) := by
      rw [← show P.real (A t) = P.real (A 0) by
        simpa [Measure.real] using congrArg ENNReal.toReal (hstat {0} t), ← hind]
      exact measureReal_mono (μ := P) fun ω ⟨hB, hAt⟩ ↦
        ⟨hAt, blockAvoidance_subset_of_le A (by omega) le_rfl hB⟩
    linarith

private lemma measureReal_blockAvoidance_pos_and_shift {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    (hX : iIndepFun X P) (hXm : ∀ n, Measurable (X n)) {m : ℕ} (hm : 1 ≤ m)
    {A : ℕ → Set Ω} (hAm : ∀ n, MeasurableSet (A n))
    (hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i))
    (hA : ∀ n, MeasurableSet[blockSigma X (Set.Ico n (n + m))] (A n))
    {ε : ℝ} (hε_lt : ε < 1 / 42) (hmp_lt : (m : ℝ) * P.real (A 0) < ε) :
    (∀ a b : ℕ, 0 < P.real (blockAvoidance A a b)) ∧
      (∀ N : ℕ, (1 - 3 * ε) * P.real (blockAvoidance A (2 * m) N) ≤
        P.real (blockAvoidance A 1 N)) := by
  let B := blockAvoidance A; let p := P.real (A 0)
  have hp0 : 0 ≤ p := measureReal_nonneg; have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp_lt_ε : p < ε := by nlinarith
  have h1_2p : 0 < 1 - 2 * p := by linarith
  have hbern : ∀ d : ℕ, 1 - 2 * (d : ℝ) * p ≤ (1 - 2 * p) ^ d := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have := mul_le_mul_of_nonneg_right ih h1_2p.le
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      push_cast; rw [pow_succ]; nlinarith [sq_nonneg p]
  have htel : ∀ a d u N : ℕ, (∀ i < d, a + i + m ≤ u) →
      P.real (B (a + d) N) - P.real (B a N) ≤ (d : ℝ) * (p * P.real (B u N)) := fun a d u N hu ↦ by
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [← Nat.add_assoc]; push_cast
      nlinarith [measureReal_blockAvoidance_step_diff_le hX hXm hm hAm hstat hA (a + d) N,
        measureReal_mono (μ := P)
          (blockAvoidance_subset_of_le A (hu d (Nat.lt_succ_self d)) (le_rfl (a := N))),
        ihd fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)]
  have hmain : ∀ N : ℕ, 0 < P.real (B 0 N) ∧ (1 - 2 * p) * P.real (B 1 N) ≤ P.real (B 0 N) ∧
      (1 - 3 * ε) * P.real (B (2 * m) N) ≤ P.real (B 1 N) := fun N ↦ by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simp only [B, blockAvoidance_of_le A (Nat.zero_le _), probReal_univ]
        exact ⟨zero_lt_one, by nlinarith, by nlinarith⟩
      · have hB1_pos : 0 < P.real (B 1 N) := by
          dsimp [B]; rw [measureReal_blockAvoidance_eq hAm hstat (by omega : 1 ≤ N)]
          exact (ih (N - 1) (by omega)).1
        have hstep_ih : ∀ t M : ℕ, 0 < t → M ≤ N → t < M →
            (1 - 2 * p) * P.real (B (t + 1) M) ≤ P.real (B t M) := fun t M ht0 hMN htM ↦ by
          have h3 := (ih (M - t) (by omega)).2.1
          rw [measureReal_blockAvoidance_eq hAm hstat (by omega : 1 ≤ M - t)] at h3
          dsimp [B]; rw [measureReal_blockAvoidance_eq hAm hstat (by omega : t ≤ M),
            measureReal_blockAvoidance_eq hAm hstat (by omega : t + 1 ≤ M),
            show M - (t + 1) = (M - t) - 1 by omega]; exact h3
        have hpow_ih : ∀ a d M : ℕ, 0 < a → M ≤ N →
            (1 - 2 * p) ^ d * P.real (B (a + d) M) ≤ P.real (B a M) := fun a d M ha0 hMN ↦ by
          induction d with
          | zero => simp
          | succ d ihd =>
            rcases le_or_gt M (a + d) with hMad | hadM
            · simp only [B, blockAvoidance_of_le A (by omega : M ≤ a + (d + 1)),
                blockAvoidance_of_le A hMad, probReal_univ, mul_one] at ihd ⊢
              exact (pow_le_pow_of_le_one h1_2p.le (by linarith) (Nat.le_succ d)).trans ihd
            · calc (1 - 2 * p) ^ (d + 1) * P.real (B (a + (d + 1)) M)
                  = (1 - 2 * p) ^ d * ((1 - 2 * p) * P.real (B (a + d + 1) M)) := by
                    rw [← Nat.add_assoc]; ring
                _ ≤ P.real (B a M) := (mul_le_mul_of_nonneg_left
                    (hstep_ih (a + d) M (by omega) hMN hadM) (pow_nonneg h1_2p.le d)).trans ihd
        have hB3m_le : (1 - 2 * ε) * P.real (B (3 * m) N) ≤ P.real (B (2 * m) N) := by
          have hb := hbern m; have hp := hpow_ih (2 * m) m N (by omega) le_rfl
          rw [show 2 * m + m = 3 * m by omega] at hp
          nlinarith [measureReal_nonneg (μ := P) (s := B (3 * m) N)]
        have hsum1 := htel 1 m (2 * m) N (fun i hi ↦ by omega)
        have hsum2 := htel (m + 1) (m - 1) (3 * m) N (fun i hi ↦ by omega)
        rw [show 1 + m = m + 1 by omega] at hsum1
        rw [show m + 1 + (m - 1) = 2 * m by omega] at hsum2
        have hshift : (1 - 3 * ε) * P.real (B (2 * m) N) ≤ P.real (B 1 N) := by
          have hB3m_nn : 0 ≤ P.real (B (3 * m) N) := measureReal_nonneg
          have hp3 : p * P.real (B (3 * m) N) ≤ 2 * (p * P.real (B (2 * m) N)) := by
            have : P.real (B (3 * m) N) ≤ 2 * P.real (B (2 * m) N) := by nlinarith
            nlinarith
          have := mul_le_mul (by exact_mod_cast Nat.sub_le m 1 : ((m - 1 : ℕ) : ℝ) ≤ m)
            hp3 (by positivity) (by positivity)
          nlinarith [measureReal_nonneg (μ := P) (s := B (2 * m) N)]
        have hstep0 := measureReal_blockAvoidance_step_diff_le hX hXm hm hAm hstat hA 0 N
        simp only [zero_add] at hstep0
        have hpm := mul_le_mul_of_nonneg_left (measureReal_mono (μ := P)
          (blockAvoidance_subset_of_le A (a := m) (a' := 2 * m) (b := N) (b' := N)
            (by omega) le_rfl)) hp0
        have hp2m := mul_le_mul_of_nonneg_left
          (by nlinarith : P.real (B (2 * m) N) ≤ 2 * P.real (B 1 N)) hp0
        exact ⟨lt_of_lt_of_le (mul_pos h1_2p hB1_pos) (by linarith), by linarith, hshift⟩
  refine ⟨fun a b ↦ ?_, fun N ↦ (hmain N).2.2⟩
  rcases le_or_gt b a with hba | hab
  · rw [blockAvoidance_of_le A hba, probReal_univ]; exact zero_lt_one
  · rw [measureReal_blockAvoidance_eq hAm hstat hab.le]; exact (hmain (b - a)).1

end StationarityAndBlocks

section MainTheorems

variable {Ω : Type u} {α : Type v} [MeasurableSpace Ω] [MeasurableSpace α]
  {P : Measure Ω} [IsProbabilityMeasure P]

private lemma param_bounds {m : ℕ} {A : ℕ → Set Ω} {ε : ℝ}
    (hm : 1 ≤ m) (hε_lt : ε < 1 / 42) (hA0 : P (A 0) ≠ 0) (hSIII : P.real (A 0) < ε / (m : ℝ)) :
    0 < P.real (A 0) ∧ (m : ℝ) * P.real (A 0) < ε ∧ P.real (A 0) < ε ∧ P.real (A 0) < 1 := by
  have hp_pos : 0 < P.real (A 0) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨pos_iff_ne_zero.mpr hA0, measure_lt_top P _⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmp_lt : (m : ℝ) * P.real (A 0) < ε := by
    rwa [lt_div_iff₀ (by exact_mod_cast (by omega : 0 < m)), mul_comm] at hSIII
  exact ⟨hp_pos, hmp_lt, by nlinarith, by nlinarith⟩

private lemma div_lt_of_scaled_le {a b c d r : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h1 : c * a ≤ b * d) (h2 : b < c * r) : a / d < r := by
  rw [div_lt_iff₀ hd]; have := mul_lt_mul_of_pos_right h2 hd
  exact lt_of_mul_lt_mul_left (by linarith [show (c * r) * d = c * (r * d) by ring]) hc.le

private lemma lt_div_of_scaled_le {a b c d r : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h1 : b * d ≤ c * a) (h2 : c * r < b) : r < a / d := by
  rw [lt_div_iff₀ hd]; have := mul_lt_mul_of_pos_right h2 hd
  exact lt_of_mul_lt_mul_left (by linarith [show (c * r) * d = c * (r * d) by ring]) hc.le

/-- **Csáki–Földes–Komlós Conditional Avoidance Bound**: for a stationary, block-measurable
sequence of rare events over an independent sequence of random variables, the conditional
probability `P(A_0 \mid \bigcap_{i=1}^{N-1} A_i^c)` stays within `7\varepsilon P(A_0)` of
`\alpha_0 P(A_0)` uniformly for all `k \le N`. -/
theorem csakiFoldesKomlos_cond_bound
    {X : ℕ → Ω → α} {m k : ℕ} {A : ℕ → Set Ω} {α₀ ε : ℝ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hX : iIndepFun X P) (hXm : ∀ n, Measurable (X n))
    (hA_meas : ∀ n, MeasurableSet[blockSigma X (Set.Ico n (n + m))] (A n))
    (hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i))
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1 / 42)
    (hA0 : P (A 0) ≠ 0)
    (hSI : |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 k, (A i)ᶜ) / P.real (A 0) - α₀| < ε)
    (hSII : ∑ i ∈ Finset.Ico k (2 * m), P.real (A 0 ∩ A i) / P.real (A 0) < ε)
    (hSIII : P.real (A 0) < ε / (m : ℝ)) {N : ℕ} (hkN : k ≤ N) :
    0 < P.real (⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ) ∧
      |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ) /
          (P.real (A 0) * P.real (⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ)) - α₀| < 7 * ε := by
  let B := blockAvoidance A; let p := P.real (A 0)
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ blockSigma_le _ (fun i _ ↦ hXm i) _ (hA_meas n)
  obtain ⟨hp_pos, hmp_lt, _, _⟩ := param_bounds hm hε_lt hA0 hSIII
  obtain ⟨hpos_all, hshift_all⟩ :=
    measureReal_blockAvoidance_pos_and_shift hX hXm hm hAm hstat hA_meas hε_lt hmp_lt
  refine ⟨hpos_all 1 N, ?_⟩
  have hden_pos : 0 < p * P.real (B 1 N) := mul_pos hp_pos (hpos_all 1 N)
  have hSI_bounds : (α₀ - ε) * p < P.real (A 0 ∩ B 1 k) ∧ P.real (A 0 ∩ B 1 k) < (α₀ + ε) * p := by
    rw [← blockAvoidance_def, abs_lt, sub_lt_iff_lt_add, lt_sub_iff_add_lt] at hSI
    exact ⟨by have := (lt_div_iff₀ hp_pos).mp hSI.1; dsimp [B, p]; linarith,
      by have := (div_lt_iff₀ hp_pos).mp hSI.2; dsimp [B, p]; linarith⟩
  have hSII_sum : ∑ i ∈ Finset.Ico k (2 * m), P.real (A 0 ∩ A i) < ε * p := by
    have h1 : (∑ i ∈ Finset.Ico k (2 * m), P.real (A 0 ∩ A i)) * p⁻¹ < ε := by
      rw [Finset.sum_mul]; simpa [div_eq_mul_inv] using hSII
    rwa [← div_eq_mul_inv, div_lt_iff₀ hp_pos] at h1
  rw [← blockAvoidance_def, abs_lt, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
  rcases le_or_gt N m with hNm | hmN
  · have hB_ge : 1 - ε < P.real (B 1 N) := by
      dsimp [B]; rw [measureReal_blockAvoidance_eq hAm hstat (by omega : 1 ≤ N)]
      have hcast : ((N - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : N - 1 ≤ m)
      nlinarith [one_sub_mul_le_measureReal_blockAvoidance hAm hstat (N - 1)]
    have hupper := div_lt_of_scaled_le (a := P.real (A 0 ∩ B 1 N)) hden_pos
      (by linarith : 0 < 1 - ε) (b := α₀ + ε) (r := 7 * ε + α₀)
      (by have := (measureReal_mono (μ := P)
            (inter_subset_inter_right (A 0) (blockAvoidance_subset_of_le A le_rfl hkN))).trans
            hSI_bounds.2.le
          have := mul_le_mul_of_nonneg_left hB_ge.le (by positivity : 0 ≤ (α₀ + ε) * p)
          nlinarith [show ((α₀ + ε) * p) * P.real (B 1 N) =
            (α₀ + ε) * (p * P.real (B 1 N)) by ring]) (by nlinarith)
    have hlower_num : (α₀ - 2 * ε) * p ≤ P.real (A 0 ∩ B 1 N) := by
      have hsub : ∑ i ∈ Finset.Ico k N, P.real (A 0 ∩ A i) ≤
          ∑ i ∈ Finset.Ico k (2 * m), P.real (A 0 ∩ A i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega : N ≤ 2 * m))
          (fun _ _ _ ↦ measureReal_nonneg (μ := P))
      linarith [measureReal_inter_blockAvoidance_le_add_sum (P := P) (A := A) (E := A 0)
        (a := 1) (k := k) (b := N), hSI_bounds.1, hSII_sum]
    refine ⟨(lt_div_iff₀ hden_pos).mpr ?_, hupper⟩; dsimp [B, p] at *
    rcases lt_or_ge (α₀ - 7 * ε) 0 with hneg | hpos
    · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (by linarith) hden_pos) measureReal_nonneg
    · have h1 : (-(7 * ε) + α₀) * (P.real (A 0) * P.real (blockAvoidance A 1 N)) ≤
          (α₀ - 7 * ε) * P.real (A 0) := by
        rw [show (-(7 * ε) + α₀) * (P.real (A 0) * P.real (blockAvoidance A 1 N)) =
          ((α₀ - 7 * ε) * P.real (A 0)) * P.real (blockAvoidance A 1 N) by ring]
        have hle : P.real (blockAvoidance A 1 N) ≤ 1 :=
          (measureReal_mono (μ := P) (subset_univ (blockAvoidance A 1 N))).trans_eq probReal_univ
        simpa using mul_le_mul_of_nonneg_left hle (by positivity)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le
        (mul_lt_mul_of_pos_right (by linarith : α₀ - 7 * ε < α₀ - 2 * ε) hp_pos) hlower_num)
  · have h3ε : 0 < 1 - 3 * ε := by linarith
    have hB2m_le : (1 - 3 * ε) * P.real (B (2 * m) N) ≤ P.real (B 1 N) := hshift_all N
    have hA0_2m := measurableSet_blockSigma_Ico_zero (by omega : 0 + m ≤ 2 * m) (hA_meas 0)
    have hB1k_2m := measurableSet_blockAvoidance_Ico_zero hA_meas 1 k (by omega : k + m ≤ 2 * m)
    have hB2m_Ici := measurableSet_blockAvoidance_Ici hA_meas (2 * m) N le_rfl
    have hupper := div_lt_of_scaled_le (a := P.real (A 0 ∩ B 1 N)) hden_pos h3ε
      (b := α₀ + ε) (r := 7 * ε + α₀)
      (by have hm1 : P.real (A 0 ∩ B 1 N) ≤ P.real (A 0 ∩ B 1 k) * P.real (B (2 * m) N) := by
            rw [← measureReal_inter_eq_mul_of_blockSigma hX hXm (2 * m)
              (hA0_2m.inter hB1k_2m) hB2m_Ici]
            exact measureReal_mono (μ := P) fun ω ⟨h0, h1⟩ ↦
              ⟨⟨h0, blockAvoidance_subset_of_le A le_rfl (by omega : k ≤ N) h1⟩,
                blockAvoidance_subset_of_le A (by omega : 1 ≤ 2 * m) le_rfl h1⟩
          have hm2 := mul_le_mul hSI_bounds.2.le hB2m_le
            (mul_nonneg h3ε.le measureReal_nonneg) (by positivity)
          nlinarith [show ((α₀ + ε) * p) * P.real (B 1 N) =
            (α₀ + ε) * (p * P.real (B 1 N)) by ring]) (by nlinarith)
    have hind_A0_Bm1 := measureReal_inter_eq_mul_of_blockSigma hX hXm m
      (by convert hA_meas 0 using 2; simp)
      (measurableSet_blockAvoidance_Ici hA_meas (m + 1) N (by omega))
    have hrest_eq := measureReal_sdiff (μ := P) (inter_subset_left (s := A 0) (t := B 1 k))
      ((hAm 0).inter (measurableSet_blockAvoidance hAm 1 k))
    have hrest_Bm1_le : (1 - 3 * ε) * P.real ((A 0 \ (A 0 ∩ B 1 k)) ∩ B (2 * m) N) ≤
        ((1 - α₀ + ε) * p) * P.real (B 1 N) := by
      rw [measureReal_inter_eq_mul_of_blockSigma hX hXm (2 * m)
        (hA0_2m.diff (hA0_2m.inter hB1k_2m)) hB2m_Ici]
      nlinarith [mul_le_mul (by linarith [hSI_bounds.1] :
        P.real (A 0 \ (A 0 ∩ B 1 k)) ≤ (1 - α₀ + ε) * p)
        hB2m_le (mul_nonneg h3ε.le measureReal_nonneg) (by positivity)]
    have htail_le : (1 - 3 * ε) *
        ∑ i ∈ Finset.Ico k (m + 1), P.real ((A 0 ∩ A i) ∩ B (2 * m) N) ≤
        (ε * p) * P.real (B 1 N) := by
      have hsum_eq : ∑ i ∈ Finset.Ico k (m + 1), P.real ((A 0 ∩ A i) ∩ B (2 * m) N) =
          (∑ i ∈ Finset.Ico k (m + 1), P.real (A 0 ∩ A i)) * P.real (B (2 * m) N) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
        exact measureReal_inter_eq_mul_of_blockSigma hX hXm (2 * m)
          (hA0_2m.inter (measurableSet_blockSigma_Ico_zero (by omega) (hA_meas i))) hB2m_Ici
      have hsum_le : ∑ i ∈ Finset.Ico k (m + 1), P.real (A 0 ∩ A i) ≤ ε * p :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          fun _ _ _ ↦ measureReal_nonneg).trans hSII_sum.le
      have hmul2 := mul_le_mul hsum_le hB2m_le
        (mul_nonneg h3ε.le measureReal_nonneg) (mul_nonneg hε_pos.le hp_pos.le)
      rw [hsum_eq]; linarith [show (1 - 3 * ε) *
        ((∑ i ∈ Finset.Ico k (m + 1), P.real (A 0 ∩ A i)) * P.real (B (2 * m) N)) =
        (∑ i ∈ Finset.Ico k (m + 1), P.real (A 0 ∩ A i)) *
          ((1 - 3 * ε) * P.real (B (2 * m) N)) by ring]
    have hcov2_le : P.real (A 0 ∩ B (m + 1) N) ≤ P.real (A 0 ∩ B 1 N) +
        (P.real ((A 0 \ (A 0 ∩ B 1 k)) ∩ B (2 * m) N) +
          ∑ i ∈ Finset.Ico k (m + 1), P.real ((A 0 ∩ A i) ∩ B (2 * m) N)) := by
      have hsub1 : A 0 ∩ B (m + 1) N ⊆
          (A 0 ∩ B 1 k) ∩ B (m + 1) N ∪ (A 0 \ (A 0 ∩ B 1 k)) ∩ B (2 * m) N := by
        intro ω ⟨h0, hm1⟩
        by_cases hk1 : ω ∈ B 1 k
        · exact Or.inl ⟨⟨h0, hk1⟩, hm1⟩
        · exact Or.inr ⟨⟨h0, fun h ↦ hk1 h.2⟩,
            blockAvoidance_subset_of_le A (by omega : m + 1 ≤ 2 * m) le_rfl hm1⟩
      have hsub2 : ((A 0 ∩ B 1 k) ∩ B (m + 1) N) ∩ B 1 (m + 1) ⊆ A 0 ∩ B 1 N := by
        intro ω ⟨⟨⟨h0, _⟩, hm1⟩, h1m⟩
        dsimp only [B, blockAvoidance_def] at hm1 h1m ⊢
        rw [Set.mem_iInter₂] at hm1 h1m
        rw [Set.mem_inter_iff, Set.mem_iInter₂]
        refine ⟨h0, fun i hi ↦ ?_⟩
        rcases Nat.lt_or_ge i (m + 1) with hlt | hge
        · exact h1m i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, hlt⟩)
        · exact hm1 i (Finset.mem_Ico.mpr ⟨hge, (Finset.mem_Ico.mp hi).2⟩)
      have hstep := measureReal_inter_blockAvoidance_le_add_sum (P := P) (A := A)
        (E := (A 0 ∩ B 1 k) ∩ B (m + 1) N) (a := 1) (k := k) (b := m + 1)
      have hidem : ((A 0 ∩ B 1 k) ∩ B (m + 1) N) ∩ blockAvoidance A 1 k =
          (A 0 ∩ B 1 k) ∩ B (m + 1) N := by ext ω; simp [B]; tauto
      rw [hidem] at hstep
      have hsum_rw : ∑ i ∈ Finset.Ico k (m + 1), P.real (((A 0 ∩ B 1 k) ∩ B (m + 1) N) ∩ A i) ≤
          ∑ i ∈ Finset.Ico k (m + 1), P.real ((A 0 ∩ A i) ∩ B (2 * m) N) :=
        Finset.sum_le_sum fun i _ ↦ measureReal_mono (μ := P) fun ω ⟨⟨⟨h0, _⟩, hm1⟩, hi⟩ ↦
          ⟨⟨h0, hi⟩, blockAvoidance_subset_of_le A (by omega : m + 1 ≤ 2 * m) le_rfl hm1⟩
      linarith [measureReal_mono (μ := P) hsub1 (measure_ne_top P _),
        measureReal_union_le (μ := P) ((A 0 ∩ B 1 k) ∩ B (m + 1) N)
          ((A 0 \ (A 0 ∩ B 1 k)) ∩ B (2 * m) N),
        measureReal_mono (μ := P) hsub2 (measure_ne_top P _)]
    have h2 := mul_le_mul_of_nonneg_left hcov2_le h3ε.le
    have h1 : (1 - 3 * ε) * (p * P.real (B 1 N)) ≤ (1 - 3 * ε) * P.real (A 0 ∩ B (m + 1) N) := by
      rw [hind_A0_Bm1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (measureReal_mono (μ := P) (blockAvoidance_subset_of_le A (by omega : 1 ≤ m + 1) le_rfl))
        hp_pos.le) h3ε.le
    have hscaled_lo : (α₀ - 5 * ε) * (p * P.real (B 1 N)) ≤ (1 - 3 * ε) * P.real (A 0 ∩ B 1 N) := by
      linarith [show (1 - 3 * ε) * (p * P.real (B 1 N)) - ((1 - α₀ + ε) * p) * P.real (B 1 N) -
        (ε * p) * P.real (B 1 N) = (α₀ - 5 * ε) * (p * P.real (B 1 N)) by ring]
    refine ⟨lt_div_of_scaled_le (a := P.real (A 0 ∩ B 1 N)) hden_pos h3ε (b := α₀ - 5 * ε)
      (r := -(7 * ε) + α₀) hscaled_lo ?_, hupper⟩
    linarith [mul_pos hε_pos (by linarith : 0 < 3 * α₀ + 2 - 21 * ε),
      show (α₀ - 5 * ε) - (1 - 3 * ε) * (-(7 * ε) + α₀) = ε * (3 * α₀ + 2 - 21 * ε) by ring]

private lemma exp_neg_lt_one_sub_of_quad {y x : ℝ} (hy : 0 < y) (hx : 0 < 1 - x)
    (hquad : 1 ≤ (1 - x) * (1 + y)) : Real.exp (-y) < 1 - x := by
  have hmul : Real.exp (-y) * Real.exp y < (1 - x) * Real.exp y := by
    calc Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ (1 - x) * (1 + y) := hquad
      _ < (1 - x) * Real.exp y :=
          mul_lt_mul_of_pos_left (by linarith [Real.add_one_lt_exp hy.ne']) hx
  exact lt_of_mul_lt_mul_right hmul (Real.exp_pos y).le

/-- **Csáki–Földes–Komlós Exponential Avoidance Bound**: for all `1 < N`, the probability of
avoiding `A_0, \dots, A_{N-1}` is sandwiched between two exponential functions of `N P(A_0)` with
asymptotic rate `\alpha_0 \pm 10\varepsilon` and boundary slack `2 m P(A_0)`. -/
theorem csakiFoldesKomlos_avoidance_bound
    {X : ℕ → Ω → α} {m k : ℕ} {A : ℕ → Set Ω} {α₀ ε : ℝ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hX : iIndepFun X P) (hXm : ∀ n, Measurable (X n))
    (hA_meas : ∀ n, MeasurableSet[blockSigma X (Set.Ico n (n + m))] (A n))
    (hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i))
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1 / 42)
    (hA0 : P (A 0) ≠ 0)
    (hSI : |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 k, (A i)ᶜ) / P.real (A 0) - α₀| < ε)
    (hSII : ∑ i ∈ Finset.Ico k (2 * m), P.real (A 0 ∩ A i) / P.real (A 0) < ε)
    (hSIII : P.real (A 0) < ε / (m : ℝ)) {N : ℕ} (hN : 1 < N) :
    Real.exp (-((α₀ + 10 * ε) * (N : ℝ) * P.real (A 0)) - 2 * (m : ℝ) * P.real (A 0)) <
        P.real (⋂ i ∈ Finset.Ico 0 N, (A i)ᶜ) ∧
      P.real (⋂ i ∈ Finset.Ico 0 N, (A i)ᶜ) <
        Real.exp (-((α₀ - 10 * ε) * (N : ℝ) * P.real (A 0)) + 2 * (m : ℝ) * P.real (A 0)) := by
  have _ := hN; let B := blockAvoidance A; let p := P.real (A 0)
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ blockSigma_le _ (fun i _ ↦ hXm i) _ (hA_meas n)
  obtain ⟨hp_pos, hmp_lt, hp_lt_ε, _⟩ := param_bounds hm hε_lt hA0 hSIII
  have hmp_pos : 0 < (m : ℝ) * p := mul_pos (by exact_mod_cast (by omega : 0 < m)) hp_pos
  have hsmall : ∀ n : ℕ, n ≤ m →
      Real.exp (-((α₀ + 10 * ε) * (n : ℝ) * p) - 2 * (m : ℝ) * p) < P.real (B 0 n) ∧
        P.real (B 0 n) < Real.exp (-((α₀ - 10 * ε) * (n : ℝ) * p) + 2 * (m : ℝ) * p) := by
    intro n hnm; have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    refine ⟨?_, ?_⟩
    · have hB_ge := one_sub_mul_le_measureReal_blockAvoidance hAm hstat n
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [B, blockAvoidance_of_le A le_rfl, probReal_univ, Real.exp_lt_one_iff,
          Nat.cast_zero, mul_zero, zero_mul, neg_zero, zero_sub]; linarith
      · have hnp_pos : 0 < (n : ℝ) * p := mul_pos (by exact_mod_cast hn_pos) hp_pos
        have hnp_half : (n : ℝ) * p < 1 / 2 := by nlinarith
        have hexp1 := exp_neg_lt_one_sub_of_quad (y := 2 * ((n : ℝ) * p)) (x := (n : ℝ) * p)
          (by positivity) (by linarith) (by nlinarith)
        have hexp2 : Real.exp (-((α₀ + 10 * ε) * (n : ℝ) * p) - 2 * (m : ℝ) * p) ≤
            Real.exp (-(2 * ((n : ℝ) * p))) := by rw [Real.exp_le_exp]; nlinarith
        linarith
    · have hprod : (α₀ - 10 * ε) * (n : ℝ) * p ≤ (m : ℝ) * p := by
        have := mul_le_mul (by linarith : α₀ - 10 * ε ≤ 1)
          (mul_le_mul_of_nonneg_right hn_le_m hp_pos.le) (by positivity) zero_le_one; linarith
      linarith [(measureReal_mono (μ := P) (subset_univ (B 0 n))).trans_eq probReal_univ,
        (Real.one_lt_exp_iff (x := -((α₀ - 10 * ε) * (n : ℝ) * p) + 2 * (m : ℝ) * p)).mpr
          (by linarith)]
  rw [← blockAvoidance_def]; rcases le_or_gt N k with hNk | hkN
  · exact hsmall N (hNk.trans hkm)
  · have hind_step : ∀ M : ℕ, k ≤ M →
        Real.exp (-((α₀ + 10 * ε) * (M : ℝ) * p) - 2 * (m : ℝ) * p) < P.real (B 0 M) ∧
          P.real (B 0 M) < Real.exp (-((α₀ - 10 * ε) * (M : ℝ) * p) + 2 * (m : ℝ) * p) := by
      intro M hMk; induction M, hMk using Nat.le_induction with
      | base => exact hsmall k hkm
      | succ M hMk ih =>
        obtain ⟨hB1_pos, habs⟩ := csakiFoldesKomlos_cond_bound hm hk hkm hX hXm hA_meas hstat
          hα₀_pos hα₀_le hε_pos hε_lt hA0 hSI hSII hSIII (Nat.le_succ_of_le hMk)
        rw [← blockAvoidance_def, abs_lt, sub_lt_iff_lt_add, lt_sub_iff_add_lt] at habs
        have hden_pos : 0 < p * P.real (B 1 (M + 1)) := mul_pos hp_pos hB1_pos
        have hB1_eq : P.real (B 1 (M + 1)) = P.real (B 0 M) := by
          dsimp [B]
          rw [measureReal_blockAvoidance_eq hAm hstat (by omega : 1 ≤ M + 1), Nat.add_sub_cancel]
        have hBM_pos : 0 < P.real (B 0 M) := hB1_eq ▸ hB1_pos
        have hdiff_eq : P.real (B 0 (M + 1)) = P.real (B 0 M) - P.real (A 0 ∩ B 1 (M + 1)) := by
          rw [show B 0 (M + 1) = B 1 (M + 1) \ (A 0 ∩ B 1 (M + 1)) by
              dsimp [B]; rw [blockAvoidance_succ_left A (Nat.zero_lt_succ M)]
              ext ω; simp [and_comm],
            measureReal_sdiff (μ := P) inter_subset_right
              ((hAm 0).inter (measurableSet_blockAvoidance hAm 1 (M + 1))), hB1_eq]
        have hratio_lo : ((α₀ - 7 * ε) * p) * P.real (B 0 M) < P.real (A 0 ∩ B 1 (M + 1)) := by
          have := (lt_div_iff₀ hden_pos).mp habs.1; rw [← hB1_eq]; linarith
        have hratio_hi : P.real (A 0 ∩ B 1 (M + 1)) < ((α₀ + 7 * ε) * p) * P.real (B 0 M) := by
          have := (div_lt_iff₀ hden_pos).mp habs.2; rw [← hB1_eq]; linarith
        set u : ℝ := (α₀ + 7 * ε) * p; have hu_half : u < 1 / 2 := by dsimp [u]; nlinarith
        have hquad_lt : u + 2 * u ^ 2 < (α₀ + 10 * ε) * p := by
          have h3 := mul_lt_mul'' (mul_self_lt_mul_self (by positivity)
            (by linarith : α₀ + 7 * ε < 7 / 6)) hp_lt_ε (by positivity) hp_pos.le
          have h2 : 2 * u ^ 2 < 3 * ε * p := by
            calc 2 * u ^ 2 = 2 * ((α₀ + 7 * ε) * (α₀ + 7 * ε) * p) * p := by dsimp [u]; ring
              _ < 2 * ((7 / 6) * (7 / 6) * ε) * p :=
                  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3 zero_lt_two) hp_pos
              _ < 3 * ε * p := by nlinarith
          dsimp [u] at *; linarith
        have hexp_step_lo : Real.exp (-((α₀ + 10 * ε) * p)) < 1 - u :=
          lt_trans (Real.exp_lt_exp.mpr (by linarith)) (exp_neg_lt_one_sub_of_quad
            (y := u + 2 * u ^ 2) (x := u) (by dsimp [u]; positivity) (by linarith)
            (by nlinarith [sq_nonneg u]))
        have h1_sub_le : 1 - (α₀ - 7 * ε) * p ≤ Real.exp (-((α₀ - 10 * ε) * p)) :=
          (by linarith [Real.add_one_le_exp (-((α₀ - 7 * ε) * p))] :
            1 - (α₀ - 7 * ε) * p ≤ Real.exp (-((α₀ - 7 * ε) * p))).trans
            (Real.exp_le_exp.mpr (by nlinarith))
        refine ⟨?_, ?_⟩
        · rw [show Real.exp (-((α₀ + 10 * ε) * ((M + 1 : ℕ) : ℝ) * p) - 2 * (m : ℝ) * p) =
              Real.exp (-((α₀ + 10 * ε) * p)) *
                Real.exp (-((α₀ + 10 * ε) * (M : ℝ) * p) - 2 * (m : ℝ) * p) by
            rw [← Real.exp_add]; congr 1; push_cast; ring]
          exact lt_trans (mul_lt_mul_of_pos_left ih.1 (Real.exp_pos _))
            (by linarith [mul_lt_mul_of_pos_right hexp_step_lo hBM_pos])
        · rw [show Real.exp (-((α₀ - 10 * ε) * ((M + 1 : ℕ) : ℝ) * p) + 2 * (m : ℝ) * p) =
              Real.exp (-((α₀ - 10 * ε) * p)) *
                Real.exp (-((α₀ - 10 * ε) * (M : ℝ) * p) + 2 * (m : ℝ) * p) by
            rw [← Real.exp_add]; congr 1; push_cast; ring]
          exact lt_trans (by linarith [mul_le_mul_of_nonneg_right h1_sub_le hBM_pos.le])
            (mul_lt_mul_of_pos_left ih.2 (Real.exp_pos _))
    exact hind_step N hkN.le

/-- **Csáki–Földes–Komlós Finite Stationary Block Lemma**: bundled conditional ratio bound and
two-sided exponential avoidance bound for all `k ≤ N` (in particular `1 < N`). -/
theorem csakiFoldesKomlos_finite
    {X : ℕ → Ω → α} {m k : ℕ} {A : ℕ → Set Ω} {α₀ ε : ℝ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hX : iIndepFun X P) (hXm : ∀ n, Measurable (X n))
    (hA_meas : ∀ n, MeasurableSet[blockSigma X (Set.Ico n (n + m))] (A n))
    (hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i))
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1 / 42)
    (hA0 : P (A 0) ≠ 0)
    (hSI : |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 k, (A i)ᶜ) / P.real (A 0) - α₀| < ε)
    (hSII : ∑ i ∈ Finset.Ico k (2 * m), P.real (A 0 ∩ A i) / P.real (A 0) < ε)
    (hSIII : P.real (A 0) < ε / (m : ℝ)) {N : ℕ} (hkN : k ≤ N) :
    (0 < P.real (⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ) ∧
      |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ) /
          (P.real (A 0) * P.real (⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ)) - α₀| < 7 * ε) ∧
    (Real.exp (-((α₀ + 10 * ε) * (N : ℝ) * P.real (A 0)) - 2 * (m : ℝ) * P.real (A 0)) <
        P.real (⋂ i ∈ Finset.Ico 0 N, (A i)ᶜ) ∧
      P.real (⋂ i ∈ Finset.Ico 0 N, (A i)ᶜ) <
        Real.exp (-((α₀ - 10 * ε) * (N : ℝ) * P.real (A 0)) + 2 * (m : ℝ) * P.real (A 0))) :=
  ⟨csakiFoldesKomlos_cond_bound hm hk hkm hX hXm hA_meas hstat
      hα₀_pos hα₀_le hε_pos hε_lt hA0 hSI hSII hSIII hkN,
   csakiFoldesKomlos_avoidance_bound hm hk hkm hX hXm hA_meas hstat
      hα₀_pos hα₀_le hε_pos hε_lt hA0 hSI hSII hSIII (by omega)⟩

/-- Ergonomic variant of `csakiFoldesKomlos_finite` accepting `0 < ε ∧ ε < min (α₀ / 10) (1 / 42)`,
which simultaneously enforces `ε < 1 / 42` and positivity of the upper decay rate `α₀ - 10 * ε`. -/
theorem csakiFoldesKomlos_finite_of_lt_min
    {X : ℕ → Ω → α} {m k : ℕ} {A : ℕ → Set Ω} {α₀ ε : ℝ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hX : iIndepFun X P) (hXm : ∀ n, Measurable (X n))
    (hA_meas : ∀ n, MeasurableSet[blockSigma X (Set.Ico n (n + m))] (A n))
    (hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i))
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hε : 0 < ε ∧ ε < min (α₀ / 10) (1 / 42))
    (hA0 : P (A 0) ≠ 0)
    (hSI : |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 k, (A i)ᶜ) / P.real (A 0) - α₀| < ε)
    (hSII : ∑ i ∈ Finset.Ico k (2 * m), P.real (A 0 ∩ A i) / P.real (A 0) < ε)
    (hSIII : P.real (A 0) < ε / (m : ℝ)) {N : ℕ} (hkN : k ≤ N) :
    (0 < P.real (⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ) ∧
      |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ) /
          (P.real (A 0) * P.real (⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ)) - α₀| < 7 * ε) ∧
    (Real.exp (-((α₀ + 10 * ε) * (N : ℝ) * P.real (A 0)) - 2 * (m : ℝ) * P.real (A 0)) <
        P.real (⋂ i ∈ Finset.Ico 0 N, (A i)ᶜ) ∧
      P.real (⋂ i ∈ Finset.Ico 0 N, (A i)ᶜ) <
        Real.exp (-((α₀ - 10 * ε) * (N : ℝ) * P.real (A 0)) + 2 * (m : ℝ) * P.real (A 0))) :=
  csakiFoldesKomlos_finite hm hk hkm hX hXm hA_meas hstat
    hα₀_pos hα₀_le hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _)) hA0 hSI hSII hSIII hkN

end MainTheorems

section BaseCaseAndSharpness

/-- **Independent Events Base Case**: for an independent sequence `X : ℕ → Ω → α` and a
measurable set `S : Set α` such that `A n := X n ⁻¹' S` has constant small probability
`p = P.real (A 0) < ε / 2` with `0 < ε < 1 / 42`, the Csáki–Földes–Komlós hypotheses hold with
`m = 2`, `k = 2`, and `α₀ = 1 - p`, yielding both the conditional avoidance bound and the
exponential avoidance sandwich for every `2 ≤ N`. -/
theorem csakiFoldesKomlos_iIndep_base
    {Ω : Type u} {α : Type v} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} (hX : iIndepFun X P) (hXm : ∀ n, Measurable (X n))
    {S : Set α} (hS : MeasurableSet S)
    (heq : ∀ n, P (X n ⁻¹' S) = P (X 0 ⁻¹' S)) (hA0 : P (X 0 ⁻¹' S) ≠ 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 42)
    (hp_lt : P.real (X 0 ⁻¹' S) < ε / 2) {N : ℕ} (hN : 2 ≤ N) :
    let A : ℕ → Set Ω := fun n ↦ X n ⁻¹' S
    (0 < P.real (⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ) ∧
      |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ) /
          (P.real (A 0) * P.real (⋂ i ∈ Finset.Ico 1 N, (A i)ᶜ)) -
        (1 - P.real (A 0))| < 7 * ε) ∧
    (Real.exp (-((1 - P.real (A 0) + 10 * ε) * (N : ℝ) * P.real (A 0)) -
        2 * (2 : ℝ) * P.real (A 0)) < P.real (⋂ i ∈ Finset.Ico 0 N, (A i)ᶜ) ∧
      P.real (⋂ i ∈ Finset.Ico 0 N, (A i)ᶜ) <
        Real.exp (-((1 - P.real (A 0) - 10 * ε) * (N : ℝ) * P.real (A 0)) +
          2 * (2 : ℝ) * P.real (A 0))) := by
  intro A; have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ (hXm n) hS
  have hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i) := fun s d ↦ by
    have hXd := hX.precomp (g := fun i ↦ i + d) (fun _ _ h ↦ Nat.add_right_cancel h)
    change P (⋂ i ∈ s, X (i + d) ⁻¹' S) = P (⋂ i ∈ s, X i ⁻¹' S)
    rw [hXd.measure_inter_preimage_eq_mul s (fun _ _ ↦ hS),
      hX.measure_inter_preimage_eq_mul s (fun _ _ ↦ hS)]
    exact Finset.prod_congr rfl fun i _ ↦ (heq (i + d)).trans (heq i).symm
  have hp_pos : 0 < P.real (A 0) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨pos_iff_ne_zero.mpr hA0, measure_lt_top P _⟩
  have hpair (i : ℕ) (hi : i ≠ 0) : P.real (A 0 ∩ A i) = P.real (A 0) * P.real (A 0) := by
    have hb := hX.measure_inter_preimage_eq_mul ({0, i} : Finset ℕ) (fun _ _ ↦ hS)
    rw [show (⋂ j ∈ ({0, i} : Finset ℕ), X j ⁻¹' S) = A 0 ∩ A i by ext ω; simp [A],
      Finset.prod_pair hi.symm] at hb
    rw [Measure.real, Measure.real, hb, ENNReal.toReal_mul]; congr 1
    exact congrArg ENNReal.toReal (heq i)
  have hSI : |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 2, (A i)ᶜ) / P.real (A 0) -
      (1 - P.real (A 0))| < ε := by
    rw [show (⋂ i ∈ Finset.Ico 1 2, (A i)ᶜ) = (A 1)ᶜ by simp,
      show A 0 ∩ (A 1)ᶜ = A 0 \ (A 0 ∩ A 1) by ext ω; simp,
      measureReal_sdiff (μ := P) inter_subset_left ((hAm 0).inter (hAm 1)),
      hpair 1 (by decide), show (P.real (A 0) - P.real (A 0) * P.real (A 0)) / P.real (A 0) =
        1 - P.real (A 0) by field_simp [hp_pos.ne'], sub_self, abs_zero]
    exact hε_pos
  have hSII : ∑ i ∈ Finset.Ico 2 (2 * 2), P.real (A 0 ∩ A i) / P.real (A 0) < ε := by
    rw [show Finset.Ico 2 (2 * 2) = {2, 3} by decide, Finset.sum_pair (by decide),
      hpair 2 (by decide), hpair 3 (by decide), mul_div_cancel_right₀ _ hp_pos.ne']; linarith
  exact csakiFoldesKomlos_finite (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) le_rfl hX hXm
    (fun n ↦ measurable_blockSigma_of_mem (by simp : n ∈ Set.Ico n (n + 2)) hS)
    hstat (by linarith) (by linarith) hε_pos hε_lt hA0 hSI hSII
    (by norm_num; exact hp_lt) hN

/-- **Sharpness Counterexample Without Block Independence**: on the uniform probability space
`Fin 100`, the rotating singleton events `A n = {ω : Fin 100 | ω.val % 100 = n % 100}` satisfy
stationarity of finite intersections as well as `(SI)`, `(SII)`, and `(SIII)` with `m = 2`,
`k = 2`, `α₀ = 1`, and `ε = 1 / 45 < 1 / 42`, yet `P.real (⋂ i ∈ Finset.Ico 0 100, (A i)ᶜ) = 0`,
refuting the exponential avoidance lower bound when block independence is omitted. -/
theorem csakiFoldesKomlos_counterexample_periodic :
    ∃ (P : Measure (Fin 100)) (_ : IsProbabilityMeasure P) (A : ℕ → Set (Fin 100)),
      (∀ n, MeasurableSet (A n)) ∧
      (∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i)) ∧
      P (A 0) ≠ 0 ∧
      |P.real (A 0 ∩ ⋂ i ∈ Finset.Ico 1 2, (A i)ᶜ) / P.real (A 0) - 1| < (1 / 45 : ℝ) ∧
      (∑ i ∈ Finset.Ico 2 (2 * 2), P.real (A 0 ∩ A i) / P.real (A 0)) < (1 / 45 : ℝ) ∧
      P.real (A 0) < (1 / 45 : ℝ) / (2 : ℝ) ∧
      P.real (⋂ i ∈ Finset.Ico 0 100, (A i)ᶜ) = 0 ∧
      ¬ (Real.exp (-((1 + 10 * (1 / 45 : ℝ)) * (100 : ℝ) * P.real (A 0)) -
          2 * (2 : ℝ) * P.real (A 0)) < P.real (⋂ i ∈ Finset.Ico 0 100, (A i)ᶜ)) := by
  let P : Measure (Fin 100) := (100 : ℝ≥0∞)⁻¹ • Measure.count
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let A : ℕ → Set (Fin 100) := fun n ↦ {ω | ω.val % 100 = n % 100}
  have hPA0 : P (A 0) = (100 : ℝ≥0∞)⁻¹ := by
    rw [show A 0 = {⟨0, by decide⟩} by
      ext ω; simp only [A, mem_ofPred_eq, mem_singleton_iff, Fin.ext_iff]
      exact ⟨fun h ↦ by omega, fun h ↦ by simp [h]⟩]; simp [P]
  have hPA0_real : P.real (A 0) = 1 / 100 := by simp [Measure.real, hPA0]
  have hstat : ∀ (s : Finset ℕ) (d : ℕ), P (⋂ i ∈ s, A (i + d)) = P (⋂ i ∈ s, A i) := fun s d ↦ by
    let σ : Fin 100 ≃ Fin 100 :=
      { toFun := fun ω ↦ ⟨(ω.val + (100 - d % 100)) % 100, Nat.mod_lt _ (by decide)⟩
        invFun := fun ω ↦ ⟨(ω.val + d) % 100, Nat.mod_lt _ (by decide)⟩
        left_inv := fun ω ↦ by ext; dsimp; omega
        right_inv := fun ω ↦ by ext; dsimp; omega }
    have hpre : (⋂ i ∈ s, A (i + d)) = σ ⁻¹' (⋂ i ∈ s, A i) := by
      ext ω; simp only [A, σ, Equiv.coe_fn_mk, mem_preimage, mem_iInter, mem_ofPred_eq]
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · have h1 := h i hi; rw [Nat.mod_mod, Nat.add_mod ω.val (100 - d % 100) 100]
        rw [Nat.add_mod i d 100] at h1; omega
      · have h1 := h i hi; rw [Nat.mod_mod, Nat.add_mod ω.val (100 - d % 100) 100] at h1
        rw [Nat.add_mod i d 100]; omega
    simp only [P, smul_apply, smul_eq_mul, hpre]; congr 1
    rw [Measure.count_apply_finite _ (Set.toFinite _),
      Measure.count_apply_finite _ (Set.toFinite _)]
    congr 1; refine Finset.card_bij (fun ω _ ↦ σ ω) (fun ω hω ↦ by simpa using hω)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun y hy ↦ ⟨σ.symm y, by simpa using hy, σ.apply_symm_apply y⟩)
  have hemp : (⋂ i ∈ Finset.Ico 0 100, (A i)ᶜ) = ∅ := by
    ext ω; simp only [A, mem_iInter, Finset.mem_Ico, mem_compl_iff, mem_ofPred_eq,
      mem_empty_iff_false, iff_false, not_forall, Classical.not_not]
    exact ⟨ω.val, ⟨Nat.zero_le _, ω.isLt⟩, rfl⟩
  refine ⟨P, hP_prob, A, fun _ ↦ trivial, hstat, by simp [hPA0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [show A 0 ∩ ⋂ i ∈ Finset.Ico 1 2, (A i)ᶜ = A 0 by
      ext ω; simp only [A, mem_inter_iff, mem_iInter, Finset.mem_Ico, mem_compl_iff, mem_ofPred_eq,
        and_iff_left_iff_imp]; intro h0 i hi; omega,
      div_self (by norm_num [hPA0_real]), sub_self, abs_zero]; norm_num
  · rw [show Finset.Ico 2 (2 * 2) = {2, 3} by decide, Finset.sum_pair (by decide),
      show A 0 ∩ A 2 = ∅ by ext ω; simp only [A, mem_inter_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false]; omega,
      show A 0 ∩ A 3 = ∅ by ext ω; simp only [A, mem_inter_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false]; omega]; simp
  · rw [hPA0_real]; norm_num
  · rw [hemp, measureReal_empty]
  · rw [hemp, measureReal_empty, not_lt]; exact (Real.exp_pos _).le

end BaseCaseAndSharpness

end ProbabilityTheory
