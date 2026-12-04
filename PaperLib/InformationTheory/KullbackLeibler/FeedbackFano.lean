/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DirectedInformation

/-!
# Finite-Horizon Directed Information, Massey's Inequality, and Feedback Fano Converse

This module develops Massey's **directed information** $I_P(X^n \to Y^n)$ for finite-horizon
discrete-time stochastic processes on general standard Borel spaces, establishes its fundamental
relations with mutual information and Shannon entropy, proves **Massey's feedback data processing
inequality** $I_P(M; Y^n) \le I_P(X^n \to Y^n)$ under causal channel Markovity, deduces the
**feedback Fano converse** in both general Shannon-entropy and uniform-prior $q$-ary forms, and
provides non-vacuity and sharpness witnesses on `Bool` and `Fin 3`.

## Main declarations

* `InformationTheory.directedInfoFinRV`, `InformationTheory.directedInfoFinRV_def`,
  `InformationTheory.directedInfoFinRV_zero`, `InformationTheory.directedInfoFinRV_succ`,
  `InformationTheory.directedInfoFinRV_one`,
  `InformationTheory.directedInfoFinRV_eq_directedInfoRV`: causal directed information
  $I_P(X^n \to Y^n) = \sum_{i = 0}^{n - 1} I_P(X^{\le i}; Y_i \mid Y^{< i})$, empty-horizon and
  horizon-step recurrences, and single-letter reduction to `mutualInfoRV`.
* `InformationTheory.condMutualInfoRV_cond_const`: invariance of conditional mutual information
  under conditioning on a constant map.
* `InformationTheory.directedInfoFinRV_le_mutualInfoRV`,
  `InformationTheory.directedInfoFinRV_eq_mutualInfoRV_of_noFeedback`,
  `InformationTheory.directedInfoFinRV_eq_zero_of_indepFun`,
  `InformationTheory.directedInfoFinRV_le_ofReal_shannonEntropyRVReal`,
  `InformationTheory.directedInfoFinRV_ne_top_of_fintype`: conservation bound
  $I_P(X^n \to Y^n) \le I_P(X^n; Y^n)$, equality without feedback, vanishing under independence,
  and discrete-input Shannon entropy upper bound.
* `InformationTheory.mutualInfoRV_le_directedInfoFinRV`: Massey's feedback data processing
  inequality $I_P(M; Y^n) \le I_P(X^n \to Y^n)$ under the causal Markov condition
  $I_P(M; Y_i \mid X^{\le i}, Y^{< i}) = 0$.
* `InformationTheory.shannonEntropyRVReal_sub_toReal_directedInfoFinRV_le_qaryEntropy`,
  `InformationTheory.log_card_sub_toReal_directedInfoFinRV_le_qaryEntropy`,
  `InformationTheory.log_card_sub_toReal_directedInfoFinRV_le_binEntropy_add_mul_log`,
  `InformationTheory.log_card_sub_toReal_directedInfoFinRV_le_log_two_add`,
  `InformationTheory.div_log_card_sub_one_le_error_directedInfoFinRV`: feedback Fano error lower
  bounds via directed information.
* `InformationTheory.exists_directedInfoFinRV_lt_mutualInfoRV`,
  `InformationTheory.exists_directedInfoFinRV_pos_and_massey_eq`,
  `InformationTheory.exists_fin_three_directedInfoFinRV_fano_eq`: non-vacuity and sharpness
  witnesses on `Bool × Bool` and `Fin 3 × Fin 3`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

section DirectedInfo

variable {α β Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace Ω]

/-- **Causal directed information** $I_P(X^n \to Y^n) \in [0, \infty]$ of a length-$n$ input
process $X : \mathrm{Fin}\,n \to \Omega \to \alpha$ to an output process
$Y : \mathrm{Fin}\,n \to \Omega \to \beta$ under a finite measure $P$, defined as
$\sum_{i = 0}^{n - 1} I_P(X^{\le i}; Y_i \mid Y^{< i})$. -/
def directedInfoFinRV {n : ℕ} (X : Fin n → Ω → α) (Y : Fin n → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∑ i : Fin n, condMutualInfoRV
    (fun ω (j : Fin (i + 1)) ↦ X (j.castLE i.isLt) ω)
    (Y i)
    (fun ω (j : Fin i) ↦ Y (j.castLE i.isLt.le) ω)
    P

/-- Definitional unfolding of `directedInfoFinRV`. -/
theorem directedInfoFinRV_def {n : ℕ} (X : Fin n → Ω → α) (Y : Fin n → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    directedInfoFinRV X Y P =
      ∑ i : Fin n, condMutualInfoRV
        (fun ω (j : Fin (i + 1)) ↦ X (j.castLE i.isLt) ω)
        (Y i)
        (fun ω (j : Fin i) ↦ Y (j.castLE i.isLt.le) ω)
        P := by rfl

/-- Directed information over an empty horizon `n = 0` vanishes. -/
@[simp, grind =]
theorem directedInfoFinRV_zero (X : Fin 0 → Ω → α) (Y : Fin 0 → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    directedInfoFinRV X Y P = 0 := by
  simp [directedInfoFinRV_def]

/-- Horizon-step recurrence for directed information splitting off the last coordinate `Fin.last n`.
-/
@[simp, grind =]
theorem directedInfoFinRV_succ {n : ℕ} (X : Fin (n + 1) → Ω → α) (Y : Fin (n + 1) → Ω → β)
    (P : Measure Ω) [IsFiniteMeasure P] :
    directedInfoFinRV X Y P =
      directedInfoFinRV (fun i : Fin n ↦ X i.castSucc) (fun i : Fin n ↦ Y i.castSucc) P +
        condMutualInfoRV (fun ω (j : Fin (n + 1)) ↦ X j ω) (Y (Fin.last n))
          (fun ω (j : Fin n) ↦ Y j.castSucc ω) P := by
  rw [directedInfoFinRV_def, directedInfoFinRV_def, Fin.sum_univ_castSucc]
  rfl

/-- Conditioning on a constant random variable leaves conditional mutual information equal to
unconditional mutual information. -/
@[simp]
theorem condMutualInfoRV_cond_const {X : Ω → α} {Y : Ω → β} {γ : Type*} [MeasurableSpace γ]
    (c : γ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condMutualInfoRV X Y (fun _ : Ω ↦ c) P = mutualInfoRV X Y P := by
  have hchain := mutualInfoRV_prod_right_eq_add hX hY (aemeasurable_const (b := c))
  have hind : mutualInfoRV X (fun _ : Ω ↦ c) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hX aemeasurable_const).2 (indepFun_const_right X c)
  rw [hind, zero_add] at hchain
  have h1 : mutualInfoRV X (fun ω ↦ (Y ω, c)) P ≤ mutualInfoRV X Y P :=
    mutualInfoRV_comp_le (f := id) (g := fun y : β ↦ (y, c)) hX hY measurable_id
      (measurable_id.prodMk measurable_const)
  have h2 : mutualInfoRV X Y P ≤ mutualInfoRV X (fun ω ↦ (Y ω, c)) P := by
    change mutualInfoRV (id ∘ X) (Prod.fst ∘ fun ω ↦ (Y ω, c)) P ≤ _
    exact mutualInfoRV_comp_le hX (hY.prodMk aemeasurable_const) measurable_id measurable_fst
  rw [← hchain]
  exact le_antisymm h1 h2

/-- For horizon `n = 1`, directed information reduces to unconditional mutual information
$I_P(X_0; Y_0)$. -/
theorem directedInfoFinRV_one (X : Fin 1 → Ω → α) (Y : Fin 1 → Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : AEMeasurable (X 0) P) (hY : AEMeasurable (Y 0) P) :
    directedInfoFinRV X Y P = mutualInfoRV (X 0) (Y 0) P := by
  rw [directedInfoFinRV_succ, directedInfoFinRV_zero, zero_add, Fin.last_zero]
  have hconst : (fun ω (j : Fin 0) ↦ Y j.castSucc ω) = fun _ : Ω ↦ Fin.elim0 := by
    ext ω j
    exact j.elim0
  have hX1 : AEMeasurable (fun ω (j : Fin 1) ↦ X j ω) P :=
    AEMeasurable.of_eval fun j ↦ by fin_cases j; exact hX
  rw [hconst, condMutualInfoRV_cond_const Fin.elim0 hX1 hY]
  refine le_antisymm ?_ ?_
  · have hcomp : (fun ω (j : Fin 1) ↦ X j ω) = (fun a _ ↦ a) ∘ X 0 := by
      ext ω j
      fin_cases j
      rfl
    rw [hcomp]
    exact mutualInfoRV_comp_le hX hY (Measurable.of_eval fun _ ↦ measurable_id) measurable_id
  · change mutualInfoRV ((fun f : Fin 1 → α ↦ f 0) ∘ fun ω (j : Fin 1) ↦ X j ω) (id ∘ Y 0) P ≤ _
    exact mutualInfoRV_comp_le hX1 hY (measurable_pi_apply 0) measurable_id

/-- Finite-horizon directed information agrees with sequence-indexed `directedInfoRV` on
default-padded processes. -/
theorem directedInfoFinRV_eq_directedInfoRV {n : ℕ} (X : Fin n → Ω → α) (Y : Fin n → Ω → β)
    (P : Measure Ω) [IsFiniteMeasure P] :
    directedInfoFinRV X Y P =
      directedInfoRV
        (fun k ω ↦ if h : k < n then X ⟨k, h⟩ ω else Classical.arbitrary α)
        (fun k ω ↦ if h : k < n then Y ⟨k, h⟩ ω else Classical.arbitrary β)
        n P := by
  rw [directedInfoFinRV_def, directedInfoRV_def]
  rw [Finset.sum_fin_eq_sum_range (n := n) fun i : Fin n ↦
    condMutualInfoRV (fun ω (j : Fin (i + 1)) ↦ X (j.castLE i.isLt) ω) (Y i)
      (fun ω (j : Fin i) ↦ Y (j.castLE i.isLt.le) ω) P]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simp only [hk, ↓reduceDIte]
  congr 1
  · ext ω j
    simp [prefixTuple_apply, Fin.castLE,
      Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp j.isLt) hk]
  · ext ω j
    simp [prefixTuple_apply, Fin.castLE, j.isLt.trans hk]

end DirectedInfo

section ConservationAndDPI

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace Ω]

private lemma aemeasurable_prefix {n : ℕ} {δ : Type*} [MeasurableSpace δ]
    {Z : Fin n → Ω → δ} {P : Measure Ω} (hZ : ∀ i, AEMeasurable (Z i) P)
    (k : ℕ) (hk : k ≤ n) :
    AEMeasurable (fun ω (j : Fin k) ↦ Z (j.castLE hk) ω) P :=
  AEMeasurable.of_eval fun j ↦ hZ (j.castLE hk)

private lemma mutualInfoRV_prefix_succ_eq_add [MeasurableSpace γ] [StandardBorelSpace γ]
    [Nonempty γ] {U : Ω → γ} {n : ℕ} {Y : Fin n → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hY : ∀ i, AEMeasurable (Y i) P)
    (k : ℕ) (hk' : k + 1 ≤ n) :
    mutualInfoRV U (fun ω (j : Fin (k + 1)) ↦ Y (j.castLE hk') ω) P =
      mutualInfoRV U (fun ω (j : Fin k) ↦ Y (j.castLE (Nat.le_of_succ_le hk')) ω) P +
        condMutualInfoRV U (Y ⟨k, hk'⟩)
          (fun ω (j : Fin k) ↦ Y (j.castLE (Nat.le_of_succ_le hk')) ω) P := by
  let hk : k ≤ n := Nat.le_of_succ_le hk'
  let e : (Fin (k + 1) → β) ≃ᵐ β × (Fin k → β) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ β) (Fin.last k)
  have he : e ∘ (fun ω (j : Fin (k + 1)) ↦ Y (j.castLE hk') ω) =
      fun ω ↦ (Y ⟨k, hk'⟩ ω, fun j : Fin k ↦ Y (j.castLE hk) ω) := by
    ext ω
    · simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply]
      congr 1
    · simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
  have he_symm : e.symm ∘ (fun ω ↦ (Y ⟨k, hk'⟩ ω, fun j : Fin k ↦ Y (j.castLE hk) ω)) =
      fun ω (j : Fin (k + 1)) ↦ Y (j.castLE hk') ω := by
    ext ω j
    have h := congrFun (congrArg e.symm (congrFun he ω)) j
    rw [Function.comp_apply, e.symm_apply_apply] at h
    exact h.symm
  have h1 : mutualInfoRV U (fun ω (j : Fin (k + 1)) ↦ Y (j.castLE hk') ω) P ≤
      mutualInfoRV U (fun ω ↦ (Y ⟨k, hk'⟩ ω, fun j : Fin k ↦ Y (j.castLE hk) ω)) P := by
    rw [← he_symm]
    exact mutualInfoRV_comp_le hU ((hY ⟨k, hk'⟩).prodMk (aemeasurable_prefix hY k hk))
      measurable_id e.symm.measurable
  have h2 : mutualInfoRV U (fun ω ↦ (Y ⟨k, hk'⟩ ω, fun j : Fin k ↦ Y (j.castLE hk) ω)) P ≤
      mutualInfoRV U (fun ω (j : Fin (k + 1)) ↦ Y (j.castLE hk') ω) P := by
    rw [← he]
    exact mutualInfoRV_comp_le hU (aemeasurable_prefix hY (k + 1) hk') measurable_id e.measurable
  rw [le_antisymm h1 h2]
  exact mutualInfoRV_prod_right_eq_add hU (hY ⟨k, hk'⟩) (aemeasurable_prefix hY k hk)

private lemma mutualInfoRV_eq_sum_condMutualInfoRV {n : ℕ} {U : Ω → γ}
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {Y : Fin n → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hY : ∀ i, AEMeasurable (Y i) P) :
    ∀ k (hk : k ≤ n),
      mutualInfoRV U (fun ω (j : Fin k) ↦ Y (j.castLE hk) ω) P =
        ∑ i : Fin k, condMutualInfoRV U (Y (i.castLE hk))
          (fun ω (j : Fin i) ↦ Y (j.castLE (i.isLt.le.trans hk)) ω) P
  | 0, hk => by
    have hconst : (fun ω (j : Fin 0) ↦ Y (j.castLE hk) ω) = fun _ : Ω ↦ Fin.elim0 := by
      ext ω j
      exact j.elim0
    rw [hconst, Finset.univ_eq_empty, Finset.sum_empty]
    exact (mutualInfoRV_eq_zero_iff_indepFun hU aemeasurable_const).2
      (indepFun_const_right U Fin.elim0)
  | k + 1, hk' => by
    have hk : k ≤ n := Nat.le_of_succ_le hk'
    rw [mutualInfoRV_prefix_succ_eq_add hU hY k hk',
      mutualInfoRV_eq_sum_condMutualInfoRV hU hY k hk, Fin.sum_univ_castSucc]
    rfl

/-- **Conservation bound**: directed information never exceeds unconditional mutual information,
$I_P(X^n \to Y^n) \le I_P(X^n; Y^n)$. -/
theorem directedInfoFinRV_le_mutualInfoRV {n : ℕ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P) :
    directedInfoFinRV X Y P ≤ mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
  have hXall : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX
  have hchain := mutualInfoRV_eq_sum_condMutualInfoRV hXall hY n le_rfl
  have hYeq : (fun ω (j : Fin n) ↦ Y (j.castLE le_rfl) ω) = fun ω i ↦ Y i ω := rfl
  rw [hYeq] at hchain
  rw [directedInfoFinRV_def, hchain]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let f : (Fin n → α) × (Fin i → β) → (Fin (i + 1) → α) :=
    fun p j ↦ p.1 (j.castLE i.isLt)
  have hf : Measurable f :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply (Fin.castLE i.isLt j)).comp measurable_fst
  exact condMutualInfoRV_comp_left_le hXall (hY i)
    (aemeasurable_prefix hY i i.isLt.le) hf

/-- **No-feedback equality (Massey's theorem)**: when future inputs add no conditional information
about the current output given present-and-past inputs and past outputs, i.e.
$I_P(X^n; Y_i \mid X^{\le i}, Y^{< i}) = 0$ for all $i$, directed information equals mutual
information: $I_P(X^n \to Y^n) = I_P(X^n; Y^n)$. -/
theorem directedInfoFinRV_eq_mutualInfoRV_of_noFeedback {n : ℕ} {X : Fin n → Ω → α}
    {Y : Fin n → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hnofb : ∀ i : Fin n,
      condMutualInfoRV (fun ω m ↦ X m ω) (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) :
    directedInfoFinRV X Y P = mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
  have hXall : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX
  have hchain := mutualInfoRV_eq_sum_condMutualInfoRV hXall hY n le_rfl
  have hYeq : (fun ω (j : Fin n) ↦ Y (j.castLE le_rfl) ω) = fun ω i ↦ Y i ω := rfl
  rw [hYeq] at hchain
  rw [directedInfoFinRV_def, hchain]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = condMutualInfoRV (fun ω m ↦ X m ω) (Y i)
    (fun ω (j : Fin i) ↦ Y (j.castLE i.isLt.le) ω) P
  let Xle : Ω → (Fin (i + 1) → α) := fun ω j ↦ X (j.castLE i.isLt) ω
  let Ylt : Ω → (Fin i → β) := fun ω j ↦ Y (j.castLE i.isLt.le) ω
  have hXle : AEMeasurable Xle P := aemeasurable_prefix hX (i + 1) i.isLt
  have hYlt : AEMeasurable Ylt P := aemeasurable_prefix hY i i.isLt.le
  refine le_antisymm ?_ ?_
  · let f : (Fin n → α) × (Fin i → β) → (Fin (i + 1) → α) :=
      fun p j ↦ p.1 (j.castLE i.isLt)
    have hf : Measurable f :=
      Measurable.of_eval fun j ↦ (measurable_pi_apply (Fin.castLE i.isLt j)).comp measurable_fst
    exact condMutualInfoRV_comp_left_le hXall (hY i) hYlt hf
  · rw [condMutualInfoRV_comm hXall (hY i) hYlt, condMutualInfoRV_comm hXle (hY i) hYlt]
    refine condMutualInfoRV_le_of_condMutualInfoRV_eq_zero (hY i) hXle hXall hYlt ?_
    rw [condMutualInfoRV_comm (hY i) hXall (hXle.prodMk hYlt)]
    exact hnofb i

/-- If the full input process $X^n$ and output process $Y^n$ are independent under $P$, then
$I_P(X^n \to Y^n) = 0$. -/
theorem directedInfoFinRV_eq_zero_of_indepFun {n : ℕ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : (fun ω i ↦ X i ω) ⟂ᵢ[P] fun ω i ↦ Y i ω) :
    directedInfoFinRV X Y P = 0 := by
  have h0 : mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun (AEMeasurable.of_eval hX) (AEMeasurable.of_eval hY)).2 hind
  exact le_antisymm ((directedInfoFinRV_le_mutualInfoRV hX hY).trans_eq h0) bot_le

/-- **Discrete-input Shannon entropy upper bound** for directed information: when the input alphabet
$\alpha$ is finite with measurable singletons, $I_P(X^n \to Y^n) \le H_{P,\mathbb{R}}(X^n)$. -/
theorem directedInfoFinRV_le_ofReal_shannonEntropyRVReal [Fintype α] [MeasurableSingletonClass α]
    {n : ℕ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P) :
    directedInfoFinRV X Y P ≤ ENNReal.ofReal (shannonEntropyRVReal (fun ω i ↦ X i ω) P) := by
  have h1 := directedInfoFinRV_le_mutualInfoRV hX hY
  have hXall : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX
  have hYall : AEMeasurable (fun ω i ↦ Y i ω) P := AEMeasurable.of_eval hY
  rw [← condMutualInfoRV_cond_const () hXall hYall] at h1
  exact h1.trans (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hXall hYall aemeasurable_const)

/-- Directed information over a finite input alphabet with measurable singletons is always finite.
-/
theorem directedInfoFinRV_ne_top_of_fintype [Finite α] [MeasurableSingletonClass α]
    {n : ℕ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P) :
    directedInfoFinRV X Y P ≠ ∞ := by
  have : Fintype α := Fintype.ofFinite α
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (directedInfoFinRV_le_ofReal_shannonEntropyRVReal hX hY)

private lemma mutualInfoRV_prefix_le_directedInfoFinRV {μ : Type*}
    [MeasurableSpace μ] [StandardBorelSpace μ] [Nonempty μ]
    {n : ℕ} {M : Ω → μ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hmarkov : ∀ i : Fin n,
      condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) :
    ∀ k (hk : k ≤ n),
      mutualInfoRV M (fun ω (j : Fin k) ↦ Y (j.castLE hk) ω) P ≤
        directedInfoFinRV (fun j : Fin k ↦ X (j.castLE hk))
          (fun j : Fin k ↦ Y (j.castLE hk)) P
  | 0, hk => by
    have hconst : (fun ω (j : Fin 0) ↦ Y (j.castLE hk) ω) = fun _ : Ω ↦ Fin.elim0 := by
      ext ω j
      exact j.elim0
    rw [hconst, directedInfoFinRV_zero]
    exact le_of_eq ((mutualInfoRV_eq_zero_iff_indepFun hM aemeasurable_const).2
      (indepFun_const_right M Fin.elim0))
  | k + 1, hk' => by
    have hk : k ≤ n := Nat.le_of_succ_le hk'
    rw [mutualInfoRV_prefix_succ_eq_add hM hY k hk', directedInfoFinRV_succ]
    refine add_le_add (mutualInfoRV_prefix_le_directedInfoFinRV hM hX hY hmarkov k hk) ?_
    let Xle : Ω → (Fin (k + 1) → α) := fun ω j ↦ X (j.castLE hk') ω
    let Ylt : Ω → (Fin k → β) := fun ω j ↦ Y (j.castLE hk) ω
    let Yk : Ω → β := Y ⟨k, hk'⟩
    have hXle : AEMeasurable Xle P := aemeasurable_prefix hX (k + 1) hk'
    have hYlt : AEMeasurable Ylt P := aemeasurable_prefix hY k hk
    have hYk : AEMeasurable Yk P := hY ⟨k, hk'⟩
    have hstep1 : condMutualInfoRV M Yk Ylt P ≤
        condMutualInfoRV (fun ω ↦ (Xle ω, M ω)) Yk Ylt P := by
      let f : ((Fin (k + 1) → α) × μ) × (Fin k → β) → μ := fun p ↦ p.1.2
      have hf : Measurable f := measurable_fst.snd
      exact condMutualInfoRV_comp_left_le (hXle.prodMk hM) hYk hYlt hf
    have hstep2 : condMutualInfoRV (fun ω ↦ (Xle ω, M ω)) Yk Ylt P =
        condMutualInfoRV Xle Yk Ylt P + condMutualInfoRV M Yk (fun ω ↦ (Xle ω, Ylt ω)) P := by
      rw [condMutualInfoRV_comm (hXle.prodMk hM) hYk hYlt,
        condMutualInfoRV_prod_right_eq_add hYk hXle hM hYlt,
        condMutualInfoRV_comm hYk hXle hYlt,
        condMutualInfoRV_comm hYk hM (hXle.prodMk hYlt)]
    rw [hstep2, hmarkov ⟨k, hk'⟩, add_zero] at hstep1
    exact hstep1

/-- **Massey's feedback data processing inequality**: if a message $M$ and length-$n$ channel
process $(X^n, Y^n)$ satisfy the causal channel Markov condition
$I_P(M; Y_i \mid X^{\le i}, Y^{< i}) = 0$ for every $i \in \mathrm{Fin}\,n$, then
$I_P(M; Y^n) \le I_P(X^n \to Y^n)$. -/
theorem mutualInfoRV_le_directedInfoFinRV {μ : Type*}
    [MeasurableSpace μ] [StandardBorelSpace μ] [Nonempty μ]
    {n : ℕ} {M : Ω → μ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hmarkov : ∀ i : Fin n,
      condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) :
    mutualInfoRV M (fun ω i ↦ Y i ω) P ≤ directedInfoFinRV X Y P :=
  mutualInfoRV_prefix_le_directedInfoFinRV hM hX hY hmarkov n le_rfl

end ConservationAndDPI

section FeedbackFano

variable {α β μ Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace Ω]

private lemma toReal_mutualInfoRV_comp_le_directedInfoFinRV
    [Finite μ] [Nonempty μ] [MeasurableSpace μ] [MeasurableSingletonClass μ]
    {n : ℕ} {M : Ω → μ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hfin : directedInfoFinRV X Y P ≠ ∞) {gHat : (Fin n → β) → μ} (hg : Measurable gHat)
    (hmarkov : ∀ i : Fin n,
      condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) :
    (mutualInfoRV M (fun ω ↦ gHat (fun i ↦ Y i ω)) P).toReal ≤
      (directedInfoFinRV X Y P).toReal := by
  have hdp : mutualInfoRV M (fun ω ↦ gHat (fun i ↦ Y i ω)) P ≤
      mutualInfoRV M (fun ω i ↦ Y i ω) P := by
    change mutualInfoRV (id ∘ M) (gHat ∘ fun ω i ↦ Y i ω) P ≤ _
    exact mutualInfoRV_comp_le hM (AEMeasurable.of_eval hY) measurable_id hg
  exact ENNReal.toReal_mono hfin (hdp.trans (mutualInfoRV_le_directedInfoFinRV hM hX hY hmarkov))

private lemma map_singleton_eq_inv_of_measureReal [Fintype μ] [MeasurableSpace μ]
    [MeasurableSingletonClass μ] {M : Ω → μ} {P : Measure Ω} [IsFiniteMeasure P]
    (hM : AEMeasurable M P) (hpos : 0 < Fintype.card μ)
    (hunif : ∀ m : μ, P.real (M ⁻¹' {m}) = (Fintype.card μ : ℝ)⁻¹) (m : μ) :
    (P.map M) {m} = (Fintype.card μ : ℝ≥0∞)⁻¹ := by
  rw [Measure.map_apply_of_aemeasurable hM (measurableSet_singleton m),
    ← ENNReal.ofReal_toReal (measure_ne_top P (M ⁻¹' {m})), ← Measure.real, hunif m,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hpos), ENNReal.ofReal_natCast]

/-- **General-prior feedback Fano converse**: for a discrete message $M$ taking values in a finite
alphabet $\mu$ with $|\mu| \ge 2$ and any causal feedback channel satisfying
$I_P(M; Y_i \mid X^{\le i}, Y^{< i}) = 0$, every estimator $\hat{g} : (\mathrm{Fin}\,n \to \beta)
\to \mu$ satisfies
$H_{P,\mathbb{R}}(M) - (I_P(X^n \to Y^n))_{\mathbb{R}} \le h_{|\mu|}(P(\hat{g}(Y^n) \ne M))$. -/
theorem shannonEntropyRVReal_sub_toReal_directedInfoFinRV_le_qaryEntropy
    [Fintype μ] [Nonempty μ] [MeasurableSpace μ] [MeasurableSingletonClass μ]
    (hcard : 2 ≤ Fintype.card μ) {n : ℕ} {M : Ω → μ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hfin : directedInfoFinRV X Y P ≠ ∞) {gHat : (Fin n → β) → μ} (hg : Measurable gHat)
    (hmarkov : ∀ i : Fin n,
      condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) :
    shannonEntropyRVReal M P - (directedInfoFinRV X Y P).toReal ≤
      Real.qaryEntropy (Fintype.card μ) (P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω}) := by
  let Mhat : Ω → μ := fun ω ↦ gHat (fun i ↦ Y i ω)
  have hMhat : AEMeasurable Mhat P := hg.comp_aemeasurable (AEMeasurable.of_eval hY)
  have htoReal := toReal_mutualInfoRV_comp_le_directedInfoFinRV hM hX hY hfin hg hmarkov
  have hfano : shannonEntropyRVReal M P - (mutualInfoRV M Mhat P).toReal ≤
      Real.qaryEntropy (Fintype.card μ) (P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω}) := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hM hMhat, sub_sub_cancel]
    exact condEntropyRVReal_le_qaryEntropy hcard hM hMhat measurable_id
  linarith

/-- **Uniform-prior feedback Fano converse ($q$-ary entropy form)**: when $M$ is uniformly
distributed over a finite alphabet $\mu$ with $|\mu| \ge 2$ and $I_P(X^n \to Y^n) < \infty$, every
estimator $\hat{g} : (\mathrm{Fin}\,n \to \beta) \to \mu$ satisfies
$\log |\mu| - (I_P(X^n \to Y^n))_{\mathbb{R}} \le h_{|\mu|}(P(\hat{g}(Y^n) \ne M))$. -/
theorem log_card_sub_toReal_directedInfoFinRV_le_qaryEntropy
    [Fintype μ] [Nonempty μ] [MeasurableSpace μ] [MeasurableSingletonClass μ]
    (hcard : 2 ≤ Fintype.card μ) {n : ℕ} {M : Ω → μ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hunif : ∀ m : μ, P.real (M ⁻¹' {m}) = (Fintype.card μ : ℝ)⁻¹)
    (hfin : directedInfoFinRV X Y P ≠ ∞) {gHat : (Fin n → β) → μ} (hg : Measurable gHat)
    (hmarkov : ∀ i : Fin n,
      condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) :
    Real.log (Fintype.card μ) - (directedInfoFinRV X Y P).toReal ≤
      Real.qaryEntropy (Fintype.card μ) (P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω}) := by
  let Mhat : Ω → μ := fun ω ↦ gHat (fun i ↦ Y i ω)
  have hMhat : AEMeasurable Mhat P := hg.comp_aemeasurable (AEMeasurable.of_eval hY)
  have hunif' := map_singleton_eq_inv_of_measureReal hM (by omega) hunif
  have hfano := log_card_sub_toReal_mutualInfoRV_le_qaryEntropy (β := μ) hcard hM hMhat
    hunif' measurable_id
  dsimp only [Mhat, id_eq] at hfano
  have htoReal := toReal_mutualInfoRV_comp_le_directedInfoFinRV hM hX hY hfin hg hmarkov
  linarith

/-- Expanded uniform-prior feedback Fano converse in terms of binary entropy and
$\log(|\mu| - 1)$. -/
theorem log_card_sub_toReal_directedInfoFinRV_le_binEntropy_add_mul_log
    [Fintype μ] [Nonempty μ] [MeasurableSpace μ] [MeasurableSingletonClass μ]
    (hcard : 2 ≤ Fintype.card μ) {n : ℕ} {M : Ω → μ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hunif : ∀ m : μ, P.real (M ⁻¹' {m}) = (Fintype.card μ : ℝ)⁻¹)
    (hfin : directedInfoFinRV X Y P ≠ ∞) {gHat : (Fin n → β) → μ} (hg : Measurable gHat)
    (hmarkov : ∀ i : Fin n,
      condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) :
    Real.log (Fintype.card μ) - (directedInfoFinRV X Y P).toReal ≤
      Real.binEntropy (P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω}) +
        P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω} * Real.log ((Fintype.card μ : ℝ) - 1) := by
  let Mhat : Ω → μ := fun ω ↦ gHat (fun i ↦ Y i ω)
  have hMhat : AEMeasurable Mhat P := hg.comp_aemeasurable (AEMeasurable.of_eval hY)
  have hunif' := map_singleton_eq_inv_of_measureReal hM (by omega) hunif
  have hsh : shannonEntropyRVReal M P = Real.log (Fintype.card μ) := by
    rw [shannonEntropyRVReal_def]
    exact (shannonEntropyReal_eq_log_card_iff (P.map M)).2 hunif'
  have htoReal := toReal_mutualInfoRV_comp_le_directedInfoFinRV hM hX hY hfin hg hmarkov
  have hfano := condEntropyRVReal_le_binEntropy_add_mul_log hcard hM hMhat measurable_id
  dsimp only [Mhat, id_eq] at hfano
  have hmi_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hM hMhat
  linarith

/-- Affine uniform-prior feedback Fano converse:
$\log |\mu| - (I_P(X^n \to Y^n))_{\mathbb{R}} \le \log 2 + p_e \log(|\mu| - 1)$. -/
theorem log_card_sub_toReal_directedInfoFinRV_le_log_two_add
    [Fintype μ] [Nonempty μ] [MeasurableSpace μ] [MeasurableSingletonClass μ]
    (hcard : 2 ≤ Fintype.card μ) {n : ℕ} {M : Ω → μ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hunif : ∀ m : μ, P.real (M ⁻¹' {m}) = (Fintype.card μ : ℝ)⁻¹)
    (hfin : directedInfoFinRV X Y P ≠ ∞) {gHat : (Fin n → β) → μ} (hg : Measurable gHat)
    (hmarkov : ∀ i : Fin n,
      condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) :
    Real.log (Fintype.card μ) - (directedInfoFinRV X Y P).toReal ≤
      Real.log 2 +
        P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω} * Real.log ((Fintype.card μ : ℝ) - 1) := by
  linarith [log_card_sub_toReal_directedInfoFinRV_le_binEntropy_add_mul_log
      hcard hM hX hY hunif hfin hg hmarkov,
    Real.binEntropy_le_log_two (p := P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω})]

/-- Explicit probability-of-error lower bound via directed information for $|\mu| \ge 3$. -/
theorem div_log_card_sub_one_le_error_directedInfoFinRV
    [Fintype μ] [Nonempty μ] [MeasurableSpace μ] [MeasurableSingletonClass μ]
    (hcard : 3 ≤ Fintype.card μ) {n : ℕ} {M : Ω → μ} {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hunif : ∀ m : μ, P.real (M ⁻¹' {m}) = (Fintype.card μ : ℝ)⁻¹)
    (hfin : directedInfoFinRV X Y P ≠ ∞) {gHat : (Fin n → β) → μ} (hg : Measurable gHat)
    (hmarkov : ∀ i : Fin n,
      condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) :
    (Real.log (Fintype.card μ) - (directedInfoFinRV X Y P).toReal - Real.log 2) /
        Real.log ((Fintype.card μ : ℝ) - 1) ≤
      P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω} := by
  have hc : (3 : ℝ) ≤ Fintype.card μ := by exact_mod_cast hcard
  rw [div_le_iff₀ (Real.log_pos (by linarith))]
  linarith [log_card_sub_toReal_directedInfoFinRV_le_log_two_add
    (by omega) hM hX hY hunif hfin hg hmarkov]

end FeedbackFano

section Witnesses

private lemma indepFun_fst_snd_uniform :
    (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[uniformBoolMeasure.prod uniformBoolMeasure] Prod.snd := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  have hid : (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ (p.1, p.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := Measure.map_id
  have hfst : (uniformBoolMeasure.prod uniformBoolMeasure).map Prod.fst = uniformBoolMeasure := by
    rw [← Measure.fst, Measure.fst_prod]
  have hsnd : (uniformBoolMeasure.prod uniformBoolMeasure).map Prod.snd = uniformBoolMeasure := by
    rw [← Measure.snd, Measure.snd_prod]
  rw [hid, hfst, hsnd]

/-- **Feedback separation witness**: on `Bool × Bool` with horizon $n = 2$, causal feedback
$X_1 = Y_0$ creates positive mutual information $I_P(X^2; Y^2) = \log 2$ while the causal directed
information vanishes ($I_P(X^2 \to Y^2) = 0$). -/
theorem exists_directedInfoFinRV_lt_mutualInfoRV :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X Y : Fin 2 → Bool × Bool → Bool),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      directedInfoFinRV X Y P = 0 ∧
      mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P = ENNReal.ofReal (Real.log 2) ∧
      directedInfoFinRV X Y P < mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have : IsFiniteMeasure P := inferInstance
  let X : Fin 2 → Bool × Bool → Bool := fun i ω ↦ if i = 0 then false else ω.1
  let Y : Fin 2 → Bool × Bool → Bool := fun i ω ↦ if i = 0 then ω.1 else false
  have hX : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hY : ∀ i, Measurable (Y i) := fun _ ↦ Measurable.of_discrete
  have hdi : directedInfoFinRV X Y P = 0 := by
    rw [directedInfoFinRV_succ,
      directedInfoFinRV_one (fun i ↦ X i.castSucc) (fun i ↦ Y i.castSucc) P
        (hX 0).aemeasurable (hY 0).aemeasurable]
    have h0 : mutualInfoRV (X (Fin.castSucc 0)) (Y (Fin.castSucc 0)) P = 0 := by
      have hX0 : X (Fin.castSucc 0) = fun _ ↦ false := by ext ω; rfl
      rw [hX0]
      exact (mutualInfoRV_eq_zero_iff_indepFun aemeasurable_const
        (hY (Fin.castSucc 0)).aemeasurable).2 (indepFun_const_left false (Y (Fin.castSucc 0)))
    have h1 : condMutualInfoRV (fun ω (j : Fin 2) ↦ X j ω) (Y (Fin.last 1))
        (fun ω (j : Fin 1) ↦ Y j.castSucc ω) P = 0 := by
      have hY1 : Y (Fin.last 1) = fun _ ↦ false := by ext ω; simp [Y]
      rw [hY1]
      exact condMutualInfoRV_eq_zero_of_indepFun_of_comp
        (AEMeasurable.of_eval fun j ↦ (hX j).aemeasurable)
        (AEMeasurable.of_eval fun j ↦ (hY (Fin.castSucc j)).aemeasurable)
        aemeasurable_const measurable_const (indepFun_const_left () _)
    rw [h0, h1, zero_add]
  have hmi : mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P = ENNReal.ofReal (Real.log 2) := by
    have hfst : P.map Prod.fst = uniformBoolMeasure := by
      rw [← Measure.fst, Measure.fst_prod]
    have hdiag : P.map (fun ω : Bool × Bool ↦ (ω.1, ω.1)) = diagonalBoolMeasure := by
      rw [diagonalBoolMeasure_def, ← hfst, Measure.map_map (by fun_prop) measurable_fst]
      rfl
    have h_low : ENNReal.ofReal (Real.log 2) ≤
        mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
      have hproj : (fun ω : Bool × Bool ↦ (X 1 ω, Y 0 ω)) = fun ω ↦ (ω.1, ω.1) := by
        ext ω <;> simp [X, Y]
      rw [← mutualInfo_diagonalBoolMeasure, ← hdiag, ← hproj, ← mutualInfoRV_def]
      change mutualInfoRV ((fun f : Fin 2 → Bool ↦ f 1) ∘ fun ω i ↦ X i ω)
        ((fun g : Fin 2 → Bool ↦ g 0) ∘ fun ω i ↦ Y i ω) P ≤ _
      exact mutualInfoRV_comp_le (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)
        (AEMeasurable.of_eval fun i ↦ (hY i).aemeasurable)
        (measurable_pi_apply 1) (measurable_pi_apply 0)
    have h_high : mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P ≤
        ENNReal.ofReal (Real.log 2) := by
      let fx : Bool → (Fin 2 → Bool) := fun b i ↦ if i = 0 then false else b
      let fy : Bool → (Fin 2 → Bool) := fun b i ↦ if i = 0 then b else false
      have hfx : Measurable fx := Measurable.of_discrete
      have hfy : Measurable fy := Measurable.of_discrete
      have hmap : P.map (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) =
          diagonalBoolMeasure.map (Prod.map fx fy) := by
        rw [← hdiag, Measure.map_map (hfx.prodMap hfy) (measurable_fst.prodMk measurable_fst)]
        rfl
      rw [mutualInfoRV_def, hmap, ← mutualInfo_diagonalBoolMeasure]
      exact mutualInfo_map_prodMap_le diagonalBoolMeasure hfx hfy
    exact le_antisymm h_high h_low
  refine ⟨P, inferInstance, X, Y, hX, hY, hdi, hmi, ?_⟩
  rw [hdi, hmi, ENNReal.ofReal_pos]
  exact Real.log_pos one_lt_two

/-- **Non-vacuity and Massey equality witness**: on `Bool × Bool` with horizon $n = 2$ and
strictly causal feedback $X_1 = M \oplus Y_0$ cancelling independent channel noise $Y_0$,
$0 < I_P(X^2 \to Y^2) = I_P(M; Y^2) = \log 2 < \infty$. -/
theorem exists_directedInfoFinRV_pos_and_massey_eq :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (M : Bool × Bool → Bool) (X Y : Fin 2 → Bool × Bool → Bool),
      Measurable M ∧ (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      (∀ i : Fin 2, condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) ∧
      0 < directedInfoFinRV X Y P ∧ directedInfoFinRV X Y P ≠ ∞ ∧
      mutualInfoRV M (fun ω i ↦ Y i ω) P = directedInfoFinRV X Y P := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have : IsFiniteMeasure P := inferInstance
  let M : Bool × Bool → Bool := Prod.fst
  let X : Fin 2 → Bool × Bool → Bool := fun i ω ↦ if i = 0 then ω.1 else xor ω.1 ω.2
  let Y : Fin 2 → Bool × Bool → Bool := fun i ω ↦ if i = 0 then ω.2 else ω.1
  have hM : Measurable M := measurable_fst
  have hX : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hY : ∀ i, Measurable (Y i) := fun _ ↦ Measurable.of_discrete
  have hind_fs : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[P] Prod.snd := indepFun_fst_snd_uniform
  have hind_sf : (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[P] Prod.fst := hind_fs.symm
  have hmarkov : ∀ i : Fin 2, condMutualInfoRV M (Y i)
      (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
        fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0 := by
    intro i
    fin_cases i <;> dsimp only
    · change condMutualInfoRV M (Y 0) _ P = 0
      have hY0 : Y 0 = Prod.snd := rfl
      rw [hY0, condMutualInfoRV_comm hM.aemeasurable measurable_snd.aemeasurable
        AEMeasurable.of_discrete]
      have hind0 : (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[P]
          (fun ω ↦ (M ω, (fun (j : Fin 1) ↦ X (j.castLE (by decide)) ω,
            fun (j : Fin 0) ↦ Y (j.castLE (by decide)) ω))) := by
        let φ : Bool → Bool × ((Fin 1 → Bool) × (Fin 0 → Bool)) :=
          fun b ↦ (b, (fun _ ↦ b, Fin.elim0))
        have hcomp : (fun ω : Bool × Bool ↦ (M ω, (fun (j : Fin 1) ↦ X (j.castLE (by decide)) ω,
            fun (j : Fin 0) ↦ Y (j.castLE (by decide)) ω))) = φ ∘ Prod.fst := by
          ext ω
          · rfl
          · rename_i j; fin_cases j; rfl
          · rename_i j; exact j.elim0
        rw [hcomp]
        exact hind_sf.comp measurable_id Measurable.of_discrete
      exact condMutualInfoRV_eq_zero_of_indepFun measurable_snd.aemeasurable hM.aemeasurable
        AEMeasurable.of_discrete hind0
    · let g : ((Fin 2 → Bool) × (Fin 1 → Bool)) × Unit → Bool :=
        fun p ↦ xor (p.1.1 1) (p.1.2 0)
      have hY1 : Y 1 = fun ω ↦ g ((fun j : Fin 2 ↦ X (j.castLE le_rfl) ω,
          fun j : Fin 1 ↦ Y (j.castLE (by decide)) ω), ()) := by
        ext ω
        dsimp [g, X, Y]
        cases ω.1 <;> cases ω.2 <;> rfl
      change condMutualInfoRV M (Y 1) _ P = 0
      rw [hY1]
      exact condMutualInfoRV_eq_zero_of_indepFun_of_comp hM.aemeasurable AEMeasurable.of_discrete
        aemeasurable_const Measurable.of_discrete (indepFun_const_left () _)
  have hfst_diag : P.map (fun ω : Bool × Bool ↦ (ω.1, ω.1)) = diagonalBoolMeasure := by
    have hfst : P.map Prod.fst = uniformBoolMeasure := by rw [← Measure.fst, Measure.fst_prod]
    rw [diagonalBoolMeasure_def, ← hfst, Measure.map_map (by fun_prop) measurable_fst]
    rfl
  have hdi : directedInfoFinRV X Y P = ENNReal.ofReal (Real.log 2) := by
    rw [directedInfoFinRV_succ,
      directedInfoFinRV_one (fun i ↦ X i.castSucc) (fun i ↦ Y i.castSucc) P
        (hX 0).aemeasurable (hY 0).aemeasurable]
    have h0 : mutualInfoRV (X (Fin.castSucc 0)) (Y (Fin.castSucc 0)) P = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun (hX (Fin.castSucc 0)).aemeasurable
        (hY (Fin.castSucc 0)).aemeasurable).2 hind_fs
    rw [h0, zero_add]
    let X2 : Bool × Bool → (Fin 2 → Bool) := fun ω j ↦ X j ω
    let Y1 : Bool × Bool → Bool := Y (Fin.last 1)
    let Y0 : Bool × Bool → (Fin 1 → Bool) := fun ω j ↦ Y j.castSucc ω
    have hX2 : AEMeasurable X2 P := AEMeasurable.of_eval fun j ↦ (hX j).aemeasurable
    have hY1 : AEMeasurable Y1 P := (hY 1).aemeasurable
    have hY0 : AEMeasurable Y0 P := AEMeasurable.of_eval fun j ↦ (hY (Fin.castSucc j)).aemeasurable
    have hY1_eq : Y1 = Prod.fst := by ext ω; rfl
    have hY0_eq : Y0 = (fun b _ ↦ b) ∘ Prod.snd := by ext ω j; fin_cases j; rfl
    have hind1 : Y1 ⟂ᵢ[P] Y0 := by
      rw [hY1_eq, hY0_eq]
      exact hind_fs.comp measurable_id Measurable.of_discrete
    have hY1_diag : mutualInfoRV Y1 Y1 P = ENNReal.ofReal (Real.log 2) := by
      rw [mutualInfoRV_def, hY1_eq, hfst_diag, mutualInfo_diagonalBoolMeasure]
    have h_low : ENNReal.ofReal (Real.log 2) ≤ condMutualInfoRV X2 Y1 Y0 P := by
      have hdiag_le : ENNReal.ofReal (Real.log 2) ≤ mutualInfoRV Y1 X2 P := by
        rw [← hY1_diag]
        have hproj : (fun ω : Bool × Bool ↦ X2 ω 0) = Y1 := by ext ω; rfl
        nth_rw 2 [← hproj]
        exact mutualInfoRV_comp_le (f := id) (g := fun f : Fin 2 → Bool ↦ f 0) hY1 hX2
          measurable_id (measurable_pi_apply 0)
      rw [condMutualInfoRV_comm hX2 hY1 hY0]
      exact hdiag_le.trans (mutualInfoRV_le_condMutualInfoRV_of_indepFun hY1 hX2 hY0 hind1)
    have h_high : condMutualInfoRV X2 Y1 Y0 P ≤ ENNReal.ofReal (Real.log 2) := by
      let f : Bool × (Fin 1 → Bool) → (Fin 2 → Bool) :=
        fun p j ↦ if j = 0 then p.1 else xor p.1 (p.2 0)
      have hX2_eq : X2 = fun ω ↦ f (Y1 ω, Y0 ω) := by
        ext ω j
        fin_cases j <;> simp [X2, Y1, Y0, X, Y, f]
      have hstep : condMutualInfoRV X2 Y1 Y0 P ≤ condMutualInfoRV Y1 Y1 Y0 P := by
        rw [hX2_eq]
        exact condMutualInfoRV_comp_left_le hY1 hY1 hY0 Measurable.of_discrete
      have hchain := mutualInfoRV_prod_right_eq_add hY1 hY1 hY0
      have h0' : mutualInfoRV Y1 Y0 P = 0 :=
        (mutualInfoRV_eq_zero_iff_indepFun hY1 hY0).2 hind1
      rw [h0', zero_add] at hchain
      have hchain2 := mutualInfoRV_prod_right_eq_add hY1 hY0 hY1
      have hswap_mi : mutualInfoRV Y1 (fun ω ↦ (Y1 ω, Y0 ω)) P =
          mutualInfoRV Y1 (fun ω ↦ (Y0 ω, Y1 ω)) P := by
        refine le_antisymm ?_ ?_
        · change mutualInfoRV (id ∘ Y1) (Prod.swap ∘ fun ω ↦ (Y0 ω, Y1 ω)) P ≤ _
          exact mutualInfoRV_comp_le hY1 (hY0.prodMk hY1) measurable_id measurable_swap
        · change mutualInfoRV (id ∘ Y1) (Prod.swap ∘ fun ω ↦ (Y1 ω, Y0 ω)) P ≤ _
          exact mutualInfoRV_comp_le hY1 (hY1.prodMk hY0) measurable_id measurable_swap
      have hcmi_zero : condMutualInfoRV Y1 Y0 Y1 P = 0 := by
        rw [condMutualInfoRV_comm hY1 hY0 hY1]
        have hind_symm : Y0 ⟂ᵢ[P] fun ω ↦ (Y1 ω, Y1 ω) := by
          rw [hY0_eq, hY1_eq]
          exact hind_sf.comp Measurable.of_discrete (measurable_id.prodMk measurable_id)
        exact condMutualInfoRV_eq_zero_of_indepFun hY0 hY1 hY1 hind_symm
      rw [← hchain, hswap_mi, hchain2, hcmi_zero, add_zero, hY1_diag] at hstep
      exact hstep
    exact le_antisymm h_high h_low
  have hmi_eq : mutualInfoRV M (fun ω i ↦ Y i ω) P = directedInfoFinRV X Y P := by
    refine le_antisymm (mutualInfoRV_le_directedInfoFinRV hM.aemeasurable
      (fun i ↦ (hX i).aemeasurable) (fun i ↦ (hY i).aemeasurable) hmarkov) ?_
    have h_eq : mutualInfoRV M (fun ω ↦ Y 1 ω) P = ENNReal.ofReal (Real.log 2) := by
      rw [show M = Prod.fst from rfl, show (fun ω : Bool × Bool ↦ Y 1 ω) = Prod.fst from rfl,
        mutualInfoRV_def, hfst_diag, mutualInfo_diagonalBoolMeasure]
    rw [hdi, ← h_eq]
    exact mutualInfoRV_comp_le (f := id) (g := fun g : Fin 2 → Bool ↦ g 1) hM.aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hY i).aemeasurable) measurable_id (measurable_pi_apply 1)
  refine ⟨P, inferInstance, M, X, Y, hM, hX, hY, hmarkov, ?_, ?_, hmi_eq⟩
  · rw [hdi, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [hdi]
    exact ENNReal.ofReal_ne_top

private lemma qaryEntropy_three_two_inv :
    Real.qaryEntropy 3 (2⁻¹ : ℝ) = (2⁻¹ : ℝ) * Real.log 2 + Real.binEntropy 2⁻¹ := by
  let g : ℝ → ℝ := fun x ↦ Real.qaryEntropy 3 x - (x * Real.log 2 + Real.binEntropy x)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hd : ∀ x : ℝ, x ∈ interior (Set.Icc (0 : ℝ) 2⁻¹) → HasDerivAt g 0 x := by
    intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : x ≠ 1 := (hx.2.trans (by norm_num)).ne
    have h3 : HasDerivAt (fun y : ℝ ↦ y * Real.log 2) (1 * Real.log 2) x :=
      (hasDerivAt_id x).mul_const _
    have hq := Real.hasDerivAt_qaryEntropy (q := 3) hx0 hx1
    have hb := Real.hasDerivAt_binEntropy hx0 hx1
    have hsub := hq.sub (h3.add hb)
    convert hsub using 1
    norm_num
    ring
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc (0 : ℝ) 2⁻¹)) := fun z hz ↦
    (hd z hz).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 2⁻¹) hg.continuousOn hdiff
    fun z hz ↦ (hd z hz).deriv.ge
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 2⁻¹) hg.continuousOn hdiff
    fun z hz ↦ (hd z hz).deriv.le
  have h02 : g 2⁻¹ = g 0 := le_antisymm
    (ha ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))
    (hm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h02
  dsimp only [g] at h02
  linarith

/-- **Sharp feedback Fano witness**: on `Fin 3 × Fin 3` with horizon $n = 1$ and uniform prior on
`Fin 3`, there exist a causal channel and estimator with nontrivial error probability
$p_e = 1/2 \in (0, 1)$, finite positive directed information, and exact equality in
`log_card_sub_toReal_directedInfoFinRV_le_qaryEntropy`. -/
theorem exists_fin_three_directedInfoFinRV_fano_eq :
    ∃ (P : Measure (Fin 3 × Fin 3)) (_ : IsProbabilityMeasure P)
      (M : Fin 3 × Fin 3 → Fin 3)
      (X : Fin 1 → Fin 3 × Fin 3 → Fin 3) (Y : Fin 1 → Fin 3 × Fin 3 → Fin 3)
      (gHat : (Fin 1 → Fin 3) → Fin 3),
      Measurable M ∧ (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧ Measurable gHat ∧
      (∀ m : Fin 3, P.real (M ⁻¹' {m}) = (Fintype.card (Fin 3) : ℝ)⁻¹) ∧
      (∀ i : Fin 1, condMutualInfoRV M (Y i)
        (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
          fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0) ∧
      0 < P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω} ∧
      P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω} < 1 ∧
      directedInfoFinRV X Y P ≠ ∞ ∧
      Real.log (Fintype.card (Fin 3)) - (directedInfoFinRV X Y P).toReal =
        Real.qaryEntropy (Fintype.card (Fin 3))
          (P.real {ω | gHat (fun i ↦ Y i ω) ≠ M ω}) := by
  have hne : ((0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2) ∧
      ((2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1) := by decide
  let w : Fin 3 × Fin 3 → ℝ := fun z ↦ if z.1 = z.2 then 6⁻¹ else 12⁻¹
  have hw_nn : ∀ z, 0 ≤ w z := fun z ↦ by dsimp [w]; split_ifs <;> positivity
  have hw_sum : ∑ z : Fin 3 × Fin 3, ENNReal.ofReal (w z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hw_nn z, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, w, ↓reduceIte, hne]; norm_num
  let P : Measure (Fin 3 × Fin 3) := (PMF.ofFintype (fun z ↦ ENNReal.ofReal (w z)) hw_sum).toMeasure
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have : IsFiniteMeasure P := inferInstance
  let M : Fin 3 × Fin 3 → Fin 3 := Prod.fst
  let X : Fin 1 → Fin 3 × Fin 3 → Fin 3 := fun _ ↦ Prod.fst
  let Y : Fin 1 → Fin 3 × Fin 3 → Fin 3 := fun _ ↦ Prod.snd
  let gHat : (Fin 1 → Fin 3) → Fin 3 := fun y ↦ y 0
  have hsing : ∀ i j : Fin 3, P.real {(i, j)} = if i = j then (6 : ℝ)⁻¹ else (12 : ℝ)⁻¹ :=
    fun i j ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn (i, j))]
  have hreal_sum : ∀ s : Set (Fin 3 × Fin 3),
      P.real s = ∑ z : Fin 3 × Fin 3, s.indicator (fun a ↦ P.real {a}) z := fun s ↦ by
    classical
    conv_lhs => rw [show s = ((Finset.univ.filter (· ∈ s) : Finset (Fin 3 × Fin 3)) :
        Set (Fin 3 × Fin 3)) by ext z; simp]
    rw [Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ ↦ by
      by_cases hz : z ∈ s <;> simp [hz, Measure.real]
  have hunif : ∀ m : Fin 3, P.real (M ⁻¹' {m}) = (Fintype.card (Fin 3) : ℝ)⁻¹ := fun m ↦ by
    rw [hreal_sum, Fintype.sum_prod_type, Fintype.card_fin]
    fin_cases m <;> simp [M, Fin.sum_univ_three, hsing, hne] <;> norm_num
  have hsnd : ∀ j : Fin 3, P.snd.real {j} = (3 : ℝ)⁻¹ := fun j ↦ by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton j), ← Measure.real, hreal_sum,
      Fintype.sum_prod_type]
    fin_cases j <;> simp [Fin.sum_univ_three, hsing, hne] <;> norm_num
  have herr : P.real {ω : Fin 3 × Fin 3 | gHat (fun i ↦ Y i ω) ≠ M ω} = 2⁻¹ := by
    rw [hreal_sum, Fintype.sum_prod_type]
    simp [gHat, Y, M, Fin.sum_univ_three, hsing, hne]
    norm_num
  have hmarkov : ∀ i : Fin 1, condMutualInfoRV M (Y i)
      (fun ω ↦ (fun j : Fin (i + 1) ↦ X (j.castLE i.isLt) ω,
        fun j : Fin i ↦ Y (j.castLE i.isLt.le) ω)) P = 0 := by
    intro i
    fin_cases i
    let g : ((Fin 1 → Fin 3) × (Fin 0 → Fin 3)) × Unit → Fin 3 := fun p ↦ p.1.1 0
    have hM_eq : M = fun ω ↦ g ((fun (j : Fin 1) ↦ X (j.castLE (by decide)) ω,
        fun (j : Fin 0) ↦ Y (j.castLE (by decide)) ω), ()) := rfl
    rw [condMutualInfoRV_comm measurable_fst.aemeasurable measurable_snd.aemeasurable
      AEMeasurable.of_discrete]
    change condMutualInfoRV (Y 0) M _ P = 0
    rw [hM_eq]
    exact condMutualInfoRV_eq_zero_of_indepFun_of_comp measurable_snd.aemeasurable
      AEMeasurable.of_discrete aemeasurable_const Measurable.of_discrete (indepFun_const_left () _)
  have hdi_eq : directedInfoFinRV X Y P = mutualInfoRV Prod.fst Prod.snd P :=
    directedInfoFinRV_one X Y P measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hdi_ne_top : directedInfoFinRV X Y P ≠ ∞ :=
    directedInfoFinRV_ne_top_of_fintype (fun _ ↦ measurable_fst.aemeasurable)
      (fun _ ↦ measurable_snd.aemeasurable)
  refine ⟨P, inferInstance, M, X, Y, gHat, measurable_fst, fun _ ↦ measurable_fst,
    fun _ ↦ measurable_snd, Measurable.of_discrete, hunif, hmarkov, ?_, ?_, hdi_ne_top, ?_⟩
  · rw [herr]; norm_num
  · rw [herr]; norm_num
  · have hunif' : ∀ m : Fin 3, (P.map M) {m} = (Fintype.card (Fin 3) : ℝ≥0∞)⁻¹ := fun m ↦ by
      rw [Measure.map_apply measurable_fst (measurableSet_singleton m),
        ← ENNReal.ofReal_toReal (measure_ne_top P (M ⁻¹' {m})), ← Measure.real, hunif m,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (by decide)), ENNReal.ofReal_natCast]
    have hsh : shannonEntropyRVReal Prod.fst P = Real.log (Fintype.card (Fin 3)) := by
      rw [shannonEntropyRVReal_def]
      exact (shannonEntropyReal_eq_log_card_iff (P.map Prod.fst)).2 hunif'
    rw [hdi_eq, toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hsh, sub_sub_cancel, condEntropyRVReal_def,
      show P.map (fun ω : Fin 3 × Fin 3 ↦ (ω.1, ω.2)) = P from Measure.map_id,
      condEntropyReal_def, herr, Fintype.card_fin, qaryEntropy_three_two_inv,
      Real.binEntropy_two_inv]
    simp only [Fin.sum_univ_three, hsnd, hsing, hne, ↓reduceIte]
    rw [show ((3 : ℝ)⁻¹ / (6 : ℝ)⁻¹) = 2 by norm_num,
      show ((3 : ℝ)⁻¹ / (12 : ℝ)⁻¹) = 4 by norm_num,
      show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]
    ring

end Witnesses

end InformationTheory

end
