module

public import PaperLib.Probability.Control.SemiMarkov.Evaluation

/-!
# SMDP Bellman Operators, Monotone Value Iteration, and Contraction Bounds

This module develops the dynamic-programming optimality theory of countable-state discounted
semi-Markov decision processes (SMDPs) built on
`PaperLib.Probability.Control.SemiMarkov.Evaluation`. We define the extended-real action, policy,
and optimality Bellman operators together with the value-iteration sequence on `S → ℝ≥0∞`, prove
upward order-continuity and the stationary policy comparison principle, establish monotone value
iteration convergence, the Bellman optimality equation, and existence of optimal deterministic
stationary policies, and derive supremum-norm contraction bounds, bounded fixed-point uniqueness,
greedy policy suboptimality bounds, and action-gap exact optimality.

## Main declarations

* `PaperLib.ProbabilityTheory.smdpActionBellman`,
  `PaperLib.ProbabilityTheory.smdpPolicyBellmanOp`,
  `PaperLib.ProbabilityTheory.smdpBellmanOp`, `PaperLib.ProbabilityTheory.smdpValueIter`:
  extended-real SMDP Bellman operators and value-iteration sequence on `S → ℝ≥0∞`.
* `PaperLib.ProbabilityTheory.tendsto_smdpPolicyBellmanOp_of_monotone`,
  `PaperLib.ProbabilityTheory.tendsto_smdpBellmanOp_of_monotone`,
  `PaperLib.ProbabilityTheory.smdpTruncCost_stationary_le_of_policyBellmanOp_le`,
  `PaperLib.ProbabilityTheory.smdpCost_le_of_policyBellmanOp_le`: upward continuity of Bellman
  operators and stationary policy comparison principle.
* `PaperLib.ProbabilityTheory.smdpValueIter_le_smdpTruncCost`,
  `PaperLib.ProbabilityTheory.smdpValueIter_le_smdpValue`,
  `PaperLib.ProbabilityTheory.smdpValue_eq_iSup_smdpValueIter`,
  `PaperLib.ProbabilityTheory.tendsto_smdpValueIter_smdpValue`,
  `PaperLib.ProbabilityTheory.smdpValue_eq_smdpBellmanOp`,
  `PaperLib.ProbabilityTheory.smdpValue_le_of_smdpBellmanOp_le`,
  `PaperLib.ProbabilityTheory.isOptimalSMDPPolicy_stationary_iff`,
  `PaperLib.ProbabilityTheory.exists_isOptimalSMDPPolicy_stationary`: monotone value iteration
  convergence, Bellman optimality equation, leastness, and existence of optimal stationary
  policies.
* `PaperLib.ProbabilityTheory.smdpActionBellman_le_add_mul`,
  `PaperLib.ProbabilityTheory.smdpBellmanOp_le_add_mul`,
  `PaperLib.ProbabilityTheory.smdpValueIter_le_ofReal_div`,
  `PaperLib.ProbabilityTheory.smdpValue_le_ofReal_div`,
  `PaperLib.ProbabilityTheory.smdpValue_eq_of_bdd_fixed_point`,
  `PaperLib.ProbabilityTheory.smdpValueIter_succ_le_add_pow`,
  `PaperLib.ProbabilityTheory.smdpValue_le_smdpValueIter_add_pow`,
  `PaperLib.ProbabilityTheory.smdpCost_greedy_le_add`,
  `PaperLib.ProbabilityTheory.smdpCost_greedy_sub_smdpValue_le`,
  `PaperLib.ProbabilityTheory.isOptimalSMDPPolicy_of_greedy_action_gap`: supremum-norm
  contraction, bounded fixed-point uniqueness, geometric convergence, greedy suboptimality, and
  action-gap exact optimality.

## References

* M. L. Puterman, *Markov Decision Processes*, Wiley (1994), DOI `10.1002/9780470316887`.
* N. Limnios and G. Oprişan, *Semi-Markov Processes and Reliability*, Birkhäuser Boston (2001),
  DOI `10.1007/978-1-4612-0161-8`.
* Y. Huang and X. Guo, *Finite horizon semi-Markov decision processes with application to
  maintenance systems*, European Journal of Operational Research (2011), zbMATH `1237.90249`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Preorder Set _root_.ProbabilityTheory
open scoped ENNReal NNReal _root_.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

universe u

/-! ### 1. Extended-real Bellman operators and value iteration sequence -/

section BellmanOperators

variable {S α : Type u}

/-- Single-action extended-real SMDP Bellman backup at state `i` and admissible action `a ∈ adm i`,
evaluating `ofReal (c(i, a) * τ_β(i, a)) + ∑' j, ofReal (q_β(j | i, a)) * u j`. -/
def smdpActionBellman {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) (u : S → ℝ≥0∞) (i : S) {a : α} (ha : a ∈ adm i) : ℝ≥0∞ :=
  ENNReal.ofReal (c i a * smdpSurvivalIntegral Q β i a) +
    ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * u j

/-- Unfolding formula for `smdpActionBellman`. -/
theorem smdpActionBellman_def {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) (u : S → ℝ≥0∞) (i : S)
    {a : α} (ha : a ∈ adm i) :
    smdpActionBellman hQ c β u i ha =
      ENNReal.ofReal (c i a * smdpSurvivalIntegral Q β i a) +
        ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * u j := by rfl

/-- Evaluation of `smdpActionBellman` on the zero continuation function `0 : S → ℝ≥0∞`. -/
@[simp, grind =] theorem smdpActionBellman_zero_fn {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ)
    (i : S) {a : α} (ha : a ∈ adm i) :
    smdpActionBellman hQ c β 0 i ha = ENNReal.ofReal (c i a * smdpSurvivalIntegral Q β i a) := by
  simp [smdpActionBellman_def]

private lemma smdpActionBellman_congr_action {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) (u : S → ℝ≥0∞) (i : S)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ adm i) (ha₂ : a₂ ∈ adm i) (h : a₁ = a₂) :
    smdpActionBellman hQ c β u i ha₁ = smdpActionBellman hQ c β u i ha₂ := by
  subst h
  rfl

/-- Monotonicity of `smdpActionBellman` in the continuation value function `u : S → ℝ≥0∞`. -/
theorem monotone_smdpActionBellman {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) (i : S) {a : α} (ha : a ∈ adm i) :
    Monotone (fun u : S → ℝ≥0∞ ↦ smdpActionBellman hQ c β u i ha) := fun _ _ huv ↦
  add_le_add_right (tsum_le_tsum fun j ↦ mul_le_mul_right (huv j) _) _

/-- Upward order-continuity of `smdpActionBellman` along any monotone pointwise-convergent
sequence `u_n ↑ u_lim` in `S → ℝ≥0∞`. -/
theorem tendsto_smdpActionBellman_of_monotone {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) (i : S) {a : α} (ha : a ∈ adm i)
    {u : ℕ → S → ℝ≥0∞} {u_lim : S → ℝ≥0∞} (hmono : Monotone u)
    (htend : ∀ j : S, Tendsto (fun n ↦ u n j) atTop (𝓝 (u_lim j))) :
    Tendsto (fun n ↦ smdpActionBellman hQ c β (u n) i ha) atTop
      (𝓝 (smdpActionBellman hQ c β u_lim i ha)) := by
  have hu_eq : ∀ j : S, u_lim j = ⨆ n : ℕ, u n j := fun j ↦
    tendsto_nhds_unique (htend j) (tendsto_atTop_iSup fun _ _ hnm ↦ hmono hnm j)
  have hbell_eq : smdpActionBellman hQ c β u_lim i ha =
      ⨆ n : ℕ, smdpActionBellman hQ c β (u n) i ha := by
    simp_rw [smdpActionBellman_def, hu_eq, ENNReal.mul_iSup]
    have htsum_sup : (∑' j : S, ⨆ n : ℕ, ENNReal.ofReal (smdpLaplace hQ β j i ha) * u n j) =
        ⨆ n : ℕ, ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * u n j := by
      simp_rw [tsum_eq_iSup_sum]
      rw [iSup_comm]
      congr 1 with F
      exact ENNReal.finsetSum_iSup_of_monotone
        (fun j _ _ hnm ↦ mul_le_mul_right (hmono hnm j) _)
    rw [htsum_sup, ENNReal.add_iSup]
  rw [hbell_eq]
  exact tendsto_atTop_iSup fun _ _ hnm ↦ monotone_smdpActionBellman hQ c β i ha (hmono hnm)

/-- Policy Bellman operator `T_f u(i) = smdpActionBellman hQ c β u i (hf i)` for a stationary
admissible selector `f : S → α`. -/
def smdpPolicyBellmanOp {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) {f : S → α} (hf : ∀ i, f i ∈ adm i)
    (u : S → ℝ≥0∞) (i : S) : ℝ≥0∞ :=
  smdpActionBellman hQ c β u i (hf i)

/-- Function-level unfolding formula for `smdpPolicyBellmanOp`. -/
theorem smdpPolicyBellmanOp_def {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) {f : S → α} (hf : ∀ i, f i ∈ adm i)
    (u : S → ℝ≥0∞) :
    smdpPolicyBellmanOp hQ c β hf u = fun i ↦ smdpActionBellman hQ c β u i (hf i) := by rfl

/-- Pointwise evaluation of `smdpPolicyBellmanOp` as `smdpActionBellman`. -/
@[grind =] theorem smdpPolicyBellmanOp_apply {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ)
    {f : S → α} (hf : ∀ i, f i ∈ adm i) (u : S → ℝ≥0∞) (i : S) :
    smdpPolicyBellmanOp hQ c β hf u i = smdpActionBellman hQ c β u i (hf i) := by rfl

/-- Action congruence for `smdpPolicyBellmanOp` at a state `i` where `f₁ i = f₂ i`. -/
theorem smdpPolicyBellmanOp_congr {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ)
    {f₁ f₂ : S → α} (hf₁ : ∀ j, f₁ j ∈ adm j) (hf₂ : ∀ j, f₂ j ∈ adm j)
    (u : S → ℝ≥0∞) {i : S} (h : f₁ i = f₂ i) :
    smdpPolicyBellmanOp hQ c β hf₁ u i = smdpPolicyBellmanOp hQ c β hf₂ u i :=
  smdpActionBellman_congr_action hQ c β u i (hf₁ i) (hf₂ i) h

/-- Monotonicity of `smdpPolicyBellmanOp hQ c β hf` on `S → ℝ≥0∞`. -/
theorem monotone_smdpPolicyBellmanOp {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) {f : S → α} (hf : ∀ i, f i ∈ adm i) :
    Monotone (smdpPolicyBellmanOp hQ c β hf) := fun _ _ huv i ↦
  monotone_smdpActionBellman hQ c β i (hf i) huv

/-- Upward order-continuity of `smdpPolicyBellmanOp` along monotone pointwise-convergent sequences
in `S → ℝ≥0∞`. -/
theorem tendsto_smdpPolicyBellmanOp_of_monotone {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) {f : S → α} (hf : ∀ i, f i ∈ adm i)
    (i : S) {u : ℕ → S → ℝ≥0∞} {u_lim : S → ℝ≥0∞} (hmono : Monotone u)
    (htend : ∀ j : S, Tendsto (fun n ↦ u n j) atTop (𝓝 (u_lim j))) :
    Tendsto (fun n ↦ smdpPolicyBellmanOp hQ c β hf (u n) i) atTop
      (𝓝 (smdpPolicyBellmanOp hQ c β hf u_lim i)) :=
  tendsto_smdpActionBellman_of_monotone hQ c β i (hf i) hmono htend

/-- Extended-real SMDP Bellman optimality operator
`T u(i) = ⨅ a ∈ adm i, smdpActionBellman hQ c β u i ha` on `S → ℝ≥0∞`. -/
def smdpBellmanOp {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) (u : S → ℝ≥0∞) (i : S) : ℝ≥0∞ :=
  ⨅ (a : α) (ha : a ∈ adm i), smdpActionBellman hQ c β u i ha

/-- Unfolding formula for `smdpBellmanOp`. -/
theorem smdpBellmanOp_def {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) (u : S → ℝ≥0∞) :
    smdpBellmanOp hQ c β u =
      fun i ↦ ⨅ (a : α) (ha : a ∈ adm i), smdpActionBellman hQ c β u i ha := by rfl

/-- The optimality Bellman operator is bounded above by every action backup `a ∈ adm i`. -/
theorem smdpBellmanOp_le_smdpActionBellman {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) (u : S → ℝ≥0∞) (i : S)
    {a : α} (ha : a ∈ adm i) :
    smdpBellmanOp hQ c β u i ≤ smdpActionBellman hQ c β u i ha :=
  iInf₂_le a ha

/-- The optimality Bellman operator is bounded above by every stationary policy Bellman operator
`smdpPolicyBellmanOp hQ c β hf`. -/
theorem smdpBellmanOp_le_smdpPolicyBellmanOp {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) {f : S → α} (hf : ∀ i, f i ∈ adm i)
    (u : S → ℝ≥0∞) (i : S) :
    smdpBellmanOp hQ c β u i ≤ smdpPolicyBellmanOp hQ c β hf u i :=
  smdpBellmanOp_le_smdpActionBellman hQ c β u i (hf i)

/-- Monotonicity of `smdpBellmanOp hQ c β` on `S → ℝ≥0∞`. -/
theorem monotone_smdpBellmanOp {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) :
    Monotone (smdpBellmanOp hQ c β) := fun _ _ huv i ↦
  iInf₂_mono fun _ ha ↦ monotone_smdpActionBellman hQ c β i ha huv

/-- When `adm i` is nonempty and finite, `smdpBellmanOp hQ c β u i` is attained by some admissible
action `a ∈ adm i`. -/
theorem exists_attains_smdpBellmanOp {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) (u : S → ℝ≥0∞) (i : S)
    (hne : (adm i).Nonempty) (hfin : (adm i).Finite) :
    ∃ (a : α) (ha : a ∈ adm i), smdpBellmanOp hQ c β u i = smdpActionBellman hQ c β u i ha := by
  classical
  let _ : Fintype (adm i) := hfin.fintype
  have hne_univ : (Finset.univ : Finset (adm i)).Nonempty :=
    ⟨⟨hne.some, hne.some_mem⟩, Finset.mem_univ _⟩
  obtain ⟨⟨a, ha⟩, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (adm i))
    (fun x ↦ smdpActionBellman hQ c β u i x.2) hne_univ
  refine ⟨a, ha, le_antisymm (smdpBellmanOp_le_smdpActionBellman hQ c β u i ha) ?_⟩
  exact le_iInf₂ fun b hb ↦ hmin ⟨b, hb⟩ (Finset.mem_univ _)

/-- When every admissible action set is nonempty and finite (on discrete measurable `S`), there
exists a greedy stationary selector `f` attaining `smdpBellmanOp hQ c β u` everywhere. -/
theorem exists_greedy_stationary_of_finite [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace α] {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) (u : S → ℝ≥0∞)
    (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite) :
    ∃ (f : S → α) (hf : IsSMDPStationary adm f),
      ∀ i : S, smdpPolicyBellmanOp hQ c β hf.mem_adm u i = smdpBellmanOp hQ c β u i := by
  have hex : ∀ i : S, ∃ (a : α) (ha : a ∈ adm i),
      smdpBellmanOp hQ c β u i = smdpActionBellman hQ c β u i ha :=
    fun i ↦ exists_attains_smdpBellmanOp hQ c β u i (hadm i) (hadm_fin i)
  choose f hf_mem hf_eq using hex
  exact ⟨f, IsSMDPStationary.of_discrete hf_mem, fun i ↦ (hf_eq i).symm⟩

/-- Upward order-continuity of `smdpBellmanOp` at `i` along monotone pointwise-convergent
sequences when `adm i` is nonempty and finite. -/
theorem tendsto_smdpBellmanOp_of_monotone {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) (i : S)
    (hne : (adm i).Nonempty) (hfin : (adm i).Finite)
    {u : ℕ → S → ℝ≥0∞} {u_lim : S → ℝ≥0∞} (hmono : Monotone u)
    (htend : ∀ j : S, Tendsto (fun n ↦ u n j) atTop (𝓝 (u_lim j))) :
    Tendsto (fun n ↦ smdpBellmanOp hQ c β (u n) i) atTop
      (𝓝 (smdpBellmanOp hQ c β u_lim i)) := by
  classical
  have hle_lim : ∀ n : ℕ, u n ≤ u_lim := fun n j ↦
    ge_of_tendsto (htend j) (eventually_atTop.mpr ⟨n, fun m hm ↦ hmono hm j⟩)
  have hsup_le : (⨆ n : ℕ, smdpBellmanOp hQ c β (u n) i) ≤ smdpBellmanOp hQ c β u_lim i :=
    iSup_le fun n ↦ monotone_smdpBellmanOp hQ c β (hle_lim n) i
  have hatt : ∀ n : ℕ, ∃ a : adm i,
      smdpBellmanOp hQ c β (u n) i = smdpActionBellman hQ c β (u n) i a.2 := fun n ↦ by
    obtain ⟨a, ha, heq⟩ := exists_attains_smdpBellmanOp hQ c β (u n) i hne hfin
    exact ⟨⟨a, ha⟩, heq⟩
  choose a_seq ha_seq using hatt
  let _ : Fintype (adm i) := hfin.fintype
  have hfreq : ∃ a_star : adm i, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ a_seq n = a_star := by
    by_contra hnone
    push Not at hnone
    choose N_fn hN_fn using hnone
    let M : ℕ := Finset.univ.sup N_fn
    exact hN_fn (a_seq M) M (Finset.le_sup (Finset.mem_univ (a_seq M))) rfl
  obtain ⟨⟨a_star, ha_star⟩, hinf⟩ := hfreq
  have haction_le : ∀ N : ℕ,
      smdpActionBellman hQ c β (u N) i ha_star ≤ ⨆ n : ℕ, smdpBellmanOp hQ c β (u n) i := by
    intro N
    obtain ⟨n, hNn, hn_eq⟩ := hinf N
    have h1 : smdpActionBellman hQ c β (u N) i ha_star ≤
        smdpActionBellman hQ c β (u n) i ha_star :=
      monotone_smdpActionBellman hQ c β i ha_star (hmono hNn)
    have h2 : smdpActionBellman hQ c β (u n) i ha_star = smdpBellmanOp hQ c β (u n) i := by
      have hact := ha_seq n
      rw [hn_eq] at hact
      exact hact.symm
    exact (h1.trans_eq h2).trans (le_iSup (fun k ↦ smdpBellmanOp hQ c β (u k) i) n)
  have ht_act := tendsto_smdpActionBellman_of_monotone hQ c β i ha_star hmono htend
  have hlim_le : smdpBellmanOp hQ c β u_lim i ≤ ⨆ n : ℕ, smdpBellmanOp hQ c β (u n) i :=
    (smdpBellmanOp_le_smdpActionBellman hQ c β u_lim i ha_star).trans
      (le_of_tendsto ht_act (Eventually.of_forall haction_le))
  rw [le_antisymm hlim_le hsup_le]
  exact tendsto_atTop_iSup fun _ _ hnm ↦ monotone_smdpBellmanOp hQ c β (hmono hnm) i

/-- Zero-indexed value iteration sequence `U^*_0 = T(0)` and `U^*_{n+1} = T(U^*_n)`. -/
def smdpValueIter {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) : ℕ → S → ℝ≥0∞
  | 0 => smdpBellmanOp hQ c β 0
  | n + 1 => smdpBellmanOp hQ c β (smdpValueIter hQ c β n)

/-- Zero-th iterate `U^*_0 = T(0)` of `smdpValueIter`. -/
@[simp, grind =] theorem smdpValueIter_zero {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) :
    smdpValueIter hQ c β 0 = smdpBellmanOp hQ c β 0 := by rfl

/-- Successor iterate `U^*_{n+1} = T(U^*_n)` of `smdpValueIter`. -/
@[simp, grind =] theorem smdpValueIter_succ {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) (n : ℕ) :
    smdpValueIter hQ c β (n + 1) = smdpBellmanOp hQ c β (smdpValueIter hQ c β n) := by rfl

/-- Monotonicity of `n ↦ smdpValueIter hQ c β n` in `S → ℝ≥0∞`. -/
theorem monotone_smdpValueIter {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) :
    Monotone (smdpValueIter hQ c β) :=
  monotone_nat_of_le_succ fun n ↦ by
    induction n with
    | zero => exact monotone_smdpBellmanOp hQ c β bot_le
    | succ m ih => exact monotone_smdpBellmanOp hQ c β ih

end BellmanOperators

/-! ### 2. Comparison principle, monotone value iteration, and Bellman optimality -/

section ComparisonAndValueIteration

variable {S α : Type u} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- **Truncated stationary comparison lemma**: if `T_f u ≤ u` pointwise for a stationary selector
`f`, then `U_n^f ≤ u` pointwise for all horizons `n : ℕ`. -/
theorem smdpTruncCost_stationary_le_of_policyBellmanOp_le {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) {β : ℝ} (hβ : 0 < β)
    {f : S → α} (hf : IsSMDPStationary adm f) {u : S → ℝ≥0∞}
    (hu : ∀ i : S, smdpPolicyBellmanOp hQ c β hf.mem_adm u i ≤ u i) :
    ∀ (n : ℕ) (i : S), smdpTruncCost hQ c β hf.isSMDPPolicy n i ≤ u i := by
  intro n
  induction n with
  | zero =>
    intro i
    rw [smdpTruncCost_stationary_zero hQ c hβ hf i]
    have h0 : smdpPolicyBellmanOp hQ c β hf.mem_adm 0 i =
        ENNReal.ofReal (c i (f i) * smdpSurvivalIntegral Q β i (f i)) := by
      rw [smdpPolicyBellmanOp_apply, smdpActionBellman_zero_fn]
    rw [← h0]
    exact (monotone_smdpPolicyBellmanOp hQ c β hf.mem_adm bot_le i).trans (hu i)
  | succ n ih =>
    intro i
    rw [smdpTruncCost_stationary_succ hQ c hβ hf n i]
    change smdpPolicyBellmanOp hQ c β hf.mem_adm
        (smdpTruncCost hQ c β hf.isSMDPPolicy n) i ≤ u i
    exact (monotone_smdpPolicyBellmanOp hQ c β hf.mem_adm ih i).trans (hu i)

/-- **Stationary policy comparison principle**: under uniform regularity, `0 < β`, and `0 ≤ c`,
`T_f u ≤ u` pointwise implies `U^f ≤ u` pointwise on `S`. -/
theorem smdpCost_le_of_policyBellmanOp_le {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q) {c : S → α → ℝ} {β : ℝ}
    (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a) {f : S → α} (hf : IsSMDPStationary adm f)
    {u : S → ℝ≥0∞} (hu : ∀ i : S, smdpPolicyBellmanOp hQ c β hf.mem_adm u i ≤ u i) :
    ∀ i : S, smdpCost hQ c β hf.isSMDPPolicy i ≤ u i := fun i ↦ by
  rw [smdpCost_eq_iSup_smdpTruncCost hQ hreg hβ hc hf.isSMDPPolicy i]
  exact iSup_le fun n ↦ smdpTruncCost_stationary_le_of_policyBellmanOp_le hQ c hβ hf hu n i

/-- Every value-iteration iterate `U^*_n(i)` is a lower bound on the truncated cost `U_n^π(i)` for
every admissible history-dependent policy `π`. -/
theorem smdpValueIter_le_smdpTruncCost {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) {β : ℝ} (hβ : 0 < β)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (n : ℕ) (i : S) :
    smdpValueIter hQ c β n i ≤ smdpTruncCost hQ c β hπ n i := by
  induction n generalizing π i with
  | zero =>
    rw [smdpValueIter_zero, smdpTruncCost_zero hQ c hβ hπ i]
    exact (smdpBellmanOp_le_smdpActionBellman hQ c β 0 i (hπ.mem_adm 0 i)).trans_eq
      (smdpActionBellman_zero_fn hQ c β i (hπ.mem_adm 0 i))
  | succ n ih =>
    have ha0 : π 0 i ∈ adm i := hπ.mem_adm 0 i
    rw [smdpValueIter_succ, smdpTruncCost_succ hQ c hβ hπ n i]
    refine (smdpBellmanOp_le_smdpActionBellman hQ c β
      (smdpValueIter hQ c β n) i ha0).trans ?_
    rw [smdpActionBellman_def]
    refine add_le_add_right (tsum_le_tsum fun j ↦ ?_) _
    have hrow : (IsSMDPKernel.row hQ i ha0).sojournMeasure j i =
        (hQ.row i ha0).sojournMeasure j i := rfl
    rw [← lintegral_sojournMeasure_exp_eq_ofReal_smdpLaplace hQ hβ.le j i ha0,
      ← lintegral_mul_const _ (by fun_prop), hrow]
    exact lintegral_mono fun t ↦
      mul_le_mul_right (ih (hπ.smdpShiftedPolicy i t j) j) _

/-- Under uniform regularity, `0 < β`, and `0 ≤ c`, every value-iteration iterate `U^*_n(i)` lies
below the optimal value `U^*(i)`. -/
theorem smdpValueIter_le_smdpValue {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q) {c : S → α → ℝ} {β : ℝ}
    (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a) (n : ℕ) (i : S) :
    smdpValueIter hQ c β n i ≤ smdpValue hQ c β i := by
  rw [smdpValue_def]
  refine le_iInf₂ fun π hπ ↦ ?_
  refine (smdpValueIter_le_smdpTruncCost hQ c hβ hπ n i).trans ?_
  rw [smdpCost_eq_iSup_smdpTruncCost hQ hreg hβ hc hπ i]
  exact le_iSup (fun k ↦ smdpTruncCost hQ c β hπ k i) n

/-- **Supremum value-iteration characterization**: under uniform regularity, nonempty finite action
sets, `0 < β`, and `0 ≤ c`, `U^*(i) = ⨆ n, U^*_n(i)`. -/
theorem smdpValue_eq_iSup_smdpValueIter {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a) (i : S) :
    smdpValue hQ c β i = ⨆ n : ℕ, smdpValueIter hQ c β n i := by
  let u_inf : S → ℝ≥0∞ := fun j ↦ ⨆ n : ℕ, smdpValueIter hQ c β n j
  have htend_u : ∀ j : S, Tendsto (fun n : ℕ ↦ smdpValueIter hQ c β n j) atTop (𝓝 (u_inf j)) :=
    fun j ↦ tendsto_atTop_iSup fun _ _ hnm ↦ monotone_smdpValueIter hQ c β hnm j
  have hfix : ∀ j : S, smdpBellmanOp hQ c β u_inf j = u_inf j := fun j ↦ by
    have ht1 : Tendsto (fun n : ℕ ↦ smdpBellmanOp hQ c β (smdpValueIter hQ c β n) j) atTop
        (𝓝 (smdpBellmanOp hQ c β u_inf j)) :=
      tendsto_smdpBellmanOp_of_monotone hQ c β j (hadm j) (hadm_fin j)
        (monotone_smdpValueIter hQ c β) htend_u
    have ht2 : Tendsto (fun n : ℕ ↦ smdpBellmanOp hQ c β (smdpValueIter hQ c β n) j) atTop
        (𝓝 (u_inf j)) := by
      simp_rw [← smdpValueIter_succ]
      exact (htend_u j).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique ht1 ht2
  obtain ⟨f, hf, hgreedy⟩ := exists_greedy_stationary_of_finite hQ c β u_inf hadm hadm_fin
  have hcost_le : ∀ j : S, smdpCost hQ c β hf.isSMDPPolicy j ≤ u_inf j :=
    smdpCost_le_of_policyBellmanOp_le hQ hreg hβ hc hf
      (fun j ↦ (hgreedy j).trans_le (hfix j).le)
  have hinf_le : u_inf i ≤ smdpValue hQ c β i :=
    iSup_le fun n ↦ smdpValueIter_le_smdpValue hQ hreg hβ hc n i
  exact le_antisymm ((smdpValue_le_smdpCost hQ c β hf.isSMDPPolicy i).trans (hcost_le i)) hinf_le

/-- **Monotone value iteration convergence**: under uniform regularity, nonempty finite action
sets, `0 < β`, and `0 ≤ c`, `U^*_n(i) → U^*(i)` as `n → ∞`. -/
theorem tendsto_smdpValueIter_smdpValue {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a) (i : S) :
    Tendsto (fun n : ℕ ↦ smdpValueIter hQ c β n i) atTop (𝓝 (smdpValue hQ c β i)) := by
  rw [smdpValue_eq_iSup_smdpValueIter hQ hreg hadm hadm_fin hβ hc i]
  exact tendsto_atTop_iSup fun _ _ hnm ↦ monotone_smdpValueIter hQ c β hnm i

/-- **Bellman optimality equation**: under uniform regularity, nonempty finite action sets, `0 < β`,
and `0 ≤ c`, `U^*(i) = T(U^*)(i)` for every `i : S`. -/
theorem smdpValue_eq_smdpBellmanOp {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a) (i : S) :
    smdpValue hQ c β i = smdpBellmanOp hQ c β (smdpValue hQ c β) i := by
  have ht1 : Tendsto (fun n : ℕ ↦ smdpBellmanOp hQ c β (smdpValueIter hQ c β n) i) atTop
      (𝓝 (smdpBellmanOp hQ c β (smdpValue hQ c β) i)) :=
    tendsto_smdpBellmanOp_of_monotone hQ c β i (hadm i) (hadm_fin i)
      (monotone_smdpValueIter hQ c β)
      (fun j ↦ tendsto_smdpValueIter_smdpValue hQ hreg hadm hadm_fin hβ hc j)
  have ht2 : Tendsto (fun n : ℕ ↦ smdpBellmanOp hQ c β (smdpValueIter hQ c β n) i) atTop
      (𝓝 (smdpValue hQ c β i)) := by
    simp_rw [← smdpValueIter_succ]
    exact (tendsto_smdpValueIter_smdpValue hQ hreg hadm hadm_fin hβ hc i).comp
      (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht2 ht1

/-- **Leastness of the optimal value function**: `U^*` is the pointwise least super-solution of
`T u ≤ u` in `S → ℝ≥0∞`. -/
theorem smdpValue_le_of_smdpBellmanOp_le {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {u : S → ℝ≥0∞} (hu : ∀ i : S, smdpBellmanOp hQ c β u i ≤ u i) (i : S) :
    smdpValue hQ c β i ≤ u i := by
  have hiter_le : ∀ (n : ℕ) (j : S), smdpValueIter hQ c β n j ≤ u j := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [smdpValueIter_zero]
      exact (monotone_smdpBellmanOp hQ c β bot_le j).trans (hu j)
    | succ n ih =>
      intro j
      rw [smdpValueIter_succ]
      exact (monotone_smdpBellmanOp hQ c β ih j).trans (hu j)
  rw [smdpValue_eq_iSup_smdpValueIter hQ hreg hadm hadm_fin hβ hc i]
  exact iSup_le fun n ↦ hiter_le n i

/-- **Bellman characterization of stationary optimality**: a stationary policy `f` is optimal if
and only if `U^* = T_f U^*` pointwise on `S`. -/
theorem isOptimalSMDPPolicy_stationary_iff {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {f : S → α} (hf : IsSMDPStationary adm f) :
    IsOptimalSMDPPolicy hQ c β hf.isSMDPPolicy ↔
      ∀ i : S, smdpValue hQ c β i =
        smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValue hQ c β) i := by
  rw [isOptimalSMDPPolicy_iff]
  refine ⟨fun hopt i ↦ ?_, fun heq i ↦ ?_⟩
  · have hfun : smdpCost hQ c β hf.isSMDPPolicy = smdpValue hQ c β := funext hopt
    calc
      smdpValue hQ c β i = smdpCost hQ c β hf.isSMDPPolicy i := (hopt i).symm
      _ = smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpCost hQ c β hf.isSMDPPolicy) i := by
        rw [smdpPolicyBellmanOp_apply, smdpActionBellman_def]
        exact smdpCost_stationary_eq hQ hreg hβ hc hf i
      _ = smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValue hQ c β) i := by rw [hfun]
  · exact le_antisymm
      (smdpCost_le_of_policyBellmanOp_le hQ hreg hβ hc hf (fun j ↦ (heq j).symm.le) i)
      (smdpValue_le_smdpCost hQ c β hf.isSMDPPolicy i)

/-- **Existence of an optimal deterministic stationary policy**: under uniform regularity, nonempty
finite action sets, `0 < β`, and `0 ≤ c`, there exists an optimal stationary policy `f`. -/
theorem exists_isOptimalSMDPPolicy_stationary {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a) :
    ∃ (f : S → α) (hf : IsSMDPStationary adm f),
      IsOptimalSMDPPolicy hQ c β hf.isSMDPPolicy := by
  obtain ⟨f, hf, hgreedy⟩ :=
    exists_greedy_stationary_of_finite hQ c β (smdpValue hQ c β) hadm hadm_fin
  refine ⟨f, hf, (isOptimalSMDPPolicy_stationary_iff hQ hreg hβ hc hf).mpr fun i ↦ ?_⟩
  rw [hgreedy i, ← smdpValue_eq_smdpBellmanOp hQ hreg hadm hadm_fin hβ hc i]

end ComparisonAndValueIteration

/-! ### 3. Contraction bounds, fixed-point uniqueness, and greedy suboptimality -/

section ContractionAndGreedySuboptimality

section ContractionHelpers

private lemma smdpContraction_bounds {S α : Type u} {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q) (i : S) {a : α} (ha : a ∈ adm i)
    {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ k, ∀ b ∈ adm k, ∑' j : S, Q δ j k b ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) :
    let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
    0 < γ ∧ γ < 1 ∧ 0 < 1 - γ := by
  have h0 : 0 ≤ ∑' j : S, Q δ j i a := tsum_nonneg fun j ↦ by
    rw [← smdpRow_apply Q i a δ j i]
    exact (hQ.row i ha).nonneg δ j i
  have hε₁ : ε ≤ 1 := by linarith [hreg_const i a ha]
  have hpos : 0 < 1 - ε + ε * Real.exp (-β * (δ : ℝ)) :=
    semiMarkovContraction_pos_of_le_one δ hε hε₁ β
  have hlt : 1 - ε + ε * Real.exp (-β * (δ : ℝ)) < 1 :=
    semiMarkovContraction_lt_one hδ hε hβ
  exact ⟨hpos, hlt, sub_pos.mpr hlt⟩

private lemma smdpContraction_pos_of_witness {S α : Type u} {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q) (i : S) {a : α} (ha : a ∈ adm i)
    (δ : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ k, ∀ b ∈ adm k, ∑' j : S, Q δ j k b ≤ 1 - ε) (β : ℝ) :
    0 < 1 - ε + ε * Real.exp (-β * (δ : ℝ)) := by
  have h0 : 0 ≤ ∑' j : S, Q δ j i a := tsum_nonneg fun j ↦ by
    rw [← smdpRow_apply Q i a δ j i]
    exact (hQ.row i ha).nonneg δ j i
  exact semiMarkovContraction_pos_of_le_one δ hε (by linarith [hreg_const i a ha]) β

end ContractionHelpers

section ActionAndOperatorContraction

variable {S α : Type u} [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- **Action-backup Lipschitz contraction**: if `u ≤ v + ofReal D` pointwise (`0 ≤ D`), then
`smdpActionBellman hQ c β u i ha ≤ smdpActionBellman hQ c β v i ha + ofReal (γ * D)`. -/
theorem smdpActionBellman_le_add_mul {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) {δ : ℝ≥0} {ε : ℝ}
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) {u v : S → ℝ≥0∞} {D : ℝ} (hD : 0 ≤ D)
    (huv : ∀ j : S, u j ≤ v j + ENNReal.ofReal D) (i : S) {a : α} (ha : a ∈ adm i) :
    smdpActionBellman hQ c β u i ha ≤
      smdpActionBellman hQ c β v i ha +
        ENNReal.ofReal ((1 - ε + ε * Real.exp (-β * (δ : ℝ))) * D) := by
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  have hsum : ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * u j ≤
      (∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * v j) + ENNReal.ofReal (γ * D) := by
    calc
      ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * u j
          ≤ ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * (v j + ENNReal.ofReal D) :=
            tsum_le_tsum fun j ↦ mul_le_mul_right (huv j) _
      _ = ∑' j : S, (ENNReal.ofReal (smdpLaplace hQ β j i ha) * v j +
            ENNReal.ofReal (smdpLaplace hQ β j i ha) * ENNReal.ofReal D) := by
            congr 1 with j; exact mul_add _ _ _
      _ = (∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * v j) +
            ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * ENNReal.ofReal D :=
            tsum_add
      _ = (∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * v j) +
            (∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha)) * ENNReal.ofReal D := by
            rw [ENNReal.tsum_mul_right]
      _ = (∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * v j) +
            ENNReal.ofReal (∑' j : S, smdpLaplace hQ β j i ha) * ENNReal.ofReal D := by
            rw [ENNReal.ofReal_tsum_of_nonneg
              (fun j ↦ smdpLaplace_nonneg hQ β j i ha) (summable_smdpLaplace hQ hβ.le i ha)]
      _ ≤ (∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * v j) +
            ENNReal.ofReal γ * ENNReal.ofReal D :=
            add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
              (tsum_smdpLaplace_le_contraction hQ hreg_const hβ i ha)) _) _
      _ = (∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i ha) * v j) + ENNReal.ofReal (γ * D) := by
            rw [← ENNReal.ofReal_mul' hD]
  rw [smdpActionBellman_def, smdpActionBellman_def, add_assoc]
  exact add_le_add_right hsum _

/-- **Optimality-operator Lipschitz contraction**: if `u ≤ v + ofReal D` pointwise (`0 ≤ D`), then
`smdpBellmanOp hQ c β u i ≤ smdpBellmanOp hQ c β v i + ofReal (γ * D)`. -/
theorem smdpBellmanOp_le_add_mul {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) {δ : ℝ≥0} {ε : ℝ}
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) {u v : S → ℝ≥0∞} {D : ℝ} (hD : 0 ≤ D)
    (huv : ∀ j : S, u j ≤ v j + ENNReal.ofReal D) (i : S) :
    smdpBellmanOp hQ c β u i ≤
      smdpBellmanOp hQ c β v i +
        ENNReal.ofReal ((1 - ε + ε * Real.exp (-β * (δ : ℝ))) * D) := by
  rw [← tsub_le_iff_right, smdpBellmanOp_def]
  refine le_iInf₂ fun a ha ↦ ?_
  rw [tsub_le_iff_right]
  exact (smdpBellmanOp_le_smdpActionBellman hQ c β u i ha).trans
    (smdpActionBellman_le_add_mul hQ c hreg_const hβ hD huv i ha)

/-- Uniform upper bound `U^*_n(i) ≤ ofReal (B / (1 - γ))` on every value-iteration iterate when
`U^*_0 ≤ ofReal B`. -/
theorem smdpValueIter_le_ofReal_div {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hadm : ∀ i, (adm i).Nonempty) (c : S → α → ℝ)
    {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ i : S, smdpValueIter hQ c β 0 i ≤ ENNReal.ofReal B) (n : ℕ) (i : S) :
    smdpValueIter hQ c β n i ≤
      ENNReal.ofReal (B / (1 - (1 - ε + ε * Real.exp (-β * (δ : ℝ))))) := by
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  have hbounds : 0 < γ ∧ γ < 1 ∧ 0 < 1 - γ := by
    obtain ⟨a₀, ha₀⟩ := hadm i
    exact smdpContraction_bounds hQ i ha₀ hδ hε hreg_const hβ
  obtain ⟨hγ0, _, h1γ⟩ := hbounds
  have h1γ' : 1 - γ ≠ 0 := h1γ.ne'
  have hB_le : B ≤ B / (1 - γ) := le_div_self hB h1γ (by linarith)
  induction n generalizing i with
  | zero => exact (h0 i).trans (ENNReal.ofReal_le_ofReal hB_le)
  | succ m ih =>
    have hm_bdd : ∀ j : S, smdpValueIter hQ c β m j ≤
        (0 : S → ℝ≥0∞) j + ENNReal.ofReal (B / (1 - γ)) := fun j ↦ by
      rw [Pi.zero_apply, zero_add]
      exact ih j
    have hstep := smdpBellmanOp_le_add_mul hQ c hreg_const hβ (div_nonneg hB h1γ.le) hm_bdd i
    rw [← smdpValueIter_succ, ← smdpValueIter_zero] at hstep
    refine hstep.trans ?_
    have heq : B + γ * (B / (1 - γ)) = B / (1 - γ) := by
      field_simp [h1γ']
      ring
    calc
      smdpValueIter hQ c β 0 i + ENNReal.ofReal (γ * (B / (1 - γ)))
          ≤ ENNReal.ofReal B + ENNReal.ofReal (γ * (B / (1 - γ))) := add_le_add_left (h0 i) _
      _ = ENNReal.ofReal (B + γ * (B / (1 - γ))) :=
            (ENNReal.ofReal_add hB (mul_nonneg hγ0.le (div_nonneg hB h1γ.le))).symm
      _ = ENNReal.ofReal (B / (1 - γ)) := by rw [heq]

/-- Geometric one-step residual bound `U^*_{n+1}(i) ≤ U^*_n(i) + ofReal (γ^{n+1} * B)` when
`U^*_0 ≤ ofReal B`. -/
theorem smdpValueIter_succ_le_add_pow {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hadm : ∀ i, (adm i).Nonempty) (c : S → α → ℝ)
    {δ : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ i : S, smdpValueIter hQ c β 0 i ≤ ENNReal.ofReal B) (n : ℕ) (i : S) :
    smdpValueIter hQ c β (n + 1) i ≤
      smdpValueIter hQ c β n i +
        ENNReal.ofReal ((1 - ε + ε * Real.exp (-β * (δ : ℝ))) ^ (n + 1) * B) := by
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  have hγ0 : 0 ≤ γ := by
    obtain ⟨a₀, ha₀⟩ := hadm i
    exact (smdpContraction_pos_of_witness hQ i ha₀ δ hε hreg_const β).le
  induction n generalizing i with
  | zero =>
    have h0_le : ∀ j : S, smdpValueIter hQ c β 0 j ≤
        (0 : S → ℝ≥0∞) j + ENNReal.ofReal B := fun j ↦ by
      rw [Pi.zero_apply, zero_add]; exact h0 j
    have hstep := smdpBellmanOp_le_add_mul hQ c hreg_const hβ hB h0_le i
    rw [← smdpValueIter_succ, ← smdpValueIter_zero] at hstep
    simpa only [zero_add, pow_one] using hstep
  | succ m ih =>
    have hm_le : ∀ j : S, smdpValueIter hQ c β (m + 1) j ≤
        smdpValueIter hQ c β m j + ENNReal.ofReal (γ ^ (m + 1) * B) := fun j ↦ ih j
    have hstep := smdpBellmanOp_le_add_mul hQ c hreg_const hβ
      (mul_nonneg (pow_nonneg hγ0 (m + 1)) hB) hm_le i
    rw [← smdpValueIter_succ, ← smdpValueIter_succ] at hstep
    refine hstep.trans_eq ?_
    congr 2
    rw [pow_succ']
    ring

end ActionAndOperatorContraction

section FullContractionResults

variable {S α : Type u} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- Uniform upper bound `U^*(i) ≤ ofReal (B / (1 - γ))` on the optimal value function when
`U^*_0 ≤ ofReal B`. -/
theorem smdpValue_le_ofReal_div {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite)
    {c : S → α → ℝ} {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a) {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ i : S, smdpValueIter hQ c β 0 i ≤ ENNReal.ofReal B) (i : S) :
    smdpValue hQ c β i ≤
      ENNReal.ofReal (B / (1 - (1 - ε + ε * Real.exp (-β * (δ : ℝ))))) := by
  have hreg : IsRegularSMDPKernel adm Q :=
    (isRegularSMDPKernel_iff _ _).mpr ⟨δ, hδ, ε, hε, hreg_const⟩
  rw [smdpValue_eq_iSup_smdpValueIter hQ hreg hadm hadm_fin hβ hc i]
  exact iSup_le fun n ↦
    smdpValueIter_le_ofReal_div hQ hadm c hδ hε hreg_const hβ hB h0 n i

/-- **Bounded fixed-point uniqueness**: any bounded fixed point `u ≤ ofReal M` (`0 ≤ M`) of
`smdpBellmanOp` (`T u = u` pointwise on `S`) equals `U^*` pointwise on `S`. -/
theorem smdpValue_eq_of_bdd_fixed_point {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite)
    {c : S → α → ℝ} {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {M : ℝ} (hM : 0 ≤ M) {u : S → ℝ≥0∞} (hu_bdd : ∀ i : S, u i ≤ ENNReal.ofReal M)
    (hu_fix : ∀ i : S, smdpBellmanOp hQ c β u i = u i) :
    ∀ i : S, u i = smdpValue hQ c β i := by
  intro i
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  obtain ⟨a₀, ha₀⟩ := hadm i
  obtain ⟨hγ0, hγ1, _⟩ := smdpContraction_bounds hQ i ha₀ hδ hε hreg_const hβ
  have hreg : IsRegularSMDPKernel adm Q :=
    (isRegularSMDPKernel_iff _ _).mpr ⟨δ, hδ, ε, hε, hreg_const⟩
  have hval_le : smdpValue hQ c β i ≤ u i :=
    smdpValue_le_of_smdpBellmanOp_le hQ hreg hadm hadm_fin hβ hc
      (fun j ↦ (hu_fix j).le) i
  have hiter_bound : ∀ (n : ℕ) (j : S),
      u j ≤ smdpValue hQ c β j + ENNReal.ofReal (γ ^ n * M) := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [pow_zero, one_mul]
      exact (hu_bdd j).trans le_add_self
    | succ m ih =>
      intro j
      have hstep := smdpBellmanOp_le_add_mul hQ c hreg_const hβ
        (mul_nonneg (pow_nonneg hγ0.le m) hM) ih j
      rw [hu_fix j, ← smdpValue_eq_smdpBellmanOp hQ hreg hadm hadm_fin hβ hc j] at hstep
      refine hstep.trans_eq ?_
      congr 2
      rw [pow_succ']
      ring
  have htend_pow : Tendsto (fun n : ℕ ↦ γ ^ n * M) atTop (𝓝 0) := by
    have h0_lim : Tendsto (fun n : ℕ ↦ γ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1
    simpa only [zero_mul] using h0_lim.mul_const M
  have htend_rhs : Tendsto (fun n : ℕ ↦ smdpValue hQ c β i + ENNReal.ofReal (γ ^ n * M))
      atTop (𝓝 (smdpValue hQ c β i)) := by
    have ht := (tendsto_const_nhds (x := smdpValue hQ c β i)).add
      (ENNReal.continuous_ofReal.tendsto 0 |>.comp htend_pow)
    change Tendsto (fun n : ℕ ↦ smdpValue hQ c β i + ENNReal.ofReal (γ ^ n * M))
      atTop (𝓝 (smdpValue hQ c β i + ENNReal.ofReal 0)) at ht
    simpa only [ENNReal.ofReal_zero, add_zero] using ht
  have hle_val : u i ≤ smdpValue hQ c β i :=
    ge_of_tendsto htend_rhs (Eventually.of_forall fun n ↦ hiter_bound n i)
  exact le_antisymm hle_val hval_le

/-- Geometric value-iteration tail bound
`U^*(i) ≤ U^*_n(i) + ofReal ((γ^{n+1} / (1 - γ)) * B)` when `U^*_0 ≤ ofReal B`. -/
theorem smdpValue_le_smdpValueIter_add_pow {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite)
    {c : S → α → ℝ} {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ i : S, smdpValueIter hQ c β 0 i ≤ ENNReal.ofReal B)
    (n : ℕ) (i : S) :
    smdpValue hQ c β i ≤
      smdpValueIter hQ c β n i +
        ENNReal.ofReal
          (((1 - ε + ε * Real.exp (-β * (δ : ℝ))) ^ (n + 1) /
            (1 - (1 - ε + ε * Real.exp (-β * (δ : ℝ))))) * B) := by
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  obtain ⟨a₀, ha₀⟩ := hadm i
  obtain ⟨hγ0, _hγ1, h1γ⟩ := smdpContraction_bounds hQ i ha₀ hδ hε hreg_const hβ
  have hreg : IsRegularSMDPKernel adm Q :=
    (isRegularSMDPKernel_iff _ _).mpr ⟨δ, hδ, ε, hε, hreg_const⟩
  have hadd : ∀ k : ℕ, smdpValueIter hQ c β (n + k) i ≤
      smdpValueIter hQ c β n i +
        ENNReal.ofReal ((∑ m ∈ Finset.range k, γ ^ (n + 1 + m)) * B) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc := smdpValueIter_succ_le_add_pow hQ hadm c hε hreg_const hβ hB h0 (n + k) i
      rw [add_assoc] at hsucc
      refine hsucc.trans ?_
      refine (add_le_add_left ih _).trans_eq ?_
      rw [add_assoc, ← ENNReal.ofReal_add
        (mul_nonneg (Finset.sum_nonneg fun m _ ↦ pow_nonneg hγ0.le _) hB)
        (mul_nonneg (pow_nonneg hγ0.le _) hB)]
      congr 2
      rw [Finset.sum_range_succ, add_mul]
      have hexp : n + (k + 1) = n + 1 + k := by omega
      rw [hexp]
  have hgeom : ∀ k : ℕ, (∑ m ∈ Finset.range k, γ ^ (n + 1 + m)) * B ≤
      (γ ^ (n + 1) / (1 - γ)) * B := fun k ↦ by
    have hsum_le : ∑ m ∈ Finset.range k, γ ^ m ≤ 1 / (1 - γ) := by
      have hmul : (1 - γ) * ∑ m ∈ Finset.range k, γ ^ m = 1 - γ ^ k := by
        induction k with
        | zero => simp
        | succ m ih_m =>
          rw [Finset.sum_range_succ, mul_add, ih_m]
          ring
      rw [le_div_iff₀' h1γ, hmul]
      linarith [pow_nonneg hγ0.le k]
    have hfactor : ∑ m ∈ Finset.range k, γ ^ (n + 1 + m) =
        γ ^ (n + 1) * ∑ m ∈ Finset.range k, γ ^ m := by
      simp_rw [pow_add, ← Finset.mul_sum]
    rw [hfactor]
    refine mul_le_mul_of_nonneg_right ?_ hB
    calc
      γ ^ (n + 1) * ∑ m ∈ Finset.range k, γ ^ m
          ≤ γ ^ (n + 1) * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hγ0.le _)
      _ = γ ^ (n + 1) / (1 - γ) := mul_one_div _ _
  rw [smdpValue_eq_iSup_smdpValueIter hQ hreg hadm hadm_fin hβ hc i]
  refine iSup_le fun m ↦ ?_
  rcases le_or_gt m n with hmn | hnm
  · exact (monotone_smdpValueIter hQ c β hmn i).trans le_self_add
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    rw [add_assoc]
    exact (hadd (k + 1)).trans (add_le_add_right (ENNReal.ofReal_le_ofReal (hgeom (k + 1))) _)

/-- **Greedy stationary suboptimality bound**: if a stationary selector `f` satisfies
`T_f U^*_N = U^*_{N+1}` and `U^*_{N+1} ≤ U^*_N + ofReal Δ`, then
`U^f(i) ≤ U^*_{N+1}(i) + ofReal ((γ / (1 - γ)) * Δ)`. -/
theorem smdpCost_greedy_le_add {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) {c : S → α → ℝ} {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {f : S → α} (hf : IsSMDPStationary adm f) {N : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hgreedy : ∀ i : S,
      smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValueIter hQ c β N) i =
        smdpValueIter hQ c β (N + 1) i)
    (hstep : ∀ i : S,
      smdpValueIter hQ c β (N + 1) i ≤ smdpValueIter hQ c β N i + ENNReal.ofReal Δ)
    (i : S) :
    smdpCost hQ c β hf.isSMDPPolicy i ≤
      smdpValueIter hQ c β (N + 1) i +
        ENNReal.ofReal
          (((1 - ε + ε * Real.exp (-β * (δ : ℝ))) /
            (1 - (1 - ε + ε * Real.exp (-β * (δ : ℝ))))) * Δ) := by
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  obtain ⟨hγ0, _, h1γ⟩ := smdpContraction_bounds hQ i (hf.mem_adm i) hδ hε hreg_const hβ
  have h1γ' : 1 - γ ≠ 0 := h1γ.ne'
  have hreg : IsRegularSMDPKernel adm Q :=
    (isRegularSMDPKernel_iff _ _).mpr ⟨δ, hδ, ε, hε, hreg_const⟩
  let η : ℝ := (γ / (1 - γ)) * Δ
  have hη0 : 0 ≤ η := mul_nonneg (div_nonneg hγ0.le h1γ.le) hΔ
  let w : S → ℝ≥0∞ := fun j ↦ smdpValueIter hQ c β (N + 1) j + ENNReal.ofReal η
  have hw_le : ∀ j : S, w j ≤ smdpValueIter hQ c β N j + ENNReal.ofReal (Δ / (1 - γ)) := by
    intro j
    have heq_den : Δ + η = Δ / (1 - γ) := by
      dsimp only [η]
      field_simp [h1γ']
      ring
    calc
      w j = smdpValueIter hQ c β (N + 1) j + ENNReal.ofReal η := rfl
      _ ≤ (smdpValueIter hQ c β N j + ENNReal.ofReal Δ) + ENNReal.ofReal η :=
            add_le_add_left (hstep j) _
      _ = smdpValueIter hQ c β N j + (ENNReal.ofReal Δ + ENNReal.ofReal η) := add_assoc _ _ _
      _ = smdpValueIter hQ c β N j + ENNReal.ofReal (Δ + η) := by
            rw [← ENNReal.ofReal_add hΔ hη0]
      _ = smdpValueIter hQ c β N j + ENNReal.ofReal (Δ / (1 - γ)) := by rw [heq_den]
  have hbell_le : ∀ j : S, smdpPolicyBellmanOp hQ c β hf.mem_adm w j ≤ w j := fun j ↦ by
    have hlip := smdpActionBellman_le_add_mul hQ c hreg_const hβ (div_nonneg hΔ h1γ.le) hw_le j
      (hf.mem_adm j)
    change smdpPolicyBellmanOp hQ c β hf.mem_adm w j ≤
        smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValueIter hQ c β N) j +
          ENNReal.ofReal (γ * (Δ / (1 - γ))) at hlip
    rw [hgreedy j] at hlip
    refine hlip.trans_eq ?_
    have heq_num : γ * (Δ / (1 - γ)) = η := by
      dsimp only [η]
      field_simp [h1γ']
    rw [heq_num]
  exact smdpCost_le_of_policyBellmanOp_le hQ hreg hβ hc hf hbell_le i

/-- Geometric greedy policy suboptimality bound
`U^f(i) - U^*(i) ≤ ofReal ((γ^{N+2} / (1 - γ)) * B)` when `U^*_0 ≤ ofReal B`. -/
theorem smdpCost_greedy_sub_smdpValue_le {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) {c : S → α → ℝ} {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ i : S, smdpValueIter hQ c β 0 i ≤ ENNReal.ofReal B)
    {f : S → α} (hf : IsSMDPStationary adm f) {N : ℕ}
    (hgreedy : ∀ i : S,
      smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValueIter hQ c β N) i =
        smdpValueIter hQ c β (N + 1) i) (i : S) :
    smdpCost hQ c β hf.isSMDPPolicy i - smdpValue hQ c β i ≤
      ENNReal.ofReal
        (((1 - ε + ε * Real.exp (-β * (δ : ℝ))) ^ (N + 2) /
          (1 - (1 - ε + ε * Real.exp (-β * (δ : ℝ))))) * B) := by
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  have hadm : ∀ j : S, (adm j).Nonempty := fun j ↦ ⟨f j, hf.mem_adm j⟩
  have hγ0 : 0 ≤ γ := (smdpContraction_pos_of_witness hQ i (hf.mem_adm i) δ hε hreg_const β).le
  have hreg : IsRegularSMDPKernel adm Q :=
    (isRegularSMDPKernel_iff _ _).mpr ⟨δ, hδ, ε, hε, hreg_const⟩
  have hstep : ∀ j : S,
      smdpValueIter hQ c β (N + 1) j ≤
        smdpValueIter hQ c β N j + ENNReal.ofReal (γ ^ (N + 1) * B) :=
    fun j ↦ smdpValueIter_succ_le_add_pow hQ hadm c hε hreg_const hβ hB h0 N j
  have hcost := smdpCost_greedy_le_add hQ hδ hε hreg_const hβ hc hf
    (mul_nonneg (pow_nonneg hγ0 (N + 1)) hB) hgreedy hstep i
  have heq : (γ / (1 - γ)) * (γ ^ (N + 1) * B) = (γ ^ (N + 2) / (1 - γ)) * B := by
    rw [pow_succ']
    ring
  rw [heq] at hcost
  rw [tsub_le_iff_left]
  exact hcost.trans (add_le_add_left (smdpValueIter_le_smdpValue hQ hreg hβ hc (N + 1) i) _)

/-- **Action-gap exact optimality**: if every non-greedy action `a ≠ f i` at state `i` exceeds
`U^*_{N+1}(i) + ofReal ((γ / (1 - γ)) * Δ)` at `U^*_N`, then the greedy policy `f` is optimal and
every optimal stationary selector equals `f`. -/
theorem isOptimalSMDPPolicy_of_greedy_action_gap {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hadm : ∀ i, (adm i).Nonempty) (hadm_fin : ∀ i, (adm i).Finite)
    {c : S → α → ℝ} {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg_const : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {f : S → α} (hf : IsSMDPStationary adm f) {N : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hgreedy : ∀ i : S,
      smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValueIter hQ c β N) i =
        smdpValueIter hQ c β (N + 1) i)
    (hstep : ∀ i : S,
      smdpValueIter hQ c β (N + 1) i ≤ smdpValueIter hQ c β N i + ENNReal.ofReal Δ)
    (hgap : ∀ (i : S) {a : α} (ha : a ∈ adm i), a ≠ f i →
      smdpValueIter hQ c β (N + 1) i +
        ENNReal.ofReal
          (((1 - ε + ε * Real.exp (-β * (δ : ℝ))) /
            (1 - (1 - ε + ε * Real.exp (-β * (δ : ℝ))))) * Δ) <
        smdpActionBellman hQ c β (smdpValueIter hQ c β N) i ha) :
    IsOptimalSMDPPolicy hQ c β hf.isSMDPPolicy ∧
      ∀ {f' : S → α} (hf' : IsSMDPStationary adm f'),
        IsOptimalSMDPPolicy hQ c β hf'.isSMDPPolicy → f' = f := by
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  let η : ℝ := (γ / (1 - γ)) * Δ
  have hreg : IsRegularSMDPKernel adm Q :=
    (isRegularSMDPKernel_iff _ _).mpr ⟨δ, hδ, ε, hε, hreg_const⟩
  have htf_le : ∀ i : S,
      smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValue hQ c β) i ≤
        smdpValueIter hQ c β (N + 1) i + ENNReal.ofReal η := by
    intro i
    obtain ⟨hγ0, _, h1γ⟩ := smdpContraction_bounds hQ i (hf.mem_adm i) hδ hε hreg_const hβ
    have h1γ' : 1 - γ ≠ 0 := h1γ.ne'
    have hη0 : 0 ≤ η := mul_nonneg (div_nonneg hγ0.le h1γ.le) hΔ
    have hval_le : ∀ j : S, smdpValue hQ c β j ≤
        smdpValueIter hQ c β N j + ENNReal.ofReal (Δ / (1 - γ)) := fun j ↦ by
      have h1 := (smdpValue_le_smdpCost hQ c β hf.isSMDPPolicy j).trans
        (smdpCost_greedy_le_add hQ hδ hε hreg_const hβ hc hf hΔ hgreedy hstep j)
      have heq_den : Δ + η = Δ / (1 - γ) := by
        dsimp only [η]
        field_simp [h1γ']
        ring
      calc
        smdpValue hQ c β j ≤ smdpValueIter hQ c β (N + 1) j + ENNReal.ofReal η := h1
        _ ≤ (smdpValueIter hQ c β N j + ENNReal.ofReal Δ) + ENNReal.ofReal η :=
              add_le_add_left (hstep j) _
        _ = smdpValueIter hQ c β N j + (ENNReal.ofReal Δ + ENNReal.ofReal η) := add_assoc _ _ _
        _ = smdpValueIter hQ c β N j + ENNReal.ofReal (Δ + η) := by
              rw [← ENNReal.ofReal_add hΔ hη0]
        _ = smdpValueIter hQ c β N j + ENNReal.ofReal (Δ / (1 - γ)) := by rw [heq_den]
    have hlip := smdpActionBellman_le_add_mul hQ c hreg_const hβ (div_nonneg hΔ h1γ.le) hval_le i
      (hf.mem_adm i)
    change smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValue hQ c β) i ≤
        smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValueIter hQ c β N) i +
          ENNReal.ofReal (γ * (Δ / (1 - γ))) at hlip
    rw [hgreedy i] at hlip
    refine hlip.trans_eq ?_
    have heq_num : γ * (Δ / (1 - γ)) = η := by
      dsimp only [η]
      field_simp [h1γ']
    rw [heq_num]
  have hstrict : ∀ (i : S) {a : α} (ha : a ∈ adm i), a ≠ f i →
      smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValue hQ c β) i <
        smdpActionBellman hQ c β (smdpValue hQ c β) i ha := by
    intro i a ha hne
    have hmono_act : smdpActionBellman hQ c β (smdpValueIter hQ c β N) i ha ≤
        smdpActionBellman hQ c β (smdpValue hQ c β) i ha :=
      monotone_smdpActionBellman hQ c β i ha
        (fun j ↦ smdpValueIter_le_smdpValue hQ hreg hβ hc N j)
    exact ((htf_le i).trans_lt (hgap i ha hne)).trans_le hmono_act
  have hopt_f : IsOptimalSMDPPolicy hQ c β hf.isSMDPPolicy := by
    refine (isOptimalSMDPPolicy_stationary_iff hQ hreg hβ hc hf).mpr fun i ↦ ?_
    obtain ⟨a_star, ha_star, heq⟩ := exists_attains_smdpBellmanOp hQ c β (smdpValue hQ c β) i
      (hadm i) (hadm_fin i)
    have ha_eq : a_star = f i := by
      by_contra hne
      have hlt := hstrict i ha_star hne
      rw [← heq, ← smdpValue_eq_smdpBellmanOp hQ hreg hadm hadm_fin hβ hc i] at hlt
      exact (smdpBellmanOp_le_smdpPolicyBellmanOp hQ c β hf.mem_adm (smdpValue hQ c β) i).not_gt
        (by rwa [← smdpValue_eq_smdpBellmanOp hQ hreg hadm hadm_fin hβ hc i])
    rw [smdpValue_eq_smdpBellmanOp hQ hreg hadm hadm_fin hβ hc i, heq, smdpPolicyBellmanOp_apply]
    exact smdpActionBellman_congr_action hQ c β (smdpValue hQ c β) i ha_star (hf.mem_adm i) ha_eq
  refine ⟨hopt_f, fun {f'} hf' hopt' ↦ ?_⟩
  ext i
  by_contra hne
  have hlt := hstrict i (hf'.mem_adm i) hne
  have heq1 := (isOptimalSMDPPolicy_stationary_iff hQ hreg hβ hc hf).mp hopt_f i
  have heq2 := (isOptimalSMDPPolicy_stationary_iff hQ hreg hβ hc hf').mp hopt' i
  rw [← heq1, heq2, smdpPolicyBellmanOp_apply] at hlt
  exact (lt_irrefl _ hlt)

end FullContractionResults

end ContractionAndGreedySuboptimality

end PaperLib.ProbabilityTheory
