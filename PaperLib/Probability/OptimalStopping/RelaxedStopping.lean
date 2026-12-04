module

public import PaperLib.Probability.OptimalStopping.SnellEnvelope

import PaperLib.Probability.Martingale.Transform.Isometry
import TauCeti.Probability.Process.StoppedValue

/-!
# Relaxed Stopping Rules, Sequential Hazard Weights, and Snell Convexification

Finite-horizon relaxed (randomized) stopping rules on `[n, N]`, sequential hazard-rate stopping
weights, Bellman–Snell convexification without relaxation gap, sharp non-indifference uniqueness of
relaxed maximizers, and pathwise discrete total-variation $L^2$ stability of expected rewards.

## Main declarations

* `ProbabilityTheory.IsRelaxedStoppingRule`, `ProbabilityTheory.relaxedStoppedValue`,
  `ProbabilityTheory.relaxedSurvivalMass`,
  `ProbabilityTheory.IsRelaxedStoppingRule.relaxedSurvivalMass_nonneg`,
  `ProbabilityTheory.IsRelaxedStoppingRule.relaxedSurvivalMass_le_one`: admissible `[n, N]`-rules,
  survival mass bounds, relaxed stopped payoff, convex closure, and $L^1$ integrability.
* `ProbabilityTheory.diracStoppingRule`, `ProbabilityTheory.hazardStoppingWeights`: Dirac pure-time
  embedding, sequential hazard-rate weights, prefix survival-product identity, recursive mass law,
  terminal-stopping admissibility, sub-unit sharpness, and Dirac coincidence.
* `ProbabilityTheory.integral_snellEnvelope_sub_relaxedStoppedValue`,
  `ProbabilityTheory.condExp_relaxedStoppedValue_ae_le_snellEnvelope`,
  `ProbabilityTheory.integral_relaxedStoppedValue_le_snellEnvelope`,
  `ProbabilityTheory.integral_relaxedStoppedValue_le_firstOptimalStoppingTime`,
  `ProbabilityTheory.isGreatest_integral_relaxedStoppedValue`,
  `ProbabilityTheory.sSup_integral_relaxedStoppedValue_eq_sSup_stoppedValue`: Bellman–Snell
  convexification and absence of a relaxation gap.
* `ProbabilityTheory.ae_eq_diracStoppingRule_of_integral_relaxedStoppedValue_eq`,
  `ProbabilityTheory.exists_relaxed_maximizer_not_ae_dirac`: sharp non-indifference uniqueness and
  fair-coin indifference counterexample.
* `ProbabilityTheory.discreteRuleTvDist`, `ProbabilityTheory.discreteRuleTvDist_dirac_dirac`,
  `ProbabilityTheory.discreteRuleTvDist_dirac_right`,
  `ProbabilityTheory.abs_integral_relaxedStoppedValue_sub_le_l2_tv`,
  `ProbabilityTheory.abs_integral_stoppedValue_sub_le_sqrt_measureReal_ne`: pathwise discrete
  total-variation pseudometric and $L^2$ expected-reward stability.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

section RelaxedStoppingRules
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω}

/-- A weight sequence `P : ℕ → Ω → ℝ` is an **admissible relaxed stopping rule** on `[n, N]` for
`ℱ` if `P k` is `ℱ k`-strongly measurable on `Finset.Icc n N`, nonnegative everywhere, zero outside
`Finset.Icc n N`, and sums to `1` over `Finset.Icc n N` at every sample `ω`. -/
def IsRelaxedStoppingRule (ℱ : Filtration ℕ m0) (n N : ℕ) (P : ℕ → Ω → ℝ) : Prop :=
  (∀ k ∈ Finset.Icc n N, StronglyMeasurable[ℱ k] (P k)) ∧ (∀ k ω, 0 ≤ P k ω) ∧
    (∀ k, k ∉ Finset.Icc n N → ∀ ω, P k ω = 0) ∧ (∀ ω, ∑ k ∈ Finset.Icc n N, P k ω = 1)

/-- Definitional unfolding of `ProbabilityTheory.IsRelaxedStoppingRule`. -/
lemma isRelaxedStoppingRule_def (ℱ : Filtration ℕ m0) (n N : ℕ) (P : ℕ → Ω → ℝ) :
    IsRelaxedStoppingRule ℱ n N P =
      ((∀ k ∈ Finset.Icc n N, StronglyMeasurable[ℱ k] (P k)) ∧ (∀ k ω, 0 ≤ P k ω) ∧
        (∀ k, k ∉ Finset.Icc n N → ∀ ω, P k ω = 0) ∧
        (∀ ω, ∑ k ∈ Finset.Icc n N, P k ω = 1)) := rfl

/-- Equivalence characterizing `ProbabilityTheory.IsRelaxedStoppingRule`. -/
theorem isRelaxedStoppingRule_iff {n N : ℕ} {P : ℕ → Ω → ℝ} :
    IsRelaxedStoppingRule ℱ n N P ↔
      (∀ k ∈ Finset.Icc n N, StronglyMeasurable[ℱ k] (P k)) ∧ (∀ k ω, 0 ≤ P k ω) ∧
        (∀ k, k ∉ Finset.Icc n N → ∀ ω, P k ω = 0) ∧
        (∀ ω, ∑ k ∈ Finset.Icc n N, P k ω = 1) := Iff.rfl

/-- Every coordinate `P k` of an admissible relaxed stopping rule is `ℱ k`-strongly measurable. -/
theorem IsRelaxedStoppingRule.stronglyMeasurable {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (k : ℕ) : StronglyMeasurable[ℱ k] (P k) := by
  by_cases hk : k ∈ Finset.Icc n N
  · exact hP.1 k hk
  · rw [funext (hP.2.2.1 k hk)]; exact stronglyMeasurable_const

/-- Pointwise nonnegativity of an admissible relaxed stopping rule. -/
theorem IsRelaxedStoppingRule.nonneg {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (k : ℕ) (ω : Ω) : 0 ≤ P k ω := hP.2.1 k ω

/-- Vanishing of an admissible relaxed stopping rule outside `Finset.Icc n N`. -/
theorem IsRelaxedStoppingRule.eq_zero_of_not_mem {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) {k : ℕ} (hk : k ∉ Finset.Icc n N) (ω : Ω) :
    P k ω = 0 := hP.2.2.1 k hk ω

/-- Unit-mass normalization of an admissible relaxed stopping rule over `Finset.Icc n N`. -/
theorem IsRelaxedStoppingRule.sum_eq_one {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (ω : Ω) : ∑ k ∈ Finset.Icc n N, P k ω = 1 := hP.2.2.2 ω

/-- Every weight `P k ω` of an admissible relaxed stopping rule is bounded above by `1`. -/
theorem IsRelaxedStoppingRule.le_one {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (k : ℕ) (ω : Ω) : P k ω ≤ 1 := by
  by_cases hk : k ∈ Finset.Icc n N
  · exact (Finset.single_le_sum (fun j _ ↦ hP.nonneg j ω) hk).trans_eq (hP.sum_eq_one ω)
  · rw [hP.eq_zero_of_not_mem hk ω]; exact zero_le_one

/-- On a nonempty sample space, existence of an admissible relaxed stopping rule forces `n ≤ N`. -/
theorem IsRelaxedStoppingRule.le_of_nonempty [Nonempty Ω] {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) : n ≤ N := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›; by_contra! hlt; have hsum := hP.sum_eq_one ω
  rw [Finset.Icc_eq_empty (not_le_of_gt hlt), Finset.sum_empty] at hsum; exact zero_ne_one hsum

/-- When `N < n` and `Ω` is nonempty, no admissible relaxed stopping rule exists on `[n, N]`. -/
theorem not_exists_isRelaxedStoppingRule_of_lt [Nonempty Ω] (ℱ : Filtration ℕ m0) {n N : ℕ}
    (h : N < n) : ¬ ∃ P, IsRelaxedStoppingRule ℱ n N P :=
  fun ⟨_, hP⟩ ↦ not_le_of_gt h hP.le_of_nonempty

/-- Admissible relaxed stopping rules on `[n, N]` are closed under convex combinations. -/
theorem IsRelaxedStoppingRule.convex_comb {n N : ℕ} {P Q : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (hQ : IsRelaxedStoppingRule ℱ n N Q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsRelaxedStoppingRule ℱ n N (fun k ω ↦ a * P k ω + b * Q k ω) := by
  refine ⟨fun k _ ↦ ?_, fun k ω ↦ add_nonneg (mul_nonneg ha (hP.nonneg k ω))
    (mul_nonneg hb (hQ.nonneg k ω)), fun k hk ω ↦ ?_, fun ω ↦ ?_⟩
  · let : MeasurableSpace Ω := ℱ k
    exact ((hP.stronglyMeasurable k).const_mul a).add ((hQ.stronglyMeasurable k).const_mul b)
  · simp [hP.eq_zero_of_not_mem hk ω, hQ.eq_zero_of_not_mem hk ω]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.sum_eq_one ω,
      hQ.sum_eq_one ω, mul_one, mul_one, hab]

/-- The **relaxed stopped payoff** `∑ k ∈ Finset.Icc n N, P k ω * Z k ω`. -/
def relaxedStoppedValue (Z : ℕ → Ω → ℝ) (n N : ℕ) (P : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc n N, P k ω * Z k ω

/-- Definitional unfolding of `ProbabilityTheory.relaxedStoppedValue`. -/
lemma relaxedStoppedValue_def (Z : ℕ → Ω → ℝ) (n N : ℕ) (P : ℕ → Ω → ℝ) (ω : Ω) :
    relaxedStoppedValue Z n N P ω = ∑ k ∈ Finset.Icc n N, P k ω * Z k ω := rfl

@[simp, grind =]
theorem relaxedStoppedValue_self (Z : ℕ → Ω → ℝ) (N : ℕ) (P : ℕ → Ω → ℝ) (ω : Ω) :
    relaxedStoppedValue Z N N P ω = P N ω * Z N ω := by simp [relaxedStoppedValue_def]

/-- Affine linearity of `relaxedStoppedValue` under convex combinations of weight families. -/
theorem relaxedStoppedValue_convex_comb (Z : ℕ → Ω → ℝ) (n N : ℕ) (P Q : ℕ → Ω → ℝ) (a b : ℝ)
    (ω : Ω) :
    relaxedStoppedValue Z n N (fun k ω' ↦ a * P k ω' + b * Q k ω') ω =
      a * relaxedStoppedValue Z n N P ω + b * relaxedStoppedValue Z n N Q ω := by
  simp only [relaxedStoppedValue_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise bound `|relaxedStoppedValue Z n N P ω| ≤ ∑ k ∈ Finset.Icc n N, |Z k ω|`. -/
theorem abs_relaxedStoppedValue_le_sum_abs (Z : ℕ → Ω → ℝ) {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (ω : Ω) :
    |relaxedStoppedValue Z n N P ω| ≤ ∑ k ∈ Finset.Icc n N, |Z k ω| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hP.nonneg k ω)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hP.le_one k ω)

/-- `μ`-integrability of `relaxedStoppedValue Z n N P` from integrability of `Z k` on `[n, N]`. -/
theorem integrable_relaxedStoppedValue {Z : ℕ → Ω → ℝ} {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hZ_int : ∀ k ∈ Finset.Icc n N, Integrable (Z k) μ) (hP : IsRelaxedStoppingRule ℱ n N P) :
    Integrable (relaxedStoppedValue Z n N P) μ := by
  rw [show relaxedStoppedValue Z n N P = ∑ k ∈ Finset.Icc n N, fun ω ↦ P k ω * Z k ω by
    ext ω; simp [relaxedStoppedValue_def]]
  refine integrable_finsetSum' _ fun k hk ↦ (hZ_int k hk).bdd_mul (c := 1)
    ((hP.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hP.nonneg k ω)]; exact hP.le_one k ω

/-- The **remaining survival mass** `∑ j ∈ Finset.Icc k N, P j ω` from date `k` through `N`. -/
def relaxedSurvivalMass (N k : ℕ) (P : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc k N, P j ω

/-- Definitional unfolding of `ProbabilityTheory.relaxedSurvivalMass`. -/
lemma relaxedSurvivalMass_def (N k : ℕ) (P : ℕ → Ω → ℝ) (ω : Ω) :
    relaxedSurvivalMass N k P ω = ∑ j ∈ Finset.Icc k N, P j ω := rfl

@[simp, grind =]
theorem relaxedSurvivalMass_self (N : ℕ) (P : ℕ → Ω → ℝ) (ω : Ω) :
    relaxedSurvivalMass N N P ω = P N ω := by simp [relaxedSurvivalMass_def]

private lemma relaxedSurvivalMass_sub_succ {N k : ℕ} (hk : k ≤ N) (P : ℕ → Ω → ℝ) (ω : Ω) :
    relaxedSurvivalMass N k P ω - relaxedSurvivalMass N (k + 1) P ω = P k ω := by
  have hins : Finset.Icc k N = insert k (Finset.Icc (k + 1) N) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [relaxedSurvivalMass_def, relaxedSurvivalMass_def, hins, Finset.sum_insert (by simp)]; ring

/-- Post-`k` survival mass formula `S_{k + 1}(ω) = 1 - ∑ j ∈ Finset.Icc n k, P j ω` for
`k ∈ Finset.Ico n N`. -/
theorem relaxedSurvivalMass_succ_eq_one_sub {n N k : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (hk : k ∈ Finset.Ico n N) (ω : Ω) :
    relaxedSurvivalMass N (k + 1) P ω = 1 - ∑ j ∈ Finset.Icc n k, P j ω := by
  obtain ⟨hnk, hkN⟩ := Finset.mem_Ico.mp hk
  have hdisj : Disjoint (Finset.Icc n k) (Finset.Icc (k + 1) N) := Finset.disjoint_left.mpr
    fun j h1 h2 ↦ by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have hunion : Finset.Icc n k ∪ Finset.Icc (k + 1) N = Finset.Icc n N := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hsum := hP.sum_eq_one ω
  rw [← hunion, Finset.sum_union hdisj] at hsum; rw [relaxedSurvivalMass_def]; linarith

/-- Predictability: for `k ∈ Finset.Ico n N`, `relaxedSurvivalMass N (k + 1) P` is
`ℱ k`-strongly measurable. -/
theorem IsRelaxedStoppingRule.stronglyMeasurable_relaxedSurvivalMass_succ {n N k : ℕ}
    {P : ℕ → Ω → ℝ} (hP : IsRelaxedStoppingRule ℱ n N P) (hk : k ∈ Finset.Ico n N) :
    StronglyMeasurable[ℱ k] (relaxedSurvivalMass N (k + 1) P) := by
  rw [show relaxedSurvivalMass N (k + 1) P = (fun _ ↦ (1 : ℝ)) - ∑ j ∈ Finset.Icc n k, P j by
    ext ω; simp [relaxedSurvivalMass_succ_eq_one_sub hP hk]]
  let : MeasurableSpace Ω := ℱ k
  exact stronglyMeasurable_const.sub <| Finset.stronglyMeasurable_sum _ fun j hj ↦
    (hP.stronglyMeasurable j).mono (ℱ.mono (Finset.mem_Icc.mp hj).2)

/-- Nonnegativity of remaining survival mass `0 ≤ relaxedSurvivalMass N k P ω`. -/
protected theorem IsRelaxedStoppingRule.relaxedSurvivalMass_nonneg {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (k : ℕ) (ω : Ω) : 0 ≤ relaxedSurvivalMass N k P ω :=
  Finset.sum_nonneg fun j _ ↦ hP.nonneg j ω

/-- Unit upper bound `relaxedSurvivalMass N k P ω ≤ 1` for an admissible rule. -/
protected theorem IsRelaxedStoppingRule.relaxedSurvivalMass_le_one {n N : ℕ} {P : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (k : ℕ) (ω : Ω) : relaxedSurvivalMass N k P ω ≤ 1 := by
  rw [relaxedSurvivalMass_def, ← hP.sum_eq_one ω, Finset.sum_subset
    (Finset.subset_union_right : _ ⊆ Finset.Icc k N ∪ _) fun j _ hn ↦ hP.eq_zero_of_not_mem hn ω]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun j _ _ ↦ hP.nonneg j ω

end RelaxedStoppingRules

section DiracAndHazardRules
variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The **Dirac stopping rule** associated with `τ : Ω → WithTop ℕ`, equal to `1` on `{τ = k}`. -/
def diracStoppingRule (τ : Ω → WithTop ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  if τ ω = (k : WithTop ℕ) then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.diracStoppingRule`. -/
lemma diracStoppingRule_def (τ : Ω → WithTop ℕ) (k : ℕ) (ω : Ω) :
    diracStoppingRule τ k ω = if τ ω = (k : WithTop ℕ) then 1 else 0 := rfl

@[simp, grind =]
theorem diracStoppingRule_of_eq {τ : Ω → WithTop ℕ} {k : ℕ} {ω : Ω}
    (h : τ ω = (k : WithTop ℕ)) : diracStoppingRule τ k ω = 1 := by simp [diracStoppingRule_def, h]

@[simp, grind =]
theorem diracStoppingRule_of_ne {τ : Ω → WithTop ℕ} {k : ℕ} {ω : Ω}
    (h : τ ω ≠ (k : WithTop ℕ)) : diracStoppingRule τ k ω = 0 := by simp [diracStoppingRule_def, h]

/-- Every admissible stopping time `τ` on `[n, N]` embeds via `diracStoppingRule τ` as an
admissible relaxed stopping rule on `[n, N]`. -/
theorem isRelaxedStoppingRule_diracStoppingRule {ℱ : Filtration ℕ m0} {n N : ℕ}
    {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ n N τ) :
    IsRelaxedStoppingRule ℱ n N (diracStoppingRule τ) := by
  refine ⟨fun k _ ↦ ?_, fun k ω ↦ ?_, fun k hk ω ↦ ?_, fun ω ↦ ?_⟩
  · rw [show diracStoppingRule τ k = {ω | τ ω = (k : WithTop ℕ)}.indicator (fun _ ↦ (1 : ℝ)) by
      ext ω; by_cases h : τ ω = (k : WithTop ℕ) <;> simp [h]]
    let : MeasurableSpace Ω := ℱ k
    exact stronglyMeasurable_const.indicator (hτ.1.measurableSet_eq k)
  · rw [diracStoppingRule_def]; split_ifs <;> norm_num
  · refine diracStoppingRule_of_ne fun heq ↦ hk (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
    · have hge := hτ.2.1 ω; rw [heq] at hge; exact WithTop.coe_le_coe.mp hge
    · have hle := hτ.2.2 ω; rw [heq] at hle; exact WithTop.coe_le_coe.mp hle
  · have hge := hτ.2.1 ω; have hle := hτ.2.2 ω
    lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle with m hm
    rw [Finset.sum_eq_single m]
    · exact diracStoppingRule_of_eq hm.symm
    · exact fun k _ hkm ↦
        diracStoppingRule_of_ne fun heq ↦ hkm (WithTop.coe_injective (hm.trans heq)).symm
    · exact fun hnot ↦ absurd
        (Finset.mem_Icc.mpr ⟨WithTop.coe_le_coe.mp hge, WithTop.coe_le_coe.mp hle⟩) hnot

/-- Whenever `(n : WithTop ℕ) ≤ τ ω` and `τ ω ≤ (N : WithTop ℕ)`, the relaxed stopped payoff of
`diracStoppingRule τ` coincides with `stoppedValue Z τ ω`. -/
theorem relaxedStoppedValue_diracStoppingRule (Z : ℕ → Ω → ℝ) {n N : ℕ} {τ : Ω → WithTop ℕ}
    {ω : Ω} (hge : (n : WithTop ℕ) ≤ τ ω) (hle : τ ω ≤ (N : WithTop ℕ)) :
    relaxedStoppedValue Z n N (diracStoppingRule τ) ω = stoppedValue Z τ ω := by
  lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle with m hm
  rw [relaxedStoppedValue_def, stoppedValue_of_eq hm.symm, Finset.sum_eq_single m]
  · rw [diracStoppingRule_of_eq hm.symm, one_mul]
  · intro k _ hkm
    rw [diracStoppingRule_of_ne fun heq ↦ hkm (WithTop.coe_injective (hm.trans heq)).symm, zero_mul]
  · exact fun hnot ↦ absurd
      (Finset.mem_Icc.mpr ⟨WithTop.coe_le_coe.mp hge, WithTop.coe_le_coe.mp hle⟩) hnot

/-- **Sequential hazard-rate stopping weights** on `[n, N]` generated by `p : ℕ → Ω → ℝ`:
`p k ω * ∏ j ∈ Finset.Ico n k, (1 - p j ω)` on `Finset.Icc n N` and `0` otherwise. -/
def hazardStoppingWeights (p : ℕ → Ω → ℝ) (n N k : ℕ) (ω : Ω) : ℝ :=
  if k ∈ Finset.Icc n N then p k ω * ∏ j ∈ Finset.Ico n k, (1 - p j ω) else 0

/-- Definitional unfolding of `ProbabilityTheory.hazardStoppingWeights`. -/
lemma hazardStoppingWeights_def (p : ℕ → Ω → ℝ) (n N k : ℕ) (ω : Ω) :
    hazardStoppingWeights p n N k ω =
      if k ∈ Finset.Icc n N then p k ω * ∏ j ∈ Finset.Ico n k, (1 - p j ω) else 0 := rfl

@[simp, grind =]
theorem hazardStoppingWeights_of_mem {p : ℕ → Ω → ℝ} {n N k : ℕ} (hk : k ∈ Finset.Icc n N)
    (ω : Ω) : hazardStoppingWeights p n N k ω = p k ω * ∏ j ∈ Finset.Ico n k, (1 - p j ω) := by
  simp [hazardStoppingWeights_def, hk]

@[simp, grind =]
theorem hazardStoppingWeights_of_not_mem {p : ℕ → Ω → ℝ} {n N k : ℕ} (hk : k ∉ Finset.Icc n N)
    (ω : Ω) : hazardStoppingWeights p n N k ω = 0 := by simp [hazardStoppingWeights_def, hk]

private lemma sum_Ico_mul_prod_one_sub (p : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.Ico n m, (p k ω * ∏ j ∈ Finset.Ico n k, (1 - p j ω)) =
      1 - ∏ k ∈ Finset.Ico n m, (1 - p k ω) := by
  rcases lt_or_ge m n with hlt | hnm
  · rw [Finset.Ico_eq_empty (not_lt.mpr hlt.le), Finset.sum_empty, Finset.prod_empty, sub_self]
  · induction m, hnm using Nat.le_induction with
    | base => simp
    | succ r hnr ih => rw [Finset.sum_Ico_succ_top hnr, Finset.prod_Ico_succ_top hnr, ih]; ring

/-- **Prefix-sum / survival-product identity**:
`∑ k ∈ Finset.Icc n m, p k ω * ∏ j ∈ Finset.Ico n k, (1 - p j ω) =
  1 - ∏ k ∈ Finset.Icc n m, (1 - p k ω)`. -/
theorem sum_Icc_mul_prod_one_sub_Ico (p : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.Icc n m, (p k ω * ∏ j ∈ Finset.Ico n k, (1 - p j ω)) =
      1 - ∏ k ∈ Finset.Icc n m, (1 - p k ω) := by
  rw [show Finset.Icc n m = Finset.Ico n (m + 1) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, sum_Ico_mul_prod_one_sub]

/-- **Recursive survival equation** for `hazardStoppingWeights` on `Finset.Icc n N`. -/
theorem hazardStoppingWeights_eq_mul_one_sub_sum (p : ℕ → Ω → ℝ) {n N k : ℕ}
    (hk : k ∈ Finset.Icc n N) (ω : Ω) :
    hazardStoppingWeights p n N k ω =
      p k ω * (1 - ∑ j ∈ Finset.Ico n k, hazardStoppingWeights p n N j ω) := by
  obtain ⟨_, hkN⟩ := Finset.mem_Icc.mp hk
  rw [hazardStoppingWeights_of_mem hk, Finset.sum_congr rfl fun j hj ↦ hazardStoppingWeights_of_mem
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le.trans hkN⟩) ω,
    sum_Ico_mul_prod_one_sub, sub_sub_cancel]

/-- Adapted sequential hazard rates `p k ∈ [0, 1]` on `[n, N]` (`n ≤ N`) with forced terminal
stopping `p N = 1` generate an admissible relaxed stopping rule `hazardStoppingWeights p n N`. -/
theorem isRelaxedStoppingRule_hazardStoppingWeights {ℱ : Filtration ℕ m0} {p : ℕ → Ω → ℝ}
    {n N : ℕ} (hnN : n ≤ N) (hp_meas : ∀ k ∈ Finset.Icc n N, StronglyMeasurable[ℱ k] (p k))
    (hp_mem : ∀ k ∈ Finset.Icc n N, ∀ ω, 0 ≤ p k ω ∧ p k ω ≤ 1) (hpN : ∀ ω, p N ω = 1) :
    IsRelaxedStoppingRule ℱ n N (hazardStoppingWeights p n N) := by
  refine ⟨fun k hk ↦ ?_, fun k ω ↦ ?_, fun k hk ω ↦ hazardStoppingWeights_of_not_mem hk ω,
    fun ω ↦ ?_⟩
  · rw [show hazardStoppingWeights p n N k =
        p k * ∏ j ∈ Finset.Ico n k, ((fun _ ↦ (1 : ℝ)) - p j) by
      ext ω; simp [hazardStoppingWeights_of_mem hk]]
    obtain ⟨_, hkN⟩ := Finset.mem_Icc.mp hk; let : MeasurableSpace Ω := ℱ k
    refine (hp_meas k hk).mul (Finset.stronglyMeasurable_prod _ fun j hj ↦ ?_)
    obtain ⟨hnj, hjk⟩ := Finset.mem_Ico.mp hj
    exact stronglyMeasurable_const.sub
      ((hp_meas j (Finset.mem_Icc.mpr ⟨hnj, hjk.le.trans hkN⟩)).mono (ℱ.mono hjk.le))
  · by_cases hk : k ∈ Finset.Icc n N
    · rw [hazardStoppingWeights_of_mem hk]; obtain ⟨_, hkN⟩ := Finset.mem_Icc.mp hk
      refine mul_nonneg (hp_mem k hk ω).1 (Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr ?_)
      exact (hp_mem j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le.trans hkN⟩) ω).2
    · rw [hazardStoppingWeights_of_not_mem hk]
  · rw [Finset.sum_congr rfl fun k hk ↦ hazardStoppingWeights_of_mem hk ω,
      sum_Icc_mul_prod_one_sub_Ico,
      Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hnN, le_rfl⟩) (by simp [hpN ω]), sub_zero]

/-- **Sub-unit mass sharpness**: if every hazard rate on `Finset.Icc n N` satisfies `p k ω < 1`,
then the total stopping mass over `Finset.Icc n N` is strictly less than `1`. -/
theorem sum_hazardStoppingWeights_lt_one {p : ℕ → Ω → ℝ} {n N : ℕ} {ω : Ω}
    (hp_lt : ∀ k ∈ Finset.Icc n N, p k ω < 1) :
    ∑ k ∈ Finset.Icc n N, hazardStoppingWeights p n N k ω < 1 := by
  rw [Finset.sum_congr rfl fun k hk ↦ hazardStoppingWeights_of_mem hk ω,
    sum_Icc_mul_prod_one_sub_Ico]
  linarith [Finset.prod_pos fun k hk ↦ sub_pos.mpr (hp_lt k hk)]

/-- **Pathwise Dirac coincidence**: if `τ ω ∈ Finset.Icc n N`, `p j ω = 0` for
`j ∈ Finset.Ico n (τ ω)`, and `p (τ ω) ω = 1`, then `hazardStoppingWeights p n N` agrees with
`diracStoppingRule` at `ω` for all `k`. -/
theorem hazardStoppingWeights_eq_diracStoppingRule {p : ℕ → Ω → ℝ} {τ : Ω → ℕ} {n N : ℕ}
    {ω : Ω} (hτ_mem : τ ω ∈ Finset.Icc n N) (hp_zero : ∀ j ∈ Finset.Ico n (τ ω), p j ω = 0)
    (hp_one : p (τ ω) ω = 1) (k : ℕ) :
    hazardStoppingWeights p n N k ω = diracStoppingRule (fun ω' ↦ (τ ω' : WithTop ℕ)) k ω := by
  let τ' : Ω → WithTop ℕ := fun ω' ↦ (τ ω' : WithTop ℕ)
  change hazardStoppingWeights p n N k ω = diracStoppingRule τ' k ω
  obtain ⟨hnτ, _⟩ := Finset.mem_Icc.mp hτ_mem
  by_cases hk : k ∈ Finset.Icc n N
  · obtain ⟨hnk, _⟩ := Finset.mem_Icc.mp hk; rw [hazardStoppingWeights_of_mem hk]
    rcases lt_trichotomy k (τ ω) with hlt | rfl | hgt
    · rw [hp_zero k (Finset.mem_Ico.mpr ⟨hnk, hlt⟩), zero_mul,
        diracStoppingRule_of_ne (τ := τ') fun h ↦ hlt.ne' (WithTop.coe_injective h)]
    · rw [hp_one, one_mul, diracStoppingRule_of_eq (τ := τ') rfl]
      exact Finset.prod_eq_one fun j hj ↦ by rw [hp_zero j hj, sub_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hnτ, hgt⟩) (by rw [hp_one, sub_self]), mul_zero,
        diracStoppingRule_of_ne (τ := τ') fun h ↦ hgt.ne (WithTop.coe_injective h)]
  · rw [hazardStoppingWeights_of_not_mem hk, diracStoppingRule_of_ne (τ := τ') fun heq ↦ hk ?_]
    have hkeq : τ ω = k := WithTop.coe_injective heq; exact hkeq ▸ hτ_mem

end DiracAndHazardRules

section BellmanSnellConvexification
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω}

private lemma integrable_mul_bdd {f g : Ω → ℝ} (hf_meas : StronglyMeasurable f)
    (hf_bdd : ∀ ω, ‖f ω‖ ≤ 1) (hg : Integrable g μ) : Integrable (f * g) μ :=
  hg.bdd_mul (c := 1) hf_meas.aestronglyMeasurable (ae_of_all μ hf_bdd)

private lemma integrable_survival_mul_snell {Z P : ℕ → Ω → ℝ} {n N k : ℕ}
    (hZ_int : ∀ j ≤ N, Integrable (Z j) μ) (hP : IsRelaxedStoppingRule ℱ n N P) (hk : k ≤ N) :
    Integrable (relaxedSurvivalMass N k P * snellEnvelope Z ℱ μ N k) μ := by
  refine integrable_mul_bdd (by
    rw [show relaxedSurvivalMass N k P = ∑ j ∈ Finset.Icc k N, P j by
      ext ω; simp [relaxedSurvivalMass_def]]
    exact Finset.stronglyMeasurable_sum _ fun j _ ↦ (hP.stronglyMeasurable j).mono (ℱ.le j))
    (fun ω ↦ by
      rw [Real.norm_of_nonneg (hP.relaxedSurvivalMass_nonneg k ω)]
      exact hP.relaxedSurvivalMass_le_one k ω) (integrable_snellEnvelope hZ_int hk)

private lemma sum_Ico_sub_succ (g : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, (g k - g (k + 1)) = g n - g m := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ r hnr ih => rw [Finset.sum_Ico_succ_top hnr, ih]; ring

private lemma ae_eq_finset_sum {s : Finset ℕ} {f g : ℕ → Ω → ℝ}
    (h : ∀ k ∈ s, f k =ᵐ[μ] g k) :
    (fun ω ↦ ∑ k ∈ s, f k ω) =ᵐ[μ] fun ω ↦ ∑ k ∈ s, g k ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ s, f k ω = g k ω := by rw [eventually_all_finset]; exact h
  filter_upwards [hall] with ω hω using Finset.sum_congr rfl hω

private lemma condExp_snell_slack_ae [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {P : ℕ → Ω → ℝ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hP : IsRelaxedStoppingRule ℱ n N P) :
    snellEnvelope Z ℱ μ N n - μ[relaxedStoppedValue Z n N P | ℱ n] =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.Ico n N,
        μ[(fun ω' ↦ P k ω' * (snellEnvelope Z ℱ μ N k ω' - Z k ω') +
          relaxedSurvivalMass N (k + 1) P ω' *
            (snellEnvelope Z ℱ μ N k ω' -
              μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] ω')) | ℱ n] ω := by
  let U := snellEnvelope Z ℱ μ N; let S : ℕ → Ω → ℝ := fun k ↦ relaxedSurvivalMass N k P
  have hint_SU : ∀ k ≤ N, Integrable (S k * U k) μ := fun k hk ↦
    integrable_survival_mul_snell hZ_int hP hk
  have hint_PZ : ∀ k ≤ N, Integrable (P k * Z k) μ := fun k hk ↦
    integrable_mul_bdd ((hP.stronglyMeasurable k).mono (ℱ.le k))
      (fun ω ↦ by rw [Real.norm_of_nonneg (hP.nonneg k ω)]; exact hP.le_one k ω) (hZ_int k hk)
  have hstep : ∀ k ∈ Finset.Ico n N,
      μ[(fun ω' ↦ P k ω' * (U k ω' - Z k ω') +
          S (k + 1) ω' * (U k ω' - μ[U (k + 1) | ℱ k] ω')) | ℱ n] =ᵐ[μ]
        fun ω ↦ (μ[S k * U k | ℱ n] ω - μ[S (k + 1) * U (k + 1) | ℱ n] ω) -
          μ[P k * Z k | ℱ n] ω := by
    intro k hk; obtain ⟨hnk, hkN⟩ := Finset.mem_Ico.mp hk
    have hS_meas := hP.stronglyMeasurable_relaxedSurvivalMass_succ hk
    have hint_SC : Integrable (S (k + 1) * μ[U (k + 1) | ℱ k]) μ :=
      integrable_mul_bdd (hS_meas.mono (ℱ.le k)) (fun ω ↦ by
        rw [Real.norm_of_nonneg (hP.relaxedSurvivalMass_nonneg (k + 1) ω)]
        exact hP.relaxedSurvivalMass_le_one (k + 1) ω) integrable_condExp
    have hpull := condExp_mul_of_stronglyMeasurable_left hS_meas (hint_SU (k + 1) hkN)
      (integrable_snellEnvelope hZ_int hkN)
    rw [show (fun ω' ↦ P k ω' * (U k ω' - Z k ω') + S (k + 1) ω' * (U k ω' - μ[U (k + 1) | ℱ k] ω'))
        = (S k * U k - P k * Z k) - S (k + 1) * μ[U (k + 1) | ℱ k] by
      ext ω; have hsub : S k ω - S (k + 1) ω = P k ω := relaxedSurvivalMass_sub_succ hkN.le P ω
      simp only [Pi.sub_apply, Pi.mul_apply]
      linarith [show (P k ω + S (k + 1) ω) * U k ω = S k ω * U k ω by rw [← hsub]; ring]]
    filter_upwards [condExp_sub ((hint_SU k hkN.le).sub (hint_PZ k hkN.le)) hint_SC (ℱ n),
      condExp_sub (hint_SU k hkN.le) (hint_PZ k hkN.le) (ℱ n),
      (condExp_congr_ae (m := ℱ n) hpull.symm).trans
        (ℱ.condExp_condExp (S (k + 1) * U (k + 1)) hnk)] with ω e1 e2 e3
    simp only [Pi.sub_apply] at e1 e2 ⊢; linarith
  have hSn_ce : μ[S n * U n | ℱ n] = U n := by
    rw [show S n * U n = U n by ext ω; simp [S, relaxedSurvivalMass_def, hP.sum_eq_one ω]]
    exact condExp_of_stronglyMeasurable (ℱ.le n) (stronglyMeasurable_snellEnvelope hZ_meas hnN)
      (integrable_snellEnvelope hZ_int hnN)
  have hSN : S N * U N = P N * Z N := by ext ω; simp [S, U, snellEnvelope_self]
  have hIcc : Finset.Icc n N = insert N (Finset.Ico n N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  filter_upwards [ae_eq_finset_sum hstep,
    condExp_finsetSum (s := Finset.Icc n N) (f := fun k ↦ P k * Z k)
      (fun k hk ↦ hint_PZ k (Finset.mem_Icc.mp hk).2) (ℱ n)] with ω hsum_ω hrv_ω
  have hrv' : μ[relaxedStoppedValue Z n N P | ℱ n] ω =
      μ[P N * Z N | ℱ n] ω + ∑ k ∈ Finset.Ico n N, μ[P k * Z k | ℱ n] ω := by
    rw [show relaxedStoppedValue Z n N P = ∑ k ∈ Finset.Icc n N, (P k * Z k) by
        ext ω'; simp [relaxedStoppedValue_def], hrv_ω, Finset.sum_apply, hIcc,
      Finset.sum_insert (by simp)]
  rw [hsum_ω, Finset.sum_sub_distrib, sum_Ico_sub_succ (fun k ↦ μ[S k * U k | ℱ n] ω) hnN,
    hSn_ce, hSN]
  simp only [Pi.sub_apply, U]; linarith

/-- **Exact Bellman slack identity**: for `n ≤ N` and any admissible relaxed stopping rule `P` on
`[n, N]`, `∫ U_n - ∫ V_{n, N}(Z, P)` equals the sum of immediate-stopping and continuation
complementary-slackness integrals over `Finset.Ico n N`. -/
theorem integral_snellEnvelope_sub_relaxedStoppedValue [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {P : ℕ → Ω → ℝ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hP : IsRelaxedStoppingRule ℱ n N P) :
    ∫ ω, snellEnvelope Z ℱ μ N n ω ∂μ - ∫ ω, relaxedStoppedValue Z n N P ω ∂μ =
      ∑ k ∈ Finset.Ico n N, ∫ ω,
        (P k ω * (snellEnvelope Z ℱ μ N k ω - Z k ω) +
          relaxedSurvivalMass N (k + 1) P ω *
            (snellEnvelope Z ℱ μ N k ω - μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] ω)) ∂μ := by
  have hint := integral_congr_ae (condExp_snell_slack_ae hnN hZ_meas hZ_int hP)
  simp only [Pi.sub_apply] at hint
  rw [integral_sub (integrable_snellEnvelope hZ_int hnN) integrable_condExp,
    integral_condExp (ℱ.le n), integral_finsetSum _ (fun _ _ ↦ integrable_condExp)] at hint
  exact hint.trans (Finset.sum_congr rfl fun _ _ ↦ integral_condExp (ℱ.le n))

/-- **Conditional Bellman–Snell convexification**: for every admissible relaxed stopping rule `P` on
`[n, N]`, `μ[relaxedStoppedValue Z n N P | ℱ n] ≤ᵐ[μ] snellEnvelope Z ℱ μ N n`. -/
theorem condExp_relaxedStoppedValue_ae_le_snellEnvelope [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {P : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hP : IsRelaxedStoppingRule ℱ n N P) :
    μ[relaxedStoppedValue Z n N P | ℱ n] ≤ᵐ[μ] snellEnvelope Z ℱ μ N n := by
  by_cases hΩ : Nonempty Ω
  · have hnN : n ≤ N := hP.le_of_nonempty
    let D : ℕ → Ω → ℝ := fun k ω' ↦
      P k ω' * (snellEnvelope Z ℱ μ N k ω' - Z k ω') +
        relaxedSurvivalMass N (k + 1) P ω' *
          (snellEnvelope Z ℱ μ N k ω' - μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] ω')
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Ico n N, 0 ≤ μ[D k | ℱ n] ω := by
      rw [eventually_all_finset]
      exact fun k hk ↦ condExp_nonneg (ae_of_all μ fun ω ↦ add_nonneg
        (mul_nonneg (hP.nonneg k ω) (sub_nonneg.mpr (le_snellEnvelope Z ℱ μ N k ω)))
        (mul_nonneg (hP.relaxedSurvivalMass_nonneg (k + 1) ω)
          (sub_nonneg.mpr (condExp_snellEnvelope_succ_le (Finset.mem_Ico.mp hk).2 ω))))
    filter_upwards [condExp_snell_slack_ae hnN hZ_meas hZ_int hP, hall] with ω h1 h2
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico n N, μ[D k | ℱ n] ω := Finset.sum_nonneg h2
    simp only [Pi.sub_apply] at h1; linarith
  · simp only [not_nonempty_iff] at hΩ; exact ae_of_all μ fun ω ↦ False.elim (hΩ.false ω)

/-- Conditional optimality of `firstOptimalStoppingTime` over admissible relaxed stopping rules. -/
theorem condExp_relaxedStoppedValue_ae_le_firstOptimalStoppingTime [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {P : ℕ → Ω → ℝ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hP : IsRelaxedStoppingRule ℱ n N P) :
    μ[relaxedStoppedValue Z n N P | ℱ n] ≤ᵐ[μ]
      μ[stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n) | ℱ n] :=
  (condExp_relaxedStoppedValue_ae_le_snellEnvelope hZ_meas hZ_int hP).trans_eq
    (condExp_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int).symm

/-- Expected payoff under any admissible relaxed stopping rule is bounded by `∫ U_n`. -/
theorem integral_relaxedStoppedValue_le_snellEnvelope [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {P : ℕ → Ω → ℝ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hP : IsRelaxedStoppingRule ℱ n N P) :
    ∫ ω, relaxedStoppedValue Z n N P ω ∂μ ≤ ∫ ω, snellEnvelope Z ℱ μ N n ω ∂μ := by
  rw [← integral_condExp (ℱ.le n) (f := relaxedStoppedValue Z n N P)]
  exact integral_mono_ae integrable_condExp (integrable_snellEnvelope hZ_int hnN)
    (condExp_relaxedStoppedValue_ae_le_snellEnvelope hZ_meas hZ_int hP)

/-- Expected payoff under any admissible relaxed stopping rule is bounded by `∫ Z_{τ*}`. -/
theorem integral_relaxedStoppedValue_le_firstOptimalStoppingTime [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {P : ℕ → Ω → ℝ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hP : IsRelaxedStoppingRule ℱ n N P) :
    ∫ ω, relaxedStoppedValue Z n N P ω ∂μ ≤
      ∫ ω, stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n) ω ∂μ :=
  (integral_relaxedStoppedValue_le_snellEnvelope hnN hZ_meas hZ_int hP).trans_eq
    (integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int)

/-- **Attainment of optimal relaxed expected reward** by `firstOptimalStoppingTime Z ℱ μ N n`. -/
theorem isGreatest_integral_relaxedStoppedValue [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    IsGreatest
      ((fun P ↦ ∫ ω, relaxedStoppedValue Z n N P ω ∂μ) '' {P | IsRelaxedStoppingRule ℱ n N P})
      (∫ ω, stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n) ω ∂μ) := by
  have hadm := isAdmissibleStoppingTime_firstOptimalStoppingTime (μ := μ) hnN hZ_meas
  exact ⟨⟨diracStoppingRule (firstOptimalStoppingTime Z ℱ μ N n),
      isRelaxedStoppingRule_diracStoppingRule hadm,
      integral_congr_ae (ae_of_all μ fun ω ↦
        relaxedStoppedValue_diracStoppingRule Z (hadm.2.1 ω) (hadm.2.2 ω))⟩,
    fun y ⟨P, hP, hy⟩ ↦ hy ▸ integral_relaxedStoppedValue_le_firstOptimalStoppingTime hnN hZ_meas
      hZ_int hP⟩

/-- **Absence of a relaxation gap**: for `n ≤ N`, the supremum of expected payoffs over admissible
relaxed stopping rules equals the supremum over admissible pure stopping times. -/
theorem sSup_integral_relaxedStoppedValue_eq_sSup_stoppedValue [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    sSup ((fun P ↦ ∫ ω, relaxedStoppedValue Z n N P ω ∂μ) ''
        {P | IsRelaxedStoppingRule ℱ n N P}) =
      sSup ((fun τ ↦ ∫ ω, stoppedValue Z τ ω ∂μ) '' {τ | IsAdmissibleStoppingTime ℱ n N τ}) := by
  rw [(isGreatest_integral_relaxedStoppedValue (μ := μ) hnN hZ_meas hZ_int).csSup_eq,
    (isGreatest_integral_stoppedValue (μ := μ) hnN hZ_meas hZ_int).csSup_eq,
    integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int]

/-- **Sharp non-indifference uniqueness**: if `n ≤ N`, pre-horizon indifference sets
`{Z_k = μ[U_{k + 1} | ℱ_k]}` have `μ`-measure zero for `k ∈ Finset.Ico n N`, and `P` attains the
optimal expected reward, then `P k =ᵐ[μ] diracStoppingRule (firstOptimalStoppingTime Z ℱ μ N n) k`
for every `k`. -/
theorem ae_eq_diracStoppingRule_of_integral_relaxedStoppedValue_eq [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {P : ℕ → Ω → ℝ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hP : IsRelaxedStoppingRule ℱ n N P)
    (hopt : ∫ ω, relaxedStoppedValue Z n N P ω ∂μ =
      ∫ ω, stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n) ω ∂μ)
    (hno_tie : ∀ k ∈ Finset.Ico n N,
      μ {ω | Z k ω = μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] ω} = 0)
    (k : ℕ) :
    P k =ᵐ[μ] diracStoppingRule (firstOptimalStoppingTime Z ℱ μ N n) k := by
  let U := snellEnvelope Z ℱ μ N; let S : ℕ → Ω → ℝ := fun j ↦ relaxedSurvivalMass N j P
  let D : ℕ → Ω → ℝ := fun j ω ↦
    P j ω * (U j ω - Z j ω) + S (j + 1) ω * (U j ω - μ[U (j + 1) | ℱ j] ω)
  have hD_nonneg : ∀ j ∈ Finset.Ico n N, ∀ ω, 0 ≤ D j ω := fun j hj ω ↦
    add_nonneg (mul_nonneg (hP.nonneg j ω) (sub_nonneg.mpr (le_snellEnvelope Z ℱ μ N j ω)))
      (mul_nonneg (hP.relaxedSurvivalMass_nonneg (j + 1) ω)
        (sub_nonneg.mpr (condExp_snellEnvelope_succ_le (Finset.mem_Ico.mp hj).2 ω)))
  have hD_int : ∀ j ∈ Finset.Ico n N, Integrable (D j) μ := fun j hj ↦ by
    obtain ⟨_, hjN⟩ := Finset.mem_Ico.mp hj
    exact (integrable_mul_bdd ((hP.stronglyMeasurable j).mono (ℱ.le j))
      (fun ω ↦ by rw [Real.norm_of_nonneg (hP.nonneg j ω)]; exact hP.le_one j ω)
      ((integrable_snellEnvelope hZ_int hjN.le).sub (hZ_int j hjN.le))).add
      (integrable_mul_bdd ((hP.stronglyMeasurable_relaxedSurvivalMass_succ hj).mono (ℱ.le j))
        (fun ω ↦ by
          rw [Real.norm_of_nonneg (hP.relaxedSurvivalMass_nonneg (j + 1) ω)]
          exact hP.relaxedSurvivalMass_le_one (j + 1) ω)
        ((integrable_snellEnvelope hZ_int hjN.le).sub integrable_condExp))
  have hsum_zero : ∑ j ∈ Finset.Ico n N, ∫ ω, D j ω ∂μ = 0 := by
    rw [← integral_snellEnvelope_sub_relaxedStoppedValue hnN hZ_meas hZ_int hP,
      integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int, hopt,
      sub_self]
  have hint_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ integral_nonneg (hD_nonneg j hj)).mp hsum_zero
  have hall_D : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Ico n N, D j ω = 0 := by
    rw [eventually_all_finset]
    exact fun j hj ↦ (integral_eq_zero_iff_of_nonneg (hD_nonneg j hj) (hD_int j hj)).mp
      (hint_zero j hj)
  have hall_nt : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Ico n N, Z j ω ≠ μ[U (j + 1) | ℱ j] ω := by
    rw [eventually_all_finset]; exact fun j hj ↦ ae_iff.mpr (by simpa using hno_tie j hj)
  filter_upwards [hall_D, hall_nt] with ω hωD hω_nt
  have hge := le_firstOptimalStoppingTime Z ℱ μ N n ω
  have hle := firstOptimalStoppingTime_le Z ℱ μ hnN ω
  have hsv := stoppedValue_snellEnvelope_firstOptimalStoppingTime Z ℱ μ hnN ω
  lift firstOptimalStoppingTime Z ℱ μ N n ω to ℕ
    using ne_top_of_le_ne_top WithTop.coe_ne_top hle with m hm
  have hm_ge : n ≤ m := WithTop.coe_le_coe.mp hge; have hm_le : m ≤ N := WithTop.coe_le_coe.mp hle
  have hUm_eq_Zm : U m ω = Z m ω := by
    rwa [stoppedValue_of_eq hm.symm, stoppedValue_of_eq hm.symm] at hsv
  have hzero_before : ∀ j ∈ Finset.Ico n m, P j ω = 0 := fun j hj ↦ by
    obtain ⟨hnj, hjm⟩ := Finset.mem_Ico.mp hj; have hjN : j < N := hjm.trans_le hm_le
    have hZj_lt : Z j ω < U j ω :=
      (lt_firstOptimalStoppingTime_iff hnN hjN.le).mp
        (by rw [← hm]; exact WithTop.coe_lt_coe.mpr hjm) j (Finset.mem_Icc.mpr ⟨hnj, le_rfl⟩)
    have hDj := hωD j (Finset.mem_Ico.mpr ⟨hnj, hjN⟩)
    have hterm2 : 0 ≤ S (j + 1) ω * (U j ω - μ[U (j + 1) | ℱ j] ω) :=
      mul_nonneg (hP.relaxedSurvivalMass_nonneg (j + 1) ω)
        (sub_nonneg.mpr (condExp_snellEnvelope_succ_le hjN ω))
    exact (mul_eq_zero.mp (le_antisymm (by linarith)
      (mul_nonneg (hP.nonneg j ω) (sub_nonneg.mpr hZj_lt.le)))).resolve_right
      (sub_ne_zero.mpr hZj_lt.ne')
  have hzero_after : ∀ j ∈ Finset.Icc (m + 1) N, P j ω = 0 := fun j hj ↦ by
    have hm_lt : m < N := by
      have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega
    have hm_Ico : m ∈ Finset.Ico n N := Finset.mem_Ico.mpr ⟨hm_ge, hm_lt⟩
    have hUm_max := snellEnvelope_of_lt Z ℱ μ hm_lt ω
    have hCm_lt : μ[U (m + 1) | ℱ m] ω < U m ω := by
      rw [hUm_eq_Zm]
      exact lt_of_le_of_ne (by linarith [le_max_right (Z m ω) (μ[U (m + 1) | ℱ m] ω)])
        (hω_nt m hm_Ico).symm
    have hDm := hωD m hm_Ico
    have hSm_zero : S (m + 1) ω * (U m ω - μ[U (m + 1) | ℱ m] ω) = 0 := by
      have : P m ω * (U m ω - Z m ω) = 0 := by simp [hUm_eq_Zm]
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hP.nonneg i ω).mp
      ((mul_eq_zero.mp hSm_zero).resolve_right (sub_ne_zero.mpr hCm_lt.ne')) j hj
  have herase_zero : ∀ j ∈ (Finset.Icc n N).erase m, P j ω = 0 := fun j hj ↦ by
    obtain ⟨hjm_ne, hj_Icc⟩ := Finset.mem_erase.mp hj
    obtain ⟨hnj, hjN⟩ := Finset.mem_Icc.mp hj_Icc
    exact (lt_or_gt_of_ne hjm_ne).elim (fun hlt ↦ hzero_before j (Finset.mem_Ico.mpr ⟨hnj, hlt⟩))
      (fun hgt ↦ hzero_after j (Finset.mem_Icc.mpr ⟨hgt, hjN⟩))
  have hPm_eq_one : P m ω = 1 := by
    have hsum := hP.sum_eq_one ω
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩),
      Finset.sum_eq_zero herase_zero] at hsum; linarith
  by_cases hkm : k = m
  · subst hkm; rw [hPm_eq_one]; exact (diracStoppingRule_of_eq hm.symm).symm
  · have hPk_zero : P k ω = 0 := by
      by_cases hk_mem : k ∈ Finset.Icc n N
      · exact herase_zero k (Finset.mem_erase.mpr ⟨hkm, hk_mem⟩)
      · exact hP.eq_zero_of_not_mem hk_mem ω
    rw [hPk_zero]
    exact (diracStoppingRule_of_ne fun heq ↦
      hkm (WithTop.coe_injective (heq.symm.trans hm.symm))).symm

end BellmanSnellConvexification

section DiscreteTvStability
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω}

/-- **Pathwise discrete total-variation distance**
`(1 / 2) * ∑ k ∈ Finset.Icc n N, |P k ω - Q k ω|`. -/
noncomputable def discreteRuleTvDist (n N : ℕ) (P Q : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc n N, |P k ω - Q k ω|

/-- Definitional unfolding of `ProbabilityTheory.discreteRuleTvDist`. -/
lemma discreteRuleTvDist_def (n N : ℕ) (P Q : ℕ → Ω → ℝ) (ω : Ω) :
    discreteRuleTvDist n N P Q ω = (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc n N, |P k ω - Q k ω| := rfl

@[simp, grind =]
theorem discreteRuleTvDist_self (n N : ℕ) (P : ℕ → Ω → ℝ) (ω : Ω) :
    discreteRuleTvDist n N P P ω = 0 := by simp [discreteRuleTvDist_def]

/-- Pointwise nonnegativity of `discreteRuleTvDist`. -/
theorem discreteRuleTvDist_nonneg (n N : ℕ) (P Q : ℕ → Ω → ℝ) (ω : Ω) :
    0 ≤ discreteRuleTvDist n N P Q ω :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Symmetry of `discreteRuleTvDist`. -/
theorem discreteRuleTvDist_comm (n N : ℕ) (P Q : ℕ → Ω → ℝ) (ω : Ω) :
    discreteRuleTvDist n N P Q ω = discreteRuleTvDist n N Q P ω := by
  simp_rw [discreteRuleTvDist_def, abs_sub_comm]

/-- Pointwise triangle inequality for `discreteRuleTvDist`. -/
theorem discreteRuleTvDist_triangle (n N : ℕ) (P Q R : ℕ → Ω → ℝ) (ω : Ω) :
    discreteRuleTvDist n N P R ω ≤
      discreteRuleTvDist n N P Q ω + discreteRuleTvDist n N Q R ω := by
  rw [discreteRuleTvDist_def, discreteRuleTvDist_def, discreteRuleTvDist_def, ← mul_add,
    ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ abs_sub_le (P k ω) (Q k ω) (R k ω)) (by positivity)

/-- Between two admissible relaxed stopping rules on `[n, N]`, `discreteRuleTvDist ≤ 1`. -/
theorem discreteRuleTvDist_le_one {n N : ℕ} {P Q : ℕ → Ω → ℝ}
    (hP : IsRelaxedStoppingRule ℱ n N P) (hQ : IsRelaxedStoppingRule ℱ n N Q) (ω : Ω) :
    discreteRuleTvDist n N P Q ω ≤ 1 := by
  rw [discreteRuleTvDist_def]
  have hsum : ∑ k ∈ Finset.Icc n N, |P k ω - Q k ω| ≤ 2 := by
    calc
      ∑ k ∈ Finset.Icc n N, |P k ω - Q k ω|
        ≤ ∑ k ∈ Finset.Icc n N, (P k ω + Q k ω) := Finset.sum_le_sum fun k _ ↦ by
            have := abs_sub (P k ω) (Q k ω)
            rwa [abs_of_nonneg (hP.nonneg k ω), abs_of_nonneg (hQ.nonneg k ω)] at this
      _ = 2 := by rw [Finset.sum_add_distrib, hP.sum_eq_one ω, hQ.sum_eq_one ω]; norm_num
  linarith

/-- Between two Dirac stopping rules taking values in `[n, N]` at `ω`, `discreteRuleTvDist` equals
`0` when `τ ω = τ' ω` and `1` when `τ ω ≠ τ' ω`. -/
theorem discreteRuleTvDist_dirac_dirac {n N : ℕ} {τ τ' : Ω → WithTop ℕ} {ω : Ω}
    (hτ_ge : (n : WithTop ℕ) ≤ τ ω) (hτ_le : τ ω ≤ (N : WithTop ℕ))
    (hτ'_ge : (n : WithTop ℕ) ≤ τ' ω) (hτ'_le : τ' ω ≤ (N : WithTop ℕ)) :
    discreteRuleTvDist n N (diracStoppingRule τ) (diracStoppingRule τ') ω =
      if τ ω = τ' ω then 0 else 1 := by
  by_cases heq : τ ω = τ' ω
  · simp [discreteRuleTvDist_def, diracStoppingRule_def, heq]
  · simp only [heq, ↓reduceIte, discreteRuleTvDist_def]
    lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hτ_le with a ha
    lift τ' ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hτ'_le with b hb
    have hab : a ≠ b := fun h ↦ heq (h ▸ rfl)
    have ha_mem : a ∈ Finset.Icc n N :=
      Finset.mem_Icc.mpr ⟨WithTop.coe_le_coe.mp hτ_ge, WithTop.coe_le_coe.mp hτ_le⟩
    have hb_mem : b ∈ (Finset.Icc n N).erase a := Finset.mem_erase.mpr ⟨hab.symm,
      Finset.mem_Icc.mpr ⟨WithTop.coe_le_coe.mp hτ'_ge, WithTop.coe_le_coe.mp hτ'_le⟩⟩
    rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hb_mem]
    have ha_val : |diracStoppingRule τ a ω - diracStoppingRule τ' a ω| = 1 := by
      rw [diracStoppingRule_of_eq ha.symm,
        diracStoppingRule_of_ne fun h ↦ hab (WithTop.coe_injective (hb.trans h)).symm]; norm_num
    have hb_val : |diracStoppingRule τ b ω - diracStoppingRule τ' b ω| = 1 := by
      rw [diracStoppingRule_of_ne fun h ↦ hab (WithTop.coe_injective (ha.trans h)),
        diracStoppingRule_of_eq hb.symm]; norm_num
    rw [ha_val, hb_val, Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨hkb, hk_erase⟩ := Finset.mem_erase.mp hk
      rw [diracStoppingRule_of_ne fun h ↦
          (Finset.mem_erase.mp hk_erase).1 (WithTop.coe_injective (ha.trans h)).symm,
        diracStoppingRule_of_ne fun h ↦ hkb (WithTop.coe_injective (hb.trans h)).symm,
        sub_self, abs_zero]]; norm_num

/-- Total-variation distance from `P` to `diracStoppingRule τ` at `τ ω = k ∈ Finset.Icc n N`. -/
theorem discreteRuleTvDist_dirac_right {n N k : ℕ} {P : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {ω : Ω}
    (hP : IsRelaxedStoppingRule ℱ n N P) (hk : k ∈ Finset.Icc n N)
    (hτ : τ ω = (k : WithTop ℕ)) :
    discreteRuleTvDist n N P (diracStoppingRule τ) ω = 1 - P k ω := by
  rw [discreteRuleTvDist_def, ← Finset.add_sum_erase _ _ hk]
  have hk_term : |P k ω - diracStoppingRule τ k ω| = 1 - P k ω := by
    rw [diracStoppingRule_of_eq hτ, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hP.le_one k ω))]
  have hsum := hP.sum_eq_one ω; rw [← Finset.add_sum_erase _ _ hk] at hsum
  rw [hk_term, Finset.sum_congr rfl fun j hj ↦ by
    rw [diracStoppingRule_of_ne fun h ↦
      (Finset.mem_erase.mp hj).1 (WithTop.coe_injective (h.symm.trans hτ)),
      sub_zero, abs_of_nonneg (hP.nonneg j ω)]]; linarith

/-- Pointwise Lipschitz bound of `relaxedStoppedValue` with respect to `discreteRuleTvDist`. -/
theorem abs_relaxedStoppedValue_sub_le_mul_discreteRuleTvDist (Z : ℕ → Ω → ℝ) (n N : ℕ)
    (P Q : ℕ → Ω → ℝ) (ω : Ω) :
    |relaxedStoppedValue Z n N P ω - relaxedStoppedValue Z n N Q ω| ≤
      2 * (∑ k ∈ Finset.Icc n N, |Z k ω|) * discreteRuleTvDist n N P Q ω := by
  let M := ∑ j ∈ Finset.Icc n N, |Z j ω|
  rw [show relaxedStoppedValue Z n N P ω - relaxedStoppedValue Z n N Q ω =
      ∑ k ∈ Finset.Icc n N, (P k ω - Q k ω) * Z k ω by
      simp only [relaxedStoppedValue_def, ← Finset.sum_sub_distrib, sub_mul],
    discreteRuleTvDist_def]
  calc
    |∑ k ∈ Finset.Icc n N, (P k ω - Q k ω) * Z k ω|
      ≤ ∑ k ∈ Finset.Icc n N, |(P k ω - Q k ω) * Z k ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc n N, |P k ω - Q k ω| * M := Finset.sum_le_sum fun k hk ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (Z j ω)) hk) (abs_nonneg _)
    _ = 2 * M * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc n N, |P k ω - Q k ω|) := by
        rw [← Finset.sum_mul]; ring

/-- **$L^2$ total-variation stability for relaxed stopping rules** on a finite measure space. -/
theorem abs_integral_relaxedStoppedValue_sub_le_l2_tv [IsFiniteMeasure μ] {Z : ℕ → Ω → ℝ}
    {n N : ℕ} {P Q : ℕ → Ω → ℝ} (hZ_lp : ∀ k ∈ Finset.Icc n N, MemLp (Z k) 2 μ)
    (hP : IsRelaxedStoppingRule ℱ n N P) (hQ : IsRelaxedStoppingRule ℱ n N Q) :
    |∫ ω, relaxedStoppedValue Z n N P ω ∂μ - ∫ ω, relaxedStoppedValue Z n N Q ω ∂μ| ≤
      2 * (eLpNorm (fun ω ↦ ∑ k ∈ Finset.Icc n N, |Z k ω|) 2 μ).toReal *
        (eLpNorm (discreteRuleTvDist n N P Q) 2 μ).toReal := by
  have hZ_int : ∀ k ∈ Finset.Icc n N, Integrable (Z k) μ := fun k hk ↦
    (hZ_lp k hk).integrable one_le_two
  have hint_P := integrable_relaxedStoppedValue hZ_int hP
  have hint_Q := integrable_relaxedStoppedValue hZ_int hQ
  let M : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc n N, |Z k ω|
  let D : Ω → ℝ := discreteRuleTvDist n N P Q
  have hM_lp : MemLp M 2 μ := by
    simpa [M, Real.norm_eq_abs] using
      (memLp_finsetSum (Finset.Icc n N) fun k hk ↦ (hZ_lp k hk).norm)
  have hD_meas : StronglyMeasurable D := by
    rw [show D = (fun _ ↦ (1 / 2 : ℝ)) * ∑ k ∈ Finset.Icc n N, fun ω ↦ ‖(P k - Q k) ω‖ by
      ext ω; simp [D, discreteRuleTvDist_def, Real.norm_eq_abs]]
    exact stronglyMeasurable_const.mul <| Finset.stronglyMeasurable_sum _ fun k _ ↦
      (((hP.stronglyMeasurable k).mono (ℱ.le k)).sub
        ((hQ.stronglyMeasurable k).mono (ℱ.le k))).norm
  have hD_lp : MemLp D 2 μ := MemLp.of_bound hD_meas.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ by
    rw [Real.norm_of_nonneg (discreteRuleTvDist_nonneg n N P Q ω)]
    exact discreteRuleTvDist_le_one hP hQ ω)
  have hint_MD : Integrable (M • D) μ := by simpa [Pi.smul_def] using hM_lp.integrable_mul hD_lp
  have hint_eq : ∫ ω, M ω * D ω ∂μ = (eLpNorm (M • D) 1 μ).toReal := by
    rw [show (fun ω ↦ M ω * D ω) = fun ω ↦ ‖(M • D) ω‖ by
        ext ω; change M ω * D ω = |M ω * D ω|
        exact (abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg (Z k ω))
          (discreteRuleTvDist_nonneg n N P Q ω))).symm,
      integral_norm_eq_lintegral_eNorm hint_MD.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hint_MD.aestronglyMeasurable]
  have htoReal :
      (eLpNorm (M • D) 1 μ).toReal ≤ (eLpNorm M 2 μ).toReal * (eLpNorm D 2 μ).toReal := by
    rw [← ENNReal.toReal_mul]; exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top hM_lp.eLpNorm_lt_top.ne hD_lp.eLpNorm_lt_top.ne)
      (eLpNorm_smul_le_mul_eLpNorm hM_lp.aestronglyMeasurable hD_lp.aestronglyMeasurable)
  rw [← integral_sub hint_P hint_Q]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hint_P.sub hint_Q).abs
    (by simpa [Pi.smul_def] using hint_MD.const_mul 2) fun ω ↦ by
      simpa [mul_assoc] using
        abs_relaxedStoppedValue_sub_le_mul_discreteRuleTvDist Z n N P Q ω).trans ?_)
  rw [integral_const_mul 2 _, hint_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left htoReal zero_le_two

/-- **$L^2$ disagreement stability for admissible stopping times** on `[n, N]`. -/
theorem abs_integral_stoppedValue_sub_le_sqrt_measureReal_ne [IsFiniteMeasure μ] {Z : ℕ → Ω → ℝ}
    {n N : ℕ} {τ τ' : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ n N τ)
    (hτ' : IsAdmissibleStoppingTime ℱ n N τ') (hZ_lp : ∀ k ∈ Finset.Icc n N, MemLp (Z k) 2 μ) :
    |∫ ω, stoppedValue Z τ ω ∂μ - ∫ ω, stoppedValue Z τ' ω ∂μ| ≤
      2 * (eLpNorm (fun ω ↦ ∑ k ∈ Finset.Icc n N, |Z k ω|) 2 μ).toReal *
        Real.sqrt (μ.real {ω | τ ω ≠ τ' ω}) := by
  have hP := isRelaxedStoppingRule_diracStoppingRule hτ
  have hQ := isRelaxedStoppingRule_diracStoppingRule hτ'
  rw [show stoppedValue Z τ = relaxedStoppedValue Z n N (diracStoppingRule τ) from
      funext fun ω ↦ (relaxedStoppedValue_diracStoppingRule Z (hτ.2.1 ω) (hτ.2.2 ω)).symm,
    show stoppedValue Z τ' = relaxedStoppedValue Z n N (diracStoppingRule τ') from
      funext fun ω ↦ (relaxedStoppedValue_diracStoppingRule Z (hτ'.2.1 ω) (hτ'.2.2 ω)).symm]
  have htv_eq : discreteRuleTvDist n N (diracStoppingRule τ) (diracStoppingRule τ') =
      {ω | τ ω ≠ τ' ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; rw [discreteRuleTvDist_dirac_dirac (hτ.2.1 ω) (hτ.2.2 ω) (hτ'.2.1 ω) (hτ'.2.2 ω)]
    by_cases h : τ ω = τ' ω <;> simp [h]
  have hne_meas : MeasurableSet {ω | τ ω ≠ τ' ω} := by
    refine (?_ : MeasurableSet {ω | τ ω = τ' ω}).compl
    rw [show {ω | τ ω = τ' ω} =
        ⋃ k ∈ Finset.Icc n N, ({ω | τ ω = (k : WithTop ℕ)} ∩ {ω | τ' ω = (k : WithTop ℕ)}) by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      refine ⟨fun heq ↦ ?_, fun ⟨_, _, hk1, hk2⟩ ↦ hk1.trans hk2.symm⟩
      have hge := hτ.2.1 ω; have hle := hτ.2.2 ω
      lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle with k hk
      exact ⟨k, Finset.mem_Icc.mpr ⟨WithTop.coe_le_coe.mp hge, WithTop.coe_le_coe.mp hle⟩,
        rfl, heq.symm⟩]
    exact Finset.measurableSet_biUnion _ fun k _ ↦
      (ℱ.le k _ (hτ.1.measurableSet_eq k)).inter (ℱ.le k _ (hτ'.1.measurableSet_eq k))
  refine (abs_integral_relaxedStoppedValue_sub_le_l2_tv hZ_lp hP hQ).trans_eq ?_
  rw [htv_eq, eLpNorm_indicator_const hne_meas.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
  simp only [eNorm_one, one_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  rfl

end DiscreteTvStability

section Witnesses

private noncomputable def pathRandomizedRule : ℕ → Bool → ℝ
  | 0, _ => 1 / 2 | 1, b => if b then 1 / 2 else 0 | 2, b => if b then 0 else 1 / 2 | _ + 3, _ => 0

private def anticipatingRule : ℕ → Bool → ℝ
  | 0, b => if b then 1 else 0 | 1, b => if b then 0 else 1 | _ + 2, _ => 0

private noncomputable def halfSplitRule : ℕ → Bool → ℝ
  | 0, _ => 1 / 2 | 1, _ => 1 / 2 | _ + 2, _ => 0

private lemma stronglyAdapted_fairCoinFiltration_of_const_zero {P : ℕ → Bool → ℝ} (c : ℝ)
    (h0 : ∀ b, P 0 b = c) (k : ℕ) : StronglyMeasurable[fairCoinFiltration k] (P k) := by
  cases k with
  | zero => rw [fairCoinFiltration_zero, funext h0]; exact stronglyMeasurable_const
  | succ _ =>
    rw [fairCoinFiltration_succ]; let : MeasurableSpace Bool := ⊤
    exact Measurable.stronglyMeasurable fun _ _ ↦ trivial

/-- Positive non-degenerate witness for `ProbabilityTheory.IsRelaxedStoppingRule` on `Bool`. -/
theorem exists_isRelaxedStoppingRule :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (P : ℕ → Bool → ℝ),
      IsRelaxedStoppingRule ℱ 0 2 P ∧
        (∀ b, 0 < P 0 b ∧ P 0 b < 1) ∧ P 1 true ≠ P 1 false := by
  refine ⟨fairCoinFiltration, pathRandomizedRule,
    ⟨fun k _ ↦ stronglyAdapted_fairCoinFiltration_of_const_zero (1 / 2) (fun _ ↦ rfl) k,
      ?_, ?_, ?_⟩, fun _ ↦ by norm_num [pathRandomizedRule], by simp [pathRandomizedRule]⟩
  · intro k b; match k with
    | 0 | _ + 3 => norm_num [pathRandomizedRule]
    | 1 | 2 => cases b <;> norm_num [pathRandomizedRule]
  · intro k hk _; match k with
    | 0 | 1 | 2 => exact absurd (by decide : _ ∈ Finset.Icc 0 2) hk | _ + 3 => rfl
  · intro b; rw [show Finset.Icc 0 2 = {0, 1, 2} by decide]
    cases b <;> norm_num [pathRandomizedRule]

/-- Negative non-degenerate witness for `ProbabilityTheory.IsRelaxedStoppingRule` on `Bool`. -/
theorem exists_not_isRelaxedStoppingRule :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (P : ℕ → Bool → ℝ),
      (∀ k b, 0 ≤ P k b) ∧ (∀ k, k ∉ Finset.Icc 0 1 → ∀ b, P k b = 0) ∧
        (∀ b, ∑ k ∈ Finset.Icc 0 1, P k b = 1) ∧ ¬ IsRelaxedStoppingRule ℱ 0 1 P := by
  refine ⟨fairCoinFiltration, anticipatingRule, ?_, ?_, ?_, ?_⟩
  · intro k b; match k with
    | 0 | 1 => cases b <;> norm_num [anticipatingRule] | _ + 2 => norm_num [anticipatingRule]
  · intro k hk _; match k with
    | 0 | 1 => exact absurd (by decide : _ ∈ Finset.Icc 0 1) hk | _ + 2 => rfl
  · intro b; rw [show Finset.Icc 0 1 = {0, 1} by decide]; cases b <;> norm_num [anticipatingRule]
  · intro hP
    have hmeas := hP.stronglyMeasurable 0; rw [fairCoinFiltration_zero] at hmeas
    have hset : MeasurableSet[(⊥ : MeasurableSpace Bool)]
        ((anticipatingRule 0) ⁻¹' ({1} : Set ℝ)) := hmeas.measurable (measurableSet_singleton 1)
    rw [show (anticipatingRule 0) ⁻¹' ({1} : Set ℝ) = {true} by
      ext b; cases b <;> simp [anticipatingRule], MeasurableSpace.measurableSet_bot_iff] at hset
    exact hset.elim (Set.singleton_ne_empty true) fun huniv ↦
      Bool.false_ne_true (Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ false))

/-- **Indifference-tie counterexample**: on `Bool` with fair Bernoulli measure, horizon `N = 1`, and
constant reward `Z = 1`, the `(1 / 2, 1 / 2)` relaxed rule attains the optimal expected reward yet
agrees `μ`-almost everywhere with no Dirac stopping rule. -/
theorem exists_relaxed_maximizer_not_ae_dirac :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z P : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ Z ∧
        IsRelaxedStoppingRule ℱ 0 1 P ∧
        ∫ b, relaxedStoppedValue Z 0 1 P b ∂μ =
          ∫ b, stoppedValue Z (firstOptimalStoppingTime Z ℱ μ 1 0) b ∂μ ∧
        ¬ ∃ τ, IsAdmissibleStoppingTime ℱ 0 1 τ ∧ ∀ k, P k =ᵐ[μ] diracStoppingRule τ k := by
  let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let Z : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hP : IsRelaxedStoppingRule fairCoinFiltration 0 1 halfSplitRule := by
    refine ⟨fun k _ ↦ stronglyAdapted_fairCoinFiltration_of_const_zero (1 / 2) (fun _ ↦ rfl) k,
      fun k _ ↦ ?_, fun k hk _ ↦ ?_, fun _ ↦ ?_⟩
    · match k with | 0 | 1 | _ + 2 => norm_num [halfSplitRule]
    · match k with | 0 | 1 => exact absurd (by decide : _ ∈ Finset.Icc 0 1) hk | _ + 2 => rfl
    · rw [show Finset.Icc 0 1 = {0, 1} by decide]; norm_num [halfSplitRule]
  have hZ_adp : StronglyAdapted fairCoinFiltration Z :=
    stronglyAdapted_fairCoinFiltration_of_const_zero 1 (fun _ ↦ rfl)
  have hsv_one : ∀ b, stoppedValue Z (firstOptimalStoppingTime Z fairCoinFiltration μ 1 0) b =
      1 := fun b ↦ by
    have hle := firstOptimalStoppingTime_le Z fairCoinFiltration μ zero_le_one b
    lift firstOptimalStoppingTime Z fairCoinFiltration μ 1 0 b to ℕ
      using ne_top_of_le_ne_top WithTop.coe_ne_top hle with k hk
    exact stoppedValue_of_eq hk.symm
  refine ⟨μ, fairCoinFiltration, Z, halfSplitRule, inferInstance, hZ_adp, hP, ?_, ?_⟩
  · refine integral_congr_ae (ae_of_all μ fun b ↦ ?_)
    rw [relaxedStoppedValue_def, show Finset.Icc 0 1 = {0, 1} by decide, hsv_one b]
    norm_num [halfSplitRule, Z]
  · rintro ⟨τ, _, hae⟩
    have huniv : {b : Bool | halfSplitRule 0 b ≠ diracStoppingRule τ 0 b} = Set.univ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, halfSplitRule,
        diracStoppingRule_def]; split_ifs <;> norm_num
    exact one_ne_zero (measure_univ (μ := μ) ▸ (huniv ▸ ae_iff.mp (hae 0)))

end Witnesses

end ProbabilityTheory
