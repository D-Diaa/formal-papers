module

public import PaperLib.Probability.StatisticalMechanics.WeightedGraphEncoding
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.StatisticalMechanics.MultivariateHardCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hard-Core Tree-Threshold Base Cases, Slack Bounds, and Sharpness

This module establishes unconditional base-case mixing and exact deterministic approximation
results for the multivariate hard-core model (`SimpleGraph.mvHardCorePartition`,
`SimpleGraph.mvHardCoreGibbs`), together with quantitative slack bounds, antitonicity, asymptotic
scaling inequalities, and positive and negative sharpness witnesses at the $\Delta$-regular tree
uniqueness threshold $\lambda_c(\Delta)$ (`SimpleGraph.hardCoreTreeThreshold`).

## Main declarations

- **Base-case mixing and deterministic approximation**:
  - `SimpleGraph.mixingTime_mvGlauberMatrix_fin_one_le_one`: on a single-vertex graph, one step
    of multivariate Glauber dynamics lands directly on `SimpleGraph.mvHardCoreGibbs`, so the
    mixing time is at most $1$.
  - `SimpleGraph.emptyGraph_fptas_baseCase`: on the edgeless graph $\perp$ on `Fin n`,
    `PaperLib.Probability.StatisticalMechanics.emptyGraphPartitionProg` deterministically computes
    an exact multiplicative approximation to `SimpleGraph.mvHardCorePartition` in at most
    $10(n + 1)$ steps.
- **Tree-threshold slack, monotonicity, and scaling bounds**:
  - `SimpleGraph.hardCoreTreeThresholdReal_le_exp_two_div`: upper bound
    $\lambda_c(\Delta) \le e^2 / (\Delta - 2)$ for $\Delta \ge 3$.
  - `SimpleGraph.hardCoreTreeThresholdReal_antitone`: antitonicity of $\lambda_c(\Delta)$ for
    $\Delta \ge 3$.
  - `SimpleGraph.exists_gap_of_lt_hardCoreTreeThreshold`: every activity
    $\lambda < \lambda_c(\Delta)$ admits an explicit multiplicative slack $\eta \in (0, 1]$.
  - `SimpleGraph.exists_uniform_gap_of_const_activity`: uniform slack $\eta \in (0, 1]$ across
    all degrees $\Delta \ge 2$ with $\lambda < \lambda_c(\Delta)$.
  - `SimpleGraph.exists_gap_of_lt_exp_div`: any activity $\lambda < e / \Delta$ (for
    $\Delta \ge 2$) lies strictly below $\lambda_c(\Delta)$ with an explicit slack
    $\eta \in (0, 1]$.
  - `SimpleGraph.log_nat_le_two_mul_nat_mul_log`: elementary inequality $\log n \le 2 n \log \Delta$
    for $n \ge 1$ and $\Delta \ge 2$.
  - `SimpleGraph.weight_le_four_of_le_mul_threshold`: automatic activity cap $w \le 4$ below
    $(1 - \eta)\lambda_c(\Delta)$ for $\Delta \ge 3$.
- **Positive and negative threshold sharpness witnesses**:
  - `SimpleGraph.hardCoreTreeThreshold_witness_three_two`: positive witness at $\Delta = 3$,
    $\lambda = 2 < 4 = \lambda_c(3)$, with slack $\eta = 1 / 2$.
  - `SimpleGraph.not_exists_gap_of_hardCoreTreeThreshold_le`: sharpness theorem showing that no
    positive slack $\eta > 0$ exists when $\Delta \ge 3$ and $\lambda_c(\Delta) \le \lambda$.
  - `SimpleGraph.not_hardCoreTreeThreshold_witness_three_four`: negative sharpness witness at
    the critical value $\Delta = 3$, $\lambda = 4 = \lambda_c(3)$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped BigOperators NNReal ENNReal
open PaperLib.Computability.Complexity.RealRAM PaperLib.Probability.StatisticalMechanics Finset

namespace SimpleGraph

/-! ### 1. Unconditional Base-Case Mixing and Deterministic Approximation -/

section BaseCases

/-- On `Fin 1`, the singleton `{0}` is an independent set for every simple graph `G`. -/
private def finOneSingletonIndep (G : SimpleGraph (Fin 1)) : G.IndepSet :=
  ⟨{0}, by
    intro u hu v hv huv
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact absurd (hu.trans hv.symm) huv⟩

/-- On `Fin 1`, every independent set is either empty or `{0}`. -/
private lemma finOne_indepSet_eq_empty_or_singleton (G : SimpleGraph (Fin 1)) (I : G.IndepSet) :
    I = IndepSet.empty G ∨ I = finOneSingletonIndep G := by
  by_cases h0 : (0 : Fin 1) ∈ I.val
  · right
    apply Subtype.ext
    ext x
    fin_cases x
    simp [finOneSingletonIndep, h0]
  · left
    apply Subtype.ext
    ext x
    fin_cases x
    simp [h0]

/-- On `Fin 1`, the multivariate hard-core partition function equals `1 + w 0`. -/
private lemma mvHardCorePartition_fin_one (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj]
    (w : Fin 1 → ℝ≥0) : G.mvHardCorePartition w = 1 + w 0 := by
  have huniv :
      (Finset.univ : Finset G.IndepSet) = {IndepSet.empty G, finOneSingletonIndep G} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact finOne_indepSet_eq_empty_or_singleton G I
  have hne : IndepSet.empty G ≠ finOneSingletonIndep G := by
    intro h
    have hval := congrArg Subtype.val h
    simp [finOneSingletonIndep] at hval
  rw [mvHardCorePartition_def, huniv, Finset.sum_pair hne, mvHardCoreWeight_empty,
    mvHardCoreWeight_def]
  simp [finOneSingletonIndep]

/-- On `Fin 1`, every row of `G.mvGlauberMatrix w` coincides with `G.mvHardCoreGibbs w`. -/
private lemma mvGlauberMatrix_fin_one_eq_gibbs (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj]
    (w : Fin 1 → ℝ≥0) (I J : G.IndepSet) :
    G.mvGlauberMatrix w I J = G.mvHardCoreGibbs w J := by
  have herase : I.erase 0 = IndepSet.empty G := by
    apply Subtype.ext
    ext x
    fin_cases x
    simp
  have hocc : I.occupy 0 = finOneSingletonIndep G := by
    have hins : insert (0 : Fin 1) I.val = {0} := by
      ext x
      fin_cases x
      simp
    have hindep : G.IsIndepSet (↑(insert (0 : Fin 1) I.val) : Set (Fin 1)) := by
      rw [hins]
      exact (finOneSingletonIndep G).property
    apply Subtype.ext
    rw [IndepSet.occupy_val_of_indep I 0 hindep, hins]
    rfl
  have hne : finOneSingletonIndep G ≠ IndepSet.empty G := by
    intro h
    have hval := congrArg Subtype.val h
    simp [finOneSingletonIndep] at hval
  rw [mvGlauberMatrix_apply, Fintype.card_fin, Nat.cast_one, inv_one, one_mul,
    Fin.sum_univ_one, hocc, herase, mvHardCoreGibbs_apply, mvHardCorePartition_fin_one,
    NNReal.coe_add, NNReal.coe_one]
  rcases finOne_indepSet_eq_empty_or_singleton G J with rfl | rfl
  · simp [hne, mvHardCoreWeight_empty]
  · rw [ite_eq_left rfl, ite_eq_right hne.symm, add_zero]
    simp [mvHardCoreWeight_def, finOneSingletonIndep]

/-- Single-vertex base case: for any graph `G` on `Fin 1`, any vertex activity `w : Fin 1 → ℝ≥0`,
and any `ε > 0`, one step of single-site Glauber dynamics reaches the stationary Gibbs law
exactly, so the mixing time is at most `1`. -/
theorem mixingTime_mvGlauberMatrix_fin_one_le_one (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj]
    (w : Fin 1 → ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Matrix.mixingTime (G.mvGlauberMatrix w) (G.mvHardCoreGibbs w) ε ≤ 1 := by
  refine Matrix.mixingTime_le_of_le (Matrix.maxTvDist_le_of_forall hε.le fun ν hν ↦ ?_)
  have hstep : Matrix.vecMul ν ((G.mvGlauberMatrix w) ^ 1) = G.mvHardCoreGibbs w := by
    ext J
    simp only [pow_one, Matrix.vecMul, dotProduct, mvGlauberMatrix_fin_one_eq_gibbs,
      ← Finset.sum_mul, hν.sum_eq_one, one_mul]
  rw [hstep, ProbabilityTheory.tvDistVec_self]
  exact hε.le

/-- Edgeless-graph base case: on `⊥ : SimpleGraph (Fin n)` with arbitrary vertex activities
`w : Fin n → ℝ≥0`, the deterministic Real-RAM program `emptyGraphPartitionProg` computes an
exact `ε`-multiplicative approximation to `mvHardCorePartition` in at most `10 * (n + 1)`
steps. -/
theorem emptyGraph_fptas_baseCase (n : ℕ) [DecidableRel (⊥ : SimpleGraph (Fin n)).Adj]
    (w : Fin n → ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) (ω : ℕ → ℝ) :
    emptyGraphPartitionProg.IsDeterministic ∧
    IsMulApprox ε ((⊥ : SimpleGraph (Fin n)).mvHardCorePartition w)
      ((execStmt emptyGraphPartitionProg
        (encodeWeightedGraph n (⊥ : SimpleGraph (Fin n)) w ε) ω).rmem 0) ∧
    ((execStmt emptyGraphPartitionProg
      (encodeWeightedGraph n (⊥ : SimpleGraph (Fin n)) w ε) ω).steps : ℝ) ≤
      10 * ((n : ℝ) + 1) := by
  have hexec := execStmt_emptyGraphPartitionProg n (⊥ : SimpleGraph (Fin n)) w ε ω
  refine ⟨emptyGraphPartitionProg_isDeterministic, ?_, ?_⟩
  · have hpart : (((⊥ : SimpleGraph (Fin n)).mvHardCorePartition w : ℝ≥0) : ℝ) =
        ∏ i : Fin n, (1 + (w i : ℝ)) := by
      rw [mvHardCorePartition_bot, NNReal.coe_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    rw [hexec.1, ← hpart]
    exact IsMulApprox.refl hε (NNReal.coe_nonneg _)
  · have hnat : (execStmt emptyGraphPartitionProg
        (encodeWeightedGraph n (⊥ : SimpleGraph (Fin n)) w ε) ω).steps ≤ 10 * (n + 1) := by
      omega
    exact_mod_cast hnat

end BaseCases

/-! ### 2. Tree-Threshold Slack, Monotonicity, and Scaling Bounds -/

section ThresholdBounds

/-- Elementary upper bound $\lambda_c(\Delta) \le e^2 / (\Delta - 2)$ for $\Delta \ge 3$. -/
theorem hardCoreTreeThresholdReal_le_exp_two_div {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    hardCoreTreeThresholdReal Δ ≤ Real.exp 2 / ((Δ : ℝ) - 2) := by
  have hΔr : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  set t : ℝ := (Δ : ℝ) - 2 with ht_def
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hbase : (t + 1) / t ≤ Real.exp (1 / t) := by
    have hsplit : (t + 1) / t = 1 / t + 1 := by field_simp [ht0.ne']; ring
    rw [hsplit]
    exact Real.add_one_le_exp (1 / t)
  have hpow : ((t + 1) / t) ^ (Δ - 1) ≤ Real.exp 2 := by
    calc ((t + 1) / t) ^ (Δ - 1)
        ≤ (Real.exp (1 / t)) ^ (Δ - 1) :=
          pow_le_pow_left₀ (by positivity) hbase (Δ - 1)
      _ = Real.exp (((Δ - 1 : ℕ) : ℝ) * (1 / t)) := (Real.exp_nat_mul (1 / t) (Δ - 1)).symm
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          have hcast : ((Δ - 1 : ℕ) : ℝ) = t + 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one, ht_def]
            ring
          rw [hcast]
          have hdiv : (t + 1) * (1 / t) = 1 + 1 / t := by field_simp [ht0.ne']
          rw [hdiv]
          have hinv : 1 / t ≤ 1 := (div_le_one ht0).mpr ht1
          linarith
  have heq : hardCoreTreeThresholdReal Δ = ((t + 1) / t) ^ (Δ - 1) / t := by
    rw [hardCoreTreeThresholdReal_def, div_pow, div_div, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ Δ), ht_def]
    congr 2
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right hpow ht0.le

/-- Antitonicity of `hardCoreTreeThresholdReal` on integers `≥ 3`. -/
theorem hardCoreTreeThresholdReal_antitone {Δ₁ Δ₂ : ℕ} (h3 : 3 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) :
    hardCoreTreeThresholdReal Δ₂ ≤ hardCoreTreeThresholdReal Δ₁ := by
  induction Δ₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (hardCoreTreeThresholdReal_succ_lt (h3.trans hk)).le.trans ih

/-- Every activity strictly below `hardCoreTreeThreshold Δ` admits an explicit multiplicative
slack `η ∈ (0, 1]`. -/
theorem exists_gap_of_lt_hardCoreTreeThreshold {Δ : ℕ} {lam : ℝ≥0}
    (hlam : ENNReal.ofReal (lam : ℝ) < hardCoreTreeThreshold Δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ENNReal.ofReal (lam : ℝ) ≤ ENNReal.ofReal (1 - η) * hardCoreTreeThreshold Δ := by
  by_cases hle2 : Δ ≤ 2
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [hardCoreTreeThreshold_of_le_two hle2]
    have hpos : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      norm_num
    rw [ENNReal.mul_top hpos]
    exact le_top
  · have h3 : 3 ≤ Δ := by omega
    rw [hardCoreTreeThreshold_of_three_le h3] at hlam ⊢
    have hpos : 0 < hardCoreTreeThresholdReal Δ := hardCoreTreeThresholdReal_pos h3
    have hlt : (lam : ℝ) < hardCoreTreeThresholdReal Δ :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlam
    refine ⟨1 - (lam : ℝ) / hardCoreTreeThresholdReal Δ, ?_, ?_, ?_⟩
    · have hdiv_lt : (lam : ℝ) / hardCoreTreeThresholdReal Δ < 1 := (div_lt_one hpos).mpr hlt
      linarith
    · have hdiv_nn : 0 ≤ (lam : ℝ) / hardCoreTreeThresholdReal Δ :=
        div_nonneg lam.coe_nonneg hpos.le
      linarith
    · have h1m : 1 - (1 - (lam : ℝ) / hardCoreTreeThresholdReal Δ) =
          (lam : ℝ) / hardCoreTreeThresholdReal Δ := by ring
      rw [h1m, ← ENNReal.ofReal_mul (div_nonneg lam.coe_nonneg hpos.le),
        div_mul_cancel₀ _ hpos.ne']

/-- Uniform slack across all degrees `Δ ≥ 2`: for any fixed activity `lam : ℝ≥0`, there exists a
single `η ∈ (0, 1]` such that every degree `Δ ≥ 2` with `ofReal lam < hardCoreTreeThreshold Δ`
satisfies `ofReal lam ≤ ofReal (1 - η) * hardCoreTreeThreshold Δ`. -/
theorem exists_uniform_gap_of_const_activity (lam : ℝ≥0) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ Δ : ℕ, 2 ≤ Δ → ENNReal.ofReal (lam : ℝ) < hardCoreTreeThreshold Δ →
        ENNReal.ofReal (lam : ℝ) ≤ ENNReal.ofReal (1 - η) * hardCoreTreeThreshold Δ := by
  by_cases h0 : (lam : ℝ) = 0
  · refine ⟨1, by norm_num, le_rfl, fun Δ _ _ ↦ ?_⟩
    simp [h0]
  · have hlam_pos : 0 < (lam : ℝ) := lt_of_le_of_ne lam.coe_nonneg (Ne.symm h0)
    let N : ℕ := Nat.ceil (Real.exp 2 / (lam : ℝ)) + 3
    let S : Finset ℕ :=
      (Finset.range N).filter (fun Δ ↦ 3 ≤ Δ ∧ (lam : ℝ) < hardCoreTreeThresholdReal Δ)
    have hmem : ∀ Δ : ℕ, 3 ≤ Δ → (lam : ℝ) < hardCoreTreeThresholdReal Δ → Δ ∈ S := by
      intro Δ h3 hlt
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h3, hlt⟩
      by_contra hge
      push Not at hge
      have hceil : Real.exp 2 / (lam : ℝ) ≤ (Nat.ceil (Real.exp 2 / (lam : ℝ)) : ℝ) :=
        Nat.le_ceil _
      have hΔr : (Nat.ceil (Real.exp 2 / (lam : ℝ)) : ℝ) + 3 ≤ (Δ : ℝ) := by
        exact_mod_cast hge
      have ht_gt : Real.exp 2 / (lam : ℝ) < (Δ : ℝ) - 2 := by linarith
      have ht_pos : 0 < (Δ : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast h3
        linarith
      have hbound : hardCoreTreeThresholdReal Δ ≤ Real.exp 2 / ((Δ : ℝ) - 2) :=
        hardCoreTreeThresholdReal_le_exp_two_div h3
      have hdiv : Real.exp 2 / ((Δ : ℝ) - 2) < (lam : ℝ) := by
        rw [div_lt_iff₀ ht_pos]
        have := (div_lt_iff₀ hlam_pos).mp ht_gt
        linarith
      linarith
    by_cases hS : S.Nonempty
    · let Δ₀ : ℕ := S.max' hS
      have hΔ₀_mem : Δ₀ ∈ S := Finset.max'_mem S hS
      have hΔ₀_prop : 3 ≤ Δ₀ ∧ (lam : ℝ) < hardCoreTreeThresholdReal Δ₀ :=
        (Finset.mem_filter.mp hΔ₀_mem).2
      have hpos₀ : 0 < hardCoreTreeThresholdReal Δ₀ :=
        hardCoreTreeThresholdReal_pos hΔ₀_prop.1
      let η : ℝ := 1 - (lam : ℝ) / hardCoreTreeThresholdReal Δ₀
      have hη0 : 0 < η := by
        have hdiv_lt : (lam : ℝ) / hardCoreTreeThresholdReal Δ₀ < 1 :=
          (div_lt_one hpos₀).mpr hΔ₀_prop.2
        dsimp only [η]
        linarith
      have hη1 : η ≤ 1 := by
        have hdiv_nn : 0 ≤ (lam : ℝ) / hardCoreTreeThresholdReal Δ₀ :=
          div_nonneg hlam_pos.le hpos₀.le
        dsimp only [η]
        linarith
      have h1m_eq : 1 - η = (lam : ℝ) / hardCoreTreeThresholdReal Δ₀ := by
        dsimp only [η]; ring
      have h1m_pos : 0 < 1 - η := by
        rw [h1m_eq]
        exact div_pos hlam_pos hpos₀
      refine ⟨η, hη0, hη1, fun Δ hΔ hlt ↦ ?_⟩
      rcases eq_or_lt_of_le hΔ with rfl | h3
      · rw [hardCoreTreeThreshold_of_le_two le_rfl]
        have hne0 : ENNReal.ofReal (1 - η) ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero]
          linarith
        rw [ENNReal.mul_top hne0]
        exact le_top
      · rw [hardCoreTreeThreshold_of_three_le h3] at hlt ⊢
        have hpos : 0 < hardCoreTreeThresholdReal Δ := hardCoreTreeThresholdReal_pos h3
        have hlam_lt : (lam : ℝ) < hardCoreTreeThresholdReal Δ :=
          (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt
        have hle_max : Δ ≤ Δ₀ := Finset.le_max' S Δ (hmem Δ h3 hlam_lt)
        have hanti : hardCoreTreeThresholdReal Δ₀ ≤ hardCoreTreeThresholdReal Δ :=
          hardCoreTreeThresholdReal_antitone h3 hle_max
        rw [← ENNReal.ofReal_mul h1m_pos.le]
        apply ENNReal.ofReal_le_ofReal
        calc (lam : ℝ) = (1 - η) * hardCoreTreeThresholdReal Δ₀ := by
              rw [h1m_eq, div_mul_cancel₀ _ hpos₀.ne']
          _ ≤ (1 - η) * hardCoreTreeThresholdReal Δ :=
              mul_le_mul_of_nonneg_left hanti h1m_pos.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1 / 2, by norm_num, by norm_num, fun Δ hΔ hlt ↦ ?_⟩
      rcases eq_or_lt_of_le hΔ with rfl | h3
      · rw [hardCoreTreeThreshold_of_le_two le_rfl]
        have hne0 : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero]
          norm_num
        rw [ENNReal.mul_top hne0]
        exact le_top
      · exfalso
        rw [hardCoreTreeThreshold_of_three_le h3] at hlt
        have hlam_lt : (lam : ℝ) < hardCoreTreeThresholdReal Δ :=
          (ENNReal.ofReal_lt_ofReal_iff (hardCoreTreeThresholdReal_pos h3)).mp hlt
        have hin : Δ ∈ S := hmem Δ h3 hlam_lt
        rw [hS] at hin
        exact Finset.notMem_empty Δ hin

/-- Gap sharpness below the $e / \Delta$ threshold: for any $\Delta \ge 2$ and activity
$\lambda < e / \Delta$, there exists $\eta \in (0, 1]$ such that
$\mathrm{ofReal}(\lambda) \le \mathrm{ofReal}(1 - \eta)\,\lambda_c(\Delta)$. -/
theorem exists_gap_of_lt_exp_div (Δ : ℕ) (hΔ : 2 ≤ Δ) (lam : ℝ≥0)
    (hlam : (lam : ℝ) < Real.exp 1 / (Δ : ℝ)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ENNReal.ofReal (lam : ℝ) ≤ ENNReal.ofReal (1 - η) * hardCoreTreeThreshold Δ := by
  have hexp_pos : 0 < Real.exp 1 / (Δ : ℝ) := div_pos (Real.exp_pos 1) (by positivity)
  have hlt : ENNReal.ofReal (lam : ℝ) < hardCoreTreeThreshold Δ :=
    ((ENNReal.ofReal_lt_ofReal_iff hexp_pos).mpr hlam).trans
      (ofReal_exp_one_div_lt_hardCoreTreeThreshold hΔ)
  exact exists_gap_of_lt_hardCoreTreeThreshold hlt

/-- Elementary bound $\log n \le 2 n \log \Delta$ for $n \ge 1$ and $\Delta \ge 2$. -/
theorem log_nat_le_two_mul_nat_mul_log {n Δ : ℕ} (hn : 1 ≤ n) (hΔ : 2 ≤ Δ) :
    Real.log (n : ℝ) ≤ 2 * (n : ℝ) * Real.log (Δ : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have h1_le_2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have hexp_lt : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog_lt : (1 : ℝ) < Real.log (4 : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog2_le : Real.log 2 ≤ Real.log (Δ : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hΔ)
  calc Real.log (n : ℝ) ≤ (n : ℝ) * 1 := by linarith
    _ ≤ (n : ℝ) * (2 * Real.log 2) :=
        mul_le_mul_of_nonneg_left h1_le_2log2 hn_pos.le
    _ = 2 * (n : ℝ) * Real.log 2 := by ring
    _ ≤ 2 * (n : ℝ) * Real.log (Δ : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2_le (by positivity)

/-- For $\Delta \ge 3$ and $\eta \in (0, 1]$, any weight bounded by $(1 - \eta) \lambda_c(\Delta)$
is automatically at most $4$. -/
theorem weight_le_four_of_le_mul_threshold {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {Δ : ℕ} (hΔ : 3 ≤ Δ) {w : ℝ≥0}
    (hw : ENNReal.ofReal (w : ℝ) ≤ ENNReal.ofReal (1 - η) * hardCoreTreeThreshold Δ) :
    (w : ℝ) ≤ 4 := by
  rw [hardCoreTreeThreshold_of_three_le hΔ, ← ENNReal.ofReal_mul (by linarith)] at hw
  have h1 : (w : ℝ) ≤ (1 - η) * hardCoreTreeThresholdReal Δ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith)
      (hardCoreTreeThresholdReal_pos hΔ).le)).mp hw
  have h2 : (1 - η) * hardCoreTreeThresholdReal Δ ≤ 1 * hardCoreTreeThresholdReal Δ :=
    mul_le_mul_of_nonneg_right (by linarith) (hardCoreTreeThresholdReal_pos hΔ).le
  linarith [hardCoreTreeThresholdReal_le_four hΔ]

end ThresholdBounds

/-! ### 3. Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Explicit positive non-vacuity witness at $\Delta = 3$, $\lambda = 2 < 4 = \lambda_c(3)$,
with slack $\eta = 1 / 2$. -/
theorem hardCoreTreeThreshold_witness_three_two :
    (2 : ℝ) < hardCoreTreeThresholdReal 3 ∧
    ENNReal.ofReal (2 : ℝ) ≤ ENNReal.ofReal (1 - (1 / 2 : ℝ)) * hardCoreTreeThreshold 3 := by
  refine ⟨?_, ?_⟩
  · rw [hardCoreTreeThresholdReal_three]
    norm_num
  · rw [hardCoreTreeThreshold_of_three_le le_rfl, hardCoreTreeThresholdReal_three,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

/-- Sharpness of the tree-threshold gap condition: for $\Delta \ge 3$, no activity
$\lambda \ge \lambda_c(\Delta)$ satisfies $\mathrm{ofReal}(\lambda) \le
\mathrm{ofReal}(1 - \eta)\,\lambda_c(\Delta)$ for any $\eta > 0$. -/
theorem not_exists_gap_of_hardCoreTreeThreshold_le {Δ : ℕ} (hΔ : 3 ≤ Δ) {lam : ℝ≥0}
    (hge : hardCoreTreeThresholdReal Δ ≤ (lam : ℝ)) :
    ¬ ∃ η : ℝ, 0 < η ∧
      ENNReal.ofReal (lam : ℝ) ≤ ENNReal.ofReal (1 - η) * hardCoreTreeThreshold Δ := by
  rintro ⟨η, hη0, hle⟩
  have hpos : 0 < hardCoreTreeThresholdReal Δ := hardCoreTreeThresholdReal_pos hΔ
  rw [hardCoreTreeThreshold_of_three_le hΔ] at hle
  by_cases hη1 : η ≤ 1
  · rw [← ENNReal.ofReal_mul (by linarith)] at hle
    have hreal : (lam : ℝ) ≤ (1 - η) * hardCoreTreeThresholdReal Δ :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hpos.le)).mp hle
    nlinarith
  · push Not at hη1
    have h0 : ENNReal.ofReal (1 - η) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
    rw [h0, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith

/-- Explicit negative sharpness witness at the critical value $\Delta = 3$, $\lambda = 4 =
\lambda_c(3)$. -/
theorem not_hardCoreTreeThreshold_witness_three_four :
    ¬ ((4 : ℝ) < hardCoreTreeThresholdReal 3) ∧
    ¬ ∃ η : ℝ, 0 < η ∧
      ENNReal.ofReal (4 : ℝ) ≤ ENNReal.ofReal (1 - η) * hardCoreTreeThreshold 3 := by
  refine ⟨?_, ?_⟩
  · rw [hardCoreTreeThresholdReal_three]
    exact lt_irrefl 4
  · exact not_exists_gap_of_hardCoreTreeThreshold_le le_rfl (lam := ⟨4, by norm_num⟩)
      (by rw [hardCoreTreeThresholdReal_three]; exact le_rfl)

end Witnesses

end SimpleGraph

end
