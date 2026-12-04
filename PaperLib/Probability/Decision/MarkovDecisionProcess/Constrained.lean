module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PolicyGradient
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constrained Markov Decision Processes: Lagrangian Duality and Occupancy Linear Programming

Lagrangian duality, multi-discount series returns, occupancy-flow linear-programming equivalence,
and non-degenerate two-state witnesses for finite-state, finite-action constrained Markov decision
processes (CMDPs):

1. **Abstract constrained optimization and Lagrangian duality**: `IsCMDPFeasible`, `cmdpOptValue`,
   `cmdpLagrangian`, `cmdpDualFn`, weak duality (`cmdpOptValue_le_cmdpDualFn`), and saddle-point
   strong duality (`cmdpOptValue_eq_of_saddle`).
2. **Tabular multi-discount series returns**: `cmdpSeriesReturn` for arbitrary
   $\gamma \in \mathbb{R}$ (covering $\gamma \in [0, 1)$ and summable $\gamma = 1$),
   Neumann-series equivalence with `weightedPolicyValue` for $\gamma \in [0, 1)$
   (`cmdpSeriesReturn_eq_weightedPolicyValue`), and uniform bounds.
3. **Occupancy-flow LP equivalence**: `IsCMDPFlowFeasible`, policy extraction
   `policyOfOccupancyFlow` via `IsProbDist.toPMF`, fixed-point recovery
   (`policyOccupancyFlow_policyOfOccupancyFlow_eq`), policy-flow `Equiv`s under $q > 0$
   (`occupancyFlowEquiv`, `cmdpFeasibleEquiv`), LP optimal-value equality, and dual reduction
   (`cmdpDualFn_weightedPolicyValue_eq`).
4. **Non-degenerate `Fin 2` witnesses**: a stochastic witness with strictly positive initial
   distribution, binding constraint, strictly randomized saddle-point optimum below the
   unconstrained return (`exists_cmdp_saddle_witness_fin2`), and an infeasible witness
   (`exists_cmdp_infeasible_witness_fin2`).

## Main declarations

- `ProbabilityTheory.IsCMDPFeasible`, `ProbabilityTheory.cmdpOptValue`,
  `ProbabilityTheory.cmdpLagrangian`, `ProbabilityTheory.cmdpDualFn`,
  `ProbabilityTheory.le_cmdpOptValue_of_feasible`, `ProbabilityTheory.cmdpOptValue_le_cmdpDualFn`,
  `ProbabilityTheory.cmdpOptValue_eq_of_saddle`.
- `ProbabilityTheory.cmdpSeriesReturn`, `ProbabilityTheory.hasSum_cmdpSeriesReturn`,
  `ProbabilityTheory.cmdpSeriesReturn_eq_weightedPolicyValue`,
  `ProbabilityTheory.abs_cmdpSeriesReturn_le`,
  `ProbabilityTheory.bddAbove_cmdpLagrangian_cmdpSeriesReturn`.
- `ProbabilityTheory.IsCMDPFlowFeasible`, `ProbabilityTheory.isProbDist_occupancyDiv`,
  `ProbabilityTheory.policyOfOccupancyFlow`,
  `ProbabilityTheory.policyOccupancyFlow_policyOfOccupancyFlow_eq`,
  `ProbabilityTheory.policyOfOccupancyFlow_policyOccupancyFlow_eq`,
  `ProbabilityTheory.occupancyFlowEquiv`, `ProbabilityTheory.cmdpFeasibleEquiv`,
  `ProbabilityTheory.cmdpOptValue_weightedPolicyValue_eq_sSup_flow`,
  `ProbabilityTheory.cmdpDualFn_weightedPolicyValue_eq`.
- `ProbabilityTheory.exists_cmdp_saddle_witness_fin2`,
  `ProbabilityTheory.exists_cmdp_infeasible_witness_fin2`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Abstract Constrained Policy Optimization and Lagrangian Duality -/

section AbstractDuality
variable {Pol ι : Type*}

/-- Feasibility predicate for constrained policy optimization: $d_i \le c_i(\pi)$ for all $i$. -/
def IsCMDPFeasible (cJ : ι → Pol → ℝ) (d : ι → ℝ) (π : Pol) : Prop :=
  ∀ i : ι, d i ≤ cJ i π

/-- Definitional unfolding of `ProbabilityTheory.IsCMDPFeasible`. -/
lemma isCMDPFeasible_def (cJ : ι → Pol → ℝ) (d : ι → ℝ) (π : Pol) :
    IsCMDPFeasible cJ d π = (∀ i : ι, d i ≤ cJ i π) := (rfl)

/-- Characterization of `ProbabilityTheory.IsCMDPFeasible`. -/
@[grind =]
lemma isCMDPFeasible_iff {cJ : ι → Pol → ℝ} {d : ι → ℝ} {π : Pol} :
    IsCMDPFeasible cJ d π ↔ ∀ i : ι, d i ≤ cJ i π := Iff.rfl

/-- Extracting an individual constraint inequality from `ProbabilityTheory.IsCMDPFeasible`. -/
lemma IsCMDPFeasible.le {cJ : ι → Pol → ℝ} {d : ι → ℝ} {π : Pol}
    (hπ : IsCMDPFeasible cJ d π) (i : ι) : d i ≤ cJ i π := hπ i

/-- Optimal constrained value $\sup \{J(\pi) \mid \pi \in \Pi,\ \forall i,\, d_i \le c_i(\pi)\}$. -/
def cmdpOptValue (J : Pol → ℝ) (cJ : ι → Pol → ℝ) (d : ι → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ π : Pol, IsCMDPFeasible cJ d π ∧ v = J π}

/-- Definitional unfolding of `ProbabilityTheory.cmdpOptValue`. -/
lemma cmdpOptValue_def (J : Pol → ℝ) (cJ : ι → Pol → ℝ) (d : ι → ℝ) :
    cmdpOptValue J cJ d = sSup {v : ℝ | ∃ π : Pol, IsCMDPFeasible cJ d π ∧ v = J π} := (rfl)

/-- Rewriting `ProbabilityTheory.cmdpOptValue` as the supremum of an image set. -/
lemma cmdpOptValue_eq_sSup_image (J : Pol → ℝ) (cJ : ι → Pol → ℝ) (d : ι → ℝ) :
    cmdpOptValue J cJ d = sSup (J '' {π : Pol | IsCMDPFeasible cJ d π}) := by
  rw [cmdpOptValue_def]; congr 1; ext v; simp [Set.mem_image, eq_comm]

/-- Any feasible policy bounds `cmdpOptValue` from below when feasible values are bounded above. -/
theorem le_cmdpOptValue_of_feasible {J : Pol → ℝ} {cJ : ι → Pol → ℝ} {d : ι → ℝ}
    (hbdd : BddAbove {v : ℝ | ∃ π : Pol, IsCMDPFeasible cJ d π ∧ v = J π})
    {π : Pol} (hπ : IsCMDPFeasible cJ d π) : J π ≤ cmdpOptValue J cJ d :=
  le_csSup hbdd ⟨π, hπ, rfl⟩

/-- Any uniform upper bound over feasible policies bounds `cmdpOptValue` from above. -/
theorem cmdpOptValue_le_of_forall {J : Pol → ℝ} {cJ : ι → Pol → ℝ} {d : ι → ℝ}
    (hne : ∃ π : Pol, IsCMDPFeasible cJ d π) {M : ℝ}
    (hub : ∀ π : Pol, IsCMDPFeasible cJ d π → J π ≤ M) : cmdpOptValue J cJ d ≤ M := by
  obtain ⟨π₀, hπ₀⟩ := hne
  refine csSup_le ⟨J π₀, π₀, hπ₀, rfl⟩ ?_
  rintro v ⟨π, hπ, rfl⟩; exact hub π hπ

/-- If $M$ is the greatest feasible objective value, then `cmdpOptValue` equals $M$. -/
theorem cmdpOptValue_eq_of_isGreatest {J : Pol → ℝ} {cJ : ι → Pol → ℝ} {d : ι → ℝ} {M : ℝ}
    (h : IsGreatest (J '' {π : Pol | IsCMDPFeasible cJ d π}) M) : cmdpOptValue J cJ d = M := by
  rw [cmdpOptValue_eq_sSup_image]; exact h.csSup_eq

section Lagrangian
variable [Fintype ι]

/-- Lagrangian functional
$\mathcal{L}(\pi, \lambda) = J(\pi) + \sum_i \lambda_i (c_i(\pi) - d_i)$. -/
def cmdpLagrangian (J : Pol → ℝ) (cJ : ι → Pol → ℝ) (d : ι → ℝ) (lam : ι → ℝ) (π : Pol) : ℝ :=
  J π + ∑ i : ι, lam i * (cJ i π - d i)

/-- Definitional unfolding of `ProbabilityTheory.cmdpLagrangian`. -/
lemma cmdpLagrangian_def (J : Pol → ℝ) (cJ : ι → Pol → ℝ) (d : ι → ℝ) (lam : ι → ℝ) :
    cmdpLagrangian J cJ d lam = fun π ↦ J π + ∑ i : ι, lam i * (cJ i π - d i) := (rfl)

/-- Evaluation formula for `ProbabilityTheory.cmdpLagrangian` at a policy $\pi$. -/
@[simp, grind =]
lemma cmdpLagrangian_apply (J : Pol → ℝ) (cJ : ι → Pol → ℝ) (d : ι → ℝ) (lam : ι → ℝ)
    (π : Pol) : cmdpLagrangian J cJ d lam π = J π + ∑ i : ι, lam i * (cJ i π - d i) := (rfl)

/-- For $\lambda \ge 0$ and feasible $\pi$, $J(\pi) \le \mathcal{L}(\pi, \lambda)$. -/
theorem le_cmdpLagrangian_of_feasible {J : Pol → ℝ} {cJ : ι → Pol → ℝ} {d : ι → ℝ} {lam : ι → ℝ}
    (hlam : ∀ i : ι, 0 ≤ lam i) {π : Pol} (hπ : IsCMDPFeasible cJ d π) :
    J π ≤ cmdpLagrangian J cJ d lam π := by
  rw [cmdpLagrangian_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hlam i) (sub_nonneg.mpr (hπ.le i)))

/-- Lagrangian dual function $g(\lambda) = \sup_{\pi \in \Pi} \mathcal{L}(\pi, \lambda)$. -/
def cmdpDualFn (J : Pol → ℝ) (cJ : ι → Pol → ℝ) (d : ι → ℝ) (lam : ι → ℝ) : ℝ :=
  sSup (Set.range fun π : Pol ↦ cmdpLagrangian J cJ d lam π)

/-- Definitional unfolding of `ProbabilityTheory.cmdpDualFn`. -/
lemma cmdpDualFn_def (J : Pol → ℝ) (cJ : ι → Pol → ℝ) (d : ι → ℝ) :
    cmdpDualFn J cJ d = fun lam ↦ sSup (Set.range fun π : Pol ↦ cmdpLagrangian J cJ d lam π) :=
  (rfl)

/-- Evaluation formula for `ProbabilityTheory.cmdpDualFn` at a multiplier vector $\lambda$. -/
@[grind =]
lemma cmdpDualFn_apply (J : Pol → ℝ) (cJ : ι → Pol → ℝ) (d : ι → ℝ) (lam : ι → ℝ) :
    cmdpDualFn J cJ d lam =
      sSup (Set.range fun π : Pol ↦ J π + ∑ i : ι, lam i * (cJ i π - d i)) := (rfl)

/-- Every policy gives a lower bound on `cmdpDualFn` when the Lagrangian range is bounded
above. -/
theorem le_cmdpDualFn {J : Pol → ℝ} {cJ : ι → Pol → ℝ} {d : ι → ℝ} {lam : ι → ℝ}
    (hbdd : BddAbove (Set.range fun π : Pol ↦ cmdpLagrangian J cJ d lam π)) (π : Pol) :
    cmdpLagrangian J cJ d lam π ≤ cmdpDualFn J cJ d lam := by
  rw [cmdpDualFn_def]; exact le_csSup hbdd (Set.mem_range_self π)

/-- Weak Lagrangian duality: when the feasible set is nonempty, the Lagrangian range at $\lambda$
is bounded above, and $\lambda \ge 0$, `cmdpOptValue J cJ d ≤ cmdpDualFn J cJ d lam`. -/
theorem cmdpOptValue_le_cmdpDualFn {J : Pol → ℝ} {cJ : ι → Pol → ℝ} {d : ι → ℝ} {lam : ι → ℝ}
    (hne : ∃ π : Pol, IsCMDPFeasible cJ d π)
    (hbdd : BddAbove (Set.range fun π : Pol ↦ cmdpLagrangian J cJ d lam π))
    (hlam : ∀ i : ι, 0 ≤ lam i) :
    cmdpOptValue J cJ d ≤ cmdpDualFn J cJ d lam :=
  cmdpOptValue_le_of_forall hne fun π hπ ↦
    (le_cmdpLagrangian_of_feasible hlam hπ).trans (le_cmdpDualFn hbdd π)

/-- Saddle-point sufficiency for strong duality: if $\lambda^* \ge 0$, $\pi^*$ is feasible,
complementary slackness $\sum_i \lambda^*_i (c_i(\pi^*) - d_i) = 0$ holds, and $\pi^*$
maximizes $\mathcal{L}(\cdot, \lambda^*)$, then `cmdpOptValue J cJ d = J πStar` and
`J πStar = cmdpDualFn J cJ d lamStar`. -/
theorem cmdpOptValue_eq_of_saddle {J : Pol → ℝ} {cJ : ι → Pol → ℝ} {d : ι → ℝ}
    {πStar : Pol} {lamStar : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lamStar i)
    (hfeas : IsCMDPFeasible cJ d πStar)
    (hslack : ∑ i : ι, lamStar i * (cJ i πStar - d i) = 0)
    (hmax : ∀ π : Pol, cmdpLagrangian J cJ d lamStar π ≤ cmdpLagrangian J cJ d lamStar πStar) :
    cmdpOptValue J cJ d = J πStar ∧ J πStar = cmdpDualFn J cJ d lamStar := by
  have hLStar : cmdpLagrangian J cJ d lamStar πStar = J πStar := by
    rw [cmdpLagrangian_apply, hslack, add_zero]
  have hbddL : BddAbove (Set.range fun π : Pol ↦ cmdpLagrangian J cJ d lamStar π) :=
    ⟨cmdpLagrangian J cJ d lamStar πStar, by rintro _ ⟨π, rfl⟩; exact hmax π⟩
  have hdual : cmdpDualFn J cJ d lamStar = J πStar := by
    refine le_antisymm ?_ (hLStar.symm.trans_le (le_cmdpDualFn hbddL πStar))
    rw [cmdpDualFn_def]
    refine csSup_le ⟨cmdpLagrangian J cJ d lamStar πStar, πStar, rfl⟩ ?_
    rintro _ ⟨π, rfl⟩; exact (hmax π).trans_eq hLStar
  have hopt : cmdpOptValue J cJ d = J πStar := by
    refine le_antisymm ((cmdpOptValue_le_cmdpDualFn ⟨πStar, hfeas⟩ hbddL hlam).trans_eq hdual) ?_
    refine le_cmdpOptValue_of_feasible ⟨J πStar, ?_⟩ hfeas
    rintro v ⟨π, hπ, rfl⟩
    exact (le_cmdpLagrangian_of_feasible hlam hπ).trans ((hmax π).trans_eq hLStar)
  exact ⟨hopt, hdual.symm⟩

/-- A saddle-point multiplier $\lambda^*$ minimizes `cmdpDualFn` over $\lambda \ge 0$. -/
theorem cmdpDualFn_le_of_saddle {J : Pol → ℝ} {cJ : ι → Pol → ℝ} {d : ι → ℝ}
    {πStar : Pol} {lamStar : ι → ℝ} (hfeas : IsCMDPFeasible cJ d πStar)
    (hslack : ∑ i : ι, lamStar i * (cJ i πStar - d i) = 0)
    (hmax : ∀ π : Pol, cmdpLagrangian J cJ d lamStar π ≤ cmdpLagrangian J cJ d lamStar πStar)
    {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i)
    (hbdd : BddAbove (Set.range fun π : Pol ↦ cmdpLagrangian J cJ d lam π)) :
    cmdpDualFn J cJ d lamStar ≤ cmdpDualFn J cJ d lam := by
  have hLStar : cmdpLagrangian J cJ d lamStar πStar = J πStar := by
    rw [cmdpLagrangian_apply, hslack, add_zero]
  have hbddL : BddAbove (Set.range fun π : Pol ↦ cmdpLagrangian J cJ d lamStar π) :=
    ⟨cmdpLagrangian J cJ d lamStar πStar, by rintro _ ⟨π, rfl⟩; exact hmax π⟩
  have hdual : cmdpDualFn J cJ d lamStar = J πStar := by
    refine le_antisymm ?_ (hLStar.symm.trans_le (le_cmdpDualFn hbddL πStar))
    rw [cmdpDualFn_def]
    refine csSup_le ⟨cmdpLagrangian J cJ d lamStar πStar, πStar, rfl⟩ ?_
    rintro _ ⟨π, rfl⟩; exact (hmax π).trans_eq hLStar
  rw [hdual]
  exact (le_cmdpLagrangian_of_feasible hlam hfeas).trans (le_cmdpDualFn hbdd πStar)

end Lagrangian
end AbstractDuality

/-! ### Tabular Multi-Discount Series Returns -/

section SeriesReturn
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Infinite-horizon time-series return
$\sum_{t = 0}^\infty \gamma^t \sum_{s, a} p_t^{\rho, \pi}(s)\,\pi(a \mid s)\,r(s, a)$. -/
def cmdpSeriesReturn (γ : ℝ) (ρ : PMF S) (π : S → PMF A) : ℝ :=
  ∑' t : ℕ, γ ^ t * ∑ s : S, ∑ a : A,
    policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r s a

/-- Definitional unfolding of `ProbabilityTheory.cmdpSeriesReturn`. -/
lemma cmdpSeriesReturn_def (γ : ℝ) (ρ : PMF S) (π : S → PMF A) :
    cmdpSeriesReturn P r γ ρ π = ∑' t : ℕ, γ ^ t * ∑ s : S, ∑ a : A,
      policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r s a := (rfl)

/-- Scaling a reward scales `cmdpSeriesReturn` for any discount $\gamma \in \mathbb{R}$. -/
theorem cmdpSeriesReturn_smul (c γ : ℝ) (ρ : PMF S) (π : S → PMF A) :
    cmdpSeriesReturn P (fun s a ↦ c * r s a) γ ρ π = c * cmdpSeriesReturn P r γ ρ π := by
  simp only [cmdpSeriesReturn_def, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  have hsum : ∑ s : S, ∑ a : A,
      policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * (c * r s a) =
      c * ∑ s : S, ∑ a : A,
        policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r s a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]; ring

/-- Additivity of `cmdpSeriesReturn` in the reward whenever both series are summable. -/
theorem cmdpSeriesReturn_add {r₁ r₂ : S → A → ℝ} {γ : ℝ} {ρ : PMF S} {π : S → PMF A}
    (h₁ : Summable fun t : ℕ ↦ γ ^ t * ∑ s : S, ∑ a : A,
      policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r₁ s a)
    (h₂ : Summable fun t : ℕ ↦ γ ^ t * ∑ s : S, ∑ a : A,
      policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r₂ s a) :
    cmdpSeriesReturn P (fun s a ↦ r₁ s a + r₂ s a) γ ρ π =
      cmdpSeriesReturn P r₁ γ ρ π + cmdpSeriesReturn P r₂ γ ρ π := by
  simp only [cmdpSeriesReturn_def, ← h₁.tsum_add h₂]
  refine tsum_congr fun t ↦ ?_
  have hsum : ∑ s : S, ∑ a : A,
      policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * (r₁ s a + r₂ s a) =
      (∑ s : S, ∑ a : A,
        policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r₁ s a) +
      (∑ s : S, ∑ a : A,
        policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r₂ s a) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsum, mul_add]

/-- At $\gamma = 1$, `cmdpSeriesReturn` reduces to the undiscounted total expected reward sum. -/
theorem cmdpSeriesReturn_one (ρ : PMF S) (π : S → PMF A) :
    cmdpSeriesReturn P r 1 ρ π = ∑' t : ℕ, ∑ s : S, ∑ a : A,
      policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r s a := by
  simp [cmdpSeriesReturn_def]

/-- Exact `HasSum` identity bridging the discounted time-series expansion and
`weightedPolicyValue` for $\gamma \in [0, 1)$. -/
theorem hasSum_cmdpSeriesReturn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)
    (π : S → PMF A) :
    HasSum
      (fun t : ℕ ↦ γ ^ t * ∑ s : S, ∑ a : A,
        policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r s a)
      (weightedPolicyValue P r hγ₀ hγ₁ π ρ) := by
  have h1sub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hstate : ∀ s : S,
      HasSum (fun t : ℕ ↦ γ ^ t * policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s)
        (stateOccupancy P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π s) := fun s ↦ by
    have hv := (hasSum_discountedVisitation P hγ₀ hγ₁ ρ π s).mul_left (1 - γ)⁻¹
    rw [toReal_discountedVisitation, inv_mul_cancel_left₀ h1sub] at hv
    exact hv.congr_fun fun t ↦ by rw [mul_assoc, inv_mul_cancel_left₀ h1sub]
  have hsa : ∀ (s : S) (a : A),
      HasSum (fun t : ℕ ↦ γ ^ t *
          (policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r s a))
        (policyOccupancyFlow P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π (s, a) * r s a) :=
    fun s a ↦ by
    have hv := (hstate s).mul_right ((π s a).toReal * r s a)
    rw [policyOccupancyFlow_apply]; simpa only [mul_assoc] using hv
  have hsum := hasSum_sum (s := (Finset.univ : Finset S)) fun s _ ↦
    hasSum_sum (s := (Finset.univ : Finset A)) fun a _ ↦ hsa s a
  have hfac :
      (fun t : ℕ ↦ ∑ s : S, ∑ a : A, γ ^ t *
        (policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r s a)) =
      (fun t : ℕ ↦ γ ^ t * ∑ s : S, ∑ a : A,
        policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r s a) := by
    ext t; simp_rw [← Finset.mul_sum]
  rw [hfac] at hsum
  rwa [sum_policyOccupancyFlow_mul_reward, ← weightedPolicyValue_def] at hsum

/-- Summability of the discounted series return terms for $\gamma \in [0, 1)$. -/
theorem summable_cmdpSeriesReturn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)
    (π : S → PMF A) :
    Summable fun t : ℕ ↦ γ ^ t * ∑ s : S, ∑ a : A,
      policyStepProb P (fun s₀ ↦ (ρ s₀).toReal) π t s * (π s a).toReal * r s a :=
  (hasSum_cmdpSeriesReturn P r hγ₀ hγ₁ ρ π).summable

/-- Exact equality `cmdpSeriesReturn P r γ ρ π = weightedPolicyValue P r hγ₀ hγ₁ π ρ` for
$\gamma \in [0, 1)$. -/
theorem cmdpSeriesReturn_eq_weightedPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : PMF S) (π : S → PMF A) :
    cmdpSeriesReturn P r γ ρ π = weightedPolicyValue P r hγ₀ hγ₁ π ρ :=
  (hasSum_cmdpSeriesReturn P r hγ₀ hγ₁ ρ π).tsum_eq

/-- Nonnegativity of `cmdpSeriesReturn` for nonnegative rewards and $\gamma \in [0, 1)$. -/
theorem cmdpSeriesReturn_nonneg (hr₀ : ∀ s a, 0 ≤ r s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : PMF S) (π : S → PMF A) : 0 ≤ cmdpSeriesReturn P r γ ρ π := by
  rw [cmdpSeriesReturn_eq_weightedPolicyValue P r hγ₀ hγ₁, weightedPolicyValue_def]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg ENNReal.toReal_nonneg (randPolicyValue_nonneg P r hr₀ hγ₀ hγ₁ π s)

/-- Uniform discounted return bound $|J_\gamma(\rho, \pi)| \le M / (1 - \gamma)$ when
$|r(s, a)| \le M$ and $\gamma \in [0, 1)$. -/
theorem abs_cmdpSeriesReturn_le {M : ℝ} (hrM : ∀ s a, |r s a| ≤ M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (π : S → PMF A) :
    |cmdpSeriesReturn P r γ ρ π| ≤ M / (1 - γ) := by
  rw [cmdpSeriesReturn_eq_weightedPolicyValue P r hγ₀ hγ₁, weightedPolicyValue_def,
    ← sum_policyOccupancyFlow_mul_reward]
  have hflow_nn : ∀ s a,
      0 ≤ policyOccupancyFlow P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π (s, a) := fun s a ↦ by
    rw [policyOccupancyFlow_apply]
    exact mul_nonneg (stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s)
      ENNReal.toReal_nonneg
  have hsum_flow : ∑ s : S, ∑ a : A,
      policyOccupancyFlow P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π (s, a) = 1 / (1 - γ) := by
    simp only [policyOccupancyFlow_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one,
      sum_stateOccupancy_eq, one_div]
  calc
    |∑ s : S, ∑ a : A,
        policyOccupancyFlow P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π (s, a) * r s a|
      ≤ ∑ s : S, ∑ a : A,
          |policyOccupancyFlow P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π (s, a) * r s a| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ s : S, ∑ a : A,
          policyOccupancyFlow P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π (s, a) * M := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hflow_nn s a)]
        exact mul_le_mul_of_nonneg_left (hrM s a) (hflow_nn s a)
    _ = M / (1 - γ) := by
        simp_rw [← Finset.sum_mul]; rw [hsum_flow, one_div, inv_mul_eq_div]

/-- Boundedness above of the Lagrangian range for a multi-discount CMDP with discounts in
$[0, 1)$. -/
theorem bddAbove_cmdpLagrangian_cmdpSeriesReturn {ι : Type*} [Fintype ι]
    (rC : ι → S → A → ℝ) (d : ι → ℝ) {γ₀ : ℝ} (hγ₀0 : 0 ≤ γ₀) (hγ₀1 : γ₀ < 1)
    {γC : ι → ℝ} (hγC0 : ∀ i : ι, 0 ≤ γC i) (hγC1 : ∀ i : ι, γC i < 1)
    (ρ : PMF S) (lam : ι → ℝ) :
    BddAbove (Set.range fun π : S → PMF A ↦
      cmdpLagrangian (cmdpSeriesReturn P r γ₀ ρ)
        (fun i π' ↦ cmdpSeriesReturn P (rC i) (γC i) ρ π') d lam π) := by
  let M₀ : ℝ := ∑ s : S, ∑ a : A, |r s a|
  let MC : ι → ℝ := fun i ↦ ∑ s : S, ∑ a : A, |rC i s a|
  have hr₀ : ∀ s a, |r s a| ≤ M₀ := fun s a ↦
    (Finset.single_le_sum (fun a' _ ↦ abs_nonneg (r s a')) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ abs_nonneg (r s' a'))
        (Finset.mem_univ s))
  have hrC : ∀ i s a, |rC i s a| ≤ MC i := fun i s a ↦
    (Finset.single_le_sum (fun a' _ ↦ abs_nonneg (rC i s a')) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ abs_nonneg (rC i s' a'))
        (Finset.mem_univ s))
  refine ⟨M₀ / (1 - γ₀) + ∑ i : ι, |lam i| * (MC i / (1 - γC i) + |d i|), ?_⟩
  rintro _ ⟨π, rfl⟩; dsimp only; rw [cmdpLagrangian_apply]
  refine add_le_add ((le_abs_self _).trans (abs_cmdpSeriesReturn_le P r hr₀ hγ₀0 hγ₀1 ρ π))
    (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (abs_cmdpSeriesReturn_le P (rC i) (hrC i) (hγC0 i) (hγC1 i) ρ π) le_rfl))
    (abs_nonneg (lam i))

end SeriesReturn

/-! ### Occupancy-Flow Linear Programming Equivalence for Common-Discount CMDPs -/

section PolicyExtraction
variable {S A : Type*} [Fintype A]

/-- Normalizing nonnegative weights `w : A → ℝ` with positive sum yields an `IsProbDist`. -/
theorem isProbDist_occupancyDiv {w : A → ℝ} (hw : ∀ a : A, 0 ≤ w a) (hsum : 0 < ∑ a : A, w a) :
    IsProbDist (fun a : A ↦ w a / ∑ a' : A, w a') := by
  rw [isProbDist_iff]
  exact ⟨fun a ↦ div_nonneg (hw a) hsum.le, by rw [← Finset.sum_div, div_self hsum.ne']⟩

/-- Extracting a randomized policy from $\nu : S \times A \to \mathbb{R}$ by normalizing
$\nu(s, a) / \sum_{a'} \nu(s, a')$ when $\nu(s, \cdot) \ge 0$ and $\sum_{a'} \nu(s, a') > 0$,
and defaulting to `PMF.pure (Classical.arbitrary A)` otherwise. -/
def policyOfOccupancyFlow [Nonempty A] (ν : S × A → ℝ) (s : S) : PMF A :=
  if h : (∀ a : A, 0 ≤ ν (s, a)) ∧ 0 < ∑ a' : A, ν (s, a') then
    (isProbDist_occupancyDiv h.1 h.2).toPMF
  else
    PMF.pure (Classical.arbitrary A)

/-- Definitional unfolding of `ProbabilityTheory.policyOfOccupancyFlow`. -/
lemma policyOfOccupancyFlow_def [Nonempty A] (ν : S × A → ℝ) :
    policyOfOccupancyFlow ν = fun s ↦
      if h : (∀ a : A, 0 ≤ ν (s, a)) ∧ 0 < ∑ a' : A, ν (s, a') then
        (isProbDist_occupancyDiv h.1 h.2).toPMF
      else
        PMF.pure (Classical.arbitrary A) := (rfl)

/-- On states where $\nu(s, \cdot) \ge 0$ and $\sum_{a'} \nu(s, a') > 0$, `policyOfOccupancyFlow`
assigns probability $\nu(s, a) / \sum_{a'} \nu(s, a')$. -/
@[simp, grind =]
lemma toReal_policyOfOccupancyFlow_of_pos [Nonempty A] {ν : S × A → ℝ} {s : S}
    (hnn : ∀ a : A, 0 ≤ ν (s, a)) (hpos : 0 < ∑ a' : A, ν (s, a')) (a : A) :
    (policyOfOccupancyFlow ν s a).toReal = ν (s, a) / ∑ a' : A, ν (s, a') := by
  rw [policyOfOccupancyFlow_def]; dsimp only
  split_ifs with h
  · exact IsProbDist.toReal_toPMF_apply _ a
  · exact absurd ⟨hnn, hpos⟩ h

/-- On states failing nonnegativity or positive marginal sum, `policyOfOccupancyFlow` returns the
default Dirac distribution. -/
lemma policyOfOccupancyFlow_of_not [Nonempty A] {ν : S × A → ℝ} {s : S}
    (hnot : ¬ ((∀ a : A, 0 ≤ ν (s, a)) ∧ 0 < ∑ a' : A, ν (s, a'))) :
    policyOfOccupancyFlow ν s = PMF.pure (Classical.arbitrary A) := by
  rw [policyOfOccupancyFlow_def]; dsimp only
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- Disaggregation identity: for nonnegative $\nu(s, \cdot) \ge 0$,
$(\sum_{a'} \nu(s, a')) \cdot \pi_\nu(a \mid s) = \nu(s, a)$ unconditionally. -/
theorem sum_mul_toReal_policyOfOccupancyFlow [Nonempty A] {ν : S × A → ℝ} {s : S}
    (hnn : ∀ a : A, 0 ≤ ν (s, a)) (a : A) :
    (∑ a' : A, ν (s, a')) * (policyOfOccupancyFlow ν s a).toReal = ν (s, a) := by
  by_cases hpos : 0 < ∑ a' : A, ν (s, a')
  · rw [toReal_policyOfOccupancyFlow_of_pos hnn hpos a, mul_div_cancel₀ _ hpos.ne']
  · have hz : ∑ a' : A, ν (s, a') = 0 :=
      le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun a' _ ↦ hnn a')
    have ha : ν (s, a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ hnn a').mp hz a (Finset.mem_univ a)
    rw [hz, zero_mul, ha]

end PolicyExtraction

section FlowLP
variable {S A ι : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)

/-- Feasibility predicate for Bellman occupancy flows subject to linear return constraints:
$\nu$ satisfies `IsBellmanOccupancyFlow P γ q ν` and
$d_i \le \sum_{s, a} \nu(s, a)\,r_{C, i}(s, a)$. -/
def IsCMDPFlowFeasible (γ : ℝ) (q : S → ℝ) (rC : ι → S → A → ℝ) (d : ι → ℝ)
    (ν : S × A → ℝ) : Prop :=
  IsBellmanOccupancyFlow P γ q ν ∧ ∀ i : ι, d i ≤ ∑ s : S, ∑ a : A, ν (s, a) * rC i s a

/-- Definitional unfolding of `ProbabilityTheory.IsCMDPFlowFeasible`. -/
lemma isCMDPFlowFeasible_def (γ : ℝ) (q : S → ℝ) (rC : ι → S → A → ℝ) (d : ι → ℝ)
    (ν : S × A → ℝ) :
    IsCMDPFlowFeasible P γ q rC d ν =
      (IsBellmanOccupancyFlow P γ q ν ∧ ∀ i : ι, d i ≤ ∑ s : S, ∑ a : A, ν (s, a) * rC i s a) :=
  (rfl)

/-- Characterization of `ProbabilityTheory.IsCMDPFlowFeasible`. -/
@[grind =]
lemma isCMDPFlowFeasible_iff {γ : ℝ} {q : S → ℝ} {rC : ι → S → A → ℝ} {d : ι → ℝ}
    {ν : S × A → ℝ} :
    IsCMDPFlowFeasible P γ q rC d ν ↔
      IsBellmanOccupancyFlow P γ q ν ∧ ∀ i : ι, d i ≤ ∑ s : S, ∑ a : A, ν (s, a) * rC i s a :=
  Iff.rfl

/-- Extracting `IsBellmanOccupancyFlow` from `IsCMDPFlowFeasible`. -/
lemma IsCMDPFlowFeasible.isBellmanOccupancyFlow {γ : ℝ} {q : S → ℝ} {rC : ι → S → A → ℝ}
    {d : ι → ℝ} {ν : S × A → ℝ} (hν : IsCMDPFlowFeasible P γ q rC d ν) :
    IsBellmanOccupancyFlow P γ q ν := hν.1

/-- Extracting pointwise nonnegativity from `IsCMDPFlowFeasible`. -/
lemma IsCMDPFlowFeasible.nonneg {γ : ℝ} {q : S → ℝ} {rC : ι → S → A → ℝ} {d : ι → ℝ}
    {ν : S × A → ℝ} (hν : IsCMDPFlowFeasible P γ q rC d ν) (sa : S × A) : 0 ≤ ν sa :=
  hν.1.nonneg sa

/-- Extracting a constraint inequality from `IsCMDPFlowFeasible`. -/
lemma IsCMDPFlowFeasible.constraint_le {γ : ℝ} {q : S → ℝ} {rC : ι → S → A → ℝ} {d : ι → ℝ}
    {ν : S × A → ℝ} (hν : IsCMDPFlowFeasible P γ q rC d ν) (i : ι) :
    d i ≤ ∑ s : S, ∑ a : A, ν (s, a) * rC i s a := hν.2 i

/-- Fixed-point recovery of any Bellman occupancy flow: for $\gamma \in [0, 1)$ and any
`IsBellmanOccupancyFlow P γ q ν`, the induced flow of `policyOfOccupancyFlow ν` equals $\nu$. -/
theorem policyOccupancyFlow_policyOfOccupancyFlow_eq [Nonempty A]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (q : S → ℝ) {ν : S × A → ℝ}
    (hν : IsBellmanOccupancyFlow P γ q ν) :
    policyOccupancyFlow P hγ₀ hγ₁ q (policyOfOccupancyFlow ν) = ν := by
  let ρ : S → ℝ := fun s ↦ ∑ a : A, ν (s, a)
  have hmul : ∀ s a, ρ s * (policyOfOccupancyFlow ν s a).toReal = ν (s, a) := fun s a ↦
    sum_mul_toReal_policyOfOccupancyFlow (fun a' ↦ hν.nonneg (s, a')) a
  have hfix : occupancyAdjointOp P γ q (policyOfOccupancyFlow ν) ρ = ρ := by
    ext s'; rw [occupancyAdjointOp_apply]
    have hsum : ∑ s : S, ∑ a : A, ρ s * (policyOfOccupancyFlow ν s a).toReal * (P s a s').toReal =
        ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hmul s a]
    rw [hsum]; linarith [hν.flow_eq s']
  have hocc := stateOccupancy_unique P hγ₀ hγ₁ q (policyOfOccupancyFlow ν) hfix
  ext ⟨s, a⟩; rw [policyOccupancyFlow_apply, ← hocc]; exact hmul s a

/-- Policy feasibility equivalence under `policyOccupancyFlow` for $q \ge 0$ and
$\gamma \in [0, 1)$. -/
theorem isCMDPFlowFeasible_policyOccupancyFlow_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (rC : ι → S → A → ℝ) (d : ι → ℝ) (π : S → PMF A) :
    IsCMDPFlowFeasible P γ q rC d (policyOccupancyFlow P hγ₀ hγ₁ q π) ↔
      IsCMDPFeasible (fun i π' ↦ ∑ s : S, q s * randPolicyValue P (rC i) hγ₀ hγ₁ π' s) d π := by
  rw [isCMDPFlowFeasible_iff, isCMDPFeasible_iff]
  refine ⟨fun ⟨_, hcon⟩ i ↦ ?_, fun hcon ↦
    ⟨isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁ hq π, fun i ↦ ?_⟩⟩
  · simpa only [sum_policyOccupancyFlow_mul_reward] using hcon i
  · simpa only [sum_policyOccupancyFlow_mul_reward] using hcon i

/-- Flow-return identity for `policyOfOccupancyFlow ν` on any Bellman occupancy flow $\nu$. -/
theorem sum_mul_randPolicyValue_policyOfOccupancyFlow [Nonempty A] (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (q : S → ℝ) {ν : S × A → ℝ}
    (hν : IsBellmanOccupancyFlow P γ q ν) :
    ∑ s : S, q s * randPolicyValue P r hγ₀ hγ₁ (policyOfOccupancyFlow ν) s =
      ∑ s : S, ∑ a : A, ν (s, a) * r s a := by
  rw [← sum_policyOccupancyFlow_mul_reward P r hγ₀ hγ₁ q (policyOfOccupancyFlow ν),
    policyOccupancyFlow_policyOfOccupancyFlow_eq P hγ₀ hγ₁ q hν]

/-- Specialization of `sum_mul_randPolicyValue_policyOfOccupancyFlow` to `weightedPolicyValue`. -/
theorem weightedPolicyValue_policyOfOccupancyFlow [Nonempty A] (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) {ν : S × A → ℝ}
    (hν : IsBellmanOccupancyFlow P γ (fun s₀ ↦ (ρ s₀).toReal) ν) :
    weightedPolicyValue P r hγ₀ hγ₁ (policyOfOccupancyFlow ν) ρ =
      ∑ s : S, ∑ a : A, ν (s, a) * r s a := by
  rw [weightedPolicyValue_def]
  exact sum_mul_randPolicyValue_policyOfOccupancyFlow P r hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) hν

/-- Equivalence between `IsCMDPFeasible` for `policyOfOccupancyFlow ν` and
`IsCMDPFlowFeasible`. -/
theorem isCMDPFeasible_policyOfOccupancyFlow_iff [Nonempty A]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (q : S → ℝ) (rC : ι → S → A → ℝ) (d : ι → ℝ)
    {ν : S × A → ℝ} (hν : IsBellmanOccupancyFlow P γ q ν) :
    IsCMDPFeasible (fun i π' ↦ ∑ s : S, q s * randPolicyValue P (rC i) hγ₀ hγ₁ π' s) d
        (policyOfOccupancyFlow ν) ↔
      IsCMDPFlowFeasible P γ q rC d ν := by
  rw [isCMDPFeasible_iff, isCMDPFlowFeasible_iff]
  refine ⟨fun hcon ↦ ⟨hν, fun i ↦ ?_⟩, fun ⟨_, hcon⟩ i ↦ ?_⟩
  · simpa only [sum_mul_randPolicyValue_policyOfOccupancyFlow P (rC i) hγ₀ hγ₁ q hν] using hcon i
  · simpa only [sum_mul_randPolicyValue_policyOfOccupancyFlow P (rC i) hγ₀ hγ₁ q hν] using hcon i

/-- Statewise policy recovery on states with strictly positive occupancy $\rho_\pi(s) > 0$. -/
theorem policyOfOccupancyFlow_policyOccupancyFlow_apply_of_pos [Nonempty A]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {q : S → ℝ} (hq : ∀ s, 0 ≤ q s)
    (π : S → PMF A) {s : S} (hpos : 0 < stateOccupancy P hγ₀ hγ₁ q π s) :
    policyOfOccupancyFlow (policyOccupancyFlow P hγ₀ hγ₁ q π) s = π s := by
  have hnn : ∀ a : A, 0 ≤ policyOccupancyFlow P hγ₀ hγ₁ q π (s, a) := fun a ↦
    (isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁ hq π).nonneg (s, a)
  have hsum_eq : ∑ a' : A, policyOccupancyFlow P hγ₀ hγ₁ q π (s, a') =
      stateOccupancy P hγ₀ hγ₁ q π s := by
    simp only [policyOccupancyFlow_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  have hsum_pos : 0 < ∑ a' : A, policyOccupancyFlow P hγ₀ hγ₁ q π (s, a') := by rwa [hsum_eq]
  ext a
  have htoReal : (policyOfOccupancyFlow (policyOccupancyFlow P hγ₀ hγ₁ q π) s a).toReal =
      (π s a).toReal := by
    rw [toReal_policyOfOccupancyFlow_of_pos hnn hsum_pos a, hsum_eq, policyOccupancyFlow_apply,
      mul_div_cancel_left₀ _ hpos.ne']
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (PMF.apply_ne_top _ a)).mp htoReal

/-- Under strictly positive initial weights $q > 0$, `stateOccupancy` is everywhere strictly
positive. -/
theorem stateOccupancy_pos_of_pos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : S → ℝ} (hq : ∀ s, 0 < q s) (π : S → PMF A) (s : S) :
    0 < stateOccupancy P hγ₀ hγ₁ q π s := by
  have hflow := congr_fun (occupancyAdjointOp_stateOccupancy P hγ₀ hγ₁ q π) s
  rw [occupancyAdjointOp_apply] at hflow; rw [← hflow]
  refine add_pos_of_pos_of_nonneg (hq s) (mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦ ?_))
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg
    (stateOccupancy_nonneg P hγ₀ hγ₁ (fun x ↦ (hq x).le) π s') ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

/-- Global policy recovery under strictly positive initial weights $q > 0$. -/
theorem policyOfOccupancyFlow_policyOccupancyFlow_eq [Nonempty A]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {q : S → ℝ} (hq : ∀ s, 0 < q s) (π : S → PMF A) :
    policyOfOccupancyFlow (policyOccupancyFlow P hγ₀ hγ₁ q π) = π :=
  funext fun s ↦ policyOfOccupancyFlow_policyOccupancyFlow_apply_of_pos P hγ₀ hγ₁
    (fun x ↦ (hq x).le) π (stateOccupancy_pos_of_pos P hγ₀ hγ₁ hq π s)

/-- Equivalence `(S → PMF A) ≃ {ν // IsBellmanOccupancyFlow P γ q ν}` when $q > 0$. -/
def occupancyFlowEquiv [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : S → ℝ} (hq : ∀ s, 0 < q s) :
    (S → PMF A) ≃ {ν : S × A → ℝ // IsBellmanOccupancyFlow P γ q ν} where
  toFun π := ⟨policyOccupancyFlow P hγ₀ hγ₁ q π,
    isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (hq s).le) π⟩
  invFun ν := policyOfOccupancyFlow ν.1
  left_inv π := policyOfOccupancyFlow_policyOccupancyFlow_eq P hγ₀ hγ₁ hq π
  right_inv ν := Subtype.ext (policyOccupancyFlow_policyOfOccupancyFlow_eq P hγ₀ hγ₁ q ν.2)

/-- Forward evaluation of `ProbabilityTheory.occupancyFlowEquiv`. -/
@[simp, grind =]
lemma occupancyFlowEquiv_apply [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : S → ℝ} (hq : ∀ s, 0 < q s) (π : S → PMF A) :
    (occupancyFlowEquiv P hγ₀ hγ₁ hq π).1 = policyOccupancyFlow P hγ₀ hγ₁ q π := (rfl)

/-- Inverse evaluation of `ProbabilityTheory.occupancyFlowEquiv`. -/
@[simp, grind =]
lemma occupancyFlowEquiv_symm_apply [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : S → ℝ} (hq : ∀ s, 0 < q s) (ν : {ν : S × A → ℝ // IsBellmanOccupancyFlow P γ q ν}) :
    (occupancyFlowEquiv P hγ₀ hγ₁ hq).symm ν = policyOfOccupancyFlow ν.1 := (rfl)

/-- Under $q > 0$, feasible randomized policies are in exact bijection with `IsCMDPFlowFeasible`
occupancy flows while preserving both the primary objective and all constraint returns. -/
def cmdpFeasibleEquiv [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : S → ℝ} (hq : ∀ s, 0 < q s) (rC : ι → S → A → ℝ) (d : ι → ℝ) :
    {π : S → PMF A //
        IsCMDPFeasible (fun i π' ↦ ∑ s : S, q s * randPolicyValue P (rC i) hγ₀ hγ₁ π' s) d π} ≃
      {ν : S × A → ℝ // IsCMDPFlowFeasible P γ q rC d ν} where
  toFun π := ⟨policyOccupancyFlow P hγ₀ hγ₁ q π.1,
    (isCMDPFlowFeasible_policyOccupancyFlow_iff P hγ₀ hγ₁ (fun s ↦ (hq s).le) rC d π.1).mpr π.2⟩
  invFun ν := ⟨policyOfOccupancyFlow ν.1,
    (isCMDPFeasible_policyOfOccupancyFlow_iff P hγ₀ hγ₁ q rC d
      ν.2.isBellmanOccupancyFlow).mpr ν.2⟩
  left_inv π := Subtype.ext (policyOfOccupancyFlow_policyOccupancyFlow_eq P hγ₀ hγ₁ hq π.1)
  right_inv ν := Subtype.ext (policyOccupancyFlow_policyOfOccupancyFlow_eq P hγ₀ hγ₁ q ν.2.1)

/-- Forward evaluation of `ProbabilityTheory.cmdpFeasibleEquiv`. -/
@[simp, grind =]
lemma cmdpFeasibleEquiv_apply [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : S → ℝ} (hq : ∀ s, 0 < q s) (rC : ι → S → A → ℝ) (d : ι → ℝ)
    (π : {π : S → PMF A //
      IsCMDPFeasible (fun i π' ↦ ∑ s : S, q s * randPolicyValue P (rC i) hγ₀ hγ₁ π' s) d π}) :
    (cmdpFeasibleEquiv P hγ₀ hγ₁ hq rC d π).1 = policyOccupancyFlow P hγ₀ hγ₁ q π.1 := (rfl)

/-- Inverse evaluation of `ProbabilityTheory.cmdpFeasibleEquiv`. -/
@[simp, grind =]
lemma cmdpFeasibleEquiv_symm_apply [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : S → ℝ} (hq : ∀ s, 0 < q s) (rC : ι → S → A → ℝ) (d : ι → ℝ)
    (ν : {ν : S × A → ℝ // IsCMDPFlowFeasible P γ q rC d ν}) :
    ((cmdpFeasibleEquiv P hγ₀ hγ₁ hq rC d).symm ν).1 = policyOfOccupancyFlow ν.1 := (rfl)

/-- Equality of CMDP optimal policy value and occupancy-flow LP optimal value for
$\rho \in \Delta(S)$. -/
theorem cmdpOptValue_weightedPolicyValue_eq_sSup_flow [Nonempty A] (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (rC : ι → S → A → ℝ) (d : ι → ℝ) :
    cmdpOptValue (fun π ↦ weightedPolicyValue P r hγ₀ hγ₁ π ρ)
        (fun i π ↦ weightedPolicyValue P (rC i) hγ₀ hγ₁ π ρ) d =
      sSup ((fun ν : S × A → ℝ ↦ ∑ s : S, ∑ a : A, ν (s, a) * r s a) ''
        {ν | IsCMDPFlowFeasible P γ (fun s₀ ↦ (ρ s₀).toReal) rC d ν}) := by
  rw [cmdpOptValue_def]; congr 1; ext v; refine ⟨?_, ?_⟩
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨policyOccupancyFlow P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq,
        isCMDPFlowFeasible_policyOccupancyFlow_iff P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg)]
      simpa only [isCMDPFeasible_iff, weightedPolicyValue_def] using hπ
    · dsimp only; rw [sum_policyOccupancyFlow_mul_reward, weightedPolicyValue_def]
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨policyOfOccupancyFlow ν, ?_,
      (weightedPolicyValue_policyOfOccupancyFlow P r hγ₀ hγ₁ ρ hν.isBellmanOccupancyFlow).symm⟩
    have hfeas := (isCMDPFeasible_policyOfOccupancyFlow_iff P hγ₀ hγ₁
      (fun s₀ ↦ (ρ s₀).toReal) rC d hν.isBellmanOccupancyFlow).mpr hν
    simpa only [isCMDPFeasible_iff, weightedPolicyValue_def] using hfeas

/-- Equivalence of common-discount `cmdpSeriesReturn` CMDP value and occupancy-flow LP value. -/
theorem cmdpOptValue_series_eq_sSup_flow [Nonempty A] (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (rC : ι → S → A → ℝ) (d : ι → ℝ) :
    cmdpOptValue (cmdpSeriesReturn P r γ ρ) (fun i π ↦ cmdpSeriesReturn P (rC i) γ ρ π) d =
      sSup ((fun ν : S × A → ℝ ↦ ∑ s : S, ∑ a : A, ν (s, a) * r s a) ''
        {ν | IsCMDPFlowFeasible P γ (fun s₀ ↦ (ρ s₀).toReal) rC d ν}) := by
  have hJ : cmdpSeriesReturn P r γ ρ = fun π ↦ weightedPolicyValue P r hγ₀ hγ₁ π ρ :=
    funext fun π ↦ cmdpSeriesReturn_eq_weightedPolicyValue P r hγ₀ hγ₁ ρ π
  have hcJ : (fun i π ↦ cmdpSeriesReturn P (rC i) γ ρ π) =
      fun i π ↦ weightedPolicyValue P (rC i) hγ₀ hγ₁ π ρ :=
    funext fun i ↦ funext fun π ↦ cmdpSeriesReturn_eq_weightedPolicyValue P (rC i) hγ₀ hγ₁ ρ π
  rw [hJ, hcJ]; exact cmdpOptValue_weightedPolicyValue_eq_sSup_flow P r hγ₀ hγ₁ ρ rC d

/-- Reduction of the common-discount CMDP Lagrangian to a shifted unconstrained reward. -/
theorem cmdpLagrangian_weightedPolicyValue_eq [Fintype ι] (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (rC : ι → S → A → ℝ) (d lam : ι → ℝ)
    (π : S → PMF A) :
    cmdpLagrangian (fun π' ↦ weightedPolicyValue P r hγ₀ hγ₁ π' ρ)
        (fun i π' ↦ weightedPolicyValue P (rC i) hγ₀ hγ₁ π' ρ) d lam π =
      weightedPolicyValue P (fun s a ↦ r s a + ∑ i : ι, lam i * rC i s a) hγ₀ hγ₁ π ρ -
        ∑ i : ι, lam i * d i := by
  let ν : S × A → ℝ := policyOccupancyFlow P hγ₀ hγ₁ (fun s₀ ↦ (ρ s₀).toReal) π
  have hobj : weightedPolicyValue P r hγ₀ hγ₁ π ρ = ∑ s : S, ∑ a : A, ν (s, a) * r s a := by
    rw [weightedPolicyValue_def, sum_policyOccupancyFlow_mul_reward]
  have hcon : ∀ i : ι, weightedPolicyValue P (rC i) hγ₀ hγ₁ π ρ =
      ∑ s : S, ∑ a : A, ν (s, a) * rC i s a := fun i ↦ by
    rw [weightedPolicyValue_def, sum_policyOccupancyFlow_mul_reward]
  have hlag : weightedPolicyValue P (fun s a ↦ r s a + ∑ i : ι, lam i * rC i s a) hγ₀ hγ₁ π ρ =
      ∑ s : S, ∑ a : A, ν (s, a) * (r s a + ∑ i : ι, lam i * rC i s a) := by
    rw [weightedPolicyValue_def, sum_policyOccupancyFlow_mul_reward]
  rw [cmdpLagrangian_apply, hobj, hlag]
  simp_rw [hcon, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
  have hswap : ∑ s : S, ∑ a : A, ν (s, a) * ∑ i : ι, lam i * rC i s a =
      ∑ i : ι, lam i * ∑ s : S, ∑ a : A, ν (s, a) * rC i s a := by
    have h1 : ∑ s : S, ∑ a : A, ν (s, a) * ∑ i : ι, lam i * rC i s a =
        ∑ s : S, ∑ a : A, ∑ i : ι, ν (s, a) * (lam i * rC i s a) :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [h1, Finset.sum_comm]
    have h2 : ∑ a : A, ∑ s : S, ∑ i : ι, ν (s, a) * (lam i * rC i s a) =
        ∑ i : ι, ∑ s : S, ∑ a : A, lam i * (ν (s, a) * rC i s a) := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum]
  rw [hswap]; ring

/-- Exact formula for the common-discount CMDP dual function via `weightedOptValue`. -/
theorem cmdpDualFn_weightedPolicyValue_eq [Fintype ι] [Nonempty A] (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (rC : ι → S → A → ℝ) (d lam : ι → ℝ) :
    cmdpDualFn (fun π ↦ weightedPolicyValue P r hγ₀ hγ₁ π ρ)
        (fun i π ↦ weightedPolicyValue P (rC i) hγ₀ hγ₁ π ρ) d lam =
      weightedOptValue P (fun s a ↦ r s a + ∑ i : ι, lam i * rC i s a) hγ₀ hγ₁ ρ -
        ∑ i : ι, lam i * d i := by
  let rL : S → A → ℝ := fun s a ↦ r s a + ∑ i : ι, lam i * rC i s a
  have hrange : ∀ π : S → PMF A,
      cmdpLagrangian (fun π' ↦ weightedPolicyValue P r hγ₀ hγ₁ π' ρ)
          (fun i π' ↦ weightedPolicyValue P (rC i) hγ₀ hγ₁ π' ρ) d lam π ≤
        weightedOptValue P rL hγ₀ hγ₁ ρ - ∑ i : ι, lam i * d i := fun π ↦ by
    rw [cmdpLagrangian_weightedPolicyValue_eq]
    exact sub_le_sub_right (weightedPolicyValue_le_weightedOptValue P rL hγ₀ hγ₁ π ρ) _
  obtain ⟨dStar, hdStar⟩ := exists_policyValue_eq_optValue P rL hγ₀ hγ₁
  let πStar : S → PMF A := fun s ↦ PMF.pure (dStar s)
  have hπStar_val : weightedPolicyValue P rL hγ₀ hγ₁ πStar ρ =
      weightedOptValue P rL hγ₀ hγ₁ ρ := by
    rw [weightedPolicyValue_def, weightedOptValue_def]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [randPolicyValue_pure, hdStar]
  have hatt : cmdpLagrangian (fun π' ↦ weightedPolicyValue P r hγ₀ hγ₁ π' ρ)
      (fun i π' ↦ weightedPolicyValue P (rC i) hγ₀ hγ₁ π' ρ) d lam πStar =
      weightedOptValue P rL hγ₀ hγ₁ ρ - ∑ i : ι, lam i * d i := by
    rw [cmdpLagrangian_weightedPolicyValue_eq, hπStar_val]
  rw [cmdpDualFn_def]; dsimp only
  refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨π, hπ⟩ ↦ ?_)
    (le_csSup ⟨weightedOptValue P rL hγ₀ hγ₁ ρ - ∑ i : ι, lam i * d i,
      fun _ ⟨π, hπ⟩ ↦ ?_⟩ ⟨πStar, by dsimp only; exact hatt⟩)
  · dsimp only at hπ; rw [← hπ]; exact hrange π
  · dsimp only at hπ; rw [← hπ]; exact hrange π

end FlowLP

/-! ### Non-Degenerate `Fin 2` Constrained MDP Witnesses -/

section FinTwoWitnesses

private def cmdpWitnessHalfPMF : PMF (Fin 2) :=
  (isProbDist_binaryPrior (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)).toPMF

private lemma toReal_cmdpWitnessHalfPMF (i : Fin 2) :
    (cmdpWitnessHalfPMF i).toReal = 1 / 2 := by
  rw [cmdpWitnessHalfPMF, IsProbDist.toReal_toPMF_apply, binaryPrior_apply]
  fin_cases i <;> norm_num

private def cmdpWitnessKernel : Fin 2 → Fin 2 → PMF (Fin 2)
  | 0, 0 => PMF.pure 0
  | 0, 1 => PMF.pure 1
  | 1, 0 => PMF.pure 1
  | 1, 1 => cmdpWitnessHalfPMF

private def cmdpWitnessReward : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 1
  | 0, 1 => 2
  | 1, 0 => 4
  | 1, 1 => 0

private def cmdpWitnessConstraintReward : Fin 1 → Fin 2 → Fin 2 → ℝ
  | _, 0, 0 => 2
  | _, _, _ => 0

private def cmdpWitnessPolicy : Fin 2 → PMF (Fin 2)
  | 0 => cmdpWitnessHalfPMF
  | 1 => PMF.pure 0

private lemma cmdpWitness_primary_val {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} :
    randPolicyValue cmdpWitnessKernel cmdpWitnessReward hγ₀ hγ₁ cmdpWitnessPolicy =
      fun s ↦ if s = 0 then 14 / 3 else 8 := by
  symm
  refine randPolicyValue_unique cmdpWitnessKernel cmdpWitnessReward hγ₀ hγ₁ cmdpWitnessPolicy
    (funext fun s ↦ ?_)
  rw [randPolicyBellmanOp_apply]; fin_cases s <;>
    · simp only [Fin.sum_univ_two, bellmanActionVal_def, cmdpWitnessPolicy, cmdpWitnessKernel,
        cmdpWitnessReward, toReal_cmdpWitnessHalfPMF, PMF.pure_apply, apply_ite ENNReal.toReal]
      norm_num

private lemma cmdpWitness_constraint_val {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} :
    randPolicyValue cmdpWitnessKernel (cmdpWitnessConstraintReward 0) hγ₀ hγ₁ cmdpWitnessPolicy =
      fun s ↦ if s = 0 then 4 / 3 else 0 := by
  symm
  refine randPolicyValue_unique cmdpWitnessKernel (cmdpWitnessConstraintReward 0) hγ₀ hγ₁
    cmdpWitnessPolicy (funext fun s ↦ ?_)
  rw [randPolicyBellmanOp_apply]; fin_cases s <;>
    · simp only [Fin.sum_univ_two, bellmanActionVal_def, cmdpWitnessPolicy, cmdpWitnessKernel,
        cmdpWitnessConstraintReward, toReal_cmdpWitnessHalfPMF, PMF.pure_apply,
        apply_ite ENNReal.toReal]
      norm_num

private lemma cmdpWitness_optValue {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} :
    optValue cmdpWitnessKernel cmdpWitnessReward hγ₀ hγ₁ = fun s ↦ if s = 0 then 6 else 8 := by
  symm
  refine optValue_unique cmdpWitnessKernel cmdpWitnessReward hγ₀ hγ₁ (funext fun s ↦ ?_)
  rw [optBellmanOp_apply]; fin_cases s
  · refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
      (Finset.le_sup'_of_le _ (Finset.mem_univ (1 : Fin 2)) ?_)
    · fin_cases a <;>
        · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward, PMF.pure_apply]
          norm_num
    · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward, PMF.pure_apply]
      norm_num
  · refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
      (Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Fin 2)) ?_)
    · fin_cases a
      · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward, PMF.pure_apply]
        norm_num
      · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward,
          toReal_cmdpWitnessHalfPMF]
        norm_num
    · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward, PMF.pure_apply]
      norm_num

private lemma cmdpWitness_lagrange_optValue {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} :
    optValue cmdpWitnessKernel
        (fun s a ↦ cmdpWitnessReward s a + 1 * cmdpWitnessConstraintReward 0 s a) hγ₀ hγ₁ =
      fun s ↦ if s = 0 then 6 else 8 := by
  symm
  refine optValue_unique cmdpWitnessKernel
    (fun s a ↦ cmdpWitnessReward s a + 1 * cmdpWitnessConstraintReward 0 s a) hγ₀ hγ₁
    (funext fun s ↦ ?_)
  rw [optBellmanOp_apply]; fin_cases s
  · refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
      (Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Fin 2)) ?_)
    · fin_cases a <;>
        · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward,
            cmdpWitnessConstraintReward, PMF.pure_apply]
          norm_num
    · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward,
        cmdpWitnessConstraintReward, PMF.pure_apply]
      norm_num
  · refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
      (Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Fin 2)) ?_)
    · fin_cases a
      · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward,
          cmdpWitnessConstraintReward, PMF.pure_apply]
        norm_num
      · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward,
          cmdpWitnessConstraintReward, toReal_cmdpWitnessHalfPMF]
        norm_num
    · simp [bellmanActionVal_def, cmdpWitnessKernel, cmdpWitnessReward,
        cmdpWitnessConstraintReward, PMF.pure_apply]
      norm_num

private lemma cmdpWitness_lagrange_policy_val {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} :
    randPolicyValue cmdpWitnessKernel
        (fun s a ↦ cmdpWitnessReward s a + 1 * cmdpWitnessConstraintReward 0 s a) hγ₀ hγ₁
        cmdpWitnessPolicy =
      fun s ↦ if s = 0 then 6 else 8 := by
  symm
  refine randPolicyValue_unique cmdpWitnessKernel
    (fun s a ↦ cmdpWitnessReward s a + 1 * cmdpWitnessConstraintReward 0 s a) hγ₀ hγ₁
    cmdpWitnessPolicy (funext fun s ↦ ?_)
  rw [randPolicyBellmanOp_apply]; fin_cases s <;>
    · simp only [Fin.sum_univ_two, bellmanActionVal_def, cmdpWitnessPolicy, cmdpWitnessKernel,
        cmdpWitnessReward, cmdpWitnessConstraintReward, toReal_cmdpWitnessHalfPMF, PMF.pure_apply,
        apply_ite ENNReal.toReal]
      norm_num

private lemma cmdpWitness_constraint_le_four (hγ₀ : (0 : ℝ) ≤ 1 / 2) (hγ₁ : (1 / 2 : ℝ) < 1)
    (π : Fin 2 → PMF (Fin 2)) :
    weightedPolicyValue cmdpWitnessKernel (cmdpWitnessConstraintReward 0) hγ₀ hγ₁
        π cmdpWitnessHalfPMF ≤ 4 := by
  have hbd : ∀ s a, cmdpWitnessConstraintReward 0 s a ≤ 2 := fun s a ↦ by
    fin_cases s <;> fin_cases a <;> simp [cmdpWitnessConstraintReward]
  rw [weightedPolicyValue_def]
  calc
    ∑ s : Fin 2, (cmdpWitnessHalfPMF s).toReal * randPolicyValue cmdpWitnessKernel
        (cmdpWitnessConstraintReward 0) hγ₀ hγ₁ π s
      ≤ ∑ s : Fin 2, (cmdpWitnessHalfPMF s).toReal * (2 / (1 - (1 / 2 : ℝ))) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (randPolicyValue_le_div cmdpWitnessKernel (cmdpWitnessConstraintReward 0) hbd
            hγ₀ hγ₁ π s)
          ENNReal.toReal_nonneg
    _ = 4 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one]; norm_num

/-- Non-degenerate `Fin 2 × Fin 2` witness with strictly positive initial distribution, strictly
randomized saddle-point optimal policy, binding constraint, strict suboptimality relative to the
unconstrained optimal return, and zero duality gap. -/
theorem exists_cmdp_saddle_witness_fin2 :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ)
      (rC : Fin 1 → Fin 2 → Fin 2 → ℝ) (d : Fin 1 → ℝ) (ρ : PMF (Fin 2))
      (πStar : Fin 2 → PMF (Fin 2)) (lamStar : Fin 1 → ℝ),
      (∀ s, 0 < (ρ s).toReal) ∧ (∀ i, 0 < lamStar i) ∧
      πStar 0 0 ≠ 0 ∧ πStar 0 1 ≠ 0 ∧
      IsCMDPFeasible (fun i π ↦ weightedPolicyValue P (rC i)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π ρ) d πStar ∧
      weightedPolicyValue P (rC 0)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) πStar ρ = d 0 ∧
      cmdpOptValue
        (fun π ↦ weightedPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) π ρ)
        (fun i π ↦ weightedPolicyValue P (rC i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) π ρ) d =
        weightedPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) πStar ρ ∧
      weightedPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) πStar ρ =
        cmdpDualFn
          (fun π ↦ weightedPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) π ρ)
          (fun i π ↦ weightedPolicyValue P (rC i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) π ρ) d lamStar ∧
      cmdpOptValue
        (fun π ↦ weightedPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) π ρ)
        (fun i π ↦ weightedPolicyValue P (rC i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) π ρ) d <
        weightedOptValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) ρ := by
  let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let d : Fin 1 → ℝ := fun _ ↦ 2 / 3
  let lamStar : Fin 1 → ℝ := fun _ ↦ 1
  have hbind : weightedPolicyValue cmdpWitnessKernel (cmdpWitnessConstraintReward 0) hγ₀ hγ₁
      cmdpWitnessPolicy cmdpWitnessHalfPMF = d 0 := by
    rw [weightedPolicyValue_def, cmdpWitness_constraint_val]
    simp only [Fin.sum_univ_two, toReal_cmdpWitnessHalfPMF, d]; norm_num
  have hfeas : IsCMDPFeasible (fun i π ↦ weightedPolicyValue cmdpWitnessKernel
      (cmdpWitnessConstraintReward i) hγ₀ hγ₁ π cmdpWitnessHalfPMF) d cmdpWitnessPolicy := by
    rw [isCMDPFeasible_iff]; intro i; fin_cases i; exact hbind.ge
  have hslack : ∑ i : Fin 1, lamStar i * (weightedPolicyValue cmdpWitnessKernel
      (cmdpWitnessConstraintReward i) hγ₀ hγ₁ cmdpWitnessPolicy
      cmdpWitnessHalfPMF - d i) = 0 := by
    rw [Fin.sum_univ_one]; simp only [Fin.isValue, hbind, sub_self, mul_zero]
  have hmax : ∀ π : Fin 2 → PMF (Fin 2),
      cmdpLagrangian (fun π' ↦ weightedPolicyValue cmdpWitnessKernel cmdpWitnessReward hγ₀ hγ₁
          π' cmdpWitnessHalfPMF)
        (fun i π' ↦ weightedPolicyValue cmdpWitnessKernel (cmdpWitnessConstraintReward i) hγ₀ hγ₁
          π' cmdpWitnessHalfPMF) d lamStar π ≤
      cmdpLagrangian (fun π' ↦ weightedPolicyValue cmdpWitnessKernel cmdpWitnessReward hγ₀ hγ₁
          π' cmdpWitnessHalfPMF)
        (fun i π' ↦ weightedPolicyValue cmdpWitnessKernel (cmdpWitnessConstraintReward i) hγ₀ hγ₁
          π' cmdpWitnessHalfPMF) d lamStar cmdpWitnessPolicy := fun π ↦ by
    rw [cmdpLagrangian_weightedPolicyValue_eq, cmdpLagrangian_weightedPolicyValue_eq]
    refine sub_le_sub_right ?_ _
    simp only [Fin.sum_univ_one, Fin.isValue, lamStar]
    rw [weightedPolicyValue_def, weightedPolicyValue_def, cmdpWitness_lagrange_policy_val]
    refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hle := randPolicyValue_le_optValue cmdpWitnessKernel
      (fun s a ↦ cmdpWitnessReward s a + 1 * cmdpWitnessConstraintReward 0 s a) hγ₀ hγ₁ π s
    rwa [cmdpWitness_lagrange_optValue] at hle
  have hsaddle := cmdpOptValue_eq_of_saddle (fun _ ↦ by norm_num [lamStar]) hfeas hslack hmax
  refine ⟨cmdpWitnessKernel, cmdpWitnessReward, cmdpWitnessConstraintReward, d,
    cmdpWitnessHalfPMF, cmdpWitnessPolicy, lamStar,
    fun s ↦ by rw [toReal_cmdpWitnessHalfPMF]; norm_num,
    fun _ ↦ by norm_num [lamStar], ?_, ?_, hfeas, hbind, hsaddle.1, hsaddle.2, ?_⟩
  · intro h0
    have h1 : (cmdpWitnessPolicy 0 0).toReal = 0 := by simp [h0]
    rw [cmdpWitnessPolicy, toReal_cmdpWitnessHalfPMF] at h1; norm_num at h1
  · intro h0
    have h1 : (cmdpWitnessPolicy 0 1).toReal = 0 := by simp [h0]
    rw [cmdpWitnessPolicy, toReal_cmdpWitnessHalfPMF] at h1; norm_num at h1
  · rw [hsaddle.1, weightedPolicyValue_def, weightedOptValue_def, cmdpWitness_primary_val,
      cmdpWitness_optValue]
    simp only [Fin.sum_univ_two, toReal_cmdpWitnessHalfPMF]; norm_num

/-- Infeasible `Fin 2 × Fin 2` witness showing that an unattainable constraint threshold yields an
empty feasible policy set (and equivalently an empty `IsCMDPFlowFeasible` set). -/
theorem exists_cmdp_infeasible_witness_fin2 :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (rC : Fin 1 → Fin 2 → Fin 2 → ℝ) (d : Fin 1 → ℝ)
      (ρ : PMF (Fin 2)),
      (¬ ∃ π : Fin 2 → PMF (Fin 2), IsCMDPFeasible (fun i π' ↦ weightedPolicyValue P (rC i)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π' ρ) d π) ∧
      (¬ ∃ ν : Fin 2 × Fin 2 → ℝ, IsCMDPFlowFeasible P (1 / 2) (fun s₀ ↦ (ρ s₀).toReal) rC d ν) :=
  by
  let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let d : Fin 1 → ℝ := fun _ ↦ 5
  refine ⟨cmdpWitnessKernel, cmdpWitnessConstraintReward, d, cmdpWitnessHalfPMF, ?_, ?_⟩
  · rintro ⟨π, hπ⟩
    have h5 : 5 ≤ weightedPolicyValue cmdpWitnessKernel (cmdpWitnessConstraintReward 0) hγ₀ hγ₁
        π cmdpWitnessHalfPMF := hπ.le 0
    linarith [cmdpWitness_constraint_le_four hγ₀ hγ₁ π]
  · rintro ⟨ν, hν⟩
    have hfeas := (isCMDPFeasible_policyOfOccupancyFlow_iff cmdpWitnessKernel hγ₀ hγ₁
      (fun s₀ ↦ (cmdpWitnessHalfPMF s₀).toReal) cmdpWitnessConstraintReward d
      hν.isBellmanOccupancyFlow).mpr hν
    have h5 : 5 ≤ weightedPolicyValue cmdpWitnessKernel (cmdpWitnessConstraintReward 0) hγ₀ hγ₁
        (policyOfOccupancyFlow ν) cmdpWitnessHalfPMF := by
      rw [weightedPolicyValue_def]; exact hfeas.le 0
    linarith [cmdpWitness_constraint_le_four hγ₀ hγ₁ (policyOfOccupancyFlow ν)]

end FinTwoWitnesses

end ProbabilityTheory

end
end
