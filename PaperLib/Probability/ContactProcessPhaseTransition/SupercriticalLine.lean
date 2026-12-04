module

public import PaperLib.Probability.ContactProcessPhaseTransition.KuczekRenewal
import PaperLib.Probability.ContactProcessPhaseTransition.ClusterDecay
import PaperLib.Probability.ContactProcessPhaseTransition.RenewalConstruction

/-!
# Supercritical One-Dimensional Contact Process Theorem (Kuczek–Liggett)

This pillar module proves the fourth canonical theorem of the contact-process phase transition
suite — the **Kuczek–Liggett (1989, 1999) supercritical one-dimensional theorem** — in Lean with
standard axioms
and derives its standard corollaries by combining it with the (under standard Lean axioms) renewal
calculus in
`PaperLib.Probability.ContactProcessPhaseTransition.KuczekRenewal`:

1. **Kuczek–Liggett supercritical 1D theorem**
   (`ProbabilityTheory.kuczekLiggett_supercritical_intLine`): for every infection rate
   $\lambda > \lambda_c(\mathbb{Z})$, (a) a Kuczek space-time renewal decomposition
   `ProbabilityTheory.IsKuczekRenewal` exists with positive asymptotic edge speed $\alpha > 0$,
   (b) finite clusters starting from $\{0\}$ have exponentially decaying survival tails, and
   (c) expected extinction time on `SimpleGraph.pathGraph (n + 1)` grows exponentially in $n$.
2. **Standard consequences**: existence of Kuczek renewals, finite-cluster exponential decay,
   exponential finite-segment extinction time, conditional SLLN with positive spatial drift
   $b = \alpha a > 0$, sub-gamma Cramér–Chernoff joint renewal deviation bounds, and
   high-probability continuous-time linear-drift `ProbabilityTheory.IsInfectionRay` trajectories.
3. **Base case and sharpness counterexamples (under standard Lean axioms)**: exact $n = 0$ base case
   `ProbabilityTheory.contactExpectedExtinctionTime_pathGraph_one` ($\mathbb{E}[\tau_{P_1}] = 1$)
   and sharpness of supercriticality below $1/2$
   (`ProbabilityTheory.not_kuczekLiggett_of_lt_half`).

## Main declarations

* `ProbabilityTheory.kuczekLiggett_supercritical_intLine`.
* `ProbabilityTheory.exists_isKuczekRenewal_of_supercritical`,
  `ProbabilityTheory.exists_finite_cluster_exp_decay_of_supercritical`,
  `ProbabilityTheory.exists_pathGraph_exp_extinction_of_supercritical`,
  `ProbabilityTheory.exists_slln_pos_drift_of_supercritical`,
  `ProbabilityTheory.exists_joint_renewal_deviation_bound_of_supercritical`,
  `ProbabilityTheory.exists_linear_drift_infection_ray_of_supercritical`,
  `ProbabilityTheory.exists_linear_drift_infection_ray_of_toReal_lt`.
* `ProbabilityTheory.contactExpectedExtinctionTime_pathGraph_one`,
  `ProbabilityTheory.not_kuczekLiggett_of_lt_half` (base case under standard Lean axioms and
  sharpness).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Kuczek–Liggett (1989, 1999) supercritical 1D theorem -/

section KuczekLiggett

/-- **Kuczek–Liggett (1989, 1999) supercritical one-dimensional contact-process theorem**:
for every infection rate $\lambda > \lambda_c(\mathbb{Z})$ on `SimpleGraph.intLineGraph`,
(1) there exists a Kuczek space-time renewal decomposition `ProbabilityTheory.IsKuczekRenewal`
with positive survival probability and positive asymptotic edge speed $\alpha > 0$,
(2) finite clusters started from $\{0\}$ decay exponentially in time, and
(3) expected extinction time on the finite segment `SimpleGraph.pathGraph (n + 1)` grows
exponentially in $n$ across all $n \in \mathbb{N}$.

References: T. Kuczek, *The central limit theorem for the right edge of supercritical oriented
percolation*, Ann. Probab. 17 (1989), 1322–1332; R. Durrett and X.-F. Liu, *The contact process
on a finite set*, Ann. Probab. 16 (1988), 1158–1173; T. M. Liggett, *Stochastic Interacting
Systems: Contact, Voter and Exclusion Processes*, Springer (1999), Part I, Theorems 2.19, 2.30,
and 3.23. -/
theorem kuczekLiggett_supercritical_intLine {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    (∃ (σ : ℕ → ContactGraphicalSample ℤ → ℝ) (r : ℕ → ContactGraphicalSample ℤ → ℤ)
      (M : ℕ → ContactGraphicalSample ℤ → ℕ) (ν : Measure (ℝ × ℤ × ℕ))
      (tailPrefactor tailRate edgeSpeed : ℝ),
      IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed) ∧
    (∃ c_fin > 0, ∀ t > 0,
      (contactGraphicalMeasure ℤ).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
          ω ∉ globalSurvivalEvent intLineGraph rate {0}} ≤
        Real.exp (-c_fin * t)) ∧
    (∃ c_seg > 0, ∀ n : ℕ,
      Real.exp (c_seg * (n : ℝ)) ≤ contactExpectedExtinctionTime (pathGraph (n + 1)) rate) :=
  ⟨exists_isKuczekRenewal_proof hrate,
   exists_finite_cluster_exp_decay_proof hrate,
   exists_pathGraph_exp_extinction_proof hrate⟩

/-- Existence of a Kuczek space-time renewal decomposition `IsKuczekRenewal` for every
supercritical infection rate $\lambda > \lambda_c(\mathbb{Z})$. -/
theorem exists_isKuczekRenewal_of_supercritical {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∃ (σ : ℕ → ContactGraphicalSample ℤ → ℝ) (r : ℕ → ContactGraphicalSample ℤ → ℤ)
      (M : ℕ → ContactGraphicalSample ℤ → ℕ) (ν : Measure (ℝ × ℤ × ℕ))
      (tailPrefactor tailRate edgeSpeed : ℝ),
      IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed :=
  (kuczekLiggett_supercritical_intLine hrate).1

/-- Exponential decay of finite-cluster survival times on `SimpleGraph.intLineGraph` for every
supercritical infection rate $\lambda > \lambda_c(\mathbb{Z})$. -/
theorem exists_finite_cluster_exp_decay_of_supercritical {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∃ c_fin > 0, ∀ t > 0,
      (contactGraphicalMeasure ℤ).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
          ω ∉ globalSurvivalEvent intLineGraph rate {0}} ≤
        Real.exp (-c_fin * t) :=
  (kuczekLiggett_supercritical_intLine hrate).2.1

/-- Exponential growth of expected extinction time on `SimpleGraph.pathGraph (n + 1)` for every
supercritical infection rate $\lambda > \lambda_c(\mathbb{Z})$. -/
theorem exists_pathGraph_exp_extinction_of_supercritical {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∃ c_seg > 0, ∀ n : ℕ,
      Real.exp (c_seg * (n : ℝ)) ≤ contactExpectedExtinctionTime (pathGraph (n + 1)) rate :=
  (kuczekLiggett_supercritical_intLine hrate).2.2

/-- Conditional strong law of large numbers with positive spatial drift $b = \alpha a > 0$ for the
supercritical one-dimensional contact process. -/
theorem exists_slln_pos_drift_of_supercritical {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    ∃ (σ : ℕ → ContactGraphicalSample ℤ → ℝ) (r : ℕ → ContactGraphicalSample ℤ → ℤ)
      (a b : ℝ), 1 ≤ a ∧ 0 < b ∧
      ∀ᵐ ω ∂P_cond,
        Tendsto (fun n : ℕ ↦ σ n ω / (n : ℝ)) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ ↦ (r n ω : ℝ) / (n : ℝ)) atTop (𝓝 b) := by
  obtain ⟨σ, r, M, ν, C, c, α, hK⟩ := exists_isKuczekRenewal_of_supercritical hrate
  obtain ⟨a, b, ha, hb, _, _, _, hlim⟩ := hK.exists_slln_pos_drift
  exact ⟨σ, r, a, b, ha, hb, hlim⟩

/-- Joint Cramér–Chernoff large-deviation concentration bound for Kuczek's renewal random walks
for every supercritical infection rate $\lambda > \lambda_c(\mathbb{Z})$. -/
theorem exists_joint_renewal_deviation_bound_of_supercritical {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    ∃ (σ : ℕ → ContactGraphicalSample ℤ → ℝ) (r : ℕ → ContactGraphicalSample ℤ → ℤ)
      (M : ℕ → ContactGraphicalSample ℤ → ℕ) (a b C c : ℝ),
      1 ≤ a ∧ 0 < b ∧ 0 < C ∧ 0 < c ∧
      (∀ z > 0,
        P_cond.real {ω | ¬ (∀ n : ℕ,
          b * (n : ℝ) / 2 - z / 3 ≤ (r n ω : ℝ) ∧
          (M n ω : ℝ) ≤ b * (n : ℝ) / 4 + z / 3 ∧
          σ n ω ≤ 2 * a * ((n : ℝ) - 1 + 4 * z / (3 * b)))} ≤
          C * Real.exp (-c * z)) := by
  obtain ⟨σ, r, M, ν, C₀, c₀, α, hK⟩ := exists_isKuczekRenewal_of_supercritical hrate
  obtain ⟨a, b, C, c, ha, hb, hC, hc, hbound, _⟩ := hK.exists_joint_renewal_deviation_bound
  exact ⟨σ, r, M, a, b, C, c, ha, hb, hC, hc, hbound⟩

/-- High-probability continuous-time linear-drift `IsInfectionRay` on `SimpleGraph.intLineGraph`
for every supercritical infection rate $\lambda > \lambda_c(\mathbb{Z})$. -/
theorem exists_linear_drift_infection_ray_of_supercritical {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    ∃ c > 0, ∃ z₀ > 0, ∀ z ≥ z₀,
      1 - Real.exp (-c * z) <
        P_cond.real {ω | ∃ γ : ℝ → ℤ,
          IsInfectionRay intLineGraph rate (canonicalHarrisEnv rate ω) γ ∧
          γ 0 = 0 ∧ ∀ t ≥ (0 : ℝ), c * t - z ≤ (γ t : ℝ)} := by
  obtain ⟨_, _, _, _, _, _, _, hK⟩ := exists_isKuczekRenewal_of_supercritical hrate
  exact hK.exists_linear_drift_infection_ray

/-- Convenience form of `exists_linear_drift_infection_ray_of_supercritical` stated directly in
terms of the real-valued critical rate `(contactCritRate intLineGraph 0).toReal < rate`. -/
theorem exists_linear_drift_infection_ray_of_toReal_lt {rate : ℝ}
    (hrate : (contactCritRate intLineGraph 0).toReal < rate) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    ∃ c > 0, ∃ z₀ > 0, ∀ z ≥ z₀,
      1 - Real.exp (-c * z) <
        P_cond.real {ω | ∃ γ : ℝ → ℤ,
          IsInfectionRay intLineGraph rate (canonicalHarrisEnv rate ω) γ ∧
          γ 0 = 0 ∧ ∀ t ≥ (0 : ℝ), c * t - z ≤ (γ t : ℝ)} :=
  exists_linear_drift_infection_ray_of_supercritical
    ((ENNReal.lt_ofReal_iff_toReal_lt (contactCritRate_intLineGraph_lt_top 0).ne).mpr hrate)

end KuczekLiggett

/-! ### Base case and sharpness counterexamples (under standard Lean axioms) -/

section BaseCaseAndSharpness

/-- standard Lean axioms $n = 0$ base case of finite-segment extinction time: on the $1$-vertex
path graph
`SimpleGraph.pathGraph 1`, expected extinction time equals $1$ for every infection rate $\lambda$,
matching the lower bound $e^{c \cdot 0} = 1$. -/
theorem contactExpectedExtinctionTime_pathGraph_one (rate : ℝ) :
    contactExpectedExtinctionTime (pathGraph 1) rate = 1 :=
  contactExpectedExtinctionTime_eq_one_of_unique (pathGraph 1) rate

/-- Sharpness (under standard Lean axioms) of supercriticality for
`kuczekLiggett_supercritical_intLine`: whenever
$\lambda < 1/2$, both the Kuczek renewal existence and exponential finite-segment extinction-time
growth fail simultaneously. -/
theorem not_kuczekLiggett_of_lt_half {rate : ℝ} (hrate : rate < 1 / 2) :
    (¬ ∃ (σ : ℕ → ContactGraphicalSample ℤ → ℝ) (r : ℕ → ContactGraphicalSample ℤ → ℤ)
      (M : ℕ → ContactGraphicalSample ℤ → ℕ) (ν : Measure (ℝ × ℤ × ℕ))
      (tailPrefactor tailRate edgeSpeed : ℝ),
      IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed) ∧
    (¬ ∃ c_seg > 0, ∀ n : ℕ,
      Real.exp (c_seg * (n : ℝ)) ≤ contactExpectedExtinctionTime (pathGraph (n + 1)) rate) :=
  ⟨fun ⟨σ, r, M, ν, C, c, α, hK⟩ ↦ not_isKuczekRenewal_of_lt_half hrate σ r M ν C c α hK,
   not_exists_exp_le_contactExpectedExtinctionTime_pathGraph_of_lt_half hrate⟩

end BaseCaseAndSharpness

end ProbabilityTheory
