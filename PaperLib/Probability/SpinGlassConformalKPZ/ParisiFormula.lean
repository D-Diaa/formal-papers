module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiFunctional

import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedCavity

/-!
# Sherrington–Kirkpatrick Quenched Free Energy and the Talagrand–Panchenko Parisi Formula

Finite-volume Sherrington–Kirkpatrick (SK) spin glass on `Fin N → Bool`, discrete Parisi
variational functional `ProbabilityTheory.parisiDiscreteFunctional` and infimum
`ProbabilityTheory.parisiInf`, base cases under standard Lean axioms and sharpness counterexamples
(strict
low-temperature RSB at `β = 100, h = 0` and endpoint admissibility sharpness), and the canonical
Talagrand–Panchenko Parisi formula theorem with its corollaries.

## Main declarations

- SK model: `skCouplingMeasure`, `skHamiltonian`, `skPartition`, `skQuenchedFreeEnergy`,
  `skPartition_pos`, `integrable_log_skPartition`, `ProbabilityTheory.integral_skHamiltonian`,
  `covariance_skHamiltonian`.
- Parisi functional: `parisiStep`, `parisiCascade`, `parisiDiscreteFunctional`,
  `IsParisiStepParam`, `parisiFunctionalValueSet`, `parisiInf`, `exists_isParisiStepParam`,
  `exists_not_isParisiStepParam`, `parisiCascade_nonneg_and_lipschitz`,
  `nonempty_parisiFunctionalValueSet`, `bddBelow_parisiFunctionalValueSet`,
  `parisiDiscreteFunctional_rs`, `parisiInf_le_skReplicaSymmetricPressure`, `parisiInf_le_annealed`.
- Base cases (under standard Lean axioms) & sharpness: `skQuenchedFreeEnergy_zero_temp`,
  `parisiInf_zero_temp`,
  `tendsto_skQuenchedFreeEnergy_zero_temp`, `skQuenchedFreeEnergy_one`,
  `skQuenchedFreeEnergy_le_annealed`, `skReplicaSymmetricPressure_zero_field_ge`,
  `parisiDiscreteFunctional_one_step_lt_rs_low_temp`,
  `parisiInf_lt_skReplicaSymmetricPressure_low_temp`,
  `parisiInf_lt_sInf_skReplicaSymmetricPressure_low_temp`,
  `exists_nonAdmissible_parisiDiscreteFunctional_lt_parisiInf`.
- Theorem & corollaries: `talagrand_panchenko_parisi_formula`,
  `exists_limit_skQuenchedFreeEnergy`, `tendsto_skQuenchedFreeEnergy_le_parisiDiscreteFunctional`,
  `tendsto_skQuenchedFreeEnergy_le_skReplicaSymmetricPressure`,
  `skQuenchedFreeEnergy_eventually_lt_sInf_rs_low_temp`,
  `exists_isParisiStepParam_eventually_abs_sub_lt`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Canonical Talagrand–Panchenko Parisi formula and corollaries -/

section TalagrandPanchenko

/-- **Talagrand–Panchenko Parisi formula** (Guerra 2003, Talagrand 2006, Panchenko 2013):
for every inverse temperature `β : ℝ` and external magnetic field `h : ℝ`, the finite-volume
quenched free energy `skQuenchedFreeEnergy N β h` of the Sherrington–Kirkpatrick spin glass
converges as `N → ∞` to `parisiInf β h`. -/
theorem talagrand_panchenko_parisi_formula (β h : ℝ) :
    Tendsto (fun N : ℕ ↦ skQuenchedFreeEnergy N β h) atTop (𝓝 (parisiInf β h)) :=
  talagrand_panchenko_parisi_formula_aux β h

/-- Existence of the thermodynamic limit of the Sherrington–Kirkpatrick quenched free energy
for all real parameters `β, h`. -/
theorem exists_limit_skQuenchedFreeEnergy (β h : ℝ) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ skQuenchedFreeEnergy N β h) atTop (𝓝 L) :=
  ⟨parisiInf β h, talagrand_panchenko_parisi_formula β h⟩

/-- Variational upper bound on the thermodynamic limit of the SK quenched free energy against
every admissible discrete Parisi step parameter `(m, q)`. -/
theorem tendsto_skQuenchedFreeEnergy_le_parisiDiscreteFunctional
    {β h L : ℝ} {k : ℕ} {m : Fin k → ℝ} {q : Fin (k + 1) → ℝ}
    (hL : Tendsto (fun N : ℕ ↦ skQuenchedFreeEnergy N β h) atTop (𝓝 L))
    (hmq : IsParisiStepParam m q) : L ≤ parisiDiscreteFunctional β h k m q :=
  (tendsto_nhds_unique hL (talagrand_panchenko_parisi_formula β h)) ▸
    parisiInf_le_parisiDiscreteFunctional β h hmq

/-- Replica-symmetric variational upper bound on the thermodynamic limit of the SK quenched free
energy at every overlap `q ∈ Set.Icc 0 1`. -/
theorem tendsto_skQuenchedFreeEnergy_le_skReplicaSymmetricPressure
    {β h L q : ℝ} (hL : Tendsto (fun N : ℕ ↦ skQuenchedFreeEnergy N β h) atTop (𝓝 L))
    (hq : q ∈ Set.Icc 0 1) : L ≤ skReplicaSymmetricPressure β h q :=
  (tendsto_nhds_unique hL (talagrand_panchenko_parisi_formula β h)) ▸
    parisiInf_le_skReplicaSymmetricPressure β h hq

/-- Eventual strict violation of the replica-symmetric infimum at low temperature (`β = 100`,
`h = 0`): for all sufficiently large `N`, `skQuenchedFreeEnergy N 100 0` lies strictly below
`sInf (skReplicaSymmetricPressure 100 0 '' Set.Icc 0 1)`. -/
theorem skQuenchedFreeEnergy_eventually_lt_sInf_rs_low_temp :
    ∀ᶠ N : ℕ in atTop,
      skQuenchedFreeEnergy N 100 0 < sInf (skReplicaSymmetricPressure 100 0 '' Set.Icc 0 1) :=
  (talagrand_panchenko_parisi_formula 100 0).eventually
    (gt_mem_nhds parisiInf_lt_sInf_skReplicaSymmetricPressure_low_temp)

/-- Quantitative $\varepsilon$-tightness by finite-step Parisi parameters: for every `β, h : ℝ`
and `0 < ε`, there exists an admissible `k`-step Parisi trial `(m, q)` satisfying
`parisiDiscreteFunctional β h k m q < parisiInf β h + ε` and
`|skQuenchedFreeEnergy N β h - parisiDiscreteFunctional β h k m q| < ε` for all sufficiently
large `N`. -/
theorem exists_isParisiStepParam_eventually_abs_sub_lt (β h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ),
      IsParisiStepParam m q ∧
      parisiDiscreteFunctional β h k m q < parisiInf β h + ε ∧
      ∀ᶠ N : ℕ in atTop,
        |skQuenchedFreeEnergy N β h - parisiDiscreteFunctional β h k m q| < ε := by
  obtain ⟨v, ⟨k, m, q, hmq, rfl⟩, hvlt⟩ := exists_lt_of_csInf_lt
    (nonempty_parisiFunctionalValueSet β h) (lt_add_of_pos_right (parisiInf β h) (half_pos hε))
  obtain ⟨N₀, hN₀⟩ :=
    Metric.tendsto_atTop.mp (talagrand_panchenko_parisi_formula β h) (ε / 2) (half_pos hε)
  refine ⟨k, m, q, hmq, by linarith, Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩⟩
  have hdist : |skQuenchedFreeEnergy N β h - parisiInf β h| < ε / 2 := by
    simpa [Real.dist_eq] using hN₀ N hN
  have hgap : |parisiInf β h - parisiDiscreteFunctional β h k m q| < ε / 2 := by
    have hvge := parisiInf_le_parisiDiscreteFunctional β h hmq
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvge)]; linarith
  linarith [abs_sub_le (skQuenchedFreeEnergy N β h) (parisiInf β h)
    (parisiDiscreteFunctional β h k m q)]

end TalagrandPanchenko

end ProbabilityTheory
