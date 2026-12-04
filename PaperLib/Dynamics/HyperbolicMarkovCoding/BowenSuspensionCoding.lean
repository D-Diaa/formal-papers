/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.BowenPotential.Pressure
public import PaperLib.Dynamics.HyperbolicMarkovCoding.BowenCodingBridge
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowMarkovPartition
import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowVariationalProof
import PaperLib.Dynamics.HyperbolicMarkovCoding.MeasureLifting

/-!
# Bowen's Markov Suspension Coding, Flow Equilibrium States, and Quantitative EKP Bounds

Continuous-time thermodynamic formalism from any Bowen Markov suspension coding
(`PaperLib.Dynamics.IsBowenMarkovCoding`) via the Ruelle–Perron–Frobenius theorem
(`ruelle_perronFrobenius_gibbs_of_isPrimitive`), together with Bowen's Markov suspension coding and
variational pressure theorems for hyperbolic flow basic sets and their standard equilibrium-state,
measure-of-maximal-entropy (MME), and quantitative entropy-Kullback–Pinsker (EKP) corollaries under
standard Lean axioms.

## Main declarations
- Flow thermodynamic formalism from `IsBowenMarkovCoding`:
  - `PaperLib.Dynamics.IsBowenMarkovCoding.bddAbove_freeEnergySet`
  - `PaperLib.Dynamics.IsBowenMarkovCoding.measureFreeEnergy_le_flowMeasureVarPressure`
  - `PaperLib.Dynamics.IsBowenMarkovCoding.bowenPressureEquation`
  - `PaperLib.Dynamics.IsBowenMarkovCoding.existsUnique_flow_equilibrium`
  - `PaperLib.Dynamics.IsBowenMarkovCoding.exists_flow_ekp_bound`
- Hyperbolic flow basic-set coding and variational theorems (Bowen 1973; Bowen–Ruelle 1975;
  Franco 1977):
  - `Dynamics.bowen_markovSuspensionCoding_of_isHyperbolicFlowBasicSet`
  - `Dynamics.bowen_ruelle_flowTopologicalPressure_eq_flowMeasureVarPressure`
- Hyperbolic basic-set and Axiom A flow corollaries:
  - `Dynamics.measureFreeEnergy_le_flowTopologicalPressure_of_isHyperbolicFlowBasicSet`
  - `Dynamics.existsUnique_flow_equilibrium_of_isHyperbolicFlowBasicSet`
  - `Dynamics.exists_flow_ekp_bound_of_isHyperbolicFlowBasicSet`
  - `Dynamics.existsUnique_mme_of_isHyperbolicFlowBasicSet`
  - `Dynamics.exists_mme_ekp_bound_of_isHyperbolicFlowBasicSet`
  - `Dynamics.existsUnique_flow_equilibrium_of_isAxiomAFlowBasicSet`
  - `Dynamics.existsUnique_mme_of_isAxiomAFlowBasicSet`
  - `Dynamics.exists_flow_ekp_bound_of_isAxiomAFlowBasicSet`
-/

public section

open Bundle Dynamics Filter Manifold MeasureTheory PaperLib.Dynamics Set
open scoped ContDiff ENNReal Manifold Topology

namespace PaperLib.Dynamics

/-! ### Flow Thermodynamic Formalism from Any Bowen Markov Suspension Coding -/

section FlowThermodynamicsFromCoding

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : ℝ → M → M} {Λ : Set M} {T : ι → ι → Prop}
  {roof : TwoSidedMarkovSpace T → ℝ} {τMin τMax ρ₀ Cπ Lf : ℝ} {K : ℕ}
  {proj : TwoSidedMarkovSpace T × ℝ → M}

omit [BorelSpace M] in
private lemma IsBowenMarkovCoding.nonempty_alphabet
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj) : Nonempty ι :=
  ⟨h.nonempty.some.1 0⟩

private lemma IsBowenMarkovCoding.isTwoSidedHolder_roofPotential_sub_mul
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hΛ : MeasurableSet Λ) {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) (P : ℝ) :
    IsTwoSidedHolder (ρ₀ ^ α) (fun w ↦ roofPotential roof proj ϕ w - P * roof w) := by
  have hrate_le : ρ₀ ≤ ρ₀ ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge h.ρ₀_pos h.ρ₀_lt_one.le hϕ.2.1
  exact (h.isTwoSidedHolder_roofPotential hΛ hϕ).sub
    ((h.isTwoSidedHolder_roof.mono hrate_le).smul P)

private lemma IsBowenMarkovCoding.pushforwardFlowMeasure_mem
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hΛ : MeasurableSet Λ) {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ)
    {νHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure νHat]
    (hinv : MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat) :
    pushforwardFlowMeasure roof proj νHat ∈ flowInvariantProbMeasures g Λ ϕ := by
  have := h.isProbabilityMeasure_pushforwardFlowMeasure νHat
  exact ⟨this, h.measurePreserving_pushforward hinv,
    h.pushforwardFlowMeasure_compl_eq_zero hΛ νHat,
    integrable_of_isMetricHolderOn hΛ hϕ (h.pushforwardFlowMeasure_compl_eq_zero hΛ νHat)⟩

private lemma IsBowenMarkovCoding.centered_potential_setup
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hΛ : MeasurableSet Λ) {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) :
    Nonempty ι ∧ 0 < ρ₀ ^ α ∧ ρ₀ ^ α < 1 ∧
      IsTwoSidedHolder (ρ₀ ^ α)
        (fun w ↦ roofPotential roof proj ϕ w - flowMeasureVarPressure g Λ ϕ * roof w) :=
  ⟨h.nonempty_alphabet, Real.rpow_pos_of_pos h.ρ₀_pos α,
    Real.rpow_lt_one h.ρ₀_pos.le h.ρ₀_lt_one hϕ.1,
    h.isTwoSidedHolder_roofPotential_sub_mul hΛ hϕ (flowMeasureVarPressure g Λ ϕ)⟩

/-- Boundedness above of the time-`1` flow free energies over `flowInvariantProbMeasures g Λ ϕ`
under any Bowen Markov suspension coding `IsBowenMarkovCoding`. -/
theorem IsBowenMarkovCoding.bddAbove_freeEnergySet
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hΛ : MeasurableSet Λ) {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) :
    BddAbove ((measureFreeEnergy (g 1) ϕ) '' flowInvariantProbMeasures g Λ ϕ) := by
  obtain ⟨hι, hrα0, hrα1, hψ_hol⟩ := h.centered_potential_setup hΛ hϕ
  let Pstar := flowMeasureVarPressure g Λ ϕ
  let ψHat : TwoSidedMarkovSpace T → ℝ := fun w ↦ roofPotential roof proj ϕ w - Pstar * roof w
  let Psym := sftTopologicalPressure T (sinaiOneSided h.isPrimitive.isIrreducible ψHat)
  refine ⟨Pstar + max 0 (Psym / τMin), ?_⟩
  rintro _ ⟨μ, ⟨hprob, hinv, hsupp, _⟩, rfl⟩
  obtain ⟨μHat, hprobHat, hinvHat, rfl⟩ := h.exists_lift_measure hinv hsupp
  have hlo := (h.integral_roof_bounds μHat).1
  have hr_pos := h.integral_roof_pos μHat
  have hbr := h.bowenAbramov_freeEnergy_bridge hΛ hϕ Pstar hinvHat
    (kolmogorovSinaiEntropy_twoSidedMarkovShift_lt_top hinvHat)
  have hle_psym : (∫ w, roof w ∂μHat) *
      (measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj μHat) - Pstar) ≤ Psym :=
    hbr ▸ measureFreeEnergy_twoSided_le_sftTopologicalPressure h.isPrimitive hrα0 hrα1 hψ_hol
      hinvHat
  rw [mul_comm] at hle_psym
  have hdiv_le : measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj μHat) - Pstar ≤
      Psym / ∫ w, roof w ∂μHat := (le_div_iff₀ hr_pos).mpr hle_psym
  rcases le_or_gt Psym 0 with hP_np | hP_pos
  · have : Psym / ∫ w, roof w ∂μHat ≤ 0 := div_nonpos_of_nonpos_of_nonneg hP_np hr_pos.le
    linarith [le_max_left (0 : ℝ) (Psym / τMin)]
  · have : Psym / ∫ w, roof w ∂μHat ≤ Psym / τMin :=
      div_le_div_of_nonneg_left hP_pos.le h.τMin_pos hlo
    linarith [le_max_right (0 : ℝ) (Psym / τMin)]

/-- **Continuous-Time Flow Variational Upper Bound**: under `IsBowenMarkovCoding`, every
`μ ∈ flowInvariantProbMeasures g Λ ϕ` satisfies
`measureFreeEnergy (g 1) ϕ μ ≤ flowMeasureVarPressure g Λ ϕ`. -/
theorem IsBowenMarkovCoding.measureFreeEnergy_le_flowMeasureVarPressure
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hΛ : MeasurableSet Λ) {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ)
    {μ : Measure M} (hμ : μ ∈ flowInvariantProbMeasures g Λ ϕ) :
    measureFreeEnergy (g 1) ϕ μ ≤ flowMeasureVarPressure g Λ ϕ :=
  le_flowMeasureVarPressure_of_bddAbove (h.bddAbove_freeEnergySet hΛ hϕ) hμ

/-- **Bowen's Pressure Equation**: for `P* = flowMeasureVarPressure g Λ ϕ`, the symbolic
topological pressure of the Sinai one-sided reduction of `roofPotential roof proj ϕ - P* * roof`
vanishes. -/
theorem IsBowenMarkovCoding.bowenPressureEquation
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hΛ : MeasurableSet Λ) {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) :
    sftTopologicalPressure T (sinaiOneSided h.isPrimitive.isIrreducible
      (fun w ↦ roofPotential roof proj ϕ w - flowMeasureVarPressure g Λ ϕ * roof w)) = 0 := by
  obtain ⟨hι, hrα0, hrα1, hψ_hol⟩ := h.centered_potential_setup hΛ hϕ
  let Pstar := flowMeasureVarPressure g Λ ϕ
  let ψHat : TwoSidedMarkovSpace T → ℝ := fun w ↦ roofPotential roof proj ϕ w - Pstar * roof w
  obtain ⟨νHatEq, ⟨hprobEq, hinvEq, hfeEq⟩, _⟩ :=
    existsUnique_twoSided_equilibrium h.isPrimitive hrα0 hrα1 hψ_hol
  let Psym := sftTopologicalPressure T (sinaiOneSided h.isPrimitive.isIrreducible ψHat)
  have hEq_mem := h.pushforwardFlowMeasure_mem hΛ hϕ hinvEq
  have hEq_br := h.bowenAbramov_freeEnergy_bridge hΛ hϕ Pstar hinvEq
    (kolmogorovSinaiEntropy_twoSidedMarkovShift_lt_top hinvEq)
  have hr_eq_pos := h.integral_roof_pos νHatEq
  have hPsym_nonpos : Psym ≤ 0 := by
    have h1 : Psym = (∫ w, roof w ∂νHatEq) *
        (measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj νHatEq) - Pstar) :=
      hfeEq.symm.trans hEq_br.symm
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos hr_eq_pos.le
      (sub_nonpos.mpr (h.measureFreeEnergy_le_flowMeasureVarPressure hΛ hϕ hEq_mem))
  have hPsym_nonneg : 0 ≤ Psym := by
    by_contra hlt'
    have hlt : Psym < 0 := not_le.mp hlt'
    have hgap_pos : 0 < (-Psym) / τMax := div_pos (neg_pos.mpr hlt) h.τMax_pos
    have hle_strict : Pstar ≤ Pstar - (-Psym) / τMax := by
      refine csSup_le (s := (measureFreeEnergy (g 1) ϕ) '' flowInvariantProbMeasures g Λ ϕ)
        ⟨_, ⟨_, hEq_mem, rfl⟩⟩ ?_
      rintro _ ⟨μ, ⟨_, hinv, hsupp, _⟩, rfl⟩
      obtain ⟨μHat, hprobHat, hinvHat, rfl⟩ := h.exists_lift_measure hinv hsupp
      have hr_m_pos := h.integral_roof_pos μHat
      have hbr_m := h.bowenAbramov_freeEnergy_bridge hΛ hϕ Pstar hinvHat
        (kolmogorovSinaiEntropy_twoSidedMarkovShift_lt_top hinvHat)
      have hle_m : (∫ w, roof w ∂μHat) *
          (measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj μHat) - Pstar) ≤ Psym :=
        hbr_m ▸ measureFreeEnergy_twoSided_le_sftTopologicalPressure h.isPrimitive hrα0 hrα1 hψ_hol
          hinvHat
      have h2 : (-Psym) / τMax ≤ (-Psym) / ∫ w, roof w ∂μHat :=
        div_le_div_of_nonneg_left (neg_pos.mpr hlt).le hr_m_pos (h.integral_roof_bounds μHat).2
      have h3 : (-Psym) / ∫ w, roof w ∂μHat ≤
          Pstar - measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj μHat) := by
        rw [div_le_iff₀ hr_m_pos, mul_comm]; linarith
      linarith
    linarith
  exact le_antisymm hPsym_nonpos hPsym_nonneg

/-- **Existence and Uniqueness of the Continuous-Time Flow Equilibrium State**: under
`IsBowenMarkovCoding`, every `ϕ` satisfying `IsMetricHolderOn α Λ ϕ` admits a unique equilibrium
state `μEq ∈ flowInvariantProbMeasures g Λ ϕ` attaining `flowMeasureVarPressure g Λ ϕ`. -/
theorem IsBowenMarkovCoding.existsUnique_flow_equilibrium
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hΛ : MeasurableSet Λ) {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) :
    ∃! μEq : Measure M,
      μEq ∈ flowInvariantProbMeasures g Λ ϕ ∧
        measureFreeEnergy (g 1) ϕ μEq = flowMeasureVarPressure g Λ ϕ := by
  obtain ⟨hι, hrα0, hrα1, hψ_hol⟩ := h.centered_potential_setup hΛ hϕ
  let Pstar := flowMeasureVarPressure g Λ ϕ
  let ψHat : TwoSidedMarkovSpace T → ℝ := fun w ↦ roofPotential roof proj ϕ w - Pstar * roof w
  obtain ⟨νHatEq, ⟨hprobEq, hinvEq, hfeEq⟩, huniqEq⟩ :=
    existsUnique_twoSided_equilibrium h.isPrimitive hrα0 hrα1 hψ_hol
  have hPsym0 : sftTopologicalPressure T (sinaiOneSided h.isPrimitive.isIrreducible ψHat) = 0 :=
    h.bowenPressureEquation hΛ hϕ
  rw [hPsym0] at hfeEq
  let μEq := pushforwardFlowMeasure roof proj νHatEq
  have hμEq_mem := h.pushforwardFlowMeasure_mem hΛ hϕ hinvEq
  have hμEq_br := h.bowenAbramov_freeEnergy_bridge hΛ hϕ Pstar hinvEq
    (kolmogorovSinaiEntropy_twoSidedMarkovShift_lt_top hinvEq)
  have hμEq_fe : measureFreeEnergy (g 1) ϕ μEq = Pstar := by
    have h0 : (∫ w, roof w ∂νHatEq) * (measureFreeEnergy (g 1) ϕ μEq - Pstar) = 0 :=
      hμEq_br.trans hfeEq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (h.integral_roof_pos νHatEq).ne')
  refine ⟨μEq, ⟨hμEq_mem, hμEq_fe⟩, fun μ ⟨⟨hprob, hinv, hsupp, _⟩, hfe_eq⟩ ↦ ?_⟩
  obtain ⟨μHat, hprobHat, hinvHat, rfl⟩ := h.exists_lift_measure hinv hsupp
  have hbr := h.bowenAbramov_freeEnergy_bridge hΛ hϕ Pstar hinvHat
    (kolmogorovSinaiEntropy_twoSidedMarkovShift_lt_top hinvHat)
  rw [hfe_eq, sub_self, mul_zero, ← hPsym0] at hbr
  rw [huniqEq μHat ⟨hprobHat, hinvHat, hbr.symm⟩]

/-- **Continuous-Time Quantitative Flow EKP Inequality**: around an equilibrium state `μEq` of
`ϕ ∈ C^α(Λ)` and for every `β > 0`, there exists `Cekp > 0` such that
`|∫ F dμ - ∫ F dμEq| ≤ Cekp * √(P* - h_μ(g^1) - ∫ ϕ dμ) * ‖F‖_{C^β(Λ)}` for all
`F ∈ C^β(Λ)` and all flow-invariant probability measures `μ` supported on `Λ`. -/
theorem IsBowenMarkovCoding.exists_flow_ekp_bound
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hΛ : MeasurableSet Λ) {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ)
    {μEq : Measure M} (hμEq_mem : μEq ∈ flowInvariantProbMeasures g Λ ϕ)
    (hμEq_fe : measureFreeEnergy (g 1) ϕ μEq = flowMeasureVarPressure g Λ ϕ)
    {β : ℝ} (hβ0 : 0 < β) :
    ∃ Cekp : ℝ, 0 < Cekp ∧
      ∀ (F : M → ℝ), IsMetricHolderOn β Λ F →
        ∀ (μ : Measure M), IsProbabilityMeasure μ → (∀ t : ℝ, MeasurePreserving (g t) μ μ) →
          μ Λᶜ = 0 →
            |∫ x, F x ∂μ - ∫ x, F x ∂μEq| ≤
              Cekp * Real.sqrt (flowMeasureVarPressure g Λ ϕ -
                measureFreeEnergy (g 1) ϕ μ) * metricHolderNormOn β Λ F := by
  obtain ⟨hι, hrα0, hrα1, hψ_hol₀⟩ := h.centered_potential_setup hΛ hϕ
  let Pstar := flowMeasureVarPressure g Λ ϕ
  let ψHat : TwoSidedMarkovSpace T → ℝ := fun w ↦ roofPotential roof proj ϕ w - Pstar * roof w
  have hrβ0 : 0 < ρ₀ ^ β := Real.rpow_pos_of_pos h.ρ₀_pos β
  have hrβ1 : ρ₀ ^ β < 1 := Real.rpow_lt_one h.ρ₀_pos.le h.ρ₀_lt_one hβ0
  let ρmax := max (ρ₀ ^ α) (ρ₀ ^ β)
  have hρmax0 : 0 < ρmax := lt_of_lt_of_le hrα0 (le_max_left _ _)
  have hρmax1 : ρmax < 1 := max_lt hrα1 hrβ1
  have hψ_hol : IsTwoSidedHolder ρmax ψHat := hψ_hol₀.mono (le_max_left _ _)
  have hPsym0 : sftTopologicalPressure T (sinaiOneSided h.isPrimitive.isIrreducible ψHat) = 0 :=
    h.bowenPressureEquation hΛ hϕ
  have hprobEq : IsProbabilityMeasure μEq := hμEq_mem.1
  obtain ⟨νHatEq, hprobHatEq, hinvHatEq, hμEq_push⟩ :=
    h.exists_lift_measure hμEq_mem.2.1 hμEq_mem.2.2.1
  have : IsProbabilityMeasure (pushforwardFlowMeasure roof proj νHatEq) :=
    h.isProbabilityMeasure_pushforwardFlowMeasure νHatEq
  have hνHatEq_fe : measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat νHatEq =
      sftTopologicalPressure T (sinaiOneSided h.isPrimitive.isIrreducible ψHat) := by
    rw [hPsym0, ← h.bowenAbramov_freeEnergy_bridge hΛ hϕ Pstar hinvHatEq
        (kolmogorovSinaiEntropy_twoSidedMarkovShift_lt_top hinvHatEq),
      hμEq_push, hμEq_fe, sub_self, mul_zero]
  obtain ⟨Csym, hCsym, hekp_sym⟩ :=
    exists_twoSided_ekp_bound h.isPrimitive hρmax0 hρmax1 hψ_hol hinvHatEq hνHatEq_fe
  let Kroof := τMax + twoSidedHolderSeminorm ρ₀ roof + τMax * (Lf * Cπ) ^ β
  have hKroof_pos : 0 < Kroof := by
    have h1 : 0 < τMax := h.τMax_pos
    have h2 : 0 ≤ twoSidedHolderSeminorm ρ₀ roof := twoSidedHolderSeminorm_nonneg h.ρ₀_pos roof
    have h3 : 0 < τMax * (Lf * Cπ) ^ β :=
      mul_pos h.τMax_pos (Real.rpow_pos_of_pos (mul_pos h.Lf_pos h.Cπ_pos) β)
    dsimp only [Kroof]; linarith
  let Cekp := (1 / τMin) * Csym * Real.sqrt τMax * (2 * Kroof)
  have hCekp_pos : 0 < Cekp := by
    have := h.τMin_pos; have := Real.sqrt_pos.mpr h.τMax_pos; dsimp only [Cekp]; positivity
  refine ⟨Cekp, hCekp_pos, fun F hF μ hprobμ hinvμ hsuppμ ↦ ?_⟩
  obtain ⟨μHat, hprobHatμ, hinvHatμ, rfl⟩ := h.exists_lift_measure hinvμ hsuppμ
  let c₀ : ℝ := ∫ y, F y ∂(pushforwardFlowMeasure roof proj νHatEq)
  let F₀ : M → ℝ := fun x ↦ F x - c₀
  have hF₀_hol : IsMetricHolderOn β Λ F₀ := hF.sub_const c₀
  have hc₀_le : |c₀| ≤ metricHolderNormOn β Λ F := by
    have hsup := abs_integral_le_metricSupNormOn hF
      (h.pushforwardFlowMeasure_compl_eq_zero hΛ νHatEq)
    rw [metricHolderNormOn_def]
    exact hsup.trans (le_add_of_nonneg_right (metricHolderSeminormOn_nonneg β Λ F))
  have hF₀_norm : metricHolderNormOn β Λ F₀ ≤ 2 * metricHolderNormOn β Λ F := by
    linarith [metricHolderNormOn_sub_const_le hF c₀]
  have hrf_F₀ : IsTwoSidedHolder (ρ₀ ^ β) (roofPotential roof proj F₀) :=
    h.isTwoSidedHolder_roofPotential hΛ hF₀_hol
  have hrf_F₀_max : IsTwoSidedHolder ρmax (roofPotential roof proj F₀) :=
    hrf_F₀.mono (le_max_right _ _)
  have hnorm_total : twoSidedHolderNorm ρmax (roofPotential roof proj F₀) ≤
      (2 * Kroof) * metricHolderNormOn β Λ F := by
    calc twoSidedHolderNorm ρmax (roofPotential roof proj F₀)
        ≤ twoSidedHolderNorm (ρ₀ ^ β) (roofPotential roof proj F₀) :=
          twoSidedHolderNorm_anti (le_max_right _ _) hrf_F₀
      _ ≤ Kroof * metricHolderNormOn β Λ F₀ := h.twoSidedHolderNorm_roofPotential_le hΛ hF₀_hol
      _ ≤ Kroof * (2 * metricHolderNormOn β Λ F) := mul_le_mul_of_nonneg_left hF₀_norm hKroof_pos.le
      _ = (2 * Kroof) * metricHolderNormOn β Λ F := by ring
  have hbr_m := h.bowenAbramov_freeEnergy_bridge hΛ hϕ Pstar hinvHatμ
    (kolmogorovSinaiEntropy_twoSidedMarkovShift_lt_top hinvHatμ)
  have hδ_sym : sftTopologicalPressure T (sinaiOneSided h.isPrimitive.isIrreducible ψHat) -
      measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat μHat =
      (∫ w, roof w ∂μHat) *
        (Pstar - measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj μHat)) := by
    rw [hPsym0, ← hbr_m]; ring
  have hsqrt_le : Real.sqrt
      (sftTopologicalPressure T (sinaiOneSided h.isPrimitive.isIrreducible ψHat) -
        measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat μHat) ≤
      Real.sqrt τMax *
        Real.sqrt (Pstar - measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj μHat)) := by
    rw [hδ_sym, Real.sqrt_mul (h.integral_roof_pos μHat).le]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (h.integral_roof_bounds μHat).2) (Real.sqrt_nonneg _)
  have hsym_est := hekp_sym (roofPotential roof proj F₀) hrf_F₀_max μHat hprobHatμ hinvHatμ
  rw [← hμEq_push]
  calc |∫ x, F x ∂(pushforwardFlowMeasure roof proj μHat) -
          ∫ x, F x ∂(pushforwardFlowMeasure roof proj νHatEq)|
      ≤ (1 / τMin) *
          |∫ w, roofPotential roof proj F₀ w ∂μHat - ∫ w, roofPotential roof proj F₀ w ∂νHatEq| :=
        h.abs_integral_sub_pushforward_le hΛ hF μHat νHatEq
    _ ≤ (1 / τMin) * (Csym * twoSidedHolderNorm ρmax (roofPotential roof proj F₀) *
          Real.sqrt (sftTopologicalPressure T (sinaiOneSided h.isPrimitive.isIrreducible ψHat) -
            measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat μHat)) :=
        mul_le_mul_of_nonneg_left hsym_est (by positivity [h.τMin_pos])
    _ ≤ (1 / τMin) * (Csym * ((2 * Kroof) * metricHolderNormOn β Λ F) *
          (Real.sqrt τMax * Real.sqrt (Pstar -
            measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj μHat)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity [h.τMin_pos])
        refine mul_le_mul (mul_le_mul_of_nonneg_left hnorm_total hCsym.le) hsqrt_le
          (Real.sqrt_nonneg _) ?_
        have := metricHolderNormOn_nonneg β Λ F; positivity
    _ = Cekp * Real.sqrt (Pstar -
          measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj μHat)) *
          metricHolderNormOn β Λ F := by dsimp only [Cekp]; ring

end FlowThermodynamicsFromCoding

end PaperLib.Dynamics

namespace Dynamics

/-! ### Bowen's Markov Suspension Coding and Variational Principle Theorems -/

section BowenBasicSetTheorems

/-- **Bowen's Markov Suspension Coding Theorem for Hyperbolic Flow Basic Sets**
(Bowen 1973, *Amer. J. Math.* 95, 429–460, Theorems 2.5 & 7.3; Bowen–Ruelle 1975,
*Invent. Math.* 29, 181–202, Section 2): every hyperbolic basic set $\Lambda$ of a $C^r$ flow
($r \ge 1$) on a smooth finite-dimensional Riemannian manifold $(M, g_{\mathrm{riem}})$ whose
ambient metric is the induced Riemannian distance admits a finite-alphabet Bowen Markov suspension
coding over a primitive two-sided topological Markov shift with Hölder roof function. -/
theorem bowen_markovSuspensionCoding_of_isHyperbolicFlowBasicSet.{u, v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] {r : ℕ∞ω}
    {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
    {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
    (hgRiem : gRiem.InducesRiemannianDistance)
    {Λ : Set M} (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ) :
    ∃ (m : ℕ) (T : Fin m → Fin m → Prop) (roof : TwoSidedMarkovSpace T → ℝ)
      (τMin τMax ρ₀ Cπ Lf : ℝ) (K : ℕ) (proj : TwoSidedMarkovSpace T × ℝ → M),
      IsBowenMarkovCoding (fun t x ↦ φ t x) Λ T roof τMin τMax ρ₀ Cπ Lf K proj :=
  bowen_markovSuspensionCoding_proof hgRiem hΛ

/-- **Continuous-Time Variational Principle for Hyperbolic Flow Basic Sets**
(Bowen–Ruelle 1975, *Invent. Math.* 29, 181–202, Theorem 3.3; Franco 1977,
*Amer. J. Math.* 99, 486–514): on any hyperbolic basic set $\Lambda$ of a $C^r$ flow
($r \ge 1$) on a smooth finite-dimensional Riemannian manifold $(M, g_{\mathrm{riem}})$ equipped
with its induced Riemannian distance and Borel $\sigma$-algebra, the Bowen topological pressure of
every Hölder potential $\phi \in C^\alpha(\Lambda)$ equals its measure-theoretic variational
pressure `flowMeasureVarPressure`. -/
theorem bowen_ruelle_flowTopologicalPressure_eq_flowMeasureVarPressure.{u, v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] {r : ℕ∞ω}
    {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
    {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
    (hgRiem : gRiem.InducesRiemannianDistance)
    {Λ : Set M} (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) :
    flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ =
      flowMeasureVarPressure (fun t x ↦ φ t x) Λ ϕ := by
  exact bowen_ruelle_flowTopologicalPressure_eq_flowMeasureVarPressure_proof hgRiem hΛ hϕ

end BowenBasicSetTheorems

/-! ### Standard Corollaries on Hyperbolic and Axiom A Flow Basic Sets -/

section HyperbolicBasicSetCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {r : ℕ∞ω}
  {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M}

omit [FiniteDimensional ℝ E] in
private lemma IsHyperbolicFlowBasicSet.measurableSet
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ) : MeasurableSet Λ := by
  obtain ⟨_, _, _, _, hhyp⟩ := hΛ.1
  exact hhyp.2.1.isClosed.measurableSet

/-- **Hyperbolic Basic-Set Variational Upper Bound**: every `μ ∈ flowInvariantProbMeasures` on a
hyperbolic flow basic set satisfies
`measureFreeEnergy (fun x ↦ φ 1 x) ϕ μ ≤ flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ`. -/
theorem measureFreeEnergy_le_flowTopologicalPressure_of_isHyperbolicFlowBasicSet
    (hgRiem : gRiem.InducesRiemannianDistance)
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ)
    {μ : Measure M} (hμ : μ ∈ flowInvariantProbMeasures (fun t x ↦ φ t x) Λ ϕ) :
    measureFreeEnergy (fun x ↦ φ 1 x) ϕ μ ≤
      flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ := by
  obtain ⟨m, T, roof, τMin, τMax, ρ₀, Cπ, Lf, K, proj, hC⟩ :=
    bowen_markovSuspensionCoding_of_isHyperbolicFlowBasicSet hgRiem hΛ
  rw [bowen_ruelle_flowTopologicalPressure_eq_flowMeasureVarPressure hgRiem hΛ hϕ]
  exact hC.measureFreeEnergy_le_flowMeasureVarPressure hΛ.measurableSet hϕ hμ

/-- **Bowen–Ruelle Existence and Uniqueness of the Equilibrium State on a Hyperbolic Flow Basic
Set**: every Hölder potential `ϕ` on a hyperbolic basic set `Λ` admits a unique equilibrium state
attaining `flowTopologicalPressure`. -/
theorem existsUnique_flow_equilibrium_of_isHyperbolicFlowBasicSet
    (hgRiem : gRiem.InducesRiemannianDistance)
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) :
    ∃! μEq : Measure M,
      μEq ∈ flowInvariantProbMeasures (fun t x ↦ φ t x) Λ ϕ ∧
        measureFreeEnergy (fun x ↦ φ 1 x) ϕ μEq =
          flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ := by
  obtain ⟨m, T, roof, τMin, τMax, ρ₀, Cπ, Lf, K, proj, hC⟩ :=
    bowen_markovSuspensionCoding_of_isHyperbolicFlowBasicSet hgRiem hΛ
  rw [bowen_ruelle_flowTopologicalPressure_eq_flowMeasureVarPressure hgRiem hΛ hϕ]
  exact hC.existsUnique_flow_equilibrium hΛ.measurableSet hϕ

/-- **Hyperbolic Basic-Set Continuous-Time Quantitative EKP Theorem**: around the equilibrium state
`μEq` of `ϕ ∈ C^α(Λ)` and for every `β > 0`, there exists `Cekp > 0` controlling
`|∫ F dμ - ∫ F dμEq|` by `Cekp * √(P_top(φ, Λ, ϕ) - h_μ(φ^1) - ∫ ϕ dμ) * ‖F‖_{C^β(Λ)}`. -/
theorem exists_flow_ekp_bound_of_isHyperbolicFlowBasicSet
    (hgRiem : gRiem.InducesRiemannianDistance)
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ)
    {μEq : Measure M} (hμEq_mem : μEq ∈ flowInvariantProbMeasures (fun t x ↦ φ t x) Λ ϕ)
    (hμEq_fe : measureFreeEnergy (fun x ↦ φ 1 x) ϕ μEq =
      flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ)
    {β : ℝ} (hβ0 : 0 < β) :
    ∃ Cekp : ℝ, 0 < Cekp ∧
      ∀ (F : M → ℝ), IsMetricHolderOn β Λ F →
        ∀ (μ : Measure M), IsProbabilityMeasure μ →
          (∀ t : ℝ, MeasurePreserving (fun x ↦ φ t x) μ μ) → μ Λᶜ = 0 →
            |∫ x, F x ∂μ - ∫ x, F x ∂μEq| ≤
              Cekp * Real.sqrt (flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ -
                measureFreeEnergy (fun x ↦ φ 1 x) ϕ μ) * metricHolderNormOn β Λ F := by
  obtain ⟨m, T, roof, τMin, τMax, ρ₀, Cπ, Lf, K, proj, hC⟩ :=
    bowen_markovSuspensionCoding_of_isHyperbolicFlowBasicSet hgRiem hΛ
  have hP := bowen_ruelle_flowTopologicalPressure_eq_flowMeasureVarPressure hgRiem hΛ hϕ
  rw [hP] at hμEq_fe ⊢
  exact hC.exists_flow_ekp_bound hΛ.measurableSet hϕ hμEq_mem hμEq_fe hβ0

/-- **Existence and Uniqueness of the Measure of Maximal Entropy (MME)** on a hyperbolic flow basic
set `Λ`: there is a unique `φ`-invariant probability measure `μ₀` supported on `Λ` attaining
`(kolmogorovSinaiEntropy (fun x ↦ φ 1 x) μ₀).toReal = flowTopologicalPressure φ Λ 0`. -/
theorem existsUnique_mme_of_isHyperbolicFlowBasicSet
    (hgRiem : gRiem.InducesRiemannianDistance)
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ) :
    ∃! μ₀ : Measure M,
      IsProbabilityMeasure μ₀ ∧ (∀ t : ℝ, MeasurePreserving (fun x ↦ φ t x) μ₀ μ₀) ∧
        μ₀ Λᶜ = 0 ∧
        (MeasureTheory.kolmogorovSinaiEntropy (fun x ↦ φ 1 x) μ₀).toReal =
          flowTopologicalPressure (fun t x ↦ φ t x) Λ 0 := by
  have h0_hol : IsMetricHolderOn 1 Λ (0 : M → ℝ) := isMetricHolderOn_const zero_lt_one le_rfl Λ 0
  obtain ⟨μ₀, ⟨hmem₀, hfe_eq₀⟩, huniq₀⟩ :=
    existsUnique_flow_equilibrium_of_isHyperbolicFlowBasicSet hgRiem hΛ h0_hol
  rw [measureFreeEnergy_zero] at hfe_eq₀
  refine ⟨μ₀, ⟨hmem₀.1, hmem₀.2.1, hmem₀.2.2.1, hfe_eq₀⟩,
    fun μ ⟨hprob, hinv, hsupp, hks⟩ ↦ huniq₀ μ ⟨⟨hprob, hinv, hsupp, integrable_zero _ _ _⟩,
      by rw [measureFreeEnergy_zero, hks]⟩⟩

/-- **Measure of Maximal Entropy (MME) Quantitative EKP Bound**: around the unique measure of
maximal entropy `μ₀` on a hyperbolic flow basic set `Λ` and for every `β > 0`, there exists
`Cekp > 0` controlling `|∫ F dμ - ∫ F dμ₀|` in terms of the entropy deficit
`√(P_top(φ, Λ, 0) - h_μ(φ^1))`. -/
theorem exists_mme_ekp_bound_of_isHyperbolicFlowBasicSet
    (hgRiem : gRiem.InducesRiemannianDistance)
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    {μ₀ : Measure M} [IsProbabilityMeasure μ₀]
    (hμ₀_inv : ∀ t : ℝ, MeasurePreserving (fun x ↦ φ t x) μ₀ μ₀)
    (hμ₀_supp : μ₀ Λᶜ = 0)
    (hμ₀_ent : (MeasureTheory.kolmogorovSinaiEntropy (fun x ↦ φ 1 x) μ₀).toReal =
      flowTopologicalPressure (fun t x ↦ φ t x) Λ 0)
    {β : ℝ} (hβ0 : 0 < β) :
    ∃ Cekp : ℝ, 0 < Cekp ∧
      ∀ (F : M → ℝ), IsMetricHolderOn β Λ F →
        ∀ (μ : Measure M), IsProbabilityMeasure μ →
          (∀ t : ℝ, MeasurePreserving (fun x ↦ φ t x) μ μ) → μ Λᶜ = 0 →
            |∫ x, F x ∂μ - ∫ x, F x ∂μ₀| ≤
              Cekp * Real.sqrt (flowTopologicalPressure (fun t x ↦ φ t x) Λ 0 -
                (MeasureTheory.kolmogorovSinaiEntropy (fun x ↦ φ 1 x) μ).toReal) *
                metricHolderNormOn β Λ F := by
  have h0_hol : IsMetricHolderOn 1 Λ (0 : M → ℝ) := isMetricHolderOn_const zero_lt_one le_rfl Λ 0
  have hμ₀_mem : μ₀ ∈ flowInvariantProbMeasures (fun t x ↦ φ t x) Λ (0 : M → ℝ) :=
    ⟨‹_›, hμ₀_inv, hμ₀_supp, integrable_zero _ _ _⟩
  have hμ₀_fe : measureFreeEnergy (fun x ↦ φ 1 x) (0 : M → ℝ) μ₀ =
      flowTopologicalPressure (fun t x ↦ φ t x) Λ 0 := by
    rw [measureFreeEnergy_zero, hμ₀_ent]
  obtain ⟨Cekp, hCekp, hb⟩ :=
    exists_flow_ekp_bound_of_isHyperbolicFlowBasicSet hgRiem hΛ h0_hol hμ₀_mem hμ₀_fe hβ0
  exact ⟨Cekp, hCekp, fun F hF μ hprob hinv hsupp ↦ by
    simpa [measureFreeEnergy_zero] using hb F hF μ hprob hinv hsupp⟩

/-- **Axiom A Basic-Set Equilibrium State Uniqueness**: specialization of
`existsUnique_flow_equilibrium_of_isHyperbolicFlowBasicSet` to any basic set of a Smale Axiom A
flow. -/
theorem existsUnique_flow_equilibrium_of_isAxiomAFlowBasicSet
    (hgRiem : gRiem.InducesRiemannianDistance)
    (hΛ : IsAxiomAFlowBasicSet φ X gRiem Λ)
    {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) :
    ∃! μEq : Measure M,
      μEq ∈ flowInvariantProbMeasures (fun t x ↦ φ t x) Λ ϕ ∧
        measureFreeEnergy (fun x ↦ φ 1 x) ϕ μEq =
          flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ :=
  existsUnique_flow_equilibrium_of_isHyperbolicFlowBasicSet hgRiem hΛ.isHyperbolicFlowBasicSet hϕ

/-- **Axiom A Basic-Set Measure of Maximal Entropy Uniqueness**: specialization of
`existsUnique_mme_of_isHyperbolicFlowBasicSet` to any basic set of a Smale Axiom A flow. -/
theorem existsUnique_mme_of_isAxiomAFlowBasicSet
    (hgRiem : gRiem.InducesRiemannianDistance)
    (hΛ : IsAxiomAFlowBasicSet φ X gRiem Λ) :
    ∃! μ₀ : Measure M,
      IsProbabilityMeasure μ₀ ∧ (∀ t : ℝ, MeasurePreserving (fun x ↦ φ t x) μ₀ μ₀) ∧
        μ₀ Λᶜ = 0 ∧
        (MeasureTheory.kolmogorovSinaiEntropy (fun x ↦ φ 1 x) μ₀).toReal =
          flowTopologicalPressure (fun t x ↦ φ t x) Λ 0 :=
  existsUnique_mme_of_isHyperbolicFlowBasicSet hgRiem hΛ.isHyperbolicFlowBasicSet

/-- **Axiom A Basic-Set Quantitative EKP Inequality**: specialization of
`exists_flow_ekp_bound_of_isHyperbolicFlowBasicSet` to any basic set of a Smale Axiom A flow. -/
theorem exists_flow_ekp_bound_of_isAxiomAFlowBasicSet
    (hgRiem : gRiem.InducesRiemannianDistance)
    (hΛ : IsAxiomAFlowBasicSet φ X gRiem Λ)
    {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ)
    {μEq : Measure M} (hμEq_mem : μEq ∈ flowInvariantProbMeasures (fun t x ↦ φ t x) Λ ϕ)
    (hμEq_fe : measureFreeEnergy (fun x ↦ φ 1 x) ϕ μEq =
      flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ)
    {β : ℝ} (hβ0 : 0 < β) :
    ∃ Cekp : ℝ, 0 < Cekp ∧
      ∀ (F : M → ℝ), IsMetricHolderOn β Λ F →
        ∀ (μ : Measure M), IsProbabilityMeasure μ →
          (∀ t : ℝ, MeasurePreserving (fun x ↦ φ t x) μ μ) → μ Λᶜ = 0 →
            |∫ x, F x ∂μ - ∫ x, F x ∂μEq| ≤
              Cekp * Real.sqrt (flowTopologicalPressure (fun t x ↦ φ t x) Λ ϕ -
                measureFreeEnergy (fun x ↦ φ 1 x) ϕ μ) * metricHolderNormOn β Λ F :=
  exists_flow_ekp_bound_of_isHyperbolicFlowBasicSet hgRiem hΛ.isHyperbolicFlowBasicSet hϕ
    hμEq_mem hμEq_fe hβ0

end HyperbolicBasicSetCorollaries

end Dynamics
