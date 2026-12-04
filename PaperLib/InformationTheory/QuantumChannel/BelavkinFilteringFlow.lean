module

public import PaperLib.InformationTheory.QuantumChannel.HomodyneFiltering
public import PaperLib.Probability.StochasticCalculus.ComplexVectorIto
public import PaperLib.Probability.StochasticCalculus.MatrixItoProcess

/-!
# Belavkin Quantum Filtering Flows and Hartree–Lindblad Mean-Field Equations

For finite-dimensional quantum systems on `Matrix κ κ ℂ` and `EuclideanSpace ℂ κ`, this module
defines and provides a complete unfolding and regularity API (proved under standard Lean axioms)
for:

1. **Multi-channel and single-channel homodyne Belavkin filtering SDEs**:
   `PaperLib.QuantumInformation.belavkinDrift`,
   `PaperLib.QuantumInformation.belavkinDriftLinearMap`,
   `PaperLib.QuantumInformation.IsMultiChannelBelavkinSolution`, and
   `PaperLib.QuantumInformation.IsBelavkinFilterSolution`, representing
   $$d\Gamma_t = \bigl(-i[H_t, \Gamma_t] + \mathcal{L}_{\{L_j\}}(\Gamma_t)\bigr)\,dt +
     \sum_{j \in \iota} \mathcal{M}_{L_j}[\Gamma_t]\,dW_j(t).$$
2. **Deterministic Hartree–Lindblad mean-field ODE**:
   `PaperLib.QuantumInformation.hartreeLindbladRHS` and
   `PaperLib.QuantumInformation.IsHartreeLindbladSolution`, representing
   $$\dot{\eta}_t = -i[H + \mathsf{B}_A(\eta_t), \eta_t] + \mathcal{D}_L(\eta_t).$$
3. **Vector-form multi-channel Belavkin filtering SDE**:
   `PaperLib.QuantumInformation.vectorQuadMean`,
   `PaperLib.QuantumInformation.vectorBelavkinDrift`,
   `PaperLib.QuantumInformation.vectorBelavkinDiff`, and
   `PaperLib.QuantumInformation.IsVectorBelavkinSolution`.
4. **Martingale-perturbed driven linear matrix Itô SDEs and linearised Belavkin flows**:
   `PaperLib.QuantumInformation.IsMatrixCenteredL2Martingale`,
   `PaperLib.QuantumInformation.IsDrivenLinearMatrixItoSolution`, and
   `PaperLib.QuantumInformation.IsLinearisedBelavkinSolution`, modeling the multi-channel linearised
   Belavkin SDE around a reference process `γ` with drift forcing `Φ` and continuous centered `L²`
   martingale perturbation `V`.

## Main declarations

* `PaperLib.QuantumInformation.belavkinDrift`, `PaperLib.QuantumInformation.belavkinDriftLinearMap`,
  `PaperLib.QuantumInformation.IsMultiChannelBelavkinSolution`,
  `PaperLib.QuantumInformation.IsBelavkinFilterSolution`
* `PaperLib.QuantumInformation.hartreeLindbladRHS`,
  `PaperLib.QuantumInformation.IsHartreeLindbladSolution`
* `PaperLib.QuantumInformation.vectorQuadMean`, `PaperLib.QuantumInformation.vectorBelavkinDrift`,
  `PaperLib.QuantumInformation.vectorBelavkinDiff`,
  `PaperLib.QuantumInformation.IsVectorBelavkinSolution`
* `PaperLib.QuantumInformation.IsMatrixCenteredL2Martingale`,
  `PaperLib.QuantumInformation.IsDrivenLinearMatrixItoSolution`,
  `PaperLib.QuantumInformation.IsLinearisedBelavkinSolution`

## References

* V. P. Belavkin, *Quantum stochastic calculus and quantum nonlinear filtering*, Journal of
  Multivariate Analysis 42 (1992), 171–201.
* A. Barchielli and V. P. Belavkin, *Measurements continuous in time and a posteriori states in
  quantum mechanics*, Journal of Physics A 24 (1991), 1495–1514.
* L. Bouten, R. van Handel, and M. R. James, *An introduction to quantum filtering*, SIAM Journal
  on Control and Optimization 46 (2007), 2199–2241.
* H.-P. Breuer and F. Petruccione, *The Theory of Open Quantum Systems*, Oxford University Press,
  2002.
* H. Spohn, *Kinetic equations from Hamiltonian dynamics: Markovian limits*, Reviews of Modern
  Physics 52 (1980), 569–615.
* A. de Bouard, G. Guo, and T. Hérouard, *Infinite dimensional mean-field Belavkin equation:
  well-posedness and derivation*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01700-4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset QuantumInformation TauCeti
  TauCeti.Probability
open scoped NNReal ENNReal Topology ComplexOrder Matrix InnerProductSpace

namespace PaperLib.QuantumInformation

/-! ### 1. Multi-Channel and Single-Channel Homodyne Belavkin Filtering SDEs -/

section BelavkinSDE

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}

/-- Drift operator `-i [H, Γ] + lindbladian L Γ` of a multi-channel Belavkin filtering flow. -/
@[expose] def belavkinDrift (H : Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ) (Γ : Matrix κ κ ℂ) :
    Matrix κ κ ℂ :=
  -Complex.I • (H * Γ - Γ * H) + lindbladian L Γ

/-- Definitional unfolding of `PaperLib.QuantumInformation.belavkinDrift`. -/
theorem belavkinDrift_def (H : Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ) (Γ : Matrix κ κ ℂ) :
    belavkinDrift H L Γ = -Complex.I • (H * Γ - Γ * H) + lindbladian L Γ := rfl

/-- Entrywise evaluation of `PaperLib.QuantumInformation.belavkinDrift`. -/
@[simp]
theorem belavkinDrift_apply (H : Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ) (Γ : Matrix κ κ ℂ)
    (r c : κ) :
    belavkinDrift H L Γ r c =
      -Complex.I * ((H * Γ - Γ * H) r c) + lindbladian L Γ r c := by
  simp [belavkinDrift_def]

/-- Trace annihilation for `PaperLib.QuantumInformation.belavkinDrift`:
`Tr(belavkinDrift H L Γ) = 0`. -/
@[simp]
theorem trace_belavkinDrift (H : Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ) (Γ : Matrix κ κ ℂ) :
    (belavkinDrift H L Γ).trace = 0 := by
  rw [belavkinDrift_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm H Γ, sub_self, smul_zero, zero_add, trace_lindbladian_eq_zero]

/-- Linear superoperator form `Γ ↦ -i [H, Γ] + lindbladian L Γ` of `belavkinDrift`. -/
@[expose] def belavkinDriftLinearMap (H : Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ) :
    Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun := belavkinDrift H L
  map_add' Γ₁ Γ₂ := by
    simp only [belavkinDrift_def, Matrix.mul_add, Matrix.add_mul, map_add, smul_add, smul_sub]
    abel
  map_smul' c Γ := by
    simp only [belavkinDrift_def, Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_sub,
      smul_add, smul_comm c (-Complex.I), RingHom.id_apply]

/-- Function-level unfolding of `PaperLib.QuantumInformation.belavkinDriftLinearMap`. -/
theorem belavkinDriftLinearMap_def (H : Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ) :
    ⇑(belavkinDriftLinearMap H L) = belavkinDrift H L := rfl

/-- Evaluation of `PaperLib.QuantumInformation.belavkinDriftLinearMap`. -/
@[simp]
theorem belavkinDriftLinearMap_apply (H : Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ)
    (Γ : Matrix κ κ ℂ) :
    belavkinDriftLinearMap H L Γ = belavkinDrift H L Γ := rfl

/-- A matrix-valued process `Γ` solves the multi-channel homodyne Belavkin filtering SDE on
`(Ω, ℱ, P)` driven by `(W j)_{j ∈ ι}` with Hamiltonian `H`, jump operators `L`, and initial state
`Γ₀` when `Γ` is an `IsMatrixMultiItoProcess` with drift `belavkinDrift (H s ω) L (Γ s ω)` and
`j`-th diffusion `homodyneInnovationOp (L j) (Γ s ω)`. -/
@[expose] def IsMultiChannelBelavkinSolution (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (H : ℝ≥0 → Ω → Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ)
    (Γ₀ : Ω → Matrix κ κ ℂ) (Γ : ℝ≥0 → Ω → Matrix κ κ ℂ) : Prop :=
  IsMatrixMultiItoProcess ℱ W P hW Γ Γ₀
    (fun s ω ↦ belavkinDrift (H s ω) L (Γ s ω))
    (fun j s ω ↦ homodyneInnovationOp (L j) (Γ s ω))

/-- Definitional unfolding of `PaperLib.QuantumInformation.IsMultiChannelBelavkinSolution`. -/
theorem isMultiChannelBelavkinSolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (H : ℝ≥0 → Ω → Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ)
    (Γ₀ : Ω → Matrix κ κ ℂ) (Γ : ℝ≥0 → Ω → Matrix κ κ ℂ) :
    IsMultiChannelBelavkinSolution ℱ W P hW H L Γ₀ Γ =
      IsMatrixMultiItoProcess ℱ W P hW Γ Γ₀
        (fun s ω ↦ belavkinDrift (H s ω) L (Γ s ω))
        (fun j s ω ↦ homodyneInnovationOp (L j) (Γ s ω)) := rfl

/-- Characterization of `PaperLib.QuantumInformation.IsMultiChannelBelavkinSolution`. -/
theorem isMultiChannelBelavkinSolution_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {H : ℝ≥0 → Ω → Matrix κ κ ℂ} {L : ι → Matrix κ κ ℂ}
    {Γ₀ : Ω → Matrix κ κ ℂ} {Γ : ℝ≥0 → Ω → Matrix κ κ ℂ} :
    IsMultiChannelBelavkinSolution ℱ W P hW H L Γ₀ Γ ↔
      IsMatrixMultiItoProcess ℱ W P hW Γ Γ₀
        (fun s ω ↦ belavkinDrift (H s ω) L (Γ s ω))
        (fun j s ω ↦ homodyneInnovationOp (L j) (Γ s ω)) := Iff.rfl

section MultiChannelProps

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {H : ℝ≥0 → Ω → Matrix κ κ ℂ} {L : ι → Matrix κ κ ℂ}
  {Γ₀ : Ω → Matrix κ κ ℂ} {Γ : ℝ≥0 → Ω → Matrix κ κ ℂ}

/-- Underlying `IsMatrixMultiItoProcess` witness for a multi-channel Belavkin solution. -/
theorem IsMultiChannelBelavkinSolution.isMatrixMultiItoProcess
    (hΓ : IsMultiChannelBelavkinSolution ℱ W P hW H L Γ₀ Γ) :
    IsMatrixMultiItoProcess ℱ W P hW Γ Γ₀
      (fun s ω ↦ belavkinDrift (H s ω) L (Γ s ω))
      (fun j s ω ↦ homodyneInnovationOp (L j) (Γ s ω)) := hΓ

/-- A multi-channel Belavkin filtering solution is strongly `ℱ`-adapted. -/
theorem IsMultiChannelBelavkinSolution.stronglyAdapted
    (hΓ : IsMultiChannelBelavkinSolution ℱ W P hW H L Γ₀ Γ) :
    StronglyAdapted ℱ Γ :=
  hΓ.isMatrixMultiItoProcess.stronglyAdapted

/-- Sample paths of a multi-channel Belavkin filtering solution are `P`-almost surely
continuous. -/
theorem IsMultiChannelBelavkinSolution.ae_continuous
    (hΓ : IsMultiChannelBelavkinSolution ℱ W P hW H L Γ₀ Γ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ Γ t ω) :=
  hΓ.isMatrixMultiItoProcess.ae_continuous

/-- At time `0`, a multi-channel Belavkin filtering solution agrees `P`-almost everywhere with
its initial condition `Γ₀`. -/
theorem IsMultiChannelBelavkinSolution.zero_ae_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hΓ : IsMultiChannelBelavkinSolution ℱ W P hW H L Γ₀ Γ) :
    Γ 0 =ᵐ[P] Γ₀ :=
  hΓ.isMatrixMultiItoProcess.zero_ae_eq hW_cont

/-- Conservation of expected trace along a multi-channel Belavkin filtering solution:
`E[Tr(Γ_t)] = E[Tr(Γ_0)]` for every `t ≥ 0`. -/
theorem IsMultiChannelBelavkinSolution.integral_trace_eq [IsProbabilityMeasure P]
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hΓ : IsMultiChannelBelavkinSolution ℱ W P hW H L Γ₀ Γ) (t : ℝ≥0) :
    ∫ ω, (Γ t ω).trace ∂P = ∫ ω, (Γ₀ ω).trace ∂P := by
  rw [hΓ.isMatrixMultiItoProcess.integral_trace_eq hW_cont t]
  simp only [trace_belavkinDrift, integral_zero, add_zero]

end MultiChannelProps

/-- Single-channel homodyne Belavkin filtering SDE on `Matrix β β ℂ` driven by a filtered real
Brownian motion `W` with time-dependent Hamiltonian `H` and jump operator `L`. -/
@[expose] def IsBelavkinFilterSolution {β : Type*} [Fintype β]
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → Matrix β β ℂ)
    (L : Matrix β β ℂ) (γ₀ : Ω → Matrix β β ℂ) (γ : ℝ≥0 → Ω → Matrix β β ℂ) : Prop :=
  IsMultiChannelBelavkinSolution ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW) H (fun _ : Unit ↦ L) γ₀ γ

/-- Definitional unfolding of `PaperLib.QuantumInformation.IsBelavkinFilterSolution`. -/
theorem isBelavkinFilterSolution_def {β : Type*} [Fintype β]
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → Matrix β β ℂ)
    (L : Matrix β β ℂ) (γ₀ : Ω → Matrix β β ℂ) (γ : ℝ≥0 → Ω → Matrix β β ℂ) :
    IsBelavkinFilterSolution ℱ W P hW H L γ₀ γ =
      IsMultiChannelBelavkinSolution ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW) H
        (fun _ : Unit ↦ L) γ₀ γ := rfl

/-- Characterization of `PaperLib.QuantumInformation.IsBelavkinFilterSolution`. -/
theorem isBelavkinFilterSolution_iff {β : Type*} [Fintype β]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {H : ℝ≥0 → Ω → Matrix β β ℂ}
    {L : Matrix β β ℂ} {γ₀ : Ω → Matrix β β ℂ} {γ : ℝ≥0 → Ω → Matrix β β ℂ} :
    IsBelavkinFilterSolution ℱ W P hW H L γ₀ γ ↔
      IsMultiChannelBelavkinSolution ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW) H
        (fun _ : Unit ↦ L) γ₀ γ := Iff.rfl

/-- Conservation of expected trace along a single-channel homodyne Belavkin filtering
solution. -/
theorem IsBelavkinFilterSolution.integral_trace_eq {β : Type*} [Fintype β]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : IsFilteredPreBrownianReal ℱ W P} {H : ℝ≥0 → Ω → Matrix β β ℂ}
    {L : Matrix β β ℂ} {γ₀ : Ω → Matrix β β ℂ} {γ : ℝ≥0 → Ω → Matrix β β ℂ}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hγ : IsBelavkinFilterSolution ℱ W P hW H L γ₀ γ) (t : ℝ≥0) :
    ∫ ω, (γ t ω).trace ∂P = ∫ ω, (γ₀ ω).trace ∂P :=
  IsMultiChannelBelavkinSolution.integral_trace_eq (fun _ ↦ hW_cont) hγ t

end BelavkinSDE

/-! ### 2. Deterministic Hartree–Lindblad Mean-Field ODE -/

section HartreeLindblad

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Deterministic Hartree–Lindblad vector field
`-i [H + B(η), η] + D_L(η)` on `Matrix β β ℂ`. -/
@[expose] def hartreeLindbladRHS (H L : Matrix β β ℂ) (A : Matrix (β × β) (β × β) ℂ)
    (η : Matrix β β ℂ) : Matrix β β ℂ :=
  -Complex.I • ((H + bipartiteMeanFieldOp A η) * η - η * (H + bipartiteMeanFieldOp A η)) +
    singleLindbladian L η

/-- Definitional unfolding of `PaperLib.QuantumInformation.hartreeLindbladRHS`. -/
theorem hartreeLindbladRHS_def (H L : Matrix β β ℂ) (A : Matrix (β × β) (β × β) ℂ)
    (η : Matrix β β ℂ) :
    hartreeLindbladRHS H L A η =
      -Complex.I • ((H + bipartiteMeanFieldOp A η) * η - η * (H + bipartiteMeanFieldOp A η)) +
        singleLindbladian L η := rfl

/-- Entrywise evaluation of `PaperLib.QuantumInformation.hartreeLindbladRHS`. -/
@[simp]
theorem hartreeLindbladRHS_apply (H L : Matrix β β ℂ) (A : Matrix (β × β) (β × β) ℂ)
    (η : Matrix β β ℂ) (r c : β) :
    hartreeLindbladRHS H L A η r c =
      -Complex.I * (((H + bipartiteMeanFieldOp A η) * η -
        η * (H + bipartiteMeanFieldOp A η)) r c) + singleLindbladian L η r c := by
  simp [hartreeLindbladRHS_def]

/-- Trace annihilation for `PaperLib.QuantumInformation.hartreeLindbladRHS`. -/
@[simp]
theorem trace_hartreeLindbladRHS (H L : Matrix β β ℂ) (A : Matrix (β × β) (β × β) ℂ)
    (η : Matrix β β ℂ) :
    (hartreeLindbladRHS H L A η).trace = 0 := by
  rw [hartreeLindbladRHS_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm (H + bipartiteMeanFieldOp A η) η, sub_self, smul_zero, zero_add,
    trace_singleLindbladian]

/-- A path `η : ℝ≥0 → Matrix β β ℂ` is a solution of the Hartree–Lindblad mean-field equation
with initial state `η₀` when `η 0 = η₀` and for every entry `(r, c)`, `s ↦ η s.toNNReal r c`
has within-derivative `hartreeLindbladRHS H L A (η t) r c` on `Set.Ici 0` at every `t : ℝ≥0`. -/
@[expose] def IsHartreeLindbladSolution (H L : Matrix β β ℂ) (A : Matrix (β × β) (β × β) ℂ)
    (η₀ : Matrix β β ℂ) (η : ℝ≥0 → Matrix β β ℂ) : Prop :=
  η 0 = η₀ ∧
    ∀ (t : ℝ≥0) (r c : β),
      HasDerivWithinAt (fun s : ℝ ↦ η s.toNNReal r c) (hartreeLindbladRHS H L A (η t) r c)
        (Set.Ici (0 : ℝ)) (t : ℝ)

/-- Definitional unfolding of `PaperLib.QuantumInformation.IsHartreeLindbladSolution`. -/
theorem isHartreeLindbladSolution_def (H L : Matrix β β ℂ) (A : Matrix (β × β) (β × β) ℂ)
    (η₀ : Matrix β β ℂ) (η : ℝ≥0 → Matrix β β ℂ) :
    IsHartreeLindbladSolution H L A η₀ η =
      (η 0 = η₀ ∧
        ∀ (t : ℝ≥0) (r c : β),
          HasDerivWithinAt (fun s : ℝ ↦ η s.toNNReal r c) (hartreeLindbladRHS H L A (η t) r c)
            (Set.Ici (0 : ℝ)) (t : ℝ)) := rfl

/-- Characterization of `PaperLib.QuantumInformation.IsHartreeLindbladSolution`. -/
theorem isHartreeLindbladSolution_iff {H L : Matrix β β ℂ} {A : Matrix (β × β) (β × β) ℂ}
    {η₀ : Matrix β β ℂ} {η : ℝ≥0 → Matrix β β ℂ} :
    IsHartreeLindbladSolution H L A η₀ η ↔
      η 0 = η₀ ∧
        ∀ (t : ℝ≥0) (r c : β),
          HasDerivWithinAt (fun s : ℝ ↦ η s.toNNReal r c) (hartreeLindbladRHS H L A (η t) r c)
            (Set.Ici (0 : ℝ)) (t : ℝ) := Iff.rfl

/-- Initial value of a Hartree–Lindblad solution. -/
theorem IsHartreeLindbladSolution.init_eq {H L : Matrix β β ℂ} {A : Matrix (β × β) (β × β) ℂ}
    {η₀ : Matrix β β ℂ} {η : ℝ≥0 → Matrix β β ℂ}
    (hη : IsHartreeLindbladSolution H L A η₀ η) : η 0 = η₀ := hη.1

/-- Entrywise derivative identity along a Hartree–Lindblad solution. -/
theorem IsHartreeLindbladSolution.hasDerivWithinAt {H L : Matrix β β ℂ}
    {A : Matrix (β × β) (β × β) ℂ} {η₀ : Matrix β β ℂ} {η : ℝ≥0 → Matrix β β ℂ}
    (hη : IsHartreeLindbladSolution H L A η₀ η) (t : ℝ≥0) (r c : β) :
    HasDerivWithinAt (fun s : ℝ ↦ η s.toNNReal r c) (hartreeLindbladRHS H L A (η t) r c)
      (Set.Ici (0 : ℝ)) (t : ℝ) := hη.2 t r c

/-- Continuity of a Hartree–Lindblad solution on `ℝ≥0`. -/
theorem IsHartreeLindbladSolution.continuous {H L : Matrix β β ℂ}
    {A : Matrix (β × β) (β × β) ℂ} {η₀ : Matrix β β ℂ} {η : ℝ≥0 → Matrix β β ℂ}
    (hη : IsHartreeLindbladSolution H L A η₀ η) : Continuous η := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  have hcontOn : ContinuousOn (fun s : ℝ ↦ η s.toNNReal r c) (Set.Ici (0 : ℝ)) := fun s hs ↦
    (hη.hasDerivWithinAt ⟨s, hs⟩ r c).continuousWithinAt
  have hcont_sub : Continuous (fun t : Set.Ici (0 : ℝ) ↦ η t.1.toNNReal r c) :=
    continuousOn_iff_continuous_domRestrict.mp hcontOn
  have heq : (fun t : ℝ≥0 ↦ η t r c) =
      (fun t : Set.Ici (0 : ℝ) ↦ η t.1.toNNReal r c) ∘
        fun t : ℝ≥0 ↦ ⟨(t : ℝ), t.2⟩ := by
    ext t; simp
  rw [heq]
  exact hcont_sub.comp (Continuous.subtype_mk continuous_subtype_val _)

end HartreeLindblad

/-! ### 3. Vector-Form Multi-Channel Belavkin Filtering SDE -/

section VectorBelavkin

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {mΩ : MeasurableSpace Ω}

/-- Mean quadrature expectation `μ^{(j)}(ψ) = Re ⟪ψ, (L_j + L_jᴴ) ψ⟫` for a state vector
`ψ : EuclideanSpace ℂ κ`. -/
@[expose] def vectorQuadMean (L : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ κ) : ℝ :=
  (⟪ψ, ((L + Lᴴ).toEuclideanLin) ψ⟫_ℂ : ℂ).re

/-- Definitional unfolding of `PaperLib.QuantumInformation.vectorQuadMean`. -/
theorem vectorQuadMean_def (L : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ κ) :
    vectorQuadMean L ψ = (⟪ψ, ((L + Lᴴ).toEuclideanLin) ψ⟫_ℂ : ℂ).re := rfl

/-- Drift vector field of the multi-channel vector-form Belavkin filtering SDE on
`EuclideanSpace ℂ κ`. -/
@[expose] def vectorBelavkinDrift (H : Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ)
    (ψ : EuclideanSpace ℂ κ) : EuclideanSpace ℂ κ :=
  (-Complex.I • H.toEuclideanLin ψ) -
    (1 / 2 : ℂ) • ∑ j : ι,
      (((L j)ᴴ * L j).toEuclideanLin ψ -
        (vectorQuadMean (L j) ψ : ℂ) • (L j).toEuclideanLin ψ +
        ((1 / 4 : ℂ) * ((vectorQuadMean (L j) ψ : ℂ) ^ 2)) • ψ)

/-- Definitional unfolding of `PaperLib.QuantumInformation.vectorBelavkinDrift`. -/
theorem vectorBelavkinDrift_def (H : Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ)
    (ψ : EuclideanSpace ℂ κ) :
    vectorBelavkinDrift H L ψ =
      (-Complex.I • H.toEuclideanLin ψ) -
        (1 / 2 : ℂ) • ∑ j : ι,
          (((L j)ᴴ * L j).toEuclideanLin ψ -
            (vectorQuadMean (L j) ψ : ℂ) • (L j).toEuclideanLin ψ +
            ((1 / 4 : ℂ) * ((vectorQuadMean (L j) ψ : ℂ) ^ 2)) • ψ) := rfl

/-- Diffusion vector field `(L_j - (1/2) μ^{(j)}(ψ) 1) ψ` of the multi-channel vector-form
Belavkin filtering SDE. -/
@[expose] def vectorBelavkinDiff (L : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ κ :=
  L.toEuclideanLin ψ - ((1 / 2 : ℂ) * (vectorQuadMean L ψ : ℂ)) • ψ

/-- Definitional unfolding of `PaperLib.QuantumInformation.vectorBelavkinDiff`. -/
theorem vectorBelavkinDiff_def (L : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ κ) :
    vectorBelavkinDiff L ψ =
      L.toEuclideanLin ψ - ((1 / 2 : ℂ) * (vectorQuadMean L ψ : ℂ)) • ψ := rfl

/-- A `EuclideanSpace ℂ κ`-valued process `ψ` solves the multi-channel vector-form Belavkin
filtering SDE driven by `(W j)_{j ∈ ι}` with Hamiltonian `H`, jump operators `L`, and initial
vector `ψ₀` when `ψ` is an `IsComplexVectorMultiItoProcess` with drift `vectorBelavkinDrift` and
diffusions `vectorBelavkinDiff`. -/
@[expose] def IsVectorBelavkinSolution (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (H : ℝ≥0 → Ω → Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ)
    (ψ₀ : Ω → EuclideanSpace ℂ κ) (ψ : ℝ≥0 → Ω → EuclideanSpace ℂ κ) : Prop :=
  IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀
    (fun s ω ↦ vectorBelavkinDrift (H s ω) L (ψ s ω))
    (fun j s ω ↦ vectorBelavkinDiff (L j) (ψ s ω))

/-- Definitional unfolding of `PaperLib.QuantumInformation.IsVectorBelavkinSolution`. -/
theorem isVectorBelavkinSolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (H : ℝ≥0 → Ω → Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ)
    (ψ₀ : Ω → EuclideanSpace ℂ κ) (ψ : ℝ≥0 → Ω → EuclideanSpace ℂ κ) :
    IsVectorBelavkinSolution ℱ W P hW H L ψ₀ ψ =
      IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀
        (fun s ω ↦ vectorBelavkinDrift (H s ω) L (ψ s ω))
        (fun j s ω ↦ vectorBelavkinDiff (L j) (ψ s ω)) := rfl

/-- Characterization of `PaperLib.QuantumInformation.IsVectorBelavkinSolution`. -/
theorem isVectorBelavkinSolution_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {H : ℝ≥0 → Ω → Matrix κ κ ℂ} {L : ι → Matrix κ κ ℂ}
    {ψ₀ : Ω → EuclideanSpace ℂ κ} {ψ : ℝ≥0 → Ω → EuclideanSpace ℂ κ} :
    IsVectorBelavkinSolution ℱ W P hW H L ψ₀ ψ ↔
      IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀
        (fun s ω ↦ vectorBelavkinDrift (H s ω) L (ψ s ω))
        (fun j s ω ↦ vectorBelavkinDiff (L j) (ψ s ω)) := Iff.rfl

/-- Underlying `IsComplexVectorMultiItoProcess` witness for a vector Belavkin solution. -/
theorem IsVectorBelavkinSolution.isComplexVectorMultiItoProcess
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {H : ℝ≥0 → Ω → Matrix κ κ ℂ} {L : ι → Matrix κ κ ℂ}
    {ψ₀ : Ω → EuclideanSpace ℂ κ} {ψ : ℝ≥0 → Ω → EuclideanSpace ℂ κ}
    (hψ : IsVectorBelavkinSolution ℱ W P hW H L ψ₀ ψ) :
    IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀
      (fun s ω ↦ vectorBelavkinDrift (H s ω) L (ψ s ω))
      (fun j s ω ↦ vectorBelavkinDiff (L j) (ψ s ω)) := hψ

/-- Sample-path continuity of a vector Belavkin filtering solution. -/
theorem IsVectorBelavkinSolution.ae_continuous
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {H : ℝ≥0 → Ω → Matrix κ κ ℂ} {L : ι → Matrix κ κ ℂ}
    {ψ₀ : Ω → EuclideanSpace ℂ κ} {ψ : ℝ≥0 → Ω → EuclideanSpace ℂ κ}
    (hψ : IsVectorBelavkinSolution ℱ W P hW H L ψ₀ ψ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ ψ t ω) :=
  hψ.isComplexVectorMultiItoProcess.ae_continuous

end VectorBelavkin

/-! ### 4. Martingale-Perturbed Driven Linear Matrix Itô SDEs and Linearised Belavkin SDEs -/

section LinearisedBelavkin

variable {Ω ι κ : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma stronglyMeasurable_matrix_iff {α : Type*} [Finite κ]
    {mα : MeasurableSpace α} {f : α → Matrix κ κ ℂ} :
    StronglyMeasurable[mα] f ↔
      ∀ r c : κ, StronglyMeasurable[mα] (fun x ↦ (f x r c).re) ∧
        StronglyMeasurable[mα] (fun x ↦ (f x r c).im) := by
  constructor
  · intro hf r c
    have hrc : StronglyMeasurable[mα] (fun x ↦ f x r c) :=
      (continuous_apply c).comp_stronglyMeasurable ((continuous_apply r).comp_stronglyMeasurable hf)
    exact ⟨Complex.continuous_re.comp_stronglyMeasurable hrc,
      Complex.continuous_im.comp_stronglyMeasurable hrc⟩
  · intro h
    let _ : MeasurableSpace α := mα
    have hmeas : Measurable (fun x r c ↦ f x r c) :=
      Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ by
        have heq : (fun x ↦ f x r c) = fun x ↦
            ((f x r c).re : ℂ) + ((f x r c).im : ℂ) * Complex.I := by
          ext x; exact (Complex.re_add_im (f x r c)).symm
        rw [heq]
        exact (Complex.continuous_ofReal.measurable.comp (h r c).1.measurable).add
          ((Complex.continuous_ofReal.measurable.comp (h r c).2.measurable).mul measurable_const)
    exact hmeas.stronglyMeasurable

/-- A `Matrix κ κ ℂ`-valued process `V` is a continuous strongly predictable centered `L²`
martingale on `(Ω, ℱ, P)` when `V` is `ℱ`-strongly predictable, has `P`-almost surely continuous
sample paths, and each real and imaginary entry `(V · · r c).re` and `(V · · r c).im` is a
centered `L²(P)` `(ℱ, P)`-martingale vanishing `P`-a.e. at `t = 0`. -/
@[expose] def IsMatrixCenteredL2Martingale (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (V : ℝ≥0 → Ω → Matrix κ κ ℂ) : Prop :=
  IsStronglyPredictable ℱ V ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) ∧
    ∀ r c : κ,
      Martingale (fun t ω ↦ (V t ω r c).re) ℱ P ∧
      (∀ t : ℝ≥0, MemLp (fun ω ↦ (V t ω r c).re) 2 P) ∧
      (fun ω ↦ (V 0 ω r c).re) =ᵐ[P] 0 ∧
      Martingale (fun t ω ↦ (V t ω r c).im) ℱ P ∧
      (∀ t : ℝ≥0, MemLp (fun ω ↦ (V t ω r c).im) 2 P) ∧
      (fun ω ↦ (V 0 ω r c).im) =ᵐ[P] 0

/-- Definitional unfolding of `PaperLib.QuantumInformation.IsMatrixCenteredL2Martingale`. -/
theorem isMatrixCenteredL2Martingale_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (V : ℝ≥0 → Ω → Matrix κ κ ℂ) :
    IsMatrixCenteredL2Martingale ℱ P V =
      (IsStronglyPredictable ℱ V ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) ∧
        ∀ r c : κ,
          Martingale (fun t ω ↦ (V t ω r c).re) ℱ P ∧
          (∀ t : ℝ≥0, MemLp (fun ω ↦ (V t ω r c).re) 2 P) ∧
          (fun ω ↦ (V 0 ω r c).re) =ᵐ[P] 0 ∧
          Martingale (fun t ω ↦ (V t ω r c).im) ℱ P ∧
          (∀ t : ℝ≥0, MemLp (fun ω ↦ (V t ω r c).im) 2 P) ∧
          (fun ω ↦ (V 0 ω r c).im) =ᵐ[P] 0) := rfl

/-- Characterization of `PaperLib.QuantumInformation.IsMatrixCenteredL2Martingale`. -/
theorem isMatrixCenteredL2Martingale_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {V : ℝ≥0 → Ω → Matrix κ κ ℂ} :
    IsMatrixCenteredL2Martingale ℱ P V ↔
      IsStronglyPredictable ℱ V ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) ∧
        ∀ r c : κ,
          Martingale (fun t ω ↦ (V t ω r c).re) ℱ P ∧
          (∀ t : ℝ≥0, MemLp (fun ω ↦ (V t ω r c).re) 2 P) ∧
          (fun ω ↦ (V 0 ω r c).re) =ᵐ[P] 0 ∧
          Martingale (fun t ω ↦ (V t ω r c).im) ℱ P ∧
          (∀ t : ℝ≥0, MemLp (fun ω ↦ (V t ω r c).im) 2 P) ∧
          (fun ω ↦ (V 0 ω r c).im) =ᵐ[P] 0 := Iff.rfl

/-- The zero process is a continuous strongly predictable centered `L²` matrix martingale. -/
theorem isMatrixCenteredL2Martingale_zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    IsMatrixCenteredL2Martingale ℱ P (0 : ℝ≥0 → Ω → Matrix κ κ ℂ) := by
  refine ⟨stronglyMeasurable_zero, .of_forall fun _ ↦ continuous_const, fun _ _ ↦ ?_⟩
  exact ⟨martingale_zero ℝ ℱ P, fun _ ↦ MemLp.zero, EventuallyEq.rfl,
    martingale_zero ℝ ℱ P, fun _ ↦ MemLp.zero, EventuallyEq.rfl⟩

section MatrixMartingaleProps

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {V : ℝ≥0 → Ω → Matrix κ κ ℂ}

/-- Strong `ℱ`-predictability of a centered `L²` matrix martingale. -/
theorem IsMatrixCenteredL2Martingale.isStronglyPredictable
    (hV : IsMatrixCenteredL2Martingale ℱ P V) : IsStronglyPredictable ℱ V := hV.1

/-- Strong `ℱ`-adaptedness of a centered `L²` matrix martingale. -/
theorem IsMatrixCenteredL2Martingale.stronglyAdapted
    (hV : IsMatrixCenteredL2Martingale ℱ P V) : StronglyAdapted ℱ V :=
  hV.1.stronglyAdapted

/-- Almost-sure sample-path continuity of a centered `L²` matrix martingale. -/
theorem IsMatrixCenteredL2Martingale.ae_continuous
    (hV : IsMatrixCenteredL2Martingale ℱ P V) : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω) := hV.2.1

/-- Entrywise `L²(P)` membership of a centered `L²` matrix martingale. -/
theorem IsMatrixCenteredL2Martingale.memLp
    (hV : IsMatrixCenteredL2Martingale ℱ P V) (t : ℝ≥0) (r c : κ) :
    MemLp (fun ω ↦ V t ω r c) 2 P := by
  have hre := (hV.2.2 r c).2.1 t
  have him := (hV.2.2 r c).2.2.2.2.1 t
  have heq : (fun ω ↦ V t ω r c) = fun ω ↦
      ((V t ω r c).re : ℂ) + ((V t ω r c).im : ℂ) * Complex.I := by
    ext ω; exact (Complex.re_add_im (V t ω r c)).symm
  rw [heq]
  exact ((Complex.ofRealCLM.comp_memLp' hre).add
    ((Complex.ofRealCLM.comp_memLp' him).mul_const Complex.I))

/-- A centered `L²` matrix martingale vanishes `P`-almost everywhere at time `0`. -/
theorem IsMatrixCenteredL2Martingale.zero_ae_eq [Countable κ]
    (hV : IsMatrixCenteredL2Martingale ℱ P V) : V 0 =ᵐ[P] 0 := by
  have hre : ∀ᵐ ω ∂P, ∀ r c : κ, (V 0 ω r c).re = 0 :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ (hV.2.2 r c).2.2.1
  have him : ∀ᵐ ω ∂P, ∀ r c : κ, (V 0 ω r c).im = 0 :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ (hV.2.2 r c).2.2.2.2.2
  filter_upwards [hre, him] with ω hωre hωim
  ext r c
  exact Complex.ext (hωre r c) (hωim r c)

/-- A centered `L²` matrix martingale has zero expected trace at every time `t`. -/
theorem IsMatrixCenteredL2Martingale.integral_trace_eq [Fintype κ] [IsProbabilityMeasure P]
    (hV : IsMatrixCenteredL2Martingale ℱ P V) (t : ℝ≥0) :
    ∫ ω, (V t ω).trace ∂P = 0 := by
  have h_entry (k : κ) : ∫ ω, V t ω k k ∂P = 0 := by
    have h0le : (0 : ℝ≥0) ≤ t := bot_le
    have hre : ∫ ω, (V t ω k k).re ∂P = 0 := by
      have hm := (hV.2.2 k k).1
      have h0 := (hV.2.2 k k).2.2.1
      rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hm.condExp_ae_eq h0le)]
      exact integral_eq_zero_of_ae h0
    have him : ∫ ω, (V t ω k k).im ∂P = 0 := by
      have hm := (hV.2.2 k k).2.2.2.1
      have h0 := (hV.2.2 k k).2.2.2.2.2
      rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hm.condExp_ae_eq h0le)]
      exact integral_eq_zero_of_ae h0
    have hi : Integrable (fun ω ↦ V t ω k k) P :=
      (hV.memLp t k k).integrable (by norm_num)
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hi]
      simpa using hre
    · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hi]
      simpa using him
  have hi_diag (k : κ) : Integrable (fun ω ↦ V t ω k k) P :=
    (hV.memLp t k k).integrable (by norm_num)
  simp only [Matrix.trace, Matrix.diag]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hi_diag k]
  exact Finset.sum_eq_zero fun k _ ↦ h_entry k

end MatrixMartingaleProps

/-- A `Matrix κ κ ℂ`-valued process `ξ` solves the driven linear matrix multi-Brownian Itô SDE
with linear drift operator `𝒜`, linear diffusion operators `ℬ`, drift forcing `Φ`, continuous
centered `L²` martingale perturbation `V`, and initial datum `ξ₀`:
$$d\xi_t = \bigl(\mathcal{A}_t(\xi_t) + \Phi_t\bigr)\,dt +
  \sum_{j \in \iota} \mathcal{B}^{(j)}_t(\xi_t)\,dW_j(t) + dV_t, \qquad \xi_0 = \xi_0,$$
when `V` is an `IsMatrixCenteredL2Martingale` and `ξ - V` is an `IsMatrixMultiItoProcess` driven
by `(W j)_{j ∈ ι}` with initial value `ξ₀`, drift `fun s ω ↦ 𝒜 s ω (ξ s ω) + Φ s ω`, and
diffusions `fun j s ω ↦ ℬ j s ω (ξ s ω)`. -/
@[expose] def IsDrivenLinearMatrixItoSolution (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (𝒜 : ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (ℬ : ι → ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Φ V : ℝ≥0 → Ω → Matrix κ κ ℂ) (ξ₀ : Ω → Matrix κ κ ℂ)
    (ξ : ℝ≥0 → Ω → Matrix κ κ ℂ) : Prop :=
  IsMatrixCenteredL2Martingale ℱ P V ∧
    IsMatrixMultiItoProcess ℱ W P hW (ξ - V) ξ₀
      (fun s ω ↦ 𝒜 s ω (ξ s ω) + Φ s ω)
      (fun j s ω ↦ ℬ j s ω (ξ s ω))

/-- Definitional unfolding of `PaperLib.QuantumInformation.IsDrivenLinearMatrixItoSolution`. -/
theorem isDrivenLinearMatrixItoSolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (𝒜 : ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (ℬ : ι → ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Φ V : ℝ≥0 → Ω → Matrix κ κ ℂ) (ξ₀ : Ω → Matrix κ κ ℂ)
    (ξ : ℝ≥0 → Ω → Matrix κ κ ℂ) :
    IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ =
      (IsMatrixCenteredL2Martingale ℱ P V ∧
        IsMatrixMultiItoProcess ℱ W P hW (ξ - V) ξ₀
          (fun s ω ↦ 𝒜 s ω (ξ s ω) + Φ s ω)
          (fun j s ω ↦ ℬ j s ω (ξ s ω))) := rfl

/-- Characterization of `PaperLib.QuantumInformation.IsDrivenLinearMatrixItoSolution`. -/
theorem isDrivenLinearMatrixItoSolution_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {𝒜 : ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {ℬ : ι → ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {Φ V : ℝ≥0 → Ω → Matrix κ κ ℂ} {ξ₀ : Ω → Matrix κ κ ℂ}
    {ξ : ℝ≥0 → Ω → Matrix κ κ ℂ} :
    IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ ↔
      IsMatrixCenteredL2Martingale ℱ P V ∧
        IsMatrixMultiItoProcess ℱ W P hW (ξ - V) ξ₀
          (fun s ω ↦ 𝒜 s ω (ξ s ω) + Φ s ω)
          (fun j s ω ↦ ℬ j s ω (ξ s ω)) := Iff.rfl

section DrivenLinearProps

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {𝒜 : ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ}
  {ℬ : ι → ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ}
  {Φ V : ℝ≥0 → Ω → Matrix κ κ ℂ} {ξ₀ : Ω → Matrix κ κ ℂ}
  {ξ : ℝ≥0 → Ω → Matrix κ κ ℂ}

/-- Extract the centered `L²` matrix martingale hypothesis on the perturbation `V`. -/
theorem IsDrivenLinearMatrixItoSolution.isMatrixCenteredL2Martingale
    (hξ : IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ) :
    IsMatrixCenteredL2Martingale ℱ P V := hξ.1

/-- Extract the underlying `IsMatrixMultiItoProcess` on `ξ - V`. -/
theorem IsDrivenLinearMatrixItoSolution.sub_isMatrixMultiItoProcess
    (hξ : IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ) :
    IsMatrixMultiItoProcess ℱ W P hW (ξ - V) ξ₀
      (fun s ω ↦ 𝒜 s ω (ξ s ω) + Φ s ω)
      (fun j s ω ↦ ℬ j s ω (ξ s ω)) := hξ.2

/-- Strong `ℱ`-predictability of a driven linear matrix Itô solution `ξ`. -/
theorem IsDrivenLinearMatrixItoSolution.isStronglyPredictable [Finite κ]
    (hξ : IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ) :
    IsStronglyPredictable ℱ ξ := by
  have hsub_pred : IsStronglyPredictable ℱ (ξ - V) := by
    rw [IsStronglyPredictable, stronglyMeasurable_matrix_iff]
    intro r c
    exact ⟨(hξ.2.re_isMultiItoProcess r c).isStronglyPredictable_X,
      (hξ.2.im_isMultiItoProcess r c).isStronglyPredictable_X⟩
  have hadd : ξ = (ξ - V) + V := by ext t ω r c; simp
  rw [hadd]
  exact hsub_pred.add hξ.1.isStronglyPredictable

/-- Strong `ℱ`-adaptedness of a driven linear matrix Itô solution `ξ`. -/
theorem IsDrivenLinearMatrixItoSolution.stronglyAdapted [Finite κ]
    (hξ : IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ) :
    StronglyAdapted ℱ ξ :=
  hξ.isStronglyPredictable.stronglyAdapted

/-- Almost-sure sample-path continuity of a driven linear matrix Itô solution `ξ`. -/
theorem IsDrivenLinearMatrixItoSolution.ae_continuous [Countable κ]
    (hξ : IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ ξ t ω) := by
  filter_upwards [hξ.2.ae_continuous, hξ.1.ae_continuous] with ω hsub hV
  have hadd : (fun t ↦ ξ t ω) = fun t ↦ (ξ - V) t ω + V t ω := by ext t r c; simp
  rw [hadd]
  exact hsub.add hV

/-- Pointwise-in-time entrywise `L²(P)` membership of a driven linear matrix Itô solution `ξ`. -/
theorem IsDrivenLinearMatrixItoSolution.memLp
    (hξ : IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ) (t : ℝ≥0) (r c : κ) :
    MemLp (fun ω ↦ ξ t ω r c) 2 P := by
  have hre : MemLp (fun ω ↦ ((ξ - V) t ω r c).re) 2 P :=
    (hξ.2.re_isMultiItoProcess r c).memLp_X t
  have him : MemLp (fun ω ↦ ((ξ - V) t ω r c).im) 2 P :=
    (hξ.2.im_isMultiItoProcess r c).memLp_X t
  have hsub_lp : MemLp (fun ω ↦ (ξ - V) t ω r c) 2 P := by
    have heq : (fun ω ↦ (ξ - V) t ω r c) = fun ω ↦
        (((ξ - V) t ω r c).re : ℂ) + (((ξ - V) t ω r c).im : ℂ) * Complex.I := by
      ext ω; exact (Complex.re_add_im ((ξ - V) t ω r c)).symm
    rw [heq]
    exact (Complex.ofRealCLM.comp_memLp' hre).add
      ((Complex.ofRealCLM.comp_memLp' him).mul_const Complex.I)
  have hadd : (fun ω ↦ ξ t ω r c) = fun ω ↦ (ξ - V) t ω r c + V t ω r c := by
    ext ω; simp
  rw [hadd]
  exact hsub_lp.add (hξ.1.memLp t r c)

/-- Initial-value agreement `ξ 0 =ᵐ[P] ξ₀` for a driven linear matrix Itô solution. -/
theorem IsDrivenLinearMatrixItoSolution.zero_ae_eq [Countable κ]
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hξ : IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ) :
    ξ 0 =ᵐ[P] ξ₀ := by
  filter_upwards [hξ.2.zero_ae_eq hW_cont, hξ.1.zero_ae_eq] with ω hsub hV
  have hsub0 : ξ 0 ω - V 0 ω = ξ₀ ω := hsub
  have hV0 : V 0 ω = 0 := hV
  simpa [hV0] using hsub0

/-- Entrywise integral representation of `IsDrivenLinearMatrixItoSolution`. -/
theorem isDrivenLinearMatrixItoSolution_iff_integral [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {𝒜 : ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {ℬ : ι → ℝ≥0 → Ω → Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {Φ V : ℝ≥0 → Ω → Matrix κ κ ℂ} {ξ₀ : Ω → Matrix κ κ ℂ}
    {ξ : ℝ≥0 → Ω → Matrix κ κ ℂ} :
    IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ ↔
      IsMatrixCenteredL2Martingale ℱ P V ∧
      StronglyMeasurable[ℱ 0] ξ₀ ∧
      (∀ r c : κ, MemLp (fun ω ↦ ξ₀ ω r c) 2 P) ∧
      IsStronglyPredictable ℱ ξ ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ ξ t ω)) ∧
      (∀ (t : ℝ≥0) (r c : κ), MemLp (fun ω ↦ ξ t ω r c) 2 P) ∧
      (∀ r c : κ,
        BrownianIntegrable ℱ P (fun s ω ↦ ((𝒜 s ω (ξ s ω) + Φ s ω) r c).re) ∧
        BrownianIntegrable ℱ P (fun s ω ↦ ((𝒜 s ω (ξ s ω) + Φ s ω) r c).im) ∧
        (∀ j : ι, BrownianIntegrable ℱ P (fun s ω ↦ (ℬ j s ω (ξ s ω) r c).re)) ∧
        (∀ j : ι, BrownianIntegrable ℱ P (fun s ω ↦ (ℬ j s ω (ξ s ω) r c).im))) ∧
      (∀ (t : ℝ≥0) (r c : κ),
        (fun ω ↦ (ξ t ω r c).re) =ᵐ[P] fun ω ↦
          (ξ₀ ω r c).re +
          (∫ s in Set.Ioc 0 t, ((𝒜 s ω (ξ s ω) + Φ s ω) r c).re ∂nnvolume) +
          (∑ j : ι, (hW j).itoIntegral (fun s ω' ↦ (ℬ j s ω' (ξ s ω') r c).re) t ω) +
          (V t ω r c).re) ∧
      (∀ (t : ℝ≥0) (r c : κ),
        (fun ω ↦ (ξ t ω r c).im) =ᵐ[P] fun ω ↦
          (ξ₀ ω r c).im +
          (∫ s in Set.Ioc 0 t, ((𝒜 s ω (ξ s ω) + Φ s ω) r c).im ∂nnvolume) +
          (∑ j : ι, (hW j).itoIntegral (fun s ω' ↦ (ℬ j s ω' (ξ s ω') r c).im) t ω) +
          (V t ω r c).im) := by
  constructor
  · intro hξ
    refine ⟨hξ.1, ?_, ?_, hξ.isStronglyPredictable, hξ.ae_continuous, hξ.memLp, ?_, ?_, ?_⟩
    · rw [stronglyMeasurable_matrix_iff]
      intro r c
      exact ⟨(hξ.2.re_isMultiItoProcess r c).stronglyMeasurable_init,
        (hξ.2.im_isMultiItoProcess r c).stronglyMeasurable_init⟩
    · intro r c
      have hre := (hξ.2.re_isMultiItoProcess r c).memLp_init
      have him := (hξ.2.im_isMultiItoProcess r c).memLp_init
      have heq : (fun ω ↦ ξ₀ ω r c) = fun ω ↦
          ((ξ₀ ω r c).re : ℂ) + ((ξ₀ ω r c).im : ℂ) * Complex.I := by
        ext ω; exact (Complex.re_add_im (ξ₀ ω r c)).symm
      rw [heq]
      exact (Complex.ofRealCLM.comp_memLp' hre).add
        ((Complex.ofRealCLM.comp_memLp' him).mul_const Complex.I)
    · intro r c
      exact ⟨(hξ.2.re_isMultiItoProcess r c).brownianIntegrable_drift,
        (hξ.2.im_isMultiItoProcess r c).brownianIntegrable_drift,
        fun j ↦ (hξ.2.re_isMultiItoProcess r c).brownianIntegrable_diff j,
        fun j ↦ (hξ.2.im_isMultiItoProcess r c).brownianIntegrable_diff j⟩
    · intro t r c
      filter_upwards [(hξ.2.re_isMultiItoProcess r c).ae_eq t] with ω hω
      have hsub : (ξ t ω r c).re - (V t ω r c).re =
          (ξ₀ ω r c).re +
          (∫ s in Set.Ioc 0 t, ((𝒜 s ω (ξ s ω) + Φ s ω) r c).re ∂nnvolume) +
          ∑ j : ι, (hW j).itoIntegral (fun s ω' ↦ (ℬ j s ω' (ξ s ω') r c).re) t ω := hω
      linarith
    · intro t r c
      filter_upwards [(hξ.2.im_isMultiItoProcess r c).ae_eq t] with ω hω
      have hsub : (ξ t ω r c).im - (V t ω r c).im =
          (ξ₀ ω r c).im +
          (∫ s in Set.Ioc 0 t, ((𝒜 s ω (ξ s ω) + Φ s ω) r c).im ∂nnvolume) +
          ∑ j : ι, (hW j).itoIntegral (fun s ω' ↦ (ℬ j s ω' (ξ s ω') r c).im) t ω := hω
      linarith
  · rintro ⟨hV, h0_sm, h0_lp, hξ_pred, hξ_cont, hξ_lp, hbi, hre, him⟩
    refine ⟨hV, fun r c ↦ ?_⟩
    have hsub_pred : IsStronglyPredictable ℱ (ξ - V) := hξ_pred.sub hV.isStronglyPredictable
    have hsub_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (ξ - V) t ω) := by
      filter_upwards [hξ_cont, hV.ae_continuous] with ω hωξ hωV
      exact hωξ.sub hωV
    refine ⟨?_, ?_⟩
    · rw [isMultiItoProcess_iff]
      refine ⟨?_, ?_, ?_, ?_, fun t ↦ ?_, (hbi r c).1, (hbi r c).2.2.1, fun t ↦ ?_⟩
      · exact Complex.continuous_re.comp_stronglyMeasurable
          ((continuous_apply c).comp_stronglyMeasurable
            ((continuous_apply r).comp_stronglyMeasurable h0_sm))
      · exact Complex.reCLM.comp_memLp' (h0_lp r c)
      · exact Complex.continuous_re.comp_stronglyMeasurable
          ((continuous_apply c).comp_stronglyMeasurable
            ((continuous_apply r).comp_stronglyMeasurable hsub_pred))
      · filter_upwards [hsub_cont] with ω hω
        exact Complex.continuous_re.comp ((continuous_apply c).comp ((continuous_apply r).comp hω))
      · exact Complex.reCLM.comp_memLp' ((hξ_lp t r c).sub (hV.memLp t r c))
      · filter_upwards [hre t r c] with ω hω
        simp only [Pi.sub_apply, Matrix.sub_apply, Complex.sub_re] at hω ⊢
        linarith
    · rw [isMultiItoProcess_iff]
      refine ⟨?_, ?_, ?_, ?_, fun t ↦ ?_, (hbi r c).2.1, (hbi r c).2.2.2, fun t ↦ ?_⟩
      · exact Complex.continuous_im.comp_stronglyMeasurable
          ((continuous_apply c).comp_stronglyMeasurable
            ((continuous_apply r).comp_stronglyMeasurable h0_sm))
      · exact Complex.imCLM.comp_memLp' (h0_lp r c)
      · exact Complex.continuous_im.comp_stronglyMeasurable
          ((continuous_apply c).comp_stronglyMeasurable
            ((continuous_apply r).comp_stronglyMeasurable hsub_pred))
      · filter_upwards [hsub_cont] with ω hω
        exact Complex.continuous_im.comp ((continuous_apply c).comp ((continuous_apply r).comp hω))
      · exact Complex.imCLM.comp_memLp' ((hξ_lp t r c).sub (hV.memLp t r c))
      · filter_upwards [him t r c] with ω hω
        simp only [Pi.sub_apply, Matrix.sub_apply, Complex.sub_im] at hω ⊢
        linarith

/-- When the external martingale perturbation `V` is zero, `IsDrivenLinearMatrixItoSolution`
produces an `IsMatrixMultiItoProcess`. -/
theorem IsDrivenLinearMatrixItoSolution.isMatrixMultiItoProcess_of_V_zero
    (hξ : IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ 0 ξ₀ ξ) :
    IsMatrixMultiItoProcess ℱ W P hW ξ ξ₀
      (fun s ω ↦ 𝒜 s ω (ξ s ω) + Φ s ω)
      (fun j s ω ↦ ℬ j s ω (ξ s ω)) := by
  simpa using hξ.2

/-- Expected trace identity along a driven linear matrix Itô solution:
`E[Tr(ξ_t)] = E[Tr(ξ_0)] + ∫_0^t E[Tr(𝒜_s(ξ_s) + Φ_s)] ds`. -/
theorem IsDrivenLinearMatrixItoSolution.integral_trace_eq [Fintype κ] [IsProbabilityMeasure P]
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hξ : IsDrivenLinearMatrixItoSolution ℱ W P hW 𝒜 ℬ Φ V ξ₀ ξ) (t : ℝ≥0) :
    ∫ ω, (ξ t ω).trace ∂P =
      (∫ ω, (ξ₀ ω).trace ∂P) +
        ∫ s in Set.Ioc 0 t, (∫ ω, (𝒜 s ω (ξ s ω) + Φ s ω).trace ∂P) ∂nnvolume := by
  have hi_ξ : Integrable (fun ω ↦ (ξ t ω).trace) P := by
    simp only [Matrix.trace, Matrix.diag]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (hξ.memLp t k k).integrable (by norm_num)
  have hi_V : Integrable (fun ω ↦ (V t ω).trace) P := by
    simp only [Matrix.trace, Matrix.diag]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (hξ.1.memLp t k k).integrable (by norm_num)
  have hsub_eq := hξ.2.integral_trace_eq hW_cont t
  have hV_eq := hξ.1.integral_trace_eq t
  have hsplit : (∫ ω, ((ξ - V) t ω).trace ∂P) =
      (∫ ω, (ξ t ω).trace ∂P) - ∫ ω, (V t ω).trace ∂P := by
    have heq : (fun ω ↦ ((ξ - V) t ω).trace) =
        fun ω ↦ (ξ t ω).trace - (V t ω).trace := by
      ext ω; simp [Matrix.trace_sub]
    rw [heq, integral_sub hi_ξ hi_V]
  rw [hsplit, hV_eq, sub_zero] at hsub_eq
  exact hsub_eq

end DrivenLinearProps

/-- A `Matrix κ κ ℂ`-valued process `ξ` solves the multi-channel linearised homodyne Belavkin
filtering SDE around a reference process `γ` driven by `(W j)_{j ∈ ι}` with Hamiltonian `H`,
jump operators `L`, drift forcing `Φ`, continuous centered `L²` martingale perturbation `V`, and
initial datum `ξ₀` when `ξ` is an `IsDrivenLinearMatrixItoSolution` with drift operator
`belavkinDriftLinearMap (H s ω) L` and diffusion operators
`homodyneInnovationDeriv (L j) (γ s ω)`. -/
@[expose] def IsLinearisedBelavkinSolution [Fintype κ]
    (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (H : ℝ≥0 → Ω → Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ)
    (γ Φ V : ℝ≥0 → Ω → Matrix κ κ ℂ) (ξ₀ : Ω → Matrix κ κ ℂ)
    (ξ : ℝ≥0 → Ω → Matrix κ κ ℂ) : Prop :=
  IsDrivenLinearMatrixItoSolution ℱ W P hW
    (fun s ω ↦ belavkinDriftLinearMap (H s ω) L)
    (fun j s ω ↦ homodyneInnovationDeriv (L j) (γ s ω))
    Φ V ξ₀ ξ

/-- Definitional unfolding of `PaperLib.QuantumInformation.IsLinearisedBelavkinSolution`. -/
theorem isLinearisedBelavkinSolution_def [Fintype κ]
    (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (H : ℝ≥0 → Ω → Matrix κ κ ℂ) (L : ι → Matrix κ κ ℂ)
    (γ Φ V : ℝ≥0 → Ω → Matrix κ κ ℂ) (ξ₀ : Ω → Matrix κ κ ℂ)
    (ξ : ℝ≥0 → Ω → Matrix κ κ ℂ) :
    IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ =
      IsDrivenLinearMatrixItoSolution ℱ W P hW
        (fun s ω ↦ belavkinDriftLinearMap (H s ω) L)
        (fun j s ω ↦ homodyneInnovationDeriv (L j) (γ s ω))
        Φ V ξ₀ ξ := rfl

/-- Characterization of `PaperLib.QuantumInformation.IsLinearisedBelavkinSolution`. -/
theorem isLinearisedBelavkinSolution_iff [Fintype κ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {H : ℝ≥0 → Ω → Matrix κ κ ℂ} {L : ι → Matrix κ κ ℂ}
    {γ Φ V : ℝ≥0 → Ω → Matrix κ κ ℂ} {ξ₀ : Ω → Matrix κ κ ℂ}
    {ξ : ℝ≥0 → Ω → Matrix κ κ ℂ} :
    IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ ↔
      IsDrivenLinearMatrixItoSolution ℱ W P hW
        (fun s ω ↦ belavkinDriftLinearMap (H s ω) L)
        (fun j s ω ↦ homodyneInnovationDeriv (L j) (γ s ω))
        Φ V ξ₀ ξ := Iff.rfl

section LinearisedProps

variable [Fintype κ] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {H : ℝ≥0 → Ω → Matrix κ κ ℂ} {L : ι → Matrix κ κ ℂ}
  {γ Φ V : ℝ≥0 → Ω → Matrix κ κ ℂ} {ξ₀ : Ω → Matrix κ κ ℂ}
  {ξ : ℝ≥0 → Ω → Matrix κ κ ℂ}

/-- Underlying `IsDrivenLinearMatrixItoSolution` witness for a linearised Belavkin solution. -/
theorem IsLinearisedBelavkinSolution.isDrivenLinearMatrixItoSolution
    (hξ : IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ) :
    IsDrivenLinearMatrixItoSolution ℱ W P hW
      (fun s ω ↦ belavkinDriftLinearMap (H s ω) L)
      (fun j s ω ↦ homodyneInnovationDeriv (L j) (γ s ω))
      Φ V ξ₀ ξ := hξ

/-- Extract the centered `L²` matrix martingale hypothesis on `V`. -/
theorem IsLinearisedBelavkinSolution.isMatrixCenteredL2Martingale
    (hξ : IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ) :
    IsMatrixCenteredL2Martingale ℱ P V := hξ.1

/-- Strong `ℱ`-predictability of a linearised Belavkin solution. -/
theorem IsLinearisedBelavkinSolution.isStronglyPredictable
    (hξ : IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ) :
    IsStronglyPredictable ℱ ξ :=
  IsDrivenLinearMatrixItoSolution.isStronglyPredictable hξ

/-- Strong `ℱ`-adaptedness of a linearised Belavkin solution. -/
theorem IsLinearisedBelavkinSolution.stronglyAdapted
    (hξ : IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ) :
    StronglyAdapted ℱ ξ :=
  IsDrivenLinearMatrixItoSolution.stronglyAdapted hξ

/-- Sample-path continuity of a linearised Belavkin solution. -/
theorem IsLinearisedBelavkinSolution.ae_continuous
    (hξ : IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ ξ t ω) :=
  IsDrivenLinearMatrixItoSolution.ae_continuous hξ

/-- Pointwise-in-time entrywise `L²(P)` membership of a linearised Belavkin solution. -/
theorem IsLinearisedBelavkinSolution.memLp
    (hξ : IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ) (t : ℝ≥0) (r c : κ) :
    MemLp (fun ω ↦ ξ t ω r c) 2 P :=
  IsDrivenLinearMatrixItoSolution.memLp hξ t r c

/-- At time `0`, a linearised Belavkin solution agrees `P`-almost everywhere with `ξ₀`. -/
theorem IsLinearisedBelavkinSolution.zero_ae_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hξ : IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ) :
    ξ 0 =ᵐ[P] ξ₀ :=
  IsDrivenLinearMatrixItoSolution.zero_ae_eq hW_cont hξ

/-- When the external martingale perturbation `V` is zero, `IsLinearisedBelavkinSolution`
produces an `IsMatrixMultiItoProcess` driven by `(W j)_{j ∈ ι}`. -/
theorem IsLinearisedBelavkinSolution.isMatrixMultiItoProcess_of_V_zero
    (hξ : IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ 0 ξ₀ ξ) :
    IsMatrixMultiItoProcess ℱ W P hW ξ ξ₀
      (fun s ω ↦ belavkinDrift (H s ω) L (ξ s ω) + Φ s ω)
      (fun j s ω ↦ homodyneInnovationDeriv (L j) (γ s ω) (ξ s ω)) :=
  IsDrivenLinearMatrixItoSolution.isMatrixMultiItoProcess_of_V_zero hξ

/-- Expected trace evolution along a linearised Belavkin solution:
`E[Tr(ξ_t)] = E[Tr(ξ_0)] + ∫_0^t E[Tr(Φ_s)] ds`. -/
theorem IsLinearisedBelavkinSolution.integral_trace_eq [IsProbabilityMeasure P]
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hξ : IsLinearisedBelavkinSolution ℱ W P hW H L γ Φ V ξ₀ ξ) (t : ℝ≥0) :
    ∫ ω, (ξ t ω).trace ∂P =
      (∫ ω, (ξ₀ ω).trace ∂P) +
        ∫ s in Set.Ioc 0 t, (∫ ω, (Φ s ω).trace ∂P) ∂nnvolume := by
  rw [IsDrivenLinearMatrixItoSolution.integral_trace_eq hW_cont hξ t]
  simp only [belavkinDriftLinearMap_apply, Matrix.trace_add, trace_belavkinDrift, zero_add]

end LinearisedProps

end LinearisedBelavkin

/-! ### 5. Non-Vacuity and Sharpness Sanity Check -/

section SanityExample

-- Stationary qubit `Fin 2` density-matrix checks for the Hartree–Lindblad ODE, the multi-channel
-- Belavkin filtering SDE, and the linearised Belavkin SDE (plus initial-datum separation).
example :
    (∃ (H L : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
        (η₀ : Matrix (Fin 2) (Fin 2) ℂ),
        H.IsHermitian ∧ H ≠ 0 ∧ L.IsHermitian ∧ L ≠ 0 ∧
        A.IsHermitian ∧ IsExchangeSymmetricKernel A ∧ A ≠ 0 ∧
        IsDensityMatrix η₀ ∧
        IsHartreeLindbladSolution H L A η₀ (fun _ ↦ η₀) ∧
        ¬ IsHartreeLindbladSolution H L A 0 (fun _ ↦ η₀)) ∧
      (∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (Γ₀ M : Matrix (Fin 2) (Fin 2) ℂ),
        H.IsHermitian ∧ H ≠ 0 ∧ IsDensityMatrix Γ₀ ∧ M ≠ Γ₀ ∧
        IsMultiChannelBelavkinSolution (multiWienerFiltration (Fin 2))
          (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
          (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j)
          (fun _ _ ↦ H) (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
          (fun _ ↦ Γ₀) (fun _ _ ↦ Γ₀) ∧
        ¬ IsMultiChannelBelavkinSolution (multiWienerFiltration (Fin 2))
          (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
          (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j)
          (fun _ _ ↦ H) (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
          (fun _ ↦ Γ₀) (fun _ _ ↦ M) ∧
        IsLinearisedBelavkinSolution (multiWienerFiltration (Fin 2))
          (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
          (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j)
          (fun _ _ ↦ H) (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
          (fun _ _ ↦ Γ₀) 0 0 (fun _ ↦ Γ₀) (fun _ _ ↦ Γ₀) ∧
        ¬ IsMatrixCenteredL2Martingale (multiWienerFiltration (Fin 2))
          (multiWienerMeasure (Fin 2)) (fun _ _ ↦ Γ₀)) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
  let η₀ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hH_herm : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH_ne : H ≠ 0 := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [H] at h0
  have hL_herm : L.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  have hL_ne : L ≠ 0 := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [L] at h0
  have hA_herm : A.IsHermitian := Matrix.isHermitian_one
  have hA_symm : IsExchangeSymmetricKernel A := by
    refine ⟨fun x y x' y' ↦ ?_, fun x y x' y' ↦ ?_⟩
    · simp only [A, Matrix.one_apply, Prod.mk.injEq]
      simp only [and_comm]
    · simp only [A, Matrix.one_apply, Prod.mk.injEq]
      simp only [eq_comm]
  have hA_ne : A ≠ 0 := one_ne_zero
  have hη₀_dm : IsDensityMatrix η₀ := by
    refine ⟨?_, ?_⟩
    · exact (Matrix.PosSemidef.one).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · simp [η₀, Complex.real_smul]
  have hL_sq : Lᴴ * L = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hL_mul_self : L * Lᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hrhs_zero : hartreeLindbladRHS H L A η₀ = 0 := by
    have hcomm :
        (H + bipartiteMeanFieldOp A η₀) * η₀ - η₀ * (H + bipartiteMeanFieldOp A η₀) = 0 := by
      dsimp only [η₀]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self]
    have hdiss : singleLindbladian L η₀ = 0 := by
      rw [singleLindbladian_apply]
      simp only [η₀, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        hL_mul_self, hL_sq]
      ext i j; simp; ring
    rw [hartreeLindbladRHS_def, hcomm, hdiss, smul_zero, add_zero]
  have hη₀_sol : IsHartreeLindbladSolution H L A η₀ (fun _ ↦ η₀) := by
    refine ⟨rfl, fun t r c ↦ ?_⟩
    rw [hrhs_zero, Matrix.zero_apply]
    exact hasDerivWithinAt_const (t : ℝ) (Set.Ici (0 : ℝ)) (η₀ r c)
  have hη₀_ne : η₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [η₀, Complex.real_smul] at h0
  have hη₀_not_sol : ¬ IsHartreeLindbladSolution H L A 0 (fun _ ↦ η₀) := by
    intro h
    exact hη₀_ne h.1
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let W := multiWienerCoord (κ := Fin 2)
  let hW := fun j : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) j
  have hW_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hdrift_zero : belavkinDrift H (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) η₀ = 0 := by
    have hcomm : H * η₀ - η₀ * H = 0 := by
      dsimp only [η₀]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self]
    have hlind : lindbladian (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) η₀ = 0 := by
      simp [lindbladian_apply]
    rw [belavkinDrift_def, hcomm, hlind, smul_zero, add_zero]
  have hdiff_zero : homodyneInnovationOp (0 : Matrix (Fin 2) (Fin 2) ℂ) η₀ = 0 := by
    ext i j'
    simp [homodyneInnovationOp_apply]
  have hconst_ito : IsMatrixMultiItoProcess ℱ W P hW
      (fun _ _ ↦ η₀) (fun _ ↦ η₀) 0 0 :=
    IsMatrixMultiItoProcess.const hW_cont η₀
  have hbel_sol : IsMultiChannelBelavkinSolution ℱ W P hW
      (fun _ _ ↦ H) (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (fun _ ↦ η₀) (fun _ _ ↦ η₀) := by
    rw [isMultiChannelBelavkinSolution_iff]
    intro r c
    refine ⟨?_, ?_⟩
    · simpa only [Pi.zero_apply, hdrift_zero, hdiff_zero, Matrix.zero_apply, Complex.zero_re] using
        (hconst_ito r c).1
    · simpa only [Pi.zero_apply, hdrift_zero, hdiff_zero, Matrix.zero_apply, Complex.zero_im] using
        (hconst_ito r c).2
  have hbel_not_sol : ¬ IsMultiChannelBelavkinSolution ℱ W P hW
      (fun _ _ ↦ H) (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (fun _ ↦ η₀) (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro h
    have hz := h.zero_ae_eq hW_cont
    obtain ⟨ω, hω⟩ := hz.exists
    exact hη₀_ne hω.symm
  have hlin_sol : IsLinearisedBelavkinSolution ℱ W P hW
      (fun _ _ ↦ H) (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (fun _ _ ↦ η₀) 0 0 (fun _ ↦ η₀) (fun _ _ ↦ η₀) := by
    refine ⟨isMatrixCenteredL2Martingale_zero ℱ P, fun r c ↦ ?_⟩
    have hderiv_zero : homodyneInnovationDeriv (0 : Matrix (Fin 2) (Fin 2) ℂ) η₀ η₀ = 0 := by
      ext i j'
      simp [homodyneInnovationDeriv_apply]
    refine ⟨?_, ?_⟩
    · simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, belavkinDriftLinearMap_apply,
        hdrift_zero, add_zero, hderiv_zero, Matrix.zero_apply, Complex.zero_re] using
        (hconst_ito r c).1
    · simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, belavkinDriftLinearMap_apply,
        hdrift_zero, add_zero, hderiv_zero, Matrix.zero_apply, Complex.zero_im] using
        (hconst_ito r c).2
  have hmart_not : ¬ IsMatrixCenteredL2Martingale ℱ P (fun _ _ ↦ η₀) := by
    intro h
    have hz := h.zero_ae_eq
    obtain ⟨ω, hω⟩ := hz.exists
    exact hη₀_ne hω
  exact ⟨⟨H, L, A, η₀, hH_herm, hH_ne, hL_herm, hL_ne, hA_herm, hA_symm, hA_ne, hη₀_dm,
    hη₀_sol, hη₀_not_sol⟩,
    ⟨H, η₀, 0, hH_herm, hH_ne, hη₀_dm, hη₀_ne.symm, hbel_sol, hbel_not_sol, hlin_sol, hmart_not⟩⟩

end SanityExample

end PaperLib.QuantumInformation

end
end
