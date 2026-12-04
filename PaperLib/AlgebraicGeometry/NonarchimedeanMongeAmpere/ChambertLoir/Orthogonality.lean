module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Envelope
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily

/-!
# Continuous Plurisubharmonic Potentials and Variational Orthogonality

Defines `cpshSet`, `SatisfiesMetricOrthogonality`, and `SatisfiesPshOrthogonality`, proves the (Lean
with standard axioms) Boucksom–Favre–Jonsson variational orthogonality theorem
`satisfiesMetricOrthogonality_of_tendsto_vol` from `[0, 1]`-interpolation stability, and provides
witnesses on `Spec K` and `𝔸¹_K`.

## Main declarations

- `AlgebraicGeometry.cpshSet`, `mem_cpshSet_iff`: continuous plurisubharmonic potentials.
- `AlgebraicGeometry.SatisfiesMetricOrthogonality`, `SatisfiesPshOrthogonality`: metric and
  plurisubharmonic orthogonality predicates.
- `AlgebraicGeometry.satisfiesMetricOrthogonality_of_isSemipositiveModelMetric`,
  `satisfiesMetricOrthogonality_of_tendsto_vol`: variational orthogonality theorems.
- `AlgebraicGeometry.satisfiesMetricOrthogonality_spec_self`,
  `satisfiesPshOrthogonality_spec_self`, `not_satisfiesMetricOrthogonality_affineLine`: proved in
  standard Lean axioms, base-case and sharpness witnesses.
-/

@[expose] public section

universe u

open CategoryTheory Filter MeasureTheory TopologicalSpace
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal

namespace AlgebraicGeometry

section Orthogonality

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-! #### Continuous Plurisubharmonic Functions and Orthogonality -/

/-- The set `CPSH(X, m₀)` of **continuous `m₀`-plurisubharmonic functions**: continuous functions
`φ ∈ C(X^{\mathrm{an}}, ℝ)` such that `m₀.twist φ` is continuous semipositive. -/
def cpshSet {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m₀ : ContinuousMetric K L) : Set C(X.BerkovichAnalytification K, ℝ) :=
  {φ | IsContinuousSemipositive K (m₀.twist φ)}

/-- Membership in `cpshSet K m₀` holds iff the twisted metric `m₀.twist φ` is continuous
semipositive. -/
@[simp, grind =]
theorem mem_cpshSet_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    {m₀ : ContinuousMetric K L} {φ : C(X.BerkovichAnalytification K, ℝ)} :
    φ ∈ cpshSet K m₀ ↔ IsContinuousSemipositive K (m₀.twist φ) := by rfl

/-- **Metric Orthogonality**: a continuous metric `m` satisfies orthogonality relative to a
Chambert–Loir family `μ` if `m` admits a continuous semipositive envelope `P(m)` and
`∫ (P(m).relPotential m) d(c_1(L, P(m))^{\wedge n}) = 0`. -/
def SatisfiesMetricOrthogonality {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X} (m : ContinuousMetric K L) : Prop :=
  HasContinuousEnvelope K m ∧
    (mongeAmpereMeasure μ (semipositiveEnvelope K m)).integralContinuous
      ((semipositiveEnvelope K m).relPotential m) = 0

/-- Characterization of `SatisfiesMetricOrthogonality` by existence of a continuous semipositive
envelope and vanishing of the Monge–Ampère integral of its relative potential. -/
@[grind =]
theorem satisfiesMetricOrthogonality_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    SatisfiesMetricOrthogonality K μ m ↔
      HasContinuousEnvelope K m ∧
        (mongeAmpereMeasure μ (semipositiveEnvelope K m)).integralContinuous
          ((semipositiveEnvelope K m).relPotential m) = 0 := by rfl

/-- **Plurisubharmonic Orthogonality** for a reference metric `m₀`: every continuous twist
`m₀.twist f` satisfies metric orthogonality. -/
def SatisfiesPshOrthogonality {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X} (m₀ : ContinuousMetric K L) : Prop :=
  ∀ f : C(X.BerkovichAnalytification K, ℝ), SatisfiesMetricOrthogonality K μ (m₀.twist f)

/-- Characterization of `SatisfiesPshOrthogonality` as metric orthogonality for every continuous
twist of the reference metric. -/
@[grind =]
theorem satisfiesPshOrthogonality_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X} (m₀ : ContinuousMetric K L) :
    SatisfiesPshOrthogonality K μ m₀ ↔
      ∀ f : C(X.BerkovichAnalytification K, ℝ),
        SatisfiesMetricOrthogonality K μ (m₀.twist f) := by rfl

variable {K}

/-- Any semipositive model metric trivially satisfies metric orthogonality (`P(m) = m`). -/
theorem satisfiesMetricOrthogonality_of_isSemipositiveModelMetric {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X}
    {m : ContinuousMetric K L} (hm : IsSemipositiveModelMetric K m) :
    SatisfiesMetricOrthogonality K μ m := by
  refine ⟨hasContinuousEnvelope_of_isSemipositiveModelMetric hm, ?_⟩
  rw [semipositiveEnvelope_of_isSemipositiveModelMetric hm,
    ContinuousMetric.relPotential_self, FiniteMeasure.integralContinuous_def]
  simp

/-- **Metric Orthogonality from Relative-Volume Envelope Invariance and Differentiability**: proved
under standard Lean axioms, Boucksom–Favre–Jonsson variational argument via `[0, 1]`-interpolation
stability. -/
theorem satisfiesMetricOrthogonality_of_tendsto_vol {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {n : ℕ} (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X}
    (vol : ContinuousMetric K L → ContinuousMetric K L → ℝ)
    (hvol_env : ∀ m' : ContinuousMetric K L, HasContinuousEnvelope K m' →
      vol m' (semipositiveEnvelope K m') = 0)
    {m : ContinuousMetric K L} (hm : HasContinuousEnvelope K m)
    (hdiff : Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * vol
        ((semipositiveEnvelope K m).twist (ε • (semipositiveEnvelope K m).relPotential m))
        (semipositiveEnvelope K m))
      (𝓝[>] 0)
      (𝓝 ((mongeAmpereMeasure μ (semipositiveEnvelope K m)).integralContinuous
        ((semipositiveEnvelope K m).relPotential m)))) :
    SatisfiesMetricOrthogonality K μ m := by
  refine ⟨hm, ?_⟩
  have hzero_ev : (fun ε : ℝ ↦ ε⁻¹ * vol
      ((semipositiveEnvelope K m).twist (ε • (semipositiveEnvelope K m).relPotential m))
      (semipositiveEnvelope K m)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hv := hvol_env _ (hasContinuousEnvelope_interpolate hm hε0.le hε1.le)
    rw [semipositiveEnvelope_interpolate_eq hm hε0.le hε1.le] at hv
    exact mul_eq_zero_of_right ε⁻¹ hv
  exact tendsto_nhds_unique hdiff (tendsto_const_nhds.congr' hzero_ev.symm)

end Orthogonality

/-- Under standard Lean axioms, witness: on `Spec K` over a nontrivially valued ultrametric field
`K`, every continuous
metric on `𝒪_{Spec K}` satisfies metric orthogonality. -/
theorem satisfiesMetricOrthogonality_spec_self (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (μ : ChambertLoirFamily K (Spec (.of K)) 0)
    (m : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))) :
    SatisfiesMetricOrthogonality K μ m := by
  refine ⟨(hasContinuousEnvelope_spec_self K m).1, ?_⟩
  rw [(hasContinuousEnvelope_spec_self K m).2,
    ContinuousMetric.relPotential_self, FiniteMeasure.integralContinuous_def]
  simp

/-- Under standard Lean axioms, witness: on `Spec K` over a nontrivially valued ultrametric field
`K`, every reference
metric on `𝒪_{Spec K}` satisfies plurisubharmonic orthogonality. -/
theorem satisfiesPshOrthogonality_spec_self (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (μ : ChambertLoirFamily K (Spec (.of K)) 0)
    (m₀ : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))) :
    SatisfiesPshOrthogonality K μ m₀ := fun f ↦
  satisfiesMetricOrthogonality_spec_self K μ (m₀.twist f)

/-- Sharpness (under standard Lean axioms) witness: on the non-proper affine line `𝔸¹_K = Spec
  K[X]`,
no continuous
metric satisfies metric orthogonality because no semipositive model metric (hence no continuous
semipositive envelope) exists. -/
theorem not_satisfiesMetricOrthogonality_affineLine (K : Type u) [NormedField K]
    [IsUltrametricDist K] {n : ℕ}
    (μ : ChambertLoirFamily K (Spec (.of (Polynomial K))) n)
    {L : InvertibleSheaf (Spec (.of (Polynomial K)))} (m : ContinuousMetric K L) :
    ¬ SatisfiesMetricOrthogonality K μ m := fun h ↦ by
  obtain ⟨m₁, hm₁, _⟩ := h.1.1
  obtain ⟨k, _, halg⟩ := (isSemipositiveModelMetric_iff K m₁).mp hm₁
  obtain ⟨𝒳, _, j, h𝒳, _⟩ := (isAlgebraicSemipositiveModelMetric_iff K (m₁.pow k)).mp halg
  exact not_isProperFlatModelOver_affineLine K 𝒳 j h𝒳

end AlgebraicGeometry
