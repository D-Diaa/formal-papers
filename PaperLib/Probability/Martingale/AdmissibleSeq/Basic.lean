module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coherent Distributions on the Unit Square and Admissible Sequences

Foundational definitions and basic properties for coherent Borel probability distributions on the
unit square `[0, 1]^2` (in the sense of Dawid–DeGroot–Mortera and Burdzy–Pal), their conic
representation family `\mathcal{R}`, axial combinatorial support structures, and normalized
positive zero-padded finite sequences (`AdmissibleSeq`).

## Main declarations

- `ProbabilityTheory.CoherentDistribution.UnitSquare`: the unit square `[0, 1]^2` modeled as
  `unitInterval × unitInterval`.
- `ProbabilityTheory.CoherentDistribution.xMarginal`,
  `ProbabilityTheory.CoherentDistribution.yMarginal`: coordinate marginal Borel measures on
  `[0, 1]`, with additivity, scaling, Dirac, and finiteness/probability instances.
- `ProbabilityTheory.CoherentDistribution.IsCoherent`,
  `ProbabilityTheory.CoherentDistribution.coherentSet`,
  `ProbabilityTheory.CoherentDistribution.extremeCoherentSet`: coherent probability distributions
  on `[0, 1]^2` and their extreme points, together with Dirac witnesses at `(0, 0)` and `(1, 1)`
  and a negative witness for the zero measure.
- `ProbabilityTheory.CoherentDistribution.InR`,
  `ProbabilityTheory.CoherentDistribution.Representations`,
  `ProbabilityTheory.CoherentDistribution.UniqueRepresentation`,
  `ProbabilityTheory.CoherentDistribution.MinimalRepresentation`: the representation cone
  `\mathcal{R}` of pairs `(\mu, \nu)` satisfying
  `\int_A (1 - x)\,d\mu^x = \int_A x\,d\nu^x` and
  `\int_B (1 - y)\,d\mu^y = \int_B y\,d\nu^y`.
- `ProbabilityTheory.CoherentDistribution.atomSupport`,
  `ProbabilityTheory.CoherentDistribution.HasFiniteSupport`,
  `ProbabilityTheory.CoherentDistribution.finiteCoherentSet`,
  `ProbabilityTheory.CoherentDistribution.finiteExtremeCoherentSet`: atomic and finite support
  predicates.
- `ProbabilityTheory.CoherentDistribution.IsAxialCycle`,
  `ProbabilityTheory.CoherentDistribution.IsAlternatingCycle`,
  `ProbabilityTheory.CoherentDistribution.quotientFn`,
  `ProbabilityTheory.CoherentDistribution.IsLowerOutPoint`,
  `ProbabilityTheory.CoherentDistribution.IsUpperOutPoint`,
  `ProbabilityTheory.CoherentDistribution.IsCutPoint`,
  `ProbabilityTheory.CoherentDistribution.IsAxialPath`: axial cycles, axial paths, and
  quotient-function point classifications, together with explicit unit-square witnesses.
- `ProbabilityTheory.CoherentDistribution.AdmissibleSeq`,
  `ProbabilityTheory.CoherentDistribution.IsSplit`,
  `ProbabilityTheory.CoherentDistribution.IsPeak`: positive probability sequences padded by zeros
  at both endpoints, local valleys/peaks, explicit length-1 and length-2 witnesses, and existence
  of a peak under distinct adjacent entries.
- `ProbabilityTheory.CoherentDistribution.momentDiff`,
  `ProbabilityTheory.CoherentDistribution.supMomentDiff`: the `\alpha`-th absolute difference
  moment `\mathbb{E}_m |X - Y|^\alpha` and its supremum over coherent distributions.
-/

public section

namespace ProbabilityTheory.CoherentDistribution

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

section Marginals

/-- The unit square `[0, 1]^2` as the product of two copies of `unitInterval`. -/
abbrev UnitSquare : Type := unitInterval × unitInterval

/-- First-coordinate marginal measure `\mu^x(A) = \mu(A \times [0, 1])` on `[0, 1]`. -/
@[expose] noncomputable def xMarginal (μ : Measure UnitSquare) : Measure unitInterval :=
  μ.map Prod.fst

/-- Second-coordinate marginal measure `\mu^y(B) = \mu([0, 1] \times B)` on `[0, 1]`. -/
@[expose] noncomputable def yMarginal (μ : Measure UnitSquare) : Measure unitInterval :=
  μ.map Prod.snd

theorem xMarginal_def (μ : Measure UnitSquare) : xMarginal μ = μ.map Prod.fst := by rfl

theorem yMarginal_def (μ : Measure UnitSquare) : yMarginal μ = μ.map Prod.snd := by rfl

@[simp]
theorem xMarginal_apply (μ : Measure UnitSquare) {A : Set unitInterval} (hA : MeasurableSet A) :
    xMarginal μ A = μ (A ×ˢ univ) := by
  rw [xMarginal_def, Measure.map_apply measurable_fst hA]
  congr 1 with ⟨x, y⟩
  simp

@[simp]
theorem yMarginal_apply (μ : Measure UnitSquare) {B : Set unitInterval} (hB : MeasurableSet B) :
    yMarginal μ B = μ (univ ×ˢ B) := by
  rw [yMarginal_def, Measure.map_apply measurable_snd hB]
  congr 1 with ⟨x, y⟩
  simp

instance instIsFiniteMeasure_xMarginal (μ : Measure UnitSquare) [IsFiniteMeasure μ] :
    IsFiniteMeasure (xMarginal μ) :=
  Measure.isFiniteMeasure_map μ Prod.fst

instance instIsFiniteMeasure_yMarginal (μ : Measure UnitSquare) [IsFiniteMeasure μ] :
    IsFiniteMeasure (yMarginal μ) :=
  Measure.isFiniteMeasure_map μ Prod.snd

instance instIsProbabilityMeasure_xMarginal (μ : Measure UnitSquare) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (xMarginal μ) :=
  ⟨by rw [xMarginal_apply _ MeasurableSet.univ, univ_prod_univ, measure_univ]⟩

instance instIsProbabilityMeasure_yMarginal (μ : Measure UnitSquare) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (yMarginal μ) :=
  ⟨by rw [yMarginal_apply _ MeasurableSet.univ, univ_prod_univ, measure_univ]⟩

@[simp]
theorem xMarginal_zero : xMarginal 0 = 0 := by
  simp [xMarginal_def]

@[simp]
theorem yMarginal_zero : yMarginal 0 = 0 := by
  simp [yMarginal_def]

@[simp]
theorem xMarginal_add (μ ν : Measure UnitSquare) :
    xMarginal (μ + ν) = xMarginal μ + xMarginal ν := by
  rw [xMarginal_def, xMarginal_def, xMarginal_def]
  exact Measure.map_add _ _ measurable_fst

@[simp]
theorem yMarginal_add (μ ν : Measure UnitSquare) :
    yMarginal (μ + ν) = yMarginal μ + yMarginal ν := by
  rw [yMarginal_def, yMarginal_def, yMarginal_def]
  exact Measure.map_add _ _ measurable_snd

@[simp]
theorem xMarginal_smul (c : ℝ≥0∞) (μ : Measure UnitSquare) :
    xMarginal (c • μ) = c • xMarginal μ := by
  rw [xMarginal_def, xMarginal_def]
  exact Measure.map_smul _ measurable_fst.aemeasurable

@[simp]
theorem yMarginal_smul (c : ℝ≥0∞) (μ : Measure UnitSquare) :
    yMarginal (c • μ) = c • yMarginal μ := by
  rw [yMarginal_def, yMarginal_def]
  exact Measure.map_smul _ measurable_snd.aemeasurable

theorem xMarginal_univ (μ : Measure UnitSquare) : xMarginal μ univ = μ univ := by
  rw [xMarginal_apply _ MeasurableSet.univ, univ_prod_univ]

theorem yMarginal_univ (μ : Measure UnitSquare) : yMarginal μ univ = μ univ := by
  rw [yMarginal_apply _ MeasurableSet.univ, univ_prod_univ]

@[simp]
theorem xMarginal_dirac (p : UnitSquare) : xMarginal (Measure.dirac p) = Measure.dirac p.1 := by
  rw [xMarginal_def, Measure.map_dirac p]

@[simp]
theorem yMarginal_dirac (p : UnitSquare) : yMarginal (Measure.dirac p) = Measure.dirac p.2 := by
  rw [yMarginal_def, Measure.map_dirac p]

end Marginals

section CoherentDistributions

/-- A Borel probability measure `m` on `[0, 1]^2` is *coherent* if it is the joint law of
`(X, Y)` on some probability space `(\Omega, \mathcal{F}, \mathbb{P})` such that
`X = \mathbb{P}(E \mid \mathcal{G})` and `Y = \mathbb{P}(E \mid \mathcal{H})` almost surely
for some event `E \in \mathcal{F}` and sub-`\sigma`-algebras `\mathcal{G}, \mathcal{H} \le
\mathcal{F}`. -/
@[expose] def IsCoherent (m : Measure UnitSquare) : Prop :=
  IsProbabilityMeasure m ∧
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (_ : IsProbabilityMeasure P)
    (mG mH : MeasurableSpace Ω) (_ : mG ≤ mΩ) (_ : mH ≤ mΩ)
    (E : Set Ω) (_ : MeasurableSet[mΩ] E)
    (X Y : Ω → unitInterval),
    Measurable[mΩ] X ∧ Measurable[mΩ] Y ∧
    HasLaw (fun ω ↦ (X ω, Y ω)) m P ∧
    ((fun ω ↦ (X ω : ℝ)) =ᵐ[P] P[E.indicator (fun _ ↦ (1 : ℝ)) | mG]) ∧
    ((fun ω ↦ (Y ω : ℝ)) =ᵐ[P] P[E.indicator (fun _ ↦ (1 : ℝ)) | mH])

theorem IsCoherent.isProbabilityMeasure {m : Measure UnitSquare} (hm : IsCoherent m) :
    IsProbabilityMeasure m :=
  hm.1

/-- The class `\mathcal{C}` of all coherent distributions on `[0, 1]^2`. -/
@[expose] def coherentSet : Set (Measure UnitSquare) :=
  {m | IsCoherent m}

@[simp]
theorem mem_coherentSet_iff {m : Measure UnitSquare} : m ∈ coherentSet ↔ IsCoherent m :=
  Iff.rfl

/-- The family `\mathcal{R}` of pairs `(\mu, \nu)` of finite nonnegative Borel measures on
`[0, 1]^2` satisfying `\int_A (1 - x)\,d\mu^x = \int_A x\,d\nu^x` and
`\int_B (1 - y)\,d\mu^y = \int_B y\,d\nu^y` for all Borel subsets `A, B \subseteq [0, 1]`. -/
@[expose] def InR (μ ν : Measure UnitSquare) : Prop :=
  IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
  (∀ A : Set unitInterval, MeasurableSet A →
    ∫ x in A, (1 - (x : ℝ)) ∂(xMarginal μ) = ∫ x in A, (x : ℝ) ∂(xMarginal ν)) ∧
  (∀ B : Set unitInterval, MeasurableSet B →
    ∫ y in B, (1 - (y : ℝ)) ∂(yMarginal μ) = ∫ y in B, (y : ℝ) ∂(yMarginal ν))

/-- The set `\mathcal{R}(m) = \{(\mu, \nu) \in \mathcal{R} : m = \mu + \nu\}` of
representations of a coherent distribution `m`. -/
@[expose] def Representations (m : Measure UnitSquare) :
    Set (Measure UnitSquare × Measure UnitSquare) :=
  {p | InR p.1 p.2 ∧ m = p.1 + p.2}

@[simp]
theorem mem_representations_iff {m μ ν : Measure UnitSquare} :
    (μ, ν) ∈ Representations m ↔ InR μ ν ∧ m = μ + ν :=
  Iff.rfl

/-- A representation `(\mu, \nu) \in \mathcal{R}(m)` is *unique* if every
`(\tilde{\mu}, \tilde{\nu}) \in \mathcal{R}(m)` satisfies `\tilde{\mu} = \mu` and
`\tilde{\nu} = \nu`. -/
@[expose] def UniqueRepresentation (m μ ν : Measure UnitSquare) : Prop :=
  (μ, ν) ∈ Representations m ∧
  ∀ μ' ν' : Measure UnitSquare, (μ', ν') ∈ Representations m → μ' = μ ∧ ν' = ν

/-- A pair `(\mu, \nu) \in \mathcal{R}` is *minimal* if every
`(\tilde{\mu}, \tilde{\nu}) \in \mathcal{R}` with `\tilde{\mu} \le \mu` and
`\tilde{\nu} \le \nu` is of the form `\alpha \cdot (\mu, \nu)` for some `\alpha \in [0, 1]`. -/
@[expose] def MinimalRepresentation (μ ν : Measure UnitSquare) : Prop :=
  InR μ ν ∧
  ∀ μ' ν' : Measure UnitSquare, InR μ' ν' → μ' ≤ μ → ν' ≤ ν →
    ∃ α : unitInterval,
      μ' = ENNReal.ofReal (α : ℝ) • μ ∧ ν' = ENNReal.ofReal (α : ℝ) • ν

/-- The set `\mathrm{ext}(\mathcal{C})` of extreme points of `\mathcal{C}` (with respect to
extended nonnegative scalar weights in `ℝ≥0∞`). -/
@[expose] noncomputable def extremeCoherentSet : Set (Measure UnitSquare) :=
  coherentSet.extremePoints ℝ≥0∞

theorem extremeCoherentSet_def :
    extremeCoherentSet = coherentSet.extremePoints ℝ≥0∞ := rfl

/-- The Dirac measure at `(0, 0)` is coherent (realized by the empty event on a one-point space). -/
theorem isCoherent_dirac_zero :
    IsCoherent (Measure.dirac ((0 : unitInterval), (0 : unitInterval))) := by
  refine ⟨inferInstance, Unit, ⊤, Measure.dirac (), inferInstance, ⊤, ⊤, le_rfl, le_rfl,
    ∅, MeasurableSet.empty, fun _ ↦ 0, fun _ ↦ 0, measurable_const, measurable_const, ?_, ?_, ?_⟩
  · refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
  · simp
  · simp

/-- The Dirac measure at `(1, 1)` is coherent (realized by the full event on a one-point space). -/
theorem isCoherent_dirac_one :
    IsCoherent (Measure.dirac ((1 : unitInterval), (1 : unitInterval))) := by
  refine ⟨inferInstance, Unit, ⊤, Measure.dirac (), inferInstance, ⊤, ⊤, le_rfl, le_rfl,
    univ, MeasurableSet.univ, fun _ ↦ 1, fun _ ↦ 1, measurable_const, measurable_const, ?_, ?_, ?_⟩
  · refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
  · simp [condExp_const]
  · simp [condExp_const]

/-- The zero measure is not coherent (it is not a probability measure). -/
theorem not_isCoherent_zero : ¬ IsCoherent (0 : Measure UnitSquare) := by
  intro h
  have h1 : (0 : Measure UnitSquare) univ = 1 := h.isProbabilityMeasure.measure_univ
  simp at h1

/-- The pair `(δ_{(1,1)}, 0)` belongs to `\mathcal{R}`. -/
theorem inR_dirac_one_zero :
    InR (Measure.dirac ((1 : unitInterval), (1 : unitInterval))) 0 := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩ <;> intro A hA
  · classical
    rw [xMarginal_dirac, xMarginal_zero, Measure.restrict_zero, integral_zero_measure,
      setIntegral_dirac]
    simp
  · classical
    rw [yMarginal_dirac, yMarginal_zero, Measure.restrict_zero, integral_zero_measure,
      setIntegral_dirac]
    simp

/-- The pair `(0, δ_{(0,0)})` belongs to `\mathcal{R}`. -/
theorem inR_zero_dirac_zero :
    InR 0 (Measure.dirac ((0 : unitInterval), (0 : unitInterval))) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩ <;> intro A hA
  · classical
    rw [xMarginal_zero, xMarginal_dirac, Measure.restrict_zero, integral_zero_measure,
      setIntegral_dirac]
    simp
  · classical
    rw [yMarginal_zero, yMarginal_dirac, Measure.restrict_zero, integral_zero_measure,
      setIntegral_dirac]
    simp

end CoherentDistributions

section SupportAndAxialGeometry

/-- The set of atomic support points `\{p : \eta(\{p\}) \ne 0\}` of a measure `\eta`. -/
@[expose] def atomSupport {α : Type*} [MeasurableSpace α] (η : Measure α) : Set α :=
  {p | η {p} ≠ 0}

@[simp]
theorem mem_atomSupport_iff {α : Type*} [MeasurableSpace α] {η : Measure α} {p : α} :
    p ∈ atomSupport η ↔ η {p} ≠ 0 :=
  Iff.rfl

@[simp]
theorem atomSupport_zero {α : Type*} [MeasurableSpace α] :
    atomSupport (0 : Measure α) = ∅ := by
  ext p; simp

theorem atomSupport_add {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    atomSupport (μ + ν) = atomSupport μ ∪ atomSupport ν := by
  ext p
  simp only [mem_atomSupport_iff, add_apply, mem_union, ne_eq, add_eq_zero, not_and_or]

/-- A measure `\eta` has *finite support* if it is concentrated on a finite subset. -/
@[expose] def HasFiniteSupport {α : Type*} [MeasurableSpace α] (η : Measure α) : Prop :=
  ∃ S : Finset α, η (↑S)ᶜ = 0

theorem hasFiniteSupport_zero {α : Type*} [MeasurableSpace α] :
    HasFiniteSupport (0 : Measure α) :=
  ⟨∅, by simp⟩

theorem hasFiniteSupport_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : α) : HasFiniteSupport (Measure.dirac p) :=
  ⟨{p}, by simp [Measure.dirac_apply']⟩

theorem HasFiniteSupport.add {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (hμ : HasFiniteSupport μ) (hν : HasFiniteSupport ν) :
    HasFiniteSupport (μ + ν) := by
  classical
  rcases hμ with ⟨S, hS⟩
  rcases hν with ⟨T, hT⟩
  refine ⟨S ∪ T, ?_⟩
  rw [add_apply]
  have h1 : μ (↑(S ∪ T) : Set α)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (by simp)) hS
  have h2 : ν (↑(S ∪ T) : Set α)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (by simp)) hT
  rw [h1, h2, add_zero]

theorem HasFiniteSupport.smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : HasFiniteSupport μ) (c : ℝ≥0∞) :
    HasFiniteSupport (c • μ) := by
  rcases hμ with ⟨S, hS⟩
  exact ⟨S, by simp [hS]⟩

theorem HasFiniteSupport.of_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (hμ : HasFiniteSupport μ) (hle : ν ≤ μ) :
    HasFiniteSupport ν := by
  rcases hμ with ⟨S, hS⟩
  exact ⟨S, le_antisymm ((hle _).trans hS.le) bot_le⟩

/-- Coherent distributions on `[0, 1]^2` with finite support (`\mathcal{C}_f`). -/
@[expose] def finiteCoherentSet : Set (Measure UnitSquare) :=
  {m ∈ coherentSet | HasFiniteSupport m}

/-- Extremal coherent distributions on `[0, 1]^2` with finite support
(`\mathrm{ext}_f(\mathcal{C})`). -/
@[expose] def finiteExtremeCoherentSet : Set (Measure UnitSquare) :=
  {η ∈ extremeCoherentSet | HasFiniteSupport η}

/-- A sequence `p : \mathrm{Fin}(2n) \to \alpha \times \beta` (`n \ge 2`) is an *axial cycle* if
all points are distinct, `y_{2k} = y_{2k+1}` for all `k`, and `x_{2k+1} = x_{(2k+2) \bmod 2n}`
for all `k`. -/
@[expose] def IsAxialCycle {α β : Type*} {n : ℕ} (p : Fin (2 * n) → α × β) : Prop :=
  2 ≤ n ∧
  Function.Injective p ∧
  (∀ k : Fin n,
    (p ⟨2 * k.1, by have := k.2; omega⟩).2 = (p ⟨2 * k.1 + 1, by have := k.2; omega⟩).2) ∧
  (∀ k : Fin n,
    (p ⟨2 * k.1 + 1, by have := k.2; omega⟩).1 =
      (p ⟨(2 * k.1 + 2) % (2 * n), Nat.mod_lt _ (by have := k.2; omega)⟩).1)

/-- An axial cycle `p` is an *alternating cycle* for `(\mu, \nu)` if even-indexed points lie in
`atomSupport \mu` and odd-indexed points lie in `atomSupport \nu`. -/
@[expose] def IsAlternatingCycle {α β : Type*} [MeasurableSpace (α × β)]
    (μ ν : Measure (α × β)) {n : ℕ} (p : Fin (2 * n) → α × β) : Prop :=
  IsAxialCycle p ∧
  (∀ k : Fin n, p ⟨2 * k.1, by omega⟩ ∈ atomSupport μ) ∧
  (∀ k : Fin n, p ⟨2 * k.1 + 1, by omega⟩ ∈ atomSupport ν)

/-- Quotient function `q_{(\mu, \nu)}(p) = \mu(\{p\}) / (\mu(\{p\}) + \nu(\{p\}))` taking values
in `[0, 1]`. -/
@[expose] noncomputable def quotientFn {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (p : α) : ℝ :=
  (μ {p}).toReal / ((μ {p}).toReal + (ν {p}).toReal)

theorem quotientFn_def {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (p : α) :
    quotientFn μ ν p = (μ {p}).toReal / ((μ {p}).toReal + (ν {p}).toReal) := by rfl

theorem quotientFn_nonneg {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (p : α) : 0 ≤ quotientFn μ ν p := by
  rw [quotientFn_def]
  positivity

theorem quotientFn_le_one {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (p : α) : quotientFn μ ν p ≤ 1 := by
  rw [quotientFn_def]
  have hμ : 0 ≤ (μ {p}).toReal := ENNReal.toReal_nonneg
  have hν : 0 ≤ (ν {p}).toReal := ENNReal.toReal_nonneg
  by_cases hsum : (μ {p}).toReal + (ν {p}).toReal = 0
  · simp [hsum]
  · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm hsum))]
    linarith

/-- A point `(x, y) \in \mathrm{supp}(\mu + \nu)` is a *lower out point* if
`q_{(\mu,\nu)}(x, y) < \min(x, y)`. -/
@[expose] def IsLowerOutPoint (μ ν : Measure UnitSquare) (p : UnitSquare) : Prop :=
  p ∈ atomSupport (μ + ν) ∧ quotientFn μ ν p < min (p.1 : ℝ) (p.2 : ℝ)

/-- A point `(x, y) \in \mathrm{supp}(\mu + \nu)` is an *upper out point* if
`q_{(\mu,\nu)}(x, y) > \max(x, y)`. -/
@[expose] def IsUpperOutPoint (μ ν : Measure UnitSquare) (p : UnitSquare) : Prop :=
  p ∈ atomSupport (μ + ν) ∧ max (p.1 : ℝ) (p.2 : ℝ) < quotientFn μ ν p

/-- A point `(x, y) \in \mathrm{supp}(\mu + \nu)` is a *cut point* if it is neither a lower nor
an upper out point, i.e., `\min(x, y) \le q_{(\mu,\nu)}(x, y) \le \max(x, y)`. -/
@[expose] def IsCutPoint (μ ν : Measure UnitSquare) (p : UnitSquare) : Prop :=
  p ∈ atomSupport (μ + ν) ∧
  min (p.1 : ℝ) (p.2 : ℝ) ≤ quotientFn μ ν p ∧
  quotientFn μ ν p ≤ max (p.1 : ℝ) (p.2 : ℝ)

/-- A finite sequence `p : \mathrm{Fin}\ n \to \alpha \times \beta` is an *axial path* if all
points are distinct, consecutive points share either their first or second coordinate, and at most
two points lie on any horizontal or vertical line. -/
@[expose] def IsAxialPath {α β : Type*} [DecidableEq α] [DecidableEq β]
    {n : ℕ} (p : Fin n → α × β) : Prop :=
  Function.Injective p ∧
  (∀ i : ℕ, (hi : i + 1 < n) →
    (p ⟨i + 1, hi⟩).1 = (p ⟨i, by omega⟩).1 ∨
    (p ⟨i + 1, hi⟩).2 = (p ⟨i, by omega⟩).2) ∧
  (∀ x : α, (Finset.univ.filter fun i : Fin n ↦ (p i).1 = x).card ≤ 2) ∧
  (∀ y : β, (Finset.univ.filter fun i : Fin n ↦ (p i).2 = y).card ≤ 2)

/-- The four corners `(0, 0), (1, 0), (1, 1), (0, 1)` of `[0, 1]^2` form an axial cycle. -/
theorem isAxialCycle_unitSquare_corners :
    IsAxialCycle (n := 2) ![((0 : unitInterval), (0 : unitInterval)), (1, 0), (1, 1), (0, 1)] := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro k
    fin_cases k <;> rfl
  · intro k
    fin_cases k <;> rfl

/-- The three-point L-shaped path `(0, 0), (1, 0), (1, 1)` in `[0, 1]^2` is an axial path. -/
theorem isAxialPath_unitSquare_three :
    IsAxialPath (n := 3) ![((0 : unitInterval), (0 : unitInterval)), (1, 0), (1, 1)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i hi
    have hi' : i < 2 := by omega
    interval_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro x
    have hcard :
        (Finset.univ.filter fun i : Fin 3 ↦
          ((![((0 : unitInterval), (0 : unitInterval)), (1, 0), (1, 1)] : Fin 3 → UnitSquare)
            i).1 = x).card ≤ 2 := by
      by_cases hx0 : (0 : unitInterval) = x
      · subst hx0
        have hsub :
            (Finset.univ.filter fun i : Fin 3 ↦
              ((![((0 : unitInterval), (0 : unitInterval)), (1, 0), (1, 1)] :
                Fin 3 → UnitSquare) i).1 = 0) ⊆ {0} := by
          intro i hi
          fin_cases i <;> simp_all
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub :
            (Finset.univ.filter fun i : Fin 3 ↦
              ((![((0 : unitInterval), (0 : unitInterval)), (1, 0), (1, 1)] :
                Fin 3 → UnitSquare) i).1 = x) ⊆ {1, 2} := by
          intro i hi
          fin_cases i <;> simp_all
        exact (Finset.card_le_card hsub).trans (by decide)
    exact hcard
  · intro y
    by_cases hy1 : (1 : unitInterval) = y
    · subst hy1
      have hsub :
          (Finset.univ.filter fun i : Fin 3 ↦
            ((![((0 : unitInterval), (0 : unitInterval)), (1, 0), (1, 1)] :
              Fin 3 → UnitSquare) i).2 = 1) ⊆ {2} := by
        intro i hi
        fin_cases i <;> simp_all
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub :
          (Finset.univ.filter fun i : Fin 3 ↦
            ((![((0 : unitInterval), (0 : unitInterval)), (1, 0), (1, 1)] :
              Fin 3 → UnitSquare) i).2 = y) ⊆ {0, 1} := by
        intro i hi
        fin_cases i <;> simp_all
      exact (Finset.card_le_card hsub).trans (by decide)

end SupportAndAxialGeometry

section AdmissibleSequences

/-- A positive finite probability sequence `\mathbf{z} = (z_0, z_1, \dots, z_{n+1})` of length
`n \ge 1` summing to `1`, padded with `z_0 = 0` and `z_i = 0` for `i > n`. -/
structure AdmissibleSeq where
  /-- Length `n` of the positive interior entries. -/
  len : ℕ
  /-- Positivity of the length `n \ge 1`. -/
  len_pos : 0 < len
  /-- Sequence entries `z_0, z_1, \dots, z_{n+1}` (with `z_i = 0` outside `1 \le i \le n`). -/
  val : ℕ → ℝ
  /-- Left boundary padding `z_0 = 0`. -/
  val_zero : val 0 = 0
  /-- Right boundary padding `z_i = 0` for `i > n`. -/
  val_gt_len : ∀ i, len < i → val i = 0
  /-- Strict positivity of interior entries `z_i > 0` for `1 \le i \le n`. -/
  val_pos : ∀ i, 1 ≤ i → i ≤ len → 0 < val i
  /-- Normalization `\sum_{i=1}^n z_i = 1`. -/
  sum_eq_one : ∑ i ∈ Finset.Icc 1 len, val i = 1

namespace AdmissibleSeq

/-- Right endpoint padding `z_{n+1} = 0`. -/
theorem val_succ_len (z : AdmissibleSeq) : z.val (z.len + 1) = 0 :=
  z.val_gt_len _ (Nat.lt_succ_self _)

/-- Every entry of an admissible sequence is nonnegative. -/
theorem val_nonneg (z : AdmissibleSeq) (i : ℕ) : 0 ≤ z.val i := by
  by_cases h0 : i = 0
  · subst h0; simp [z.val_zero]
  · by_cases hle : i ≤ z.len
    · exact (z.val_pos i (by omega) hle).le
    · rw [z.val_gt_len i (by omega)]

/-- Every entry of an admissible sequence is at most `1`. -/
theorem val_le_one (z : AdmissibleSeq) (i : ℕ) : z.val i ≤ 1 := by
  by_cases h0 : i = 0
  · subst h0; simp [z.val_zero]
  · by_cases hle : i ≤ z.len
    · have hmem : i ∈ Finset.Icc 1 z.len := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      calc z.val i ≤ ∑ j ∈ Finset.Icc 1 z.len, z.val j :=
            Finset.single_le_sum (fun j _ ↦ z.val_nonneg j) hmem
        _ = 1 := z.sum_eq_one
    · rw [z.val_gt_len i (by omega)]; exact zero_le_one

/-- Canonical length-`1` admissible sequence `(0, 1, 0, \dots)`. -/
def single : AdmissibleSeq where
  len := 1
  len_pos := zero_lt_one
  val i := if i = 1 then 1 else 0
  val_zero := by simp
  val_gt_len i hi := by simp [show i ≠ 1 by omega]
  val_pos i h1 h2 := by
    have : i = 1 := by omega
    subst this
    simp
  sum_eq_one := by simp

@[simp]
theorem single_len : single.len = 1 := by rfl

@[simp]
theorem single_val (i : ℕ) : single.val i = if i = 1 then 1 else 0 := by rfl

/-- Canonical length-`2` admissible sequence `(0, t, 1 - t, 0, \dots)` for `t \in (0, 1)`. -/
def ofTwo (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : AdmissibleSeq where
  len := 2
  len_pos := by omega
  val i := if i = 1 then t else if i = 2 then 1 - t else 0
  val_zero := by simp
  val_gt_len i hi := by simp [show i ≠ 1 by omega, show i ≠ 2 by omega]
  val_pos i h1 h2 := by
    interval_cases i
    · simpa using ht0
    · simpa using sub_pos.mpr ht1
  sum_eq_one := by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    simp

@[simp]
theorem ofTwo_len {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : (ofTwo t ht0 ht1).len = 2 := by rfl

@[simp]
theorem ofTwo_val {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : ℕ) :
    (ofTwo t ht0 ht1).val i = if i = 1 then t else if i = 2 then 1 - t else 0 := by rfl

end AdmissibleSeq

/-- A triple `(z_{i-1}, z_i, z_{i+1})` (`1 \le i \le n`) is a *split* (local strict minimum) if
`z_{i-1} > z_i < z_{i+1}`. -/
@[expose] def IsSplit (z : AdmissibleSeq) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ z.len ∧ z.val (i - 1) > z.val i ∧ z.val i < z.val (i + 1)

theorem IsSplit_iff (z : AdmissibleSeq) (i : ℕ) :
    IsSplit z i ↔ 1 ≤ i ∧ i ≤ z.len ∧ z.val (i - 1) > z.val i ∧ z.val i < z.val (i + 1) :=
  Iff.rfl

/-- A triple `(z_{i-1}, z_i, z_{i+1})` (`1 \le i \le n`) is a *peak* (local strict maximum) if
`z_{i-1} < z_i > z_{i+1}`. -/
@[expose] def IsPeak (z : AdmissibleSeq) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ z.len ∧ z.val (i - 1) < z.val i ∧ z.val i > z.val (i + 1)

theorem IsPeak_iff (z : AdmissibleSeq) (i : ℕ) :
    IsPeak z i ↔ 1 ≤ i ∧ i ≤ z.len ∧ z.val (i - 1) < z.val i ∧ z.val i > z.val (i + 1) :=
  Iff.rfl

theorem isPeak_single : IsPeak AdmissibleSeq.single 1 := by
  refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> simp

theorem not_isSplit_of_isPeak {z : AdmissibleSeq} {i : ℕ} (h : IsPeak z i) : ¬ IsSplit z i := by
  intro hs
  linarith [h.2.2.1, hs.2.2.1]

/-- Any admissible sequence with no equal adjacent entries has at least one peak (attained at a
global maximum on `{1, \dots, n}`). -/
theorem exists_isPeak_of_ne_adjacent (z : AdmissibleSeq)
    (hne : ∀ i ∈ Finset.Icc 1 (z.len + 1), z.val (i - 1) ≠ z.val i) :
    ∃ i, IsPeak z i := by
  have hne_fin : (Finset.Icc 1 z.len).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, z.len_pos⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.Icc 1 z.len) z.val hne_fin
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm_mem
  refine ⟨m, hm1, hm2, ?_, ?_⟩
  · have hneq : z.val (m - 1) ≠ z.val m :=
      hne m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)
    by_cases hm_eq : m = 1
    · subst hm_eq
      simpa [z.val_zero] using z.val_pos 1 le_rfl z.len_pos
    · have hle : z.val (m - 1) ≤ z.val m :=
        hm_max (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact lt_of_le_of_ne hle hneq
  · have hneq : z.val m ≠ z.val (m + 1) :=
      hne (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    by_cases hm_eq : m = z.len
    · subst hm_eq
      simpa [z.val_succ_len] using z.val_pos z.len z.len_pos le_rfl
    · have hle : z.val (m + 1) ≤ z.val m :=
        hm_max (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact lt_of_le_of_ne hle (Ne.symm hneq)

end AdmissibleSequences

section DifferenceMoments

/-- The `\alpha`-th absolute difference moment `\mathbb{E}_m |X - Y|^\alpha =
\int_{[0,1]^2} |x - y|^\alpha \, dm(x, y)`, intended for `\alpha > 0`. -/
@[expose] noncomputable def momentDiff (α : ℝ) (m : Measure UnitSquare) : ℝ :=
  ∫ p : UnitSquare, |(p.1 : ℝ) - (p.2 : ℝ)| ^ α ∂m

theorem momentDiff_def (α : ℝ) (m : Measure UnitSquare) :
    momentDiff α m = ∫ p : UnitSquare, |(p.1 : ℝ) - (p.2 : ℝ)| ^ α ∂m := by rfl

theorem momentDiff_nonneg (α : ℝ) (m : Measure UnitSquare) : 0 ≤ momentDiff α m := by
  rw [momentDiff_def]
  exact integral_nonneg fun p ↦ Real.rpow_nonneg (abs_nonneg _) _

@[simp]
theorem momentDiff_zero (α : ℝ) : momentDiff α 0 = 0 := by
  simp [momentDiff_def]

/-- The supremum `\sup_{(X, Y) \in \mathcal{C}} \mathbb{E}|X - Y|^\alpha` over all coherent
distributions on `[0, 1]^2`, intended for `\alpha > 0`. -/
@[expose] noncomputable def supMomentDiff (α : ℝ) : ℝ :=
  sSup (momentDiff α '' coherentSet)

theorem supMomentDiff_def (α : ℝ) :
    supMomentDiff α = sSup (momentDiff α '' coherentSet) := by rfl

end DifferenceMoments

end ProbabilityTheory.CoherentDistribution

end
