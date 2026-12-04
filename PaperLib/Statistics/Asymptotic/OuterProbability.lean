module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Convergence in Outer Probability and Stochastic Order Notation

This module develops Hoffmann-Jørgensen / van der Vaart–Wellner convergence in outer probability
and outer/ordinary stochastic order predicates (`o_{ℙ^*}`, `O_{ℙ^*}`, `o_P`, `O_P`) along an
arbitrary filter `l : Filter ι` over possibly varying measurable spaces `(Ω i, ℱ i, P i)`:

1. **Convergence in outer probability** (`ProbabilityTheory.TendstoInOuterProb`,
   `ProbabilityTheory.TendstoInOuterProbZero`): defined directly via Mathlib's `Measure` (which
   by Carathéodory's formula `MeasureTheory.measure_eq_iInf` already equals the outer measure on
   arbitrary subsets), together with exact equivalence to `MeasureTheory.TendstoInMeasure` on a
   fixed measure space (`tendstoInOuterProb_const_iff_tendstoInMeasure`).
2. **Stochastic order calculus** (`ProbabilityTheory.IsOuterLittleO`,
   `ProbabilityTheory.IsOuterBigO`, `ProbabilityTheory.IsStochasticLittleO`,
   `ProbabilityTheory.IsStochasticBigO`): division-free definitions along any real rate sequence
   `a : ι → ℝ`, closure under addition and real scalar multiplication, and the implications
   `o_{ℙ^*}(a) → O_{ℙ^*}(a)` and `o_P(a) → O_P(a)`.
3. **Non-degenerate witnesses** (`ProbabilityTheory.exists_outerProbability_witnesses`):
   concrete real-domain Gaussian witnesses demonstrating both satisfaction and failure of
   `IsOuterLittleO` and `IsOuterBigO`.

## Main declarations

- `ProbabilityTheory.TendstoInOuterProb`, `ProbabilityTheory.tendstoInOuterProb_def`,
  `ProbabilityTheory.tendstoInOuterProb_iff`
- `ProbabilityTheory.TendstoInOuterProbZero`, `ProbabilityTheory.tendstoInOuterProbZero_def`,
  `ProbabilityTheory.tendstoInOuterProbZero_iff`
- `ProbabilityTheory.IsOuterLittleO`, `ProbabilityTheory.isOuterLittleO_def`,
  `ProbabilityTheory.isOuterLittleO_iff`
- `ProbabilityTheory.IsOuterBigO`, `ProbabilityTheory.isOuterBigO_def`,
  `ProbabilityTheory.isOuterBigO_iff`
- `ProbabilityTheory.IsStochasticLittleO`, `ProbabilityTheory.isStochasticLittleO_def`,
  `ProbabilityTheory.isStochasticLittleO_iff`
- `ProbabilityTheory.IsStochasticBigO`, `ProbabilityTheory.isStochasticBigO_def`,
  `ProbabilityTheory.isStochasticBigO_iff`
- `ProbabilityTheory.tendstoInOuterProb_refl`,
  `ProbabilityTheory.tendstoInOuterProb_const_iff_tendstoInMeasure`,
  `ProbabilityTheory.isOuterLittleO_one_iff_tendstoInOuterProbZero`
- `ProbabilityTheory.IsOuterLittleO.isOuterBigO`,
  `ProbabilityTheory.IsStochasticLittleO.isStochasticBigO`,
  `ProbabilityTheory.IsOuterLittleO.add`, `ProbabilityTheory.IsOuterBigO.add`,
  `ProbabilityTheory.IsOuterLittleO.const_smul`, `ProbabilityTheory.IsOuterBigO.const_smul`
- `ProbabilityTheory.exists_outerProbability_witnesses`
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology

section Definitions

/-- Convergence in outer probability `Z i →^{ℙ^*} L i` along a filter `l`, where each `Z i` and
`L i` may take values on varying measurable spaces `Ω i` into a pseudo-metric space `E`. By
Carathéodory's formula (`MeasureTheory.measure_eq_iInf`), `P i A` equals the outer probability of
`A` for arbitrary (not necessarily measurable) subsets `A`. -/
def TendstoInOuterProb {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [PseudoMetricSpace E]
    (P : ∀ i, Measure (Ω i)) (Z : ∀ i, Ω i → E) (l : Filter ι) (L : ∀ i, Ω i → E) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun i ↦ P i {ω | ε < dist (Z i ω) (L i ω)}) l (𝓝 0)

theorem tendstoInOuterProb_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [PseudoMetricSpace E]
    (P : ∀ i, Measure (Ω i)) (Z : ∀ i, Ω i → E) (l : Filter ι) (L : ∀ i, Ω i → E) :
    TendstoInOuterProb P Z l L =
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε < dist (Z i ω) (L i ω)}) l (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem tendstoInOuterProb_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [PseudoMetricSpace E]
    (P : ∀ i, Measure (Ω i)) (Z : ∀ i, Ω i → E) (l : Filter ι) (L : ∀ i, Ω i → E) :
    TendstoInOuterProb P Z l L ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε < dist (Z i ω) (L i ω)}) l (𝓝 0) :=
  Iff.rfl

/-- Convergence to zero in outer probability `Z i →^{ℙ^*} 0` along a filter `l`. -/
def TendstoInOuterProbZero {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (P : ∀ i, Measure (Ω i)) (Z : ∀ i, Ω i → E) (l : Filter ι) : Prop :=
  TendstoInOuterProb P Z l (fun _ _ ↦ 0)

theorem tendstoInOuterProbZero_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (P : ∀ i, Measure (Ω i)) (Z : ∀ i, Ω i → E) (l : Filter ι) :
    TendstoInOuterProbZero P Z l = TendstoInOuterProb P Z l (fun _ _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem tendstoInOuterProbZero_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (P : ∀ i, Measure (Ω i)) (Z : ∀ i, Ω i → E) (l : Filter ι) :
    TendstoInOuterProbZero P Z l ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε < ‖Z i ω‖}) l (𝓝 0) := by
  simp only [TendstoInOuterProbZero, tendstoInOuterProb_iff, dist_zero_right]

/-- Outer stochastic little-oh `R_i = o_{ℙ}^*(a_i)`: division-free condition
`ℙ^*(‖R i‖ > ε * |a i|) → 0` for every `ε > 0`. -/
def IsOuterLittleO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun i ↦ P i {ω | ε * |a i| < ‖R i ω‖}) l (𝓝 0)

theorem isOuterLittleO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) :
    IsOuterLittleO l P R a =
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε * |a i| < ‖R i ω‖}) l (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isOuterLittleO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) :
    IsOuterLittleO l P R a ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε * |a i| < ‖R i ω‖}) l (𝓝 0) :=
  Iff.rfl

/-- Outer stochastic big-oh `R_i = O_{ℙ}^*(a_i)`: for every `ε > 0`, there exists `M > 0` such
that `ℙ^*(‖R i‖ > M * |a i|) ≤ ε` eventually along `l`. -/
def IsOuterBigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ M : ℝ, 0 < M ∧
      ∀ᶠ i in l, P i {ω | M * |a i| < ‖R i ω‖} ≤ ENNReal.ofReal ε

theorem isOuterBigO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) :
    IsOuterBigO l P R a =
      (∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 < M ∧
          ∀ᶠ i in l, P i {ω | M * |a i| < ‖R i ω‖} ≤ ENNReal.ofReal ε) :=
  rfl

@[simp, grind =]
theorem isOuterBigO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) :
    IsOuterBigO l P R a ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 < M ∧
          ∀ᶠ i in l, P i {ω | M * |a i| < ‖R i ω‖} ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Ordinary stochastic little-oh `R_i = o_P(a_i)`: outer stochastic little-oh together with
measurability of each `R i`. -/
def IsStochasticLittleO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) : Prop :=
  (∀ i, Measurable (R i)) ∧ IsOuterLittleO l P R a

theorem isStochasticLittleO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) :
    IsStochasticLittleO l P R a = ((∀ i, Measurable (R i)) ∧ IsOuterLittleO l P R a) :=
  rfl

@[simp, grind =]
theorem isStochasticLittleO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) :
    IsStochasticLittleO l P R a ↔ (∀ i, Measurable (R i)) ∧ IsOuterLittleO l P R a :=
  Iff.rfl

/-- Ordinary stochastic big-oh `R_i = O_P(a_i)`: outer stochastic big-oh together with
measurability of each `R i`. -/
def IsStochasticBigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) : Prop :=
  (∀ i, Measurable (R i)) ∧ IsOuterBigO l P R a

theorem isStochasticBigO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) :
    IsStochasticBigO l P R a = ((∀ i, Measurable (R i)) ∧ IsOuterBigO l P R a) :=
  rfl

@[simp, grind =]
theorem isStochasticBigO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) (a : ι → ℝ) :
    IsStochasticBigO l P R a ↔ (∀ i, Measurable (R i)) ∧ IsOuterBigO l P R a :=
  Iff.rfl

end Definitions

section BridgesAndCalculus

/-- Reflexivity of convergence in outer probability. -/
theorem tendstoInOuterProb_refl {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [PseudoMetricSpace E]
    (P : ∀ i, Measure (Ω i)) (Z : ∀ i, Ω i → E) (l : Filter ι) :
    TendstoInOuterProb P Z l Z := by
  intro ε hε
  have hempty : ∀ i, {ω | ε < dist (Z i ω) (Z i ω)} = ∅ := fun i ↦ by
    ext ω; simp [not_lt.mpr hε.le]
  simp_rw [hempty, measure_empty]
  exact tendsto_const_nhds

/-- Equivalence between constant-space `TendstoInOuterProb` and Mathlib's `TendstoInMeasure` on
a fixed measure space. -/
theorem tendstoInOuterProb_const_iff_tendstoInMeasure
    {ι Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (P : Measure Ω) (Z : ι → Ω → E) (l : Filter ι) (L : Ω → E) :
    TendstoInOuterProb (fun _ ↦ P) Z l (fun _ ↦ L) ↔ TendstoInMeasure P Z l L := by
  rw [tendstoInOuterProb_iff, MeasureTheory.tendstoInMeasure_iff_dist]
  constructor
  · intro h ε hε
    have ht := h (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ zero_le) (fun i ↦ ?_)
    refine measure_mono fun ω hω ↦ ?_
    change ε / 2 < dist (Z i ω) (L ω)
    linarith [show ε ≤ dist (Z i ω) (L ω) from hω]
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ zero_le) (fun i ↦ ?_)
    refine measure_mono fun ω hω ↦ ?_
    exact le_of_lt (show ε < dist (Z i ω) (L ω) from hω)

/-- Unit-rate outer little-oh `R = o_{ℙ^*}(1)` is equivalent to convergence to zero in outer
probability. -/
theorem isOuterLittleO_one_iff_tendstoInOuterProbZero
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (R : ∀ i, Ω i → E) :
    IsOuterLittleO l P R (fun _ ↦ 1) ↔ TendstoInOuterProbZero P R l := by
  simp [IsOuterLittleO, TendstoInOuterProbZero]

/-- Every outer stochastic little-oh sequence is outer stochastic big-oh at the same rate. -/
theorem IsOuterLittleO.isOuterBigO
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a : ι → ℝ}
    (h : IsOuterLittleO l P R a) :
    IsOuterBigO l P R a := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  have h1 := h 1 one_pos
  have hlt : ∀ᶠ i in l, P i {ω | 1 * |a i| < ‖R i ω‖} < ENNReal.ofReal ε :=
    h1.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  exact hlt.mono fun _ hi ↦ hi.le

/-- Every ordinary stochastic little-oh sequence is ordinary stochastic big-oh at the same rate. -/
theorem IsStochasticLittleO.isStochasticBigO
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a : ι → ℝ}
    (h : IsStochasticLittleO l P R a) :
    IsStochasticBigO l P R a :=
  ⟨h.1, h.2.isOuterBigO⟩

/-- Sum of two outer stochastic little-oh sequences at the same rate `a` is again `o_{ℙ^*}(a)`. -/
theorem IsOuterLittleO.add
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R₁ R₂ : ∀ i, Ω i → E} {a : ι → ℝ}
    (h₁ : IsOuterLittleO l P R₁ a) (h₂ : IsOuterLittleO l P R₂ a) :
    IsOuterLittleO l P (fun i ω ↦ R₁ i ω + R₂ i ω) a := by
  intro ε hε
  have ht : Tendsto (fun i ↦ P i {ω | (ε / 2) * |a i| < ‖R₁ i ω‖} +
      P i {ω | (ε / 2) * |a i| < ‖R₂ i ω‖}) l (𝓝 (0 + 0)) :=
    (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) (fun i ↦ ?_)
  have hsub : {ω | ε * |a i| < ‖R₁ i ω + R₂ i ω‖} ⊆
      {ω | (ε / 2) * |a i| < ‖R₁ i ω‖} ∪ {ω | (ε / 2) * |a i| < ‖R₂ i ω‖} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    have htri := norm_add_le (R₁ i ω) (R₂ i ω)
    linarith [show ε * |a i| < ‖R₁ i ω + R₂ i ω‖ from hω, hnot.1, hnot.2]
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Sum of two outer stochastic big-oh sequences at the same rate `a` is again `O_{ℙ^*}(a)`. -/
theorem IsOuterBigO.add
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R₁ R₂ : ∀ i, Ω i → E} {a : ι → ℝ}
    (h₁ : IsOuterBigO l P R₁ a) (h₂ : IsOuterBigO l P R₂ a) :
    IsOuterBigO l P (fun i ω ↦ R₁ i ω + R₂ i ω) a := by
  intro ε hε
  obtain ⟨M₁, hM₁, hev₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, hev₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, (hev₁.and hev₂).mono fun i ⟨hi₁, hi₂⟩ ↦ ?_⟩
  have hsub : {ω | (M₁ + M₂) * |a i| < ‖R₁ i ω + R₂ i ω‖} ⊆
      {ω | M₁ * |a i| < ‖R₁ i ω‖} ∪ {ω | M₂ * |a i| < ‖R₂ i ω‖} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    have htri := norm_add_le (R₁ i ω) (R₂ i ω)
    linarith [show (M₁ + M₂) * |a i| < ‖R₁ i ω + R₂ i ω‖ from hω, hnot.1, hnot.2]
  calc
    P i {ω | (M₁ + M₂) * |a i| < ‖R₁ i ω + R₂ i ω‖}
        ≤ P i {ω | M₁ * |a i| < ‖R₁ i ω‖} + P i {ω | M₂ * |a i| < ‖R₂ i ω‖} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hi₁ hi₂
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Constant real scalar multiple of an outer little-oh sequence remains `o_{ℙ^*}(a)`. -/
theorem IsOuterLittleO.const_smul
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a : ι → ℝ}
    (c : ℝ) (h : IsOuterLittleO l P R a) :
    IsOuterLittleO l P (fun i ω ↦ c • R i ω) a := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    have hempty : ∀ i, {ω | ε * |a i| < ‖(0 : ℝ) • R i ω‖} = ∅ := fun i ↦ by
      ext ω
      simp [not_lt.mpr (mul_nonneg hε.le (abs_nonneg (a i)))]
    simp_rw [hempty, measure_empty]
    exact tendsto_const_nhds
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hset : ∀ i, {ω | ε * |a i| < ‖c • R i ω‖} = {ω | (ε / ‖c‖) * |a i| < ‖R i ω‖} := by
      intro i; ext ω
      simp only [mem_ofPred_eq, norm_smul, div_mul_eq_mul_div, div_lt_iff₀ hcpos, mul_comm ‖R i ω‖]
    simp_rw [hset]
    exact h (ε / ‖c‖) (div_pos hε hcpos)

/-- Constant real scalar multiple of an outer big-oh sequence remains `O_{ℙ^*}(a)`. -/
theorem IsOuterBigO.const_smul
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a : ι → ℝ}
    (c : ℝ) (h : IsOuterBigO l P R a) :
    IsOuterBigO l P (fun i ω ↦ c • R i ω) a := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    refine ⟨1, one_pos, Filter.Eventually.of_forall fun i ↦ ?_⟩
    have hempty : {ω | 1 * |a i| < ‖(0 : ℝ) • R i ω‖} = ∅ := by
      ext ω; simp [not_lt.mpr (abs_nonneg (a i))]
    rw [hempty]
    simp
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨M, hM, hev⟩ := h ε hε
    refine ⟨‖c‖ * M, mul_pos hcpos hM, hev.mono fun i hi ↦ ?_⟩
    have hset : {ω | ‖c‖ * M * |a i| < ‖c • R i ω‖} = {ω | M * |a i| < ‖R i ω‖} := by
      ext ω
      simp only [mem_ofPred_eq, norm_smul, mul_assoc, mul_lt_mul_iff_right₀ hcpos]
    rw [hset]
    exact hi

end BridgesAndCalculus

section Witnesses

/-- Non-degenerate real-domain Gaussian witnesses separating `IsStochasticLittleO`,
`IsStochasticBigO`, and divergence at unit rate under `gaussianReal 0 1`:
1. `ω / (n + 1)` is `o_P(1)` (hence `O_P(1)`);
2. the constant sequence `1` is `O_P(1)` but not `o_{ℙ^*}(1)`;
3. the growing sequence `(n : ℝ)` is not `O_{ℙ^*}(1)`. -/
theorem exists_outerProbability_witnesses :
    let P : ℕ → Measure ℝ := fun _ ↦ ProbabilityTheory.gaussianReal 0 1
    IsStochasticLittleO atTop P (fun n ω ↦ ω / ((n : ℝ) + 1)) (fun _ ↦ 1) ∧
      IsStochasticBigO atTop P (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) ∧
      ¬ IsOuterLittleO atTop P (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) ∧
      ¬ IsOuterBigO atTop P (fun n _ ↦ (n : ℝ)) (fun _ ↦ 1) := by
  intro P
  have hIdInt : Integrable (fun ω : ℝ ↦ ω) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hLit : IsStochasticLittleO atTop P (fun n ω ↦ ω / ((n : ℝ) + 1)) (fun _ ↦ 1) := by
    refine ⟨fun n ↦ measurable_id.div_const _, fun ε hε ↦ ?_⟩
    have hfin : (∫⁻ ω, ‖ω‖ₑ ∂(ProbabilityTheory.gaussianReal 0 1)) ≠ ⊤ :=
      hIdInt.2.ne
    have hbound : ∀ n : ℕ,
        P n {ω | ε * |(1 : ℝ)| < ‖ω / ((n : ℝ) + 1)‖} ≤
          (∫⁻ ω, ‖ω‖ₑ ∂(ProbabilityTheory.gaussianReal 0 1)) /
            ENNReal.ofReal (ε * ((n : ℝ) + 1)) := by
      intro n
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsub : {ω | ε * |(1 : ℝ)| < ‖ω / ((n : ℝ) + 1)‖} ⊆
          {ω | ENNReal.ofReal (ε * ((n : ℝ) + 1)) ≤ ‖ω‖ₑ} := by
        intro ω hω
        have h1 : ε < |ω| / ((n : ℝ) + 1) := by
          simpa [abs_of_pos hnpos] using hω
        have h2 : ε * ((n : ℝ) + 1) ≤ |ω| := le_of_lt ((lt_div_iff₀ hnpos).mp h1)
        simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal h2
      have hc : ENNReal.ofReal (ε * ((n : ℝ) + 1)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (mul_pos hε hnpos)).ne'
      calc
        P n {ω | ε * |(1 : ℝ)| < ‖ω / ((n : ℝ) + 1)‖}
            ≤ P n {ω | ENNReal.ofReal (ε * ((n : ℝ) + 1)) ≤ ‖ω‖ₑ} := measure_mono hsub
        _ ≤ (∫⁻ ω, ‖ω‖ₑ ∂(ProbabilityTheory.gaussianReal 0 1)) /
              ENNReal.ofReal (ε * ((n : ℝ) + 1)) :=
          MeasureTheory.meas_ge_le_lintegral_div
            measurable_id.eNorm.aemeasurable hc ENNReal.ofReal_ne_top
    have hden : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (ε * ((n : ℝ) + 1))) atTop (𝓝 ⊤) := by
      have hreal : Tendsto (fun n : ℕ ↦ ε * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hε
      exact ENNReal.tendsto_ofReal_atTop.comp hreal
    have htop : Tendsto (fun n : ℕ ↦
        (∫⁻ ω, ‖ω‖ₑ ∂(ProbabilityTheory.gaussianReal 0 1)) /
          ENNReal.ofReal (ε * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (ε * ((n : ℝ) + 1)))⁻¹) atTop (𝓝 0) := by
        rw [ENNReal.tendsto_nhds_zero]
        intro δ hδ
        by_cases hδtop : δ = ⊤
        · subst hδtop; exact Filter.Eventually.of_forall fun _ ↦ le_top
        · have hinvlt : δ⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr hδ
          have hev := hden.eventually (Ioi_mem_nhds hinvlt)
          exact hev.mono fun n hn ↦
            (ENNReal.inv_le_iff_inv_le).mp (le_of_lt hn)
      simpa [div_eq_mul_inv] using
        (ENNReal.Tendsto.const_mul hinv (Or.inr hfin))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun _ ↦ zero_le) hbound
  have hBig1 : IsStochasticBigO atTop P (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ measurable_const, fun ε hε ↦ ⟨2, by norm_num,
      Filter.Eventually.of_forall fun n ↦ ?_⟩⟩
    have hempty : {ω : ℝ | (2 : ℝ) * |(1 : ℝ)| < ‖(1 : ℝ)‖} = ∅ := by
      ext ω; simp
    rw [hempty]
    simp
  have hNotLit1 : ¬ IsOuterLittleO atTop P (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) := by
    intro h
    have ht := h (1 / 2) (by norm_num)
    have huniv : {ω : ℝ | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖(1 : ℝ)‖} = univ := by
      ext ω; simp; norm_num
    simp only [huniv, P, measure_univ] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  have hNotBigN : ¬ IsOuterBigO atTop P (fun n _ ↦ (n : ℝ)) (fun _ ↦ 1) := by
    intro h
    obtain ⟨M, _, hev⟩ := h (1 / 2) (by norm_num)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    let n : ℕ := max N (Nat.floor M + 1)
    have hnN : N ≤ n := le_max_left _ _
    have hMn : M < (n : ℝ) := by
      have h1 : M < ((Nat.floor M + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one M
      exact h1.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    have huniv : {ω : ℝ | M * |(1 : ℝ)| < ‖(n : ℝ)‖} = univ := by
      ext ω; simp [hMn]
    have hle := hN n hnN
    rw [huniv] at hle
    simp [P] at hle
  exact ⟨hLit, hBig1, hNotLit1, hNotBigN⟩

end Witnesses

end ProbabilityTheory
