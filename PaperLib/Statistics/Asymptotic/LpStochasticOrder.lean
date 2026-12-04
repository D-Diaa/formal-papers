module

public import PaperLib.Statistics.Asymptotic.OuterProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# `L^p` Stochastic Order, High-Probability Localization, and Markov Bridges

This module develops division-free `L^p` stochastic order predicates (`O_{L^p}`, `o_{L^p}`),
dimension-varying normed-space stochastic order predicates (`O_{ℙ^*, ‖·‖}`, `o_{ℙ^*, ‖·‖}`,
`O_{P, ‖·‖}`, `o_{P, ‖·‖}`), asymptotic and polynomial high-probability events, Markov bridges
from `L^p` bounds to stochastic order, multiplication laws for real-valued stochastic order, and
high-probability localization principles along an arbitrary filter `l : Filter ι` over possibly
varying measure spaces `(Ω i, ℱ i, P i)` and seminormed spaces `E i`.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.IsLpBigO`, `ProbabilityTheory.isLpBigO_def`,
  `ProbabilityTheory.isLpBigO_iff`
- `ProbabilityTheory.IsLpLittleO`, `ProbabilityTheory.isLpLittleO_def`,
  `ProbabilityTheory.isLpLittleO_iff`
- `ProbabilityTheory.IsNormOuterBigO`, `ProbabilityTheory.isNormOuterBigO_def`,
  `ProbabilityTheory.isNormOuterBigO_iff`
- `ProbabilityTheory.IsNormOuterLittleO`, `ProbabilityTheory.isNormOuterLittleO_def`,
  `ProbabilityTheory.isNormOuterLittleO_iff`
- `ProbabilityTheory.IsNormStochasticBigO`, `ProbabilityTheory.isNormStochasticBigO_def`,
  `ProbabilityTheory.isNormStochasticBigO_iff`
- `ProbabilityTheory.IsNormStochasticLittleO`, `ProbabilityTheory.isNormStochasticLittleO_def`,
  `ProbabilityTheory.isNormStochasticLittleO_iff`
- `ProbabilityTheory.IsAsympHighProb`, `ProbabilityTheory.isAsympHighProb_def`,
  `ProbabilityTheory.isAsympHighProb_iff`
- `ProbabilityTheory.IsPolyHighProb`, `ProbabilityTheory.isPolyHighProb_def`,
  `ProbabilityTheory.isPolyHighProb_iff`
- `ProbabilityTheory.IsPolyHighProb.isAsympHighProb`,
  `ProbabilityTheory.IsAsympHighProb.inter`, `ProbabilityTheory.IsAsympHighProb.mono`
- `ProbabilityTheory.IsLpLittleO.isLpBigO`,
  `ProbabilityTheory.IsLpBigO.isNormOuterBigO`, `ProbabilityTheory.IsLpLittleO.isNormOuterLittleO`,
  `ProbabilityTheory.IsLpBigO.isOuterBigO`, `ProbabilityTheory.IsLpLittleO.isOuterLittleO`,
  `ProbabilityTheory.IsLpBigO.isStochasticBigO`,
  `ProbabilityTheory.IsLpLittleO.isStochasticLittleO`,
  `ProbabilityTheory.IsLpBigO.add`, `ProbabilityTheory.IsLpLittleO.add`,
  `ProbabilityTheory.IsLpBigO.const_smul`, `ProbabilityTheory.IsLpLittleO.const_smul`,
  `ProbabilityTheory.IsLpBigO.mono_rate`, `ProbabilityTheory.IsLpLittleO.mono_rate`
- `ProbabilityTheory.IsOuterBigO.mul_real`,
  `ProbabilityTheory.IsOuterLittleO.mul_outerBigO_real`,
  `ProbabilityTheory.IsOuterBigO.mul_outerLittleO_real`,
  `ProbabilityTheory.IsOuterLittleO.mul_real`,
  `ProbabilityTheory.IsStochasticBigO.mul`, `ProbabilityTheory.IsStochasticLittleO.mul_bigO`,
  `ProbabilityTheory.IsStochasticBigO.mul_littleO`, `ProbabilityTheory.IsStochasticLittleO.mul`
- `ProbabilityTheory.IsNormOuterBigO.of_bound_on_highProb`,
  `ProbabilityTheory.IsNormOuterLittleO.of_bound_on_highProb`,
  `ProbabilityTheory.IsOuterBigO.of_bound_on_highProb`,
  `ProbabilityTheory.IsOuterLittleO.of_bound_on_highProb`,
  `ProbabilityTheory.IsNormOuterLittleO.sub_indicator_of_highProb`
- `ProbabilityTheory.exists_lpStochasticOrder_witness`

## Formalization notes

None.
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology

section Definitions

/-- Division-free `L^p` stochastic big-oh `X_i = O_{L^p}(a_i)` along a filter `l` over possibly
varying measure spaces `(Ω i, P i)` and seminormed spaces `E i`: there exists `C > 0` such that
eventually `‖X i ·‖ ^ p` is integrable and `∫ ‖X i ω‖ ^ p dP_i ≤ C * |a i| ^ p`. -/
def IsLpBigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (p : ℝ) (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ i in l,
      Integrable (fun ω ↦ ‖X i ω‖ ^ p) (P i) ∧
        ∫ ω, ‖X i ω‖ ^ p ∂(P i) ≤ C * |a i| ^ p

theorem isLpBigO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (p : ℝ) (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsLpBigO p l P X a =
      (∃ C : ℝ, 0 < C ∧
        ∀ᶠ i in l,
          Integrable (fun ω ↦ ‖X i ω‖ ^ p) (P i) ∧
            ∫ ω, ‖X i ω‖ ^ p ∂(P i) ≤ C * |a i| ^ p) := by
  rfl

@[simp, grind =]
theorem isLpBigO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (p : ℝ) (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsLpBigO p l P X a ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ᶠ i in l,
          Integrable (fun ω ↦ ‖X i ω‖ ^ p) (P i) ∧
            ∫ ω, ‖X i ω‖ ^ p ∂(P i) ≤ C * |a i| ^ p :=
  Iff.rfl

/-- Division-free `L^p` stochastic little-oh `X_i = o_{L^p}(a_i)` along a filter `l` over possibly
varying measure spaces `(Ω i, P i)` and seminormed spaces `E i`: for every `ε > 0`, eventually
`‖X i ·‖ ^ p` is integrable and `∫ ‖X i ω‖ ^ p dP_i ≤ ε * |a i| ^ p`. -/
def IsLpLittleO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (p : ℝ) (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in l,
      Integrable (fun ω ↦ ‖X i ω‖ ^ p) (P i) ∧
        ∫ ω, ‖X i ω‖ ^ p ∂(P i) ≤ ε * |a i| ^ p

theorem isLpLittleO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (p : ℝ) (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsLpLittleO p l P X a =
      (∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in l,
          Integrable (fun ω ↦ ‖X i ω‖ ^ p) (P i) ∧
            ∫ ω, ‖X i ω‖ ^ p ∂(P i) ≤ ε * |a i| ^ p) := by
  rfl

@[simp, grind =]
theorem isLpLittleO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (p : ℝ) (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsLpLittleO p l P X a ↔
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in l,
          Integrable (fun ω ↦ ‖X i ω‖ ^ p) (P i) ∧
            ∫ ω, ‖X i ω‖ ^ p ∂(P i) ≤ ε * |a i| ^ p :=
  Iff.rfl

/-- Dimension-varying normed-space outer stochastic big-oh `X_i = O_{ℙ^*, ‖·‖}(a_i)`, defined as
`‖X_i‖ = O_{ℙ^*}(a_i)`. -/
def IsNormOuterBigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) : Prop :=
  IsOuterBigO l P (fun i ω ↦ ‖X i ω‖) a

theorem isNormOuterBigO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsNormOuterBigO l P X a = IsOuterBigO l P (fun i ω ↦ ‖X i ω‖) a := by
  rfl

@[simp, grind =]
theorem isNormOuterBigO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsNormOuterBigO l P X a ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 < M ∧
          ∀ᶠ i in l, P i {ω | M * |a i| < ‖X i ω‖} ≤ ENNReal.ofReal ε := by
  simp only [IsNormOuterBigO, isOuterBigO_iff, norm_norm]

/-- Dimension-varying normed-space outer stochastic little-oh `X_i = o_{ℙ^*, ‖·‖}(a_i)`, defined as
`‖X_i‖ = o_{ℙ^*}(a_i)`. -/
def IsNormOuterLittleO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) : Prop :=
  IsOuterLittleO l P (fun i ω ↦ ‖X i ω‖) a

theorem isNormOuterLittleO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsNormOuterLittleO l P X a = IsOuterLittleO l P (fun i ω ↦ ‖X i ω‖) a := by
  rfl

@[simp, grind =]
theorem isNormOuterLittleO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsNormOuterLittleO l P X a ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε * |a i| < ‖X i ω‖}) l (𝓝 0) := by
  simp only [IsNormOuterLittleO, isOuterLittleO_iff, norm_norm]

/-- Dimension-varying normed-space stochastic big-oh `X_i = O_{P, ‖·‖}(a_i)`, defined as
`‖X_i‖ = O_P(a_i)`. -/
def IsNormStochasticBigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) : Prop :=
  IsStochasticBigO l P (fun i ω ↦ ‖X i ω‖) a

theorem isNormStochasticBigO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsNormStochasticBigO l P X a = IsStochasticBigO l P (fun i ω ↦ ‖X i ω‖) a := by
  rfl

@[simp, grind =]
theorem isNormStochasticBigO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsNormStochasticBigO l P X a ↔
      (∀ i, Measurable (fun ω ↦ ‖X i ω‖)) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ M : ℝ, 0 < M ∧
            ∀ᶠ i in l, P i {ω | M * |a i| < ‖X i ω‖} ≤ ENNReal.ofReal ε := by
  simp only [IsNormStochasticBigO, isStochasticBigO_iff, isOuterBigO_iff, norm_norm]

/-- Dimension-varying normed-space stochastic little-oh `X_i = o_{P, ‖·‖}(a_i)`, defined as
`‖X_i‖ = o_P(a_i)`. -/
def IsNormStochasticLittleO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) : Prop :=
  IsStochasticLittleO l P (fun i ω ↦ ‖X i ω‖) a

theorem isNormStochasticLittleO_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsNormStochasticLittleO l P X a = IsStochasticLittleO l P (fun i ω ↦ ‖X i ω‖) a := by
  rfl

@[simp, grind =]
theorem isNormStochasticLittleO_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E i) (a : ι → ℝ) :
    IsNormStochasticLittleO l P X a ↔
      (∀ i, Measurable (fun ω ↦ ‖X i ω‖)) ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun i ↦ P i {ω | ε * |a i| < ‖X i ω‖}) l (𝓝 0) := by
  simp only [IsNormStochasticLittleO, isStochasticLittleO_iff, isOuterLittleO_iff, norm_norm]

/-- Asymptotically high-probability family of events `B i ⊆ Ω i` along a filter `l`: the outer
probabilities `P i (B i)ᶜ` converge to `0` along `l`. -/
def IsAsympHighProb {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (B : ∀ i, Set (Ω i)) : Prop :=
  Tendsto (fun i ↦ P i (B i)ᶜ) l (𝓝 0)

theorem isAsympHighProb_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (B : ∀ i, Set (Ω i)) :
    IsAsympHighProb l P B = Tendsto (fun i ↦ P i (B i)ᶜ) l (𝓝 0) := by
  rfl

@[simp, grind =]
theorem isAsympHighProb_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (B : ∀ i, Set (Ω i)) :
    IsAsympHighProb l P B ↔ Tendsto (fun i ↦ P i (B i)ᶜ) l (𝓝 0) :=
  Iff.rfl

/-- Polynomially high-probability sequence of events `B n ⊆ Ω n`: there exist `c > 0` and `C > 0`
such that `P n (B n)ᶜ ≤ C * n ^ (-c)` eventually as `n → ∞`. -/
def IsPolyHighProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n : ℕ, Measure (Ω n)) (B : ∀ n : ℕ, Set (Ω n)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, P n (B n)ᶜ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-c))

theorem isPolyHighProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n : ℕ, Measure (Ω n)) (B : ∀ n : ℕ, Set (Ω n)) :
    IsPolyHighProb P B =
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ n : ℕ in atTop, P n (B n)ᶜ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-c))) := by
  rfl

@[simp, grind =]
theorem isPolyHighProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n : ℕ, Measure (Ω n)) (B : ∀ n : ℕ, Set (Ω n)) :
    IsPolyHighProb P B ↔
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ n : ℕ in atTop, P n (B n)ᶜ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-c)) :=
  Iff.rfl

end Definitions

section HighProbCalculus

/-- Any polynomially high-probability sequence of events is asymptotically high-probability along
`atTop`. -/
theorem IsPolyHighProb.isAsympHighProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n : ℕ, Measure (Ω n)} {B : ∀ n : ℕ, Set (Ω n)}
    (h : IsPolyHighProb P B) :
    IsAsympHighProb atTop P B := by
  rw [isPolyHighProb_iff] at h
  rw [isAsympHighProb_iff]
  obtain ⟨c, C, hc, _, hev⟩ := h
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
    simpa [mul_zero] using hrpow.const_mul C
  have htop : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * (n : ℝ) ^ (-c))) atTop (𝓝 0) := by
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Filter.Eventually.of_forall fun _ ↦ zero_le) hev

/-- Intersection of two asymptotically high-probability families of events is asymptotically
high-probability. -/
theorem IsAsympHighProb.inter {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {B₁ B₂ : ∀ i, Set (Ω i)}
    (h₁ : IsAsympHighProb l P B₁) (h₂ : IsAsympHighProb l P B₂) :
    IsAsympHighProb l P (fun i ↦ B₁ i ∩ B₂ i) := by
  rw [isAsympHighProb_iff] at h₁ h₂ ⊢
  have hsum : Tendsto (fun i ↦ P i (B₁ i)ᶜ + P i (B₂ i)ᶜ) l (𝓝 0) := by
    simpa [add_zero] using h₁.add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) (fun i ↦ ?_)
  rw [compl_inter]
  exact measure_union_le _ _

/-- Monotonicity of asymptotically high-probability families under eventual set inclusion. -/
theorem IsAsympHighProb.mono {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {B₁ B₂ : ∀ i, Set (Ω i)}
    (h₁ : IsAsympHighProb l P B₁) (hsub : ∀ᶠ i in l, B₁ i ⊆ B₂ i) :
    IsAsympHighProb l P B₂ := by
  rw [isAsympHighProb_iff] at h₁ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  exact hsub.mono fun i hi ↦ measure_mono (compl_subset_compl.mpr hi)

end HighProbCalculus

section LpMarkovAndCalculus

/-- Pointwise Markov bound on the upper tail `{ω | M * |a| < ‖X ω‖}` from an `L^p` integral bound
`∫ ‖X ω‖ ^ p dμ ≤ c * |a| ^ p` for `0 < p`, valid even when `a = 0` and without assuming
measurability of `X` beyond integrability of `‖X ·‖ ^ p`. -/
private theorem markov_tail_le_of_rpow_integral_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {X : Ω → E} {p c M a : ℝ}
    (hp : 0 < p) (hM : 0 < M)
    (hint : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ)
    (hbd : ∫ ω, ‖X ω‖ ^ p ∂μ ≤ c * |a| ^ p) :
    μ {ω | M * |a| < ‖X ω‖} ≤ ENNReal.ofReal (c / M ^ p) := by
  have hnn : ∀ ω, 0 ≤ ‖X ω‖ ^ p := fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hae : AEMeasurable (fun ω ↦ ENNReal.ofReal (‖X ω‖ ^ p)) μ :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlint : ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ p) ∂μ = ENNReal.ofReal (∫ ω, ‖X ω‖ ^ p ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)).symm
  by_cases ha : a = 0
  · subst ha
    have hzero : ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ p) ∂μ = 0 := by
      rw [hlint]
      apply ENNReal.ofReal_eq_zero.mpr
      simpa [abs_zero, Real.zero_rpow hp.ne'] using hbd
    have haez : ∀ᵐ ω ∂μ, ENNReal.ofReal (‖X ω‖ ^ p) = 0 :=
      (lintegral_eq_zero_iff' hae).mp hzero
    have hnull : μ {ω | M * |(0 : ℝ)| < ‖X ω‖} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp haez)
      have hpos : 0 < ‖X ω‖ := by simpa [abs_zero] using hω
      have hrpos : 0 < ‖X ω‖ ^ p := Real.rpow_pos_of_pos hpos p
      exact (ENNReal.ofReal_pos.mpr hrpos).ne'
    rw [hnull]
    exact zero_le
  · have hapos : 0 < |a| := abs_pos.mpr ha
    set t : ℝ := M ^ p * |a| ^ p
    have htpos : 0 < t := mul_pos (Real.rpow_pos_of_pos hM p) (Real.rpow_pos_of_pos hapos p)
    have hsub : {ω | M * |a| < ‖X ω‖} ⊆ {ω | ENNReal.ofReal t ≤ ENNReal.ofReal (‖X ω‖ ^ p)} := by
      intro ω hω
      have hle : (M * |a|) ^ p ≤ ‖X ω‖ ^ p :=
        Real.rpow_le_rpow (mul_nonneg hM.le hapos.le) (le_of_lt hω) hp.le
      rw [Real.mul_rpow hM.le hapos.le] at hle
      exact ENNReal.ofReal_le_ofReal hle
    have htne : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr htpos).ne'
    calc
      μ {ω | M * |a| < ‖X ω‖}
          ≤ μ {ω | ENNReal.ofReal t ≤ ENNReal.ofReal (‖X ω‖ ^ p)} := measure_mono hsub
      _ ≤ (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ p) ∂μ) / ENNReal.ofReal t :=
        meas_ge_le_lintegral_div hae htne ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (∫ ω, ‖X ω‖ ^ p ∂μ) / ENNReal.ofReal t := by rw [hlint]
      _ ≤ ENNReal.ofReal (c * |a| ^ p) / ENNReal.ofReal t :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hbd) _
      _ = ENNReal.ofReal (c * |a| ^ p / t) := (ENNReal.ofReal_div_of_pos htpos).symm
      _ = ENNReal.ofReal (c / M ^ p) := by
        congr 1
        have hap : |a| ^ p ≠ 0 := (Real.rpow_pos_of_pos hapos p).ne'
        dsimp only [t]
        field_simp [hap]

/-- Pointwise convexity inequality `‖x + y‖ ^ p ≤ 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p)` for `1 ≤ p`. -/
private theorem norm_add_rpow_le {E : Type*} [SeminormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p)
    (x y : E) :
    ‖x + y‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := by
  have h1 : ‖x + y‖ ^ p ≤ (‖x‖ + ‖y‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) (by linarith)
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr (norm_nonneg x)) (mem_Ici.mpr (norm_nonneg y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmid : (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖y‖ = (‖x‖ + ‖y‖) / 2 := by ring
  rw [hmid, Real.div_rpow (add_nonneg (norm_nonneg x) (norm_nonneg y)) (by norm_num : (0 : ℝ) ≤ 2)]
    at hconv
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h2 : (‖x‖ + ‖y‖) ^ p ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * ‖x‖ ^ p + (1 / 2 : ℝ) * ‖y‖ ^ p) := by
    have := mul_le_mul_of_nonneg_left hconv h2p.le
    rwa [mul_div_cancel₀ _ h2p.ne'] at this
  have h2sub : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  calc
    ‖x + y‖ ^ p ≤ (‖x‖ + ‖y‖) ^ p := h1
    _ ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * ‖x‖ ^ p + (1 / 2 : ℝ) * ‖y‖ ^ p) := h2
    _ = (2 : ℝ) ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := by
      rw [← h2sub]; ring

/-- Every `L^p` stochastic little-oh family is `L^p` stochastic big-oh at the same rate. -/
theorem IsLpLittleO.isLpBigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E i} {a : ι → ℝ}
    (h : IsLpLittleO p l P X a) :
    IsLpBigO p l P X a :=
  ⟨1, one_pos, h 1 one_pos⟩

/-- Markov bridge: `X_i = O_{L^p}(a_i)` with `p > 0` implies `X_i = O_{ℙ^*, ‖·‖}(a_i)`. -/
theorem IsLpBigO.isNormOuterBigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E i} {a : ι → ℝ}
    (hp : 0 < p) (h : IsLpBigO p l P X a) :
    IsNormOuterBigO l P X a := by
  rw [isLpBigO_iff] at h
  rw [isNormOuterBigO_iff]
  obtain ⟨C, hC, hev⟩ := h
  intro ε hε
  set M : ℝ := (C / ε) ^ (1 / p)
  have hM : 0 < M := Real.rpow_pos_of_pos (div_pos hC hε) _
  have hMp : M ^ p = C / ε := by
    dsimp only [M]
    rw [← Real.rpow_mul (div_pos hC hε).le, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨M, hM, hev.mono fun i ⟨hint, hbd⟩ ↦ ?_⟩
  have hmarkov := markov_tail_le_of_rpow_integral_le hp hM hint hbd
  rwa [hMp, div_div_cancel₀ hC.ne'] at hmarkov

/-- Markov bridge: `X_i = o_{L^p}(a_i)` with `p > 0` implies `X_i = o_{ℙ^*, ‖·‖}(a_i)`. -/
theorem IsLpLittleO.isNormOuterLittleO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E i} {a : ι → ℝ}
    (hp : 0 < p) (h : IsLpLittleO p l P X a) :
    IsNormOuterLittleO l P X a := by
  rw [isLpLittleO_iff] at h
  rw [isNormOuterLittleO_iff]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδtop : δ = ⊤
  · subst hδtop
    exact Filter.Eventually.of_forall fun _ ↦ le_top
  · have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
    have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
    have hev := h (δ.toReal * ε ^ p) (mul_pos hδr hεp)
    refine hev.mono fun i ⟨hint, hbd⟩ ↦ ?_
    have hmarkov :=
      markov_tail_le_of_rpow_integral_le hp hε hint hbd
    rwa [mul_div_cancel_right₀ _ hεp.ne', ENNReal.ofReal_toReal hδtop] at hmarkov

/-- Markov bridge on a fixed seminormed space: `X_i = O_{L^p}(a_i)` with `p > 0` implies
`X_i = O_{ℙ^*}(a_i)`. -/
theorem IsLpBigO.isOuterBigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E} {a : ι → ℝ}
    (hp : 0 < p) (h : IsLpBigO p l P X a) :
    IsOuterBigO l P X a := by
  simpa [isOuterBigO_iff] using (h.isNormOuterBigO hp)

/-- Markov bridge on a fixed seminormed space: `X_i = o_{L^p}(a_i)` with `p > 0` implies
`X_i = o_{ℙ^*}(a_i)`. -/
theorem IsLpLittleO.isOuterLittleO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E} {a : ι → ℝ}
    (hp : 0 < p) (h : IsLpLittleO p l P X a) :
    IsOuterLittleO l P X a := by
  simpa [isOuterLittleO_iff] using (h.isNormOuterLittleO hp)

/-- Markov bridge for measurable families on a fixed seminormed space: `X_i = O_{L^p}(a_i)` with
`p > 0` implies `X_i = O_P(a_i)`. -/
theorem IsLpBigO.isStochasticBigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E} {a : ι → ℝ}
    (hp : 0 < p) (hmeas : ∀ i, Measurable (X i)) (h : IsLpBigO p l P X a) :
    IsStochasticBigO l P X a :=
  ⟨hmeas, h.isOuterBigO hp⟩

/-- Markov bridge for measurable families on a fixed seminormed space: `X_i = o_{L^p}(a_i)` with
`p > 0` implies `X_i = o_P(a_i)`. -/
theorem IsLpLittleO.isStochasticLittleO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E} {a : ι → ℝ}
    (hp : 0 < p) (hmeas : ∀ i, Measurable (X i)) (h : IsLpLittleO p l P X a) :
    IsStochasticLittleO l P X a :=
  ⟨hmeas, h.isOuterLittleO hp⟩

/-- Sum of two eventually a.e.-strongly-measurable `O_{L^p}(a)` families is `O_{L^p}(a)` for
`1 ≤ p`. -/
theorem IsLpBigO.add {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X Y : ∀ i, Ω i → E i} {a : ι → ℝ}
    (hp : 1 ≤ p)
    (hXm : ∀ᶠ i in l, AEStronglyMeasurable (X i) (P i))
    (hYm : ∀ᶠ i in l, AEStronglyMeasurable (Y i) (P i))
    (hX : IsLpBigO p l P X a) (hY : IsLpBigO p l P Y a) :
    IsLpBigO p l P (fun i ω ↦ X i ω + Y i ω) a := by
  rw [isLpBigO_iff] at hX hY ⊢
  obtain ⟨C₁, hC₁, hev₁⟩ := hX
  obtain ⟨C₂, hC₂, hev₂⟩ := hY
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(2 : ℝ) ^ (p - 1) * (C₁ + C₂), mul_pos h2pos (add_pos hC₁ hC₂), ?_⟩
  filter_upwards [hXm, hYm, hev₁, hev₂] with i hXmi hYmi ⟨hXi, hXbd⟩ ⟨hYi, hYbd⟩
  have hcont : Continuous (fun v : E i ↦ ‖v‖ ^ p) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
  have haesm : AEStronglyMeasurable (fun ω ↦ ‖X i ω + Y i ω‖ ^ p) (P i) :=
    hcont.comp_aestronglyMeasurable (hXmi.add hYmi)
  have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ (p - 1) * (‖X i ω‖ ^ p + ‖Y i ω‖ ^ p)) (P i) :=
    (hXi.add hYi).const_mul _
  have hle : ∀ ω, ‖X i ω + Y i ω‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖X i ω‖ ^ p + ‖Y i ω‖ ^ p) :=
    fun ω ↦ norm_add_rpow_le hp (X i ω) (Y i ω)
  have hint : Integrable (fun ω ↦ ‖X i ω + Y i ω‖ ^ p) (P i) :=
    hdom.mono' haesm (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact hle ω)
  refine ⟨hint, ?_⟩
  calc
    ∫ ω, ‖X i ω + Y i ω‖ ^ p ∂(P i)
        ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (‖X i ω‖ ^ p + ‖Y i ω‖ ^ p) ∂(P i) :=
      integral_mono hint hdom hle
    _ = (2 : ℝ) ^ (p - 1) * ((∫ ω, ‖X i ω‖ ^ p ∂(P i)) + ∫ ω, ‖Y i ω‖ ^ p ∂(P i)) := by
      rw [integral_const_mul, integral_add hXi hYi]
    _ ≤ (2 : ℝ) ^ (p - 1) * (C₁ * |a i| ^ p + C₂ * |a i| ^ p) :=
      mul_le_mul_of_nonneg_left (add_le_add hXbd hYbd) h2pos.le
    _ = (2 : ℝ) ^ (p - 1) * (C₁ + C₂) * |a i| ^ p := by ring

/-- Sum of two eventually a.e.-strongly-measurable `o_{L^p}(a)` families is `o_{L^p}(a)` for
`1 ≤ p`. -/
theorem IsLpLittleO.add {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X Y : ∀ i, Ω i → E i} {a : ι → ℝ}
    (hp : 1 ≤ p)
    (hXm : ∀ᶠ i in l, AEStronglyMeasurable (X i) (P i))
    (hYm : ∀ᶠ i in l, AEStronglyMeasurable (Y i) (P i))
    (hX : IsLpLittleO p l P X a) (hY : IsLpLittleO p l P Y a) :
    IsLpLittleO p l P (fun i ω ↦ X i ω + Y i ω) a := by
  rw [isLpLittleO_iff] at hX hY ⊢
  intro ε hε
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  set η : ℝ := ε / (2 * (2 : ℝ) ^ (p - 1))
  have hη : 0 < η := div_pos hε (mul_pos two_pos h2pos)
  filter_upwards [hXm, hYm, hX η hη, hY η hη] with i hXmi hYmi ⟨hXi, hXbd⟩ ⟨hYi, hYbd⟩
  have hcont : Continuous (fun v : E i ↦ ‖v‖ ^ p) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
  have haesm : AEStronglyMeasurable (fun ω ↦ ‖X i ω + Y i ω‖ ^ p) (P i) :=
    hcont.comp_aestronglyMeasurable (hXmi.add hYmi)
  have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ (p - 1) * (‖X i ω‖ ^ p + ‖Y i ω‖ ^ p)) (P i) :=
    (hXi.add hYi).const_mul _
  have hle : ∀ ω, ‖X i ω + Y i ω‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖X i ω‖ ^ p + ‖Y i ω‖ ^ p) :=
    fun ω ↦ norm_add_rpow_le hp (X i ω) (Y i ω)
  have hint : Integrable (fun ω ↦ ‖X i ω + Y i ω‖ ^ p) (P i) :=
    hdom.mono' haesm (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact hle ω)
  refine ⟨hint, ?_⟩
  calc
    ∫ ω, ‖X i ω + Y i ω‖ ^ p ∂(P i)
        ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (‖X i ω‖ ^ p + ‖Y i ω‖ ^ p) ∂(P i) :=
      integral_mono hint hdom hle
    _ = (2 : ℝ) ^ (p - 1) * ((∫ ω, ‖X i ω‖ ^ p ∂(P i)) + ∫ ω, ‖Y i ω‖ ^ p ∂(P i)) := by
      rw [integral_const_mul, integral_add hXi hYi]
    _ ≤ (2 : ℝ) ^ (p - 1) * (η * |a i| ^ p + η * |a i| ^ p) :=
      mul_le_mul_of_nonneg_left (add_le_add hXbd hYbd) h2pos.le
    _ = ε * |a i| ^ p := by
      dsimp only [η]
      field_simp [h2pos.ne']
      ring

/-- Constant real scalar multiple of an `O_{L^p}(a)` family remains `O_{L^p}(a)`. -/
theorem IsLpBigO.const_smul {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E i} {a : ι → ℝ}
    (c : ℝ) (h : IsLpBigO p l P X a) :
    IsLpBigO p l P (fun i ω ↦ c • X i ω) a := by
  rw [isLpBigO_iff] at h ⊢
  obtain ⟨C, hC, hev⟩ := h
  have hcp_nn : 0 ≤ ‖c‖ ^ p := Real.rpow_nonneg (norm_nonneg c) p
  by_cases hcp : ‖c‖ ^ p = 0
  · refine ⟨1, one_pos, hev.mono fun i ⟨hint, _⟩ ↦ ?_⟩
    have heq : (fun ω ↦ ‖c • X i ω‖ ^ p) = fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), hcp, zero_mul]
    rw [heq]
    exact ⟨integrable_zero _ _ _, by
      rw [integral_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) p)⟩
  · have hcp_pos : 0 < ‖c‖ ^ p := lt_of_le_of_ne hcp_nn (Ne.symm hcp)
    refine ⟨‖c‖ ^ p * C, mul_pos hcp_pos hC, hev.mono fun i ⟨hint, hbd⟩ ↦ ?_⟩
    have heq : (fun ω ↦ ‖c • X i ω‖ ^ p) = fun ω ↦ ‖c‖ ^ p * ‖X i ω‖ ^ p := by
      ext ω
      rw [norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
    rw [heq]
    refine ⟨hint.const_mul _, ?_⟩
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbd hcp_nn

/-- Constant real scalar multiple of an `o_{L^p}(a)` family remains `o_{L^p}(a)`. -/
theorem IsLpLittleO.const_smul {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E i} {a : ι → ℝ}
    (c : ℝ) (h : IsLpLittleO p l P X a) :
    IsLpLittleO p l P (fun i ω ↦ c • X i ω) a := by
  rw [isLpLittleO_iff] at h ⊢
  intro ε hε
  have hcp_nn : 0 ≤ ‖c‖ ^ p := Real.rpow_nonneg (norm_nonneg c) p
  by_cases hcp : ‖c‖ ^ p = 0
  · refine (h 1 one_pos).mono fun i ⟨_, _⟩ ↦ ?_
    have heq : (fun ω ↦ ‖c • X i ω‖ ^ p) = fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), hcp, zero_mul]
    rw [heq]
    exact ⟨integrable_zero _ _ _, by
      rw [integral_zero]
      exact mul_nonneg hε.le (Real.rpow_nonneg (abs_nonneg _) p)⟩
  · have hcp_pos : 0 < ‖c‖ ^ p := lt_of_le_of_ne hcp_nn (Ne.symm hcp)
    refine (h (ε / ‖c‖ ^ p) (div_pos hε hcp_pos)).mono fun i ⟨hint, hbd⟩ ↦ ?_
    have heq : (fun ω ↦ ‖c • X i ω‖ ^ p) = fun ω ↦ ‖c‖ ^ p * ‖X i ω‖ ^ p := by
      ext ω
      rw [norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
    rw [heq]
    refine ⟨hint.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc
      ‖c‖ ^ p * ∫ ω, ‖X i ω‖ ^ p ∂(P i)
          ≤ ‖c‖ ^ p * (ε / ‖c‖ ^ p * |a i| ^ p) := mul_le_mul_of_nonneg_left hbd hcp_nn
      _ = ε * |a i| ^ p := by field_simp [hcp_pos.ne']

/-- Rate monotonicity for `O_{L^p}` when `0 ≤ p` and `|a i| ≤ |b i|` eventually. -/
theorem IsLpBigO.mono_rate {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E i} {a b : ι → ℝ}
    (hp : 0 ≤ p) (hab : ∀ᶠ i in l, |a i| ≤ |b i|) (h : IsLpBigO p l P X a) :
    IsLpBigO p l P X b := by
  rw [isLpBigO_iff] at h ⊢
  obtain ⟨C, hC, hev⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, hab] with i ⟨hint, hbd⟩ hi
  refine ⟨hint, hbd.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hi hp) hC.le

/-- Rate monotonicity for `o_{L^p}` when `0 ≤ p` and `|a i| ≤ |b i|` eventually. -/
theorem IsLpLittleO.mono_rate {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {p : ℝ} {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E i} {a b : ι → ℝ}
    (hp : 0 ≤ p) (hab : ∀ᶠ i in l, |a i| ≤ |b i|) (h : IsLpLittleO p l P X a) :
    IsLpLittleO p l P X b := by
  rw [isLpLittleO_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε, hab] with i ⟨hint, hbd⟩ hi
  refine ⟨hint, hbd.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hi hp) hε.le

end LpMarkovAndCalculus

section MultiplicationAndLocalization

/-- Product of two real-valued outer big-oh families satisfies `O_{ℙ^*}(a) · O_{ℙ^*}(b) =
O_{ℙ^*}(a · b)`. -/
theorem IsOuterBigO.mul_real {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ} {a b : ι → ℝ}
    (hX : IsOuterBigO l P X a) (hY : IsOuterBigO l P Y b) :
    IsOuterBigO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) := by
  rw [isOuterBigO_iff] at hX hY ⊢
  intro ε hε
  obtain ⟨M₁, hM₁, hev₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, (hev₁.and hev₂).mono fun i ⟨hi₁, hi₂⟩ ↦ ?_⟩
  have hsub : {ω | M₁ * M₂ * |a i * b i| < ‖X i ω * Y i ω‖} ⊆
      {ω | M₁ * |a i| < ‖X i ω‖} ∪ {ω | M₂ * |b i| < ‖Y i ω‖} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    have hmul : ‖X i ω‖ * ‖Y i ω‖ ≤ (M₁ * |a i|) * (M₂ * |b i|) :=
      mul_le_mul hnot.1 hnot.2 (norm_nonneg _) (mul_nonneg hM₁.le (abs_nonneg _))
    have hlt : M₁ * M₂ * (|a i| * |b i|) < ‖X i ω‖ * ‖Y i ω‖ := by
      simpa [abs_mul, norm_mul] using hω
    linarith
  calc
    P i {ω | M₁ * M₂ * |a i * b i| < ‖X i ω * Y i ω‖}
        ≤ P i {ω | M₁ * |a i| < ‖X i ω‖} + P i {ω | M₂ * |b i| < ‖Y i ω‖} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hi₁ hi₂
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Product of a real-valued `o_{ℙ^*}(a)` family and a real-valued `O_{ℙ^*}(b)` family satisfies
`o_{ℙ^*}(a) · O_{ℙ^*}(b) = o_{ℙ^*}(a · b)`. -/
theorem IsOuterLittleO.mul_outerBigO_real {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ} {a b : ι → ℝ}
    (hX : IsOuterLittleO l P X a) (hY : IsOuterBigO l P Y b) :
    IsOuterLittleO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) := by
  rw [isOuterLittleO_iff] at hX ⊢
  rw [isOuterBigO_iff] at hY
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδtop : δ = ⊤
  · subst hδtop
    exact Filter.Eventually.of_forall fun _ ↦ le_top
  · have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
    obtain ⟨M, hM, hevY⟩ := hY (δ.toReal / 2) (half_pos hδr)
    have hXev : ∀ᶠ i in l,
        P i {ω | (ε / M) * |a i| < ‖X i ω‖} ≤ ENNReal.ofReal (δ.toReal / 2) := by
      have hlt := (hX (ε / M) (div_pos hε hM)).eventually
        (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδr)))
      exact hlt.mono fun _ hi ↦ hi.le
    filter_upwards [hXev, hevY] with i hiX hiY
    have hsub : {ω | ε * |a i * b i| < ‖X i ω * Y i ω‖} ⊆
        {ω | (ε / M) * |a i| < ‖X i ω‖} ∪ {ω | M * |b i| < ‖Y i ω‖} := by
      intro ω hω
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      have hmul : ‖X i ω‖ * ‖Y i ω‖ ≤ ((ε / M) * |a i|) * (M * |b i|) :=
        mul_le_mul hnot.1 hnot.2 (norm_nonneg _)
          (mul_nonneg (div_pos hε hM).le (abs_nonneg _))
      have hEq : ((ε / M) * |a i|) * (M * |b i|) = ε * (|a i| * |b i|) := by
        field_simp [hM.ne']
      have hlt : ε * (|a i| * |b i|) < ‖X i ω‖ * ‖Y i ω‖ := by
        simpa [abs_mul, norm_mul] using hω
      linarith
    calc
      P i {ω | ε * |a i * b i| < ‖X i ω * Y i ω‖}
          ≤ P i {ω | (ε / M) * |a i| < ‖X i ω‖} + P i {ω | M * |b i| < ‖Y i ω‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (δ.toReal / 2) + ENNReal.ofReal (δ.toReal / 2) :=
        add_le_add hiX hiY
      _ = ENNReal.ofReal δ.toReal := by
        rw [← ENNReal.ofReal_add (half_pos hδr).le (half_pos hδr).le, add_halves]
      _ = δ := ENNReal.ofReal_toReal hδtop

/-- Product of a real-valued `O_{ℙ^*}(a)` family and a real-valued `o_{ℙ^*}(b)` family satisfies
`O_{ℙ^*}(a) · o_{ℙ^*}(b) = o_{ℙ^*}(a · b)`. -/
theorem IsOuterBigO.mul_outerLittleO_real {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ} {a b : ι → ℝ}
    (hX : IsOuterBigO l P X a) (hY : IsOuterLittleO l P Y b) :
    IsOuterLittleO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) := by
  have h := hY.mul_outerBigO_real hX
  simpa [mul_comm] using h

/-- Product of two real-valued outer little-oh families satisfies `o_{ℙ^*}(a) · o_{ℙ^*}(b) =
o_{ℙ^*}(a · b)`. -/
theorem IsOuterLittleO.mul_real {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ} {a b : ι → ℝ}
    (hX : IsOuterLittleO l P X a) (hY : IsOuterLittleO l P Y b) :
    IsOuterLittleO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) :=
  hX.mul_outerBigO_real hY.isOuterBigO

/-- Product of two real-valued `O_P` families satisfies `O_P(a) · O_P(b) = O_P(a · b)`. -/
theorem IsStochasticBigO.mul {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ} {a b : ι → ℝ}
    (hX : IsStochasticBigO l P X a) (hY : IsStochasticBigO l P Y b) :
    IsStochasticBigO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) :=
  ⟨fun i ↦ (hX.1 i).mul (hY.1 i), hX.2.mul_real hY.2⟩

/-- Product of a real-valued `o_P(a)` family and a real-valued `O_P(b)` family satisfies
`o_P(a) · O_P(b) = o_P(a · b)`. -/
theorem IsStochasticLittleO.mul_bigO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ} {a b : ι → ℝ}
    (hX : IsStochasticLittleO l P X a) (hY : IsStochasticBigO l P Y b) :
    IsStochasticLittleO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) :=
  ⟨fun i ↦ (hX.1 i).mul (hY.1 i), hX.2.mul_outerBigO_real hY.2⟩

/-- Product of a real-valued `O_P(a)` family and a real-valued `o_P(b)` family satisfies
`O_P(a) · o_P(b) = o_P(a · b)`. -/
theorem IsStochasticBigO.mul_littleO {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ} {a b : ι → ℝ}
    (hX : IsStochasticBigO l P X a) (hY : IsStochasticLittleO l P Y b) :
    IsStochasticLittleO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) :=
  ⟨fun i ↦ (hX.1 i).mul (hY.1 i), hX.2.mul_outerLittleO_real hY.2⟩

/-- Product of two real-valued `o_P` families satisfies `o_P(a) · o_P(b) = o_P(a · b)`. -/
theorem IsStochasticLittleO.mul {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ} {a b : ι → ℝ}
    (hX : IsStochasticLittleO l P X a) (hY : IsStochasticLittleO l P Y b) :
    IsStochasticLittleO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) :=
  ⟨fun i ↦ (hX.1 i).mul (hY.1 i), hX.2.mul_real hY.2⟩

/-- High-probability localization for `O_{ℙ^*, ‖·‖}`: if `‖X i ω‖ ≤ C * |a i|` holds eventually on
an asymptotically high-probability family `B i`, then `X_i = O_{ℙ^*, ‖·‖}(a_i)`. -/
theorem IsNormOuterBigO.of_bound_on_highProb {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {B : ∀ i, Set (Ω i)}
    {X : ∀ i, Ω i → E i} {a : ι → ℝ}
    (hB : IsAsympHighProb l P B)
    (hbd : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ ω ∈ B i, ‖X i ω‖ ≤ C * |a i|) :
    IsNormOuterBigO l P X a := by
  rw [isAsympHighProb_iff] at hB
  rw [isNormOuterBigO_iff]
  obtain ⟨C, hC, hev⟩ := hbd
  intro ε hε
  refine ⟨C, hC, ?_⟩
  have hBev : ∀ᶠ i in l, P i (B i)ᶜ ≤ ENNReal.ofReal ε :=
    (hB.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).mono fun _ hi ↦ hi.le
  filter_upwards [hev, hBev] with i hbi hpi
  have hsub : {ω | C * |a i| < ‖X i ω‖} ⊆ (B i)ᶜ := by
    intro ω hω hmem
    exact not_le.mpr hω (hbi ω hmem)
  exact (measure_mono hsub).trans hpi

/-- High-probability localization for `o_{ℙ^*, ‖·‖}`: if for every `ε > 0`, `‖X i ω‖ ≤ ε * |a i|`
holds eventually on an asymptotically high-probability family `B i`, then
`X_i = o_{ℙ^*, ‖·‖}(a_i)`. -/
theorem IsNormOuterLittleO.of_bound_on_highProb {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {B : ∀ i, Set (Ω i)}
    {X : ∀ i, Ω i → E i} {a : ι → ℝ}
    (hB : IsAsympHighProb l P B)
    (hbd : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ ω ∈ B i, ‖X i ω‖ ≤ ε * |a i|) :
    IsNormOuterLittleO l P X a := by
  rw [isAsympHighProb_iff] at hB
  rw [isNormOuterLittleO_iff]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  refine (hbd ε hε).mono fun i hbi ↦ measure_mono fun ω hω hmem ↦ ?_
  exact not_le.mpr hω (hbi ω hmem)

/-- High-probability localization for `O_{ℙ^*}` on a fixed seminormed space. -/
theorem IsOuterBigO.of_bound_on_highProb {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {B : ∀ i, Set (Ω i)}
    {X : ∀ i, Ω i → E} {a : ι → ℝ}
    (hB : IsAsympHighProb l P B)
    (hbd : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ ω ∈ B i, ‖X i ω‖ ≤ C * |a i|) :
    IsOuterBigO l P X a := by
  simpa [isOuterBigO_iff] using IsNormOuterBigO.of_bound_on_highProb hB hbd

/-- High-probability localization for `o_{ℙ^*}` on a fixed seminormed space. -/
theorem IsOuterLittleO.of_bound_on_highProb {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {B : ∀ i, Set (Ω i)}
    {X : ∀ i, Ω i → E} {a : ι → ℝ}
    (hB : IsAsympHighProb l P B)
    (hbd : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ ω ∈ B i, ‖X i ω‖ ≤ ε * |a i|) :
    IsOuterLittleO l P X a := by
  simpa [isOuterLittleO_iff] using IsNormOuterLittleO.of_bound_on_highProb hB hbd

/-- Truncation by an asymptotically high-probability event has `o_{ℙ^*, ‖·‖}(a)` remainder for
every rate sequence `a : ι → ℝ`. -/
theorem IsNormOuterLittleO.sub_indicator_of_highProb {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {B : ∀ i, Set (Ω i)}
    (X : ∀ i, Ω i → E i) (a : ι → ℝ)
    (hB : IsAsympHighProb l P B) :
    IsNormOuterLittleO l P (fun i ω ↦ X i ω - (B i).indicator (X i) ω) a := by
  refine IsNormOuterLittleO.of_bound_on_highProb hB fun ε hε ↦
    Filter.Eventually.of_forall fun i ω hω ↦ ?_
  simp [indicator_of_mem hω, mul_nonneg hε.le (abs_nonneg _)]

end MultiplicationAndLocalization

section Witness

/-- Non-degenerate Gaussian witness for `L^2` stochastic order and Markov bridges under
`gaussianReal 0 1`:
1. the identity variable `ω` is `O_{L^2}(1)` and therefore `O_P(1)`, while not `o_{L^2}(1)`;
2. the rescaled variable `ω / (n + 1)` is `o_{L^2}(1)` and therefore `o_P(1)`. -/
theorem exists_lpStochasticOrder_witness :
    let P : ℕ → Measure ℝ := fun _ ↦ ProbabilityTheory.gaussianReal 0 1
    IsLpBigO 2 atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) ∧
      IsStochasticBigO atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) ∧
      ¬ IsLpLittleO 2 atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) ∧
      IsLpLittleO 2 atTop P (fun n ω ↦ ω / ((n : ℝ) + 1)) (fun _ ↦ 1) ∧
      IsStochasticLittleO atTop P (fun n ω ↦ ω / ((n : ℝ) + 1)) (fun _ ↦ 1) := by
  intro P
  have hmem2 : MemLp (fun ω : ℝ ↦ ω) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hint_sq : Integrable (fun ω : ℝ ↦ ‖ω‖ ^ (2 : ℝ)) (gaussianReal 0 1) := by
    have hsq : Integrable (fun ω : ℝ ↦ ‖ω‖ ^ (2 : ℕ)) (gaussianReal 0 1) :=
      hmem2.integrable_norm_pow (by norm_num)
    simpa [Real.rpow_two] using hsq
  have hint_pos : 0 < ∫ ω, ‖ω‖ ^ (2 : ℝ) ∂(gaussianReal 0 1) := by
    have hvar : variance (fun ω : ℝ ↦ ω) (gaussianReal 0 1) = 1 := by
      simp
    have hmean : ∫ ω : ℝ, ω ∂(gaussianReal 0 1) = 0 := by
      simp
    have heq : ∫ ω : ℝ, ‖ω‖ ^ (2 : ℝ) ∂(gaussianReal 0 1) = 1 := by
      have hv : variance (fun ω : ℝ ↦ ω) (gaussianReal 0 1) =
          ∫ ω : ℝ, ω ^ 2 ∂(gaussianReal 0 1) - (∫ ω : ℝ, ω ∂(gaussianReal 0 1)) ^ 2 :=
        variance_eq_sub hmem2
      rw [hvar, hmean, zero_pow two_ne_zero, sub_zero] at hv
      have hfn : (fun ω : ℝ ↦ ‖ω‖ ^ (2 : ℝ)) = fun ω : ℝ ↦ ω ^ 2 := by
        ext ω; simp
      rw [hfn, ← hv]
    linarith
  set I : ℝ := ∫ ω, ‖ω‖ ^ (2 : ℝ) ∂(gaussianReal 0 1)
  have hLpBig : IsLpBigO 2 atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) := by
    refine ⟨I, hint_pos, Filter.Eventually.of_forall fun _ ↦ ⟨hint_sq, ?_⟩⟩
    simp [I, P]
  have hStochBig : IsStochasticBigO atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) :=
    hLpBig.isStochasticBigO two_pos (fun _ ↦ measurable_id)
  have hNotLpLit : ¬ IsLpLittleO 2 atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) := by
    intro h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (I / 2) (half_pos hint_pos))
    have hle := (hN N le_rfl).2
    simp only [abs_one, Real.one_rpow, mul_one, P] at hle
    linarith
  have hLpLit : IsLpLittleO 2 atTop P (fun n ω ↦ ω / ((n : ℝ) + 1)) (fun _ ↦ 1) := by
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(2 : ℝ)) * I) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop two_pos).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [zero_mul] using h1.mul_const I
    refine (ht.eventually (Iio_mem_nhds hε)).mono fun n hn ↦ ?_
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfn : (fun ω : ℝ ↦ ‖ω / ((n : ℝ) + 1)‖ ^ (2 : ℝ)) =
        fun ω : ℝ ↦ ((n : ℝ) + 1) ^ (-(2 : ℝ)) * ‖ω‖ ^ (2 : ℝ) := by
      ext ω
      rw [norm_div, Real.norm_of_nonneg hnpos.le,
        Real.div_rpow (norm_nonneg ω) hnpos.le, div_eq_inv_mul, ← Real.rpow_neg hnpos.le]
    rw [hfn]
    refine ⟨hint_sq.const_mul _, ?_⟩
    rw [integral_const_mul]
    simpa [I] using hn.le
  have hStochLit : IsStochasticLittleO atTop P (fun n ω ↦ ω / ((n : ℝ) + 1)) (fun _ ↦ 1) :=
    hLpLit.isStochasticLittleO two_pos (fun _ ↦ measurable_id.div_const _)
  exact ⟨hLpBig, hStochBig, hNotLpLit, hLpLit, hStochLit⟩

end Witness

end ProbabilityTheory
