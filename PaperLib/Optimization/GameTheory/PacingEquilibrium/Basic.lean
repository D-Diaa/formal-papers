module

public import PaperLib.Optimization.GameTheory.BidGap
public import PaperLib.Optimization.GameTheory.FisherMarket.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Price Pacing Equilibria and Constrained Eisenberg–Gale Duality

This module develops the foundational theory of continuum (limit) and finite First-Price Pacing
Equilibria (FPPE), establishing expenditure/revenue identities, complementary slackness, strict
complementarity, constrained Eisenberg–Gale dual optimality over `(0, 1]^ι`, equilibrium price
and pacing multiplier uniqueness, supply-budget scale invariance, and asymmetric `Fin 2` witnesses
(including failure of buyer-wise valuation scaling invariance) under standard Lean axioms.

## Main declarations

- **Continuum (limit) FPPE**: `GameTheory.fppeExpenditure`, `GameTheory.fppeLeftover`,
  `GameTheory.fppeRevenue`, `GameTheory.pacedBuyers`, `GameTheory.unpacedBuyers`,
  `GameTheory.IsLimitFPPE`, `GameTheory.IsStrictComplementaryFPPE`, complementary slackness,
  revenue-expenditure and paced-budget identities, unique-winner allocation under positive
  `GameTheory.bidGap`, constrained Eisenberg–Gale dual optimality (`IsLimitFPPE.egDualObj_le`,
  `IsLimitFPPE.egDualObj_lt`), uniqueness (`IsLimitFPPE.eq_of_isLimitFPPE`), and supply-budget
  scale invariance (`IsLimitFPPE.scale_budget_supply`).
- **Finite FPPE and witnesses**: `GameTheory.finiteFppeExpenditure`,
  `GameTheory.finiteFppeLeftover`, `GameTheory.finiteFppeRevenue`, `GameTheory.IsFiniteFPPE`,
  `GameTheory.IsStrictComplementaryFiniteFPPE`, counting-measure embedding `IsFiniteFPPE.toLimit`,
  finite dual optimality and uniqueness, finite scale invariance, asymmetric `Fin 2` strict
  complementarity witnesses, and a valuation-scaling non-invariance witness.
-/

public section

open MeasureTheory

namespace GameTheory

/-! ### 1. Continuum (Limit) First-Price Pacing Equilibrium -/

section LimitFPPE

/-- Buyer expenditure `∫ θ, x_i θ * p θ ∂μ` in a continuum First-Price Pacing Equilibrium. -/
noncomputable def fppeExpenditure {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p x_i : Θ → ℝ) : ℝ :=
  ∫ θ, x_i θ * p θ ∂μ

/-- Unapplied definitional equality for `GameTheory.fppeExpenditure`. -/
theorem fppeExpenditure_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) :
    fppeExpenditure μ = fun p x_i ↦ ∫ θ, x_i θ * p θ ∂μ := by rfl

/-- Evaluation formula for `GameTheory.fppeExpenditure`. -/
@[simp] theorem fppeExpenditure_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p x_i : Θ → ℝ) : fppeExpenditure μ p x_i = ∫ θ, x_i θ * p θ ∂μ := by rfl

/-- Buyer leftover budget `b_i - fppeExpenditure μ p x_i` in a continuum FPPE. -/
noncomputable def fppeLeftover {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (b_i : ℝ)
    (p x_i : Θ → ℝ) : ℝ :=
  b_i - fppeExpenditure μ p x_i

/-- Unapplied definitional equality for `GameTheory.fppeLeftover`. -/
theorem fppeLeftover_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (b_i : ℝ) :
    fppeLeftover μ b_i = fun p x_i ↦ b_i - fppeExpenditure μ p x_i := by rfl

/-- Evaluation formula for `GameTheory.fppeLeftover`. -/
@[simp] theorem fppeLeftover_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (b_i : ℝ)
    (p x_i : Θ → ℝ) : fppeLeftover μ b_i p x_i = b_i - fppeExpenditure μ p x_i := by rfl

/-- Seller total revenue `∫ θ, p θ ∂μ` in a continuum FPPE. -/
noncomputable def fppeRevenue {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (p : Θ → ℝ) : ℝ :=
  ∫ θ, p θ ∂μ

/-- Unapplied definitional equality for `GameTheory.fppeRevenue`. -/
theorem fppeRevenue_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) :
    fppeRevenue μ = fun p ↦ ∫ θ, p θ ∂μ := by rfl

/-- Evaluation formula for `GameTheory.fppeRevenue`. -/
@[simp] theorem fppeRevenue_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (p : Θ → ℝ) :
    fppeRevenue μ p = ∫ θ, p θ ∂μ := by rfl

/-- Set of strictly paced buyers `{i | β i < 1}` for a pacing profile `β`. -/
def pacedBuyers {ι : Type*} (β : ι → ℝ) : Set ι :=
  {i | β i < 1}

/-- Unapplied definitional equality for `GameTheory.pacedBuyers`. -/
theorem pacedBuyers_def {ι : Type*} : (pacedBuyers (ι := ι)) = fun β ↦ {i | β i < 1} := by rfl

/-- Evaluation formula for `GameTheory.pacedBuyers`. -/
theorem pacedBuyers_apply {ι : Type*} (β : ι → ℝ) : pacedBuyers β = {i | β i < 1} := by rfl

/-- Membership characterization for `GameTheory.pacedBuyers`. -/
@[simp] theorem mem_pacedBuyers_iff {ι : Type*} {β : ι → ℝ} {i : ι} :
    i ∈ pacedBuyers β ↔ β i < 1 := by rfl

/-- Set of unpaced buyers `{i | β i = 1}` for a pacing profile `β`. -/
def unpacedBuyers {ι : Type*} (β : ι → ℝ) : Set ι :=
  {i | β i = 1}

/-- Unapplied definitional equality for `GameTheory.unpacedBuyers`. -/
theorem unpacedBuyers_def {ι : Type*} :
    (unpacedBuyers (ι := ι)) = fun β ↦ {i | β i = 1} := by rfl

/-- Evaluation formula for `GameTheory.unpacedBuyers`. -/
theorem unpacedBuyers_apply {ι : Type*} (β : ι → ℝ) : unpacedBuyers β = {i | β i = 1} := by rfl

/-- Membership characterization for `GameTheory.unpacedBuyers`. -/
@[simp] theorem mem_unpacedBuyers_iff {ι : Type*} {β : ι → ℝ} {i : ι} :
    i ∈ unpacedBuyers β ↔ β i = 1 := by rfl

/-- Continuum (limit) First-Price Pacing Equilibrium `(β, p, x)` over supply measure `μ`,
budgets `b`, and valuations `v`. -/
def IsLimitFPPE {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    (μ : Measure Θ) (b : ι → ℝ) (v : ι → Θ → ℝ) (β : ι → ℝ) (p : Θ → ℝ)
    (x : ι → Θ → ℝ) : Prop :=
  (∀ i, β i ∈ Set.Icc 0 1) ∧
    (∀ θ, 0 ≤ p θ) ∧
    Integrable p μ ∧
    (∀ θ, p θ = egBidMax β (fun i ↦ v i θ)) ∧
    (∀ i θ, x i θ ∈ Set.Icc 0 1) ∧
    (∀ i, AEStronglyMeasurable (x i) μ) ∧
    (∀ i θ, 0 < x i θ → β i * v i θ = egBidMax β (fun k ↦ v k θ)) ∧
    (∀ i, fppeExpenditure μ p (x i) ≤ b i) ∧
    (∀ θ, ∑ i, x i θ ≤ 1) ∧
    (∀ θ, 0 < p θ → ∑ i, x i θ = 1) ∧
    (∀ i, fppeExpenditure μ p (x i) < b i → β i = 1)

/-- Unapplied definitional equality for `GameTheory.IsLimitFPPE`. -/
theorem isLimitFPPE_def {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    (μ : Measure Θ) (b : ι → ℝ) (v : ι → Θ → ℝ) (β : ι → ℝ) (p : Θ → ℝ)
    (x : ι → Θ → ℝ) :
    IsLimitFPPE μ b v β p x =
      ((∀ i, β i ∈ Set.Icc 0 1) ∧
        (∀ θ, 0 ≤ p θ) ∧
        Integrable p μ ∧
        (∀ θ, p θ = egBidMax β (fun i ↦ v i θ)) ∧
        (∀ i θ, x i θ ∈ Set.Icc 0 1) ∧
        (∀ i, AEStronglyMeasurable (x i) μ) ∧
        (∀ i θ, 0 < x i θ → β i * v i θ = egBidMax β (fun k ↦ v k θ)) ∧
        (∀ i, fppeExpenditure μ p (x i) ≤ b i) ∧
        (∀ θ, ∑ i, x i θ ≤ 1) ∧
        (∀ θ, 0 < p θ → ∑ i, x i θ = 1) ∧
        (∀ i, fppeExpenditure μ p (x i) < b i → β i = 1)) := by rfl

/-- Logical characterization of `GameTheory.IsLimitFPPE`. -/
theorem isLimitFPPE_iff {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ}
    {x : ι → Θ → ℝ} :
    IsLimitFPPE μ b v β p x ↔
      (∀ i, β i ∈ Set.Icc 0 1) ∧
        (∀ θ, 0 ≤ p θ) ∧
        Integrable p μ ∧
        (∀ θ, p θ = egBidMax β (fun i ↦ v i θ)) ∧
        (∀ i θ, x i θ ∈ Set.Icc 0 1) ∧
        (∀ i, AEStronglyMeasurable (x i) μ) ∧
        (∀ i θ, 0 < x i θ → β i * v i θ = egBidMax β (fun k ↦ v k θ)) ∧
        (∀ i, fppeExpenditure μ p (x i) ≤ b i) ∧
        (∀ θ, ∑ i, x i θ ≤ 1) ∧
        (∀ θ, 0 < p θ → ∑ i, x i θ = 1) ∧
        (∀ i, fppeExpenditure μ p (x i) < b i → β i = 1) := by rfl

/-- Pacing multiplier interval `β i ∈ [0, 1]` in a continuum FPPE. -/
theorem IsLimitFPPE.pacing_mem {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (i : ι) : β i ∈ Set.Icc 0 1 := h.1 i

/-- Nonnegativity of pacing multiplier `β i` in a continuum FPPE. -/
theorem IsLimitFPPE.pacing_nonneg {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (i : ι) : 0 ≤ β i := (h.1 i).1

/-- Upper bound `β i ≤ 1` in a continuum FPPE. -/
theorem IsLimitFPPE.pacing_le_one {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (i : ι) : β i ≤ 1 := (h.1 i).2

/-- Nonnegativity of prices `p θ` in a continuum FPPE. -/
theorem IsLimitFPPE.price_nonneg {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (θ : Θ) : 0 ≤ p θ := h.2.1 θ

/-- Integrability of prices `p` under `μ` in a continuum FPPE. -/
theorem IsLimitFPPE.integrable_price {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) : Integrable p μ := h.2.2.1

/-- First-price condition `p θ = egBidMax β (fun i ↦ v i θ)` in a continuum FPPE. -/
theorem IsLimitFPPE.price_eq_egBidMax {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (θ : Θ) :
    p θ = egBidMax β (fun i ↦ v i θ) := h.2.2.2.1 θ

/-- Allocation interval `x i θ ∈ [0, 1]` in a continuum FPPE. -/
theorem IsLimitFPPE.alloc_mem {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (i : ι) (θ : Θ) : x i θ ∈ Set.Icc 0 1 := h.2.2.2.2.1 i θ

/-- Nonnegativity of allocation `x i θ` in a continuum FPPE. -/
theorem IsLimitFPPE.alloc_nonneg {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (i : ι) (θ : Θ) : 0 ≤ x i θ := (h.2.2.2.2.1 i θ).1

/-- Upper bound `x i θ ≤ 1` in a continuum FPPE. -/
theorem IsLimitFPPE.alloc_le_one {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (i : ι) (θ : Θ) : x i θ ≤ 1 := (h.2.2.2.2.1 i θ).2

/-- Measurability of buyer `i`'s allocation `x i` with respect to `μ` in a continuum FPPE. -/
theorem IsLimitFPPE.aestronglyMeasurable_alloc {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) (i : ι) :
    AEStronglyMeasurable (x i) μ := h.2.2.2.2.2.1 i

/-- Winner-takes-only-highest-bid condition in a continuum FPPE. -/
theorem IsLimitFPPE.winner_bid_eq_egBidMax {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) {i : ι} {θ : Θ}
    (hx : 0 < x i θ) : β i * v i θ = egBidMax β (fun k ↦ v k θ) :=
  h.2.2.2.2.2.2.1 i θ hx

/-- Budget feasibility `fppeExpenditure μ p (x i) ≤ b i` in a continuum FPPE. -/
theorem IsLimitFPPE.expenditure_le {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (i : ι) : fppeExpenditure μ p (x i) ≤ b i :=
  h.2.2.2.2.2.2.2.1 i

/-- Supply feasibility `∑ i, x i θ ≤ 1` in a continuum FPPE. -/
theorem IsLimitFPPE.sum_le_one {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (θ : Θ) : ∑ i, x i θ ≤ 1 :=
  h.2.2.2.2.2.2.2.2.1 θ

/-- Full allocation `∑ i, x i θ = 1` whenever price is positive in a continuum FPPE. -/
theorem IsLimitFPPE.sum_eq_one_of_price_pos {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) {θ : Θ} (hp : 0 < p θ) :
    ∑ i, x i θ = 1 :=
  h.2.2.2.2.2.2.2.2.2.1 θ hp

/-- Pacing complementary slackness: strictly positive leftover forces `β i = 1`. -/
theorem IsLimitFPPE.eq_one_of_expenditure_lt {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) (i : ι)
    (hlt : fppeExpenditure μ p (x i) < b i) : β i = 1 :=
  h.2.2.2.2.2.2.2.2.2.2 i hlt

/-- Strictly complementary continuum FPPE: `IsLimitFPPE` together with strictly positive leftover
budget for every unpaced buyer `β i = 1`. -/
def IsStrictComplementaryFPPE {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    (μ : Measure Θ) (b : ι → ℝ) (v : ι → Θ → ℝ) (β : ι → ℝ) (p : Θ → ℝ)
    (x : ι → Θ → ℝ) : Prop :=
  IsLimitFPPE μ b v β p x ∧ ∀ i, β i = 1 → 0 < fppeLeftover μ (b i) p (x i)

/-- Unapplied definitional equality for `GameTheory.IsStrictComplementaryFPPE`. -/
theorem isStrictComplementaryFPPE_def {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    (μ : Measure Θ) (b : ι → ℝ) (v : ι → Θ → ℝ) (β : ι → ℝ) (p : Θ → ℝ)
    (x : ι → Θ → ℝ) :
    IsStrictComplementaryFPPE μ b v β p x =
      (IsLimitFPPE μ b v β p x ∧ ∀ i, β i = 1 → 0 < fppeLeftover μ (b i) p (x i)) := by rfl

/-- Logical characterization of `GameTheory.IsStrictComplementaryFPPE`. -/
theorem isStrictComplementaryFPPE_iff {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} :
    IsStrictComplementaryFPPE μ b v β p x ↔
      IsLimitFPPE μ b v β p x ∧ ∀ i, β i = 1 → 0 < fppeLeftover μ (b i) p (x i) := by rfl

/-- Underlying continuum FPPE of a strictly complementary continuum FPPE. -/
theorem IsStrictComplementaryFPPE.isLimitFPPE {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsStrictComplementaryFPPE μ b v β p x) :
    IsLimitFPPE μ b v β p x := h.1

/-- Strict leftover positivity for an unpaced buyer in a strictly complementary continuum FPPE. -/
theorem IsStrictComplementaryFPPE.leftover_pos_of_eq_one {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsStrictComplementaryFPPE μ b v β p x) {i : ι}
    (hβ : β i = 1) : 0 < fppeLeftover μ (b i) p (x i) := h.2 i hβ

/-! ### 2. Expenditure, Revenue, Complementary Slackness, and Unique Winners -/

private lemma integrable_bdd_Icc_mul {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {f g : Θ → ℝ} (hf : AEStronglyMeasurable f μ) (hf_mem : ∀ θ, f θ ∈ Set.Icc 0 1)
    (hg : Integrable g μ) : Integrable (fun θ ↦ f θ * g θ) μ := by
  refine hg.bdd_mul (c := 1) hf (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem θ).1]
  exact (hf_mem θ).2

/-- Integrability of buyer expenditure density `θ ↦ x i θ * p θ` in a continuum FPPE. -/
theorem IsLimitFPPE.integrable_mul_price {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) (i : ι) :
    Integrable (fun θ ↦ x i θ * p θ) μ :=
  integrable_bdd_Icc_mul (h.aestronglyMeasurable_alloc i) (h.alloc_mem i) h.integrable_price

/-- Nonnegativity of buyer expenditure in a continuum FPPE. -/
theorem IsLimitFPPE.expenditure_nonneg {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) (i : ι) :
    0 ≤ fppeExpenditure μ p (x i) :=
  integral_nonneg fun θ ↦ mul_nonneg (h.alloc_nonneg i θ) (h.price_nonneg θ)

/-- Nonnegativity of leftover budget in a continuum FPPE. -/
theorem IsLimitFPPE.leftover_nonneg {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) (i : ι) :
    0 ≤ fppeLeftover μ (b i) p (x i) :=
  sub_nonneg.mpr (h.expenditure_le i)

/-- Every strictly paced buyer (`β i < 1`) has zero leftover budget. -/
theorem IsLimitFPPE.leftover_eq_zero_of_lt_one {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) {i : ι} (hβ : β i < 1) :
    fppeLeftover μ (b i) p (x i) = 0 := by
  apply le_antisymm _ (h.leftover_nonneg i)
  by_contra hgt
  push Not at hgt
  exact hβ.ne (h.eq_one_of_expenditure_lt i (sub_pos.mp hgt))

/-- Every strictly paced buyer (`β i < 1`) spends its full budget `b i`. -/
theorem IsLimitFPPE.expenditure_eq_of_lt_one {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) {i : ι} (hβ : β i < 1) :
    fppeExpenditure μ p (x i) = b i := by
  have hzero := h.leftover_eq_zero_of_lt_one hβ
  rw [fppeLeftover_apply, sub_eq_zero] at hzero
  exact hzero.symm

/-- Every buyer with strictly positive leftover budget is unpaced (`β i = 1`). -/
theorem IsLimitFPPE.eq_one_of_leftover_pos {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) {i : ι}
    (hpos : 0 < fppeLeftover μ (b i) p (x i)) : β i = 1 :=
  h.eq_one_of_expenditure_lt i (sub_pos.mp hpos)

/-- Total continuum FPPE revenue equals the sum of buyer expenditures. -/
theorem IsLimitFPPE.revenue_eq_sum_expenditure {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) :
    fppeRevenue μ p = ∑ i, fppeExpenditure μ p (x i) := by
  have hp_eq : p = fun θ ↦ ∑ i, x i θ * p θ := by
    ext θ
    rcases eq_or_lt_of_le (h.price_nonneg θ) with hp0 | hp_pos
    · simp [← hp0]
    · rw [← Finset.sum_mul, h.sum_eq_one_of_price_pos hp_pos, one_mul]
  rw [fppeRevenue_apply]
  conv_lhs => rw [hp_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ h.integrable_mul_price i]
  rfl

/-- When every buyer is strictly paced (`β i < 1`), total revenue equals the sum of budgets. -/
theorem IsLimitFPPE.revenue_eq_sum_budget_of_all_paced {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x)
    (hpaced : ∀ i, β i < 1) : fppeRevenue μ p = ∑ i, b i := by
  rw [h.revenue_eq_sum_expenditure]
  exact Finset.sum_congr rfl fun i _ ↦ h.expenditure_eq_of_lt_one (hpaced i)

/-- If the paced-bid gap at good `θ` is strictly positive and `0 < p θ`, then the unique
winning bidder `i₀` receives the entire good (`x i₀ θ = 1`) and all rivals receive `0`. -/
theorem IsLimitFPPE.alloc_eq_one_of_bidGap_pos {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) {θ : Θ}
    (hp_pos : 0 < p θ) (hgap : 0 < bidGap (fun i ↦ β i * v i θ)) {i₀ : ι}
    (hwin : β i₀ * v i₀ θ = p θ) :
    x i₀ θ = 1 ∧ ∀ j ≠ i₀, x j θ = 0 := by
  have hmax : β i₀ * v i₀ θ = MechanismDesign.maxBid (fun i ↦ β i * v i θ) := by
    rw [hwin, h.price_eq_egBidMax θ, egBidMax_apply, MechanismDesign.maxBid_def]
  have hzero : ∀ j ≠ i₀, x j θ = 0 := by
    intro j hj
    have hsep := bidGap_le_sub_of_ne (b := fun i ↦ β i * v i θ) hj.symm hmax
    have hlt : β j * v j θ < egBidMax β (fun k ↦ v k θ) := by
      rw [← h.price_eq_egBidMax θ, ← hwin]
      linarith
    apply le_antisymm _ (h.alloc_nonneg j θ)
    by_contra hpos
    push Not at hpos
    exact hlt.ne (h.winner_bid_eq_egBidMax hpos)
  refine ⟨?_, hzero⟩
  have hsum := h.sum_eq_one_of_price_pos hp_pos
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ hzero j hj) (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    at hsum
  exact hsum

/-- In a strictly complementary continuum FPPE, `0 < fppeLeftover μ (b i) p (x i) ↔ β i = 1`. -/
theorem IsStrictComplementaryFPPE.leftover_pos_iff_eq_one {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsStrictComplementaryFPPE μ b v β p x) (i : ι) :
    0 < fppeLeftover μ (b i) p (x i) ↔ β i = 1 :=
  ⟨h.isLimitFPPE.eq_one_of_leftover_pos, h.leftover_pos_of_eq_one⟩

/-- In a strictly complementary continuum FPPE, `fppeLeftover μ (b i) p (x i) = 0 ↔ β i < 1`. -/
theorem IsStrictComplementaryFPPE.leftover_eq_zero_iff_lt_one {ι Θ : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsStrictComplementaryFPPE μ b v β p x) (i : ι) :
    fppeLeftover μ (b i) p (x i) = 0 ↔ β i < 1 := by
  refine ⟨fun hzero ↦ ?_, h.isLimitFPPE.leftover_eq_zero_of_lt_one⟩
  exact lt_of_le_of_ne (h.isLimitFPPE.pacing_le_one i) fun heq ↦
    (h.leftover_pos_of_eq_one heq).ne' hzero

/-! ### 3. Constrained Eisenberg–Gale Dual Optimality and Equilibrium Uniqueness -/

/-- Strictly positive budgets force strictly positive pacing multipliers in a continuum FPPE. -/
theorem IsLimitFPPE.pacing_pos {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) {i : ι} (hb : 0 < b i) : 0 < β i := by
  refine lt_of_le_of_ne (h.pacing_nonneg i) fun h0 ↦ ?_
  have hzero_integrand : ∀ θ, x i θ * p θ = 0 := fun θ ↦ by
    rcases eq_or_lt_of_le (h.alloc_nonneg i θ) with hx0 | hx_pos
    · simp [← hx0]
    · have hp0 : p θ = 0 := by
        rw [h.price_eq_egBidMax θ, ← h.winner_bid_eq_egBidMax hx_pos, ← h0, zero_mul]
      simp [hp0]
  have hexp0 : fppeExpenditure μ p (x i) = 0 := by
    simp [fppeExpenditure_apply, hzero_integrand]
  have h1 := h.eq_one_of_expenditure_lt i (hexp0.symm ▸ hb)
  linarith

private lemma limit_fppe_eg_sum_ineq {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (hβ : ∀ i, 0 < β i) {β' : ι → ℝ}
    (hβ' : ∀ i, 0 < β' i) (hint' : Integrable (fun θ ↦ egBidMax β' (fun i ↦ v i θ)) μ) :
    ∑ i, (β' i / β i) * fppeExpenditure μ p (x i) ≤
      ∫ θ, egBidMax β' (fun i ↦ v i θ) ∂μ := by
  have heq_mul : ∀ i θ, x i θ * (β' i * v i θ) = (β' i / β i) * (x i θ * p θ) := fun i θ ↦ by
    rcases eq_or_lt_of_le (h.alloc_nonneg i θ) with hx0 | hx_pos
    · simp [← hx0]
    · have hp_eq : p θ = β i * v i θ :=
        (h.price_eq_egBidMax θ).trans (h.winner_bid_eq_egBidMax hx_pos).symm
      have hne : β i ≠ 0 := (hβ i).ne'
      rw [hp_eq]
      field_simp
  have heg_nn : ∀ θ, 0 ≤ egBidMax β' (fun i ↦ v i θ) := fun θ ↦ by
    obtain ⟨i₀, hi₀⟩ := exists_eq_egBidMax β (fun i ↦ v i θ)
    have hmul_nn : 0 ≤ β i₀ * v i₀ θ := by
      rw [hi₀, ← h.price_eq_egBidMax θ]
      exact h.price_nonneg θ
    have hv_nn : 0 ≤ v i₀ θ := nonneg_of_mul_nonneg_right hmul_nn (hβ i₀)
    exact (mul_nonneg (hβ' i₀).le hv_nn).trans (le_egBidMax β' (fun i ↦ v i θ) i₀)
  have hint_prod : ∀ i, Integrable (fun θ ↦ x i θ * egBidMax β' (fun k ↦ v k θ)) μ := fun i ↦
    integrable_bdd_Icc_mul (h.aestronglyMeasurable_alloc i) (h.alloc_mem i) hint'
  have hterm : ∀ i, (β' i / β i) * fppeExpenditure μ p (x i) ≤
      ∫ θ, x i θ * egBidMax β' (fun k ↦ v k θ) ∂μ := fun i ↦ by
    rw [fppeExpenditure_apply, ← integral_const_mul]
    have hint_lhs : Integrable (fun θ ↦ (β' i / β i) * (x i θ * p θ)) μ :=
      (h.integrable_mul_price i).const_mul (β' i / β i)
    refine integral_mono hint_lhs (hint_prod i) fun θ ↦ ?_
    rw [← heq_mul i θ]
    exact mul_le_mul_of_nonneg_left (le_egBidMax β' (fun k ↦ v k θ) i) (h.alloc_nonneg i θ)
  have hsum_int : ∑ i, ∫ θ, x i θ * egBidMax β' (fun k ↦ v k θ) ∂μ ≤
      ∫ θ, egBidMax β' (fun i ↦ v i θ) ∂μ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_prod i]
    have hsum_fun : (fun θ ↦ ∑ i, x i θ * egBidMax β' (fun k ↦ v k θ)) =
        fun θ ↦ (∑ i, x i θ) * egBidMax β' (fun k ↦ v k θ) := by
      ext θ
      rw [Finset.sum_mul]
    rw [hsum_fun]
    refine integral_mono
      (hsum_fun ▸ integrable_finsetSum Finset.univ fun i _ ↦ hint_prod i) hint' fun θ ↦ ?_
    exact mul_le_of_le_one_left (heg_nn θ) (h.sum_le_one θ)
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans hsum_int

private lemma fppe_dual_term_le {b e β β' : ℝ} (hb : 0 ≤ b) (he_le : e ≤ b)
    (hslack : e < b → β = 1) (hβ : 0 < β) (hβ' : 0 < β') (hβ'_le : β' ≤ 1) :
    e - b * Real.log β ≤ (β' / β) * e - b * Real.log β' := by
  have hlog : b * Real.log (β' / β) ≤ b * (β' / β - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hβ' hβ)) hb
  rw [Real.log_div hβ'.ne' hβ.ne'] at hlog
  have hslack_ineq : b * (β' / β - 1) ≤ e * (β' / β - 1) := by
    rcases eq_or_lt_of_le he_le with rfl | he_lt
    · exact le_rfl
    · rw [hslack he_lt, div_one]
      have hneg : β' - 1 ≤ 0 := sub_nonpos.mpr hβ'_le
      nlinarith
  linarith

private lemma fppe_dual_term_lt {b e β β' : ℝ} (hb : 0 < b) (he_le : e ≤ b)
    (hslack : e < b → β = 1) (hβ : 0 < β) (hβ' : 0 < β') (hβ'_le : β' ≤ 1) (hne : β' ≠ β) :
    e - b * Real.log β < (β' / β) * e - b * Real.log β' := by
  have hdiv_ne : β' / β ≠ 1 := fun hdiv ↦ hne ((div_eq_one_iff_eq hβ.ne').mp hdiv)
  have hlog : b * Real.log (β' / β) < b * (β' / β - 1) :=
    mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hβ' hβ) hdiv_ne) hb
  rw [Real.log_div hβ'.ne' hβ.ne'] at hlog
  have hslack_ineq : b * (β' / β - 1) ≤ e * (β' / β - 1) := by
    rcases eq_or_lt_of_le he_le with rfl | he_lt
    · exact le_rfl
    · rw [hslack he_lt, div_one]
      have hneg : β' - 1 ≤ 0 := sub_nonpos.mpr hβ'_le
      nlinarith
  linarith

/-- Strict constrained Eisenberg–Gale dual optimality for continuum FPPE over `(0, 1]^ι`. -/
theorem IsLimitFPPE.egDualObj_lt {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i)
    {β' : ι → ℝ} (hβ' : β' ∈ Set.pi Set.univ (fun _ ↦ Set.Ioc 0 1)) (hne : β' ≠ β)
    (hint' : Integrable (fun θ ↦ egBidMax β' (fun i ↦ v i θ)) μ) :
    egDualObj μ b v β < egDualObj μ b v β' := by
  have hβ'_mem : ∀ i, 0 < β' i ∧ β' i ≤ 1 := fun i ↦ hβ' i (Set.mem_univ i)
  have hsum_ineq := limit_fppe_eg_sum_ineq h hβ (fun i ↦ (hβ'_mem i).1) hint'
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hterm_lt :
      ∑ i, (fppeExpenditure μ p (x i) - b i * Real.log (β i)) <
        ∑ i, ((β' i / β i) * fppeExpenditure μ p (x i) - b i * Real.log (β' i)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ fppe_dual_term_le (hb i).le (h.expenditure_le i)
      (h.eq_one_of_expenditure_lt i) (hβ i) (hβ'_mem i).1 (hβ'_mem i).2)
      ⟨i₀, Finset.mem_univ i₀, fppe_dual_term_lt (hb i₀) (h.expenditure_le i₀)
        (h.eq_one_of_expenditure_lt i₀) (hβ i₀) (hβ'_mem i₀).1 (hβ'_mem i₀).2 hi₀⟩
  have hrev_eq : ∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ = ∑ i, fppeExpenditure μ p (x i) := by
    have hfun : (fun θ ↦ egBidMax β (fun i ↦ v i θ)) = p :=
      funext fun θ ↦ (h.price_eq_egBidMax θ).symm
    rw [hfun, ← fppeRevenue_apply, h.revenue_eq_sum_expenditure]
  rw [egDualObj_apply, egDualObj_apply, hrev_eq]
  simp only [Finset.sum_sub_distrib] at hterm_lt
  linarith

/-- Constrained Eisenberg–Gale dual optimality for continuum FPPE over `(0, 1]^ι` under
nonnegative budgets. -/
theorem IsLimitFPPE.egDualObj_le_of_nonneg {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ}
    {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) (hb : ∀ i, 0 ≤ b i) (hβ : ∀ i, 0 < β i)
    {β' : ι → ℝ} (hβ' : β' ∈ Set.pi Set.univ (fun _ ↦ Set.Ioc 0 1))
    (hint' : Integrable (fun θ ↦ egBidMax β' (fun i ↦ v i θ)) μ) :
    egDualObj μ b v β ≤ egDualObj μ b v β' := by
  have hβ'_mem : ∀ i, 0 < β' i ∧ β' i ≤ 1 := fun i ↦ hβ' i (Set.mem_univ i)
  have hsum_ineq := limit_fppe_eg_sum_ineq h hβ (fun i ↦ (hβ'_mem i).1) hint'
  have hterm_le :
      ∑ i, (fppeExpenditure μ p (x i) - b i * Real.log (β i)) ≤
        ∑ i, ((β' i / β i) * fppeExpenditure μ p (x i) - b i * Real.log (β' i)) :=
    Finset.sum_le_sum fun i _ ↦ fppe_dual_term_le (hb i) (h.expenditure_le i)
      (h.eq_one_of_expenditure_lt i) (hβ i) (hβ'_mem i).1 (hβ'_mem i).2
  have hrev_eq : ∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ = ∑ i, fppeExpenditure μ p (x i) := by
    have hfun : (fun θ ↦ egBidMax β (fun i ↦ v i θ)) = p :=
      funext fun θ ↦ (h.price_eq_egBidMax θ).symm
    rw [hfun, ← fppeRevenue_apply, h.revenue_eq_sum_expenditure]
  rw [egDualObj_apply, egDualObj_apply, hrev_eq]
  simp only [Finset.sum_sub_distrib] at hterm_le
  linarith

/-- Constrained Eisenberg–Gale dual optimality for continuum FPPE over `(0, 1]^ι`. -/
theorem IsLimitFPPE.egDualObj_le {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ} {p : Θ → ℝ} {x : ι → Θ → ℝ}
    (h : IsLimitFPPE μ b v β p x) (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i)
    {β' : ι → ℝ} (hβ' : β' ∈ Set.pi Set.univ (fun _ ↦ Set.Ioc 0 1))
    (hint' : Integrable (fun θ ↦ egBidMax β' (fun i ↦ v i θ)) μ) :
    egDualObj μ b v β ≤ egDualObj μ b v β' :=
  h.egDualObj_le_of_nonneg (fun i ↦ (hb i).le) hβ hβ' hint'

/-- Uniqueness of `(β, p)` in a continuum FPPE with positive budgets and positive pacing
multipliers. -/
theorem IsLimitFPPE.eq_of_isLimitFPPE {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β₁ : ι → ℝ} {p₁ : Θ → ℝ} {x₁ : ι → Θ → ℝ}
    {β₂ : ι → ℝ} {p₂ : Θ → ℝ} {x₂ : ι → Θ → ℝ}
    (h₁ : IsLimitFPPE μ b v β₁ p₁ x₁) (h₂ : IsLimitFPPE μ b v β₂ p₂ x₂)
    (hb : ∀ i, 0 < b i) (hβ₁ : ∀ i, 0 < β₁ i) (hβ₂ : ∀ i, 0 < β₂ i) :
    β₁ = β₂ ∧ p₁ = p₂ := by
  have hβ₁_mem : β₁ ∈ Set.pi Set.univ (fun _ ↦ Set.Ioc (0 : ℝ) 1) :=
    fun i _ ↦ ⟨hβ₁ i, h₁.pacing_le_one i⟩
  have hβ₂_mem : β₂ ∈ Set.pi Set.univ (fun _ ↦ Set.Ioc (0 : ℝ) 1) :=
    fun i _ ↦ ⟨hβ₂ i, h₂.pacing_le_one i⟩
  have hint₁ : Integrable (fun θ ↦ egBidMax β₁ (fun i ↦ v i θ)) μ := by
    have hfun : (fun θ ↦ egBidMax β₁ (fun i ↦ v i θ)) = p₁ :=
      funext fun θ ↦ (h₁.price_eq_egBidMax θ).symm
    exact hfun ▸ h₁.integrable_price
  have hint₂ : Integrable (fun θ ↦ egBidMax β₂ (fun i ↦ v i θ)) μ := by
    have hfun : (fun θ ↦ egBidMax β₂ (fun i ↦ v i θ)) = p₂ :=
      funext fun θ ↦ (h₂.price_eq_egBidMax θ).symm
    exact hfun ▸ h₂.integrable_price
  have hβ_eq : β₁ = β₂ := by
    by_contra hne
    have hlt := h₁.egDualObj_lt hb hβ₁ hβ₂_mem (Ne.symm hne) hint₂
    have hle := h₂.egDualObj_le hb hβ₂ hβ₁_mem hint₁
    linarith
  refine ⟨hβ_eq, funext fun θ ↦ ?_⟩
  rw [h₁.price_eq_egBidMax θ, h₂.price_eq_egBidMax θ, hβ_eq]

/-- Uniqueness of `(β, p)` in a continuum FPPE assuming only positive budgets `∀ i, 0 < b i`. -/
theorem IsLimitFPPE.eq_of_isLimitFPPE_of_budget_pos {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β₁ : ι → ℝ}
    {p₁ : Θ → ℝ} {x₁ : ι → Θ → ℝ} {β₂ : ι → ℝ} {p₂ : Θ → ℝ} {x₂ : ι → Θ → ℝ}
    (h₁ : IsLimitFPPE μ b v β₁ p₁ x₁) (h₂ : IsLimitFPPE μ b v β₂ p₂ x₂)
    (hb : ∀ i, 0 < b i) : β₁ = β₂ ∧ p₁ = p₂ :=
  h₁.eq_of_isLimitFPPE h₂ hb (fun i ↦ h₁.pacing_pos (hb i)) (fun i ↦ h₂.pacing_pos (hb i))

/-! ### 4. Continuum Scale Invariance -/

/-- Budget and supply scale invariance: scaling all budgets by `α > 0` and the supply measure
by `ENNReal.ofReal α` preserves the continuum FPPE `(β, p, x)`. -/
theorem IsLimitFPPE.scale_budget_supply {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsLimitFPPE μ b v β p x) {α : ℝ} (hα : 0 < α) :
    IsLimitFPPE (ENNReal.ofReal α • μ) (fun i ↦ α * b i) v β p x := by
  have hexp : ∀ i, fppeExpenditure (ENNReal.ofReal α • μ) p (x i) =
      α * fppeExpenditure μ p (x i) := fun i ↦ by
    rw [fppeExpenditure_apply, fppeExpenditure_apply, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal hα.le]
  refine ⟨h.pacing_mem, h.price_nonneg, h.integrable_price.smul_measure ENNReal.ofReal_ne_top,
    h.price_eq_egBidMax, h.alloc_mem, fun i ↦ (h.aestronglyMeasurable_alloc i).smul_measure _,
    fun _ _ hx ↦ h.winner_bid_eq_egBidMax hx, fun i ↦ ?_, h.sum_le_one,
    fun _ hp ↦ h.sum_eq_one_of_price_pos hp, fun i hlt ↦ ?_⟩
  · rw [hexp i]
    exact mul_le_mul_of_nonneg_left (h.expenditure_le i) hα.le
  · rw [hexp i] at hlt
    exact h.eq_one_of_expenditure_lt i ((mul_lt_mul_iff_right₀ hα).mp hlt)

/-- Scaling all budgets by `α > 0` and supply measure by `ENNReal.ofReal α` preserves strict
complementarity of a continuum FPPE. -/
theorem IsStrictComplementaryFPPE.scale_budget_supply {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {β : ι → ℝ}
    {p : Θ → ℝ} {x : ι → Θ → ℝ} (h : IsStrictComplementaryFPPE μ b v β p x) {α : ℝ}
    (hα : 0 < α) :
    IsStrictComplementaryFPPE (ENNReal.ofReal α • μ) (fun i ↦ α * b i) v β p x := by
  refine ⟨h.isLimitFPPE.scale_budget_supply hα, fun i hβ ↦ ?_⟩
  rw [fppeLeftover_apply, fppeExpenditure_apply, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hα.le, ← fppeExpenditure_apply, ← mul_sub, ← fppeLeftover_apply]
  exact mul_pos hα (h.leftover_pos_of_eq_one hβ)

end LimitFPPE

/-! ### 5. Finite First-Price Pacing Equilibrium and Non-Vacuity Witnesses -/

section FiniteFPPE

/-- Finite-market buyer expenditure `σ * ∑ τ, x_i τ * p τ`. -/
def finiteFppeExpenditure {κ : Type*} [Fintype κ] (σ : ℝ) (p x_i : κ → ℝ) : ℝ :=
  σ * ∑ τ, x_i τ * p τ

/-- Unapplied definitional equality for `GameTheory.finiteFppeExpenditure`. -/
theorem finiteFppeExpenditure_def {κ : Type*} [Fintype κ] (σ : ℝ) :
    finiteFppeExpenditure (κ := κ) σ = fun p x_i ↦ σ * ∑ τ, x_i τ * p τ := by rfl

/-- Evaluation formula for `GameTheory.finiteFppeExpenditure`. -/
@[simp] theorem finiteFppeExpenditure_apply {κ : Type*} [Fintype κ] (σ : ℝ) (p x_i : κ → ℝ) :
    finiteFppeExpenditure σ p x_i = σ * ∑ τ, x_i τ * p τ := by rfl

/-- Finite-market buyer leftover budget `b_i - finiteFppeExpenditure σ p x_i`. -/
def finiteFppeLeftover {κ : Type*} [Fintype κ] (σ b_i : ℝ) (p x_i : κ → ℝ) : ℝ :=
  b_i - finiteFppeExpenditure σ p x_i

/-- Unapplied definitional equality for `GameTheory.finiteFppeLeftover`. -/
theorem finiteFppeLeftover_def {κ : Type*} [Fintype κ] (σ b_i : ℝ) :
    finiteFppeLeftover (κ := κ) σ b_i = fun p x_i ↦ b_i - finiteFppeExpenditure σ p x_i := by
  rfl

/-- Evaluation formula for `GameTheory.finiteFppeLeftover`. -/
@[simp] theorem finiteFppeLeftover_apply {κ : Type*} [Fintype κ] (σ b_i : ℝ) (p x_i : κ → ℝ) :
    finiteFppeLeftover σ b_i p x_i = b_i - finiteFppeExpenditure σ p x_i := by rfl

/-- Finite-market seller revenue `σ * ∑ τ, p τ`. -/
def finiteFppeRevenue {κ : Type*} [Fintype κ] (σ : ℝ) (p : κ → ℝ) : ℝ :=
  σ * ∑ τ, p τ

/-- Unapplied definitional equality for `GameTheory.finiteFppeRevenue`. -/
theorem finiteFppeRevenue_def {κ : Type*} [Fintype κ] (σ : ℝ) :
    finiteFppeRevenue (κ := κ) σ = fun p ↦ σ * ∑ τ, p τ := by rfl

/-- Evaluation formula for `GameTheory.finiteFppeRevenue`. -/
@[simp] theorem finiteFppeRevenue_apply {κ : Type*} [Fintype κ] (σ : ℝ) (p : κ → ℝ) :
    finiteFppeRevenue σ p = σ * ∑ τ, p τ := by rfl

/-- Finite First-Price Pacing Equilibrium `(β, p, x)` with nonnegative good weight `σ ≥ 0`,
budgets `b`, and valuations `v`. -/
def IsFiniteFPPE {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] (σ : ℝ)
    (b : ι → ℝ) (v : ι → κ → ℝ) (β : ι → ℝ) (p : κ → ℝ) (x : ι → κ → ℝ) : Prop :=
  0 ≤ σ ∧
    (∀ i, β i ∈ Set.Icc 0 1) ∧
    (∀ τ, 0 ≤ p τ) ∧
    (∀ τ, p τ = egBidMax β (fun i ↦ v i τ)) ∧
    (∀ i τ, x i τ ∈ Set.Icc 0 1) ∧
    (∀ i τ, 0 < x i τ → β i * v i τ = egBidMax β (fun k ↦ v k τ)) ∧
    (∀ i, finiteFppeExpenditure σ p (x i) ≤ b i) ∧
    (∀ τ, ∑ i, x i τ ≤ 1) ∧
    (∀ τ, 0 < p τ → ∑ i, x i τ = 1) ∧
    (∀ i, finiteFppeExpenditure σ p (x i) < b i → β i = 1)

/-- Unapplied definitional equality for `GameTheory.IsFiniteFPPE`. -/
theorem isFiniteFPPE_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] (σ : ℝ)
    (b : ι → ℝ) (v : ι → κ → ℝ) (β : ι → ℝ) (p : κ → ℝ) (x : ι → κ → ℝ) :
    IsFiniteFPPE σ b v β p x =
      (0 ≤ σ ∧
        (∀ i, β i ∈ Set.Icc 0 1) ∧
        (∀ τ, 0 ≤ p τ) ∧
        (∀ τ, p τ = egBidMax β (fun i ↦ v i τ)) ∧
        (∀ i τ, x i τ ∈ Set.Icc 0 1) ∧
        (∀ i τ, 0 < x i τ → β i * v i τ = egBidMax β (fun k ↦ v k τ)) ∧
        (∀ i, finiteFppeExpenditure σ p (x i) ≤ b i) ∧
        (∀ τ, ∑ i, x i τ ≤ 1) ∧
        (∀ τ, 0 < p τ → ∑ i, x i τ = 1) ∧
        (∀ i, finiteFppeExpenditure σ p (x i) < b i → β i = 1)) := by rfl

/-- Logical characterization of `GameTheory.IsFiniteFPPE`. -/
theorem isFiniteFPPE_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ} :
    IsFiniteFPPE σ b v β p x ↔
      0 ≤ σ ∧
        (∀ i, β i ∈ Set.Icc 0 1) ∧
        (∀ τ, 0 ≤ p τ) ∧
        (∀ τ, p τ = egBidMax β (fun i ↦ v i τ)) ∧
        (∀ i τ, x i τ ∈ Set.Icc 0 1) ∧
        (∀ i τ, 0 < x i τ → β i * v i τ = egBidMax β (fun k ↦ v k τ)) ∧
        (∀ i, finiteFppeExpenditure σ p (x i) ≤ b i) ∧
        (∀ τ, ∑ i, x i τ ≤ 1) ∧
        (∀ τ, 0 < p τ → ∑ i, x i τ = 1) ∧
        (∀ i, finiteFppeExpenditure σ p (x i) < b i → β i = 1) := by rfl

/-- Nonnegativity of item weight `σ` in a finite FPPE. -/
theorem IsFiniteFPPE.weight_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) : 0 ≤ σ := h.1

/-- Pacing multiplier interval `β i ∈ [0, 1]` in a finite FPPE. -/
theorem IsFiniteFPPE.pacing_mem {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι) : β i ∈ Set.Icc 0 1 := h.2.1 i

/-- Nonnegativity of pacing multiplier `β i` in a finite FPPE. -/
theorem IsFiniteFPPE.pacing_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι) : 0 ≤ β i := (h.2.1 i).1

/-- Upper bound `β i ≤ 1` in a finite FPPE. -/
theorem IsFiniteFPPE.pacing_le_one {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι) : β i ≤ 1 := (h.2.1 i).2

/-- Nonnegativity of prices `p τ` in a finite FPPE. -/
theorem IsFiniteFPPE.price_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (τ : κ) : 0 ≤ p τ := h.2.2.1 τ

/-- First-price condition `p τ = egBidMax β (fun i ↦ v i τ)` in a finite FPPE. -/
theorem IsFiniteFPPE.price_eq_egBidMax {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (τ : κ) :
    p τ = egBidMax β (fun i ↦ v i τ) := h.2.2.2.1 τ

/-- Allocation interval `x i τ ∈ [0, 1]` in a finite FPPE. -/
theorem IsFiniteFPPE.alloc_mem {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι) (τ : κ) : x i τ ∈ Set.Icc 0 1 := h.2.2.2.2.1 i τ

/-- Nonnegativity of allocation `x i τ` in a finite FPPE. -/
theorem IsFiniteFPPE.alloc_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι) (τ : κ) : 0 ≤ x i τ := (h.2.2.2.2.1 i τ).1

/-- Upper bound `x i τ ≤ 1` in a finite FPPE. -/
theorem IsFiniteFPPE.alloc_le_one {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι) (τ : κ) : x i τ ≤ 1 := (h.2.2.2.2.1 i τ).2

/-- Winner-takes-only-highest-bid condition in a finite FPPE. -/
theorem IsFiniteFPPE.winner_bid_eq_egBidMax {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) {i : ι} {τ : κ} (hx : 0 < x i τ) :
    β i * v i τ = egBidMax β (fun k ↦ v k τ) :=
  h.2.2.2.2.2.1 i τ hx

/-- Budget feasibility `finiteFppeExpenditure σ p (x i) ≤ b i` in a finite FPPE. -/
theorem IsFiniteFPPE.expenditure_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι) :
    finiteFppeExpenditure σ p (x i) ≤ b i := h.2.2.2.2.2.2.1 i

/-- Supply feasibility `∑ i, x i τ ≤ 1` in a finite FPPE. -/
theorem IsFiniteFPPE.sum_le_one {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (τ : κ) : ∑ i, x i τ ≤ 1 := h.2.2.2.2.2.2.2.1 τ

/-- Full allocation `∑ i, x i τ = 1` whenever price is positive in a finite FPPE. -/
theorem IsFiniteFPPE.sum_eq_one_of_price_pos {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) {τ : κ} (hp : 0 < p τ) : ∑ i, x i τ = 1 :=
  h.2.2.2.2.2.2.2.2.1 τ hp

/-- Pacing complementary slackness in a finite FPPE: strict leftover forces `β i = 1`. -/
theorem IsFiniteFPPE.eq_one_of_expenditure_lt {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι)
    (hlt : finiteFppeExpenditure σ p (x i) < b i) : β i = 1 :=
  h.2.2.2.2.2.2.2.2.2 i hlt

/-- Strictly complementary finite FPPE: `IsFiniteFPPE` together with strictly positive leftover
budget for every unpaced buyer `β i = 1`. -/
def IsStrictComplementaryFiniteFPPE {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (σ : ℝ) (b : ι → ℝ) (v : ι → κ → ℝ) (β : ι → ℝ) (p : κ → ℝ)
    (x : ι → κ → ℝ) : Prop :=
  IsFiniteFPPE σ b v β p x ∧ ∀ i, β i = 1 → 0 < finiteFppeLeftover σ (b i) p (x i)

/-- Unapplied definitional equality for `GameTheory.IsStrictComplementaryFiniteFPPE`. -/
theorem isStrictComplementaryFiniteFPPE_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (σ : ℝ) (b : ι → ℝ) (v : ι → κ → ℝ) (β : ι → ℝ) (p : κ → ℝ) (x : ι → κ → ℝ) :
    IsStrictComplementaryFiniteFPPE σ b v β p x =
      (IsFiniteFPPE σ b v β p x ∧
        ∀ i, β i = 1 → 0 < finiteFppeLeftover σ (b i) p (x i)) := by rfl

/-- Logical characterization of `GameTheory.IsStrictComplementaryFiniteFPPE`. -/
theorem isStrictComplementaryFiniteFPPE_iff {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ}
    {x : ι → κ → ℝ} :
    IsStrictComplementaryFiniteFPPE σ b v β p x ↔
      IsFiniteFPPE σ b v β p x ∧
        ∀ i, β i = 1 → 0 < finiteFppeLeftover σ (b i) p (x i) := by rfl

/-- Underlying finite FPPE of a strictly complementary finite FPPE. -/
theorem IsStrictComplementaryFiniteFPPE.isFiniteFPPE {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ}
    {x : ι → κ → ℝ} (h : IsStrictComplementaryFiniteFPPE σ b v β p x) :
    IsFiniteFPPE σ b v β p x := h.1

/-- Strict leftover positivity for an unpaced buyer in a strictly complementary finite FPPE. -/
theorem IsStrictComplementaryFiniteFPPE.leftover_pos_of_eq_one {ι κ : Type*} [Fintype ι]
    [Nonempty ι] [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ}
    {x : ι → κ → ℝ} (h : IsStrictComplementaryFiniteFPPE σ b v β p x) {i : ι}
    (hβ : β i = 1) : 0 < finiteFppeLeftover σ (b i) p (x i) := h.2 i hβ

private lemma integral_smul_count_eq {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 ≤ σ) (f : κ → ℝ) :
    ∫ τ, f τ ∂(ENNReal.ofReal σ • Measure.count) = σ * ∑ τ, f τ := by
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hσ, integral_count]

private lemma fppeExpenditure_smul_count {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 ≤ σ) (p x_i : κ → ℝ) :
    fppeExpenditure (ENNReal.ofReal σ • Measure.count) p x_i = finiteFppeExpenditure σ p x_i := by
  rw [fppeExpenditure_apply, finiteFppeExpenditure_apply, integral_smul_count_eq hσ]

private lemma fppeLeftover_smul_count {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 ≤ σ) (b_i : ℝ) (p x_i : κ → ℝ) :
    fppeLeftover (ENNReal.ofReal σ • Measure.count) b_i p x_i =
      finiteFppeLeftover σ b_i p x_i := by
  rw [fppeLeftover_apply, finiteFppeLeftover_apply, fppeExpenditure_smul_count hσ]

private lemma fppeRevenue_smul_count {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 ≤ σ) (p : κ → ℝ) :
    fppeRevenue (ENNReal.ofReal σ • Measure.count) p = finiteFppeRevenue σ p := by
  rw [fppeRevenue_apply, finiteFppeRevenue_apply, integral_smul_count_eq hσ]

private lemma egDualObj_smul_count {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 ≤ σ) (b : ι → ℝ)
    (v : ι → κ → ℝ) (β : ι → ℝ) :
    egDualObj (ENNReal.ofReal σ • Measure.count) b v β = egFiniteDualObj σ b v β := by
  rw [egDualObj_apply, egFiniteDualObj_apply, integral_smul_count_eq hσ]

private lemma integrable_smul_count {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (f : κ → ℝ) :
    Integrable f (ENNReal.ofReal σ • Measure.count) :=
  Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top

private lemma aestronglyMeasurable_discrete {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (f : κ → ℝ) (μ : Measure κ) :
    AEStronglyMeasurable f μ := by
  have : DiscreteMeasurableSpace κ := ⟨fun s ↦ s.toFinite.measurableSet⟩
  exact Measurable.of_discrete.aestronglyMeasurable

/-- Embedding of any finite FPPE into a continuum FPPE over the weighted counting measure
`ENNReal.ofReal σ • Measure.count`. -/
theorem IsFiniteFPPE.toLimit {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ}
    {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ} (h : IsFiniteFPPE σ b v β p x) :
    IsLimitFPPE (ENNReal.ofReal σ • Measure.count) b v β p x := by
  refine ⟨h.pacing_mem, h.price_nonneg, integrable_smul_count p, h.price_eq_egBidMax,
    h.alloc_mem, fun i ↦ aestronglyMeasurable_discrete (x i) _,
    fun _ _ hx ↦ h.winner_bid_eq_egBidMax hx, fun i ↦ ?_, h.sum_le_one,
    fun _ hp ↦ h.sum_eq_one_of_price_pos hp, fun i hlt ↦ ?_⟩
  · rw [fppeExpenditure_smul_count h.weight_nonneg]
    exact h.expenditure_le i
  · rw [fppeExpenditure_smul_count h.weight_nonneg] at hlt
    exact h.eq_one_of_expenditure_lt i hlt

/-- Embedding of a strictly complementary finite FPPE into a strictly complementary continuum
FPPE over `ENNReal.ofReal σ • Measure.count`. -/
theorem IsStrictComplementaryFiniteFPPE.toLimit {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {σ : ℝ} {b : ι → ℝ}
    {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsStrictComplementaryFiniteFPPE σ b v β p x) :
    IsStrictComplementaryFPPE (ENNReal.ofReal σ • Measure.count) b v β p x := by
  refine ⟨h.isFiniteFPPE.toLimit, fun i hβ ↦ ?_⟩
  rw [fppeLeftover_smul_count h.isFiniteFPPE.weight_nonneg]
  exact h.leftover_pos_of_eq_one hβ

/-- Nonnegativity of buyer expenditure in a finite FPPE. -/
theorem IsFiniteFPPE.expenditure_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι) : 0 ≤ finiteFppeExpenditure σ p (x i) := by
  let _ : MeasurableSpace κ := ⊤
  let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  rw [← fppeExpenditure_smul_count h.weight_nonneg]
  exact h.toLimit.expenditure_nonneg i

/-- Nonnegativity of leftover budget in a finite FPPE. -/
theorem IsFiniteFPPE.leftover_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (i : ι) : 0 ≤ finiteFppeLeftover σ (b i) p (x i) :=
  sub_nonneg.mpr (h.expenditure_le i)

/-- Every strictly paced buyer (`β i < 1`) in a finite FPPE has zero leftover budget. -/
theorem IsFiniteFPPE.leftover_eq_zero_of_lt_one {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) {i : ι} (hβ : β i < 1) :
    finiteFppeLeftover σ (b i) p (x i) = 0 := by
  let _ : MeasurableSpace κ := ⊤
  let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  rw [← fppeLeftover_smul_count h.weight_nonneg]
  exact h.toLimit.leftover_eq_zero_of_lt_one hβ

/-- Every strictly paced buyer (`β i < 1`) in a finite FPPE spends its full budget `b i`. -/
theorem IsFiniteFPPE.expenditure_eq_of_lt_one {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) {i : ι} (hβ : β i < 1) :
    finiteFppeExpenditure σ p (x i) = b i := by
  have hzero := h.leftover_eq_zero_of_lt_one hβ
  rw [finiteFppeLeftover_apply, sub_eq_zero] at hzero
  exact hzero.symm

/-- Every buyer with strictly positive leftover budget in a finite FPPE is unpaced (`β i = 1`). -/
theorem IsFiniteFPPE.eq_one_of_leftover_pos {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) {i : ι} (hpos : 0 < finiteFppeLeftover σ (b i) p (x i)) :
    β i = 1 :=
  h.eq_one_of_expenditure_lt i (sub_pos.mp hpos)

/-- Total finite FPPE revenue equals the sum of buyer expenditures. -/
theorem IsFiniteFPPE.revenue_eq_sum_expenditure {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) :
    finiteFppeRevenue σ p = ∑ i, finiteFppeExpenditure σ p (x i) := by
  let _ : MeasurableSpace κ := ⊤
  let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  simp_rw [← fppeRevenue_smul_count h.weight_nonneg, ← fppeExpenditure_smul_count h.weight_nonneg]
  exact h.toLimit.revenue_eq_sum_expenditure

/-- When every buyer in a finite FPPE is strictly paced (`β i < 1`), total revenue equals the
sum of budgets. -/
theorem IsFiniteFPPE.revenue_eq_sum_budget_of_all_paced {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (hpaced : ∀ i, β i < 1) :
    finiteFppeRevenue σ p = ∑ i, b i := by
  rw [h.revenue_eq_sum_expenditure]
  exact Finset.sum_congr rfl fun i _ ↦ h.expenditure_eq_of_lt_one (hpaced i)

/-- Unique-winner allocation in a finite FPPE when `0 < p τ` and the paced-bid gap is
strictly positive. -/
theorem IsFiniteFPPE.alloc_eq_one_of_bidGap_pos {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) {τ : κ} (hp_pos : 0 < p τ)
    (hgap : 0 < bidGap (fun i ↦ β i * v i τ)) {i₀ : ι} (hwin : β i₀ * v i₀ τ = p τ) :
    x i₀ τ = 1 ∧ ∀ j ≠ i₀, x j τ = 0 := by
  let _ : MeasurableSpace κ := ⊤
  let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  exact h.toLimit.alloc_eq_one_of_bidGap_pos hp_pos hgap hwin

/-- In a strictly complementary finite FPPE,
`0 < finiteFppeLeftover σ (b i) p (x i) ↔ β i = 1`. -/
theorem IsStrictComplementaryFiniteFPPE.leftover_pos_iff_eq_one {ι κ : Type*} [Fintype ι]
    [Nonempty ι] [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ}
    {x : ι → κ → ℝ} (h : IsStrictComplementaryFiniteFPPE σ b v β p x) (i : ι) :
    0 < finiteFppeLeftover σ (b i) p (x i) ↔ β i = 1 :=
  ⟨h.isFiniteFPPE.eq_one_of_leftover_pos, h.leftover_pos_of_eq_one⟩

/-- In a strictly complementary finite FPPE,
`finiteFppeLeftover σ (b i) p (x i) = 0 ↔ β i < 1`. -/
theorem IsStrictComplementaryFiniteFPPE.leftover_eq_zero_iff_lt_one {ι κ : Type*} [Fintype ι]
    [Nonempty ι] [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ}
    {x : ι → κ → ℝ} (h : IsStrictComplementaryFiniteFPPE σ b v β p x) (i : ι) :
    finiteFppeLeftover σ (b i) p (x i) = 0 ↔ β i < 1 := by
  refine ⟨fun hzero ↦ ?_, h.isFiniteFPPE.leftover_eq_zero_of_lt_one⟩
  exact lt_of_le_of_ne (h.isFiniteFPPE.pacing_le_one i) fun heq ↦
    (h.leftover_pos_of_eq_one heq).ne' hzero

/-- Strictly positive budgets force strictly positive pacing multipliers in a finite FPPE. -/
theorem IsFiniteFPPE.pacing_pos {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) {i : ι} (hb : 0 < b i) : 0 < β i := by
  let _ : MeasurableSpace κ := ⊤
  let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  exact h.toLimit.pacing_pos hb

/-- Strict constrained Eisenberg–Gale dual optimality for finite FPPE over `(0, 1]^ι`. -/
theorem IsFiniteFPPE.egFiniteDualObj_lt {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i)
    {β' : ι → ℝ} (hβ' : β' ∈ Set.pi Set.univ (fun _ ↦ Set.Ioc 0 1)) (hne : β' ≠ β) :
    egFiniteDualObj σ b v β < egFiniteDualObj σ b v β' := by
  let _ : MeasurableSpace κ := ⊤
  let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  rw [← egDualObj_smul_count h.weight_nonneg, ← egDualObj_smul_count h.weight_nonneg]
  exact h.toLimit.egDualObj_lt hb hβ hβ' hne (integrable_smul_count _)

/-- Constrained Eisenberg–Gale dual optimality for finite FPPE over `(0, 1]^ι` under
nonnegative budgets. -/
theorem IsFiniteFPPE.egFiniteDualObj_le_of_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (hb : ∀ i, 0 ≤ b i) (hβ : ∀ i, 0 < β i)
    {β' : ι → ℝ} (hβ' : β' ∈ Set.pi Set.univ (fun _ ↦ Set.Ioc 0 1)) :
    egFiniteDualObj σ b v β ≤ egFiniteDualObj σ b v β' := by
  let _ : MeasurableSpace κ := ⊤
  let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  rw [← egDualObj_smul_count h.weight_nonneg, ← egDualObj_smul_count h.weight_nonneg]
  exact h.toLimit.egDualObj_le_of_nonneg hb hβ hβ' (integrable_smul_count _)

/-- Constrained Eisenberg–Gale dual optimality for finite FPPE over `(0, 1]^ι`. -/
theorem IsFiniteFPPE.egFiniteDualObj_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i)
    {β' : ι → ℝ} (hβ' : β' ∈ Set.pi Set.univ (fun _ ↦ Set.Ioc 0 1)) :
    egFiniteDualObj σ b v β ≤ egFiniteDualObj σ b v β' :=
  h.egFiniteDualObj_le_of_nonneg (fun i ↦ (hb i).le) hβ hβ'

/-- Uniqueness of `(β, p)` in a finite FPPE with positive budgets and positive pacing
multipliers. -/
theorem IsFiniteFPPE.eq_of_isFiniteFPPE {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β₁ : ι → ℝ} {p₁ : κ → ℝ} {x₁ : ι → κ → ℝ}
    {β₂ : ι → ℝ} {p₂ : κ → ℝ} {x₂ : ι → κ → ℝ}
    (h₁ : IsFiniteFPPE σ b v β₁ p₁ x₁) (h₂ : IsFiniteFPPE σ b v β₂ p₂ x₂)
    (hb : ∀ i, 0 < b i) (hβ₁ : ∀ i, 0 < β₁ i) (hβ₂ : ∀ i, 0 < β₂ i) :
    β₁ = β₂ ∧ p₁ = p₂ := by
  let _ : MeasurableSpace κ := ⊤
  let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  exact h₁.toLimit.eq_of_isLimitFPPE h₂.toLimit hb hβ₁ hβ₂

/-- Uniqueness of `(β, p)` in a finite FPPE assuming only positive budgets `∀ i, 0 < b i`. -/
theorem IsFiniteFPPE.eq_of_isFiniteFPPE_of_budget_pos {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β₁ : ι → ℝ} {p₁ : κ → ℝ} {x₁ : ι → κ → ℝ}
    {β₂ : ι → ℝ} {p₂ : κ → ℝ} {x₂ : ι → κ → ℝ}
    (h₁ : IsFiniteFPPE σ b v β₁ p₁ x₁) (h₂ : IsFiniteFPPE σ b v β₂ p₂ x₂)
    (hb : ∀ i, 0 < b i) : β₁ = β₂ ∧ p₁ = p₂ :=
  h₁.eq_of_isFiniteFPPE h₂ hb (fun i ↦ h₁.pacing_pos (hb i)) (fun i ↦ h₂.pacing_pos (hb i))

/-- Finite budget and supply scale invariance: scaling `σ` and all budgets `b` by `α > 0`
preserves the finite FPPE `(β, p, x)`. -/
theorem IsFiniteFPPE.scale_budget_supply {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ} {x : ι → κ → ℝ}
    (h : IsFiniteFPPE σ b v β p x) {α : ℝ} (hα : 0 < α) :
    IsFiniteFPPE (α * σ) (fun i ↦ α * b i) v β p x := by
  have hexp : ∀ i, finiteFppeExpenditure (α * σ) p (x i) =
      α * finiteFppeExpenditure σ p (x i) := fun i ↦ by
    simp only [finiteFppeExpenditure_apply]
    ring
  refine ⟨mul_nonneg hα.le h.weight_nonneg, h.pacing_mem, h.price_nonneg, h.price_eq_egBidMax,
    h.alloc_mem, fun _ _ hx ↦ h.winner_bid_eq_egBidMax hx, fun i ↦ ?_, h.sum_le_one,
    fun _ hp ↦ h.sum_eq_one_of_price_pos hp, fun i hlt ↦ ?_⟩
  · rw [hexp i]
    exact mul_le_mul_of_nonneg_left (h.expenditure_le i) hα.le
  · rw [hexp i] at hlt
    exact h.eq_one_of_expenditure_lt i ((mul_lt_mul_iff_right₀ hα).mp hlt)

/-- Scaling `σ` and all budgets `b` by `α > 0` preserves strict complementarity of a finite
FPPE. -/
theorem IsStrictComplementaryFiniteFPPE.scale_budget_supply {ι κ : Type*} [Fintype ι]
    [Nonempty ι] [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {β : ι → ℝ} {p : κ → ℝ}
    {x : ι → κ → ℝ} (h : IsStrictComplementaryFiniteFPPE σ b v β p x) {α : ℝ} (hα : 0 < α) :
    IsStrictComplementaryFiniteFPPE (α * σ) (fun i ↦ α * b i) v β p x := by
  refine ⟨h.isFiniteFPPE.scale_budget_supply hα, fun i hβ ↦ ?_⟩
  rw [finiteFppeLeftover_apply, finiteFppeExpenditure_apply,
    show α * σ * ∑ τ, x i τ * p τ = α * finiteFppeExpenditure σ p (x i) by
      rw [finiteFppeExpenditure_apply]; ring,
    ← mul_sub, ← finiteFppeLeftover_apply]
  exact mul_pos hα (h.leftover_pos_of_eq_one hβ)

/-! ### 6. Asymmetric `Fin 2` Witnesses and Valuation-Scaling Non-Invariance -/

private lemma egBidMax_finTwo_witness (τ : Fin 2) :
    egBidMax (![1 / 2, 1] : Fin 2 → ℝ) (fun i ↦ ![![4, 1], ![1, 2]] i τ) = ![2, 2] τ := by
  fin_cases τ
  · apply le_antisymm
    · rw [egBidMax_le_iff]
      intro i
      fin_cases i <;> norm_num
    · have h0 := le_egBidMax (![1 / 2, 1] : Fin 2 → ℝ) (fun i ↦ ![![4, 1], ![1, 2]] i 0) 0
      have hv : (![1 / 2, 1] : Fin 2 → ℝ) 0 * ![![4, 1], ![1, 2]] 0 0 = 2 := by norm_num
      have hp : (![2, 2] : Fin 2 → ℝ) 0 = 2 := by norm_num
      dsimp
      linarith
  · apply le_antisymm
    · rw [egBidMax_le_iff]
      intro i
      fin_cases i <;> norm_num
    · have h1 := le_egBidMax (![1 / 2, 1] : Fin 2 → ℝ) (fun i ↦ ![![4, 1], ![1, 2]] i 1) 1
      have hv : (![1 / 2, 1] : Fin 2 → ℝ) 1 * ![![4, 1], ![1, 2]] 1 1 = 2 := by norm_num
      have hp : (![2, 2] : Fin 2 → ℝ) 1 = 2 := by norm_num
      dsimp
      linarith

/-- Explicit asymmetric `Fin 2` finite FPPE witness with one strictly paced buyer (`β 0 = 1/2`,
zero leftover) and one unpaced buyer (`β 1 = 1`, positive leftover). -/
theorem isFiniteFPPE_finTwo_witness :
    IsFiniteFPPE (ι := Fin 2) (κ := Fin 2) 1 ![2, 3]
      ![![4, 1], ![1, 2]] ![1 / 2, 1] ![2, 2] ![![1, 0], ![0, 1]] := by
  refine ⟨zero_le_one, fun i ↦ by fin_cases i <;> norm_num,
    fun τ ↦ by fin_cases τ <;> norm_num, fun τ ↦ (egBidMax_finTwo_witness τ).symm,
    fun i τ ↦ by fin_cases i <;> fin_cases τ <;> norm_num,
    fun i τ hx ↦ ?_, fun i ↦ ?_,
    fun τ ↦ by fin_cases τ <;> simp [Fin.sum_univ_two],
    fun τ _ ↦ by fin_cases τ <;> simp [Fin.sum_univ_two],
    fun i hlt ↦ ?_⟩
  · fin_cases i <;> fin_cases τ <;> dsimp at hx ⊢
    · rw [egBidMax_finTwo_witness 0]; norm_num
    · norm_num at hx
    · norm_num at hx
    · rw [egBidMax_finTwo_witness 1]; norm_num
  · fin_cases i <;> simp [finiteFppeExpenditure_apply, Fin.sum_univ_two]; norm_num
  · fin_cases i <;> simp [finiteFppeExpenditure_apply, Fin.sum_univ_two] at hlt
    rfl

/-- Explicit asymmetric `Fin 2` strictly complementary finite FPPE witness. -/
theorem isStrictComplementaryFiniteFPPE_finTwo_witness :
    IsStrictComplementaryFiniteFPPE (ι := Fin 2) (κ := Fin 2) 1 ![2, 3]
      ![![4, 1], ![1, 2]] ![1 / 2, 1] ![2, 2] ![![1, 0], ![0, 1]] := by
  refine ⟨isFiniteFPPE_finTwo_witness, fun i hβ ↦ ?_⟩
  fin_cases i
  · norm_num at hβ
  · simp [finiteFppeLeftover_apply, finiteFppeExpenditure_apply, Fin.sum_univ_two]
    norm_num

/-- Explicit asymmetric `Fin 2` continuum FPPE witness over `Measure.count` on `Fin 2`. -/
theorem isLimitFPPE_finTwo_witness :
    IsLimitFPPE (ι := Fin 2) (Θ := Fin 2) Measure.count ![2, 3]
      ![![4, 1], ![1, 2]] ![1 / 2, 1] ![2, 2] ![![1, 0], ![0, 1]] := by
  simpa using isFiniteFPPE_finTwo_witness.toLimit

/-- Explicit asymmetric `Fin 2` strictly complementary continuum FPPE witness over
`Measure.count` on `Fin 2`. -/
theorem isStrictComplementaryFPPE_finTwo_witness :
    IsStrictComplementaryFPPE (ι := Fin 2) (Θ := Fin 2) Measure.count ![2, 3]
      ![![4, 1], ![1, 2]] ![1 / 2, 1] ![2, 2] ![![1, 0], ![0, 1]] := by
  simpa using isStrictComplementaryFiniteFPPE_finTwo_witness.toLimit

/-- Failure of buyer-wise valuation scaling invariance for finite FPPE: rescaling buyer `0`'s
valuation by `1 / 4 > 0` in the asymmetric `Fin 2` witness admits no pacing profile
`β' ∈ [0, 1]^2` sustaining `(p, x)` (the first-price winner condition at good `0` forces
`β' 0 = 2 > 1`), and in fact no finite FPPE of the scaled market can maintain price vector `p`. -/
theorem not_exists_isFiniteFPPE_scale_valuations_witness :
    let b : Fin 2 → ℝ := ![2, 3]
    let v : Fin 2 → Fin 2 → ℝ := ![![4, 1], ![1, 2]]
    let α : Fin 2 → ℝ := ![1 / 4, 1]
    let p : Fin 2 → ℝ := ![2, 2]
    let x : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    (∀ i, 0 < α i) ∧
      IsStrictComplementaryFiniteFPPE 1 b v ![1 / 2, 1] p x ∧
      (¬ ∃ β', IsFiniteFPPE 1 b (fun i τ ↦ α i * v i τ) β' p x) ∧
      (∀ β' p' x', IsFiniteFPPE 1 b (fun i τ ↦ α i * v i τ) β' p' x' → p' ≠ p) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num,
    isStrictComplementaryFiniteFPPE_finTwo_witness, ?_, ?_⟩
  · rintro ⟨β', h'⟩
    have hwin := h'.winner_bid_eq_egBidMax (i := 0) (τ := 0) (by norm_num)
    rw [← h'.price_eq_egBidMax 0] at hwin
    have hle := h'.pacing_le_one 0
    norm_num at hwin hle
    linarith
  · intro β' p' x' h' heq
    have hp0 : p' 0 = 2 := by rw [heq]; norm_num
    have hp_le : p' 0 ≤ 1 := by
      rw [h'.price_eq_egBidMax 0, egBidMax_le_iff]
      intro i
      fin_cases i <;> dsimp
      · have hle := h'.pacing_le_one 0
        norm_num at hle ⊢
        exact hle
      · have hle := h'.pacing_le_one 1
        norm_num at hle ⊢
        exact hle
    linarith

end FiniteFPPE

end GameTheory
