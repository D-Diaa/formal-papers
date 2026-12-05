module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Independence.ConvolutionPower
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Single-Supplier Inventory Policies, Pathwise Dynamics, and Long-Run Average Costs

Discrete-time single-supplier stochastic inventory infrastructure on canonical i.i.d. demand
sequences `ℕ → ℝ`:

1. **Canonical i.i.d. demand space**: `PaperLib.ProbabilityTheory.iidDemandMeasure`,
   `PaperLib.ProbabilityTheory.demandPrefix`, `PaperLib.ProbabilityTheory.demandWindowSum`,
   `PaperLib.ProbabilityTheory.hasLaw_demandWindowSum_convolutionPower`, and
   `PaperLib.ProbabilityTheory.indepFun_demandPrefix_demandWindowSum`.
2. **Causal policies and admissibility**: `PaperLib.ProbabilityTheory.SingleSupplierPolicy`,
   `PaperLib.ProbabilityTheory.SingleSupplierPolicy.orderAt`, and
   `PaperLib.ProbabilityTheory.IsAdmissibleSingleSupplierPolicy`.
3. **Unified backlogged and lost-sales dynamics**:
   `PaperLib.ProbabilityTheory.backloggedPreLevel`,
   `PaperLib.ProbabilityTheory.backloggedAvailLevel`,
   `PaperLib.ProbabilityTheory.backloggedInvPos`, `PaperLib.ProbabilityTheory.lostSalesPreLevel`,
   `PaperLib.ProbabilityTheory.lostSalesAvailLevel` for all lead times `l : ℕ`,
   `PaperLib.ProbabilityTheory.backloggedAvailLevel_add_leadTime`, and
   `PaperLib.ProbabilityTheory.lostSales_conservation`.
4. **Period costs and `ENNReal`-guarded long-run average costs (`c = 0`)**:
   `PaperLib.ProbabilityTheory.backloggedPeriodCost`,
   `PaperLib.ProbabilityTheory.lostSalesPeriodCost`,
   `PaperLib.ProbabilityTheory.backloggedAvgCostENNReal`,
   `PaperLib.ProbabilityTheory.lostSalesAvgCostENNReal`,
   `PaperLib.ProbabilityTheory.backloggedAvgCost`, `PaperLib.ProbabilityTheory.lostSalesAvgCost`,
   `PaperLib.ProbabilityTheory.backloggedOptCostENNReal`,
   `PaperLib.ProbabilityTheory.lostSalesOptCostENNReal`,
   `PaperLib.ProbabilityTheory.backloggedOptCost`, `PaperLib.ProbabilityTheory.lostSalesOptCost`,
   and `PaperLib.ProbabilityTheory.zeroOrderPolicy`.
5. **Order-up-to policies and witnesses**: `PaperLib.ProbabilityTheory.orderUpToAux`,
   `PaperLib.ProbabilityTheory.orderUpToPolicy`,
   `PaperLib.ProbabilityTheory.backloggedInvPos_add_orderAt_orderUpToPolicy`,
   `PaperLib.ProbabilityTheory.exists_isAdmissibleSingleSupplierPolicy`,
   `PaperLib.ProbabilityTheory.exists_not_isAdmissibleSingleSupplierPolicy`, and sharpness
   witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Canonical I.I.D. Demand Space -/

section DemandSpace

/-- Canonical infinite-product probability measure on demand sequences `ℕ → ℝ` with law `μ`. -/
noncomputable def iidDemandMeasure (μ : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ ↦ μ)

lemma iidDemandMeasure_def (μ : Measure ℝ) :
    iidDemandMeasure μ = Measure.infinitePi (fun _ ↦ μ) := by rfl

/-- When `μ` is a probability measure on `ℝ`, `iidDemandMeasure μ` is a probability measure. -/
instance isProbabilityMeasure_iidDemandMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidDemandMeasure μ) := by rw [iidDemandMeasure_def]; infer_instance

/-- Every period demand `ω ↦ ω t` has law `μ` under `iidDemandMeasure μ`. -/
theorem hasLaw_eval_iidDemandMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω t) μ (iidDemandMeasure μ) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) t).hasLaw

/-- Period demands `(ω ↦ ω t)_{t ∈ ℕ}` are mutually independent under `iidDemandMeasure μ`. -/
theorem iIndepFun_eval_iidDemandMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ) ↦ ω t) (iidDemandMeasure μ) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)

/-- Every period demand `ω ↦ ω t` is integrable under `iidDemandMeasure μ` when
`Integrable id μ`. -/
theorem integrable_eval_iidDemandMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (t : ℕ) : Integrable (fun ω : ℕ → ℝ ↦ ω t) (iidDemandMeasure μ) :=
  (hasLaw_eval_iidDemandMeasure μ t).integrable hμ

/-- Causal demand history prefix `(ω 0, ..., ω (t - 1)) : Fin t → ℝ`. -/
def demandPrefix (t : ℕ) (ω : ℕ → ℝ) : Fin t → ℝ := fun i ↦ ω i.1

lemma demandPrefix_def (t : ℕ) (ω : ℕ → ℝ) : demandPrefix t ω = fun i ↦ ω i.1 := by rfl

@[simp, grind =] lemma demandPrefix_apply (t : ℕ) (ω : ℕ → ℝ) (i : Fin t) :
    demandPrefix t ω i = ω i.1 := by rfl

/-- Measurability of the `t`-period demand history prefix `demandPrefix t`. -/
@[fun_prop] theorem measurable_demandPrefix (t : ℕ) : Measurable (demandPrefix t) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Cumulative demand `∑_{i=0}^{k-1} ω (t + i)` over the `k`-period window starting at `t`. -/
def demandWindowSum (ω : ℕ → ℝ) (t k : ℕ) : ℝ := ∑ i ∈ Finset.range k, ω (t + i)

lemma demandWindowSum_def (ω : ℕ → ℝ) (t k : ℕ) :
    demandWindowSum ω t k = ∑ i ∈ Finset.range k, ω (t + i) := by rfl

@[simp, grind =] lemma demandWindowSum_apply (ω : ℕ → ℝ) (t k : ℕ) :
    demandWindowSum ω t k = ∑ i ∈ Finset.range k, ω (t + i) := by rfl

/-- Measurability of the `k`-period demand window sum `ω ↦ demandWindowSum ω t k`. -/
@[fun_prop] theorem measurable_demandWindowSum (t k : ℕ) :
    Measurable (fun ω ↦ demandWindowSum ω t k) := by
  simp only [demandWindowSum_apply]; exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply _

/-- The `k`-period demand window sum has law `μ.convolutionPower k` under `iidDemandMeasure μ`. -/
theorem hasLaw_demandWindowSum_convolutionPower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t k : ℕ) :
    HasLaw (fun ω ↦ demandWindowSum ω t k) (μ.convolutionPower k) (iidDemandMeasure μ) := by
  have hsum := (iIndepFun_eval_iidDemandMeasure μ).hasLaw_finset_sum_convolutionPower
    (hasLaw_eval_iidDemandMeasure μ) (Finset.Ico t (t + k))
  simpa [Finset.sum_fn, Finset.sum_Ico_eq_sum_range, demandWindowSum_apply] using hsum

/-- Integrability of `ω ↦ demandWindowSum ω t k` under `iidDemandMeasure μ`. -/
theorem integrable_demandWindowSum {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (t k : ℕ) :
    Integrable (fun ω ↦ demandWindowSum ω t k) (iidDemandMeasure μ) := by
  simp_rw [demandWindowSum_apply]
  exact integrable_finsetSum _ fun i _ ↦ integrable_eval_iidDemandMeasure hμ (t + i)

/-- Past demand prefix `demandPrefix t` is independent of future demand window sum
`demandWindowSum · t k` under `iidDemandMeasure μ`. -/
theorem indepFun_demandPrefix_demandWindowSum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t k : ℕ) :
    IndepFun (demandPrefix t) (fun ω ↦ demandWindowSum ω t k) (iidDemandMeasure μ) := by
  let S : Set ℕ := {i : ℕ | i < t}; let T : Set ℕ := {i : ℕ | t ≤ i}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun i hiS hiT ↦ by
    change i < t at hiS; change t ≤ i at hiT; omega
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ) hST
  let φ : (S → ℝ) → (Fin t → ℝ) := fun x i ↦ x ⟨i.1, i.2⟩
  let ψ : (T → ℝ) → ℝ := fun y ↦ ∑ i ∈ Finset.range k, y ⟨t + i, Nat.le_add_right t i⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hψ : Measurable ψ := Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  have h1 : (fun ω : ℕ → ℝ ↦ φ (S.domRestrict ω)) = demandPrefix t := rfl
  have h2 : (fun ω : ℕ → ℝ ↦ ψ (T.domRestrict ω)) = fun ω ↦ demandWindowSum ω t k := rfl
  rw [iidDemandMeasure_def]; simpa only [Function.comp_def, h1, h2] using hind.comp hφ hψ

end DemandSpace

/-! ### Single-Supplier Ordering Policies and Admissibility -/

section Policies

/-- A causal single-supplier ordering policy prescribing `order t h : ℝ` from `h : Fin t → ℝ`. -/
@[ext] structure SingleSupplierPolicy where
  /-- Period-`t` order quantity as a function of realized demand history `Fin t → ℝ`. -/
  order : ∀ t : ℕ, (Fin t → ℝ) → ℝ

/-- Realized period-`t` order quantity `π.orderAt t ω` along demand sample path `ω : ℕ → ℝ`. -/
def SingleSupplierPolicy.orderAt (π : SingleSupplierPolicy) (t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  π.order t (demandPrefix t ω)

lemma SingleSupplierPolicy.orderAt_def (π : SingleSupplierPolicy) (t : ℕ) :
    π.orderAt t = fun ω ↦ π.order t (demandPrefix t ω) := by rfl

@[simp, grind =] lemma SingleSupplierPolicy.orderAt_apply (π : SingleSupplierPolicy) (t : ℕ)
    (ω : ℕ → ℝ) : π.orderAt t ω = π.order t (demandPrefix t ω) := by rfl

/-- Admissibility of a `SingleSupplierPolicy`: every period rule `π.order t` is pointwise
nonnegative and measurable. -/
def IsAdmissibleSingleSupplierPolicy (π : SingleSupplierPolicy) : Prop :=
  ∀ t : ℕ, (∀ h : Fin t → ℝ, 0 ≤ π.order t h) ∧ Measurable (π.order t)

lemma isAdmissibleSingleSupplierPolicy_def (π : SingleSupplierPolicy) :
    IsAdmissibleSingleSupplierPolicy π ↔
      ∀ t : ℕ, (∀ h : Fin t → ℝ, 0 ≤ π.order t h) ∧ Measurable (π.order t) := Iff.rfl

@[grind =] lemma isAdmissibleSingleSupplierPolicy_iff (π : SingleSupplierPolicy) :
    IsAdmissibleSingleSupplierPolicy π ↔
      ∀ t : ℕ, (∀ h : Fin t → ℝ, 0 ≤ π.order t h) ∧ Measurable (π.order t) := Iff.rfl

/-- Pointwise nonnegativity of `π.order t h` for an admissible policy `π`. -/
theorem IsAdmissibleSingleSupplierPolicy.nonneg {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) (h : Fin t → ℝ) : 0 ≤ π.order t h :=
  (hπ t).1 h

/-- Measurability of `π.order t` for an admissible policy `π`. -/
theorem IsAdmissibleSingleSupplierPolicy.measurable {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) : Measurable (π.order t) := (hπ t).2

/-- Pointwise nonnegativity of `π.orderAt t ω` for an admissible policy `π`. -/
theorem IsAdmissibleSingleSupplierPolicy.orderAt_nonneg {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) (ω : ℕ → ℝ) : 0 ≤ π.orderAt t ω :=
  hπ.nonneg t (demandPrefix t ω)

/-- Measurability of `π.orderAt t` on `ℕ → ℝ` for an admissible policy `π`. -/
@[fun_prop] theorem IsAdmissibleSingleSupplierPolicy.measurable_orderAt
    {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) :
    Measurable (π.orderAt t) := (hπ.measurable t).comp (measurable_demandPrefix t)

end Policies

/-! ### Backlogged and Lost-Sales Inventory Dynamics -/

section Dynamics

/-- Pre-order backlogged on-hand net inventory at period `t`, starting from `0` for any `l : ℕ`. -/
def backloggedPreLevel (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => backloggedPreLevel l π ω t + (if l = 0 then π.orderAt t ω else 0) - ω t +
      if 1 ≤ l ∧ l ≤ t + 1 then π.orderAt (t + 1 - l) ω else 0

/-- Post-arrival available net inventory before period-`t` demand in the backlogged system. -/
def backloggedAvailLevel (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) : ℝ :=
  backloggedPreLevel l π ω t + if l = 0 then π.orderAt t ω else 0

/-- Pre-order inventory position `∑_{s < t} q_s - ∑_{s < t} ω_s` at the start of period `t`. -/
def backloggedInvPos (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, π.orderAt s ω - ∑ s ∈ Finset.range t, ω s

@[simp, grind =] lemma backloggedPreLevel_zero (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) :
    backloggedPreLevel l π ω 0 = 0 := by rfl

@[simp, grind =] lemma backloggedPreLevel_succ (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ)
    (t : ℕ) : backloggedPreLevel l π ω (t + 1) = backloggedAvailLevel l π ω t - ω t +
      if 1 ≤ l ∧ l ≤ t + 1 then π.orderAt (t + 1 - l) ω else 0 := by rfl

lemma backloggedAvailLevel_def (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) :
    backloggedAvailLevel l π ω t =
      backloggedPreLevel l π ω t + if l = 0 then π.orderAt t ω else 0 := by rfl

lemma backloggedInvPos_def (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) :
    backloggedInvPos π ω t = ∑ s ∈ Finset.range t, π.orderAt s ω - ∑ s ∈ Finset.range t, ω s :=
  by rfl

@[simp, grind =] lemma backloggedInvPos_zero (π : SingleSupplierPolicy) (ω : ℕ → ℝ) :
    backloggedInvPos π ω 0 = 0 := by simp [backloggedInvPos_def]

/-- One-step recursion for the backlogged inventory position `backloggedInvPos`. -/
theorem backloggedInvPos_succ (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) :
    backloggedInvPos π ω (t + 1) = backloggedInvPos π ω t + π.orderAt t ω - ω t := by
  rw [backloggedInvPos_def, backloggedInvPos_def, Finset.sum_range_succ, Finset.sum_range_succ]
  ring

private lemma backloggedPreLevel_eq_sum_sub_sum (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ)
    (t : ℕ) :
    backloggedPreLevel l π ω t =
      ∑ s ∈ Finset.range (t + 1 - max l 1), π.orderAt s ω - ∑ s ∈ Finset.range t, ω s := by
  induction t with
  | zero => simp [show 0 + 1 - max l 1 = 0 by omega]
  | succ t ih =>
    rw [backloggedPreLevel_succ, backloggedAvailLevel_def, ih, Finset.sum_range_succ]
    rcases eq_or_ne l 0 with rfl | hl
    · simp [Finset.sum_range_succ]; ring
    · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
      simp only [hl, ↓reduceIte, hl1, true_and, add_zero, max_eq_left hl1]
      by_cases hlt : l ≤ t + 1
      · simp only [hlt, ↓reduceIte, show t + 1 + 1 - l = (t + 1 - l) + 1 by omega,
          Finset.sum_range_succ]; ring
      · simp only [hlt, ↓reduceIte, show t + 1 - l = 0 by omega,
          show t + 1 + 1 - l = 0 by omega]; ring

/-- Cumulative arrival-minus-demand representation of `backloggedAvailLevel` for all `l, t`. -/
theorem backloggedAvailLevel_eq_sum_sub_sum (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ)
    (t : ℕ) :
    backloggedAvailLevel l π ω t =
      ∑ s ∈ Finset.range (t + 1 - l), π.orderAt s ω - ∑ s ∈ Finset.range t, ω s := by
  rw [backloggedAvailLevel_def, backloggedPreLevel_eq_sum_sub_sum]
  rcases eq_or_ne l 0 with rfl | hl
  · simp [Finset.sum_range_succ]; ring
  · simp [hl, max_eq_left (Nat.one_le_iff_ne_zero.mpr hl)]

/-- Lead-time pipeline identity: available backlogged inventory at `t + l` equals inventory
position at `t` plus period-`t` order minus lead-time demand `demandWindowSum ω t l`. -/
theorem backloggedAvailLevel_add_leadTime (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ)
    (t : ℕ) :
    backloggedAvailLevel l π ω (t + l) =
      backloggedInvPos π ω t + π.orderAt t ω - demandWindowSum ω t l := by
  rw [backloggedAvailLevel_eq_sum_sub_sum, show t + l + 1 - l = t + 1 by omega,
    Finset.sum_range_succ, Finset.sum_range_add, backloggedInvPos_def, demandWindowSum_apply]
  ring

private lemma measurable_ite_orderAt {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (p : Prop) [Decidable p] (s : ℕ) :
    Measurable (fun ω ↦ if p then π.orderAt s ω else 0) := by
  split_ifs <;> [exact hπ.measurable_orderAt s; exact measurable_const]

/-- Measurability of `ω ↦ backloggedPreLevel l π ω t` for an admissible policy `π`. -/
@[fun_prop] theorem measurable_backloggedPreLevel (l : ℕ) {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) :
    Measurable (fun ω ↦ backloggedPreLevel l π ω t) := by
  induction t with
  | zero => simp only [backloggedPreLevel_zero]; exact measurable_const
  | succ t ih =>
    simp only [backloggedPreLevel_succ, backloggedAvailLevel_def]
    exact ((ih.add (measurable_ite_orderAt hπ (l = 0) t)).sub
      (measurable_pi_apply t)).add (measurable_ite_orderAt hπ (1 ≤ l ∧ l ≤ t + 1) (t + 1 - l))

/-- Measurability of `ω ↦ backloggedAvailLevel l π ω t` for an admissible policy `π`. -/
@[fun_prop] theorem measurable_backloggedAvailLevel (l : ℕ) {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) :
    Measurable (fun ω ↦ backloggedAvailLevel l π ω t) := by
  simp only [backloggedAvailLevel_def]
  exact (measurable_backloggedPreLevel l hπ t).add (measurable_ite_orderAt hπ (l = 0) t)

/-- Measurability of `ω ↦ backloggedInvPos π ω t` for an admissible policy `π`. -/
@[fun_prop] theorem measurable_backloggedInvPos {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) :
    Measurable (fun ω ↦ backloggedInvPos π ω t) := by
  simp only [backloggedInvPos_def]
  exact (Finset.measurable_sum _ fun s _ ↦ hπ.measurable_orderAt s).sub
    (Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s)

/-- Pre-order lost-sales on-hand inventory at period `t`, starting from `0` for any `l : ℕ`. -/
def lostSalesPreLevel (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max (lostSalesPreLevel l π ω t + (if l = 0 then π.orderAt t ω else 0) - ω t) 0 +
      if 1 ≤ l ∧ l ≤ t + 1 then π.orderAt (t + 1 - l) ω else 0

/-- Post-arrival available on-hand inventory before period-`t` demand in the lost-sales system. -/
def lostSalesAvailLevel (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) : ℝ :=
  lostSalesPreLevel l π ω t + if l = 0 then π.orderAt t ω else 0

@[simp, grind =] lemma lostSalesPreLevel_zero (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) :
    lostSalesPreLevel l π ω 0 = 0 := by rfl

@[simp, grind =] lemma lostSalesPreLevel_succ (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ)
    (t : ℕ) : lostSalesPreLevel l π ω (t + 1) = max (lostSalesAvailLevel l π ω t - ω t) 0 +
      if 1 ≤ l ∧ l ≤ t + 1 then π.orderAt (t + 1 - l) ω else 0 := by rfl

lemma lostSalesAvailLevel_def (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) :
    lostSalesAvailLevel l π ω t =
      lostSalesPreLevel l π ω t + if l = 0 then π.orderAt t ω else 0 := by rfl

/-- Nonnegativity of `lostSalesPreLevel l π ω t` for every admissible policy `π`. -/
theorem lostSalesPreLevel_nonneg (l : ℕ) {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (ω : ℕ → ℝ) (t : ℕ) :
    0 ≤ lostSalesPreLevel l π ω t := by
  cases t with
  | zero => simp
  | succ t =>
    rw [lostSalesPreLevel_succ]; refine add_nonneg (le_max_right _ _) ?_
    split_ifs <;> [exact hπ.orderAt_nonneg _ _; exact le_rfl]

/-- Nonnegativity of `lostSalesAvailLevel l π ω t` for every admissible policy `π`. -/
theorem lostSalesAvailLevel_nonneg (l : ℕ) {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (ω : ℕ → ℝ) (t : ℕ) :
    0 ≤ lostSalesAvailLevel l π ω t := by
  rw [lostSalesAvailLevel_def]; refine add_nonneg (lostSalesPreLevel_nonneg l hπ ω t) ?_
  split_ifs <;> [exact hπ.orderAt_nonneg t ω; exact le_rfl]

private lemma lostSalesPreLevel_sub_backloggedPreLevel (l : ℕ) (π : SingleSupplierPolicy)
    (ω : ℕ → ℝ) (t : ℕ) :
    lostSalesPreLevel l π ω t - backloggedPreLevel l π ω t =
      ∑ s ∈ Finset.range t, max (ω s - lostSalesAvailLevel l π ω s) 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [lostSalesPreLevel_succ, backloggedPreLevel_succ, Finset.sum_range_succ, ← ih]
    have hdiff : lostSalesAvailLevel l π ω t - backloggedAvailLevel l π ω t =
        lostSalesPreLevel l π ω t - backloggedPreLevel l π ω t := by
      rw [lostSalesAvailLevel_def, backloggedAvailLevel_def]; ring
    have hmax : max (lostSalesAvailLevel l π ω t - ω t) 0 - (lostSalesAvailLevel l π ω t - ω t) =
        max (ω t - lostSalesAvailLevel l π ω t) 0 := by
      rcases le_total (lostSalesAvailLevel l π ω t) (ω t) with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
    linarith [hdiff, hmax]

/-- Exact flow conservation linking lost-sales and backlogged available inventory via cumulative
lost sales `∑_{s < t} max (ω s - lostSalesAvailLevel l π ω s) 0`. -/
theorem lostSales_conservation (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) :
    lostSalesAvailLevel l π ω t = backloggedAvailLevel l π ω t +
      ∑ s ∈ Finset.range t, max (ω s - lostSalesAvailLevel l π ω s) 0 := by
  have h := lostSalesPreLevel_sub_backloggedPreLevel l π ω t
  rw [lostSalesAvailLevel_def, backloggedAvailLevel_def]; linarith

/-- Available inventory in the lost-sales system always dominates that in the backlogged system. -/
theorem backloggedAvailLevel_le_lostSalesAvailLevel (l : ℕ) (π : SingleSupplierPolicy)
    (ω : ℕ → ℝ) (t : ℕ) : backloggedAvailLevel l π ω t ≤ lostSalesAvailLevel l π ω t := by
  rw [lostSales_conservation]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- Measurability of `ω ↦ lostSalesPreLevel l π ω t` for an admissible policy `π`. -/
@[fun_prop] theorem measurable_lostSalesPreLevel (l : ℕ) {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) :
    Measurable (fun ω ↦ lostSalesPreLevel l π ω t) := by
  induction t with
  | zero => simp only [lostSalesPreLevel_zero]; exact measurable_const
  | succ t ih =>
    simp only [lostSalesPreLevel_succ, lostSalesAvailLevel_def]
    exact (((ih.add (measurable_ite_orderAt hπ (l = 0) t)).sub
      (measurable_pi_apply t)).max measurable_const).add
      (measurable_ite_orderAt hπ (1 ≤ l ∧ l ≤ t + 1) (t + 1 - l))

/-- Measurability of `ω ↦ lostSalesAvailLevel l π ω t` for an admissible policy `π`. -/
@[fun_prop] theorem measurable_lostSalesAvailLevel (l : ℕ) {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) :
    Measurable (fun ω ↦ lostSalesAvailLevel l π ω t) := by
  simp only [lostSalesAvailLevel_def]
  exact (measurable_lostSalesPreLevel l hπ t).add (measurable_ite_orderAt hπ (l = 0) t)

end Dynamics

/-! ### Period Costs, Long-Run Average Costs, and Order-Up-To Policies -/

section CostsAndPolicies

private lemma measurable_periodCost {a : (ℕ → ℝ) → ℝ} (ha : Measurable a) (p h : ℝ) (t : ℕ) :
    Measurable (fun ω : ℕ → ℝ ↦ h * max (a ω - ω t) 0 + p * max (ω t - a ω) 0) :=
  (measurable_const.mul ((ha.sub (measurable_pi_apply t)).max measurable_const)).add
    (measurable_const.mul (((measurable_pi_apply t).sub ha).max measurable_const))

/-- Period-`t` holding and backlog penalty cost (`c = 0`) in the backlogged system. -/
def backloggedPeriodCost (p h : ℝ) (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) : ℝ :=
  h * max (backloggedAvailLevel l π ω t - ω t) 0 + p * max (ω t - backloggedAvailLevel l π ω t) 0

lemma backloggedPeriodCost_def (p h : ℝ) (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) :
    backloggedPeriodCost p h l π ω t = h * max (backloggedAvailLevel l π ω t - ω t) 0 +
      p * max (ω t - backloggedAvailLevel l π ω t) 0 := by rfl

/-- Nonnegativity of `backloggedPeriodCost` when `0 ≤ p` and `0 ≤ h`. -/
theorem backloggedPeriodCost_nonneg {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (l : ℕ)
    (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) : 0 ≤ backloggedPeriodCost p h l π ω t :=
  add_nonneg (mul_nonneg hh (le_max_right _ _)) (mul_nonneg hp (le_max_right _ _))

/-- Measurability of `ω ↦ backloggedPeriodCost p h l π ω t` for an admissible policy `π`. -/
@[fun_prop] theorem measurable_backloggedPeriodCost (p h : ℝ) (l : ℕ) {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) :
    Measurable (fun ω ↦ backloggedPeriodCost p h l π ω t) :=
  measurable_periodCost (measurable_backloggedAvailLevel l hπ t) p h t

/-- Period-`t` holding and lost-sales penalty cost (`c = 0`) in the lost-sales system. -/
def lostSalesPeriodCost (p h : ℝ) (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) : ℝ :=
  h * max (lostSalesAvailLevel l π ω t - ω t) 0 + p * max (ω t - lostSalesAvailLevel l π ω t) 0

lemma lostSalesPeriodCost_def (p h : ℝ) (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) :
    lostSalesPeriodCost p h l π ω t = h * max (lostSalesAvailLevel l π ω t - ω t) 0 +
      p * max (ω t - lostSalesAvailLevel l π ω t) 0 := by rfl

/-- Nonnegativity of `lostSalesPeriodCost` when `0 ≤ p` and `0 ≤ h`. -/
theorem lostSalesPeriodCost_nonneg {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (l : ℕ)
    (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) : 0 ≤ lostSalesPeriodCost p h l π ω t :=
  add_nonneg (mul_nonneg hh (le_max_right _ _)) (mul_nonneg hp (le_max_right _ _))

/-- Measurability of `ω ↦ lostSalesPeriodCost p h l π ω t` for an admissible policy `π`. -/
@[fun_prop] theorem measurable_lostSalesPeriodCost (p h : ℝ) (l : ℕ) {π : SingleSupplierPolicy}
    (hπ : IsAdmissibleSingleSupplierPolicy π) (t : ℕ) :
    Measurable (fun ω ↦ lostSalesPeriodCost p h l π ω t) :=
  measurable_periodCost (measurable_lostSalesAvailLevel l hπ t) p h t

/-- Extended-nonnegative long-run average cost of policy `π` in the backlogged system (`c = 0`). -/
noncomputable def backloggedAvgCostENNReal (μ : Measure ℝ) (p h : ℝ) (l : ℕ)
    (π : SingleSupplierPolicy) : ℝ≥0∞ :=
  Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T,
    ∫⁻ ω, ENNReal.ofReal (backloggedPeriodCost p h l π ω t) ∂iidDemandMeasure μ) / (T : ℝ≥0∞))
    Filter.atTop

lemma backloggedAvgCostENNReal_def (μ : Measure ℝ) (p h : ℝ) (l : ℕ) (π : SingleSupplierPolicy) :
    backloggedAvgCostENNReal μ p h l π = Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T,
      ∫⁻ ω, ENNReal.ofReal (backloggedPeriodCost p h l π ω t) ∂iidDemandMeasure μ) / (T : ℝ≥0∞))
      Filter.atTop := by rfl

/-- Extended-nonnegative long-run average cost of policy `π` in the lost-sales system (`c = 0`). -/
noncomputable def lostSalesAvgCostENNReal (μ : Measure ℝ) (p h : ℝ) (l : ℕ)
    (π : SingleSupplierPolicy) : ℝ≥0∞ :=
  Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T,
    ∫⁻ ω, ENNReal.ofReal (lostSalesPeriodCost p h l π ω t) ∂iidDemandMeasure μ) / (T : ℝ≥0∞))
    Filter.atTop

lemma lostSalesAvgCostENNReal_def (μ : Measure ℝ) (p h : ℝ) (l : ℕ) (π : SingleSupplierPolicy) :
    lostSalesAvgCostENNReal μ p h l π = Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T,
      ∫⁻ ω, ENNReal.ofReal (lostSalesPeriodCost p h l π ω t) ∂iidDemandMeasure μ) / (T : ℝ≥0∞))
      Filter.atTop := by rfl

/-- Real-valued long-run average cost of `π` in the backlogged system (when finite). -/
noncomputable def backloggedAvgCost (μ : Measure ℝ) (p h : ℝ) (l : ℕ)
    (π : SingleSupplierPolicy) : ℝ := (backloggedAvgCostENNReal μ p h l π).toReal

lemma backloggedAvgCost_def (μ : Measure ℝ) (p h : ℝ) (l : ℕ) (π : SingleSupplierPolicy) :
    backloggedAvgCost μ p h l π = (backloggedAvgCostENNReal μ p h l π).toReal := by rfl

/-- Real-valued long-run average cost of `π` in the lost-sales system (when finite). -/
noncomputable def lostSalesAvgCost (μ : Measure ℝ) (p h : ℝ) (l : ℕ)
    (π : SingleSupplierPolicy) : ℝ := (lostSalesAvgCostENNReal μ p h l π).toReal

lemma lostSalesAvgCost_def (μ : Measure ℝ) (p h : ℝ) (l : ℕ) (π : SingleSupplierPolicy) :
    lostSalesAvgCost μ p h l π = (lostSalesAvgCostENNReal μ p h l π).toReal := by rfl

/-- Optimal extended-nonnegative long-run average cost over admissible backlogged policies. -/
noncomputable def backloggedOptCostENNReal (μ : Measure ℝ) (p h : ℝ) (l : ℕ) : ℝ≥0∞ :=
  ⨅ π : {π : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy π},
    backloggedAvgCostENNReal μ p h l π.1

lemma backloggedOptCostENNReal_def (μ : Measure ℝ) (p h : ℝ) (l : ℕ) :
    backloggedOptCostENNReal μ p h l =
      ⨅ π : {π : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy π},
        backloggedAvgCostENNReal μ p h l π.1 := by rfl

/-- Optimal extended-nonnegative long-run average cost over admissible lost-sales policies. -/
noncomputable def lostSalesOptCostENNReal (μ : Measure ℝ) (p h : ℝ) (l : ℕ) : ℝ≥0∞ :=
  ⨅ π : {π : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy π},
    lostSalesAvgCostENNReal μ p h l π.1

lemma lostSalesOptCostENNReal_def (μ : Measure ℝ) (p h : ℝ) (l : ℕ) :
    lostSalesOptCostENNReal μ p h l =
      ⨅ π : {π : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy π},
        lostSalesAvgCostENNReal μ p h l π.1 := by rfl

/-- Optimal real-valued long-run average cost in the backlogged system (when finite). -/
noncomputable def backloggedOptCost (μ : Measure ℝ) (p h : ℝ) (l : ℕ) : ℝ :=
  (backloggedOptCostENNReal μ p h l).toReal

lemma backloggedOptCost_def (μ : Measure ℝ) (p h : ℝ) (l : ℕ) :
    backloggedOptCost μ p h l = (backloggedOptCostENNReal μ p h l).toReal := by rfl

/-- Optimal real-valued long-run average cost in the lost-sales system (when finite). -/
noncomputable def lostSalesOptCost (μ : Measure ℝ) (p h : ℝ) (l : ℕ) : ℝ :=
  (lostSalesOptCostENNReal μ p h l).toReal

lemma lostSalesOptCost_def (μ : Measure ℝ) (p h : ℝ) (l : ℕ) :
    lostSalesOptCost μ p h l = (lostSalesOptCostENNReal μ p h l).toReal := by rfl

/-- The optimal backlogged `ℝ≥0∞` average cost is at most that of any admissible policy `π`. -/
theorem backloggedOptCostENNReal_le (μ : Measure ℝ) (p h : ℝ) (l : ℕ)
    {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π) :
    backloggedOptCostENNReal μ p h l ≤ backloggedAvgCostENNReal μ p h l π :=
  iInf_le (fun σ : {σ : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy σ} ↦
    backloggedAvgCostENNReal μ p h l σ.1) ⟨π, hπ⟩

/-- The optimal lost-sales `ℝ≥0∞` average cost is at most that of any admissible policy `π`. -/
theorem lostSalesOptCostENNReal_le (μ : Measure ℝ) (p h : ℝ) (l : ℕ)
    {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π) :
    lostSalesOptCostENNReal μ p h l ≤ lostSalesAvgCostENNReal μ p h l π :=
  iInf_le (fun σ : {σ : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy σ} ↦
    lostSalesAvgCostENNReal μ p h l σ.1) ⟨π, hπ⟩

/-- The optimal backlogged real average cost is at most that of any finite-cost admissible
policy. -/
theorem backloggedOptCost_le_avgCost (μ : Measure ℝ) (p h : ℝ) (l : ℕ)
    {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π)
    (hfin : backloggedAvgCostENNReal μ p h l π ≠ ⊤) :
    backloggedOptCost μ p h l ≤ backloggedAvgCost μ p h l π :=
  ENNReal.toReal_mono hfin (backloggedOptCostENNReal_le μ p h l hπ)

/-- The optimal lost-sales real average cost is at most that of any finite-cost admissible
policy. -/
theorem lostSalesOptCost_le_avgCost (μ : Measure ℝ) (p h : ℝ) (l : ℕ)
    {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π)
    (hfin : lostSalesAvgCostENNReal μ p h l π ≠ ⊤) :
    lostSalesOptCost μ p h l ≤ lostSalesAvgCost μ p h l π :=
  ENNReal.toReal_mono hfin (lostSalesOptCostENNReal_le μ p h l hπ)

/-- The policy that places zero orders in every period regardless of demand history. -/
def zeroOrderPolicy : SingleSupplierPolicy where order _ _ := 0

@[simp, grind =] lemma zeroOrderPolicy_order (t : ℕ) (h : Fin t → ℝ) :
    zeroOrderPolicy.order t h = 0 := by rfl

@[grind =] lemma zeroOrderPolicy_orderAt (t : ℕ) (ω : ℕ → ℝ) :
    zeroOrderPolicy.orderAt t ω = 0 := by rfl

/-- `zeroOrderPolicy` is admissible. -/
theorem isAdmissibleSingleSupplierPolicy_zeroOrderPolicy :
    IsAdmissibleSingleSupplierPolicy zeroOrderPolicy := fun _ ↦ ⟨fun _ ↦ le_rfl, measurable_const⟩

/-- Along any nonnegative demand sequence, `lostSalesPreLevel` under `zeroOrderPolicy` vanishes. -/
theorem lostSalesPreLevel_zeroOrderPolicy (l : ℕ) {ω : ℕ → ℝ} (hω : ∀ t, 0 ≤ ω t) :
    ∀ t : ℕ, lostSalesPreLevel l zeroOrderPolicy ω t = 0
  | 0 => rfl
  | t + 1 => by
    rw [lostSalesPreLevel_succ, lostSalesAvailLevel_def, lostSalesPreLevel_zeroOrderPolicy l hω t]
    simp [hω t]

/-- Along any nonnegative demand sequence, `lostSalesAvailLevel` under `zeroOrderPolicy`
vanishes. -/
theorem lostSalesAvailLevel_zeroOrderPolicy (l : ℕ) {ω : ℕ → ℝ} (hω : ∀ t, 0 ≤ ω t) (t : ℕ) :
    lostSalesAvailLevel l zeroOrderPolicy ω t = 0 := by
  simp [lostSalesAvailLevel_def, lostSalesPreLevel_zeroOrderPolicy l hω t]

/-- Recursive helper returning `(IP_t, q_t)` for base-stock level `S` from history `Fin t → ℝ`. -/
def orderUpToAux (S : ℝ) : ∀ t : ℕ, (Fin t → ℝ) → ℝ × ℝ
  | 0, _ => (0, max S 0)
  | t + 1, h =>
    let prev := orderUpToAux S t (fun i ↦ h i.castSucc)
    let ip := prev.1 + prev.2 - h (Fin.last t)
    (ip, max (S - ip) 0)

@[simp, grind =] lemma orderUpToAux_zero (S : ℝ) (h : Fin 0 → ℝ) :
    orderUpToAux S 0 h = (0, max S 0) := by rfl

@[simp, grind =] lemma orderUpToAux_succ (S : ℝ) (t : ℕ) (h : Fin (t + 1) → ℝ) :
    orderUpToAux S (t + 1) h =
      ((orderUpToAux S t (fun i ↦ h i.castSucc)).1 +
          (orderUpToAux S t (fun i ↦ h i.castSucc)).2 - h (Fin.last t),
        max (S - ((orderUpToAux S t (fun i ↦ h i.castSucc)).1 +
          (orderUpToAux S t (fun i ↦ h i.castSucc)).2 - h (Fin.last t))) 0) := by rfl

/-- Base-stock (order-up-to `S`) ordering policy raising backlogged inventory position to `S`. -/
def orderUpToPolicy (S : ℝ) : SingleSupplierPolicy where order t h := (orderUpToAux S t h).2

@[simp, grind =] lemma orderUpToPolicy_order (S : ℝ) (t : ℕ) (h : Fin t → ℝ) :
    (orderUpToPolicy S).order t h = (orderUpToAux S t h).2 := by rfl

@[grind =] lemma orderUpToPolicy_orderAt (S : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    (orderUpToPolicy S).orderAt t ω = (orderUpToAux S t (demandPrefix t ω)).2 := by rfl

private lemma measurable_orderUpToAux (S : ℝ) : ∀ t : ℕ, Measurable (orderUpToAux S t)
  | 0 => measurable_const
  | t + 1 => by
    have hinit : Measurable (fun h : Fin (t + 1) → ℝ ↦ fun i : Fin t ↦ h i.castSucc) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hprev := (measurable_orderUpToAux S t).comp hinit
    have hip := (hprev.fst.add hprev.snd).sub (measurable_pi_apply (Fin.last t))
    exact hip.prodMk ((measurable_const.sub hip).max measurable_const)

/-- For every target level `S : ℝ`, `orderUpToPolicy S` is an admissible policy. -/
theorem isAdmissibleSingleSupplierPolicy_orderUpToPolicy (S : ℝ) :
    IsAdmissibleSingleSupplierPolicy (orderUpToPolicy S) := fun t ↦
  ⟨fun h ↦ by cases t <;> exact le_max_right _ 0, measurable_snd.comp (measurable_orderUpToAux S t)⟩

private lemma orderUpToAux_fst_eq_backloggedInvPos (S : ℝ) (ω : ℕ → ℝ) :
    ∀ t : ℕ, (orderUpToAux S t (demandPrefix t ω)).1 = backloggedInvPos (orderUpToPolicy S) ω t
  | 0 => by simp
  | t + 1 => by
    have hcast : (fun i : Fin t ↦ demandPrefix (t + 1) ω i.castSucc) = demandPrefix t ω := by
      ext i; simp
    rw [orderUpToAux_succ, hcast, orderUpToAux_fst_eq_backloggedInvPos S ω t,
      ← orderUpToPolicy_orderAt, demandPrefix_apply, Fin.val_last, backloggedInvPos_succ]

/-- Whenever `0 ≤ S` and all past demands `ω s` (`s < t`) are nonnegative, `orderUpToPolicy S`
maintains post-order inventory position identically equal to `S`. -/
theorem backloggedInvPos_add_orderAt_orderUpToPolicy {S : ℝ} (hS : 0 ≤ S) {ω : ℕ → ℝ} :
    ∀ {t : ℕ}, (∀ s < t, 0 ≤ ω s) →
      backloggedInvPos (orderUpToPolicy S) ω t + (orderUpToPolicy S).orderAt t ω = S
  | 0, _ => by simp [max_eq_left hS]
  | t + 1, hω => by
    have hprev := backloggedInvPos_add_orderAt_orderUpToPolicy hS
      (fun s hs ↦ hω s (Nat.lt_succ_of_lt hs))
    have hip : backloggedInvPos (orderUpToPolicy S) ω (t + 1) = S - ω t := by
      rw [backloggedInvPos_succ, hprev]
    have hle : backloggedInvPos (orderUpToPolicy S) ω (t + 1) ≤ S := by
      rw [hip]; linarith [hω t (Nat.lt_succ_self t)]
    have hord : (orderUpToPolicy S).orderAt (t + 1) ω =
        max (S - backloggedInvPos (orderUpToPolicy S) ω (t + 1)) 0 := by
      rw [orderUpToPolicy_orderAt, orderUpToAux_succ]
      change max (S - (orderUpToAux S (t + 1) (demandPrefix (t + 1) ω)).1) 0 = _
      rw [orderUpToAux_fst_eq_backloggedInvPos]
    rw [hord, max_eq_left (sub_nonneg.mpr hle)]; ring

private lemma ae_all_of_eval {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ ω ∂iidDemandMeasure μ, ∀ t : ℕ, p (ω t) := by
  rw [ae_all_iff]; intro t
  refine ae_of_ae_map (p := p) (hasLaw_eval_iidDemandMeasure μ t).aemeasurable ?_
  rwa [(hasLaw_eval_iidDemandMeasure μ t).map_eq]

private lemma lintegral_ofReal_eval_abs_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal |ω t| ∂iidDemandMeasure μ = ENNReal.ofReal (∫ x, |x| ∂μ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eval_iidDemandMeasure hμ t).abs
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact congrArg ENNReal.ofReal <|
    (hasLaw_eval_iidDemandMeasure μ t).integral_comp continuous_abs.measurable.aestronglyMeasurable

private lemma lintegral_ofReal_const_add_mul_sum_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {C₀ c : ℝ} (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c) (s : Finset ℕ) :
    ∫⁻ ω, ENNReal.ofReal (C₀ + c * ∑ i ∈ s, |ω i|) ∂iidDemandMeasure μ ≤
      ENNReal.ofReal (C₀ + c * (s.card : ℝ) * ∫ x, |x| ∂μ) := by
  have hm (i : ℕ) : Measurable (fun ω : ℕ → ℝ ↦ ENNReal.ofReal |ω i|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_pi_apply i))
  have hsum : ∀ ω : ℕ → ℝ, ENNReal.ofReal (C₀ + c * ∑ i ∈ s, |ω i|) =
      ENNReal.ofReal C₀ + ENNReal.ofReal c * ∑ i ∈ s, ENNReal.ofReal |ω i| := fun ω ↦ by
    rw [ENNReal.ofReal_add hC₀ (mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp_rw [hsum]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hm i),
    lintegral_finsetSum _ fun i _ ↦ hm i]
  simp_rw [lintegral_ofReal_eval_abs_eq hμ]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_add hC₀ (by positivity), mul_assoc,
    ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private lemma limsup_Icc_div_le_of_forall {f : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hf : ∀ t : ℕ, 1 ≤ t → f t ≤ B) :
    Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, f t) / (T : ℝ≥0∞)) Filter.atTop ≤ B := by
  refine Filter.limsup_le_of_le (h := Filter.eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩)
  have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTtop : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
  have hsum : ∑ t ∈ Finset.Icc 1 T, f t ≤ (T : ℝ≥0∞) * B :=
    (Finset.sum_le_sum fun t ht ↦ hf t (Finset.mem_Icc.mp ht).1).trans_eq (by simp [Nat.card_Icc])
  exact (ENNReal.div_le_iff_le_mul (Or.inl hT0) (Or.inl hTtop)).mpr (by simpa [mul_comm] using hsum)

private lemma lostSalesAvgCostENNReal_zeroOrderPolicy_le_ofReal {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ)
    (p h : ℝ) (l : ℕ) :
    lostSalesAvgCostENNReal μ p h l zeroOrderPolicy ≤ ENNReal.ofReal (max p 0 * ∫ x, |x| ∂μ) := by
  have hae := ae_all_of_eval hμ_nn
  refine limsup_Icc_div_le_of_forall fun t _ ↦ ?_
  calc ∫⁻ ω, ENNReal.ofReal (lostSalesPeriodCost p h l zeroOrderPolicy ω t) ∂iidDemandMeasure μ
      ≤ ∫⁻ ω, ENNReal.ofReal (0 + max p 0 * ∑ i ∈ {t}, |ω i|) ∂iidDemandMeasure μ := by
        refine lintegral_mono_ae (hae.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_)
        rw [lostSalesPeriodCost_def, lostSalesAvailLevel_zeroOrderPolicy l hω t, zero_sub,
          sub_zero, max_eq_right (neg_nonpos.mpr (hω t)), max_eq_left (hω t), mul_zero,
          zero_add, Finset.sum_singleton, abs_of_nonneg (hω t), zero_add]
        exact mul_le_mul_of_nonneg_right (le_max_left p 0) (hω t)
    _ ≤ ENNReal.ofReal (0 + max p 0 * (({t} : Finset ℕ).card : ℝ) * ∫ x, |x| ∂μ) :=
        lintegral_ofReal_const_add_mul_sum_abs_le hμ le_rfl (le_max_right p 0) {t}
    _ = ENNReal.ofReal (max p 0 * ∫ x, |x| ∂μ) := by simp

/-- Under nonnegative integrable demand (`∀ᵐ x ∂μ, 0 ≤ x`, `Integrable id μ`) and `0 ≤ p`,
`zeroOrderPolicy` has finite lost-sales average cost at most `max h p * ∫ x, |x| ∂μ`. -/
theorem lostSalesAvgCostENNReal_zeroOrderPolicy_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p : ℝ} (hp : 0 ≤ p) (h : ℝ) (l : ℕ) :
    lostSalesAvgCostENNReal μ p h l zeroOrderPolicy ≤ ENNReal.ofReal (max h p * ∫ x, |x| ∂μ) := by
  refine (lostSalesAvgCostENNReal_zeroOrderPolicy_le_ofReal hμ_nn hμ p h l).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [max_eq_left hp]
  exact mul_le_mul_of_nonneg_right (le_max_right h p) (integral_nonneg fun _ ↦ abs_nonneg _)

private def orderUpToWindow (l t : ℕ) : Finset ℕ :=
  if t < l then Finset.range (t + 1) else Finset.Ico (t - l) (t - l + (l + 1))

private lemma card_orderUpToWindow_le (l t : ℕ) : (orderUpToWindow l t).card ≤ l + 1 := by
  unfold orderUpToWindow; split_ifs <;> [rw [Finset.card_range]; rw [Nat.card_Ico]] <;> omega

private lemma backloggedPeriodCost_orderUpToPolicy_le (p h : ℝ) (l : ℕ) {S : ℝ} (hS : 0 ≤ S)
    {ω : ℕ → ℝ} (hω : ∀ t, 0 ≤ ω t) (t : ℕ) :
    backloggedPeriodCost p h l (orderUpToPolicy S) ω t ≤
      max h 0 * S + max p 0 * ∑ i ∈ orderUpToWindow l t, |ω i| := by
  unfold orderUpToWindow; split_ifs with hlt
  · have hav : backloggedAvailLevel l (orderUpToPolicy S) ω t = -∑ i ∈ Finset.range t, ω i := by
      rw [backloggedAvailLevel_eq_sum_sub_sum, show t + 1 - l = 0 by omega, Finset.range_zero,
        Finset.sum_empty, zero_sub]
    have hpos : 0 ≤ ∑ i ∈ Finset.range (t + 1), ω i := Finset.sum_nonneg fun i _ ↦ hω i
    have hdiff : backloggedAvailLevel l (orderUpToPolicy S) ω t - ω t =
        -∑ i ∈ Finset.range (t + 1), ω i := by rw [hav, Finset.sum_range_succ]; ring
    have hsub : ω t - backloggedAvailLevel l (orderUpToPolicy S) ω t =
        ∑ i ∈ Finset.range (t + 1), ω i := by linarith
    rw [backloggedPeriodCost_def, hdiff, max_eq_right (neg_nonpos.mpr hpos), mul_zero, zero_add,
      hsub, max_eq_left hpos, Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hω i)).symm]
    have hsnn : 0 ≤ ∑ i ∈ Finset.range (t + 1), |ω i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [mul_nonneg (le_max_right h 0) hS, mul_le_mul_of_nonneg_right (le_max_left p 0) hsnn]
  · let k : ℕ := t - l; have hkl : k + l = t := by omega
    have hav : backloggedAvailLevel l (orderUpToPolicy S) ω t = S - demandWindowSum ω k l := by
      rw [← hkl, backloggedAvailLevel_add_leadTime,
        backloggedInvPos_add_orderAt_orderUpToPolicy hS fun s _ ↦ hω s]
    have hwnn : 0 ≤ demandWindowSum ω k l := by
      rw [demandWindowSum_apply]; exact Finset.sum_nonneg fun _ _ ↦ hω _
    have hsum_eq : demandWindowSum ω k (l + 1) = ∑ i ∈ Finset.Ico k (k + (l + 1)), |ω i| := by
      rw [demandWindowSum_apply, Finset.sum_Ico_eq_sum_range, show k + (l + 1) - k = l + 1 by omega]
      exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hω (k + i))).symm
    have h1 : max (backloggedAvailLevel l (orderUpToPolicy S) ω t - ω t) 0 ≤ S :=
      max_le (by rw [hav]; linarith [hwnn, hω t]) hS
    have h2 : max (ω t - backloggedAvailLevel l (orderUpToPolicy S) ω t) 0 ≤
        ∑ i ∈ Finset.Ico k (k + (l + 1)), |ω i| := by
      refine max_le ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [hav, ← hsum_eq]; simp only [demandWindowSum_apply, Finset.sum_range_succ, hkl]; linarith
    rw [backloggedPeriodCost_def]
    exact add_le_add ((mul_le_mul_of_nonneg_right (le_max_left h 0) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left h1 (le_max_right h 0)))
      ((mul_le_mul_of_nonneg_right (le_max_left p 0) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left h2 (le_max_right p 0)))

/-- Under nonnegative integrable demand (`∀ᵐ x ∂μ, 0 ≤ x`, `Integrable id μ`), any base-stock
policy `orderUpToPolicy S` (`0 ≤ S`) has finite backlogged average cost bounded by
`max h 0 * S + max p 0 * (l + 1) * ∫ x, |x| ∂μ`. -/
theorem backloggedAvgCostENNReal_orderUpToPolicy_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) (p h : ℝ) (l : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    backloggedAvgCostENNReal μ p h l (orderUpToPolicy S) ≤
      ENNReal.ofReal (max h 0 * S + max p 0 * ((l : ℝ) + 1) * ∫ x, |x| ∂μ) := by
  have hae := ae_all_of_eval hμ_nn
  refine limsup_Icc_div_le_of_forall fun t _ ↦ ?_
  calc ∫⁻ ω, ENNReal.ofReal
          (backloggedPeriodCost p h l (orderUpToPolicy S) ω t) ∂iidDemandMeasure μ
      ≤ ∫⁻ ω, ENNReal.ofReal
          (max h 0 * S + max p 0 * ∑ i ∈ orderUpToWindow l t, |ω i|) ∂iidDemandMeasure μ :=
        lintegral_mono_ae (hae.mono fun ω hω ↦
          ENNReal.ofReal_le_ofReal (backloggedPeriodCost_orderUpToPolicy_le p h l hS hω t))
    _ ≤ ENNReal.ofReal
          (max h 0 * S + max p 0 * ((orderUpToWindow l t).card : ℝ) * ∫ x, |x| ∂μ) :=
        lintegral_ofReal_const_add_mul_sum_abs_le hμ (mul_nonneg (le_max_right h 0) hS)
          (le_max_right p 0) (orderUpToWindow l t)
    _ ≤ ENNReal.ofReal (max h 0 * S + max p 0 * ((l : ℝ) + 1) * ∫ x, |x| ∂μ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hI : 0 ≤ ∫ x, |x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
        have hc : ((orderUpToWindow l t).card : ℝ) ≤ (l : ℝ) + 1 := by
          exact_mod_cast card_orderUpToWindow_le l t
        have hp0 : 0 ≤ max p 0 := le_max_right p 0; gcongr

/-- Under nonnegative integrable demand, the optimal backlogged `ℝ≥0∞` average cost is finite. -/
theorem backloggedOptCostENNReal_ne_top {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) (p h : ℝ) (l : ℕ) :
    backloggedOptCostENNReal μ p h l ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((backloggedOptCostENNReal_le μ p h l
    (isAdmissibleSingleSupplierPolicy_orderUpToPolicy 0)).trans
    (backloggedAvgCostENNReal_orderUpToPolicy_le hμ_nn hμ p h l le_rfl))

/-- Under nonnegative integrable demand, the optimal lost-sales `ℝ≥0∞` average cost is finite. -/
theorem lostSalesOptCostENNReal_ne_top {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) (p h : ℝ) (l : ℕ) :
    lostSalesOptCostENNReal μ p h l ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((lostSalesOptCostENNReal_le μ p h l isAdmissibleSingleSupplierPolicy_zeroOrderPolicy).trans
      (lostSalesAvgCostENNReal_zeroOrderPolicy_le_ofReal hμ_nn hμ p h l))

/-- Under nonnegative integrable demand and `0 ≤ p`, the optimal backlogged real average cost
is at most `max h p * (l + 1) * ∫ x, |x| ∂μ`. -/
theorem backloggedOptCost_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p : ℝ} (hp : 0 ≤ p) (h : ℝ) (l : ℕ) :
    backloggedOptCost μ p h l ≤ max h p * ((l : ℝ) + 1) * ∫ x, |x| ∂μ := by
  rw [backloggedOptCost_def]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (le_trans hp (le_max_right h p)) (by positivity))
      (integral_nonneg fun _ ↦ abs_nonneg _)) ?_
  have hle := (backloggedOptCostENNReal_le μ p h l
    (isAdmissibleSingleSupplierPolicy_orderUpToPolicy 0)).trans
    (backloggedAvgCostENNReal_orderUpToPolicy_le hμ_nn hμ p h l le_rfl)
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_zero, zero_add, max_eq_left hp]; gcongr; exact le_max_right h p

/-- Under nonnegative integrable demand and `0 ≤ p`, the optimal lost-sales real average cost
is at most `max h p * ∫ x, |x| ∂μ`. -/
theorem lostSalesOptCost_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p : ℝ} (hp : 0 ≤ p) (h : ℝ) (l : ℕ) :
    lostSalesOptCost μ p h l ≤ max h p * ∫ x, |x| ∂μ := by
  rw [lostSalesOptCost_def]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (le_trans hp (le_max_right h p)) (integral_nonneg fun _ ↦ abs_nonneg _)) ?_
  exact (lostSalesOptCostENNReal_le μ p h l
    isAdmissibleSingleSupplierPolicy_zeroOrderPolicy).trans
    (lostSalesAvgCostENNReal_zeroOrderPolicy_le hμ_nn hμ hp h l)

end CostsAndPolicies

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness: `orderUpToPolicy 1` is admissible and prescribes genuinely
history-dependent nonnegative orders (`1` at period `0`, `2` at period `1` after demand `2`). -/
theorem exists_isAdmissibleSingleSupplierPolicy :
    ∃ π : SingleSupplierPolicy, IsAdmissibleSingleSupplierPolicy π ∧
      π.orderAt 0 (fun _ ↦ 2) = 1 ∧ π.orderAt 1 (fun _ ↦ 2) = 2 := by
  refine ⟨orderUpToPolicy 1, isAdmissibleSingleSupplierPolicy_orderUpToPolicy 1, by simp, ?_⟩
  simp only [orderUpToPolicy_orderAt, orderUpToAux_succ, orderUpToAux_zero, demandPrefix_apply]
  norm_num

/-- Negative non-tautology witness: a policy placing negative orders fails admissibility. -/
theorem exists_not_isAdmissibleSingleSupplierPolicy :
    ∃ π : SingleSupplierPolicy, ¬ IsAdmissibleSingleSupplierPolicy π := by
  refine ⟨⟨fun _ _ ↦ -1⟩, fun hπ ↦ ?_⟩
  have h0 := hπ.nonneg 0 Fin.elim0; norm_num at h0

private lemma limsup_Icc_div_eq_top_of_ge_succ_dirac {c : ℝ} {g : (ℕ → ℝ) → ℕ → ℝ}
    (hg : ∀ᵐ ω ∂iidDemandMeasure (Measure.dirac c), ∀ t : ℕ, (t : ℝ) + 1 ≤ g ω t) :
    Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T,
      ∫⁻ ω, ENNReal.ofReal (g ω t) ∂iidDemandMeasure (Measure.dirac c)) / (T : ℝ≥0∞))
      Filter.atTop = ⊤ := by
  by_contra htop
  obtain ⟨N, hN⟩ := exists_nat_gt (Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T,
    ∫⁻ ω, ENNReal.ofReal (g ω t) ∂iidDemandMeasure (Measure.dirac c)) / (T : ℝ≥0∞))
    Filter.atTop).toReal
  have hle : (N : ℝ≥0∞) ≤ Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T,
      ∫⁻ ω, ENNReal.ofReal (g ω t) ∂iidDemandMeasure (Measure.dirac c)) / (T : ℝ≥0∞))
      Filter.atTop := by
    refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.2 fun M ↦ ?_)
    let T : ℕ := max M (2 * N + 1)
    have hT_ge : 2 * N + 1 ≤ T := le_max_right _ _
    have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hTtop : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
    refine ⟨T, le_max_left _ _, (ENNReal.le_div_iff_mul_le (Or.inl hT0) (Or.inl hTtop)).mpr ?_⟩
    have hgauss : 2 * ∑ t ∈ Finset.Icc 1 T, (t + 1) = T * (T + 3) := by
      clear hT_ge hT0 hTtop
      induction T with
      | zero => simp
      | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring
    have hnat : N * T ≤ ∑ t ∈ Finset.Icc 1 T, (t + 1) := by nlinarith
    refine (show (N : ℝ≥0∞) * (T : ℝ≥0∞) ≤ ∑ t ∈ Finset.Icc 1 T, ((t : ℝ≥0∞) + 1) from by
      exact_mod_cast hnat).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    calc ((t : ℝ≥0∞) + 1)
        = ∫⁻ _ω, ENNReal.ofReal ((t : ℝ) + 1) ∂iidDemandMeasure (Measure.dirac c) := by
          simp [ENNReal.ofReal_add]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω t) ∂iidDemandMeasure (Measure.dirac c) :=
          lintegral_mono_ae (hg.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal (hω t))
  have hreal : (N : ℝ) ≤ (Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T,
      ∫⁻ ω, ENNReal.ofReal (g ω t) ∂iidDemandMeasure (Measure.dirac c)) / (T : ℝ≥0∞))
      Filter.atTop).toReal := by simpa using ENNReal.toReal_mono htop hle
  linarith

/-- Sharpness witness for backlogged costs under `zeroOrderPolicy`: with unit deterministic
demand `Measure.dirac 1`, `zeroOrderPolicy` accumulates unbounded backlog (`= ⊤`). -/
theorem backloggedAvgCostENNReal_zeroOrderPolicy_dirac_one_eq_top (l : ℕ) :
    backloggedAvgCostENNReal (Measure.dirac 1) 1 1 l zeroOrderPolicy = ⊤ := by
  rw [backloggedAvgCostENNReal_def]
  refine limsup_Icc_div_eq_top_of_ge_succ_dirac ((ae_all_of_eval (by simp :
    ∀ᵐ x ∂Measure.dirac (1 : ℝ), x = 1)).mono fun ω hω s ↦ ?_)
  have hav : backloggedAvailLevel l zeroOrderPolicy ω s = -(s : ℝ) := by
    rw [backloggedAvailLevel_eq_sum_sub_sum]; simp [hω]
  rw [backloggedPeriodCost_def, hav, hω s, max_eq_right (by linarith : -(s : ℝ) - 1 ≤ 0),
    mul_zero, zero_add, sub_neg_eq_add, max_eq_left (by positivity : (0 : ℝ) ≤ 1 + (s : ℝ)),
    one_mul, add_comm]

/-- Sharpness witness for the nonnegative-demand hypothesis `∀ᵐ x ∂μ, 0 ≤ x`: under
deterministic negative demand `Measure.dirac (-1)`, `lostSalesOptCostENNReal = ⊤`. -/
theorem lostSalesOptCostENNReal_dirac_neg_one_eq_top :
    lostSalesOptCostENNReal (Measure.dirac (-1)) 1 1 0 = ⊤ := by
  rw [lostSalesOptCostENNReal_def]
  have hpi : ∀ π : {π : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy π},
      lostSalesAvgCostENNReal (Measure.dirac (-1)) 1 1 0 π.1 = ⊤ := by
    rintro ⟨π, hπ⟩; rw [lostSalesAvgCostENNReal_def]
    refine limsup_Icc_div_eq_top_of_ge_succ_dirac ((ae_all_of_eval (by simp :
      ∀ᵐ x ∂Measure.dirac (-1 : ℝ), x = -1)).mono fun ω hω s ↦ ?_)
    have hpre : ∀ n : ℕ, (n : ℝ) ≤ lostSalesPreLevel 0 π ω n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [lostSalesPreLevel_succ, lostSalesAvailLevel_def]
        have hq := hπ.orderAt_nonneg n ω
        have hneg : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ n + 1) := by omega
        simp only [↓reduceIte, hneg, add_zero, hω n, sub_neg_eq_add, Nat.cast_add, Nat.cast_one]
        exact le_max_of_le_left (by linarith)
    have hav : (s : ℝ) ≤ lostSalesAvailLevel 0 π ω s := by
      rw [lostSalesAvailLevel_def]; simp only [↓reduceIte]; linarith [hpre s, hπ.orderAt_nonneg s ω]
    rw [lostSalesPeriodCost_def, hω s, sub_neg_eq_add,
      max_eq_left (by linarith : (0 : ℝ) ≤ lostSalesAvailLevel 0 π ω s + 1), one_mul]
    linarith [mul_nonneg zero_le_one (le_max_right (-1 - lostSalesAvailLevel 0 π ω s) (0 : ℝ))]
  have hne : Nonempty {π : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy π} :=
    ⟨⟨zeroOrderPolicy, isAdmissibleSingleSupplierPolicy_zeroOrderPolicy⟩⟩
  simp_rw [hpi]; exact iInf_const

/-- Sharpness witness for the nonnegative-demand hypothesis `∀ᵐ x ∂μ, 0 ≤ x`: under
deterministic negative demand `Measure.dirac (-1)`, `backloggedOptCostENNReal = ⊤`. -/
theorem backloggedOptCostENNReal_dirac_neg_one_eq_top :
    backloggedOptCostENNReal (Measure.dirac (-1)) 1 1 0 = ⊤ := by
  rw [backloggedOptCostENNReal_def]
  have hpi : ∀ π : {π : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy π},
      backloggedAvgCostENNReal (Measure.dirac (-1)) 1 1 0 π.1 = ⊤ := by
    rintro ⟨π, hπ⟩; rw [backloggedAvgCostENNReal_def]
    refine limsup_Icc_div_eq_top_of_ge_succ_dirac ((ae_all_of_eval (by simp :
      ∀ᵐ x ∂Measure.dirac (-1 : ℝ), x = -1)).mono fun ω hω s ↦ ?_)
    have hav : (s : ℝ) ≤ backloggedAvailLevel 0 π ω s := by
      rw [backloggedAvailLevel_eq_sum_sub_sum, Nat.sub_zero]
      have hq : 0 ≤ ∑ r ∈ Finset.range (s + 1), π.orderAt r ω :=
        Finset.sum_nonneg fun r _ ↦ hπ.orderAt_nonneg r ω
      simp only [hω, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg_one, sub_neg_eq_add]
      linarith
    rw [backloggedPeriodCost_def, hω s, sub_neg_eq_add,
      max_eq_left (by linarith : (0 : ℝ) ≤ backloggedAvailLevel 0 π ω s + 1), one_mul]
    linarith [mul_nonneg zero_le_one (le_max_right (-1 - backloggedAvailLevel 0 π ω s) (0 : ℝ))]
  have hne : Nonempty {π : SingleSupplierPolicy // IsAdmissibleSingleSupplierPolicy π} :=
    ⟨⟨zeroOrderPolicy, isAdmissibleSingleSupplierPolicy_zeroOrderPolicy⟩⟩
  simp_rw [hpi]; exact iInf_const

end Witnesses

end PaperLib.ProbabilityTheory
