module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Directed Dependency Graphs and $\varphi$-Mixing Zero-Count Bounds

This module develops the non-asymptotic and asymptotic $\varphi$-mixing zero-count infrastructure
for families of measurable events indexed by `Fin N` equipped with a directed dependency graph
`D : Digraph (Fin N)`, formalizing the Isaev–Rodionov–Zhang–Zhukovskii (`IRZZ`) $\varphi$-mixing
method:

1. **Mixing parameters and discrepancy calculus**:
   the past non-dependency union `PaperLib.ProbabilityTheory.mixingPastUnion` ($V_i$), the
   conditional discrepancy `PaperLib.ProbabilityTheory.mixingDiscrepancy` with zero-measure guard,
   the uniform past $\varphi$-mixing coefficient `PaperLib.ProbabilityTheory.mixingPhi` ($\varphi$)
   over `ℝ≥0` (vanishing at `N = 0` without `⊥` artifacts), the dependent intersection sum
   `PaperLib.ProbabilityTheory.mixingPsiOne` ($\psi_1$), and the dependent marginal-product sum
   `PaperLib.ProbabilityTheory.mixingPsiTwo` ($\psi_2$), together with nonnegativity, unconditional
   covariance-style discrepancy control
   `PaperLib.ProbabilityTheory.abs_measureReal_mixingPastUnion_inter_sub_mul_le`, and convenience
   upper-bound criteria (`PaperLib.ProbabilityTheory.mixingPhi_le_of_forall_cond`,
   `PaperLib.ProbabilityTheory.mixingPhi_le_of_forall_inter`).
2. **Non-asymptotic zero-count bounds**:
   prefix induction / telescoping inequalities
   `PaperLib.ProbabilityTheory.prod_one_sub_sub_le_measureReal_iInter_compl` and
   `PaperLib.ProbabilityTheory.measureReal_iInter_compl_le_prod_one_sub_add` sandwiching
   $\mu.\mathrm{real}(\bigcap_{i < N} A_i^c)$ around
   $\prod_{i < N} (1 - \mu.\mathrm{real}(A_i))$ up to $\psi_1$, $\psi_2$, and
   $\varphi \sum_{i < N} \mu.\mathrm{real}(A_i)$, along with the indicator-sum zero-count
   characterization `PaperLib.ProbabilityTheory.abs_measureReal_indicatorSum_eq_zero_sub_prod_le`.
3. **Exponential product limit and asymptotic Poisson zero-count theorems**:
   convergence of $\prod_{i < N_n} (1 - p_{n,i})$ to $e^{-\lambda}$ under
   $\sum_i p_{n,i} \to \lambda$ and $\max_i p_{n,i} \to 0$
   (`PaperLib.ProbabilityTheory.tendsto_prod_one_sub_exp`), asymptotic product comparison
   `PaperLib.ProbabilityTheory.tendsto_measureReal_iInter_compl_sub_prod_of_phiMixing`, and
   Poisson zero-count convergence
   `PaperLib.ProbabilityTheory.tendsto_measureReal_iInter_compl_of_phiMixing`.
4. **Concrete witnesses on `Fin 2 → Bool`**:
   private `Measure.pi` witnesses verifying exact product equality under `D = ⊥` on independent
   coordinate events and strict separation and lower-bound tightness on dependent events.

## Main declarations

- `PaperLib.ProbabilityTheory.mixingPastUnion`, `PaperLib.ProbabilityTheory.mixingPsiOne`,
  `PaperLib.ProbabilityTheory.mixingPsiTwo`, `PaperLib.ProbabilityTheory.mixingDiscrepancy`,
  `PaperLib.ProbabilityTheory.mixingPhi`,
  `PaperLib.ProbabilityTheory.abs_measureReal_mixingPastUnion_inter_sub_mul_le`,
  `PaperLib.ProbabilityTheory.mixingPhi_le_of_forall_cond`,
  `PaperLib.ProbabilityTheory.mixingPhi_le_of_forall_inter`.
- `PaperLib.ProbabilityTheory.prod_one_sub_sub_le_measureReal_iInter_compl`,
  `PaperLib.ProbabilityTheory.measureReal_iInter_compl_le_prod_one_sub_add`,
  `PaperLib.ProbabilityTheory.abs_measureReal_iInter_compl_sub_prod_le`,
  `PaperLib.ProbabilityTheory.setOf_sum_indicator_one_eq_zero`,
  `PaperLib.ProbabilityTheory.abs_measureReal_indicatorSum_eq_zero_sub_prod_le`.
- `PaperLib.ProbabilityTheory.tendsto_prod_one_sub_exp`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_iInter_compl_sub_prod_of_phiMixing`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_iInter_compl_of_phiMixing`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_indicatorSum_eq_zero_of_phiMixing`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Mixing parameters and discrepancy calculus -/

section Parameters

variable {Ω : Type*}

/-- The past non-dependency union $V_i = \bigcup_{j < i,\, \neg D.\mathrm{Adj}\;j\;i} A_j$
of events preceding index $i$ that do not have a directed arc into $i$ in $D$. -/
def mixingPastUnion {N : ℕ} (D : Digraph (Fin N)) (A : Fin N → Set Ω) (i : Fin N) : Set Ω :=
  ⋃ (j : Fin N) (_ : j < i ∧ ¬ D.Adj j i), A j

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mixingPastUnion`. -/
lemma mixingPastUnion_def {N : ℕ} (D : Digraph (Fin N)) (A : Fin N → Set Ω) (i : Fin N) :
    mixingPastUnion D A i = ⋃ (j : Fin N) (_ : j < i ∧ ¬ D.Adj j i), A j := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.mixingPastUnion`. -/
@[simp, grind =]
theorem mem_mixingPastUnion {N : ℕ} {D : Digraph (Fin N)} {A : Fin N → Set Ω} {i : Fin N}
    {ω : Ω} :
    ω ∈ mixingPastUnion D A i ↔ ∃ j < i, ¬ D.Adj j i ∧ ω ∈ A j := by
  simp [mixingPastUnion_def, and_assoc]

/-- At the initial index $0$, there are no strictly earlier indices, so `mixingPastUnion` is
empty. -/
@[simp, grind =]
theorem mixingPastUnion_zero {N : ℕ} (D : Digraph (Fin (N + 1))) (A : Fin (N + 1) → Set Ω) :
    mixingPastUnion D A 0 = ∅ := by
  ext ω
  simp

/-- In the complete digraph `⊤`, every pair `(j, i)` is adjacent, so `mixingPastUnion` is
empty. -/
@[simp, grind =]
theorem mixingPastUnion_top {N : ℕ} (A : Fin N → Set Ω) (i : Fin N) :
    mixingPastUnion (⊤ : Digraph (Fin N)) A i = ∅ := by
  ext ω
  simp

/-- In the edgeless digraph `⊥`, `mixingPastUnion` collects all earlier events $A_j$ ($j < i$). -/
theorem mixingPastUnion_bot {N : ℕ} (A : Fin N → Set Ω) (i : Fin N) :
    mixingPastUnion (⊥ : Digraph (Fin N)) A i = ⋃ (j : Fin N) (_ : j < i), A j := by
  ext ω
  simp

/-- If each $A_j$ is measurable, then `mixingPastUnion D A i` is measurable. -/
theorem measurableSet_mixingPastUnion [MeasurableSpace Ω] {N : ℕ} {D : Digraph (Fin N)}
    {A : Fin N → Set Ω} (hA : ∀ j, MeasurableSet (A j)) (i : Fin N) :
    MeasurableSet (mixingPastUnion D A i) :=
  MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hA j

/-- Adding arcs to the dependency digraph shrinks `mixingPastUnion`. -/
theorem mixingPastUnion_anti_digraph {N : ℕ} {D₁ D₂ : Digraph (Fin N)} (hle : D₁ ≤ D₂)
    (A : Fin N → Set Ω) (i : Fin N) :
    mixingPastUnion D₂ A i ⊆ mixingPastUnion D₁ A i := by
  intro ω hω
  rw [mem_mixingPastUnion] at hω ⊢
  rcases hω with ⟨j, hlt, hnadj, hmem⟩
  exact ⟨j, hlt, fun hadj ↦ hnadj (hle hadj), hmem⟩

variable [MeasurableSpace Ω]

/-- Dependent intersection sum
$\psi_1 = \sum_{i < N} \sum_{j < i,\, D.\mathrm{Adj}\;j\;i} \mu.\mathrm{real}(A_j \cap A_i)$. -/
noncomputable def mixingPsiOne {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    @ite ℝ (j < i ∧ D.Adj j i) (Classical.propDecidable _) (μ.real (A j ∩ A i)) 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mixingPsiOne`. -/
lemma mixingPsiOne_def {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N)) (A : Fin N → Set Ω) :
    mixingPsiOne μ D A =
      ∑ i : Fin N, ∑ j : Fin N,
        @ite ℝ (j < i ∧ D.Adj j i) (Classical.propDecidable _) (μ.real (A j ∩ A i)) 0 := by rfl

/-- Decidable sum formula for `PaperLib.ProbabilityTheory.mixingPsiOne`. -/
theorem mixingPsiOne_eq_sum {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (A : Fin N → Set Ω) :
    mixingPsiOne μ D A =
      ∑ i : Fin N, ∑ j : Fin N, if j < i ∧ D.Adj j i then μ.real (A j ∩ A i) else 0 := by
  rw [mixingPsiOne_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- `mixingPsiOne` is always nonnegative. -/
theorem mixingPsiOne_nonneg {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) :
    0 ≤ mixingPsiOne μ D A := by
  rw [mixingPsiOne_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact measureReal_nonneg; exact le_rfl]

/-- For the edgeless dependency digraph `⊥`, `mixingPsiOne μ ⊥ A = 0`. -/
@[simp, grind =]
theorem mixingPsiOne_bot {N : ℕ} (μ : Measure Ω) (A : Fin N → Set Ω) :
    mixingPsiOne μ (⊥ : Digraph (Fin N)) A = 0 := by
  simp [mixingPsiOne_eq_sum]

/-- For `N = 0`, `mixingPsiOne` vanishes identically. -/
@[simp, grind =]
theorem mixingPsiOne_zero_dim (μ : Measure Ω) (D : Digraph (Fin 0)) (A : Fin 0 → Set Ω) :
    mixingPsiOne μ D A = 0 := by
  rw [mixingPsiOne_def]
  simp

/-- For `N = 1`, there are no pairs `j < i`, so `mixingPsiOne` vanishes identically. -/
@[simp, grind =]
theorem mixingPsiOne_one_dim (μ : Measure Ω) (D : Digraph (Fin 1)) (A : Fin 1 → Set Ω) :
    mixingPsiOne μ D A = 0 := by
  rw [mixingPsiOne_def]
  simp [Fin.eq_zero]

/-- Enlarging the dependency digraph increases `mixingPsiOne`. -/
theorem mixingPsiOne_mono_digraph {N : ℕ} (μ : Measure Ω) {D₁ D₂ : Digraph (Fin N)}
    (hle : D₁ ≤ D₂) (A : Fin N → Set Ω) :
    mixingPsiOne μ D₁ A ≤ mixingPsiOne μ D₂ A := by
  rw [mixingPsiOne_def, mixingPsiOne_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 ⟨h1.1, hle h1.2⟩)
  · exact measureReal_nonneg
  · exact le_rfl

/-- Dependent marginal-product sum
$\psi_2 = \sum_{i < N} \sum_{j < i,\, D.\mathrm{Adj}\;j\;i}
\mu.\mathrm{real}(A_j)\,\mu.\mathrm{real}(A_i)$. -/
noncomputable def mixingPsiTwo {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    @ite ℝ (j < i ∧ D.Adj j i) (Classical.propDecidable _) (μ.real (A j) * μ.real (A i)) 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mixingPsiTwo`. -/
lemma mixingPsiTwo_def {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N)) (A : Fin N → Set Ω) :
    mixingPsiTwo μ D A =
      ∑ i : Fin N, ∑ j : Fin N,
        @ite ℝ (j < i ∧ D.Adj j i) (Classical.propDecidable _)
          (μ.real (A j) * μ.real (A i)) 0 := by rfl

/-- Decidable sum formula for `PaperLib.ProbabilityTheory.mixingPsiTwo`. -/
theorem mixingPsiTwo_eq_sum {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (A : Fin N → Set Ω) :
    mixingPsiTwo μ D A =
      ∑ i : Fin N, ∑ j : Fin N,
        if j < i ∧ D.Adj j i then μ.real (A j) * μ.real (A i) else 0 := by
  rw [mixingPsiTwo_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- `mixingPsiTwo` is always nonnegative. -/
theorem mixingPsiTwo_nonneg {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) :
    0 ≤ mixingPsiTwo μ D A := by
  rw [mixingPsiTwo_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact mul_nonneg measureReal_nonneg measureReal_nonneg; exact le_rfl]

/-- For the edgeless dependency digraph `⊥`, `mixingPsiTwo μ ⊥ A = 0`. -/
@[simp, grind =]
theorem mixingPsiTwo_bot {N : ℕ} (μ : Measure Ω) (A : Fin N → Set Ω) :
    mixingPsiTwo μ (⊥ : Digraph (Fin N)) A = 0 := by
  simp [mixingPsiTwo_eq_sum]

/-- For `N = 0`, `mixingPsiTwo` vanishes identically. -/
@[simp, grind =]
theorem mixingPsiTwo_zero_dim (μ : Measure Ω) (D : Digraph (Fin 0)) (A : Fin 0 → Set Ω) :
    mixingPsiTwo μ D A = 0 := by
  rw [mixingPsiTwo_def]
  simp

/-- For `N = 1`, there are no pairs `j < i`, so `mixingPsiTwo` vanishes identically. -/
@[simp, grind =]
theorem mixingPsiTwo_one_dim (μ : Measure Ω) (D : Digraph (Fin 1)) (A : Fin 1 → Set Ω) :
    mixingPsiTwo μ D A = 0 := by
  rw [mixingPsiTwo_def]
  simp [Fin.eq_zero]

/-- Enlarging the dependency digraph increases `mixingPsiTwo`. -/
theorem mixingPsiTwo_mono_digraph {N : ℕ} (μ : Measure Ω) {D₁ D₂ : Digraph (Fin N)}
    (hle : D₁ ≤ D₂) (A : Fin N → Set Ω) :
    mixingPsiTwo μ D₁ A ≤ mixingPsiTwo μ D₂ A := by
  rw [mixingPsiTwo_def, mixingPsiTwo_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 ⟨h1.1, hle h1.2⟩)
  · exact mul_nonneg measureReal_nonneg measureReal_nonneg
  · exact le_rfl

/-- Conditional mixing discrepancy at index $i$:
$|\mu[V_i \mid A_i] - \mu(V_i)|$ when $\mu.\mathrm{real}(A_i) \ne 0$, and $0$ otherwise. -/
noncomputable def mixingDiscrepancy {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) (i : Fin N) : ℝ :=
  if μ.real (A i) = 0 then 0
  else |((μ[|A i]).real (mixingPastUnion D A i)) - μ.real (mixingPastUnion D A i)|

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mixingDiscrepancy`. -/
lemma mixingDiscrepancy_def {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) (i : Fin N) :
    mixingDiscrepancy μ D A i =
      if μ.real (A i) = 0 then 0
      else |((μ[|A i]).real (mixingPastUnion D A i)) - μ.real (mixingPastUnion D A i)| := by rfl

/-- When $\mu.\mathrm{real}(A_i) = 0$, the mixing discrepancy at $i$ is $0$. -/
@[simp, grind =]
theorem mixingDiscrepancy_of_measureReal_eq_zero {N : ℕ} {μ : Measure Ω} {D : Digraph (Fin N)}
    {A : Fin N → Set Ω} {i : Fin N} (h : μ.real (A i) = 0) :
    mixingDiscrepancy μ D A i = 0 := by
  simp [mixingDiscrepancy_def, h]

/-- When $\mu.\mathrm{real}(A_i) \ne 0$, the mixing discrepancy equals
$|(\mu[|A_i]).\mathrm{real}(V_i) - \mu.\mathrm{real}(V_i)|$. -/
theorem mixingDiscrepancy_of_measureReal_ne_zero {N : ℕ} {μ : Measure Ω} {D : Digraph (Fin N)}
    {A : Fin N → Set Ω} {i : Fin N} (h : μ.real (A i) ≠ 0) :
    mixingDiscrepancy μ D A i =
      |((μ[|A i]).real (mixingPastUnion D A i)) - μ.real (mixingPastUnion D A i)| := by
  simp [mixingDiscrepancy_def, h]

/-- At index $0$, the past non-dependency union is empty, so `mixingDiscrepancy` vanishes. -/
@[simp, grind =]
theorem mixingDiscrepancy_zero_index {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin (N + 1)))
    (A : Fin (N + 1) → Set Ω) :
    mixingDiscrepancy μ D A 0 = 0 := by
  rw [mixingDiscrepancy_def, mixingPastUnion_zero]
  simp

/-- In the complete digraph `⊤`, all past unions are empty, so `mixingDiscrepancy` vanishes. -/
@[simp, grind =]
theorem mixingDiscrepancy_top {N : ℕ} (μ : Measure Ω) (A : Fin N → Set Ω) (i : Fin N) :
    mixingDiscrepancy μ (⊤ : Digraph (Fin N)) A i = 0 := by
  rw [mixingDiscrepancy_def, mixingPastUnion_top]
  simp

/-- `mixingDiscrepancy` is always nonnegative. -/
theorem mixingDiscrepancy_nonneg {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) (i : Fin N) :
    0 ≤ mixingDiscrepancy μ D A i := by
  rw [mixingDiscrepancy_def]
  split_ifs <;> [exact le_rfl; exact abs_nonneg _]

/-- The uniform past $\varphi$-mixing coefficient
$\varphi = \sup_{i < N} \mathrm{mixingDiscrepancy}\;\mu\;D\;A\;i$, computed in `ℝ≥0` so it is
always nonnegative and equals `0` when `N = 0`. -/
noncomputable def mixingPhi {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) : ℝ :=
  (((Finset.univ : Finset (Fin N)).sup fun i ↦ Real.toNNReal (mixingDiscrepancy μ D A i) : ℝ≥0) :
    ℝ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mixingPhi`. -/
lemma mixingPhi_def {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N)) (A : Fin N → Set Ω) :
    mixingPhi μ D A =
      (((Finset.univ : Finset (Fin N)).sup fun i ↦
        Real.toNNReal (mixingDiscrepancy μ D A i) : ℝ≥0) : ℝ) := by rfl

/-- `mixingPhi` is always nonnegative. -/
theorem mixingPhi_nonneg {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N)) (A : Fin N → Set Ω) :
    0 ≤ mixingPhi μ D A := by
  rw [mixingPhi_def]
  exact NNReal.coe_nonneg _

/-- For `N = 0`, `mixingPhi` equals `0`. -/
@[simp, grind =]
theorem mixingPhi_zero_dim (μ : Measure Ω) (D : Digraph (Fin 0)) (A : Fin 0 → Set Ω) :
    mixingPhi μ D A = 0 := by
  simp [mixingPhi_def]

/-- For `N = 1`, `mixingPhi` equals `0`. -/
@[simp, grind =]
theorem mixingPhi_one_dim (μ : Measure Ω) (D : Digraph (Fin 1)) (A : Fin 1 → Set Ω) :
    mixingPhi μ D A = 0 := by
  rw [mixingPhi_def]
  have hsup : ((Finset.univ : Finset (Fin 1)).sup fun i ↦
      Real.toNNReal (mixingDiscrepancy μ D A i)) = ⊥ := by
    rw [Finset.sup_eq_bot_iff]
    intro i _
    rw [Fin.eq_zero i, mixingDiscrepancy_zero_index]
    simp
  rw [hsup]
  simp

/-- In the complete digraph `⊤`, `mixingPhi` equals `0`. -/
@[simp, grind =]
theorem mixingPhi_top {N : ℕ} (μ : Measure Ω) (A : Fin N → Set Ω) :
    mixingPhi μ (⊤ : Digraph (Fin N)) A = 0 := by
  rw [mixingPhi_def]
  have hsup : ((Finset.univ : Finset (Fin N)).sup fun i ↦
      Real.toNNReal (mixingDiscrepancy μ (⊤ : Digraph (Fin N)) A i)) = ⊥ := by
    rw [Finset.sup_eq_bot_iff]
    intro i _
    simp
  rw [hsup]
  simp

/-- Every index discrepancy is bounded above by `mixingPhi`. -/
theorem mixingDiscrepancy_le_mixingPhi {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) (i : Fin N) :
    mixingDiscrepancy μ D A i ≤ mixingPhi μ D A := by
  have hle : Real.toNNReal (mixingDiscrepancy μ D A i) ≤
      (Finset.univ : Finset (Fin N)).sup fun j ↦ Real.toNNReal (mixingDiscrepancy μ D A j) :=
    Finset.le_sup (f := fun j ↦ Real.toNNReal (mixingDiscrepancy μ D A j)) (Finset.mem_univ i)
  have hreal : (Real.toNNReal (mixingDiscrepancy μ D A i) : ℝ) ≤ mixingPhi μ D A := by
    rw [mixingPhi_def]
    exact_mod_cast hle
  simpa only [Real.coe_toNNReal _ (mixingDiscrepancy_nonneg μ D A i)] using hreal

/-- Characterization of upper bounds `mixingPhi μ D A ≤ c` for `0 ≤ c`. -/
theorem mixingPhi_le_iff {N : ℕ} {μ : Measure Ω} {D : Digraph (Fin N)} {A : Fin N → Set Ω}
    {c : ℝ} (hc : 0 ≤ c) :
    mixingPhi μ D A ≤ c ↔ ∀ i : Fin N, mixingDiscrepancy μ D A i ≤ c := by
  refine ⟨fun h i ↦ (mixingDiscrepancy_le_mixingPhi μ D A i).trans h, fun h ↦ ?_⟩
  rw [mixingPhi_def]
  let cNN : ℝ≥0 := ⟨c, hc⟩
  change (((Finset.univ : Finset (Fin N)).sup
      (fun i ↦ Real.toNNReal (mixingDiscrepancy μ D A i)) : ℝ≥0) : ℝ) ≤ (cNN : ℝ)
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  exact Real.toNNReal_le_iff_le_coe.mpr (h i)

private lemma cond_measureReal_mixingPastUnion_mul {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
    {D : Digraph (Fin N)} {A : Fin N → Set Ω} {i : Fin N} (hAi : MeasurableSet (A i)) :
    (μ[|A i]).real (mixingPastUnion D A i) * μ.real (A i) =
      μ.real (mixingPastUnion D A i ∩ A i) := by
  by_cases h0 : μ.real (A i) = 0
  · have hμ0 : μ (A i) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ (A i))).mp h0
    have hinter : μ (mixingPastUnion D A i ∩ A i) = 0 :=
      measure_mono_null Set.inter_subset_right hμ0
    simp [h0, measureReal_def, hinter]
  · rw [measureReal_def, cond_apply hAi, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, Set.inter_comm (A i)]
    field_simp [h0]

/-- Unconditional covariance-type discrepancy bound: for every index `i : Fin N`,
`|\mu.real (V_i ∩ A_i) - \mu.real (V_i) * \mu.real (A_i)| ≤ mixingPhi μ D A * \mu.real (A_i)`.
-/
theorem abs_measureReal_mixingPastUnion_inter_sub_mul_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {N : ℕ} {D : Digraph (Fin N)} {A : Fin N → Set Ω} {i : Fin N} (hAi : MeasurableSet (A i)) :
    |μ.real (mixingPastUnion D A i ∩ A i) -
        μ.real (mixingPastUnion D A i) * μ.real (A i)| ≤
      mixingPhi μ D A * μ.real (A i) := by
  by_cases h0 : μ.real (A i) = 0
  · have hμ0 : μ (A i) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ (A i))).mp h0
    have hinter : μ (mixingPastUnion D A i ∩ A i) = 0 :=
      measure_mono_null Set.inter_subset_right hμ0
    simp [h0, measureReal_def, hinter]
  · have hmul : μ.real (mixingPastUnion D A i ∩ A i) -
        μ.real (mixingPastUnion D A i) * μ.real (A i) =
        ((μ[|A i]).real (mixingPastUnion D A i) - μ.real (mixingPastUnion D A i)) *
          μ.real (A i) := by
      rw [sub_mul, cond_measureReal_mixingPastUnion_mul hAi]
    rw [hmul, abs_mul, abs_of_nonneg measureReal_nonneg,
      ← mixingDiscrepancy_of_measureReal_ne_zero h0]
    exact mul_le_mul_of_nonneg_right (mixingDiscrepancy_le_mixingPhi μ D A i) measureReal_nonneg

/-- Convenience upper bound on `mixingPhi` from conditional probability discrepancies on
positive-probability events. -/
theorem mixingPhi_le_of_forall_cond {N : ℕ} {μ : Measure Ω} {D : Digraph (Fin N)}
    {A : Fin N → Set Ω} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i : Fin N, μ.real (A i) ≠ 0 →
      |(μ[|A i]).real (mixingPastUnion D A i) - μ.real (mixingPastUnion D A i)| ≤ c) :
    mixingPhi μ D A ≤ c := by
  rw [mixingPhi_le_iff hc]
  intro i
  by_cases h0 : μ.real (A i) = 0
  · simpa [h0] using hc
  · rw [mixingDiscrepancy_of_measureReal_ne_zero h0]
    exact h i h0

/-- Convenience upper bound on `mixingPhi` from intersection-product discrepancies
`|\mu.real (V_i ∩ A_i) - \mu.real (V_i) * \mu.real (A_i)| ≤ c * \mu.real (A_i)`. -/
theorem mixingPhi_le_of_forall_inter {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
    {D : Digraph (Fin N)} {A : Fin N → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i : Fin N,
      |μ.real (mixingPastUnion D A i ∩ A i) -
          μ.real (mixingPastUnion D A i) * μ.real (A i)| ≤
        c * μ.real (A i)) :
    mixingPhi μ D A ≤ c := by
  refine mixingPhi_le_of_forall_cond hc fun i hi0 ↦ ?_
  have hpos : 0 < μ.real (A i) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hi0)
  have hstep := h i
  have hmul : μ.real (mixingPastUnion D A i ∩ A i) -
      μ.real (mixingPastUnion D A i) * μ.real (A i) =
      ((μ[|A i]).real (mixingPastUnion D A i) - μ.real (mixingPastUnion D A i)) *
        μ.real (A i) := by
    rw [sub_mul, cond_measureReal_mixingPastUnion_mul (hA i)]
  rw [hmul, abs_mul, abs_of_pos hpos] at hstep
  exact le_of_mul_le_mul_right hstep hpos

end Parameters

/-! ### 2. Non-asymptotic $\varphi$-mixing zero-count bounds -/

section Nonasymptotic

private noncomputable def prefixComplSet {Ω : Type*} {N : ℕ} (A : Fin N → Set Ω) (k : ℕ) :
    Set Ω :=
  ⋂ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), (A j)ᶜ

private noncomputable def depPastFinset {N : ℕ} (D : Digraph (Fin N)) (i : Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j : Fin N ↦ j < i ∧ D.Adj j i

private lemma prefixComplSet_zero {Ω : Type*} {N : ℕ} (A : Fin N → Set Ω) :
    prefixComplSet A 0 = Set.univ := by
  simp [prefixComplSet]

private lemma prefixComplSet_eq_iInter {Ω : Type*} {N : ℕ} (A : Fin N → Set Ω) :
    prefixComplSet A N = ⋂ i : Fin N, (A i)ᶜ := by
  ext ω
  simp [prefixComplSet]

private lemma prefixComplSet_succ {Ω : Type*} {N : ℕ} (A : Fin N → Set Ω) {k : ℕ} (hk : k < N) :
    prefixComplSet A (k + 1) = (A ⟨k, hk⟩)ᶜ ∩ prefixComplSet A k := by
  ext ω
  simp only [prefixComplSet, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_inter_iff, Set.mem_compl_iff]
  constructor
  · intro h
    refine ⟨h ⟨k, hk⟩ (Nat.lt_succ_self k), fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩
  · rintro ⟨hk0, hprev⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact hprev j hlt
    · have : j = ⟨k, hk⟩ := Fin.ext heq
      simpa [this] using hk0

private lemma prefixComplSet_subset_compl_mixingPastUnion {Ω : Type*} {N : ℕ}
    (D : Digraph (Fin N)) (A : Fin N → Set Ω) {k : ℕ} (hk : k < N) :
    prefixComplSet A k ⊆ (mixingPastUnion D A ⟨k, hk⟩)ᶜ := by
  intro ω hω hmem
  rw [mem_mixingPastUnion] at hmem
  rcases hmem with ⟨j, hjlt, _, hjmem⟩
  simp only [prefixComplSet, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_compl_iff] at hω
  exact hω j hjlt hjmem

private lemma compl_mixingPastUnion_subset_prefixComplSet_union {Ω : Type*} {N : ℕ}
    (D : Digraph (Fin N)) (A : Fin N → Set Ω) {k : ℕ} (hk : k < N) :
    (mixingPastUnion D A ⟨k, hk⟩)ᶜ ⊆
      prefixComplSet A k ∪ ⋃ j ∈ depPastFinset D ⟨k, hk⟩, A j := by
  classical
  intro ω hV
  by_cases hpre : ω ∈ prefixComplSet A k
  · exact .inl hpre
  · right
    simp only [prefixComplSet, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, not_forall, not_not] at hpre
    rcases hpre with ⟨j, hjlt, hjmem⟩
    have hjlt' : j < ⟨k, hk⟩ := hjlt
    have hadj : D.Adj j ⟨k, hk⟩ := by
      by_contra hnadj
      exact hV (mem_mixingPastUnion.mpr ⟨j, hjlt', hnadj, hjmem⟩)
    rw [Set.mem_iUnion₂]
    refine ⟨j, ?_, hjmem⟩
    simp [depPastFinset, hjlt', hadj]

/-- Identification of the zero-count event for the indicator sum
$X(\omega) = \sum_{i < N} \mathbf{1}_{A_i}(\omega)$ with the simultaneous avoidance intersection
$\bigcap_{i < N} A_i^c$. -/
theorem setOf_sum_indicator_one_eq_zero {Ω : Type*} {N : ℕ} (A : Fin N → Set Ω) :
    {ω | (∑ i : Fin N, (A i).indicator (1 : Ω → ℝ) ω) = 0} = ⋂ i : Fin N, (A i)ᶜ := by
  ext ω
  have hnn : ∀ i : Fin N, 0 ≤ (A i).indicator (1 : Ω → ℝ) ω := fun i ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i]
  refine forall_congr' fun i ↦ ?_
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma measurableSet_prefixComplSet {N : ℕ} {A : Fin N → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) :
    MeasurableSet (prefixComplSet A k) :=
  Finset.measurableSet_biInter _ fun j _ ↦ (hA j).compl

private lemma step_bounds_prefix [IsProbabilityMeasure μ] {N : ℕ} (D : Digraph (Fin N))
    {A : Fin N → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {k : ℕ} (hk : k < N) :
    let i₀ : Fin N := ⟨k, hk⟩
    let Q := fun m ↦ μ.real (prefixComplSet A m)
    let δ₁ := mixingPhi μ D A * μ.real (A i₀) +
      ∑ j ∈ depPastFinset D i₀, μ.real (A j ∩ A i₀)
    let δ₂ := mixingPhi μ D A * μ.real (A i₀) +
      ∑ j ∈ depPastFinset D i₀, μ.real (A j) * μ.real (A i₀)
    (1 - μ.real (A i₀)) * Q k - δ₂ ≤ Q (k + 1) ∧
      Q (k + 1) ≤ (1 - μ.real (A i₀)) * Q k + δ₁ := by
  classical
  intro i₀ Q δ₁ δ₂
  let V : Set Ω := mixingPastUnion D A i₀
  have hV : MeasurableSet V := measurableSet_mixingPastUnion hA i₀
  have hAi : MeasurableSet (A i₀) := hA i₀
  have hEk : MeasurableSet (prefixComplSet A k) := measurableSet_prefixComplSet hA k
  have hQ_succ : Q (k + 1) = Q k - μ.real (A i₀ ∩ prefixComplSet A k) := by
    change μ.real (prefixComplSet A (k + 1)) =
      μ.real (prefixComplSet A k) - μ.real (A i₀ ∩ prefixComplSet A k)
    rw [prefixComplSet_succ A hk]
    have hdiff : (A i₀)ᶜ ∩ prefixComplSet A k =
        prefixComplSet A k \ (A i₀ ∩ prefixComplSet A k) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
    rw [hdiff, measureReal_sdiff Set.inter_subset_right (hAi.inter hEk)]
  have hcov : μ.real (A i₀) * μ.real Vᶜ - μ.real (A i₀ ∩ Vᶜ) =
      μ.real (V ∩ A i₀) - μ.real V * μ.real (A i₀) := by
    have hVc : μ.real Vᶜ = 1 - μ.real V := probReal_compl_eq_one_sub hV
    have hdiff : A i₀ ∩ Vᶜ = A i₀ \ (V ∩ A i₀) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
    have hAVc : μ.real (A i₀ ∩ Vᶜ) = μ.real (A i₀) - μ.real (V ∩ A i₀) := by
      rw [hdiff, measureReal_sdiff Set.inter_subset_right (hV.inter hAi)]
    rw [hVc, hAVc]
    ring
  have hdisc := abs_measureReal_mixingPastUnion_inter_sub_mul_le (μ := μ) (D := D) (A := A) hAi
  change |μ.real (V ∩ A i₀) - μ.real V * μ.real (A i₀)| ≤ mixingPhi μ D A * μ.real (A i₀) at hdisc
  have hdisc_bounds := abs_le.mp hdisc
  have hsub : prefixComplSet A k ⊆ Vᶜ := prefixComplSet_subset_compl_mixingPastUnion D A hk
  have hsup : Vᶜ ⊆ prefixComplSet A k ∪ ⋃ j ∈ depPastFinset D i₀, A j :=
    compl_mixingPastUnion_subset_prefixComplSet_union D A hk
  have hQk_le : Q k ≤ μ.real Vᶜ := measureReal_mono hsub
  have hAV_upper : μ.real (A i₀ ∩ Vᶜ) ≤
      μ.real (A i₀ ∩ prefixComplSet A k) + ∑ j ∈ depPastFinset D i₀, μ.real (A j ∩ A i₀) := by
    have hset : A i₀ ∩ Vᶜ ⊆
        (A i₀ ∩ prefixComplSet A k) ∪ ⋃ j ∈ depPastFinset D i₀, (A j ∩ A i₀) := by
      intro ω ⟨hωA, hωV⟩
      rcases hsup hωV with hE | hW
      · exact .inl ⟨hωA, hE⟩
      · right
        rw [Set.mem_iUnion₂] at hW ⊢
        rcases hW with ⟨j, hj, hωj⟩
        exact ⟨j, hj, hωj, hωA⟩
    have h1 := measureReal_mono (μ := μ) hset
    have h2 := measureReal_union_le (μ := μ) (A i₀ ∩ prefixComplSet A k)
      (⋃ j ∈ depPastFinset D i₀, (A j ∩ A i₀))
    have h3 : μ.real (⋃ j ∈ depPastFinset D i₀, (A j ∩ A i₀)) ≤
        ∑ j ∈ depPastFinset D i₀, μ.real (A j ∩ A i₀) :=
      measureReal_biUnion_finset_le (μ := μ) (depPastFinset D i₀) (fun j ↦ A j ∩ A i₀)
    linarith
  have hAV_lower : μ.real (A i₀ ∩ prefixComplSet A k) ≤ μ.real (A i₀ ∩ Vᶜ) :=
    measureReal_mono (Set.inter_subset_inter_right _ hsub)
  have hVc_le : μ.real Vᶜ ≤ Q k + ∑ j ∈ depPastFinset D i₀, μ.real (A j) := by
    have h1 : μ.real Vᶜ ≤ μ.real (prefixComplSet A k ∪ ⋃ j ∈ depPastFinset D i₀, A j) :=
      measureReal_mono hsup
    have h2 : μ.real (prefixComplSet A k ∪ ⋃ j ∈ depPastFinset D i₀, A j) ≤
        Q k + μ.real (⋃ j ∈ depPastFinset D i₀, A j) :=
      measureReal_union_le _ _
    have h3 : μ.real (⋃ j ∈ depPastFinset D i₀, A j) ≤
        ∑ j ∈ depPastFinset D i₀, μ.real (A j) :=
      measureReal_biUnion_finset_le (μ := μ) (depPastFinset D i₀) A
    linarith
  have hp_nonneg : 0 ≤ μ.real (A i₀) := measureReal_nonneg
  have hQk_mul_le : μ.real (A i₀) * Q k ≤ μ.real (A i₀) * μ.real Vᶜ :=
    mul_le_mul_of_nonneg_left hQk_le hp_nonneg
  have hQk_mul_ge : μ.real (A i₀) * μ.real Vᶜ ≤
      μ.real (A i₀) * Q k + ∑ j ∈ depPastFinset D i₀, μ.real (A j) * μ.real (A i₀) := by
    calc
      μ.real (A i₀) * μ.real Vᶜ
          ≤ μ.real (A i₀) * (Q k + ∑ j ∈ depPastFinset D i₀, μ.real (A j)) :=
        mul_le_mul_of_nonneg_left hVc_le hp_nonneg
      _ = μ.real (A i₀) * Q k + ∑ j ∈ depPastFinset D i₀, μ.real (A j) * μ.real (A i₀) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · rw [hQ_succ]
    linarith [hdisc_bounds.1, hcov, hAV_lower, hQk_mul_ge]
  · rw [hQ_succ]
    linarith [hdisc_bounds.2, hcov, hAV_upper, hQk_mul_le]

private noncomputable def prefixProd {N : ℕ} (μ : Measure Ω) (A : Fin N → Set Ω) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), (1 - μ.real (A j))

private lemma prefixProd_zero {N : ℕ} (μ : Measure Ω) (A : Fin N → Set Ω) :
    prefixProd μ A 0 = 1 := by
  simp [prefixProd]

private lemma prefixProd_eq_prod {N : ℕ} (μ : Measure Ω) (A : Fin N → Set Ω) :
    prefixProd μ A N = ∏ i : Fin N, (1 - μ.real (A i)) := by
  simp [prefixProd]

private lemma prefixProd_succ {N : ℕ} (μ : Measure Ω) (A : Fin N → Set Ω) {k : ℕ}
    (hk : k < N) :
    prefixProd μ A (k + 1) = (1 - μ.real (A ⟨k, hk⟩)) * prefixProd μ A k := by
  classical
  let S := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k)
  let i₀ : Fin N := ⟨k, hk⟩
  have hi₀ : i₀ ∉ S := by simp [S, i₀]
  have hS : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k + 1) = insert i₀ S := by
    ext j
    simp only [S, i₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  rw [prefixProd, hS, Finset.prod_insert hi₀]
  rfl

private noncomputable def prefixErrOne {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
    (mixingPhi μ D A * μ.real (A i) + ∑ j ∈ depPastFinset D i, μ.real (A j ∩ A i))

private noncomputable def prefixErrTwo {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
    (mixingPhi μ D A * μ.real (A i) + ∑ j ∈ depPastFinset D i, μ.real (A j) * μ.real (A i))

private lemma prefixErrOne_nonneg {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) (k : ℕ) :
    0 ≤ prefixErrOne μ D A k := by
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
  · exact mul_nonneg (mixingPhi_nonneg μ D A) measureReal_nonneg
  · exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

private lemma prefixErrTwo_nonneg {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) (k : ℕ) :
    0 ≤ prefixErrTwo μ D A k := by
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
  · exact mul_nonneg (mixingPhi_nonneg μ D A) measureReal_nonneg
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg

private lemma prefixErrOne_succ {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) {k : ℕ} (hk : k < N) :
    prefixErrOne μ D A (k + 1) = prefixErrOne μ D A k +
      (mixingPhi μ D A * μ.real (A ⟨k, hk⟩) +
        ∑ j ∈ depPastFinset D ⟨k, hk⟩, μ.real (A j ∩ A ⟨k, hk⟩)) := by
  classical
  let S := Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k)
  let i₀ : Fin N := ⟨k, hk⟩
  have hi₀ : i₀ ∉ S := by simp [S, i₀]
  have hS : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k + 1) = insert i₀ S := by
    ext j
    simp only [S, i₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  rw [prefixErrOne, hS, Finset.sum_insert hi₀, add_comm]
  rfl

private lemma prefixErrTwo_succ {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) {k : ℕ} (hk : k < N) :
    prefixErrTwo μ D A (k + 1) = prefixErrTwo μ D A k +
      (mixingPhi μ D A * μ.real (A ⟨k, hk⟩) +
        ∑ j ∈ depPastFinset D ⟨k, hk⟩, μ.real (A j) * μ.real (A ⟨k, hk⟩)) := by
  classical
  let S := Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k)
  let i₀ : Fin N := ⟨k, hk⟩
  have hi₀ : i₀ ∉ S := by simp [S, i₀]
  have hS : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k + 1) = insert i₀ S := by
    ext j
    simp only [S, i₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  rw [prefixErrTwo, hS, Finset.sum_insert hi₀, add_comm]
  rfl

private lemma prefixErrOne_eq {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) :
    prefixErrOne μ D A N = mixingPsiOne μ D A + mixingPhi μ D A * ∑ i : Fin N, μ.real (A i) := by
  classical
  have hfilt : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < N) = Finset.univ := by
    ext i; simp
  rw [prefixErrOne, hfilt, Finset.sum_add_distrib, ← Finset.mul_sum, add_comm]
  congr 1
  rw [mixingPsiOne_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [depPastFinset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

private lemma prefixErrTwo_eq {N : ℕ} (μ : Measure Ω) (D : Digraph (Fin N))
    (A : Fin N → Set Ω) :
    prefixErrTwo μ D A N = mixingPsiTwo μ D A + mixingPhi μ D A * ∑ i : Fin N, μ.real (A i) := by
  classical
  have hfilt : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < N) = Finset.univ := by
    ext i; simp
  rw [prefixErrTwo, hfilt, Finset.sum_add_distrib, ← Finset.mul_sum, add_comm]
  congr 1
  rw [mixingPsiTwo_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [depPastFinset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

private lemma prefix_sandwich [IsProbabilityMeasure μ] {N : ℕ} (D : Digraph (Fin N))
    {A : Fin N → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    ∀ k : ℕ, k ≤ N →
      prefixProd μ A k - prefixErrTwo μ D A k ≤ μ.real (prefixComplSet A k) ∧
        μ.real (prefixComplSet A k) ≤ prefixProd μ A k + prefixErrOne μ D A k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [prefixComplSet_zero, prefixProd_zero, prefixErrOne, prefixErrTwo]
  | succ k ih =>
    intro hkN
    have hk : k < N := Nat.lt_of_succ_le hkN
    obtain ⟨ih_low, ih_up⟩ := ih hk.le
    let i₀ : Fin N := ⟨k, hk⟩
    have hstep := step_bounds_prefix (μ := μ) D hA hk
    have hp0 : 0 ≤ μ.real (A i₀) := measureReal_nonneg
    have hp1 : μ.real (A i₀) ≤ 1 :=
      (measureReal_mono (Set.subset_univ (A i₀))).trans_eq probReal_univ
    have h1p0 : 0 ≤ 1 - μ.real (A i₀) := sub_nonneg.mpr hp1
    have h1p1 : 1 - μ.real (A i₀) ≤ 1 := sub_le_self 1 hp0
    have herr1_nn : 0 ≤ prefixErrOne μ D A k := prefixErrOne_nonneg μ D A k
    have herr2_nn : 0 ≤ prefixErrTwo μ D A k := prefixErrTwo_nonneg μ D A k
    constructor
    · calc
        prefixProd μ A (k + 1) - prefixErrTwo μ D A (k + 1)
            = (1 - μ.real (A i₀)) * prefixProd μ A k -
                (prefixErrTwo μ D A k + (mixingPhi μ D A * μ.real (A i₀) +
                  ∑ j ∈ depPastFinset D i₀, μ.real (A j) * μ.real (A i₀))) := by
              rw [prefixProd_succ μ A hk, prefixErrTwo_succ μ D A hk]
        _ ≤ (1 - μ.real (A i₀)) * prefixProd μ A k -
              ((1 - μ.real (A i₀)) * prefixErrTwo μ D A k + (mixingPhi μ D A * μ.real (A i₀) +
                ∑ j ∈ depPastFinset D i₀, μ.real (A j) * μ.real (A i₀))) := by
              linarith [mul_le_of_le_one_left herr2_nn h1p1]
        _ = (1 - μ.real (A i₀)) * (prefixProd μ A k - prefixErrTwo μ D A k) -
              (mixingPhi μ D A * μ.real (A i₀) +
                ∑ j ∈ depPastFinset D i₀, μ.real (A j) * μ.real (A i₀)) := by ring
        _ ≤ (1 - μ.real (A i₀)) * μ.real (prefixComplSet A k) -
              (mixingPhi μ D A * μ.real (A i₀) +
                ∑ j ∈ depPastFinset D i₀, μ.real (A j) * μ.real (A i₀)) := by
              linarith [mul_le_mul_of_nonneg_left ih_low h1p0]
        _ ≤ μ.real (prefixComplSet A (k + 1)) := hstep.1
    · calc
        μ.real (prefixComplSet A (k + 1))
            ≤ (1 - μ.real (A i₀)) * μ.real (prefixComplSet A k) +
                (mixingPhi μ D A * μ.real (A i₀) +
                  ∑ j ∈ depPastFinset D i₀, μ.real (A j ∩ A i₀)) := hstep.2
        _ ≤ (1 - μ.real (A i₀)) * (prefixProd μ A k + prefixErrOne μ D A k) +
              (mixingPhi μ D A * μ.real (A i₀) +
                ∑ j ∈ depPastFinset D i₀, μ.real (A j ∩ A i₀)) := by
              linarith [mul_le_mul_of_nonneg_left ih_up h1p0]
        _ = (1 - μ.real (A i₀)) * prefixProd μ A k + (1 - μ.real (A i₀)) * prefixErrOne μ D A k +
              (mixingPhi μ D A * μ.real (A i₀) +
                ∑ j ∈ depPastFinset D i₀, μ.real (A j ∩ A i₀)) := by ring
        _ ≤ (1 - μ.real (A i₀)) * prefixProd μ A k + prefixErrOne μ D A k +
              (mixingPhi μ D A * μ.real (A i₀) +
                ∑ j ∈ depPastFinset D i₀, μ.real (A j ∩ A i₀)) := by
              linarith [mul_le_of_le_one_left herr1_nn h1p1]
        _ = prefixProd μ A (k + 1) + prefixErrOne μ D A (k + 1) := by
              rw [prefixProd_succ μ A hk, prefixErrOne_succ μ D A hk]; ring

/-- Non-asymptotic $\varphi$-mixing lower bound on the simultaneous avoidance probability:
$\prod_{i < N} (1 - \mu.\mathrm{real}(A_i)) - \psi_2 - \varphi \sum_{i < N} \mu.\mathrm{real}(A_i)
\le \mu.\mathrm{real}(\bigcap_{i < N} A_i^c)$. -/
theorem prod_one_sub_sub_le_measureReal_iInter_compl [IsProbabilityMeasure μ] {N : ℕ}
    {D : Digraph (Fin N)} {A : Fin N → Set Ω} (hA : ∀ i : Fin N, MeasurableSet (A i)) :
    (∏ i : Fin N, (1 - μ.real (A i))) - mixingPsiTwo μ D A -
        mixingPhi μ D A * ∑ i : Fin N, μ.real (A i) ≤
      μ.real (⋂ i : Fin N, (A i)ᶜ) := by
  have h := (prefix_sandwich (μ := μ) D hA N le_rfl).1
  rw [prefixComplSet_eq_iInter, prefixProd_eq_prod, prefixErrTwo_eq] at h
  linarith

/-- Non-asymptotic $\varphi$-mixing upper bound on the simultaneous avoidance probability:
$\mu.\mathrm{real}(\bigcap_{i < N} A_i^c) \le
\prod_{i < N} (1 - \mu.\mathrm{real}(A_i)) + \psi_1 +
\varphi \sum_{i < N} \mu.\mathrm{real}(A_i)$. -/
theorem measureReal_iInter_compl_le_prod_one_sub_add [IsProbabilityMeasure μ] {N : ℕ}
    {D : Digraph (Fin N)} {A : Fin N → Set Ω} (hA : ∀ i : Fin N, MeasurableSet (A i)) :
    μ.real (⋂ i : Fin N, (A i)ᶜ) ≤
      (∏ i : Fin N, (1 - μ.real (A i))) + mixingPsiOne μ D A +
        mixingPhi μ D A * ∑ i : Fin N, μ.real (A i) := by
  have h := (prefix_sandwich (μ := μ) D hA N le_rfl).2
  rw [prefixComplSet_eq_iInter, prefixProd_eq_prod, prefixErrOne_eq] at h
  linarith

/-- Two-sided non-asymptotic $\varphi$-mixing bound on the simultaneous avoidance probability:
$|\mu.\mathrm{real}(\bigcap_{i < N} A_i^c) - \prod_{i < N} (1 - \mu.\mathrm{real}(A_i))| \le
\max(\psi_1, \psi_2) + \varphi \sum_{i < N} \mu.\mathrm{real}(A_i)$. -/
theorem abs_measureReal_iInter_compl_sub_prod_le [IsProbabilityMeasure μ] {N : ℕ}
    {D : Digraph (Fin N)} {A : Fin N → Set Ω} (hA : ∀ i : Fin N, MeasurableSet (A i)) :
    |μ.real (⋂ i : Fin N, (A i)ᶜ) - ∏ i : Fin N, (1 - μ.real (A i))| ≤
      max (mixingPsiOne μ D A) (mixingPsiTwo μ D A) +
        mixingPhi μ D A * ∑ i : Fin N, μ.real (A i) := by
  have hlow := prod_one_sub_sub_le_measureReal_iInter_compl (μ := μ) (D := D) hA
  have hup := measureReal_iInter_compl_le_prod_one_sub_add (μ := μ) (D := D) hA
  rw [abs_le]
  constructor
  · linarith [le_max_right (mixingPsiOne μ D A) (mixingPsiTwo μ D A)]
  · linarith [le_max_left (mixingPsiOne μ D A) (mixingPsiTwo μ D A)]

/-- Two-sided non-asymptotic $\varphi$-mixing bound for the zero-count probability
$\mu.\mathrm{real}(\{X = 0\})$ of the counting sum $X = \sum_{i < N} \mathbf{1}_{A_i}$. -/
theorem abs_measureReal_indicatorSum_eq_zero_sub_prod_le [IsProbabilityMeasure μ] {N : ℕ}
    {D : Digraph (Fin N)} {A : Fin N → Set Ω} (hA : ∀ i : Fin N, MeasurableSet (A i)) :
    |μ.real {ω | (∑ i : Fin N, (A i).indicator (1 : Ω → ℝ) ω) = 0} -
        ∏ i : Fin N, (1 - μ.real (A i))| ≤
      max (mixingPsiOne μ D A) (mixingPsiTwo μ D A) +
        mixingPhi μ D A * ∑ i : Fin N, μ.real (A i) := by
  rw [setOf_sum_indicator_one_eq_zero]
  exact abs_measureReal_iInter_compl_sub_prod_le hA

end Nonasymptotic

/-! ### 3. Exponential product limit and asymptotic $\varphi$-mixing convergence -/

section Asymptotic

private lemma neg_sub_two_mul_sq_le_log_one_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hinv_pos : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
  have hlog : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
  have hid : (1 - x)⁻¹ - 1 = x + x ^ 2 / (1 - x) := by
    field_simp [hpos.ne']
    ring
  have hdiv : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    calc
      x ^ 2 / (1 - x) ≤ x ^ 2 / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) hhalf
      _ = 2 * x ^ 2 := by ring
  rw [← neg_neg (Real.log (1 - x)), ← Real.log_inv]
  linarith

/-- Exponential product limit: if $0 \le p_{n,i} \le 1$,
$\sum_{i < N_n} p_{n,i} \to \lambda$, and eventually $\forall i,\, p_{n,i} \le \delta_n$ with
$\delta_n \to 0$, then $\prod_{i < N_n} (1 - p_{n,i}) \to e^{-\lambda}$. -/
theorem tendsto_prod_one_sub_exp {α : Type*} {l : Filter α} {N : α → ℕ}
    {p : ∀ n, Fin (N n) → ℝ} {δ : α → ℝ} {lam : ℝ}
    (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    (hsum : Tendsto (fun n ↦ ∑ i : Fin (N n), p n i) l (𝓝 lam))
    (hle : ∀ᶠ n in l, ∀ i, p n i ≤ δ n) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun n ↦ ∏ i : Fin (N n), (1 - p n i)) l (𝓝 (Real.exp (-lam))) := by
  let ε : α → ℝ := fun n ↦ max (δ n) 0
  have hε_tendsto : Tendsto ε l (𝓝 0) := by
    simpa [ε] using hδ.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hlow_tendsto :
      Tendsto (fun n ↦ Real.exp (-(1 + 2 * ε n) * ∑ i : Fin (N n), p n i)) l
        (𝓝 (Real.exp (-lam))) := by
    have harg : Tendsto (fun n ↦ -(1 + 2 * ε n) * ∑ i : Fin (N n), p n i) l (𝓝 (-lam)) := by
      have hcoef : Tendsto (fun n ↦ -(1 + 2 * ε n)) l (𝓝 (-1 : ℝ)) := by
        have h1 : Tendsto (fun n ↦ 1 + 2 * ε n) l (𝓝 (1 + 2 * (0 : ℝ))) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul hε_tendsto)
        simpa using h1.neg
      simpa using hcoef.mul hsum
    exact Real.continuous_exp.continuousAt.tendsto.comp harg
  have hup_tendsto :
      Tendsto (fun n ↦ Real.exp (-∑ i : Fin (N n), p n i)) l (𝓝 (Real.exp (-lam))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hsum.neg
  have hδ_half : ∀ᶠ n in l, δ n ≤ 1 / 2 :=
    hδ.eventually (eventually_le_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto hup_tendsto ?_ ?_
  · filter_upwards [hle, hδ_half] with n hle_n hδ_n
    have hε_half : ε n ≤ 1 / 2 := max_le hδ_n (by norm_num)
    have hexp_eq : Real.exp (-(1 + 2 * ε n) * ∑ i : Fin (N n), p n i) =
        ∏ i : Fin (N n), Real.exp (-(p n i) - 2 * ε n * p n i) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hexp_eq]
    refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
    have hi0 : 0 ≤ p n i := hp0 n i
    have hi_le : p n i ≤ ε n := (hle_n i).trans (le_max_left _ _)
    have hi_half : p n i ≤ 1 / 2 := hi_le.trans hε_half
    have h1sub_pos : 0 < 1 - p n i := by linarith
    have hsq_le : p n i ^ 2 ≤ ε n * p n i := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hi_le hi0
    calc
      Real.exp (-(p n i) - 2 * ε n * p n i)
          ≤ Real.exp (-(p n i) - 2 * p n i ^ 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (Real.log (1 - p n i)) :=
          Real.exp_le_exp.mpr (neg_sub_two_mul_sq_le_log_one_sub hi0 hi_half)
      _ = 1 - p n i := Real.exp_log h1sub_pos
  · refine Eventually.of_forall fun n ↦ ?_
    calc
      ∏ i : Fin (N n), (1 - p n i)
          ≤ ∏ i : Fin (N n), Real.exp (-(p n i)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hp1 n i)) fun i _ ↦
          Real.one_sub_le_exp_neg (p n i)
      _ = Real.exp (-∑ i : Fin (N n), p n i) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- Asymptotic $\varphi$-mixing product comparison: if $\psi_1 \to 0$, $\psi_2 \to 0$,
$\varphi \to 0$, and $\sum_{i < N_n} \mu_n.\mathrm{real}(A_{n,i})$ is eventually bounded above,
then
$\mu_n.\mathrm{real}(\bigcap_{i < N_n} A_{n,i}^c) -
\prod_{i < N_n} (1 - \mu_n.\mathrm{real}(A_{n,i})) \to 0$. -/
theorem tendsto_measureReal_iInter_compl_sub_prod_of_phiMixing {α : Type*} {l : Filter α}
    {Ω : α → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {N : α → ℕ} {D : ∀ n, Digraph (Fin (N n))}
    {A : ∀ n, Fin (N n) → Set (Ω n)} (hA : ∀ n i, MeasurableSet (A n i))
    (hψ₁ : Tendsto (fun n ↦ mixingPsiOne (μ n) (D n) (A n)) l (𝓝 0))
    (hψ₂ : Tendsto (fun n ↦ mixingPsiTwo (μ n) (D n) (A n)) l (𝓝 0))
    (hφ : Tendsto (fun n ↦ mixingPhi (μ n) (D n) (A n)) l (𝓝 0))
    (hbdd : ∃ C : ℝ, ∀ᶠ n in l, (∑ i : Fin (N n), (μ n).real (A n i)) ≤ C) :
    Tendsto (fun n ↦ (μ n).real (⋂ i : Fin (N n), (A n i)ᶜ) -
        ∏ i : Fin (N n), (1 - (μ n).real (A n i))) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hbound :
      Tendsto (fun n ↦ max (mixingPsiOne (μ n) (D n) (A n)) (mixingPsiTwo (μ n) (D n) (A n)) +
          mixingPhi (μ n) (D n) (A n) * C) l (𝓝 0) := by
    simpa using (hψ₁.max hψ₂).add (hφ.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [hC] with n hCn
  refine (abs_measureReal_iInter_compl_sub_prod_le (μ := μ n) (D := D n) (hA n)).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left hCn (mixingPhi_nonneg _ _ _)) _

/-- Asymptotic $\varphi$-mixing Poisson zero-count limit: if $\psi_1 \to 0$, $\psi_2 \to 0$,
$\varphi \to 0$, $\sum_{i < N_n} \mu_n.\mathrm{real}(A_{n,i}) \to \lambda$, and eventually
$\forall i,\, \mu_n.\mathrm{real}(A_{n,i}) \le \delta_n$ with $\delta_n \to 0$, then
$\mu_n.\mathrm{real}(\bigcap_{i < N_n} A_{n,i}^c) \to e^{-\lambda}$. -/
theorem tendsto_measureReal_iInter_compl_of_phiMixing {α : Type*} {l : Filter α}
    {Ω : α → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {N : α → ℕ} {D : ∀ n, Digraph (Fin (N n))}
    {A : ∀ n, Fin (N n) → Set (Ω n)} {δ : α → ℝ} {lam : ℝ}
    (hA : ∀ n i, MeasurableSet (A n i))
    (hψ₁ : Tendsto (fun n ↦ mixingPsiOne (μ n) (D n) (A n)) l (𝓝 0))
    (hψ₂ : Tendsto (fun n ↦ mixingPsiTwo (μ n) (D n) (A n)) l (𝓝 0))
    (hφ : Tendsto (fun n ↦ mixingPhi (μ n) (D n) (A n)) l (𝓝 0))
    (hsum : Tendsto (fun n ↦ ∑ i : Fin (N n), (μ n).real (A n i)) l (𝓝 lam))
    (hle : ∀ᶠ n in l, ∀ i : Fin (N n), (μ n).real (A n i) ≤ δ n)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real (⋂ i : Fin (N n), (A n i)ᶜ)) l (𝓝 (Real.exp (-lam))) := by
  have hbdd : ∃ C : ℝ, ∀ᶠ n in l, (∑ i : Fin (N n), (μ n).real (A n i)) ≤ C :=
    ⟨lam + 1, hsum.eventually (eventually_le_nhds (by linarith))⟩
  have hdiff := tendsto_measureReal_iInter_compl_sub_prod_of_phiMixing hA hψ₁ hψ₂ hφ hbdd
  have hprod := tendsto_prod_one_sub_exp (p := fun n i ↦ (μ n).real (A n i))
    (fun _ _ ↦ measureReal_nonneg)
    (fun n i ↦ (measureReal_mono (Set.subset_univ (A n i))).trans_eq probReal_univ) hsum hle hδ
  simpa using hdiff.add hprod

/-- Indicator-sum formulation of
`PaperLib.ProbabilityTheory.tendsto_measureReal_iInter_compl_of_phiMixing`:
$\mu_n.\mathrm{real}(\{\omega \mid \sum_{i < N_n} \mathbf{1}_{A_{n,i}}(\omega) = 0\}) \to
e^{-\lambda}$. -/
theorem tendsto_measureReal_indicatorSum_eq_zero_of_phiMixing {α : Type*} {l : Filter α}
    {Ω : α → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {N : α → ℕ} {D : ∀ n, Digraph (Fin (N n))}
    {A : ∀ n, Fin (N n) → Set (Ω n)} {δ : α → ℝ} {lam : ℝ}
    (hA : ∀ n i, MeasurableSet (A n i))
    (hψ₁ : Tendsto (fun n ↦ mixingPsiOne (μ n) (D n) (A n)) l (𝓝 0))
    (hψ₂ : Tendsto (fun n ↦ mixingPsiTwo (μ n) (D n) (A n)) l (𝓝 0))
    (hφ : Tendsto (fun n ↦ mixingPhi (μ n) (D n) (A n)) l (𝓝 0))
    (hsum : Tendsto (fun n ↦ ∑ i : Fin (N n), (μ n).real (A n i)) l (𝓝 lam))
    (hle : ∀ᶠ n in l, ∀ i : Fin (N n), (μ n).real (A n i) ≤ δ n)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto
      (fun n ↦ (μ n).real {ω | (∑ i : Fin (N n), (A n i).indicator (1 : Ω n → ℝ) ω) = 0})
      l (𝓝 (Real.exp (-lam))) := by
  simpa only [setOf_sum_indicator_one_eq_zero] using
    tendsto_measureReal_iInter_compl_of_phiMixing hA hψ₁ hψ₂ hφ hsum hle hδ

end Asymptotic

/-! ### 4. Concrete witnesses on `Fin 2 → Bool` -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by
    simp only [fairBoolMeasure, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = 1 / 2 := by
  cases b <;> simp [fairBoolMeasure]

private noncomputable def fairProdFinTwo : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦ fairBoolMeasure

private instance : IsProbabilityMeasure fairProdFinTwo := by
  rw [fairProdFinTwo]
  infer_instance

private lemma measurableSet_fin_two_bool (S : Set (Fin 2 → Bool)) : MeasurableSet S := by
  classical
  have hsing (ω : Fin 2 → Bool) : MeasurableSet ({ω} : Set (Fin 2 → Bool)) := by
    rw [show ({ω} : Set (Fin 2 → Bool)) = ⋂ i : Fin 2, (fun x : Fin 2 → Bool ↦ x i) ⁻¹' {ω i} by
      ext x; simp [funext_iff]]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_singleton (ω i)).preimage (measurable_pi_apply i)
  rw [show S = ⋃ ω ∈ Finset.univ.filter (· ∈ S), ({ω} : Set (Fin 2 → Bool)) by ext; simp]
  exact Finset.measurableSet_biUnion _ fun ω _ ↦ hsing ω

private lemma sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ ω : Fin 2 → Bool, f ω =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun ω ↦ (ω 0, ω 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun ω ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by simp }
  rw [Fintype.sum_equiv e _ (fun p ↦ f ![p.1, p.2]) (fun ω ↦ congrArg f (e.left_inv ω).symm),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

private lemma fairProdFinTwo_real_apply (S : Set (Fin 2 → Bool)) :
    fairProdFinTwo.real S =
      S.indicator (fun _ ↦ (1 / 4 : ℝ)) ![true, true] +
        S.indicator (fun _ ↦ (1 / 4 : ℝ)) ![true, false] +
        S.indicator (fun _ ↦ (1 / 4 : ℝ)) ![false, true] +
        S.indicator (fun _ ↦ (1 / 4 : ℝ)) ![false, false] := by
  classical
  have hdisj : (Finset.univ.filter (· ∈ S) : Set (Fin 2 → Bool)).PairwiseDisjoint
      fun ω ↦ ({ω} : Set (Fin 2 → Bool)) :=
    fun ω _ ω' _ hne ↦ Set.disjoint_singleton.mpr hne
  have hS : S = ⋃ ω ∈ Finset.univ.filter (· ∈ S), ({ω} : Set (Fin 2 → Bool)) := by
    ext ω; simp
  have hsing (ω : Fin 2 → Bool) : fairProdFinTwo.real {ω} = 1 / 4 := by
    rw [measureReal_def, fairProdFinTwo, Measure.pi_singleton]
    simp [fairBoolMeasure_singleton]
    norm_num
  nth_rw 1 [hS]
  rw [measureReal_biUnion_finset hdisj (fun ω _ ↦ measurableSet_fin_two_bool {ω})]
  simp_rw [hsing, Finset.sum_filter]
  rw [sum_fin_two_bool]
  simp only [Set.indicator_apply]

private lemma cond_fairProdFinTwo_real (S T : Set (Fin 2 → Bool)) :
    (fairProdFinTwo[|T]).real S =
      fairProdFinTwo.real (T ∩ S) / fairProdFinTwo.real T := by
  have hT : MeasurableSet T := measurableSet_fin_two_bool T
  rw [measureReal_def, cond_apply hT, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private lemma mixingPhi_arc_zero_one_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Fin 2 → Set Ω) :
    mixingPhi μ ⟨fun i j ↦ i = 0 ∧ j = 1⟩ A = 0 := by
  let D₁ : Digraph (Fin 2) := ⟨fun i j ↦ i = 0 ∧ j = 1⟩
  apply le_antisymm _ (mixingPhi_nonneg _ _ _)
  rw [mixingPhi_le_iff le_rfl, Fin.forall_fin_two]
  refine ⟨by simp, ?_⟩
  have hV1 : mixingPastUnion D₁ A 1 = ∅ := by
    ext ω
    simp only [mem_mixingPastUnion, D₁, not_and, Set.mem_empty_iff_false, iff_false, not_exists]
    intro j hj hnot _
    rw [Fin.lt_one_iff] at hj
    exact hnot hj trivial
  rw [mixingDiscrepancy_def, hV1]
  simp

/-- Independent coordinate witness on `Fin 2 → Bool` under `Measure.pi`:
for `A i = {ω | ω i = true}` and `D = ⊥`, all three error parameters `ψ₁`, `ψ₂`, `φ` vanish and
`μ.real (⋂ i, (A i)ᶜ) = ∏ i, (1 - μ.real (A i)) = 1 / 4`. -/
private theorem witness_phiMixing_indep_fin_two :
    let μ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦
      (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
    let A : Fin 2 → Set (Fin 2 → Bool) := fun i ↦ {ω | ω i = true}
    IsProbabilityMeasure μ ∧
      (∀ i : Fin 2, MeasurableSet (A i)) ∧
      (∀ i : Fin 2, μ.real (A i) = 1 / 2) ∧
      mixingPsiOne μ (⊥ : Digraph (Fin 2)) A = 0 ∧
      mixingPsiTwo μ (⊥ : Digraph (Fin 2)) A = 0 ∧
      mixingPhi μ (⊥ : Digraph (Fin 2)) A = 0 ∧
      μ.real (⋂ i : Fin 2, (A i)ᶜ) = ∏ i : Fin 2, (1 - μ.real (A i)) ∧
      μ.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 4 := by
  dsimp only
  let A : Fin 2 → Set (Fin 2 → Bool) := fun i ↦ {ω | ω i = true}
  change IsProbabilityMeasure fairProdFinTwo ∧
    (∀ i : Fin 2, MeasurableSet (A i)) ∧
    (∀ i : Fin 2, fairProdFinTwo.real (A i) = 1 / 2) ∧
    mixingPsiOne fairProdFinTwo (⊥ : Digraph (Fin 2)) A = 0 ∧
    mixingPsiTwo fairProdFinTwo (⊥ : Digraph (Fin 2)) A = 0 ∧
    mixingPhi fairProdFinTwo (⊥ : Digraph (Fin 2)) A = 0 ∧
    fairProdFinTwo.real (⋂ i : Fin 2, (A i)ᶜ) = ∏ i : Fin 2, (1 - fairProdFinTwo.real (A i)) ∧
    fairProdFinTwo.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 4
  have hA_meas : ∀ i : Fin 2, MeasurableSet (A i) := fun i ↦ measurableSet_fin_two_bool (A i)
  have hA_val : ∀ i : Fin 2, fairProdFinTwo.real (A i) = 1 / 2 := by
    rw [Fin.forall_fin_two]
    constructor <;> · rw [fairProdFinTwo_real_apply]; simp [A, Set.indicator_apply]; norm_num
  have hInter : fairProdFinTwo.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 4 := by
    rw [fairProdFinTwo_real_apply]
    simp [A]
  have hPhi : mixingPhi fairProdFinTwo (⊥ : Digraph (Fin 2)) A = 0 := by
    apply le_antisymm _ (mixingPhi_nonneg _ _ _)
    rw [mixingPhi_le_iff le_rfl, Fin.forall_fin_two]
    refine ⟨by simp, ?_⟩
    have hne : fairProdFinTwo.real (A 1) ≠ 0 := by rw [hA_val 1]; norm_num
    rw [mixingDiscrepancy_of_measureReal_ne_zero hne, mixingPastUnion_bot]
    have hV : (⋃ (j : Fin 2) (_ : j < 1), A j) = A 0 := by
      ext ω; simp [Fin.lt_one_iff]
    rw [hV, cond_fairProdFinTwo_real, hA_val 0, hA_val 1]
    have h10 : fairProdFinTwo.real (A 1 ∩ A 0) = 1 / 4 := by
      rw [fairProdFinTwo_real_apply]; simp [A]
    rw [h10]
    norm_num
  refine ⟨inferInstance, hA_meas, hA_val, mixingPsiOne_bot _ _, mixingPsiTwo_bot _ _, hPhi,
    ?_, hInter⟩
  rw [hInter, Fin.prod_univ_two, hA_val 0, hA_val 1]
  norm_num

/-- Negative-dependency witness on `Fin 2 → Bool` under `Measure.pi`:
taking $A_0 = \{\omega_0 = \mathrm{true}\}$ and
$A_1 = \{\omega_0 = \mathrm{false} \land \omega_1 = \mathrm{true}\}$ yields strict separation
$\mu.\mathrm{real}(A_0^c \cap A_1^c) = 1/4 < 3/8 = \prod (1 - \mu.\mathrm{real}(A_i))$, positive
discrepancy $\varphi = 1/2$ under `D = ⊥`, and exact equality in the non-asymptotic lower bound with
$\varphi = 0$, $\psi_1 = 0$, $\psi_2 = 1/8$ under the arc $0 \to 1$. -/
private theorem witness_phiMixing_dep_fin_two :
    let μ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦
      (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
    let A : Fin 2 → Set (Fin 2 → Bool) :=
      fun i ↦ if i = 0 then {ω | ω 0 = true} else {ω | ω 0 = false ∧ ω 1 = true}
    let D₁ : Digraph (Fin 2) := ⟨fun i j ↦ i = 0 ∧ j = 1⟩
    μ.real (A 0) = 1 / 2 ∧
      μ.real (A 1) = 1 / 4 ∧
      μ.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 4 ∧
      (∏ i : Fin 2, (1 - μ.real (A i))) = 3 / 8 ∧
      mixingPhi μ (⊥ : Digraph (Fin 2)) A = 1 / 2 ∧
      mixingPhi μ D₁ A = 0 ∧
      mixingPsiOne μ D₁ A = 0 ∧
      mixingPsiTwo μ D₁ A = 1 / 8 ∧
      (∏ i : Fin 2, (1 - μ.real (A i))) - mixingPsiTwo μ D₁ A -
          mixingPhi μ D₁ A * ∑ i : Fin 2, μ.real (A i) =
        μ.real (⋂ i : Fin 2, (A i)ᶜ) := by
  dsimp only
  let A : Fin 2 → Set (Fin 2 → Bool) :=
    fun i ↦ if i = 0 then {ω | ω 0 = true} else {ω | ω 0 = false ∧ ω 1 = true}
  let D₁ : Digraph (Fin 2) := ⟨fun i j ↦ i = 0 ∧ j = 1⟩
  change fairProdFinTwo.real (A 0) = 1 / 2 ∧
    fairProdFinTwo.real (A 1) = 1 / 4 ∧
    fairProdFinTwo.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 4 ∧
    (∏ i : Fin 2, (1 - fairProdFinTwo.real (A i))) = 3 / 8 ∧
    mixingPhi fairProdFinTwo (⊥ : Digraph (Fin 2)) A = 1 / 2 ∧
    mixingPhi fairProdFinTwo D₁ A = 0 ∧
    mixingPsiOne fairProdFinTwo D₁ A = 0 ∧
    mixingPsiTwo fairProdFinTwo D₁ A = 1 / 8 ∧
    (∏ i : Fin 2, (1 - fairProdFinTwo.real (A i))) - mixingPsiTwo fairProdFinTwo D₁ A -
        mixingPhi fairProdFinTwo D₁ A * ∑ i : Fin 2, fairProdFinTwo.real (A i) =
      fairProdFinTwo.real (⋂ i : Fin 2, (A i)ᶜ)
  have hA0 : fairProdFinTwo.real (A 0) = 1 / 2 := by
    rw [fairProdFinTwo_real_apply]; simp [A, Set.indicator_apply]; norm_num
  have hA1 : fairProdFinTwo.real (A 1) = 1 / 4 := by
    rw [fairProdFinTwo_real_apply]; simp [A]
  have hInter : fairProdFinTwo.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 4 := by
    rw [fairProdFinTwo_real_apply]; simp [A]
  have hProd : (∏ i : Fin 2, (1 - fairProdFinTwo.real (A i))) = 3 / 8 := by
    rw [Fin.prod_univ_two, hA0, hA1]; norm_num
  have hPhi_bot : mixingPhi fairProdFinTwo (⊥ : Digraph (Fin 2)) A = 1 / 2 := by
    have hV : mixingPastUnion (⊥ : Digraph (Fin 2)) A 1 = A 0 := by
      ext ω; simp [mixingPastUnion_bot, Fin.lt_one_iff]
    have hne : fairProdFinTwo.real (A 1) ≠ 0 := by rw [hA1]; norm_num
    have hdisj : A 1 ∩ A 0 = ∅ := by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h0⟩
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at h1
      simp only [Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq] at h0
      exact Bool.noConfusion (h1.1.symm.trans h0)
    have hd1 : mixingDiscrepancy fairProdFinTwo (⊥ : Digraph (Fin 2)) A 1 = 1 / 2 := by
      rw [mixingDiscrepancy_of_measureReal_ne_zero hne, hV, cond_fairProdFinTwo_real, hdisj,
        measureReal_empty, zero_div, hA0]
      norm_num
    refine le_antisymm ?_ (hd1 ▸ mixingDiscrepancy_le_mixingPhi _ _ _ 1)
    rw [mixingPhi_le_iff (by norm_num), Fin.forall_fin_two]
    exact ⟨by simp, hd1.le⟩
  have hPhi_D1 : mixingPhi fairProdFinTwo D₁ A = 0 :=
    mixingPhi_arc_zero_one_eq_zero fairProdFinTwo A
  have hPsi1_D1 : mixingPsiOne fairProdFinTwo D₁ A = 0 := by
    let _ : DecidableRel D₁.Adj := fun i j ↦ inferInstanceAs (Decidable (i = 0 ∧ j = 1))
    rw [mixingPsiOne_eq_sum]
    have h01 : A 0 ∩ A 1 = ∅ := by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h0, h1⟩
      simp only [Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq] at h0
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at h1
      exact Bool.noConfusion (h0.symm.trans h1.1)
    simp [Fin.sum_univ_two, D₁, h01]
  have hPsi2_D1 : mixingPsiTwo fairProdFinTwo D₁ A = 1 / 8 := by
    let _ : DecidableRel D₁.Adj := fun i j ↦ inferInstanceAs (Decidable (i = 0 ∧ j = 1))
    rw [mixingPsiTwo_eq_sum]
    simp [Fin.sum_univ_two, D₁, hA0, hA1]
    norm_num
  refine ⟨hA0, hA1, hInter, hProd, hPhi_bot, hPhi_D1, hPsi1_D1, hPsi2_D1, ?_⟩
  rw [hProd, hPsi2_D1, hPhi_D1, zero_mul, sub_zero, hInter]
  norm_num

/-- Positive-dependency witness on `Fin 2 → Bool` under `Measure.pi`:
taking $A_0 = \{\omega_0 = \mathrm{true}\}$ and
$A_1 = \{\omega_0 = \mathrm{true} \land \omega_1 = \mathrm{true}\}$ yields strict upper separation
$\mu.\mathrm{real}(A_0^c \cap A_1^c) = 1/2 > 3/8 = \prod (1 - \mu.\mathrm{real}(A_i))$, positive
discrepancy $\varphi = 1/2$ under `D = ⊥`, and $\psi_1 = 1/4 > 0$, $\psi_2 = 1/8 > 0$,
$\varphi = 0$ under the arc $0 \to 1$. -/
private theorem witness_phiMixing_pos_dep_fin_two :
    let μ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦
      (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
    let A : Fin 2 → Set (Fin 2 → Bool) :=
      fun i ↦ if i = 0 then {ω | ω 0 = true} else {ω | ω 0 = true ∧ ω 1 = true}
    let D₁ : Digraph (Fin 2) := ⟨fun i j ↦ i = 0 ∧ j = 1⟩
    μ.real (A 0) = 1 / 2 ∧
      μ.real (A 1) = 1 / 4 ∧
      μ.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 2 ∧
      (∏ i : Fin 2, (1 - μ.real (A i))) = 3 / 8 ∧
      mixingPhi μ (⊥ : Digraph (Fin 2)) A = 1 / 2 ∧
      mixingPhi μ D₁ A = 0 ∧
      mixingPsiOne μ D₁ A = 1 / 4 ∧
      mixingPsiTwo μ D₁ A = 1 / 8 := by
  dsimp only
  let A : Fin 2 → Set (Fin 2 → Bool) :=
    fun i ↦ if i = 0 then {ω | ω 0 = true} else {ω | ω 0 = true ∧ ω 1 = true}
  let D₁ : Digraph (Fin 2) := ⟨fun i j ↦ i = 0 ∧ j = 1⟩
  change fairProdFinTwo.real (A 0) = 1 / 2 ∧
    fairProdFinTwo.real (A 1) = 1 / 4 ∧
    fairProdFinTwo.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 2 ∧
    (∏ i : Fin 2, (1 - fairProdFinTwo.real (A i))) = 3 / 8 ∧
    mixingPhi fairProdFinTwo (⊥ : Digraph (Fin 2)) A = 1 / 2 ∧
    mixingPhi fairProdFinTwo D₁ A = 0 ∧
    mixingPsiOne fairProdFinTwo D₁ A = 1 / 4 ∧
    mixingPsiTwo fairProdFinTwo D₁ A = 1 / 8
  have hA0 : fairProdFinTwo.real (A 0) = 1 / 2 := by
    rw [fairProdFinTwo_real_apply]; simp [A, Set.indicator_apply]; norm_num
  have hA1 : fairProdFinTwo.real (A 1) = 1 / 4 := by
    rw [fairProdFinTwo_real_apply]; simp [A]
  have hInter : fairProdFinTwo.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 2 := by
    rw [fairProdFinTwo_real_apply]; simp [A]; norm_num
  have hProd : (∏ i : Fin 2, (1 - fairProdFinTwo.real (A i))) = 3 / 8 := by
    rw [Fin.prod_univ_two, hA0, hA1]; norm_num
  have hPhi_bot : mixingPhi fairProdFinTwo (⊥ : Digraph (Fin 2)) A = 1 / 2 := by
    have hV : mixingPastUnion (⊥ : Digraph (Fin 2)) A 1 = A 0 := by
      ext ω; simp [mixingPastUnion_bot, Fin.lt_one_iff]
    have hne : fairProdFinTwo.real (A 1) ≠ 0 := by rw [hA1]; norm_num
    have hinter : A 1 ∩ A 0 = A 1 := by
      ext ω; simp only [A, Set.mem_inter_iff, and_iff_left_iff_imp]
      intro h1
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at h1
      simpa using h1.1
    have hd1 : mixingDiscrepancy fairProdFinTwo (⊥ : Digraph (Fin 2)) A 1 = 1 / 2 := by
      rw [mixingDiscrepancy_of_measureReal_ne_zero hne, hV, cond_fairProdFinTwo_real, hinter,
        div_self hne, hA0]
      norm_num
    refine le_antisymm ?_ (hd1 ▸ mixingDiscrepancy_le_mixingPhi _ _ _ 1)
    rw [mixingPhi_le_iff (by norm_num), Fin.forall_fin_two]
    exact ⟨by simp, hd1.le⟩
  have hPhi_D1 : mixingPhi fairProdFinTwo D₁ A = 0 :=
    mixingPhi_arc_zero_one_eq_zero fairProdFinTwo A
  have hPsi1_D1 : mixingPsiOne fairProdFinTwo D₁ A = 1 / 4 := by
    let _ : DecidableRel D₁.Adj := fun i j ↦ inferInstanceAs (Decidable (i = 0 ∧ j = 1))
    rw [mixingPsiOne_eq_sum]
    have h01 : A 0 ∩ A 1 = A 1 := by
      ext ω; simp only [A, Set.mem_inter_iff, and_iff_right_iff_imp]
      intro h1
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at h1
      simpa using h1.1
    simp [Fin.sum_univ_two, D₁, h01, hA1]
  have hPsi2_D1 : mixingPsiTwo fairProdFinTwo D₁ A = 1 / 8 := by
    let _ : DecidableRel D₁.Adj := fun i j ↦ inferInstanceAs (Decidable (i = 0 ∧ j = 1))
    rw [mixingPsiTwo_eq_sum]
    simp [Fin.sum_univ_two, D₁, hA0, hA1]
    norm_num
  exact ⟨hA0, hA1, hInter, hProd, hPhi_bot, hPhi_D1, hPsi1_D1, hPsi2_D1⟩

end Witnesses

end PaperLib.ProbabilityTheory
