module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Dörfler Bulk-Chasing Marking for Adaptive Boundary Element Methods

This file develops Dörfler bulk-chasing marking for adaptive boundary element and finite
element loops:

* Squared aggregated error estimator `totalEstimatorSq η S = ∑ i ∈ S, (η i) ^ 2` with
  nonnegativity, subset monotonicity, and vanishing characterization.
* Dörfler marking criterion `SatisfiesDoerflerMarking θ η M` with upward monotonicity in `M`,
  downward monotonicity in `θ`, and universal feasibility of `Finset.univ` for every `θ ≤ 1`.
* Minimal-cardinality Dörfler marking `IsMinimalDoerflerMarking θ η M` and existence theorem
  `exists_isMinimalDoerflerMarking` for every finite index type and threshold `θ ≤ 1`.
* Sharp positive and negative witnesses on `Fin 3`.

## Main declarations

* `BoundaryElement.totalEstimatorSq`, `BoundaryElement.totalEstimatorSq_nonneg`,
  `BoundaryElement.totalEstimatorSq_mono`, `BoundaryElement.totalEstimatorSq_eq_zero_iff`.
* `BoundaryElement.SatisfiesDoerflerMarking`,
  `BoundaryElement.SatisfiesDoerflerMarking.mono_subset`,
  `BoundaryElement.SatisfiesDoerflerMarking.mono_theta`,
  `BoundaryElement.satisfiesDoerflerMarking_univ`.
* `BoundaryElement.IsMinimalDoerflerMarking`, `BoundaryElement.exists_isMinimalDoerflerMarking`.
* `BoundaryElement.isMinimalDoerflerMarking_fin3_witness`,
  `BoundaryElement.not_satisfiesDoerflerMarking_fin3_witness`.
-/

@[expose] public section

namespace BoundaryElement

section DoerflerMarking

/-- Squared aggregated error estimator $\sum_{i \in S} \eta(i)^2$ over a finite index set $S$. -/
def totalEstimatorSq {ι : Type*} (η : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, (η i) ^ 2

theorem totalEstimatorSq_def {ι : Type*} (η : ι → ℝ) (S : Finset ι) :
    totalEstimatorSq η S = ∑ i ∈ S, (η i) ^ 2 := rfl

@[simp, grind =]
theorem totalEstimatorSq_apply {ι : Type*} (η : ι → ℝ) (S : Finset ι) :
    totalEstimatorSq η S = ∑ i ∈ S, (η i) ^ 2 := rfl

/-- Nonnegativity of `totalEstimatorSq`. -/
theorem totalEstimatorSq_nonneg {ι : Type*} (η : ι → ℝ) (S : Finset ι) :
    0 ≤ totalEstimatorSq η S :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Monotonicity of `totalEstimatorSq` under subset inclusion. -/
theorem totalEstimatorSq_mono {ι : Type*} (η : ι → ℝ) {S T : Finset ι} (hST : S ⊆ T) :
    totalEstimatorSq η S ≤ totalEstimatorSq η T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ sq_nonneg _

/-- Vanishing characterization: `totalEstimatorSq η S = 0 ↔ ∀ i ∈ S, η i = 0`. -/
theorem totalEstimatorSq_eq_zero_iff {ι : Type*} (η : ι → ℝ) (S : Finset ι) :
    totalEstimatorSq η S = 0 ↔ ∀ i ∈ S, η i = 0 := by
  rw [totalEstimatorSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i hi ↦ sq_eq_zero_iff.mp (h i hi),
    fun h i hi ↦ by rw [h i hi, zero_pow two_ne_zero]⟩

/-- **Dörfler marking criterion**: a marked subset $M \subseteq \iota$ satisfies Dörfler marking
with parameter $\theta \in \mathbb{R}$ for local error indicators $\eta : \iota \to \mathbb{R}$
when $\theta \sum_{i \in \mathrm{univ}} \eta(i)^2 \le \sum_{i \in M} \eta(i)^2$. -/
def SatisfiesDoerflerMarking {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) : Prop :=
  θ * totalEstimatorSq η Finset.univ ≤ totalEstimatorSq η M

theorem satisfiesDoerflerMarking_def {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    SatisfiesDoerflerMarking θ η M ↔
      θ * totalEstimatorSq η Finset.univ ≤ totalEstimatorSq η M := Iff.rfl

@[simp, grind =]
theorem satisfiesDoerflerMarking_iff {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    SatisfiesDoerflerMarking θ η M ↔
      θ * totalEstimatorSq η Finset.univ ≤ totalEstimatorSq η M := Iff.rfl

/-- Upward monotonicity of `SatisfiesDoerflerMarking` in the marked set $M$. -/
theorem SatisfiesDoerflerMarking.mono_subset {ι : Type*} [Fintype ι]
    {θ : ℝ} {η : ι → ℝ} {M N : Finset ι}
    (hM : SatisfiesDoerflerMarking θ η M) (hMN : M ⊆ N) :
    SatisfiesDoerflerMarking θ η N :=
  hM.trans (totalEstimatorSq_mono η hMN)

/-- Downward monotonicity of `SatisfiesDoerflerMarking` in the threshold $\theta$. -/
theorem SatisfiesDoerflerMarking.mono_theta {ι : Type*} [Fintype ι]
    {θ₁ θ₂ : ℝ} {η : ι → ℝ} {M : Finset ι}
    (hM : SatisfiesDoerflerMarking θ₂ η M) (hθ : θ₁ ≤ θ₂) :
    SatisfiesDoerflerMarking θ₁ η M :=
  (mul_le_mul_of_nonneg_right hθ (totalEstimatorSq_nonneg η Finset.univ)).trans hM

/-- Feasibility of the full index set `Finset.univ` for every Dörfler threshold $\theta \le 1$. -/
theorem satisfiesDoerflerMarking_univ {ι : Type*} [Fintype ι]
    {θ : ℝ} (hθ : θ ≤ 1) (η : ι → ℝ) :
    SatisfiesDoerflerMarking θ η Finset.univ := by
  rw [satisfiesDoerflerMarking_def]
  have hnonneg := totalEstimatorSq_nonneg η Finset.univ
  nlinarith

/-- **Minimal-cardinality Dörfler marking**: $M$ satisfies the Dörfler criterion for
$(\theta, \eta)$ and has minimum cardinality among all subsets satisfying it. -/
def IsMinimalDoerflerMarking {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) : Prop :=
  SatisfiesDoerflerMarking θ η M ∧
    ∀ N : Finset ι, SatisfiesDoerflerMarking θ η N → M.card ≤ N.card

theorem isMinimalDoerflerMarking_def {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    IsMinimalDoerflerMarking θ η M ↔
      SatisfiesDoerflerMarking θ η M ∧
        ∀ N : Finset ι, SatisfiesDoerflerMarking θ η N → M.card ≤ N.card := Iff.rfl

@[simp, grind =]
theorem isMinimalDoerflerMarking_iff {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    IsMinimalDoerflerMarking θ η M ↔
      SatisfiesDoerflerMarking θ η M ∧
        ∀ N : Finset ι, SatisfiesDoerflerMarking θ η N → M.card ≤ N.card := Iff.rfl

/-- **Existence of a minimal-cardinality Dörfler marking set**: for every finite index type $\iota$,
threshold $\theta \le 1$, and indicator vector $\eta : \iota \to \mathbb{R}$, there exists a subset
$M \subseteq \iota$ satisfying `IsMinimalDoerflerMarking θ η M`. -/
theorem exists_isMinimalDoerflerMarking {ι : Type*} [Fintype ι]
    {θ : ℝ} (hθ : θ ≤ 1) (η : ι → ℝ) :
    ∃ M : Finset ι, IsMinimalDoerflerMarking θ η M := by
  classical
  let valid : Finset (Finset ι) :=
    Finset.univ.filter fun S ↦ SatisfiesDoerflerMarking θ η S
  have hne : valid.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, satisfiesDoerflerMarking_univ hθ η⟩⟩
  obtain ⟨M, hM_mem, hM_min⟩ := Finset.exists_min_image valid Finset.card hne
  refine ⟨M, (Finset.mem_filter.mp hM_mem).2, fun N hN ↦ ?_⟩
  exact hM_min N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)

end DoerflerMarking

/-! ### Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Positive witness for `IsMinimalDoerflerMarking` on `Fin 3`: for indicators $\eta = (3, 1, 0)$
(squared total $10$) and threshold $\theta = 1/2$, the singleton $\{0\}$ has squared estimator
$9 \ge 5$ and is a minimum-cardinality Dörfler marking set. -/
theorem isMinimalDoerflerMarking_fin3_witness :
    IsMinimalDoerflerMarking (1 / 2 : ℝ) ![3, 1, 0] ({(0 : Fin 3)} : Finset (Fin 3)) := by
  refine ⟨?_, fun N hN ↦ ?_⟩
  · rw [satisfiesDoerflerMarking_def, totalEstimatorSq_def, totalEstimatorSq_def]
    simp only [Fin.sum_univ_three, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  · by_contra hlt
    rw [Finset.card_singleton] at hlt
    have hcard0 : N.card = 0 := by omega
    have hNempty : N = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hNempty, satisfiesDoerflerMarking_def, totalEstimatorSq_def, totalEstimatorSq_def] at hN
    simp only [Fin.sum_univ_three, Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hN
    norm_num at hN

/-- Negative witness for `SatisfiesDoerflerMarking` on `Fin 3`: for indicators $\eta = (3, 1, 0)$
and threshold $\theta = 1/2$, the subset $\{1, 2\}$ has squared estimator $1 < 5$ and fails the
Dörfler criterion. -/
theorem not_satisfiesDoerflerMarking_fin3_witness :
    ¬ SatisfiesDoerflerMarking (1 / 2 : ℝ) ![3, 1, 0] ({(1 : Fin 3), 2} : Finset (Fin 3)) := by
  rw [satisfiesDoerflerMarking_def, totalEstimatorSq_def, totalEstimatorSq_def]
  simp only [Fin.sum_univ_three, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end Witnesses

end BoundaryElement
