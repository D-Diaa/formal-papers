module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multinomial Logit Assortment Optimization and Polyhedron Decomposition

This module formalizes the multinomial logit (MNL) discrete choice model and its foundational
combinatorial optimization theory over an arbitrary finite ground set `E`, under standard Lean
axioms:

* **MNL choice probabilities**: `Optimization.mnlOutsideProb`, `Optimization.mnlProb`, and
  `Optimization.mnlOptionProb` define the no-purchase probability, item choice probabilities, and
  induced distribution on `Option E`, establishing `ProbabilityTheory.IsProbDist`.
* **Expected revenue and optimal assortment value**: `Optimization.mnlRevenue` and
  `Optimization.mnlOptRevenue` define assortment expected revenue and the maximum expected revenue
  over subsets of an offer set `A`, establishing nonnegativity, upper bounds, subset attainment,
  and monotonicity.
* **Fixed-point threshold characterization and revenue-ordered optimality** (Talluri and
  van Ryzin, *Management Science* 50(1):15--33, 2004): `Optimization.mnlRevenue_ge_iff`,
  `Optimization.le_mnlOptRevenue_iff`, `Optimization.mnlOptRevenue_le_iff`,
  `Optimization.mnlOptRevenue_eq_sum_max`, and `Optimization.mnlRevenue_filter_ge_eq_mnlOptRevenue`.
* **Sub-additivity and submodular-order property** (Udwani, *ICML*, PMLR 202:34584--34614, 2023):
  `Optimization.mnlOptRevenue_subadditive` and `Optimization.mnlOptRevenue_submodularOrder_ineq`.
* **Uniform-revenue submodularity**: `Optimization.mnlOptRevenue_const`,
  `Optimization.isSubmodular_mnlRevenue_const`, and `Optimization.isSubmodular_mnlOptRevenue_const`.
* **MNL choice-probability polyhedron decomposition** (Topaloglu, *Production and Operations
  Management* 22(5):1182--1199, 2013): `Optimization.mnlOrder`, `Optimization.mnlPrefix`,
  `Optimization.mnlPolyhedronWeight`, `Optimization.mnlPolyhedronDist`,
  `Optimization.isProbDist_mnlPolyhedronDist`, and `Optimization.sum_mnlPolyhedronDist_mul_mnlProb`.
* **Concrete witnesses**: explicit `Fin 2` and `Fin 3` witnesses demonstrating strict
  submodular-order diminishing returns, failure of unrestricted submodularity for non-uniform
  revenues, and exact nontrivial polyhedron marginal recovery.
-/

public section

open scoped BigOperators

namespace Optimization

section ChoiceModel

variable {E : Type*}

/-- The multinomial logit outside-option (no-purchase) probability for attraction weights `u` and
offered assortment `S`, given by `(1 + ∑ ℓ ∈ S, u ℓ)⁻¹`. -/
noncomputable def mnlOutsideProb (u : E → ℝ) (S : Finset E) : ℝ :=
  1 / (1 + ∑ ℓ ∈ S, u ℓ)

/-- Unfolding formula for `Optimization.mnlOutsideProb`. -/
theorem mnlOutsideProb_def (u : E → ℝ) (S : Finset E) :
    mnlOutsideProb u S = 1 / (1 + ∑ ℓ ∈ S, u ℓ) := by
  rfl

/-- Offering the empty assortment yields outside-option probability `1`. -/
@[simp]
theorem mnlOutsideProb_empty (u : E → ℝ) : mnlOutsideProb u ∅ = 1 := by
  simp [mnlOutsideProb_def]

/-- The multinomial logit choice probability of item `j` under attraction weights `u` and offered
assortment `S`. -/
noncomputable def mnlProb [DecidableEq E] (u : E → ℝ) (S : Finset E) (j : E) : ℝ :=
  if j ∈ S then u j / (1 + ∑ ℓ ∈ S, u ℓ) else 0

/-- Unfolding formula for `Optimization.mnlProb`. -/
theorem mnlProb_def [DecidableEq E] (u : E → ℝ) (S : Finset E) :
    mnlProb u S = fun j ↦ if j ∈ S then u j / (1 + ∑ ℓ ∈ S, u ℓ) else 0 := by
  rfl

/-- Pointwise evaluation formula for `Optimization.mnlProb`. -/
theorem mnlProb_apply [DecidableEq E] (u : E → ℝ) (S : Finset E) (j : E) :
    mnlProb u S j = if j ∈ S then u j / (1 + ∑ ℓ ∈ S, u ℓ) else 0 := by
  rfl

/-- For an item `j` belonging to `S`, its MNL choice probability is `u j / (1 + ∑ ℓ ∈ S, u ℓ)`. -/
@[simp]
theorem mnlProb_of_mem [DecidableEq E] (u : E → ℝ) {S : Finset E} {j : E} (hj : j ∈ S) :
    mnlProb u S j = u j / (1 + ∑ ℓ ∈ S, u ℓ) := by
  rw [mnlProb_apply]; simp [hj]

/-- For an item `j` outside `S`, its MNL choice probability is `0`. -/
@[simp]
theorem mnlProb_of_notMem [DecidableEq E] (u : E → ℝ) {S : Finset E} {j : E} (hj : j ∉ S) :
    mnlProb u S j = 0 := by
  rw [mnlProb_apply]; simp [hj]

/-- Every item has choice probability `0` under the empty assortment. -/
theorem mnlProb_empty [DecidableEq E] (u : E → ℝ) (j : E) : mnlProb u ∅ j = 0 :=
  mnlProb_of_notMem u (Finset.notMem_empty j)

/-- For an offered item `j ∈ S`, the MNL choice probability equals `u j * mnlOutsideProb u S`. -/
theorem mnlProb_eq_mul_outside [DecidableEq E] (u : E → ℝ) {S : Finset E} {j : E} (hj : j ∈ S) :
    mnlProb u S j = u j * mnlOutsideProb u S := by
  rw [mnlProb_of_mem u hj, mnlOutsideProb_def, mul_one_div]

/-- The full multinomial logit choice distribution on `Option E`, sending `none` to the outside
option and `some j` to item `j`. -/
noncomputable def mnlOptionProb [DecidableEq E] (u : E → ℝ) (S : Finset E) : Option E → ℝ
  | none => mnlOutsideProb u S
  | some j => mnlProb u S j

/-- Unfolding formula for `Optimization.mnlOptionProb`. -/
theorem mnlOptionProb_def [DecidableEq E] (u : E → ℝ) (S : Finset E) :
    mnlOptionProb u S = fun o ↦ match o with
      | none => mnlOutsideProb u S
      | some j => mnlProb u S j := by
  rfl

/-- Evaluating `Optimization.mnlOptionProb` at `none` gives the outside-option probability. -/
@[simp]
theorem mnlOptionProb_none [DecidableEq E] (u : E → ℝ) (S : Finset E) :
    mnlOptionProb u S none = mnlOutsideProb u S := by
  rfl

/-- Evaluating `Optimization.mnlOptionProb` at `some j` gives the choice probability of `j`. -/
@[simp]
theorem mnlOptionProb_some [DecidableEq E] (u : E → ℝ) (S : Finset E) (j : E) :
    mnlOptionProb u S (some j) = mnlProb u S j := by
  rfl

/-- The MNL normalizing denominator `1 + ∑ ℓ ∈ S, u ℓ` is strictly positive whenever `u ≥ 0`. -/
theorem one_add_sum_pos {u : E → ℝ} (hu : ∀ j, 0 ≤ u j) (S : Finset E) :
    0 < 1 + ∑ ℓ ∈ S, u ℓ := by
  have hsum : 0 ≤ ∑ ℓ ∈ S, u ℓ := Finset.sum_nonneg fun j _ ↦ hu j
  linarith

/-- The MNL outside-option probability is strictly positive for nonnegative attraction weights. -/
theorem mnlOutsideProb_pos {u : E → ℝ} (hu : ∀ j, 0 ≤ u j) (S : Finset E) :
    0 < mnlOutsideProb u S := by
  rw [mnlOutsideProb_def]
  exact div_pos zero_lt_one (one_add_sum_pos hu S)

/-- The MNL outside-option probability is at most `1` for nonnegative attraction weights. -/
theorem mnlOutsideProb_le_one {u : E → ℝ} (hu : ∀ j, 0 ≤ u j) (S : Finset E) :
    mnlOutsideProb u S ≤ 1 := by
  rw [mnlOutsideProb_def, div_le_one (one_add_sum_pos hu S)]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ S) ↦ hu j]

/-- Every MNL item choice probability is nonnegative for nonnegative attraction weights. -/
theorem mnlProb_nonneg [DecidableEq E] {u : E → ℝ} (hu : ∀ j, 0 ≤ u j) (S : Finset E) (j : E) :
    0 ≤ mnlProb u S j := by
  rw [mnlProb_apply]
  split_ifs
  · exact div_nonneg (hu j) (le_of_lt (one_add_sum_pos hu S))
  · exact le_rfl

/-- Choice probabilities over `S` together with the outside-option probability sum to `1`. -/
theorem sum_mnlProb_add_outside [DecidableEq E] {u : E → ℝ} (hu : ∀ j, 0 ≤ u j) (S : Finset E) :
    (∑ j ∈ S, mnlProb u S j) + mnlOutsideProb u S = 1 := by
  have hden : 1 + ∑ ℓ ∈ S, u ℓ ≠ 0 := ne_of_gt (one_add_sum_pos hu S)
  have hsum : ∑ j ∈ S, mnlProb u S j = (∑ j ∈ S, u j) / (1 + ∑ ℓ ∈ S, u ℓ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj ↦ mnlProb_of_mem u hj
  rw [hsum, mnlOutsideProb_def, ← add_div, add_comm (∑ j ∈ S, u j) 1, div_self hden]

/-- On a finite ground set, all item choice probabilities plus the outside probability sum to
`1`. -/
theorem sum_univ_mnlProb_add_outside [Fintype E] [DecidableEq E] {u : E → ℝ}
    (hu : ∀ j, 0 ≤ u j) (S : Finset E) :
    (∑ j : E, mnlProb u S j) + mnlOutsideProb u S = 1 := by
  have hsub : ∑ j : E, mnlProb u S j = ∑ j ∈ S, mnlProb u S j :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ mnlProb_of_notMem u hj).symm
  rw [hsub, sum_mnlProb_add_outside hu S]

/-- For nonnegative attraction weights, `Optimization.mnlOptionProb` defines a probability
distribution on `Option E`. -/
theorem isProbDist_mnlOptionProb [Fintype E] [DecidableEq E] {u : E → ℝ}
    (hu : ∀ j, 0 ≤ u j) (S : Finset E) :
    ProbabilityTheory.IsProbDist (mnlOptionProb u S) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun o ↦ ?_, ?_⟩
  · cases o with
    | none => exact le_of_lt (mnlOutsideProb_pos hu S)
    | some j => exact mnlProb_nonneg hu S j
  · rw [Fintype.sum_option, mnlOptionProb_none]
    simp only [mnlOptionProb_some]
    rw [add_comm]
    exact sum_univ_mnlProb_add_outside hu S

end ChoiceModel

section Revenue

variable {E : Type*} [DecidableEq E]

/-- Expected revenue of an assortment `S` under MNL attraction weights `w` and item revenues
`r`. -/
noncomputable def mnlRevenue (w r : E → ℝ) (S : Finset E) : ℝ :=
  ∑ i ∈ S, r i * mnlProb w S i

/-- Unfolding formula for `Optimization.mnlRevenue`. -/
theorem mnlRevenue_def (w r : E → ℝ) (S : Finset E) :
    mnlRevenue w r S = ∑ i ∈ S, r i * mnlProb w S i := by
  rfl

/-- The expected revenue of the empty assortment is `0`. -/
@[simp]
theorem mnlRevenue_empty (w r : E → ℝ) : mnlRevenue w r ∅ = 0 := by
  simp [mnlRevenue_def]

/-- Fractional representation of MNL expected revenue as
`(∑ i ∈ S, r i * w i) / (1 + ∑ i ∈ S, w i)`. -/
theorem mnlRevenue_eq_div (w r : E → ℝ) (S : Finset E) :
    mnlRevenue w r S = (∑ i ∈ S, r i * w i) / (1 + ∑ i ∈ S, w i) := by
  rw [mnlRevenue_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [mnlProb_of_mem w hi, mul_div_assoc]

/-- Expected MNL revenue is nonnegative when weights and item revenues are nonnegative. -/
theorem mnlRevenue_nonneg {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (S : Finset E) :
    0 ≤ mnlRevenue w r S := by
  rw [mnlRevenue_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (mnlProb_nonneg hw S i)

/-- Expected MNL revenue is bounded above by any nonnegative upper bound on item revenues in
`S`. -/
theorem mnlRevenue_le_of_forall_le {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) {S : Finset E} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i ∈ S, r i ≤ M) :
    mnlRevenue w r S ≤ M := by
  rw [mnlRevenue_def]
  calc
    ∑ i ∈ S, r i * mnlProb w S i ≤ ∑ i ∈ S, M * mnlProb w S i :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (h i hi) (mnlProb_nonneg hw S i)
    _ = M * ∑ i ∈ S, mnlProb w S i := by rw [← Finset.mul_sum]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left
      (by linarith [sum_mnlProb_add_outside hw S, mnlOutsideProb_pos hw S]) hM
    _ = M := mul_one M

/-- Expected MNL revenue of a nonempty assortment is bounded above by the maximum item revenue in
that assortment. -/
theorem mnlRevenue_le_max {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    {S : Finset E} (hS : S.Nonempty) :
    mnlRevenue w r S ≤ S.sup' hS r := by
  obtain ⟨i₀, hi₀⟩ := hS
  exact mnlRevenue_le_of_forall_le hw (le_trans (hr i₀) (Finset.le_sup' r hi₀))
    fun i hi ↦ Finset.le_sup' r hi

/-- Maximum expected MNL revenue achievable by choosing an assortment `S ⊆ A`. -/
noncomputable def mnlOptRevenue (w r : E → ℝ) (A : Finset E) : ℝ :=
  A.powerset.sup' A.powerset_nonempty (mnlRevenue w r)

/-- Unfolding formula for `Optimization.mnlOptRevenue`. -/
theorem mnlOptRevenue_def (w r : E → ℝ) (A : Finset E) :
    mnlOptRevenue w r A = A.powerset.sup' A.powerset_nonempty (mnlRevenue w r) := by
  rfl

/-- Optimal assortment revenue over the empty offer set is `0`. -/
@[simp]
theorem mnlOptRevenue_empty (w r : E → ℝ) : mnlOptRevenue w r ∅ = 0 := by
  simp [mnlOptRevenue_def]

/-- The expected revenue of any sub-assortment `S ⊆ A` is at most `mnlOptRevenue w r A`. -/
theorem mnlRevenue_le_mnlOptRevenue (w r : E → ℝ) {S A : Finset E} (hSA : S ⊆ A) :
    mnlRevenue w r S ≤ mnlOptRevenue w r A := by
  rw [mnlOptRevenue_def]
  exact Finset.le_sup' (mnlRevenue w r) (Finset.mem_powerset.mpr hSA)

/-- Optimal assortment revenue is always nonnegative, since the empty assortment is feasible. -/
theorem mnlOptRevenue_nonneg (w r : E → ℝ) (A : Finset E) : 0 ≤ mnlOptRevenue w r A := by
  simpa using mnlRevenue_le_mnlOptRevenue w r (Finset.empty_subset A)

/-- Optimal assortment revenue is attained by some subset `S ⊆ A`. -/
theorem exists_subset_mnlRevenue_eq_mnlOptRevenue (w r : E → ℝ) (A : Finset E) :
    ∃ S ⊆ A, mnlRevenue w r S = mnlOptRevenue w r A := by
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup' A.powerset_nonempty (mnlRevenue w r)
  exact ⟨S, Finset.mem_powerset.mp hS, hEq.symm⟩

/-- Upper-bound characterization of `mnlOptRevenue`: it is at most `τ` if and only if every
sub-assortment `S ⊆ A` has revenue at most `τ`. -/
theorem mnlOptRevenue_le_iff_forall (w r : E → ℝ) (A : Finset E) (τ : ℝ) :
    mnlOptRevenue w r A ≤ τ ↔ ∀ S ⊆ A, mnlRevenue w r S ≤ τ := by
  rw [mnlOptRevenue_def, Finset.sup'_le_iff]
  simp only [Finset.mem_powerset]

/-- Optimal MNL assortment revenue is monotone with respect to offer-set inclusion. -/
theorem monotone_mnlOptRevenue (w r : E → ℝ) : Monotone (mnlOptRevenue w r) := by
  intro A B hAB
  rw [mnlOptRevenue_le_iff_forall]
  exact fun S hSA ↦ mnlRevenue_le_mnlOptRevenue w r (hSA.trans hAB)

end Revenue

section TalluriVanRyzin

variable {E : Type*} [DecidableEq E]

/-- Linearized threshold lower bound for MNL expected revenue: `τ ≤ mnlRevenue w r S` if and only
if `τ ≤ ∑ i ∈ S, w i * (r i - τ)`. -/
theorem mnlRevenue_ge_iff {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (S : Finset E) (τ : ℝ) :
    τ ≤ mnlRevenue w r S ↔ τ ≤ ∑ i ∈ S, w i * (r i - τ) := by
  rw [mnlRevenue_eq_div, le_div_iff₀ (one_add_sum_pos hw S)]
  have hident : ∑ i ∈ S, w i * (r i - τ) = (∑ i ∈ S, r i * w i) - τ * ∑ i ∈ S, w i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hident]
  constructor <;> intro h <;> linarith

/-- Linearized threshold upper bound for MNL expected revenue: `mnlRevenue w r S ≤ τ` if and only
if `∑ i ∈ S, w i * (r i - τ) ≤ τ`. -/
theorem mnlRevenue_le_iff {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (S : Finset E) (τ : ℝ) :
    mnlRevenue w r S ≤ τ ↔ ∑ i ∈ S, w i * (r i - τ) ≤ τ := by
  rw [mnlRevenue_eq_div, div_le_iff₀ (one_add_sum_pos hw S)]
  have hident : ∑ i ∈ S, w i * (r i - τ) = (∑ i ∈ S, r i * w i) - τ * ∑ i ∈ S, w i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hident]
  constructor <;> intro h <;> linarith

/-- Linearized equality characterization for MNL expected revenue. -/
theorem mnlRevenue_eq_iff {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (S : Finset E) (τ : ℝ) :
    mnlRevenue w r S = τ ↔ ∑ i ∈ S, w i * (r i - τ) = τ :=
  ⟨fun h ↦ le_antisymm ((mnlRevenue_le_iff hw S τ).mp h.le) ((mnlRevenue_ge_iff hw S τ).mp h.ge),
   fun h ↦ le_antisymm ((mnlRevenue_le_iff hw S τ).mpr h.le) ((mnlRevenue_ge_iff hw S τ).mpr h.ge)⟩

omit [DecidableEq E] in
private theorem sum_filter_ge_eq_sum_max (w r : E → ℝ) (A : Finset E) (τ : ℝ) :
    ∑ i ∈ A.filter (fun i ↦ τ ≤ r i), w i * (r i - τ) =
      ∑ i ∈ A, w i * max (r i - τ) 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h)]
  · push Not at h
    rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero]

/-- Threshold lower-bound characterization of optimal MNL revenue: `τ ≤ mnlOptRevenue w r A` if
and only if `τ ≤ ∑ i ∈ A, w i * max (r i - τ) 0`. -/
theorem le_mnlOptRevenue_iff {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Finset E) (τ : ℝ) :
    τ ≤ mnlOptRevenue w r A ↔ τ ≤ ∑ i ∈ A, w i * max (r i - τ) 0 := by
  constructor
  · intro hτ
    obtain ⟨S, hSA, hEq⟩ := exists_subset_mnlRevenue_eq_mnlOptRevenue w r A
    calc
      τ ≤ ∑ i ∈ S, w i * (r i - τ) := (mnlRevenue_ge_iff hw S τ).mp (hEq ▸ hτ)
      _ ≤ ∑ i ∈ S, w i * max (r i - τ) 0 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
      _ ≤ ∑ i ∈ A, w i * max (r i - τ) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSA fun i _ _ ↦
          mul_nonneg (hw i) (le_max_right _ _)
  · intro hτ
    set S := A.filter (fun i ↦ τ ≤ r i)
    have hS : τ ≤ ∑ i ∈ S, w i * (r i - τ) := by rwa [sum_filter_ge_eq_sum_max]
    exact le_trans ((mnlRevenue_ge_iff hw S τ).mpr hS)
      (mnlRevenue_le_mnlOptRevenue w r (Finset.filter_subset _ A))

/-- Threshold upper-bound characterization of optimal MNL revenue: `mnlOptRevenue w r A ≤ τ` if
and only if `∑ i ∈ A, w i * max (r i - τ) 0 ≤ τ`. -/
theorem mnlOptRevenue_le_iff {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Finset E) (τ : ℝ) :
    mnlOptRevenue w r A ≤ τ ↔ ∑ i ∈ A, w i * max (r i - τ) 0 ≤ τ := by
  constructor
  · intro hτ
    set S := A.filter (fun i ↦ τ ≤ r i)
    rw [← sum_filter_ge_eq_sum_max]
    exact (mnlRevenue_le_iff hw S τ).mp
      (le_trans (mnlRevenue_le_mnlOptRevenue w r (Finset.filter_subset _ A)) hτ)
  · intro hτ
    rw [mnlOptRevenue_le_iff_forall]
    intro S hSA
    rw [mnlRevenue_le_iff hw S τ]
    calc
      ∑ i ∈ S, w i * (r i - τ) ≤ ∑ i ∈ S, w i * max (r i - τ) 0 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
      _ ≤ ∑ i ∈ A, w i * max (r i - τ) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSA fun i _ _ ↦
          mul_nonneg (hw i) (le_max_right _ _)
      _ ≤ τ := hτ

/-- Fixed-point characterization of optimal MNL assortment revenue:
`mnlOptRevenue w r A = ∑ i ∈ A, w i * max (r i - mnlOptRevenue w r A) 0`. -/
theorem mnlOptRevenue_eq_sum_max {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Finset E) :
    mnlOptRevenue w r A = ∑ i ∈ A, w i * max (r i - mnlOptRevenue w r A) 0 :=
  le_antisymm ((le_mnlOptRevenue_iff hw A _).mp le_rfl) ((mnlOptRevenue_le_iff hw A _).mp le_rfl)

/-- Revenue-ordered assortment optimality: filtering `A` to items with revenue at least
`mnlOptRevenue w r A` achieves the optimal expected revenue. -/
theorem mnlRevenue_filter_ge_eq_mnlOptRevenue {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Finset E) :
    mnlRevenue w r (A.filter (fun i ↦ mnlOptRevenue w r A ≤ r i)) = mnlOptRevenue w r A := by
  rw [mnlRevenue_eq_iff hw, sum_filter_ge_eq_sum_max]
  exact (mnlOptRevenue_eq_sum_max hw A).symm

end TalluriVanRyzin

section SubmodularOrder

variable {E : Type*} [DecidableEq E]

/-- Optimal MNL assortment revenue is sub-additive over offer-set unions. -/
theorem mnlOptRevenue_subadditive {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i) (A B : Finset E) :
    mnlOptRevenue w r (A ∪ B) ≤ mnlOptRevenue w r A + mnlOptRevenue w r B := by
  set τA := mnlOptRevenue w r A
  set τB := mnlOptRevenue w r B
  have hτA : 0 ≤ τA := mnlOptRevenue_nonneg w r A
  have hτB : 0 ≤ τB := mnlOptRevenue_nonneg w r B
  rw [mnlOptRevenue_le_iff hw]
  have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun i ↦ w i * max (r i - (τA + τB)) 0)
  have hinter : 0 ≤ ∑ i ∈ A ∩ B, w i * max (r i - (τA + τB)) 0 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (le_max_right _ _)
  have hA : ∑ i ∈ A, w i * max (r i - (τA + τB)) 0 ≤ τA :=
    calc
      ∑ i ∈ A, w i * max (r i - (τA + τB)) 0 ≤ ∑ i ∈ A, w i * max (r i - τA) 0 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) (hw i)
      _ = τA := (mnlOptRevenue_eq_sum_max hw A).symm
  have hB : ∑ i ∈ B, w i * max (r i - (τA + τB)) 0 ≤ τB :=
    calc
      ∑ i ∈ B, w i * max (r i - (τA + τB)) 0 ≤ ∑ i ∈ B, w i * max (r i - τB) 0 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) (hw i)
      _ = τB := (mnlOptRevenue_eq_sum_max hw B).symm
  linarith

/-- Submodular-order diminishing-returns inequality for optimal MNL assortment revenue: when
`A ⊆ B`, `C` is disjoint from `B`, and every item in `C` has revenue at most every item in `B`,
adding `C` to `B` yields no larger marginal revenue gain than adding `C` to `A`. -/
theorem mnlOptRevenue_submodularOrder_ineq {w r : E → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A B C : Finset E} (hAB : A ⊆ B) (hBC : Disjoint B C)
    (hrBC : ∀ b ∈ B, ∀ c ∈ C, r c ≤ r b) :
    mnlOptRevenue w r (B ∪ C) - mnlOptRevenue w r B ≤
      mnlOptRevenue w r (A ∪ C) - mnlOptRevenue w r A := by
  set Δ := mnlOptRevenue w r (B ∪ C) - mnlOptRevenue w r B
  have hΔ_nonneg : 0 ≤ Δ := sub_nonneg.mpr (monotone_mnlOptRevenue w r Finset.subset_union_left)
  rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔpos
  · rw [← hΔ0]
    exact sub_nonneg.mpr (monotone_mnlOptRevenue w r Finset.subset_union_left)
  have hlt : mnlOptRevenue w r B < mnlOptRevenue w r (B ∪ C) := sub_pos.mp hΔpos
  have hexC : ∃ c ∈ C, mnlOptRevenue w r (B ∪ C) ≤ r c := by
    by_contra hno
    push Not at hno
    set T := (B ∪ C).filter (fun i ↦ mnlOptRevenue w r (B ∪ C) ≤ r i)
    have hTB : T ⊆ B := by
      intro i hi
      simp only [T, Finset.mem_filter, Finset.mem_union] at hi
      exact hi.1.resolve_right fun hiC ↦ not_lt_of_ge hi.2 (hno i hiC)
    have hEq := mnlRevenue_filter_ge_eq_mnlOptRevenue (r := r) hw (B ∪ C)
    have hle : mnlOptRevenue w r (B ∪ C) ≤ mnlOptRevenue w r B :=
      hEq ▸ mnlRevenue_le_mnlOptRevenue w r hTB
    linarith
  obtain ⟨c₀, hc₀, hgc₀⟩ := hexC
  have hBge : ∀ b ∈ B, mnlOptRevenue w r (B ∪ C) ≤ r b :=
    fun b hb ↦ le_trans hgc₀ (hrBC b hb c₀ hc₀)
  have hB_eq : mnlOptRevenue w r B = ∑ b ∈ B, w b * (r b - mnlOptRevenue w r B) :=
    calc
      mnlOptRevenue w r B = ∑ b ∈ B, w b * max (r b - mnlOptRevenue w r B) 0 :=
        mnlOptRevenue_eq_sum_max hw B
      _ = ∑ b ∈ B, w b * (r b - mnlOptRevenue w r B) :=
        Finset.sum_congr rfl fun b hb ↦ by
          rw [max_eq_left (sub_nonneg.mpr (le_trans hlt.le (hBge b hb)))]
  have hBC_eq : mnlOptRevenue w r (B ∪ C) =
      (∑ b ∈ B, w b * (r b - mnlOptRevenue w r (B ∪ C))) +
        ∑ c ∈ C, w c * max (r c - mnlOptRevenue w r (B ∪ C)) 0 :=
    calc
      mnlOptRevenue w r (B ∪ C) =
          ∑ i ∈ B ∪ C, w i * max (r i - mnlOptRevenue w r (B ∪ C)) 0 :=
        mnlOptRevenue_eq_sum_max hw (B ∪ C)
      _ = (∑ b ∈ B, w b * max (r b - mnlOptRevenue w r (B ∪ C)) 0) +
            ∑ c ∈ C, w c * max (r c - mnlOptRevenue w r (B ∪ C)) 0 :=
        Finset.sum_union hBC
      _ = (∑ b ∈ B, w b * (r b - mnlOptRevenue w r (B ∪ C))) +
            ∑ c ∈ C, w c * max (r c - mnlOptRevenue w r (B ∪ C)) 0 := by
        congr 1
        exact Finset.sum_congr rfl fun b hb ↦ by rw [max_eq_left (sub_nonneg.mpr (hBge b hb))]
  have hB_diff :
      (∑ b ∈ B, w b * (r b - mnlOptRevenue w r (B ∪ C))) -
          (∑ b ∈ B, w b * (r b - mnlOptRevenue w r B)) =
        -(Δ * ∑ b ∈ B, w b) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [Δ]; ring
  have hC_sum : ∑ c ∈ C, w c * max (r c - mnlOptRevenue w r (B ∪ C)) 0 =
      Δ * (1 + ∑ b ∈ B, w b) := by
    have hsub : Δ = -(Δ * ∑ b ∈ B, w b) +
        ∑ c ∈ C, w c * max (r c - mnlOptRevenue w r (B ∪ C)) 0 := by
      dsimp only [Δ]; linarith [hB_eq, hBC_eq, hB_diff]
    linarith
  have hAC : Disjoint A C := Finset.disjoint_of_subset_left hAB hBC
  have hGA_le_GB : mnlOptRevenue w r A ≤ mnlOptRevenue w r B := monotone_mnlOptRevenue w r hAB
  have hGAΔ_le : mnlOptRevenue w r A + Δ ≤ mnlOptRevenue w r (B ∪ C) := by
    dsimp only [Δ]; linarith
  have hA_eq : mnlOptRevenue w r A = ∑ a ∈ A, w a * (r a - mnlOptRevenue w r A) :=
    calc
      mnlOptRevenue w r A = ∑ a ∈ A, w a * max (r a - mnlOptRevenue w r A) 0 :=
        mnlOptRevenue_eq_sum_max hw A
      _ = ∑ a ∈ A, w a * (r a - mnlOptRevenue w r A) :=
        Finset.sum_congr rfl fun a ha ↦ by
          rw [max_eq_left (sub_nonneg.mpr (le_trans (le_trans hGA_le_GB hlt.le) (hBge a (hAB ha))))]
  have hA_shift :
      ∑ a ∈ A, w a * max (r a - (mnlOptRevenue w r A + Δ)) 0 =
        mnlOptRevenue w r A - Δ * ∑ a ∈ A, w a := by
    calc
      ∑ a ∈ A, w a * max (r a - (mnlOptRevenue w r A + Δ)) 0
          = ∑ a ∈ A, w a * (r a - (mnlOptRevenue w r A + Δ)) :=
        Finset.sum_congr rfl fun a ha ↦ by
          rw [max_eq_left (sub_nonneg.mpr (le_trans hGAΔ_le (hBge a (hAB ha))))]
      _ = (∑ a ∈ A, w a * (r a - mnlOptRevenue w r A)) - Δ * ∑ a ∈ A, w a := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = mnlOptRevenue w r A - Δ * ∑ a ∈ A, w a := by rw [← hA_eq]
  have hC_shift :
      Δ * (1 + ∑ b ∈ B, w b) ≤ ∑ c ∈ C, w c * max (r c - (mnlOptRevenue w r A + Δ)) 0 := by
    rw [← hC_sum]
    exact Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) (hw c)
  have hsumW : ∑ a ∈ A, w a ≤ ∑ b ∈ B, w b :=
    Finset.sum_le_sum_of_subset_of_nonneg hAB fun b _ _ ↦ hw b
  have htarget : mnlOptRevenue w r A + Δ ≤ mnlOptRevenue w r (A ∪ C) := by
    rw [le_mnlOptRevenue_iff hw, Finset.sum_union hAC, hA_shift]
    have hmul : 0 ≤ Δ * ((∑ b ∈ B, w b) - ∑ a ∈ A, w a) :=
      mul_nonneg hΔ_nonneg (sub_nonneg.mpr hsumW)
    linarith
  linarith

end SubmodularOrder

section UniformSubmodular

variable {E : Type*} [DecidableEq E]

/-- Under a constant item revenue `r₀`, the MNL expected revenue equals
`r₀ * (1 - 1 / (1 + ∑ i ∈ S, w i))`. -/
theorem mnlRevenue_const_eq {w : E → ℝ} (hw : ∀ i, 0 ≤ w i) (r₀ : ℝ) (S : Finset E) :
    mnlRevenue w (fun _ ↦ r₀) S = r₀ * (1 - 1 / (1 + ∑ i ∈ S, w i)) := by
  have hden : 1 + ∑ i ∈ S, w i ≠ 0 := ne_of_gt (one_add_sum_pos hw S)
  rw [mnlRevenue_eq_div, ← Finset.mul_sum, mul_div_assoc]
  congr 1
  field_simp [hden]
  ring

/-- Under a nonnegative uniform item revenue `r₀`, offering the entire available set `A` is
optimal. -/
theorem mnlOptRevenue_const {w : E → ℝ} (hw : ∀ i, 0 ≤ w i) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (A : Finset E) :
    mnlOptRevenue w (fun _ ↦ r₀) A = mnlRevenue w (fun _ ↦ r₀) A := by
  refine le_antisymm ?_ (mnlRevenue_le_mnlOptRevenue w (fun _ ↦ r₀) Finset.Subset.rfl)
  rw [mnlOptRevenue_le_iff_forall]
  intro S hSA
  rw [mnlRevenue_const_eq hw r₀ S, mnlRevenue_const_eq hw r₀ A]
  have hW : ∑ i ∈ S, w i ≤ ∑ i ∈ A, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg hSA fun i _ _ ↦ hw i
  have hinv : 1 / (1 + ∑ i ∈ A, w i) ≤ 1 / (1 + ∑ i ∈ S, w i) :=
    one_div_le_one_div_of_le (one_add_sum_pos hw S) (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hr₀

/-- Under a nonnegative uniform item revenue `r₀`, MNL expected revenue is a submodular set
function. -/
theorem isSubmodular_mnlRevenue_const {w : E → ℝ} (hw : ∀ i, 0 ≤ w i) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    TauCeti.IsSubmodular (mnlRevenue w (fun _ ↦ r₀)) := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  change mnlRevenue w (fun _ ↦ r₀) (S ∪ T) + mnlRevenue w (fun _ ↦ r₀) (S ∩ T) ≤
    mnlRevenue w (fun _ ↦ r₀) S + mnlRevenue w (fun _ ↦ r₀) T
  rw [mnlRevenue_const_eq hw r₀ (S ∪ T), mnlRevenue_const_eq hw r₀ (S ∩ T),
    mnlRevenue_const_eq hw r₀ S, mnlRevenue_const_eq hw r₀ T]
  set x := 1 + ∑ i ∈ S ∩ T, w i
  set a := (∑ i ∈ S, w i) - ∑ i ∈ S ∩ T, w i
  set b := (∑ i ∈ T, w i) - ∑ i ∈ S ∩ T, w i
  have hx : 0 < x := one_add_sum_pos hw (S ∩ T)
  have ha : 0 ≤ a := sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
    Finset.inter_subset_left fun i _ _ ↦ hw i)
  have hb : 0 ≤ b := sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
    Finset.inter_subset_right fun i _ _ ↦ hw i)
  have hS : 1 + ∑ i ∈ S, w i = x + a := by dsimp only [x, a]; ring
  have hT : 1 + ∑ i ∈ T, w i = x + b := by dsimp only [x, b]; ring
  have hST : 1 + ∑ i ∈ S ∪ T, w i = x + a + b := by
    have hui := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
    dsimp only [x, a, b]; linarith
  rw [hS, hT, hST]
  have hineq : 1 / (x + a) + 1 / (x + b) ≤ 1 / x + 1 / (x + a + b) := by
    have hxa : 0 < x + a := by linarith
    have hxb : 0 < x + b := by linarith
    have hxab : 0 < x + a + b := by linarith
    rw [div_add_div _ _ (ne_of_gt hxa) (ne_of_gt hxb),
      div_add_div _ _ (ne_of_gt hx) (ne_of_gt hxab),
      div_le_div_iff₀ (mul_pos hxa hxb) (mul_pos hx hxab)]
    have hcube : 0 ≤ a * b * (2 * x + a + b) :=
      mul_nonneg (mul_nonneg ha hb) (by linarith)
    nlinarith
  nlinarith

/-- Under a nonnegative uniform item revenue `r₀`, optimal MNL assortment revenue is a submodular
set function. -/
theorem isSubmodular_mnlOptRevenue_const {w : E → ℝ} (hw : ∀ i, 0 ≤ w i) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) :
    TauCeti.IsSubmodular (mnlOptRevenue w (fun _ ↦ r₀)) := by
  have hfun : mnlOptRevenue w (fun _ ↦ r₀) = mnlRevenue w (fun _ ↦ r₀) :=
    funext fun A ↦ mnlOptRevenue_const hw hr₀ A
  rw [hfun]
  exact isSubmodular_mnlRevenue_const hw hr₀

end UniformSubmodular

section PolyhedronDecomposition

variable {E : Type*}

/-- Canonical enumeration of a finite ground set `E` ordering the MNL ratio `j ↦ x j / u j`
nonincreasingly. -/
noncomputable def mnlOrder [Fintype E] (u x : E → ℝ) : Fin (Fintype.card E) ≃ E :=
  (Tuple.sortDesc (fun k : Fin (Fintype.card E) ↦
    x ((Fintype.equivFin E).symm k) / u ((Fintype.equivFin E).symm k))).trans
    (Fintype.equivFin E).symm

/-- Unfolding formula for `Optimization.mnlOrder`. -/
theorem mnlOrder_def [Fintype E] (u x : E → ℝ) :
    mnlOrder u x =
      (Tuple.sortDesc (fun k : Fin (Fintype.card E) ↦
        x ((Fintype.equivFin E).symm k) / u ((Fintype.equivFin E).symm k))).trans
        (Fintype.equivFin E).symm := by
  rfl

/-- The canonical enumeration `Optimization.mnlOrder` sorts `j ↦ x j / u j` in nonincreasing
order. -/
theorem antitone_mnlOrder_ratio [Fintype E] (u x : E → ℝ) :
    Antitone (fun k : Fin (Fintype.card E) ↦ x (mnlOrder u x k) / u (mnlOrder u x k)) :=
  Tuple.antitone_sortDesc (fun k : Fin (Fintype.card E) ↦
    x ((Fintype.equivFin E).symm k) / u ((Fintype.equivFin E).symm k))

/-- The `k`-th prefix assortment `{σ 0, ..., σ (k - 1)}` associated to an enumeration
`σ : Fin n ≃ E`. -/
def mnlPrefix {n : ℕ} (σ : Fin n ≃ E) (k : Fin (n + 1)) : Finset E :=
  (Finset.univ.filter (fun i : Fin n ↦ i.val < k.val)).map σ.toEmbedding

/-- Unfolding formula for `Optimization.mnlPrefix`. -/
theorem mnlPrefix_def {n : ℕ} (σ : Fin n ≃ E) (k : Fin (n + 1)) :
    mnlPrefix σ k = (Finset.univ.filter (fun i : Fin n ↦ i.val < k.val)).map σ.toEmbedding := by
  rfl

/-- Membership characterization for `Optimization.mnlPrefix`: `e ∈ mnlPrefix σ k` if and only if
`(σ.symm e).val < k.val`. -/
@[simp]
theorem mem_mnlPrefix_iff {n : ℕ} (σ : Fin n ≃ E) (k : Fin (n + 1)) (e : E) :
    e ∈ mnlPrefix σ k ↔ (σ.symm e).val < k.val := by
  rw [mnlPrefix_def, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simpa using hi
  · intro h
    exact ⟨σ.symm e, by simp [h], by simp⟩

/-- The `0`-th prefix assortment is empty. -/
@[simp]
theorem mnlPrefix_zero {n : ℕ} (σ : Fin n ≃ E) : mnlPrefix σ 0 = ∅ := by
  ext e; simp

/-- Advancing a prefix assortment by one step inserts `σ i`. -/
theorem mnlPrefix_succ [DecidableEq E] {n : ℕ} (σ : Fin n ≃ E) (i : Fin n) :
    mnlPrefix σ i.succ = insert (σ i) (mnlPrefix σ i.castSucc) := by
  ext e
  rw [mem_mnlPrefix_iff, Finset.mem_insert, mem_mnlPrefix_iff]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt]
  constructor
  · rintro (heq | hlt)
    · left
      have hidx : σ.symm e = i := Fin.ext heq
      rw [← hidx, Equiv.apply_symm_apply]
    · exact Or.inr hlt
  · rintro (rfl | hlt)
    · left; simp
    · exact Or.inr hlt

/-- The cardinality of the `k`-th prefix assortment is `k.val`. -/
@[simp]
theorem card_mnlPrefix {n : ℕ} (σ : Fin n ≃ E) (k : Fin (n + 1)) :
    (mnlPrefix σ k).card = k.val := by
  classical
  refine Fin.induction (by simp) (fun i ih ↦ ?_) k
  rw [mnlPrefix_succ, Finset.card_insert_of_notMem (by simp), ih, Fin.val_succ, Fin.val_castSucc]

/-- Distinct prefix indices produce distinct prefix assortments. -/
theorem mnlPrefix_injective {n : ℕ} (σ : Fin n ≃ E) : Function.Injective (mnlPrefix σ) := by
  intro k₁ k₂ hEq
  exact Fin.ext (by simpa only [card_mnlPrefix] using congrArg Finset.card hEq)

private def tailDiff {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then y i - y ⟨i.val + 1, h⟩ else y i

private theorem tailDiff_nonneg {n : ℕ} {y : Fin n → ℝ} (hanti : Antitone y)
    (hy0 : ∀ i, 0 ≤ y i) (i : Fin n) : 0 ≤ tailDiff y i := by
  dsimp only [tailDiff]
  split_ifs with h
  · exact sub_nonneg.mpr (hanti (Nat.le_succ i.val))
  · exact hy0 i

private theorem sum_tailDiff_ge {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val), tailDiff y i = y j := by
  suffices h : ∀ m : ℕ, ∀ j : Fin n, n - 1 - j.val = m →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val), tailDiff y i = y j from
    h (n - 1 - j.val) j rfl
  intro m
  induction m with
  | zero =>
    intro j hj
    have hset : Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_singleton]
    dsimp only [tailDiff]
    split_ifs <;> [omega; rfl]
  | succ m ih =>
    intro j hj
    have hlt : j.val + 1 < n := by omega
    let j' : Fin n := ⟨j.val + 1, hlt⟩
    have hset :
        Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val) =
          insert j (Finset.univ.filter (fun i : Fin n ↦ j'.val ≤ i.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j']
      omega
    rw [hset, Finset.sum_insert (by simp [j']), ih j' (by dsimp only [j']; omega)]
    dsimp only [tailDiff]
    split_ifs
    ring

private theorem sum_tailDiff_univ {n : ℕ} (y : Fin n → ℝ) :
    ∑ i : Fin n, tailDiff y i = if h : 0 < n then y ⟨0, h⟩ else 0 := by
  split_ifs with h
  · have hfilter :
        Finset.univ.filter (fun i : Fin n ↦ (⟨0, h⟩ : Fin n).val ≤ i.val) = Finset.univ := by
      ext i; simp
    rw [← hfilter]
    exact sum_tailDiff_ge y ⟨0, h⟩
  · have hn : n = 0 := by omega
    subst hn; simp

/-- Topaloglu's convex-combination weights assigned to the `|E| + 1` nested prefix assortments of
`Optimization.mnlOrder u x`. -/
noncomputable def mnlPolyhedronWeight [Fintype E] (u x : E → ℝ) :
    Fin (Fintype.card E + 1) → ℝ :=
  let σ := mnlOrder u x
  let y : Fin (Fintype.card E) → ℝ := fun i ↦ x (σ i) / u (σ i)
  Fin.cases
    (1 - ((if h : 0 < Fintype.card E then y ⟨0, h⟩ else 0) + ∑ e : E, x e))
    (fun i ↦ tailDiff y i * (1 + ∑ e ∈ mnlPrefix σ i.succ, u e))

/-- Unfolding formula for `Optimization.mnlPolyhedronWeight` at index `0`. -/
theorem mnlPolyhedronWeight_zero [Fintype E] (u x : E → ℝ) :
    mnlPolyhedronWeight u x 0 =
      1 - ((if h : 0 < Fintype.card E then x (mnlOrder u x ⟨0, h⟩) / u (mnlOrder u x ⟨0, h⟩)
        else 0) + ∑ e : E, x e) := by
  rfl

/-- Unfolding formula for `Optimization.mnlPolyhedronWeight` at successor index `i.succ`. -/
theorem mnlPolyhedronWeight_succ [Fintype E] (u x : E → ℝ) (i : Fin (Fintype.card E)) :
    mnlPolyhedronWeight u x i.succ =
      (if h : i.val + 1 < Fintype.card E then
        x (mnlOrder u x i) / u (mnlOrder u x i) -
          x (mnlOrder u x ⟨i.val + 1, h⟩) / u (mnlOrder u x ⟨i.val + 1, h⟩)
      else x (mnlOrder u x i) / u (mnlOrder u x i)) *
        (1 + ∑ e ∈ mnlPrefix (mnlOrder u x) i.succ, u e) := by
  rfl

/-- Topaloglu's assortment distribution supported on the `|E| + 1` nested prefix assortments of
`Optimization.mnlOrder u x`. -/
noncomputable def mnlPolyhedronDist [Fintype E] [DecidableEq E] (u x : E → ℝ)
    (S : Finset E) : ℝ :=
  ∑ k : Fin (Fintype.card E + 1),
    if S = mnlPrefix (mnlOrder u x) k then mnlPolyhedronWeight u x k else 0

/-- Unfolding formula for `Optimization.mnlPolyhedronDist`. -/
theorem mnlPolyhedronDist_def [Fintype E] [DecidableEq E] (u x : E → ℝ) :
    mnlPolyhedronDist u x = fun S ↦
      ∑ k : Fin (Fintype.card E + 1),
        if S = mnlPrefix (mnlOrder u x) k then mnlPolyhedronWeight u x k else 0 := by
  rfl

/-- Pointwise evaluation formula for `Optimization.mnlPolyhedronDist`. -/
theorem mnlPolyhedronDist_apply [Fintype E] [DecidableEq E] (u x : E → ℝ) (S : Finset E) :
    mnlPolyhedronDist u x S =
      ∑ k : Fin (Fintype.card E + 1),
        if S = mnlPrefix (mnlOrder u x) k then mnlPolyhedronWeight u x k else 0 := by
  rfl

/-- On the `k`-th prefix assortment, `Optimization.mnlPolyhedronDist` equals the `k`-th prefix
weight. -/
@[simp]
theorem mnlPolyhedronDist_mnlPrefix [Fintype E] [DecidableEq E] (u x : E → ℝ)
    (k : Fin (Fintype.card E + 1)) :
    mnlPolyhedronDist u x (mnlPrefix (mnlOrder u x) k) = mnlPolyhedronWeight u x k := by
  rw [mnlPolyhedronDist_apply]
  have hcongr :
      ∀ k' ∈ (Finset.univ : Finset (Fin (Fintype.card E + 1))),
        (if mnlPrefix (mnlOrder u x) k = mnlPrefix (mnlOrder u x) k'
          then mnlPolyhedronWeight u x k' else 0) =
        if k' = k then mnlPolyhedronWeight u x k' else 0 := by
    intro k' _
    by_cases hk : k' = k
    · subst hk; simp
    · have hne : mnlPrefix (mnlOrder u x) k ≠ mnlPrefix (mnlOrder u x) k' :=
        fun h ↦ hk ((mnlPrefix_injective (mnlOrder u x) h).symm)
      simp [hne, hk]
  rw [Finset.sum_congr rfl hcongr]
  simp

/-- Every non-prefix assortment receives weight `0` under `Optimization.mnlPolyhedronDist`. -/
theorem mnlPolyhedronDist_eq_zero_of_not_prefix [Fintype E] [DecidableEq E] (u x : E → ℝ)
    {S : Finset E} (hS : ∀ k : Fin (Fintype.card E + 1), S ≠ mnlPrefix (mnlOrder u x) k) :
    mnlPolyhedronDist u x S = 0 := by
  rw [mnlPolyhedronDist_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [hS k]

private theorem sum_mnlPolyhedronDist_mul [Fintype E] [DecidableEq E] (u x : E → ℝ)
    (f : Finset E → ℝ) :
    ∑ S : Finset E, mnlPolyhedronDist u x S * f S =
      ∑ k : Fin (Fintype.card E + 1),
        mnlPolyhedronWeight u x k * f (mnlPrefix (mnlOrder u x) k) := by
  have hexp :
      ∀ S : Finset E,
        mnlPolyhedronDist u x S * f S =
          ∑ k : Fin (Fintype.card E + 1),
            if S = mnlPrefix (mnlOrder u x) k then mnlPolyhedronWeight u x k * f S else 0 := by
    intro S
    rw [mnlPolyhedronDist_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

private theorem sum_mnlPrefix_eq_filter [Fintype E] (σ : Fin (Fintype.card E) ≃ E)
    (i : Fin (Fintype.card E)) (u : E → ℝ) :
    ∑ e ∈ mnlPrefix σ i.succ, u e =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card E) ↦ j.val ≤ i.val), u (σ j) := by
  rw [mnlPrefix_def, Finset.sum_map]
  exact Finset.sum_congr (by ext j; simp) fun j _ ↦ rfl

/-- Every vector `x` in the MNL choice-probability polyhedron yields a valid probability
distribution `Optimization.mnlPolyhedronDist u x` over assortments `Finset E`. -/
theorem isProbDist_mnlPolyhedronDist [Fintype E] [DecidableEq E] {u x : E → ℝ}
    (hu : ∀ j, 0 < u j) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j / u j + ∑ ℓ : E, x ℓ ≤ 1) :
    ProbabilityTheory.IsProbDist (mnlPolyhedronDist u x) := by
  set n := Fintype.card E
  set σ := mnlOrder u x
  set y : Fin n → ℝ := fun i ↦ x (σ i) / u (σ i)
  have hu0 : ∀ j, 0 ≤ u j := fun j ↦ le_of_lt (hu j)
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ div_nonneg (hx0 (σ i)) (hu0 (σ i))
  have hanti : Antitone y := antitone_mnlOrder_ratio u x
  have hw_nonneg : ∀ k : Fin (n + 1), 0 ≤ mnlPolyhedronWeight u x k := by
    refine Fin.cases ?_ (fun i ↦ mul_nonneg (tailDiff_nonneg hanti hy0 i)
      (le_of_lt (one_add_sum_pos hu0 (mnlPrefix σ i.succ))))
    rw [mnlPolyhedronWeight_zero]
    split_ifs with h
    · linarith [hx1 (σ ⟨0, h⟩)]
    · have : IsEmpty E := Fintype.card_eq_zero_iff.mp (by omega)
      simp
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun S ↦ ?_, ?_⟩
  · rw [mnlPolyhedronDist_apply]
    exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hw_nonneg k; exact le_rfl]
  · have hsum_eq :
        ∑ S : Finset E, mnlPolyhedronDist u x S =
          ∑ k : Fin (n + 1), mnlPolyhedronWeight u x k := by
      simpa using sum_mnlPolyhedronDist_mul u x (fun _ ↦ 1)
    rw [hsum_eq, Fin.sum_univ_succ, mnlPolyhedronWeight_zero]
    have hsucc_sum :
        ∑ i : Fin n, mnlPolyhedronWeight u x i.succ =
          (if h : 0 < n then y ⟨0, h⟩ else 0) + ∑ e : E, x e := by
      have hterm :
          ∀ i : Fin n,
            mnlPolyhedronWeight u x i.succ =
              tailDiff y i +
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val),
                  tailDiff y i * u (σ j) := by
        intro i
        change tailDiff y i * (1 + ∑ e ∈ mnlPrefix σ i.succ, u e) = _
        rw [sum_mnlPrefix_eq_filter σ i u, mul_add, mul_one, Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, sum_tailDiff_univ y]
      congr 1
      have hswap :
          ∑ i : Fin n,
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val),
                tailDiff y i * u (σ j) =
            ∑ j : Fin n,
              (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val), tailDiff y i) *
                u (σ j) := by
        have hite :
            ∀ i : Fin n,
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val),
                tailDiff y i * u (σ j) =
              ∑ j : Fin n, if j.val ≤ i.val then tailDiff y i * u (σ j) else 0 :=
          fun i ↦ Finset.sum_filter _ _
        simp_rw [hite]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_filter]
      rw [hswap]
      have hrec : ∑ j : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val),
          tailDiff y i) * u (σ j) = ∑ j : Fin n, x (σ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_tailDiff_ge y j]
        exact div_mul_cancel₀ (x (σ j)) (ne_of_gt (hu (σ j)))
      rw [hrec, Equiv.sum_comp σ]
    rw [hsucc_sum]
    ring

/-- Topaloglu's marginal recovery theorem: the expected MNL choice probability of each item `j`
under `Optimization.mnlPolyhedronDist u x` equals `x j`. -/
theorem sum_mnlPolyhedronDist_mul_mnlProb [Fintype E] [DecidableEq E] {u x : E → ℝ}
    (hu : ∀ j, 0 < u j) (j : E) :
    ∑ S : Finset E, mnlPolyhedronDist u x S * mnlProb u S j = x j := by
  set n := Fintype.card E
  set σ := mnlOrder u x
  set y : Fin n → ℝ := fun i ↦ x (σ i) / u (σ i)
  have hu0 : ∀ e, 0 ≤ u e := fun e ↦ le_of_lt (hu e)
  rw [sum_mnlPolyhedronDist_mul u x (fun S ↦ mnlProb u S j), Fin.sum_univ_succ]
  rw [mnlPrefix_zero, mnlProb_empty, mul_zero, zero_add]
  set j₀ : Fin n := σ.symm j
  have hj₀ : σ j₀ = j := σ.apply_symm_apply j
  have hsum :
      ∑ i : Fin n, mnlPolyhedronWeight u x i.succ * mnlProb u (mnlPrefix (mnlOrder u x) i.succ) j =
        ∑ i : Fin n, if j₀.val ≤ i.val then tailDiff y i * u j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hle
    · have hmem : j ∈ mnlPrefix σ i.succ := by
        rw [mem_mnlPrefix_iff]; simpa [j₀] using hle
      have hden : 1 + ∑ e ∈ mnlPrefix σ i.succ, u e ≠ 0 :=
        ne_of_gt (one_add_sum_pos hu0 (mnlPrefix σ i.succ))
      rw [mnlProb_of_mem u hmem]
      change tailDiff y i * (1 + ∑ e ∈ mnlPrefix σ i.succ, u e) *
        (u j / (1 + ∑ e ∈ mnlPrefix σ i.succ, u e)) = tailDiff y i * u j
      field_simp [hden]
    · have hnotMem : j ∉ mnlPrefix σ i.succ := by
        rw [mem_mnlPrefix_iff]; simpa [j₀] using hle
      rw [mnlProb_of_notMem u hnotMem, mul_zero]
  rw [hsum, ← Finset.sum_filter, ← Finset.sum_mul, sum_tailDiff_ge y j₀]
  dsimp only [y]
  rw [hj₀, div_mul_cancel₀ (x j) (ne_of_gt (hu j))]

end PolyhedronDecomposition

section Witnesses

/-- Concrete `Fin 3` witness exhibiting strict submodular-order diminishing returns for optimal
MNL assortment revenue. -/
theorem exists_mnlOptRevenue_submodularOrder_strict_fin_three :
    ∃ (w r : Fin 3 → ℝ) (A B C : Finset (Fin 3)),
      (∀ i, 0 < w i) ∧ (∀ i, 0 < r i) ∧ A ⊆ B ∧ Disjoint B C ∧
      (∀ b ∈ B, ∀ c ∈ C, r c ≤ r b) ∧
      0 < mnlOptRevenue w r (B ∪ C) - mnlOptRevenue w r B ∧
      mnlOptRevenue w r (B ∪ C) - mnlOptRevenue w r B <
        mnlOptRevenue w r (A ∪ C) - mnlOptRevenue w r A := by
  let w : Fin 3 → ℝ := ![1, 1, 1]
  let r : Fin 3 → ℝ := ![10, 8, 7]
  let A : Finset (Fin 3) := {0}
  let B : Finset (Fin 3) := {0, 1}
  let C : Finset (Fin 3) := {2}
  have hw_pos : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hw : ∀ i, 0 ≤ w i := fun i ↦ le_of_lt (hw_pos i)
  have hr_pos : ∀ i, 0 < r i := by intro i; fin_cases i <;> norm_num [r]
  have hA : mnlOptRevenue w r A = 5 := le_antisymm
    ((mnlOptRevenue_le_iff hw A 5).mpr (by norm_num [A, w, r]))
    ((le_mnlOptRevenue_iff hw A 5).mpr (by norm_num [A, w, r]))
  have hAC : mnlOptRevenue w r (A ∪ C) = 17 / 3 := by
    have hset : A ∪ C = ({0, 2} : Finset (Fin 3)) := by decide
    rw [hset]
    exact le_antisymm
      ((mnlOptRevenue_le_iff hw {0, 2} (17 / 3)).mpr (by norm_num [w, r]))
      ((le_mnlOptRevenue_iff hw {0, 2} (17 / 3)).mpr (by norm_num [w, r]))
  have hB : mnlOptRevenue w r B = 6 := le_antisymm
    ((mnlOptRevenue_le_iff hw B 6).mpr (by norm_num [B, w, r]))
    ((le_mnlOptRevenue_iff hw B 6).mpr (by norm_num [B, w, r]))
  have hBC : mnlOptRevenue w r (B ∪ C) = 25 / 4 := by
    have hset : B ∪ C = ({0, 1, 2} : Finset (Fin 3)) := by decide
    rw [hset]
    exact le_antisymm
      ((mnlOptRevenue_le_iff hw {0, 1, 2} (25 / 4)).mpr (by norm_num [w, r]))
      ((le_mnlOptRevenue_iff hw {0, 1, 2} (25 / 4)).mpr (by norm_num [w, r]))
  refine ⟨w, r, A, B, C, hw_pos, hr_pos, by decide, by decide, ?_, ?_, ?_⟩
  · intro b hb c hc; fin_cases b <;> fin_cases c <;> simp_all [B, C, r] <;> norm_num
  · rw [hB, hBC]; norm_num
  · rw [hA, hAC, hB, hBC]; norm_num

/-- Sharpness witness on `Fin 3`: optimal MNL assortment revenue is not submodular in general
when item revenues are non-uniform. -/
theorem exists_not_isSubmodular_mnlOptRevenue_fin_three :
    ∃ w r : Fin 3 → ℝ,
      (∀ i, 0 < w i) ∧ (∀ i, 0 < r i) ∧ ¬ TauCeti.IsSubmodular (mnlOptRevenue w r) := by
  let w : Fin 3 → ℝ := ![1, 1, 10]
  let r : Fin 3 → ℝ := ![10, 8, 4]
  have hw_pos : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hw : ∀ i, 0 ≤ w i := fun i ↦ le_of_lt (hw_pos i)
  have hr_pos : ∀ i, 0 < r i := by intro i; fin_cases i <;> norm_num [r]
  refine ⟨w, r, hw_pos, hr_pos, ?_⟩
  rw [TauCeti.isSubmodular_def]
  push Not
  refine ⟨{0, 2}, {1, 2}, ?_⟩
  have hU : ({0, 2} : Finset (Fin 3)) ⊔ {1, 2} = {0, 1, 2} := by decide
  have hI : ({0, 2} : Finset (Fin 3)) ⊓ {1, 2} = {2} := by decide
  rw [hU, hI]
  have h02 : mnlOptRevenue w r {0, 2} = 5 := le_antisymm
    ((mnlOptRevenue_le_iff hw {0, 2} 5).mpr (by norm_num [w, r]))
    ((le_mnlOptRevenue_iff hw {0, 2} 5).mpr (by norm_num [w, r]))
  have h12 : mnlOptRevenue w r {1, 2} = 4 := le_antisymm
    ((mnlOptRevenue_le_iff hw {1, 2} 4).mpr (by norm_num [w, r]))
    ((le_mnlOptRevenue_iff hw {1, 2} 4).mpr (by norm_num [w, r]))
  have h2 : mnlOptRevenue w r {2} = 40 / 11 := le_antisymm
    ((mnlOptRevenue_le_iff hw {2} (40 / 11)).mpr (by norm_num [w, r]))
    ((le_mnlOptRevenue_iff hw {2} (40 / 11)).mpr (by norm_num [w, r]))
  have h012 : mnlOptRevenue w r {0, 1, 2} = 6 := le_antisymm
    ((mnlOptRevenue_le_iff hw {0, 1, 2} 6).mpr (by norm_num [w, r]))
    ((le_mnlOptRevenue_iff hw {0, 1, 2} 6).mpr (by norm_num [w, r]))
  rw [h02, h12, h2, h012]
  norm_num

/-- Concrete `Fin 2` witness demonstrating nontrivial MNL polyhedron decomposition with strictly
positive weights on `∅`, `{0}`, and `{0, 1}` and exact marginal recovery. -/
theorem exists_mnlPolyhedronDist_nontrivial_fin_two :
    ∃ u x : Fin 2 → ℝ,
      (∀ j, 0 < u j) ∧ (∀ j, 0 < x j) ∧
      ProbabilityTheory.IsProbDist (mnlPolyhedronDist u x) ∧
      (∀ j, ∑ S : Finset (Fin 2), mnlPolyhedronDist u x S * mnlProb u S j = x j) ∧
      mnlPolyhedronDist u x ∅ = 1 / 4 ∧
      mnlPolyhedronDist u x {0} = 1 / 4 ∧
      mnlPolyhedronDist u x {0, 1} = 1 / 2 := by
  let u : Fin 2 → ℝ := ![1, 2]
  let x : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have hu : ∀ j, 0 < u j := by intro j; fin_cases j <;> norm_num [u]
  have hx_pos : ∀ j, 0 < x j := by intro j; fin_cases j <;> norm_num [x]
  have hx0 : ∀ j, 0 ≤ x j := fun j ↦ le_of_lt (hx_pos j)
  have hx1 : ∀ j, x j / u j + ∑ ℓ : Fin 2, x ℓ ≤ 1 := by
    intro j; rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [u, x]
  set σ := mnlOrder u x
  have hanti : Antitone (fun k : Fin (Fintype.card (Fin 2)) ↦ x (σ k) / u (σ k)) :=
    antitone_mnlOrder_ratio u x
  have hσ0 : σ ⟨0, by decide⟩ = 0 := by
    by_contra hne
    have h1 : σ ⟨0, by decide⟩ = 1 := by
      rcases Fin.eq_zero_or_eq_succ (σ ⟨0, by decide⟩) with h0 | ⟨k, hk⟩
      · exact absurd h0 hne
      · fin_cases k; exact hk
    have h2 : σ ⟨1, by decide⟩ = 0 := by
      rcases Fin.eq_zero_or_eq_succ (σ ⟨1, by decide⟩) with h0 | ⟨k, hk⟩
      · exact h0
      · fin_cases k; exact absurd (σ.injective (h1.trans hk.symm)) (by decide)
    have hle := hanti (show (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))) ≤ ⟨1, by decide⟩ by
      decide)
    dsimp only at hle
    rw [h1, h2] at hle
    norm_num [u, x] at hle
  have hσ1 : σ ⟨1, by decide⟩ = 1 := by
    rcases Fin.eq_zero_or_eq_succ (σ ⟨1, by decide⟩) with h0 | ⟨k, hk⟩
    · exact absurd (σ.injective (hσ0.trans h0.symm)) (by decide)
    · fin_cases k; exact hk
  have hp0 : mnlPrefix σ 0 = ∅ := mnlPrefix_zero σ
  have hp1 : mnlPrefix σ ⟨1, by decide⟩ = {0} := by
    have hsucc : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2) + 1)) =
        (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))).succ := by decide
    have h0 : (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))).castSucc = 0 := by decide
    rw [hsucc, mnlPrefix_succ, h0, mnlPrefix_zero, hσ0]; rfl
  have hp2 : mnlPrefix σ ⟨2, by decide⟩ = {0, 1} := by
    have hsucc : (⟨2, by decide⟩ : Fin (Fintype.card (Fin 2) + 1)) =
        (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2))).succ := by decide
    have h1 : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2))).castSucc = ⟨1, by decide⟩ := by
      decide
    rw [hsucc, mnlPrefix_succ, h1, hp1, hσ1]; decide
  refine ⟨u, x, hu, hx_pos, isProbDist_mnlPolyhedronDist hu hx0 hx1,
    fun j ↦ sum_mnlPolyhedronDist_mul_mnlProb hu j, ?_, ?_, ?_⟩
  · rw [← hp0, mnlPolyhedronDist_mnlPrefix, mnlPolyhedronWeight_zero]
    split_ifs with h
    · rw [hσ0, Fin.sum_univ_two]; norm_num [u, x]
    · exact absurd (by decide : 0 < Fintype.card (Fin 2)) h
  · rw [← hp1, mnlPolyhedronDist_mnlPrefix]
    have hsucc : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2) + 1)) =
        (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))).succ := by decide
    rw [hsucc, mnlPolyhedronWeight_succ]
    split_ifs with h
    · rw [hσ0, hσ1, ← hsucc, hp1]; norm_num [u, x]
    · exact absurd (by decide) h
  · rw [← hp2, mnlPolyhedronDist_mnlPrefix]
    have hsucc : (⟨2, by decide⟩ : Fin (Fintype.card (Fin 2) + 1)) =
        (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2))).succ := by decide
    rw [hsucc, mnlPolyhedronWeight_succ]
    split_ifs with h
    · exact absurd h (by decide)
    · rw [hσ1, ← hsucc, hp2]; norm_num [u, x]

end Witnesses

end Optimization
