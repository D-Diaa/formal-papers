module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Discrete p-Center Problem: Formulations, Attainment, and Subset Bounds

Reusable optimization infrastructure for the discrete (vertex) $p$-center facility location
problem over finite client sets `R : Finset ι`, candidate facility sets `J : Finset κ`, site
budget `p : ℕ`, and linearly ordered distances `d : ι → κ → α`:

1. **Binary vectors and opened sites (`PaperLib.PCenter.openedSites`,
   `PaperLib.PCenter.indicatorVec`, `PaperLib.PCenter.IsBinaryVec`)**: bijection between binary
   incidence vectors `y : κ → ℕ` in `{0, 1}^κ` and opened facility subsets `S : Finset κ`,
   identifying the opened facility count `S.card` with the coordinate sum `∑ j, y j`.
2. **Allocation distance and service radius (`PaperLib.PCenter.allocDist`,
   `PaperLib.PCenter.pCenterRadius`, `PaperLib.PCenter.pCenterVal`)**: extended `WithTop α`
   client allocation distance `min_{j ∈ S} d i j` (taking value `⊤` when `S = ∅`) and worst-case
   radius `max_{i ∈ R} min_{j ∈ S} d i j`, together with the realized `α`-valued objective
   `pCenterVal` on nonempty `(R, S)`, level-set characterizations, and client-monotonicity /
   site-antitonicity laws.
3. **Feasibility and optimality (`PaperLib.PCenter.IsPCenterFeasible`,
   `PaperLib.PCenter.IsPCenterFeasibleOn`, `PaperLib.PCenter.IsPCenterOptimalOn`,
   `PaperLib.PCenter.IsPCenterOptimal`)**: global and candidate-restricted $p$-center feasibility
   (`S ⊆ J`, `S.Nonempty`, `S.card ≤ p`) and minimax radius optimality, together with equivalence to
   `pCenterVal` minimality on nonempty client sets.
4. **Pairwise distance set and finite attainment (`PaperLib.PCenter.distSet`,
   `PaperLib.PCenter.exists_isPCenterOptimalOn`, `PaperLib.PCenter.exists_isPCenterOptimal`,
   `PaperLib.PCenter.exists_isPCenterOptimalOn_val_mem_distSet`)**: membership of every realized
   $p$-center objective value in the finite distance matrix image `{d i j | i ∈ R, j ∈ J}` and
   finite existence of optimal solutions whenever `J.Nonempty` and `1 ≤ p`.
5. **Row-generation subset bounds (`PaperLib.PCenter.pCenterRadius_le_of_isPCenterOptimalOn_subset`,
   `PaperLib.PCenter.pCenterVal_le_of_isPCenterOptimalOn_subset`,
   `PaperLib.PCenter.isPCenterOptimalOn_of_subset_radius_eq`,
   `PaperLib.PCenter.isPCenterOptimalOn_of_subset_val_eq`)**: lower-bounding the full-client
   optimal radius by any restricted client-subset optimum (`R' ⊆ R`) and certifying global
   optimality when the full-client radius matches the restricted optimum.
6. **Concrete `Fin 2` non-vacuity and sharpness witnesses (`PaperLib.PCenter.witnessDist2`)**:
   explicit 2-client, 2-site instance for `p = 1` separating the unique global optimum `{0}`
   (radius `2`) from the strictly suboptimal site `{1}` (radius `3`, even though `{1}` is optimal
   on the proper client subset `{1}` with radius `1`).

All results are proved under standard Lean axioms.

## Main definitions

- **Binary vectors & opened sites**: `PaperLib.PCenter.openedSites`,
  `PaperLib.PCenter.indicatorVec`, `PaperLib.PCenter.IsBinaryVec`.
- **Allocation distance & radius**: `PaperLib.PCenter.allocDist`,
  `PaperLib.PCenter.pCenterRadius`, `PaperLib.PCenter.pCenterVal`.
- **Feasibility & optimality**: `PaperLib.PCenter.IsPCenterFeasible`,
  `PaperLib.PCenter.IsPCenterFeasibleOn`, `PaperLib.PCenter.IsPCenterOptimalOn`,
  `PaperLib.PCenter.IsPCenterOptimal`.
- **Distance spectrum & concrete instance**: `PaperLib.PCenter.distSet`,
  `PaperLib.PCenter.witnessDist2`.

## Main results

- **Binary site bijection & cardinality**: `PaperLib.PCenter.openedSites_def`,
  `PaperLib.PCenter.mem_openedSites_iff`, `PaperLib.PCenter.indicatorVec_def`,
  `PaperLib.PCenter.indicatorVec_apply`, `PaperLib.PCenter.isBinaryVec_def`,
  `PaperLib.PCenter.isBinaryVec_iff`, `PaperLib.PCenter.openedSites_indicatorVec`,
  `PaperLib.PCenter.indicatorVec_openedSites`, `PaperLib.PCenter.isBinaryVec_indicatorVec`,
  `PaperLib.PCenter.sum_indicatorVec_eq_card`, `PaperLib.PCenter.card_openedSites_eq_sum`,
  `PaperLib.PCenter.openedSites_nonempty_iff`, `PaperLib.PCenter.openedSites_subset_iff`,
  `PaperLib.PCenter.indicatorVec_injective`.
- **Allocation distance, radius, and monotonicity**: `PaperLib.PCenter.allocDist_def`,
  `PaperLib.PCenter.allocDist_empty`, `PaperLib.PCenter.allocDist_eq_coe_inf'`,
  `PaperLib.PCenter.allocDist_anti_sites`, `PaperLib.PCenter.pCenterRadius_def`,
  `PaperLib.PCenter.pCenterRadius_of_nonempty`, `PaperLib.PCenter.pCenterRadius_empty`,
  `PaperLib.PCenter.pCenterRadius_eq_sup`, `PaperLib.PCenter.pCenterVal_def`,
  `PaperLib.PCenter.pCenterRadius_eq_coe_pCenterVal`, `PaperLib.PCenter.pCenterVal_le_iff`,
  `PaperLib.PCenter.lt_pCenterVal_iff`, `PaperLib.PCenter.le_pCenterVal_iff`,
  `PaperLib.PCenter.le_pCenterVal_of_forall`, `PaperLib.PCenter.pCenterVal_le_of_le`,
  `PaperLib.PCenter.pCenterVal_le_of_forall_mem`, `PaperLib.PCenter.pCenterVal_mono_clients`,
  `PaperLib.PCenter.pCenterVal_anti_sites`, `PaperLib.PCenter.pCenterRadius_mono_clients`,
  `PaperLib.PCenter.pCenterRadius_anti_sites`.
- **Feasibility & optimality API**: `PaperLib.PCenter.isPCenterFeasible_def`,
  `PaperLib.PCenter.isPCenterFeasible_iff`, `PaperLib.PCenter.IsPCenterFeasible.nonempty`,
  `PaperLib.PCenter.IsPCenterFeasible.card_le`,
  `PaperLib.PCenter.isPCenterFeasible_openedSites_iff`, `PaperLib.PCenter.isPCenterFeasibleOn_def`,
  `PaperLib.PCenter.isPCenterFeasibleOn_iff`, `PaperLib.PCenter.IsPCenterFeasibleOn.subset`,
  `PaperLib.PCenter.IsPCenterFeasibleOn.nonempty`, `PaperLib.PCenter.IsPCenterFeasibleOn.card_le`,
  `PaperLib.PCenter.IsPCenterFeasibleOn.isPCenterFeasible`,
  `PaperLib.PCenter.isPCenterFeasibleOn_univ`, `PaperLib.PCenter.isPCenterOptimalOn_def`,
  `PaperLib.PCenter.isPCenterOptimalOn_iff`, `PaperLib.PCenter.IsPCenterOptimalOn.feasible`,
  `PaperLib.PCenter.IsPCenterOptimalOn.subset`, `PaperLib.PCenter.IsPCenterOptimalOn.nonempty`,
  `PaperLib.PCenter.IsPCenterOptimalOn.card_le`, `PaperLib.PCenter.IsPCenterOptimalOn.radius_le`,
  `PaperLib.PCenter.IsPCenterOptimalOn.val_le`, `PaperLib.PCenter.isPCenterOptimal_def`,
  `PaperLib.PCenter.isPCenterOptimal_iff`, `PaperLib.PCenter.IsPCenterOptimal.feasible`,
  `PaperLib.PCenter.IsPCenterOptimal.nonempty`, `PaperLib.PCenter.IsPCenterOptimal.card_le`,
  `PaperLib.PCenter.IsPCenterOptimal.radius_le`, `PaperLib.PCenter.IsPCenterOptimal.val_le`,
  `PaperLib.PCenter.isPCenterOptimalOn_iff_pCenterVal`.
- **Distance set & existence**: `PaperLib.PCenter.distSet_def`, `PaperLib.PCenter.mem_distSet_iff`,
  `PaperLib.PCenter.pCenterVal_mem_distSet`, `PaperLib.PCenter.exists_isPCenterOptimalOn`,
  `PaperLib.PCenter.exists_isPCenterOptimal`,
  `PaperLib.PCenter.exists_isPCenterOptimalOn_val_mem_distSet`.
- **Row-generation subset bounds**:
  `PaperLib.PCenter.pCenterRadius_le_of_isPCenterOptimalOn_subset_feasible`,
  `PaperLib.PCenter.pCenterRadius_le_of_isPCenterOptimalOn_subset`,
  `PaperLib.PCenter.pCenterVal_le_of_isPCenterOptimalOn_subset_feasible`,
  `PaperLib.PCenter.pCenterVal_le_of_isPCenterOptimalOn_subset`,
  `PaperLib.PCenter.isPCenterOptimalOn_of_subset_radius_eq`,
  `PaperLib.PCenter.isPCenterOptimalOn_of_subset_val_eq`.
- **Concrete witnesses**: `PaperLib.PCenter.witnessDist2_def`,
  `PaperLib.PCenter.witnessDist2_apply`,
  `PaperLib.PCenter.pCenterVal_witnessDist2_singleton_zero`,
  `PaperLib.PCenter.pCenterVal_witnessDist2_singleton_one`,
  `PaperLib.PCenter.pCenterRadius_witnessDist2_lt`,
  `PaperLib.PCenter.isPCenterOptimal_witnessDist2_singleton_zero`,
  `PaperLib.PCenter.not_isPCenterOptimal_witnessDist2_singleton_one`,
  `PaperLib.PCenter.isPCenterOptimal_witnessDist2_subset_singleton_one`.

## References

- D. S. Hochbaum and D. B. Shmoys, *A best possible heuristic for the $k$-center problem*,
  Math. Oper. Res. 10 (1985), no. 2, 180–184. DOI `10.1287/moor.10.2.180`.
- S. Elloumi, M. Labbé, and Y. Pochet, *A new formulation and resolution method for the
  $p$-center problem*, INFORMS J. Comput. 16 (2004), no. 1, 84–94.
  DOI `10.1287/ijoc.1030.0028`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 5th ed.,
  Algorithms and Combinatorics, Springer, 2012. DOI `10.1007/978-3-642-24488-9`.
- W. J. Cook, W. H. Cunningham, W. R. Pulleyblank, and A. Schrijver,
  *Combinatorial Optimization*, John Wiley & Sons, 1997. DOI `10.1002/9781118033142`.
-/

public section

namespace PaperLib.PCenter

/-! ### 1. Binary vectors and opened facility sites -/

section BinarySites

variable {κ : Type*}

/-- Set of candidate facility sites opened (`y j = 1`) by a vector `y : κ → ℕ`. -/
def openedSites [Fintype κ] (y : κ → ℕ) : Finset κ :=
  Finset.univ.filter (fun j ↦ y j = 1)

/-- Definitional expansion of `PaperLib.PCenter.openedSites`. -/
theorem openedSites_def [Fintype κ] (y : κ → ℕ) :
    openedSites y = Finset.univ.filter (fun j ↦ y j = 1) := by rfl

/-- Membership in `openedSites y` characterizes sites with `y j = 1`. -/
@[simp, grind =]
theorem mem_openedSites_iff [Fintype κ] (y : κ → ℕ) (j : κ) :
    j ∈ openedSites y ↔ y j = 1 := by
  simp [openedSites_def]

/-- Binary incidence vector `y ∈ {0, 1}^κ` of a facility subset `S : Finset κ`. -/
def indicatorVec [DecidableEq κ] (S : Finset κ) (j : κ) : ℕ :=
  if j ∈ S then 1 else 0

/-- Definitional expansion of `PaperLib.PCenter.indicatorVec`. -/
theorem indicatorVec_def [DecidableEq κ] (S : Finset κ) :
    indicatorVec S = fun j ↦ if j ∈ S then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `PaperLib.PCenter.indicatorVec`. -/
@[simp, grind =]
theorem indicatorVec_apply [DecidableEq κ] (S : Finset κ) (j : κ) :
    indicatorVec S j = if j ∈ S then 1 else 0 := by rfl

/-- Predicate stating that every coordinate of `y : κ → ℕ` belongs to `{0, 1}`. -/
def IsBinaryVec (y : κ → ℕ) : Prop :=
  ∀ j, y j = 0 ∨ y j = 1

/-- Definitional expansion of `PaperLib.PCenter.IsBinaryVec`. -/
theorem isBinaryVec_def (y : κ → ℕ) :
    IsBinaryVec y = (∀ j, y j = 0 ∨ y j = 1) := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsBinaryVec`. -/
@[grind =]
theorem isBinaryVec_iff (y : κ → ℕ) :
    IsBinaryVec y ↔ ∀ j, y j = 0 ∨ y j = 1 := Iff.rfl

/-- Applying `openedSites` to `indicatorVec S` recovers `S`. -/
@[simp, grind =]
theorem openedSites_indicatorVec [Fintype κ] [DecidableEq κ] (S : Finset κ) :
    openedSites (indicatorVec S) = S := by
  ext j
  simp [mem_openedSites_iff, indicatorVec_apply]

/-- Applying `indicatorVec` to `openedSites y` recovers any binary vector `y`. -/
theorem indicatorVec_openedSites [Fintype κ] [DecidableEq κ] {y : κ → ℕ}
    (hy : IsBinaryVec y) :
    indicatorVec (openedSites y) = y := by
  ext j
  rw [indicatorVec_apply]
  rcases hy j with h0 | h1
  · have hnot : j ∉ openedSites y := by simp [mem_openedSites_iff, h0]
    simp [hnot, h0]
  · have hmem : j ∈ openedSites y := (mem_openedSites_iff y j).mpr h1
    simp [hmem, h1]

/-- Every subset indicator vector is binary. -/
theorem isBinaryVec_indicatorVec [DecidableEq κ] (S : Finset κ) :
    IsBinaryVec (indicatorVec S) := by
  intro j
  rw [indicatorVec_apply]
  split_ifs <;> simp

/-- The coordinate sum of `indicatorVec S` equals `S.card`. -/
theorem sum_indicatorVec_eq_card [Fintype κ] [DecidableEq κ] (S : Finset κ) :
    ∑ j : κ, indicatorVec S j = S.card := by
  have hsum : ∑ j ∈ S, indicatorVec S j = ∑ j ∈ S, 1 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [indicatorVec_apply, hj]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · simpa using hsum
  · intro j _ hj
    simp [indicatorVec_apply, hj]

/-- For any binary vector `y`, the cardinality of `openedSites y` equals `∑ j, y j`. -/
theorem card_openedSites_eq_sum [Fintype κ] {y : κ → ℕ}
    (hy : IsBinaryVec y) :
    (openedSites y).card = ∑ j : κ, y j := by
  classical
  calc
    (openedSites y).card = ∑ j : κ, indicatorVec (openedSites y) j :=
      (sum_indicatorVec_eq_card (openedSites y)).symm
    _ = ∑ j : κ, y j := by rw [indicatorVec_openedSites hy]

/-- Nonemptiness of `openedSites y` characterizes vectors with at least one `1` entry. -/
theorem openedSites_nonempty_iff [Fintype κ] (y : κ → ℕ) :
    (openedSites y).Nonempty ↔ ∃ j, y j = 1 := by
  simp [Finset.Nonempty, mem_openedSites_iff]

/-- Containment `openedSites y ⊆ J` characterizes vectors supported on `J`. -/
theorem openedSites_subset_iff [Fintype κ] (y : κ → ℕ) (J : Finset κ) :
    openedSites y ⊆ J ↔ ∀ j, y j = 1 → j ∈ J := by
  simp [Finset.subset_iff, mem_openedSites_iff]

/-- The map `indicatorVec` from subsets of `κ` to `κ → ℕ` is injective. -/
theorem indicatorVec_injective [DecidableEq κ] :
    Function.Injective (indicatorVec (κ := κ)) := by
  intro S₁ S₂ h
  ext j
  have hj := congr_fun h j
  by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp_all [indicatorVec_apply]

end BinarySites

/-! ### 2. Allocation distance and service radius -/

section RadiusAndVal

variable {ι κ α : Type*} [LinearOrder α]

/-- Minimum allocation distance from client `i` to the opened facility set `S`, taking value
`⊤` when `S = ∅`. -/
def allocDist (d : ι → κ → α) (S : Finset κ) (i : ι) : WithTop α :=
  S.inf (fun j ↦ (d i j : WithTop α))

/-- Definitional expansion of `PaperLib.PCenter.allocDist`. -/
theorem allocDist_def (d : ι → κ → α) (S : Finset κ) (i : ι) :
    allocDist d S i = S.inf (fun j ↦ (d i j : WithTop α)) := by rfl

/-- When no facilities are opened, the allocation distance to every client is `⊤`. -/
@[simp, grind =]
theorem allocDist_empty (d : ι → κ → α) (i : ι) :
    allocDist d ∅ i = ⊤ := by
  simp [allocDist_def]

/-- For a nonempty facility set `S`, `allocDist d S i` equals the coercion of `S.inf' hS (d i)`. -/
theorem allocDist_eq_coe_inf' (d : ι → κ → α) {S : Finset κ} (hS : S.Nonempty) (i : ι) :
    allocDist d S i = ((S.inf' hS (d i) : α) : WithTop α) := by
  rw [allocDist_def]
  apply le_antisymm
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' (α := α) hS (d i)
    rw [hmin]
    exact Finset.inf_le hj
  · refine Finset.le_inf fun j hj ↦ ?_
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le (d i) hj)

/-- Allocation distance is antitone in the opened facility set `S`. -/
theorem allocDist_anti_sites (d : ι → κ → α) {S₁ S₂ : Finset κ} (hS : S₁ ⊆ S₂) (i : ι) :
    allocDist d S₂ i ≤ allocDist d S₁ i := by
  rw [allocDist_def, allocDist_def]
  exact Finset.inf_mono hS

/-- Worst-case service radius over client set `R` for opened facility set `S` in `WithTop α`,
returning `⊤` when `R` or `S` is empty. -/
def pCenterRadius (d : ι → κ → α) (R : Finset ι) (S : Finset κ) : WithTop α :=
  if hR : R.Nonempty then R.sup' hR (allocDist d S) else ⊤

/-- Definitional expansion of `PaperLib.PCenter.pCenterRadius`. -/
theorem pCenterRadius_def (d : ι → κ → α) (R : Finset ι) (S : Finset κ) :
    pCenterRadius d R S = if hR : R.Nonempty then R.sup' hR (allocDist d S) else ⊤ := by rfl

/-- Evaluation of `pCenterRadius d R S` on a nonempty client set `R`. -/
@[simp]
theorem pCenterRadius_of_nonempty (d : ι → κ → α) {R : Finset ι} (hR : R.Nonempty)
    (S : Finset κ) :
    pCenterRadius d R S = R.sup' hR (allocDist d S) := by
  simp [pCenterRadius_def, hR]

/-- On an empty client set, `pCenterRadius d ∅ S` equals `⊤`. -/
@[simp, grind =]
theorem pCenterRadius_empty (d : ι → κ → α) (S : Finset κ) :
    pCenterRadius d ∅ S = ⊤ := by
  simp [pCenterRadius_def]

/-- When `α` has a bottom element and `R` is nonempty, `pCenterRadius d R S` equals
`R.sup (allocDist d S)`. -/
theorem pCenterRadius_eq_sup [OrderBot α] (d : ι → κ → α) {R : Finset ι} (hR : R.Nonempty)
    (S : Finset κ) :
    pCenterRadius d R S = R.sup (allocDist d S) := by
  rw [pCenterRadius_of_nonempty d hR, Finset.sup'_eq_sup]

/-- Realized `p`-center objective value `max_{i ∈ R} min_{j ∈ S} d i j` in `α` for nonempty
client set `R` and nonempty opened facility set `S`. -/
def pCenterVal (d : ι → κ → α) (R : Finset ι) (S : Finset κ)
    (hR : R.Nonempty) (hS : S.Nonempty) : α :=
  R.sup' hR (fun i ↦ S.inf' hS (d i))

/-- Definitional expansion of `PaperLib.PCenter.pCenterVal`. -/
theorem pCenterVal_def (d : ι → κ → α) (R : Finset ι) (S : Finset κ)
    (hR : R.Nonempty) (hS : S.Nonempty) :
    pCenterVal d R S hR hS = R.sup' hR (fun i ↦ S.inf' hS (d i)) := by rfl

/-- For nonempty `R` and `S`, `pCenterRadius d R S` equals the coercion of
`pCenterVal d R S hR hS`. -/
theorem pCenterRadius_eq_coe_pCenterVal (d : ι → κ → α) {R : Finset ι} {S : Finset κ}
    (hR : R.Nonempty) (hS : S.Nonempty) :
    pCenterRadius d R S = ((pCenterVal d R S hR hS : α) : WithTop α) := by
  rw [pCenterRadius_of_nonempty d hR, pCenterVal_def]
  apply le_antisymm
  · refine Finset.sup'_le hR _ fun i hi ↦ ?_
    rw [allocDist_eq_coe_inf' d hS i]
    exact WithTop.coe_le_coe.mpr (Finset.le_sup' (fun i' ↦ S.inf' hS (d i')) hi)
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (α := α) hR (fun i' ↦ S.inf' hS (d i'))
    rw [hmax, ← allocDist_eq_coe_inf' d hS i]
    exact Finset.le_sup' (allocDist d S) hi

/-- Upper-bound characterization: `pCenterVal d R S hR hS ≤ r` if and only if every client
`i ∈ R` has some facility `j ∈ S` within distance `r`. -/
theorem pCenterVal_le_iff (d : ι → κ → α) {R : Finset ι} {S : Finset κ}
    (hR : R.Nonempty) (hS : S.Nonempty) (r : α) :
    pCenterVal d R S hR hS ≤ r ↔ ∀ i ∈ R, ∃ j ∈ S, d i j ≤ r := by
  rw [pCenterVal_def, Finset.sup'_le_iff]
  simp only [Finset.inf'_le_iff]

/-- Strict lower-bound characterization: `r < pCenterVal d R S hR hS` if and only if some
client `i ∈ R` has distance strictly greater than `r` to every facility `j ∈ S`. -/
theorem lt_pCenterVal_iff (d : ι → κ → α) {R : Finset ι} {S : Finset κ}
    (hR : R.Nonempty) (hS : S.Nonempty) (r : α) :
    r < pCenterVal d R S hR hS ↔ ∃ i ∈ R, ∀ j ∈ S, r < d i j := by
  rw [pCenterVal_def, Finset.lt_sup'_iff]
  simp only [Finset.lt_inf'_iff]

/-- Weak lower-bound characterization: `r ≤ pCenterVal d R S hR hS` if and only if some
client `i ∈ R` has distance at least `r` to every facility `j ∈ S`. -/
theorem le_pCenterVal_iff (d : ι → κ → α) {R : Finset ι} {S : Finset κ}
    (hR : R.Nonempty) (hS : S.Nonempty) (r : α) :
    r ≤ pCenterVal d R S hR hS ↔ ∃ i ∈ R, ∀ j ∈ S, r ≤ d i j := by
  rw [pCenterVal_def, Finset.le_sup'_iff]
  simp only [Finset.le_inf'_iff]

/-- Lower bound on `pCenterVal` from a single client `i ∈ R` whose distance to every opened site
`j ∈ S` is at least `r`. -/
theorem le_pCenterVal_of_forall (d : ι → κ → α) {R : Finset ι} {S : Finset κ}
    (hR : R.Nonempty) (hS : S.Nonempty) {r : α} {i : ι} (hi : i ∈ R)
    (h : ∀ j ∈ S, r ≤ d i j) :
    r ≤ pCenterVal d R S hR hS :=
  (le_pCenterVal_iff d hR hS r).mpr ⟨i, hi, h⟩

/-- Upper bound on `pCenterVal` when every client `i ∈ R` has an opened site `j ∈ S` within
distance `r`. -/
theorem pCenterVal_le_of_le (d : ι → κ → α) {R : Finset ι} {S : Finset κ}
    (hR : R.Nonempty) (hS : S.Nonempty) {r : α}
    (h : ∀ i ∈ R, ∃ j ∈ S, d i j ≤ r) :
    pCenterVal d R S hR hS ≤ r :=
  (pCenterVal_le_iff d hR hS r).mpr h

/-- Upper bound on `pCenterVal` when a single opened site `j ∈ S` covers all clients `i ∈ R`
within distance `r`. -/
theorem pCenterVal_le_of_forall_mem (d : ι → κ → α) {R : Finset ι} {S : Finset κ}
    (hR : R.Nonempty) (hS : S.Nonempty) {r : α} {j : κ} (hj : j ∈ S)
    (h : ∀ i ∈ R, d i j ≤ r) :
    pCenterVal d R S hR hS ≤ r :=
  pCenterVal_le_of_le d hR hS fun i hi ↦ ⟨j, hj, h i hi⟩

/-- `pCenterVal` is monotone in the client set `R`. -/
theorem pCenterVal_mono_clients (d : ι → κ → α) {R₁ R₂ : Finset ι}
    (hR₁ : R₁.Nonempty) (hR : R₁ ⊆ R₂) {S : Finset κ} (hS : S.Nonempty) :
    pCenterVal d R₁ S hR₁ hS ≤ pCenterVal d R₂ S (hR₁.mono hR) hS := by
  rw [pCenterVal_def, pCenterVal_def]
  exact Finset.sup'_mono (fun i ↦ S.inf' hS (d i)) hR hR₁

/-- `pCenterVal` is antitone in the opened facility set `S`. -/
theorem pCenterVal_anti_sites (d : ι → κ → α) {R : Finset ι} (hR : R.Nonempty)
    {S₁ S₂ : Finset κ} (hS₁ : S₁.Nonempty) (hS : S₁ ⊆ S₂) :
    pCenterVal d R S₂ hR (hS₁.mono hS) ≤ pCenterVal d R S₁ hR hS₁ := by
  rw [pCenterVal_le_iff]
  intro i hi
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' (α := α) hS₁ (d i)
  exact ⟨j, hS hj, le_trans (le_of_eq hmin.symm)
    (Finset.le_sup' (fun i' ↦ S₁.inf' hS₁ (d i')) hi)⟩

/-- On nonempty client sets, `pCenterRadius` is monotone in the client set `R`. -/
theorem pCenterRadius_mono_clients (d : ι → κ → α) {R₁ R₂ : Finset ι}
    (hR₁ : R₁.Nonempty) (hR : R₁ ⊆ R₂) (S : Finset κ) :
    pCenterRadius d R₁ S ≤ pCenterRadius d R₂ S := by
  rw [pCenterRadius_of_nonempty d hR₁, pCenterRadius_of_nonempty d (hR₁.mono hR)]
  exact Finset.sup'_mono (allocDist d S) hR hR₁

/-- `pCenterRadius` is antitone in the opened facility set `S`. -/
theorem pCenterRadius_anti_sites (d : ι → κ → α) (R : Finset ι)
    {S₁ S₂ : Finset κ} (hS : S₁ ⊆ S₂) :
    pCenterRadius d R S₂ ≤ pCenterRadius d R S₁ := by
  by_cases hR : R.Nonempty
  · rw [pCenterRadius_of_nonempty d hR, pCenterRadius_of_nonempty d hR]
    refine Finset.sup'_le hR _ fun i hi ↦ ?_
    exact le_trans (allocDist_anti_sites d hS i) (Finset.le_sup' (allocDist d S₁) hi)
  · simp [pCenterRadius_def, hR]

end RadiusAndVal

/-! ### 3. Feasibility and optimality predicates -/

section FeasibilityAndOptimality

variable {ι κ α : Type*}

/-- A facility subset `S : Finset κ` is `p`-center feasible if it is nonempty and opens at most
`p` sites. -/
def IsPCenterFeasible (p : ℕ) (S : Finset κ) : Prop :=
  S.Nonempty ∧ S.card ≤ p

/-- Definitional expansion of `PaperLib.PCenter.IsPCenterFeasible`. -/
theorem isPCenterFeasible_def (p : ℕ) (S : Finset κ) :
    IsPCenterFeasible p S = (S.Nonempty ∧ S.card ≤ p) := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsPCenterFeasible`. -/
@[grind =]
theorem isPCenterFeasible_iff (p : ℕ) (S : Finset κ) :
    IsPCenterFeasible p S ↔ S.Nonempty ∧ S.card ≤ p := Iff.rfl

/-- A `p`-center feasible facility subset is nonempty. -/
theorem IsPCenterFeasible.nonempty {p : ℕ} {S : Finset κ} (h : IsPCenterFeasible p S) :
    S.Nonempty := h.1

/-- A `p`-center feasible facility subset has cardinality at most `p`. -/
theorem IsPCenterFeasible.card_le {p : ℕ} {S : Finset κ} (h : IsPCenterFeasible p S) :
    S.card ≤ p := h.2

/-- For a binary vector `y : κ → ℕ`, feasibility of `openedSites y` is equivalent to
`1 ≤ ∑ j, y j` and `∑ j, y j ≤ p`. -/
theorem isPCenterFeasible_openedSites_iff [Fintype κ] {y : κ → ℕ}
    (hy : IsBinaryVec y) (p : ℕ) :
    IsPCenterFeasible p (openedSites y) ↔ 1 ≤ (∑ j : κ, y j) ∧ ∑ j : κ, y j ≤ p := by
  rw [isPCenterFeasible_iff, ← Finset.one_le_card, card_openedSites_eq_sum hy]

/-- A facility subset `S : Finset κ` is `p`-center feasible on candidate site set `J` if
`S ⊆ J`, `S` is nonempty, and `S.card ≤ p`. -/
def IsPCenterFeasibleOn (J : Finset κ) (p : ℕ) (S : Finset κ) : Prop :=
  S ⊆ J ∧ S.Nonempty ∧ S.card ≤ p

/-- Definitional expansion of `PaperLib.PCenter.IsPCenterFeasibleOn`. -/
theorem isPCenterFeasibleOn_def (J : Finset κ) (p : ℕ) (S : Finset κ) :
    IsPCenterFeasibleOn J p S = (S ⊆ J ∧ S.Nonempty ∧ S.card ≤ p) := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsPCenterFeasibleOn`. -/
@[grind =]
theorem isPCenterFeasibleOn_iff (J : Finset κ) (p : ℕ) (S : Finset κ) :
    IsPCenterFeasibleOn J p S ↔ S ⊆ J ∧ S.Nonempty ∧ S.card ≤ p := Iff.rfl

/-- A facility subset feasible on `J` is contained in `J`. -/
theorem IsPCenterFeasibleOn.subset {J : Finset κ} {p : ℕ} {S : Finset κ}
    (h : IsPCenterFeasibleOn J p S) : S ⊆ J := h.1

/-- A facility subset feasible on `J` is nonempty. -/
theorem IsPCenterFeasibleOn.nonempty {J : Finset κ} {p : ℕ} {S : Finset κ}
    (h : IsPCenterFeasibleOn J p S) : S.Nonempty := h.2.1

/-- A facility subset feasible on `J` has cardinality at most `p`. -/
theorem IsPCenterFeasibleOn.card_le {J : Finset κ} {p : ℕ} {S : Finset κ}
    (h : IsPCenterFeasibleOn J p S) : S.card ≤ p := h.2.2

/-- Every facility subset feasible on `J` is `p`-center feasible. -/
theorem IsPCenterFeasibleOn.isPCenterFeasible {J : Finset κ} {p : ℕ} {S : Finset κ}
    (h : IsPCenterFeasibleOn J p S) : IsPCenterFeasible p S := ⟨h.2.1, h.2.2⟩

/-- On `Finset.univ`, `IsPCenterFeasibleOn` coincides with `IsPCenterFeasible`. -/
theorem isPCenterFeasibleOn_univ [Fintype κ] (p : ℕ) (S : Finset κ) :
    IsPCenterFeasibleOn Finset.univ p S ↔ IsPCenterFeasible p S := by
  simp [IsPCenterFeasibleOn, IsPCenterFeasible]

/-- A facility subset `S` is `p`-center optimal on `(R, J)` if `S` is feasible on `(J, p)` and
minimizes `pCenterRadius d R` among all facility subsets feasible on `(J, p)`. -/
def IsPCenterOptimalOn [LinearOrder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (p : ℕ) (S : Finset κ) : Prop :=
  IsPCenterFeasibleOn J p S ∧
    ∀ S', IsPCenterFeasibleOn J p S' → pCenterRadius d R S ≤ pCenterRadius d R S'

/-- Definitional expansion of `PaperLib.PCenter.IsPCenterOptimalOn`. -/
theorem isPCenterOptimalOn_def [LinearOrder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (p : ℕ) (S : Finset κ) :
    IsPCenterOptimalOn d R J p S =
      (IsPCenterFeasibleOn J p S ∧
        ∀ S', IsPCenterFeasibleOn J p S' → pCenterRadius d R S ≤ pCenterRadius d R S') := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsPCenterOptimalOn`. -/
@[grind =]
theorem isPCenterOptimalOn_iff [LinearOrder α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (p : ℕ) (S : Finset κ) :
    IsPCenterOptimalOn d R J p S ↔
      IsPCenterFeasibleOn J p S ∧
        ∀ S', IsPCenterFeasibleOn J p S' → pCenterRadius d R S ≤ pCenterRadius d R S' := Iff.rfl

/-- An optimal restricted `p`-center solution is feasible on `(J, p)`. -/
theorem IsPCenterOptimalOn.feasible [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {p : ℕ} {S : Finset κ} (h : IsPCenterOptimalOn d R J p S) :
    IsPCenterFeasibleOn J p S := h.1

/-- An optimal restricted `p`-center solution is contained in `J`. -/
theorem IsPCenterOptimalOn.subset [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {p : ℕ} {S : Finset κ} (h : IsPCenterOptimalOn d R J p S) :
    S ⊆ J := h.1.1

/-- An optimal restricted `p`-center solution is nonempty. -/
theorem IsPCenterOptimalOn.nonempty [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {p : ℕ} {S : Finset κ} (h : IsPCenterOptimalOn d R J p S) :
    S.Nonempty := h.1.2.1

/-- An optimal restricted `p`-center solution has cardinality at most `p`. -/
theorem IsPCenterOptimalOn.card_le [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {p : ℕ} {S : Finset κ} (h : IsPCenterOptimalOn d R J p S) :
    S.card ≤ p := h.1.2.2

/-- An optimal restricted `p`-center solution achieves radius at most that of any feasible
subset `S'`. -/
theorem IsPCenterOptimalOn.radius_le [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {p : ℕ} {S S' : Finset κ} (h : IsPCenterOptimalOn d R J p S)
    (hS' : IsPCenterFeasibleOn J p S') :
    pCenterRadius d R S ≤ pCenterRadius d R S' := h.2 S' hS'

/-- On a nonempty client set `R`, an optimal restricted `p`-center solution achieves `pCenterVal`
at most that of any feasible subset `S'`. -/
theorem IsPCenterOptimalOn.val_le [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {p : ℕ} {S S' : Finset κ} (hR : R.Nonempty)
    (h : IsPCenterOptimalOn d R J p S) (hS' : IsPCenterFeasibleOn J p S') :
    pCenterVal d R S hR h.nonempty ≤ pCenterVal d R S' hR hS'.nonempty := by
  have hle := h.radius_le hS'
  rwa [pCenterRadius_eq_coe_pCenterVal d hR h.nonempty,
    pCenterRadius_eq_coe_pCenterVal d hR hS'.nonempty, WithTop.coe_le_coe] at hle

/-- A facility subset `S` is globally `p`-center optimal if it is optimal on `(R, Finset.univ)`. -/
def IsPCenterOptimal [Fintype κ] [LinearOrder α] (d : ι → κ → α) (R : Finset ι)
    (p : ℕ) (S : Finset κ) : Prop :=
  IsPCenterOptimalOn d R Finset.univ p S

/-- Definitional expansion of `PaperLib.PCenter.IsPCenterOptimal`. -/
theorem isPCenterOptimal_def [Fintype κ] [LinearOrder α] (d : ι → κ → α) (R : Finset ι)
    (p : ℕ) (S : Finset κ) :
    IsPCenterOptimal d R p S = IsPCenterOptimalOn d R Finset.univ p S := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsPCenterOptimal`. -/
@[grind =]
theorem isPCenterOptimal_iff [Fintype κ] [LinearOrder α] (d : ι → κ → α) (R : Finset ι)
    (p : ℕ) (S : Finset κ) :
    IsPCenterOptimal d R p S ↔
      IsPCenterFeasible p S ∧
        ∀ S', IsPCenterFeasible p S' → pCenterRadius d R S ≤ pCenterRadius d R S' := by
  simp [isPCenterOptimal_def, isPCenterOptimalOn_iff, isPCenterFeasibleOn_iff,
    isPCenterFeasible_iff]

/-- A globally optimal `p`-center solution is feasible. -/
theorem IsPCenterOptimal.feasible [Fintype κ] [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {p : ℕ} {S : Finset κ} (h : IsPCenterOptimal d R p S) :
    IsPCenterFeasible p S := h.1.isPCenterFeasible

/-- A globally optimal `p`-center solution is nonempty. -/
theorem IsPCenterOptimal.nonempty [Fintype κ] [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {p : ℕ} {S : Finset κ} (h : IsPCenterOptimal d R p S) :
    S.Nonempty := h.1.2.1

/-- A globally optimal `p`-center solution has cardinality at most `p`. -/
theorem IsPCenterOptimal.card_le [Fintype κ] [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {p : ℕ} {S : Finset κ} (h : IsPCenterOptimal d R p S) :
    S.card ≤ p := h.1.2.2

/-- A globally optimal `p`-center solution achieves radius at most that of any feasible `S'`. -/
theorem IsPCenterOptimal.radius_le [Fintype κ] [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {p : ℕ} {S S' : Finset κ} (h : IsPCenterOptimal d R p S) (hS' : IsPCenterFeasible p S') :
    pCenterRadius d R S ≤ pCenterRadius d R S' :=
  h.2 S' ((isPCenterFeasibleOn_univ p S').mpr hS')

/-- On a nonempty client set `R`, a globally optimal `p`-center solution achieves `pCenterVal`
at most that of any feasible `S'`. -/
theorem IsPCenterOptimal.val_le [Fintype κ] [LinearOrder α] {d : ι → κ → α} {R : Finset ι}
    {p : ℕ} {S S' : Finset κ} (hR : R.Nonempty) (h : IsPCenterOptimal d R p S)
    (hS' : IsPCenterFeasible p S') :
    pCenterVal d R S hR h.nonempty ≤ pCenterVal d R S' hR hS'.nonempty :=
  IsPCenterOptimalOn.val_le hR h ((isPCenterFeasibleOn_univ p S').mpr hS')

/-- On a nonempty client set `R`, `IsPCenterOptimalOn d R J p S` is equivalent to feasibility
on `(J, p)` together with `pCenterVal` minimality over all feasible subsets `S'`. -/
theorem isPCenterOptimalOn_iff_pCenterVal [LinearOrder α] (d : ι → κ → α) {R : Finset ι}
    (hR : R.Nonempty) (J : Finset κ) (p : ℕ) (S : Finset κ) :
    IsPCenterOptimalOn d R J p S ↔
      ∃ hS : S.Nonempty, S ⊆ J ∧ S.card ≤ p ∧
        ∀ S' (hS' : S'.Nonempty), S' ⊆ J → S'.card ≤ p →
          pCenterVal d R S hR hS ≤ pCenterVal d R S' hR hS' := by
  rw [isPCenterOptimalOn_iff, isPCenterFeasibleOn_iff]
  constructor
  · rintro ⟨⟨hSJ, hS, hSp⟩, hmin⟩
    refine ⟨hS, hSJ, hSp, fun S' hS' hS'J hS'p ↦ ?_⟩
    have hle := hmin S' ⟨hS'J, hS', hS'p⟩
    rwa [pCenterRadius_eq_coe_pCenterVal d hR hS,
      pCenterRadius_eq_coe_pCenterVal d hR hS', WithTop.coe_le_coe] at hle
  · rintro ⟨hS, hSJ, hSp, hmin⟩
    refine ⟨⟨hSJ, hS, hSp⟩, fun S' ⟨hS'J, hS', hS'p⟩ ↦ ?_⟩
    rw [pCenterRadius_eq_coe_pCenterVal d hR hS,
      pCenterRadius_eq_coe_pCenterVal d hR hS', WithTop.coe_le_coe]
    exact hmin S' hS' hS'J hS'p

end FeasibilityAndOptimality

/-! ### 4. Pairwise distance set and existence of optimal solutions -/

section DistanceSetAndExistence

variable {ι κ α : Type*}

/-- Finite set `{d i j | i ∈ R, j ∈ J}` of all pairwise distances between clients `R` and
candidate facility sites `J`. -/
def distSet [DecidableEq α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ) : Finset α :=
  (R ×ˢ J).image (fun ij ↦ d ij.1 ij.2)

/-- Definitional expansion of `PaperLib.PCenter.distSet`. -/
theorem distSet_def [DecidableEq α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ) :
    distSet d R J = (R ×ˢ J).image (fun ij ↦ d ij.1 ij.2) := by rfl

/-- A distance value `v` belongs to `distSet d R J` if and only if `v = d i j` for some
`i ∈ R` and `j ∈ J`. -/
@[grind =]
theorem mem_distSet_iff [DecidableEq α] (d : ι → κ → α) (R : Finset ι) (J : Finset κ)
    (v : α) :
    v ∈ distSet d R J ↔ ∃ i ∈ R, ∃ j ∈ J, d i j = v := by
  simp only [distSet_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

/-- For any nonempty `R` and `S ⊆ J`, the realized `p`-center objective value
`pCenterVal d R S hR hS` belongs to `distSet d R J`. -/
theorem pCenterVal_mem_distSet [LinearOrder α] [DecidableEq α] (d : ι → κ → α)
    {R : Finset ι} {J S : Finset κ} (hR : R.Nonempty) (hS : S.Nonempty) (hSJ : S ⊆ J) :
    pCenterVal d R S hR hS ∈ distSet d R J := by
  rw [pCenterVal_def, mem_distSet_iff]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (α := α) hR (fun i' ↦ S.inf' hS (d i'))
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' (α := α) hS (d i)
  exact ⟨i, hi, j, hSJ hj, hmin.symm.trans hmax.symm⟩

/-- Whenever the candidate facility set `J` is nonempty and `1 ≤ p`, there exists an optimal
restricted `p`-center solution `S` on `(R, J)`. -/
theorem exists_isPCenterOptimalOn [LinearOrder α] (d : ι → κ → α) (R : Finset ι)
    {J : Finset κ} (hJ : J.Nonempty) {p : ℕ} (hp : 1 ≤ p) :
    ∃ S, IsPCenterOptimalOn d R J p S := by
  classical
  let feas : Finset (Finset κ) := J.powerset.filter (fun S ↦ S.Nonempty ∧ S.card ≤ p)
  have hfeas : feas.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hJ
    refine ⟨{j₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩⟩
    · exact Finset.singleton_subset_iff.mpr hj₀
    · exact Finset.singleton_nonempty j₀
    · simpa using hp
  obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf' (α := WithTop α) hfeas (pCenterRadius d R)
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  refine ⟨S, ⟨hS.1, hS.2⟩, fun S' hS' ↦ ?_⟩
  rw [← hmin]
  exact Finset.inf'_le (pCenterRadius d R)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'.subset, hS'.nonempty, hS'.card_le⟩)

/-- Whenever the site type `κ` is finite and nonempty and `1 ≤ p`, there exists a globally
optimal `p`-center solution `S`. -/
theorem exists_isPCenterOptimal [Fintype κ] [Nonempty κ] [LinearOrder α] (d : ι → κ → α)
    (R : Finset ι) {p : ℕ} (hp : 1 ≤ p) :
    ∃ S, IsPCenterOptimal d R p S :=
  exists_isPCenterOptimalOn d R Finset.univ_nonempty hp

/-- Whenever `R` and `J` are nonempty and `1 ≤ p`, there exists an optimal restricted
`p`-center solution `S` whose objective value `pCenterVal d R S hR hS` belongs to
`distSet d R J`. -/
theorem exists_isPCenterOptimalOn_val_mem_distSet [LinearOrder α] [DecidableEq α]
    (d : ι → κ → α) {R : Finset ι} (hR : R.Nonempty) {J : Finset κ} (hJ : J.Nonempty)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ S, ∃ hS : S.Nonempty, IsPCenterOptimalOn d R J p S ∧
      pCenterVal d R S hR hS ∈ distSet d R J := by
  obtain ⟨S, hopt⟩ := exists_isPCenterOptimalOn d R hJ hp
  exact ⟨S, hopt.nonempty, hopt, pCenterVal_mem_distSet d hR hopt.nonempty hopt.subset⟩

end DistanceSetAndExistence

/-! ### 5. Row-generation client-subset bounds -/

section SubsetBounds

variable {ι κ α : Type*} [LinearOrder α]

/-- Row-generation lower bound in `WithTop α` against any feasible facility subset `S` on `J`:
if `R' ⊆ R` is nonempty and `S'` is optimal on `(R', J)`, then
`pCenterRadius d R' S' ≤ pCenterRadius d R S`. -/
theorem pCenterRadius_le_of_isPCenterOptimalOn_subset_feasible (d : ι → κ → α)
    {R' R : Finset ι} (hR' : R'.Nonempty) (hR'R : R' ⊆ R)
    {J : Finset κ} {p : ℕ} {S' S : Finset κ}
    (hopt' : IsPCenterOptimalOn d R' J p S') (hS : IsPCenterFeasibleOn J p S) :
    pCenterRadius d R' S' ≤ pCenterRadius d R S :=
  le_trans (hopt'.radius_le hS) (pCenterRadius_mono_clients d hR' hR'R S)

/-- Row-generation lower bound in `WithTop α`: if `R' ⊆ R` is nonempty, `S'` is optimal on
`(R', J)`, and `S` is optimal on `(R, J)`, then `pCenterRadius d R' S' ≤ pCenterRadius d R S`. -/
theorem pCenterRadius_le_of_isPCenterOptimalOn_subset (d : ι → κ → α)
    {R' R : Finset ι} (hR' : R'.Nonempty) (hR'R : R' ⊆ R)
    {J : Finset κ} {p : ℕ} {S' S : Finset κ}
    (hopt' : IsPCenterOptimalOn d R' J p S') (hopt : IsPCenterOptimalOn d R J p S) :
    pCenterRadius d R' S' ≤ pCenterRadius d R S :=
  pCenterRadius_le_of_isPCenterOptimalOn_subset_feasible d hR' hR'R hopt' hopt.feasible

/-- Row-generation lower bound in `α` against any feasible facility subset `S` on `J`: if
`R' ⊆ R` is nonempty and `S'` is optimal on `(R', J)`, then
`pCenterVal d R' S' hR' hS' ≤ pCenterVal d R S hR hS`. -/
theorem pCenterVal_le_of_isPCenterOptimalOn_subset_feasible (d : ι → κ → α)
    {R' R : Finset ι} (hR' : R'.Nonempty) (hR : R.Nonempty) (hR'R : R' ⊆ R)
    {J : Finset κ} {p : ℕ} {S' S : Finset κ}
    (hS' : S'.Nonempty) (hS : S.Nonempty)
    (hopt' : IsPCenterOptimalOn d R' J p S') (hS_feas : IsPCenterFeasibleOn J p S) :
    pCenterVal d R' S' hR' hS' ≤ pCenterVal d R S hR hS := by
  have hle := pCenterRadius_le_of_isPCenterOptimalOn_subset_feasible d hR' hR'R hopt' hS_feas
  rwa [pCenterRadius_eq_coe_pCenterVal d hR' hS',
    pCenterRadius_eq_coe_pCenterVal d hR hS, WithTop.coe_le_coe] at hle

/-- Row-generation lower bound in `α`: if `R' ⊆ R` is nonempty, `S'` is optimal on `(R', J)`,
and `S` is optimal on `(R, J)`, then `pCenterVal d R' S' hR' hS' ≤ pCenterVal d R S hR hS`. -/
theorem pCenterVal_le_of_isPCenterOptimalOn_subset (d : ι → κ → α)
    {R' R : Finset ι} (hR' : R'.Nonempty) (hR : R.Nonempty) (hR'R : R' ⊆ R)
    {J : Finset κ} {p : ℕ} {S' S : Finset κ}
    (hS' : S'.Nonempty) (hS : S.Nonempty)
    (hopt' : IsPCenterOptimalOn d R' J p S') (hopt : IsPCenterOptimalOn d R J p S) :
    pCenterVal d R' S' hR' hS' ≤ pCenterVal d R S hR hS :=
  pCenterVal_le_of_isPCenterOptimalOn_subset_feasible d hR' hR hR'R hS' hS hopt' hopt.feasible

/-- Row-generation optimality certificate in `WithTop α`: if `R' ⊆ R`, `S` is optimal on
`(R', J)`, and `pCenterRadius d R S = pCenterRadius d R' S`, then `S` is globally optimal on
`(R, J)`. -/
theorem isPCenterOptimalOn_of_subset_radius_eq (d : ι → κ → α)
    {R' R : Finset ι} (hR'R : R' ⊆ R) {J : Finset κ} {p : ℕ} {S : Finset κ}
    (hopt : IsPCenterOptimalOn d R' J p S)
    (heq : pCenterRadius d R S = pCenterRadius d R' S) :
    IsPCenterOptimalOn d R J p S := by
  refine ⟨hopt.feasible, fun T hT ↦ ?_⟩
  by_cases hR' : R'.Nonempty
  · calc
      pCenterRadius d R S = pCenterRadius d R' S := heq
      _ ≤ pCenterRadius d R' T := hopt.radius_le hT
      _ ≤ pCenterRadius d R T := pCenterRadius_mono_clients d hR' hR'R T
  · have hR'_empty : R' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR'
    have htop : pCenterRadius d R' S = ⊤ := by
      rw [hR'_empty, pCenterRadius_empty]
    have hR_empty : R = ∅ := by
      by_contra hR_ne
      have hR : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR_ne
      rw [pCenterRadius_eq_coe_pCenterVal d hR hopt.nonempty, htop] at heq
      exact WithTop.coe_ne_top heq
    rw [hR_empty, pCenterRadius_empty, pCenterRadius_empty]

/-- Row-generation optimality certificate in `α`: if `R' ⊆ R` is nonempty, `S` is optimal on
`(R', J)`, and `pCenterVal d R S hR hS = pCenterVal d R' S hR' hS`, then `S` is globally optimal
on `(R, J)`. -/
theorem isPCenterOptimalOn_of_subset_val_eq (d : ι → κ → α)
    {R' R : Finset ι} (hR' : R'.Nonempty) (hR : R.Nonempty) (hR'R : R' ⊆ R)
    {J : Finset κ} {p : ℕ} {S : Finset κ} (hS : S.Nonempty)
    (hopt : IsPCenterOptimalOn d R' J p S)
    (heq : pCenterVal d R S hR hS = pCenterVal d R' S hR' hS) :
    IsPCenterOptimalOn d R J p S := by
  apply isPCenterOptimalOn_of_subset_radius_eq d hR'R hopt
  rw [pCenterRadius_eq_coe_pCenterVal d hR hS, pCenterRadius_eq_coe_pCenterVal d hR' hS, heq]

end SubsetBounds

/-! ### 6. Concrete non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Explicit `2 × 2` distance matrix witnessing `p`-center optimality and strict suboptimality
for `p = 1`: `d 0 0 = 1`, `d 0 1 = 3`, `d 1 0 = 2`, `d 1 1 = 1`. -/
def witnessDist2 (i j : Fin 2) : ℕ :=
  if i = 0 then (if j = 0 then 1 else 3) else (if j = 0 then 2 else 1)

/-- Definitional expansion of `PaperLib.PCenter.witnessDist2`. -/
theorem witnessDist2_def (i j : Fin 2) :
    witnessDist2 i j =
      if i = 0 then (if j = 0 then 1 else 3) else (if j = 0 then 2 else 1) := by rfl

/-- Coordinatewise evaluation of `PaperLib.PCenter.witnessDist2`. -/
@[simp, grind =]
theorem witnessDist2_apply (i j : Fin 2) :
    witnessDist2 i j =
      if i = 0 then (if j = 0 then 1 else 3) else (if j = 0 then 2 else 1) := by rfl

private lemma singleton_zero_feasible_fin2 :
    IsPCenterFeasible 1 ({0} : Finset (Fin 2)) := by
  simp [IsPCenterFeasible]

private lemma singleton_one_feasible_fin2 :
    IsPCenterFeasible 1 ({1} : Finset (Fin 2)) := by
  simp [IsPCenterFeasible]

private lemma feasible_one_eq_singleton_fin2 {S : Finset (Fin 2)}
    (hS : IsPCenterFeasible 1 S) :
    S = {0} ∨ S = {1} := by
  obtain ⟨j, hj⟩ := hS.nonempty
  have hcard : S.card = 1 := le_antisymm hS.card_le (Finset.one_le_card.mpr hS.nonempty)
  have hsub : {j} = S :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj) (by simp [hcard])
  fin_cases j
  · exact Or.inl hsub.symm
  · exact Or.inr hsub.symm

/-- For `witnessDist2`, opening site `{0}` achieves `pCenterVal` equal to `2`. -/
theorem pCenterVal_witnessDist2_singleton_zero :
    pCenterVal witnessDist2 Finset.univ ({0} : Finset (Fin 2))
      Finset.univ_nonempty (Finset.singleton_nonempty 0) = 2 := by
  apply le_antisymm
  · rw [pCenterVal_le_iff]
    intro i _
    fin_cases i <;> exact ⟨0, Finset.mem_singleton_self 0, by simp [witnessDist2_apply]⟩
  · exact le_pCenterVal_of_forall witnessDist2 Finset.univ_nonempty
      (Finset.singleton_nonempty 0) (Finset.mem_univ (1 : Fin 2))
      (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp [witnessDist2_apply])

/-- For `witnessDist2`, opening site `{1}` achieves `pCenterVal` equal to `3`. -/
theorem pCenterVal_witnessDist2_singleton_one :
    pCenterVal witnessDist2 Finset.univ ({1} : Finset (Fin 2))
      Finset.univ_nonempty (Finset.singleton_nonempty 1) = 3 := by
  apply le_antisymm
  · rw [pCenterVal_le_iff]
    intro i _
    fin_cases i <;> exact ⟨1, Finset.mem_singleton_self 1, by simp [witnessDist2_apply]⟩
  · exact le_pCenterVal_of_forall witnessDist2 Finset.univ_nonempty
      (Finset.singleton_nonempty 1) (Finset.mem_univ (0 : Fin 2))
      (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp [witnessDist2_apply])

/-- Strict separation of `pCenterRadius` between `{0}` and `{1}` on `witnessDist2`. -/
theorem pCenterRadius_witnessDist2_lt :
    pCenterRadius witnessDist2 Finset.univ ({0} : Finset (Fin 2)) <
      pCenterRadius witnessDist2 Finset.univ ({1} : Finset (Fin 2)) := by
  rw [pCenterRadius_eq_coe_pCenterVal witnessDist2 Finset.univ_nonempty
        (Finset.singleton_nonempty 0),
      pCenterRadius_eq_coe_pCenterVal witnessDist2 Finset.univ_nonempty
        (Finset.singleton_nonempty 1),
      pCenterVal_witnessDist2_singleton_zero, pCenterVal_witnessDist2_singleton_one]
  exact WithTop.coe_lt_coe.mpr (by omega)

/-- Site `{0}` is globally optimal for `witnessDist2` with `p = 1`. -/
theorem isPCenterOptimal_witnessDist2_singleton_zero :
    IsPCenterOptimal witnessDist2 Finset.univ 1 ({0} : Finset (Fin 2)) := by
  rw [isPCenterOptimal_iff]
  refine ⟨singleton_zero_feasible_fin2, fun S' hS' ↦ ?_⟩
  rcases feasible_one_eq_singleton_fin2 hS' with rfl | rfl
  · exact le_rfl
  · exact le_of_lt pCenterRadius_witnessDist2_lt

/-- Site `{1}` is strictly suboptimal for `witnessDist2` with `p = 1`. -/
theorem not_isPCenterOptimal_witnessDist2_singleton_one :
    ¬ IsPCenterOptimal witnessDist2 Finset.univ 1 ({1} : Finset (Fin 2)) := by
  intro hopt
  exact not_le_of_gt pCenterRadius_witnessDist2_lt (hopt.radius_le singleton_zero_feasible_fin2)

/-- On the proper client subset `{1}`, site `{1}` is optimal with `pCenterVal` equal to `1`,
strictly below the full-client optimal value `2`. -/
theorem isPCenterOptimal_witnessDist2_subset_singleton_one :
    IsPCenterOptimal witnessDist2 ({1} : Finset (Fin 2)) 1 ({1} : Finset (Fin 2)) := by
  rw [isPCenterOptimal_iff]
  refine ⟨singleton_one_feasible_fin2, fun S' hS' ↦ ?_⟩
  rcases feasible_one_eq_singleton_fin2 hS' with rfl | rfl
  · rw [pCenterRadius_eq_coe_pCenterVal witnessDist2 (Finset.singleton_nonempty 1)
          (Finset.singleton_nonempty 1),
        pCenterRadius_eq_coe_pCenterVal witnessDist2 (Finset.singleton_nonempty 1)
          (Finset.singleton_nonempty 0)]
    refine WithTop.coe_le_coe.mpr (le_trans (b := 1) ?_ ?_)
    · rw [pCenterVal_le_iff]
      intro i hi
      rw [Finset.mem_singleton.mp hi]
      exact ⟨1, Finset.mem_singleton_self 1, by simp [witnessDist2_apply]⟩
    · exact le_pCenterVal_of_forall witnessDist2 (Finset.singleton_nonempty 1)
        (Finset.singleton_nonempty 0) (Finset.mem_singleton_self 1)
        (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp [witnessDist2_apply])
  · exact le_rfl

end Witnesses

end PaperLib.PCenter
