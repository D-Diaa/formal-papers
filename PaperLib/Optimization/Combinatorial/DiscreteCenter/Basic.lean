module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Discrete $p$-Center Foundations

Order-theoretic and combinatorial foundations for the discrete $p$-center problem over arbitrary
finite demand sets `I : Finset ι`, candidate facility sets `J : Finset κ`, and linearly ordered
distance codomains `R`, proved under standard Lean axioms:

- **Nearest-facility assignment and service radius**: `Optimization.DiscreteCenter.assignedDist`,
  `Optimization.DiscreteCenter.serviceRadius`, `Optimization.DiscreteCenter.maxServiceRadius`,
  min-max coverage characterizations (`serviceRadius_le_iff`, `lt_serviceRadius_iff`,
  `exists_mem_serviceRadius_eq`), subset antitonicity in open facilities, monotonicity in demand
  sets and distances, and lower-threshold lifting (`serviceRadius_max_left`).
- **Feasibility, optimal objective, and budget antitonicity**:
  `Optimization.DiscreteCenter.IsPCenterFeasible`,
  `Optimization.DiscreteCenter.pCenterFeasibleSets`, `Optimization.DiscreteCenter.pCenterOptVal`,
  `Optimization.DiscreteCenter.IsPCenterOptimal`, finite attainment,
  `pCenterOptVal_anti_p` (antitonicity in the facility budget `p`), and
  `pCenterOptVal_mem_distImage`.
- **Distinct sorted distances and telescoping differences**:
  `Optimization.DiscreteCenter.distFinset`, `Optimization.DiscreteCenter.distOrderEmb`,
  `Optimization.DiscreteCenter.prevDist`, `Optimization.DiscreteCenter.custDistIndices`, and
  telescoping sum identities (`prevDist_add_sum_sub_eq_distOrderEmb`,
  `distOrderEmb_add_sum_Ioc_eq`).

## Main declarations

- `Optimization.DiscreteCenter.assignedDist`, `Optimization.DiscreteCenter.serviceRadius`,
  `Optimization.DiscreteCenter.maxServiceRadius`,
  `Optimization.DiscreteCenter.serviceRadius_le_iff`,
  `Optimization.DiscreteCenter.serviceRadius_anti_subset`,
  `Optimization.DiscreteCenter.serviceRadius_max_left`
- `Optimization.DiscreteCenter.IsPCenterFeasible`,
  `Optimization.DiscreteCenter.pCenterFeasibleSets`,
  `Optimization.DiscreteCenter.pCenterOptVal`, `Optimization.DiscreteCenter.IsPCenterOptimal`,
  `Optimization.DiscreteCenter.pCenterOptVal_anti_p`,
  `Optimization.DiscreteCenter.pCenterOptVal_mem_distImage`,
  `Optimization.DiscreteCenter.isPCenterOptimal_iff_eq_pCenterOptVal`
- `Optimization.DiscreteCenter.distFinset`, `Optimization.DiscreteCenter.distOrderEmb`,
  `Optimization.DiscreteCenter.prevDist`, `Optimization.DiscreteCenter.custDistIndices`,
  `Optimization.DiscreteCenter.prevDist_add_sum_sub_eq_distOrderEmb`,
  `Optimization.DiscreteCenter.distOrderEmb_add_sum_Ioc_eq`
-/

public section

namespace Optimization.DiscreteCenter

/-! ### Nearest-facility assignment distance and service radius -/

section ServiceRadius

variable {ι κ R : Type*} [LinearOrder R]

/-- Nearest-facility distance from demand point `i` to a nonempty open facility set `S`. -/
def assignedDist (d : ι → κ → R) (S : Finset κ) (hS : S.Nonempty) (i : ι) : R :=
  S.inf' hS (fun j ↦ d i j)

theorem assignedDist_def (d : ι → κ → R) (S : Finset κ) (hS : S.Nonempty) (i : ι) :
    assignedDist d S hS i = S.inf' hS (fun j ↦ d i j) := by rfl

/-- Distance to any facility `j ∈ S` is at least `assignedDist`. -/
theorem assignedDist_le {d : ι → κ → R} {S : Finset κ} (hS : S.Nonempty) {i : ι} {j : κ}
    (hj : j ∈ S) : assignedDist d S hS i ≤ d i j :=
  Finset.inf'_le (fun j ↦ d i j) hj

/-- Lower-bound characterization of `assignedDist`. -/
theorem le_assignedDist_iff {d : ι → κ → R} {S : Finset κ} (hS : S.Nonempty) {i : ι} {r : R} :
    r ≤ assignedDist d S hS i ↔ ∀ j ∈ S, r ≤ d i j :=
  Finset.le_inf'_iff hS (fun j ↦ d i j)

/-- Upper-bound characterization of `assignedDist`. -/
theorem assignedDist_le_iff {d : ι → κ → R} {S : Finset κ} (hS : S.Nonempty) {i : ι} {r : R} :
    assignedDist d S hS i ≤ r ↔ ∃ j ∈ S, d i j ≤ r := by
  obtain ⟨j₀, hj₀, hEq⟩ := Finset.exists_mem_eq_inf' hS (fun j ↦ d i j)
  refine ⟨fun h ↦ ⟨j₀, hj₀, hEq ▸ h⟩, ?_⟩
  rintro ⟨j, hj, hle⟩
  exact le_trans (assignedDist_le hS hj) hle

/-- Strict upper-bound characterization of `assignedDist`. -/
theorem assignedDist_lt_iff {d : ι → κ → R} {S : Finset κ} (hS : S.Nonempty) {i : ι} {r : R} :
    assignedDist d S hS i < r ↔ ∃ j ∈ S, d i j < r :=
  Finset.inf'_lt_iff hS

/-- Every `assignedDist` is attained by some facility `j ∈ S`. -/
theorem exists_mem_assignedDist_eq (d : ι → κ → R) {S : Finset κ} (hS : S.Nonempty) (i : ι) :
    ∃ j ∈ S, assignedDist d S hS i = d i j :=
  Finset.exists_mem_eq_inf' hS (fun j ↦ d i j)

/-- Enlarging the open facility set never increases `assignedDist`. -/
theorem assignedDist_anti_subset (d : ι → κ → R) {S₁ S₂ : Finset κ} (hS₁ : S₁.Nonempty)
    (hS₂ : S₂.Nonempty) (hSub : S₁ ⊆ S₂) (i : ι) :
    assignedDist d S₂ hS₂ i ≤ assignedDist d S₁ hS₁ i :=
  (le_assignedDist_iff hS₁).mpr fun _ hj ↦ assignedDist_le hS₂ (hSub hj)

/-- Pointwise dominance of distances transfers to `assignedDist`. -/
theorem assignedDist_mono_dist {d₁ d₂ : ι → κ → R} {S : Finset κ} (hS : S.Nonempty) {i : ι}
    (h : ∀ j ∈ S, d₁ i j ≤ d₂ i j) :
    assignedDist d₁ S hS i ≤ assignedDist d₂ S hS i := by
  obtain ⟨j, hj, hEq⟩ := exists_mem_assignedDist_eq d₂ hS i
  rw [hEq]
  exact le_trans (assignedDist_le hS hj) (h j hj)

/-- If all distances to `S` are nonnegative, `assignedDist` is nonnegative. -/
theorem assignedDist_nonneg [Zero R] {d : ι → κ → R} {S : Finset κ} (hS : S.Nonempty) {i : ι}
    (hd : ∀ j ∈ S, 0 ≤ d i j) : 0 ≤ assignedDist d S hS i :=
  (le_assignedDist_iff hS).mpr hd

/-- Assigning `assignedDist` distributes over `max lb ·`. -/
theorem assignedDist_max_left (lb : R) (d : ι → κ → R) {S : Finset κ} (hS : S.Nonempty) (i : ι) :
    assignedDist (fun i' j ↦ max lb (d i' j)) S hS i = max lb (assignedDist d S hS i) := by
  apply le_antisymm
  · obtain ⟨j, hj, hEq⟩ := exists_mem_assignedDist_eq d hS i
    calc
      assignedDist (fun i' j ↦ max lb (d i' j)) S hS i ≤ max lb (d i j) :=
        assignedDist_le hS hj
      _ = max lb (assignedDist d S hS i) := by rw [hEq]
  · refine max_le ?_ (assignedDist_mono_dist hS fun j _ ↦ le_max_right lb (d i j))
    exact (le_assignedDist_iff hS).mpr fun j _ ↦ le_max_left lb (d i j)

/-- Worst-case service radius `max_{i ∈ I} min_{j ∈ S} d_{ij}` for demand points `I` and open
facilities `S`. -/
def serviceRadius (d : ι → κ → R) (I : Finset ι) (hI : I.Nonempty) (S : Finset κ)
    (hS : S.Nonempty) : R :=
  I.sup' hI (fun i ↦ assignedDist d S hS i)

theorem serviceRadius_def (d : ι → κ → R) (I : Finset ι) (hI : I.Nonempty) (S : Finset κ)
    (hS : S.Nonempty) :
    serviceRadius d I hI S hS = I.sup' hI (fun i ↦ assignedDist d S hS i) := by rfl

/-- Proof-irrelevance of nonemptiness witnesses in `serviceRadius`. -/
theorem serviceRadius_congr_set {d : ι → κ → R} {I : Finset ι} (hI₁ hI₂ : I.Nonempty)
    {S₁ S₂ : Finset κ} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hEq : S₁ = S₂) :
    serviceRadius d I hI₁ S₁ hS₁ = serviceRadius d I hI₂ S₂ hS₂ := by
  subst hEq
  rfl

/-- Specialization of `serviceRadius` to `I = Finset.univ` on `[Fintype ι] [Nonempty ι]`. -/
def maxServiceRadius [Fintype ι] [Nonempty ι] (d : ι → κ → R) (S : Finset κ)
    (hS : S.Nonempty) : R :=
  serviceRadius d Finset.univ Finset.univ_nonempty S hS

theorem maxServiceRadius_def [Fintype ι] [Nonempty ι] (d : ι → κ → R) (S : Finset κ)
    (hS : S.Nonempty) :
    maxServiceRadius d S hS = serviceRadius d Finset.univ Finset.univ_nonempty S hS := by rfl

/-- Every demand point `i ∈ I` has `assignedDist d S hS i ≤ serviceRadius d I hI S hS`. -/
theorem assignedDist_le_serviceRadius {d : ι → κ → R} {I : Finset ι} (hI : I.Nonempty)
    {S : Finset κ} (hS : S.Nonempty) {i : ι} (hi : i ∈ I) :
    assignedDist d S hS i ≤ serviceRadius d I hI S hS :=
  Finset.le_sup' (fun i' ↦ assignedDist d S hS i') hi

/-- Every demand point `i : ι` has `assignedDist d S hS i ≤ maxServiceRadius d S hS`. -/
theorem assignedDist_le_maxServiceRadius [Fintype ι] [Nonempty ι] {d : ι → κ → R}
    {S : Finset κ} (hS : S.Nonempty) (i : ι) :
    assignedDist d S hS i ≤ maxServiceRadius d S hS :=
  assignedDist_le_serviceRadius Finset.univ_nonempty hS (Finset.mem_univ i)

/-- Coverage characterization: `serviceRadius d I hI S hS ≤ r` iff every `i ∈ I` has a facility
`j ∈ S` within distance `r`. -/
theorem serviceRadius_le_iff {d : ι → κ → R} {I : Finset ι} (hI : I.Nonempty) {S : Finset κ}
    (hS : S.Nonempty) {r : R} :
    serviceRadius d I hI S hS ≤ r ↔ ∀ i ∈ I, ∃ j ∈ S, d i j ≤ r := by
  rw [serviceRadius_def, Finset.sup'_le_iff]
  exact forall₂_congr fun _ _ ↦ assignedDist_le_iff hS

/-- Strict lower-bound characterization of `serviceRadius`. -/
theorem lt_serviceRadius_iff {d : ι → κ → R} {I : Finset ι} (hI : I.Nonempty) {S : Finset κ}
    (hS : S.Nonempty) {r : R} :
    r < serviceRadius d I hI S hS ↔ ∃ i ∈ I, ∀ j ∈ S, r < d i j := by
  rw [← not_le, serviceRadius_le_iff hI hS]
  push Not
  rfl

/-- Some demand point `i ∈ I` attains `serviceRadius d I hI S hS = assignedDist d S hS i`. -/
theorem exists_mem_serviceRadius_eq_assignedDist (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {S : Finset κ} (hS : S.Nonempty) :
    ∃ i ∈ I, serviceRadius d I hI S hS = assignedDist d S hS i :=
  Finset.exists_mem_eq_sup' hI (fun i' ↦ assignedDist d S hS i')

/-- Some pair `(i, j) ∈ I × S` attains `serviceRadius d I hI S hS = d i j`. -/
theorem exists_mem_serviceRadius_eq (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {S : Finset κ} (hS : S.Nonempty) :
    ∃ i ∈ I, ∃ j ∈ S, serviceRadius d I hI S hS = d i j := by
  obtain ⟨i, hi, hEq⟩ := exists_mem_serviceRadius_eq_assignedDist d hI hS
  obtain ⟨j, hj, hEq'⟩ := exists_mem_assignedDist_eq d hS i
  exact ⟨i, hi, j, hj, hEq.trans hEq'⟩

/-- Enlarging the open facility set never increases `serviceRadius`. -/
theorem serviceRadius_anti_subset (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {S₁ S₂ : Finset κ} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hSub : S₁ ⊆ S₂) :
    serviceRadius d I hI S₂ hS₂ ≤ serviceRadius d I hI S₁ hS₁ :=
  (serviceRadius_le_iff hI hS₂).mpr fun i hi ↦ by
    obtain ⟨j, hj, hEq⟩ := exists_mem_assignedDist_eq d hS₁ i
    exact ⟨j, hSub hj, hEq ▸ assignedDist_le_serviceRadius hI hS₁ hi⟩

/-- Shrinking the demand set never increases `serviceRadius`. -/
theorem serviceRadius_mono_demands (d : ι → κ → R) {I₁ I₂ : Finset ι} (hI₁ : I₁.Nonempty)
    (hI₂ : I₂.Nonempty) (hSub : I₁ ⊆ I₂) {S : Finset κ} (hS : S.Nonempty) :
    serviceRadius d I₁ hI₁ S hS ≤ serviceRadius d I₂ hI₂ S hS :=
  Finset.sup'_le hI₁ _ fun _ hi ↦ assignedDist_le_serviceRadius hI₂ hS (hSub hi)

/-- Pointwise dominance of distances transfers to `serviceRadius`. -/
theorem serviceRadius_mono_dist {d₁ d₂ : ι → κ → R} {I : Finset ι} (hI : I.Nonempty)
    {S : Finset κ} (hS : S.Nonempty) (h : ∀ i ∈ I, ∀ j ∈ S, d₁ i j ≤ d₂ i j) :
    serviceRadius d₁ I hI S hS ≤ serviceRadius d₂ I hI S hS := by
  exact Finset.sup'_le hI _ fun i hi ↦
    le_trans (assignedDist_mono_dist hS (h i hi)) (assignedDist_le_serviceRadius hI hS hi)

/-- If all distances are nonnegative on `I × S`, `serviceRadius` is nonnegative. -/
theorem serviceRadius_nonneg [Zero R] {d : ι → κ → R} {I : Finset ι} (hI : I.Nonempty)
    {S : Finset κ} (hS : S.Nonempty) (hd : ∀ i ∈ I, ∀ j ∈ S, 0 ≤ d i j) :
    0 ≤ serviceRadius d I hI S hS := by
  have ⟨i, hi⟩ := hI
  exact le_trans (assignedDist_nonneg hS (hd i hi)) (assignedDist_le_serviceRadius hI hS hi)

/-- Replacing distances `d i j` by `max lb (d i j)` lifts `serviceRadius` to
`max lb (serviceRadius d I hI S hS)`. -/
theorem serviceRadius_max_left (lb : R) (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {S : Finset κ} (hS : S.Nonempty) :
    serviceRadius (fun i j ↦ max lb (d i j)) I hI S hS =
      max lb (serviceRadius d I hI S hS) := by
  apply le_antisymm
  · rw [serviceRadius_def, Finset.sup'_le_iff]
    intro i hi
    rw [assignedDist_max_left]
    exact max_le_max_left lb (assignedDist_le_serviceRadius hI hS hi)
  · refine max_le ?_ ?_
    · have ⟨i, hi⟩ := hI
      have hle : lb ≤ assignedDist (fun i' j ↦ max lb (d i' j)) S hS i := by
        rw [assignedDist_max_left]
        exact le_max_left _ _
      exact le_trans hle (assignedDist_le_serviceRadius hI hS hi)
    · exact Finset.sup'_le hI _ fun i hi ↦
        le_trans (assignedDist_mono_dist hS fun j _ ↦ le_max_right lb (d i j))
          (assignedDist_le_serviceRadius hI hS hi)

end ServiceRadius

/-! ### Discrete $p$-center feasibility, optimal value, and monotonicity -/

section PCenter

variable {ι κ R : Type*} [LinearOrder R]

/-- Feasibility predicate for the discrete $p$-center problem on candidate set `J`: `S ⊆ J` has
cardinality `p`. -/
def IsPCenterFeasible (J : Finset κ) (p : ℕ) (S : Finset κ) : Prop :=
  S ⊆ J ∧ S.card = p

theorem isPCenterFeasible_def (J : Finset κ) (p : ℕ) (S : Finset κ) :
    IsPCenterFeasible J p S = (S ⊆ J ∧ S.card = p) := by rfl

@[simp, grind =]
theorem isPCenterFeasible_iff (J : Finset κ) (p : ℕ) (S : Finset κ) :
    IsPCenterFeasible J p S ↔ S ⊆ J ∧ S.card = p := by rfl

/-- Inclusion `S ⊆ J` for a `p`-center feasible set `S`. -/
theorem IsPCenterFeasible.subset {J : Finset κ} {p : ℕ} {S : Finset κ}
    (h : IsPCenterFeasible J p S) : S ⊆ J := h.1

/-- Cardinality `S.card = p` for a `p`-center feasible set `S`. -/
theorem IsPCenterFeasible.card_eq {J : Finset κ} {p : ℕ} {S : Finset κ}
    (h : IsPCenterFeasible J p S) : S.card = p := h.2

/-- If `0 < p`, every `p`-center feasible set `S` is nonempty. -/
theorem IsPCenterFeasible.nonempty {J : Finset κ} {p : ℕ} {S : Finset κ} (hp : 0 < p)
    (h : IsPCenterFeasible J p S) : S.Nonempty :=
  Finset.card_pos.mp (h.2 ▸ hp)

/-- Finset of all `p`-element subsets of `J`. -/
def pCenterFeasibleSets (J : Finset κ) (p : ℕ) : Finset (Finset κ) :=
  Finset.powersetCard p J

theorem pCenterFeasibleSets_def (J : Finset κ) (p : ℕ) :
    pCenterFeasibleSets J p = Finset.powersetCard p J := by rfl

@[simp, grind =]
theorem mem_pCenterFeasibleSets_iff {J : Finset κ} {p : ℕ} {S : Finset κ} :
    S ∈ pCenterFeasibleSets J p ↔ IsPCenterFeasible J p S := by
  rw [pCenterFeasibleSets_def, Finset.mem_powersetCard, isPCenterFeasible_iff]

/-- Whenever `p ≤ J.card`, `pCenterFeasibleSets J p` is nonempty. -/
theorem pCenterFeasibleSets_nonempty {J : Finset κ} {p : ℕ} (hp : p ≤ J.card) :
    (pCenterFeasibleSets J p).Nonempty := by
  obtain ⟨S, hSub, hCard⟩ := Finset.exists_subset_card_eq hp
  exact ⟨S, mem_pCenterFeasibleSets_iff.mpr ⟨hSub, hCard⟩⟩

/-- Existence of a feasible `p`-center subset whenever `p ≤ J.card`. -/
theorem exists_isPCenterFeasible {J : Finset κ} {p : ℕ} (hp : p ≤ J.card) :
    ∃ S, IsPCenterFeasible J p S := by
  obtain ⟨S, hS⟩ := pCenterFeasibleSets_nonempty hp
  exact ⟨S, mem_pCenterFeasibleSets_iff.mp hS⟩

/-- Exact optimal objective value of the discrete $p$-center problem with `0 < p ≤ J.card`. -/
def pCenterOptVal (d : ι → κ → R) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    (p : ℕ) (hp : 0 < p) (hpJ : p ≤ J.card) : R :=
  (pCenterFeasibleSets J p).attach.inf'
    (Finset.attach_nonempty_iff.mpr (pCenterFeasibleSets_nonempty hpJ))
    (fun S ↦ serviceRadius d I hI S.1
      ((mem_pCenterFeasibleSets_iff.mp S.2).nonempty hp))

/-- Every feasible `p`-center solution has service radius at least `pCenterOptVal`. -/
theorem pCenterOptVal_le_serviceRadius (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {p : ℕ} (hp : 0 < p) (hpJ : p ≤ J.card) {S : Finset κ}
    (hS : IsPCenterFeasible J p S) :
    pCenterOptVal d I hI J p hp hpJ ≤ serviceRadius d I hI S (hS.nonempty hp) := by
  unfold pCenterOptVal
  exact Finset.inf'_le _ (Finset.mem_attach _ ⟨S, mem_pCenterFeasibleSets_iff.mpr hS⟩)

/-- `pCenterOptVal` is attained by at least one feasible `p`-center subset `S`. -/
theorem exists_isPCenterFeasible_serviceRadius_eq (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {p : ℕ} (hp : 0 < p) (hpJ : p ≤ J.card) :
    ∃ S, ∃ hS : IsPCenterFeasible J p S,
      serviceRadius d I hI S (hS.nonempty hp) = pCenterOptVal d I hI J p hp hpJ := by
  unfold pCenterOptVal
  obtain ⟨⟨S, hmem⟩, _, hEq⟩ := Finset.exists_mem_eq_inf'
    (Finset.attach_nonempty_iff.mpr (pCenterFeasibleSets_nonempty hpJ))
    (fun T : {T // T ∈ pCenterFeasibleSets J p} ↦
      serviceRadius d I hI T.1 ((mem_pCenterFeasibleSets_iff.mp T.2).nonempty hp))
  exact ⟨S, mem_pCenterFeasibleSets_iff.mp hmem, hEq.symm⟩

/-- Universal lower-bound characterization of `pCenterOptVal`. -/
theorem le_pCenterOptVal_iff (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {p : ℕ} (hp : 0 < p) (hpJ : p ≤ J.card) {r : R} :
    r ≤ pCenterOptVal d I hI J p hp hpJ ↔
      ∀ S, ∀ hS : IsPCenterFeasible J p S, r ≤ serviceRadius d I hI S (hS.nonempty hp) := by
  refine ⟨fun h S hS ↦ le_trans h (pCenterOptVal_le_serviceRadius d hI hp hpJ hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hEq⟩ := exists_isPCenterFeasible_serviceRadius_eq d hI hp hpJ
  rw [← hEq]
  exact h S hS

/-- Monotonicity (antitonicity) of `pCenterOptVal` in `p`: opening more facilities never increases
the optimal $p$-center radius. -/
theorem pCenterOptVal_anti_p (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ J.card) :
    pCenterOptVal d I hI J p₂ (lt_of_lt_of_le hp₁ hp₁₂) hp₂ ≤
      pCenterOptVal d I hI J p₁ hp₁ (le_trans hp₁₂ hp₂) := by
  classical
  obtain ⟨S₁, hS₁, hEq⟩ := exists_isPCenterFeasible_serviceRadius_eq d hI hp₁ (le_trans hp₁₂ hp₂)
  have hDiffCard : p₂ - p₁ ≤ (J \ S₁).card := by
    rw [Finset.card_sdiff_of_subset hS₁.1, hS₁.2]
    omega
  obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hDiffCard
  have hDisj : Disjoint S₁ T :=
    Finset.disjoint_left.mpr fun x hxS hxT ↦ (Finset.mem_sdiff.mp (hTSub hxT)).2 hxS
  let S₂ : Finset κ := S₁ ∪ T
  have hSub₁₂ : S₁ ⊆ S₂ := Finset.subset_union_left
  have hSub₂ : S₂ ⊆ J :=
    Finset.union_subset hS₁.1 (hTSub.trans Finset.sdiff_subset)
  have hCard₂ : S₂.card = p₂ := by
    rw [Finset.card_union_of_disjoint hDisj, hS₁.2, hTCard]
    omega
  have hS₂ : IsPCenterFeasible J p₂ S₂ := ⟨hSub₂, hCard₂⟩
  calc
    pCenterOptVal d I hI J p₂ (lt_of_lt_of_le hp₁ hp₁₂) hp₂
      ≤ serviceRadius d I hI S₂ (hS₂.nonempty (lt_of_lt_of_le hp₁ hp₁₂)) :=
        pCenterOptVal_le_serviceRadius d hI (lt_of_lt_of_le hp₁ hp₁₂) hp₂ hS₂
    _ ≤ serviceRadius d I hI S₁ (hS₁.nonempty hp₁) :=
        serviceRadius_anti_subset d hI (hS₁.nonempty hp₁)
          (hS₂.nonempty (lt_of_lt_of_le hp₁ hp₁₂)) hSub₁₂
    _ = pCenterOptVal d I hI J p₁ hp₁ (le_trans hp₁₂ hp₂) := hEq

/-- If all distances on `I × J` are nonnegative, then `0 ≤ pCenterOptVal`. -/
theorem pCenterOptVal_nonneg [Zero R] {d : ι → κ → R} {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {p : ℕ} (hp : 0 < p) (hpJ : p ≤ J.card)
    (hd : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ d i j) :
    0 ≤ pCenterOptVal d I hI J p hp hpJ := by
  obtain ⟨S, hS, hEq⟩ := exists_isPCenterFeasible_serviceRadius_eq d hI hp hpJ
  rw [← hEq]
  exact serviceRadius_nonneg hI (hS.nonempty hp) fun i hi j hj ↦ hd i hi j (hS.1 hj)

/-- `pCenterOptVal` is always equal to `d i j` for some `(i, j) ∈ I × J`. -/
theorem pCenterOptVal_mem_distImage (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {p : ℕ} (hp : 0 < p) (hpJ : p ≤ J.card) :
    ∃ i ∈ I, ∃ j ∈ J, d i j = pCenterOptVal d I hI J p hp hpJ := by
  obtain ⟨S, hS, hEq⟩ := exists_isPCenterFeasible_serviceRadius_eq d hI hp hpJ
  obtain ⟨i, hi, j, hj, hDist⟩ := exists_mem_serviceRadius_eq d hI (hS.nonempty hp)
  exact ⟨i, hi, j, hS.1 hj, hDist.symm.trans hEq⟩

/-- Optimality predicate for a `p`-center solution `S` on demand set `I` and candidates `J`. -/
def IsPCenterOptimal (d : ι → κ → R) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    (p : ℕ) (hp : 0 < p) (S : Finset κ) : Prop :=
  ∃ hS : IsPCenterFeasible J p S,
    ∀ S', ∀ hS' : IsPCenterFeasible J p S',
      serviceRadius d I hI S (hS.nonempty hp) ≤ serviceRadius d I hI S' (hS'.nonempty hp)

theorem isPCenterOptimal_def (d : ι → κ → R) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    (p : ℕ) (hp : 0 < p) (S : Finset κ) :
    IsPCenterOptimal d I hI J p hp S =
      (∃ hS : IsPCenterFeasible J p S,
        ∀ S', ∀ hS' : IsPCenterFeasible J p S',
          serviceRadius d I hI S (hS.nonempty hp) ≤
            serviceRadius d I hI S' (hS'.nonempty hp)) := by rfl

@[simp, grind =]
theorem isPCenterOptimal_iff (d : ι → κ → R) (I : Finset ι) (hI : I.Nonempty) (J : Finset κ)
    (p : ℕ) (hp : 0 < p) (S : Finset κ) :
    IsPCenterOptimal d I hI J p hp S ↔
      ∃ hS : IsPCenterFeasible J p S,
        ∀ S', ∀ hS' : IsPCenterFeasible J p S',
          serviceRadius d I hI S (hS.nonempty hp) ≤
            serviceRadius d I hI S' (hS'.nonempty hp) := by rfl

/-- Characterization of `p`-center optimality via equality with `pCenterOptVal`. -/
theorem isPCenterOptimal_iff_eq_pCenterOptVal (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {p : ℕ} (hp : 0 < p) (hpJ : p ≤ J.card) (S : Finset κ) :
    IsPCenterOptimal d I hI J p hp S ↔
      ∃ hS : IsPCenterFeasible J p S,
        serviceRadius d I hI S (hS.nonempty hp) = pCenterOptVal d I hI J p hp hpJ := by
  constructor
  · rintro ⟨hS, hMin⟩
    refine ⟨hS, le_antisymm ?_ (pCenterOptVal_le_serviceRadius d hI hp hpJ hS)⟩
    obtain ⟨S', hS', hEq'⟩ := exists_isPCenterFeasible_serviceRadius_eq d hI hp hpJ
    exact hEq' ▸ hMin S' hS'
  · rintro ⟨hS, hEq⟩
    exact ⟨hS, fun S' hS' ↦ hEq ▸ pCenterOptVal_le_serviceRadius d hI hp hpJ hS'⟩

/-- Every instance with `0 < p ≤ J.card` admits an optimal `p`-center solution. -/
theorem exists_isPCenterOptimal (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {p : ℕ} (hp : 0 < p) (hpJ : p ≤ J.card) :
    ∃ S, IsPCenterOptimal d I hI J p hp S := by
  obtain ⟨S, hS, hEq⟩ := exists_isPCenterFeasible_serviceRadius_eq d hI hp hpJ
  exact ⟨S, (isPCenterOptimal_iff_eq_pCenterOptVal d hI hp hpJ S).mpr ⟨hS, hEq⟩⟩

end PCenter

/-! ### Distinct distance enumeration and telescoping identities -/

section DistinctDistances

variable {ι κ R : Type*} [LinearOrder R]

/-- Finset of all distinct distances `{d i j | i ∈ I, j ∈ J}`. -/
def distFinset (d : ι → κ → R) (I : Finset ι) (J : Finset κ) : Finset R :=
  (I ×ˢ J).image (fun p ↦ d p.1 p.2)

theorem distFinset_def (d : ι → κ → R) (I : Finset ι) (J : Finset κ) :
    distFinset d I J = (I ×ˢ J).image (fun p ↦ d p.1 p.2) := by rfl

@[simp, grind =]
theorem mem_distFinset_iff {d : ι → κ → R} {I : Finset ι} {J : Finset κ} {r : R} :
    r ∈ distFinset d I J ↔ ∃ i ∈ I, ∃ j ∈ J, d i j = r := by
  rw [distFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, h⟩
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact ⟨i, hi, j, hj, h⟩
  · rintro ⟨i, hi, j, hj, h⟩
    exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, h⟩

/-- Whenever `I` and `J` are nonempty, `distFinset d I J` is nonempty. -/
theorem distFinset_nonempty (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} (hJ : J.Nonempty) : (distFinset d I J).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := hJ
  exact ⟨d i j, mem_distFinset_iff.mpr ⟨i, hi, j, hj, rfl⟩⟩

/-- Strictly increasing enumeration `D_0 < D_1 < ⋯ < D_{K-1}` of `distFinset d I J`. -/
def distOrderEmb (d : ι → κ → R) (I : Finset ι) (J : Finset κ) :
    Fin (distFinset d I J).card ↪o R :=
  (distFinset d I J).orderEmbOfFin rfl

theorem distOrderEmb_mem (d : ι → κ → R) (I : Finset ι) (J : Finset κ)
    (k : Fin (distFinset d I J).card) :
    distOrderEmb d I J k ∈ distFinset d I J :=
  Finset.orderEmbOfFin_mem (distFinset d I J) rfl k

/-- Strictly increasing order embedding property of `distOrderEmb`. -/
theorem distOrderEmb_strictMono (d : ι → κ → R) (I : Finset ι) (J : Finset κ) :
    StrictMono (distOrderEmb d I J) :=
  (distOrderEmb d I J).strictMono

/-- Every distance in `distFinset d I J` equals `distOrderEmb d I J k` for some index `k`. -/
theorem exists_distOrderEmb_eq {d : ι → κ → R} {I : Finset ι} {J : Finset κ} {r : R}
    (hr : r ∈ distFinset d I J) :
    ∃ k : Fin (distFinset d I J).card, distOrderEmb d I J k = r := by
  have hRange : Set.range (distOrderEmb d I J) = (distFinset d I J : Set R) :=
    Finset.range_orderEmbOfFin (distFinset d I J) rfl
  have hrMem : r ∈ Set.range (distOrderEmb d I J) := hRange ▸ hr
  exact hrMem

/-- Every `serviceRadius` equals `distOrderEmb d I J k` for some index `k`. -/
theorem exists_distOrderEmb_eq_serviceRadius (d : ι → κ → R) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {S : Finset κ} (hS : S.Nonempty) (hSub : S ⊆ J) :
    ∃ k : Fin (distFinset d I J).card,
      distOrderEmb d I J k = serviceRadius d I hI S hS := by
  obtain ⟨i, hi, j, hj, hEq⟩ := exists_mem_serviceRadius_eq d hI hS
  exact exists_distOrderEmb_eq (mem_distFinset_iff.mpr ⟨i, hi, j, hSub hj, hEq.symm⟩)

/-- Previous distinct distance `D_{k-1}` with `D_0 := 0` (`prevDist d I J 0 = 0`). -/
def prevDist [Zero R] (d : ι → κ → R) (I : Finset ι) (J : Finset κ)
    (k : Fin (distFinset d I J).card) : R :=
  if hk : k.1 = 0 then 0 else distOrderEmb d I J ⟨k.1 - 1, by omega⟩

theorem prevDist_def [Zero R] (d : ι → κ → R) (I : Finset ι) (J : Finset κ)
    (k : Fin (distFinset d I J).card) :
    prevDist d I J k =
      if hk : k.1 = 0 then 0 else distOrderEmb d I J ⟨k.1 - 1, by omega⟩ := by rfl

@[simp]
theorem prevDist_zero [Zero R] (d : ι → κ → R) (I : Finset ι) (J : Finset κ)
    (hPos : 0 < (distFinset d I J).card) :
    prevDist d I J ⟨0, hPos⟩ = 0 := by
  simp [prevDist]

@[simp]
theorem prevDist_succ [Zero R] (d : ι → κ → R) (I : Finset ι) (J : Finset κ)
    {k : ℕ} (hk : k + 1 < (distFinset d I J).card) :
    prevDist d I J ⟨k + 1, hk⟩ = distOrderEmb d I J ⟨k, by omega⟩ := by
  simp [prevDist]

/-- When distances on `I × J` are nonnegative, `prevDist d I J k ≤ distOrderEmb d I J k`. -/
theorem prevDist_le_distOrderEmb [Zero R] {d : ι → κ → R} {I : Finset ι} {J : Finset κ}
    (hd : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ d i j) (k : Fin (distFinset d I J).card) :
    prevDist d I J k ≤ distOrderEmb d I J k := by
  by_cases hk : k.1 = 0
  · simp only [prevDist, hk, ↓reduceDIte]
    obtain ⟨i, hi, j, hj, hEq⟩ := mem_distFinset_iff.mp (distOrderEmb_mem d I J k)
    exact hEq ▸ hd i hi j hj
  · simp only [prevDist, hk, ↓reduceDIte]
    exact (distOrderEmb_strictMono d I J).monotone (Fin.mk_le_mk.mpr (by omega))

/-- For any customer `i`, the finset of distinct distance indices attained by `(i, j)` for
`j ∈ J`. -/
def custDistIndices (d : ι → κ → R) (I : Finset ι) (J : Finset κ) (i : ι) :
    Finset (Fin (distFinset d I J).card) :=
  Finset.univ.filter (fun k ↦ ∃ j ∈ J, d i j = distOrderEmb d I J k)

theorem custDistIndices_def (d : ι → κ → R) (I : Finset ι) (J : Finset κ) (i : ι) :
    custDistIndices d I J i =
      Finset.univ.filter (fun k ↦ ∃ j ∈ J, d i j = distOrderEmb d I J k) := by rfl

@[simp, grind =]
theorem mem_custDistIndices_iff {d : ι → κ → R} {I : Finset ι} {J : Finset κ} {i : ι}
    {k : Fin (distFinset d I J).card} :
    k ∈ custDistIndices d I J i ↔ ∃ j ∈ J, d i j = distOrderEmb d I J k := by
  simp [custDistIndices]

section Telescoping

variable [AddCommGroup R]

/-- Telescoping sum over `Icc k₁ k₂`:
`prevDist k₁ + ∑_{k ∈ [k₁, k₂]} (D_k - D_{k-1}) = D_{k₂}`. -/
theorem prevDist_add_sum_sub_eq_distOrderEmb (d : ι → κ → R) (I : Finset ι) (J : Finset κ)
    {k₁ k₂ : Fin (distFinset d I J).card} (h₁₂ : k₁ ≤ k₂) :
    prevDist d I J k₁ +
        ∑ k ∈ Finset.Icc k₁ k₂, (distOrderEmb d I J k - prevDist d I J k) =
      distOrderEmb d I J k₂ := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k₂.1 = k₁.1 + m := ⟨k₂.1 - k₁.1, by omega⟩
  induction m generalizing k₂ with
  | zero =>
    have hkEq : k₂ = k₁ := Fin.ext (by omega)
    subst hkEq
    simp
  | succ m ih =>
    have hk2Pos : 0 < k₂.1 := by omega
    let prev : Fin (distFinset d I J).card := ⟨k₂.1 - 1, by omega⟩
    have h₁Prev : k₁ ≤ prev := Fin.mk_le_mk.mpr (by omega)
    have hIcc : Finset.Icc k₁ k₂ = insert k₂ (Finset.Icc k₁ prev) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Fin.ext_iff, Fin.le_def, prev]
      omega
    have hk₂NotMem : k₂ ∉ Finset.Icc k₁ prev := by
      simp only [Finset.mem_Icc, not_and, Fin.le_def, prev]
      intro _; omega
    rw [hIcc, Finset.sum_insert hk₂NotMem]
    have hIH := ih h₁Prev (by simp [prev]; omega)
    have hPrevEq : prevDist d I J k₂ = distOrderEmb d I J prev := by
      simp only [prevDist, prev]
      split_ifs with h0
      · omega
      · rfl
    calc
      prevDist d I J k₁ +
          ((distOrderEmb d I J k₂ - prevDist d I J k₂) +
            ∑ k ∈ Finset.Icc k₁ prev, (distOrderEmb d I J k - prevDist d I J k))
        = (prevDist d I J k₁ +
            ∑ k ∈ Finset.Icc k₁ prev, (distOrderEmb d I J k - prevDist d I J k)) +
          (distOrderEmb d I J k₂ - prevDist d I J k₂) := by abel
      _ = distOrderEmb d I J prev + (distOrderEmb d I J k₂ - distOrderEmb d I J prev) := by
          rw [hIH, hPrevEq]
      _ = distOrderEmb d I J k₂ := by abel

/-- Telescoping sum over `Ioc k₁ k₂`: `D_{k₁} + ∑_{k ∈ (k₁, k₂]} (D_k - D_{k-1}) = D_{k₂}`. -/
theorem distOrderEmb_add_sum_Ioc_eq (d : ι → κ → R) (I : Finset ι) (J : Finset κ)
    {k₁ k₂ : Fin (distFinset d I J).card} (h₁₂ : k₁ ≤ k₂) :
    distOrderEmb d I J k₁ +
        ∑ k ∈ Finset.Ioc k₁ k₂, (distOrderEmb d I J k - prevDist d I J k) =
      distOrderEmb d I J k₂ := by
  have hSplit : Finset.Icc k₁ k₂ = insert k₁ (Finset.Ioc k₁ k₂) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc, Fin.ext_iff]
    omega
  have hk₁NotMem : k₁ ∉ Finset.Ioc k₁ k₂ := by simp
  have hBase := prevDist_add_sum_sub_eq_distOrderEmb d I J h₁₂
  rw [hSplit, Finset.sum_insert hk₁NotMem] at hBase
  calc
    distOrderEmb d I J k₁ +
        ∑ k ∈ Finset.Ioc k₁ k₂, (distOrderEmb d I J k - prevDist d I J k)
      = prevDist d I J k₁ +
          ((distOrderEmb d I J k₁ - prevDist d I J k₁) +
            ∑ k ∈ Finset.Ioc k₁ k₂, (distOrderEmb d I J k - prevDist d I J k)) := by abel
    _ = distOrderEmb d I J k₂ := hBase

end Telescoping

end DistinctDistances

/-! ### Non-vacuity and sharpness check -/

section Benchmark

private def benchmarkDist : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 0
  | 0, 1 => 20
  | 0, 2 => 15
  | 1, 0 => 20
  | 1, 1 => 0
  | 1, 2 => 15

/-- Concrete `Fin 2 × Fin 3` distance matrix witnessing strict budget antitonicity
`pCenterOptVal(2) < pCenterOptVal(1)` and distinct-distance cardinality `3`. -/
theorem exists_strict_pCenterOptVal_antitone :
    ∃ d : Fin 2 → Fin 3 → ℝ,
      (∀ i j, 0 ≤ d i j) ∧
      pCenterOptVal d Finset.univ Finset.univ_nonempty Finset.univ 2 (by decide) (by decide) = 0 ∧
      pCenterOptVal d Finset.univ Finset.univ_nonempty Finset.univ 1 (by decide) (by decide) = 15 ∧
      (distFinset d Finset.univ Finset.univ).card = 3 := by
  refine ⟨benchmarkDist, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [benchmarkDist]
  · refine le_antisymm ?_ (pCenterOptVal_nonneg Finset.univ_nonempty (by decide) (by decide) ?_)
    · have hFeas : IsPCenterFeasible Finset.univ 2 ({0, 1} : Finset (Fin 3)) := by
        simp [isPCenterFeasible_iff]
      have hLe := pCenterOptVal_le_serviceRadius benchmarkDist Finset.univ_nonempty
        (by decide) (by decide) hFeas
      have hRad :
          serviceRadius benchmarkDist Finset.univ Finset.univ_nonempty ({0, 1} : Finset (Fin 3))
            (hFeas.nonempty (by decide)) = 0 := by
        refine le_antisymm ?_ (serviceRadius_nonneg Finset.univ_nonempty _ ?_)
        · rw [serviceRadius_le_iff]
          intro i _
          fin_cases i
          · exact ⟨0, by simp, by simp [benchmarkDist]⟩
          · exact ⟨1, by simp, by simp [benchmarkDist]⟩
        · intro i _ j _; fin_cases i <;> fin_cases j <;> simp [benchmarkDist]
      linarith
    · intro i _ j _; fin_cases i <;> fin_cases j <;> simp [benchmarkDist]
  · apply le_antisymm
    · have hFeas : IsPCenterFeasible Finset.univ 1 ({2} : Finset (Fin 3)) := by
        simp [isPCenterFeasible_iff]
      have hLe := pCenterOptVal_le_serviceRadius benchmarkDist Finset.univ_nonempty
        (by decide) (by decide) hFeas
      have hRad :
          serviceRadius benchmarkDist Finset.univ Finset.univ_nonempty ({2} : Finset (Fin 3))
            (hFeas.nonempty (by decide)) ≤ 15 := by
        rw [serviceRadius_le_iff]
        intro i _
        fin_cases i <;> exact ⟨2, by simp, by simp [benchmarkDist]⟩
      exact le_trans hLe hRad
    · rw [le_pCenterOptVal_iff]
      intro S hS
      obtain ⟨j, hCard1⟩ := Finset.card_eq_one.mp hS.2
      rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty
        (hS.nonempty (by decide)) (Finset.singleton_nonempty j) hCard1]
      fin_cases j
      · have h1 := assignedDist_le_serviceRadius (d := benchmarkDist) Finset.univ_nonempty
          (Finset.singleton_nonempty (0 : Fin 3)) (Finset.mem_univ (1 : Fin 2))
        simp only [assignedDist_def, benchmarkDist, Finset.inf'_singleton] at h1
        exact le_trans (by norm_num) h1
      · have h0 := assignedDist_le_serviceRadius (d := benchmarkDist) Finset.univ_nonempty
          (Finset.singleton_nonempty (1 : Fin 3)) (Finset.mem_univ (0 : Fin 2))
        simp only [assignedDist_def, benchmarkDist, Finset.inf'_singleton] at h0
        exact le_trans (by norm_num) h0
      · have h0 := assignedDist_le_serviceRadius (d := benchmarkDist) Finset.univ_nonempty
          (Finset.singleton_nonempty (2 : Fin 3)) (Finset.mem_univ (0 : Fin 2))
        simp only [assignedDist_def, benchmarkDist, Finset.inf'_singleton] at h0
        exact h0
  · have hDist : distFinset benchmarkDist Finset.univ Finset.univ = {0, 15, 20} := by
      ext x
      simp only [mem_distFinset_iff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, j, rfl⟩
        fin_cases i <;> fin_cases j <;> simp [benchmarkDist]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, 0, rfl⟩
        · exact ⟨0, 2, rfl⟩
        · exact ⟨0, 1, rfl⟩
    rw [hDist]
    norm_num

end Benchmark

end Optimization.DiscreteCenter
