module

public import PaperLib.MeasureTheory.Measure.DiracCombination
public import PaperLib.Topology.Constructions.Sym.Incidence

import PaperLib.Topology.Constructions.Sym.Basic
import TauCeti.Data.Finsupp.Multiset

/-!
# Effective Zero-Cycles, Counting Measures, and Local Stability on Symmetric Powers

This module bridges the quotient-topological symmetric power `Sym α d` with the additive monoid
`α →₀ ℕ` of effective zero-cycles and finite integer-weighted Dirac counting measures on `α`.

1. **Effective zero-cycles (`α →₀ ℕ`)**: total degree `PaperLib.ZeroCycle.degree`,
   decidability-free subset restriction `PaperLib.ZeroCycle.restrict`, and finite counting measure
   `PaperLib.ZeroCycle.countingMeasure` built from `MeasureTheory.weightedDiracFinsetSum`, with
   algebraic, support, evaluation, Lebesgue and Bochner integration, and pushforward APIs.
2. **Equivalence `Sym α d ≃ {Z : α →₀ ℕ // PaperLib.ZeroCycle.degree Z = d}`**: decidability-free
   `PaperLib.Sym.toZeroCycle` and `PaperLib.Sym.symEquivZeroCycle`, identifying `Sym.ofFn f` with
   `∑ i, Finsupp.single (f i) 1` and `PaperLib.Sym.hitCount S s` with
   `PaperLib.ZeroCycle.degree (PaperLib.ZeroCycle.restrict S (PaperLib.Sym.toZeroCycle s))`.
3. **Weak continuity, local degree stability, and open-restriction closedness**:
   - `PaperLib.Sym.countingMeasure s := PaperLib.ZeroCycle.countingMeasure (toZeroCycle s)`
     satisfies `∫ x, φ x ∂countingMeasure (Sym.ofFn f) = ∑ i, φ (f i)` and yields continuous
     test-function integrals on `Sym α d` (for continuous Banach-valued maps, `C(α, ℝ)`, and
     `α →ᵇ ℝ`).
   - Whenever `Disjoint (frontier B) ((PaperLib.Sym.toZeroCycle s).support : Set α)`,
     `t ↦ PaperLib.Sym.hitCount B t` (equivalently
     `t ↦ PaperLib.ZeroCycle.degree (PaperLib.ZeroCycle.restrict B (toZeroCycle t))`) is constant
     on an open neighborhood of `s`.
   - Over any Hausdorff space `α` and open set `U : Set α`, the equality locus
     `{p : Sym α d₁ × Sym α d₂ | PaperLib.ZeroCycle.restrict U (toZeroCycle p.1) =
     PaperLib.ZeroCycle.restrict U (toZeroCycle p.2)}` is closed in `Sym α d₁ × Sym α d₂`.
4. **Domain-authentic witnesses**: cycle evaluation on `ℤ`, weak convergence in `Sym ℝ 1`, and
   sharpness counterexamples on `ℝ` for non-open `U = {0}` and frontier hits in `Set.Ici 0`.

## Main declarations

- **Effective zero-cycle degree & restriction**: `PaperLib.ZeroCycle.degree`,
  `PaperLib.ZeroCycle.degree_def`, `PaperLib.ZeroCycle.degree_zero`,
  `PaperLib.ZeroCycle.degree_single`, `PaperLib.ZeroCycle.degree_add`,
  `PaperLib.ZeroCycle.degree_finset_sum`, `PaperLib.ZeroCycle.degree_eq_zero_iff`,
  `PaperLib.ZeroCycle.card_toMultiset`, `PaperLib.ZeroCycle.restrict`,
  `PaperLib.ZeroCycle.restrict_def`, `PaperLib.ZeroCycle.restrict_apply`,
  `PaperLib.ZeroCycle.support_restrict`, `PaperLib.ZeroCycle.restrict_add`,
  `PaperLib.ZeroCycle.restrict_empty`, `PaperLib.ZeroCycle.restrict_univ`,
  `PaperLib.ZeroCycle.degree_restrict_add_compl`, `PaperLib.ZeroCycle.restrict_eq_zero_iff`,
  `PaperLib.ZeroCycle.restrict_eq_self_iff`.
- **Counting measures of effective zero-cycles**: `PaperLib.ZeroCycle.countingMeasure`,
  `PaperLib.ZeroCycle.countingMeasure_def`,
  `PaperLib.ZeroCycle.instIsFiniteMeasureCountingMeasure`,
  `PaperLib.ZeroCycle.countingMeasure_zero`, `PaperLib.ZeroCycle.countingMeasure_single`,
  `PaperLib.ZeroCycle.countingMeasure_add`, `PaperLib.ZeroCycle.countingMeasure_apply`,
  `PaperLib.ZeroCycle.countingMeasure_univ`, `PaperLib.ZeroCycle.lintegral_countingMeasure'`,
  `PaperLib.ZeroCycle.lintegral_countingMeasure`, `PaperLib.ZeroCycle.integral_countingMeasure'`,
  `PaperLib.ZeroCycle.integral_countingMeasure`, `PaperLib.ZeroCycle.map_countingMeasure`.
- **Equivalence with symmetric powers**: `PaperLib.Sym.toZeroCycle`,
  `PaperLib.Sym.toZeroCycle_def`, `PaperLib.Sym.toZeroCycle_apply`,
  `PaperLib.Sym.mem_support_toZeroCycle`, `PaperLib.Sym.degree_toZeroCycle`,
  `PaperLib.Sym.toZeroCycle_injective`, `PaperLib.Sym.toZeroCycle_ofFn`,
  `PaperLib.Sym.toZeroCycle_map`, `PaperLib.Sym.hitCount_eq_degree_restrict`,
  `PaperLib.Sym.symEquivZeroCycle`, `PaperLib.Sym.symEquivZeroCycle_def`,
  `PaperLib.Sym.coe_symEquivZeroCycle_apply`, `PaperLib.Sym.coe_symEquivZeroCycle_symm_apply`,
  `PaperLib.Sym.toZeroCycle_symEquivZeroCycle_symm`,
  `PaperLib.Sym.symEquivZeroCycle_symm_toZeroCycle`.
- **Counting measures & weak continuity on `Sym α d`**: `PaperLib.Sym.countingMeasure`,
  `PaperLib.Sym.countingMeasure_def`, `PaperLib.Sym.countingMeasure_ofFn`,
  `PaperLib.Sym.countingMeasure_apply`, `PaperLib.Sym.integral_countingMeasure_ofFn'`,
  `PaperLib.Sym.integral_countingMeasure_ofFn`,
  `PaperLib.Sym.continuous_integral_countingMeasure`,
  `PaperLib.Sym.continuous_integral_countingMeasure_of_measurableSingleton`,
  `PaperLib.Sym.continuous_integral_countingMeasure_continuousMap`,
  `PaperLib.Sym.continuous_integral_countingMeasure_boundedContinuousFunction`,
  `PaperLib.Sym.tendsto_integral_countingMeasure`,
  `PaperLib.Sym.tendsto_integral_countingMeasure_continuousMap`,
  `PaperLib.Sym.tendsto_integral_countingMeasure_boundedContinuousFunction`.
- **Local stability, closedness, and witnesses**:
  `PaperLib.Sym.disjoint_frontier_support_toZeroCycle_iff`,
  `PaperLib.Sym.exists_isOpen_mem_forall_hitCount_eq`,
  `PaperLib.Sym.eventually_hitCount_eq_nhds`,
  `PaperLib.Sym.eventually_degree_restrict_eq_nhds`,
  `PaperLib.Sym.isClosed_setOf_restrict_toZeroCycle_eq`,
  `PaperLib.Sym.toZeroCycle_ofFn_int_zero_zero_one`,
  `PaperLib.Sym.tendsto_integral_countingMeasure_inv_succ_real`,
  `PaperLib.Sym.not_isClosed_setOf_restrict_singleton_zero_real`,
  `PaperLib.Sym.not_eventually_hitCount_Ici_zero_real`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

/-! ### Effective zero-cycles on `α →₀ ℕ` -/

namespace PaperLib.ZeroCycle

section DegreeAndRestrict

variable {α β : Type*}

/-- The total degree of an effective zero-cycle `Z : α →₀ ℕ`, given by the sum of its
multiplicities. -/
def degree (Z : α →₀ ℕ) : ℕ := Z.sum fun _ n ↦ n

/-- Definitional unfolding of `PaperLib.ZeroCycle.degree`. -/
theorem degree_def (Z : α →₀ ℕ) : degree Z = Z.sum fun _ n ↦ n := by rfl

/-- `PaperLib.ZeroCycle.degree` agrees definitionally with `Finsupp.degree` on `α →₀ ℕ`. -/
theorem degree_eq_finsupp_degree (Z : α →₀ ℕ) : degree Z = Finsupp.degree Z := by rfl

@[simp, grind =]
theorem degree_zero : degree (0 : α →₀ ℕ) = 0 := by
  rw [degree_def]; exact Finsupp.sum_zero_index

@[simp, grind =]
theorem degree_single (a : α) (n : ℕ) : degree (Finsupp.single a n) = n := by
  rw [degree_def]; exact Finsupp.sum_single_index rfl

@[simp, grind =]
theorem degree_add (Z₁ Z₂ : α →₀ ℕ) : degree (Z₁ + Z₂) = degree Z₁ + degree Z₂ := by
  rw [degree_def, degree_def, degree_def]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp]
theorem degree_nsmul (k : ℕ) (Z : α →₀ ℕ) : degree (k • Z) = k * degree Z := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, degree_add, ih, Nat.succ_mul]

/-- Total degree commutes with finite sums of effective zero-cycles. -/
theorem degree_finset_sum {ι : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) :
    degree (∑ i ∈ s, f i) = ∑ i ∈ s, degree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, degree_add, ih, Finset.sum_insert hi]

@[simp, grind =]
theorem degree_eq_zero_iff (Z : α →₀ ℕ) : degree Z = 0 ↔ Z = 0 := by
  rw [degree_eq_finsupp_degree]; exact Finsupp.degree_eq_zero_iff Z

/-- Every pointwise multiplicity of an effective zero-cycle is bounded above by its degree. -/
theorem apply_le_degree (Z : α →₀ ℕ) (a : α) : Z a ≤ degree Z := by
  rw [degree_eq_finsupp_degree]; exact Finsupp.le_degree a Z

/-- Total degree is monotone with respect to the pointwise order on `α →₀ ℕ`. -/
theorem degree_mono {Z₁ Z₂ : α →₀ ℕ} (h : Z₁ ≤ Z₂) : degree Z₁ ≤ degree Z₂ := by
  rw [degree_eq_finsupp_degree, degree_eq_finsupp_degree]; exact Finsupp.degree_mono h

@[simp]
theorem degree_mapDomain (f : α → β) (Z : α →₀ ℕ) : degree (Z.mapDomain f) = degree Z := by
  rw [degree_eq_finsupp_degree, degree_eq_finsupp_degree]; exact Finsupp.degree_mapDomain f Z

/-- The multiset cardinality of `Finsupp.toMultiset Z` equals `PaperLib.ZeroCycle.degree Z`. -/
theorem card_toMultiset (Z : α →₀ ℕ) : Multiset.card (Finsupp.toMultiset Z) = degree Z := by
  rw [degree_eq_finsupp_degree]; exact Finsupp.card_toMultiset Z

/-- Restrict an effective zero-cycle `Z : α →₀ ℕ` to a subset `S : Set α` by retaining
multiplicities on `S` and setting them to `0` outside `S`, without requiring decidability of
membership in `S`. -/
noncomputable def restrict (S : Set α) (Z : α →₀ ℕ) : α →₀ ℕ := by
  classical exact Z.filter (· ∈ S)

/-- Definitional unfolding of `PaperLib.ZeroCycle.restrict`. -/
theorem restrict_def (S : Set α) (Z : α →₀ ℕ) :
    restrict S Z = by classical exact Z.filter (· ∈ S) := by rfl

@[simp, grind =]
theorem restrict_apply (S : Set α) (Z : α →₀ ℕ) (a : α) :
    restrict S Z a = Set.indicator S Z a := by
  classical rw [restrict_def, Finsupp.filter_apply, Set.indicator_apply]

/-- On a point `a ∈ S`, `PaperLib.ZeroCycle.restrict S Z` agrees with `Z`. -/
theorem restrict_apply_of_mem {S : Set α} {a : α} (ha : a ∈ S) (Z : α →₀ ℕ) :
    restrict S Z a = Z a := by rw [restrict_apply, Set.indicator_of_mem ha]

/-- On a point `a ∉ S`, `PaperLib.ZeroCycle.restrict S Z` vanishes. -/
theorem restrict_apply_of_notMem {S : Set α} {a : α} (ha : a ∉ S) (Z : α →₀ ℕ) :
    restrict S Z a = 0 := by rw [restrict_apply, Set.indicator_of_notMem ha]

/-- When membership in `S` is decidable, `PaperLib.ZeroCycle.restrict S Z a` evaluates via `if`. -/
theorem restrict_apply_ite (S : Set α) [DecidablePred (· ∈ S)] (Z : α →₀ ℕ) (a : α) :
    restrict S Z a = if a ∈ S then Z a else 0 := by rw [restrict_apply, Set.indicator_apply]

/-- As a function `α → ℕ`, `PaperLib.ZeroCycle.restrict S Z` is `Set.indicator S Z`. -/
theorem coe_restrict (S : Set α) (Z : α →₀ ℕ) : ⇑(restrict S Z) = Set.indicator S Z :=
  funext (restrict_apply S Z)

/-- Support membership characterization for `PaperLib.ZeroCycle.restrict S Z`. -/
theorem mem_support_restrict (S : Set α) (Z : α →₀ ℕ) (a : α) :
    a ∈ (restrict S Z).support ↔ a ∈ Z.support ∧ a ∈ S := by
  classical rw [restrict_def, Finsupp.support_filter, Finset.mem_filter]

@[simp]
theorem support_restrict (S : Set α) [DecidablePred (· ∈ S)] (Z : α →₀ ℕ) :
    (restrict S Z).support = Z.support.filter (· ∈ S) := by
  ext a; rw [mem_support_restrict, Finset.mem_filter]

/-- As a set, the support of `PaperLib.ZeroCycle.restrict S Z` is `(Z.support : Set α) ∩ S`. -/
theorem coe_support_restrict (S : Set α) (Z : α →₀ ℕ) :
    ((restrict S Z).support : Set α) = (Z.support : Set α) ∩ S := by
  ext a; simp only [Finset.mem_coe, mem_support_restrict, Set.mem_inter_iff]

@[simp]
theorem restrict_zero (S : Set α) : restrict S (0 : α →₀ ℕ) = 0 := by ext a; simp

@[simp]
theorem restrict_add (S : Set α) (Z₁ Z₂ : α →₀ ℕ) :
    restrict S (Z₁ + Z₂) = restrict S Z₁ + restrict S Z₂ := by
  ext a; by_cases ha : a ∈ S <;> simp [ha]

@[simp]
theorem restrict_empty (Z : α →₀ ℕ) : restrict (∅ : Set α) Z = 0 := by ext a; simp

@[simp]
theorem restrict_univ (Z : α →₀ ℕ) : restrict (Set.univ : Set α) Z = Z := by ext a; simp

/-- Restricting a single point `a ∈ S` to `S` leaves it unchanged. -/
theorem restrict_single_of_mem {S : Set α} {a : α} (ha : a ∈ S) (n : ℕ) :
    restrict S (Finsupp.single a n) = Finsupp.single a n := by
  ext x; by_cases hx : x = a <;> simp [hx, ha]

/-- Restricting a single point `a ∉ S` to `S` yields the zero cycle. -/
theorem restrict_single_of_notMem {S : Set α} {a : α} (ha : a ∉ S) (n : ℕ) :
    restrict S (Finsupp.single a n) = 0 := by
  ext x; by_cases hx : x = a <;> simp [hx, ha]

/-- Iterated subset restriction is restriction to the intersection. -/
theorem restrict_restrict (S T : Set α) (Z : α →₀ ℕ) :
    restrict S (restrict T Z) = restrict (S ∩ T) Z := by
  ext a; by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [hS, hT]

/-- Restricting first to `T` and then to a subset `S ⊆ T` coincides with restricting to `S`. -/
theorem restrict_restrict_of_subset {S T : Set α} (h : S ⊆ T) (Z : α →₀ ℕ) :
    restrict S (restrict T Z) = restrict S Z := by rw [restrict_restrict, Set.inter_eq_left.mpr h]

/-- An effective zero-cycle decomposes as the sum of its restrictions to `S` and `Sᶜ`. -/
theorem restrict_add_compl (S : Set α) (Z : α →₀ ℕ) : restrict S Z + restrict Sᶜ Z = Z := by
  ext a; by_cases ha : a ∈ S <;> simp [ha]

/-- The degrees of the restrictions of `Z` to `S` and `Sᶜ` sum to
`PaperLib.ZeroCycle.degree Z`. -/
theorem degree_restrict_add_compl (S : Set α) (Z : α →₀ ℕ) :
    degree (restrict S Z) + degree (restrict Sᶜ Z) = degree Z := by
  rw [← degree_add, restrict_add_compl]

/-- Restricting an effective zero-cycle to a subset produces a pointwise smaller cycle. -/
theorem restrict_le (S : Set α) (Z : α →₀ ℕ) : restrict S Z ≤ Z := by
  intro a; by_cases ha : a ∈ S <;> simp [ha]

/-- Subset restriction is monotone with respect to subset inclusion. -/
theorem restrict_mono {S T : Set α} (h : S ⊆ T) (Z : α →₀ ℕ) : restrict S Z ≤ restrict T Z :=
  fun a ↦ by simpa only [restrict_apply] using
    Set.indicator_le_indicator_of_subset h (fun _ ↦ Nat.zero_le _) a

/-- The degree of a restricted effective zero-cycle is monotone with respect to subset inclusion. -/
theorem degree_restrict_mono {S T : Set α} (h : S ⊆ T) (Z : α →₀ ℕ) :
    degree (restrict S Z) ≤ degree (restrict T Z) := degree_mono (restrict_mono h Z)

/-- The restriction of `Z` to `S` vanishes iff the support of `Z` is disjoint from `S`. -/
theorem restrict_eq_zero_iff (S : Set α) (Z : α →₀ ℕ) :
    restrict S Z = 0 ↔ Disjoint (Z.support : Set α) S := by
  rw [Set.disjoint_left]
  refine ⟨fun h a haZ haS ↦ (Finsupp.mem_support_iff.mp haZ) ?_, fun h ↦ ?_⟩
  · have h0 : restrict S Z a = 0 := by rw [h]; rfl
    rwa [restrict_apply_of_mem haS] at h0
  · ext a
    by_cases haS : a ∈ S
    · rw [restrict_apply_of_mem haS, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      exact h (Finsupp.mem_support_iff.mpr hne) haS
    · simp [haS]

/-- The restriction of `Z` to `S` equals `Z` if and only if the support of `Z` lies in `S`. -/
theorem restrict_eq_self_iff (S : Set α) (Z : α →₀ ℕ) :
    restrict S Z = Z ↔ (Z.support : Set α) ⊆ S := by
  refine ⟨fun h a haZ ↦ ?_, fun h ↦ ?_⟩
  · by_contra haS
    have h0 : Z a = 0 := by
      have := DFunLike.congr_fun h a
      rw [restrict_apply_of_notMem haS] at this
      exact this.symm
    exact (Finsupp.mem_support_iff.mp haZ) h0
  · ext a
    by_cases haZ : a ∈ Z.support
    · rw [restrict_apply_of_mem (h haZ)]
    · have h0 : Z a = 0 := Finsupp.notMem_support_iff.mp haZ
      by_cases haS : a ∈ S <;> simp [haS, h0]

end DegreeAndRestrict

/-! ### Counting measures of effective zero-cycles -/

section CountingMeasure

variable {α β E : Type*} [MeasurableSpace α]

/-- The finite counting measure on `α` associated with an effective zero-cycle `Z : α →₀ ℕ`,
defined as the weighted Dirac combination `∑ x ∈ Z.support, (Z x) • δ_x`. -/
noncomputable def countingMeasure (Z : α →₀ ℕ) : Measure α :=
  weightedDiracFinsetSum Z.support id (fun x ↦ (Z x : ℝ))

/-- Definitional unfolding of `PaperLib.ZeroCycle.countingMeasure`. -/
theorem countingMeasure_def (Z : α →₀ ℕ) :
    countingMeasure Z = weightedDiracFinsetSum Z.support id (fun x ↦ (Z x : ℝ)) := by rfl

/-- Every counting measure of an effective zero-cycle is a finite measure. -/
instance instIsFiniteMeasureCountingMeasure (Z : α →₀ ℕ) :
    IsFiniteMeasure (countingMeasure Z) := by rw [countingMeasure_def]; infer_instance

@[simp]
theorem countingMeasure_zero : countingMeasure (0 : α →₀ ℕ) = 0 := by
  rw [countingMeasure_def, Finsupp.support_zero, weightedDiracFinsetSum_empty]

@[simp]
theorem countingMeasure_single (a : α) (n : ℕ) :
    countingMeasure (Finsupp.single a n) = (n : ℝ≥0∞) • Measure.dirac a := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [countingMeasure_def, Finsupp.support_single a hn, weightedDiracFinsetSum_singleton,
      id_eq, Finsupp.single_eq_same, ENNReal.ofReal_natCast]

private lemma countingMeasure_eq_weightedDiracFinsetSum_of_subset {Z : α →₀ ℕ} {s : Finset α}
    (hs : Z.support ⊆ s) :
    countingMeasure Z = weightedDiracFinsetSum s id (fun x ↦ (Z x : ℝ)) := by
  rw [countingMeasure_def]
  symm
  exact weightedDiracFinsetSum_eq_of_nonpos_diff hs id _ fun x _ hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, Nat.cast_zero]

@[simp]
theorem countingMeasure_add (Z₁ Z₂ : α →₀ ℕ) :
    countingMeasure (Z₁ + Z₂) = countingMeasure Z₁ + countingMeasure Z₂ := by
  classical
  let s : Finset α := Z₁.support ∪ Z₂.support
  rw [countingMeasure_eq_weightedDiracFinsetSum_of_subset (s := s) Finsupp.support_add,
    countingMeasure_eq_weightedDiracFinsetSum_of_subset (s := s) Finset.subset_union_left,
    countingMeasure_eq_weightedDiracFinsetSum_of_subset (s := s) Finset.subset_union_right,
    weightedDiracFinsetSum_congr (ρ₂ := fun x ↦ (Z₁ x : ℝ) + (Z₂ x : ℝ))
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)]
  exact weightedDiracFinsetSum_add_weights id (fun _ _ ↦ Nat.cast_nonneg _)
    (fun _ _ ↦ Nat.cast_nonneg _)

/-- `PaperLib.ZeroCycle.countingMeasure` commutes with finite sums of effective zero-cycles. -/
theorem countingMeasure_finset_sum {ι : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) :
    countingMeasure (∑ i ∈ s, f i) = ∑ i ∈ s, countingMeasure (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, countingMeasure_add, ih, Finset.sum_insert hi]

/-- On any measurable set `A`, `PaperLib.ZeroCycle.countingMeasure Z A` equals the restricted
degree `PaperLib.ZeroCycle.degree (PaperLib.ZeroCycle.restrict A Z)`. -/
theorem countingMeasure_apply (Z : α →₀ ℕ) {A : Set α} (hA : MeasurableSet A) :
    countingMeasure Z A = (degree (restrict A Z) : ℝ≥0∞) := by
  classical
  rw [countingMeasure_def, weightedDiracFinsetSum_apply _ _ _ hA, degree_def, Finsupp.sum,
    support_restrict, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]

/-- When singletons are measurable, `PaperLib.ZeroCycle.countingMeasure Z A` equals the restricted
degree `PaperLib.ZeroCycle.degree (PaperLib.ZeroCycle.restrict A Z)` for every subset
`A : Set α`. -/
theorem countingMeasure_apply_of_measurableSingleton [MeasurableSingletonClass α]
    (Z : α →₀ ℕ) (A : Set α) :
    countingMeasure Z A = (degree (restrict A Z) : ℝ≥0∞) := by
  classical
  rw [countingMeasure_def, weightedDiracFinsetSum_apply_of_measurableSingleton, degree_def,
    Finsupp.sum, support_restrict, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]

@[simp]
theorem countingMeasure_univ (Z : α →₀ ℕ) :
    countingMeasure Z Set.univ = (degree Z : ℝ≥0∞) := by
  rw [countingMeasure_apply Z MeasurableSet.univ, restrict_univ]

/-- Lebesgue integral of a measurable `ℝ≥0∞`-valued function against
`PaperLib.ZeroCycle.countingMeasure`. -/
theorem lintegral_countingMeasure' (Z : α →₀ ℕ) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂countingMeasure Z = Z.sum fun x n ↦ (n : ℝ≥0∞) * f x := by
  rw [countingMeasure_def, lintegral_weightedDiracFinsetSum _ _ _ hf, Finsupp.sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.ofReal_natCast, id_eq]

/-- Lebesgue integral of an arbitrary `ℝ≥0∞`-valued function against
`PaperLib.ZeroCycle.countingMeasure Z` when singletons are measurable. -/
theorem lintegral_countingMeasure [MeasurableSingletonClass α] (Z : α →₀ ℕ) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂countingMeasure Z = Z.sum fun x n ↦ (n : ℝ≥0∞) * f x := by
  rw [countingMeasure_def, lintegral_weightedDiracFinsetSum_of_measurableSingleton, Finsupp.sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.ofReal_natCast, id_eq]

/-- Every strongly measurable function into a seminormed additive commutative group is Bochner
integrable against `PaperLib.ZeroCycle.countingMeasure Z`. -/
theorem integrable_countingMeasure' [SeminormedAddCommGroup E] (Z : α →₀ ℕ) {f : α → E}
    (hf : StronglyMeasurable f) : Integrable f (countingMeasure Z) := by
  rw [countingMeasure_def]
  exact integrable_weightedDiracFinsetSum' Z.support id (fun x ↦ (Z x : ℝ)) hf

/-- When singletons are measurable, every function into a seminormed additive commutative group is
Bochner integrable against `PaperLib.ZeroCycle.countingMeasure Z`. -/
theorem integrable_countingMeasure [MeasurableSingletonClass α] [SeminormedAddCommGroup E]
    (Z : α →₀ ℕ) (f : α → E) : Integrable f (countingMeasure Z) := by
  rw [countingMeasure_def]
  exact integrable_weightedDiracFinsetSum Z.support id (fun x ↦ (Z x : ℝ)) f

/-- Bochner integral of a strongly measurable function against
`PaperLib.ZeroCycle.countingMeasure Z`. -/
theorem integral_countingMeasure' [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Z : α →₀ ℕ) {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂countingMeasure Z = Z.sum fun x n ↦ (n : ℝ) • f x := by
  rw [countingMeasure_def,
    integral_weightedDiracFinsetSum_of_nonneg' id (fun _ _ ↦ Nat.cast_nonneg _) hf, Finsupp.sum]
  rfl

/-- Bochner integral of an arbitrary function against `PaperLib.ZeroCycle.countingMeasure Z` when
singletons are measurable. -/
theorem integral_countingMeasure [MeasurableSingletonClass α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (Z : α →₀ ℕ) (f : α → E) :
    ∫ x, f x ∂countingMeasure Z = Z.sum fun x n ↦ (n : ℝ) • f x := by
  rw [countingMeasure_def,
    integral_weightedDiracFinsetSum_of_nonneg id (fun _ _ ↦ Nat.cast_nonneg _) f, Finsupp.sum]
  rfl

/-- Pushforward of `PaperLib.ZeroCycle.countingMeasure Z` along a measurable map `g` equals the
counting measure of the pushed-forward cycle `Z.mapDomain g`. -/
theorem map_countingMeasure [MeasurableSpace β] (Z : α →₀ ℕ) {g : α → β} (hg : Measurable g) :
    (countingMeasure Z).map g = countingMeasure (Z.mapDomain g) := by
  refine Finsupp.induction Z (by simp) fun a n Z' _ _ ih ↦ ?_
  rw [countingMeasure_add, Measure.map_add _ _ hg, Finsupp.mapDomain_add,
    countingMeasure_add, ih, countingMeasure_single, Finsupp.mapDomain_single,
    countingMeasure_single, Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg a]

end CountingMeasure

end PaperLib.ZeroCycle

/-! ### Canonical equivalence between `Sym α d` and degree-`d` effective zero-cycles -/

namespace PaperLib.Sym

open _root_.Sym

section ZeroCycleEquiv

variable {α β : Type*} {d d₁ d₂ : ℕ}

/-- The effective zero-cycle `α →₀ ℕ` of point multiplicities associated with an unordered
`d`-tuple `s : Sym α d`, defined without requiring `[DecidableEq α]`. -/
noncomputable def toZeroCycle (s : Sym α d) : α →₀ ℕ := by
  classical exact Multiset.toFinsupp (s : Multiset α)

/-- Definitional unfolding of `PaperLib.Sym.toZeroCycle`. -/
theorem toZeroCycle_def (s : Sym α d) :
    toZeroCycle s = by classical exact Multiset.toFinsupp (s : Multiset α) := by rfl

@[simp, grind =]
theorem toZeroCycle_apply [DecidableEq α] (s : Sym α d) (a : α) :
    toZeroCycle s a = Multiset.count a (s : Multiset α) := by
  rw [toZeroCycle_def]
  change @Multiset.count α (Classical.decEq α) a (s : Multiset α) =
    Multiset.count a (s : Multiset α)
  congr!

/-- The support of `toZeroCycle s` consists precisely of the points belonging to `s`. -/
theorem mem_support_toZeroCycle (s : Sym α d) (a : α) :
    a ∈ (toZeroCycle s).support ↔ a ∈ s := by
  classical rw [Finsupp.mem_support_iff, toZeroCycle_apply, Multiset.count_ne_zero, Sym.mem_coe]

/-- A point has nonzero multiplicity in `toZeroCycle s` if and only if it belongs to `s`. -/
theorem toZeroCycle_apply_ne_zero_iff (s : Sym α d) (a : α) : toZeroCycle s a ≠ 0 ↔ a ∈ s := by
  rw [← Finsupp.mem_support_iff, mem_support_toZeroCycle]

@[simp, grind =]
theorem degree_toZeroCycle (s : Sym α d) : ZeroCycle.degree (toZeroCycle s) = d := by
  classical
  rw [ZeroCycle.degree_def, toZeroCycle_def]
  simpa only [Function.id_def] using
    (Multiset.toFinsupp_sum_eq (s : Multiset α)).trans s.card_coe

/-- Two unordered `d`-tuples with the same associated effective zero-cycle are equal. -/
theorem toZeroCycle_injective : Function.Injective (toZeroCycle (α := α) (d := d)) := by
  classical
  intro s t h
  refine Sym.coe_injective (Multiset.ext.mpr fun a ↦ ?_)
  simpa only [toZeroCycle_apply] using DFunLike.congr_fun h a

@[simp]
theorem toZeroCycle_nil : toZeroCycle (Sym.nil : Sym α 0) = 0 := by classical ext a; simp

@[simp]
theorem toZeroCycle_cons (a : α) (s : Sym α d) :
    toZeroCycle (a ::ₛ s) = Finsupp.single a 1 + toZeroCycle s := by
  classical ext x; by_cases hx : x = a <;> simp [Sym.coe_cons, hx, add_comm]

@[simp]
theorem toZeroCycle_append (s : Sym α d₁) (t : Sym α d₂) :
    toZeroCycle (s.append t) = toZeroCycle s + toZeroCycle t := by
  classical ext x; simp [Sym.coe_append]

@[simp]
theorem toZeroCycle_replicate (d : ℕ) (a : α) :
    toZeroCycle (Sym.replicate d a) = Finsupp.single a d := by
  classical
  ext x; by_cases hx : x = a
  · subst hx; simp [Sym.coe_replicate]
  · rw [toZeroCycle_apply, Sym.coe_replicate, Multiset.count_replicate,
      ite_eq_right (Ne.symm hx), Finsupp.single_eq_of_ne hx]

@[simp, grind =]
theorem toZeroCycle_ofFn (f : Fin d → α) :
    toZeroCycle (ofFn f) = ∑ i : Fin d, Finsupp.single (f i) 1 := by
  classical ext a; rw [toZeroCycle_apply, count_coe_ofFn, Finsupp.sum_single_one_apply]

@[simp]
theorem toZeroCycle_map (f : α → β) (s : Sym α d) :
    toZeroCycle (Sym.map f s) = (toZeroCycle s).mapDomain f := by
  classical
  rw [toZeroCycle_def, toZeroCycle_def, Sym.coe_map,
    ← Multiset.toFinsupp_toMultiset (s : Multiset α), Finsupp.toMultiset_map,
    Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp]

/-- The subset hit multiplicity `hitCount S s` coincides with the degree of the restricted
effective zero-cycle `PaperLib.ZeroCycle.restrict S (toZeroCycle s)`. -/
theorem hitCount_eq_degree_restrict (S : Set α) (s : Sym α d) :
    hitCount S s = ZeroCycle.degree (ZeroCycle.restrict S (toZeroCycle s)) := by
  classical
  have hfilt : Multiset.toFinsupp (Multiset.filter (· ∈ S) (s : Multiset α)) =
      ZeroCycle.restrict S (toZeroCycle s) := by
    ext a
    by_cases ha : a ∈ S
    · rw [Multiset.toFinsupp_apply, Multiset.count_filter_of_pos ha,
        ZeroCycle.restrict_apply_of_mem ha, toZeroCycle_apply]
    · rw [Multiset.toFinsupp_apply, Multiset.count_filter_of_neg ha,
        ZeroCycle.restrict_apply_of_notMem ha]
  rw [hitCount_eq_card_filter, ← Multiset.toFinsupp_sum_eq, hfilt, ZeroCycle.degree_def]
  rfl

/-- Canonical decidability-free equivalence identifying the `d`-th symmetric power `Sym α d` with
the subtype of effective zero-cycles `Z : α →₀ ℕ` of degree `d`. -/
@[expose]
noncomputable def symEquivZeroCycle (α : Type*) (d : ℕ) :
    Sym α d ≃ {Z : α →₀ ℕ // ZeroCycle.degree Z = d} where
  toFun s := ⟨toZeroCycle s, degree_toZeroCycle s⟩
  invFun Z := (⟨Finsupp.toMultiset Z.1, (ZeroCycle.card_toMultiset Z.1).trans Z.2⟩ : Sym α d)
  left_inv s := by
    classical
    refine Sym.coe_injective ?_
    change Finsupp.toMultiset (toZeroCycle s) = (s : Multiset α)
    rw [toZeroCycle_def]
    exact Multiset.toFinsupp_toMultiset (s : Multiset α)
  right_inv Z := by
    classical
    refine Subtype.ext ?_
    let s : Sym α d := ⟨Finsupp.toMultiset Z.1, (ZeroCycle.card_toMultiset Z.1).trans Z.2⟩
    change toZeroCycle s = Z.1
    rw [toZeroCycle_def]
    exact Finsupp.toMultiset_toFinsupp Z.1

/-- Definitional unfolding of `PaperLib.Sym.symEquivZeroCycle`. -/
theorem symEquivZeroCycle_def (α : Type*) (d : ℕ) :
    symEquivZeroCycle α d =
      ⟨fun s ↦ ⟨toZeroCycle s, degree_toZeroCycle s⟩,
        fun Z ↦ (⟨Finsupp.toMultiset Z.1, (ZeroCycle.card_toMultiset Z.1).trans Z.2⟩ : Sym α d),
        (symEquivZeroCycle α d).left_inv, (symEquivZeroCycle α d).right_inv⟩ := by rfl

@[simp, grind =]
theorem coe_symEquivZeroCycle_apply (s : Sym α d) :
    (symEquivZeroCycle α d s : α →₀ ℕ) = toZeroCycle s := by rfl

@[simp, grind =]
theorem coe_symEquivZeroCycle_symm_apply (Z : {Z : α →₀ ℕ // ZeroCycle.degree Z = d}) :
    (((symEquivZeroCycle α d).symm Z : Sym α d) : Multiset α) = Finsupp.toMultiset Z.1 := by rfl

@[simp]
theorem toZeroCycle_symEquivZeroCycle_symm (Z : {Z : α →₀ ℕ // ZeroCycle.degree Z = d}) :
    toZeroCycle ((symEquivZeroCycle α d).symm Z) = Z.1 := by
  simpa only [← coe_symEquivZeroCycle_apply] using
    congrArg Subtype.val ((symEquivZeroCycle α d).apply_symm_apply Z)

@[simp]
theorem symEquivZeroCycle_symm_toZeroCycle (s : Sym α d) :
    (symEquivZeroCycle α d).symm ⟨toZeroCycle s, degree_toZeroCycle s⟩ = s := by
  have hs : (⟨toZeroCycle s, degree_toZeroCycle s⟩ : {Z : α →₀ ℕ // ZeroCycle.degree Z = d}) =
      symEquivZeroCycle α d s := Subtype.ext (coe_symEquivZeroCycle_apply s).symm
  rw [hs]
  exact (symEquivZeroCycle α d).symm_apply_apply s

end ZeroCycleEquiv

/-! ### Counting measures and weak continuity on `Sym α d` -/

section CountingMeasure

variable {α E : Type*} [MeasurableSpace α] {d d₁ d₂ : ℕ}

/-- The finite counting measure on `α` associated with an unordered `d`-tuple `s : Sym α d`,
defined as `PaperLib.ZeroCycle.countingMeasure (toZeroCycle s)`. -/
noncomputable def countingMeasure (s : Sym α d) : Measure α :=
  ZeroCycle.countingMeasure (toZeroCycle s)

/-- Definitional unfolding of `PaperLib.Sym.countingMeasure`. -/
theorem countingMeasure_def (s : Sym α d) :
    countingMeasure s = ZeroCycle.countingMeasure (toZeroCycle s) := by rfl

/-- Every counting measure `countingMeasure s` on `Sym α d` is a finite measure. -/
instance instIsFiniteMeasureCountingMeasure (s : Sym α d) :
    IsFiniteMeasure (countingMeasure s) := by rw [countingMeasure_def]; infer_instance

@[simp]
theorem countingMeasure_nil : countingMeasure (Sym.nil : Sym α 0) = 0 := by
  rw [countingMeasure_def, toZeroCycle_nil, ZeroCycle.countingMeasure_zero]

@[simp]
theorem countingMeasure_cons (a : α) (s : Sym α d) :
    countingMeasure (a ::ₛ s) = Measure.dirac a + countingMeasure s := by
  rw [countingMeasure_def, countingMeasure_def, toZeroCycle_cons, ZeroCycle.countingMeasure_add,
    ZeroCycle.countingMeasure_single, Nat.cast_one, one_smul]

@[simp]
theorem countingMeasure_append (s : Sym α d₁) (t : Sym α d₂) :
    countingMeasure (s.append t) = countingMeasure s + countingMeasure t := by
  rw [countingMeasure_def, countingMeasure_def, countingMeasure_def, toZeroCycle_append,
    ZeroCycle.countingMeasure_add]

@[simp]
theorem countingMeasure_replicate (d : ℕ) (a : α) :
    countingMeasure (Sym.replicate d a) = (d : ℝ≥0∞) • Measure.dirac a := by
  rw [countingMeasure_def, toZeroCycle_replicate, ZeroCycle.countingMeasure_single]

/-- On an ordered representative `Sym.ofFn f`, the counting measure coincides with the unweighted
Dirac sum `MeasureTheory.weightedDiracSum f (fun _ ↦ 1)`. -/
theorem countingMeasure_ofFn (f : Fin d → α) :
    countingMeasure (ofFn f) = weightedDiracSum f (fun _ ↦ 1) := by
  rw [countingMeasure_def, toZeroCycle_ofFn, ZeroCycle.countingMeasure_finset_sum,
    weightedDiracSum_def, weightedDiracFinsetSum_ones]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ZeroCycle.countingMeasure_single, Nat.cast_one, one_smul]

/-- On any measurable set `A`, `countingMeasure s A` equals the subset hit multiplicity
`hitCount A s`. -/
theorem countingMeasure_apply (s : Sym α d) {A : Set α} (hA : MeasurableSet A) :
    countingMeasure s A = (hitCount A s : ℝ≥0∞) := by
  rw [countingMeasure_def, ZeroCycle.countingMeasure_apply _ hA, hitCount_eq_degree_restrict]

@[simp]
theorem countingMeasure_univ (s : Sym α d) : countingMeasure s Set.univ = (d : ℝ≥0∞) := by
  rw [countingMeasure_def, ZeroCycle.countingMeasure_univ, degree_toZeroCycle]

/-- Lebesgue integral of a measurable `ℝ≥0∞`-valued function against `countingMeasure (Sym.ofFn f)`
equals the finite sum `∑ i : Fin d, φ (f i)`. -/
theorem lintegral_countingMeasure_ofFn' (f : Fin d → α) {φ : α → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂countingMeasure (ofFn f) = ∑ i : Fin d, φ (f i) := by
  rw [countingMeasure_ofFn, lintegral_weightedDiracSum f _ hφ]; simp

/-- When singletons are measurable, the Lebesgue integral of any `φ : α → ℝ≥0∞` against
`countingMeasure (Sym.ofFn f)` equals `∑ i : Fin d, φ (f i)`. -/
theorem lintegral_countingMeasure_ofFn [MeasurableSingletonClass α] (f : Fin d → α)
    (φ : α → ℝ≥0∞) :
    ∫⁻ x, φ x ∂countingMeasure (ofFn f) = ∑ i : Fin d, φ (f i) := by
  rw [countingMeasure_ofFn, lintegral_weightedDiracSum_of_measurableSingleton]; simp

/-- Bochner integral of a strongly measurable function `φ : α → E` against
`countingMeasure (Sym.ofFn f)` equals `∑ i : Fin d, φ (f i)`. -/
theorem integral_countingMeasure_ofFn' [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Fin d → α) {φ : α → E} (hφ : StronglyMeasurable φ) :
    ∫ x, φ x ∂countingMeasure (ofFn f) = ∑ i : Fin d, φ (f i) := by
  rw [countingMeasure_ofFn, integral_weightedDiracSum_of_nonneg' f (fun _ ↦ zero_le_one) hφ]; simp

/-- When singletons are measurable, the Bochner integral of any `φ : α → E` against
`countingMeasure (Sym.ofFn f)` equals `∑ i : Fin d, φ (f i)`. -/
theorem integral_countingMeasure_ofFn [MeasurableSingletonClass α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Fin d → α) (φ : α → E) :
    ∫ x, φ x ∂countingMeasure (ofFn f) = ∑ i : Fin d, φ (f i) := by
  rw [countingMeasure_ofFn, integral_weightedDiracSum_of_nonneg f (fun _ ↦ zero_le_one) φ]; simp

end CountingMeasure

section WeakContinuity

variable {α E : Type*} [TopologicalSpace α] [MeasurableSpace α] {d : ℕ}

/-- Weak continuity of the counting measure on `Sym α d`: when open sets are measurable,
`s ↦ ∫ x, φ x ∂countingMeasure s` is continuous on `Sym α d` for every continuous function
`φ : α → E` into a Banach space `E` whenever `α` or `E` is second-countable. -/
theorem continuous_integral_countingMeasure [OpensMeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopologyEither α E] {φ : α → E}
    (hφ : Continuous φ) :
    Continuous fun s : Sym α d ↦ ∫ x, φ x ∂countingMeasure s := by
  rw [continuous_iff_comp_ofFn]
  have hcomp : (fun s : Sym α d ↦ ∫ x, φ x ∂countingMeasure s) ∘ ofFn =
      fun f : Fin d → α ↦ ∑ i : Fin d, φ (f i) :=
    funext fun f ↦ integral_countingMeasure_ofFn' f hφ.stronglyMeasurable
  rw [hcomp]
  exact continuous_finsetSum _ fun i _ ↦ hφ.comp (continuous_apply i)

/-- Weak continuity of the counting measure on `Sym α d` when singletons are measurable, requiring
neither `[OpensMeasurableSpace α]` nor second-countability. -/
theorem continuous_integral_countingMeasure_of_measurableSingleton [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {φ : α → E} (hφ : Continuous φ) :
    Continuous fun s : Sym α d ↦ ∫ x, φ x ∂countingMeasure s := by
  rw [continuous_iff_comp_ofFn]
  have hcomp : (fun s : Sym α d ↦ ∫ x, φ x ∂countingMeasure s) ∘ ofFn =
      fun f : Fin d → α ↦ ∑ i : Fin d, φ (f i) :=
    funext fun f ↦ integral_countingMeasure_ofFn f φ
  rw [hcomp]
  exact continuous_finsetSum _ fun i _ ↦ hφ.comp (continuous_apply i)

/-- Weak continuity on `Sym α d` for any real-valued continuous map `f : C(α, ℝ)`. -/
theorem continuous_integral_countingMeasure_continuousMap [OpensMeasurableSpace α] (f : C(α, ℝ)) :
    Continuous fun s : Sym α d ↦ ∫ x, f x ∂countingMeasure s :=
  continuous_integral_countingMeasure f.continuous

/-- Weak continuity on `Sym α d` for any real-valued bounded continuous function `f : α →ᵇ ℝ`. -/
theorem continuous_integral_countingMeasure_boundedContinuousFunction [OpensMeasurableSpace α]
    (f : α →ᵇ ℝ) : Continuous fun s : Sym α d ↦ ∫ x, f x ∂countingMeasure s :=
  continuous_integral_countingMeasure f.continuous

/-- Filter-convergence form of weak continuity on `Sym α d` for continuous test functions. -/
theorem tendsto_integral_countingMeasure [OpensMeasurableSpace α] {ι : Type*} {l : Filter ι}
    {s : ι → Sym α d} {s₀ : Sym α d} (hs : Tendsto s l (𝓝 s₀)) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopologyEither α E] {φ : α → E}
    (hφ : Continuous φ) :
    Tendsto (fun i ↦ ∫ x, φ x ∂countingMeasure (s i)) l (𝓝 (∫ x, φ x ∂countingMeasure s₀)) :=
  ((continuous_integral_countingMeasure hφ).tendsto s₀).comp hs

/-- Filter-convergence form of weak continuity on `Sym α d` for `f : C(α, ℝ)`. -/
theorem tendsto_integral_countingMeasure_continuousMap [OpensMeasurableSpace α] {ι : Type*}
    {l : Filter ι} {s : ι → Sym α d} {s₀ : Sym α d} (hs : Tendsto s l (𝓝 s₀)) (f : C(α, ℝ)) :
    Tendsto (fun i ↦ ∫ x, f x ∂countingMeasure (s i)) l (𝓝 (∫ x, f x ∂countingMeasure s₀)) :=
  tendsto_integral_countingMeasure hs f.continuous

/-- Filter-convergence form of weak continuity on `Sym α d` for `f : α →ᵇ ℝ`. -/
theorem tendsto_integral_countingMeasure_boundedContinuousFunction [OpensMeasurableSpace α]
    {ι : Type*} {l : Filter ι} {s : ι → Sym α d} {s₀ : Sym α d} (hs : Tendsto s l (𝓝 s₀))
    (f : α →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂countingMeasure (s i)) l (𝓝 (∫ x, f x ∂countingMeasure s₀)) :=
  tendsto_integral_countingMeasure hs f.continuous

end WeakContinuity

/-! ### Local degree stability and closedness of open-set restriction equality -/

section LocalStability

variable {α : Type*} [TopologicalSpace α] {d d₁ d₂ : ℕ}

/-- Disjointness of `frontier B` from the cycle support of `s : Sym α d` means precisely that no
point of `s` lies in `frontier B`. -/
theorem disjoint_frontier_support_toZeroCycle_iff {B : Set α} {s : Sym α d} :
    Disjoint (frontier B) ((toZeroCycle s).support : Set α) ↔ ∀ x ∈ s, x ∉ frontier B := by
  rw [Set.disjoint_right]
  exact forall_congr' fun x ↦ by rw [Finset.mem_coe, mem_support_toZeroCycle]

omit [TopologicalSpace α] in
private lemma restrict_eq_of_mem_iff {S T : Set α} {s : Sym α d}
    (h : ∀ x ∈ s, x ∈ S ↔ x ∈ T) :
    ZeroCycle.restrict S (toZeroCycle s) = ZeroCycle.restrict T (toZeroCycle s) := by
  ext x
  by_cases hxs : x ∈ s
  · by_cases hxS : x ∈ S
    · rw [ZeroCycle.restrict_apply_of_mem hxS, ZeroCycle.restrict_apply_of_mem ((h x hxs).mp hxS)]
    · rw [ZeroCycle.restrict_apply_of_notMem hxS,
        ZeroCycle.restrict_apply_of_notMem (mt (h x hxs).mpr hxS)]
  · have h0 : toZeroCycle s x = 0 :=
      not_ne_iff.mp ((toZeroCycle_apply_ne_zero_iff s x).not.mpr hxs)
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT, h0]

/-- Local degree stability (open-neighborhood form): if the support of `s : Sym α d` avoids
`frontier B`, then there exists an open neighborhood `W` of `s` in `Sym α d` on which `hitCount B`
is constant and equal to `hitCount B s`. -/
theorem exists_isOpen_mem_forall_hitCount_eq {B : Set α} {s : Sym α d}
    (hdisj : Disjoint (frontier B) ((toZeroCycle s).support : Set α)) :
    ∃ W : Set (Sym α d), IsOpen W ∧ s ∈ W ∧ ∀ t ∈ W, hitCount B t = hitCount B s := by
  have hno : ∀ x ∈ s, x ∉ frontier B := disjoint_frontier_support_toZeroCycle_iff.mp hdisj
  have hint_eq : hitCount (interior B) s = hitCount B s := by
    rw [hitCount_eq_degree_restrict, hitCount_eq_degree_restrict, restrict_eq_of_mem_iff]
    intro x hxs
    refine ⟨fun hx ↦ interior_subset hx, fun hxB ↦ ?_⟩
    by_contra hxni
    exact hno x hxs ⟨subset_closure hxB, hxni⟩
  have hcl_eq : hitCount (closure B) s = hitCount B s := by
    rw [hitCount_eq_degree_restrict, hitCount_eq_degree_restrict, restrict_eq_of_mem_iff]
    intro x hxs
    refine ⟨fun hxcl ↦ ?_, fun hxB ↦ subset_closure hxB⟩
    by_contra hxnb
    exact hno x hxs ⟨hxcl, fun hxni ↦ hxnb (interior_subset hxni)⟩
  let k : ℕ := hitCount B s
  let W : Set (Sym α d) :=
    {t : Sym α d | k ≤ hitCount (interior B) t} ∩ {t : Sym α d | hitCount (closure B) t ≤ k}
  refine ⟨W, (isOpen_setOf_le_hitCount isOpen_interior k).inter
      (isOpen_setOf_hitCount_le isClosed_closure k),
    ⟨by simp [k, hint_eq], by simp [k, hcl_eq]⟩, fun t ht ↦
      le_antisymm ((hitCount_mono subset_closure t).trans ht.2)
        (ht.1.trans (hitCount_mono interior_subset t))⟩

/-- Local degree stability (filter form for `PaperLib.Sym.hitCount`): if `frontier B` is disjoint
from the cycle support of `s : Sym α d`, then `hitCount B t` is eventually equal to `hitCount B s`
along `𝓝 s`. -/
theorem eventually_hitCount_eq_nhds {B : Set α} {s : Sym α d}
    (hdisj : Disjoint (frontier B) ((toZeroCycle s).support : Set α)) :
    ∀ᶠ t in 𝓝 s, hitCount B t = hitCount B s := by
  obtain ⟨W, hW_open, hsW, hW_eq⟩ := exists_isOpen_mem_forall_hitCount_eq hdisj
  exact Filter.mem_of_superset (hW_open.mem_nhds hsW) hW_eq

/-- Local degree stability (filter form for `PaperLib.ZeroCycle.degree
(PaperLib.ZeroCycle.restrict B ·)`): if `frontier B` is disjoint from the cycle support of
`s : Sym α d`, then the restricted degree on `B` is eventually equal to its value at `s` along
`𝓝 s`. -/
theorem eventually_degree_restrict_eq_nhds {B : Set α} {s : Sym α d}
    (hdisj : Disjoint (frontier B) ((toZeroCycle s).support : Set α)) :
    ∀ᶠ t in 𝓝 s, ZeroCycle.degree (ZeroCycle.restrict B (toZeroCycle t)) =
      ZeroCycle.degree (ZeroCycle.restrict B (toZeroCycle s)) := by
  simpa only [← hitCount_eq_degree_restrict] using eventually_hitCount_eq_nhds hdisj

/-- Asymmetric separation step for open-set restriction equality in a Hausdorff space: if a point
`a ∈ U` occurs with strictly higher multiplicity in `s` than in `t`, then `(s, t)` admits open
neighborhoods `W₁` and `W₂` whose pairs never have equal restrictions to `U`. -/
private lemma exists_open_prod_ne_restrict_of_lt [T2Space α] {U : Set α} (hU : IsOpen U)
    {s : Sym α d₁} {t : Sym α d₂} {a : α} (haU : a ∈ U)
    (hlt : toZeroCycle t a < toZeroCycle s a) :
    ∃ W₁ : Set (Sym α d₁), ∃ W₂ : Set (Sym α d₂),
      IsOpen W₁ ∧ IsOpen W₂ ∧ s ∈ W₁ ∧ t ∈ W₂ ∧
      ∀ s' ∈ W₁, ∀ t' ∈ W₂, ZeroCycle.restrict U (toZeroCycle s') ≠
        ZeroCycle.restrict U (toZeroCycle t') := by
  classical
  let F : Finset α := (toZeroCycle t).support.erase a
  have hsep : ∀ b : F, ∃ V : Set α, ∃ O : Set α,
      IsOpen V ∧ IsOpen O ∧ a ∈ V ∧ (b : α) ∈ O ∧ Disjoint V O := fun b ↦
    t2_separation (Finset.ne_of_mem_erase b.2).symm
  choose V O hV_open hO_open haV hbO hVO_disj using hsep
  let V₀ : Set α := U ∩ ⋂ b : F, V b
  let O₀ : Set α := ⋃ b : F, O b
  have hV₀_open : IsOpen V₀ := hU.inter (isOpen_iInter_of_finite hV_open)
  have hO₀_open : IsOpen O₀ := isOpen_iUnion hO_open
  have haV₀ : a ∈ V₀ := ⟨haU, Set.mem_iInter.mpr haV⟩
  have hV₀_sub : V₀ ⊆ U := Set.inter_subset_left
  have hdisj : Disjoint V₀ O₀ := by
    rw [Set.disjoint_left]
    intro x hxV hxO
    obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp hxO
    exact Set.disjoint_left.mp (hVO_disj b) (Set.mem_iInter.mp hxV.2 b) hxb
  have hs_ge : toZeroCycle s a ≤ hitCount V₀ s := by
    rw [hitCount_eq_degree_restrict]
    exact (ZeroCycle.restrict_apply_of_mem haV₀ (toZeroCycle s)).symm.trans_le
      (ZeroCycle.apply_le_degree _ a)
  have ht_compl_le : hitCount O₀ᶜ t ≤ toZeroCycle t a := by
    rw [hitCount_eq_degree_restrict]
    have hle : ZeroCycle.restrict O₀ᶜ (toZeroCycle t) ≤ Finsupp.single a (toZeroCycle t a) := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        by_cases hxO : x ∈ O₀ᶜ
        · rw [ZeroCycle.restrict_apply_of_mem hxO, Finsupp.single_eq_same]
        · rw [ZeroCycle.restrict_apply_of_notMem hxO, Finsupp.single_eq_same]
          exact Nat.zero_le _
      · rw [Finsupp.single_eq_of_ne hxa]
        by_cases hxt : x ∈ (toZeroCycle t).support
        · have hxO : x ∈ O₀ :=
            Set.mem_iUnion.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hxa, hxt⟩⟩, hbO _⟩
          rw [ZeroCycle.restrict_apply_of_notMem (Set.notMem_compl_iff.mpr hxO)]
        · have h0 : toZeroCycle t x = 0 := Finsupp.notMem_support_iff.mp hxt
          by_cases hxO : x ∈ O₀ᶜ <;> simp [hxO, h0]
    exact (ZeroCycle.degree_mono hle).trans_eq (ZeroCycle.degree_single a _)
  have ht_le_d₂ : toZeroCycle t a ≤ d₂ := by
    simpa only [degree_toZeroCycle] using ZeroCycle.apply_le_degree (toZeroCycle t) a
  let k₁ : ℕ := toZeroCycle s a
  let k₂ : ℕ := toZeroCycle t a
  let W₁ : Set (Sym α d₁) := {s' : Sym α d₁ | k₁ ≤ hitCount V₀ s'}
  let W₂ : Set (Sym α d₂) := {t' : Sym α d₂ | d₂ - k₂ ≤ hitCount O₀ t'}
  have ht_mem : t ∈ W₂ := by
    have hsum := hitCount_add_hitCount_compl O₀ t
    change d₂ - k₂ ≤ hitCount O₀ t
    omega
  refine ⟨W₁, W₂, isOpen_setOf_le_hitCount hV₀_open k₁, isOpen_setOf_le_hitCount hO₀_open (d₂ - k₂),
    hs_ge, ht_mem, fun s' hs' t' ht' heq ↦ ?_⟩
  have ht'_le : hitCount V₀ t' ≤ k₂ := by
    have hsub : hitCount V₀ t' ≤ hitCount O₀ᶜ t' := hitCount_mono hdisj.subset_compl_right t'
    have hsum := hitCount_add_hitCount_compl O₀ t'
    have ht'_ge : d₂ - k₂ ≤ hitCount O₀ t' := ht'
    omega
  have hs'_ge : k₁ ≤ hitCount V₀ s' := hs'
  have hne_count : hitCount V₀ s' ≠ hitCount V₀ t' := by omega
  apply hne_count
  rw [hitCount_eq_degree_restrict, hitCount_eq_degree_restrict,
    ← ZeroCycle.restrict_restrict_of_subset hV₀_sub (toZeroCycle s'),
    ← ZeroCycle.restrict_restrict_of_subset hV₀_sub (toZeroCycle t'), heq]

/-- Over any Hausdorff space `α` and any open subset `U : Set α`, the locus of pairs
`(s, t) : Sym α d₁ × Sym α d₂` whose effective zero-cycles agree on `U` is closed in
`Sym α d₁ × Sym α d₂`. -/
theorem isClosed_setOf_restrict_toZeroCycle_eq [T2Space α] {U : Set α} (hU : IsOpen U) :
    IsClosed {p : Sym α d₁ × Sym α d₂ |
      ZeroCycle.restrict U (toZeroCycle p.1) = ZeroCycle.restrict U (toZeroCycle p.2)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨s, t⟩ hne
  have hne' :
      ZeroCycle.restrict U (toZeroCycle s) ≠ ZeroCycle.restrict U (toZeroCycle t) := hne
  have hex : ∃ a : α, a ∈ U ∧ toZeroCycle s a ≠ toZeroCycle t a := by
    by_contra! H
    apply hne'
    ext a
    by_cases ha : a ∈ U
    · rw [ZeroCycle.restrict_apply_of_mem ha, ZeroCycle.restrict_apply_of_mem ha]; exact H a ha
    · rw [ZeroCycle.restrict_apply_of_notMem ha, ZeroCycle.restrict_apply_of_notMem ha]
  obtain ⟨a, haU, hne_a⟩ := hex
  rcases lt_or_gt_of_ne hne_a with hlt | hgt
  · obtain ⟨W₂, W₁, hW₂, hW₁, htW₂, hsW₁, hdisj⟩ :=
      exists_open_prod_ne_restrict_of_lt hU haU hlt
    exact Filter.mem_of_superset ((hW₁.prod hW₂).mem_nhds ⟨hsW₁, htW₂⟩)
      fun ⟨s', t'⟩ ⟨hs', ht'⟩ heq ↦ hdisj t' ht' s' hs' heq.symm
  · obtain ⟨W₁, W₂, hW₁, hW₂, hsW₁, htW₂, hdisj⟩ :=
      exists_open_prod_ne_restrict_of_lt hU haU hgt
    exact Filter.mem_of_superset ((hW₁.prod hW₂).mem_nhds ⟨hsW₁, htW₂⟩)
      fun ⟨s', t'⟩ ⟨hs', ht'⟩ heq ↦ hdisj s' hs' t' ht' heq

end LocalStability

/-! ### Domain-authentic evaluation, weak-convergence, and sharpness witnesses -/

section Witnesses

/-- Concrete evaluation witness on `ℤ`: the unordered `3`-tuple `Sym.ofFn ![(0 : ℤ), 0, 1]`
corresponds to the effective zero-cycle `2·[0] + [1]` of degree `3`, whose restriction to positive
integers is `[1]`. -/
theorem toZeroCycle_ofFn_int_zero_zero_one :
    toZeroCycle (ofFn ![(0 : ℤ), 0, 1]) = Finsupp.single (0 : ℤ) 2 + Finsupp.single (1 : ℤ) 1 ∧
      ZeroCycle.degree (toZeroCycle (ofFn ![(0 : ℤ), 0, 1])) = 3 ∧
      ZeroCycle.restrict {z : ℤ | 0 < z} (toZeroCycle (ofFn ![(0 : ℤ), 0, 1])) =
        Finsupp.single (1 : ℤ) 1 := by
  have hcyc : toZeroCycle (ofFn ![(0 : ℤ), 0, 1]) =
      Finsupp.single (0 : ℤ) 2 + Finsupp.single (1 : ℤ) 1 := by
    rw [toZeroCycle_ofFn, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Finsupp.single_add]
  refine ⟨hcyc, degree_toZeroCycle _, ?_⟩
  rw [hcyc, ZeroCycle.restrict_add,
    ZeroCycle.restrict_single_of_notMem (by simp : (0 : ℤ) ∉ {z : ℤ | 0 < z}),
    ZeroCycle.restrict_single_of_mem (by simp : (1 : ℤ) ∈ {z : ℤ | 0 < z}), zero_add]

/-- Concrete weak-convergence witness on `ℝ`: the sequence of degree-`1` cycles
`Sym.replicate 1 (1 / ((n : ℝ) + 1))` converges to `Sym.replicate 1 (0 : ℝ)` in `Sym ℝ 1`, and
integrating any continuous test function `f : C(ℝ, ℝ)` against its counting measure converges to
`f 0`. -/
theorem tendsto_integral_countingMeasure_inv_succ_real (f : C(ℝ, ℝ)) :
    Tendsto (fun n : ℕ ↦ Sym.replicate 1 (1 / ((n : ℝ) + 1))) atTop (𝓝 (Sym.replicate 1 (0 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ ∫ x, f x ∂countingMeasure (Sym.replicate 1 (1 / ((n : ℝ) + 1))))
        atTop (𝓝 (f 0)) := by
  have hseq : Tendsto (fun n : ℕ ↦ Sym.replicate 1 (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (Sym.replicate 1 (0 : ℝ))) :=
    (continuous_replicate.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hf0 : ∫ x, f x ∂countingMeasure (Sym.replicate 1 (0 : ℝ)) = f 0 := by
    rw [replicate_eq_ofFn, integral_countingMeasure_ofFn' _ f.continuous.stronglyMeasurable]; simp
  exact ⟨hseq, by simpa only [hf0] using tendsto_integral_countingMeasure_continuousMap hseq f⟩

/-- Sharpness witness on `ℝ` for `PaperLib.Sym.isClosed_setOf_restrict_toZeroCycle_eq`: when the
subset `U = {(0 : ℝ)}` is closed but not open, the restriction-equality locus
`{p : Sym ℝ 1 × Sym ℝ 1 | PaperLib.ZeroCycle.restrict {0} (toZeroCycle p.1) =
PaperLib.ZeroCycle.restrict {0} (toZeroCycle p.2)}` is not closed in `Sym ℝ 1 × Sym ℝ 1`. -/
theorem not_isClosed_setOf_restrict_singleton_zero_real :
    ¬ IsClosed {p : Sym ℝ 1 × Sym ℝ 1 |
      ZeroCycle.restrict ({(0 : ℝ)} : Set ℝ) (toZeroCycle p.1) =
        ZeroCycle.restrict ({(0 : ℝ)} : Set ℝ) (toZeroCycle p.2)} := by
  intro hclosed
  let u : ℕ → Sym ℝ 1 × Sym ℝ 1 :=
    fun n ↦ (Sym.replicate 1 (1 / ((n : ℝ) + 1)), Sym.replicate 1 (1 : ℝ))
  have hu_mem : ∀ n : ℕ, u n ∈ {p : Sym ℝ 1 × Sym ℝ 1 |
      ZeroCycle.restrict ({(0 : ℝ)} : Set ℝ) (toZeroCycle p.1) =
        ZeroCycle.restrict ({(0 : ℝ)} : Set ℝ) (toZeroCycle p.2)} := by
    intro n
    have hpos : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
    simp only [u, Set.mem_ofPred_eq, toZeroCycle_replicate]
    rw [ZeroCycle.restrict_single_of_notMem (Set.notMem_singleton_iff.mpr hpos),
      ZeroCycle.restrict_single_of_notMem (Set.notMem_singleton_iff.mpr one_ne_zero)]
  have hu_tendsto : Tendsto u atTop (𝓝 (Sym.replicate 1 (0 : ℝ), Sym.replicate 1 (1 : ℝ))) :=
    ((continuous_replicate.tendsto (0 : ℝ)).comp
      tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
  have hlim : (Sym.replicate 1 (0 : ℝ), Sym.replicate 1 (1 : ℝ)) ∈
      {p : Sym ℝ 1 × Sym ℝ 1 |
        ZeroCycle.restrict ({(0 : ℝ)} : Set ℝ) (toZeroCycle p.1) =
          ZeroCycle.restrict ({(0 : ℝ)} : Set ℝ) (toZeroCycle p.2)} :=
    hclosed.mem_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)
  simp only [Set.mem_ofPred_eq, toZeroCycle_replicate] at hlim
  rw [ZeroCycle.restrict_single_of_mem (Set.mem_singleton (0 : ℝ)),
    ZeroCycle.restrict_single_of_notMem (Set.notMem_singleton_iff.mpr one_ne_zero)] at hlim
  have h10 := DFunLike.congr_fun hlim (0 : ℝ)
  simp at h10

/-- Sharpness witness on `ℝ` for `PaperLib.Sym.eventually_hitCount_eq_nhds`: when
`s = Sym.replicate 1 0` meets `frontier (Set.Ici (0 : ℝ)) = {0}`, `hitCount (Set.Ici 0)` is not
eventually constant on `𝓝 s`. -/
theorem not_eventually_hitCount_Ici_zero_real :
    ¬ ∀ᶠ t in 𝓝 (Sym.replicate 1 (0 : ℝ)),
      hitCount (Set.Ici (0 : ℝ)) t = hitCount (Set.Ici (0 : ℝ)) (Sym.replicate 1 (0 : ℝ)) := by
  intro hev
  let u : ℕ → Sym ℝ 1 := fun n ↦ Sym.replicate 1 (-(1 / ((n : ℝ) + 1)))
  have hu_tendsto : Tendsto u atTop (𝓝 (Sym.replicate 1 (0 : ℝ))) := by
    have hneg : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    exact (continuous_replicate.tendsto (0 : ℝ)).comp hneg
  obtain ⟨n, hn⟩ := (hu_tendsto.eventually hev).exists
  have hnotMem : -(1 / ((n : ℝ) + 1)) ∉ Set.Ici (0 : ℝ) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [Set.mem_Ici, not_le]; linarith
  rw [hitCount_replicate_of_notMem hnotMem 1,
    hitCount_replicate_of_mem (le_rfl : (0 : ℝ) ∈ Set.Ici 0) 1] at hn
  omega

end Witnesses

end PaperLib.Sym
