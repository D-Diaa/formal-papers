module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.VectorMeasure.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.MeasureTheory.SetAlgebra

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Order
import TauCeti.MeasureTheory.Measure.AddContent.Basic

/-!
# Bounded Finitely Additive Signed Measures (`ba(X, Σ)`)

Develops the Banach-lattice theory of bounded finitely additive signed measures (`ba(X, Σ)`) on a
measurable space `(X, Σ)` via `PaperLib.MeasureTheory.BoundedAddContent X`, including the Jordan
decomposition, total-variation Banach-lattice structure, Bochner–Phillips lattice identities,
countably additive (`IsCountablyAdditive`) and purely finitely additive
(`IsPurelyFinitelyAdditive`) predicates, probability simplices, and measurable-subset restriction
and extension.

## Main declarations

- **Core type and constructors**: `PaperLib.MeasureTheory.BoundedAddContent`,
  `PaperLib.MeasureTheory.BoundedAddContent.ext`,
  `PaperLib.MeasureTheory.BoundedAddContent.ofUnion`,
  `PaperLib.MeasureTheory.BoundedAddContent.ofMeasurable`.
- **Algebraic and ordered-module structure**:
  `PaperLib.MeasureTheory.BoundedAddContent.instAddCommGroup`,
  `PaperLib.MeasureTheory.BoundedAddContent.instModule`,
  `PaperLib.MeasureTheory.BoundedAddContent.instPartialOrder`,
  `PaperLib.MeasureTheory.BoundedAddContent.instIsOrderedAddMonoid`,
  `PaperLib.MeasureTheory.BoundedAddContent.instIsOrderedModule`.
- **Jordan decomposition**: `PaperLib.MeasureTheory.BoundedAddContent.posPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.negPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.totalVar`,
  `PaperLib.MeasureTheory.BoundedAddContent.posPart_sub_negPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.posPart_add_negPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.posPart_eq_self_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.negPart_eq_zero_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.totalVar_eq_self_of_nonneg`.
- **Total-variation Banach-space structure**:
  `PaperLib.MeasureTheory.BoundedAddContent.instNormedAddCommGroup`,
  `PaperLib.MeasureTheory.BoundedAddContent.instNormedSpace`,
  `PaperLib.MeasureTheory.BoundedAddContent.instCompleteSpace`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_def`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_eq_univ_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.abs_apply_le_norm`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_le_two_mul_iSup`.
- **Bochner–Phillips vector lattice**:
  `PaperLib.MeasureTheory.BoundedAddContent.instLattice`,
  `PaperLib.MeasureTheory.BoundedAddContent.instHasSolidNorm`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_eq_neg_sup_neg`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_add_sup`,
  `PaperLib.MeasureTheory.BoundedAddContent.posPart_inf_negPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_apply_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_eq_zero_iff_of_nonneg`.
- **Countably additive and purely finitely additive measures**:
  `PaperLib.MeasureTheory.BoundedAddContent.IsCountablyAdditive`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_iff_tendsto_empty`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_of_le_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_iff_exists_signedMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.ofMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_ofMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.caSubmodule`,
  `PaperLib.MeasureTheory.BoundedAddContent.IsPurelyFinitelyAdditive`,
  `PaperLib.MeasureTheory.BoundedAddContent.isPurelyFinitelyAdditive_iff_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.isPurelyFinitelyAdditive_iff_totalVar`,
  `PaperLib.MeasureTheory.BoundedAddContent.isPurelyFinitelyAdditive_of_le_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.probSimplex`,
  `PaperLib.MeasureTheory.BoundedAddContent.caProbSimplex`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaProbSimplex`,
  `PaperLib.MeasureTheory.BoundedAddContent.ultrafilterCharge`.
- **Subset restriction and extension**:
  `PaperLib.MeasureTheory.BoundedAddContent.restrictSet`,
  `PaperLib.MeasureTheory.BoundedAddContent.restrictSubtype`,
  `PaperLib.MeasureTheory.BoundedAddContent.extendSubtype`.

## References

- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges*, Academic Press, 1983,
  `doi:10.1016/s0079-8169(09)x6004-6`.
- N. Dunford and J. T. Schwartz, *Linear Operators. Part I*, John Wiley & Sons, 1988,
  ISBN `0-471-60848-3`.
- K. Yosida and E. Hewitt, *Finitely additive measures*, Trans. Amer. Math. Soc. **72** (1952),
  46–66, `doi:10.1090/s0002-9947-1952-0045194-x`.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, Springer, 2006,
  `doi:10.1007/3-540-29587-9`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal Function

namespace PaperLib.MeasureTheory

/-- A bounded finitely additive signed measure (`ba(X, Σ)`) on a measurable space `(X, Σ)`,
represented as a real-valued `AddContent` on `{s : Set X | MeasurableSet s}` that is uniformly
bounded on measurable sets and vanishes on non-measurable sets. -/
structure BoundedAddContent (X : Type*) [MeasurableSpace X] extends
    AddContent ℝ {s : Set X | MeasurableSet s} where
  /-- Uniform bound on measurable sets. -/
  bounded' : ∃ C : ℝ, ∀ s, MeasurableSet s → |toFun s| ≤ C
  /-- Convention that non-measurable sets are assigned value `0`. -/
  not_measurable' : ∀ s, ¬ MeasurableSet s → toFun s = 0

namespace BoundedAddContent

section Core

variable {X : Type*} [MeasurableSpace X]

instance instFunLike : FunLike (BoundedAddContent X) (Set X) ℝ where
  coe μ s := μ.toFun s
  coe_injective μ ν h := by
    cases μ with
    | mk toAdd₁ b₁ nm₁ =>
      cases ν with
      | mk toAdd₂ b₂ nm₂ =>
        congr
        exact DFunLike.coe_injective h

@[simp, grind =]
theorem empty (μ : BoundedAddContent X) : μ ∅ = 0 := μ.empty'

@[simp, grind =]
theorem not_measurable (μ : BoundedAddContent X) {s : Set X} (hs : ¬ MeasurableSet s) :
    μ s = 0 :=
  μ.not_measurable' s hs

/-- Two bounded additive contents are equal if and only if they agree on all measurable sets. -/
@[ext]
theorem ext {μ ν : BoundedAddContent X} (h : ∀ s, MeasurableSet s → μ s = ν s) :
    μ = ν := by
  apply DFunLike.ext
  intro s
  by_cases hs : MeasurableSet s
  · exact h s hs
  · rw [μ.not_measurable hs, ν.not_measurable hs]

/-- Construct a `BoundedAddContent X` from a real-valued set function vanishing at `∅` and on
non-measurable sets, additive on disjoint measurable pairs, and bounded on measurable sets. -/
@[expose] def ofUnion (f : Set X → ℝ) (h_empty : f ∅ = 0)
    (h_union : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → f (s ∪ t) = f s + f t)
    (h_bdd : ∃ C : ℝ, ∀ s, MeasurableSet s → |f s| ≤ C)
    (h_not_meas : ∀ s, ¬ MeasurableSet s → f s = 0) : BoundedAddContent X where
  toAddContent := isSetRing_measurableSet.addContent_of_union f h_empty
    (fun hs ht hdisj ↦ h_union _ _ hs ht hdisj)
  bounded' := h_bdd
  not_measurable' := h_not_meas

@[simp, grind =]
theorem ofUnion_apply (f : Set X → ℝ) (h_empty : f ∅ = 0)
    (h_union : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → f (s ∪ t) = f s + f t)
    (h_bdd : ∃ C : ℝ, ∀ s, MeasurableSet s → |f s| ≤ C)
    (h_not_meas : ∀ s, ¬ MeasurableSet s → f s = 0) (s : Set X) :
    ofUnion f h_empty h_union h_bdd h_not_meas s = f s := rfl

/-- Construct a `BoundedAddContent X` from a function defined on measurable sets, extending it by
`0` to non-measurable sets. -/
def ofMeasurable (f : ∀ s : Set X, MeasurableSet s → ℝ)
    (h_empty : f ∅ MeasurableSet.empty = 0)
    (h_union : ∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t),
      Disjoint s t → f (s ∪ t) (hs.union ht) = f s hs + f t ht)
    (h_bdd : ∃ C : ℝ, ∀ (s : Set X) (hs : MeasurableSet s), |f s hs| ≤ C) :
    BoundedAddContent X := by
  classical
  exact ofUnion (fun s ↦ if hs : MeasurableSet s then f s hs else 0)
    (by simp [h_empty])
    (fun s t hs ht hdisj ↦ by
      rw [dite_eq_left (hs.union ht), dite_eq_left hs, dite_eq_left ht, h_union s t hs ht hdisj])
    (let ⟨C, hC⟩ := h_bdd; ⟨C, fun s hs ↦ by rw [dite_eq_left hs]; exact hC s hs⟩)
    (fun _ hs ↦ dite_eq_right hs)

@[simp, grind =]
theorem ofMeasurable_apply (f : ∀ s : Set X, MeasurableSet s → ℝ)
    (h_empty : f ∅ MeasurableSet.empty = 0)
    (h_union : ∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t),
      Disjoint s t → f (s ∪ t) (hs.union ht) = f s hs + f t ht)
    (h_bdd : ∃ C : ℝ, ∀ (s : Set X) (hs : MeasurableSet s), |f s hs| ≤ C)
    {s : Set X} (hs : MeasurableSet s) :
    ofMeasurable f h_empty h_union h_bdd s = f s hs := by
  classical
  exact dite_eq_left hs

/-- Finite additivity of a `BoundedAddContent` on disjoint measurable sets. -/
theorem apply_union (μ : BoundedAddContent X) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hdisj : Disjoint s t) :
    μ (s ∪ t) = μ s + μ t :=
  addContent_union isSetRing_measurableSet hs ht hdisj

/-- Finite additivity of a `BoundedAddContent` over an indexed `Finset` of disjoint measurable
sets. -/
theorem apply_biUnion (μ : BoundedAddContent X) {ι : Type*} {I : Finset ι} {f : ι → Set X}
    (hf : ∀ i ∈ I, MeasurableSet (f i)) (hdisj : PairwiseDisjoint ↑I f) :
    μ (⋃ i ∈ I, f i) = ∑ i ∈ I, μ (f i) :=
  addContent_biUnion hf hdisj (Finset.measurableSet_biUnion I hf)

/-- Difference formula `μ (t \ s) = μ t - μ s` for nested measurable sets `s ⊆ t`. -/
theorem apply_sdiff_of_subset (μ : BoundedAddContent X) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    μ (t \ s) = μ t - μ s :=
  addContent_sdiff_of_subset isSetRing_measurableSet hs ht hst

/-- Complement formula `μ sᶜ = μ Set.univ - μ s` for a measurable set `s`. -/
theorem apply_compl (μ : BoundedAddContent X) {s : Set X} (hs : MeasurableSet s) :
    μ sᶜ = μ Set.univ - μ s := by
  rw [compl_eq_univ_sdiff, μ.apply_sdiff_of_subset hs MeasurableSet.univ (subset_univ s)]

/-- Uniform bound on `|μ s|` over measurable sets `s`. -/
theorem bounded (μ : BoundedAddContent X) : ∃ C : ℝ, ∀ s, MeasurableSet s → |μ s| ≤ C :=
  μ.bounded'

end Core

/-! ### 1. Algebraic and Ordered-Module Structures -/

section AlgebraOrder

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise additive commutative group structure on `BoundedAddContent X`. -/
instance instAddCommGroup : AddCommGroup (BoundedAddContent X) where
  zero := ofUnion 0 rfl (fun _ _ _ _ _ ↦ by simp) ⟨0, fun _ _ ↦ by simp⟩ (fun _ _ ↦ rfl)
  add μ ν := ofUnion (fun s ↦ μ s + ν s) (by simp)
    (fun s t hs ht hdisj ↦ by
      simp only [μ.apply_union hs ht hdisj, ν.apply_union hs ht hdisj]; ring)
    ⟨μ.bounded.choose + ν.bounded.choose, fun s hs ↦
      (abs_add_le _ _).trans (add_le_add (μ.bounded.choose_spec s hs) (ν.bounded.choose_spec s hs))⟩
    (fun s hs ↦ by simp [hs])
  neg μ := ofUnion (fun s ↦ -μ s) (by simp)
    (fun s t hs ht hdisj ↦ by simp only [μ.apply_union hs ht hdisj]; ring)
    ⟨μ.bounded.choose, fun s hs ↦ by simpa using μ.bounded.choose_spec s hs⟩
    (fun s hs ↦ by simp [hs])
  sub μ ν := ofUnion (fun s ↦ μ s - ν s) (by simp)
    (fun s t hs ht hdisj ↦ by
      simp only [μ.apply_union hs ht hdisj, ν.apply_union hs ht hdisj]; ring)
    ⟨μ.bounded.choose + ν.bounded.choose, fun s hs ↦
      (abs_sub _ _).trans (add_le_add (μ.bounded.choose_spec s hs) (ν.bounded.choose_spec s hs))⟩
    (fun s hs ↦ by simp [hs])
  nsmul n μ := ofUnion (fun s ↦ (n : ℝ) * μ s) (by simp)
    (fun s t hs ht hdisj ↦ by simp only [μ.apply_union hs ht hdisj]; ring)
    ⟨(n : ℝ) * μ.bounded.choose, fun s hs ↦ by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (μ.bounded.choose_spec s hs) (Nat.cast_nonneg n)⟩
    (fun s hs ↦ by simp [hs])
  zsmul z μ := ofUnion (fun s ↦ (z : ℝ) * μ s) (by simp)
    (fun s t hs ht hdisj ↦ by simp only [μ.apply_union hs ht hdisj]; ring)
    ⟨|(z : ℝ)| * μ.bounded.choose, fun s hs ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (μ.bounded.choose_spec s hs) (abs_nonneg _)⟩
    (fun s hs ↦ by simp [hs])
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  nsmul_zero _ := ext fun _ _ ↦ by change ((0 : ℕ) : ℝ) * _ = 0; simp
  nsmul_succ n _ := ext fun _ _ ↦ by
    change ((n + 1 : ℕ) : ℝ) * _ = ((n : ℕ) : ℝ) * _ + _; push_cast; ring
  zsmul_zero' _ := ext fun _ _ ↦ by change ((0 : ℤ) : ℝ) * _ = 0; simp
  zsmul_succ' n _ := ext fun _ _ ↦ by
    change ((Int.ofNat n.succ : ℤ) : ℝ) * _ = ((Int.ofNat n : ℤ) : ℝ) * _ + _
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n _ := ext fun _ _ ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) * _ = -(((Int.ofNat n.succ : ℤ) : ℝ) * _)
    rw [Int.ofNat_eq_natCast, Int.cast_negSucc]; push_cast; ring
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _

/-- Pointwise `ℝ`-module structure on `BoundedAddContent X`. -/
instance instModule : Module ℝ (BoundedAddContent X) where
  smul c μ := ofUnion (fun s ↦ c * μ s) (by simp)
    (fun s t hs ht hdisj ↦ by simp only [μ.apply_union hs ht hdisj]; ring)
    ⟨|c| * μ.bounded.choose, fun s hs ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (μ.bounded.choose_spec s hs) (abs_nonneg c)⟩
    (fun s hs ↦ by simp [hs])
  one_smul _ := ext fun _ _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ _ ↦ zero_mul _

@[simp, grind =]
theorem zero_apply (s : Set X) : (0 : BoundedAddContent X) s = 0 := rfl

@[simp, grind =]
theorem add_apply (μ ν : BoundedAddContent X) (s : Set X) : (μ + ν) s = μ s + ν s := rfl

@[simp, grind =]
theorem neg_apply (μ : BoundedAddContent X) (s : Set X) : (-μ) s = -μ s := rfl

@[simp, grind =]
theorem sub_apply (μ ν : BoundedAddContent X) (s : Set X) : (μ - ν) s = μ s - ν s := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (μ : BoundedAddContent X) (s : Set X) : (c • μ) s = c * μ s := rfl

@[simp, grind =]
theorem finset_sum_apply {ι : Type*} (I : Finset ι) (f : ι → BoundedAddContent X) (s : Set X) :
    (∑ i ∈ I, f i) s = ∑ i ∈ I, f i s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [Finset.sum_insert hi, ih]

/-- Setwise partial order `μ ≤ ν ↔ ∀ s, MeasurableSet s → μ s ≤ ν s` on `BoundedAddContent X`. -/
instance instPartialOrder : PartialOrder (BoundedAddContent X) where
  le μ ν := ∀ s, MeasurableSet s → μ s ≤ ν s
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ s hs := (h₁ s hs).trans (h₂ s hs)
  le_antisymm _ _ h₁ h₂ := ext fun s hs ↦ le_antisymm (h₁ s hs) (h₂ s hs)

theorem le_iff {μ ν : BoundedAddContent X} :
    μ ≤ ν ↔ ∀ s, MeasurableSet s → μ s ≤ ν s := Iff.rfl

theorem le_iff' {μ ν : BoundedAddContent X} :
    μ ≤ ν ↔ ∀ s, μ s ≤ ν s := by
  refine ⟨fun h s ↦ ?_, fun h s _ ↦ h s⟩
  by_cases hs : MeasurableSet s
  · exact h s hs
  · simp [hs]

theorem nonneg_iff {μ : BoundedAddContent X} :
    0 ≤ μ ↔ ∀ s, MeasurableSet s → 0 ≤ μ s := by
  simp only [le_iff, zero_apply]

theorem nonneg_iff' {μ : BoundedAddContent X} :
    0 ≤ μ ↔ ∀ s, 0 ≤ μ s := by
  simpa using (le_iff' (μ := 0) (ν := μ))

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BoundedAddContent X) where
  add_le_add_left _ _ h τ s hs := by
    rw [add_apply, add_apply]; exact add_le_add_left (h s hs) (τ s)

instance instIsOrderedModule : IsOrderedModule ℝ (BoundedAddContent X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h s hs := by
    rw [smul_apply, smul_apply]; exact mul_le_mul_of_nonneg_left (h s hs) hc
  smul_le_smul_of_nonneg_right _ hμ _ _ hc s hs := by
    rw [smul_apply, smul_apply]; exact mul_le_mul_of_nonneg_right hc (nonneg_iff.mp hμ s hs)

/-- A nonnegative `BoundedAddContent` is monotone on measurable sets. -/
theorem mono_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    μ s ≤ μ t :=
  addContent_mono_of_nonneg isSetRing_measurableSet (fun u hu ↦ nonneg_iff.mp hμ u hu) hs ht hst

/-- A nonnegative `BoundedAddContent` is bounded at every set by its value on `Set.univ`. -/
theorem apply_le_univ_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) (s : Set X) :
    μ s ≤ μ Set.univ := by
  by_cases hs : MeasurableSet s
  · exact mono_of_nonneg hμ hs MeasurableSet.univ (subset_univ s)
  · rw [μ.not_measurable hs]
    exact nonneg_iff.mp hμ Set.univ MeasurableSet.univ

/-- A nonnegative `BoundedAddContent` vanishes identically if and only if it vanishes on
`Set.univ`. -/
theorem eq_zero_iff_univ_eq_zero_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ = 0 ↔ μ Set.univ = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h0 ↦ ext fun s hs ↦ ?_⟩
  rw [zero_apply]
  exact le_antisymm ((apply_le_univ_of_nonneg hμ s).trans_eq h0) (nonneg_iff.mp hμ s hs)

end AlgebraOrder

/-! ### 2. Jordan Decomposition -/

section Jordan

variable {X : Type*} [MeasurableSpace X]

private def posPartSet (μ : BoundedAddContent X) (s : Set X) : Set ℝ :=
  {r : ℝ | ∃ t, MeasurableSet t ∧ t ⊆ s ∧ r = μ t}

private lemma posPartSet_nonempty (μ : BoundedAddContent X) (s : Set X) :
    (posPartSet μ s).Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, empty_subset s, by simp⟩

private lemma posPartSet_bddAbove (μ : BoundedAddContent X) (s : Set X) :
    BddAbove (posPartSet μ s) := by
  obtain ⟨C, hC⟩ := μ.bounded'
  exact ⟨C, by rintro r ⟨t, ht, _, rfl⟩; exact (le_abs_self (μ t)).trans (hC t ht)⟩

private lemma sSup_posPartSet_nonneg (μ : BoundedAddContent X) (s : Set X) :
    0 ≤ sSup (posPartSet μ s) :=
  le_csSup (posPartSet_bddAbove μ s) ⟨∅, MeasurableSet.empty, empty_subset s, by simp⟩

private lemma sSup_posPartSet_union (μ : BoundedAddContent X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    sSup (posPartSet μ (A ∪ B)) = sSup (posPartSet μ A) + sSup (posPartSet μ B) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (posPartSet_nonempty μ (A ∪ B)) ?_
    rintro r ⟨T, hT, hTAB, rfl⟩
    have hTeq : T = (T ∩ A) ∪ (T ∩ B) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hTAB]
    rw [hTeq, μ.apply_union (hT.inter hA) (hT.inter hB)
      (hAB.mono inter_subset_right inter_subset_right)]
    exact add_le_add
      (le_csSup (posPartSet_bddAbove μ A) ⟨T ∩ A, hT.inter hA, inter_subset_right, rfl⟩)
      (le_csSup (posPartSet_bddAbove μ B) ⟨T ∩ B, hT.inter hB, inter_subset_right, rfl⟩)
  · have hstep1 : ∀ T₁, MeasurableSet T₁ → T₁ ⊆ A →
        μ T₁ + sSup (posPartSet μ B) ≤ sSup (posPartSet μ (A ∪ B)) := by
      intro T₁ hT₁ hT₁A
      rw [add_comm, ← le_sub_iff_add_le]
      refine csSup_le (posPartSet_nonempty μ B) ?_
      rintro r₂ ⟨T₂, hT₂, hT₂B, rfl⟩
      rw [le_sub_iff_add_le, add_comm, ← μ.apply_union hT₁ hT₂ (hAB.mono hT₁A hT₂B)]
      exact le_csSup (posPartSet_bddAbove μ (A ∪ B))
        ⟨T₁ ∪ T₂, hT₁.union hT₂, union_subset_union hT₁A hT₂B, rfl⟩
    rw [← le_sub_iff_add_le]
    refine csSup_le (posPartSet_nonempty μ A) ?_
    rintro r₁ ⟨T₁, hT₁, hT₁A, rfl⟩
    rw [le_sub_iff_add_le]
    exact hstep1 T₁ hT₁ hT₁A

/-- The positive variation part `μ⁺` of a bounded additive content `μ`, defined on measurable
sets `A` by `μ⁺(A) = sup { μ(B) | B ⊆ A measurable }`. -/
def posPart (μ : BoundedAddContent X) : BoundedAddContent X := by
  classical
  exact ofUnion
    (fun s ↦ if MeasurableSet s then sSup {r : ℝ | ∃ t, MeasurableSet t ∧ t ⊆ s ∧ r = μ t} else 0)
    (by
      rw [ite_eq_left MeasurableSet.empty]
      exact le_antisymm
        (csSup_le (posPartSet_nonempty μ ∅)
          (by rintro r ⟨t, _, ht, rfl⟩; simp [subset_empty_iff.mp ht]))
        (sSup_posPartSet_nonneg μ ∅))
    (fun s t hs ht hdisj ↦ by
      rw [ite_eq_left (hs.union ht), ite_eq_left hs, ite_eq_left ht]
      exact sSup_posPartSet_union μ hs ht hdisj)
    ⟨max μ.bounded.choose 0, fun s hs ↦ by
      have hnn : 0 ≤ sSup {r : ℝ | ∃ t, MeasurableSet t ∧ t ⊆ s ∧ r = μ t} :=
        sSup_posPartSet_nonneg μ s
      rw [ite_eq_left hs, abs_of_nonneg hnn]
      exact csSup_le (posPartSet_nonempty μ s)
        (by rintro r ⟨t, ht, _, rfl⟩
            exact (le_abs_self (μ t)).trans
              ((μ.bounded.choose_spec t ht).trans (le_max_left _ 0)))⟩
    (fun _ hs ↦ ite_eq_right hs)

/-- The negative variation part `μ⁻` of a bounded additive content `μ`, defined as `(-μ)⁺`. -/
def negPart (μ : BoundedAddContent X) : BoundedAddContent X :=
  (-μ).posPart

/-- The total variation `|μ| = μ⁺ + μ⁻` of a bounded additive content `μ`. -/
def totalVar (μ : BoundedAddContent X) : BoundedAddContent X :=
  μ.posPart + μ.negPart

theorem negPart_def (μ : BoundedAddContent X) : μ.negPart = (-μ).posPart := by rw [negPart]

theorem totalVar_def (μ : BoundedAddContent X) : μ.totalVar = μ.posPart + μ.negPart := by
  rw [totalVar]

/-- Evaluation of `μ.posPart` on a measurable set `s`. -/
theorem posPart_apply (μ : BoundedAddContent X) {s : Set X} (hs : MeasurableSet s) :
    μ.posPart s = sSup {r : ℝ | ∃ t, MeasurableSet t ∧ t ⊆ s ∧ r = μ t} := by
  classical
  rw [posPart, ofUnion_apply]
  exact ite_eq_left hs

/-- Evaluation of `μ.negPart` on a measurable set `s`. -/
theorem negPart_apply (μ : BoundedAddContent X) {s : Set X} (hs : MeasurableSet s) :
    μ.negPart s = sSup {r : ℝ | ∃ t, MeasurableSet t ∧ t ⊆ s ∧ r = -μ t} := by
  rw [negPart_def, posPart_apply (-μ) hs]
  simp only [neg_apply]

theorem posPart_nonneg (μ : BoundedAddContent X) : 0 ≤ μ.posPart :=
  nonneg_iff.mpr fun s hs ↦ by rw [posPart_apply μ hs]; exact sSup_posPartSet_nonneg μ s

theorem negPart_nonneg (μ : BoundedAddContent X) : 0 ≤ μ.negPart :=
  (-μ).posPart_nonneg

theorem totalVar_nonneg (μ : BoundedAddContent X) : 0 ≤ μ.totalVar :=
  add_nonneg μ.posPart_nonneg μ.negPart_nonneg

@[simp, grind =]
theorem posPart_neg (μ : BoundedAddContent X) : (-μ).posPart = μ.negPart := by rw [negPart]

@[simp, grind =]
theorem negPart_neg (μ : BoundedAddContent X) : (-μ).negPart = μ.posPart := by
  rw [negPart_def, neg_neg]

@[simp, grind =]
theorem totalVar_neg (μ : BoundedAddContent X) : (-μ).totalVar = μ.totalVar := by
  rw [totalVar_def, totalVar_def, posPart_neg, negPart_neg, add_comm]

private lemma posPart_apply_le_add_negPart_apply (μ : BoundedAddContent X) {s : Set X}
    (hs : MeasurableSet s) :
    μ.posPart s ≤ μ s + μ.negPart s := by
  rw [posPart_apply μ hs]
  refine csSup_le (posPartSet_nonempty μ s) ?_
  rintro r ⟨t, ht, hts, rfl⟩
  have hle : (-μ) (s \ t) ≤ μ.negPart s := by
    rw [negPart_def, posPart_apply (-μ) hs]
    exact le_csSup (posPartSet_bddAbove (-μ) s) ⟨s \ t, hs.diff ht, Set.sdiff_subset, rfl⟩
  rw [neg_apply, μ.apply_sdiff_of_subset ht hs hts] at hle
  linarith

/-- **Jordan decomposition**: `μ⁺ - μ⁻ = μ`. -/
theorem posPart_sub_negPart (μ : BoundedAddContent X) : μ.posPart - μ.negPart = μ := by
  ext s hs
  rw [sub_apply]
  have h1 := posPart_apply_le_add_negPart_apply μ hs
  have h2 := posPart_apply_le_add_negPart_apply (-μ) hs
  rw [posPart_neg, negPart_neg, neg_apply] at h2
  linarith

/-- Total variation decomposes as `μ⁺ + μ⁻ = |μ|`. -/
theorem posPart_add_negPart (μ : BoundedAddContent X) : μ.posPart + μ.negPart = μ.totalVar := by
  rw [totalVar_def]

theorem le_posPart (μ : BoundedAddContent X) : μ ≤ μ.posPart := by
  intro s hs
  have hsub := DFunLike.congr_fun (posPart_sub_negPart μ) s
  rw [sub_apply] at hsub
  have hneg : 0 ≤ μ.negPart s := nonneg_iff.mp μ.negPart_nonneg s hs
  linarith

theorem neg_le_negPart (μ : BoundedAddContent X) : -μ ≤ μ.negPart :=
  le_posPart (-μ)

/-- Monotonicity of `posPart` against nonnegative upper bounds: if `0 ≤ ν` and `μ ≤ ν`, then
`μ.posPart ≤ ν`. -/
theorem posPart_le_of_le {μ ν : BoundedAddContent X} (hν : 0 ≤ ν) (hμν : μ ≤ ν) :
    μ.posPart ≤ ν := by
  intro s hs
  rw [posPart_apply μ hs]
  refine csSup_le (posPartSet_nonempty μ s) ?_
  rintro r ⟨t, ht, hts, rfl⟩
  exact (hμν t ht).trans (mono_of_nonneg hν ht hs hts)

/-- For a nonnegative bounded additive content `μ`, `μ⁺ = μ`. -/
theorem posPart_eq_self_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.posPart = μ :=
  le_antisymm (posPart_le_of_le hμ le_rfl) (le_posPart μ)

/-- For a nonnegative bounded additive content `μ`, `μ⁻ = 0`. -/
theorem negPart_eq_zero_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.negPart = 0 := by
  have h := posPart_sub_negPart μ
  rwa [posPart_eq_self_of_nonneg hμ, sub_eq_self] at h

/-- For a nonnegative bounded additive content `μ`, `|μ| = μ`. -/
theorem totalVar_eq_self_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.totalVar = μ := by
  rw [← posPart_add_negPart, posPart_eq_self_of_nonneg hμ, negPart_eq_zero_of_nonneg hμ, add_zero]

@[simp, grind =]
theorem totalVar_zero : (0 : BoundedAddContent X).totalVar = 0 :=
  totalVar_eq_self_of_nonneg le_rfl

theorem posPart_add_le (μ ν : BoundedAddContent X) :
    (μ + ν).posPart ≤ μ.posPart + ν.posPart := by
  intro s hs
  rw [add_apply, posPart_apply (μ + ν) hs]
  refine csSup_le (posPartSet_nonempty (μ + ν) s) ?_
  rintro r ⟨t, ht, hts, rfl⟩
  rw [add_apply, posPart_apply μ hs, posPart_apply ν hs]
  exact add_le_add
    (le_csSup (posPartSet_bddAbove μ s) ⟨t, ht, hts, rfl⟩)
    (le_csSup (posPartSet_bddAbove ν s) ⟨t, ht, hts, rfl⟩)

theorem totalVar_add_le (μ ν : BoundedAddContent X) :
    (μ + ν).totalVar ≤ μ.totalVar + ν.totalVar := by
  have hneg : (μ + ν).negPart ≤ μ.negPart + ν.negPart := by
    rw [negPart_def, negPart_def, negPart_def, neg_add]
    exact posPart_add_le (-μ) (-ν)
  calc (μ + ν).totalVar
    _ = (μ + ν).posPart + (μ + ν).negPart := totalVar_def _
    _ ≤ (μ.posPart + ν.posPart) + (μ.negPart + ν.negPart) := add_le_add (posPart_add_le μ ν) hneg
    _ = (μ.posPart + μ.negPart) + (ν.posPart + ν.negPart) := by abel

theorem posPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : BoundedAddContent X) :
    (c • μ).posPart = c • μ.posPart := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [posPart_eq_self_of_nonneg (le_rfl : (0 : BoundedAddContent X) ≤ 0)]
  · ext s hs
    rw [smul_apply, posPart_apply (c • μ) hs, posPart_apply μ hs]
    refine le_antisymm ?_ ?_
    · refine csSup_le (posPartSet_nonempty (c • μ) s) ?_
      rintro r ⟨t, ht, hts, rfl⟩
      rw [smul_apply]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (posPartSet_bddAbove μ s) ⟨t, ht, hts, rfl⟩) hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (posPartSet_nonempty μ s) ?_
      rintro r ⟨t, ht, hts, rfl⟩
      rw [le_div_iff₀' hc_pos]
      exact le_csSup (posPartSet_bddAbove (c • μ) s) ⟨t, ht, hts, (smul_apply c μ t).symm⟩

theorem totalVar_smul (c : ℝ) (μ : BoundedAddContent X) :
    (c • μ).totalVar = |c| • μ.totalVar := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, totalVar_def, posPart_smul_of_nonneg hc μ,
      negPart_def, ← smul_neg, posPart_smul_of_nonneg hc (-μ), ← negPart_def,
      ← smul_add, ← totalVar_def]
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
    have hsmul : c • μ = (-c) • (-μ) := by rw [smul_neg, neg_smul, neg_neg]
    have hneg : -((-c) • (-μ)) = (-c) • μ := by rw [smul_neg, neg_neg]
    rw [abs_of_nonpos hc, hsmul, totalVar_def, posPart_smul_of_nonneg hc' (-μ),
      negPart_def, hneg, posPart_smul_of_nonneg hc' μ,
      posPart_neg, add_comm, ← smul_add, ← posPart_add_negPart]

/-- Pointwise bound `|μ s| ≤ μ.totalVar s` for every set `s : Set X`. -/
theorem abs_apply_le_totalVar (μ : BoundedAddContent X) (s : Set X) :
    |μ s| ≤ μ.totalVar s := by
  by_cases hs : MeasurableSet s
  · have h1 : μ s ≤ μ.posPart s := le_posPart μ s hs
    have h2 : -μ s ≤ μ.negPart s := by simpa only [neg_apply] using neg_le_negPart μ s hs
    have hpos : 0 ≤ μ.posPart s := nonneg_iff.mp μ.posPart_nonneg s hs
    have hneg : 0 ≤ μ.negPart s := nonneg_iff.mp μ.negPart_nonneg s hs
    rw [totalVar_def, add_apply, abs_le]
    exact ⟨by linarith, by linarith⟩
  · simp [hs]

end Jordan

/-! ### 3. Total-Variation Banach-Space Structure -/

section NormedSpace

variable {X : Type*} [MeasurableSpace X]

/-- A bounded additive content has zero total variation on `Set.univ` iff it is `0`. -/
theorem totalVar_univ_eq_zero_iff {μ : BoundedAddContent X} :
    μ.totalVar Set.univ = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ext fun s _ ↦ ?_, fun h ↦ by simp [h]⟩
  rw [zero_apply]
  exact abs_nonpos_iff.mp ((abs_apply_le_totalVar μ s).trans
    ((apply_le_univ_of_nonneg μ.totalVar_nonneg s).trans_eq h))

/-- Total-variation normed additive commutative group structure on `BoundedAddContent X`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BoundedAddContent X) where
  toAddCommGroup := instAddCommGroup
  norm μ := μ.totalVar Set.univ
  dist μ ν := (-μ + ν).totalVar Set.univ
  dist_self μ := by simp
  dist_comm μ ν := by
    have h : -μ + ν = -(-ν + μ) := by abel
    rw [h, totalVar_neg]
  dist_triangle μ ν τ := by
    have h : -μ + τ = (-μ + ν) + (-ν + τ) := by abel
    rw [h]
    exact (totalVar_add_le (-μ + ν) (-ν + τ) Set.univ MeasurableSet.univ).trans_eq (add_apply _ _ _)
  dist_eq _ _ := rfl
  eq_of_dist_eq_zero {μ ν} h := by
    have h0 : -μ + ν = 0 := totalVar_univ_eq_zero_iff.mp h
    ext s _
    have hs0 := DFunLike.congr_fun h0 s
    rw [add_apply, neg_apply, zero_apply] at hs0
    linarith

/-- Total-variation real normed space structure on `BoundedAddContent X`. -/
instance instNormedSpace : NormedSpace ℝ (BoundedAddContent X) where
  toModule := instModule
  norm_smul_le c μ := by
    change (c • μ).totalVar Set.univ ≤ ‖c‖ * μ.totalVar Set.univ
    rw [totalVar_smul, smul_apply, Real.norm_eq_abs]

theorem norm_def (μ : BoundedAddContent X) : ‖μ‖ = μ.totalVar Set.univ := rfl

/-- For a nonnegative bounded additive content `μ`, `‖μ‖ = μ Set.univ`. -/
theorem norm_eq_univ_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    ‖μ‖ = μ Set.univ := by
  rw [norm_def, totalVar_eq_self_of_nonneg hμ]

/-- Every set evaluation `|μ s|` is bounded by the total-variation norm `‖μ‖`. -/
theorem abs_apply_le_norm (μ : BoundedAddContent X) (s : Set X) : |μ s| ≤ ‖μ‖ :=
  (abs_apply_le_totalVar μ s).trans (apply_le_univ_of_nonneg μ.totalVar_nonneg s)

private lemma bddAbove_range_abs_apply (μ : BoundedAddContent X) :
    BddAbove (Set.range fun s : Set X ↦ |μ s|) :=
  ⟨‖μ‖, by rintro _ ⟨s, rfl⟩; exact abs_apply_le_norm μ s⟩

/-- Total-variation norm is bounded by twice the supremum of `|μ s|`:
`‖μ‖ ≤ 2 * ⨆ s : Set X, |μ s|`. -/
theorem norm_le_two_mul_iSup (μ : BoundedAddContent X) :
    ‖μ‖ ≤ 2 * ⨆ s : Set X, |μ s| := by
  have hsup (ν : BoundedAddContent X) : ν.posPart Set.univ ≤ ⨆ s : Set X, |ν s| := by
    rw [posPart_apply ν MeasurableSet.univ]
    refine csSup_le (posPartSet_nonempty ν Set.univ) ?_
    rintro r ⟨t, _, _, rfl⟩
    exact (le_abs_self (ν t)).trans (le_ciSup (bddAbove_range_abs_apply ν) t)
  have hneg_sup : μ.negPart Set.univ ≤ ⨆ s : Set X, |μ s| := by
    have heq : (fun s : Set X ↦ |(-μ) s|) = fun s : Set X ↦ |μ s| := by ext s; simp
    calc μ.negPart Set.univ
      _ = (-μ).posPart Set.univ := rfl
      _ ≤ ⨆ s : Set X, |(-μ) s| := hsup (-μ)
      _ = ⨆ s : Set X, |μ s| := by rw [heq]
  rw [norm_def, totalVar_def, add_apply]
  linarith [hsup μ]

/-- `BoundedAddContent X` (`ba(X, Σ)`) is a Banach space under the total-variation norm. -/
instance instCompleteSpace : CompleteSpace (BoundedAddContent X) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  have hnorm_s (s : Set X) : Summable fun n ↦ ‖u n s‖ :=
    hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [Real.norm_eq_abs]; exact abs_apply_le_norm (u n) s
  have hsum_s (s : Set X) : Summable fun n ↦ u n s := (hnorm_s s).of_norm
  let L : BoundedAddContent X :=
    ofUnion (fun s ↦ ∑' n, u n s)
      (by simp)
      (fun s t hs ht hdisj ↦ by
        simp_rw [fun n ↦ (u n).apply_union hs ht hdisj]
        exact (hsum_s s).tsum_add (hsum_s t))
      (⟨∑' n, ‖u n‖, fun s _ ↦ by
        calc |∑' n, u n s|
          _ ≤ ∑' n, ‖u n s‖ := norm_tsum_le_tsum_norm (hnorm_s s)
          _ ≤ ∑' n, ‖u n‖ := Summable.tsum_le_tsum
            (fun n ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_norm (u n) s)
            (hnorm_s s) hu⟩)
      (fun s hs ↦ by simp [hs])
  refine ⟨L, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (by simpa using (tendsto_sum_nat_add fun n ↦ ‖u n‖).const_mul 2)
  have hbd (s : Set X) : |((∑ i ∈ Finset.range m, u i) - L) s| ≤ ∑' k, ‖u (k + m)‖ := by
    have htail : ((∑ i ∈ Finset.range m, u i) - L) s = -∑' k, u (k + m) s := by
      rw [sub_apply, finset_sum_apply]
      change (∑ i ∈ Finset.range m, u i s) - (∑' n, u n s) = -∑' k, u (k + m) s
      rw [← (hsum_s s).sum_add_tsum_nat_add m]; ring
    rw [htail, abs_neg]
    have hnorm_tail := (summable_nat_add_iff m).mpr (hnorm_s s)
    calc |∑' k, u (k + m) s|
      _ ≤ ∑' k, ‖u (k + m) s‖ := norm_tsum_le_tsum_norm hnorm_tail
      _ ≤ ∑' k, ‖u (k + m)‖ := Summable.tsum_le_tsum
        (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_norm (u (k + m)) s)
        hnorm_tail ((summable_nat_add_iff m).mpr hu)
  exact (norm_le_two_mul_iSup _).trans (mul_le_mul_of_nonneg_left (ciSup_le hbd) (by norm_num))

end NormedSpace

/-! ### 4. Bochner–Phillips Vector Lattice -/

section Lattice

variable {X : Type*} [MeasurableSpace X]

/-- Bochner–Phillips vector-lattice structure on `BoundedAddContent X`, with
`μ ⊔ ν = μ + (ν - μ)⁺` and `μ ⊓ ν = μ - (μ - ν)⁺`. -/
instance instLattice : Lattice (BoundedAddContent X) where
  sup μ ν := μ + (ν - μ).posPart
  le_sup_left μ ν := by simpa using add_le_add_right (posPart_nonneg (ν - μ)) μ
  le_sup_right μ ν := by
    have h := add_le_add_right (le_posPart (ν - μ)) μ
    simpa [add_comm, add_sub_cancel] using h
  sup_le μ ν τ hμ hν := by
    have h3 := add_le_add_right (posPart_le_of_le (sub_nonneg.mpr hμ) (sub_le_sub_right hν μ)) μ
    simpa [add_comm, add_sub_cancel] using h3
  inf μ ν := μ - (μ - ν).posPart
  inf_le_left μ ν := sub_le_self μ (posPart_nonneg (μ - ν))
  inf_le_right μ ν := by simpa using sub_le_sub_left (le_posPart (μ - ν)) μ
  le_inf τ μ ν hμ hν := by
    have h3 := sub_le_sub_left (posPart_le_of_le (sub_nonneg.mpr hμ) (sub_le_sub_left hν μ)) μ
    simpa using h3

/-- De Morgan identity `μ ⊓ ν = -((-μ) ⊔ (-ν))` in `BoundedAddContent X`. -/
theorem inf_eq_neg_sup_neg (μ ν : BoundedAddContent X) :
    μ ⊓ ν = -((-μ) ⊔ (-ν)) := by
  change μ - (μ - ν).posPart = -(-μ + (-ν - -μ).posPart)
  rw [show -ν - -μ = μ - ν by abel]; abel

/-- Lattice-addition identity `(μ ⊓ ν) + (μ ⊔ ν) = μ + ν`. -/
theorem inf_add_sup (μ ν : BoundedAddContent X) :
    (μ ⊓ ν) + (μ ⊔ ν) = μ + ν := by
  have h1 : (ν - μ).posPart = (μ - ν).negPart := by rw [negPart_def, neg_sub]
  have h2 := posPart_sub_negPart (μ - ν)
  change (μ - (μ - ν).posPart) + (μ + (ν - μ).posPart) = μ + ν
  rw [h1]
  calc (μ - (μ - ν).posPart) + (μ + (μ - ν).negPart)
    _ = μ + μ - ((μ - ν).posPart - (μ - ν).negPart) := by abel
    _ = μ + ν := by rw [h2]; abel

/-- Positive and negative Jordan parts are lattice-disjoint: `μ⁺ ⊓ μ⁻ = 0`. -/
@[simp, grind =]
theorem posPart_inf_negPart (μ : BoundedAddContent X) :
    μ.posPart ⊓ μ.negPart = 0 := by
  change μ.posPart - (μ.posPart - μ.negPart).posPart = 0; rw [posPart_sub_negPart, sub_self]

/-- The lattice absolute value `|μ| = μ ⊔ (-μ)` coincides with `μ.totalVar`. -/
theorem abs_eq_totalVar (μ : BoundedAddContent X) : |μ| = μ.totalVar := by
  have h : -μ - μ = (2 : ℝ) • (-μ) := by ext s _; simp [two_mul]; ring
  change μ + (-μ - μ).posPart = μ.totalVar
  rw [h, posPart_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← negPart_def]
  ext s _
  have hsub : μ.posPart s - μ.negPart s = μ s := DFunLike.congr_fun (posPart_sub_negPart μ) s
  rw [add_apply, smul_apply, totalVar_def, add_apply]
  linarith

/-- The total-variation norm on `BoundedAddContent X` is solid, making `ba(X, Σ)` a Banach
lattice. -/
instance instHasSolidNorm : HasSolidNorm (BoundedAddContent X) where
  solid μ ν h := by
    have huniv : |μ| Set.univ ≤ |ν| Set.univ := h Set.univ MeasurableSet.univ
    rwa [abs_eq_totalVar μ, abs_eq_totalVar ν] at huniv

/-- Bochner–Phillips infimum formula: for nonnegative `μ, ν` and measurable `E`,
`(μ ⊓ ν) E = inf { μ(C) + ν(E \ C) | C ⊆ E measurable }`. -/
theorem inf_apply_of_nonneg {μ ν : BoundedAddContent X} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    {E : Set X} (hE : MeasurableSet E) :
    (μ ⊓ ν) E = sInf {r : ℝ | ∃ C, MeasurableSet C ∧ C ⊆ E ∧ r = μ C + ν (E \ C)} := by
  let S : Set ℝ := {r : ℝ | ∃ C, MeasurableSet C ∧ C ⊆ E ∧ r = μ C + ν (E \ C)}
  have hS_ne : S.Nonempty := ⟨ν E, ∅, MeasurableSet.empty, empty_subset E, by simp⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by
      rintro r ⟨C, hC, _, rfl⟩
      exact add_nonneg (nonneg_iff.mp hμ C hC) (nonneg_iff.mp hν (E \ C) (hE.diff hC))⟩
  change (μ - (μ - ν).posPart) E = sInf S
  rw [sub_apply, posPart_apply (μ - ν) hE]
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro r ⟨C, hC, hCE, rfl⟩
    have hle : (μ - ν) (E \ C) ≤ sSup {r : ℝ | ∃ t, MeasurableSet t ∧ t ⊆ E ∧ r = (μ - ν) t} :=
      le_csSup (posPartSet_bddAbove (μ - ν) E) ⟨E \ C, hE.diff hC, Set.sdiff_subset, rfl⟩
    rw [sub_apply, μ.apply_sdiff_of_subset hC hE hCE] at hle
    linarith
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (posPartSet_nonempty (μ - ν) E) ?_
    rintro r ⟨D, hD, hDE, rfl⟩
    have hle : sInf S ≤ μ (E \ D) + ν (E \ (E \ D)) :=
      csInf_le hS_bdd ⟨E \ D, hE.diff hD, Set.sdiff_subset, rfl⟩
    rw [μ.apply_sdiff_of_subset hD hE hDE, sdiff_sdiff_eq_self hDE] at hle
    rw [sub_apply]
    linarith

/-- Two nonnegative bounded additive contents are lattice-orthogonal (`μ ⊓ ν = 0`) if and only if
`(μ ⊓ ν) Set.univ = 0`. -/
theorem inf_eq_zero_iff_of_nonneg {μ ν : BoundedAddContent X} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    μ ⊓ ν = 0 ↔ (μ ⊓ ν) Set.univ = 0 :=
  eq_zero_iff_univ_eq_zero_of_nonneg (le_inf hμ hν)

end Lattice

/-! ### 5. Countably Additive and Purely Finitely Additive Measures -/

section DecompositionSimplices

variable {X : Type*} [MeasurableSpace X]

/-- A bounded additive content `μ` is countably additive (`σ`-additive) if for every pairwise
disjoint sequence `(f n)` of measurable sets, `∑' n, μ (f n) = μ (⋃ n, f n)` in the sense of
`HasSum`. -/
def IsCountablyAdditive (μ : BoundedAddContent X) : Prop :=
  ∀ f : ℕ → Set X, (∀ n, MeasurableSet (f n)) → Pairwise (Disjoint on f) →
    HasSum (fun n ↦ μ (f n)) (μ (⋃ n, f n))

theorem isCountablyAdditive_def (μ : BoundedAddContent X) :
    μ.IsCountablyAdditive ↔
      ∀ f : ℕ → Set X, (∀ n, MeasurableSet (f n)) → Pairwise (Disjoint on f) →
        HasSum (fun n ↦ μ (f n)) (μ (⋃ n, f n)) := Iff.rfl

theorem IsCountablyAdditive.neg {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    (-μ).IsCountablyAdditive := by
  intro f hf hdisj
  simpa only [neg_apply] using (hμ f hf hdisj).neg

omit [MeasurableSpace X] in
private lemma iUnion_sdiff_succ_of_antitone {s : ℕ → Set X} (hant : Antitone s) :
    (⋃ n, s n \ s (n + 1)) = s 0 \ ⋂ n, s n := by
  ext x
  simp only [mem_iUnion, Set.mem_sdiff, mem_iInter]
  constructor
  · rintro ⟨n, hxn, hxn1⟩
    exact ⟨hant (Nat.zero_le n) hxn, fun h ↦ hxn1 (h (n + 1))⟩
  · rintro ⟨hx0, hnotall⟩
    classical
    push Not at hnotall
    let m := Nat.find hnotall
    have hm : x ∉ s m := Nat.find_spec hnotall
    have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ hx0)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hm_eq : Nat.find hnotall = n + 1 := hn
    have hm' : x ∉ s (n + 1) := by simpa [hn] using hm
    exact ⟨n, by_contra fun hxn ↦ Nat.find_min hnotall (hm_eq ▸ Nat.lt_succ_self n) hxn, hm'⟩

/-- A nonnegative bounded additive content `μ` is countably additive if and only if `μ (s n) → 0`
for every decreasing sequence `(s n)` of measurable sets with empty intersection. -/
theorem isCountablyAdditive_iff_tendsto_empty {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.IsCountablyAdditive ↔
      ∀ s : ℕ → Set X, (∀ n, MeasurableSet (s n)) → Antitone s → (⋂ n, s n) = ∅ →
        Tendsto (fun n ↦ μ (s n)) atTop (𝓝 0) := by
  refine ⟨fun hca s hs hant hinter ↦ ?_, fun htendsto f hf hdisj ↦ ?_⟩
  · let t : ℕ → Set X := fun n ↦ s n \ s (n + 1)
    have ht_meas : ∀ n, MeasurableSet (t n) := fun n ↦ (hs n).diff (hs (n + 1))
    have ht_disj : Pairwise (Disjoint on t) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [Function.onFun, Set.disjoint_left]
        exact fun x hxi hxj ↦ hxi.2 (hant (Nat.succ_le_of_lt hlt) hxj.1)
      · exact absurd rfl hij
      · rw [Function.onFun, Set.disjoint_left]
        exact fun x hxi hxj ↦ hxj.2 (hant (Nat.succ_le_of_lt hgt) hxi.1)
    have hsum : HasSum (fun n ↦ μ (t n)) (μ (s 0)) := by
      have h := hca t ht_meas ht_disj
      rwa [iUnion_sdiff_succ_of_antitone hant, hinter, Set.sdiff_empty] at h
    have hpartial (n : ℕ) : ∑ i ∈ Finset.range n, μ (t i) = μ (s 0) - μ (s n) := by
      have hdiff (i : ℕ) : μ (t i) = μ (s i) - μ (s (i + 1)) :=
        μ.apply_sdiff_of_subset (hs (i + 1)) (hs i) (hant (Nat.le_succ i))
      simp_rw [hdiff]
      exact Finset.sum_range_sub' (fun k ↦ μ (s k)) n
    have hlim : Tendsto (fun n ↦ μ (s 0) - μ (s n)) atTop (𝓝 (μ (s 0))) := by
      simpa only [hpartial] using hsum.tendsto_sum_nat
    simpa only [sub_sub_cancel, sub_self] using (tendsto_const_nhds (x := μ (s 0))).sub hlim
  · let s : ℕ → Set X := fun n ↦ (⋃ i, f i) \ ⋃ i ∈ Finset.range n, f i
    have hs_meas : ∀ n, MeasurableSet (s n) := fun n ↦
      (MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun i _ ↦ hf i)
    have hs_ant : Antitone s := by
      intro m n hmn x hx
      refine ⟨hx.1, fun hmem ↦ hx.2 ?_⟩
      simp only [mem_iUnion, Finset.mem_range] at hmem ⊢
      obtain ⟨i, hi, hxi⟩ := hmem
      exact ⟨i, hi.trans_le hmn, hxi⟩
    have hs_inter : (⋂ n, s n) = ∅ := by
      ext x
      simp only [s, mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range, mem_empty_iff_false,
        iff_false, not_forall, not_and, not_not]
      by_cases hx : ∃ i, x ∈ f i
      · obtain ⟨i, hxi⟩ := hx
        exact ⟨i + 1, fun _ ↦ ⟨i, Nat.lt_succ_self i, hxi⟩⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    have hlim : Tendsto (fun n ↦ μ (s n)) atTop (𝓝 0) := htendsto s hs_meas hs_ant hs_inter
    have hsn (n : ℕ) : μ (s n) = μ (⋃ i, f i) - ∑ i ∈ Finset.range n, μ (f i) := by
      rw [μ.apply_sdiff_of_subset (Finset.measurableSet_biUnion _ fun i _ ↦ hf i)
        (MeasurableSet.iUnion hf) (iUnion₂_subset fun i _ ↦ subset_iUnion f i),
        μ.apply_biUnion (fun i _ ↦ hf i) (hdisj.pairwiseDisjoint _)]
    simp_rw [hsn] at hlim
    have hpartial : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, μ (f i)) atTop (𝓝 (μ (⋃ i, f i))) := by
      simpa only [sub_sub_cancel, sub_zero] using
        (tendsto_const_nhds (x := μ (⋃ i, f i))).sub hlim
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ nonneg_iff.mp hμ (f i) (hf i)) _).mpr hpartial

/-- Domination preserves countable additivity for nonnegative bounded additive contents: if
`0 ≤ lam ≤ μ` and `μ` is countably additive, then `lam` is countably additive. -/
theorem isCountablyAdditive_of_le_of_nonneg {lam μ : BoundedAddContent X}
    (hlam : 0 ≤ lam) (hle : lam ≤ μ) (hμ : μ.IsCountablyAdditive) :
    lam.IsCountablyAdditive := by
  rw [isCountablyAdditive_iff_tendsto_empty hlam]
  intro s hs hant hinter
  exact squeeze_zero (fun n ↦ nonneg_iff.mp hlam (s n) (hs n)) (fun n ↦ hle (s n) (hs n))
    ((isCountablyAdditive_iff_tendsto_empty (hlam.trans hle)).mp hμ s hs hant hinter)

/-- Embed a countably additive `SignedMeasure X` as a `BoundedAddContent X`. -/
def ofSignedMeasure (s : SignedMeasure X) : BoundedAddContent X :=
  ofUnion s s.empty
    (fun A B hA hB hdisj ↦ s.of_union hdisj hA hB)
    (⟨s.totalVariation.real Set.univ, fun A hA ↦ by
      rw [s.apply_eq_posPart_real_sub_negPart_real hA]
      calc |s.toJordanDecomposition.posPart.real A - s.toJordanDecomposition.negPart.real A|
        _ ≤ s.toJordanDecomposition.posPart.real A + s.toJordanDecomposition.negPart.real A :=
            (abs_sub _ _).trans (by
              rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
        _ = s.totalVariation.real A := by
            rw [SignedMeasure.totalVariation, measureReal_add_apply]
        _ ≤ s.totalVariation.real Set.univ := measureReal_mono (subset_univ A)⟩)
    (fun _ hA ↦ s.not_measurable hA)

@[simp, grind =]
theorem ofSignedMeasure_apply (s : SignedMeasure X) (A : Set X) :
    ofSignedMeasure s A = s A := by
  rw [ofSignedMeasure, ofUnion_apply]

theorem isCountablyAdditive_ofSignedMeasure (s : SignedMeasure X) :
    (ofSignedMeasure s).IsCountablyAdditive :=
  fun _ hf hdisj ↦ s.m_iUnion hf hdisj

/-- Upgrade a countably additive `BoundedAddContent X` to a `SignedMeasure X`. -/
def toSignedMeasure (μ : BoundedAddContent X) (hμ : μ.IsCountablyAdditive) : SignedMeasure X where
  measureOf' := μ
  empty' := μ.empty'
  not_measurable' _ hs := μ.not_measurable' _ hs
  m_iUnion' _ hf hdisj := hμ _ hf hdisj

@[simp, grind =]
theorem toSignedMeasure_apply (μ : BoundedAddContent X) (hμ : μ.IsCountablyAdditive) (A : Set X) :
    μ.toSignedMeasure hμ A = μ A := by
  rw [toSignedMeasure]; rfl

/-- A bounded additive content is countably additive if and only if it agrees on all measurable
sets with a `SignedMeasure X`. -/
theorem isCountablyAdditive_iff_exists_signedMeasure (μ : BoundedAddContent X) :
    μ.IsCountablyAdditive ↔ ∃ s : SignedMeasure X, ∀ A, MeasurableSet A → s A = μ A :=
  ⟨fun hμ ↦ ⟨μ.toSignedMeasure hμ, fun _ _ ↦ toSignedMeasure_apply μ hμ _⟩,
    fun ⟨s, hs⟩ ↦ by
      have heq : ofSignedMeasure s = μ := ext hs
      rw [← heq]
      exact isCountablyAdditive_ofSignedMeasure s⟩

/-- Coerce a finite positive measure `ν : Measure X` into `BoundedAddContent X`. -/
def ofMeasure (ν : Measure X) [IsFiniteMeasure ν] : BoundedAddContent X := by
  classical
  exact ofUnion (fun s ↦ if MeasurableSet s then ν.real s else 0)
    (by simp)
    (fun s t hs ht hdisj ↦ by
      rw [ite_eq_left (hs.union ht), ite_eq_left hs, ite_eq_left ht, measureReal_union hdisj ht])
    (⟨ν.real Set.univ, fun s hs ↦ by
      rw [ite_eq_left hs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ s)⟩)
    (fun _ hs ↦ ite_eq_right hs)

@[simp, grind =]
theorem ofMeasure_apply (ν : Measure X) [IsFiniteMeasure ν] {s : Set X} (hs : MeasurableSet s) :
    ofMeasure ν s = ν.real s := by
  classical
  rw [ofMeasure, ofUnion_apply]
  exact ite_eq_left hs

theorem ofMeasure_nonneg (ν : Measure X) [IsFiniteMeasure ν] : 0 ≤ ofMeasure ν :=
  nonneg_iff.mpr fun s hs ↦ by rw [ofMeasure_apply ν hs]; exact measureReal_nonneg

@[simp, grind =]
theorem norm_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    ‖ofMeasure ν‖ = ν.real Set.univ := by
  rw [norm_eq_univ_of_nonneg (ofMeasure_nonneg ν), ofMeasure_apply ν MeasurableSet.univ]

/-- Every finite measure defines a countably additive `BoundedAddContent`. -/
theorem isCountablyAdditive_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    (ofMeasure ν).IsCountablyAdditive := by
  have heq : ofSignedMeasure ν.toSignedMeasure = ofMeasure ν :=
    ext fun s hs ↦ by rw [ofSignedMeasure_apply, Measure.toSignedMeasure_apply_measurable hs,
      ofMeasure_apply ν hs]
  rw [← heq]
  exact isCountablyAdditive_ofSignedMeasure ν.toSignedMeasure

/-- Dirac point mass as a `BoundedAddContent X`. -/
def dirac (x : X) : BoundedAddContent X := ofMeasure (Measure.dirac x)

@[simp]
theorem dirac_apply (x : X) {s : Set X} (hs : MeasurableSet s) :
    dirac x s = s.indicator 1 x := by
  classical
  rw [dirac, ofMeasure_apply (Measure.dirac x) hs, measureReal_def, Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]

private lemma posPart_ofSignedMeasure (s : SignedMeasure X) :
    (ofSignedMeasure s).posPart = ofMeasure s.toJordanDecomposition.posPart := by
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, _⟩ := s.toJordanDecomposition_spec
  ext A hA
  rw [posPart_apply (ofSignedMeasure s) hA, ofMeasure_apply _ hA, hpos,
    s.toMeasureOfZeroLE_real_apply hi₂ hi₁ hA]
  refine le_antisymm ?_ ?_
  · refine csSup_le (posPartSet_nonempty (ofSignedMeasure s) A) ?_
    rintro r ⟨B, hB, hBA, rfl⟩
    rw [ofSignedMeasure_apply]
    have hsplit : B = (i ∩ B) ∪ (iᶜ ∩ B) := by
      rw [← union_inter_distrib_right, union_compl_self, univ_inter]
    have hdisj : Disjoint (i ∩ B) (iᶜ ∩ B) :=
      disjoint_compl_right.mono inter_subset_left inter_subset_left
    have h1 : s (i ∩ B) ≤ s (i ∩ A) := by
      have hdiff : s (i ∩ A) = s (i ∩ B) + s ((i ∩ A) \ (i ∩ B)) := by
        rw [← s.of_union disjoint_sdiff_right (hi₁.inter hB) ((hi₁.inter hA).diff (hi₁.inter hB)),
          union_sdiff_cancel (inter_subset_inter_right i hBA)]
      have hnn : 0 ≤ s ((i ∩ A) \ (i ∩ B)) :=
        s.nonneg_of_zero_le_restrict
          (s.zero_le_restrict_subset hi₁ (Set.sdiff_subset.trans inter_subset_left) hi₂)
      linarith
    have h2 : s (iᶜ ∩ B) ≤ 0 :=
      s.nonpos_of_restrict_le_zero
        (s.restrict_le_zero_subset hi₁.compl inter_subset_left hi₃)
    rw [hsplit, s.of_union hdisj (hi₁.inter hB) (hi₁.compl.inter hB)]
    linarith
  · exact le_csSup (posPartSet_bddAbove (ofSignedMeasure s) A)
      ⟨i ∩ A, hi₁.inter hA, inter_subset_right, rfl⟩

/-- If `μ` is countably additive, then `μ.posPart` and `μ.negPart` are also countably additive. -/
theorem IsCountablyAdditive.posPart {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    μ.posPart.IsCountablyAdditive := by
  have heq : ofSignedMeasure (μ.toSignedMeasure hμ) = μ :=
    ext fun s _ ↦ by rw [ofSignedMeasure_apply, toSignedMeasure_apply]
  rw [← heq, posPart_ofSignedMeasure]
  exact isCountablyAdditive_ofMeasure _

theorem IsCountablyAdditive.negPart {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    μ.negPart.IsCountablyAdditive := by
  rw [negPart_def]
  exact hμ.neg.posPart

end DecompositionSimplices

section Simplices

/-- The `ℝ`-submodule `ca(X, Σ)` of countably additive bounded contents. -/
def caSubmodule (X : Type*) [MeasurableSpace X] : Submodule ℝ (BoundedAddContent X) where
  carrier := {μ | μ.IsCountablyAdditive}
  zero_mem' _ _ _ := by simp
  add_mem' hμ hν f hf hdisj := by
    simpa only [add_apply] using (hμ f hf hdisj).add (hν f hf hdisj)
  smul_mem' c _ hμ f hf hdisj := by
    simpa only [smul_apply, smul_eq_mul] using (hμ f hf hdisj).const_smul c

@[simp, grind =]
theorem mem_caSubmodule_iff {X : Type*} [MeasurableSpace X] {μ : BoundedAddContent X} :
    μ ∈ caSubmodule X ↔ μ.IsCountablyAdditive := Iff.rfl

/-- A bounded additive content `μ` is purely finitely additive if every nonnegative countably
additive content dominated by `μ⁺` or by `μ⁻` is `0`. -/
def IsPurelyFinitelyAdditive {X : Type*} [MeasurableSpace X] (μ : BoundedAddContent X) : Prop :=
  (∀ lam : BoundedAddContent X, 0 ≤ lam → lam ≤ μ.posPart → IsCountablyAdditive lam → lam = 0) ∧
    (∀ lam : BoundedAddContent X, 0 ≤ lam → lam ≤ μ.negPart → IsCountablyAdditive lam → lam = 0)

theorem isPurelyFinitelyAdditive_def {X : Type*} [MeasurableSpace X] (μ : BoundedAddContent X) :
    μ.IsPurelyFinitelyAdditive ↔
      (∀ lam : BoundedAddContent X,
        0 ≤ lam → lam ≤ μ.posPart → IsCountablyAdditive lam → lam = 0) ∧
      (∀ lam : BoundedAddContent X,
        0 ≤ lam → lam ≤ μ.negPart → IsCountablyAdditive lam → lam = 0) := Iff.rfl

/-- For a nonnegative bounded additive content `μ`, `μ` is purely finitely additive if and only if
every nonnegative countably additive content `lam ≤ μ` is `0`. -/
theorem isPurelyFinitelyAdditive_iff_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.IsPurelyFinitelyAdditive ↔
      ∀ lam : BoundedAddContent X, 0 ≤ lam → lam ≤ μ → lam.IsCountablyAdditive → lam = 0 := by
  rw [isPurelyFinitelyAdditive_def, posPart_eq_self_of_nonneg hμ, negPart_eq_zero_of_nonneg hμ]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun lam h0 hle _ ↦ le_antisymm hle h0⟩⟩

private lemma pfa_of_le_add {X : Type*} [MeasurableSpace X] {μ₁ μ₂ : BoundedAddContent X}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (h1 : ∀ lam, 0 ≤ lam → lam ≤ μ₁ → lam.IsCountablyAdditive → lam = 0)
    (h2 : ∀ lam, 0 ≤ lam → lam ≤ μ₂ → lam.IsCountablyAdditive → lam = 0) :
    ∀ lam, 0 ≤ lam → lam ≤ μ₁ + μ₂ → lam.IsCountablyAdditive → lam = 0 := by
  intro lam hlam hle hca
  let lam₁ : BoundedAddContent X := lam ⊓ μ₁
  let lam₂ : BoundedAddContent X := (lam - μ₁).posPart
  have hlam₁_0 : 0 ≤ lam₁ := le_inf hlam hμ₁
  have hlam₁_zero : lam₁ = 0 :=
    h1 lam₁ hlam₁_0 inf_le_right (isCountablyAdditive_of_le_of_nonneg hlam₁_0 inf_le_left hca)
  have hsum : lam₁ + lam₂ = lam := by
    change (lam - (lam - μ₁).posPart) + (lam - μ₁).posPart = lam
    abel
  have hlam₂_eq : lam₂ = lam := by simpa [hlam₁_zero] using hsum
  have hlam₂_le : lam₂ ≤ μ₂ := posPart_le_of_le hμ₂ (sub_le_iff_le_add'.mpr hle)
  exact hlam₂_eq ▸ h2 lam₂ (posPart_nonneg _) hlam₂_le (hlam₂_eq ▸ hca)

/-- A bounded additive content `μ` is purely finitely additive if and only if its total variation
`μ.totalVar` is purely finitely additive. -/
theorem isPurelyFinitelyAdditive_iff_totalVar {X : Type*} [MeasurableSpace X]
    (μ : BoundedAddContent X) :
    μ.IsPurelyFinitelyAdditive ↔ μ.totalVar.IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_of_nonneg μ.totalVar_nonneg, isPurelyFinitelyAdditive_def]
  refine ⟨fun ⟨h1, h2⟩ ↦ pfa_of_le_add μ.posPart_nonneg μ.negPart_nonneg h1 h2, fun h ↦ ?_⟩
  refine ⟨fun lam h0 hle hca ↦ h lam h0 (hle.trans ?_) hca,
    fun lam h0 hle hca ↦ h lam h0 (hle.trans ?_) hca⟩
  · simpa [totalVar_def] using add_le_add_right μ.negPart_nonneg μ.posPart
  · simpa [totalVar_def] using add_le_add_left μ.posPart_nonneg μ.negPart

/-- Domination preserves pure finite additivity for nonnegative bounded additive contents: if
`0 ≤ lam ≤ μ` and `μ` is purely finitely additive, then `lam` is purely finitely additive. -/
theorem isPurelyFinitelyAdditive_of_le_of_nonneg {X : Type*} [MeasurableSpace X]
    {lam μ : BoundedAddContent X} (hlam : 0 ≤ lam) (hle : lam ≤ μ)
    (hμ : μ.IsPurelyFinitelyAdditive) :
    lam.IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_of_nonneg hlam]
  intro η hη0 hη_le hη_ca
  exact (isPurelyFinitelyAdditive_iff_of_nonneg (hlam.trans hle)).mp
    hμ η hη0 (hη_le.trans hle) hη_ca

/-- A bounded additive content that is both countably additive and purely finitely additive is
`0`. -/
theorem eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive {X : Type*} [MeasurableSpace X]
    {μ : BoundedAddContent X} (hca : μ.IsCountablyAdditive) (hpfa : μ.IsPurelyFinitelyAdditive) :
    μ = 0 := by
  have hpos : μ.posPart = 0 := hpfa.1 μ.posPart μ.posPart_nonneg le_rfl hca.posPart
  have hneg : μ.negPart = 0 := hpfa.2 μ.negPart μ.negPart_nonneg le_rfl hca.negPart
  rw [← posPart_sub_negPart μ, hpos, hneg, sub_zero]

/-- The simplex of finitely additive probability measures `{ μ ∈ ba(X, Σ) | 0 ≤ μ ∧ μ(X) = 1 }`. -/
def probSimplex (X : Type*) [MeasurableSpace X] : Set (BoundedAddContent X) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1}

/-- The simplex of countably additive probability measures. -/
def caProbSimplex (X : Type*) [MeasurableSpace X] : Set (BoundedAddContent X) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsCountablyAdditive}

/-- The simplex of purely finitely additive probability measures. -/
def pfaProbSimplex (X : Type*) [MeasurableSpace X] : Set (BoundedAddContent X) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsPurelyFinitelyAdditive}

@[grind =]
theorem mem_probSimplex_iff {X : Type*} [MeasurableSpace X] {μ : BoundedAddContent X} :
    μ ∈ probSimplex X ↔ 0 ≤ μ ∧ μ Set.univ = 1 := Iff.rfl

@[grind =]
theorem mem_caProbSimplex_iff {X : Type*} [MeasurableSpace X] {μ : BoundedAddContent X} :
    μ ∈ caProbSimplex X ↔ 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsCountablyAdditive := Iff.rfl

@[grind =]
theorem mem_pfaProbSimplex_iff {X : Type*} [MeasurableSpace X] {μ : BoundedAddContent X} :
    μ ∈ pfaProbSimplex X ↔ 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsPurelyFinitelyAdditive := Iff.rfl

/-- `probSimplex X` is convex. -/
theorem convex_probSimplex (X : Type*) [MeasurableSpace X] : Convex ℝ (probSimplex X) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hμ.1) (smul_nonneg hb hν.1), ?_⟩
  rw [add_apply, smul_apply, smul_apply, hμ.2, hν.2, mul_one, mul_one, hab]

/-- The `{0, 1}`-valued finitely additive probability measure induced by an ultrafilter `𝒰` on
`X`. -/
def ultrafilterCharge {X : Type*} [MeasurableSpace X] (𝒰 : Ultrafilter X) :
    BoundedAddContent X := by
  classical
  exact ofUnion (fun s ↦ if MeasurableSet s then (if s ∈ 𝒰 then 1 else 0) else 0)
    (by simp)
    (fun s t hs ht hdisj ↦ by
      rw [ite_eq_left (hs.union ht), ite_eq_left hs, ite_eq_left ht, Ultrafilter.union_mem_iff]
      by_cases hsU : s ∈ 𝒰 <;> by_cases htU : t ∈ 𝒰
      · exfalso
        have hinter : s ∩ t ∈ 𝒰 := Filter.inter_mem hsU htU
        rw [hdisj.inter_eq] at hinter
        exact Ultrafilter.empty_notMem hinter
      · simp [hsU, htU]
      · simp [hsU, htU]
      · simp [hsU, htU])
    (⟨1, fun s hs ↦ by rw [ite_eq_left hs]; split_ifs <;> norm_num⟩)
    (fun _ hs ↦ ite_eq_right hs)

@[simp]
theorem ultrafilterCharge_apply_of_mem {X : Type*} [MeasurableSpace X] (𝒰 : Ultrafilter X)
    {s : Set X} (hs : MeasurableSet s) (hsU : s ∈ 𝒰) :
    ultrafilterCharge 𝒰 s = 1 := by
  classical
  rw [ultrafilterCharge, ofUnion_apply, ite_eq_left hs, ite_eq_left hsU]

@[simp]
theorem ultrafilterCharge_apply_of_notMem {X : Type*} [MeasurableSpace X] (𝒰 : Ultrafilter X)
    {s : Set X} (hs : MeasurableSet s) (hsU : s ∉ 𝒰) :
    ultrafilterCharge 𝒰 s = 0 := by
  classical
  rw [ultrafilterCharge, ofUnion_apply, ite_eq_left hs, ite_eq_right hsU]

theorem ultrafilterCharge_mem_probSimplex {X : Type*} [MeasurableSpace X] (𝒰 : Ultrafilter X) :
    ultrafilterCharge 𝒰 ∈ probSimplex X := by
  refine ⟨fun s hs ↦ ?_, ultrafilterCharge_apply_of_mem 𝒰 MeasurableSet.univ Filter.univ_mem⟩
  by_cases hsU : s ∈ 𝒰
  · simp [ultrafilterCharge_apply_of_mem 𝒰 hs hsU]
  · simp [ultrafilterCharge_apply_of_notMem 𝒰 hs hsU]

/-- A non-principal ultrafilter (`Filter.hyperfilter ℕ`) induces a purely finitely additive
probability measure on `ℕ`. -/
theorem ultrafilterCharge_hyperfilter_mem_pfaProbSimplex :
    ultrafilterCharge (Filter.hyperfilter ℕ) ∈ pfaProbSimplex ℕ := by
  have hprob := ultrafilterCharge_mem_probSimplex (Filter.hyperfilter ℕ)
  refine ⟨hprob.1, hprob.2, (isPurelyFinitelyAdditive_iff_of_nonneg hprob.1).mpr ?_⟩
  intro lam hlam0 hlam_le hlam_ca
  have hsingle (n : ℕ) : lam {n} = 0 := by
    have hnot : ({n} : Set ℕ) ∉ Filter.hyperfilter ℕ :=
      Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n)
    have hle := hlam_le {n} (measurableSet_singleton n)
    rw [ultrafilterCharge_apply_of_notMem _ (measurableSet_singleton n) hnot] at hle
    exact le_antisymm hle (nonneg_iff.mp hlam0 {n} (measurableSet_singleton n))
  have huniv : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by ext n; simp
  have hsum := hlam_ca (fun n : ℕ ↦ ({n} : Set ℕ)) (fun n ↦ measurableSet_singleton n)
    (fun i j hij ↦ disjoint_singleton.mpr hij)
  rw [huniv] at hsum
  simp_rw [hsingle] at hsum
  exact (eq_zero_iff_univ_eq_zero_of_nonneg hlam0).mpr (hasSum_zero.unique hsum).symm

end Simplices

/-! ### 6. Measurable-Subset Restriction and Extension -/

section RestrictExtend

variable {X : Type*} [MeasurableSpace X]

/-- Restrict a bounded additive content `μ` to a subset `A : Set X` on the same ambient space
(returning `0` if `A` is not measurable). -/
def restrictSet (μ : BoundedAddContent X) (A : Set X) : BoundedAddContent X := by
  classical
  exact if hA : MeasurableSet A then
    ofUnion (fun s ↦ if MeasurableSet s then μ (s ∩ A) else 0)
      (by simp)
      (fun s t hs ht hdisj ↦ by
        rw [ite_eq_left (hs.union ht), ite_eq_left hs, ite_eq_left ht, union_inter_distrib_right,
          μ.apply_union (hs.inter hA) (ht.inter hA)
            (hdisj.mono inter_subset_left inter_subset_left)])
      ⟨μ.bounded'.choose, fun s hs ↦ by
        rw [ite_eq_left hs]; exact μ.bounded'.choose_spec _ (hs.inter hA)⟩
      (fun _ hs ↦ ite_eq_right hs)
  else 0

theorem restrictSet_not_measurable (μ : BoundedAddContent X) {A : Set X} (hA : ¬ MeasurableSet A) :
    μ.restrictSet A = 0 := by
  classical
  exact dite_eq_right hA

@[simp, grind =]
theorem restrictSet_apply (μ : BoundedAddContent X) {A s : Set X}
    (hA : MeasurableSet A) (hs : MeasurableSet s) :
    μ.restrictSet A s = μ (s ∩ A) := by
  classical
  rw [restrictSet, dite_eq_left hA, ofUnion_apply, ite_eq_left hs]

@[simp, grind =]
theorem restrictSet_apply_univ (μ : BoundedAddContent X) (A : Set X) :
    μ.restrictSet A Set.univ = μ A := by
  by_cases hA : MeasurableSet A
  · rw [restrictSet_apply μ hA MeasurableSet.univ, univ_inter]
  · rw [restrictSet_not_measurable μ hA, zero_apply, μ.not_measurable hA]

theorem restrictSet_eq_self (μ : BoundedAddContent X) {A s : Set X}
    (hA : MeasurableSet A) (hs : MeasurableSet s) (hsA : s ⊆ A) :
    μ.restrictSet A s = μ s := by
  rw [restrictSet_apply μ hA hs, inter_eq_left.mpr hsA]

theorem restrictSet_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) (A : Set X) :
    0 ≤ μ.restrictSet A := by
  by_cases hA : MeasurableSet A
  · refine nonneg_iff.mpr fun s hs ↦ ?_
    rw [restrictSet_apply μ hA hs]
    exact nonneg_iff.mp hμ (s ∩ A) (hs.inter hA)
  · rw [restrictSet_not_measurable μ hA]

theorem restrictSet_posPart (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    (μ.restrictSet A).posPart = μ.posPart.restrictSet A := by
  ext s hs
  rw [posPart_apply (μ.restrictSet A) hs, restrictSet_apply μ.posPart hA hs,
    posPart_apply μ (hs.inter hA)]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, hts, rfl⟩
    exact ⟨t ∩ A, ht.inter hA, inter_subset_inter_left A hts, restrictSet_apply μ hA ht⟩
  · rintro ⟨t, ht, htA, rfl⟩
    exact ⟨t, ht, htA.trans inter_subset_left,
      (restrictSet_eq_self μ hA ht (htA.trans inter_subset_right)).symm⟩

theorem restrictSet_negPart (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    (μ.restrictSet A).negPart = μ.negPart.restrictSet A := by
  have hneg : -(μ.restrictSet A) = (-μ).restrictSet A := by
    ext s hs; rw [neg_apply, restrictSet_apply μ hA hs, restrictSet_apply (-μ) hA hs, neg_apply]
  rw [negPart_def, hneg, restrictSet_posPart (-μ) hA, ← negPart_def]

theorem restrictSet_totalVar (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    (μ.restrictSet A).totalVar = μ.totalVar.restrictSet A := by
  ext s hs
  rw [totalVar_def, add_apply, restrictSet_posPart μ hA, restrictSet_negPart μ hA,
    restrictSet_apply μ.posPart hA hs, restrictSet_apply μ.negPart hA hs,
    restrictSet_apply μ.totalVar hA hs, totalVar_def, add_apply]

theorem norm_restrictSet_eq_totalVar (μ : BoundedAddContent X) {A : Set X}
    (hA : MeasurableSet A) : ‖μ.restrictSet A‖ = μ.totalVar A := by
  rw [norm_def, restrictSet_totalVar μ hA, restrictSet_apply_univ]

theorem norm_restrictSet_le (μ : BoundedAddContent X) (A : Set X) : ‖μ.restrictSet A‖ ≤ ‖μ‖ := by
  by_cases hA : MeasurableSet A
  · rw [norm_restrictSet_eq_totalVar μ hA, norm_def]
    exact apply_le_univ_of_nonneg μ.totalVar_nonneg A
  · rw [restrictSet_not_measurable μ hA]; simp

theorem norm_restrictSet_eq_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) (A : Set X) :
    ‖μ.restrictSet A‖ = μ A := by
  rw [norm_eq_univ_of_nonneg (restrictSet_nonneg hμ A), restrictSet_apply_univ]

/-- Restrict a bounded additive content `μ` on `X` to a measurable subset `A : Set X`, yielding
a `BoundedAddContent A` on the subtype `A`. -/
def restrictSubtype (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    BoundedAddContent A :=
  ofUnion (fun t ↦ μ (Subtype.val '' t))
    (by simp)
    (fun s t hs ht hdisj ↦ by
      rw [image_union]
      exact μ.apply_union (hA.subtype_image hs) (hA.subtype_image ht)
        (disjoint_image_of_injective Subtype.val_injective hdisj))
    ⟨μ.bounded'.choose, fun t ht ↦ μ.bounded'.choose_spec _ (hA.subtype_image ht)⟩
    (fun _ ht ↦ μ.not_measurable fun himg ↦ ht (MeasurableSet.of_subtype_image himg))

@[simp, grind =]
theorem restrictSubtype_apply (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A)
    (t : Set A) :
    μ.restrictSubtype hA t = μ (Subtype.val '' t) := by
  rw [restrictSubtype, ofUnion_apply]

theorem restrictSubtype_apply_univ (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    μ.restrictSubtype hA Set.univ = μ A := by
  rw [restrictSubtype_apply, Subtype.coe_image_univ]

theorem restrictSubtype_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) {A : Set X}
    (hA : MeasurableSet A) :
    0 ≤ μ.restrictSubtype hA :=
  nonneg_iff.mpr fun t ht ↦ by
    rw [restrictSubtype_apply]; exact nonneg_iff.mp hμ (Subtype.val '' t) (hA.subtype_image ht)

/-- Extend a bounded additive content `ν` on a subset `A : Set X` to `BoundedAddContent X` by
pulling back measurable sets along `Subtype.val : A → X`. -/
def extendSubtype {A : Set X} (ν : BoundedAddContent A) : BoundedAddContent X := by
  classical
  exact ofUnion (fun s ↦ if MeasurableSet s then ν (Subtype.val ⁻¹' s) else 0)
    (by simp)
    (fun s t hs ht hdisj ↦ by
      rw [ite_eq_left (hs.union ht), ite_eq_left hs, ite_eq_left ht, preimage_union]
      exact ν.apply_union (hs.preimage measurable_subtype_coe) (ht.preimage measurable_subtype_coe)
        (hdisj.preimage Subtype.val))
    ⟨ν.bounded'.choose, fun s hs ↦ by
      rw [ite_eq_left hs]; exact ν.bounded'.choose_spec _ (hs.preimage measurable_subtype_coe)⟩
    (fun _ hs ↦ ite_eq_right hs)

@[simp, grind =]
theorem extendSubtype_apply {A : Set X} (ν : BoundedAddContent A) {s : Set X}
    (hs : MeasurableSet s) :
    extendSubtype ν s = ν (Subtype.val ⁻¹' s) := by
  classical
  rw [extendSubtype, ofUnion_apply]
  exact ite_eq_left hs

theorem extendSubtype_apply_univ {A : Set X} (ν : BoundedAddContent A) :
    extendSubtype ν Set.univ = ν Set.univ := by
  rw [extendSubtype_apply ν MeasurableSet.univ, preimage_univ]

theorem extendSubtype_nonneg {A : Set X} {ν : BoundedAddContent A} (hν : 0 ≤ ν) :
    0 ≤ extendSubtype ν :=
  nonneg_iff.mpr fun s hs ↦ by
    rw [extendSubtype_apply ν hs]
    exact nonneg_iff.mp hν _ (hs.preimage measurable_subtype_coe)

@[simp, grind =]
theorem extendSubtype_restrictSubtype (μ : BoundedAddContent X) {A : Set X}
    (hA : MeasurableSet A) :
    extendSubtype (μ.restrictSubtype hA) = μ.restrictSet A := by
  ext s hs
  rw [extendSubtype_apply _ hs, restrictSubtype_apply, restrictSet_apply μ hA hs,
    Subtype.image_preimage_coe, inter_comm]

@[simp, grind =]
theorem restrictSubtype_extendSubtype {A : Set X} (hA : MeasurableSet A)
    (ν : BoundedAddContent A) :
    (extendSubtype ν).restrictSubtype hA = ν := by
  ext t ht
  rw [restrictSubtype_apply, extendSubtype_apply ν (hA.subtype_image ht),
    preimage_image_eq t Subtype.val_injective]

private lemma extendSubtype_posPart {A : Set X} (ν : BoundedAddContent A) :
    (extendSubtype ν).posPart = extendSubtype ν.posPart := by
  let fval : A → X := Subtype.val
  ext s hs
  rw [posPart_apply (extendSubtype ν) hs, extendSubtype_apply ν.posPart hs,
    posPart_apply ν (hs.preimage measurable_subtype_coe)]
  refine le_antisymm ?_ ?_
  · refine csSup_le (posPartSet_nonempty (extendSubtype ν) s) ?_
    rintro r ⟨t, ht, hts, rfl⟩
    rw [extendSubtype_apply ν ht]
    exact le_csSup (posPartSet_bddAbove ν (fval ⁻¹' s))
      ⟨fval ⁻¹' t, ht.preimage measurable_subtype_coe, preimage_mono hts, rfl⟩
  · refine csSup_le (posPartSet_nonempty ν (fval ⁻¹' s)) ?_
    rintro r ⟨u, hu, hus, rfl⟩
    obtain ⟨B, hB, rfl⟩ := hu
    let t : Set X := B ∩ s
    have ht : MeasurableSet t := hB.inter hs
    have hpre : fval ⁻¹' t = fval ⁻¹' B := by
      ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hus hx⟩⟩
    rw [← hpre, ← extendSubtype_apply ν ht]
    exact le_csSup (posPartSet_bddAbove (extendSubtype ν) s) ⟨t, ht, inter_subset_right, rfl⟩

/-- Extending a content on a subtype preserves its total-variation norm:
`‖extendSubtype ν‖ = ‖ν‖`. -/
theorem norm_extendSubtype {A : Set X} (ν : BoundedAddContent A) :
    ‖extendSubtype ν‖ = ‖ν‖ := by
  have hneg : extendSubtype (-ν) = -extendSubtype ν := by
    ext s hs; simp [extendSubtype_apply _ hs]
  have hpos := DFunLike.congr_fun (extendSubtype_posPart ν) Set.univ
  have hneg_part := DFunLike.congr_fun (extendSubtype_posPart (-ν)) Set.univ
  rw [hneg] at hneg_part
  rw [norm_def, totalVar_def, add_apply, hpos, ← posPart_neg ν.extendSubtype, hneg_part,
    extendSubtype_apply_univ, extendSubtype_apply_univ,
    ← negPart_def, ← add_apply, ← totalVar_def, ← norm_def]

theorem norm_restrictSubtype_eq_totalVar (μ : BoundedAddContent X) {A : Set X}
    (hA : MeasurableSet A) : ‖μ.restrictSubtype hA‖ = μ.totalVar A := by
  rw [← norm_extendSubtype, extendSubtype_restrictSubtype μ hA, norm_restrictSet_eq_totalVar μ hA]

theorem norm_restrictSubtype_le (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    ‖μ.restrictSubtype hA‖ ≤ ‖μ‖ := by
  rw [← norm_extendSubtype, extendSubtype_restrictSubtype μ hA]; exact norm_restrictSet_le μ A

theorem norm_restrictSubtype_eq_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) {A : Set X}
    (hA : MeasurableSet A) : ‖μ.restrictSubtype hA‖ = μ A := by
  rw [norm_eq_univ_of_nonneg (restrictSubtype_nonneg hμ hA), restrictSubtype_apply_univ]

end RestrictExtend

end BoundedAddContent

end PaperLib.MeasureTheory
