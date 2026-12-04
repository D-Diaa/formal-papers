module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multiobjective Optimization, Pareto Dominance, and Scalarization

This module develops order-theoretic Pareto dominance, weighted-sum and normalized weighted-sum
scalarization over `ℝ`, comonotone objective alignment, and separating witnesses over a decision
space `U`, feasible set `S : Set U`, criterion index type `ι`, and objective map `J : U → ι → α`:

- **Order-theoretic Pareto dominance**: `StronglyDominates`, `IsEfficient`, and
  `IsWeaklyEfficient` over `[LT α]` / `[Preorder α]`, partial-order and linear-order
  characterizations, `IsEfficient.isWeaklyEfficient` (`[Nonempty ι]`), single-coordinate weak
  efficiency (`isWeaklyEfficient_of_isMinOn_coord`), pullback/image/order-embedding/index-bijection
  invariance, and collapse to scalar `IsMinOn` on `[Subsingleton ι]` and `[Unique ι]`.
- **Weighted-sum and normalized weighted-sum scalarization (`[Fintype ι]`)**: `weightedObj`,
  `normalizedWeightedObj`, algebraic linearity and positive-scalar rescaling invariance (`0 < c`),
  dominance strict monotonicity, Pareto efficiency under positive weights or nonnegative unique
  minimizers, and weak efficiency under nonnegative nonzero weights.
- **Coordinatewise and comonotone alignment**: `IsComonotoneOn` relative to a reference index
  `i₀`, monotone and nonnegative affine sufficiency, and simultaneous minimization of all
  nonnegative scalarizations together with `IsEfficient`.
- **Separating witnesses and sharpness counterexamples**: strictly nonzero witnesses on
  `Fin 2 → ℝ` and `ℝ` separating `IsWeaklyEfficient` from `IsEfficient`, an explicit
  non-scalarizable Pareto optimum on `{(1, 5), (5, 1), (4, 4)}`, positive and negative witnesses
  for all predicates, and an `ι = Empty` counterexample showing sharpness of `[Nonempty ι]`.

## Main declarations

- `Multiobjective.StronglyDominates`, `Multiobjective.IsEfficient`,
  `Multiobjective.IsWeaklyEfficient`, `Multiobjective.IsEfficient.isWeaklyEfficient`,
  `Multiobjective.isEfficient_preimage_iff`,
  `Multiobjective.isEfficient_iff_mem_and_isMinOn_unique`.
- `Multiobjective.weightedObj`, `Multiobjective.normalizedWeightedObj`,
  `Multiobjective.normalizedWeightedObj_eq_weightedObj`,
  `Multiobjective.isEfficient_of_isMinOn_weightedObj`,
  `Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj`,
  `Multiobjective.isEfficient_of_unique_isMinOn_weightedObj`,
  `Multiobjective.isEfficient_of_isMinOn_normalizedWeightedObj`,
  `Multiobjective.isWeaklyEfficient_of_isMinOn_normalizedWeightedObj`.
- `Multiobjective.IsComonotoneOn`, `Multiobjective.isEfficient_of_forall_isMinOn`,
  `Multiobjective.IsComonotoneOn.isEfficient`,
  `Multiobjective.IsComonotoneOn.isMinOn_weightedObj`,
  `Multiobjective.IsComonotoneOn.isMinOn_normalizedWeightedObj`.
- `Multiobjective.exists_isWeaklyEfficient_not_isEfficient`,
  `Multiobjective.isEfficient_nonscalarizable_fin_two`,
  `Multiobjective.not_isMinOn_weightedObj_nonscalarizable_fin_two`,
  `Multiobjective.exists_isEfficient_not_isWeaklyEfficient_empty`.
-/

@[expose] public section

namespace Multiobjective

/-! ### Order-theoretic Pareto dominance -/

section ParetoDominance

section LT

variable {U ι α : Type*} [LT α]

/-- Componentwise strong dominance `y ≺_str z` on `ι → α`: `y i < z i` for every `i : ι`. -/
def StronglyDominates (y z : ι → α) : Prop := ∀ i, y i < z i

/-- Definitional equality for `Multiobjective.StronglyDominates`. -/
theorem stronglyDominates_def (y z : ι → α) : StronglyDominates y z = (∀ i, y i < z i) := rfl

/-- Characterization of `StronglyDominates` via universal coordinatewise strict inequality. -/
@[simp, grind =]
theorem stronglyDominates_iff {y z : ι → α} : StronglyDominates y z ↔ ∀ i, y i < z i := Iff.rfl

/-- Characterization of `StronglyDominates` on `Fin 2 → α`. -/
theorem stronglyDominates_fin_two {y z : Fin 2 → α} :
    StronglyDominates y z ↔ y 0 < z 0 ∧ y 1 < z 1 := by
  simp only [stronglyDominates_iff, Fin.forall_fin_two]

/-- Pullback of `StronglyDominates` along an index map `f : κ → ι`. -/
theorem stronglyDominates_comp {κ : Type*} (f : κ → ι) {y z : ι → α}
    (h : StronglyDominates y z) : StronglyDominates (y ∘ f) (z ∘ f) := fun k ↦ h (f k)

/-- Invariance of `StronglyDominates` under an index bijection `e : κ ≃ ι`. -/
theorem stronglyDominates_comp_equiv {κ : Type*} (e : κ ≃ ι) {y z : ι → α} :
    StronglyDominates (y ∘ e) (z ∘ e) ↔ StronglyDominates y z :=
  ⟨fun h i ↦ by simpa using h (e.symm i), fun h ↦ stronglyDominates_comp e h⟩

/-- `uStar` is weakly Pareto efficient on `S` for `J` if `uStar ∈ S` and no `u ∈ S` strongly
dominates `J uStar` in every criterion. -/
def IsWeaklyEfficient (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, ¬ StronglyDominates (J u) (J uStar)

/-- Definitional equality for `Multiobjective.IsWeaklyEfficient`. -/
theorem isWeaklyEfficient_def (S : Set U) (J : U → ι → α) (uStar : U) :
    IsWeaklyEfficient S J uStar = (uStar ∈ S ∧ ∀ u ∈ S, ¬ StronglyDominates (J u) (J uStar)) :=
  rfl

/-- Logical characterization of `IsWeaklyEfficient`. -/
@[simp, grind =]
theorem isWeaklyEfficient_iff {S : Set U} {J : U → ι → α} {uStar : U} :
    IsWeaklyEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, ¬ StronglyDominates (J u) (J uStar) :=
  Iff.rfl

/-- Feasibility projection for `IsWeaklyEfficient`. -/
theorem IsWeaklyEfficient.mem {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsWeaklyEfficient S J uStar) : uStar ∈ S := h.1

/-- Non-dominance projection for `IsWeaklyEfficient`. -/
theorem IsWeaklyEfficient.not_stronglyDominates {S : Set U} {J : U → ι → α} {uStar u : U}
    (h : IsWeaklyEfficient S J uStar) (hu : u ∈ S) : ¬ StronglyDominates (J u) (J uStar) :=
  h.2 u hu

/-- Coordinatewise negation form of weak Pareto efficiency. -/
theorem isWeaklyEfficient_iff_exists_not_lt {S : Set U} {J : U → ι → α} {uStar : U} :
    IsWeaklyEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, ∃ i, ¬ J u i < J uStar i := by
  simp only [isWeaklyEfficient_iff, stronglyDominates_iff, not_forall]

/-- Restriction of `IsWeaklyEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsWeaklyEfficient.of_subset {S T : Set U} {J : U → ι → α} {uStar : U}
    (hT : IsWeaklyEfficient T J uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsWeaklyEfficient S J uStar := ⟨huStar, fun _ hu ↦ hT.not_stronglyDominates (hST hu)⟩

/-- Unconstrained weak Pareto efficiency on `Set.univ`. -/
theorem isWeaklyEfficient_univ_iff {J : U → ι → α} {uStar : U} :
    IsWeaklyEfficient Set.univ J uStar ↔ ∀ u, ¬ StronglyDominates (J u) (J uStar) := by
  simp only [isWeaklyEfficient_iff, Set.mem_univ, forall_const, true_and]

/-- Pullback of `IsWeaklyEfficient` along a decision-space map `g : V → U`. -/
theorem IsWeaklyEfficient.preimage {V : Type*} (g : V → U) {S : Set U} {J : U → ι → α}
    {vStar : V} (h : IsWeaklyEfficient S J (g vStar)) :
    IsWeaklyEfficient (g ⁻¹' S) (J ∘ g) vStar := ⟨h.mem, fun _ hv ↦ h.not_stronglyDominates hv⟩

/-- Preimage equivalence for `IsWeaklyEfficient` when `S ⊆ Set.range g`. -/
theorem isWeaklyEfficient_preimage_iff {V : Type*} {g : V → U} {S : Set U} {J : U → ι → α}
    {vStar : V} (hg : S ⊆ Set.range g) :
    IsWeaklyEfficient (g ⁻¹' S) (J ∘ g) vStar ↔ IsWeaklyEfficient S J (g vStar) := by
  refine ⟨fun h ↦ ⟨h.mem, fun u hu ↦ ?_⟩, fun h ↦ h.preimage g⟩
  obtain ⟨v, rfl⟩ := hg hu; exact h.not_stronglyDominates hu

/-- Image equivalence for `IsWeaklyEfficient` at `g vStar` when `vStar ∈ T`. -/
theorem isWeaklyEfficient_image_iff {V : Type*} {g : V → U} {T : Set V} {J : U → ι → α}
    {vStar : V} (hv : vStar ∈ T) :
    IsWeaklyEfficient (g '' T) J (g vStar) ↔ IsWeaklyEfficient T (J ∘ g) vStar := by
  refine ⟨fun h ↦ ⟨hv, fun v hvT ↦ h.not_stronglyDominates ⟨v, hvT, rfl⟩⟩,
    fun h ↦ ⟨⟨vStar, hv, rfl⟩, ?_⟩⟩
  rintro _ ⟨v, hvT, rfl⟩; exact h.not_stronglyDominates hvT

/-- Invariance of `IsWeaklyEfficient` under a criterion index bijection `e : κ ≃ ι`. -/
theorem isWeaklyEfficient_comp_right_equiv {κ : Type*} (e : κ ≃ ι) {S : Set U}
    {J : U → ι → α} {uStar : U} :
    IsWeaklyEfficient S (fun u ↦ J u ∘ e) uStar ↔ IsWeaklyEfficient S J uStar := by
  simp only [isWeaklyEfficient_iff, stronglyDominates_comp_equiv]

end LT

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- Strong dominance implies pointwise non-strict dominance `y ≤ z`. -/
theorem StronglyDominates.le {y z : ι → α} (h : StronglyDominates y z) : y ≤ z := fun i ↦ (h i).le

/-- Transitivity of `StronglyDominates`. -/
theorem StronglyDominates.trans {x y z : ι → α} (hxy : StronglyDominates x y)
    (hyz : StronglyDominates y z) : StronglyDominates x z := fun i ↦ (hxy i).trans (hyz i)

/-- On `[Nonempty ι]`, strong dominance implies strict product inequality `y < z`. -/
theorem StronglyDominates.lt [Nonempty ι] {y z : ι → α} (h : StronglyDominates y z) : y < z :=
  Pi.lt_def.mpr ⟨h.le, Classical.arbitrary ι, h (Classical.arbitrary ι)⟩

/-- On `[Nonempty ι]`, `StronglyDominates` is irreflexive. -/
theorem StronglyDominates.irrefl [Nonempty ι] (y : ι → α) : ¬ StronglyDominates y y :=
  fun h ↦ lt_irrefl y h.lt

/-- On `[Nonempty ι]`, `StronglyDominates` is asymmetric. -/
theorem StronglyDominates.asymm [Nonempty ι] {y z : ι → α} (h : StronglyDominates y z) :
    ¬ StronglyDominates z y := fun h' ↦ lt_asymm h.lt h'.lt

/-- `uStar` is Pareto efficient on `S` for `J` if `uStar ∈ S` and no `u ∈ S` satisfies
`J u < J uStar` in `Pi.preorder`. -/
def IsEfficient (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, ¬ J u < J uStar

/-- Definitional equality for `Multiobjective.IsEfficient`. -/
theorem isEfficient_def (S : Set U) (J : U → ι → α) (uStar : U) :
    IsEfficient S J uStar = (uStar ∈ S ∧ ∀ u ∈ S, ¬ J u < J uStar) := rfl

/-- Logical characterization of `IsEfficient`. -/
@[simp, grind =]
theorem isEfficient_iff {S : Set U} {J : U → ι → α} {uStar : U} :
    IsEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, ¬ J u < J uStar := Iff.rfl

/-- Feasibility projection for `IsEfficient`. -/
theorem IsEfficient.mem {S : Set U} {J : U → ι → α} {uStar : U} (h : IsEfficient S J uStar) :
    uStar ∈ S := h.1

/-- Non-dominance projection for `IsEfficient`. -/
theorem IsEfficient.not_lt {S : Set U} {J : U → ι → α} {uStar u : U}
    (h : IsEfficient S J uStar) (hu : u ∈ S) : ¬ J u < J uStar := h.2 u hu

/-- Componentwise characterization of `IsEfficient` via `Pi.lt_def`. -/
theorem isEfficient_iff_forall_lt {S : Set U} {J : U → ι → α} {uStar : U} :
    IsEfficient S J uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, (∀ i, J u i ≤ J uStar i) → ∀ i, ¬ J u i < J uStar i := by
  simp only [isEfficient_iff, Pi.lt_def, Pi.le_def, not_and, not_exists]

/-- On `[Nonempty ι]`, Pareto efficiency implies weak Pareto efficiency. -/
theorem IsEfficient.isWeaklyEfficient [Nonempty ι] {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsEfficient S J uStar) : IsWeaklyEfficient S J uStar :=
  ⟨h.mem, fun _ hu hdom ↦ h.not_lt hu hdom.lt⟩

/-- Restriction of `IsEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsEfficient.of_subset {S T : Set U} {J : U → ι → α} {uStar : U}
    (hT : IsEfficient T J uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsEfficient S J uStar := ⟨huStar, fun _ hu ↦ hT.not_lt (hST hu)⟩

/-- Every point `uStar` is Pareto efficient on the singleton set `{uStar}`. -/
theorem isEfficient_singleton (J : U → ι → α) (uStar : U) : IsEfficient {uStar} J uStar :=
  ⟨rfl, by rintro u rfl; exact lt_irrefl _⟩

/-- Unconstrained Pareto efficiency on `Set.univ`. -/
theorem isEfficient_univ_iff {J : U → ι → α} {uStar : U} :
    IsEfficient Set.univ J uStar ↔ ∀ u, ¬ J u < J uStar := by
  simp only [isEfficient_iff, Set.mem_univ, forall_const, true_and]

/-- Minimizing a single coordinate objective `J · i₀` on `S` at `uStar ∈ S` implies weak Pareto
efficiency. -/
theorem isWeaklyEfficient_of_isMinOn_coord {S : Set U} {J : U → ι → α} {uStar : U} (i₀ : ι)
    (huStar : uStar ∈ S) (hmin : IsMinOn (fun u ↦ J u i₀) S uStar) :
    IsWeaklyEfficient S J uStar :=
  ⟨huStar, fun _ hu hdom ↦ not_lt_of_ge (hmin hu) (hdom i₀)⟩

/-- Pullback of `IsEfficient` along a decision-space map `g : V → U`. -/
theorem IsEfficient.preimage {V : Type*} (g : V → U) {S : Set U} {J : U → ι → α} {vStar : V}
    (h : IsEfficient S J (g vStar)) : IsEfficient (g ⁻¹' S) (J ∘ g) vStar :=
  ⟨h.mem, fun _ hv ↦ h.not_lt hv⟩

/-- Preimage equivalence for `IsEfficient` when `S ⊆ Set.range g`. -/
theorem isEfficient_preimage_iff {V : Type*} {g : V → U} {S : Set U} {J : U → ι → α}
    {vStar : V} (hg : S ⊆ Set.range g) :
    IsEfficient (g ⁻¹' S) (J ∘ g) vStar ↔ IsEfficient S J (g vStar) := by
  refine ⟨fun h ↦ ⟨h.mem, fun u hu ↦ ?_⟩, fun h ↦ h.preimage g⟩
  obtain ⟨v, rfl⟩ := hg hu; exact h.not_lt hu

/-- Image equivalence for `IsEfficient` at `g vStar` when `vStar ∈ T`. -/
theorem isEfficient_image_iff {V : Type*} {g : V → U} {T : Set V} {J : U → ι → α} {vStar : V}
    (hv : vStar ∈ T) :
    IsEfficient (g '' T) J (g vStar) ↔ IsEfficient T (J ∘ g) vStar := by
  refine ⟨fun h ↦ ⟨hv, fun v hvT ↦ h.not_lt ⟨v, hvT, rfl⟩⟩, fun h ↦ ⟨⟨vStar, hv, rfl⟩, ?_⟩⟩
  rintro _ ⟨v, hvT, rfl⟩; exact h.not_lt hvT

/-- Invariance of `IsEfficient` under a criterion index bijection `e : κ ≃ ι`. -/
theorem isEfficient_comp_right_equiv {κ : Type*} (e : κ ≃ ι) {S : Set U} {J : U → ι → α}
    {uStar : U} : IsEfficient S (fun u ↦ J u ∘ e) uStar ↔ IsEfficient S J uStar := by
  simp only [isEfficient_iff_forall_lt]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h hle i ↦ by simpa using h (fun k ↦ hle (e k)) (e.symm i),
     fun h hle k ↦ h (fun i ↦ by simpa using hle (e.symm i)) (e k)⟩

/-- Invariance of `IsEfficient` under post-composition by an order embedding `φ : α ↪o β`. -/
theorem isEfficient_comp_orderEmbedding_iff {β : Type*} [Preorder β] (φ : α ↪o β)
    {S : Set U} {J : U → ι → α} {uStar : U} :
    IsEfficient S (fun u i ↦ φ (J u i)) uStar ↔ IsEfficient S J uStar := by
  simp only [isEfficient_iff_forall_lt, φ.le_iff_le, φ.lt_iff_lt]

/-- Invariance of `IsWeaklyEfficient` under post-composition by an order embedding `φ : α ↪o β`. -/
theorem isWeaklyEfficient_comp_orderEmbedding_iff {β : Type*} [Preorder β] (φ : α ↪o β)
    {S : Set U} {J : U → ι → α} {uStar : U} :
    IsWeaklyEfficient S (fun u i ↦ φ (J u i)) uStar ↔ IsWeaklyEfficient S J uStar := by
  simp only [isWeaklyEfficient_iff, stronglyDominates_iff, φ.lt_iff_lt]

/-- Coincidence of `IsEfficient` and `IsWeaklyEfficient` on `[Subsingleton ι] [Nonempty ι]`. -/
theorem isEfficient_iff_isWeaklyEfficient_of_subsingleton [Subsingleton ι] [Nonempty ι]
    {S : Set U} {J : U → ι → α} {uStar : U} :
    IsEfficient S J uStar ↔ IsWeaklyEfficient S J uStar := by
  refine ⟨fun h ↦ h.isWeaklyEfficient, fun h ↦ ⟨h.mem, fun u hu hlt ↦ ?_⟩⟩
  obtain ⟨_, i₀, hi₀⟩ := Pi.lt_def.mp hlt
  exact h.not_stronglyDominates hu fun i ↦ Subsingleton.elim i i₀ ▸ hi₀

/-- On `[Subsingleton ι]` with `i₀ : ι`, any feasible minimizer of `J · i₀` is Pareto efficient. -/
theorem isEfficient_of_isMinOn_coord_of_subsingleton [Subsingleton ι] {S : Set U}
    {J : U → ι → α} {uStar : U} (i₀ : ι) (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun u ↦ J u i₀) S uStar) : IsEfficient S J uStar := by
  have : Nonempty ι := ⟨i₀⟩
  exact isEfficient_iff_isWeaklyEfficient_of_subsingleton.mpr
    (isWeaklyEfficient_of_isMinOn_coord i₀ huStar hmin)

end Preorder

section PartialOrder

variable {U ι α : Type*} [PartialOrder α]

/-- Over `[PartialOrder α]`, Pareto efficiency means `uStar ∈ S` and `J u ≤ J uStar → J u = J uStar`
for all `u ∈ S`. -/
theorem isEfficient_iff_eq_of_le {S : Set U} {J : U → ι → α} {uStar : U} :
    IsEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, J u ≤ J uStar → J u = J uStar := by
  simp only [isEfficient_iff, lt_iff_le_and_ne, not_and, not_ne_iff]

end PartialOrder

section LinearOrder

variable {U ι α : Type*} [LinearOrder α]

/-- Over `[LinearOrder α]`, weak efficiency means `uStar ∈ S` and for every `u ∈ S`, some
criterion satisfies `J uStar i ≤ J u i`. -/
theorem isWeaklyEfficient_iff_exists_le {S : Set U} {J : U → ι → α} {uStar : U} :
    IsWeaklyEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, ∃ i, J uStar i ≤ J u i := by
  simp only [isWeaklyEfficient_iff_exists_not_lt, not_lt]

/-- Single-objective collapse of `IsEfficient` over `[LinearOrder α] [Subsingleton ι]`. -/
theorem isEfficient_iff_mem_and_isMinOn_of_subsingleton [Subsingleton ι] (i₀ : ι)
    {S : Set U} {J : U → ι → α} {uStar : U} :
    IsEfficient S J uStar ↔ uStar ∈ S ∧ IsMinOn (fun u ↦ J u i₀) S uStar := by
  have : Nonempty ι := ⟨i₀⟩
  rw [isEfficient_iff_isWeaklyEfficient_of_subsingleton, isWeaklyEfficient_iff_exists_le]
  simp only [isMinOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨?_, fun h ↦ ⟨i₀, h⟩⟩
  rintro ⟨i, hi⟩; exact Subsingleton.elim i i₀ ▸ hi

/-- Single-objective collapse of `IsWeaklyEfficient` over `[LinearOrder α] [Subsingleton ι]`. -/
theorem isWeaklyEfficient_iff_mem_and_isMinOn_of_subsingleton [Subsingleton ι] (i₀ : ι)
    {S : Set U} {J : U → ι → α} {uStar : U} :
    IsWeaklyEfficient S J uStar ↔ uStar ∈ S ∧ IsMinOn (fun u ↦ J u i₀) S uStar := by
  have : Nonempty ι := ⟨i₀⟩
  rw [← isEfficient_iff_isWeaklyEfficient_of_subsingleton]
  exact isEfficient_iff_mem_and_isMinOn_of_subsingleton i₀

/-- Over `[LinearOrder α] [Unique ι]`, `IsEfficient` reduces to `uStar ∈ S` and scalar
minimization of `J · default`. -/
theorem isEfficient_iff_mem_and_isMinOn_unique [Unique ι] {S : Set U} {J : U → ι → α}
    {uStar : U} : IsEfficient S J uStar ↔ uStar ∈ S ∧ IsMinOn (fun u ↦ J u default) S uStar :=
  isEfficient_iff_mem_and_isMinOn_of_subsingleton default

/-- Over `[LinearOrder α] [Unique ι]`, `IsWeaklyEfficient` reduces to `uStar ∈ S` and scalar
minimization of `J · default`. -/
theorem isWeaklyEfficient_iff_mem_and_isMinOn_unique [Unique ι] {S : Set U} {J : U → ι → α}
    {uStar : U} :
    IsWeaklyEfficient S J uStar ↔ uStar ∈ S ∧ IsMinOn (fun u ↦ J u default) S uStar :=
  isWeaklyEfficient_iff_mem_and_isMinOn_of_subsingleton default

end LinearOrder

end ParetoDominance

/-! ### Weighted-sum and normalized weighted-sum scalarization -/

section WeightedScalarization

variable {U ι : Type*} [Fintype ι]

/-- Weighted-sum scalarization `∑ i, w i * J u i` over `ℝ`. -/
def weightedObj (w : ι → ℝ) (J : U → ι → ℝ) (u : U) : ℝ := ∑ i, w i * J u i

/-- Definitional equality for `Multiobjective.weightedObj`. -/
theorem weightedObj_def (w : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    weightedObj w J u = ∑ i, w i * J u i := rfl

/-- Evaluation lemma for `weightedObj`. -/
@[simp, grind =]
theorem weightedObj_apply (w : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    weightedObj w J u = ∑ i, w i * J u i := rfl

/-- Zero weights vanish under `weightedObj`. -/
theorem weightedObj_zero_left (J : U → ι → ℝ) (u : U) :
    weightedObj (0 : ι → ℝ) J u = 0 := by
  simp only [weightedObj_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Zero objectives vanish under `weightedObj`. -/
theorem weightedObj_zero_right (w : ι → ℝ) (u : U) :
    weightedObj w (0 : U → ι → ℝ) u = 0 := by
  simp only [weightedObj_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Additivity of `weightedObj` in the weights. -/
theorem weightedObj_add_left (w₁ w₂ : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    weightedObj (w₁ + w₂) J u = weightedObj w₁ J u + weightedObj w₂ J u := by
  simp only [weightedObj_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `weightedObj` in the objective map. -/
theorem weightedObj_add_right (w : ι → ℝ) (J₁ J₂ : U → ι → ℝ) (u : U) :
    weightedObj w (J₁ + J₂) u = weightedObj w J₁ u + weightedObj w J₂ u := by
  simp only [weightedObj_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `weightedObj` in the weights. -/
theorem weightedObj_sub_left (w₁ w₂ : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    weightedObj (w₁ - w₂) J u = weightedObj w₁ J u - weightedObj w₂ J u := by
  simp only [weightedObj_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Subtraction linearity of `weightedObj` in the objective map. -/
theorem weightedObj_sub_right (w : ι → ℝ) (J₁ J₂ : U → ι → ℝ) (u : U) :
    weightedObj w (J₁ - J₂) u = weightedObj w J₁ u - weightedObj w J₂ u := by
  simp only [weightedObj_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar homogeneity of `weightedObj`. -/
theorem weightedObj_smul_left (c : ℝ) (w : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    weightedObj (fun i ↦ c * w i) J u = c * weightedObj w J u := by
  simp only [weightedObj_apply, mul_assoc, Finset.mul_sum]

/-- Right scalar homogeneity of `weightedObj`. -/
theorem weightedObj_smul_right (w : ι → ℝ) (c : ℝ) (J : U → ι → ℝ) (u : U) :
    weightedObj w (fun x i ↦ c * J x i) u = c * weightedObj w J u := by
  simp only [weightedObj_apply, mul_left_comm, Finset.mul_sum]

/-- Two-criterion expansion of `weightedObj` on `Fin 2`. -/
theorem weightedObj_fin_two (w : Fin 2 → ℝ) (J : U → Fin 2 → ℝ) (u : U) :
    weightedObj w J u = w 0 * J u 0 + w 1 * J u 1 := by
  simp only [weightedObj_apply, Fin.sum_univ_two]

/-- Positive scalar invariance (`0 < c`) of `IsMinOn (weightedObj w J)`. -/
theorem isMinOn_weightedObj_smul_iff {S : Set U} {w : ι → ℝ} {J : U → ι → ℝ} {uStar : U}
    {c : ℝ} (hc : 0 < c) :
    IsMinOn (weightedObj (fun i ↦ c * w i) J) S uStar ↔ IsMinOn (weightedObj w J) S uStar := by
  simp only [isMinOn_iff, weightedObj_smul_left, mul_le_mul_iff_right₀ hc]

/-- Normalized weighted-sum scalarization `∑ i, w i * (J u i / n i)` over `ℝ`. -/
noncomputable def normalizedWeightedObj (w n : ι → ℝ) (J : U → ι → ℝ) (u : U) : ℝ :=
  ∑ i, w i * (J u i / n i)

/-- Definitional equality for `Multiobjective.normalizedWeightedObj`. -/
theorem normalizedWeightedObj_def (w n : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    normalizedWeightedObj w n J u = ∑ i, w i * (J u i / n i) := rfl

/-- Evaluation lemma for `normalizedWeightedObj`. -/
@[simp, grind =]
theorem normalizedWeightedObj_apply (w n : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    normalizedWeightedObj w n J u = ∑ i, w i * (J u i / n i) := rfl

/-- Bridge expressing `normalizedWeightedObj w n J u` as `weightedObj (fun i ↦ w i / n i) J u`. -/
theorem normalizedWeightedObj_eq_weightedObj (w n : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    normalizedWeightedObj w n J u = weightedObj (fun i ↦ w i / n i) J u := by
  simp only [normalizedWeightedObj_apply, weightedObj_apply, mul_div_assoc', div_mul_eq_mul_div]

/-- Two-criterion expansion of `normalizedWeightedObj` on `Fin 2`. -/
theorem normalizedWeightedObj_fin_two (w n : Fin 2 → ℝ) (J : U → Fin 2 → ℝ) (u : U) :
    normalizedWeightedObj w n J u = w 0 * (J u 0 / n 0) + w 1 * (J u 1 / n 1) := by
  simp only [normalizedWeightedObj_apply, Fin.sum_univ_two]

/-- Left scalar homogeneity of `normalizedWeightedObj`. -/
theorem normalizedWeightedObj_smul_left (c : ℝ) (w n : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    normalizedWeightedObj (fun i ↦ c * w i) n J u = c * normalizedWeightedObj w n J u := by
  simp only [normalizedWeightedObj_eq_weightedObj, mul_div_assoc, weightedObj_smul_left]

/-- Positive weight-scaling invariance (`0 < c`) of `IsMinOn (normalizedWeightedObj w n J)`. -/
theorem isMinOn_normalizedWeightedObj_smul_left_iff {S : Set U} {w n : ι → ℝ} {J : U → ι → ℝ}
    {uStar : U} {c : ℝ} (hc : 0 < c) :
    IsMinOn (normalizedWeightedObj (fun i ↦ c * w i) n J) S uStar ↔
      IsMinOn (normalizedWeightedObj w n J) S uStar := by
  simp only [isMinOn_iff, normalizedWeightedObj_smul_left, mul_le_mul_iff_right₀ hc]

/-- Scaling all normalization constants by `c : ℝ` multiplies `normalizedWeightedObj` by `c⁻¹`. -/
theorem normalizedWeightedObj_smul_norm (c : ℝ) (w n : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    normalizedWeightedObj w (fun i ↦ c * n i) J u = c⁻¹ * normalizedWeightedObj w n J u := by
  simp only [normalizedWeightedObj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [div_eq_mul_inv, mul_inv]; ac_rfl

/-- Positive normalizer-scaling invariance (`0 < c`) of `IsMinOn (normalizedWeightedObj w n J)`. -/
theorem isMinOn_normalizedWeightedObj_smul_norm_iff {S : Set U} {w n : ι → ℝ} {J : U → ι → ℝ}
    {uStar : U} {c : ℝ} (hc : 0 < c) :
    IsMinOn (normalizedWeightedObj w (fun i ↦ c * n i) J) S uStar ↔
      IsMinOn (normalizedWeightedObj w n J) S uStar := by
  simp only [isMinOn_iff, normalizedWeightedObj_smul_norm, mul_le_mul_iff_right₀ (inv_pos.mpr hc)]

/-- Joint nonzero coordinatewise rescaling (`c i ≠ 0`) preserves `normalizedWeightedObj`. -/
theorem normalizedWeightedObj_rescale {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (w n : ι → ℝ)
    (J : U → ι → ℝ) (u : U) :
    normalizedWeightedObj w (fun i ↦ c i * n i) (fun x i ↦ c i * J x i) u =
      normalizedWeightedObj w n J u := by
  simp only [normalizedWeightedObj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_mul_left _ _ (hc i)]

/-- Minimizers of `normalizedWeightedObj` are invariant under nonzero rescaling `c i ≠ 0`. -/
theorem isMinOn_normalizedWeightedObj_rescale_iff {S : Set U} {c w n : ι → ℝ}
    (hc : ∀ i, c i ≠ 0) {J : U → ι → ℝ} {uStar : U} :
    IsMinOn (normalizedWeightedObj w (fun i ↦ c i * n i) (fun x i ↦ c i * J x i)) S uStar ↔
      IsMinOn (normalizedWeightedObj w n J) S uStar := by
  simp only [isMinOn_iff, normalizedWeightedObj_rescale hc]

/-- Monotonicity of `weightedObj` under `J u ≤ J v` when `∀ i, 0 ≤ w i`. -/
theorem weightedObj_mono {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {J : U → ι → ℝ} {u v : U}
    (huv : J u ≤ J v) : weightedObj w J u ≤ weightedObj w J v :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (huv i) (hw i)

/-- Strict monotonicity of `weightedObj` under `J u < J v` when `∀ i, 0 < w i`. -/
theorem weightedObj_strictMono_of_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) {J : U → ι → ℝ} {u v : U}
    (huv : J u < J v) : weightedObj w J u < weightedObj w J v := by
  obtain ⟨hle, i₀, hlt⟩ := Pi.lt_def.mp huv
  exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hlt (hw i₀)⟩

/-- Strict monotonicity of `weightedObj` under `StronglyDominates` when `w ≥ 0` and
`∃ i₀, 0 < w i₀`. -/
theorem weightedObj_lt_of_stronglyDominates {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) {J : U → ι → ℝ} {u v : U} (huv : StronglyDominates (J u) (J v)) :
    weightedObj w J u < weightedObj w J v := by
  obtain ⟨i₀, hi₀⟩ := hw_pos
  exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (huv i).le (hw i))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (huv i₀) hi₀⟩

/-- Feasible minimizers of `weightedObj w J` for strictly positive weights (`∀ i, 0 < w i`) are
Pareto efficient. -/
theorem isEfficient_of_isMinOn_weightedObj {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {uStar : U}
    (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hmin : IsMinOn (weightedObj w J) S uStar) :
    IsEfficient S J uStar :=
  ⟨huStar, fun _ hu hlt ↦ not_lt_of_ge (hmin hu) (weightedObj_strictMono_of_pos hw hlt)⟩

/-- Feasible minimizers of `weightedObj w J` for nonnegative weights with `∃ i₀, 0 < w i₀` are
weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_isMinOn_weightedObj {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i) (hw_pos : ∃ i₀, 0 < w i₀)
    (hmin : IsMinOn (weightedObj w J) S uStar) : IsWeaklyEfficient S J uStar :=
  ⟨huStar, fun _ hu hdom ↦
    not_lt_of_ge (hmin hu) (weightedObj_lt_of_stronglyDominates hw hw_pos hdom)⟩

/-- Objective-unique minimizer Pareto efficiency under nonnegative weights (`∀ i, 0 ≤ w i`). -/
theorem isEfficient_of_isMinOn_weightedObj_of_obj_eq {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hmin : IsMinOn (weightedObj w J) S uStar)
    (huniq : ∀ u ∈ S, weightedObj w J u = weightedObj w J uStar → J u = J uStar) :
    IsEfficient S J uStar := by
  refine ⟨huStar, fun u hu hlt ↦ ?_⟩
  exact lt_irrefl (J uStar) (huniq u hu (le_antisymm (weightedObj_mono hw hlt.le) (hmin hu)) ▸ hlt)

/-- Unique-minimizer Pareto efficiency under nonnegative weights (`∀ i, 0 ≤ w i`). -/
theorem isEfficient_of_unique_isMinOn_weightedObj {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hmin : IsMinOn (weightedObj w J) S uStar)
    (huniq : ∀ u ∈ S, IsMinOn (weightedObj w J) S u → u = uStar) : IsEfficient S J uStar := by
  refine isEfficient_of_isMinOn_weightedObj_of_obj_eq huStar hw hmin fun u hu heq ↦ ?_
  rw [huniq u hu fun v hv ↦ heq ▸ hmin hv]

/-- Strict-minimizer Pareto efficiency under nonnegative weights (`∀ i, 0 ≤ w i`). -/
theorem isEfficient_of_strictMinOn_weightedObj {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hstrict : ∀ u ∈ S, u ≠ uStar → weightedObj w J uStar < weightedObj w J u) :
    IsEfficient S J uStar := by
  refine isEfficient_of_unique_isMinOn_weightedObj huStar hw (fun u hu ↦ ?_) fun u hu hmin ↦ ?_
  · by_cases heq : u = uStar
    · subst heq; exact le_rfl
    · exact (hstrict u hu heq).le
  · by_contra hne; exact not_lt_of_ge (hmin huStar) (hstrict u hu hne)

/-- Strict monotonicity of `normalizedWeightedObj` under `J u < J v` when `∀ i, 0 < w i` and
`∀ i, 0 < n i`. -/
theorem normalizedWeightedObj_strictMono_of_pos {w n : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hn : ∀ i, 0 < n i) {J : U → ι → ℝ} {u v : U} (huv : J u < J v) :
    normalizedWeightedObj w n J u < normalizedWeightedObj w n J v := by
  rw [normalizedWeightedObj_eq_weightedObj, normalizedWeightedObj_eq_weightedObj]
  exact weightedObj_strictMono_of_pos (fun i ↦ div_pos (hw i) (hn i)) huv

/-- Strict monotonicity of `normalizedWeightedObj` under `StronglyDominates` when `w ≥ 0`,
`∃ i₀, 0 < w i₀`, and `∀ i, 0 < n i`. -/
theorem normalizedWeightedObj_lt_of_stronglyDominates {w n : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) (hn : ∀ i, 0 < n i) {J : U → ι → ℝ} {u v : U}
    (huv : StronglyDominates (J u) (J v)) :
    normalizedWeightedObj w n J u < normalizedWeightedObj w n J v := by
  rw [normalizedWeightedObj_eq_weightedObj, normalizedWeightedObj_eq_weightedObj]
  obtain ⟨i₀, hi₀⟩ := hw_pos
  exact weightedObj_lt_of_stronglyDominates (fun i ↦ div_nonneg (hw i) (hn i).le)
    ⟨i₀, div_pos hi₀ (hn i₀)⟩ huv

/-- Feasible minimizers of `normalizedWeightedObj w n J` with `∀ i, 0 < w i` and `∀ i, 0 < n i`
are Pareto efficient. -/
theorem isEfficient_of_isMinOn_normalizedWeightedObj {S : Set U} {J : U → ι → ℝ} {w n : ι → ℝ}
    {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hn : ∀ i, 0 < n i)
    (hmin : IsMinOn (normalizedWeightedObj w n J) S uStar) : IsEfficient S J uStar := by
  simp only [isMinOn_iff, normalizedWeightedObj_eq_weightedObj] at hmin
  exact isEfficient_of_isMinOn_weightedObj huStar (fun i ↦ div_pos (hw i) (hn i)) hmin

/-- Feasible minimizers of `normalizedWeightedObj w n J` with `∀ i, 0 ≤ w i`, `∃ i₀, 0 < w i₀`,
and `∀ i, 0 < n i` are weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_isMinOn_normalizedWeightedObj {S : Set U} {J : U → ι → ℝ}
    {w n : ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) (hn : ∀ i, 0 < n i)
    (hmin : IsMinOn (normalizedWeightedObj w n J) S uStar) : IsWeaklyEfficient S J uStar := by
  simp only [isMinOn_iff, normalizedWeightedObj_eq_weightedObj] at hmin
  obtain ⟨i₀, hi₀⟩ := hw_pos
  exact isWeaklyEfficient_of_isMinOn_weightedObj huStar (fun i ↦ div_nonneg (hw i) (hn i).le)
    ⟨i₀, div_pos hi₀ (hn i₀)⟩ hmin

/-- Normalized objective-uniqueness Pareto efficiency under `∀ i, 0 ≤ w i` and `∀ i, 0 < n i`. -/
theorem isEfficient_of_isMinOn_normalizedWeightedObj_of_obj_eq {S : Set U} {J : U → ι → ℝ}
    {w n : ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, 0 < n i)
    (hmin : IsMinOn (normalizedWeightedObj w n J) S uStar)
    (huniq : ∀ u ∈ S,
      normalizedWeightedObj w n J u = normalizedWeightedObj w n J uStar → J u = J uStar) :
    IsEfficient S J uStar := by
  simp only [isMinOn_iff, normalizedWeightedObj_eq_weightedObj] at hmin huniq
  exact isEfficient_of_isMinOn_weightedObj_of_obj_eq huStar
    (fun i ↦ div_nonneg (hw i) (hn i).le) hmin huniq

/-- Normalized unique-minimizer Pareto efficiency under `∀ i, 0 ≤ w i` and `∀ i, 0 < n i`. -/
theorem isEfficient_of_unique_isMinOn_normalizedWeightedObj {S : Set U} {J : U → ι → ℝ}
    {w n : ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, 0 < n i)
    (hmin : IsMinOn (normalizedWeightedObj w n J) S uStar)
    (huniq : ∀ u ∈ S, IsMinOn (normalizedWeightedObj w n J) S u → u = uStar) :
    IsEfficient S J uStar := by
  simp only [isMinOn_iff, normalizedWeightedObj_eq_weightedObj] at hmin huniq
  exact isEfficient_of_unique_isMinOn_weightedObj huStar
    (fun i ↦ div_nonneg (hw i) (hn i).le) hmin huniq

/-- Normalized strict-minimizer Pareto efficiency under `∀ i, 0 ≤ w i` and `∀ i, 0 < n i`. -/
theorem isEfficient_of_strictMinOn_normalizedWeightedObj {S : Set U} {J : U → ι → ℝ}
    {w n : ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, 0 < n i)
    (hstrict : ∀ u ∈ S, u ≠ uStar →
      normalizedWeightedObj w n J uStar < normalizedWeightedObj w n J u) :
    IsEfficient S J uStar := by
  simp only [normalizedWeightedObj_eq_weightedObj] at hstrict
  exact isEfficient_of_strictMinOn_weightedObj huStar
    (fun i ↦ div_nonneg (hw i) (hn i).le) hstrict

end WeightedScalarization

/-! ### Coordinatewise minimization and comonotone alignment -/

section ComonotoneAlignment

/-- `J` is comonotone on `S` relative to `i₀ : ι` if `J u₁ i₀ ≤ J u₂ i₀ → J u₁ i ≤ J u₂ i` for
all `u₁, u₂ ∈ S` and every `i : ι`. -/
def IsComonotoneOn {U ι α : Type*} [Preorder α] (S : Set U) (J : U → ι → α) (i₀ : ι) : Prop :=
  ∀ u₁ ∈ S, ∀ u₂ ∈ S, J u₁ i₀ ≤ J u₂ i₀ → ∀ i, J u₁ i ≤ J u₂ i

/-- Definitional equality for `Multiobjective.IsComonotoneOn`. -/
theorem isComonotoneOn_def {U ι α : Type*} [Preorder α] (S : Set U) (J : U → ι → α) (i₀ : ι) :
    IsComonotoneOn S J i₀ = (∀ u₁ ∈ S, ∀ u₂ ∈ S, J u₁ i₀ ≤ J u₂ i₀ → ∀ i, J u₁ i ≤ J u₂ i) :=
  rfl

/-- Logical characterization of `IsComonotoneOn`. -/
@[simp, grind =]
theorem isComonotoneOn_iff {U ι α : Type*} [Preorder α] {S : Set U} {J : U → ι → α} {i₀ : ι} :
    IsComonotoneOn S J i₀ ↔ ∀ u₁ ∈ S, ∀ u₂ ∈ S, J u₁ i₀ ≤ J u₂ i₀ → ∀ i, J u₁ i ≤ J u₂ i :=
  Iff.rfl

/-- Restriction of `IsComonotoneOn` to a subset `S ⊆ T`. -/
theorem IsComonotoneOn.of_subset {U ι α : Type*} [Preorder α] {S T : Set U} {J : U → ι → α}
    {i₀ : ι} (hT : IsComonotoneOn T J i₀) (hST : S ⊆ T) : IsComonotoneOn S J i₀ :=
  fun _ hu₁ _ hu₂ hle i ↦ hT _ (hST hu₁) _ (hST hu₂) hle i

/-- Over `[PartialOrder α]`, comonotonicity relative to `i₀` forces `J u₁ = J u₂` whenever
`J u₁ i₀ = J u₂ i₀` on `S`. -/
theorem IsComonotoneOn.eq_of_apply_eq {U ι α : Type*} [PartialOrder α] {S : Set U}
    {J : U → ι → α} {i₀ : ι} (hcomo : IsComonotoneOn S J i₀) {u₁ u₂ : U} (hu₁ : u₁ ∈ S)
    (hu₂ : u₂ ∈ S) (heq : J u₁ i₀ = J u₂ i₀) : J u₁ = J u₂ :=
  funext fun i ↦ le_antisymm (hcomo u₁ hu₁ u₂ hu₂ heq.le i) (hcomo u₂ hu₂ u₁ hu₁ heq.symm.le i)

/-- Monotone functions of `J · i₀` on `S` form a comonotone objective family relative to `i₀`. -/
theorem isComonotoneOn_of_monotone_comp {U ι α : Type*} [Preorder α] {S : Set U}
    {J : U → ι → α} {i₀ : ι} (φ : ι → α → α) (hmono : ∀ i, Monotone (φ i))
    (hJ : ∀ u ∈ S, ∀ i, J u i = φ i (J u i₀)) : IsComonotoneOn S J i₀ := fun u₁ hu₁ u₂ hu₂ hle i ↦
  by rw [hJ u₁ hu₁ i, hJ u₂ hu₂ i]; exact hmono i hle

/-- Affine functions with nonnegative slopes relative to `J · i₀` on `S` are comonotone. -/
theorem isComonotoneOn_of_nonneg_affine {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {i₀ : ι}
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hJ : ∀ u ∈ S, ∀ i, J u i = a i * J u i₀ + b i) :
    IsComonotoneOn S J i₀ :=
  isComonotoneOn_of_monotone_comp (fun i t ↦ a i * t + b i)
    (fun i _ _ h ↦ add_le_add (mul_le_mul_of_nonneg_left h (ha i)) le_rfl) hJ

/-- Simultaneous coordinatewise minimization at `uStar ∈ S` guarantees Pareto efficiency. -/
theorem isEfficient_of_forall_isMinOn {U ι α : Type*} [Preorder α] {S : Set U} {J : U → ι → α}
    {uStar : U} (huStar : uStar ∈ S) (hmin : ∀ i, IsMinOn (fun u ↦ J u i) S uStar) :
    IsEfficient S J uStar := by
  refine ⟨huStar, fun u hu hlt ↦ ?_⟩
  obtain ⟨_, i, hi⟩ := Pi.lt_def.mp hlt; exact not_lt_of_ge (hmin i hu) hi

/-- Simultaneous coordinatewise minimization implies minimization of `weightedObj w J` for all
nonnegative weights `w i ≥ 0`. -/
theorem isMinOn_weightedObj_of_forall_isMinOn {U ι : Type*} [Fintype ι] {S : Set U}
    {J : U → ι → ℝ} {uStar : U} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hmin : ∀ i, IsMinOn (fun u ↦ J u i) S uStar) : IsMinOn (weightedObj w J) S uStar :=
  fun _ hu ↦ weightedObj_mono hw fun i ↦ hmin i hu

/-- Simultaneous coordinatewise minimization implies minimization of `normalizedWeightedObj w n J`
for all `w i ≥ 0` and `n i > 0`. -/
theorem isMinOn_normalizedWeightedObj_of_forall_isMinOn {U ι : Type*} [Fintype ι] {S : Set U}
    {J : U → ι → ℝ} {uStar : U} {w n : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, 0 < n i)
    (hmin : ∀ i, IsMinOn (fun u ↦ J u i) S uStar) :
    IsMinOn (normalizedWeightedObj w n J) S uStar := by
  simp only [isMinOn_iff, normalizedWeightedObj_eq_weightedObj]
  exact isMinOn_weightedObj_of_forall_isMinOn (fun i ↦ div_nonneg (hw i) (hn i).le) hmin

/-- Under `IsComonotoneOn S J i₀`, any feasible minimizer of `J · i₀` minimizes every coordinate. -/
theorem IsComonotoneOn.forall_isMinOn {U ι α : Type*} [Preorder α] {S : Set U} {J : U → ι → α}
    {i₀ : ι} {uStar : U} (hcomo : IsComonotoneOn S J i₀) (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun u ↦ J u i₀) S uStar) : ∀ i, IsMinOn (fun u ↦ J u i) S uStar :=
  fun i u hu ↦ hcomo uStar huStar u hu (hmin hu) i

/-- Under `IsComonotoneOn S J i₀`, any feasible minimizer of `J · i₀` minimizes `weightedObj w J`
for every `w ≥ 0`. -/
theorem IsComonotoneOn.isMinOn_weightedObj {U ι : Type*} [Fintype ι] {S : Set U} {J : U → ι → ℝ}
    {i₀ : ι} {uStar : U} (hcomo : IsComonotoneOn S J i₀) (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun u ↦ J u i₀) S uStar) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsMinOn (weightedObj w J) S uStar :=
  isMinOn_weightedObj_of_forall_isMinOn hw (hcomo.forall_isMinOn huStar hmin)

/-- Under `IsComonotoneOn S J i₀`, any feasible minimizer of `J · i₀` minimizes
`normalizedWeightedObj w n J` for all `w ≥ 0` and `n > 0`. -/
theorem IsComonotoneOn.isMinOn_normalizedWeightedObj {U ι : Type*} [Fintype ι] {S : Set U}
    {J : U → ι → ℝ} {i₀ : ι} {uStar : U} (hcomo : IsComonotoneOn S J i₀) (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun u ↦ J u i₀) S uStar) {w n : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hn : ∀ i, 0 < n i) : IsMinOn (normalizedWeightedObj w n J) S uStar :=
  isMinOn_normalizedWeightedObj_of_forall_isMinOn hw hn (hcomo.forall_isMinOn huStar hmin)

/-- Under `IsComonotoneOn S J i₀`, any feasible minimizer of `J · i₀` is Pareto efficient. -/
theorem IsComonotoneOn.isEfficient {U ι α : Type*} [Preorder α] {S : Set U} {J : U → ι → α}
    {i₀ : ι} {uStar : U} (hcomo : IsComonotoneOn S J i₀) (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun u ↦ J u i₀) S uStar) : IsEfficient S J uStar :=
  isEfficient_of_forall_isMinOn huStar (hcomo.forall_isMinOn huStar hmin)

end ComonotoneAlignment

/-! ### Separating witnesses and sharpness counterexamples -/

section SeparationWitnesses

/-- Positive witness for `StronglyDominates` on `Fin 2 → ℝ`: `(1, 1) ≺_str (2, 2)`. -/
theorem stronglyDominates_fin_two_witness :
    StronglyDominates (![1, 1] : Fin 2 → ℝ) ![2, 2] := by
  rw [stronglyDominates_fin_two]; norm_num

/-- Negative witness for `StronglyDominates` on `Fin 2 → ℝ`: `¬ ((1, 2) ≺_str (1, 3))`. -/
theorem not_stronglyDominates_fin_two_witness :
    ¬ StronglyDominates (![1, 2] : Fin 2 → ℝ) ![1, 3] := by
  rw [stronglyDominates_fin_two]; norm_num

/-- On `{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}`, `(1, 1)` is Pareto efficient. -/
theorem isEfficient_boxGeOne_witness :
    IsEfficient {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} id ![1, 1] := by
  refine isEfficient_of_forall_isMinOn ⟨by norm_num, by norm_num⟩ fun i v hv ↦ ?_
  fin_cases i <;> [exact hv.1; exact hv.2]

/-- On `{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}`, `(1, 2)` minimizes `weightedObj ![1, 0] id`. -/
theorem isMinOn_weightedObj_boxGeOne_witness :
    IsMinOn (weightedObj (![1, 0] : Fin 2 → ℝ) id) {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}
      ![1, 2] := by
  intro v hv
  simp only [weightedObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    zero_mul, add_zero]
  exact hv.1

/-- On `{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}`, `(1, 2)` is weakly Pareto efficient. -/
theorem isWeaklyEfficient_boxGeOne_witness :
    IsWeaklyEfficient {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} id ![1, 2] :=
  isWeaklyEfficient_of_isMinOn_weightedObj ⟨by norm_num, by norm_num⟩
    (fun i ↦ by fin_cases i <;> norm_num) ⟨0, by norm_num⟩ isMinOn_weightedObj_boxGeOne_witness

/-- On `{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}`, `(1, 2)` is not Pareto efficient. -/
theorem not_isEfficient_boxGeOne_witness :
    ¬ IsEfficient {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} id ![1, 2] := by
  intro h
  refine h.not_lt (u := ![1, 1]) ⟨by norm_num, by norm_num⟩ (Pi.lt_def.mpr ⟨fun i ↦ ?_, 1, ?_⟩)
  · fin_cases i <;> norm_num
  · norm_num

/-- On `{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}`, `(2, 2)` fails weak Pareto efficiency. -/
theorem not_isWeaklyEfficient_boxGeOne_witness :
    ¬ IsWeaklyEfficient {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} id ![2, 2] :=
  fun h ↦ h.not_stronglyDominates (u := ![1, 1]) ⟨by norm_num, by norm_num⟩
    stronglyDominates_fin_two_witness

/-- On `{(1, 5), (5, 1), (4, 4)} ⊆ Fin 2 → ℝ`, `(4, 4)` is Pareto efficient. -/
theorem isEfficient_nonscalarizable_fin_two :
    IsEfficient ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id ![4, 4] := by
  refine ⟨by simp, ?_⟩
  rintro v (rfl | rfl | rfl) hlt
  · have h1 := (Pi.lt_def.mp hlt).1 1; norm_num at h1
  · have h0 := (Pi.lt_def.mp hlt).1 0; norm_num at h0
  · exact lt_irrefl _ hlt

/-- On `{(1, 5), (5, 1), (4, 4)}`, `(4, 4)` minimizes no nonnegative nonzero weighted sum. -/
theorem not_isMinOn_weightedObj_nonscalarizable_fin_two {w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) :
    ¬ IsMinOn (weightedObj w id) ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) ![4, 4] := by
  intro hmin
  have h15 : weightedObj w id ![4, 4] ≤ weightedObj w id ![1, 5] := hmin (by simp)
  have h51 : weightedObj w id ![4, 4] ≤ weightedObj w id ![5, 1] := hmin (by simp)
  simp only [weightedObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h15 h51
  have hw0 : 0 ≤ w 0 := hw 0
  have hw1 : 0 ≤ w 1 := hw 1
  obtain ⟨i₀, hi₀⟩ := hw_pos
  fin_cases i₀ <;> dsimp at hi₀ <;> linarith

/-- On `{(1, 5), (5, 1), (4, 4)}`, `(4, 4)` minimizes no normalized weighted sum (`w ≥ 0`,
`∃ i₀, 0 < w i₀`, `n > 0`). -/
theorem not_isMinOn_normalizedWeightedObj_nonscalarizable_fin_two {w n : Fin 2 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_pos : ∃ i₀, 0 < w i₀) (hn : ∀ i, 0 < n i) :
    ¬ IsMinOn (normalizedWeightedObj w n id)
      ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) ![4, 4] := by
  simp only [isMinOn_iff, normalizedWeightedObj_eq_weightedObj]
  obtain ⟨i₀, hi₀⟩ := hw_pos
  exact not_isMinOn_weightedObj_nonscalarizable_fin_two (fun i ↦ div_nonneg (hw i) (hn i).le)
    ⟨i₀, div_pos hi₀ (hn i₀)⟩

/-- Nontrivial positive witness for `StronglyDominates`. -/
theorem exists_nontrivial_stronglyDominates :
    ∃ (ι : Type) (_ : Nontrivial ι) (y z : ι → ℝ), StronglyDominates y z :=
  ⟨Fin 2, inferInstance, ![1, 1], ![2, 2], stronglyDominates_fin_two_witness⟩

/-- Nontrivial negative witness for `StronglyDominates`. -/
theorem exists_nontrivial_not_stronglyDominates :
    ∃ (ι : Type) (_ : Nontrivial ι) (y z : ι → ℝ), ¬ StronglyDominates y z :=
  ⟨Fin 2, inferInstance, ![1, 2], ![1, 3], not_stronglyDominates_fin_two_witness⟩

/-- Nontrivial positive witness for `IsEfficient`. -/
theorem exists_nontrivial_isEfficient :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ)
      (uStar : U), IsEfficient S J uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, id, ![1, 1], isEfficient_boxGeOne_witness⟩

/-- Nontrivial negative witness for `IsEfficient` on a feasible point. -/
theorem exists_nontrivial_not_isEfficient :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ)
      (uStar : U), uStar ∈ S ∧ ¬ IsEfficient S J uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, id, ![1, 2], ⟨by norm_num, by norm_num⟩,
    not_isEfficient_boxGeOne_witness⟩

/-- Nontrivial positive witness for `IsWeaklyEfficient`. -/
theorem exists_nontrivial_isWeaklyEfficient :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ)
      (uStar : U), IsWeaklyEfficient S J uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, id, ![1, 2], isWeaklyEfficient_boxGeOne_witness⟩

/-- Nontrivial negative witness for `IsWeaklyEfficient` on a feasible point. -/
theorem exists_nontrivial_not_isWeaklyEfficient :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ)
      (uStar : U), uStar ∈ S ∧ ¬ IsWeaklyEfficient S J uStar :=
  ⟨Fin 2 → ℝ, Fin 2, inferInstance, inferInstance,
    {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, id, ![2, 2], ⟨by norm_num, by norm_num⟩,
    not_isWeaklyEfficient_boxGeOne_witness⟩

/-- Strict separation witness showing `IsWeaklyEfficient` does not imply `IsEfficient`. -/
theorem exists_isWeaklyEfficient_not_isEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      IsWeaklyEfficient S J uStar ∧ ¬ IsEfficient S J uStar :=
  ⟨{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, id, ![1, 2],
    isWeaklyEfficient_boxGeOne_witness, not_isEfficient_boxGeOne_witness⟩

/-- Existence of a Pareto-efficient point minimizing no nonnegative nonzero weighted sum. -/
theorem exists_isEfficient_not_isMinOn_weightedObj :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      IsEfficient S J uStar ∧
        ∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) → (∃ i₀, 0 < w i₀) → ¬ IsMinOn (weightedObj w J) S uStar :=
  ⟨{![1, 5], ![5, 1], ![4, 4]}, id, ![4, 4], isEfficient_nonscalarizable_fin_two,
    fun _ hw hw_pos ↦ not_isMinOn_weightedObj_nonscalarizable_fin_two hw hw_pos⟩

/-- Nontrivial positive witness for `IsComonotoneOn` on `[1, ∞) ⊆ ℝ`. -/
theorem exists_nontrivial_isComonotoneOn :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ)
      (i₀ : ι) (u₁ u₂ : U),
      u₁ ∈ S ∧ u₂ ∈ S ∧ u₁ ≠ u₂ ∧ J u₁ i₀ ≤ J u₂ i₀ ∧ IsComonotoneOn S J i₀ := by
  refine ⟨ℝ, Fin 2, inferInstance, inferInstance, Set.Ici 1, fun u ↦ ![u, 2 * u + 1], 0,
    1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  refine isComonotoneOn_of_nonneg_affine (a := ![1, 2]) (b := ![0, 1])
    (fun i ↦ by fin_cases i <;> norm_num) fun u _ i ↦ ?_
  fin_cases i <;> simp

/-- Nontrivial negative witness for `IsComonotoneOn` on `[1, ∞) ⊆ ℝ`. -/
theorem exists_nontrivial_not_isComonotoneOn :
    ∃ (U ι : Type) (_ : Nontrivial U) (_ : Nontrivial ι) (S : Set U) (J : U → ι → ℝ) (i₀ : ι),
      ¬ IsComonotoneOn S J i₀ := by
  refine ⟨ℝ, Fin 2, inferInstance, inferInstance, Set.Ici 1, fun u ↦ ![u, 5 - u], 0, fun h ↦ ?_⟩
  have h12 := h 1 (by norm_num) 2 (by norm_num) (by norm_num) 1
  norm_num at h12

/-- Sharpness counterexample for `[Nonempty ι]` in `IsEfficient.isWeaklyEfficient`: on
`ι = Empty`, `uStar = 1` is Pareto efficient yet not weakly efficient (`StronglyDominates` holds
vacuously). -/
theorem exists_isEfficient_not_isWeaklyEfficient_empty :
    ∃ (S : Set ℝ) (J : ℝ → Empty → ℝ) (uStar : ℝ),
      IsEfficient S J uStar ∧ ¬ IsWeaklyEfficient S J uStar := by
  refine ⟨Set.univ, fun _ ↦ Empty.elim, 1, ⟨trivial, fun u _ hlt ↦ ?_⟩, fun hweak ↦ ?_⟩
  · obtain ⟨_, i, _⟩ := Pi.lt_def.mp hlt; exact i.elim
  · exact hweak.not_stronglyDominates (u := 1) trivial fun i ↦ i.elim

end SeparationWitnesses

end Multiobjective
