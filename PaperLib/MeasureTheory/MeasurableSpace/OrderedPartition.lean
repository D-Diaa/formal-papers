module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Ordered Measurable Partitions of Measurable Spaces

An **ordered measurable partition** `MeasureTheory.OrderedPartition Ω ι` partitions a measurable
space `Ω` into an `ι`-indexed family of pairwise disjoint measurable sets covering `Set.univ`.
Unlike `Finpartition`, individual parts are permitted to be empty, making the carrier suitable for
ordered partitions of `[0, 1]` with zero-measure parts, discrete fibre partitions, pullbacks,
products, and finite-sum / countable-series disintegration of Lebesgue integrals.

## Main declarations

- `MeasureTheory.OrderedPartition`: structure for an `ι`-indexed measurable partition of `Ω`, with
  `MeasureTheory.OrderedPartition.ext`, `MeasureTheory.OrderedPartition.disjoint`,
  `MeasureTheory.OrderedPartition.exists_mem`, `MeasureTheory.OrderedPartition.eq_of_mem`,
  `MeasureTheory.OrderedPartition.mem_iff_unique`, and
  `MeasureTheory.OrderedPartition.nonempty_of_nonempty`.
- `MeasureTheory.OrderedPartition.partOf`, `MeasureTheory.OrderedPartition.mem_parts_partOf`,
  `MeasureTheory.OrderedPartition.partOf_eq_iff`,
  `MeasureTheory.OrderedPartition.preimage_partOf_singleton`,
  `MeasureTheory.OrderedPartition.measurable_partOf`: classifying point-to-part assignment map.
- `MeasureTheory.OrderedPartition.unique`, `MeasureTheory.OrderedPartition.ofMeasurableSet`,
  `MeasureTheory.OrderedPartition.ofFun`, `MeasureTheory.OrderedPartition.reindex`,
  `MeasureTheory.OrderedPartition.comap`, `MeasureTheory.OrderedPartition.prod`: canonical
  constructions and functorial operations.
- `MeasureTheory.OrderedPartition.tsum_measure_eq`,
  `MeasureTheory.OrderedPartition.sum_measure_eq`,
  `MeasureTheory.OrderedPartition.sum_measure_eq_one`,
  `MeasureTheory.OrderedPartition.lintegral_eq_tsum`,
  `MeasureTheory.OrderedPartition.lintegral_eq_sum`,
  `MeasureTheory.OrderedPartition.lintegral_prod_eq_sum`: measure additivity and Lebesgue-integral
  splitting along ordered measurable partitions.
- `MeasureTheory.OrderedPartition.exists_empty_part_orderedPartition_bool`: non-vacuity witness
  demonstrating that an ordered measurable partition may contain empty parts.
-/

public section

namespace MeasureTheory

open scoped ENNReal

/-- An ordered measurable partition of a measurable space `Ω` indexed by `ι`. Unlike
`Finpartition`, individual parts are allowed to be empty. -/
structure OrderedPartition (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) where
  /-- The `ι`-indexed measurable parts covering `Ω`. -/
  parts : ι → Set Ω
  /-- Each part is measurable. -/
  measurable : ∀ i : ι, MeasurableSet (parts i)
  /-- Distinct parts are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (parts i) (parts j)
  /-- The union of all parts equals `Set.univ`. -/
  iUnion_eq : ⋃ i : ι, parts i = Set.univ

namespace OrderedPartition

section Basic

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- Two ordered partitions with identical parts at every index are equal. -/
@[ext] theorem ext {A B : OrderedPartition Ω ι} (h : ∀ i : ι, A.parts i = B.parts i) :
    A = B := by
  cases A; cases B; congr 1; exact funext h

/-- Distinct parts of an `OrderedPartition` are disjoint. -/
theorem disjoint (A : OrderedPartition Ω ι) {i j : ι} (hij : i ≠ j) :
    Disjoint (A.parts i) (A.parts j) :=
  A.pairwiseDisjoint hij

/-- Every point `x : Ω` lies in at least one part of `A`. -/
theorem exists_mem (A : OrderedPartition Ω ι) (x : Ω) : ∃ i : ι, x ∈ A.parts i :=
  Set.mem_iUnion.1 (A.iUnion_eq.symm ▸ Set.mem_univ x)

/-- Membership in two parts of `A` forces their indices to agree. -/
theorem eq_of_mem (A : OrderedPartition Ω ι) {x : Ω} {i j : ι}
    (hi : x ∈ A.parts i) (hj : x ∈ A.parts j) : i = j := by
  by_contra hij
  exact (A.disjoint hij).notMem_of_mem_left hi hj

/-- Every point `x : Ω` belongs to a unique part of `A`. -/
theorem mem_iff_unique (A : OrderedPartition Ω ι) (x : Ω) : ∃! i : ι, x ∈ A.parts i :=
  let ⟨i, hi⟩ := A.exists_mem x
  ⟨i, hi, fun _ hj ↦ A.eq_of_mem hj hi⟩

/-- Any ordered partition of a nonempty space has a nonempty index type. -/
theorem nonempty_of_nonempty [Nonempty Ω] (A : OrderedPartition Ω ι) : Nonempty ι :=
  let ⟨x⟩ := ‹Nonempty Ω›
  let ⟨i, _⟩ := A.exists_mem x
  ⟨i⟩

/-- Index of the unique part of `A` containing `x : Ω`. -/
noncomputable def partOf (A : OrderedPartition Ω ι) (x : Ω) : ι :=
  (A.exists_mem x).choose

/-- Every `x : Ω` belongs to `A.parts (A.partOf x)`. -/
@[simp] theorem mem_parts_partOf (A : OrderedPartition Ω ι) (x : Ω) :
    x ∈ A.parts (A.partOf x) :=
  (A.exists_mem x).choose_spec

/-- `A.partOf x = i` if and only if `x ∈ A.parts i`. -/
@[simp] theorem partOf_eq_iff (A : OrderedPartition Ω ι) (x : Ω) (i : ι) :
    A.partOf x = i ↔ x ∈ A.parts i :=
  ⟨fun h ↦ h ▸ A.mem_parts_partOf x, fun hx ↦ A.eq_of_mem (A.mem_parts_partOf x) hx⟩

/-- The fibre of `A.partOf` over `i : ι` is `A.parts i`. -/
@[simp] theorem preimage_partOf_singleton (A : OrderedPartition Ω ι) (i : ι) :
    A.partOf ⁻¹' {i} = A.parts i := by
  ext x; simp

/-- When `ι` is countable, `A.partOf : Ω → ι` is measurable for any measurable space `ι`. -/
@[fun_prop] theorem measurable_partOf [MeasurableSpace ι] [Countable ι]
    (A : OrderedPartition Ω ι) : Measurable A.partOf :=
  measurable_to_countable' fun i ↦ by
    rw [preimage_partOf_singleton]
    exact A.measurable i

end Basic

section Constructions

/-- The unique one-part ordered partition indexed by a `[Unique ι]` type. -/
def unique (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) [Unique ι] :
    OrderedPartition Ω ι where
  parts _ := Set.univ
  measurable _ := MeasurableSet.univ
  pairwiseDisjoint _ _ h := absurd (Subsingleton.elim _ _) h
  iUnion_eq := Set.iUnion_const Set.univ

/-- Every part of `OrderedPartition.unique Ω ι` is `Set.univ`. -/
@[simp] theorem unique_parts (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) [Unique ι] (i : ι) :
    (unique Ω ι).parts i = Set.univ := by rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two-part ordered partition `(S, Sᶜ)` indexed by `Bool`. -/
def ofMeasurableSet {S : Set Ω} (hS : MeasurableSet S) : OrderedPartition Ω Bool where
  parts b := cond b S Sᶜ
  measurable b := by cases b <;> [exact hS.compl; exact hS]
  pairwiseDisjoint := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact absurd rfl hne
  iUnion_eq := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ S
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩

/-- The `true` part of `ofMeasurableSet hS` is `S`. -/
@[simp] theorem ofMeasurableSet_true {S : Set Ω} (hS : MeasurableSet S) :
    (ofMeasurableSet hS).parts true = S := by rfl

/-- The `false` part of `ofMeasurableSet hS` is `Sᶜ`. -/
@[simp] theorem ofMeasurableSet_false {S : Set Ω} (hS : MeasurableSet S) :
    (ofMeasurableSet hS).parts false = Sᶜ := by rfl

/-- The ordered measurable partition formed by the fibres of a measurable map `f : Ω → ι`. -/
def ofFun {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] (f : Ω → ι)
    (hf : Measurable f) : OrderedPartition Ω ι where
  parts i := f ⁻¹' {i}
  measurable i := hf (measurableSet_singleton i)
  pairwiseDisjoint i j hij := Set.disjoint_left.2 fun _ hxi hxj ↦
    hij (hxi.symm.trans hxj)
  iUnion_eq := by ext x; simp

/-- The `i`-th part of `ofFun f hf` is the fibre `f ⁻¹' {i}`. -/
@[simp] theorem ofFun_parts {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (f : Ω → ι) (hf : Measurable f) (i : ι) : (ofFun f hf).parts i = f ⁻¹' {i} := by rfl

/-- Evaluating `partOf` on `ofFun f hf` recovers `f`. -/
@[simp] theorem ofFun_partOf {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (f : Ω → ι) (hf : Measurable f) (x : Ω) : (ofFun f hf).partOf x = f x := by
  simp

/-- Reindex an ordered measurable partition along an equivalence `e : ι ≃ ι'`. -/
def reindex {ι ι' : Type*} (A : OrderedPartition Ω ι) (e : ι ≃ ι') :
    OrderedPartition Ω ι' where
  parts i' := A.parts (e.symm i')
  measurable i' := A.measurable (e.symm i')
  pairwiseDisjoint _ _ hij := A.disjoint (e.symm.injective.ne hij)
  iUnion_eq := (e.symm.surjective.iUnion_comp A.parts).trans A.iUnion_eq

/-- Parts of `A.reindex e`. -/
@[simp] theorem reindex_parts {ι ι' : Type*} (A : OrderedPartition Ω ι) (e : ι ≃ ι')
    (i' : ι') : (A.reindex e).parts i' = A.parts (e.symm i') := by rfl

/-- Part index of `x` under `A.reindex e`. -/
@[simp] theorem reindex_partOf {ι ι' : Type*} (A : OrderedPartition Ω ι) (e : ι ≃ ι')
    (x : Ω) : (A.reindex e).partOf x = e (A.partOf x) := by
  simp

/-- Pull back an ordered measurable partition along a measurable map `f : Ω' → Ω`. -/
def comap {Ω' : Type*} [MeasurableSpace Ω'] {ι : Type*} (A : OrderedPartition Ω ι)
    (f : Ω' → Ω) (hf : Measurable f) : OrderedPartition Ω' ι where
  parts i := f ⁻¹' A.parts i
  measurable i := hf (A.measurable i)
  pairwiseDisjoint _ _ hij := (A.disjoint hij).preimage f
  iUnion_eq := by rw [← Set.preimage_iUnion, A.iUnion_eq, Set.preimage_univ]

/-- Parts of `A.comap f hf`. -/
@[simp] theorem comap_parts {Ω' : Type*} [MeasurableSpace Ω'] {ι : Type*}
    (A : OrderedPartition Ω ι) (f : Ω' → Ω) (hf : Measurable f) (i : ι) :
    (A.comap f hf).parts i = f ⁻¹' A.parts i := by rfl

/-- Part index of `x` under `A.comap f hf`. -/
@[simp] theorem comap_partOf {Ω' : Type*} [MeasurableSpace Ω'] {ι : Type*}
    (A : OrderedPartition Ω ι) (f : Ω' → Ω) (hf : Measurable f) (x : Ω') :
    (A.comap f hf).partOf x = A.partOf (f x) := by
  simp

/-- Product of two ordered measurable partitions, indexed by `ι × ι'`. -/
def prod {Ω' : Type*} [MeasurableSpace Ω'] {ι ι' : Type*}
    (A : OrderedPartition Ω ι) (B : OrderedPartition Ω' ι') :
    OrderedPartition (Ω × Ω') (ι × ι') where
  parts q := A.parts q.1 ×ˢ B.parts q.2
  measurable q := (A.measurable q.1).prod (B.measurable q.2)
  pairwiseDisjoint := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    by_cases hi : i₁ = i₂
    · exact Set.disjoint_left.2 fun _ h₁ h₂ ↦
        (B.disjoint fun hj ↦ hne (Prod.ext hi hj)).notMem_of_mem_left h₁.2 h₂.2
    · exact Set.disjoint_left.2 fun _ h₁ h₂ ↦ (A.disjoint hi).notMem_of_mem_left h₁.1 h₂.1
  iUnion_eq := by
    ext ⟨x, y⟩; simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, iff_true]
    exact ⟨(A.partOf x, B.partOf y), A.mem_parts_partOf x, B.mem_parts_partOf y⟩

/-- Parts of `A.prod B`. -/
@[simp] theorem prod_parts {Ω' : Type*} [MeasurableSpace Ω'] {ι ι' : Type*}
    (A : OrderedPartition Ω ι) (B : OrderedPartition Ω' ι') (q : ι × ι') :
    (A.prod B).parts q = A.parts q.1 ×ˢ B.parts q.2 := by rfl

/-- Part index of `(x, y)` under `A.prod B`. -/
@[simp] theorem prod_partOf {Ω' : Type*} [MeasurableSpace Ω'] {ι ι' : Type*}
    (A : OrderedPartition Ω ι) (B : OrderedPartition Ω' ι') (z : Ω × Ω') :
    (A.prod B).partOf z = (A.partOf z.1, B.partOf z.2) := by
  simp

end Constructions

section MeasureSplitting

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- For any countable ordered measurable partition `A`, the measures of its parts sum to
`μ Set.univ`. -/
theorem tsum_measure_eq [Countable ι] (A : OrderedPartition Ω ι) (μ : Measure Ω) :
    ∑' i : ι, μ (A.parts i) = μ Set.univ := by
  rw [← A.iUnion_eq]
  exact (measure_iUnion A.pairwiseDisjoint A.measurable).symm

/-- For any finite ordered measurable partition `A`, the measures of its parts sum to
`μ Set.univ`. -/
theorem sum_measure_eq [Fintype ι] (A : OrderedPartition Ω ι) (μ : Measure Ω) :
    ∑ i : ι, μ (A.parts i) = μ Set.univ :=
  (tsum_fintype (fun i ↦ μ (A.parts i))).symm.trans (A.tsum_measure_eq μ)

/-- For any finite ordered measurable partition `A` and probability measure `μ`, the part
measures sum to `1`. -/
theorem sum_measure_eq_one [Fintype ι] (A : OrderedPartition Ω ι) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ∑ i : ι, μ (A.parts i) = 1 := by
  rw [A.sum_measure_eq μ, measure_univ]

/-- Splitting a Lebesgue integral along a countable ordered measurable partition. -/
theorem lintegral_eq_tsum [Countable ι] (A : OrderedPartition Ω ι) (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) :
    ∫⁻ x : Ω, f x ∂μ = ∑' i : ι, ∫⁻ x in A.parts i, f x ∂μ := by
  have heq : μ = Measure.sum fun i : ι ↦ μ.restrict (A.parts i) := by
    rw [← Measure.restrict_iUnion A.pairwiseDisjoint A.measurable, A.iUnion_eq,
      Measure.restrict_univ]
  conv_lhs => rw [heq, lintegral_sum_measure]

/-- Splitting a Lebesgue integral along a finite ordered measurable partition. -/
theorem lintegral_eq_sum [Fintype ι] (A : OrderedPartition Ω ι) (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) :
    ∫⁻ x : Ω, f x ∂μ = ∑ i : ι, ∫⁻ x in A.parts i, f x ∂μ :=
  (A.lintegral_eq_tsum μ f).trans (tsum_fintype _)

/-- Splitting a Lebesgue integral over `Ω × Ω'` along product rectangles `A.parts i ×ˢ B.parts j`.
-/
theorem lintegral_prod_eq_sum {Ω' : Type*} [MeasurableSpace Ω'] {ι' : Type*}
    [Fintype ι] [Fintype ι'] (A : OrderedPartition Ω ι) (B : OrderedPartition Ω' ι')
    (μ : Measure Ω) (ν : Measure Ω') (f : Ω × Ω' → ℝ≥0∞) :
    ∫⁻ z : Ω × Ω', f z ∂(μ.prod ν) =
      ∑ i : ι, ∑ j : ι', ∫⁻ z in A.parts i ×ˢ B.parts j, f z ∂(μ.prod ν) := by
  rw [(A.prod B).lintegral_eq_sum (μ.prod ν) f, Fintype.sum_prod_type]
  rfl

end MeasureSplitting

/-- Non-vacuity witness showing that an ordered measurable partition of a nonempty measurable space
may genuinely have an empty part (unlike `Finpartition`). -/
theorem exists_empty_part_orderedPartition_bool :
    ∃ A : OrderedPartition Unit Bool, A.parts false = ∅ ∧ A.parts true = Set.univ :=
  ⟨OrderedPartition.ofMeasurableSet (Ω := Unit) MeasurableSet.univ, by simp, rfl⟩

end OrderedPartition

end MeasureTheory
