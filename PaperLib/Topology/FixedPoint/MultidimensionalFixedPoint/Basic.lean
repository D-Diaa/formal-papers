module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Partition-Induced Orders, Mixed Monotonicity, and Multidimensional Fixed Points

Foundational order-theoretic, combinatorial, and metric machinery for multidimensional fixed point
theory on function spaces `ι → X`: partition-induced orders `PartitionLe` and lattice bounds
`partitionSup`/`partitionInf`, partition-preserving/reversing/compatible index maps,
partition-mixed monotone operators, `Υ`-fixed points and `upsilonMap`, maximum-metric bounds,
and even-index cyclic shifts on `Fin (2 * m)` with diagonal collapse.

## Main definitions

- `PaperLib.MultidimensionalFixedPoint.PartitionLe`,
  `PaperLib.MultidimensionalFixedPoint.partitionSup`,
  `PaperLib.MultidimensionalFixedPoint.partitionInf`.
- `PaperLib.MultidimensionalFixedPoint.IsPartitionPreserving`,
  `PaperLib.MultidimensionalFixedPoint.IsPartitionReversing`,
  `PaperLib.MultidimensionalFixedPoint.IsPartitionCompatible`.
- `PaperLib.MultidimensionalFixedPoint.IsPartitionMixedMonotone`.
- `PaperLib.MultidimensionalFixedPoint.upsilonMap`,
  `PaperLib.MultidimensionalFixedPoint.IsUpsilonFixedPoint`.
- `PaperLib.MultidimensionalFixedPoint.evenIndexSet`,
  `PaperLib.MultidimensionalFixedPoint.cyclicShift`.

## Main results

- `PaperLib.MultidimensionalFixedPoint.exists_partitionLe_upperBound`,
  `PaperLib.MultidimensionalFixedPoint.exists_partitionLe_lowerBound`,
  `PaperLib.MultidimensionalFixedPoint.exists_not_partitionLe_sup`.
- `PaperLib.MultidimensionalFixedPoint.PartitionLe.comp_of_preserving`,
  `PaperLib.MultidimensionalFixedPoint.PartitionLe.comp_of_reversing`,
  `PaperLib.MultidimensionalFixedPoint.IsPartitionCompatible.comp_comparable`.
- `PaperLib.MultidimensionalFixedPoint.isPartitionMixedMonotone_iff_update`.
- `PaperLib.MultidimensionalFixedPoint.IsPartitionMixedMonotone.upsilonMap_mono`,
  `PaperLib.MultidimensionalFixedPoint.isUpsilonFixedPoint_const_iff`,
  `PaperLib.MultidimensionalFixedPoint.dist_comp_le`,
  `PaperLib.MultidimensionalFixedPoint.exists_dist_eq_pi_dist`,
  `PaperLib.MultidimensionalFixedPoint.dist_comp_of_surjective`.
- `PaperLib.MultidimensionalFixedPoint.isPartitionCompatible_cyclicShift`,
  `PaperLib.MultidimensionalFixedPoint.isUpsilonFixedPoint_cyclicShift_shift`,
  `PaperLib.MultidimensionalFixedPoint.eq_of_isUpsilonFixedPoint_cyclicShift_unique`,
  `PaperLib.MultidimensionalFixedPoint.existsUnique_diag_of_existsUnique_cyclicShift`.

## References

- A. F. Roldán López de Hierro, J. Martínez-Moreno, and C. Roldán, *Multidimensional fixed point
  theorems in partially ordered complete metric spaces*, J. Math. Anal. Appl. **396** (2012),
  536–545, `doi:10.1016/j.jmaa.2012.06.049`.
- E. Karapınar, A. F. Roldán López de Hierro, J. Martínez-Moreno, and C. Roldán, *Meir-Keeler type
  multidimensional fixed point theorems in partially ordered metric spaces*, Abstr. Appl. Anal.
  (2013), `doi:10.1155/2013/406026`.
- T. Gnana Bhaskar and V. Lakshmikantham, *Fixed point theorems in partially ordered metric spaces
  and applications*, Nonlinear Anal. **65** (2006), 1379–1393, `doi:10.1016/j.na.2005.10.017`.
- V. Berinde and M. Borcut, *Tripled fixed point theorems for contractive type mappings in
  partially ordered metric spaces*, Nonlinear Anal. **74** (2011), 4889–4897,
  `doi:10.1016/j.na.2011.03.032`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, 2003, `doi:10.1007/978-0-387-21593-8`, `ISBN 0-387-00173-5`.
- W. A. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, 2014,
  `doi:10.1007/978-3-319-10927-5`.

## Tags

multidimensional fixed point, partition-induced order, mixed monotonicity, cyclic shift
-/

public section

namespace PaperLib.MultidimensionalFixedPoint

section PartitionOrderLE

variable {ι X : Type*} [LE X]

/-- The partition-induced order on `ι → X` associated with `A : Set ι`: `x i ≤ y i` on `A` and
`y i ≤ x i` off `A`. -/
@[expose] def PartitionLe (A : Set ι) (x y : ι → X) : Prop :=
  (∀ i ∈ A, x i ≤ y i) ∧ (∀ i ∉ A, y i ≤ x i)

/-- Unfolding identity for `PartitionLe`. -/
theorem partitionLe_def (A : Set ι) (x y : ι → X) :
    PartitionLe A x y = ((∀ i ∈ A, x i ≤ y i) ∧ (∀ i ∉ A, y i ≤ x i)) := rfl

/-- Unfolding equivalence for `PartitionLe`. -/
@[grind =]
theorem partitionLe_iff {A : Set ι} {x y : ι → X} :
    PartitionLe A x y ↔ (∀ i ∈ A, x i ≤ y i) ∧ (∀ i ∉ A, y i ≤ x i) := Iff.rfl

/-- Coordinatewise inequality `x i ≤ y i` on `A` from `PartitionLe A x y`. -/
theorem PartitionLe.le_of_mem {A : Set ι} {x y : ι → X} (h : PartitionLe A x y)
    {i : ι} (hi : i ∈ A) : x i ≤ y i := h.1 i hi

/-- Reversed coordinatewise inequality `y i ≤ x i` off `A` from `PartitionLe A x y`. -/
theorem PartitionLe.ge_of_notMem {A : Set ι} {x y : ι → X} (h : PartitionLe A x y)
    {i : ι} (hi : i ∉ A) : y i ≤ x i := h.2 i hi

/-- Replacing `A` by its complement reverses the relation `PartitionLe`. -/
theorem partitionLe_compl_iff {A : Set ι} {x y : ι → X} :
    PartitionLe Aᶜ x y ↔ PartitionLe A y x :=
  ⟨fun h ↦ ⟨fun i hi ↦ h.2 i (by simpa using hi), fun i hi ↦ h.1 i hi⟩,
    fun h ↦ ⟨fun i hi ↦ h.2 i hi, fun i hi ↦ h.1 i (by simpa using hi)⟩⟩

/-- Equivalence of `PartitionLe A` with an explicit disjoint partition `A ∪ B = Set.univ`. -/
theorem partitionLe_iff_of_union_disjoint {A B : Set ι} (hAB : A ∪ B = Set.univ)
    (hdisj : Disjoint A B) {x y : ι → X} :
    PartitionLe A x y ↔ (∀ i ∈ A, x i ≤ y i) ∧ (∀ i ∈ B, y i ≤ x i) := by
  have hB : ∀ i, i ∈ B ↔ i ∉ A := fun i ↦
    ⟨fun hiB hiA ↦ Set.disjoint_left.mp hdisj hiA hiB,
      fun hiA ↦ (hAB.symm ▸ Set.mem_univ i).resolve_left hiA⟩
  simp only [partitionLe_iff, hB]

end PartitionOrderLE

section PartitionOrderPreorder

variable {ι X : Type*} [Preorder X]

/-- Reflexivity of `PartitionLe` on a preorder. -/
theorem PartitionLe.refl (A : Set ι) (x : ι → X) : PartitionLe A x x :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Transitivity of `PartitionLe` on a preorder. -/
theorem PartitionLe.trans {A : Set ι} {x y z : ι → X}
    (hxy : PartitionLe A x y) (hyz : PartitionLe A y z) : PartitionLe A x z :=
  ⟨fun i hi ↦ (hxy.1 i hi).trans (hyz.1 i hi), fun i hi ↦ (hyz.2 i hi).trans (hxy.2 i hi)⟩

/-- Every constant tuple is `PartitionLe`-comparable to itself on a preorder. -/
theorem partitionLe_const (A : Set ι) (a : X) : PartitionLe A (fun _ ↦ a) (fun _ ↦ a) :=
  PartitionLe.refl A (fun _ ↦ a)

end PartitionOrderPreorder

section PartitionOrderPartialOrder

variable {ι X : Type*} [PartialOrder X]

/-- Antisymmetry of `PartitionLe` on a partial order. -/
theorem PartitionLe.antisymm {A : Set ι} {x y : ι → X}
    (hxy : PartitionLe A x y) (hyx : PartitionLe A y x) : x = y := by
  funext i
  by_cases hi : i ∈ A
  · exact le_antisymm (hxy.1 i hi) (hyx.1 i hi)
  · exact le_antisymm (hyx.2 i hi) (hxy.2 i hi)

end PartitionOrderPartialOrder

section PartitionLattice

variable {ι X : Type*} [Lattice X]

/-- The `PartitionLe A`-supremum on a lattice `X`: `x i ⊔ y i` on `A` and `x i ⊓ y i` off `A`. -/
@[expose] noncomputable def partitionSup (A : Set ι) (x y : ι → X) : ι → X :=
  fun i ↦ by classical exact if i ∈ A then x i ⊔ y i else x i ⊓ y i

/-- Unfolding identity for `partitionSup`. -/
theorem partitionSup_def (A : Set ι) (x y : ι → X) :
    partitionSup A x y =
      fun i ↦ by classical exact if i ∈ A then x i ⊔ y i else x i ⊓ y i := rfl

/-- Evaluation of `partitionSup A x y` at an index `i ∈ A`. -/
@[simp, grind =]
theorem partitionSup_apply_of_mem {A : Set ι} (x y : ι → X) {i : ι} (hi : i ∈ A) :
    partitionSup A x y i = x i ⊔ y i := by classical simp [partitionSup, hi]

/-- Evaluation of `partitionSup A x y` at an index `i ∉ A`. -/
@[simp, grind =]
theorem partitionSup_apply_of_notMem {A : Set ι} (x y : ι → X) {i : ι} (hi : i ∉ A) :
    partitionSup A x y i = x i ⊓ y i := by classical simp [partitionSup, hi]

/-- Left upper-bound property `PartitionLe A x (partitionSup A x y)`. -/
theorem partitionLe_partitionSup_left (A : Set ι) (x y : ι → X) :
    PartitionLe A x (partitionSup A x y) :=
  ⟨fun _ hi ↦ by rw [partitionSup_apply_of_mem x y hi]; exact le_sup_left,
    fun _ hi ↦ by rw [partitionSup_apply_of_notMem x y hi]; exact inf_le_left⟩

/-- Right upper-bound property `PartitionLe A y (partitionSup A x y)`. -/
theorem partitionLe_partitionSup_right (A : Set ι) (x y : ι → X) :
    PartitionLe A y (partitionSup A x y) :=
  ⟨fun _ hi ↦ by rw [partitionSup_apply_of_mem x y hi]; exact le_sup_right,
    fun _ hi ↦ by rw [partitionSup_apply_of_notMem x y hi]; exact inf_le_right⟩

/-- Least upper-bound property of `partitionSup A x y` for `PartitionLe A`. -/
theorem partitionSup_le {A : Set ι} {x y z : ι → X}
    (hx : PartitionLe A x z) (hy : PartitionLe A y z) :
    PartitionLe A (partitionSup A x y) z :=
  ⟨fun i hi ↦ by rw [partitionSup_apply_of_mem x y hi]; exact sup_le (hx.1 i hi) (hy.1 i hi),
    fun i hi ↦ by rw [partitionSup_apply_of_notMem x y hi]; exact le_inf (hx.2 i hi) (hy.2 i hi)⟩

/-- Every pair of tuples in a lattice admits a `PartitionLe A`-upper bound. -/
theorem exists_partitionLe_upperBound (A : Set ι) (x y : ι → X) :
    ∃ z : ι → X, PartitionLe A x z ∧ PartitionLe A y z :=
  ⟨partitionSup A x y, partitionLe_partitionSup_left A x y, partitionLe_partitionSup_right A x y⟩

/-- The `PartitionLe A`-infimum on a lattice `X`: `x i ⊓ y i` on `A` and `x i ⊔ y i` off `A`. -/
@[expose] noncomputable def partitionInf (A : Set ι) (x y : ι → X) : ι → X :=
  fun i ↦ by classical exact if i ∈ A then x i ⊓ y i else x i ⊔ y i

/-- Unfolding identity for `partitionInf`. -/
theorem partitionInf_def (A : Set ι) (x y : ι → X) :
    partitionInf A x y =
      fun i ↦ by classical exact if i ∈ A then x i ⊓ y i else x i ⊔ y i := rfl

/-- Evaluation of `partitionInf A x y` at an index `i ∈ A`. -/
@[simp, grind =]
theorem partitionInf_apply_of_mem {A : Set ι} (x y : ι → X) {i : ι} (hi : i ∈ A) :
    partitionInf A x y i = x i ⊓ y i := by classical simp [partitionInf, hi]

/-- Evaluation of `partitionInf A x y` at an index `i ∉ A`. -/
@[simp, grind =]
theorem partitionInf_apply_of_notMem {A : Set ι} (x y : ι → X) {i : ι} (hi : i ∉ A) :
    partitionInf A x y i = x i ⊔ y i := by classical simp [partitionInf, hi]

/-- Left lower-bound property `PartitionLe A (partitionInf A x y) x`. -/
theorem partitionInf_partitionLe_left (A : Set ι) (x y : ι → X) :
    PartitionLe A (partitionInf A x y) x :=
  ⟨fun _ hi ↦ by rw [partitionInf_apply_of_mem x y hi]; exact inf_le_left,
    fun _ hi ↦ by rw [partitionInf_apply_of_notMem x y hi]; exact le_sup_left⟩

/-- Right lower-bound property `PartitionLe A (partitionInf A x y) y`. -/
theorem partitionInf_partitionLe_right (A : Set ι) (x y : ι → X) :
    PartitionLe A (partitionInf A x y) y :=
  ⟨fun _ hi ↦ by rw [partitionInf_apply_of_mem x y hi]; exact inf_le_right,
    fun _ hi ↦ by rw [partitionInf_apply_of_notMem x y hi]; exact le_sup_right⟩

/-- Greatest lower-bound property of `partitionInf A x y` for `PartitionLe A`. -/
theorem le_partitionInf {A : Set ι} {x y z : ι → X}
    (hx : PartitionLe A z x) (hy : PartitionLe A z y) :
    PartitionLe A z (partitionInf A x y) :=
  ⟨fun i hi ↦ by rw [partitionInf_apply_of_mem x y hi]; exact le_inf (hx.1 i hi) (hy.1 i hi),
    fun i hi ↦ by rw [partitionInf_apply_of_notMem x y hi]; exact sup_le (hx.2 i hi) (hy.2 i hi)⟩

/-- Every pair of tuples in a lattice admits a `PartitionLe A`-lower bound. -/
theorem exists_partitionLe_lowerBound (A : Set ι) (x y : ι → X) :
    ∃ z : ι → X, PartitionLe A z x ∧ PartitionLe A z y :=
  ⟨partitionInf A x y, partitionInf_partitionLe_left A x y, partitionInf_partitionLe_right A x y⟩

/-- Whenever `j₀ ∉ A` and `a < b` in a lattice `X`, the uniform pointwise supremum
`fun i ↦ x i ⊔ y i` fails in general to be a `PartitionLe A`-upper bound of `x`. -/
theorem exists_not_partitionLe_sup {A : Set ι} {j₀ : ι} (hj₀ : j₀ ∉ A) {a b : X} (hab : a < b) :
    ∃ x y : ι → X, ¬ PartitionLe A x (fun i ↦ x i ⊔ y i) := by
  refine ⟨fun _ ↦ a, fun _ ↦ b, fun h ↦ ?_⟩
  have hle : a ⊔ b ≤ a := h.ge_of_notMem hj₀
  exact not_le_of_gt hab ((le_sup_right : b ≤ a ⊔ b).trans hle)

end PartitionLattice

section PartitionMaps

variable {ι : Type*}

/-- An index map `σ : ι → ι` preserves `(A, Aᶜ)` when `σ` maps `A` into `A` and `Aᶜ` into `Aᶜ`. -/
@[expose] def IsPartitionPreserving (A : Set ι) (σ : ι → ι) : Prop :=
  (∀ i ∈ A, σ i ∈ A) ∧ (∀ i ∉ A, σ i ∉ A)

/-- Unfolding identity for `IsPartitionPreserving`. -/
theorem isPartitionPreserving_def (A : Set ι) (σ : ι → ι) :
    IsPartitionPreserving A σ = ((∀ i ∈ A, σ i ∈ A) ∧ (∀ i ∉ A, σ i ∉ A)) := rfl

/-- Unfolding equivalence for `IsPartitionPreserving`. -/
@[grind =]
theorem isPartitionPreserving_iff {A : Set ι} {σ : ι → ι} :
    IsPartitionPreserving A σ ↔ (∀ i ∈ A, σ i ∈ A) ∧ (∀ i ∉ A, σ i ∉ A) := Iff.rfl

/-- Equivalent biconditional characterization of `IsPartitionPreserving`. -/
theorem isPartitionPreserving_iff_mem_iff {A : Set ι} {σ : ι → ι} :
    IsPartitionPreserving A σ ↔ ∀ i, σ i ∈ A ↔ i ∈ A :=
  ⟨fun h i ↦ ⟨fun hσ ↦ by_contra fun hi ↦ h.2 i hi hσ, h.1 i⟩,
    fun h ↦ ⟨fun i ↦ (h i).mpr, fun i hi hσ ↦ hi ((h i).mp hσ)⟩⟩

/-- An index map `σ : ι → ι` reverses `(A, Aᶜ)` when `σ` maps `A` into `Aᶜ` and `Aᶜ` into `A`. -/
@[expose] def IsPartitionReversing (A : Set ι) (σ : ι → ι) : Prop :=
  (∀ i ∈ A, σ i ∉ A) ∧ (∀ i ∉ A, σ i ∈ A)

/-- Unfolding identity for `IsPartitionReversing`. -/
theorem isPartitionReversing_def (A : Set ι) (σ : ι → ι) :
    IsPartitionReversing A σ = ((∀ i ∈ A, σ i ∉ A) ∧ (∀ i ∉ A, σ i ∈ A)) := rfl

/-- Unfolding equivalence for `IsPartitionReversing`. -/
@[grind =]
theorem isPartitionReversing_iff {A : Set ι} {σ : ι → ι} :
    IsPartitionReversing A σ ↔ (∀ i ∈ A, σ i ∉ A) ∧ (∀ i ∉ A, σ i ∈ A) := Iff.rfl

/-- Equivalent biconditional characterization of `IsPartitionReversing`. -/
theorem isPartitionReversing_iff_mem_iff {A : Set ι} {σ : ι → ι} :
    IsPartitionReversing A σ ↔ ∀ i, σ i ∈ A ↔ i ∉ A :=
  ⟨fun h i ↦ ⟨fun hσ hi ↦ h.1 i hi hσ, h.2 i⟩,
    fun h ↦ ⟨fun i hi hσ ↦ (h i).mp hσ hi, fun i ↦ (h i).mpr⟩⟩

/-- A family `Υ : ι → ι → ι` is compatible with `(A, Aᶜ)` when `Υ i` preserves `(A, Aᶜ)` for
`i ∈ A` and reverses `(A, Aᶜ)` for `i ∉ A`. -/
@[expose] def IsPartitionCompatible (A : Set ι) (Υ : ι → ι → ι) : Prop :=
  ∀ i, (i ∈ A → IsPartitionPreserving A (Υ i)) ∧ (i ∉ A → IsPartitionReversing A (Υ i))

/-- Unfolding identity for `IsPartitionCompatible`. -/
theorem isPartitionCompatible_def (A : Set ι) (Υ : ι → ι → ι) :
    IsPartitionCompatible A Υ =
      (∀ i, (i ∈ A → IsPartitionPreserving A (Υ i)) ∧ (i ∉ A → IsPartitionReversing A (Υ i))) :=
  rfl

/-- Unfolding equivalence for `IsPartitionCompatible`. -/
@[grind =]
theorem isPartitionCompatible_iff {A : Set ι} {Υ : ι → ι → ι} :
    IsPartitionCompatible A Υ ↔
      ∀ i, (i ∈ A → IsPartitionPreserving A (Υ i)) ∧ (i ∉ A → IsPartitionReversing A (Υ i)) :=
  Iff.rfl

/-- Equivalent biconditional characterization of `IsPartitionCompatible`. -/
theorem isPartitionCompatible_iff_mem_iff {A : Set ι} {Υ : ι → ι → ι} :
    IsPartitionCompatible A Υ ↔ ∀ i j, Υ i j ∈ A ↔ (i ∈ A ↔ j ∈ A) := by
  constructor
  · intro h i j
    by_cases hi : i ∈ A
    · simpa [hi] using (isPartitionPreserving_iff_mem_iff.mp ((h i).1 hi)) j
    · simpa [hi] using (isPartitionReversing_iff_mem_iff.mp ((h i).2 hi)) j
  · intro h i
    refine ⟨fun hi ↦ isPartitionPreserving_iff_mem_iff.mpr fun j ↦ by simpa [hi] using h i j,
      fun hi ↦ isPartitionReversing_iff_mem_iff.mpr fun j ↦ by simpa [hi] using h i j⟩

/-- Precomposition with a partition-preserving map preserves `PartitionLe A`. -/
theorem PartitionLe.comp_of_preserving {X : Type*} [LE X] {A : Set ι} {σ : ι → ι}
    {x y : ι → X} (hσ : IsPartitionPreserving A σ) (hxy : PartitionLe A x y) :
    PartitionLe A (x ∘ σ) (y ∘ σ) :=
  ⟨fun i hi ↦ hxy.1 (σ i) (hσ.1 i hi), fun i hi ↦ hxy.2 (σ i) (hσ.2 i hi)⟩

/-- Precomposition with a partition-reversing map reverses `PartitionLe A`. -/
theorem PartitionLe.comp_of_reversing {X : Type*} [LE X] {A : Set ι} {σ : ι → ι}
    {x y : ι → X} (hσ : IsPartitionReversing A σ) (hxy : PartitionLe A x y) :
    PartitionLe A (y ∘ σ) (x ∘ σ) :=
  ⟨fun i hi ↦ hxy.2 (σ i) (hσ.1 i hi), fun i hi ↦ hxy.1 (σ i) (hσ.2 i hi)⟩

/-- A partition-compatible family `Υ` preserves `PartitionLe A` for `i ∈ A` and reverses it for
`i ∉ A`. -/
theorem IsPartitionCompatible.comp_comparable {X : Type*} [LE X] {A : Set ι} {Υ : ι → ι → ι}
    {x y : ι → X} (hΥ : IsPartitionCompatible A Υ) (hxy : PartitionLe A x y) :
    ∀ i, (i ∈ A → PartitionLe A (x ∘ Υ i) (y ∘ Υ i)) ∧
      (i ∉ A → PartitionLe A (y ∘ Υ i) (x ∘ Υ i)) :=
  fun i ↦ ⟨fun hi ↦ hxy.comp_of_preserving ((hΥ i).1 hi),
    fun hi ↦ hxy.comp_of_reversing ((hΥ i).2 hi)⟩

end PartitionMaps

section MixedMonotone

variable {ι X : Type*}

/-- An operator `F : (ι → X) → X` is mixed monotone for `A : Set ι` when `F` is order-preserving
from `PartitionLe A` to `≤` on `X`. -/
@[expose] def IsPartitionMixedMonotone [LE X] (A : Set ι) (F : (ι → X) → X) : Prop :=
  ∀ ⦃x y : ι → X⦄, PartitionLe A x y → F x ≤ F y

/-- Unfolding identity for `IsPartitionMixedMonotone`. -/
theorem isPartitionMixedMonotone_def [LE X] (A : Set ι) (F : (ι → X) → X) :
    IsPartitionMixedMonotone A F = (∀ ⦃x y : ι → X⦄, PartitionLe A x y → F x ≤ F y) := rfl

/-- Unfolding equivalence for `IsPartitionMixedMonotone`. -/
@[grind =]
theorem isPartitionMixedMonotone_iff [LE X] {A : Set ι} {F : (ι → X) → X} :
    IsPartitionMixedMonotone A F ↔ ∀ ⦃x y : ι → X⦄, PartitionLe A x y → F x ≤ F y := Iff.rfl

/-- A partition-mixed monotone operator is monotone in every coordinate `i ∈ A`. -/
theorem IsPartitionMixedMonotone.mono_update_of_mem [DecidableEq ι] [Preorder X]
    {A : Set ι} {F : (ι → X) → X} (hF : IsPartitionMixedMonotone A F)
    (x : ι → X) {i : ι} (hi : i ∈ A) :
    Monotone (fun u ↦ F (Function.update x i u)) := by
  intro u v huv
  refine hF ⟨fun j _ ↦ ?_, fun j hj ↦ by simp [show j ≠ i from fun h ↦ hj (h ▸ hi)]⟩
  by_cases hji : j = i
  · subst hji; simpa using huv
  · simp [hji]

/-- A partition-mixed monotone operator is antitone in every coordinate `i ∉ A`. -/
theorem IsPartitionMixedMonotone.anti_update_of_notMem [DecidableEq ι] [Preorder X]
    {A : Set ι} {F : (ι → X) → X} (hF : IsPartitionMixedMonotone A F)
    (x : ι → X) {i : ι} (hi : i ∉ A) :
    Antitone (fun u ↦ F (Function.update x i u)) := by
  intro u v huv
  refine hF ⟨fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)], fun j _ ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simpa using huv
  · simp [hji]

/-- On a finite index type `ι` and preorder `X`, `IsPartitionMixedMonotone A F` is equivalent to
coordinatewise monotonicity on `A` and coordinatewise antitonicity off `A`. -/
theorem isPartitionMixedMonotone_iff_update [Finite ι] [DecidableEq ι] [Preorder X]
    {A : Set ι} {F : (ι → X) → X} :
    IsPartitionMixedMonotone A F ↔
      (∀ (x : ι → X) (i : ι), i ∈ A → Monotone (fun u ↦ F (Function.update x i u))) ∧
        (∀ (x : ι → X) (i : ι), i ∉ A → Antitone (fun u ↦ F (Function.update x i u))) := by
  refine ⟨fun hF ↦ ⟨fun x _ hi ↦ hF.mono_update_of_mem x hi,
      fun x _ hi ↦ hF.anti_update_of_notMem x hi⟩, ?_⟩
  rintro ⟨hmono, hanti⟩ x y hxy
  have hfin : Fintype ι := Fintype.ofFinite ι
  have hstep : ∀ s : Finset ι, F x ≤ F (fun j ↦ if j ∈ s then y j else x j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      let z : ι → X := fun j ↦ if j ∈ s then y j else x j
      have hza : z a = x a := by simp [z, ha]
      have hz_eq : Function.update z a (x a) = z := by rw [← hza, Function.update_eq_self]
      have hins_eq : (fun j ↦ if j ∈ insert a s then y j else x j) =
          Function.update z a (y a) := by
        funext j; by_cases hja : j = a <;> simp [z, hja]
      rw [hins_eq]
      refine ih.trans ?_
      have hupd : F (Function.update z a (x a)) ≤ F (Function.update z a (y a)) := by
        by_cases haA : a ∈ A
        · exact hmono z a haA (hxy.1 a haA)
        · exact hanti z a haA (hxy.2 a haA)
      rwa [hz_eq] at hupd
  simpa using hstep Finset.univ

end MixedMonotone

section UpsilonFixedPoint

variable {ι X : Type*}

/-- The induced self-map `upsilonMap Υ F : (ι → X) → (ι → X)` sending `x` to
`fun i ↦ F (x ∘ Υ i)`. -/
@[expose] def upsilonMap (Υ : ι → ι → ι) (F : (ι → X) → X) (x : ι → X) : ι → X :=
  fun i ↦ F (x ∘ Υ i)

/-- Unfolding identity for `upsilonMap`. -/
theorem upsilonMap_def (Υ : ι → ι → ι) (F : (ι → X) → X) (x : ι → X) :
    upsilonMap Υ F x = fun i ↦ F (x ∘ Υ i) := rfl

/-- Coordinatewise evaluation of `upsilonMap`. -/
@[simp, grind =]
theorem upsilonMap_apply (Υ : ι → ι → ι) (F : (ι → X) → X) (x : ι → X) (i : ι) :
    upsilonMap Υ F x i = F (x ∘ Υ i) := rfl

/-- A tuple `x : ι → X` is a `Υ`-fixed point of `F` when `F (x ∘ Υ i) = x i` for all `i`. -/
@[expose] def IsUpsilonFixedPoint (Υ : ι → ι → ι) (F : (ι → X) → X) (x : ι → X) : Prop :=
  ∀ i, F (x ∘ Υ i) = x i

/-- Unfolding identity for `IsUpsilonFixedPoint`. -/
theorem isUpsilonFixedPoint_def (Υ : ι → ι → ι) (F : (ι → X) → X) (x : ι → X) :
    IsUpsilonFixedPoint Υ F x = (∀ i, F (x ∘ Υ i) = x i) := rfl

/-- Unfolding equivalence for `IsUpsilonFixedPoint`. -/
@[grind =]
theorem isUpsilonFixedPoint_iff {Υ : ι → ι → ι} {F : (ι → X) → X} {x : ι → X} :
    IsUpsilonFixedPoint Υ F x ↔ ∀ i, F (x ∘ Υ i) = x i := Iff.rfl

/-- `Υ`-fixed points of `F` coincide with fixed points of `upsilonMap Υ F`. -/
theorem isUpsilonFixedPoint_iff_upsilonMap_eq {Υ : ι → ι → ι} {F : (ι → X) → X} {x : ι → X} :
    IsUpsilonFixedPoint Υ F x ↔ upsilonMap Υ F x = x :=
  ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

/-- If `F` is partition-mixed monotone for `A` and `Υ` is partition-compatible for `A`, then
`upsilonMap Υ F` preserves `PartitionLe A`. -/
theorem IsPartitionMixedMonotone.upsilonMap_mono [LE X] {A : Set ι} {Υ : ι → ι → ι}
    {F : (ι → X) → X} (hF : IsPartitionMixedMonotone A F) (hΥ : IsPartitionCompatible A Υ)
    {x y : ι → X} (hxy : PartitionLe A x y) :
    PartitionLe A (upsilonMap Υ F x) (upsilonMap Υ F y) :=
  ⟨fun i hi ↦ hF (hxy.comp_of_preserving ((hΥ i).1 hi)),
    fun i hi ↦ hF (hxy.comp_of_reversing ((hΥ i).2 hi))⟩

/-- On a nonempty index type `ι`, `fun _ ↦ c` is a `Υ`-fixed point of `F` iff
`F (fun _ ↦ c) = c`. -/
theorem isUpsilonFixedPoint_const_iff [Nonempty ι] {Υ : ι → ι → ι} {F : (ι → X) → X} {c : X} :
    IsUpsilonFixedPoint Υ F (fun _ ↦ c) ↔ F (fun _ ↦ c) = c :=
  ⟨fun h ↦ h (Classical.arbitrary ι), fun h _ ↦ h⟩

end UpsilonFixedPoint

section MaximumMetric

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- Precomposition with `σ : ι → ι` is nonexpansive for the maximum metric on `ι → X`. -/
theorem dist_comp_le (σ : ι → ι) (x y : ι → X) : dist (x ∘ σ) (y ∘ σ) ≤ dist x y :=
  (dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist x y (σ i)

/-- On a finite nonempty index type `ι`, `dist x y` is attained at some coordinate `i : ι`. -/
theorem exists_dist_eq_pi_dist [Nonempty ι] (x y : ι → X) :
    ∃ i : ι, dist (x i) (y i) = dist x y := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, le_antisymm (by simpa [← h0] using dist_le_pi_dist x y i) (by simp [← h0])⟩
  · exact ((dist_pi_eq_iff hpos).mp rfl).1

/-- Precomposition with a surjective map `σ : ι → ι` preserves the maximum metric on
`ι → X`. -/
theorem dist_comp_of_surjective (σ : ι → ι) (hσ : Function.Surjective σ) (x y : ι → X) :
    dist (x ∘ σ) (y ∘ σ) = dist x y := by
  refine le_antisymm (dist_comp_le σ x y) ?_
  rcases isEmpty_or_nonempty ι with h | _
  · exact (dist_pi_le_iff dist_nonneg).mpr h.elim
  · obtain ⟨i, hi⟩ := exists_dist_eq_pi_dist x y
    obtain ⟨j, rfl⟩ := hσ i
    rw [← hi]
    exact dist_le_pi_dist (x ∘ σ) (y ∘ σ) j

end MaximumMetric

section EvenCyclicShift

/-- The set of even indices in `Fin (2 * m)`. -/
@[expose] def evenIndexSet (m : ℕ) : Set (Fin (2 * m)) := {i | Even i.val}

/-- Unfolding identity for `evenIndexSet`. -/
theorem evenIndexSet_def (m : ℕ) : evenIndexSet m = {i : Fin (2 * m) | Even i.val} := rfl

/-- Membership characterization for `evenIndexSet`. -/
@[simp, grind =]
theorem mem_evenIndexSet_iff {m : ℕ} {i : Fin (2 * m)} : i ∈ evenIndexSet m ↔ Even i.val := Iff.rfl

/-- Cyclic shift on `Fin (2 * m)` shifting index `i` by `r` modulo `2 * m`. -/
@[expose] def cyclicShift (m : ℕ) (r i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(i.val + r.val) % (2 * m), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Unfolding identity for `cyclicShift`. -/
theorem cyclicShift_def (m : ℕ) (r i : Fin (2 * m)) :
    cyclicShift m r i =
      ⟨(i.val + r.val) % (2 * m), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ :=
  rfl

/-- Value of `cyclicShift m r i` in `ℕ`. -/
@[simp, grind =]
theorem cyclicShift_val (m : ℕ) (r i : Fin (2 * m)) :
    (cyclicShift m r i).val = (i.val + r.val) % (2 * m) := rfl

/-- Shifting by `0` is the identity on `Fin (2 * m)`. -/
@[simp, grind =]
theorem cyclicShift_zero (m : ℕ) [NeZero (2 * m)] (i : Fin (2 * m)) :
    cyclicShift m 0 i = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

/-- Evaluating `cyclicShift m r` at `0` yields `r`. -/
@[simp, grind =]
theorem cyclicShift_apply_zero (m : ℕ) [NeZero (2 * m)] (r : Fin (2 * m)) :
    cyclicShift m r 0 = r := Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt])

/-- Composition law for `cyclicShift`: shifting by `s` then `r` equals shifting by
`cyclicShift m r s`. -/
theorem cyclicShift_comp_cyclicShift (m : ℕ) (r s i : Fin (2 * m)) :
    cyclicShift m r (cyclicShift m s i) = cyclicShift m (cyclicShift m r s) i :=
  Fin.ext (by simp only [cyclicShift_val, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

/-- `cyclicShift m` is compatible with `evenIndexSet m` on `Fin (2 * m)`. -/
theorem isPartitionCompatible_cyclicShift (m : ℕ) :
    IsPartitionCompatible (evenIndexSet m) (cyclicShift m) := by
  rw [isPartitionCompatible_iff_mem_iff]
  intro r i
  simp only [mem_evenIndexSet_iff, cyclicShift_val]
  rw [Nat.even_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m), ← Nat.even_iff, Nat.even_add]
  exact Iff.comm

/-- Cyclic shifts preserve the set of `cyclicShift m`-fixed points of `F`. -/
theorem isUpsilonFixedPoint_cyclicShift_shift {X : Type*} {m : ℕ}
    {F : (Fin (2 * m) → X) → X} {x : Fin (2 * m) → X}
    (hx : IsUpsilonFixedPoint (cyclicShift m) F x) (r : Fin (2 * m)) :
    IsUpsilonFixedPoint (cyclicShift m) F (x ∘ cyclicShift m r) := by
  intro i
  have hcomp : (x ∘ cyclicShift m r) ∘ cyclicShift m i = x ∘ cyclicShift m (cyclicShift m r i) :=
    funext fun j ↦ congrArg x (cyclicShift_comp_cyclicShift m r i j)
  rw [hcomp]
  exact hx (cyclicShift m r i)

/-- A unique `cyclicShift m`-fixed point of `F` is constant across all coordinates of
`Fin (2 * m)`. -/
theorem eq_of_isUpsilonFixedPoint_cyclicShift_unique {X : Type*} {m : ℕ}
    {F : (Fin (2 * m) → X) → X} {x : Fin (2 * m) → X}
    (hx : IsUpsilonFixedPoint (cyclicShift m) F x)
    (huniq : ∀ y, IsUpsilonFixedPoint (cyclicShift m) F y → y = x)
    (i j : Fin (2 * m)) : x i = x j := by
  have hm : 0 < 2 * m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hne : NeZero (2 * m) := ⟨hm.ne'⟩
  have hconst : ∀ r : Fin (2 * m), x r = x 0 := fun r ↦ by
    have heq : x ∘ cyclicShift m r = x :=
      huniq (x ∘ cyclicShift m r) (isUpsilonFixedPoint_cyclicShift_shift hx r)
    simpa [Function.comp_apply] using congrFun heq 0
  exact (hconst i).trans (hconst j).symm

/-- For `0 < m`, existence and uniqueness of a `cyclicShift m`-fixed point of `F` implies
existence and uniqueness of a diagonal fixed point `c` satisfying `F (fun _ ↦ c) = c`. -/
theorem existsUnique_diag_of_existsUnique_cyclicShift {X : Type*} {m : ℕ}
    {F : (Fin (2 * m) → X) → X} (hm : 0 < m)
    (hex : ∃! x : Fin (2 * m) → X, IsUpsilonFixedPoint (cyclicShift m) F x) :
    ∃! c : X, F (fun _ ↦ c) = c := by
  have h2m : 0 < 2 * m := by omega
  have hne : NeZero (2 * m) := ⟨h2m.ne'⟩
  have hnon : Nonempty (Fin (2 * m)) := ⟨0⟩
  rcases hex with ⟨x, hx, huniq⟩
  have hx_const : x = fun _ ↦ x 0 :=
    funext fun i ↦ eq_of_isUpsilonFixedPoint_cyclicShift_unique hx huniq i 0
  refine ⟨x 0, isUpsilonFixedPoint_const_iff.mp (hx_const ▸ hx), fun c hc ↦ ?_⟩
  exact congrFun (huniq (fun _ ↦ c) (isUpsilonFixedPoint_const_iff.mpr hc)) 0

end EvenCyclicShift

section IntendedDomainWitnesses

/-- Positive and negative intended-domain witnesses for `IsPartitionMixedMonotone` on
`Fin 2 → ℝ` with `A = {0}`. -/
private theorem exists_isPartitionMixedMonotone_and_not_isPartitionMixedMonotone :
    (∃ F : (Fin 2 → ℝ) → ℝ, IsPartitionMixedMonotone ({0} : Set (Fin 2)) F) ∧
      (∃ G : (Fin 2 → ℝ) → ℝ, ¬ IsPartitionMixedMonotone ({0} : Set (Fin 2)) G) := by
  refine ⟨⟨fun x ↦ (x 0 - x 1) / 2, ?_⟩, ⟨fun x ↦ (x 0 + x 1) / 2, ?_⟩⟩
  · intro x y hxy
    have h0 : x 0 ≤ y 0 := hxy.le_of_mem (Set.mem_singleton 0)
    have h1 : y 1 ≤ x 1 := hxy.ge_of_notMem (by simp)
    linarith
  · intro hG
    let x : Fin 2 → ℝ := fun _ ↦ 0
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1
    have hxy : PartitionLe ({0} : Set (Fin 2)) x y := by
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
        subst hi0; simp [x, y]
      · have hi0 : i ≠ 0 := by simpa using hi
        simp [x, y, hi0]
    have hle := hG hxy
    simp [x, y] at hle
    linarith

/-- Positive and negative intended-domain witnesses for `IsPartitionCompatible` on `Fin 2` with
`A = evenIndexSet 1`. -/
private theorem exists_isPartitionCompatible_and_not_isPartitionCompatible :
    (∃ Υ : Fin (2 * 1) → Fin (2 * 1) → Fin (2 * 1),
        IsPartitionCompatible (evenIndexSet 1) Υ) ∧
      (∃ Υ : Fin (2 * 1) → Fin (2 * 1) → Fin (2 * 1),
        ¬ IsPartitionCompatible (evenIndexSet 1) Υ) := by
  refine ⟨⟨cyclicShift 1, isPartitionCompatible_cyclicShift 1⟩, ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩⟩
  have h1 : (1 : Fin (2 * 1)) ∉ evenIndexSet 1 := by rw [mem_evenIndexSet_iff, Nat.even_iff]; decide
  have h0 : (0 : Fin (2 * 1)) ∈ evenIndexSet 1 := by rw [mem_evenIndexSet_iff, Nat.even_iff]; decide
  exact ((h 1).2 h1).1 0 h0 h0

/-- Positive (non-diagonal) and negative intended-domain witnesses for `IsUpsilonFixedPoint` on
`Fin 2 → ℝ` for `F x = (x 0 - x 1) / 2` and `cyclicShift 1`. -/
private theorem exists_isUpsilonFixedPoint_and_not_isUpsilonFixedPoint :
    ∃ F : (Fin (2 * 1) → ℝ) → ℝ,
      (∃ x : Fin (2 * 1) → ℝ, x 0 ≠ x 1 ∧ IsUpsilonFixedPoint (cyclicShift 1) F x) ∧
        (∃ y : Fin (2 * 1) → ℝ, ¬ IsUpsilonFixedPoint (cyclicShift 1) F y) := by
  refine ⟨fun x ↦ (x 0 - x 1) / 2,
    ⟨fun i ↦ if i = 0 then (1 : ℝ) else -1, by norm_num, ?_⟩,
    ⟨fun i ↦ if i = 0 then (1 : ℝ) else 0, fun hy ↦ ?_⟩⟩
  · rintro ⟨i, hi⟩
    match i with
    | 0 => norm_num [cyclicShift]
    | 1 => norm_num [cyclicShift]
    | _ + 2 => omega
  · have h0 := hy 0
    norm_num [cyclicShift] at h0

end IntendedDomainWitnesses

end PaperLib.MultidimensionalFixedPoint
