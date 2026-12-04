module

public import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# Self-Bounding Functions and Coordinate-Dropping Calculus

This module establishes the foundational coordinate-dropping map and the hierarchy of
self-bounding function classes on finite product domains `ι → α`, following Boucheron, Lugosi,
and Massart:

1. **Coordinate-dropping map (`PaperLib.ProbabilityTheory.dropCoord`)**:
   restriction of a configuration `x : ι → α` to `{j : ι // j ≠ i}` on an arbitrary index type `ι`
   (without requiring `[DecidableEq ι]`), together with a complete `@[simp, grind =]` API covering
   `Function.update`, coordinate reindexing via `Equiv.piCongrLeft`, and the canonical equivalence
   `PaperLib.ProbabilityTheory.dropCoordFinEquiv` identifying `dropCoord p x` with
   `Fin.removeNth p x` on `Fin (n + 1)`.
2. **Self-bounding predicate hierarchy**:
   - `PaperLib.ProbabilityTheory.IsSelfBounding`: standard `(1, 0)`-self-bounding functions
     satisfying `0 ≤ f x - g i (dropCoord i x) ≤ 1` and
     `∑ i, (f x - g i (dropCoord i x)) ≤ f x`.
   - `PaperLib.ProbabilityTheory.IsABSelfBounding`: affine `(a, b)`-self-bounding functions with
     `0 ≤ a`, `0 ≤ b`, `0 ≤ f x - g i (dropCoord i x) ≤ 1`, and
     `∑ i, (f x - g i (dropCoord i x)) ≤ a * f x + b`.
   - `PaperLib.ProbabilityTheory.IsWeaklySelfBounding`: bounded-increment weakly
     `(a, b)`-self-bounding functions replacing the linear sum condition by
     `∑ i, (f x - g i (dropCoord i x)) ^ 2 ≤ a * f x + b`.
   - `PaperLib.ProbabilityTheory.IsNonnegDiffWeaklySelfBounding`: general weakly
     `(a, b)`-self-bounding functions dropping the upper increment bound `≤ 1` (retaining
     `0 ≤ f x - g i (dropCoord i x)`).
   We provide `_def` / `@[grind =]` `_iff` characterizations, the implication chain, monotonicity
   in `(a, b)`, nonnegativity criteria, `HasBoundedDifferences f (fun _ ↦ 1)` deductions, and
   `Equiv.piCongrLeft` transport.
3. **Canonical unit-interval instances and separation witnesses**:
   coordinate sums and sample means on `ι → Set.Icc (0 : ℝ) 1` (including the sharp
   `(1 / Fintype.card ι, 0)`-weakly self-bounding property of the empirical mean), together with
   explicit counterexamples separating every level of the hierarchy and failing self-boundedness.

## Main declarations

* `PaperLib.ProbabilityTheory.dropCoord`, `PaperLib.ProbabilityTheory.dropCoord_def`,
  `PaperLib.ProbabilityTheory.dropCoordIndexEquiv`, `PaperLib.ProbabilityTheory.dropCoordFinEquiv`
* `PaperLib.ProbabilityTheory.IsSelfBounding`, `PaperLib.ProbabilityTheory.IsABSelfBounding`,
  `PaperLib.ProbabilityTheory.IsWeaklySelfBounding`,
  `PaperLib.ProbabilityTheory.IsNonnegDiffWeaklySelfBounding`
* `PaperLib.ProbabilityTheory.IsSelfBounding.to_isABSelfBounding`,
  `PaperLib.ProbabilityTheory.IsABSelfBounding.to_isWeaklySelfBounding`,
  `PaperLib.ProbabilityTheory.IsWeaklySelfBounding.to_isNonnegDiffWeaklySelfBounding`
* `PaperLib.ProbabilityTheory.IsSelfBounding.nonneg`,
  `PaperLib.ProbabilityTheory.IsABSelfBounding.nonneg_of_zero`,
  `PaperLib.ProbabilityTheory.IsWeaklySelfBounding.nonneg_of_zero`,
  `PaperLib.ProbabilityTheory.IsNonnegDiffWeaklySelfBounding.nonneg_of_zero`
* `PaperLib.ProbabilityTheory.IsSelfBounding.hasBoundedDifferences`,
  `PaperLib.ProbabilityTheory.IsABSelfBounding.hasBoundedDifferences`,
  `PaperLib.ProbabilityTheory.IsWeaklySelfBounding.hasBoundedDifferences`
* `PaperLib.ProbabilityTheory.isSelfBounding_sum_Icc`,
  `PaperLib.ProbabilityTheory.isABSelfBounding_sum_Icc`,
  `PaperLib.ProbabilityTheory.isSelfBounding_sampleMean_Icc`,
  `PaperLib.ProbabilityTheory.isWeaklySelfBounding_sampleMean_Icc`
* `PaperLib.ProbabilityTheory.not_isNonnegDiffWeaklySelfBounding_two_mul_finTwo`,
  `PaperLib.ProbabilityTheory.not_isWeaklySelfBounding_two_mul_finTwo`,
  `PaperLib.ProbabilityTheory.isNonnegDiffWeaklySelfBounding_two_mul_Icc_finTwo`,
  `PaperLib.ProbabilityTheory.not_isWeaklySelfBounding_two_mul_Icc_finTwo`,
  `PaperLib.ProbabilityTheory.not_isABSelfBounding_sampleMean_Icc_finTwo`,
  `PaperLib.ProbabilityTheory.isABSelfBounding_xor_finTwo`,
  `PaperLib.ProbabilityTheory.not_isSelfBounding_xor_finTwo`
-/

public section

open scoped BigOperators
open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Coordinate-Dropping Map and Equivalence Transport -/

section DropCoord

variable {ι κ α : Type*}

/-- Drop the `i`-th coordinate of a configuration `x : ι → α`, restricting `x` to
`{j : ι // j ≠ i}`. -/
def dropCoord (i : ι) (x : ι → α) : {j : ι // j ≠ i} → α :=
  fun j ↦ x j.1

/-- Definitional unfolding of `dropCoord`. -/
lemma dropCoord_def (i : ι) (x : ι → α) :
    dropCoord i x = fun j ↦ x j.1 := by
  rfl

/-- Pointwise evaluation of `dropCoord`. -/
@[simp, grind =]
lemma dropCoord_apply (i : ι) (x : ι → α) (j : {j : ι // j ≠ i}) :
    dropCoord i x j = x j.1 := by
  rfl

/-- Dropping any coordinate from a constant configuration yields a constant function. -/
@[simp]
lemma dropCoord_const (i : ι) (a : α) :
    dropCoord i (fun _ ↦ a) = fun _ ↦ a := by
  rfl

/-- Two configurations have equal `dropCoord i` images if and only if they agree on all
`j ≠ i`. -/
theorem dropCoord_eq_iff {i : ι} {x x' : ι → α} :
    dropCoord i x = dropCoord i x' ↔ ∀ j, j ≠ i → x j = x' j :=
  ⟨fun h j hj ↦ congrFun h ⟨j, hj⟩, fun h ↦ funext fun j ↦ h j.1 j.2⟩

/-- Two configurations agreeing on `dropCoord i` and at `i` are equal. -/
theorem eq_of_dropCoord_eq_of_apply_eq {i : ι} {x x' : ι → α}
    (hd : dropCoord i x = dropCoord i x') (hi : x i = x' i) : x = x' := by
  classical
  funext j
  by_cases hj : j = i
  · exact hj ▸ hi
  · exact (dropCoord_eq_iff.mp hd) j hj

/-- Updating a configuration at coordinate `i` does not change `dropCoord i`. -/
@[simp, grind =]
lemma dropCoord_update_self [DecidableEq ι] (i : ι) (x : ι → α) (y : α) :
    dropCoord i (Function.update x i y) = dropCoord i x := by
  funext j
  simp [Function.update_of_ne j.2]

/-- Updating a configuration at a coordinate `k ≠ i` updates `dropCoord i` at `⟨k, hk⟩`. -/
lemma dropCoord_update_of_ne [DecidableEq ι] (i : ι) {k : ι} (hk : k ≠ i) (x : ι → α) (y : α) :
    dropCoord i (Function.update x k y) = Function.update (dropCoord i x) ⟨k, hk⟩ y := by
  funext j
  rcases eq_or_ne j ⟨k, hk⟩ with rfl | hjk
  · simp
  · have hj1 : j.1 ≠ k := fun h ↦ hjk (Subtype.ext h)
    simp [Function.update_of_ne hj1, Function.update_of_ne hjk]

/-- Updating a configuration at a subtype coordinate `k : {j : ι // j ≠ i}` updates `dropCoord i`
at `k`. -/
@[simp, grind =]
lemma dropCoord_update_coe [DecidableEq ι] (i : ι) (k : {j : ι // j ≠ i}) (x : ι → α) (y : α) :
    dropCoord i (Function.update x k.1 y) = Function.update (dropCoord i x) k y :=
  dropCoord_update_of_ne i k.2 x y

/-- Equivalence on deleted-coordinate index sets `{l : κ // l ≠ k} ≃ {j : ι // j ≠ e k}` induced
by a bijection `e : κ ≃ ι`. -/
def dropCoordIndexEquiv (e : κ ≃ ι) (k : κ) : {l : κ // l ≠ k} ≃ {j : ι // j ≠ e k} :=
  e.subtypeEquiv (fun _ ↦ not_congr e.apply_eq_iff_eq.symm)

/-- Definitional unfolding of `dropCoordIndexEquiv`. -/
lemma dropCoordIndexEquiv_def (e : κ ≃ ι) (k : κ) :
    dropCoordIndexEquiv e k = e.subtypeEquiv (fun _ ↦ not_congr e.apply_eq_iff_eq.symm) := by
  rfl

/-- Forward application of `dropCoordIndexEquiv`. -/
@[simp, grind =]
lemma dropCoordIndexEquiv_apply (e : κ ≃ ι) (k : κ) (l : {l : κ // l ≠ k}) :
    dropCoordIndexEquiv e k l = ⟨e l.1, e.injective.ne l.2⟩ := by
  rfl

/-- Inverse application of `dropCoordIndexEquiv`. -/
@[simp, grind =]
lemma dropCoordIndexEquiv_symm_apply (e : κ ≃ ι) (k : κ) (j : {j : ι // j ≠ e k}) :
    (dropCoordIndexEquiv e k).symm j = ⟨e.symm j.1, (not_congr e.symm_apply_eq).mpr j.2⟩ := by
  rfl

/-- Coordinate dropping commutes with `Equiv.piCongrLeft` via `dropCoordIndexEquiv`. -/
@[simp, grind =]
theorem dropCoord_piCongrLeft (e : κ ≃ ι) (k : κ) (y : κ → α) :
    dropCoord (e k) (Equiv.piCongrLeft (fun _ ↦ α) e y) =
      Equiv.piCongrLeft (fun _ ↦ α) (dropCoordIndexEquiv e k) (dropCoord k y) := by
  funext j
  obtain ⟨l, rfl⟩ := (dropCoordIndexEquiv e k).surjective j
  rw [Equiv.piCongrLeft_apply_apply, dropCoord_apply, dropCoord_apply, dropCoordIndexEquiv_apply,
    Equiv.piCongrLeft_apply_apply]

/-- Coordinate dropping commutes with `(Equiv.piCongrLeft _ e).symm` via
`dropCoordIndexEquiv`. -/
@[simp, grind =]
theorem dropCoord_piCongrLeft_symm (e : κ ≃ ι) (k : κ) (x : ι → α) :
    dropCoord k ((Equiv.piCongrLeft (fun _ ↦ α) e).symm x) =
      (Equiv.piCongrLeft (fun _ ↦ α) (dropCoordIndexEquiv e k)).symm (dropCoord (e k) x) := by
  funext l
  rw [Equiv.piCongrLeft_symm_apply, dropCoord_apply, dropCoord_apply,
    Equiv.piCongrLeft_symm_apply, dropCoordIndexEquiv_apply]

/-- Canonical equivalence `(Fin n → α) ≃ ({j : Fin (n + 1) // j ≠ p} → α)` identifying
`Fin.removeNth` tuples with `dropCoord` configurations on `Fin (n + 1)`. -/
def dropCoordFinEquiv (α : Type*) {n : ℕ} (p : Fin (n + 1)) :
    (Fin n → α) ≃ ({j : Fin (n + 1) // j ≠ p} → α) :=
  Equiv.piCongrLeft (fun _ ↦ α) (finSuccAboveEquiv p)

/-- Definitional unfolding of `dropCoordFinEquiv`. -/
lemma dropCoordFinEquiv_def (α : Type*) {n : ℕ} (p : Fin (n + 1)) :
    dropCoordFinEquiv α p = Equiv.piCongrLeft (fun _ ↦ α) (finSuccAboveEquiv p) := by
  rfl

/-- Evaluation of `dropCoordFinEquiv` at `finSuccAboveEquiv p i`. -/
@[simp, grind =]
lemma dropCoordFinEquiv_apply_finSuccAboveEquiv {n : ℕ} (p : Fin (n + 1)) (u : Fin n → α)
    (i : Fin n) :
    dropCoordFinEquiv α p u (finSuccAboveEquiv p i) = u i :=
  Equiv.piCongrLeft_apply_apply (fun _ ↦ α) (finSuccAboveEquiv p) u i

/-- Inverse evaluation of `dropCoordFinEquiv`. -/
@[simp, grind =]
lemma dropCoordFinEquiv_symm_apply {n : ℕ} (p : Fin (n + 1))
    (v : {j : Fin (n + 1) // j ≠ p} → α) (i : Fin n) :
    (dropCoordFinEquiv α p).symm v i = v (finSuccAboveEquiv p i) :=
  Equiv.piCongrLeft_symm_apply (fun _ ↦ α) (finSuccAboveEquiv p) v i

/-- `dropCoordFinEquiv` sends `p.removeNth x` to `dropCoord p x`. -/
@[simp, grind =]
theorem dropCoordFinEquiv_removeNth {n : ℕ} (p : Fin (n + 1)) (x : Fin (n + 1) → α) :
    dropCoordFinEquiv α p (p.removeNth x) = dropCoord p x := by
  funext j
  obtain ⟨i, rfl⟩ := (finSuccAboveEquiv p).surjective j
  rw [dropCoordFinEquiv_apply_finSuccAboveEquiv, dropCoord_apply, Fin.removeNth_apply,
    finSuccAboveEquiv_apply]

/-- `(dropCoordFinEquiv α p).symm` sends `dropCoord p x` to `p.removeNth x`. -/
@[simp, grind =]
theorem dropCoordFinEquiv_symm_dropCoord {n : ℕ} (p : Fin (n + 1)) (x : Fin (n + 1) → α) :
    (dropCoordFinEquiv α p).symm (dropCoord p x) = p.removeNth x := by
  funext i
  rw [dropCoordFinEquiv_symm_apply, dropCoord_apply, Fin.removeNth_apply, finSuccAboveEquiv_apply]

/-- Composing `dropCoord p x` with `finSuccAboveEquiv p` recovers `p.removeNth x`. -/
@[simp, grind =]
theorem dropCoord_comp_finSuccAboveEquiv {n : ℕ} (p : Fin (n + 1)) (x : Fin (n + 1) → α) :
    dropCoord p x ∘ finSuccAboveEquiv p = p.removeNth x := by
  funext i
  rw [Function.comp_apply, dropCoord_apply, finSuccAboveEquiv_apply, Fin.removeNth_apply]

/-- Pointwise evaluation of `dropCoord p x` at `finSuccAboveEquiv p i` equals `p.removeNth x i`. -/
@[grind =]
lemma dropCoord_finSuccAboveEquiv {n : ℕ} (p : Fin (n + 1)) (x : Fin (n + 1) → α) (i : Fin n) :
    dropCoord p x (finSuccAboveEquiv p i) = p.removeNth x i := by
  rw [dropCoord_apply, finSuccAboveEquiv_apply, Fin.removeNth_apply]

/-- Dropping coordinate `p` after `Fin.insertNth p y u` recovers `dropCoordFinEquiv α p u`. -/
@[simp, grind =]
theorem dropCoord_insertNth {n : ℕ} (p : Fin (n + 1)) (y : α) (u : Fin n → α) :
    dropCoord p (p.insertNth y u) = dropCoordFinEquiv α p u := by
  rw [← dropCoordFinEquiv_removeNth p (p.insertNth y u), Fin.removeNth_insertNth]

end DropCoord

/-! ### 2. Self-Bounding Predicates, Hierarchy, Monotonicity, and Bounded Differences -/

section Predicates

variable {ι α : Type*} [Fintype ι]

/-- A real-valued function `f` on `ι → α` is **self-bounding** if there exist coordinate-dropping
approximations `g i : ({j : ι // j ≠ i} → α) → ℝ` such that `0 ≤ f x - g i (dropCoord i x) ≤ 1`
for all `x, i` and `∑ i, (f x - g i (dropCoord i x)) ≤ f x` for all `x`. -/
def IsSelfBounding (f : (ι → α) → ℝ) : Prop :=
  ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
    (∀ x i, 0 ≤ f x - g i (dropCoord i x) ∧ f x - g i (dropCoord i x) ≤ 1) ∧
      ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ≤ f x

/-- Definitional unfolding of `IsSelfBounding`. -/
lemma isSelfBounding_def (f : (ι → α) → ℝ) :
    IsSelfBounding f ↔
      ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
        (∀ x i, 0 ≤ f x - g i (dropCoord i x) ∧ f x - g i (dropCoord i x) ≤ 1) ∧
          ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ≤ f x := Iff.rfl

/-- Unfolding characterization of `IsSelfBounding`. -/
@[grind =]
theorem isSelfBounding_iff {f : (ι → α) → ℝ} :
    IsSelfBounding f ↔
      ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
        (∀ x i, 0 ≤ f x - g i (dropCoord i x) ∧ f x - g i (dropCoord i x) ≤ 1) ∧
          ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ≤ f x := Iff.rfl

/-- A real-valued function `f` on `ι → α` is **`(a, b)`-self-bounding** if `0 ≤ a`, `0 ≤ b`, and
there exist coordinate-dropping approximations `g i` satisfying `0 ≤ f x - g i (dropCoord i x) ≤ 1`
for all `x, i` and `∑ i, (f x - g i (dropCoord i x)) ≤ a * f x + b` for all `x`. -/
def IsABSelfBounding (f : (ι → α) → ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧
    ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
      (∀ x i, 0 ≤ f x - g i (dropCoord i x) ∧ f x - g i (dropCoord i x) ≤ 1) ∧
        ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ≤ a * f x + b

/-- Definitional unfolding of `IsABSelfBounding`. -/
lemma isABSelfBounding_def (f : (ι → α) → ℝ) (a b : ℝ) :
    IsABSelfBounding f a b ↔
      0 ≤ a ∧ 0 ≤ b ∧
        ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
          (∀ x i, 0 ≤ f x - g i (dropCoord i x) ∧ f x - g i (dropCoord i x) ≤ 1) ∧
            ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ≤ a * f x + b := Iff.rfl

/-- Unfolding characterization of `IsABSelfBounding`. -/
@[grind =]
theorem isABSelfBounding_iff {f : (ι → α) → ℝ} {a b : ℝ} :
    IsABSelfBounding f a b ↔
      0 ≤ a ∧ 0 ≤ b ∧
        ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
          (∀ x i, 0 ≤ f x - g i (dropCoord i x) ∧ f x - g i (dropCoord i x) ≤ 1) ∧
            ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ≤ a * f x + b := Iff.rfl

/-- A real-valued function `f` on `ι → α` is **weakly `(a, b)`-self-bounding** (with unit-bounded
increments) if `0 ≤ a`, `0 ≤ b`, and there exist `g i` such that
`0 ≤ f x - g i (dropCoord i x) ≤ 1` for all `x, i` and
`∑ i, (f x - g i (dropCoord i x)) ^ 2 ≤ a * f x + b` for all `x`. -/
def IsWeaklySelfBounding (f : (ι → α) → ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧
    ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
      (∀ x i, 0 ≤ f x - g i (dropCoord i x) ∧ f x - g i (dropCoord i x) ≤ 1) ∧
        ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ^ 2 ≤ a * f x + b

/-- Definitional unfolding of `IsWeaklySelfBounding`. -/
lemma isWeaklySelfBounding_def (f : (ι → α) → ℝ) (a b : ℝ) :
    IsWeaklySelfBounding f a b ↔
      0 ≤ a ∧ 0 ≤ b ∧
        ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
          (∀ x i, 0 ≤ f x - g i (dropCoord i x) ∧ f x - g i (dropCoord i x) ≤ 1) ∧
            ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ^ 2 ≤ a * f x + b := Iff.rfl

/-- Unfolding characterization of `IsWeaklySelfBounding`. -/
@[grind =]
theorem isWeaklySelfBounding_iff {f : (ι → α) → ℝ} {a b : ℝ} :
    IsWeaklySelfBounding f a b ↔
      0 ≤ a ∧ 0 ≤ b ∧
        ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
          (∀ x i, 0 ≤ f x - g i (dropCoord i x) ∧ f x - g i (dropCoord i x) ≤ 1) ∧
            ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ^ 2 ≤ a * f x + b := Iff.rfl

/-- A real-valued function `f` on `ι → α` satisfies the **nonnegative-difference weakly
`(a, b)`-self-bounding** condition if `0 ≤ a`, `0 ≤ b`, and there exist `g i` such that
`0 ≤ f x - g i (dropCoord i x)` for all `x, i` and
`∑ i, (f x - g i (dropCoord i x)) ^ 2 ≤ a * f x + b` for all `x`. -/
def IsNonnegDiffWeaklySelfBounding (f : (ι → α) → ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧
    ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
      (∀ x i, 0 ≤ f x - g i (dropCoord i x)) ∧
        ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ^ 2 ≤ a * f x + b

/-- Definitional unfolding of `IsNonnegDiffWeaklySelfBounding`. -/
lemma isNonnegDiffWeaklySelfBounding_def (f : (ι → α) → ℝ) (a b : ℝ) :
    IsNonnegDiffWeaklySelfBounding f a b ↔
      0 ≤ a ∧ 0 ≤ b ∧
        ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
          (∀ x i, 0 ≤ f x - g i (dropCoord i x)) ∧
            ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ^ 2 ≤ a * f x + b := Iff.rfl

/-- Unfolding characterization of `IsNonnegDiffWeaklySelfBounding`. -/
@[grind =]
theorem isNonnegDiffWeaklySelfBounding_iff {f : (ι → α) → ℝ} {a b : ℝ} :
    IsNonnegDiffWeaklySelfBounding f a b ↔
      0 ≤ a ∧ 0 ≤ b ∧
        ∃ g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
          (∀ x i, 0 ≤ f x - g i (dropCoord i x)) ∧
            ∀ x, ∑ i : ι, (f x - g i (dropCoord i x)) ^ 2 ≤ a * f x + b := Iff.rfl

/-- Standard self-boundedness is equivalent to `(1, 0)`-self-boundedness. -/
theorem isSelfBounding_iff_isABSelfBounding_one_zero {f : (ι → α) → ℝ} :
    IsSelfBounding f ↔ IsABSelfBounding f 1 0 := by
  simp [isSelfBounding_iff, isABSelfBounding_iff, zero_le_one]

/-- Every self-bounding function is `(1, 0)`-self-bounding. -/
theorem IsSelfBounding.to_isABSelfBounding {f : (ι → α) → ℝ} (hf : IsSelfBounding f) :
    IsABSelfBounding f 1 0 :=
  isSelfBounding_iff_isABSelfBounding_one_zero.mp hf

/-- Every `(a, b)`-self-bounding function is weakly `(a, b)`-self-bounding. -/
theorem IsABSelfBounding.to_isWeaklySelfBounding {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsABSelfBounding f a b) : IsWeaklySelfBounding f a b := by
  rcases hf with ⟨ha, hb, g, hg_bdd, hg_sum⟩
  refine ⟨ha, hb, g, hg_bdd, fun x ↦ ?_⟩
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hg_sum x)
  have h01 := hg_bdd x i
  nlinarith [h01.1, h01.2]

/-- Every self-bounding function is weakly `(1, 0)`-self-bounding. -/
theorem IsSelfBounding.to_isWeaklySelfBounding {f : (ι → α) → ℝ} (hf : IsSelfBounding f) :
    IsWeaklySelfBounding f 1 0 :=
  hf.to_isABSelfBounding.to_isWeaklySelfBounding

/-- Weakening the `[0, 1]` increment bound to `0 ≤ f x - g i (dropCoord i x)` embeds
`IsWeaklySelfBounding` into `IsNonnegDiffWeaklySelfBounding`. -/
theorem IsWeaklySelfBounding.to_isNonnegDiffWeaklySelfBounding {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsWeaklySelfBounding f a b) : IsNonnegDiffWeaklySelfBounding f a b := by
  rcases hf with ⟨ha, hb, g, hg_bdd, hg_sum⟩
  exact ⟨ha, hb, g, fun x i ↦ (hg_bdd x i).1, hg_sum⟩

/-- Every `(a, b)`-self-bounding function satisfies `IsNonnegDiffWeaklySelfBounding f a b`. -/
theorem IsABSelfBounding.to_isNonnegDiffWeaklySelfBounding {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsABSelfBounding f a b) : IsNonnegDiffWeaklySelfBounding f a b :=
  hf.to_isWeaklySelfBounding.to_isNonnegDiffWeaklySelfBounding

/-- Every self-bounding function satisfies `IsNonnegDiffWeaklySelfBounding f 1 0`. -/
theorem IsSelfBounding.to_isNonnegDiffWeaklySelfBounding {f : (ι → α) → ℝ}
    (hf : IsSelfBounding f) : IsNonnegDiffWeaklySelfBounding f 1 0 :=
  hf.to_isWeaklySelfBounding.to_isNonnegDiffWeaklySelfBounding

/-- A self-bounding function is pointwise nonnegative. -/
theorem IsSelfBounding.nonneg {f : (ι → α) → ℝ} (hf : IsSelfBounding f) (x : ι → α) :
    0 ≤ f x := by
  rcases hf with ⟨g, hg_bdd, hg_sum⟩
  have hsum : 0 ≤ ∑ i : ι, (f x - g i (dropCoord i x)) :=
    Finset.sum_nonneg fun i _ ↦ (hg_bdd x i).1
  exact hsum.trans (hg_sum x)

/-- For any `IsNonnegDiffWeaklySelfBounding f a b`, `0 ≤ a * f x + b` holds pointwise. -/
theorem IsNonnegDiffWeaklySelfBounding.zero_le_mul_add {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsNonnegDiffWeaklySelfBounding f a b) (x : ι → α) : 0 ≤ a * f x + b := by
  rcases hf with ⟨_, _, g, _, hg_sum⟩
  exact (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans (hg_sum x)

/-- For any `IsNonnegDiffWeaklySelfBounding f a b` with `0 < a`, `-(b / a) ≤ f x` pointwise. -/
theorem IsNonnegDiffWeaklySelfBounding.neg_div_le {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsNonnegDiffWeaklySelfBounding f a b) (ha : 0 < a) (x : ι → α) : -(b / a) ≤ f x := by
  have h := hf.zero_le_mul_add x
  rw [neg_le_iff_add_nonneg]
  have hdiv : 0 ≤ (a * f x + b) / a := div_nonneg h ha.le
  have heq : (a * f x + b) / a = f x + b / a := by
    field_simp [ha.ne']
  linarith

/-- Any `IsNonnegDiffWeaklySelfBounding f a 0` function with `0 < a` is pointwise nonnegative. -/
theorem IsNonnegDiffWeaklySelfBounding.nonneg_of_zero {f : (ι → α) → ℝ} {a : ℝ}
    (hf : IsNonnegDiffWeaklySelfBounding f a 0) (ha : 0 < a) (x : ι → α) : 0 ≤ f x := by
  simpa using hf.neg_div_le ha x

/-- For any `IsWeaklySelfBounding f a b`, `0 ≤ a * f x + b` holds pointwise. -/
theorem IsWeaklySelfBounding.zero_le_mul_add {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsWeaklySelfBounding f a b) (x : ι → α) : 0 ≤ a * f x + b :=
  hf.to_isNonnegDiffWeaklySelfBounding.zero_le_mul_add x

/-- For any `IsWeaklySelfBounding f a b` with `0 < a`, `-(b / a) ≤ f x` pointwise. -/
theorem IsWeaklySelfBounding.neg_div_le {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsWeaklySelfBounding f a b) (ha : 0 < a) (x : ι → α) : -(b / a) ≤ f x :=
  hf.to_isNonnegDiffWeaklySelfBounding.neg_div_le ha x

/-- Any `IsWeaklySelfBounding f a 0` function with `0 < a` is pointwise nonnegative. -/
theorem IsWeaklySelfBounding.nonneg_of_zero {f : (ι → α) → ℝ} {a : ℝ}
    (hf : IsWeaklySelfBounding f a 0) (ha : 0 < a) (x : ι → α) : 0 ≤ f x :=
  hf.to_isNonnegDiffWeaklySelfBounding.nonneg_of_zero ha x

/-- For any `IsABSelfBounding f a b`, `0 ≤ a * f x + b` holds pointwise. -/
theorem IsABSelfBounding.zero_le_mul_add {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsABSelfBounding f a b) (x : ι → α) : 0 ≤ a * f x + b :=
  hf.to_isWeaklySelfBounding.zero_le_mul_add x

/-- For any `IsABSelfBounding f a b` with `0 < a`, `-(b / a) ≤ f x` pointwise. -/
theorem IsABSelfBounding.neg_div_le {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsABSelfBounding f a b) (ha : 0 < a) (x : ι → α) : -(b / a) ≤ f x :=
  hf.to_isWeaklySelfBounding.neg_div_le ha x

/-- Any `IsABSelfBounding f a 0` function with `0 < a` is pointwise nonnegative. -/
theorem IsABSelfBounding.nonneg_of_zero {f : (ι → α) → ℝ} {a : ℝ}
    (hf : IsABSelfBounding f a 0) (ha : 0 < a) (x : ι → α) : 0 ≤ f x :=
  hf.to_isWeaklySelfBounding.nonneg_of_zero ha x

/-- Monotonicity of `IsABSelfBounding` in the offset parameter `b` alone. -/
theorem IsABSelfBounding.mono_right {f : (ι → α) → ℝ} {a b b' : ℝ}
    (hf : IsABSelfBounding f a b) (hb : b ≤ b') : IsABSelfBounding f a b' := by
  rcases hf with ⟨ha, hb0, g, hg_bdd, hg_sum⟩
  exact ⟨ha, hb0.trans hb, g, hg_bdd, fun x ↦ (hg_sum x).trans (by linarith)⟩

/-- Monotonicity of `IsABSelfBounding` in `(a, b)` when `f` is pointwise nonnegative. -/
theorem IsABSelfBounding.mono {f : (ι → α) → ℝ} {a b a' b' : ℝ}
    (hf : IsABSelfBounding f a b) (ha : a ≤ a') (hb : b ≤ b') (hf0 : ∀ x, 0 ≤ f x) :
    IsABSelfBounding f a' b' := by
  rcases hf with ⟨ha0, hb0, g, hg_bdd, hg_sum⟩
  refine ⟨ha0.trans ha, hb0.trans hb, g, hg_bdd, fun x ↦ (hg_sum x).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right ha (hf0 x)) hb

/-- Monotonicity of `IsWeaklySelfBounding` in the offset parameter `b` alone. -/
theorem IsWeaklySelfBounding.mono_right {f : (ι → α) → ℝ} {a b b' : ℝ}
    (hf : IsWeaklySelfBounding f a b) (hb : b ≤ b') : IsWeaklySelfBounding f a b' := by
  rcases hf with ⟨ha, hb0, g, hg_bdd, hg_sum⟩
  exact ⟨ha, hb0.trans hb, g, hg_bdd, fun x ↦ (hg_sum x).trans (by linarith)⟩

/-- Monotonicity of `IsWeaklySelfBounding` in `(a, b)` when `f` is pointwise nonnegative. -/
theorem IsWeaklySelfBounding.mono {f : (ι → α) → ℝ} {a b a' b' : ℝ}
    (hf : IsWeaklySelfBounding f a b) (ha : a ≤ a') (hb : b ≤ b') (hf0 : ∀ x, 0 ≤ f x) :
    IsWeaklySelfBounding f a' b' := by
  rcases hf with ⟨ha0, hb0, g, hg_bdd, hg_sum⟩
  refine ⟨ha0.trans ha, hb0.trans hb, g, hg_bdd, fun x ↦ (hg_sum x).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right ha (hf0 x)) hb

/-- Monotonicity of `IsNonnegDiffWeaklySelfBounding` in the offset parameter `b` alone. -/
theorem IsNonnegDiffWeaklySelfBounding.mono_right {f : (ι → α) → ℝ} {a b b' : ℝ}
    (hf : IsNonnegDiffWeaklySelfBounding f a b) (hb : b ≤ b') :
    IsNonnegDiffWeaklySelfBounding f a b' := by
  rcases hf with ⟨ha, hb0, g, hg_bdd, hg_sum⟩
  exact ⟨ha, hb0.trans hb, g, hg_bdd, fun x ↦ (hg_sum x).trans (by linarith)⟩

/-- Monotonicity of `IsNonnegDiffWeaklySelfBounding` in `(a, b)` when `f` is pointwise
nonnegative. -/
theorem IsNonnegDiffWeaklySelfBounding.mono {f : (ι → α) → ℝ} {a b a' b' : ℝ}
    (hf : IsNonnegDiffWeaklySelfBounding f a b) (ha : a ≤ a') (hb : b ≤ b') (hf0 : ∀ x, 0 ≤ f x) :
    IsNonnegDiffWeaklySelfBounding f a' b' := by
  rcases hf with ⟨ha0, hb0, g, hg_bdd, hg_sum⟩
  refine ⟨ha0.trans ha, hb0.trans hb, g, hg_bdd, fun x ↦ (hg_sum x).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right ha (hf0 x)) hb

/-- Every weakly `(a, b)`-self-bounding function (with unit-bounded increments) has bounded
differences with coordinate constant `1`. -/
theorem IsWeaklySelfBounding.hasBoundedDifferences {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsWeaklySelfBounding f a b) :
    HasBoundedDifferences f (fun _ ↦ 1) := by
  rcases hf with ⟨_, _, g, hg_bdd, _⟩
  rw [hasBoundedDifferences_iff]
  intro i x x' hxx'
  have hdrop : dropCoord i x = dropCoord i x' := dropCoord_eq_iff.mpr hxx'
  have hx := hg_bdd x i
  have hx' := hg_bdd x' i
  rw [← hdrop] at hx'
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Every `(a, b)`-self-bounding function has bounded differences with coordinate constant `1`. -/
theorem IsABSelfBounding.hasBoundedDifferences {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsABSelfBounding f a b) :
    HasBoundedDifferences f (fun _ ↦ 1) :=
  hf.to_isWeaklySelfBounding.hasBoundedDifferences

/-- Every self-bounding function has bounded differences with coordinate constant `1`. -/
theorem IsSelfBounding.hasBoundedDifferences {f : (ι → α) → ℝ} (hf : IsSelfBounding f) :
    HasBoundedDifferences f (fun _ ↦ 1) :=
  hf.to_isABSelfBounding.hasBoundedDifferences

/-- Any nonnegative constant function on `ι → α` is self-bounding. -/
theorem isSelfBounding_const {c : ℝ} (hc : 0 ≤ c) :
    IsSelfBounding (fun _ : ι → α ↦ c) := by
  refine ⟨fun _ _ ↦ c, fun _ _ ↦ by simp, fun _ ↦ by simp [hc]⟩

/-- Adding a nonnegative constant preserves `IsSelfBounding`. -/
theorem IsSelfBounding.add_const {f : (ι → α) → ℝ} (hf : IsSelfBounding f) {c : ℝ} (hc : 0 ≤ c) :
    IsSelfBounding (fun x ↦ f x + c) := by
  rcases hf with ⟨g, hg_bdd, hg_sum⟩
  refine ⟨fun i u ↦ g i u + c, fun x i ↦ ?_, fun x ↦ ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using hg_bdd x i
  · simpa only [add_sub_add_right_eq_sub] using (hg_sum x).trans (by linarith)

end Predicates

section Transport

variable {ι κ α : Type*}

private def pullDropApprox (e : κ ≃ ι) (g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ) :
    ∀ k : κ, ({l : κ // l ≠ k} → α) → ℝ :=
  fun k u ↦ g (e k) (Equiv.piCongrLeft (fun _ ↦ α) (dropCoordIndexEquiv e k) u)

private lemma pullDropApprox_dropCoord (e : κ ≃ ι)
    (g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ) (y : κ → α) (k : κ) :
    pullDropApprox e g k (dropCoord k y) =
      g (e k) (dropCoord (e k) (Equiv.piCongrLeft (fun _ ↦ α) e y)) := by
  simp only [pullDropApprox, dropCoord_piCongrLeft]

private lemma piCongrLeft_comp_symm (e : κ ≃ ι) (x : ι → α) :
    Equiv.piCongrLeft (fun _ ↦ α) e (Equiv.piCongrLeft (fun _ ↦ α) e.symm x) = x := by
  funext i
  obtain ⟨k, rfl⟩ := e.surjective i
  rw [Equiv.piCongrLeft_apply_apply]
  conv_lhs => rw [← e.symm_apply_apply k, Equiv.piCongrLeft_apply_apply]

variable [Fintype ι] [Fintype κ]

private lemma sum_pullDropApprox_sub (e : κ ≃ ι) (f : (ι → α) → ℝ)
    (g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ) (y : κ → α) :
    ∑ k : κ, (f (Equiv.piCongrLeft (fun _ ↦ α) e y) - pullDropApprox e g k (dropCoord k y)) =
      ∑ i : ι, (f (Equiv.piCongrLeft (fun _ ↦ α) e y) -
        g i (dropCoord i (Equiv.piCongrLeft (fun _ ↦ α) e y))) := by
  simp_rw [pullDropApprox_dropCoord]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private lemma sum_pullDropApprox_sub_sq (e : κ ≃ ι) (f : (ι → α) → ℝ)
    (g : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ) (y : κ → α) :
    ∑ k : κ, (f (Equiv.piCongrLeft (fun _ ↦ α) e y) -
        pullDropApprox e g k (dropCoord k y)) ^ 2 =
      ∑ i : ι, (f (Equiv.piCongrLeft (fun _ ↦ α) e y) -
        g i (dropCoord i (Equiv.piCongrLeft (fun _ ↦ α) e y))) ^ 2 := by
  simp_rw [pullDropApprox_dropCoord]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Reindexing coordinates via `Equiv.piCongrLeft` preserves `IsSelfBounding`. -/
theorem IsSelfBounding.comp_piCongrLeft (e : κ ≃ ι) {f : (ι → α) → ℝ}
    (hf : IsSelfBounding f) :
    IsSelfBounding (fun y : κ → α ↦ f (Equiv.piCongrLeft (fun _ ↦ α) e y)) := by
  rcases hf with ⟨g, hg_bdd, hg_sum⟩
  refine ⟨pullDropApprox e g, fun y k ↦ ?_, fun y ↦ ?_⟩
  · rw [pullDropApprox_dropCoord]
    exact hg_bdd _ _
  · rw [sum_pullDropApprox_sub]
    exact hg_sum _

/-- Coordinate reindexing via `Equiv.piCongrLeft` preserves `IsSelfBounding` iff. -/
theorem isSelfBounding_comp_piCongrLeft_iff (e : κ ≃ ι) {f : (ι → α) → ℝ} :
    IsSelfBounding (fun y : κ → α ↦ f (Equiv.piCongrLeft (fun _ ↦ α) e y)) ↔
      IsSelfBounding f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_piCongrLeft e⟩
  simpa only [piCongrLeft_comp_symm] using h.comp_piCongrLeft e.symm

/-- Reindexing coordinates via `Equiv.piCongrLeft` preserves `IsABSelfBounding`. -/
theorem IsABSelfBounding.comp_piCongrLeft (e : κ ≃ ι) {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsABSelfBounding f a b) :
    IsABSelfBounding (fun y : κ → α ↦ f (Equiv.piCongrLeft (fun _ ↦ α) e y)) a b := by
  rcases hf with ⟨ha, hb, g, hg_bdd, hg_sum⟩
  refine ⟨ha, hb, pullDropApprox e g, fun y k ↦ ?_, fun y ↦ ?_⟩
  · rw [pullDropApprox_dropCoord]
    exact hg_bdd _ _
  · rw [sum_pullDropApprox_sub]
    exact hg_sum _

/-- Coordinate reindexing via `Equiv.piCongrLeft` preserves `IsABSelfBounding` iff. -/
theorem isABSelfBounding_comp_piCongrLeft_iff (e : κ ≃ ι) {f : (ι → α) → ℝ} {a b : ℝ} :
    IsABSelfBounding (fun y : κ → α ↦ f (Equiv.piCongrLeft (fun _ ↦ α) e y)) a b ↔
      IsABSelfBounding f a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_piCongrLeft e⟩
  simpa only [piCongrLeft_comp_symm] using h.comp_piCongrLeft e.symm

/-- Reindexing coordinates via `Equiv.piCongrLeft` preserves `IsWeaklySelfBounding`. -/
theorem IsWeaklySelfBounding.comp_piCongrLeft (e : κ ≃ ι) {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsWeaklySelfBounding f a b) :
    IsWeaklySelfBounding (fun y : κ → α ↦ f (Equiv.piCongrLeft (fun _ ↦ α) e y)) a b := by
  rcases hf with ⟨ha, hb, g, hg_bdd, hg_sum⟩
  refine ⟨ha, hb, pullDropApprox e g, fun y k ↦ ?_, fun y ↦ ?_⟩
  · rw [pullDropApprox_dropCoord]
    exact hg_bdd _ _
  · rw [sum_pullDropApprox_sub_sq]
    exact hg_sum _

/-- Coordinate reindexing via `Equiv.piCongrLeft` preserves `IsWeaklySelfBounding` iff. -/
theorem isWeaklySelfBounding_comp_piCongrLeft_iff (e : κ ≃ ι) {f : (ι → α) → ℝ} {a b : ℝ} :
    IsWeaklySelfBounding (fun y : κ → α ↦ f (Equiv.piCongrLeft (fun _ ↦ α) e y)) a b ↔
      IsWeaklySelfBounding f a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_piCongrLeft e⟩
  simpa only [piCongrLeft_comp_symm] using h.comp_piCongrLeft e.symm

/-- Reindexing coordinates via `Equiv.piCongrLeft` preserves
`IsNonnegDiffWeaklySelfBounding`. -/
theorem IsNonnegDiffWeaklySelfBounding.comp_piCongrLeft (e : κ ≃ ι) {f : (ι → α) → ℝ} {a b : ℝ}
    (hf : IsNonnegDiffWeaklySelfBounding f a b) :
    IsNonnegDiffWeaklySelfBounding
      (fun y : κ → α ↦ f (Equiv.piCongrLeft (fun _ ↦ α) e y)) a b := by
  rcases hf with ⟨ha, hb, g, hg_bdd, hg_sum⟩
  refine ⟨ha, hb, pullDropApprox e g, fun y k ↦ ?_, fun y ↦ ?_⟩
  · rw [pullDropApprox_dropCoord]
    exact hg_bdd _ _
  · rw [sum_pullDropApprox_sub_sq]
    exact hg_sum _

/-- Coordinate reindexing via `Equiv.piCongrLeft` preserves
`IsNonnegDiffWeaklySelfBounding` iff. -/
theorem isNonnegDiffWeaklySelfBounding_comp_piCongrLeft_iff (e : κ ≃ ι) {f : (ι → α) → ℝ}
    {a b : ℝ} :
    IsNonnegDiffWeaklySelfBounding (fun y : κ → α ↦ f (Equiv.piCongrLeft (fun _ ↦ α) e y)) a b ↔
      IsNonnegDiffWeaklySelfBounding f a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_piCongrLeft e⟩
  simpa only [piCongrLeft_comp_symm] using h.comp_piCongrLeft e.symm

end Transport

/-! ### 3. Canonical Unit-Interval Sum, Sample Mean, and Separation Witnesses -/

section InstancesAndWitnesses

private lemma sum_sub_dropCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) :
    (∑ j : ι, x j) - ∑ j : {j : ι // j ≠ i}, dropCoord i x j = x i := by
  have h1 : ∑ j : {j : ι // j ≠ i}, dropCoord i x j =
      ∑ j ∈ Finset.univ.erase i, x j := by
    symm
    exact Finset.sum_subtype (Finset.univ.erase i) (fun j ↦ by simp) x
  rw [h1, ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
  ring

private lemma sum_Icc_sub_dropCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Set.Icc (0 : ℝ) 1) (i : ι) :
    (∑ j : ι, (x j : ℝ)) - ∑ j : {j : ι // j ≠ i}, (dropCoord i x j).1 = (x i : ℝ) := by
  simpa only [dropCoord_apply] using sum_sub_dropCoord (fun j ↦ (x j : ℝ)) i

private lemma sampleMean_Icc_sub_dropCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Set.Icc (0 : ℝ) 1) (i : ι) :
    (∑ j : ι, (x j : ℝ)) / Fintype.card ι -
        (∑ j : {j : ι // j ≠ i}, (dropCoord i x j).1) / Fintype.card ι =
      (x i : ℝ) / Fintype.card ι := by
  rw [← sub_div, sum_Icc_sub_dropCoord]

private lemma sampleMean_Icc_coord_mem_Icc {ι : Type*} [Fintype ι]
    (hcard : 0 < Fintype.card ι) (x : ι → Set.Icc (0 : ℝ) 1) (i : ι) :
    0 ≤ (x i : ℝ) / Fintype.card ι ∧ (x i : ℝ) / Fintype.card ι ≤ 1 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
  have hge1 : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Nat.succ_le_of_lt hcard
  refine ⟨div_nonneg (x i).2.1 hpos.le, ?_⟩
  rw [div_le_one hpos]
  exact (x i).2.2.trans hge1

/-- The coordinate sum `x ↦ ∑ i, (x i : ℝ)` on `ι → Set.Icc (0 : ℝ) 1` is self-bounding. -/
theorem isSelfBounding_sum_Icc {ι : Type*} [Fintype ι] :
    IsSelfBounding (fun x : ι → Set.Icc (0 : ℝ) 1 ↦ ∑ i : ι, (x i : ℝ)) := by
  classical
  refine ⟨fun _ u ↦ ∑ j, (u j).1, fun x i ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [sum_Icc_sub_dropCoord]
    exact (x i).2
  · dsimp only
    rw [Finset.sum_congr rfl fun i _ ↦ sum_Icc_sub_dropCoord x i]

/-- The coordinate sum `x ↦ ∑ i, (x i : ℝ)` on `ι → Set.Icc (0 : ℝ) 1` is
`(1, 0)`-self-bounding. -/
theorem isABSelfBounding_sum_Icc {ι : Type*} [Fintype ι] :
    IsABSelfBounding (fun x : ι → Set.Icc (0 : ℝ) 1 ↦ ∑ i : ι, (x i : ℝ)) 1 0 :=
  isSelfBounding_sum_Icc.to_isABSelfBounding

/-- For `0 < Fintype.card ι`, the empirical mean `x ↦ (∑ i, (x i : ℝ)) / Fintype.card ι` on
`ι → Set.Icc (0 : ℝ) 1` is self-bounding. -/
theorem isSelfBounding_sampleMean_Icc {ι : Type*} [Fintype ι] (hcard : 0 < Fintype.card ι) :
    IsSelfBounding (fun x : ι → Set.Icc (0 : ℝ) 1 ↦
      (∑ i : ι, (x i : ℝ)) / Fintype.card ι) := by
  classical
  refine ⟨fun _ u ↦ (∑ j, (u j).1) / Fintype.card ι, fun x i ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [sampleMean_Icc_sub_dropCoord]
    exact sampleMean_Icc_coord_mem_Icc hcard x i
  · dsimp only
    rw [Finset.sum_congr rfl fun i _ ↦ sampleMean_Icc_sub_dropCoord x i, ← Finset.sum_div]

/-- For `0 < Fintype.card ι`, the empirical mean `x ↦ (∑ i, (x i : ℝ)) / Fintype.card ι` on
`ι → Set.Icc (0 : ℝ) 1` is weakly `(1 / Fintype.card ι, 0)`-self-bounding, reflecting the
`O(1 / n)` variance scaling of the sample mean. -/
theorem isWeaklySelfBounding_sampleMean_Icc {ι : Type*} [Fintype ι]
    (hcard : 0 < Fintype.card ι) :
    IsWeaklySelfBounding (fun x : ι → Set.Icc (0 : ℝ) 1 ↦
      (∑ i : ι, (x i : ℝ)) / Fintype.card ι) (1 / Fintype.card ι) 0 := by
  classical
  refine ⟨div_nonneg zero_le_one (Nat.cast_nonneg _), le_rfl,
    fun _ u ↦ (∑ j, (u j).1) / Fintype.card ι,
    fun x i ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [sampleMean_Icc_sub_dropCoord]
    exact sampleMean_Icc_coord_mem_Icc hcard x i
  · dsimp only
    rw [Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (sampleMean_Icc_sub_dropCoord x i)]
    calc
      ∑ i : ι, ((x i : ℝ) / Fintype.card ι) ^ 2
        ≤ ∑ i : ι, (x i : ℝ) / (Fintype.card ι : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [div_pow]
          exact div_le_div_of_nonneg_right
            (by nlinarith [(x i).2.1, (x i).2.2]) (sq_nonneg _)
      _ = (1 / Fintype.card ι) * ((∑ i : ι, (x i : ℝ)) / Fintype.card ι) + 0 := by
          rw [← Finset.sum_div]
          ring

/-- The linear coordinate multiple `x ↦ 2 * x 0` on `Fin 2 → ℝ` fails
`IsNonnegDiffWeaklySelfBounding` for all `(a, b)`. -/
theorem not_isNonnegDiffWeaklySelfBounding_two_mul_finTwo (a b : ℝ) :
    ¬ IsNonnegDiffWeaklySelfBounding (fun x : Fin 2 → ℝ ↦ 2 * x 0) a b := by
  rintro ⟨_, _, g, hg_nonneg, _⟩
  let x₀ : Fin 2 → ℝ := ![0, 0]
  let c : ℝ := g 0 (dropCoord 0 x₀)
  let x₁ : Fin 2 → ℝ := ![(c - 1) / 2, 0]
  have hdrop : dropCoord 0 x₁ = dropCoord 0 x₀ := by
    funext j
    fin_cases j
    rfl
  have h0 := hg_nonneg x₁ 0
  rw [hdrop] at h0
  change 0 ≤ 2 * ((c - 1) / 2) - c at h0
  linarith

/-- The linear coordinate multiple `x ↦ 2 * x 0` on `Fin 2 → ℝ` is not weakly
`(a, b)`-self-bounding for any `(a, b)`. -/
theorem not_isWeaklySelfBounding_two_mul_finTwo (a b : ℝ) :
    ¬ IsWeaklySelfBounding (fun x : Fin 2 → ℝ ↦ 2 * x 0) a b :=
  fun h ↦ not_isNonnegDiffWeaklySelfBounding_two_mul_finTwo a b
    h.to_isNonnegDiffWeaklySelfBounding

/-- The linear coordinate multiple `x ↦ 2 * x 0` on `Fin 2 → ℝ` is not `(a, b)`-self-bounding
for any `(a, b)`. -/
theorem not_isABSelfBounding_two_mul_finTwo (a b : ℝ) :
    ¬ IsABSelfBounding (fun x : Fin 2 → ℝ ↦ 2 * x 0) a b :=
  fun h ↦ not_isWeaklySelfBounding_two_mul_finTwo a b h.to_isWeaklySelfBounding

/-- The linear coordinate multiple `x ↦ 2 * x 0` on `Fin 2 → ℝ` is not self-bounding. -/
theorem not_isSelfBounding_two_mul_finTwo :
    ¬ IsSelfBounding (fun x : Fin 2 → ℝ ↦ 2 * x 0) :=
  fun h ↦ not_isABSelfBounding_two_mul_finTwo 1 0 h.to_isABSelfBounding

/-- Existence of a function on the nontrivial product `Fin 2 → ℝ` failing
`IsWeaklySelfBounding` for all `(a, b)`. -/
theorem exists_not_isWeaklySelfBounding :
    ∃ f : (Fin 2 → ℝ) → ℝ, ∀ a b : ℝ, ¬ IsWeaklySelfBounding f a b :=
  ⟨fun x ↦ 2 * x 0, not_isWeaklySelfBounding_two_mul_finTwo⟩

/-- On the unit square `Fin 2 → Set.Icc (0 : ℝ) 1`, the scaled coordinate `x ↦ 2 * (x 0 : ℝ)`
satisfies `IsNonnegDiffWeaklySelfBounding` with `(a, b) = (2, 0)`. -/
theorem isNonnegDiffWeaklySelfBounding_two_mul_Icc_finTwo :
    IsNonnegDiffWeaklySelfBounding
      (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ 2 * (x 0 : ℝ)) 2 0 := by
  let g : ∀ i : Fin 2, ({j : Fin 2 // j ≠ i} → Set.Icc (0 : ℝ) 1) → ℝ
    | 0, _ => 0
    | 1, u => 2 * (u ⟨0, by decide⟩ : ℝ)
  refine ⟨by norm_num, le_rfl, g, fun x i ↦ ?_, fun x ↦ ?_⟩
  · fin_cases i
    · dsimp [g]
      linarith [(x 0).2.1]
    · dsimp [g]
      simp [dropCoord]
  · rw [Fin.sum_univ_two]
    dsimp [g]
    simp only [dropCoord_apply, sub_zero, sub_self, zero_pow two_ne_zero, add_zero]
    nlinarith [(x 0).2.1, (x 0).2.2]

/-- On the unit square `Fin 2 → Set.Icc (0 : ℝ) 1`, the scaled coordinate `x ↦ 2 * (x 0 : ℝ)`
fails `IsWeaklySelfBounding` for every `(a, b)`, separating `IsNonnegDiffWeaklySelfBounding`
from `IsWeaklySelfBounding`. -/
theorem not_isWeaklySelfBounding_two_mul_Icc_finTwo (a b : ℝ) :
    ¬ IsWeaklySelfBounding (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ 2 * (x 0 : ℝ)) a b := by
  intro hw
  have hbd := hw.hasBoundedDifferences
  rw [hasBoundedDifferences_iff] at hbd
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have h0 := hbd 0 ![z1, z0] ![z0, z0] fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · rfl
  simp only [Matrix.cons_val_zero, z0, z1, mul_one, mul_zero, sub_zero] at h0
  norm_num at h0

/-- On the unit square `Fin 2 → Set.Icc (0 : ℝ) 1`, the sample mean is weakly
`(1 / 2, 0)`-self-bounding yet fails `(1 / 2, 0)`-self-boundedness (`IsABSelfBounding`). -/
theorem not_isABSelfBounding_sampleMean_Icc_finTwo :
    ¬ IsABSelfBounding
      (fun x : Fin 2 → Set.Icc (0 : ℝ) 1 ↦
        (∑ i : Fin 2, (x i : ℝ)) / Fintype.card (Fin 2))
      (1 / Fintype.card (Fin 2)) 0 := by
  rintro ⟨_, _, g, hg_bdd, hg_sum⟩
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let x₀ : Fin 2 → Set.Icc (0 : ℝ) 1 := ![z0, z0]
  let x₁ : Fin 2 → Set.Icc (0 : ℝ) 1 := ![z1, z0]
  have hdrop : dropCoord 0 x₁ = dropCoord 0 x₀ := by
    funext j
    fin_cases j
    rfl
  have hg0 : g 0 (dropCoord 0 x₀) ≤ 0 := by
    have h0 := (hg_bdd x₀ 0).1
    dsimp only at h0
    simp only [x₀, z0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero, zero_div, zero_sub] at h0
    linarith
  have h1sum := hg_sum x₁
  have h1_1 := (hg_bdd x₁ 1).1
  dsimp only at h1sum h1_1
  rw [Fin.sum_univ_two, hdrop] at h1sum
  have hval : (∑ i : Fin 2, (x₁ i : ℝ)) / Fintype.card (Fin 2) = 1 / 2 := by
    simp [x₁, z0, z1, Fin.sum_univ_two]
  rw [hval] at h1sum h1_1
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [hcard] at h1sum
  linarith

/-- The XOR indicator `x ↦ if x 0 = x 1 then 0 else 1` on `Fin 2 → Bool` is
`(2, 0)`-self-bounding. -/
theorem isABSelfBounding_xor_finTwo :
    IsABSelfBounding (fun x : Fin 2 → Bool ↦ if x 0 = x 1 then (0 : ℝ) else 1) 2 0 := by
  refine ⟨by norm_num, le_rfl, fun _ _ ↦ 0, fun x _ ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_two]
    dsimp only
    split_ifs <;> norm_num

/-- The XOR indicator `x ↦ if x 0 = x 1 then 0 else 1` on `Fin 2 → Bool` is not self-bounding,
separating `IsABSelfBounding` from `IsSelfBounding`. -/
theorem not_isSelfBounding_xor_finTwo :
    ¬ IsSelfBounding (fun x : Fin 2 → Bool ↦ if x 0 = x 1 then (0 : ℝ) else 1) := by
  rintro ⟨g, hg_bdd, hg_sum⟩
  let x00 : Fin 2 → Bool := ![false, false]
  let x11 : Fin 2 → Bool := ![true, true]
  let x01 : Fin 2 → Bool := ![false, true]
  have hd0 : dropCoord 0 x01 = dropCoord 0 x11 := by
    funext j
    fin_cases j
    rfl
  have hd1 : dropCoord 1 x01 = dropCoord 1 x00 := by
    funext j
    fin_cases j
    rfl
  have h0 := (hg_bdd x11 0).1
  have h1 := (hg_bdd x00 1).1
  dsimp only at h0 h1
  simp only [x11, x00, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_sub] at h0 h1
  have hs := hg_sum x01
  dsimp only at hs
  rw [Fin.sum_univ_two, hd0, hd1] at hs
  simp only [x01, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
    ↓reduceIte] at hs
  linarith

end InstancesAndWitnesses

end PaperLib.ProbabilityTheory
