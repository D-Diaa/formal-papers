module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Strongly Graded Monoids, Right Divisibility Order, and Predecessors

This module develops the foundational algebra and combinatorics of $\mathbb{N}$-strongly graded
monoids (`StronglyGradedMonoid`), their trivial-kernel (`HasTrivialLengthKernel`) and
grade-one right-cancellation (`HasGradeOneRightCancel`) axioms, the right divisibility order
(`rightLE`), right-monotone real functions (`IsRightMonotone`), multiplicative decompositions
(`decompositions`), immediate predecessors (`immediatePreds`), canonical instances, the canonical
quotient homomorphism from the free monoid on grade-one generators (`evalHom`), and nontrivial
positive and negative separation witnesses.

## Main declarations

- `StronglyGradedMonoid`, `StronglyGradedMonoid.length`, `StronglyGradedMonoid.grade`,
  `StronglyGradedMonoid.grade_def`, `StronglyGradedMonoid.mem_grade_iff`: typeclass for
  $\mathbb{N}$-strongly graded monoids and their homogeneous components, together with the exact
  equivalence to the partition formulation (`pairwise_disjoint_grade`, `iUnion_grade`,
  `image2_mul_grade`).
- `StronglyGradedMonoid.HasTrivialLengthKernel`, `StronglyGradedMonoid.HasGradeOneRightCancel`:
  pure `Prop` mixin classes expressing $|w| = 0 \iff w = 1$ and $x w = y w \implies x = y$ for
  $|x| = |y| = 1$.
- `StronglyGradedMonoid.rightLE`, `StronglyGradedMonoid.IsRightMonotone`,
  `StronglyGradedMonoid.isRightMonotone_iff_mul_gradeOne`,
  `StronglyGradedMonoid.isRightMonotone_iff_of_nonneg`: right divisibility partial order and
  stepwise characterizations of right-monotone functions.
- `StronglyGradedMonoid.decompositions`, `StronglyGradedMonoid.immediatePreds`,
  `StronglyGradedMonoid.mul_mem_immediatePreds_iff`,
  `StronglyGradedMonoid.immediatePreds_nonempty_of_ne_one`: decompositions, immediate
  predecessors, and unique factorization of products in the predecessor set.
- `StronglyGradedMonoid.evalHom`, `StronglyGradedMonoid.length_evalHom`,
  `StronglyGradedMonoid.evalHom_surjective`: canonical surjective graded monoid homomorphism
  `FreeMonoid (grade M 1) →* M`.
- Canonical instances on `FreeMonoid A`, `Multiplicative (Fin d → ℕ)`,
  `Multiplicative (ι →₀ ℕ)`, and `M × N`, together with explicit descriptions of `rightLE` and
  `immediatePreds` on `FreeMonoid A` and `Multiplicative (Fin d → ℕ)`.
- `StronglyGradedMonoid.CollapsedGradeOneMonoid`, `StronglyGradedMonoid.ParityGradedNat`,
  `StronglyGradedMonoid.exists_nontrivial_hasTrivialLengthKernel_and_hasGradeOneRightCancel`,
  `StronglyGradedMonoid.exists_nontrivial_not_hasTrivialLengthKernel`,
  `StronglyGradedMonoid.exists_nontrivial_not_hasGradeOneRightCancel`: positive and negative
  `[Nontrivial]` separation witnesses.

## References

* [C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*][nastasescu_2004] (2004),
  Springer, doi:10.1007/b94904.
* [P. M. Cohn, *Basic Algebra*][cohn_2003] (2003), Springer, doi:10.1007/978-0-85729-428-9.
* [J. Agler and J. E. McCarthy, *Pick Interpolation and Hilbert Function
  Spaces*][agler_mccarthy_2002] (2002), Graduate Studies in Mathematics 44, AMS,
  doi:10.1090/gsm/044.
-/

public section

open scoped BigOperators

namespace PaperLib

/-- A monoid `M` is **strongly graded** (by `ℕ`) if it carries a length homomorphism
`length : M → ℕ` such that every element of length `n + m` factors as a product of an element of
length `n` and an element of length `m`. -/
class StronglyGradedMonoid (M : Type*) [Monoid M] where
  /-- The homogeneous degree (length) of an element. -/
  length : M → ℕ
  /-- The identity element has length `0`. -/
  length_one : length 1 = 0
  /-- Length is additive under multiplication. -/
  length_mul : ∀ x y : M, length (x * y) = length x + length y
  /-- Strong grading: every element of length `n + m` factors into lengths `n` and `m`. -/
  exists_mul_of_length_eq_add :
    ∀ {n m : ℕ} {w : M}, length w = n + m →
      ∃ u v : M, length u = n ∧ length v = m ∧ u * v = w

namespace StronglyGradedMonoid

attribute [simp, grind =] length_one length_mul

/-! ### Homogeneous Components and Partition Characterization -/

section Basic

variable {M : Type*} [Monoid M] [StronglyGradedMonoid M]

variable (M) in
/-- The `n`-th homogeneous component (grade) of a strongly graded monoid `M`. -/
@[expose]
def grade (n : ℕ) : Set M :=
  {w : M | length w = n}

/-- Definitional unfolding of `StronglyGradedMonoid.grade`. -/
theorem grade_def (n : ℕ) : grade M n = {w : M | length w = n} := by rfl

/-- Membership in the `n`-th homogeneous component. -/
@[simp, grind =]
theorem mem_grade_iff {n : ℕ} {w : M} : w ∈ grade M n ↔ length w = n := Iff.rfl

/-- The identity element belongs to grade `0`. -/
theorem one_mem_grade_zero : (1 : M) ∈ grade M 0 := length_one

/-- Length of a finite list product is the sum of the lengths of its factors. -/
@[simp]
theorem length_list_prod (l : List M) : length l.prod = (l.map length).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Length of a power multiplies the length by the exponent. -/
@[simp]
theorem length_pow (x : M) (n : ℕ) : length (x ^ n) = n * length x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, length_mul, ih, Nat.succ_mul]

/-- Distinct homogeneous components of a strongly graded monoid are pairwise disjoint. -/
theorem pairwise_disjoint_grade : Pairwise (Function.onFun Disjoint (grade M)) := by
  intro n m hnm
  refine Set.disjoint_left.mpr fun w hn hm ↦ hnm ?_
  rw [mem_grade_iff] at hn hm
  exact hn.symm.trans hm

/-- The homogeneous components cover the entire monoid `M`. -/
theorem iUnion_grade : ⋃ n : ℕ, grade M n = Set.univ := by
  ext w
  simp only [Set.mem_iUnion, mem_grade_iff, Set.mem_univ, iff_true]
  exact ⟨length w, rfl⟩

/-- Strong grading in set-multiplication form: `M_n * M_m = M_{n + m}`. -/
theorem image2_mul_grade (n m : ℕ) :
    Set.image2 (· * ·) (grade M n) (grade M m) = grade M (n + m) := by
  ext w
  simp only [Set.mem_image2, mem_grade_iff]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [length_mul, hu, hv]
  · intro hw
    obtain ⟨u, v, hu, hv, huv⟩ := exists_mul_of_length_eq_add hw
    exact ⟨u, hu, v, hv, huv⟩

/-- Construct a `StronglyGradedMonoid` from a partition `{M_n}` satisfying
`M_n * M_m = M_{n + m}` and `1 ∈ M_0`. -/
@[instance_reducible]
noncomputable def ofGradePartition {N : Type*} [Monoid N] (G : ℕ → Set N)
    (hdisj : Pairwise (Function.onFun Disjoint G)) (hcov : ⋃ n, G n = Set.univ)
    (hone : (1 : N) ∈ G 0) (hmul : ∀ n m, Set.image2 (· * ·) (G n) (G m) = G (n + m)) :
    StronglyGradedMonoid N := by
  classical
  have hex : ∀ w : N, ∃ n : ℕ, w ∈ G n := fun w ↦ by
    have : w ∈ ⋃ n, G n := by rw [hcov]; trivial
    exact Set.mem_iUnion.mp this
  let len : N → ℕ := fun w ↦ Classical.choose (hex w)
  have hmem : ∀ w : N, w ∈ G (len w) := fun w ↦ Classical.choose_spec (hex w)
  have huniq : ∀ {w : N} {n : ℕ}, w ∈ G n → len w = n := fun {w n} hwn ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hmem w) hwn
  refine
    { length := len
      length_one := huniq hone
      length_mul := fun x y ↦ ?_
      exists_mul_of_length_eq_add := fun {n m w} hw ↦ ?_ }
  · refine huniq ?_
    rw [← hmul (len x) (len y)]
    exact Set.mem_image2_of_mem (hmem x) (hmem y)
  · have hwm : w ∈ G (n + m) := hw ▸ hmem w
    rw [← hmul n m] at hwm
    obtain ⟨u, hu, v, hv, huv⟩ := hwm
    exact ⟨u, v, huniq hu, huniq hv, huv⟩

end Basic

/-! ### Trivial Length Kernel and Grade-One Right Cancellation -/

/-- Pure `Prop` mixin expressing the trivial length kernel condition: an element has length `0` if
and only if it equals `1`. -/
class HasTrivialLengthKernel (M : Type*) [Monoid M] [StronglyGradedMonoid M] : Prop where
  /-- An element has length `0` if and only if it is the identity element `1`. -/
  length_eq_zero_iff : ∀ w : M, length w = 0 ↔ w = 1

/-- Pure `Prop` mixin expressing grade-one right cancellation: if `length x = 1`, `length y = 1`,
and `x * w = y * w`, then `x = y`. -/
class HasGradeOneRightCancel (M : Type*) [Monoid M] [StronglyGradedMonoid M] : Prop where
  /-- Right cancellation for elements of length `1`. -/
  eq_of_mul_right : ∀ {x y w : M}, length x = 1 → length y = 1 → x * w = y * w → x = y

section TK

variable {M : Type*} [Monoid M] [StronglyGradedMonoid M] [HasTrivialLengthKernel M]

/-- Characterization of length `0` under trivial length kernel. -/
@[simp, grind =]
theorem length_eq_zero_iff (w : M) : length w = 0 ↔ w = 1 :=
  HasTrivialLengthKernel.length_eq_zero_iff w

/-- Non-identity elements have strictly positive length. -/
theorem length_pos_iff (w : M) : 0 < length w ↔ w ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, length_eq_zero_iff]

/-- Under trivial length kernel, grade `0` is the singleton `{1}`. -/
@[simp]
theorem grade_zero_eq_singleton : grade M 0 = {1} := by
  ext w
  simp [mem_grade_iff, length_eq_zero_iff]

/-- If `x * y = 1` under trivial length kernel, then `x = 1` and `y = 1`. -/
theorem eq_one_of_mul_eq_one {x y : M} (h : x * y = 1) : x = 1 ∧ y = 1 := by
  have hlen : length x + length y = 0 := by
    rw [← length_mul, h, length_one]
  exact ⟨(length_eq_zero_iff x).mp (Nat.eq_zero_of_add_eq_zero_right hlen),
    (length_eq_zero_iff y).mp (Nat.eq_zero_of_add_eq_zero_left hlen)⟩

/-- If `u * w = w` under trivial length kernel, then `u = 1`. -/
theorem eq_one_of_mul_self_right {u w : M} (h : u * w = w) : u = 1 := by
  have hlen : length u + length w = length w := by
    rw [← length_mul, h]
  exact (length_eq_zero_iff u).mp (by omega)

/-- If `w * u = w` under trivial length kernel, then `u = 1`. -/
theorem eq_one_of_mul_self_left {u w : M} (h : w * u = w) : u = 1 := by
  have hlen : length w + length u = length w := by
    rw [← length_mul, h]
  exact (length_eq_zero_iff u).mp (by omega)

/-- Every element of length `n` is a product of a list of `n` grade-one elements. -/
theorem exists_list_prod_of_length {n : ℕ} {w : M} (hw : length w = n) :
    ∃ l : List M, l.length = n ∧ (∀ x ∈ l, length x = 1) ∧ l.prod = w := by
  induction n generalizing w with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    exact ((length_eq_zero_iff w).mp hw).symm
  | succ n ih =>
    have hw' : length w = 1 + n := by omega
    obtain ⟨x, v, hx, hv, hxv⟩ := exists_mul_of_length_eq_add hw'
    obtain ⟨l, hlen, hl1, hlprod⟩ := ih hv
    refine ⟨x :: l, by simp [hlen], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hl1 y hy
    · simp [hlprod, hxv]

/-- An element has length `n` if and only if it is the product of `n` elements of length `1`. -/
theorem length_eq_iff_exists_list_prod {n : ℕ} {w : M} :
    length w = n ↔ ∃ l : List M, l.length = n ∧ (∀ x ∈ l, length x = 1) ∧ l.prod = w := by
  constructor
  · exact exists_list_prod_of_length
  · rintro ⟨l, hlen, hl1, rfl⟩
    rw [length_list_prod]
    have hmap : l.map length = List.replicate l.length 1 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun k hk ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      exact hl1 x hx
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_one, hlen]

end TK

/-! ### Right Divisibility Partial Order and Right-Monotone Functions -/

section RightOrder

variable {M : Type*} [Monoid M]

/-- The right divisibility relation on a monoid: `rightLE x y` holds iff `∃ z, x * z = y`. -/
@[expose]
def rightLE (x y : M) : Prop :=
  ∃ z : M, x * z = y

/-- Definitional unfolding of `StronglyGradedMonoid.rightLE`. -/
theorem rightLE_def (x y : M) : rightLE x y = (∃ z : M, x * z = y) := by rfl

/-- Characterization of `StronglyGradedMonoid.rightLE`. -/
@[grind =]
theorem rightLE_iff (x y : M) : rightLE x y ↔ ∃ z : M, x * z = y := Iff.rfl

/-- Reflexivity of `rightLE`. -/
theorem rightLE_refl (x : M) : rightLE x x :=
  ⟨1, mul_one x⟩

/-- Transitivity of `rightLE`. -/
theorem rightLE_trans {x y z : M} (hxy : rightLE x y) (hyz : rightLE y z) : rightLE x z := by
  obtain ⟨u, rfl⟩ := hxy
  obtain ⟨v, rfl⟩ := hyz
  exact ⟨u * v, (mul_assoc x u v).symm⟩

/-- The identity `1` is the least element for `rightLE`. -/
theorem one_rightLE (x : M) : rightLE 1 x :=
  ⟨x, one_mul x⟩

/-- Right multiplication preserves `rightLE` on the right. -/
theorem rightLE_mul_right (x z : M) : rightLE x (x * z) :=
  ⟨z, rfl⟩

/-- Left multiplication is monotone with respect to `rightLE`. -/
theorem mul_rightLE_mul_left (a : M) {x y : M} (h : rightLE x y) : rightLE (a * x) (a * y) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨z, mul_assoc a x z⟩

section GradedRightOrder

variable [StronglyGradedMonoid M]

/-- `rightLE x y` implies `length x ≤ length y`. -/
theorem length_le_of_rightLE {x y : M} (h : rightLE x y) : length x ≤ length y := by
  obtain ⟨z, rfl⟩ := h
  rw [length_mul]
  exact Nat.le_add_right _ _

/-- Antisymmetry of `rightLE` under trivial length kernel. -/
theorem rightLE_antisymm [HasTrivialLengthKernel M] {x y : M}
    (hxy : rightLE x y) (hyx : rightLE y x) : x = y := by
  obtain ⟨u, rfl⟩ := hxy
  obtain ⟨v, hv⟩ := hyx
  rw [mul_assoc] at hv
  have huv : u * v = 1 := eq_one_of_mul_self_left hv
  have hu : u = 1 := (eq_one_of_mul_eq_one huv).1
  rw [hu, mul_one]

/-- Under trivial length kernel, `rightLE x 1` holds if and only if `x = 1`. -/
theorem rightLE_one_iff [HasTrivialLengthKernel M] (x : M) : rightLE x 1 ↔ x = 1 := by
  constructor
  · intro h
    exact rightLE_antisymm h (one_rightLE x)
  · rintro rfl
    exact rightLE_refl 1

end GradedRightOrder

/-- A real-valued function `r : M → ℝ` is **right-monotone** (right non-decreasing) if
`rightLE x y → r x ≤ r y` for all `x, y : M`. -/
@[expose]
def IsRightMonotone (r : M → ℝ) : Prop :=
  ∀ ⦃x y : M⦄, rightLE x y → r x ≤ r y

/-- Definitional unfolding of `StronglyGradedMonoid.IsRightMonotone`. -/
theorem isRightMonotone_def (r : M → ℝ) :
    IsRightMonotone r = (∀ ⦃x y : M⦄, rightLE x y → r x ≤ r y) := by rfl

/-- Characterization of `StronglyGradedMonoid.IsRightMonotone`. -/
@[grind =]
theorem isRightMonotone_iff (r : M → ℝ) :
    IsRightMonotone r ↔ ∀ ⦃x y : M⦄, rightLE x y → r x ≤ r y := Iff.rfl

/-- Constant functions are right-monotone. -/
theorem isRightMonotone_const (c : ℝ) : IsRightMonotone (fun _ : M ↦ c) :=
  fun _ _ _ ↦ le_rfl

/-- Stepwise characterization of right-monotonicity under trivial length kernel: `r` is
right-monotone if and only if `r x ≤ r (x * y)` for all `x : M` and all grade-one `y : M`. -/
theorem isRightMonotone_iff_mul_gradeOne [StronglyGradedMonoid M] [HasTrivialLengthKernel M]
    (r : M → ℝ) :
    IsRightMonotone r ↔ ∀ x y : M, length y = 1 → r x ≤ r (x * y) := by
  constructor
  · intro hr x y _
    exact hr (rightLE_mul_right x y)
  · intro hstep x y hxy
    obtain ⟨z, rfl⟩ := hxy
    obtain ⟨l, -, hl1, rfl⟩ := exists_list_prod_of_length (n := length z) rfl
    induction l generalizing x with
    | nil => simp
    | cons a l ih =>
      simp only [List.prod_cons, ← mul_assoc]
      have ha : length a = 1 := hl1 a (by simp)
      have hl : ∀ b ∈ l, length b = 1 := fun b hb ↦ hl1 b (by simp [hb])
      exact (hstep x a ha).trans (ih hl (x := x * a))

/-- Stepwise monotonicity criterion for functions vanishing at `1` and nonnegative on grade `1`:
under trivial length kernel, if `r 1 = 0` and `0 ≤ r x` for every grade-one element `x`, then `r`
is right-monotone if and only if `r (x * v) ≤ r (x * v * y)` for all `v : M` and all grade-one
`x, y : M`. -/
theorem isRightMonotone_iff_of_nonneg [StronglyGradedMonoid M] [HasTrivialLengthKernel M]
    (r : M → ℝ) (h1 : r 1 = 0) (hpos : ∀ x : M, length x = 1 → 0 ≤ r x) :
    IsRightMonotone r ↔
      ∀ x y v : M, length x = 1 → length y = 1 → r (x * v) ≤ r (x * v * y) := by
  rw [isRightMonotone_iff_mul_gradeOne]
  constructor
  · intro h x y v _ hy
    exact h (x * v) y hy
  · intro h w y hy
    by_cases hw : w = 1
    · subst hw
      rw [h1, one_mul]
      exact hpos y hy
    · have hlen : 0 < length w := (length_pos_iff w).mpr hw
      have hsplit : length w = 1 + (length w - 1) := by omega
      obtain ⟨x, v, hx, _, hxv⟩ := exists_mul_of_length_eq_add hsplit
      rw [← hxv]
      exact h x y v hx hy

end RightOrder

/-! ### Decompositions and Immediate Predecessors -/

section Predecessors

variable {M : Type*} [Monoid M]

/-- The set of multiplicative decompositions `{(u, v) | u * v = w}` of an element `w : M`. -/
@[expose]
def decompositions (w : M) : Set (M × M) :=
  {p : M × M | p.1 * p.2 = w}

/-- Definitional unfolding of `StronglyGradedMonoid.decompositions`. -/
theorem decompositions_def (w : M) : decompositions w = {p : M × M | p.1 * p.2 = w} := by rfl

/-- Membership in `decompositions w`. -/
@[simp, grind =]
theorem mem_decompositions_iff {w : M} {p : M × M} :
    p ∈ decompositions w ↔ p.1 * p.2 = w := Iff.rfl

/-- Every decomposition `(u, v) ∈ decompositions w` satisfies `rightLE u w`. -/
theorem rightLE_of_mem_decompositions {w : M} {p : M × M} (hp : p ∈ decompositions w) :
    rightLE p.1 w :=
  ⟨p.2, hp⟩

/-- The trivial decomposition `(1, w)` always belongs to `decompositions w`. -/
theorem one_pair_mem_decompositions (w : M) : (1, w) ∈ decompositions w := one_mul w

/-- The trivial decomposition `(w, 1)` always belongs to `decompositions w`. -/
theorem pair_one_mem_decompositions (w : M) : (w, 1) ∈ decompositions w := mul_one w

variable [StronglyGradedMonoid M]

/-- The set of immediate predecessors of `w`: elements `v : M` with `x * v = w` for some
grade-one `x : M`. -/
@[expose]
def immediatePreds (w : M) : Set M :=
  {v : M | ∃ x : M, length x = 1 ∧ x * v = w}

/-- Definitional unfolding of `StronglyGradedMonoid.immediatePreds`. -/
theorem immediatePreds_def (w : M) :
    immediatePreds w = {v : M | ∃ x : M, length x = 1 ∧ x * v = w} := by rfl

/-- Membership in `immediatePreds w`. -/
@[grind =]
theorem mem_immediatePreds_iff {w v : M} :
    v ∈ immediatePreds w ↔ ∃ x : M, length x = 1 ∧ x * v = w := Iff.rfl

/-- Every immediate predecessor of `w` has length `length w - 1` (more precisely,
`length v + 1 = length w`). -/
theorem length_add_one_of_mem_immediatePreds {w v : M} (hv : v ∈ immediatePreds w) :
    length v + 1 = length w := by
  obtain ⟨x, hx, rfl⟩ := hv
  rw [length_mul, hx, add_comm]

/-- Every immediate predecessor of `w` has length strictly less than `length w`. -/
theorem length_lt_of_mem_immediatePreds {w v : M} (hv : v ∈ immediatePreds w) :
    length v < length w := by
  have := length_add_one_of_mem_immediatePreds hv
  omega

/-- The identity element `1` has no immediate predecessors. -/
@[simp]
theorem immediatePreds_one : immediatePreds (1 : M) = ∅ := by
  ext v
  simp only [mem_immediatePreds_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx hxv
  have hlen : 1 + length v = 0 := by
    rw [← hx, ← length_mul, hxv, length_one]
  omega

/-- Under trivial length kernel, `decompositions 1 = {(1, 1)}`. -/
@[simp]
theorem decompositions_one [HasTrivialLengthKernel M] :
    decompositions (1 : M) = {(1, 1)} := by
  ext ⟨u, v⟩
  simp only [mem_decompositions_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  exact ⟨eq_one_of_mul_eq_one, by rintro ⟨rfl, rfl⟩; exact one_mul 1⟩

/-- Under trivial length kernel, any element `w` of length `1` has exactly the two decompositions
`(1, w)` and `(w, 1)`. -/
theorem decompositions_of_length_one [HasTrivialLengthKernel M] {w : M} (hw : length w = 1) :
    decompositions w = {(1, w), (w, 1)} := by
  ext ⟨u, v⟩
  simp only [mem_decompositions_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro huv
    have hlen : length u + length v = 1 := by rw [← length_mul, huv, hw]
    rcases Nat.eq_zero_or_pos (length u) with hu | hu
    · left
      have hu1 : u = 1 := (length_eq_zero_iff u).mp hu
      subst hu1
      exact ⟨rfl, by simpa using huv⟩
    · right
      have hv : length v = 0 := by omega
      have hv1 : v = 1 := (length_eq_zero_iff v).mp hv
      subst hv1
      exact ⟨by simpa using huv, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact one_mul _
    · exact mul_one _

/-- Under trivial length kernel, every non-identity element has at least one immediate
predecessor. -/
theorem immediatePreds_nonempty_of_ne_one [HasTrivialLengthKernel M] {w : M} (hw : w ≠ 1) :
    (immediatePreds w).Nonempty := by
  have hlen : 0 < length w := (length_pos_iff w).mpr hw
  have hsplit : length w = 1 + (length w - 1) := by omega
  obtain ⟨x, v, hx, _, hxv⟩ := exists_mul_of_length_eq_add hsplit
  exact ⟨v, x, hx, hxv⟩

/-- Under trivial length kernel, if `v ∈ immediatePreds w` and `2 ≤ length w`, then `v ≠ 1`. -/
theorem ne_one_of_mem_immediatePreds_of_two_le_length [HasTrivialLengthKernel M]
    {w v : M} (hw : 2 ≤ length w) (hv : v ∈ immediatePreds w) : v ≠ 1 := by
  have hlen := length_add_one_of_mem_immediatePreds hv
  exact (length_pos_iff v).mp (by omega)

/-- Under grade-one right cancellation, a product `x * y` is an immediate predecessor of `w` if
and only if there is a unique `u : M` such that `(u, y) ∈ decompositions w` and
`x ∈ immediatePreds u`. -/
theorem mul_mem_immediatePreds_iff_existsUnique_mul [HasGradeOneRightCancel M] (x y w : M) :
    x * y ∈ immediatePreds w ↔
      ∃! u : M, (u, y) ∈ decompositions w ∧ x ∈ immediatePreds u := by
  constructor
  · rintro ⟨a, ha, haxy⟩
    refine ⟨a * x, ⟨?_, a, ha, rfl⟩, ?_⟩
    · simp only [mem_decompositions_iff, mul_assoc, haxy]
    · rintro u' ⟨hu'y, b, hb, rfl⟩
      simp only [mem_decompositions_iff, mul_assoc] at hu'y
      have hab : b = a :=
        HasGradeOneRightCancel.eq_of_mul_right hb ha (hu'y.trans haxy.symm)
      rw [hab]
  · rintro ⟨u, ⟨huy, a, ha, rfl⟩, -⟩
    refine ⟨a, ha, ?_⟩
    simp only [mem_decompositions_iff, mul_assoc] at huy
    exact huy

/-- Under grade-one right cancellation, a product `x * y` is an immediate predecessor of `w` if
and only if there is a unique `u : M` with `rightLE u w`, `(u, y) ∈ decompositions w`, and
`x ∈ immediatePreds u`. -/
theorem mul_mem_immediatePreds_iff [HasGradeOneRightCancel M] (x y w : M) :
    x * y ∈ immediatePreds w ↔
      ∃! u : M, rightLE u w ∧ (u, y) ∈ decompositions w ∧ x ∈ immediatePreds u := by
  rw [mul_mem_immediatePreds_iff_existsUnique_mul]
  constructor
  · rintro ⟨u, ⟨huy, hxu⟩, huniq⟩
    exact ⟨u, ⟨rightLE_of_mem_decompositions huy, huy, hxu⟩,
      fun u' ⟨_, hu'y, hxu'⟩ ↦ huniq u' ⟨hu'y, hxu'⟩⟩
  · rintro ⟨u, ⟨_, huy, hxu⟩, huniq⟩
    exact ⟨u, ⟨huy, hxu⟩,
      fun u' ⟨hu'y, hxu'⟩ ↦ huniq u' ⟨rightLE_of_mem_decompositions hu'y, hu'y, hxu'⟩⟩

/-- If `x * y ∈ immediatePreds w`, then `y ≠ w`. -/
theorem right_ne_of_mul_mem_immediatePreds {x y w : M} (h : x * y ∈ immediatePreds w) :
    y ≠ w := by
  intro hyw
  subst hyw
  have hlt := length_lt_of_mem_immediatePreds h
  rw [length_mul] at hlt
  omega

end Predecessors

/-! ### Canonical Instances -/

section FreeMonoidInstance

variable {A : Type*}

/-- Every free monoid `FreeMonoid A` is strongly graded by word length. -/
instance instFreeMonoid : StronglyGradedMonoid (FreeMonoid A) where
  length w := w.toList.length
  length_one := by rfl
  length_mul x y := List.length_append
  exists_mul_of_length_eq_add {n m w} hw := by
    refine ⟨FreeMonoid.ofList (w.toList.take n), FreeMonoid.ofList (w.toList.drop n), ?_, ?_, ?_⟩
    · simp only [List.length_take]
      omega
    · simp only [List.length_drop]
      omega
    · rw [← FreeMonoid.ofList_append, List.take_append_drop, FreeMonoid.ofList_toList]

/-- Length on `FreeMonoid A` is the length of the underlying list. -/
@[simp, grind =]
theorem length_freeMonoid (w : FreeMonoid A) : length w = w.toList.length := by rfl

/-- Single-letter words in `FreeMonoid A` have length `1`. -/
private lemma length_freeMonoid_of (a : A) : length (FreeMonoid.of a) = 1 := by rfl

/-- `FreeMonoid A` has trivial length kernel. -/
instance instHasTrivialLengthKernelFreeMonoid : HasTrivialLengthKernel (FreeMonoid A) where
  length_eq_zero_iff w := by
    simp only [length_freeMonoid, FreeMonoid.ext_iff, FreeMonoid.toList_one]
    exact List.length_eq_zero_iff

/-- `FreeMonoid A` satisfies grade-one right cancellation (indeed full right cancellation). -/
instance instHasGradeOneRightCancelFreeMonoid : HasGradeOneRightCancel (FreeMonoid A) where
  eq_of_mul_right _ _ h := mul_right_cancel h

/-- Characterization of grade-one elements in `FreeMonoid A`. -/
theorem length_freeMonoid_eq_one_iff (w : FreeMonoid A) :
    length w = 1 ↔ ∃ a : A, w = FreeMonoid.of a := by
  simp only [length_freeMonoid, FreeMonoid.ext_iff, FreeMonoid.toList_of]
  exact List.length_eq_one_iff

/-- In `FreeMonoid A`, the unique immediate predecessor of `FreeMonoid.of a * v` is `v`. -/
@[simp]
theorem immediatePreds_freeMonoid_of_mul (a : A) (v : FreeMonoid A) :
    immediatePreds (FreeMonoid.of a * v) = {v} := by
  ext u
  simp only [mem_immediatePreds_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, hxu⟩
    obtain ⟨b, rfl⟩ := (length_freeMonoid_eq_one_iff x).mp hx
    have hlist : b :: u.toList = a :: v.toList := by
      simpa [FreeMonoid.toList_of_mul] using congrArg FreeMonoid.toList hxu
    exact FreeMonoid.ext (List.cons.inj hlist).2
  · rintro rfl
    exact ⟨FreeMonoid.of a, length_freeMonoid_of a, rfl⟩

end FreeMonoidInstance

section FinsuppInstance

variable {ι : Type*}

/-- Every finitely supported multi-index monoid `Multiplicative (ι →₀ ℕ)` is strongly graded by
total degree `α.sum (fun _ k ↦ k)`. -/
instance instMultiplicativeFinsupp : StronglyGradedMonoid (Multiplicative (ι →₀ ℕ)) where
  length α := (Multiplicative.toAdd α).sum fun _ k ↦ k
  length_one := by simp
  length_mul x y := by
    change (Multiplicative.toAdd x + Multiplicative.toAdd y).sum (fun _ k ↦ k) = _
    exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exists_mul_of_length_eq_add {n m w} hw := by
    classical
    change (Multiplicative.toAdd w).sum (fun _ k ↦ k) = n + m at hw
    suffices h : ∀ (s : Finset ι) (n m : ℕ) (f : ι →₀ ℕ), f.support ⊆ s →
        f.sum (fun _ k ↦ k) = n + m →
        ∃ u v : ι →₀ ℕ, u.sum (fun _ k ↦ k) = n ∧ v.sum (fun _ k ↦ k) = m ∧ u + v = f by
      obtain ⟨u, v, hu, hv, huv⟩ := h (Multiplicative.toAdd w).support n m (Multiplicative.toAdd w)
        Finset.Subset.rfl hw
      exact ⟨Multiplicative.ofAdd u, Multiplicative.ofAdd v, hu, hv, by
        change Multiplicative.ofAdd (u + v) = w
        rw [huv, ofAdd_toAdd]⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro n m f hf hsum
      have hf0 : f = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hf)
      subst hf0
      simp only [Finsupp.sum_zero_index] at hsum
      refine ⟨0, 0, ?_, ?_, add_zero 0⟩
      · simp only [Finsupp.sum_zero_index]; omega
      · simp only [Finsupp.sum_zero_index]; omega
    | insert i s _ ih =>
      intro n m f hf hsum
      let k : ℕ := f i
      let f' : ι →₀ ℕ := f.erase i
      have hf'_supp : f'.support ⊆ s := by
        intro j hj
        have hj' := Finsupp.support_erase.subset hj
        rw [Finset.mem_erase] at hj'
        exact (Finset.mem_insert.mp (hf hj'.2)).resolve_left hj'.1
      have hf_eq : Finsupp.single i k + f' = f := Finsupp.single_add_erase i f
      have hsum_split : k + f'.sum (fun _ c ↦ c) = n + m := by
        have hadd : (Finsupp.single i k + f').sum (fun _ c ↦ c) =
            (Finsupp.single i k).sum (fun _ c ↦ c) + f'.sum (fun _ c ↦ c) :=
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        rw [hf_eq, Finsupp.sum_single_index rfl] at hadd
        rw [← hadd, hsum]
      let a : ℕ := min k n
      let b : ℕ := k - a
      have hab : a + b = k := by omega
      have hrem : f'.sum (fun _ c ↦ c) = (n - a) + (m - b) := by omega
      obtain ⟨u', v', hu', hv', huv'⟩ := ih (n - a) (m - b) f' hf'_supp hrem
      refine ⟨Finsupp.single i a + u', Finsupp.single i b + v', ?_, ?_, ?_⟩
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, hu']
        omega
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, hv']
        omega
      · calc
          (Finsupp.single i a + u') + (Finsupp.single i b + v')
            = (Finsupp.single i a + Finsupp.single i b) + (u' + v') := by abel
          _ = Finsupp.single i k + f' := by rw [← Finsupp.single_add, hab, huv']
          _ = f := hf_eq

/-- Length on `Multiplicative (ι →₀ ℕ)` is the sum of coordinates. -/
@[simp, grind =]
theorem length_multiplicative_finsupp (α : Multiplicative (ι →₀ ℕ)) :
    length α = (Multiplicative.toAdd α).sum fun _ k ↦ k := by rfl

/-- `Multiplicative (ι →₀ ℕ)` has trivial length kernel. -/
instance instHasTrivialLengthKernelMultiplicativeFinsupp :
    HasTrivialLengthKernel (Multiplicative (ι →₀ ℕ)) where
  length_eq_zero_iff α := by
    constructor
    · intro h
      change (Multiplicative.toAdd α).sum (fun _ k ↦ k) = 0 at h
      have hzero : Multiplicative.toAdd α = 0 := by
        ext i
        by_contra hi
        have hmem : i ∈ (Multiplicative.toAdd α).support := Finsupp.mem_support_iff.mpr hi
        have hpos : 0 < (Multiplicative.toAdd α) i := Nat.pos_of_ne_zero hi
        have hle : (Multiplicative.toAdd α) i ≤
            ∑ j ∈ (Multiplicative.toAdd α).support, (Multiplicative.toAdd α) j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
        change ∑ j ∈ (Multiplicative.toAdd α).support, (Multiplicative.toAdd α) j = 0 at h
        omega
      exact Multiplicative.toAdd.injective (by simpa using hzero)
    · rintro rfl
      exact length_one

/-- `Multiplicative (ι →₀ ℕ)` satisfies grade-one right cancellation. -/
instance instHasGradeOneRightCancelMultiplicativeFinsupp :
    HasGradeOneRightCancel (Multiplicative (ι →₀ ℕ)) where
  eq_of_mul_right {x y w} _ _ h := by
    have hadd : Multiplicative.toAdd x + Multiplicative.toAdd w =
        Multiplicative.toAdd y + Multiplicative.toAdd w := congrArg Multiplicative.toAdd h
    exact Multiplicative.toAdd.injective (add_right_cancel hadd)

/-- Characterization of grade-one elements in `Multiplicative (ι →₀ ℕ)`. -/
theorem length_multiplicative_finsupp_eq_one_iff (α : Multiplicative (ι →₀ ℕ)) :
    length α = 1 ↔ ∃ i : ι, α = Multiplicative.ofAdd (Finsupp.single i 1) := by
  classical
  constructor
  · intro h
    change ∑ i ∈ (Multiplicative.toAdd α).support, (Multiplicative.toAdd α) i = 1 at h
    have hne : (Multiplicative.toAdd α).support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at h
      omega
    obtain ⟨i, hi⟩ := hne
    have hpos : 1 ≤ (Multiplicative.toAdd α) i :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hle : (Multiplicative.toAdd α) i ≤
        ∑ j ∈ (Multiplicative.toAdd α).support, (Multiplicative.toAdd α) j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    have hval : (Multiplicative.toAdd α) i = 1 := by omega
    have hother : ∀ j ∈ (Multiplicative.toAdd α).support, j ≠ i →
        (Multiplicative.toAdd α) j = 0 := by
      intro j hj hji
      have hsum2 : (Multiplicative.toAdd α) i + (Multiplicative.toAdd α) j ≤
          ∑ k ∈ (Multiplicative.toAdd α).support, (Multiplicative.toAdd α) k := by
        have hsub : ({i, j} : Finset ι) ⊆ (Multiplicative.toAdd α).support := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hi
          · rw [Finset.mem_singleton.mp hk]; exact hj
        have := Finset.sum_le_sum_of_subset (f := fun k ↦ (Multiplicative.toAdd α) k) hsub
        rwa [Finset.sum_pair hji.symm] at this
      omega
    refine ⟨i, Multiplicative.toAdd.injective ?_⟩
    ext j
    simp only [toAdd_ofAdd, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; exact hval
    · by_cases hj : j ∈ (Multiplicative.toAdd α).support
      · exact hother j hj (Ne.symm hji)
      · exact Finsupp.notMem_support_iff.mp hj
  · rintro ⟨i, rfl⟩
    simp [length_multiplicative_finsupp]

end FinsuppInstance

section FinPiInstance

variable {d : ℕ}

/-- Every finite multi-index monoid `Multiplicative (Fin d → ℕ)` is strongly graded by the sum
of its components `∑ i : Fin d, (Multiplicative.toAdd α) i`. -/
instance instMultiplicativeFinPi : StronglyGradedMonoid (Multiplicative (Fin d → ℕ)) where
  length α := ∑ i : Fin d, (Multiplicative.toAdd α) i
  length_one := by simp
  length_mul x y := by
    change ∑ i : Fin d, ((Multiplicative.toAdd x) i + (Multiplicative.toAdd y) i) = _
    exact Finset.sum_add_distrib
  exists_mul_of_length_eq_add {n m w} hw := by
    classical
    change ∑ i : Fin d, (Multiplicative.toAdd w) i = n + m at hw
    let f : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (Multiplicative.toAdd w)
    have hfw : length (Multiplicative.ofAdd f) = n + m := by
      rw [length_multiplicative_finsupp]
      change f.sum (fun _ k ↦ k) = n + m
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact hw
    obtain ⟨u, v, hu, hv, huv⟩ := exists_mul_of_length_eq_add hfw
    refine ⟨Multiplicative.ofAdd (fun i : Fin d ↦ (Multiplicative.toAdd u) i),
      Multiplicative.ofAdd (fun i : Fin d ↦ (Multiplicative.toAdd v) i), ?_, ?_, ?_⟩
    · change ∑ i : Fin d, (Multiplicative.toAdd u) i = n
      have hfu := Finsupp.sum_fintype (Multiplicative.toAdd u) (fun _ k ↦ k) (fun _ ↦ rfl)
      exact hfu.symm.trans hu
    · change ∑ i : Fin d, (Multiplicative.toAdd v) i = m
      have hfv := Finsupp.sum_fintype (Multiplicative.toAdd v) (fun _ k ↦ k) (fun _ ↦ rfl)
      exact hfv.symm.trans hv
    · apply Multiplicative.toAdd.injective
      ext i
      have h1 := congrArg (fun x ↦ (Multiplicative.toAdd x) i) huv
      exact h1

/-- Length on `Multiplicative (Fin d → ℕ)` is the sum of its components. -/
@[simp, grind =]
theorem length_multiplicative_fin (α : Multiplicative (Fin d → ℕ)) :
    length α = ∑ i : Fin d, (Multiplicative.toAdd α) i := by rfl

/-- `Multiplicative (Fin d → ℕ)` has trivial length kernel. -/
instance instHasTrivialLengthKernelMultiplicativeFinPi :
    HasTrivialLengthKernel (Multiplicative (Fin d → ℕ)) where
  length_eq_zero_iff α := by
    constructor
    · intro h
      change ∑ i : Fin d, (Multiplicative.toAdd α) i = 0 at h
      rw [Finset.sum_eq_zero_iff] at h
      apply Multiplicative.toAdd.injective
      ext i
      exact h i (Finset.mem_univ i)
    · rintro rfl
      exact length_one

/-- `Multiplicative (Fin d → ℕ)` satisfies grade-one right cancellation. -/
instance instHasGradeOneRightCancelMultiplicativeFinPi :
    HasGradeOneRightCancel (Multiplicative (Fin d → ℕ)) where
  eq_of_mul_right {x y w} _ _ h := by
    have hadd : Multiplicative.toAdd x + Multiplicative.toAdd w =
        Multiplicative.toAdd y + Multiplicative.toAdd w := congrArg Multiplicative.toAdd h
    exact Multiplicative.toAdd.injective (add_right_cancel hadd)

/-- The `i`-th standard basis multi-index in `Multiplicative (Fin d → ℕ)`. -/
def stdBasisFin (i : Fin d) : Multiplicative (Fin d → ℕ) :=
  Multiplicative.ofAdd (Pi.single i 1)

/-- Definitional unfolding of `StronglyGradedMonoid.stdBasisFin`. -/
theorem stdBasisFin_def (i : Fin d) :
    stdBasisFin i = Multiplicative.ofAdd (Pi.single i 1) := by rfl

/-- Evaluation of `stdBasisFin i` in additive coordinates. -/
@[simp, grind =]
theorem toAdd_stdBasisFin (i : Fin d) :
    Multiplicative.toAdd (stdBasisFin i) = Pi.single i 1 := by rfl

/-- Every standard basis multi-index has length `1`. -/
theorem length_stdBasisFin (i : Fin d) : length (stdBasisFin i) = 1 := by
  simp [length_multiplicative_fin]

/-- Characterization of grade-one elements in `Multiplicative (Fin d → ℕ)`. -/
theorem length_multiplicative_fin_eq_one_iff (α : Multiplicative (Fin d → ℕ)) :
    length α = 1 ↔ ∃ i : Fin d, α = stdBasisFin i := by
  constructor
  · intro h
    change ∑ i : Fin d, (Multiplicative.toAdd α) i = 1 at h
    have hex : ∃ i : Fin d, (Multiplicative.toAdd α) i ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ i : Fin d, (Multiplicative.toAdd α) i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨i, hi⟩ := hex
    have hval : (Multiplicative.toAdd α) i = 1 := by
      have hle : (Multiplicative.toAdd α) i ≤ ∑ j : Fin d, (Multiplicative.toAdd α) j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    refine ⟨i, Multiplicative.toAdd.injective ?_⟩
    ext j
    simp only [toAdd_stdBasisFin, Pi.single_apply]
    split_ifs with hji
    · subst hji; exact hval
    · have hsum2 : (Multiplicative.toAdd α) i + (Multiplicative.toAdd α) j ≤
          ∑ k : Fin d, (Multiplicative.toAdd α) k := by
        have := Finset.sum_le_sum_of_subset (f := fun k ↦ (Multiplicative.toAdd α) k)
          (s := {i, j}) (t := Finset.univ) (Finset.subset_univ _)
        rwa [Finset.sum_pair (Ne.symm hji)] at this
      omega
  · rintro ⟨i, rfl⟩
    exact length_stdBasisFin i

/-- In `Multiplicative (Fin d → ℕ)`, the right divisibility order `rightLE` coincides with the
componentwise partial order `≤` on `Fin d → ℕ`. -/
theorem rightLE_multiplicative_fin_iff (α β : Multiplicative (Fin d → ℕ)) :
    rightLE α β ↔ Multiplicative.toAdd α ≤ Multiplicative.toAdd β := by
  constructor
  · rintro ⟨γ, rfl⟩ i
    change (Multiplicative.toAdd α) i ≤ (Multiplicative.toAdd α) i + (Multiplicative.toAdd γ) i
    exact Nat.le_add_right _ _
  · intro h
    refine ⟨Multiplicative.ofAdd (fun i ↦ (Multiplicative.toAdd β) i - (Multiplicative.toAdd α) i),
      ?_⟩
    apply Multiplicative.toAdd.injective
    ext i
    change (Multiplicative.toAdd α) i +
      ((Multiplicative.toAdd β) i - (Multiplicative.toAdd α) i) = (Multiplicative.toAdd β) i
    exact Nat.add_sub_of_le (h i)

/-- In `Multiplicative (Fin d → ℕ)`, `β` is an immediate predecessor of `α` if and only if
`α = stdBasisFin i * β` for some coordinate `i : Fin d`, equivalently `β` is obtained from `α`
by decrementing a positive coordinate `i` by `1`. -/
theorem mem_immediatePreds_multiplicative_fin_iff (α β : Multiplicative (Fin d → ℕ)) :
    β ∈ immediatePreds α ↔
      ∃ i : Fin d, 0 < (Multiplicative.toAdd α) i ∧
        Multiplicative.toAdd β = Function.update (Multiplicative.toAdd α) i
          ((Multiplicative.toAdd α) i - 1) := by
  constructor
  · rintro ⟨x, hx, hxβ⟩
    obtain ⟨i, rfl⟩ := (length_multiplicative_fin_eq_one_iff x).mp hx
    have hcoord : ∀ j : Fin d,
        Pi.single (M := fun _ ↦ ℕ) i 1 j + (Multiplicative.toAdd β) j =
          (Multiplicative.toAdd α) j := by
      intro j
      exact congrFun (congrArg Multiplicative.toAdd hxβ) j
    refine ⟨i, ?_, ?_⟩
    · have := hcoord i
      simp only [Pi.single_eq_same] at this
      omega
    · ext j
      by_cases hji : j = i
      · subst hji
        have := hcoord j
        simp only [Pi.single_eq_same, Function.update_self] at this ⊢
        omega
      · have := hcoord j
        simp only [Pi.single_eq_of_ne hji, zero_add, Function.update_of_ne hji] at this ⊢
        exact this
  · rintro ⟨i, hi, hβ⟩
    refine ⟨stdBasisFin i, length_stdBasisFin i, Multiplicative.toAdd.injective ?_⟩
    ext j
    change Pi.single (M := fun _ ↦ ℕ) i 1 j + (Multiplicative.toAdd β) j =
      (Multiplicative.toAdd α) j
    rw [hβ]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, Function.update_self]
      omega
    · simp only [Pi.single_eq_of_ne hji, zero_add, Function.update_of_ne hji]

end FinPiInstance

section ProdInstance

variable {M N : Type*} [Monoid M] [Monoid N] [StronglyGradedMonoid M] [StronglyGradedMonoid N]

/-- The direct product of two strongly graded monoids is strongly graded with
`length (x, y) = length x + length y`. -/
instance instProd : StronglyGradedMonoid (M × N) where
  length p := length p.1 + length p.2
  length_one := by simp
  length_mul p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, length_mul]
    omega
  exists_mul_of_length_eq_add {n m p} hp := by
    let a : ℕ := min (length p.1) n
    let b : ℕ := length p.1 - a
    have hab : length p.1 = a + b := by omega
    have hcd : length p.2 = (n - a) + (m - b) := by omega
    obtain ⟨u₁, v₁, hu₁, hv₁, huv₁⟩ := exists_mul_of_length_eq_add hab
    obtain ⟨u₂, v₂, hu₂, hv₂, huv₂⟩ := exists_mul_of_length_eq_add hcd
    refine ⟨(u₁, u₂), (v₁, v₂), ?_, ?_, ?_⟩
    · change length u₁ + length u₂ = n
      omega
    · change length v₁ + length v₂ = m
      omega
    · exact Prod.ext huv₁ huv₂

/-- Length on `M × N` is the sum of component lengths. -/
@[simp, grind =]
theorem length_prod (p : M × N) : length p = length p.1 + length p.2 := by rfl

/-- Direct product preserves `HasTrivialLengthKernel`. -/
instance instHasTrivialLengthKernelProd [HasTrivialLengthKernel M] [HasTrivialLengthKernel N] :
    HasTrivialLengthKernel (M × N) where
  length_eq_zero_iff p := by
    simp only [length_prod, Nat.add_eq_zero_iff, length_eq_zero_iff, Prod.ext_iff, Prod.fst_one,
      Prod.snd_one]

/-- Direct product preserves `HasGradeOneRightCancel` (under trivial length kernels). -/
instance instHasGradeOneRightCancelProd [HasTrivialLengthKernel M] [HasTrivialLengthKernel N]
    [HasGradeOneRightCancel M] [HasGradeOneRightCancel N] :
    HasGradeOneRightCancel (M × N) where
  eq_of_mul_right {p q r} hp _ hmul := by
    have h1 : p.1 * r.1 = q.1 * r.1 := congrArg Prod.fst hmul
    have h2 : p.2 * r.2 = q.2 * r.2 := congrArg Prod.snd hmul
    have hlen1 : length p.1 + length r.1 = length q.1 + length r.1 := by
      rw [← length_mul, h1, length_mul]
    have hlen2 : length p.2 + length r.2 = length q.2 + length r.2 := by
      rw [← length_mul, h2, length_mul]
    have hpq1 : length p.1 = length q.1 := by omega
    have hpq2 : length p.2 = length q.2 := by omega
    rcases Nat.eq_zero_or_pos (length p.1) with hp1 | hp1
    · have hp1' : p.1 = 1 := (length_eq_zero_iff p.1).mp hp1
      have hq1' : q.1 = 1 := (length_eq_zero_iff q.1).mp (hpq1.symm.trans hp1)
      have hp2 : length p.2 = 1 := by simp only [length_prod] at hp; omega
      have hq2 : length q.2 = 1 := hpq2.symm.trans hp2
      exact Prod.ext (hp1'.trans hq1'.symm)
        (HasGradeOneRightCancel.eq_of_mul_right hp2 hq2 h2)
    · have hp2 : length p.2 = 0 := by simp only [length_prod] at hp; omega
      have hp2' : p.2 = 1 := (length_eq_zero_iff p.2).mp hp2
      have hq2' : q.2 = 1 := (length_eq_zero_iff q.2).mp (hpq2.symm.trans hp2)
      have hp1_eq : length p.1 = 1 := by simp only [length_prod] at hp; omega
      have hq1_eq : length q.1 = 1 := hpq1.symm.trans hp1_eq
      exact Prod.ext (HasGradeOneRightCancel.eq_of_mul_right hp1_eq hq1_eq h1)
        (hp2'.trans hq2'.symm)

end ProdInstance

/-! ### Canonical Quotient Homomorphism from `FreeMonoid (grade M 1)` -/

section EvalHom

variable (M : Type*) [Monoid M] [StronglyGradedMonoid M]

/-- The canonical monoid homomorphism `FreeMonoid (grade M 1) →* M` evaluating words of
grade-one elements in `M`. -/
def evalHom : FreeMonoid (grade M 1) →* M :=
  FreeMonoid.lift Subtype.val

/-- Definitional unfolding of `StronglyGradedMonoid.evalHom`. -/
theorem evalHom_def : evalHom M = FreeMonoid.lift (Subtype.val : grade M 1 → M) := by rfl

/-- Evaluation of a single-letter word under `evalHom`. -/
@[simp, grind =]
theorem evalHom_of (x : grade M 1) : evalHom M (FreeMonoid.of x) = x.1 :=
  FreeMonoid.lift_eval_of _ _

/-- `evalHom M` preserves length. -/
@[simp, grind =]
theorem length_evalHom (w : FreeMonoid (grade M 1)) : length (evalHom M w) = length w := by
  induction w using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [FreeMonoid.ofList_cons, map_mul, evalHom_of, length_mul, length_mul, a.2,
        length_freeMonoid_of, ih]

/-- Under trivial length kernel, `evalHom M` is surjective. -/
theorem evalHom_surjective [HasTrivialLengthKernel M] :
    Function.Surjective (evalHom M) := by
  intro w
  obtain ⟨l, -, hl1, rfl⟩ := exists_list_prod_of_length (n := length w) rfl
  induction l with
  | nil => exact ⟨1, map_one _⟩
  | cons a l ih =>
    have ha : a ∈ grade M 1 := hl1 a (by simp)
    obtain ⟨u, hu⟩ := ih fun b hb ↦ hl1 b (by simp [hb])
    refine ⟨FreeMonoid.of ⟨a, ha⟩ * u, ?_⟩
    rw [map_mul, evalHom_of, hu, List.prod_cons]

end EvalHom

/-! ### Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

/-- A nontrivial strongly graded monoid with trivial length kernel that fails grade-one right
cancellation: it has identity `one`, two distinct grade-one elements `genLeft` and `genRight`,
and a single element `deg n` in each grade `n + 2`, with all products of total length `≥ 2`
collapsing to the unique element of that grade. -/
inductive CollapsedGradeOneMonoid : Type
  /-- The identity element (grade `0`). -/
  | one
  /-- First grade-one generator. -/
  | genLeft
  /-- Second grade-one generator. -/
  | genRight
  /-- Unique element of grade `n + 2`. -/
  | deg (n : ℕ)
  deriving DecidableEq

namespace CollapsedGradeOneMonoid

/-- Length function on `CollapsedGradeOneMonoid`. -/
def len : CollapsedGradeOneMonoid → ℕ
  | one => 0
  | genLeft => 1
  | genRight => 1
  | deg n => n + 2

/-- Multiplication on `CollapsedGradeOneMonoid`. -/
def mul : CollapsedGradeOneMonoid → CollapsedGradeOneMonoid → CollapsedGradeOneMonoid
  | one, y => y
  | x, one => x
  | x, y => deg (len x + len y - 2)

/-- Additivity of `len` under `mul` on `CollapsedGradeOneMonoid`. -/
theorem len_mul (x y : CollapsedGradeOneMonoid) : len (mul x y) = len x + len y := by
  cases x <;> cases y <;> simp [mul, len] <;> omega

/-- Monoid structure on `CollapsedGradeOneMonoid`. -/
instance : Monoid CollapsedGradeOneMonoid where
  one := one
  mul := mul
  one_mul y := by cases y <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    cases x <;> cases y <;> cases z <;> simp [mul, len] <;> omega

/-- `CollapsedGradeOneMonoid` is nontrivial (`genLeft ≠ genRight`). -/
instance : Nontrivial CollapsedGradeOneMonoid :=
  ⟨⟨genLeft, genRight, by decide⟩⟩

/-- Strong grading on `CollapsedGradeOneMonoid` by `len`. -/
instance : StronglyGradedMonoid CollapsedGradeOneMonoid where
  length := len
  length_one := by rfl
  length_mul := len_mul
  exists_mul_of_length_eq_add {n m w} hw := by
    let rep : ℕ → CollapsedGradeOneMonoid
      | 0 => one
      | 1 => genLeft
      | k + 2 => deg k
    have hrep : ∀ k, len (rep k) = k := by
      intro k
      match k with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => rfl
    cases n with
    | zero =>
      refine ⟨one, w, rfl, by omega, one_mul w⟩
    | succ n' =>
      cases m with
      | zero =>
        refine ⟨w, one, by omega, rfl, mul_one w⟩
      | succ m' =>
        refine ⟨rep (n' + 1), rep (m' + 1), hrep _, hrep _, ?_⟩
        cases w with
        | one => simp [len] at hw
        | genLeft => simp [len] at hw; omega
        | genRight => simp [len] at hw; omega
        | deg k =>
          have hk : k = n' + m' := by simp [len] at hw; omega
          subst hk
          change mul (rep (n' + 1)) (rep (m' + 1)) = deg (n' + m')
          cases n' <;> cases m' <;> simp [rep, mul, len] <;> omega

/-- `CollapsedGradeOneMonoid` satisfies trivial length kernel. -/
instance : HasTrivialLengthKernel CollapsedGradeOneMonoid where
  length_eq_zero_iff w := by
    cases w <;> simp [StronglyGradedMonoid.length, len]
    rfl

/-- `CollapsedGradeOneMonoid` fails `HasGradeOneRightCancel`. -/
theorem not_hasGradeOneRightCancel : ¬ HasGradeOneRightCancel CollapsedGradeOneMonoid := by
  intro h
  have hmul : genLeft * genLeft = genRight * genLeft := by rfl
  have heq : genLeft = genRight :=
    @HasGradeOneRightCancel.eq_of_mul_right CollapsedGradeOneMonoid _ _ h
      genLeft genRight genLeft rfl rfl hmul
  exact (by decide : genLeft ≠ genRight) heq

end CollapsedGradeOneMonoid

/-- A nontrivial strongly graded monoid failing `HasTrivialLengthKernel`: `ℕ × Bool` (with
addition on `ℕ` and XOR on `Bool`) graded by its `ℕ`-coordinate. -/
structure ParityGradedNat where
  /-- The `ℕ`-grade coordinate. -/
  deg : ℕ
  /-- The `ℤ/2ℤ`-parity coordinate in grade `0`. -/
  parity : Bool
  deriving DecidableEq

namespace ParityGradedNat

/-- Monoid structure on `ParityGradedNat` (addition on `deg`, XOR on `parity`). -/
instance : Monoid ParityGradedNat where
  one := ⟨0, false⟩
  mul x y := ⟨x.deg + y.deg, xor x.parity y.parity⟩
  one_mul x := by
    cases x with | mk d p =>
    change ParityGradedNat.mk (0 + d) (xor false p) = ⟨d, p⟩
    cases p <;> simp
  mul_one x := by
    cases x with | mk d p =>
    change ParityGradedNat.mk (d + 0) (xor p false) = ⟨d, p⟩
    cases p <;> simp
  mul_assoc x y z := by
    cases x with | mk d₁ p₁ =>
    cases y with | mk d₂ p₂ =>
    cases z with | mk d₃ p₃ =>
    change ParityGradedNat.mk (d₁ + d₂ + d₃) (xor (xor p₁ p₂) p₃) =
      ParityGradedNat.mk (d₁ + (d₂ + d₃)) (xor p₁ (xor p₂ p₃))
    cases p₁ <;> cases p₂ <;> cases p₃ <;> simp [Nat.add_assoc]

/-- `ParityGradedNat` is nontrivial (`⟨0, false⟩ ≠ ⟨0, true⟩`). -/
instance : Nontrivial ParityGradedNat :=
  ⟨⟨⟨0, false⟩, ⟨0, true⟩, by decide⟩⟩

/-- Strong grading on `ParityGradedNat` by the `deg` coordinate. -/
instance : StronglyGradedMonoid ParityGradedNat where
  length x := x.deg
  length_one := by rfl
  length_mul _ _ := by rfl
  exists_mul_of_length_eq_add {n m w} hw :=
    ⟨⟨n, false⟩, ⟨m, w.parity⟩, rfl, rfl, by
      cases w with | mk d p =>
      dsimp only at hw
      cases p <;> simp [HMul.hMul, Mul.mul, hw]⟩

/-- `ParityGradedNat` fails `HasTrivialLengthKernel`. -/
theorem not_hasTrivialLengthKernel : ¬ HasTrivialLengthKernel ParityGradedNat := by
  intro h
  have h0 : length (⟨0, true⟩ : ParityGradedNat) = 0 := by rfl
  have heq : (⟨0, true⟩ : ParityGradedNat) = 1 :=
    (@HasTrivialLengthKernel.length_eq_zero_iff ParityGradedNat _ _ h ⟨0, true⟩).mp h0
  exact (by decide : (⟨0, true⟩ : ParityGradedNat) ≠ ⟨0, false⟩) heq

end ParityGradedNat

/-- Positive witness: there exists a nontrivial strongly graded monoid satisfying both
`HasTrivialLengthKernel` and `HasGradeOneRightCancel`. -/
theorem exists_nontrivial_hasTrivialLengthKernel_and_hasGradeOneRightCancel :
    ∃ (M : Type) (_ : Monoid M) (_ : Nontrivial M) (_ : StronglyGradedMonoid M),
      HasTrivialLengthKernel M ∧ HasGradeOneRightCancel M := by
  refine ⟨FreeMonoid (Fin 2), inferInstance, ?_, inferInstance, inferInstance, inferInstance⟩
  exact ⟨⟨FreeMonoid.of 0, FreeMonoid.of 1, fun h ↦ by
    have := FreeMonoid.of_injective h
    exact (by decide : (0 : Fin 2) ≠ 1) this⟩⟩

/-- Negative witness for `HasTrivialLengthKernel` on a nontrivial strongly graded monoid. -/
theorem exists_nontrivial_not_hasTrivialLengthKernel :
    ∃ (M : Type) (_ : Monoid M) (_ : Nontrivial M) (_ : StronglyGradedMonoid M),
      ¬ HasTrivialLengthKernel M :=
  ⟨ParityGradedNat, inferInstance, inferInstance, inferInstance,
    ParityGradedNat.not_hasTrivialLengthKernel⟩

/-- Negative witness for `HasGradeOneRightCancel` on a nontrivial strongly graded monoid with
trivial length kernel. -/
theorem exists_nontrivial_not_hasGradeOneRightCancel :
    ∃ (M : Type) (_ : Monoid M) (_ : Nontrivial M) (_ : StronglyGradedMonoid M),
      HasTrivialLengthKernel M ∧ ¬ HasGradeOneRightCancel M :=
  ⟨CollapsedGradeOneMonoid, inferInstance, inferInstance, inferInstance, inferInstance,
    CollapsedGradeOneMonoid.not_hasGradeOneRightCancel⟩

end Witnesses

end StronglyGradedMonoid

end PaperLib
