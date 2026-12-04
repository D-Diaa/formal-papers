module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int

/-!
# Integer Grid Boxes, Direction-Preserving Maps, and Axis-Aligned Unit Cubes

This module formalizes standard basis vectors, discrete Brouwer direction vectors,
$\ell_\infty$-closeness, integer grid boxes, and direction-preserving and bounded grid vector
fields on $\mathbb{Z}^d$, together with axis-aligned $i$-dimensional unit cubes, their
$(i-1)$-dimensional facets, and the codimension-$2$ facet-sharing parity lemmas.

## Main declarations

- `Combinatorics.Grid.stdBasisVec`, `Combinatorics.Grid.firstBasisVecs`: $k$-th standard unit
  vector $\mathbf{e}_k \in \mathbb{Z}^d$ and the first $m$ standard unit vectors
  $\{\mathbf{e}_0, \ldots, \mathbf{e}_{m-1}\}$.
- `Combinatorics.Grid.IsDirectionVector`, `Combinatorics.Grid.IsLInfClose`: discrete Brouwer
  direction vectors and $\ell_\infty$-closeness on $\mathbb{Z}^d$.
- `Combinatorics.Grid.gridBox`, `Combinatorics.Grid.gridBox_eq_Icc`,
  `Combinatorics.Grid.standardGrid`, `Combinatorics.Grid.paddedGrid`: axis-aligned integer grid
  boxes, $[n]^d$, and $\{0, \ldots, n + 1\}^d$.
- `Combinatorics.Grid.IsDirectionPreservingOn`, `Combinatorics.Grid.IsDirectionPreserving`,
  `Combinatorics.Grid.IsBoundedGridFnOn`, `Combinatorics.Grid.IsBoundedGridFn`:
  direction-preserving and bounded grid vector fields.
- `Combinatorics.Grid.UnitCube`, `Combinatorics.Grid.UnitCube.vertices`,
  `Combinatorics.Grid.UnitCube.facet`, `Combinatorics.Grid.UnitCube.facets`,
  `Combinatorics.Grid.fullUnitCube`: axis-aligned unit cubes in $\mathbb{Z}^d$, their vertices and
  $(i-1)$-dimensional facets, and full-dimensional unit $d$-cubes.
- `Combinatorics.Grid.even_card_of_involution`,
  `Combinatorics.Grid.UnitCube.mem_facets_iff_dim_and_subset`,
  `Combinatorics.Grid.UnitCube.even_sum_card_facets_filter`,
  `Combinatorics.Grid.UnitCube.even_card_facets_odd`,
  `Combinatorics.Grid.UnitCube.not_odd_card_facets_odd`: fixed-point-free involution parity,
  intrinsic vertex characterization of facets, and codimension-$2$ face-sharing parity.
-/

@[expose] public section

namespace Combinatorics.Grid

section DirectionVector

/-- The $k$-th standard unit vector $\mathbf{e}_k \in \mathbb{Z}^d$, with $1$ at coordinate $k$
and $0$ elsewhere. -/
def stdBasisVec (d : ℕ) (k : Fin d) : Fin d → ℤ := Pi.single k 1

/-- Definitional expansion of `Combinatorics.Grid.stdBasisVec`. -/
lemma stdBasisVec_def (d : ℕ) (k : Fin d) : stdBasisVec d k = Pi.single k 1 := rfl

/-- Evaluating `Combinatorics.Grid.stdBasisVec` of index $k$ at coordinate $k$ gives $1$. -/
@[simp, grind =] lemma stdBasisVec_self {d : ℕ} (k : Fin d) : stdBasisVec d k k = 1 :=
  Pi.single_eq_same k 1

/-- Evaluating `Combinatorics.Grid.stdBasisVec` of index $k$ at any coordinate $j \ne k$ gives
$0$. -/
lemma stdBasisVec_ne {d : ℕ} {k j : Fin d} (h : j ≠ k) : stdBasisVec d k j = 0 :=
  Pi.single_eq_of_ne h 1

/-- Coordinate evaluation of `Combinatorics.Grid.stdBasisVec`. -/
lemma stdBasisVec_apply {d : ℕ} (k j : Fin d) :
    stdBasisVec d k j = if j = k then 1 else 0 :=
  Pi.single_apply k 1 j

/-- The map $k \mapsto \mathbf{e}_k$ is injective. -/
lemma stdBasisVec_injective (d : ℕ) : Function.Injective (stdBasisVec d) := fun k j h ↦ by
  have hk := congr_fun h k
  rw [stdBasisVec_self] at hk; by_contra hne; rw [stdBasisVec_ne hne] at hk; omega

/-- Every standard basis vector $\mathbf{e}_k$ is nonzero. -/
lemma stdBasisVec_ne_zero {d : ℕ} (k : Fin d) : stdBasisVec d k ≠ 0 := fun h ↦ by
  have hk : stdBasisVec d k k = 0 := congr_fun h k
  rw [stdBasisVec_self] at hk; omega

/-- The set of the first $m$ standard unit vectors $\{\mathbf{e}_0, \ldots, \mathbf{e}_{m-1}\}$ in
$\mathbb{Z}^d$ (indexed by $0 \le k < \min(m, d)$). -/
def firstBasisVecs (d m : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.univ.filter (fun k : Fin d ↦ k.val < m)).image (stdBasisVec d)

/-- Definitional expansion of `Combinatorics.Grid.firstBasisVecs`. -/
lemma firstBasisVecs_def (d m : ℕ) :
    firstBasisVecs d m =
      (Finset.univ.filter (fun k : Fin d ↦ k.val < m)).image (stdBasisVec d) := rfl

/-- Membership characterization for `Combinatorics.Grid.firstBasisVecs`. -/
@[simp, grind =] lemma mem_firstBasisVecs {d m : ℕ} {v : Fin d → ℤ} :
    v ∈ firstBasisVecs d m ↔ ∃ k : Fin d, k.val < m ∧ stdBasisVec d k = v := by
  simp only [firstBasisVecs_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Taking the first $0$ standard basis vectors gives the empty finset. -/
@[simp, grind =] lemma firstBasisVecs_zero (d : ℕ) : firstBasisVecs d 0 = ∅ := by
  ext v; simp

/-- The set `Combinatorics.Grid.firstBasisVecs` of the first $m + 1$ standard unit vectors in
$\mathbb{Z}^d$ splits into the first $m$ standard unit vectors and, when $m < d$, the single
vector $\mathbf{e}_m$ (`Combinatorics.Grid.stdBasisVec`). -/
lemma mem_firstBasisVecs_succ {d m : ℕ} {v : Fin d → ℤ} :
    v ∈ firstBasisVecs d (m + 1) ↔
      v ∈ firstBasisVecs d m ∨ ∃ hm : m < d, v = stdBasisVec d ⟨m, hm⟩ := by
  simp only [mem_firstBasisVecs]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact Or.inl ⟨k, hlt, rfl⟩
    · exact Or.inr ⟨heq ▸ k.isLt, congr_arg (stdBasisVec d) (Fin.ext heq)⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨hm, rfl⟩)
    · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩

/-- A vector $v \in \mathbb{Z}^d$ is a valid discrete Brouwer direction if
$v \in \{\mathbf{0}, \pm \mathbf{e}_0, \ldots, \pm \mathbf{e}_{d-1}\}$. -/
def IsDirectionVector {d : ℕ} (v : Fin d → ℤ) : Prop :=
  v = 0 ∨ ∃ k : Fin d, v = stdBasisVec d k ∨ v = -stdBasisVec d k

/-- Definitional expansion of `Combinatorics.Grid.IsDirectionVector`. -/
lemma isDirectionVector_def {d : ℕ} (v : Fin d → ℤ) :
    IsDirectionVector v = (v = 0 ∨ ∃ k : Fin d, v = stdBasisVec d k ∨ v = -stdBasisVec d k) :=
  rfl

/-- Definitional unfolding of `Combinatorics.Grid.IsDirectionVector`. -/
@[simp, grind =] lemma isDirectionVector_iff {d : ℕ} {v : Fin d → ℤ} :
    IsDirectionVector v ↔ v = 0 ∨ ∃ k : Fin d, v = stdBasisVec d k ∨ v = -stdBasisVec d k :=
  Iff.rfl

/-- The zero vector $\mathbf{0} \in \mathbb{Z}^d$ is a valid direction vector. -/
lemma isDirectionVector_zero (d : ℕ) : IsDirectionVector (0 : Fin d → ℤ) :=
  Or.inl rfl

/-- Every standard basis vector $\mathbf{e}_k$ is a valid direction vector. -/
lemma isDirectionVector_stdBasisVec {d : ℕ} (k : Fin d) :
    IsDirectionVector (stdBasisVec d k) := Or.inr ⟨k, Or.inl rfl⟩

/-- Every negated standard basis vector $-\mathbf{e}_k$ is a valid direction vector. -/
lemma isDirectionVector_neg_stdBasisVec {d : ℕ} (k : Fin d) :
    IsDirectionVector (-stdBasisVec d k) := Or.inr ⟨k, Or.inr rfl⟩

/-- Two points $x, y \in \mathbb{Z}^d$ are at $\ell_\infty$-distance at most $1$
($\|x - y\|_\infty \le 1$). -/
def IsLInfClose {d : ℕ} (x y : Fin d → ℤ) : Prop := ∀ j : Fin d, |x j - y j| ≤ 1

/-- Definitional expansion of `Combinatorics.Grid.IsLInfClose`. -/
lemma isLInfClose_def {d : ℕ} (x y : Fin d → ℤ) :
    IsLInfClose x y = ∀ j : Fin d, |x j - y j| ≤ 1 := rfl

/-- Definitional unfolding of `Combinatorics.Grid.IsLInfClose`. -/
@[simp, grind =] lemma isLInfClose_iff {d : ℕ} {x y : Fin d → ℤ} :
    IsLInfClose x y ↔ ∀ j : Fin d, |x j - y j| ≤ 1 := Iff.rfl

/-- Every point $x \in \mathbb{Z}^d$ is $\ell_\infty$-close to itself. -/
lemma isLInfClose_refl {d : ℕ} (x : Fin d → ℤ) : IsLInfClose x x := fun _ ↦ by
  simp only [sub_self, abs_zero, zero_le_one]

/-- `Combinatorics.Grid.IsLInfClose` is symmetric. -/
lemma isLInfClose_symm {d : ℕ} {x y : Fin d → ℤ} (h : IsLInfClose x y) : IsLInfClose y x :=
  fun j ↦ abs_sub_comm (y j) (x j) ▸ h j

/-- Symmetry equivalence for `Combinatorics.Grid.IsLInfClose`. -/
lemma isLInfClose_comm {d : ℕ} {x y : Fin d → ℤ} : IsLInfClose x y ↔ IsLInfClose y x :=
  ⟨isLInfClose_symm, isLInfClose_symm⟩

/-- Every standard basis vector $\mathbf{e}_k$ is $\ell_\infty$-close to $\mathbf{0}$. -/
lemma isLInfClose_stdBasisVec_zero {d : ℕ} (k : Fin d) :
    IsLInfClose (stdBasisVec d k) 0 := by
  intro j; rw [Pi.zero_apply, sub_zero, abs_le]
  by_cases hjk : j = k
  · subst hjk; simp [stdBasisVec_self]
  · simp [stdBasisVec_ne hjk]

/-- Opposite standard basis vectors $\mathbf{e}_k$ and $-\mathbf{e}_k$ are not
$\ell_\infty$-close. -/
lemma not_isLInfClose_stdBasisVec_neg {d : ℕ} (k : Fin d) :
    ¬ IsLInfClose (stdBasisVec d k) (-stdBasisVec d k) := by
  intro h; have hk := h k
  simp only [Pi.neg_apply, stdBasisVec_self, sub_neg_eq_add, abs_le] at hk; omega

/-- Distinct-point satisfiability witness for `Combinatorics.Grid.IsLInfClose`: for $d \ge 1$,
$\mathbf{e}_0$ and $\mathbf{0}$ are distinct and $\ell_\infty$-close. -/
lemma exists_ne_isLInfClose {d : ℕ} (hd : 1 ≤ d) :
    ∃ x y : Fin d → ℤ, x ≠ y ∧ IsLInfClose x y :=
  ⟨stdBasisVec d ⟨0, hd⟩, 0, stdBasisVec_ne_zero ⟨0, hd⟩, isLInfClose_stdBasisVec_zero ⟨0, hd⟩⟩

/-- The axis-aligned integer box $\prod_{j=0}^{d-1} [a_j, b_j] \subseteq \mathbb{Z}^d$. -/
def gridBox (d : ℕ) (a b : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun j ↦ Finset.Icc (a j) (b j))

/-- Definitional expansion of `Combinatorics.Grid.gridBox`. -/
lemma gridBox_def (d : ℕ) (a b : Fin d → ℤ) :
    gridBox d a b = Fintype.piFinset (fun j ↦ Finset.Icc (a j) (b j)) := rfl

/-- `Combinatorics.Grid.gridBox` coincides with the Mathlib order interval `Finset.Icc` in the
product order on $\mathbb{Z}^d$. -/
@[simp, grind =] lemma gridBox_eq_Icc (d : ℕ) (a b : Fin d → ℤ) :
    gridBox d a b = Finset.Icc a b := rfl

/-- Coordinatewise membership characterization for `Combinatorics.Grid.gridBox`. -/
lemma mem_gridBox {d : ℕ} {a b x : Fin d → ℤ} :
    x ∈ gridBox d a b ↔ ∀ j : Fin d, a j ≤ x j ∧ x j ≤ b j := by
  simp only [gridBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The standard grid $[n]^d = \{1, \ldots, n\}^d \subseteq \mathbb{Z}^d$. -/
def standardGrid (d n : ℕ) : Finset (Fin d → ℤ) :=
  gridBox d (fun _ ↦ 1) (fun _ ↦ (n : ℤ))

/-- Definitional expansion of `Combinatorics.Grid.standardGrid`. -/
lemma standardGrid_def (d n : ℕ) :
    standardGrid d n = gridBox d (fun _ ↦ 1) (fun _ ↦ (n : ℤ)) := rfl

/-- Membership characterization for `Combinatorics.Grid.standardGrid`. -/
@[simp, grind =] lemma mem_standardGrid {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ standardGrid d n ↔ ∀ j : Fin d, 1 ≤ x j ∧ x j ≤ (n : ℤ) :=
  mem_gridBox

/-- The padded grid $\{0, 1, \ldots, n + 1\}^d \subseteq \mathbb{Z}^d$. -/
def paddedGrid (d n : ℕ) : Finset (Fin d → ℤ) :=
  gridBox d (fun _ ↦ 0) (fun _ ↦ (n : ℤ) + 1)

/-- Definitional expansion of `Combinatorics.Grid.paddedGrid`. -/
lemma paddedGrid_def (d n : ℕ) :
    paddedGrid d n = gridBox d (fun _ ↦ 0) (fun _ ↦ (n : ℤ) + 1) := rfl

/-- Membership characterization for `Combinatorics.Grid.paddedGrid`. -/
@[simp, grind =] lemma mem_paddedGrid {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ paddedGrid d n ↔ ∀ j : Fin d, 0 ≤ x j ∧ x j ≤ (n : ℤ) + 1 :=
  mem_gridBox

/-- A function $f : \mathbb{Z}^d \to \mathbb{Z}^d$ is direction-preserving on a domain $S$ if it
takes values in $\{\mathbf{0}, \pm \mathbf{e}_0, \ldots, \pm \mathbf{e}_{d-1}\}$ on $S$ and
satisfies $\|f(x) - f(y)\|_\infty \le 1$ whenever $x, y \in S$ satisfy $\|x - y\|_\infty \le 1$. -/
def IsDirectionPreservingOn {d : ℕ} (S : Set (Fin d → ℤ))
    (f : (Fin d → ℤ) → (Fin d → ℤ)) : Prop :=
  (∀ x ∈ S, IsDirectionVector (f x)) ∧
    ∀ x ∈ S, ∀ y ∈ S, IsLInfClose x y → IsLInfClose (f x) (f y)

/-- Definitional expansion of `Combinatorics.Grid.IsDirectionPreservingOn`. -/
lemma isDirectionPreservingOn_def {d : ℕ} (S : Set (Fin d → ℤ))
    (f : (Fin d → ℤ) → (Fin d → ℤ)) :
    IsDirectionPreservingOn S f =
      ((∀ x ∈ S, IsDirectionVector (f x)) ∧
        ∀ x ∈ S, ∀ y ∈ S, IsLInfClose x y → IsLInfClose (f x) (f y)) :=
  rfl

/-- Definitional unfolding of `Combinatorics.Grid.IsDirectionPreservingOn`. -/
@[simp, grind =]
lemma isDirectionPreservingOn_iff {d : ℕ} {S : Set (Fin d → ℤ)}
    {f : (Fin d → ℤ) → (Fin d → ℤ)} :
    IsDirectionPreservingOn S f ↔
      (∀ x ∈ S, IsDirectionVector (f x)) ∧
        ∀ x ∈ S, ∀ y ∈ S, IsLInfClose x y → IsLInfClose (f x) (f y) :=
  Iff.rfl

/-- Direction-preservation restricts to subsets of the domain. -/
lemma IsDirectionPreservingOn.mono {d : ℕ} {S T : Set (Fin d → ℤ)}
    {f : (Fin d → ℤ) → (Fin d → ℤ)} (h : IsDirectionPreservingOn T f) (hST : S ⊆ T) :
    IsDirectionPreservingOn S f :=
  ⟨fun x hx ↦ h.1 x (hST hx), fun x hx y hy hxy ↦ h.2 x (hST hx) y (hST hy) hxy⟩

/-- A function $f : \mathbb{Z}^d \to \mathbb{Z}^d$ is direction-preserving on $[n]^d$. -/
def IsDirectionPreserving {d : ℕ} (n : ℕ) (f : (Fin d → ℤ) → (Fin d → ℤ)) : Prop :=
  IsDirectionPreservingOn (standardGrid d n : Set (Fin d → ℤ)) f

/-- Definitional expansion of `Combinatorics.Grid.IsDirectionPreserving`. -/
lemma isDirectionPreserving_def {d : ℕ} (n : ℕ) (f : (Fin d → ℤ) → (Fin d → ℤ)) :
    IsDirectionPreserving n f =
      IsDirectionPreservingOn (standardGrid d n : Set (Fin d → ℤ)) f :=
  rfl

/-- Definitional unfolding of `Combinatorics.Grid.IsDirectionPreserving`. -/
@[simp, grind =]
lemma isDirectionPreserving_iff {d n : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)} :
    IsDirectionPreserving n f ↔ IsDirectionPreservingOn (standardGrid d n : Set (Fin d → ℤ)) f :=
  Iff.rfl

/-- A function $f : \mathbb{Z}^d \to \mathbb{Z}^d$ is bounded on a domain $S$ if $x + f(x) \in S$
for all $x \in S$. -/
def IsBoundedGridFnOn {d : ℕ} (S : Set (Fin d → ℤ)) (f : (Fin d → ℤ) → (Fin d → ℤ)) : Prop :=
  ∀ x ∈ S, x + f x ∈ S

/-- Definitional expansion of `Combinatorics.Grid.IsBoundedGridFnOn`. -/
lemma isBoundedGridFnOn_def {d : ℕ} (S : Set (Fin d → ℤ))
    (f : (Fin d → ℤ) → (Fin d → ℤ)) :
    IsBoundedGridFnOn S f = ∀ x ∈ S, x + f x ∈ S :=
  rfl

/-- Definitional unfolding of `Combinatorics.Grid.IsBoundedGridFnOn`. -/
@[simp, grind =]
lemma isBoundedGridFnOn_iff {d : ℕ} {S : Set (Fin d → ℤ)} {f : (Fin d → ℤ) → (Fin d → ℤ)} :
    IsBoundedGridFnOn S f ↔ ∀ x ∈ S, x + f x ∈ S :=
  Iff.rfl

/-- A function $f : \mathbb{Z}^d \to \mathbb{Z}^d$ is bounded on $[n]^d$ if $x + f(x) \in [n]^d$
for all $x \in [n]^d$. -/
def IsBoundedGridFn {d : ℕ} (n : ℕ) (f : (Fin d → ℤ) → (Fin d → ℤ)) : Prop :=
  IsBoundedGridFnOn (standardGrid d n : Set (Fin d → ℤ)) f

/-- Definitional expansion of `Combinatorics.Grid.IsBoundedGridFn`. -/
lemma isBoundedGridFn_def {d : ℕ} (n : ℕ) (f : (Fin d → ℤ) → (Fin d → ℤ)) :
    IsBoundedGridFn n f = IsBoundedGridFnOn (standardGrid d n : Set (Fin d → ℤ)) f :=
  rfl

/-- Definitional unfolding of `Combinatorics.Grid.IsBoundedGridFn`. -/
@[simp, grind =]
lemma isBoundedGridFn_iff {d n : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)} :
    IsBoundedGridFn n f ↔ IsBoundedGridFnOn (standardGrid d n : Set (Fin d → ℤ)) f :=
  Iff.rfl

/-- The constant standard-basis vector field $x \mapsto \mathbf{e}_k$ is direction-preserving on
any domain $S \subseteq \mathbb{Z}^d$. -/
lemma isDirectionPreservingOn_const_stdBasisVec {d : ℕ} (S : Set (Fin d → ℤ)) (k : Fin d) :
    IsDirectionPreservingOn S (fun _ ↦ stdBasisVec d k) :=
  ⟨fun x _ ↦ let _ := x; isDirectionVector_stdBasisVec k, fun x _ y _ _ ↦ by
    let _ := (x, y); exact isLInfClose_refl _⟩

/-- The constant standard-basis vector field $x \mapsto \mathbf{e}_k$ is direction-preserving on
$[n]^d$. -/
lemma isDirectionPreserving_const_stdBasisVec {d : ℕ} (n : ℕ) (k : Fin d) :
    IsDirectionPreserving n (fun _ ↦ stdBasisVec d k) :=
  isDirectionPreservingOn_const_stdBasisVec _ k

/-- The constant zero function is bounded on any domain $S$. -/
lemma isBoundedGridFnOn_zero {d : ℕ} (S : Set (Fin d → ℤ)) :
    IsBoundedGridFnOn S (fun _ ↦ 0) :=
  fun x hx ↦ by simpa only [add_zero] using hx

/-- The constant zero function is direction-preserving on any domain $S$. -/
lemma isDirectionPreservingOn_zero {d : ℕ} (S : Set (Fin d → ℤ)) :
    IsDirectionPreservingOn S (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ isDirectionVector_zero d, fun _ _ _ _ _ ↦ isLInfClose_refl 0⟩

/-- The constant zero function is bounded on $[n]^d$. -/
lemma isBoundedGridFn_zero (d n : ℕ) : IsBoundedGridFn (d := d) n (fun _ ↦ 0) :=
  isBoundedGridFnOn_zero _

/-- The constant zero function is direction-preserving on $[n]^d$. -/
lemma isDirectionPreserving_zero (d n : ℕ) : IsDirectionPreserving (d := d) n (fun _ ↦ 0) :=
  isDirectionPreservingOn_zero _

/-- Non-zero satisfiability witness for `Combinatorics.Grid.IsBoundedGridFn`: for $d \ge 1$ and
$n \ge 2$, the field sending $x$ with $x_0 = 1$ to $\mathbf{e}_0$ and other grid points to
$\mathbf{0}$ is both bounded and direction-preserving on $[n]^d$ and nonzero at
$(1, \ldots, 1) \in [n]^d$. -/
lemma exists_isBoundedGridFn_ne_zero {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ),
      IsBoundedGridFn n f ∧ IsDirectionPreserving n f ∧
        ∃ x ∈ standardGrid d n, f x ≠ 0 := by
  let k : Fin d := ⟨0, hd⟩
  have h01 : ∀ (z : Fin d → ℤ) (j : Fin d),
      0 ≤ (if z k = 1 then stdBasisVec d k else 0) j ∧
      (if z k = 1 then stdBasisVec d k else 0) j ≤ 1 := fun z j ↦ by
    split_ifs
    · by_cases h : j = k
      · subst h; simp
      · simp [stdBasisVec_ne h]
    · simp
  refine ⟨fun x ↦ if x k = 1 then stdBasisVec d k else 0, fun x hx ↦ ?_,
    ⟨fun x _ ↦ ?_, fun x _ y _ _ j ↦ ?_⟩, fun _ ↦ 1, ?_, ?_⟩
  · rw [Finset.mem_coe, mem_standardGrid] at hx ⊢
    intro j; have := hx j; dsimp only [Pi.add_apply]
    split_ifs with hxk
    · by_cases hjk : j = k
      · subst hjk; simp only [stdBasisVec_self]; omega
      · simp only [stdBasisVec_ne hjk, add_zero]; omega
    · simp only [Pi.zero_apply, add_zero]; omega
  · dsimp only
    split_ifs <;> [exact isDirectionVector_stdBasisVec k; exact isDirectionVector_zero d]
  · have := h01 x j; have := h01 y j; dsimp only; rw [abs_le]; omega
  · rw [mem_standardGrid]; intro _; omega
  · simp [stdBasisVec_ne_zero k]

private lemma not_isDirectionVector_const_two {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsDirectionVector (fun _ : Fin d ↦ (2 : ℤ)) := by
  rintro (h0 | ⟨k, hk | hk⟩)
  · have h := congr_fun h0 ⟨0, hd⟩; simp at h
  · have h := congr_fun hk k; simp [stdBasisVec_self] at h
  · have h := congr_fun hk k; simp [stdBasisVec_self] at h

/-- Non-tautology witness: for $d \ge 1$, there exists a vector in $\mathbb{Z}^d$ that is not a
direction vector. -/
lemma exists_not_isDirectionVector {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : Fin d → ℤ, ¬ IsDirectionVector v :=
  ⟨fun _ ↦ 2, not_isDirectionVector_const_two hd⟩

/-- Non-tautology witness: for $d \ge 1$, there exist points in $\mathbb{Z}^d$ that are not
$\ell_\infty$-close. -/
lemma exists_not_isLInfClose {d : ℕ} (hd : 1 ≤ d) :
    ∃ x y : Fin d → ℤ, ¬ IsLInfClose x y :=
  ⟨stdBasisVec d ⟨0, hd⟩, -stdBasisVec d ⟨0, hd⟩, not_isLInfClose_stdBasisVec_neg ⟨0, hd⟩⟩

/-- Non-tautology witness: for $d \ge 1$ and $n \ge 1$, there exists a function on $\mathbb{Z}^d$
that is not direction-preserving on $[n]^d$. -/
lemma exists_not_isDirectionPreserving {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ), ¬ IsDirectionPreserving n f := by
  refine ⟨fun _ _ ↦ 2, fun h ↦ not_isDirectionVector_const_two hd ?_⟩
  exact h.1 (fun _ : Fin d ↦ (1 : ℤ)) (mem_standardGrid.mpr fun _ ↦ by omega)

/-- Non-tautology witness: for $d \ge 1$ and $n \ge 1$, there exists a function on $\mathbb{Z}^d$
that is not bounded on $[n]^d$. -/
lemma exists_not_isBoundedGridFn {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ), ¬ IsBoundedGridFn n f := by
  refine ⟨fun _ ↦ stdBasisVec d ⟨0, hd⟩, fun h ↦ ?_⟩
  have hx : (fun _ : Fin d ↦ (n : ℤ)) ∈ standardGrid d n := mem_standardGrid.mpr fun _ ↦ by omega
  have hmem := (mem_standardGrid.mp (h _ hx)) ⟨0, hd⟩
  simp only [Pi.add_apply, stdBasisVec_self] at hmem; omega

/-- Non-tautology witness: for $d \ge 1$ and any nonempty domain $S \subseteq \mathbb{Z}^d$, there
exists a function on $\mathbb{Z}^d$ that is not direction-preserving on $S$. -/
lemma exists_not_isDirectionPreservingOn {d : ℕ} (hd : 1 ≤ d) {S : Set (Fin d → ℤ)}
    (hS : S.Nonempty) :
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ), ¬ IsDirectionPreservingOn S f := by
  rcases hS with ⟨x, hx⟩
  exact ⟨fun _ _ ↦ 2, fun h ↦ not_isDirectionVector_const_two hd (h.1 x hx)⟩

/-- Non-tautology witness: on any nonempty proper subset $S \subsetneq \mathbb{Z}^d$, there exists
a function on $\mathbb{Z}^d$ that is not bounded on $S$. -/
lemma exists_not_isBoundedGridFnOn {d : ℕ} {S : Set (Fin d → ℤ)} (hS : S.Nonempty)
    (hSn : S ≠ Set.univ) :
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ), ¬ IsBoundedGridFnOn S f := by
  rcases hS with ⟨x, hx⟩
  have hne : ∃ y, y ∉ S := by
    by_contra h
    push Not at h
    exact hSn (Set.eq_univ_of_forall h)
  rcases hne with ⟨y, hy⟩
  refine ⟨fun _ ↦ y - x, fun h ↦ hy ?_⟩
  simpa only [add_sub_cancel] using h x hx

/-- Separation witness: for $d \ge 1$ and $n \ge 1$, there exists a direction-preserving function
on $[n]^d$ that is not bounded on $[n]^d$. -/
lemma exists_isDirectionPreserving_and_not_isBoundedGridFn {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ), IsDirectionPreserving n f ∧ ¬ IsBoundedGridFn n f := by
  refine ⟨fun _ ↦ stdBasisVec d ⟨0, hd⟩, isDirectionPreserving_const_stdBasisVec n ⟨0, hd⟩,
    fun h ↦ ?_⟩
  have hx : (fun _ : Fin d ↦ (n : ℤ)) ∈ standardGrid d n := mem_standardGrid.mpr fun _ ↦ by omega
  have hmem := (mem_standardGrid.mp (h _ hx)) ⟨0, hd⟩
  simp only [Pi.add_apply, stdBasisVec_self] at hmem; omega

/-- Separation witness: for $d \ge 2$ and $n \ge 2$, there exists a bounded function on $[n]^d$
that is not direction-preserving on $[n]^d$. -/
lemma exists_isBoundedGridFn_and_not_isDirectionPreserving {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ), IsBoundedGridFn n f ∧ ¬ IsDirectionPreserving n f := by
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := by simp [k₀, k₁]
  let v : Fin d → ℤ := stdBasisVec d k₀ + stdBasisVec d k₁
  refine ⟨fun x ↦ if x = (fun _ ↦ 1) then v else 0, fun x hx ↦ ?_, fun hdp ↦ ?_⟩
  · rw [Finset.mem_coe, mem_standardGrid] at hx ⊢
    intro j; have := hx j; dsimp only [Pi.add_apply]
    split_ifs with h1
    · subst h1
      dsimp only [v, Pi.add_apply]
      by_cases hj0 : j = k₀
      · subst hj0; simp only [stdBasisVec_self, stdBasisVec_ne hk01]; omega
      · by_cases hj1 : j = k₁
        · subst hj1; simp only [stdBasisVec_self, stdBasisVec_ne hk01.symm]; omega
        · simp only [stdBasisVec_ne hj0, stdBasisVec_ne hj1]; omega
    · simp only [Pi.zero_apply, add_zero]; omega
  · have h1mem : (fun _ : Fin d ↦ (1 : ℤ)) ∈ standardGrid d n :=
      mem_standardGrid.mpr fun _ ↦ by omega
    have hv : IsDirectionVector v := by simpa using hdp.1 (fun _ ↦ 1) h1mem
    rcases hv with h0 | ⟨k, hk | hk⟩
    · have := congr_fun h0 k₀
      simp [v, stdBasisVec_self, stdBasisVec_ne hk01] at this
    · by_cases hkk0 : k = k₀
      · subst hkk0
        have := congr_fun hk k₁
        simp [v, stdBasisVec_self, stdBasisVec_ne hk01.symm] at this
      · have := congr_fun hk k₀
        simp [v, stdBasisVec_self, stdBasisVec_ne hk01, stdBasisVec_ne (Ne.symm hkk0)] at this
    · have := congr_fun hk k₀
      by_cases hkk0 : k = k₀
      · subst hkk0; simp [v, stdBasisVec_self, stdBasisVec_ne hk01] at this
      · simp [v, stdBasisVec_self, stdBasisVec_ne hk01, stdBasisVec_ne (Ne.symm hkk0)] at this

/-- Separation witness for the $\ell_\infty$-Lipschitz condition: for $d \ge 1$ and $n \ge 2$,
there exists a function taking only valid direction vectors everywhere that is not
direction-preserving on $[n]^d$. -/
lemma exists_directionVector_and_not_isDirectionPreserving {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ),
      (∀ x, IsDirectionVector (f x)) ∧ ¬ IsDirectionPreserving n f := by
  let k : Fin d := ⟨0, hd⟩
  let f : (Fin d → ℤ) → (Fin d → ℤ) :=
    fun x ↦ if x k = 1 then stdBasisVec d k else -stdBasisVec d k
  refine ⟨f, fun x ↦ ?_, fun hdp ↦ ?_⟩
  · dsimp only [f]
    split_ifs
    · exact isDirectionVector_stdBasisVec k
    · exact isDirectionVector_neg_stdBasisVec k
  · let x : Fin d → ℤ := fun _ ↦ 1
    let y : Fin d → ℤ := Function.update x k 2
    have hx : x ∈ standardGrid d n := mem_standardGrid.mpr fun _ ↦ by simp [x]; omega
    have hy : y ∈ standardGrid d n := mem_standardGrid.mpr fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [y, x]; omega
      · simp [y, x, hjk]; omega
    have hxy : IsLInfClose x y := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [y, x, abs_le]
      · simp [y, x, hjk]
    have hclose := hdp.2 x hx y hy hxy
    have hfx : f x = stdBasisVec d k := by simp [f, x]
    have hfy : f y = -stdBasisVec d k := by simp [f, y]
    rw [hfx, hfy] at hclose
    exact not_isLInfClose_stdBasisVec_neg k hclose

end DirectionVector

section UnitCube

/-- An axis-aligned unit cube in $\mathbb{Z}^d$, specified by its minimum vertex $x^0$ and the
set $D$ of coordinates along which it has side length $1$ (and side length $0$ elsewhere). -/
@[ext]
structure UnitCube (d : ℕ) where
  /-- The minimum vertex (base corner) of the unit cube. -/
  base : Fin d → ℤ
  /-- The set of active coordinate directions of the unit cube. -/
  dirs : Finset (Fin d)

/-- Decidable equality on `Combinatorics.Grid.UnitCube`. -/
instance instDecidableEqUnitCube (d : ℕ) : DecidableEq (UnitCube d) :=
  fun C₁ C₂ ↦ decidable_of_iff (C₁.base = C₂.base ∧ C₁.dirs = C₂.dirs) UnitCube.ext_iff.symm

/-- The dimension of a unit cube is the number of active coordinate directions. -/
def UnitCube.dim {d : ℕ} (C : UnitCube d) : ℕ := C.dirs.card

/-- Definitional expansion of `Combinatorics.Grid.UnitCube.dim`. -/
@[simp, grind =] lemma UnitCube.dim_eq_card_dirs {d : ℕ} (C : UnitCube d) :
    C.dim = C.dirs.card := rfl

/-- The finite set of vertices of a unit cube $C \subseteq \mathbb{Z}^d$. -/
def UnitCube.vertices {d : ℕ} (C : UnitCube d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun j ↦ if j ∈ C.dirs then {C.base j, C.base j + 1} else {C.base j})

/-- Definitional expansion of `Combinatorics.Grid.UnitCube.vertices`. -/
lemma UnitCube.vertices_def {d : ℕ} (C : UnitCube d) :
    C.vertices =
      Fintype.piFinset (fun j ↦ if j ∈ C.dirs then {C.base j, C.base j + 1} else {C.base j}) :=
  rfl

/-- Membership characterization for `Combinatorics.Grid.UnitCube.vertices`. -/
@[simp, grind =] lemma UnitCube.mem_vertices {d : ℕ} {C : UnitCube d} {x : Fin d → ℤ} :
    x ∈ C.vertices ↔
      ∀ j : Fin d,
        if j ∈ C.dirs then x j = C.base j ∨ x j = C.base j + 1 else x j = C.base j := by
  simp only [UnitCube.vertices_def, Fintype.mem_piFinset]
  exact forall_congr' fun j ↦ by by_cases hj : j ∈ C.dirs <;> simp [hj]

/-- The base corner (`Combinatorics.Grid.UnitCube.base`) of $C$ is a vertex of $C$. -/
lemma UnitCube.base_mem_vertices {d : ℕ} (C : UnitCube d) : C.base ∈ C.vertices :=
  UnitCube.mem_vertices.mpr fun j ↦ by by_cases hj : j ∈ C.dirs <;> simp [hj]

/-- Every vertex $x$ of a unit cube $C$ satisfies $C.\mathrm{base}_j \le x_j$ in each coordinate
$j$. -/
lemma UnitCube.base_le_of_mem_vertices {d : ℕ} {C : UnitCube d} {x : Fin d → ℤ}
    (hx : x ∈ C.vertices) (j : Fin d) : C.base j ≤ x j := by
  have h := UnitCube.mem_vertices.mp hx j
  split_ifs at h with hj <;> omega

/-- Every vertex $x$ of a unit cube $C$ satisfies $x_j \le C.\mathrm{base}_j + 1$ in each
coordinate $j$. -/
lemma UnitCube.le_base_add_one_of_mem_vertices {d : ℕ} {C : UnitCube d} {x : Fin d → ℤ}
    (hx : x ∈ C.vertices) (j : Fin d) : x j ≤ C.base j + 1 := by
  have h := UnitCube.mem_vertices.mp hx j
  split_ifs at h with hj <;> omega

/-- Any two vertices of the same unit cube $C$ are at $\ell_\infty$-distance at most $1$. -/
lemma UnitCube.isLInfClose_of_mem_vertices {d : ℕ} {C : UnitCube d} {x y : Fin d → ℤ}
    (hx : x ∈ C.vertices) (hy : y ∈ C.vertices) : IsLInfClose x y := fun j ↦ by
  have := C.base_le_of_mem_vertices hx j; have := C.le_base_add_one_of_mem_vertices hx j
  have := C.base_le_of_mem_vertices hy j; have := C.le_base_add_one_of_mem_vertices hy j
  rw [abs_le]; omega

/-- A $0$-dimensional unit cube $(x_0, \emptyset)$ has $\{x_0\}$ as its singleton vertex set. -/
@[simp, grind =] lemma UnitCube.vertices_empty_dirs {d : ℕ} (base : Fin d → ℤ) :
    (UnitCube.mk base ∅).vertices = {base} := by
  ext x; simp only [UnitCube.mem_vertices, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton]
  exact ⟨fun h ↦ funext h, fun h j ↦ congr_fun h j⟩

/-- For any active direction $k$, moving the base vertex by $1$ along $k$ yields a vertex of the
unit cube. -/
lemma UnitCube.update_base_mem_vertices {d : ℕ} (F : UnitCube d) {k : Fin d}
    (hk : k ∈ F.dirs) : Function.update F.base k (F.base k + 1) ∈ F.vertices := by
  rw [UnitCube.mem_vertices]; intro j
  by_cases hjk : j = k
  · subst hjk; simp [hk]
  · simp only [Function.update_of_ne hjk]; by_cases hj : j ∈ F.dirs <;> simp [hj]

/-- If all vertices of a unit cube $F$ have the same $j$-th coordinate $c$, then
$j \notin F.\mathrm{dirs}$. -/
lemma UnitCube.notMem_dirs_of_coord_eq {d : ℕ} {F : UnitCube d} {j : Fin d} {c : ℤ}
    (h : ∀ x ∈ F.vertices, x j = c) : j ∉ F.dirs := fun hj_mem ↦ by
  have h1 := h F.base F.base_mem_vertices
  have h2 := h _ (F.update_base_mem_vertices hj_mem)
  simp only [Function.update_self] at h2; omega

/-- The facet of $C$ obtained by fixing coordinate $j$ to $C.\mathrm{base}_j$ ($b = \mathrm{false}$)
or $C.\mathrm{base}_j + 1$ ($b = \mathrm{true}$) and removing $j$ from the active directions
(`Combinatorics.Grid.UnitCube.dirs`) of $C$. -/
def UnitCube.facet {d : ℕ} (C : UnitCube d) (j : Fin d) (b : Bool) : UnitCube d where
  base := Function.update C.base j (if b then C.base j + 1 else C.base j)
  dirs := C.dirs.erase j

/-- Definitional expansion of `Combinatorics.Grid.UnitCube.facet`. -/
lemma UnitCube.facet_def {d : ℕ} (C : UnitCube d) (j : Fin d) (b : Bool) :
    C.facet j b =
      ⟨Function.update C.base j (if b then C.base j + 1 else C.base j), C.dirs.erase j⟩ :=
  rfl

/-- Base vertex of `Combinatorics.Grid.UnitCube.facet` on $C$ at $(j, b)$. -/
@[simp, grind =] lemma UnitCube.facet_base {d : ℕ} (C : UnitCube d) (j : Fin d) (b : Bool) :
    (C.facet j b).base = Function.update C.base j (if b then C.base j + 1 else C.base j) := rfl

/-- Active coordinate directions of `Combinatorics.Grid.UnitCube.facet` on $C$ at $(j, b)$ equal
`Finset.erase` of $j$ from `Combinatorics.Grid.UnitCube.dirs` of $C$. -/
@[simp, grind =] lemma UnitCube.facet_dirs {d : ℕ} (C : UnitCube d) (j : Fin d) (b : Bool) :
    (C.facet j b).dirs = C.dirs.erase j := rfl

/-- Restricting a unit cube $C$ along an active coordinate $j \in C.\mathrm{dirs}$ reduces its
dimension by $1$. -/
lemma UnitCube.facet_dim {d : ℕ} {C : UnitCube d} {j : Fin d} (hj : j ∈ C.dirs) (b : Bool) :
    (C.facet j b).dim = C.dim - 1 := by
  simp only [UnitCube.dim_eq_card_dirs, UnitCube.facet_dirs, Finset.card_erase_of_mem hj]

/-- Every vertex of a facet (`Combinatorics.Grid.UnitCube.facet`) of $C$ along
$j \in C.\mathrm{dirs}$ is a vertex of $C$. -/
lemma UnitCube.facet_vertices_subset {d : ℕ} {C : UnitCube d} {j : Fin d} (hj : j ∈ C.dirs)
    (b : Bool) :
    (C.facet j b).vertices ⊆ C.vertices := by
  intro x hx; rw [UnitCube.mem_vertices] at hx ⊢; intro k; have hxk := hx k
  by_cases hkj : k = j
  · subst hkj
    simp only [UnitCube.facet_dirs, UnitCube.facet_base, Finset.mem_erase, ne_eq,
      not_true_eq_false, false_and, ↓reduceIte, Function.update_self, hj] at hxk ⊢
    cases b <;> simp_all
  · simpa only [UnitCube.facet_dirs, UnitCube.facet_base, Finset.mem_erase, ne_eq, hkj,
      not_false_eq_true, true_and, Function.update_of_ne hkj] using hxk

/-- For $j \in C.\mathrm{dirs}$, a vertex $x \in V(C)$ lies in the vertex set of the $(j, b)$-facet
(`Combinatorics.Grid.UnitCube.facet`) iff $x_j$ equals $C.\mathrm{base}_j + 1$
($b = \mathrm{true}$) or $C.\mathrm{base}_j$ ($b = \mathrm{false}$). -/
lemma UnitCube.mem_facet_vertices_iff {d : ℕ} {C : UnitCube d} {j : Fin d} (hj : j ∈ C.dirs)
    (b : Bool) {x : Fin d → ℤ} (hx : x ∈ C.vertices) :
    x ∈ (C.facet j b).vertices ↔ x j = if b then C.base j + 1 else C.base j := by
  constructor
  · intro hxf
    simpa only [UnitCube.facet_dirs, UnitCube.facet_base, Finset.mem_erase, ne_eq,
      not_true_eq_false, false_and, ↓reduceIte, Function.update_self] using
      UnitCube.mem_vertices.mp hxf j
  · intro hxj; rw [UnitCube.mem_vertices]; intro k
    by_cases hkj : k = j
    · subst hkj; simp [hj, hxj]
    · simp only [UnitCube.facet_dirs, UnitCube.facet_base, Finset.mem_erase, ne_eq, hkj,
        not_false_eq_true, true_and, Function.update_of_ne hkj]
      exact UnitCube.mem_vertices.mp hx k

/-- If $V(F) \subseteq V(C)$, then every active coordinate direction of $F$ is also active in
$C$. -/
lemma UnitCube.dirs_subset_of_vertices_subset {d : ℕ} {F C : UnitCube d}
    (hsub : F.vertices ⊆ C.vertices) : F.dirs ⊆ C.dirs := by
  intro k hk
  have hbase_mem : F.base ∈ C.vertices := hsub F.base_mem_vertices
  have hyC : Function.update F.base k (F.base k + 1) ∈ C.vertices :=
    hsub (F.update_base_mem_vertices hk)
  by_contra hkC
  have h1 := UnitCube.mem_vertices.mp hbase_mem k
  have h2 := UnitCube.mem_vertices.mp hyC k
  simp only [hkC, ↓reduceIte, Function.update_self] at h1 h2; omega

/-- If $V(F) \subseteq V(C)$ and $k \in F.\mathrm{dirs}$, then $F$ and $C$ have the same $k$-th
base coordinate (`Combinatorics.Grid.UnitCube.base`). -/
lemma UnitCube.base_eq_of_subset_of_mem_dirs {d : ℕ} {F C : UnitCube d}
    (hsub : F.vertices ⊆ C.vertices) {k : Fin d} (hk : k ∈ F.dirs) : F.base k = C.base k := by
  have hbase_mem : F.base ∈ C.vertices := hsub F.base_mem_vertices
  have hyC : Function.update F.base k (F.base k + 1) ∈ C.vertices :=
    hsub (F.update_base_mem_vertices hk)
  have h1 := C.base_le_of_mem_vertices hbase_mem k
  have h2 := C.le_base_add_one_of_mem_vertices hyC k
  simp only [Function.update_self] at h2; omega

/-- The finite set of all $(i-1)$-dimensional facets of a unit cube $C$. -/
def UnitCube.facets {d : ℕ} (C : UnitCube d) : Finset (UnitCube d) :=
  C.dirs.biUnion (fun j ↦ {C.facet j false, C.facet j true})

/-- Definitional expansion of `Combinatorics.Grid.UnitCube.facets`. -/
lemma UnitCube.facets_def {d : ℕ} (C : UnitCube d) :
    C.facets = C.dirs.biUnion (fun j ↦ {C.facet j false, C.facet j true}) := rfl

/-- Membership characterization for `Combinatorics.Grid.UnitCube.facets`. -/
@[simp, grind =]
lemma UnitCube.mem_facets {d : ℕ} {C F : UnitCube d} :
    F ∈ C.facets ↔ ∃ j ∈ C.dirs, F = C.facet j false ∨ F = C.facet j true := by
  simp only [UnitCube.facets_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

/-- Vertex-level characterization of `Combinatorics.Grid.UnitCube.facets`: for an
$(i + 1)$-dimensional unit cube $C$, a unit cube $F$ is a facet of $C$ iff $F$ has dimension $i$
and $V(F) \subseteq V(C)$. -/
lemma UnitCube.mem_facets_iff_dim_and_subset {d i : ℕ} {C F : UnitCube d} (hC : C.dim = i + 1) :
    F ∈ C.facets ↔ F.dim = i ∧ F.vertices ⊆ C.vertices := by
  rw [UnitCube.mem_facets]
  constructor
  · rintro ⟨j, hj, rfl | rfl⟩
    · exact ⟨by rw [C.facet_dim hj false, hC, Nat.add_sub_cancel],
        C.facet_vertices_subset hj false⟩
    · exact ⟨by rw [C.facet_dim hj true, hC, Nat.add_sub_cancel],
        C.facet_vertices_subset hj true⟩
  · rintro ⟨hF_dim, hsub⟩
    rw [UnitCube.dim_eq_card_dirs] at hC hF_dim
    have hdirs_sub : F.dirs ⊆ C.dirs := UnitCube.dirs_subset_of_vertices_subset hsub
    have hnot_sub : ¬ C.dirs ⊆ F.dirs := fun hsub' ↦ by have := Finset.card_le_card hsub'; omega
    obtain ⟨j, hjC, hjF⟩ := Finset.not_subset.mp hnot_sub
    have hdirs_eq : F.dirs = C.dirs.erase j := by
      refine Finset.eq_of_subset_of_card_le (fun k hk ↦ Finset.mem_erase.mpr ⟨?_, hdirs_sub hk⟩) ?_
      · rintro rfl; exact hjF hk
      · rw [Finset.card_erase_of_mem hjC]; omega
    have hbase_C : F.base ∈ C.vertices := hsub F.base_mem_vertices
    have hj_val := UnitCube.mem_vertices.mp hbase_C j
    simp only [hjC, ↓reduceIte] at hj_val
    have hother : ∀ k ≠ j, F.base k = C.base k := fun k hkj ↦ by
      by_cases hkF : k ∈ F.dirs
      · exact UnitCube.base_eq_of_subset_of_mem_dirs hsub hkF
      · have hkC : k ∉ C.dirs := fun hkC ↦ hkF (hdirs_eq ▸ Finset.mem_erase.mpr ⟨hkj, hkC⟩)
        simpa [hkC] using UnitCube.mem_vertices.mp hbase_C k
    refine ⟨j, hjC, ?_⟩
    rcases hj_val with hj0 | hj1
    · left; ext k
      · by_cases hkj : k = j
        · subst hkj; simp [hj0]
        · simp [hother k hkj]
      · simp [hdirs_eq]
    · right; ext k
      · by_cases hkj : k = j
        · subst hkj; simp [hj1]
        · simp only [UnitCube.facet_base, ↓reduceIte, Function.update_of_ne hkj, hother k hkj]
      · simp [hdirs_eq]

/-- The $d$-dimensional unit cube with base vertex $u$ and all $d$ coordinate directions active. -/
def fullUnitCube (d : ℕ) (u : Fin d → ℤ) : UnitCube d where
  base := u
  dirs := Finset.univ

/-- Definitional expansion of `Combinatorics.Grid.fullUnitCube`. -/
lemma fullUnitCube_def (d : ℕ) (u : Fin d → ℤ) : fullUnitCube d u = ⟨u, Finset.univ⟩ := rfl

/-- The base vertex of `Combinatorics.Grid.fullUnitCube` at $u$ is $u$. -/
@[simp, grind =] lemma fullUnitCube_base {d : ℕ} (u : Fin d → ℤ) :
    (fullUnitCube d u).base = u := rfl

/-- The active coordinate set of `Combinatorics.Grid.fullUnitCube` is `Finset.univ`. -/
@[simp, grind =] lemma fullUnitCube_dirs {d : ℕ} (u : Fin d → ℤ) :
    (fullUnitCube d u).dirs = Finset.univ := rfl

/-- The dimension of `Combinatorics.Grid.fullUnitCube` in $\mathbb{Z}^d$ is $d$. -/
lemma fullUnitCube_dim (d : ℕ) (u : Fin d → ℤ) : (fullUnitCube d u).dim = d := by
  simp

end UnitCube

section FacetParity

/-- If a finite set $S$ admits a fixed-point-free involution $\tau$, then $|S|$ is even. -/
lemma even_card_of_involution {α : Type*} (S : Finset α) (τ : α → α)
    (hmem : ∀ x ∈ S, τ x ∈ S) (hinv : ∀ x ∈ S, τ (τ x) = x) (hne : ∀ x ∈ S, τ x ≠ x) :
    Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hcard, Finset.card_empty]; exact Even.zero
    · have hτx : τ x ∈ S := hmem x hx
      have hx_erase : x ∈ S.erase (τ x) := Finset.mem_erase.mpr ⟨(hne x hx).symm, hx⟩
      set S' := (S.erase (τ x)).erase x
      have hcard' : S'.card + 2 = n := by
        dsimp only [S']
        have := Finset.card_erase_add_one hτx; have := Finset.card_erase_add_one hx_erase; omega
      have hmem' : ∀ y ∈ S', τ y ∈ S' := by
        intro y hy; simp only [S', Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hyx, hyτx, hyS⟩
        refine ⟨fun hτyx ↦ hyτx ?_, fun hτyτx ↦ hyx ?_, hmem y hyS⟩
        · have h1 := congr_arg τ hτyx; rwa [hinv y hyS] at h1
        · have h1 := congr_arg τ hτyτx; rwa [hinv y hyS, hinv x hx] at h1
      have hsub : ∀ y ∈ S', y ∈ S :=
        fun y hy ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have heven' : Even S'.card :=
        ih S'.card (by omega) S' hmem' (fun y hy ↦ hinv y (hsub y hy))
          (fun y hy ↦ hne y (hsub y hy)) rfl
      have h2 : Even (S'.card + 2) := heven'.add (by decide)
      rwa [hcard'] at h2

/-- A finite sum of natural numbers is odd iff the number of odd summands is odd. -/
lemma odd_sum_iff_odd_card_filter_odd {α : Type*} (S : Finset α) (g : α → ℕ) :
    Odd (∑ x ∈ S, g x) ↔ Odd (S.filter (fun x ↦ Odd (g x))).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.filter_insert]
    by_cases hodd : Odd (g a)
    · have hnot : a ∉ s.filter (fun x ↦ Odd (g x)) := fun h ↦ has (Finset.mem_filter.mp h).1
      simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem hnot]
      rcases hodd with ⟨k, hk⟩
      rcases Nat.even_or_odd (∑ x ∈ s, g x) with ⟨m, hm⟩ | hsum_odd
      · have hnot_odd_card : ¬ Odd (s.filter (fun x ↦ Odd (g x))).card :=
          mt ih.mpr (Nat.not_odd_iff_even.mpr ⟨m, hm⟩)
        rcases Nat.not_odd_iff_even.mp hnot_odd_card with ⟨c, hc⟩
        exact iff_of_true ⟨k + m, by omega⟩ ⟨c, by omega⟩
      · rcases ih.mp hsum_odd with ⟨c, hc⟩; rcases hsum_odd with ⟨m, hm⟩
        exact iff_of_false (Nat.not_odd_iff_even.mpr ⟨k + m + 1, by omega⟩)
          (Nat.not_odd_iff_even.mpr ⟨c + 1, by omega⟩)
    · simp only [hodd, ↓reduceIte]
      rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; rw [← ih]
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - k, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨k + m, by omega⟩⟩

/-- If two facets of $C$ (`Combinatorics.Grid.UnitCube.facet`) at $(j_1, b_1)$ and $(j_2, b_2)$
with $j_1 \in C.\mathrm{dirs}$ are equal, then $j_1 = j_2$. -/
lemma UnitCube.facet_inj_dir_of_mem_dirs {d : ℕ} {C : UnitCube d} {j₁ j₂ : Fin d}
    (hj₁ : j₁ ∈ C.dirs) {b₁ b₂ : Bool} (h : C.facet j₁ b₁ = C.facet j₂ b₂) :
    j₁ = j₂ := by
  have hdirs : C.dirs.erase j₁ = C.dirs.erase j₂ := congr_arg UnitCube.dirs h
  by_contra hne
  exact (Finset.mem_erase.mp (hdirs ▸ Finset.mem_erase.mpr ⟨hne, hj₁⟩)).1 rfl

/-- If two facets of $C$ (`Combinatorics.Grid.UnitCube.facet`) at $(j_1, b_1)$ and $(j_2, b_2)$
with $j_1 \in C.\mathrm{dirs}$ are equal, then $b_1 = b_2$. -/
lemma UnitCube.facet_inj_bool_of_mem_dirs {d : ℕ} {C : UnitCube d} {j₁ j₂ : Fin d}
    (hj₁ : j₁ ∈ C.dirs) {b₁ b₂ : Bool} (h : C.facet j₁ b₁ = C.facet j₂ b₂) :
    b₁ = b₂ := by
  have hj : j₁ = j₂ := C.facet_inj_dir_of_mem_dirs hj₁ h
  subst hj
  have hbase := congr_fun (congr_arg UnitCube.base h) j₁
  simp only [UnitCube.facet_base, Function.update_self] at hbase
  cases b₁ <;> cases b₂ <;> simp_all

/-- Taking facets along two distinct coordinates $j_1 \ne j_2$ commutes. -/
lemma UnitCube.facet_comm {d : ℕ} (C : UnitCube d) {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂)
    (b₁ b₂ : Bool) :
    (C.facet j₁ b₁).facet j₂ b₂ = (C.facet j₂ b₂).facet j₁ b₁ := by
  ext k
  · simp only [UnitCube.facet_base, Function.update_of_ne hne.symm, Function.update_of_ne hne]
    rw [Function.update_comm hne]
  · simp only [UnitCube.facet_dirs, Finset.mem_erase, and_left_comm]

/-- For a unit cube $C$, its facet set (`Combinatorics.Grid.UnitCube.facets`) is the image of
$C.\mathrm{dirs} \times \{\mathrm{false}, \mathrm{true}\}$ under `Combinatorics.Grid.UnitCube.facet`
applied to $C$. -/
lemma UnitCube.facets_eq_image {d : ℕ} (C : UnitCube d) :
    C.facets =
      (C.dirs ×ˢ ({false, true} : Finset Bool)).image (fun p ↦ C.facet p.1 p.2) := by
  ext F
  simp only [UnitCube.mem_facets, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]
  exact ⟨fun ⟨j, hj, h⟩ ↦ h.elim (fun h ↦ ⟨j, false, ⟨hj, Or.inl rfl⟩, h.symm⟩)
      (fun h ↦ ⟨j, true, ⟨hj, Or.inr rfl⟩, h.symm⟩),
    fun ⟨j, _, ⟨hj, hb⟩, hF⟩ ↦ hb.elim (fun h ↦ ⟨j, hj, Or.inl (h ▸ hF.symm)⟩)
      (fun h ↦ ⟨j, hj, Or.inr (h ▸ hF.symm)⟩)⟩

/-- Sending $(j, b)$ to `Combinatorics.Grid.UnitCube.facet` of $C$ at $(j, b)$ is injective on
$C.\mathrm{dirs} \times \{\mathrm{false}, \mathrm{true}\}$. -/
lemma UnitCube.injOn_facet {d : ℕ} (C : UnitCube d) :
    Set.InjOn (fun p : Fin d × Bool ↦ C.facet p.1 p.2)
      ↑(C.dirs ×ˢ ({false, true} : Finset Bool)) := by
  rintro ⟨j₁, b₁⟩ hp₁ ⟨j₂, b₂⟩ _ h
  have hj₁ : j₁ ∈ C.dirs := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1
  exact Prod.ext (C.facet_inj_dir_of_mem_dirs hj₁ h) (C.facet_inj_bool_of_mem_dirs hj₁ h)

/-- Filtering the facets (`Combinatorics.Grid.UnitCube.facets`) of $C$ by a predicate $P$ has the
same cardinality as filtering the parameter domain
$C.\mathrm{dirs} \times \{\mathrm{false}, \mathrm{true}\}$. -/
lemma UnitCube.card_facets_filter_eq {d : ℕ} (C : UnitCube d) (P : UnitCube d → Prop)
    [DecidablePred P] :
    (C.facets.filter P).card =
      ((C.dirs ×ˢ ({false, true} : Finset Bool)).filter (fun p ↦ P (C.facet p.1 p.2))).card := by
  rw [C.facets_eq_image, Finset.filter_image]
  exact Finset.card_image_of_injOn (C.injOn_facet.mono fun p hp ↦ (Finset.mem_filter.mp hp).1)

private lemma sum_card_filter_erase_product {d : ℕ} (dirs : Finset (Fin d)) (B : Finset Bool)
    (Q : (Fin d × Bool) → (Fin d × Bool) → Prop) [∀ p q, Decidable (Q p q)] :
    ∑ p ∈ dirs ×ˢ B, (((dirs.erase p.1) ×ˢ B).filter (fun q ↦ Q p q)).card =
      (((dirs ×ˢ B) ×ˢ (dirs ×ˢ B)).filter (fun pq ↦ pq.2.1 ≠ pq.1.1 ∧ Q pq.1 pq.2)).card := by
  have hprod :
      ∑ p ∈ dirs ×ˢ B, ((dirs ×ˢ B).filter (fun q ↦ q.1 ≠ p.1 ∧ Q p q)).card =
        (((dirs ×ˢ B) ×ˢ (dirs ×ˢ B)).filter (fun pq ↦ pq.2.1 ≠ pq.1.1 ∧ Q pq.1 pq.2)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [← hprod]
  refine Finset.sum_congr rfl fun p _ ↦ congr_arg Finset.card ?_
  ext ⟨j, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]; tauto

/-- In any unit cube $C$, the sum over all facets $F \in C.\mathrm{facets}$ of the number of facets
of $F$ satisfying $P$ is even, since each codimension-$2$ face is shared by two facets of $C$. -/
lemma UnitCube.even_sum_card_facets_filter {d : ℕ} (C : UnitCube d) (P : UnitCube d → Prop)
    [DecidablePred P] :
    Even (∑ F ∈ C.facets, (F.facets.filter P).card) := by
  set B : Finset Bool := {false, true}
  rw [C.facets_eq_image, Finset.sum_image C.injOn_facet,
    Finset.sum_congr rfl fun p _ ↦ (C.facet p.1 p.2).card_facets_filter_eq P]
  simp only [UnitCube.facet_dirs]
  rw [sum_card_filter_erase_product]
  set S := ((C.dirs ×ˢ B) ×ˢ (C.dirs ×ˢ B)).filter
    (fun pq ↦ pq.2.1 ≠ pq.1.1 ∧ P ((C.facet pq.1.1 pq.1.2).facet pq.2.1 pq.2.2))
  refine even_card_of_involution S Prod.swap ?_ (fun _ _ ↦ Prod.swap_swap _) ?_
  · rintro ⟨⟨j₁, b₁⟩, ⟨j₂, b₂⟩⟩ hx
    simp only [S, Finset.mem_filter, Finset.mem_product, Prod.swap_prod_mk] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, C.facet_comm hx.2.1 b₂ b₁ ▸ hx.2.2⟩
  · rintro ⟨⟨j₁, b₁⟩, ⟨j₂, b₂⟩⟩ hx hEq
    exact (Finset.mem_filter.mp hx).2.1
      (congr_arg (fun z : (Fin d × Bool) × (Fin d × Bool) ↦ z.1.1) hEq)

/-- In any unit cube $C$, the number of facets $F \in C.\mathrm{facets}$ having an odd number of
sub-facets satisfying $P$ is even. -/
lemma UnitCube.even_card_facets_odd {d : ℕ} (C : UnitCube d) (P : UnitCube d → Prop)
    [DecidablePred P] :
    Even (C.facets.filter (fun F ↦ Odd (F.facets.filter P).card)).card := by
  rw [← Nat.not_odd_iff_even, ← odd_sum_iff_odd_card_filter_odd, Nat.not_odd_iff_even]
  exact C.even_sum_card_facets_filter P

/-- In any unit cube $C$, the number of facets $F \in C.\mathrm{facets}$ having an odd number of
sub-facets satisfying $P$ is not odd. -/
lemma UnitCube.not_odd_card_facets_odd {d : ℕ} (C : UnitCube d) (P : UnitCube d → Prop)
    [DecidablePred P] :
    ¬ Odd (C.facets.filter (fun F ↦ Odd (F.facets.filter P).card)).card :=
  Nat.not_odd_iff_even.mpr (C.even_card_facets_odd P)

end FacetParity

end Combinatorics.Grid
