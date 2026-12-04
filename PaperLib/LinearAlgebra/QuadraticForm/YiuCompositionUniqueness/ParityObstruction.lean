module

public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Rectangle Parity Obstruction to Consistent Signability

An odd-cardinality family (in particular, an odd-length list) of `2 × 2` submatrix rectangles
`(row₀, row₁, col₀, col₁)` (`row₀ ≠ row₁`, `col₀ ≠ col₁`) in an arbitrary matrix
`M : Matrix m n γ` whose corners cover every grid position `(i, j)` an even number of times
obstructs the existence of any consistent `±1` signing `ε : m → n → ℤ`.

Each submatrix rectangle `(row₀, row₁, col₀, col₁)` only requires the diagonal equality
`M row₀ col₀ = M row₁ col₁` matching `Matrix.IsConsistentlySigned`; for intercalate matrices
(`M.IsIntercalate`), intercalacy automatically implies `M row₀ col₁ = M row₁ col₀`, so diagonal
equality coincides with a monochromatic `2 × 2` rectangle.

## Main definitions

* `PaperLib.Matrix.Subrectangle`: `2 × 2` submatrix rectangle specified by two row indices and
  two column indices.
* `PaperLib.Matrix.Subrectangle.corners`: list of the four corner positions of a subrectangle.
* `PaperLib.Matrix.cornerCount`: total multiplicity of a grid position across all corners of a
  list of subrectangles.

## Main results

* `PaperLib.Matrix.Subrectangle.corners_mk`, `PaperLib.Matrix.Subrectangle.corners_count_eq`:
  unfolding and multiplicity formulas for `Subrectangle.corners`.
* `PaperLib.Matrix.cornerCount_nil`, `PaperLib.Matrix.cornerCount_cons`: structural recursion
  lemmas for `cornerCount`.
* `PaperLib.Matrix.not_isConsistentlySigned_of_odd_rect_family`: parity obstruction to consistent
  signability for any finite odd-cardinality indexed family of `2 × 2` subrectangles with even
  corner multiplicities over arbitrary index types `m`, `n` with decidable equality and color type
  `γ`.
* `PaperLib.Matrix.not_isConsistentlySigned_of_odd_rect_cycle`: list-cycle specialization of
  `PaperLib.Matrix.not_isConsistentlySigned_of_odd_rect_family`.

## Source notes

None.
-/

public section

open Matrix

namespace PaperLib.Matrix

universe u v w

/-- A `2 × 2` submatrix rectangle specified by two row indices `row₀`, `row₁` and two column
indices `col₀`, `col₁`. -/
@[ext]
structure Subrectangle (m : Type u) (n : Type v) where
  /-- First row index. -/
  row₀ : m
  /-- Second row index. -/
  row₁ : m
  /-- First column index. -/
  col₀ : n
  /-- Second column index. -/
  col₁ : n

/-- The four corner positions `(row₀, col₀)`, `(row₀, col₁)`, `(row₁, col₀)`, `(row₁, col₁)` of
a `2 × 2` submatrix rectangle. -/
@[expose] def Subrectangle.corners {m : Type u} {n : Type v} (r : Subrectangle m n) :
    List (m × n) :=
  [(r.row₀, r.col₀), (r.row₀, r.col₁), (r.row₁, r.col₀), (r.row₁, r.col₁)]

/-- Unfolding lemma for `Subrectangle.corners` on `Subrectangle.mk`. -/
@[simp]
theorem Subrectangle.corners_mk {m : Type u} {n : Type v} (r₀ r₁ : m) (c₀ c₁ : n) :
    (Subrectangle.mk r₀ r₁ c₀ c₁).corners =
      [(r₀, c₀), (r₀, c₁), (r₁, c₀), (r₁, c₁)] :=
  rfl

/-- Multiplicity of grid position `(i, j)` in the corner list `r.corners` as a sum of four corner
indicator terms. -/
theorem Subrectangle.corners_count_eq {m : Type u} {n : Type v}
    [DecidableEq m] [DecidableEq n] (r : Subrectangle m n) (i : m) (j : n) :
    r.corners.count (i, j) =
      (if r.row₀ = i ∧ r.col₀ = j then 1 else 0) +
      (if r.row₀ = i ∧ r.col₁ = j then 1 else 0) +
      (if r.row₁ = i ∧ r.col₀ = j then 1 else 0) +
      (if r.row₁ = i ∧ r.col₁ = j then 1 else 0) := by
  simp only [Subrectangle.corners, List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq,
    Nat.zero_add]
  omega

/-- Total number of occurrences of grid position `(i, j)` across the four corners of all
subrectangles in `cyc`. -/
@[expose] def cornerCount {m : Type u} {n : Type v} [DecidableEq m] [DecidableEq n]
    (cyc : List (Subrectangle m n)) (i : m) (j : n) : ℕ :=
  (cyc.flatMap Subrectangle.corners).count (i, j)

/-- `cornerCount` vanishes on the empty list of subrectangles. -/
@[simp]
theorem cornerCount_nil {m : Type u} {n : Type v} [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) :
    cornerCount ([] : List (Subrectangle m n)) i j = 0 :=
  rfl

/-- `cornerCount` splits additively over list cons. -/
@[simp]
theorem cornerCount_cons {m : Type u} {n : Type v} [DecidableEq m] [DecidableEq n]
    (r : Subrectangle m n) (cyc : List (Subrectangle m n)) (i : m) (j : n) :
    cornerCount (r :: cyc) i j = r.corners.count (i, j) + cornerCount cyc i j := by
  simp only [cornerCount, List.flatMap_cons, List.count_append]

private def signExponent (x : ℤ) : ZMod 2 :=
  if x = -1 then 1 else 0

private theorem signExponent_neg_one : signExponent (-1) = 1 := rfl

private theorem signExponent_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    signExponent (x * y) = signExponent x + signExponent y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private theorem pm_one_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private theorem list_map_sum_eq_sum_count {α : Type*} [DecidableEq α]
    (S : Finset α) (xs : List α) (hxs : ∀ p ∈ xs, p ∈ S) (f : α → ZMod 2) :
    (xs.map f).sum = ∑ p ∈ S, (xs.count p : ZMod 2) * f p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ S := hxs x List.mem_cons_self
    have hxs' : ∀ p ∈ xs, p ∈ S := fun p hp ↦ hxs p (List.mem_cons_of_mem x hp)
    rw [List.map_cons, List.sum_cons, ih hxs']
    have hsum : ∑ p ∈ S, ((x :: xs).count p : ZMod 2) * f p =
        (∑ p ∈ S, (xs.count p : ZMod 2) * f p) + ∑ p ∈ S, (if x = p then f p else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [List.count_cons]
      simp only [beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq S x f]
    simp only [hx, ↓reduceIte, add_comm]

/-- Parity obstruction to consistent signability for an arbitrary finite odd-cardinality family
of `2 × 2` subrectangles `(row₀, row₁, col₀, col₁)` (`row₀ ≠ row₁`, `col₀ ≠ col₁`,
`M row₀ col₀ = M row₁ col₁`) whose corner multiplicities sum to an even integer at every grid
position `(i, j)`. -/
theorem not_isConsistentlySigned_of_odd_rect_family {ι : Type*} [Fintype ι]
    {m : Type u} {n : Type v} {γ : Type w} [DecidableEq m] [DecidableEq n]
    (M : Matrix m n γ) (rects : ι → Subrectangle m n)
    (hodd : Odd (Fintype.card ι))
    (hrects : ∀ t : ι, (rects t).row₀ ≠ (rects t).row₁ ∧ (rects t).col₀ ≠ (rects t).col₁ ∧
      M (rects t).row₀ (rects t).col₀ = M (rects t).row₁ (rects t).col₁)
    (heven : ∀ i j, Even (∑ t : ι, (rects t).corners.count (i, j)))
    (ε : m → n → ℤ) :
    ¬ M.IsConsistentlySigned ε := by
  intro hε
  let s : m × n → ZMod 2 := fun p ↦ signExponent (ε p.fst p.snd)
  let S : Finset (m × n) := Finset.univ.biUnion fun t : ι ↦ (rects t).corners.toFinset
  have hrect_eq : ∀ t : ι, (1 : ZMod 2) = ∑ p ∈ S, ((rects t).corners.count p : ZMod 2) * s p := by
    intro t
    rcases hrects t with ⟨hrow, hcol, hdiag⟩
    have hneg : ε (rects t).row₀ (rects t).col₀ * ε (rects t).row₀ (rects t).col₁ *
        ε (rects t).row₁ (rects t).col₀ * ε (rects t).row₁ (rects t).col₁ = -1 :=
      hε.rect_neg_one hrow hcol hdiag
    have h1 := hε.pm_one (rects t).row₀ (rects t).col₀
    have h2 := hε.pm_one (rects t).row₀ (rects t).col₁
    have h3 := hε.pm_one (rects t).row₁ (rects t).col₀
    have h4 := hε.pm_one (rects t).row₁ (rects t).col₁
    have h12 := pm_one_mul h1 h2
    have h123 := pm_one_mul h12 h3
    have hs : s ((rects t).row₀, (rects t).col₀) + s ((rects t).row₀, (rects t).col₁) +
        s ((rects t).row₁, (rects t).col₀) + s ((rects t).row₁, (rects t).col₁) = 1 := by
      have hse := congrArg signExponent hneg
      rw [signExponent_neg_one, signExponent_mul h123 h4, signExponent_mul h12 h3,
        signExponent_mul h1 h2] at hse
      exact hse
    have hlist : ((rects t).corners.map s).sum = 1 := by
      simp only [Subrectangle.corners, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      rw [← add_assoc, ← add_assoc]
      exact hs
    have hmem : ∀ p ∈ (rects t).corners, p ∈ S := fun p hp ↦
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, List.mem_toFinset.mpr hp⟩
    rw [← hlist]
    exact list_map_sum_eq_sum_count S (rects t).corners hmem s
  have hsum : (∑ _t : ι, (1 : ZMod 2)) =
      ∑ t : ι, ∑ p ∈ S, ((rects t).corners.count p : ZMod 2) * s p :=
    Finset.sum_congr rfl fun t _ ↦ hrect_eq t
  have hlhs : (∑ _t : ι, (1 : ZMod 2)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_one]
    rcases hodd with ⟨k, hk⟩
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hrhs : (∑ t : ι, ∑ p ∈ S, ((rects t).corners.count p : ZMod 2) * s p) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [← Finset.sum_mul]
    rcases heven p.fst p.snd with ⟨k, hk⟩
    have hzero : (∑ t : ι, ((rects t).corners.count p : ZMod 2)) = 0 := by
      have hp : p = (p.fst, p.snd) := Prod.mk.eta.symm
      rw [hp, ← Nat.cast_sum, hk, Nat.cast_add]
      exact CharTwo.add_self_eq_zero (k : ZMod 2)
    rw [hzero, zero_mul]
  rw [hlhs, hrhs] at hsum
  exact one_ne_zero hsum

private theorem cornerCount_eq_sum {m : Type u} {n : Type v} [DecidableEq m] [DecidableEq n]
    (cyc : List (Subrectangle m n)) (i : m) (j : n) :
    cornerCount cyc i j = ∑ t : Fin cyc.length, cyc[t].corners.count (i, j) := by
  induction cyc with
  | nil => simp
  | cons r cyc ih =>
    rw [cornerCount_cons, ih]
    symm
    exact Fin.sum_univ_succ fun t : Fin (cyc.length + 1) ↦ (r :: cyc)[t].corners.count (i, j)

/-- List-cycle specialization of `PaperLib.Matrix.not_isConsistentlySigned_of_odd_rect_family`:
an odd-length list of `2 × 2` subrectangles `(row₀, row₁, col₀, col₁)` with `row₀ ≠ row₁`,
`col₀ ≠ col₁`, `M row₀ col₀ = M row₁ col₁`, and even `cornerCount cyc i j` at every grid
position `(i, j)` obstructs consistent signability of `M`. -/
theorem not_isConsistentlySigned_of_odd_rect_cycle {m : Type u} {n : Type v} {γ : Type w}
    [DecidableEq m] [DecidableEq n]
    (M : Matrix m n γ) (cyc : List (Subrectangle m n))
    (hodd : Odd cyc.length)
    (hrects : ∀ r ∈ cyc, r.row₀ ≠ r.row₁ ∧ r.col₀ ≠ r.col₁ ∧ M r.row₀ r.col₀ = M r.row₁ r.col₁)
    (heven : ∀ i j, Even (cornerCount cyc i j))
    (ε : m → n → ℤ) :
    ¬ M.IsConsistentlySigned ε := by
  refine not_isConsistentlySigned_of_odd_rect_family M (fun t : Fin cyc.length ↦ cyc[t])
    (by simpa [Fintype.card_fin] using hodd)
    (fun t ↦ hrects cyc[t] (List.getElem_mem t.isLt))
    (fun i j ↦ ?_) ε
  simpa only [← cornerCount_eq_sum] using heven i j

example (ε : Fin 2 → Fin 3 → ℤ) :
    ¬ (Matrix.of fun (_ : Fin 2) (_ : Fin 3) ↦ (0 : Fin 1)).IsConsistentlySigned ε := by
  let cyc : List (Subrectangle (Fin 2) (Fin 3)) :=
    [{ row₀ := 0, row₁ := 1, col₀ := 0, col₁ := 1 },
     { row₀ := 0, row₁ := 1, col₀ := 1, col₁ := 2 },
     { row₀ := 0, row₁ := 1, col₀ := 0, col₁ := 2 }]
  refine not_isConsistentlySigned_of_odd_rect_cycle _ cyc ⟨1, rfl⟩ ?_ ?_ ε
  · intro r hr
    simp only [cyc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  · have hev : ∀ i : Fin 2, ∀ j : Fin 3, cornerCount cyc i j % 2 = 0 := by decide
    exact fun i j ↦ Nat.even_iff.mpr (hev i j)

end PaperLib.Matrix

end
