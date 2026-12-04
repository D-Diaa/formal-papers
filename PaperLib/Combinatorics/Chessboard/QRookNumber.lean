module

public import PaperLib.Combinatorics.Chessboard.RookPolynomial
public import PaperLib.Combinatorics.Young.RowLens
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.Combinatorics.Young.Corner

import Mathlib.Algebra.Polynomial.Laurent

/-!
# Garsia--Remmel $q$-Rook Numbers, Row/Column Deletion, and Product Factorization

This module develops the classical Garsia--Remmel (1986) and Dworkin (1998) $q$-rook theory on
Young diagrams under standard Lean axioms, building on `Combinatorics.rookPlacements` and
`Combinatorics.rookNumber` from `PaperLib.Combinatorics.Chessboard.RookPolynomial`,
characteristic-free $q$-analogues from `PaperLib.RingTheory.HabiroRing.QAnalogue`, and
`YoungDiagram.IsCorner` and `YoungDiagram.erase` from `TauCeti.Combinatorics.Young.Corner`:

1. **$q$-falling factorials and signed $q$-falling factorials**: `QAnalogue.qFalling` over any
   semiring, its product expansion over commutative semirings, factorial-clearing and Gaussian
   $q$-binomial identities (`QAnalogue.qFalling_mul_qFactorial_sub`,
   `QAnalogue.qBinom_mul_qFactorial_eq_qFalling`), and `QAnalogue.signedQFalling` over any ring
   with a unit $q \in A^\times$, agreeing unconditionally on natural casts via
   `QAnalogue.signedQFalling_natCast`.
2. **Row and column deletion on Young diagrams**: 0-indexed row deletion `YoungDiagram.delRow`,
   column deletion `YoungDiagram.delCol`, and combined row-column deletion
   `YoungDiagram.delRowCol`, together with row-length, column-length, cardinality, transpose, and
   commutativity identities, plus corner existence `YoungDiagram.exists_isCorner_of_ne_bot`.
3. **Garsia--Remmel $q$-rook numbers and Dworkin's corner recursion**: fixed-cardinality rook
   placements `Combinatorics.kRookPlacements`, the north/west uncancelled cell statistic
   `Combinatorics.qRookInv`, $q$-rook numbers `YoungDiagram.qRookNumber` and universal polynomials
   `YoungDiagram.qRookPoly`, transpose invariance `YoungDiagram.qRookNumber_transpose`, Dworkin's
   removable-corner deletion-contraction recurrence `YoungDiagram.qRookNumber_erase`, and the
   bottom-row recurrence `YoungDiagram.qRookNumber_succ_of_colLen_le_succ`.
4. **Garsia--Remmel product factorization**: the signed integer product identity
   `YoungDiagram.sum_qRookNumber_mul_signedQFalling` for all $x \in \mathbb{Z}$, the
   characteristic-free semiring identity `YoungDiagram.sum_qRookNumber_mul_qFalling` for all
   $x \in \mathbb{N}$, the maximal-rook formulas `YoungDiagram.qRookNumber_eq_prod_signedQInt`
   and `YoungDiagram.qRookNumber_self_colLen`, and explicit polynomial evaluations on $(2, 1)$.

## Main declarations

- `QAnalogue.qFalling`, `QAnalogue.qFalling_def`, `QAnalogue.qFalling_mul_qFactorial_sub`,
  `QAnalogue.qBinom_mul_qFactorial_eq_qFalling`, `QAnalogue.signedQFalling`,
  `QAnalogue.signedQFalling_def`, `QAnalogue.signedQFalling_natCast`.
- `YoungDiagram.delRow`, `YoungDiagram.delCol`, `YoungDiagram.delRowCol`,
  `YoungDiagram.delCol_delRow_comm`, `YoungDiagram.card_delRowCol_of_mem`,
  `YoungDiagram.exists_isCorner_of_ne_bot`.
- `Combinatorics.kRookPlacements`, `Combinatorics.qRookInv`, `YoungDiagram.qRookNumber`,
  `YoungDiagram.qRookPoly`, `YoungDiagram.qRookNumber_transpose`,
  `YoungDiagram.qRookNumber_erase`, `YoungDiagram.qRookNumber_succ_of_colLen_le_succ`.
- `YoungDiagram.sum_qRookNumber_mul_signedQFalling`, `YoungDiagram.sum_qRookNumber_mul_qFalling`,
  `YoungDiagram.qRookNumber_eq_prod_signedQInt`, `YoungDiagram.qRookNumber_self_colLen`,
  `YoungDiagram.qRookPoly_two_one`.
-/

public section

open scoped Polynomial

/-! ### Section 1: $q$-Falling factorials and signed $q$-falling factorials -/

namespace QAnalogue

section Semiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The $q$-falling factorial $\prod_{i = 0}^{k - 1} [n - i]_q$ in a semiring `A`. -/
def qFalling (q : A) (n : ℕ) : ℕ → A
  | 0 => 1
  | k + 1 => qFalling q n k * qInt q (n - k)

@[simp, grind =]
theorem qFalling_zero (q : A) (n : ℕ) : qFalling q n 0 = 1 := by rfl

/-- Right-step recurrence for `QAnalogue.qFalling`. -/
@[grind =]
theorem qFalling_succ (q : A) (n k : ℕ) :
    qFalling q n (k + 1) = qFalling q n k * qInt q (n - k) := by rfl

/-- Left-factor recurrence $[n]_q \cdot \mathrm{qFalling}_q(n - 1, k) =
\mathrm{qFalling}_q(n, k + 1)$ in any semiring `A`. -/
theorem qFalling_succ' (q : A) (n k : ℕ) :
    qFalling q n (k + 1) = qInt q n * qFalling q (n - 1) k := by
  induction k with
  | zero => simp [qFalling_succ]
  | succ k ih =>
    rw [qFalling_succ, ih, mul_assoc, show n - (k + 1) = n - 1 - k by omega, ← qFalling_succ]

/-- Successor-argument recurrence for `QAnalogue.qFalling`. -/
theorem qFalling_succ_succ (q : A) (n k : ℕ) :
    qFalling q (n + 1) (k + 1) = qInt q (n + 1) * qFalling q n k :=
  qFalling_succ' q (n + 1) k

private lemma pow_mul_qInt_comm (q : A) (r m : ℕ) :
    q ^ r * qInt q m = qInt q m * q ^ r := by
  induction m with
  | zero => simp
  | succ m ih => rw [qInt_succ, mul_add, add_mul, ih, ← pow_add, ← pow_add, add_comm r m]

private lemma qInt_mul_qInt_comm (q : A) (a b : ℕ) :
    qInt q a * qInt q b = qInt q b * qInt q a := by
  induction a with
  | zero => simp
  | succ a ih => rw [qInt_succ, add_mul, mul_add, ih, pow_mul_qInt_comm]

private lemma qInt_mul_qFactorial_comm (q : A) (a n : ℕ) :
    qInt q a * qFactorial q n = qFactorial q n * qInt q a := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ, ← mul_assoc, ih, mul_assoc, qInt_mul_qInt_comm, mul_assoc]

@[simp, grind =]
theorem qFalling_self (q : A) (n : ℕ) : qFalling q n n = qFactorial q n := by
  induction n with
  | zero => exact qFalling_zero q 0
  | succ n ih => rw [qFalling_succ_succ, ih, qInt_mul_qFactorial_comm, ← qFactorial_succ]

/-- Vanishing of `QAnalogue.qFalling` when the length `k` exceeds `n`. -/
theorem qFalling_eq_zero_of_lt (q : A) {n k : ℕ} (h : n < k) : qFalling q n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => rw [qFalling_succ', qInt_zero, zero_mul]
    | succ n => rw [qFalling_succ_succ, ih (by omega), mul_zero]

/-- Multiplicative complement identity $\mathrm{qFalling}_q(n, k) [n - k]_q! = [n]_q!$ for
$k \le n$ in any semiring `A`. -/
theorem qFalling_mul_qFactorial_sub (q : A) {n k : ℕ} (h : k ≤ n) :
    qFalling q n k * qFactorial q (n - k) = qFactorial q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [qFalling_succ, mul_assoc, qInt_mul_qFactorial_comm, hsub, ← qFactorial_succ, ← hsub,
      ih (by omega)]

/-- Every semiring homomorphism preserves `QAnalogue.qFalling`. -/
theorem map_qFalling (f : A →+* B) (q : A) (n k : ℕ) :
    f (qFalling q n k) = qFalling (f q) n k := by
  induction k with
  | zero => simp
  | succ k ih => simp [qFalling_succ, ih, map_qInt]

@[simp, grind =]
theorem qFalling_one_left (n k : ℕ) : qFalling (1 : A) n k = (Nat.descFactorial n k : A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qFalling_succ, ih, qInt_one_left, Nat.descFactorial_succ, mul_comm, Nat.cast_mul]

end Semiring

section CommSemiring

variable {A : Type*} [CommSemiring A]

/-- Product expansion $\mathrm{qFalling}_q(n, k) = \prod_{i = 0}^{k - 1} [n - i]_q$ in a
commutative semiring `A`. -/
theorem qFalling_def (q : A) (n k : ℕ) :
    qFalling q n k = ∏ i ∈ Finset.range k, qInt q (n - i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [qFalling_succ, ih, Finset.prod_range_succ]

/-- Denominator-cleared $q$-binomial identity $\binom{n}{k}_q [k]_q! = \mathrm{qFalling}_q(n, k)$
for all $n, k \in \mathbb{N}$ in a commutative semiring `A`. -/
theorem qBinom_mul_qFactorial_eq_qFalling (q : A) (n k : ℕ) :
    qBinom q n k * qFactorial q k = qFalling q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => rw [qBinom_zero_left_succ, zero_mul, qFalling_eq_zero_of_lt q (Nat.succ_pos k)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      calc
        qBinom q (n + 1) (k + 1) * qFactorial q (k + 1)
          = (qBinom q (n + 1) (k + 1) * qInt q (k + 1)) * qFactorial q k := by
              rw [qFactorial_succ]; ring
        _ = qInt q (n + 1) * (qBinom q n k * qFactorial q k) := by
              rw [qBinom_succ_mul_qInt, mul_assoc]
        _ = qFalling q (n + 1) (k + 1) := by rw [ih k, qFalling_succ_succ]

end CommSemiring

section SignedRing

variable {A B : Type*} [Ring A] [Ring B]

/-- The signed $q$-falling factorial $\prod_{i = 0}^{k - 1} [x - i]_q$ for $x \in \mathbb{Z}$ and
a unit $q \in A^\times$ in a ring `A`. -/
def signedQFalling (q : Aˣ) (x : ℤ) : ℕ → A
  | 0 => 1
  | k + 1 => signedQFalling q x k * signedQInt q (x - k)

@[simp, grind =]
theorem signedQFalling_zero (q : Aˣ) (x : ℤ) : signedQFalling q x 0 = 1 := by rfl

/-- Right-step recurrence for `QAnalogue.signedQFalling`. -/
@[grind =]
theorem signedQFalling_succ (q : Aˣ) (x : ℤ) (k : ℕ) :
    signedQFalling q x (k + 1) = signedQFalling q x k * signedQInt q (x - k) := by rfl

/-- Left-factor recurrence $[x]_q \cdot \mathrm{signedQFalling}_q(x - 1, k) =
\mathrm{signedQFalling}_q(x, k + 1)$ for all $x \in \mathbb{Z}$ in any ring `A`. -/
theorem signedQFalling_succ' (q : Aˣ) (x : ℤ) (k : ℕ) :
    signedQFalling q x (k + 1) = signedQInt q x * signedQFalling q (x - 1) k := by
  induction k with
  | zero => simp [signedQFalling_succ]
  | succ k ih =>
    have hsub : x - ((k + 1 : ℕ) : ℤ) = x - 1 - (k : ℤ) := by omega
    rw [signedQFalling_succ, ih, mul_assoc, hsub, ← signedQFalling_succ]

@[simp]
theorem signedQFalling_zero_left_succ (q : Aˣ) (k : ℕ) :
    signedQFalling q 0 (k + 1) = 0 := by
  rw [signedQFalling_succ', signedQInt_zero, zero_mul]

/-- Unconditional compatibility of `QAnalogue.signedQFalling` with `QAnalogue.qFalling` on all
natural arguments $n, k \in \mathbb{N}$. -/
@[simp, grind =]
theorem signedQFalling_natCast (q : Aˣ) (n k : ℕ) :
    signedQFalling q (n : ℤ) k = qFalling (q : A) n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero =>
      rw [Nat.cast_zero, signedQFalling_zero_left_succ, qFalling_succ', qInt_zero, zero_mul]
    | succ n =>
      rw [signedQFalling_succ', signedQInt_natCast,
        show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, ih n, qFalling_succ_succ]

/-- Every ring homomorphism preserves `QAnalogue.signedQFalling`. -/
theorem map_signedQFalling (f : A →+* B) (q : Aˣ) (x : ℤ) (k : ℕ) :
    f (signedQFalling q x k) = signedQFalling (Units.map f.toMonoidHom q) x k := by
  induction k with
  | zero => simp
  | succ k ih => simp [signedQFalling_succ, ih, map_signedQInt]

end SignedRing

section SignedCommRing

variable {A : Type*} [CommRing A]

/-- Product expansion $\mathrm{signedQFalling}_q(x, k) = \prod_{i = 0}^{k - 1} [x - i]_q$ in a
commutative ring `A`. -/
theorem signedQFalling_def (q : Aˣ) (x : ℤ) (k : ℕ) :
    signedQFalling q x k = ∏ i ∈ Finset.range k, signedQInt q (x - i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [signedQFalling_succ, ih, Finset.prod_range_succ]

end SignedCommRing

end QAnalogue

/-! ### Section 2: Row and column deletion on Young diagrams -/

namespace YoungDiagram

private lemma nat_eq_of_lt_iff_lt {a b : ℕ} (h : ∀ j, j < a ↔ j < b) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd ((h a).mpr hab) (lt_irrefl a)
  · rfl
  · exact absurd ((h b).mp hba) (lt_irrefl b)

private def delRowCells (μ : YoungDiagram) (i : ℕ) : Finset (ℕ × ℕ) :=
  (μ.cells.filter fun c ↦ c.1 ≠ i).image fun c ↦ (if c.1 < i then c.1 else c.1 - 1, c.2)

private lemma mem_delRowCells {μ : YoungDiagram} {i : ℕ} {c : ℕ × ℕ} :
    c ∈ delRowCells μ i ↔ (if c.1 < i then c.1 else c.1 + 1, c.2) ∈ μ := by
  rcases c with ⟨r, s⟩
  simp only [delRowCells, Finset.mem_image, Finset.mem_filter, mem_cells]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, hne⟩, heq⟩
    dsimp at hne heq ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    split_ifs
    · exact hab
    · omega
    · simpa [show a - 1 + 1 = a by omega] using hab
  · intro hc
    refine ⟨(if r < i then r else r + 1, s), ⟨hc, by dsimp; split_ifs <;> omega⟩, ?_⟩
    ext
    · dsimp; split_ifs <;> omega
    · rfl

/-- Delete 0-indexed row `i` from a Young diagram `μ`, shifting rows strictly below `i` upward by
one row. -/
def delRow (μ : YoungDiagram) (i : ℕ) : YoungDiagram where
  cells := delRowCells μ i
  isLowerSet := by
    rintro ⟨r₂, c₂⟩ ⟨r₁, c₁⟩ ⟨hr, hc⟩ hmem
    simp only [Finset.mem_coe, mem_delRowCells] at hmem ⊢
    exact μ.up_left_mem (by split_ifs <;> omega) hc hmem

@[simp, grind =]
theorem mem_delRow {μ : YoungDiagram} {i : ℕ} {c : ℕ × ℕ} :
    c ∈ μ.delRow i ↔ (if c.1 < i then c.1 else c.1 + 1, c.2) ∈ μ := by
  rw [← mem_cells]
  exact mem_delRowCells

@[simp, grind =]
theorem rowLen_delRow (μ : YoungDiagram) (i r : ℕ) :
    (μ.delRow i).rowLen r = if r < i then μ.rowLen r else μ.rowLen (r + 1) := by
  refine nat_eq_of_lt_iff_lt fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_delRow]
  split_ifs <;> simp [mem_iff_lt_rowLen]

@[simp, grind =]
theorem colLen_delRow (μ : YoungDiagram) (i c : ℕ) :
    (μ.delRow i).colLen c = if i < μ.colLen c then μ.colLen c - 1 else μ.colLen c := by
  refine nat_eq_of_lt_iff_lt fun r ↦ ?_
  rw [← mem_iff_lt_colLen, mem_delRow, mem_iff_lt_colLen]
  dsimp; split_ifs <;> omega

/-- Deleting row `i` removes exactly `μ.rowLen i` cells from `μ`. -/
theorem card_delRow (μ : YoungDiagram) (i : ℕ) :
    (μ.delRow i).card + μ.rowLen i = μ.card := by
  have hinj : Set.InjOn (fun c : ℕ × ℕ ↦ (if c.1 < i then c.1 else c.1 - 1, c.2))
      (μ.cells.filter fun c ↦ c.1 ≠ i) := by
    rintro ⟨r₁, c₁⟩ h₁ ⟨r₂, c₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    obtain ⟨hr, rfl⟩ := Prod.mk.inj heq
    ext; · split_ifs at hr <;> omega
    · rfl
  have hcard1 : (μ.delRow i).card = (μ.cells.filter fun c ↦ c.1 ≠ i).card :=
    Finset.card_image_of_injOn hinj
  have hrow : μ.rowLen i = (μ.cells.filter fun c ↦ c.1 = i).card := by
    rw [μ.rowLen_eq_card]; rfl
  rw [hcard1, hrow, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun c : ℕ × ℕ ↦ c.1 = i)

/-- Deleting a row at or beyond `μ.colLen 0` leaves `μ` unchanged. -/
theorem delRow_eq_self_of_colLen_le {μ : YoungDiagram} {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.delRow i = μ := by
  apply rowLen_injective
  ext r; rw [rowLen_delRow]; split_ifs
  · rfl
  · rw [rowLen_eq_zero_of_colLen_le (by omega), rowLen_eq_zero_of_colLen_le (by omega)]

@[simp]
theorem delRow_bot (i : ℕ) : (⊥ : YoungDiagram).delRow i = ⊥ :=
  delRow_eq_self_of_colLen_le (by simp)

/-- Delete 0-indexed column `j` from a Young diagram `μ`, shifting columns strictly east of `j`
leftward by one column. -/
def delCol (μ : YoungDiagram) (j : ℕ) : YoungDiagram :=
  (μ.transpose.delRow j).transpose

/-- Definitional unfolding of `YoungDiagram.delCol` via transposition and `delRow`. -/
theorem delCol_def (μ : YoungDiagram) (j : ℕ) :
    μ.delCol j = (μ.transpose.delRow j).transpose := by rfl

@[simp, grind =]
theorem mem_delCol {μ : YoungDiagram} {j : ℕ} {c : ℕ × ℕ} :
    c ∈ μ.delCol j ↔ (c.1, if c.2 < j then c.2 else c.2 + 1) ∈ μ := by
  rw [delCol_def, mem_transpose, mem_delRow, mem_transpose]; rfl

@[simp]
theorem transpose_delCol (μ : YoungDiagram) (j : ℕ) :
    (μ.delCol j).transpose = μ.transpose.delRow j := by
  rw [delCol_def, transpose_transpose]

@[simp]
theorem transpose_delRow (μ : YoungDiagram) (i : ℕ) :
    (μ.delRow i).transpose = μ.transpose.delCol i := by
  rw [delCol_def, transpose_transpose]

@[simp, grind =]
theorem colLen_delCol (μ : YoungDiagram) (j c : ℕ) :
    (μ.delCol j).colLen c = if c < j then μ.colLen c else μ.colLen (c + 1) := by
  rw [← rowLen_transpose, transpose_delCol, rowLen_delRow, rowLen_transpose, rowLen_transpose]

@[simp, grind =]
theorem rowLen_delCol (μ : YoungDiagram) (j r : ℕ) :
    (μ.delCol j).rowLen r = if j < μ.rowLen r then μ.rowLen r - 1 else μ.rowLen r := by
  rw [← colLen_transpose, transpose_delCol, colLen_delRow, colLen_transpose]

/-- Deleting column `j` removes exactly `μ.colLen j` cells from `μ`. -/
theorem card_delCol (μ : YoungDiagram) (j : ℕ) :
    (μ.delCol j).card + μ.colLen j = μ.card := by
  rw [← card_transpose (μ.delCol j), transpose_delCol, ← rowLen_transpose, card_delRow,
    card_transpose]

/-- Deleting a column at or beyond `μ.rowLen 0` leaves `μ` unchanged. -/
theorem delCol_eq_self_of_rowLen_le {μ : YoungDiagram} {j : ℕ} (hj : μ.rowLen 0 ≤ j) :
    μ.delCol j = μ := by
  rw [delCol_def, delRow_eq_self_of_colLen_le (by simpa using hj), transpose_transpose]

@[simp]
theorem delCol_bot (j : ℕ) : (⊥ : YoungDiagram).delCol j = ⊥ :=
  delCol_eq_self_of_rowLen_le (by simp)

@[simp]
theorem delCol_zero (μ : YoungDiagram) : μ.delCol 0 = PaperLib.YoungDiagram.colDelete μ := by
  ext c; simp

/-- Simultaneously delete row `i` and column `j` from a Young diagram `μ`. -/
def delRowCol (μ : YoungDiagram) (i j : ℕ) : YoungDiagram :=
  (μ.delRow i).delCol j

/-- Definitional unfolding of `YoungDiagram.delRowCol`. -/
theorem delRowCol_def (μ : YoungDiagram) (i j : ℕ) :
    μ.delRowCol i j = (μ.delRow i).delCol j := by rfl

@[simp, grind =]
theorem mem_delRowCol {μ : YoungDiagram} {i j : ℕ} {c : ℕ × ℕ} :
    c ∈ μ.delRowCol i j ↔
      (if c.1 < i then c.1 else c.1 + 1, if c.2 < j then c.2 else c.2 + 1) ∈ μ := by
  rw [delRowCol_def, mem_delCol, mem_delRow]

/-- Row deletion and column deletion commute on every Young diagram. -/
theorem delCol_delRow_comm (μ : YoungDiagram) (i j : ℕ) :
    (μ.delCol j).delRow i = μ.delRowCol i j := by
  ext c; simp [mem_cells]

@[simp]
theorem transpose_delRowCol (μ : YoungDiagram) (i j : ℕ) :
    (μ.delRowCol i j).transpose = μ.transpose.delRowCol j i := by
  rw [delRowCol_def, transpose_delCol, transpose_delRow, delCol_delRow_comm]

/-- Deleting row `i` and column `j` through `(i, j) ∈ μ` removes `μ.rowLen i + μ.colLen j - 1`
cells. -/
theorem card_delRowCol_of_mem {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) :
    (μ.delRowCol i j).card + μ.rowLen i + μ.colLen j = μ.card + 1 := by
  have hcol : i < μ.colLen j := mem_iff_lt_colLen.mp h
  have h1 := card_delCol (μ.delRow i) j
  have h2 := card_delRow μ i
  rw [colLen_delRow, ite_eq_left_iff.mpr fun hc ↦ absurd hcol hc] at h1
  rw [delRowCol_def]; omega

/-- Every nonempty Young diagram `μ ≠ ⊥` possesses at least one removable corner. -/
theorem exists_isCorner_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    ∃ e, μ.IsCorner e := by
  apply exists_isCorner
  by_contra h0
  apply hμ; ext c
  simp only [mem_cells, cells_bot, Finset.notMem_empty, iff_false]
  intro hc
  exact h0 (Finset.card_pos.mpr ⟨c, (μ.mem_cells c).mpr hc⟩)

end YoungDiagram

/-! ### Section 3: Garsia--Remmel $q$-rook numbers and Dworkin's corner recursion -/

namespace Combinatorics

open PaperLib.Combinatorics

/-- The finite set of non-attacking `k`-rook placements on a board `B : Finset (ℕ × ℕ)`. -/
def kRookPlacements (B : Finset (ℕ × ℕ)) (k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (rookPlacements B).filter fun ρ ↦ ρ.card = k

/-- Definitional unfolding of `Combinatorics.kRookPlacements`. -/
theorem kRookPlacements_def (B : Finset (ℕ × ℕ)) (k : ℕ) :
    kRookPlacements B k = (rookPlacements B).filter fun ρ ↦ ρ.card = k := by rfl

@[simp, grind =]
theorem mem_kRookPlacements {B ρ : Finset (ℕ × ℕ)} {k : ℕ} :
    ρ ∈ kRookPlacements B k ↔ IsNonAttackingRookPlacement B ρ ∧ ρ.card = k := by
  rw [kRookPlacements_def, Finset.mem_filter, mem_rookPlacements]

@[simp]
theorem card_kRookPlacements (B : Finset (ℕ × ℕ)) (k : ℕ) :
    (kRookPlacements B k).card = rookNumber B k := (rookNumber_def B k).symm

@[simp]
theorem kRookPlacements_zero (B : Finset (ℕ × ℕ)) :
    kRookPlacements B 0 = {∅} := by
  ext ρ
  simp only [mem_kRookPlacements, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isNonAttackingRookPlacement_empty B, h⟩⟩

/-- The Garsia--Remmel $q$-rook inversion (uncancelled cell) count of a placement `ρ` on a
0-indexed board `B`: a cell `c ∈ B` survives cancellation when `c ∉ ρ`, no rook of `ρ` in row
`c.1` lies east of `c` (`r.1 = c.1 → r.2 < c.2`), and no rook of `ρ` in column `c.2` lies south
of `c` (`r.2 = c.2 → r.1 < c.1`). -/
def qRookInv (B ρ : Finset (ℕ × ℕ)) : ℕ :=
  (B.filter fun c ↦
    c ∉ ρ ∧ (∀ r ∈ ρ, r.1 = c.1 → r.2 < c.2) ∧ (∀ r ∈ ρ, r.2 = c.2 → r.1 < c.1)).card

/-- Definitional unfolding of `Combinatorics.qRookInv`. -/
theorem qRookInv_def (B ρ : Finset (ℕ × ℕ)) :
    qRookInv B ρ =
      (B.filter fun c ↦
        c ∉ ρ ∧ (∀ r ∈ ρ, r.1 = c.1 → r.2 < c.2) ∧ (∀ r ∈ ρ, r.2 = c.2 → r.1 < c.1)).card := by
  rfl

@[simp]
theorem qRookInv_empty (B : Finset (ℕ × ℕ)) : qRookInv B ∅ = B.card := by
  simp [qRookInv_def]

/-- Transposing both the board `B` and the placement `ρ` preserves `Combinatorics.qRookInv`. -/
@[simp]
theorem qRookInv_transposeBoard (B ρ : Finset (ℕ × ℕ)) :
    qRookInv (transposeBoard B) (transposeBoard ρ) = qRookInv B ρ := by
  rw [qRookInv_def, qRookInv_def]
  have hfilter :
      (transposeBoard B).filter (fun c ↦
        c ∉ transposeBoard ρ ∧ (∀ r ∈ transposeBoard ρ, r.1 = c.1 → r.2 < c.2) ∧
          (∀ r ∈ transposeBoard ρ, r.2 = c.2 → r.1 < c.1)) =
      transposeBoard (B.filter fun c ↦
        c ∉ ρ ∧ (∀ r ∈ ρ, r.1 = c.1 → r.2 < c.2) ∧ (∀ r ∈ ρ, r.2 = c.2 → r.1 < c.1)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_transposeBoard, Prod.swap_prod_mk]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦
        ⟨fun ⟨a, b⟩ hr ha ↦ h2 (b, a) hr ha, fun ⟨a, b⟩ hr hb ↦ h1 (b, a) hr hb⟩,
      fun ⟨h1, h2⟩ ↦
        ⟨fun ⟨a, b⟩ hr hb ↦ h2 (b, a) hr hb, fun ⟨a, b⟩ hr ha ↦ h1 (b, a) hr ha⟩⟩
  rw [hfilter, card_transposeBoard]

end Combinatorics

namespace YoungDiagram

/-- The $k$-th Garsia--Remmel **$q$-rook number**
$R_k(\mu; q) = \sum_{\rho} q^{\mathrm{inv}(\mu, \rho)}$ of `μ` over a semiring `A`. -/
def qRookNumber {A : Type*} [Semiring A] (q : A) (k : ℕ) (μ : YoungDiagram) : A :=
  ∑ ρ ∈ Combinatorics.kRookPlacements μ.cells k, q ^ Combinatorics.qRookInv μ.cells ρ

/-- Definitional unfolding of `YoungDiagram.qRookNumber`. -/
theorem qRookNumber_def {A : Type*} [Semiring A] (q : A) (k : ℕ) (μ : YoungDiagram) :
    μ.qRookNumber q k =
      ∑ ρ ∈ Combinatorics.kRookPlacements μ.cells k, q ^ Combinatorics.qRookInv μ.cells ρ := by
  rfl

/-- The universal $k$-th **$q$-rook polynomial** $R_k(\mu; X) \in R[X]$ over a commutative
semiring `R`. -/
noncomputable def qRookPoly (R : Type*) [CommSemiring R] (k : ℕ) (μ : YoungDiagram) : R[X] :=
  μ.qRookNumber Polynomial.X k

/-- Definitional unfolding of `YoungDiagram.qRookPoly`. -/
theorem qRookPoly_def (R : Type*) [CommSemiring R] (k : ℕ) (μ : YoungDiagram) :
    μ.qRookPoly R k = μ.qRookNumber Polynomial.X k := by rfl

/-- Semiring homomorphisms preserve `YoungDiagram.qRookNumber`. -/
theorem map_qRookNumber {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) (q : A) (k : ℕ)
    (μ : YoungDiagram) :
    f (μ.qRookNumber q k) = μ.qRookNumber (f q) k := by simp [qRookNumber_def]

/-- Evaluating `YoungDiagram.qRookPoly` at `q : A` recovers `μ.qRookNumber q k`. -/
@[simp]
theorem aeval_qRookPoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (q : A) (k : ℕ)
    (μ : YoungDiagram) :
    Polynomial.aeval q (μ.qRookPoly R k) = μ.qRookNumber q k := by
  simpa [qRookPoly_def] using map_qRookNumber (Polynomial.aeval q).toRingHom Polynomial.X k μ

@[simp]
theorem qRookNumber_zero {A : Type*} [Semiring A] (q : A) (μ : YoungDiagram) :
    μ.qRookNumber q 0 = q ^ μ.card := by simp [qRookNumber_def]

/-- There are no non-attacking placements of `k` rooks when `μ.colLen 0 < k`. -/
theorem qRookNumber_eq_zero_of_colLen_lt {A : Type*} [Semiring A] {μ : YoungDiagram} {k : ℕ}
    (hk : μ.colLen 0 < k) (q : A) :
    μ.qRookNumber q k = 0 := by
  rw [qRookNumber_def]
  convert Finset.sum_empty
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ρ hρ
  rcases Combinatorics.mem_kRookPlacements.mp hρ with ⟨⟨hsub, hna⟩, hcard⟩
  have hinj : Set.InjOn Prod.fst ρ := fun c₁ hc₁ c₂ hc₂ hrow ↦
    by_contra fun hne ↦ (hna c₁ hc₁ c₂ hc₂ hne).1 hrow
  have himg : ρ.image Prod.fst ⊆ Finset.range (μ.colLen 0) := fun r hr ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (lt_colLen_zero_of_mem ((μ.mem_cells c).mp (hsub hc)))
  have hle : ρ.card ≤ μ.colLen 0 := by
    calc ρ.card = (ρ.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (μ.colLen 0)).card := Finset.card_le_card himg
      _ = μ.colLen 0 := Finset.card_range _
  omega

@[simp]
theorem qRookNumber_bot {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    (⊥ : YoungDiagram).qRookNumber q k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [YoungDiagram.card]
  · exact qRookNumber_eq_zero_of_colLen_lt (by simp; omega) q

/-- Conjugate (transpose) Young diagrams have identical $q$-rook numbers. -/
@[simp]
theorem qRookNumber_transpose {A : Type*} [Semiring A] (q : A) (k : ℕ) (μ : YoungDiagram) :
    μ.transpose.qRookNumber q k = μ.qRookNumber q k := by
  have hcells : μ.transpose.cells = PaperLib.Combinatorics.transposeBoard μ.cells := by
    ext c; simp [mem_cells]
  rw [qRookNumber_def, qRookNumber_def, hcells]
  refine (Finset.sum_nbij PaperLib.Combinatorics.transposeBoard ?_ ?_ ?_ ?_).symm
  · intro ρ hρ
    rcases Combinatorics.mem_kRookPlacements.mp hρ with ⟨hna, hcard⟩
    exact Combinatorics.mem_kRookPlacements.mpr
      ⟨Combinatorics.mem_rookPlacements.mp
        (Combinatorics.rookPlacementsTransposeEquiv μ.cells
          ⟨ρ, Combinatorics.mem_rookPlacements.mpr hna⟩).2,
        (PaperLib.Combinatorics.card_transposeBoard ρ).trans hcard⟩
  · intro ρ₁ _ ρ₂ _ heq
    simpa using congrArg PaperLib.Combinatorics.transposeBoard heq
  · intro τ hτ
    rcases Combinatorics.mem_kRookPlacements.mp hτ with ⟨hna, hcard⟩
    refine ⟨PaperLib.Combinatorics.transposeBoard τ,
      Finset.mem_coe.mpr (Combinatorics.mem_kRookPlacements.mpr
        ⟨?_, (PaperLib.Combinatorics.card_transposeBoard τ).trans hcard⟩),
      PaperLib.Combinatorics.transposeBoard_transposeBoard τ⟩
    have h1 := (Combinatorics.rookPlacementsTransposeEquiv
      (PaperLib.Combinatorics.transposeBoard μ.cells)
      ⟨τ, Combinatorics.mem_rookPlacements.mpr hna⟩).2
    simpa [PaperLib.Combinatorics.transposeBoard_transposeBoard] using
      Combinatorics.mem_rookPlacements.mp h1
  · intro ρ _; rw [Combinatorics.qRookInv_transposeBoard]

/-- There are no non-attacking placements of `k` rooks when `μ.rowLen 0 < k`. -/
theorem qRookNumber_eq_zero_of_rowLen_lt {A : Type*} [Semiring A] {μ : YoungDiagram} {k : ℕ}
    (hk : μ.rowLen 0 < k) (q : A) :
    μ.qRookNumber q k = 0 := by
  rw [← qRookNumber_transpose]
  exact qRookNumber_eq_zero_of_colLen_lt (by simpa using hk) q

@[simp]
theorem qRookNumber_one {A : Type*} [Semiring A] (k : ℕ) (μ : YoungDiagram) :
    μ.qRookNumber (1 : A) k = (Combinatorics.rookNumber μ.cells k : A) := by
  simp [qRookNumber_def]

/-! ### Coordinate-monotone row/column deletion bijection and Dworkin's corner recursion -/

private def liftCell (i₀ j₀ : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  (if c.1 < i₀ then c.1 else c.1 + 1, if c.2 < j₀ then c.2 else c.2 + 1)

private def dropCell (i₀ j₀ : ℕ) (d : ℕ × ℕ) : ℕ × ℕ :=
  (if d.1 < i₀ then d.1 else d.1 - 1, if d.2 < j₀ then d.2 else d.2 - 1)

private lemma dropCell_liftCell (i₀ j₀ : ℕ) (c : ℕ × ℕ) :
    dropCell i₀ j₀ (liftCell i₀ j₀ c) = c := by
  rcases c with ⟨r, s⟩; ext <;> dsimp [liftCell, dropCell] <;> split_ifs <;> omega

private lemma liftCell_dropCell {i₀ j₀ : ℕ} {d : ℕ × ℕ} (hr : d.1 ≠ i₀) (hc : d.2 ≠ j₀) :
    liftCell i₀ j₀ (dropCell i₀ j₀ d) = d := by
  rcases d with ⟨r, s⟩
  dsimp at hr hc; ext <;> dsimp [liftCell, dropCell] <;> split_ifs <;> omega

private lemma liftCell_injective (i₀ j₀ : ℕ) : Function.Injective (liftCell i₀ j₀) :=
  Function.LeftInverse.injective (dropCell_liftCell i₀ j₀)

private lemma liftCell_fst_ne (i₀ j₀ : ℕ) (c : ℕ × ℕ) : (liftCell i₀ j₀ c).1 ≠ i₀ := by
  simp only [liftCell]; split_ifs <;> omega

private lemma liftCell_snd_ne (i₀ j₀ : ℕ) (c : ℕ × ℕ) : (liftCell i₀ j₀ c).2 ≠ j₀ := by
  simp only [liftCell]; split_ifs <;> omega

private lemma liftCell_fst_eq_iff (i₀ j₀ : ℕ) (a b : ℕ × ℕ) :
    (liftCell i₀ j₀ a).1 = (liftCell i₀ j₀ b).1 ↔ a.1 = b.1 := by
  simp only [liftCell]; split_ifs <;> omega

private lemma liftCell_snd_eq_iff (i₀ j₀ : ℕ) (a b : ℕ × ℕ) :
    (liftCell i₀ j₀ a).2 = (liftCell i₀ j₀ b).2 ↔ a.2 = b.2 := by
  simp only [liftCell]; split_ifs <;> omega

private lemma liftCell_fst_lt_iff (i₀ j₀ : ℕ) (a b : ℕ × ℕ) :
    (liftCell i₀ j₀ a).1 < (liftCell i₀ j₀ b).1 ↔ a.1 < b.1 := by
  simp only [liftCell]; split_ifs <;> omega

private lemma liftCell_snd_lt_iff (i₀ j₀ : ℕ) (a b : ℕ × ℕ) :
    (liftCell i₀ j₀ a).2 < (liftCell i₀ j₀ b).2 ↔ a.2 < b.2 := by
  simp only [liftCell]; split_ifs <;> omega

private lemma mem_delRowCol_iff_liftCell {μ : YoungDiagram} {i₀ j₀ : ℕ} {c : ℕ × ℕ} :
    c ∈ μ.delRowCol i₀ j₀ ↔ liftCell i₀ j₀ c ∈ μ :=
  mem_delRowCol

private lemma qRookInv_insert_liftCell {μ : YoungDiagram} {i₀ j₀ : ℕ} (hmem : (i₀, j₀) ∈ μ)
    (hsouth : (i₀ + 1, j₀) ∉ μ) (heast : ∀ c, j₀ < c → (i₀, c) ∈ μ → μ.colLen c ≤ i₀ + 1)
    {τ : Finset (ℕ × ℕ)} (hτsub : τ ⊆ (μ.delRowCol i₀ j₀).cells) :
    Combinatorics.qRookInv μ.cells (insert (i₀, j₀) (τ.image (liftCell i₀ j₀))) =
      (μ.rowLen i₀ - 1 - j₀) + Combinatorics.qRookInv (μ.delRowCol i₀ j₀).cells τ := by
  set ρ := insert (i₀, j₀) (τ.image (liftCell i₀ j₀))
  let P : ℕ × ℕ → Prop := fun d ↦
    d ∉ ρ ∧ (∀ r ∈ ρ, r.1 = d.1 → r.2 < d.2) ∧ (∀ r ∈ ρ, r.2 = d.2 → r.1 < d.1)
  let U := μ.cells.filter P
  have hpart : U.card = (U.filter fun d ↦ d.1 = i₀).card + (U.filter fun d ↦ d.1 ≠ i₀).card :=
    (Finset.card_filter_add_card_filter_not (fun d : ℕ × ℕ ↦ d.1 = i₀)).symm
  have hrow_set :
      U.filter (fun d ↦ d.1 = i₀) =
        (Finset.Ico (j₀ + 1) (μ.rowLen i₀)).image (fun c ↦ (i₀, c)) := by
    ext ⟨r, c⟩
    simp only [U, P, Finset.mem_filter, mem_cells, Finset.mem_image, Finset.mem_Ico,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hrc, hnotρ, hwest, _⟩, hri⟩
      subst r
      refine ⟨c, ⟨?_, mem_iff_lt_rowLen.mp hrc⟩, rfl, rfl⟩
      have hne : c ≠ j₀ := fun h ↦ hnotρ (h ▸ Finset.mem_insert_self _ _)
      have hlt : j₀ < c := hwest (i₀, j₀) (Finset.mem_insert_self _ _) rfl
      omega
    · rintro ⟨c', ⟨hc1, hc2⟩, heq1, heq2⟩
      subst r; subst c
      have hrc : (i₀, c') ∈ μ := mem_iff_lt_rowLen.mpr hc2
      refine ⟨⟨hrc, ?_, ?_, ?_⟩, rfl⟩
      · intro hmemρ
        rcases Finset.mem_insert.mp hmemρ with heq | himg
        · cases heq; omega
        · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp himg
          exact liftCell_fst_ne i₀ j₀ x (congrArg Prod.fst hx)
      · intro r hr hrfst
        rcases Finset.mem_insert.mp hr with rfl | himg
        · omega
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp himg
          exact absurd hrfst (liftCell_fst_ne i₀ j₀ x)
      · intro r hr hrsnd
        rcases Finset.mem_insert.mp hr with rfl | himg
        · simp at hrsnd; omega
        · obtain ⟨x, hxτ, rfl⟩ := Finset.mem_image.mp himg
          have hxμ : liftCell i₀ j₀ x ∈ μ :=
            mem_delRowCol_iff_liftCell.mp ((μ.delRowCol i₀ j₀).mem_cells x |>.mp (hτsub hxτ))
          have hcl : (liftCell i₀ j₀ x).1 < μ.colLen c' :=
            mem_iff_lt_colLen.mp (hrsnd ▸ hxμ)
          have hle := heast c' (by omega) hrc
          have hne := liftCell_fst_ne i₀ j₀ x
          omega
  have hrow_card : (U.filter fun d ↦ d.1 = i₀).card = μ.rowLen i₀ - 1 - j₀ := by
    rw [hrow_set, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2), Nat.card_Ico]
    have := mem_iff_lt_rowLen.mp hmem; omega
  have hother_set :
      U.filter (fun d ↦ d.1 ≠ i₀) =
        ((μ.delRowCol i₀ j₀).cells.filter fun c ↦
          c ∉ τ ∧ (∀ r ∈ τ, r.1 = c.1 → r.2 < c.2) ∧
            (∀ r ∈ τ, r.2 = c.2 → r.1 < c.1)).image (liftCell i₀ j₀) := by
    ext d
    simp only [U, P, Finset.mem_filter, mem_cells, Finset.mem_image]
    constructor
    · rintro ⟨⟨hdμ, hdnotρ, hdwest, hdnorth⟩, hdfst⟩
      have hdsnd : d.2 ≠ j₀ := by
        intro hcol
        have hlt_col : d.1 < μ.colLen j₀ := mem_iff_lt_colLen.mp (hcol ▸ hdμ)
        have hle_col : μ.colLen j₀ ≤ i₀ + 1 := not_lt.mp (mt mem_iff_lt_colLen.mpr hsouth)
        have hgt : i₀ < d.1 := hdnorth (i₀, j₀) (Finset.mem_insert_self _ _) hcol.symm
        omega
      refine ⟨dropCell i₀ j₀ d, ⟨?_, ?_, ?_, ?_⟩, liftCell_dropCell hdfst hdsnd⟩
      · rw [mem_delRowCol_iff_liftCell, liftCell_dropCell hdfst hdsnd]; exact hdμ
      · intro hmemτ; apply hdnotρ
        rw [← liftCell_dropCell hdfst hdsnd]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmemτ)
      · intro r hr hreq
        rw [← liftCell_snd_lt_iff i₀ j₀, liftCell_dropCell hdfst hdsnd]
        refine hdwest (liftCell i₀ j₀ r)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr)) ?_
        rw [← liftCell_dropCell hdfst hdsnd, liftCell_fst_eq_iff]; exact hreq
      · intro r hr hceq
        rw [← liftCell_fst_lt_iff i₀ j₀, liftCell_dropCell hdfst hdsnd]
        refine hdnorth (liftCell i₀ j₀ r)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr)) ?_
        rw [← liftCell_dropCell hdfst hdsnd, liftCell_snd_eq_iff]; exact hceq
    · rintro ⟨c, ⟨hcμ, hcnotτ, hcwest, hcnorth⟩, rfl⟩
      refine ⟨⟨mem_delRowCol_iff_liftCell.mp hcμ, ?_, ?_, ?_⟩, liftCell_fst_ne i₀ j₀ c⟩
      · intro hmemρ
        rcases Finset.mem_insert.mp hmemρ with heq | himg
        · exact liftCell_fst_ne i₀ j₀ c (congrArg Prod.fst heq)
        · obtain ⟨x, hxτ, hxeq⟩ := Finset.mem_image.mp himg
          exact hcnotτ (liftCell_injective i₀ j₀ hxeq ▸ hxτ)
      · intro r hr hrfst
        rcases Finset.mem_insert.mp hr with rfl | himg
        · exact absurd hrfst.symm (liftCell_fst_ne i₀ j₀ c)
        · obtain ⟨x, hxτ, rfl⟩ := Finset.mem_image.mp himg
          exact (liftCell_snd_lt_iff i₀ j₀ x c).mpr
            (hcwest x hxτ ((liftCell_fst_eq_iff i₀ j₀ x c).mp hrfst))
      · intro r hr hrsnd
        rcases Finset.mem_insert.mp hr with rfl | himg
        · exact absurd hrsnd.symm (liftCell_snd_ne i₀ j₀ c)
        · obtain ⟨x, hxτ, rfl⟩ := Finset.mem_image.mp himg
          exact (liftCell_fst_lt_iff i₀ j₀ x c).mpr
            (hcnorth x hxτ ((liftCell_snd_eq_iff i₀ j₀ x c).mp hrsnd))
  have hother_card :
      (U.filter fun d ↦ d.1 ≠ i₀).card =
        Combinatorics.qRookInv (μ.delRowCol i₀ j₀).cells τ := by
    rw [hother_set, Finset.card_image_of_injective _ (liftCell_injective i₀ j₀),
      Combinatorics.qRookInv_def]
  rw [Combinatorics.qRookInv_def, hpart, hrow_card, hother_card]

private lemma sum_filter_mem_eq_pow_mul_delRowCol {A : Type*} [Semiring A] (q : A)
    {μ : YoungDiagram} {i₀ j₀ : ℕ} (hmem : (i₀, j₀) ∈ μ) (hsouth : (i₀ + 1, j₀) ∉ μ)
    (heast : ∀ c, j₀ < c → (i₀, c) ∈ μ → μ.colLen c ≤ i₀ + 1) (k : ℕ) :
    ∑ ρ ∈ (Combinatorics.kRookPlacements μ.cells (k + 1)).filter (fun ρ ↦ (i₀, j₀) ∈ ρ),
      q ^ Combinatorics.qRookInv μ.cells ρ =
      q ^ (μ.rowLen i₀ - 1 - j₀) * (μ.delRowCol i₀ j₀).qRookNumber q k := by
  have hnot_img : ∀ τ : Finset (ℕ × ℕ), (i₀, j₀) ∉ τ.image (liftCell i₀ j₀) := fun τ himg ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp himg
    exact liftCell_fst_ne i₀ j₀ x (congrArg Prod.fst hx)
  rw [qRookNumber_def, Finset.mul_sum]
  refine (Finset.sum_nbij (fun τ ↦ insert (i₀, j₀) (τ.image (liftCell i₀ j₀))) ?_ ?_ ?_ ?_).symm
  · intro τ hτ
    rcases Combinatorics.mem_kRookPlacements.mp hτ with ⟨⟨hsub, hna⟩, hcard⟩
    refine Finset.mem_filter.mpr ⟨Combinatorics.mem_kRookPlacements.mpr ⟨⟨?_, ?_⟩, ?_⟩,
      Finset.mem_insert_self _ _⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | himg
      · exact (μ.mem_cells _).mpr hmem
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp himg
        exact (μ.mem_cells _).mpr (mem_delRowCol_iff_liftCell.mp
          ((μ.delRowCol i₀ j₀).mem_cells x |>.mp (hsub hx)))
    · intro d₁ hd₁ d₂ hd₂ hne
      rcases Finset.mem_insert.mp hd₁ with rfl | h₁
      · rcases Finset.mem_insert.mp hd₂ with rfl | h₂
        · exact absurd rfl hne
        · obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂
          exact ⟨(liftCell_fst_ne i₀ j₀ x₂).symm, (liftCell_snd_ne i₀ j₀ x₂).symm⟩
      · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h₁
        rcases Finset.mem_insert.mp hd₂ with rfl | h₂
        · exact ⟨liftCell_fst_ne i₀ j₀ x₁, liftCell_snd_ne i₀ j₀ x₁⟩
        · obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp h₂
          have h := hna x₁ hx₁ x₂ hx₂ (fun h ↦ hne (congrArg (liftCell i₀ j₀) h))
          exact ⟨mt (liftCell_fst_eq_iff i₀ j₀ x₁ x₂).mp h.1,
            mt (liftCell_snd_eq_iff i₀ j₀ x₁ x₂).mp h.2⟩
    · rw [Finset.card_insert_of_notMem (hnot_img τ),
        Finset.card_image_of_injective _ (liftCell_injective i₀ j₀), hcard]
  · intro τ₁ _ τ₂ _ heq
    have himg_eq : τ₁.image (liftCell i₀ j₀) = τ₂.image (liftCell i₀ j₀) := by
      simpa [Finset.erase_insert (hnot_img τ₁), Finset.erase_insert (hnot_img τ₂)] using
        congrArg (fun s : Finset (ℕ × ℕ) ↦ s.erase (i₀, j₀)) heq
    exact Finset.image_injective (liftCell_injective i₀ j₀) himg_eq
  · intro ρ hρ
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hρ) with ⟨hρk, heρ⟩
    rcases Combinatorics.mem_kRookPlacements.mp hρk with ⟨⟨hsub, hna⟩, hcard⟩
    let ρ' := ρ.erase (i₀, j₀)
    have hdisj : ∀ d ∈ ρ', d.1 ≠ i₀ ∧ d.2 ≠ j₀ := fun d hd ↦
      hna d (Finset.mem_of_mem_erase hd) (i₀, j₀) heρ (Finset.mem_erase.mp hd).1
    have hinj_drop : Set.InjOn (dropCell i₀ j₀) ρ' := fun d₁ hd₁ d₂ hd₂ heq ↦ by
      rw [← liftCell_dropCell (hdisj d₁ hd₁).1 (hdisj d₁ hd₁).2,
        ← liftCell_dropCell (hdisj d₂ hd₂).1 (hdisj d₂ hd₂).2, heq]
    have hmem_k : ρ'.image (dropCell i₀ j₀) ∈
        Combinatorics.kRookPlacements (μ.delRowCol i₀ j₀).cells k := by
      refine Combinatorics.mem_kRookPlacements.mpr ⟨⟨?_, ?_⟩, ?_⟩
      · intro c hc
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        rw [(μ.delRowCol i₀ j₀).mem_cells, mem_delRowCol_iff_liftCell,
          liftCell_dropCell (hdisj d hd).1 (hdisj d hd).2]
        exact (μ.mem_cells d).mp (hsub (Finset.mem_of_mem_erase hd))
      · intro c₁ hc₁ c₂ hc₂ hne
        obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp hc₂
        have h := hna d₁ (Finset.mem_of_mem_erase hd₁) d₂ (Finset.mem_of_mem_erase hd₂)
          (fun h ↦ hne (congrArg _ h))
        refine ⟨fun heq1 ↦ h.1 ?_, fun heq2 ↦ h.2 ?_⟩
        · rw [← liftCell_dropCell (hdisj d₁ hd₁).1 (hdisj d₁ hd₁).2,
            ← liftCell_dropCell (hdisj d₂ hd₂).1 (hdisj d₂ hd₂).2, liftCell_fst_eq_iff]
          exact heq1
        · rw [← liftCell_dropCell (hdisj d₁ hd₁).1 (hdisj d₁ hd₁).2,
            ← liftCell_dropCell (hdisj d₂ hd₂).1 (hdisj d₂ hd₂).2, liftCell_snd_eq_iff]
          exact heq2
      · rw [Finset.card_image_of_injOn hinj_drop, Finset.card_erase_of_mem heρ, hcard]; rfl
    refine ⟨ρ'.image (dropCell i₀ j₀), Finset.mem_coe.mpr hmem_k, ?_⟩
    dsimp only
    rw [Finset.image_image]
    have hid : ρ'.image (liftCell i₀ j₀ ∘ dropCell i₀ j₀) = ρ' :=
      (Finset.image_congr fun d hd ↦
        liftCell_dropCell (hdisj d hd).1 (hdisj d hd).2).trans Finset.image_id
    rw [hid, Finset.insert_erase heρ]
  · intro τ hτ
    rcases Combinatorics.mem_kRookPlacements.mp hτ with ⟨⟨hsub, _⟩, _⟩
    rw [qRookInv_insert_liftCell hmem hsouth heast hsub, pow_add]

/-- **Dworkin's rook deletion-contraction recurrence**: for every removable corner `e` of `μ`,
placing or omitting a rook at `e` decomposes `μ.qRookNumber q (k + 1)` into
`q * (μ.erase e).qRookNumber q (k + 1) + (μ.delRowCol e.1 e.2).qRookNumber q k`. -/
theorem qRookNumber_erase {A : Type*} [Semiring A] (q : A) {μ : YoungDiagram} {e : ℕ × ℕ}
    (he : μ.IsCorner e) (k : ℕ) :
    μ.qRookNumber q (k + 1) =
      q * (μ.erase e).qRookNumber q (k + 1) + (μ.delRowCol e.1 e.2).qRookNumber q k := by
  rw [qRookNumber_def,
    ← Finset.sum_filter_add_sum_filter_not (Combinatorics.kRookPlacements μ.cells (k + 1))
      (fun ρ ↦ e ∈ ρ), add_comm]
  congr 1
  · have hfilter :
        (Combinatorics.kRookPlacements μ.cells (k + 1)).filter (fun ρ ↦ e ∉ ρ) =
          Combinatorics.kRookPlacements (μ.erase e).cells (k + 1) := by
      ext ρ
      simp only [Finset.mem_filter, Combinatorics.mem_kRookPlacements,
        PaperLib.Combinatorics.isNonAttackingRookPlacement_iff, he.cells_erase, Finset.subset_erase]
      tauto
    rw [hfilter, qRookNumber_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rcases Combinatorics.mem_kRookPlacements.mp hρ with ⟨⟨hsub, _⟩, _⟩
    rw [he.cells_erase] at hsub
    have hinv : Combinatorics.qRookInv μ.cells ρ =
        Combinatorics.qRookInv (μ.erase e).cells ρ + 1 := by
      rw [Combinatorics.qRookInv_def, Combinatorics.qRookInv_def, he.cells_erase]
      let P : ℕ × ℕ → Prop := fun c ↦
        c ∉ ρ ∧ (∀ r ∈ ρ, r.1 = c.1 → r.2 < c.2) ∧ (∀ r ∈ ρ, r.2 = c.2 → r.1 < c.1)
      have heP : P e := by
        refine ⟨fun heρ ↦ (Finset.mem_erase.mp (hsub heρ)).1 rfl, ?_, ?_⟩
        · intro r hr hrow
          rcases Finset.mem_erase.mp (hsub hr) with ⟨hne, hrμ⟩
          have hrlt : r.2 < μ.rowLen e.1 :=
            mem_iff_lt_rowLen.mp (hrow ▸ (μ.mem_cells r).mp hrμ)
          have hcol_ne : r.2 ≠ e.2 := fun h ↦ hne (Prod.ext hrow h)
          have := he.rowLen_eq_snd_add_one; omega
        · intro r hr hcol
          rcases Finset.mem_erase.mp (hsub hr) with ⟨hne, hrμ⟩
          have hrlt : r.1 < μ.colLen e.2 :=
            mem_iff_lt_colLen.mp (hcol ▸ (μ.mem_cells r).mp hrμ)
          have hrow_ne : r.1 ≠ e.1 := fun h ↦ hne (Prod.ext h hcol)
          have := he.colLen_eq_fst_add_one; omega
      have hins : μ.cells.filter P = insert e ((μ.cells.erase e).filter P) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hce : c = e
        · subst hce; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨(μ.mem_cells c).mpr he.mem, heP⟩⟩
        · simp [hce]
      rw [hins, Finset.card_insert_of_notMem (by simp)]
    rw [hinv, pow_succ']
  · have hrow : μ.rowLen e.1 - 1 - e.2 = 0 := by have := he.rowLen_eq_snd_add_one; omega
    have heast : ∀ c, e.2 < c → (e.1, c) ∈ μ → μ.colLen c ≤ e.1 + 1 := fun c hc hmem ↦
      False.elim (he.right_notMem (μ.up_left_mem le_rfl (by omega) hmem))
    simpa [hrow] using sum_filter_mem_eq_pow_mul_delRowCol q he.mem he.below_notMem heast k

private lemma delRowCol_bottom_eq_zero {μ : YoungDiagram} {ℓ j₀ : ℕ} (hℓ : μ.colLen 0 ≤ ℓ + 1)
    (hj₀ : j₀ < μ.rowLen ℓ) :
    μ.delRowCol ℓ j₀ = μ.delRowCol ℓ 0 := by
  apply rowLen_injective; ext r
  rw [delRowCol_def, rowLen_delCol, rowLen_delRow, delRowCol_def, rowLen_delCol, rowLen_delRow]
  by_cases hrℓ : r < ℓ
  · have hle : μ.rowLen ℓ ≤ μ.rowLen r := μ.rowLen_anti r ℓ (le_of_lt hrℓ)
    split_ifs <;> omega
  · have hzero : μ.rowLen (r + 1) = 0 := rowLen_eq_zero_of_colLen_le (by omega)
    split_ifs <;> omega

/-- **Bottom-row recurrence for $q$-rook numbers**: whenever `μ.colLen 0 ≤ ℓ + 1` with bottom row
length `a = μ.rowLen ℓ`, classifying placements by whether row `ℓ` contains a rook yields
`μ.qRookNumber q (k + 1) = q ^ a * (μ.delRow ℓ).qRookNumber q (k + 1) +
QAnalogue.qInt q a * (μ.delRowCol ℓ 0).qRookNumber q k`. -/
theorem qRookNumber_succ_of_colLen_le_succ {A : Type*} [Semiring A] (q : A) {μ : YoungDiagram}
    {ℓ : ℕ} (hℓ : μ.colLen 0 ≤ ℓ + 1) (k : ℕ) :
    μ.qRookNumber q (k + 1) =
      q ^ μ.rowLen ℓ * (μ.delRow ℓ).qRookNumber q (k + 1) +
        QAnalogue.qInt q (μ.rowLen ℓ) * (μ.delRowCol ℓ 0).qRookNumber q k := by
  set a := μ.rowLen ℓ
  let S := Combinatorics.kRookPlacements μ.cells (k + 1)
  rw [qRookNumber_def]
  change ∑ ρ ∈ S, q ^ Combinatorics.qRookInv μ.cells ρ = _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ρ ↦ ∀ r ∈ ρ, r.1 ≠ ℓ)]
  congr 1
  · have hcells : (μ.delRow ℓ).cells = μ.cells.filter (fun c ↦ c.1 ≠ ℓ) := by
      ext ⟨r, c⟩
      simp only [mem_cells, mem_delRow, Finset.mem_filter]
      constructor
      · intro h
        split_ifs at h with hrℓ
        · exact ⟨h, ne_of_lt hrℓ⟩
        · exact False.elim (absurd (lt_colLen_zero_of_mem h) (by omega))
      · rintro ⟨h, hne⟩
        have hrlt := lt_colLen_zero_of_mem h
        rw [ite_eq_left_iff.mpr fun hge ↦ absurd (by omega : r < ℓ) hge]
        exact h
    have hS0 : S.filter (fun ρ ↦ ∀ r ∈ ρ, r.1 ≠ ℓ) =
        Combinatorics.kRookPlacements (μ.delRow ℓ).cells (k + 1) := by
      ext ρ
      simp only [S, Finset.mem_filter, Combinatorics.mem_kRookPlacements,
        PaperLib.Combinatorics.isNonAttackingRookPlacement_iff, hcells, Finset.subset_iff]
      constructor
      · rintro ⟨⟨⟨hsub, hna⟩, hcard⟩, hne⟩
        exact ⟨⟨fun c hc ↦ ⟨hsub hc, hne c hc⟩, hna⟩, hcard⟩
      · rintro ⟨⟨hsub, hna⟩, hcard⟩
        exact ⟨⟨⟨fun c hc ↦ (hsub hc).1, hna⟩, hcard⟩, fun c hc ↦ (hsub hc).2⟩
    rw [hS0, qRookNumber_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rcases Combinatorics.mem_kRookPlacements.mp hρ with ⟨⟨hsub, _⟩, _⟩
    rw [hcells] at hsub
    have hinv : Combinatorics.qRookInv μ.cells ρ =
        a + Combinatorics.qRookInv (μ.delRow ℓ).cells ρ := by
      let P : ℕ × ℕ → Prop := fun c ↦
        c ∉ ρ ∧ (∀ r ∈ ρ, r.1 = c.1 → r.2 < c.2) ∧ (∀ r ∈ ρ, r.2 = c.2 → r.1 < c.1)
      let U := μ.cells.filter P
      have hp : U.card = (U.filter fun c ↦ c.1 = ℓ).card + (U.filter fun c ↦ c.1 ≠ ℓ).card :=
        (Finset.card_filter_add_card_filter_not (fun c : ℕ × ℕ ↦ c.1 = ℓ)).symm
      have hU_eq : U.filter (fun c ↦ c.1 = ℓ) = (Finset.range a).image (fun j ↦ (ℓ, j)) := by
        ext ⟨r, c⟩
        simp only [U, P, Finset.mem_filter, mem_cells, Finset.mem_image, Finset.mem_range,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hrc, _⟩, hr⟩; subst r; exact ⟨c, mem_iff_lt_rowLen.mp hrc, rfl, rfl⟩
        · rintro ⟨j, hj, hr, hc⟩; subst r; subst c
          refine ⟨⟨mem_iff_lt_rowLen.mpr hj, ?_, ?_, ?_⟩, rfl⟩
          · exact fun hmemρ ↦ (Finset.mem_filter.mp (hsub hmemρ)).2 rfl
          · exact fun r' hr' hrfst ↦ absurd hrfst (Finset.mem_filter.mp (hsub hr')).2
          · intro r' hr' _
            rcases Finset.mem_filter.mp (hsub hr') with ⟨hr'μ, hr'ne⟩
            have := lt_colLen_zero_of_mem ((μ.mem_cells r').mp hr'μ); omega
      have hU_ne : U.filter (fun c ↦ c.1 ≠ ℓ) = (μ.delRow ℓ).cells.filter P := by
        rw [hcells, Finset.filter_comm]
      rw [Combinatorics.qRookInv_def, Combinatorics.qRookInv_def]
      change U.card = a + ((μ.delRow ℓ).cells.filter P).card
      rw [hp, hU_eq, Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).2),
        Finset.card_range, hU_ne]
    rw [hinv, pow_add]
  · have hbiUnion :
        S.filter (fun ρ ↦ ¬ ∀ r ∈ ρ, r.1 ≠ ℓ) =
          (Finset.range a).biUnion (fun j₀ ↦ S.filter (fun ρ ↦ (ℓ, j₀) ∈ ρ)) := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, not_forall,
        Classical.not_not]
      constructor
      · rintro ⟨hρS, ⟨⟨r, j₀⟩, hrρ, rfl⟩⟩
        rcases Combinatorics.mem_kRookPlacements.mp hρS with ⟨⟨hsub, _⟩, _⟩
        exact ⟨j₀, mem_iff_lt_rowLen.mp ((μ.mem_cells _).mp (hsub hrρ)), hρS, hrρ⟩
      · rintro ⟨j₀, _, hρS, hmemρ⟩
        exact ⟨hρS, ⟨(ℓ, j₀), hmemρ, rfl⟩⟩
    have hdisj : (Finset.range a : Set ℕ).PairwiseDisjoint
        (fun j₀ ↦ S.filter (fun ρ ↦ (ℓ, j₀) ∈ ρ)) := by
      intro j₁ _ j₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro ρ h₁ h₂
      rcases Finset.mem_filter.mp h₁ with ⟨hρS, hm₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨_, hm₂⟩
      rcases Combinatorics.mem_kRookPlacements.mp hρS with ⟨⟨_, hna⟩, _⟩
      exact (hna (ℓ, j₁) hm₁ (ℓ, j₂) hm₂ (fun h ↦ hne (Prod.mk.inj h).2)).1 rfl
    rw [hbiUnion, Finset.sum_biUnion hdisj]
    have hterm :
        ∀ j₀ ∈ Finset.range a,
          ∑ ρ ∈ S.filter (fun ρ ↦ (ℓ, j₀) ∈ ρ), q ^ Combinatorics.qRookInv μ.cells ρ =
            q ^ (a - 1 - j₀) * (μ.delRowCol ℓ 0).qRookNumber q k := by
      intro j₀ hj₀
      have hjlt : j₀ < a := Finset.mem_range.mp hj₀
      have hmem : (ℓ, j₀) ∈ μ := mem_iff_lt_rowLen.mpr hjlt
      have hsouth : (ℓ + 1, j₀) ∉ μ := fun h ↦ absurd (lt_colLen_zero_of_mem h) (by omega)
      have heast : ∀ c, j₀ < c → (ℓ, c) ∈ μ → μ.colLen c ≤ ℓ + 1 :=
        fun c _ _ ↦ (μ.colLen_anti 0 c (Nat.zero_le c)).trans hℓ
      rw [sum_filter_mem_eq_pow_mul_delRowCol q hmem hsouth heast k,
        delRowCol_bottom_eq_zero hℓ hjlt]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    rw [QAnalogue.qInt_def, ← Finset.sum_range_reflect (fun i ↦ q ^ i) a]

/-! ### Section 4: Garsia--Remmel product factorization theorem -/

/-- **Garsia--Remmel signed product theorem**: for any commutative ring `A`, unit `q : Aˣ`,
Young diagram `μ` with `μ.colLen 0 ≤ ℓ`, and integer `x : ℤ`,
$\sum_{k = 0}^\ell R_k(\mu; q) \prod_{i = 0}^{\ell - k - 1} [x - i]_q =
\prod_{i = 0}^{\ell - 1} [x + \mu_{\ell - 1 - i} - i]_q$. -/
theorem sum_qRookNumber_mul_signedQFalling {A : Type*} [CommRing A] (q : Aˣ) (μ : YoungDiagram)
    {ℓ : ℕ} (hℓ : μ.colLen 0 ≤ ℓ) (x : ℤ) :
    ∑ k ∈ Finset.range (ℓ + 1),
      μ.qRookNumber (q : A) k * QAnalogue.signedQFalling q x (ℓ - k) =
      ∏ i ∈ Finset.range ℓ,
        QAnalogue.signedQInt q (x + (μ.rowLen (ℓ - 1 - i) : ℤ) - (i : ℤ)) := by
  induction ℓ generalizing μ x with
  | zero =>
    have hcard : μ.card = 0 := by rw [card_eq_sum_range_rowLen μ hℓ]; simp
    simp [hcard]
  | succ ℓ ih =>
    by_cases ha : μ.rowLen ℓ = 0
    · have hcol : μ.colLen 0 ≤ ℓ := by
        by_contra hlt
        have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : ℓ < μ.colLen 0)); omega
      rw [Finset.sum_range_succ, qRookNumber_eq_zero_of_colLen_lt (by omega) (q : A), zero_mul,
        add_zero]
      have hstep :
          ∑ k ∈ Finset.range (ℓ + 1),
            μ.qRookNumber (q : A) k * QAnalogue.signedQFalling q x (ℓ + 1 - k) =
            QAnalogue.signedQInt q x *
              ∑ k ∈ Finset.range (ℓ + 1),
                μ.qRookNumber (q : A) k * QAnalogue.signedQFalling q (x - 1) (ℓ - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show ℓ + 1 - k = (ℓ - k) + 1 by omega, QAnalogue.signedQFalling_succ']; ring
      rw [hstep, ih μ hcol (x - 1), Finset.prod_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero, ha, Nat.cast_zero, add_zero, sub_zero,
        mul_comm (QAnalogue.signedQInt q x)]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show ℓ - (j + 1) = ℓ - 1 - j by omega]; congr 1; push_cast; ring
    · set a := μ.rowLen ℓ
      have hapos : 0 < a := Nat.pos_of_ne_zero ha
      have hcol_del : (μ.delRow ℓ).colLen 0 ≤ ℓ := by rw [colLen_delRow]; split_ifs <;> omega
      have hcol_delrc : (μ.delRowCol ℓ 0).colLen 0 ≤ ℓ := by
        rw [delRowCol_def, colLen_delCol]; split_ifs
        · omega
        · exact (colLen_anti (μ.delRow ℓ) 0 1 (Nat.zero_le 1)).trans hcol_del
      have h0 : μ.qRookNumber (q : A) 0 =
          (q : A) ^ a * (μ.delRow ℓ).qRookNumber (q : A) 0 := by
        rw [qRookNumber_zero, qRookNumber_zero, ← pow_add, add_comm, card_delRow]
      rw [Finset.sum_range_succ', Nat.sub_zero, h0]
      have hsum_rec :
          ∑ k ∈ Finset.range (ℓ + 1),
            μ.qRookNumber (q : A) (k + 1) * QAnalogue.signedQFalling q x (ℓ + 1 - (k + 1)) =
          (q : A) ^ a *
            (∑ k ∈ Finset.range (ℓ + 1),
              (μ.delRow ℓ).qRookNumber (q : A) (k + 1) *
                QAnalogue.signedQFalling q x (ℓ - k)) +
          QAnalogue.qInt (q : A) a *
            (∑ k ∈ Finset.range (ℓ + 1),
              (μ.delRowCol ℓ 0).qRookNumber (q : A) k *
                QAnalogue.signedQFalling q x (ℓ - k)) := by
        simp only [Nat.add_sub_add_right, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [qRookNumber_succ_of_colLen_le_succ (q : A) hℓ k]; ring
      have hfirst :
          (q : A) ^ a * (μ.delRow ℓ).qRookNumber (q : A) 0 *
              QAnalogue.signedQFalling q x (ℓ + 1) +
            (q : A) ^ a *
              ∑ k ∈ Finset.range (ℓ + 1),
                (μ.delRow ℓ).qRookNumber (q : A) (k + 1) *
                  QAnalogue.signedQFalling q x (ℓ - k) =
          (q : A) ^ a * QAnalogue.signedQInt q x *
            ∑ k ∈ Finset.range (ℓ + 1),
              (μ.delRow ℓ).qRookNumber (q : A) k *
                QAnalogue.signedQFalling q (x - 1) (ℓ - k) := by
        have hvan : (μ.delRow ℓ).qRookNumber (q : A) (ℓ + 1) = 0 :=
          qRookNumber_eq_zero_of_colLen_lt (by omega) (q : A)
        rw [Finset.sum_range_succ (f := fun k ↦
              (μ.delRow ℓ).qRookNumber (q : A) (k + 1) * QAnalogue.signedQFalling q x (ℓ - k)),
          hvan, zero_mul, add_zero]
        have hcomb :
            (μ.delRow ℓ).qRookNumber (q : A) 0 * QAnalogue.signedQFalling q x (ℓ + 1) +
              ∑ k ∈ Finset.range ℓ,
                (μ.delRow ℓ).qRookNumber (q : A) (k + 1) *
                  QAnalogue.signedQFalling q x (ℓ - k) =
            ∑ k ∈ Finset.range (ℓ + 1),
              (μ.delRow ℓ).qRookNumber (q : A) k *
                QAnalogue.signedQFalling q x (ℓ + 1 - k) := by
          symm
          rw [Finset.sum_range_succ', add_comm]
          simp only [Nat.add_sub_add_right, Nat.sub_zero]
        rw [mul_assoc, ← mul_add, hcomb, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show ℓ + 1 - k = (ℓ - k) + 1 by omega, QAnalogue.signedQFalling_succ']; ring
      have hlhs_eq :
          (∑ k ∈ Finset.range (ℓ + 1),
              μ.qRookNumber (q : A) (k + 1) * QAnalogue.signedQFalling q x (ℓ + 1 - (k + 1))) +
            (q : A) ^ a * (μ.delRow ℓ).qRookNumber (q : A) 0 *
              QAnalogue.signedQFalling q x (ℓ + 1) =
          (q : A) ^ a * QAnalogue.signedQInt q x *
            (∑ k ∈ Finset.range (ℓ + 1),
              (μ.delRow ℓ).qRookNumber (q : A) k *
                QAnalogue.signedQFalling q (x - 1) (ℓ - k)) +
          QAnalogue.qInt (q : A) a *
            (∑ k ∈ Finset.range (ℓ + 1),
              (μ.delRowCol ℓ 0).qRookNumber (q : A) k *
                QAnalogue.signedQFalling q x (ℓ - k)) := by
        rw [hsum_rec]; linear_combination hfirst
      rw [hlhs_eq, ih (μ.delRow ℓ) hcol_del (x - 1), ih (μ.delRowCol ℓ 0) hcol_delrc x]
      set P : A := ∏ j ∈ Finset.range ℓ,
        QAnalogue.signedQInt q (x - 1 + (μ.rowLen (ℓ - 1 - j) : ℤ) - (j : ℤ))
      have hP1 :
          ∏ i ∈ Finset.range ℓ,
            QAnalogue.signedQInt q
              (x - 1 + ((μ.delRow ℓ).rowLen (ℓ - 1 - i) : ℤ) - (i : ℤ)) = P := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjlt : j < ℓ := Finset.mem_range.mp hj
        rw [rowLen_delRow, ite_eq_left_iff.mpr fun hc ↦ absurd (by omega : ℓ - 1 - j < ℓ) hc]
      have hP2 :
          ∏ i ∈ Finset.range ℓ,
            QAnalogue.signedQInt q
              (x + ((μ.delRowCol ℓ 0).rowLen (ℓ - 1 - i) : ℤ) - (i : ℤ)) = P := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjlt : j < ℓ := Finset.mem_range.mp hj
        have hrle : a ≤ μ.rowLen (ℓ - 1 - j) := μ.rowLen_anti (ℓ - 1 - j) ℓ (by omega)
        have hpos_r : 0 < μ.rowLen (ℓ - 1 - j) := lt_of_lt_of_le hapos hrle
        rw [delRowCol_def, rowLen_delCol, rowLen_delRow,
          ite_eq_left_iff.mpr fun hc ↦ absurd (by omega : ℓ - 1 - j < ℓ) hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd hpos_r hc]
        congr 1; omega
      rw [hP1, hP2, ← add_mul]
      have hfactor :
          (q : A) ^ a * QAnalogue.signedQInt q x + QAnalogue.qInt (q : A) a =
            QAnalogue.signedQInt q (x + (a : ℤ)) := by
        have hadd := QAnalogue.signedQInt_add q (a : ℤ) x
        rw [QAnalogue.signedQInt_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
          add_comm (a : ℤ) x] at hadd
        rw [hadd, add_comm]
      rw [hfactor, Finset.prod_range_succ', mul_comm _ P]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_zero, sub_zero]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show ℓ - (j + 1) = ℓ - 1 - j by omega]; congr 1; push_cast; ring

private lemma exists_zero_step_down {f : ℕ → ℤ} (h0 : 0 ≤ f 0) {i : ℕ}
    (hstep : ∀ j < i, f j - 1 ≤ f (j + 1)) (hi : f i < 0) :
    ∃ j < i, f j = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hfi : f i < 0
    · obtain ⟨j, hj, hfj⟩ := ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) hfi
      exact ⟨j, Nat.lt_succ_of_lt hj, hfj⟩
    · have hstep_i := hstep i (Nat.lt_succ_self i)
      exact ⟨i, Nat.lt_succ_self i, by omega⟩

private lemma prod_signedQInt_eq_prod_qInt {A : Type*} [CommRing A] (q : Aˣ) (μ : YoungDiagram)
    (ℓ x : ℕ) :
    (∏ i ∈ Finset.range ℓ,
      QAnalogue.signedQInt q ((x : ℤ) + (μ.rowLen (ℓ - 1 - i) : ℤ) - (i : ℤ))) =
    ∏ i ∈ Finset.range ℓ, QAnalogue.qInt (q : A) (x + μ.rowLen (ℓ - 1 - i) - i) := by
  by_cases hnonneg : ∀ i ∈ Finset.range ℓ,
      0 ≤ (x : ℤ) + (μ.rowLen (ℓ - 1 - i) : ℤ) - (i : ℤ)
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hfi := hnonneg i hi
    have hcast :
        ((x + μ.rowLen (ℓ - 1 - i) - i : ℕ) : ℤ) =
          (x : ℤ) + (μ.rowLen (ℓ - 1 - i) : ℤ) - (i : ℤ) := by omega
    rw [← hcast, QAnalogue.signedQInt_natCast]
  · push Not at hnonneg
    obtain ⟨i₀, hi₀, hlt⟩ := hnonneg
    have hi₀_lt : i₀ < ℓ := Finset.mem_range.mp hi₀
    let f : ℕ → ℤ := fun i ↦ (x : ℤ) + (μ.rowLen (ℓ - 1 - i) : ℤ) - (i : ℤ)
    have hfstep : ∀ j < i₀, f j - 1 ≤ f (j + 1) := fun j hj ↦ by
      simp only [f]
      have := μ.rowLen_anti (ℓ - 1 - (j + 1)) (ℓ - 1 - j) (by omega)
      omega
    obtain ⟨j₀, hj₀, hfj₀⟩ :=
      exists_zero_step_down (f := f) (by simp only [f]; omega) hfstep hlt
    have hlhs :
        (∏ i ∈ Finset.range ℓ,
          QAnalogue.signedQInt q ((x : ℤ) + (μ.rowLen (ℓ - 1 - i) : ℤ) - (i : ℤ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (hj₀.trans hi₀_lt))
        (by
          have h0 : (x : ℤ) + (μ.rowLen (ℓ - 1 - j₀) : ℤ) - (j₀ : ℤ) = 0 := hfj₀
          rw [h0, QAnalogue.signedQInt_zero])
    have hrhs :
        (∏ i ∈ Finset.range ℓ, QAnalogue.qInt (q : A) (x + μ.rowLen (ℓ - 1 - i) - i)) = 0 :=
      Finset.prod_eq_zero hi₀
        (by rw [show x + μ.rowLen (ℓ - 1 - i₀) - i₀ = 0 by omega, QAnalogue.qInt_zero])
    exact hlhs.trans hrhs.symm

/-- **Garsia--Remmel product theorem** (natural-argument version): for any commutative semiring
`A`, element `q : A`, Young diagram `μ` with `μ.colLen 0 ≤ ℓ`, and `x : ℕ`,
$\sum_{k = 0}^\ell R_k(\mu; q) \prod_{i = 0}^{\ell - k - 1} [x - i]_q =
\prod_{i = 0}^{\ell - 1} [x + \mu_{\ell - 1 - i} - i]_q$. -/
theorem sum_qRookNumber_mul_qFalling {A : Type*} [CommSemiring A] (q : A) (μ : YoungDiagram)
    {ℓ : ℕ} (hℓ : μ.colLen 0 ≤ ℓ) (x : ℕ) :
    ∑ k ∈ Finset.range (ℓ + 1), μ.qRookNumber q k * QAnalogue.qFalling q x (ℓ - k) =
      ∏ i ∈ Finset.range ℓ, QAnalogue.qInt q (x + μ.rowLen (ℓ - 1 - i) - i) := by
  have hpoly :
      ∑ k ∈ Finset.range (ℓ + 1),
        μ.qRookNumber (Polynomial.X : ℕ[X]) k *
          QAnalogue.qFalling (Polynomial.X : ℕ[X]) x (ℓ - k) =
      ∏ i ∈ Finset.range ℓ,
        QAnalogue.qInt (Polynomial.X : ℕ[X]) (x + μ.rowLen (ℓ - 1 - i) - i) := by
    let φ : ℕ[X] →+* LaurentPolynomial ℤ :=
      (Polynomial.toLaurent (R := ℤ)).comp (Polynomial.mapRingHom (Nat.castRingHom ℤ))
    have hφ_inj : Function.Injective φ :=
      Polynomial.toLaurent_injective.comp (Polynomial.map_injective _ Nat.cast_injective)
    let u : (LaurentPolynomial ℤ)ˣ :=
      ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
        by rw [← LaurentPolynomial.T_add]; simp,
        by rw [← LaurentPolynomial.T_add]; simp⟩
    have hφX : φ Polynomial.X = (u : LaurentPolynomial ℤ) := by simp [φ, u]
    apply hφ_inj
    simp only [map_sum, map_mul, map_prod, map_qRookNumber, QAnalogue.map_qFalling,
      QAnalogue.map_qInt, hφX, ← QAnalogue.signedQFalling_natCast]
    rw [sum_qRookNumber_mul_signedQFalling u μ hℓ (x : ℤ), prod_signedQInt_eq_prod_qInt]
  let ψ : ℕ[X] →+* A := Polynomial.eval₂RingHom (Nat.castRingHom A) q
  simpa [ψ, map_sum, map_mul, map_prod, map_qRookNumber, QAnalogue.map_qFalling,
    QAnalogue.map_qInt] using congrArg ψ hpoly

/-- **Maximal-rook product formula** (signed version): at `k = ℓ` with `μ.colLen 0 ≤ ℓ`,
$R_\ell(\mu; q) = \prod_{i = 0}^{\ell - 1} [\mu_{\ell - 1 - i} - i]_q$ for any unit `q : Aˣ` in a
commutative ring `A`. -/
theorem qRookNumber_eq_prod_signedQInt {A : Type*} [CommRing A] (q : Aˣ) (μ : YoungDiagram)
    {ℓ : ℕ} (hℓ : μ.colLen 0 ≤ ℓ) :
    μ.qRookNumber (q : A) ℓ =
      ∏ i ∈ Finset.range ℓ, QAnalogue.signedQInt q ((μ.rowLen (ℓ - 1 - i) : ℤ) - (i : ℤ)) := by
  have h := sum_qRookNumber_mul_signedQFalling q μ hℓ 0
  rw [Finset.sum_range_succ, Nat.sub_self, QAnalogue.signedQFalling_zero, mul_one] at h
  have hzero :
      ∑ k ∈ Finset.range ℓ,
        μ.qRookNumber (q : A) k * QAnalogue.signedQFalling q 0 (ℓ - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < ℓ := Finset.mem_range.mp hk
    rw [show ℓ - k = (ℓ - 1 - k) + 1 by omega, QAnalogue.signedQFalling_zero_left_succ, mul_zero]
  rw [hzero, zero_add] at h
  simpa using h

/-- **Maximal-rook product formula** (characteristic-free semiring version): at `k = ℓ` with
`μ.colLen 0 ≤ ℓ`, $R_\ell(\mu; q) = \prod_{i = 0}^{\ell - 1} [\mu_{\ell - 1 - i} - i]_q$ in any
commutative semiring `A`. -/
theorem qRookNumber_self_colLen {A : Type*} [CommSemiring A] (q : A) (μ : YoungDiagram)
    {ℓ : ℕ} (hℓ : μ.colLen 0 ≤ ℓ) :
    μ.qRookNumber q ℓ =
      ∏ i ∈ Finset.range ℓ, QAnalogue.qInt q (μ.rowLen (ℓ - 1 - i) - i) := by
  have h := sum_qRookNumber_mul_qFalling q μ hℓ 0
  rw [Finset.sum_range_succ, Nat.sub_self, QAnalogue.qFalling_zero, mul_one] at h
  have hzero :
      ∑ k ∈ Finset.range ℓ, μ.qRookNumber q k * QAnalogue.qFalling q 0 (ℓ - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < ℓ := Finset.mem_range.mp hk
    rw [QAnalogue.qFalling_eq_zero_of_lt q (by omega), mul_zero]
  rw [hzero, zero_add] at h
  simpa using h

/-- Explicit evaluation of all non-vanishing $q$-rook polynomials on the Young diagram of shape
$(2, 1)$ over `ℤ`: $R_0 = X^3$, $R_1 = X^2 + 2 X$, and $R_2 = 1$. -/
theorem qRookPoly_two_one :
    let μ := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    μ.qRookPoly ℤ 0 = Polynomial.X ^ 3 ∧
      μ.qRookPoly ℤ 1 = Polynomial.X ^ 2 + 2 * Polynomial.X ∧
      μ.qRookPoly ℤ 2 = 1 := by
  intro μ
  have hcol : μ.colLen 0 ≤ 2 := colLen_ofRowLensFin_le ![2, 1] _ 0
  have hr0 : μ.rowLen 0 = 2 := by
    refine nat_eq_of_lt_iff_lt fun j ↦ ?_
    rw [← mem_iff_lt_rowLen, mem_ofRowLensFin_iff]
    simp
  have hr1 : μ.rowLen 1 = 1 := by
    refine nat_eq_of_lt_iff_lt fun j ↦ ?_
    rw [← mem_iff_lt_rowLen, mem_ofRowLensFin_iff]
    simp
  have hcard : μ.card = 3 := by
    rw [card_eq_sum_range_rowLen μ hcol, Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1]
  have hR0 : μ.qRookPoly ℤ 0 = Polynomial.X ^ 3 := by
    rw [qRookPoly_def, qRookNumber_zero, hcard]
  have hR2 : μ.qRookPoly ℤ 2 = 1 := by
    rw [qRookPoly_def, qRookNumber_self_colLen Polynomial.X μ hcol, Finset.prod_range_succ,
      Finset.prod_range_one]
    simp [hr0, hr1]
  refine ⟨hR0, ?_, hR2⟩
  have hsum := sum_qRookNumber_mul_qFalling (Polynomial.X : ℤ[X]) μ hcol 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul, hr0, hr1, Nat.reduceAdd, Nat.reduceSub] at hsum
  rw [← qRookPoly_def, ← qRookPoly_def, ← qRookPoly_def, hR0, hR2] at hsum
  simp only [QAnalogue.qFalling_zero, QAnalogue.qFalling_succ, Nat.reduceSub, QAnalogue.qInt_zero,
    QAnalogue.qInt_succ, pow_zero, pow_one] at hsum
  linear_combination hsum

end YoungDiagram
