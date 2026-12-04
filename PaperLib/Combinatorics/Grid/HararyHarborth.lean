module

public import PaperLib.Combinatorics.Grid.Polyomino

/-!
# Canonical Alonso–Cerf Decompositions and the Harary–Harborth Theorem

This module develops the canonical Alonso–Cerf integer decomposition $n = \ell(\ell + \epsilon) +
k$, constructs explicit rectangle-plus-strip basic $n$-ominoes attaining maximum internal contacts
and minimum exposed perimeter, and proves the Harary–Harborth (1976) and Alonso–Cerf (1996)
extremal characterization for planar lattice polyominoes.

## Main declarations
- `Combinatorics.Grid.decompSide`, `Combinatorics.Grid.decompEps`, `Combinatorics.Grid.decompRem`,
  `Combinatorics.Grid.decomp_eq`, `Combinatorics.Grid.decomp_unique_of_lt`,
  `Combinatorics.Grid.decomp_of_le_side`, `Combinatorics.Grid.decomp_unique_of_le_side_of_pos`:
  canonical Alonso–Cerf integer decomposition $n = \ell(\ell + \epsilon) + k$ and uniqueness.
- `Combinatorics.Grid.rectStripPolyomino`, `Combinatorics.Grid.isPolyomino_rectStripPolyomino`,
  `Combinatorics.Grid.internalEdges_rectStripPolyomino_zero`,
  `Combinatorics.Grid.internalEdges_rectStripPolyomino_pos`, `Combinatorics.Grid.basicPolyomino`,
  `Combinatorics.Grid.isNOmino_basicPolyomino`, `Combinatorics.Grid.internalEdges_basicPolyomino`,
  `Combinatorics.Grid.polyominoPerimeter_basicPolyomino`: explicit rectangle-plus-strip and basic
  $n$-ominoes attaining $\lfloor 2n - 2\sqrt{n}\rfloor_+$ internal contacts and
  $2\lceil 2\sqrt{n}\rceil_+$ perimeter.
- `Combinatorics.Grid.isGreatest_internalEdges_isNOmino`,
  `Combinatorics.Grid.isGreatest_internalEdges_card_eq`,
  `Combinatorics.Grid.sSup_internalEdges_isNOmino`, `Combinatorics.Grid.sSup_internalEdges_card_eq`,
  `Combinatorics.Grid.isLeast_polyominoPerimeter_isNOmino`,
  `Combinatorics.Grid.sInf_polyominoPerimeter_isNOmino`,
  `Combinatorics.Grid.internalEdges_eq_floor_iff_min_perimeter`,
  `Combinatorics.Grid.harary_harborth_tfae`: Harary–Harborth / Alonso–Cerf extremal theorems and
  four-way equivalence.
-/

@[expose] public section

namespace Combinatorics.Grid

section CanonicalDecomposition

/-- The base side length $\ell = \lfloor\sqrt{n}\rfloor$ in the canonical Alonso–Cerf
decomposition $n = \ell(\ell + \epsilon) + k$. -/
def decompSide (n : ℕ) : ℕ := Nat.sqrt n

/-- Definitional unfolding of `Combinatorics.Grid.decompSide`. -/
lemma decompSide_def (n : ℕ) : decompSide n = Nat.sqrt n := rfl

/-- The quasi-square aspect indicator $\epsilon \in \{0, 1\}$ in the canonical Alonso–Cerf
decomposition $n = \ell(\ell + \epsilon) + k$, equal to $0$ if $n < \ell(\ell + 1)$ and $1$
otherwise. -/
def decompEps (n : ℕ) : ℕ := if n < Nat.sqrt n * (Nat.sqrt n + 1) then 0 else 1

/-- Definitional unfolding of `Combinatorics.Grid.decompEps`. -/
lemma decompEps_def (n : ℕ) :
    decompEps n = if n < Nat.sqrt n * (Nat.sqrt n + 1) then 0 else 1 := rfl

/-- The strip remainder $k = n - \ell(\ell + \epsilon)$ in the canonical Alonso–Cerf decomposition
$n = \ell(\ell + \epsilon) + k$. -/
def decompRem (n : ℕ) : ℕ := n - decompSide n * (decompSide n + decompEps n)

/-- Definitional unfolding of `Combinatorics.Grid.decompRem`. -/
lemma decompRem_def (n : ℕ) :
    decompRem n = n - decompSide n * (decompSide n + decompEps n) := rfl

/-- Whenever $1 \le n$, `Combinatorics.Grid.decompSide` satisfies $1 \le \ell(n)$. -/
lemma decompSide_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ decompSide n := by
  rw [decompSide_def]
  by_contra h0
  have hz : n.sqrt = 0 := by omega
  have hlt : n < 1 := by simpa [hz] using Nat.lt_succ_sqrt n
  omega

/-- For every $n \in \mathbb{N}$, `Combinatorics.Grid.decompEps` equals $0$ or $1$. -/
lemma decompEps_eq_zero_or_one (n : ℕ) : decompEps n = 0 ∨ decompEps n = 1 := by
  rw [decompEps_def]; split_ifs <;> simp

/-- For every $n \in \mathbb{N}$, `Combinatorics.Grid.decompEps` belongs to $\{0, 1\}$. -/
lemma decompEps_mem_zero_one (n : ℕ) : decompEps n ∈ ({0, 1} : Set ℕ) :=
  decompEps_eq_zero_or_one n

/-- For every $n \in \mathbb{N}$, the quasi-square base product satisfies
$\ell(\ell + \epsilon) \le n$. -/
lemma decompSide_mul_le (n : ℕ) :
    decompSide n * (decompSide n + decompEps n) ≤ n := by
  rw [decompSide_def, decompEps_def]
  split_ifs with h
  · simpa using Nat.sqrt_le n
  · exact Nat.not_lt.mp h

/-- Canonical decomposition identity: $\ell(\ell + \epsilon) + k = n$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem decomp_eq (n : ℕ) :
    decompSide n * (decompSide n + decompEps n) + decompRem n = n :=
  Nat.add_sub_of_le (decompSide_mul_le n)

/-- For every $n \in \mathbb{N}$, the canonical remainder satisfies $k < \ell + \epsilon$. -/
theorem decompRem_lt (n : ℕ) :
    decompRem n < decompSide n + decompEps n := by
  have hle := Nat.sqrt_le n
  have hlt := Nat.lt_succ_sqrt n
  have h1 : n.sqrt * (n.sqrt + 1) = n.sqrt * n.sqrt + n.sqrt := by ring
  have h2 : n.sqrt.succ * n.sqrt.succ = n.sqrt * (n.sqrt + 1) + n.sqrt + 1 := by
    rw [Nat.succ_eq_add_one]; ring
  rw [decompRem_def, decompSide_def, decompEps_def]
  split_ifs with h
  · rw [add_zero]; omega
  · omega

/-- For every $n \in \mathbb{N}$, the canonical remainder satisfies $k \le \ell$. -/
theorem decompRem_le_decompSide (n : ℕ) : decompRem n ≤ decompSide n := by
  have hlt := decompRem_lt n
  rcases decompEps_eq_zero_or_one n with hε | hε <;> omega

/-- **Uniqueness of the Alonso–Cerf Decomposition**: for every $n \in \mathbb{N}$, the canonical
triple defined by `Combinatorics.Grid.decompSide`, `Combinatorics.Grid.decompEps`, and
`Combinatorics.Grid.decompRem` is the unique triple $(\ell, \epsilon, k) \in \mathbb{N}^3$
satisfying $\epsilon \in \{0, 1\}$, $k < \ell + \epsilon$, and $\ell(\ell + \epsilon) + k = n$. -/
theorem decomp_unique_of_lt {n l ε k : ℕ} (hε : ε ∈ ({0, 1} : Set ℕ))
    (hk : k < l + ε) (heq : l * (l + ε) + k = n) :
    (l, ε, k) = (decompSide n, decompEps n, decompRem n) := by
  have hε01 : ε = 0 ∨ ε = 1 := hε
  have hsq_le : l * l ≤ n := by rcases hε01 with rfl | rfl <;> nlinarith
  have hlt_succ : n < (l + 1) * (l + 1) := by rcases hε01 with rfl | rfl <;> nlinarith
  have hl_eq : l = n.sqrt := by
    have hs_le := Nat.sqrt_le n
    have hs_lt := Nat.lt_succ_sqrt n
    rw [Nat.succ_eq_add_one] at hs_lt
    have h1 : l < n.sqrt + 1 := by nlinarith
    have h2 : n.sqrt < l + 1 := by nlinarith
    omega
  have hl_side : l = decompSide n := hl_eq
  have hε_eq : ε = decompEps n := by
    rw [decompEps_def, ← hl_eq]
    split_ifs with hlt
    · rcases hε01 with rfl | rfl
      · rfl
      · exfalso; nlinarith
    · rcases hε01 with rfl | rfl
      · exfalso; exact hlt (by nlinarith)
      · rfl
  have hk_eq : k = decompRem n := by rw [decompRem_def, ← hl_side, ← hε_eq]; omega
  rw [hl_side, hε_eq, hk_eq]

/-- If $n \in \mathbb{N}$ is written as $n = \ell(\ell + \epsilon) + k$ with
$\epsilon \in \{0, 1\}$ and $k \le \ell$, then $\ell$ equals `Combinatorics.Grid.decompSide` at
$n$. -/
theorem decompSide_eq_of_le_side {n l ε k : ℕ} (hε : ε ∈ ({0, 1} : Set ℕ))
    (hk : k ≤ l) (heq : l * (l + ε) + k = n) :
    l = decompSide n := by
  rcases (hε : ε = 0 ∨ ε = 1) with rfl | rfl
  · rcases lt_or_eq_of_le hk with hklt | rfl
    · exact (Prod.mk.inj (decomp_unique_of_lt (Or.inl rfl) (by omega) heq)).1
    · exact (Prod.mk.inj (decomp_unique_of_lt (k := 0) (Or.inr rfl) (by omega) (by nlinarith))).1
  · exact (Prod.mk.inj (decomp_unique_of_lt (Or.inr rfl) (by omega) heq)).1

/-- **Oblong Rectangle Coincidence Characterization**: if $n \in \mathbb{N}$ is written as
$n = \ell(\ell + \epsilon) + k$ with $\epsilon \in \{0, 1\}$ and $k \le \ell$, then either
$(\epsilon, k)$ agrees with the canonical pair from `Combinatorics.Grid.decompEps` and
`Combinatorics.Grid.decompRem`, or $n = \ell(\ell + 1)$ is an oblong rectangle with
$(\epsilon, k) = (0, \ell)$ and canonical pair $(1, 0)$. -/
theorem decomp_of_le_side {n l ε k : ℕ} (hε : ε ∈ ({0, 1} : Set ℕ))
    (hk : k ≤ l) (heq : l * (l + ε) + k = n) :
    (ε, k) = (decompEps n, decompRem n) ∨
      (n = l * (l + 1) ∧ (ε, k) = (0, l) ∧ (decompEps n, decompRem n) = (1, 0)) := by
  rcases (hε : ε = 0 ∨ ε = 1) with rfl | rfl
  · rcases lt_or_eq_of_le hk with hklt | hk_eq
    · exact Or.inl (Prod.mk.inj (decomp_unique_of_lt (Or.inl rfl) (by omega) heq)).2
    · rw [hk_eq] at heq ⊢
      have h1 := (Prod.mk.inj (decomp_unique_of_lt (l := l) (k := 0)
        (Or.inr rfl) (by omega) (by nlinarith))).2
      exact Or.inr ⟨by nlinarith, rfl, h1.symm⟩
  · exact Or.inl (Prod.mk.inj (decomp_unique_of_lt (Or.inr rfl) (by omega) heq)).2

/-- **Uniqueness under Nonempty Strip Convention**: under the alternative convention
$\epsilon \in \{0, 1\}$, $k \le \ell$, and $\epsilon = 1 \implies 1 \le k$, the decomposition
$n = \ell(\ell + \epsilon) + k$ of any $n \in \mathbb{N}$ is also unique. -/
theorem decomp_unique_of_le_side_of_pos {n l₁ ε₁ k₁ l₂ ε₂ k₂ : ℕ}
    (hε₁ : ε₁ ∈ ({0, 1} : Set ℕ)) (hk₁ : k₁ ≤ l₁) (hpos₁ : ε₁ = 1 → 1 ≤ k₁)
    (heq₁ : l₁ * (l₁ + ε₁) + k₁ = n)
    (hε₂ : ε₂ ∈ ({0, 1} : Set ℕ)) (hk₂ : k₂ ≤ l₂) (hpos₂ : ε₂ = 1 → 1 ≤ k₂)
    (heq₂ : l₂ * (l₂ + ε₂) + k₂ = n) :
    (l₁, ε₁, k₁) = (l₂, ε₂, k₂) := by
  have hl : l₁ = l₂ :=
    (decompSide_eq_of_le_side hε₁ hk₁ heq₁).trans (decompSide_eq_of_le_side hε₂ hk₂ heq₂).symm
  subst hl
  congr 1
  rcases decomp_of_le_side hε₁ hk₁ heq₁ with h₁ | ⟨_, h₁, hd⟩
  · rcases decomp_of_le_side hε₂ hk₂ heq₂ with h₂ | ⟨_, _, hd⟩
    · exact h₁.trans h₂.symm
    · obtain ⟨hε₁', hk₁'⟩ := Prod.mk.inj (h₁.trans hd)
      exact absurd (hpos₁ hε₁') (by omega)
  · rcases decomp_of_le_side hε₂ hk₂ heq₂ with h₂ | ⟨_, h₂, _⟩
    · obtain ⟨hε₂', hk₂'⟩ := Prod.mk.inj (h₂.trans hd)
      exact absurd (hpos₂ hε₂') (by omega)
    · exact h₁.trans h₂.symm

end CanonicalDecomposition

section BasicPolyomino

/-- The explicit rectangle-plus-strip lattice configuration $R_{a, b, k} = ([0, a) \times [0, b))
\cup ([0, k) \times \{b\}) \subseteq \mathbb{Z} \times \mathbb{Z}$, consisting of an $a \times b$
rectangle together with a $k \times 1$ horizontal strip along its top side. -/
def rectStripPolyomino (a b k : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) (a : ℤ) ×ˢ Finset.Ico (0 : ℤ) (b : ℤ) ∪
    Finset.Ico (0 : ℤ) (k : ℤ) ×ˢ {(b : ℤ)}

/-- Definitional unfolding of `Combinatorics.Grid.rectStripPolyomino`. -/
lemma rectStripPolyomino_def (a b k : ℕ) :
    rectStripPolyomino a b k =
      Finset.Ico (0 : ℤ) (a : ℤ) ×ˢ Finset.Ico (0 : ℤ) (b : ℤ) ∪
        Finset.Ico (0 : ℤ) (k : ℤ) ×ˢ {(b : ℤ)} := rfl

/-- Coordinate membership characterization for `Combinatorics.Grid.rectStripPolyomino`. -/
@[simp, grind =] lemma mem_rectStripPolyomino {a b k : ℕ} {u : ℤ × ℤ} :
    u ∈ rectStripPolyomino a b k ↔
      (0 ≤ u.1 ∧ u.1 < (a : ℤ) ∧ 0 ≤ u.2 ∧ u.2 < (b : ℤ)) ∨
        (0 ≤ u.1 ∧ u.1 < (k : ℤ) ∧ u.2 = (b : ℤ)) := by
  simp only [rectStripPolyomino_def, Finset.mem_union, Finset.mem_product, Finset.mem_Ico,
    Finset.mem_singleton, and_assoc]

/-- With empty top strip ($k = 0$), `Combinatorics.Grid.rectStripPolyomino` $a\;b\;0$ is the
$a \times b$ lattice rectangle $[0, a) \times [0, b)$. -/
lemma rectStripPolyomino_zero_right (a b : ℕ) :
    rectStripPolyomino a b 0 = Finset.Ico (0 : ℤ) (a : ℤ) ×ˢ Finset.Ico (0 : ℤ) (b : ℤ) := by
  ext ⟨x, y⟩
  simp only [mem_rectStripPolyomino, Finset.mem_product, Finset.mem_Ico]
  omega

/-- A full top strip of length $a$ turns $R_{a, b, a}$ into the $a \times (b + 1)$ rectangle
$R_{a, b + 1, 0}$. -/
lemma rectStripPolyomino_full_strip (a b : ℕ) :
    rectStripPolyomino a b a = rectStripPolyomino a (b + 1) 0 := by
  ext ⟨x, y⟩
  simp only [mem_rectStripPolyomino, Nat.cast_add, Nat.cast_one]
  omega

/-- Extending the top strip of $R_{a, b, k}$ by one cell inserts $(k, b)$. -/
lemma rectStripPolyomino_succ_strip (a b k : ℕ) :
    rectStripPolyomino a b (k + 1) = insert ((k : ℤ), (b : ℤ)) (rectStripPolyomino a b k) := by
  ext ⟨x, y⟩
  simp only [mem_rectStripPolyomino, Finset.mem_insert, Prod.mk.injEq, Nat.cast_add, Nat.cast_one]
  omega

/-- The next top-strip cell $(k, b)$ does not belong to $R_{a, b, k}$. -/
lemma notMem_rectStripPolyomino_top (a b k : ℕ) :
    ((k : ℤ), (b : ℤ)) ∉ rectStripPolyomino a b k := by
  simp only [mem_rectStripPolyomino]
  omega

/-- The cardinality of `Combinatorics.Grid.rectStripPolyomino` is $ab + k$. -/
@[simp, grind =] lemma card_rectStripPolyomino (a b k : ℕ) :
    (rectStripPolyomino a b k).card = a * b + k := by
  induction k with
  | zero =>
    rw [rectStripPolyomino_zero_right, Finset.card_product, Int.card_Ico, Int.card_Ico]
    simp
  | succ k ih =>
    rw [rectStripPolyomino_succ_strip,
      Finset.card_insert_of_notMem (notMem_rectStripPolyomino_top a b k), ih]
    omega

/-- The $1 \times 1$ rectangle $R_{1, 1, 0}$ is the singleton $\{(0, 0)\}$. -/
lemma rectStripPolyomino_one_one_zero :
    rectStripPolyomino 1 1 0 = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [mem_rectStripPolyomino, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_one,
    Nat.cast_zero]
  omega

/-- Extending the $a \times 1$ horizontal bar $R_{a, 1, 0}$ by one cell inserts $(a, 0)$. -/
lemma rectStripPolyomino_succ_one_zero (a : ℕ) :
    rectStripPolyomino (a + 1) 1 0 = insert ((a : ℤ), (0 : ℤ)) (rectStripPolyomino a 1 0) := by
  ext ⟨x, y⟩
  simp only [mem_rectStripPolyomino, Finset.mem_insert, Prod.mk.injEq, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero]
  omega

/-- The cell $(a, 0)$ lies outside the $a \times 1$ horizontal bar $R_{a, 1, 0}$. -/
lemma notMem_rectStripPolyomino_right (a : ℕ) :
    ((a : ℤ), (0 : ℤ)) ∉ rectStripPolyomino a 1 0 := by
  simp only [mem_rectStripPolyomino, Nat.cast_one, Nat.cast_zero]
  omega

/-- Every nonempty $a \times 1$ horizontal bar $R_{a, 1, 0}$ ($1 \le a$) is a connected
polyomino. -/
lemma isPolyomino_rectStripPolyomino_one_zero {a : ℕ} (ha : 1 ≤ a) :
    IsPolyomino (rectStripPolyomino a 1 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  induction m with
  | zero =>
    rw [Nat.zero_add, rectStripPolyomino_one_one_zero]
    exact isPolyomino_singleton (0, 0)
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [Nat.add_right_comm m 1 1, rectStripPolyomino_succ_one_zero]
    refine (ih hm1).insert_of_adj (w := ((m : ℤ), 0)) ?_ ?_
    · simp only [mem_rectStripPolyomino, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      omega
    · simp only [gridGraphZ2_adj, Nat.cast_add, Nat.cast_one]
      omega

/-- Adjoining a top strip of length $k \le a$ to a connected $a \times b$ rectangle ($1 \le b$)
preserves `Combinatorics.Grid.IsPolyomino`. -/
lemma isPolyomino_rectStripPolyomino_of_zero {a b k : ℕ} (hb : 1 ≤ b) (hk : k ≤ a)
    (h0 : IsPolyomino (rectStripPolyomino a b 0)) :
    IsPolyomino (rectStripPolyomino a b k) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [rectStripPolyomino_succ_strip]
    refine (ih (by omega)).insert_of_adj (w := ((k : ℤ), (b : ℤ) - 1)) ?_ ?_
    · simp only [mem_rectStripPolyomino]
      omega
    · exact gridGraphZ2_adj_sub_one_snd (k : ℤ) (b : ℤ)

/-- Every nonempty $a \times b$ lattice rectangle $R_{a, b, 0}$ ($1 \le a$, $1 \le b$) is a
connected polyomino. -/
lemma isPolyomino_rectStripPolyomino_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsPolyomino (rectStripPolyomino a b 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  induction m with
  | zero =>
    exact isPolyomino_rectStripPolyomino_one_zero ha
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [Nat.add_right_comm m 1 1, ← rectStripPolyomino_full_strip]
    exact isPolyomino_rectStripPolyomino_of_zero hm1 le_rfl (ih hm1)

/-- Whenever $1 \le a$, $1 \le b$, and $k \le a$, `Combinatorics.Grid.rectStripPolyomino` is a
connected polyomino. -/
theorem isPolyomino_rectStripPolyomino {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k ≤ a) :
    IsPolyomino (rectStripPolyomino a b k) :=
  isPolyomino_rectStripPolyomino_of_zero hb hk (isPolyomino_rectStripPolyomino_zero ha hb)

/-- Exact internal-contact count of an $a \times 1$ horizontal bar ($1 \le a$):
$e(R_{a, 1, 0}) = a - 1$. -/
lemma internalEdges_rectStripPolyomino_one_zero {a : ℕ} (ha : 1 ≤ a) :
    internalEdges (rectStripPolyomino a 1 0) = a - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  induction m with
  | zero =>
    rw [Nat.zero_add, rectStripPolyomino_one_one_zero]
    have h := internalEdges_insert (P := ∅) (v := (0, 0)) (Finset.notMem_empty _)
    simpa using h
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [Nat.add_right_comm m 1 1, rectStripPolyomino_succ_one_zero,
      internalEdges_insert (notMem_rectStripPolyomino_right (m + 1)), ih hm1]
    have hfilt : (gridNeighbors (((m + 1 : ℕ) : ℤ), 0)).filter
        (· ∈ rectStripPolyomino (m + 1) 1 0) = {((m : ℤ), 0)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, mem_gridNeighbors_iff, Finset.mem_singleton,
        Prod.mk.injEq, mem_rectStripPolyomino, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      omega
    rw [hfilt, Finset.card_singleton]
    omega

/-- Adding a nonempty top strip of length $1 \le k \le a$ to an $a \times b$ rectangle ($1 \le b$)
increases `Combinatorics.Grid.internalEdges` by $2k - 1$. -/
lemma internalEdges_rectStripPolyomino_add_strip {a b k : ℕ} (hb : 1 ≤ b) (hk1 : 1 ≤ k)
    (hka : k ≤ a) :
    internalEdges (rectStripPolyomino a b k) =
      internalEdges (rectStripPolyomino a b 0) + (2 * k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  induction m with
  | zero =>
    rw [Nat.zero_add, ← zero_add 1, rectStripPolyomino_succ_strip,
      internalEdges_insert (notMem_rectStripPolyomino_top a b 0)]
    simp only [Nat.cast_zero]
    have hfilt : (gridNeighbors (0, (b : ℤ))).filter (· ∈ rectStripPolyomino a b 0) =
        {(0, (b : ℤ) - 1)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, mem_gridNeighbors_iff, Finset.mem_singleton,
        Prod.mk.injEq, mem_rectStripPolyomino, Nat.cast_zero]
      omega
    rw [hfilt, Finset.card_singleton]
    omega
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hma : m + 1 ≤ a := by omega
    rw [Nat.add_right_comm m 1 1, rectStripPolyomino_succ_strip,
      internalEdges_insert (notMem_rectStripPolyomino_top a b (m + 1)), ih hm1 hma]
    let u₁ : ℤ × ℤ := ((m : ℤ), (b : ℤ))
    let u₂ : ℤ × ℤ := (((m + 1 : ℕ) : ℤ), (b : ℤ) - 1)
    have hfilt : (gridNeighbors (((m + 1 : ℕ) : ℤ), (b : ℤ))).filter
        (· ∈ rectStripPolyomino a b (m + 1)) = {u₁, u₂} := by
      ext ⟨x, y⟩
      simp only [u₁, u₂, Finset.mem_filter, mem_gridNeighbors_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, mem_rectStripPolyomino, Nat.cast_add, Nat.cast_one]
      omega
    have hne : u₁ ≠ u₂ := by
      intro h
      have h2 := congrArg Prod.snd h
      dsimp only [u₁, u₂] at h2
      omega
    rw [hfilt, Finset.card_pair hne]
    omega

/-- Exact internal-contact count of an $a \times b$ rectangle ($k = 0$) with $1 \le a$ and
$1 \le b$: $e(R_{a, b, 0}) = 2ab - a - b$. -/
theorem internalEdges_rectStripPolyomino_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    internalEdges (rectStripPolyomino a b 0) = 2 * a * b - a - b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  induction m with
  | zero =>
    rw [Nat.zero_add, internalEdges_rectStripPolyomino_one_zero ha]
    omega
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [Nat.add_right_comm m 1 1, ← rectStripPolyomino_full_strip,
      internalEdges_rectStripPolyomino_add_strip hm1 ha le_rfl, ih hm1]
    have hab : a + (m + 1) ≤ 2 * a * (m + 1) := by nlinarith
    have hab' : a + (m + 1 + 1) ≤ 2 * a * (m + 1 + 1) := by nlinarith
    have hmul : 2 * a * (m + 1 + 1) = 2 * a * (m + 1) + 2 * a := by ring
    omega

/-- Exact internal-contact count of a rectangle-plus-strip polyomino $R_{a, b, k}$ with
$1 \le b$ and $1 \le k \le a$: $e(R_{a, b, k}) = 2ab - a - b + 2k - 1$. -/
theorem internalEdges_rectStripPolyomino_pos {a b k : ℕ} (hb : 1 ≤ b) (hk1 : 1 ≤ k)
    (hka : k ≤ a) :
    internalEdges (rectStripPolyomino a b k) = 2 * a * b - a - b + 2 * k - 1 := by
  have ha : 1 ≤ a := hk1.trans hka
  rw [internalEdges_rectStripPolyomino_add_strip hb hk1 hka,
    internalEdges_rectStripPolyomino_zero ha hb]
  have hab : a + b ≤ 2 * a * b := by nlinarith
  omega

/-- The canonical Alonso–Cerf *basic $n$-omino* in $\mathbb{Z} \times \mathbb{Z}$, constructed as
the $(\ell + \epsilon) \times \ell$ quasi-square together with a $k \times 1$ top strip where
$n = \ell(\ell + \epsilon) + k$. -/
def basicPolyomino (n : ℕ) : Finset (ℤ × ℤ) :=
  rectStripPolyomino (decompSide n + decompEps n) (decompSide n) (decompRem n)

/-- Definitional unfolding of `Combinatorics.Grid.basicPolyomino`. -/
lemma basicPolyomino_def (n : ℕ) :
    basicPolyomino n =
      rectStripPolyomino (decompSide n + decompEps n) (decompSide n) (decompRem n) := rfl

/-- Every canonical basic configuration `Combinatorics.Grid.basicPolyomino` has cardinality $n$. -/
@[simp, grind =] lemma card_basicPolyomino (n : ℕ) : (basicPolyomino n).card = n := by
  rw [basicPolyomino_def, card_rectStripPolyomino, mul_comm, decomp_eq]

/-- For every $n \ge 1$, `Combinatorics.Grid.basicPolyomino` is a connected polyomino. -/
theorem isPolyomino_basicPolyomino {n : ℕ} (hn : 1 ≤ n) : IsPolyomino (basicPolyomino n) := by
  have hl : 1 ≤ decompSide n := decompSide_pos hn
  have hlt := decompRem_lt n
  exact isPolyomino_rectStripPolyomino (by omega) hl (by omega)

/-- For every $n \ge 1$, `Combinatorics.Grid.basicPolyomino` is an $n$-omino. -/
theorem isNOmino_basicPolyomino {n : ℕ} (hn : 1 ≤ n) : IsNOmino n (basicPolyomino n) :=
  ⟨isPolyomino_basicPolyomino hn, card_basicPolyomino n⟩

private lemma lt_two_mul_sqrt_of_sq_lt {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (h : a ^ 2 < 4 * (n : ℝ)) :
    a < (2 : ℝ) * Real.sqrt n := by
  have hsq : ((2 : ℝ) * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hs : 0 ≤ (2 : ℝ) * Real.sqrt n := by positivity
  nlinarith

private lemma two_mul_sub_rectStrip_lt_two_mul_sqrt_add_one {n l ε k : ℕ} (hl : 1 ≤ l)
    (hε : ε = 0 ∨ ε = 1) (hklt : k < l + ε) (hdecomp : l * (l + ε) + k = n) :
    (2 : ℝ) * n - (internalEdges (rectStripPolyomino (l + ε) l k) : ℝ) <
      (2 : ℝ) * Real.sqrt n + 1 := by
  rcases hε with rfl | rfl
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hn_eq : n = l * l := by linarith
      have hm : internalEdges (rectStripPolyomino (l + 0) l 0) = 2 * l * l - 2 * l := by
        rw [add_zero, internalEdges_rectStripPolyomino_zero hl hl]
        omega
      have hsub : 2 * l ≤ 2 * l * l := by nlinarith
      have hsqrt : Real.sqrt n = (l : ℝ) := by
        rw [hn_eq, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg l)]
      rw [hm, hsqrt, hn_eq, Nat.cast_sub hsub]
      push_cast
      linarith
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hkl : k ≤ l := by omega
      have hn_eq : n = l * l + k := by linarith
      have hm : internalEdges (rectStripPolyomino (l + 0) l k) = 2 * n - (2 * l + 1) := by
        rw [add_zero, internalEdges_rectStripPolyomino_pos hl hk1 hkl]
        have hll : l + l ≤ 2 * l * l := by nlinarith
        have hmul : 2 * l * l + 2 * k = 2 * n := by rw [hn_eq]; ring
        omega
      have hsub : 2 * l + 1 ≤ 2 * n := by nlinarith
      have hlt_r : (2 : ℝ) * l < (2 : ℝ) * Real.sqrt n := by
        have hn_gt_n : l * l < n := by omega
        have hn_gt : (l : ℝ) * l < (n : ℝ) := by exact_mod_cast hn_gt_n
        exact lt_two_mul_sqrt_of_sq_lt (by positivity) (by nlinarith)
      rw [hm, Nat.cast_sub hsub]
      push_cast
      linarith
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hn_eq : n = l * (l + 1) := by linarith
      have hm : internalEdges (rectStripPolyomino (l + 1) l 0) = 2 * n - (2 * l + 1) := by
        rw [internalEdges_rectStripPolyomino_zero (by omega) hl]
        have hll : (l + 1) + l ≤ 2 * (l + 1) * l := by nlinarith
        have hmul : 2 * (l + 1) * l = 2 * n := by rw [hn_eq]; ring
        omega
      have hsub : 2 * l + 1 ≤ 2 * n := by nlinarith
      have hlt_r : (2 : ℝ) * l < (2 : ℝ) * Real.sqrt n := by
        have hn_gt_n : l * l < n := by nlinarith
        have hn_gt : (l : ℝ) * l < (n : ℝ) := by exact_mod_cast hn_gt_n
        exact lt_two_mul_sqrt_of_sq_lt (by positivity) (by nlinarith)
      rw [hm, Nat.cast_sub hsub]
      push_cast
      linarith
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hkl : k ≤ l + 1 := by omega
      have hm : internalEdges (rectStripPolyomino (l + 1) l k) = 2 * n - (2 * l + 2) := by
        rw [internalEdges_rectStripPolyomino_pos hl hk1 hkl]
        have hll : (l + 1) + l ≤ 2 * (l + 1) * l := by nlinarith
        have hmul : 2 * (l + 1) * l + 2 * k = 2 * n := by
          rw [← hdecomp]; ring
        omega
      have hsub : 2 * l + 2 ≤ 2 * n := by nlinarith
      have hlt_r : (2 : ℝ) * l + 1 < (2 : ℝ) * Real.sqrt n := by
        have hn_ge_n : l * (l + 1) + 1 ≤ n := by omega
        have hn_ge : (l : ℝ) * (l + 1) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge_n
        exact lt_two_mul_sqrt_of_sq_lt (by positivity) (by nlinarith)
      rw [hm, Nat.cast_sub hsub]
      push_cast
      linarith

/-- Every canonical basic $n$-omino attains $\lfloor 2n - 2\sqrt{n}\rfloor_+$ internal contacts. -/
theorem internalEdges_basicPolyomino (n : ℕ) :
    internalEdges (basicPolyomino n) = ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hb0 : basicPolyomino 0 = ∅ := Finset.card_eq_zero.mp (card_basicPolyomino 0)
    rw [hb0, internalEdges_empty]
    simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hle : internalEdges (basicPolyomino n) ≤ ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ := by
      simpa [card_basicPolyomino] using internalEdges_le_floor (basicPolyomino n)
    suffices hlt : ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ < internalEdges (basicPolyomino n) + 1 by
      omega
    rw [Nat.floor_lt (two_mul_sub_two_mul_sqrt_nonneg n), Nat.cast_add, Nat.cast_one]
    have hgt := two_mul_sub_rectStrip_lt_two_mul_sqrt_add_one (decompSide_pos hn)
      (decompEps_eq_zero_or_one n) (decompRem_lt n) (decomp_eq n)
    rw [← basicPolyomino_def] at hgt
    linarith

/-- Every canonical basic $n$-omino attains the minimum perimeter $2\lceil 2\sqrt{n}\rceil_+$. -/
theorem polyominoPerimeter_basicPolyomino (n : ℕ) :
    polyominoPerimeter (basicPolyomino n) = 2 * ⌈(2 : ℝ) * Real.sqrt n⌉₊ := by
  have hhand := two_mul_internalEdges_add_polyominoPerimeter (basicPolyomino n)
  have hfl := floor_two_mul_sub_two_mul_sqrt_add_ceil n
  rw [internalEdges_basicPolyomino, card_basicPolyomino] at hhand
  omega

end BasicPolyomino

section HararyHarborth

/-- **Harary–Harborth / Alonso–Cerf Theorem (Polyominoes)**: for every $n \ge 1$, the maximum
number of internal shared sides over all $n$-ominoes in $\mathbb{Z} \times \mathbb{Z}$ is
$\lfloor 2n - 2\sqrt{n}\rfloor_+$, attained by `Combinatorics.Grid.basicPolyomino`. -/
theorem isGreatest_internalEdges_isNOmino {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (internalEdges '' {P : Finset (ℤ × ℤ) | IsNOmino n P})
      ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ := by
  refine ⟨⟨basicPolyomino n, isNOmino_basicPolyomino hn, internalEdges_basicPolyomino n⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [← hP.card_eq]
  exact internalEdges_le_floor P

/-- Over all $n$-cell configurations $P \subseteq \mathbb{Z} \times \mathbb{Z}$ (connected or
not), the maximum of `Combinatorics.Grid.internalEdges` is $\lfloor 2n - 2\sqrt{n}\rfloor_+$. -/
theorem isGreatest_internalEdges_card_eq (n : ℕ) :
    IsGreatest (internalEdges '' {P : Finset (ℤ × ℤ) | P.card = n})
      ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ := by
  refine ⟨⟨basicPolyomino n, card_basicPolyomino n, internalEdges_basicPolyomino n⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [← hP]
  exact internalEdges_le_floor P

/-- Supremum form of the Harary–Harborth theorem over $n$-ominoes for $n \ge 1$. -/
theorem sSup_internalEdges_isNOmino {n : ℕ} (hn : 1 ≤ n) :
    sSup (internalEdges '' {P : Finset (ℤ × ℤ) | IsNOmino n P}) =
      ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ :=
  (isGreatest_internalEdges_isNOmino hn).csSup_eq

/-- Supremum form of the Harary–Harborth theorem over all $n$-cell subsets of $\mathbb{Z}^2$. -/
theorem sSup_internalEdges_card_eq (n : ℕ) :
    sSup (internalEdges '' {P : Finset (ℤ × ℤ) | P.card = n}) =
      ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ :=
  (isGreatest_internalEdges_card_eq n).csSup_eq

/-- **Harary–Harborth Minimum-Perimeter Theorem**: for every $n \ge 1$, the minimum perimeter
over all $n$-ominoes in $\mathbb{Z} \times \mathbb{Z}$ is $2\lceil 2\sqrt{n}\rceil_+$, attained
by `Combinatorics.Grid.basicPolyomino`. -/
theorem isLeast_polyominoPerimeter_isNOmino {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (polyominoPerimeter '' {P : Finset (ℤ × ℤ) | IsNOmino n P})
      (2 * ⌈(2 : ℝ) * Real.sqrt n⌉₊) := by
  refine ⟨⟨basicPolyomino n, isNOmino_basicPolyomino hn, polyominoPerimeter_basicPolyomino n⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [← hP.card_eq]
  exact two_mul_ceil_two_mul_sqrt_le_polyominoPerimeter P

/-- Infimum form of the Harary–Harborth minimum-perimeter theorem over $n$-ominoes for $n \ge 1$. -/
theorem sInf_polyominoPerimeter_isNOmino {n : ℕ} (hn : 1 ≤ n) :
    sInf (polyominoPerimeter '' {P : Finset (ℤ × ℤ) | IsNOmino n P}) =
      2 * ⌈(2 : ℝ) * Real.sqrt n⌉₊ :=
  (isLeast_polyominoPerimeter_isNOmino hn).csInf_eq

/-- An $n$-omino attains the maximum internal contact count $\lfloor 2n - 2\sqrt{n}\rfloor_+$ if
and only if it has minimum perimeter among all $n$-ominoes. -/
theorem internalEdges_eq_floor_iff_min_perimeter {n : ℕ} {P : Finset (ℤ × ℤ)}
    (hP : IsNOmino n P) :
    internalEdges P = ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊ ↔
      ∀ Q : Finset (ℤ × ℤ), IsNOmino n Q → polyominoPerimeter P ≤ polyominoPerimeter Q := by
  have hn : 1 ≤ n := hP.pos
  have hhandP := two_mul_internalEdges_add_polyominoPerimeter P
  have hfl := floor_two_mul_sub_two_mul_sqrt_add_ceil n
  rw [hP.card_eq] at hhandP
  constructor
  · intro he Q hQ
    have hlowQ := two_mul_ceil_two_mul_sqrt_le_polyominoPerimeter Q
    rw [hQ.card_eq] at hlowQ
    omega
  · intro hmin
    have hleB := hmin (basicPolyomino n) (isNOmino_basicPolyomino hn)
    rw [polyominoPerimeter_basicPolyomino] at hleB
    have hlowP := two_mul_ceil_two_mul_sqrt_le_polyominoPerimeter P
    rw [hP.card_eq] at hlowP
    omega

/-- Equivalence of maximum internal contacts and minimum perimeter for an $n$-omino $P$:
(1) $e(P) = \lfloor 2n - 2\sqrt{n}\rfloor_+$;
(2) $P$ maximizes `Combinatorics.Grid.internalEdges` among $n$-ominoes;
(3) $\mathrm{perim}(P) = 2\lceil 2\sqrt{n}\rceil_+$;
(4) $P$ minimizes `Combinatorics.Grid.polyominoPerimeter` among $n$-ominoes. -/
theorem harary_harborth_tfae {n : ℕ} {P : Finset (ℤ × ℤ)} (hP : IsNOmino n P) :
    [internalEdges P = ⌊(2 : ℝ) * n - 2 * Real.sqrt n⌋₊,
      ∀ Q : Finset (ℤ × ℤ), IsNOmino n Q → internalEdges Q ≤ internalEdges P,
      polyominoPerimeter P = 2 * ⌈(2 : ℝ) * Real.sqrt n⌉₊,
      ∀ Q : Finset (ℤ × ℤ), IsNOmino n Q → polyominoPerimeter P ≤ polyominoPerimeter Q].TFAE := by
  have hn : 1 ≤ n := hP.pos
  have hhandP := two_mul_internalEdges_add_polyominoPerimeter P
  have hfl := floor_two_mul_sub_two_mul_sqrt_add_ceil n
  rw [hP.card_eq] at hhandP
  tfae_have 1 → 2 := by
    intro he Q hQ
    have hup := internalEdges_le_floor Q
    rw [hQ.card_eq, ← he] at hup
    exact hup
  tfae_have 2 → 3 := by
    intro hmax
    have hge := hmax (basicPolyomino n) (isNOmino_basicPolyomino hn)
    rw [internalEdges_basicPolyomino] at hge
    have hup := internalEdges_le_floor P
    rw [hP.card_eq] at hup
    omega
  tfae_have 3 → 4 := by
    intro hper Q hQ
    have hlowQ := two_mul_ceil_two_mul_sqrt_le_polyominoPerimeter Q
    rw [hQ.card_eq, ← hper] at hlowQ
    exact hlowQ
  tfae_have 4 → 1 := (internalEdges_eq_floor_iff_min_perimeter hP).mpr
  tfae_finish

end HararyHarborth

end Combinatorics.Grid
