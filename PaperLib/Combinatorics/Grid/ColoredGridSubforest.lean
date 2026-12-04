module

public import PaperLib.Combinatorics.GaleRyser.Basic
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Ring

/-!
# Colored Grid Subforests and Tridiagonal Row-Column Sums

This module develops tridiagonal matrix entry sets, Gale--Ryser row-column sum pair sets and
counts, edge-colored spanning subgraphs and subforests of the `2 × n` rectangular grid graph
`Combinatorics.Grid.rectGridGraph 2 n`, and the Tridiagonal Colored Grid Subforest Conjecture
(Shteiner and Shteyner, 2025), together with band-shift invariance, shift reduction to `q = 0`,
and concrete base-case evaluations proved unconditionally under standard Lean axioms:

1. **Tridiagonal entry sets and row-column sum counts (`namespace Matrix`)**:
   `Matrix.tridiagonalEntrySet`, `Matrix.tridiagonalBandEntrySet`, coincidence when `0 ∈ X`
   (`Matrix.tridiagonalBandEntrySet_eq_tridiagonalEntrySet_of_zero_mem`), the realized
   `(rowSum, colSum)` set `Matrix.rowColSumSet` and its cardinality `Matrix.rowColSumCount`,
   invariance of `Matrix.rowColSumCount` under shifting tridiagonal-band entries by `q : ℝ`
   (`Matrix.rowColSumCount_tridiagonalBandEntrySet_shift`), and exact `1 × 1` evaluations
   (`Matrix.rowColSumCount_tridiagonalEntrySet_one` and
   `Matrix.rowColSumCount_tridiagonalEntrySet_one_zero_one`).
2. **Colored `2 × n` grid subforests and the tridiagonal conjecture**
   (`namespace Combinatorics.Grid`):
   `Combinatorics.Grid.ColoredGridGraph`, `Combinatorics.Grid.coloredGridUnderlying`,
   `Combinatorics.Grid.coloredGridSubforestSet`, `Combinatorics.Grid.coloredGridSubforestCount`,
   exact base-case counts `Combinatorics.Grid.coloredGridSubforestCount_zero` (`k = 0`) and
   `Combinatorics.Grid.coloredGridSubforestCount_one` (`n = 1`), the open conjecture
   `Combinatorics.Grid.TridiagonalColoredGridConjecture`, its `q = 0` reduction
   `Combinatorics.Grid.tridiagonalColoredGridConjecture_iff_zero`, and its unconditional `n = 1`
   specialization `Combinatorics.Grid.coloredGridSubforestCount_one_eq_rowColSumCount`.

## Main declarations

- **Tridiagonal row-column sums**: `Matrix.tridiagonalEntrySet`,
  `Matrix.tridiagonalBandEntrySet`,
  `Matrix.tridiagonalBandEntrySet_eq_tridiagonalEntrySet_of_zero_mem`, `Matrix.rowColSumSet`,
  `Matrix.rowColSumCount`, `Matrix.rowColSumCount_tridiagonalBandEntrySet_shift`,
  `Matrix.rowColSumCount_tridiagonalEntrySet_one`,
  `Matrix.rowColSumCount_tridiagonalEntrySet_one_zero_one`.
- **Colored grid subforests**: `Combinatorics.Grid.ColoredGridGraph`,
  `Combinatorics.Grid.coloredGridUnderlying`, `Combinatorics.Grid.coloredGridSubforestSet`,
  `Combinatorics.Grid.coloredGridSubforestCount`,
  `Combinatorics.Grid.coloredGridSubforestCount_zero`,
  `Combinatorics.Grid.coloredGridSubforestCount_one`,
  `Combinatorics.Grid.TridiagonalColoredGridConjecture`,
  `Combinatorics.Grid.tridiagonalColoredGridConjecture_iff`,
  `Combinatorics.Grid.tridiagonalColoredGridConjecture_iff_zero`,
  `Combinatorics.Grid.coloredGridSubforestCount_one_eq_rowColSumCount`.
-/

@[expose] public section

namespace Matrix

section TridiagonalRowColSums

variable {m n : ℕ} {α : Type*}

/-- The set of square `n × n` tridiagonal matrices whose entries all belong to `X : Set α`. -/
def tridiagonalEntrySet (n : ℕ) [Zero α] (X : Set α) : Set (Matrix (Fin n) (Fin n) α) :=
  {A | A.IsTridiagonal ∧ ∀ i j, A i j ∈ X}

/-- Definitional expansion of `Matrix.tridiagonalEntrySet`. -/
theorem tridiagonalEntrySet_def (n : ℕ) [Zero α] (X : Set α) :
    tridiagonalEntrySet n X = {A | A.IsTridiagonal ∧ ∀ i j, A i j ∈ X} := rfl

/-- Membership characterization for `Matrix.tridiagonalEntrySet`. -/
@[simp, grind =]
theorem mem_tridiagonalEntrySet {n : ℕ} [Zero α] {X : Set α} {A : Matrix (Fin n) (Fin n) α} :
    A ∈ tridiagonalEntrySet n X ↔ A.IsTridiagonal ∧ ∀ i j, A i j ∈ X := Iff.rfl

/-- The set of square `n × n` tridiagonal matrices whose entries on the tridiagonal band
`|(i : ℤ) - j| ≤ 1` belong to `X : Set α` (with off-band entries `0`). -/
def tridiagonalBandEntrySet (n : ℕ) [Zero α] (X : Set α) : Set (Matrix (Fin n) (Fin n) α) :=
  {A | A.IsTridiagonal ∧
    ∀ i j : Fin n, ((i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1) → A i j ∈ X}

/-- Definitional expansion of `Matrix.tridiagonalBandEntrySet`. -/
theorem tridiagonalBandEntrySet_def (n : ℕ) [Zero α] (X : Set α) :
    tridiagonalBandEntrySet n X =
      {A | A.IsTridiagonal ∧
        ∀ i j : Fin n, ((i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1) → A i j ∈ X} :=
  rfl

/-- Membership characterization for `Matrix.tridiagonalBandEntrySet`. -/
@[simp, grind =]
theorem mem_tridiagonalBandEntrySet {n : ℕ} [Zero α] {X : Set α}
    {A : Matrix (Fin n) (Fin n) α} :
    A ∈ tridiagonalBandEntrySet n X ↔
      A.IsTridiagonal ∧
        ∀ i j : Fin n, ((i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1) → A i j ∈ X :=
  Iff.rfl

/-- When `0 ∈ X`, `Matrix.tridiagonalBandEntrySet n X` coincides with
`Matrix.tridiagonalEntrySet n X`. -/
theorem tridiagonalBandEntrySet_eq_tridiagonalEntrySet_of_zero_mem {n : ℕ} [Zero α] {X : Set α}
    (h0 : (0 : α) ∈ X) :
    tridiagonalBandEntrySet n X = tridiagonalEntrySet n X := by
  ext A
  simp only [mem_tridiagonalBandEntrySet, mem_tridiagonalEntrySet, and_congr_right_iff]
  intro htri
  rw [Matrix.isTridiagonal_iff] at htri
  constructor
  · intro hband i j
    by_cases hij : (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1
    · exact hband i j hij
    · rw [htri i j (by omega)]
      exact h0
  · intro hall i j _
    exact hall i j

/-- The Gale--Ryser set `GR(S)` of realized `(rowSum, colSum)` pairs for a set `S` of matrices. -/
def rowColSumSet [AddCommMonoid α] (S : Set (Matrix (Fin m) (Fin n) α)) :
    Set ((Fin m → α) × (Fin n → α)) :=
  {p | ∃ A ∈ S, A.rowSum = p.1 ∧ A.colSum = p.2}

/-- Definitional expansion of `Matrix.rowColSumSet`. -/
theorem rowColSumSet_def [AddCommMonoid α] (S : Set (Matrix (Fin m) (Fin n) α)) :
    rowColSumSet S = {p | ∃ A ∈ S, A.rowSum = p.1 ∧ A.colSum = p.2} := rfl

/-- Membership characterization for `Matrix.rowColSumSet`. -/
@[simp, grind =]
theorem mem_rowColSumSet [AddCommMonoid α] {S : Set (Matrix (Fin m) (Fin n) α)}
    {p : (Fin m → α) × (Fin n → α)} :
    p ∈ rowColSumSet S ↔ ∃ A ∈ S, A.rowSum = p.1 ∧ A.colSum = p.2 := Iff.rfl

/-- The number of distinct `(rowSum, colSum)` pairs realized by matrices in `S`. -/
noncomputable def rowColSumCount [AddCommMonoid α] (S : Set (Matrix (Fin m) (Fin n) α)) : ℕ :=
  (rowColSumSet S).ncard

/-- Definitional expansion of `Matrix.rowColSumCount`. -/
theorem rowColSumCount_def [AddCommMonoid α] (S : Set (Matrix (Fin m) (Fin n) α)) :
    rowColSumCount S = (rowColSumSet S).ncard := rfl

private def bandIndicator (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1 then 1 else 0

private lemma isTridiagonal_bandIndicator (n : ℕ) : (bandIndicator n).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  simp only [bandIndicator, Matrix.of_apply, ite_eq_right_iff]
  omega

private lemma isTridiagonal_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTridiagonal) (c : ℝ) : (c • A).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff] at hA ⊢
  intro i j hij
  rw [Matrix.smul_apply, hA i j hij, smul_zero]

private lemma isTridiagonal_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTridiagonal) (hB : B.IsTridiagonal) : (A - B).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff] at hA hB ⊢
  intro i j hij
  rw [Matrix.sub_apply, hA i j hij, hB i j hij, sub_zero]

/-- Shifting the tridiagonal band entries by a real constant `q` preserves `Matrix.rowColSumCount`
on `Matrix.tridiagonalBandEntrySet`. -/
theorem rowColSumCount_tridiagonalBandEntrySet_shift (n k : ℕ) (q : ℝ) :
    rowColSumCount
        (tridiagonalBandEntrySet n {x : ℝ | ∃ i : Fin (k + 1), x = q + (i : ℝ)}) =
      rowColSumCount
        (tridiagonalBandEntrySet n {x : ℝ | ∃ i : Fin (k + 1), x = (i : ℝ)}) := by
  rw [rowColSumCount_def, rowColSumCount_def]
  let J := bandIndicator n
  let shift : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun p ↦ (p.1 + q • J.rowSum, p.2 + q • J.colSum)
  have himg : shift '' rowColSumSet
      (tridiagonalBandEntrySet n {x : ℝ | ∃ i : Fin (k + 1), x = (i : ℝ)}) =
      rowColSumSet
        (tridiagonalBandEntrySet n {x : ℝ | ∃ i : Fin (k + 1), x = q + (i : ℝ)}) := by
    ext ⟨r, c⟩
    simp only [Set.mem_image, mem_rowColSumSet, Prod.mk.injEq, shift]
    constructor
    · rintro ⟨⟨r₀, c₀⟩, ⟨B, ⟨hBtri, hBmem⟩, rfl, rfl⟩, rfl, rfl⟩
      refine ⟨B + q • J,
        ⟨hBtri.add (isTridiagonal_smul (isTridiagonal_bandIndicator n) q), fun i j hij ↦ ?_⟩,
        ?_, ?_⟩
      · obtain ⟨idx, hidx⟩ := hBmem i j hij
        refine ⟨idx, ?_⟩
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J, bandIndicator,
          Matrix.of_apply, hij, and_self, ↓reduceIte, mul_one, hidx]
        ring
      · ext i
        simp [Matrix.rowSum_apply, Finset.sum_add_distrib, Finset.mul_sum]
      · ext j
        simp [Matrix.colSum_apply, Finset.sum_add_distrib, Finset.mul_sum]
    · rintro ⟨A, ⟨hAtri, hAmem⟩, rfl, rfl⟩
      refine ⟨((A - q • J).rowSum, (A - q • J).colSum),
        ⟨A - q • J,
          ⟨isTridiagonal_sub hAtri (isTridiagonal_smul (isTridiagonal_bandIndicator n) q),
            fun i j hij ↦ ?_⟩,
          rfl, rfl⟩, ?_, ?_⟩
      · obtain ⟨idx, hidx⟩ := hAmem i j hij
        refine ⟨idx, ?_⟩
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J, bandIndicator,
          Matrix.of_apply, hij, and_self, ↓reduceIte, mul_one, hidx]
        ring
      · ext i
        simp [Matrix.rowSum_apply, Finset.sum_sub_distrib, Finset.mul_sum]
      · ext j
        simp [Matrix.colSum_apply, Finset.sum_sub_distrib, Finset.mul_sum]
  have hinj : Function.Injective shift := by
    intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    simp only [shift, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- For `1 × 1` matrices over an additive commutative monoid, `Matrix.rowColSumCount` on
`Matrix.tridiagonalEntrySet 1 X` equals `X.ncard`. -/
theorem rowColSumCount_tridiagonalEntrySet_one [AddCommMonoid α] (X : Set α) :
    rowColSumCount (tridiagonalEntrySet 1 X) = X.ncard := by
  let φ : α → (Fin 1 → α) × (Fin 1 → α) := fun x ↦ (fun _ ↦ x, fun _ ↦ x)
  have hφ : Function.Injective φ := fun x y h ↦ congr_fun (congr_arg Prod.fst h) 0
  have himg : φ '' X = rowColSumSet (tridiagonalEntrySet 1 X) := by
    ext ⟨r, c⟩
    simp only [Set.mem_image, mem_rowColSumSet, mem_tridiagonalEntrySet, Prod.mk.injEq, φ]
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩
      refine ⟨Matrix.of fun _ _ ↦ x, ⟨?_, fun _ _ ↦ hx⟩, ?_, ?_⟩
      · rw [Matrix.isTridiagonal_iff]
        intro i j hij
        omega
      · ext i
        simp [Matrix.rowSum_apply]
      · ext j
        simp [Matrix.colSum_apply]
    · rintro ⟨A, ⟨_, hAX⟩, rfl, rfl⟩
      refine ⟨A 0 0, hAX 0 0, ?_, ?_⟩
      · ext i
        rw [Subsingleton.elim i 0, Matrix.rowSum_apply, Fin.sum_univ_one]
      · ext j
        rw [Subsingleton.elim j 0, Matrix.colSum_apply, Fin.sum_univ_one]
  rw [rowColSumCount_def, ← himg, Set.ncard_image_of_injective X hφ]

/-- Concrete evaluation: `1 × 1` real `{0, 1}`-tridiagonal matrices realize exactly `2` distinct
`(rowSum, colSum)` pairs. -/
theorem rowColSumCount_tridiagonalEntrySet_one_zero_one :
    rowColSumCount (tridiagonalEntrySet 1 ({0, 1} : Set ℝ)) = 2 := by
  rw [rowColSumCount_tridiagonalEntrySet_one, Set.ncard_pair zero_ne_one]

end TridiagonalRowColSums

end Matrix

namespace Combinatorics.Grid

section ColoredGridSubforests

/-- A `k`-colored graph on the complete `2 × n` grid graph `rectGridGraph 2 n`, assigning
either `none` (absent edge) or `some c` (`c : Fin k`, present edge of color `c`) to each edge. -/
def ColoredGridGraph (n k : ℕ) : Type :=
  (rectGridGraph 2 n).edgeSet → Option (Fin k)

/-- The underlying uncolored spanning subgraph of `rectGridGraph 2 n` obtained by retaining all
colored edges of `g : ColoredGridGraph n k`. -/
def coloredGridUnderlying {n k : ℕ} (g : ColoredGridGraph n k) : SimpleGraph (Fin 2 × Fin n) where
  Adj u v := ∃ h : (rectGridGraph 2 n).Adj u v, (g ⟨s(u, v), h⟩).isSome
  symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, by simpa [Sym2.eq_swap] using hs⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ (rectGridGraph 2 n).loopless.irrefl _ h⟩

/-- Definitional expansion of `Combinatorics.Grid.coloredGridUnderlying`. -/
theorem coloredGridUnderlying_def {n k : ℕ} (g : ColoredGridGraph n k) :
    coloredGridUnderlying g =
      { Adj := fun u v ↦ ∃ h : (rectGridGraph 2 n).Adj u v, (g ⟨s(u, v), h⟩).isSome
        symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, by simpa [Sym2.eq_swap] using hs⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ (rectGridGraph 2 n).loopless.irrefl _ h⟩ } := rfl

/-- Adjacency characterization for `Combinatorics.Grid.coloredGridUnderlying`. -/
@[simp, grind =]
theorem coloredGridUnderlying_adj {n k : ℕ} (g : ColoredGridGraph n k) (u v : Fin 2 × Fin n) :
    (coloredGridUnderlying g).Adj u v ↔
      ∃ h : (rectGridGraph 2 n).Adj u v, (g ⟨s(u, v), h⟩).isSome := Iff.rfl

/-- The set of `k`-colored spanning subforests of `rectGridGraph 2 n`. -/
def coloredGridSubforestSet (n k : ℕ) : Set (ColoredGridGraph n k) :=
  {g : ColoredGridGraph n k | (coloredGridUnderlying g).IsAcyclic}

/-- Definitional expansion of `Combinatorics.Grid.coloredGridSubforestSet`. -/
theorem coloredGridSubforestSet_def (n k : ℕ) :
    coloredGridSubforestSet n k =
      {g : ColoredGridGraph n k | (coloredGridUnderlying g).IsAcyclic} := rfl

/-- Membership characterization for `Combinatorics.Grid.coloredGridSubforestSet`. -/
@[simp, grind =]
theorem mem_coloredGridSubforestSet {n k : ℕ} {g : ColoredGridGraph n k} :
    g ∈ coloredGridSubforestSet n k ↔ (coloredGridUnderlying g).IsAcyclic := Iff.rfl

/-- The number of `k`-colored spanning subforests of `rectGridGraph 2 n`. -/
noncomputable def coloredGridSubforestCount (n k : ℕ) : ℕ :=
  (coloredGridSubforestSet n k).ncard

/-- Definitional expansion of `Combinatorics.Grid.coloredGridSubforestCount`. -/
theorem coloredGridSubforestCount_def (n k : ℕ) :
    coloredGridSubforestCount n k = (coloredGridSubforestSet n k).ncard := rfl

private lemma isAcyclic_of_card_le_two {V : Type*} [Fintype V] (hV : Fintype.card V ≤ 2)
    (H : SimpleGraph V) : H.IsAcyclic := by
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hcard : p.support.tail.length ≤ Fintype.card V := hnodup.length_le_card
  have htail : p.support.tail.length = p.length := by
    rw [List.length_tail, p.length_support]
    omega
  omega

private lemma adj_rectGridGraph_two_one_zero_one :
    (rectGridGraph 2 1).Adj ((0 : Fin 2), (0 : Fin 1)) ((1 : Fin 2), (0 : Fin 1)) :=
  rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)

private lemma edgeSet_rectGridGraph_two_one_unique (e : (rectGridGraph 2 1).edgeSet) :
    e = ⟨s(((0 : Fin 2), (0 : Fin 1)), ((1 : Fin 2), (0 : Fin 1))),
      adj_rectGridGraph_two_one_zero_one⟩ := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    apply Subtype.ext
    rcases u with ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
    rcases v with ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩
    obtain rfl : u2 = 0 := by omega
    obtain rfl : v2 = 0 := by omega
    have hadj := rectGridGraph_adj_iff.mp he
    dsimp at hadj
    rcases hadj with ⟨_, hcol⟩ | ⟨_, hrow⟩
    · exfalso
      omega
    · rcases hrow with h | h
      · obtain rfl : u1 = 0 := by omega
        obtain rfl : v1 = 1 := by omega
        rfl
      · obtain rfl : u1 = 1 := by omega
        obtain rfl : v1 = 0 := by omega
        exact Sym2.eq_swap

/-- With `0` available edge colors, the empty coloring is the unique `0`-colored grid graph on
`rectGridGraph 2 n`, and its underlying graph is edgeless and hence acyclic, giving
`coloredGridSubforestCount n 0 = 1`. -/
theorem coloredGridSubforestCount_zero (n : ℕ) :
    coloredGridSubforestCount n 0 = 1 := by
  let g₀ : ColoredGridGraph n 0 := fun _ ↦ none
  have hbot : coloredGridUnderlying g₀ = ⊥ := by
    ext u v
    rw [coloredGridUnderlying_adj]
    simp [g₀]
  have hset : coloredGridSubforestSet n 0 = {g₀} := by
    ext g
    have hg : g = g₀ := by
      funext e
      cases h : g e with
      | none => rfl
      | some c => exact Fin.elim0 c
    subst hg
    simp [hbot, SimpleGraph.isAcyclic_bot]
  rw [coloredGridSubforestCount_def, hset, Set.ncard_singleton]

/-- On the `2 × 1` grid `rectGridGraph 2 1`, which has a single edge between `(0, 0)` and
`(1, 0)`, every `k`-colored subgraph is acyclic and there are `k + 1` choices (`none` or
`some c` for `c : Fin k`) on that unique edge, giving `coloredGridSubforestCount 1 k = k + 1`. -/
theorem coloredGridSubforestCount_one (k : ℕ) :
    coloredGridSubforestCount 1 k = k + 1 := by
  have huniv : coloredGridSubforestSet 1 k = Set.univ := by
    ext g
    simp only [mem_coloredGridSubforestSet, Set.mem_univ, iff_true]
    exact isAcyclic_of_card_le_two (by decide) (coloredGridUnderlying g)
  let e₀ : (rectGridGraph 2 1).edgeSet :=
    ⟨s(((0 : Fin 2), (0 : Fin 1)), ((1 : Fin 2), (0 : Fin 1))),
      adj_rectGridGraph_two_one_zero_one⟩
  let equivOpt : ColoredGridGraph 1 k ≃ Option (Fin k) :=
    { toFun := fun g ↦ g e₀
      invFun := fun o _ ↦ o
      left_inv := fun g ↦ by
        funext e
        rw [edgeSet_rectGridGraph_two_one_unique e]
      right_inv := fun _ ↦ rfl }
  have : Finite (ColoredGridGraph 1 k) := Finite.of_equiv (Option (Fin k)) equivOpt.symm
  rw [coloredGridSubforestCount_def, huniv, Set.ncard_univ, Nat.card_congr equivOpt,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- **Tridiagonal Colored Grid Subforest Conjecture** (Shteiner and Shteyner, 2025):
for all `n ≥ 1`, `k ≥ 1`, and `q : ℝ`, the number of `k`-colored spanning subforests of the
complete `2 × n` grid graph equals the number of distinct `(rowSum, colSum)` pairs of `n × n`
tridiagonal real matrices whose tridiagonal-band entries lie in `{q, q + 1, ..., q + k}`. -/
def TridiagonalColoredGridConjecture : Prop :=
  ∀ (n k : ℕ) (q : ℝ), 1 ≤ n → 1 ≤ k →
    coloredGridSubforestCount n k =
      Matrix.rowColSumCount
        (Matrix.tridiagonalBandEntrySet n {x : ℝ | ∃ i : Fin (k + 1), x = q + (i : ℝ)})

/-- Definitional expansion of `Combinatorics.Grid.TridiagonalColoredGridConjecture`. -/
theorem tridiagonalColoredGridConjecture_def :
    TridiagonalColoredGridConjecture =
      ∀ (n k : ℕ) (q : ℝ), 1 ≤ n → 1 ≤ k →
        coloredGridSubforestCount n k =
          Matrix.rowColSumCount
            (Matrix.tridiagonalBandEntrySet n {x : ℝ | ∃ i : Fin (k + 1), x = q + (i : ℝ)}) :=
  rfl

/-- Unfolding equivalence for `Combinatorics.Grid.TridiagonalColoredGridConjecture`. -/
@[simp, grind =]
theorem tridiagonalColoredGridConjecture_iff :
    TridiagonalColoredGridConjecture ↔
      ∀ (n k : ℕ) (q : ℝ), 1 ≤ n → 1 ≤ k →
        coloredGridSubforestCount n k =
          Matrix.rowColSumCount
            (Matrix.tridiagonalBandEntrySet n {x : ℝ | ∃ i : Fin (k + 1), x = q + (i : ℝ)}) :=
  Iff.rfl

/-- Shift reduction: `Combinatorics.Grid.TridiagonalColoredGridConjecture` holds for all `q : ℝ`
if and only if it holds for `q = 0`. -/
theorem tridiagonalColoredGridConjecture_iff_zero :
    TridiagonalColoredGridConjecture ↔
      ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
        coloredGridSubforestCount n k =
          Matrix.rowColSumCount
            (Matrix.tridiagonalEntrySet n {x : ℝ | ∃ i : Fin (k + 1), x = (i : ℝ)}) := by
  let hzero : ∀ k : ℕ, (0 : ℝ) ∈ {x : ℝ | ∃ i : Fin (k + 1), x = (i : ℝ)} :=
    fun k ↦ ⟨0, by simp⟩
  rw [tridiagonalColoredGridConjecture_iff]
  constructor
  · intro h n k hn hk
    have hq := h n k 0 hn hk
    simp only [zero_add] at hq
    rwa [Matrix.tridiagonalBandEntrySet_eq_tridiagonalEntrySet_of_zero_mem (hzero k)] at hq
  · intro h n k q hn hk
    rw [Matrix.rowColSumCount_tridiagonalBandEntrySet_shift,
      Matrix.tridiagonalBandEntrySet_eq_tridiagonalEntrySet_of_zero_mem (hzero k)]
    exact h n k hn hk

/-- Unconditional `n = 1` base case of `Combinatorics.Grid.TridiagonalColoredGridConjecture`:
for every `k : ℕ` and `q : ℝ`, `coloredGridSubforestCount 1 k` equals the number of distinct
`(rowSum, colSum)` pairs of `1 × 1` tridiagonal matrices with band entry in
`{q, q + 1, ..., q + k}`. -/
theorem coloredGridSubforestCount_one_eq_rowColSumCount (k : ℕ) (q : ℝ) :
    coloredGridSubforestCount 1 k =
      Matrix.rowColSumCount
        (Matrix.tridiagonalBandEntrySet 1 {x : ℝ | ∃ i : Fin (k + 1), x = q + (i : ℝ)}) := by
  have hzero : (0 : ℝ) ∈ {x : ℝ | ∃ i : Fin (k + 1), x = (i : ℝ)} := ⟨0, by simp⟩
  have hset : {x : ℝ | ∃ i : Fin (k + 1), x = (i : ℝ)} =
      Set.range (fun i : Fin (k + 1) ↦ (i : ℝ)) := by
    ext x
    simp [eq_comm]
  have hinj : Function.Injective (fun i : Fin (k + 1) ↦ (i : ℝ)) :=
    fun i j h ↦ Fin.ext (Nat.cast_inj.mp h)
  rw [coloredGridSubforestCount_one, Matrix.rowColSumCount_tridiagonalBandEntrySet_shift,
    Matrix.tridiagonalBandEntrySet_eq_tridiagonalEntrySet_of_zero_mem hzero,
    Matrix.rowColSumCount_tridiagonalEntrySet_one, hset, Set.ncard_range_of_injective hinj,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end ColoredGridSubforests

end Combinatorics.Grid
