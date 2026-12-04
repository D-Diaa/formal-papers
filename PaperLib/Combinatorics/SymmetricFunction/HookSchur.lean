module

public import PaperLib.Combinatorics.SymmetricFunction.Omega

import TauCeti.Data.List.Lex

/-!
# Hook-Schur Polynomials and Berele–Regev Super-Specialization

For natural numbers `m, n : ℕ` and a commutative semiring `R`, the Berele–Regev hook-Schur
(supersymmetric Schur) polynomial `μ.hookSchurPoly m n R` of a Young diagram `μ` is defined in
`MvPolynomial (Fin m ⊕ Fin n) R` by
`∑ τ ∈ μ.subdiagrams, rename Sum.inl (skewSchurPoly m R τ μ) *
  rename Sum.inr (diagramSchurPoly n R τ.transpose)`.
This module follows Berele and Regev, *Adv. Math.* **64** (1987), 118–175, and Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), Chapter I, §3, Ex. 23 and §5, Ex. 23.

## Main declarations

* `YoungDiagram.IsInHook`, `YoungDiagram.hookTop`, `YoungDiagram.hookTail`,
  `YoungDiagram.hookShape`: the `(m, n)`-hook condition `(m, n) ∉ μ`, the top-`m`-rows and
  shifted-tail decomposition of `μ`, and the `(a, 1^b)` hook diagram constructor.
* `YoungDiagram.hookSchurPoly`, `YoungDiagram.superSpecialization`,
  `YoungDiagram.superSpecialization_of_stableSchur`,
  `YoungDiagram.hookSchurPoly_eq_sum_diagramSchurPoly_mul_skewSchurPoly_transpose`: hook-Schur
  polynomials, the Berele–Regev bialgebra super-specialization `(spec_{m,n}) ∘ (id ⊗ ω) ∘ Δ`, its
  evaluation on Schur functions, and the dual skew-Schur expansion over arbitrary commutative
  semirings.
* `YoungDiagram.rename_sumComm_hookSchurPoly`, `YoungDiagram.hookSchurPoly_zero_right`,
  `YoungDiagram.hookSchurPoly_zero_left`, `YoungDiagram.hookSchurPoly_of_colLen_le_one`,
  `YoungDiagram.hookSchurPoly_one_right_of_colLen_le_one`,
  `YoungDiagram.hookSchurPoly_one_one_of_isInHook`, `YoungDiagram.hookSchurPoly_one_one_hookShape`:
  Berele–Regev conjugation duality and explicit boundary, single-row, and `(1, 1)`-hook formulas.
* `YoungDiagram.hookSchurPoly_eq_zero_of_not_isInHook`,
  `YoungDiagram.skewSchurPoly_transpose_hookTop`, `YoungDiagram.hookWeight`,
  `YoungDiagram.coeff_hookWeight_hookSchurPoly_self`, `YoungDiagram.hookSchurPoly_eq_zero_iff`,
  `YoungDiagram.linearIndependent_hookSchurPoly_diagram`,
  `YoungDiagram.linearIndependent_hookSchurPoly`: hook vanishing, leading hook monomial extraction,
  non-vanishing criterion, and linear independence.
-/

public section

namespace YoungDiagram

open Finset MvPolynomial

private lemma mem_transpose_mk {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ μ.transpose ↔ (j, i) ∈ μ := mem_transpose

private lemma transpose_bot_eq : (⊥ : YoungDiagram).transpose = ⊥ := by
  ext ⟨i, j⟩; simp

private lemma transpose_le_transpose {τ μ : YoungDiagram} (h : τ ≤ μ) :
    τ.transpose ≤ μ.transpose :=
  fun _ hc ↦ mem_transpose.mpr (h (mem_transpose.mp hc))

/-! ### The `(m, n)`-hook condition and top–tail decomposition -/

/-- A Young diagram `μ` lies in the `(m, n)`-hook if `(m, n) ∉ μ`. -/
def IsInHook (m n : ℕ) (μ : YoungDiagram) : Prop :=
  (m, n) ∉ μ

/-- Definitional expansion of `YoungDiagram.IsInHook`. -/
theorem isInHook_def (m n : ℕ) (μ : YoungDiagram) :
    μ.IsInHook m n = ((m, n) ∉ μ) := by rfl

@[simp, grind =]
theorem isInHook_iff {m n : ℕ} {μ : YoungDiagram} :
    μ.IsInHook m n ↔ (m, n) ∉ μ := by rfl

/-- Decidability of `YoungDiagram.IsInHook`. -/
instance instDecidableIsInHook (m n : ℕ) (μ : YoungDiagram) :
    Decidable (μ.IsInHook m n) :=
  inferInstanceAs (Decidable ((m, n) ∉ μ))

/-- Row-length characterization of the `(m, n)`-hook condition: `μ.rowLen m ≤ n`. -/
theorem isInHook_iff_rowLen_le {m n : ℕ} {μ : YoungDiagram} :
    μ.IsInHook m n ↔ μ.rowLen m ≤ n := by
  rw [isInHook_iff, mem_iff_lt_rowLen, not_lt]

/-- Column-length characterization of the `(m, n)`-hook condition: `μ.colLen n ≤ m`. -/
theorem isInHook_iff_colLen_le {m n : ℕ} {μ : YoungDiagram} :
    μ.IsInHook m n ↔ μ.colLen n ≤ m := by
  rw [isInHook_iff, mem_iff_lt_colLen, not_lt]

/-- The empty Young diagram lies in every `(m, n)`-hook. -/
theorem isInHook_bot (m n : ℕ) : (⊥ : YoungDiagram).IsInHook m n := by
  simp

/-- Transposing a Young diagram swaps the `(m, n)`-hook parameters. -/
theorem isInHook_transpose {m n : ℕ} {μ : YoungDiagram} :
    μ.transpose.IsInHook n m ↔ μ.IsInHook m n := by
  simp

/-- The subdiagram `μ.hookTop m` consisting of the first `m` rows of `μ` (`c.1 < m`). -/
def hookTop (m : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.filter fun c ↦ c.1 < m
  isLowerSet := by
    rintro c₁ c₂ hc hc₂
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc₂ ⊢
    exact ⟨μ.isLowerSet hc hc₂.1, hc.1.trans_lt hc₂.2⟩

/-- Definitional expansion of `YoungDiagram.hookTop` on cell sets. -/
theorem hookTop_def (m : ℕ) (μ : YoungDiagram) :
    (μ.hookTop m).cells = μ.cells.filter fun c ↦ c.1 < m := by rfl

@[simp, grind =]
theorem mem_hookTop {m : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.hookTop m ↔ c ∈ μ ∧ c.1 < m := by
  rw [← mem_cells, hookTop_def, Finset.mem_filter, mem_cells]

/-- The top diagram `μ.hookTop m` is contained in `μ`. -/
theorem hookTop_le (m : ℕ) (μ : YoungDiagram) : μ.hookTop m ≤ μ :=
  fun _ hc ↦ (mem_hookTop.mp hc).1

/-- `μ.hookTop m` belongs to `μ.subdiagrams`. -/
theorem hookTop_mem_subdiagrams (m : ℕ) (μ : YoungDiagram) :
    μ.hookTop m ∈ μ.subdiagrams :=
  mem_subdiagrams.mpr (μ.hookTop_le m)

@[simp]
theorem hookTop_zero (μ : YoungDiagram) : μ.hookTop 0 = ⊥ := by
  ext c; simp

@[simp]
theorem hookTop_bot (m : ℕ) : (⊥ : YoungDiagram).hookTop m = ⊥ := by
  ext c; simp

/-- Row lengths of `μ.hookTop m` agree with `μ` on rows `< m` and vanish from row `m` onward. -/
@[simp, grind =]
theorem rowLen_hookTop (m : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (μ.hookTop m).rowLen i = if i < m then μ.rowLen i else 0 := by
  split_ifs with hi
  · exact le_antisymm (rowLen_le_of_le (μ.hookTop_le m) i)
      (le_rowLen_of_forall_mem fun j hj ↦ mem_hookTop.mpr ⟨mem_iff_lt_rowLen.mpr hj, hi⟩)
  · refine Nat.eq_zero_of_not_pos fun hpos ↦ hi ?_
    exact (mem_hookTop.mp (mem_iff_lt_rowLen.mpr hpos)).2

/-- Column lengths of `μ.hookTop m` truncate the column lengths of `μ` at height `m`. -/
@[simp, grind =]
theorem colLen_hookTop (m : ℕ) (μ : YoungDiagram) (j : ℕ) :
    (μ.hookTop m).colLen j = min m (μ.colLen j) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (colLen_le_of_le (μ.hookTop_le m) j)
    by_cases hpos : 0 < (μ.hookTop m).colLen j
    · have hm : ((μ.hookTop m).colLen j - 1, j) ∈ μ.hookTop m :=
        mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.one_pos)
      have hlt := (mem_hookTop.mp hm).2
      omega
    · omega
  · refine le_of_not_gt fun hlt ↦ ?_
    have hm : ((μ.hookTop m).colLen j, j) ∈ μ.hookTop m :=
      mem_hookTop.mpr ⟨mem_iff_lt_colLen.mpr (lt_of_lt_of_le hlt (min_le_right _ _)),
        lt_of_lt_of_le hlt (min_le_left _ _)⟩
    exact lt_irrefl _ (mem_iff_lt_colLen.mp hm)

/-- `μ.hookTop m` has at most `m` rows (`colLen 0 ≤ m`). -/
theorem colLen_zero_hookTop_le (m : ℕ) (μ : YoungDiagram) :
    (μ.hookTop m).colLen 0 ≤ m := by
  rw [colLen_hookTop]
  exact min_le_left m (μ.colLen 0)

/-- A diagram `τ` is contained in `μ.hookTop m` iff `τ ≤ μ` and `τ.colLen 0 ≤ m`. -/
theorem le_hookTop_iff {m : ℕ} {τ μ : YoungDiagram} :
    τ ≤ μ.hookTop m ↔ τ ≤ μ ∧ τ.colLen 0 ≤ m :=
  ⟨fun h ↦ ⟨h.trans (μ.hookTop_le m), (colLen_le_of_le h 0).trans (μ.colLen_zero_hookTop_le m)⟩,
    fun ⟨hle, hcol⟩ _ hc ↦ mem_hookTop.mpr ⟨hle hc, (lt_colLen_zero_of_mem hc).trans_le hcol⟩⟩

/-- The vertically shifted tail Young diagram `μ.hookTail m` with cells `(i, j)` satisfying
`(i + m, j) ∈ μ`. -/
def hookTail (m : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range (μ.colLen 0 - m) ×ˢ Finset.range (μ.rowLen 0)).filter
    fun c ↦ (c.1 + m, c.2) ∈ μ
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hc₂
    rcases Prod.mk_le_mk.mp hle with ⟨hi, hj⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Finset.mem_range] at hc₂ ⊢
    exact ⟨⟨lt_of_le_of_lt hi hc₂.1.1, lt_of_le_of_lt hj hc₂.1.2⟩,
      μ.up_left_mem (Nat.add_le_add_right hi m) hj hc₂.2⟩

/-- Definitional expansion of `YoungDiagram.hookTail` on cell sets. -/
theorem hookTail_def (m : ℕ) (μ : YoungDiagram) :
    (μ.hookTail m).cells =
      (Finset.range (μ.colLen 0 - m) ×ˢ Finset.range (μ.rowLen 0)).filter
        fun c ↦ (c.1 + m, c.2) ∈ μ := by rfl

@[simp, grind =]
theorem mem_hookTail {m : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.hookTail m ↔ (c.1 + m, c.2) ∈ μ := by
  rw [← mem_cells, hookTail_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have hcol := lt_colLen_zero_of_mem h
    omega
  · exact mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl h)

@[simp]
theorem hookTail_zero (μ : YoungDiagram) : μ.hookTail 0 = μ := by
  ext ⟨i, j⟩; simp

@[simp]
theorem hookTail_bot (m : ℕ) : (⊥ : YoungDiagram).hookTail m = ⊥ := by
  ext ⟨i, j⟩; simp

/-- Row `i` of `μ.hookTail m` equals row `i + m` of `μ`. -/
@[simp, grind =]
theorem rowLen_hookTail (m : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (μ.hookTail m).rowLen i = μ.rowLen (i + m) := by
  refine le_antisymm ?_ ?_
  · exact le_rowLen_of_forall_mem fun j hj ↦ mem_hookTail.mp (mem_iff_lt_rowLen.mpr hj)
  · exact le_rowLen_of_forall_mem fun j hj ↦ mem_hookTail.mpr (mem_iff_lt_rowLen.mpr hj)

/-- Column `j` of `μ.hookTail m` has length `μ.colLen j - m`. -/
@[simp, grind =]
theorem colLen_hookTail (m : ℕ) (μ : YoungDiagram) (j : ℕ) :
    (μ.hookTail m).colLen j = μ.colLen j - m := by
  refine le_antisymm ?_ ?_
  · by_cases hpos : 0 < (μ.hookTail m).colLen j
    · have hm : ((μ.hookTail m).colLen j - 1, j) ∈ μ.hookTail m :=
        mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.one_pos)
      have hm' : ((μ.hookTail m).colLen j - 1 + m, j) ∈ μ := mem_hookTail.mp hm
      have hlt : (μ.hookTail m).colLen j - 1 + m < μ.colLen j := mem_iff_lt_colLen.mp hm'
      omega
    · omega
  · refine le_of_not_gt fun hlt ↦ ?_
    have hm' : ((μ.hookTail m).colLen j + m, j) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
    have hm : ((μ.hookTail m).colLen j, j) ∈ μ.hookTail m := mem_hookTail.mpr hm'
    exact lt_irrefl _ (mem_iff_lt_colLen.mp hm)

/-- The cardinalities of `μ.hookTop m` and `μ.hookTail m` sum to `μ.card`. -/
theorem card_hookTop_add_card_hookTail (m : ℕ) (μ : YoungDiagram) :
    (μ.hookTop m).card + (μ.hookTail m).card = μ.card := by
  change (μ.hookTop m).cells.card + (μ.hookTail m).cells.card = μ.cells.card
  rw [hookTop_def]
  conv_rhs => rw [← Finset.card_filter_add_card_filter_not (fun c : ℕ × ℕ ↦ c.1 < m)]
  refine congrArg ((μ.cells.filter fun c ↦ c.1 < m).card + ·) ?_
  refine Finset.card_bij (fun c _ ↦ (c.1 + m, c.2))
    (fun c hc ↦ Finset.mem_filter.mpr
      ⟨(mem_cells _).mpr (mem_hookTail.mp ((mem_cells _).mp hc)), by omega⟩)
    (fun c₁ _ c₂ _ h ↦ by
      rcases c₁ with ⟨i₁, j₁⟩; rcases c₂ with ⟨i₂, j₂⟩
      simp only [Prod.mk.injEq] at h ⊢; omega)
    (fun c hc ↦ ?_)
  rcases Finset.mem_filter.mp hc with ⟨hcμ, hge⟩
  refine ⟨(c.1 - m, c.2), (mem_cells _).mpr (mem_hookTail.mpr ?_), Prod.ext (by omega) rfl⟩
  have heq : (c.1 - m + m, c.2) = c := Prod.ext (by omega) rfl
  rw [heq]
  exact (mem_cells _).mp hcμ

/-- The transposed tail `(μ.hookTail m).transpose` has at most `n` rows iff `μ.IsInHook m n`. -/
theorem colLen_zero_transpose_hookTail_le_iff {m n : ℕ} {μ : YoungDiagram} :
    (μ.hookTail m).transpose.colLen 0 ≤ n ↔ μ.IsInHook m n := by
  rw [colLen_transpose, rowLen_hookTail, zero_add, isInHook_iff_rowLen_le]

/-- A Young diagram `μ` is uniquely determined by `μ.hookTop m` and `(μ.hookTail m).transpose`. -/
theorem hookTop_and_transpose_hookTail_injective {m : ℕ} {μ ν : YoungDiagram}
    (htop : μ.hookTop m = ν.hookTop m)
    (htail : (μ.hookTail m).transpose = (ν.hookTail m).transpose) : μ = ν := by
  have htail' : μ.hookTail m = ν.hookTail m := by
    simpa only [transpose_transpose] using congrArg YoungDiagram.transpose htail
  refine rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < m
  · have h := congrArg (fun γ : YoungDiagram ↦ γ.rowLen i) htop
    simpa only [rowLen_hookTop, hi, ↓reduceIte] using h
  · have h := congrArg (fun γ : YoungDiagram ↦ γ.rowLen (i - m)) htail'
    simpa only [rowLen_hookTail, Nat.sub_add_cancel (not_lt.mp hi)] using h

/-- The hook Young diagram `hookShape a b`, empty when `a = 0` and equal to `(a, 1^b)` with cells
`{(0, j) | j < a} ∪ {(i + 1, 0) | i < b}` when `1 ≤ a`. -/
def hookShape (a b : ℕ) : YoungDiagram where
  cells := (Finset.range (b + 1) ×ˢ Finset.range a).filter fun c ↦ c.1 = 0 ∨ c.2 = 0
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hc₂
    rcases Prod.mk_le_mk.mp hle with ⟨hi, hj⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Finset.mem_range] at hc₂ ⊢
    omega

/-- Definitional expansion of `YoungDiagram.hookShape` on cell sets. -/
theorem hookShape_def (a b : ℕ) :
    (hookShape a b).cells =
      (Finset.range (b + 1) ×ˢ Finset.range a).filter fun c ↦ c.1 = 0 ∨ c.2 = 0 := by rfl

@[simp, grind =]
theorem mem_hookShape {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ hookShape a b ↔ c.1 < b + 1 ∧ c.2 < a ∧ (c.1 = 0 ∨ c.2 = 0) := by
  rw [← mem_cells, hookShape_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_range, and_assoc]

/-- Every hook diagram `hookShape a b` lies in the `(1, 1)`-hook. -/
theorem isInHook_one_one_hookShape (a b : ℕ) : (hookShape a b).IsInHook 1 1 := by
  simp [mem_hookShape]

/-- Row `0` of `hookShape a b` has length `a`. -/
@[simp]
theorem rowLen_zero_hookShape (a b : ℕ) : (hookShape a b).rowLen 0 = a := by
  refine le_antisymm ?_ ?_
  · by_cases hpos : 0 < (hookShape a b).rowLen 0
    · have hm : (0, (hookShape a b).rowLen 0 - 1) ∈ hookShape a b :=
        mem_iff_lt_rowLen.mpr (Nat.sub_lt hpos Nat.one_pos)
      have hlt := (mem_hookShape.mp hm).2.1
      omega
    · omega
  · exact le_rowLen_of_forall_mem fun j hj ↦ mem_hookShape.mpr ⟨Nat.zero_lt_succ b, hj, Or.inl rfl⟩

/-- When `1 ≤ a`, column `0` of `hookShape a b` has length `b + 1`. -/
theorem colLen_zero_hookShape {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (hookShape a b).colLen 0 = b + 1 := by
  refine le_antisymm ?_ ?_
  · by_cases hpos : 0 < (hookShape a b).colLen 0
    · have hm : ((hookShape a b).colLen 0 - 1, 0) ∈ hookShape a b :=
        mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.one_pos)
      have hlt := (mem_hookShape.mp hm).1
      omega
    · omega
  · refine le_of_not_gt fun hlt ↦ ?_
    have hm : ((hookShape a b).colLen 0, 0) ∈ hookShape a b :=
      mem_hookShape.mpr ⟨hlt, ha, Or.inr rfl⟩
    exact lt_irrefl _ (mem_iff_lt_colLen.mp hm)

/-! ### Hook-Schur polynomials and Berele–Regev super-specialization -/

/-- The Berele–Regev hook-Schur polynomial of `μ` in `m` even variables and `n` odd variables over
a commutative semiring `R`. -/
noncomputable def hookSchurPoly (m n : ℕ) (R : Type*) [CommSemiring R] (μ : YoungDiagram) :
    MvPolynomial (Fin m ⊕ Fin n) R :=
  ∑ τ ∈ μ.subdiagrams,
    MvPolynomial.rename Sum.inl (TauCeti.skewSchurPoly m R τ μ) *
      MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly n R τ.transpose)

/-- Definitional expansion of `YoungDiagram.hookSchurPoly`. -/
theorem hookSchurPoly_def (m n : ℕ) (R : Type*) [CommSemiring R] (μ : YoungDiagram) :
    μ.hookSchurPoly m n R =
      ∑ τ ∈ μ.subdiagrams,
        MvPolynomial.rename Sum.inl (TauCeti.skewSchurPoly m R τ μ) *
          MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly n R τ.transpose) := by rfl

@[simp]
theorem hookSchurPoly_bot (m n : ℕ) (R : Type*) [CommSemiring R] :
    (⊥ : YoungDiagram).hookSchurPoly m n R = 1 := by
  rw [hookSchurPoly_def, subdiagrams_bot, Finset.sum_singleton, transpose_bot_eq,
    TauCeti.skewSchurPoly_self, TauCeti.diagramSchurPoly_bot, map_one, map_one, mul_one]

/-- Base-semiring functoriality of `YoungDiagram.hookSchurPoly`. -/
theorem map_hookSchurPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (m n : ℕ)
    (f : R →+* S) (μ : YoungDiagram) :
    MvPolynomial.map f (μ.hookSchurPoly m n R) = μ.hookSchurPoly m n S := by
  rw [hookSchurPoly_def, hookSchurPoly_def, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_mul, MvPolynomial.map_rename, MvPolynomial.map_rename,
    TauCeti.map_skewSchurPoly, TauCeti.map_diagramSchurPoly]

/-- `μ.hookSchurPoly m n R` is homogeneous of total degree `μ.card`. -/
theorem isHomogeneous_hookSchurPoly (m n : ℕ) (R : Type*) [CommSemiring R] (μ : YoungDiagram) :
    (μ.hookSchurPoly m n R).IsHomogeneous μ.card := by
  rw [hookSchurPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun τ hτ ↦ ?_
  have hle : τ.card ≤ μ.card := Finset.card_le_card (cells_subset_iff.mpr (mem_subdiagrams.mp hτ))
  have hcard : μ.card - τ.card + τ.transpose.card = μ.card := by
    rw [card_transpose, Nat.sub_add_cancel hle]
  exact hcard ▸ (TauCeti.isHomogeneous_skewSchurPoly.rename_isHomogeneous (f := Sum.inl)).mul
    (TauCeti.isHomogeneous_diagramSchurPoly.rename_isHomogeneous (f := Sum.inr))

/-- Separate alphabet symmetry of `YoungDiagram.hookSchurPoly` under equivalences of `Fin m` and
`Fin n`. -/
@[simp]
theorem rename_sumCongr_hookSchurPoly {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂)
    (e₂ : Fin n₁ ≃ Fin n₂) (R : Type*) [CommSemiring R] (μ : YoungDiagram) :
    MvPolynomial.rename (Equiv.sumCongr e₁ e₂) (μ.hookSchurPoly m₁ n₁ R) =
      μ.hookSchurPoly m₂ n₂ R := by
  rw [hookSchurPoly_def, hookSchurPoly_def, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hinl : (Equiv.sumCongr e₁ e₂ : Fin m₁ ⊕ Fin n₁ → Fin m₂ ⊕ Fin n₂) ∘ Sum.inl =
      Sum.inl ∘ e₁ := funext fun _ ↦ rfl
  have hinr : (Equiv.sumCongr e₁ e₂ : Fin m₁ ⊕ Fin n₁ → Fin m₂ ⊕ Fin n₂) ∘ Sum.inr =
      Sum.inr ∘ e₂ := funext fun _ ↦ rfl
  rw [map_mul, rename_rename, rename_rename, hinl, hinr, ← rename_rename, ← rename_rename,
    TauCeti.rename_skewSchurPoly, TauCeti.rename_diagramSchurPoly]

/-- The Berele–Regev super-specialization `R`-algebra homomorphism
`(splitSpecialization R m n) ∘ (id ⊗ ω) ∘ Δ` from `TauCeti.SymmetricFunction R` to
`MvPolynomial (Fin m ⊕ Fin n) R`. -/
noncomputable def superSpecialization (m n : ℕ) (R : Type*) [CommRing R] :
    TauCeti.SymmetricFunction R →ₐ[R] MvPolynomial (Fin m ⊕ Fin n) R :=
  (TauCeti.SymmetricFunction.splitSpecialization R m n).comp
    ((Algebra.TensorProduct.map (AlgHom.id R _)
        (TauCeti.SymmetricFunction.omega R).toAlgHom).comp
      (Bialgebra.comulAlgHom R (TauCeti.SymmetricFunction R)))

/-- Definitional expansion of `YoungDiagram.superSpecialization`. -/
theorem superSpecialization_def (m n : ℕ) (R : Type*) [CommRing R] :
    superSpecialization m n R =
      (TauCeti.SymmetricFunction.splitSpecialization R m n).comp
        ((Algebra.TensorProduct.map (AlgHom.id R _)
            (TauCeti.SymmetricFunction.omega R).toAlgHom).comp
          (Bialgebra.comulAlgHom R (TauCeti.SymmetricFunction R))) := by rfl

/-- Pointwise evaluation formula for `YoungDiagram.superSpecialization`. -/
theorem superSpecialization_apply (m n : ℕ) {R : Type*} [CommRing R]
    (x : TauCeti.SymmetricFunction R) :
    superSpecialization m n R x =
      TauCeti.SymmetricFunction.splitSpecialization R m n
        (Algebra.TensorProduct.map (AlgHom.id R _)
          (TauCeti.SymmetricFunction.omega R).toAlgHom (Coalgebra.comul x)) := by rfl

/-- Action of `superSpecialization` on the complete homogeneous symmetric function `h_k`. -/
theorem superSpecialization_of_stableHsymm (m n k : ℕ) (R : Type*) [CommRing R] :
    superSpecialization m n R (DirectSum.of _ k (TauCeti.stableHsymm R k)) =
      ∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin m) R p.1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin n) R p.2) := by
  rw [superSpecialization_apply, TauCeti.SymmetricFunction.comul_of_stableHsymm, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
    TauCeti.SymmetricFunction.omega_of_stableHsymm,
    TauCeti.SymmetricFunction.splitSpecialization_tmul,
    TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableHsymm, TauCeti.coe_stableSymmetricProj_stableEsymm]

/-- Action of `superSpecialization` on the elementary symmetric function `e_k`. -/
theorem superSpecialization_of_stableEsymm (m n k : ℕ) (R : Type*) [CommRing R] :
    superSpecialization m n R (DirectSum.of _ k (TauCeti.stableEsymm R k)) =
      ∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin m) R p.1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.hsymm (Fin n) R p.2) := by
  rw [superSpecialization_apply, TauCeti.SymmetricFunction.comul_of_stableEsymm, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
    TauCeti.SymmetricFunction.omega_of_stableEsymm,
    TauCeti.SymmetricFunction.splitSpecialization_tmul,
    TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableEsymm, TauCeti.coe_stableSymmetricProj_stableHsymm]

private lemma specialization_stableSchur_shapePartition {R : Type*} [CommSemiring R] (d : ℕ)
    (τ : YoungDiagram) :
    TauCeti.SymmetricFunction.specialization R d
        (DirectSum.of _ τ.card (TauCeti.stableSchur R (TauCeti.shapePartition τ))) =
      TauCeti.diagramSchurPoly d R τ := by
  rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
    TauCeti.schurPoly_fin_shapePartition]

private lemma specialization_stableSchur_conjugate_shapePartition {R : Type*} [CommSemiring R]
    (d : ℕ) (τ : YoungDiagram) :
    TauCeti.SymmetricFunction.specialization R d
        (DirectSum.of _ τ.card
          (TauCeti.stableSchur R (TauCeti.shapePartition τ).conjugate)) =
      TauCeti.diagramSchurPoly d R τ.transpose := by
  rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
    TauCeti.schurPoly_eq_rename, ofPartition_conjugate, TauCeti.ofPartition_shapePartition,
    TauCeti.rename_diagramSchurPoly]

/-- Super-specialization of a diagram-indexed Schur function `s_μ` yields `μ.hookSchurPoly m n R`.
-/
theorem superSpecialization_of_stableSchur_shapePartition (m n : ℕ) (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    superSpecialization m n R
        (DirectSum.of _ μ.card (TauCeti.stableSchur R (TauCeti.shapePartition μ))) =
      μ.hookSchurPoly m n R := by
  have hcomm := Coalgebra.comm_comul (R := R)
    (DirectSum.of (fun k ↦ TauCeti.stableSymmetricSubmodule R k) μ.card
      (TauCeti.stableSchur R (TauCeti.shapePartition μ)))
  rw [superSpecialization_apply, ← hcomm,
    TauCeti.SymmetricFunction.comul_of_stableSchur_shapePartition, map_sum, map_sum, map_sum,
    hookSchurPoly_def]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, TauCeti.SymmetricFunction.omega_of_stableSchur,
    TauCeti.SymmetricFunction.splitSpecialization_tmul,
    TauCeti.SymmetricFunction.specialization_of_stableSkewSchur,
    specialization_stableSchur_conjugate_shapePartition]

/-- Super-specialization of a partition-indexed Schur function `s_lam` yields
`(ofPartition lam).hookSchurPoly m n R`. -/
theorem superSpecialization_of_stableSchur (m n : ℕ) (R : Type*) [CommRing R] {d : ℕ}
    (lam : d.Partition) :
    superSpecialization m n R (DirectSum.of _ d (TauCeti.stableSchur R lam)) =
      (ofPartition lam).hookSchurPoly m n R := by
  have hof : DirectSum.of (fun k ↦ TauCeti.stableSymmetricSubmodule R k) d
        (TauCeti.stableSchur R lam) =
      DirectSum.of _ (ofPartition lam).card
        (TauCeti.stableSchur R (TauCeti.shapePartition (ofPartition lam))) :=
    TauCeti.SymmetricFunction.ext_specialization fun k ↦ by
      rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
        specialization_stableSchur_shapePartition, TauCeti.schurPoly_eq_rename,
        TauCeti.rename_diagramSchurPoly]
  rw [hof, superSpecialization_of_stableSchur_shapePartition]

private lemma hookSchurPoly_eq_sum_diagramSchurPoly_mul_skewSchurPoly_transpose_int (m n : ℕ)
    (μ : YoungDiagram) :
    μ.hookSchurPoly m n ℤ =
      ∑ τ ∈ μ.subdiagrams,
        MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly m ℤ τ) *
          MvPolynomial.rename Sum.inr (TauCeti.skewSchurPoly n ℤ τ.transpose μ.transpose) := by
  rw [← superSpecialization_of_stableSchur_shapePartition m n ℤ μ, superSpecialization_apply,
    TauCeti.SymmetricFunction.comul_of_stableSchur_shapePartition, map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
    TauCeti.SymmetricFunction.omega_of_stableSkewSchur,
    TauCeti.SymmetricFunction.splitSpecialization_tmul,
    specialization_stableSchur_shapePartition,
    TauCeti.SymmetricFunction.specialization_of_stableSkewSchur]

/-- Dual skew-Schur expansion of `μ.hookSchurPoly m n R` over any commutative semiring `R`:
`HS_μ(x; y) = ∑_{τ ≤ μ} s_τ(x) s_{μ' / τ'}(y)`. -/
theorem hookSchurPoly_eq_sum_diagramSchurPoly_mul_skewSchurPoly_transpose (m n : ℕ) (R : Type*)
    [CommSemiring R] (μ : YoungDiagram) :
    μ.hookSchurPoly m n R =
      ∑ τ ∈ μ.subdiagrams,
        MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly m R τ) *
          MvPolynomial.rename Sum.inr (TauCeti.skewSchurPoly n R τ.transpose μ.transpose) := by
  have hnat : μ.hookSchurPoly m n ℕ =
      ∑ τ ∈ μ.subdiagrams,
        MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly m ℕ τ) *
          MvPolynomial.rename Sum.inr (TauCeti.skewSchurPoly n ℕ τ.transpose μ.transpose) := by
    refine MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    rw [map_hookSchurPoly, hookSchurPoly_eq_sum_diagramSchurPoly_mul_skewSchurPoly_transpose_int,
      map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_mul, MvPolynomial.map_rename, MvPolynomial.map_rename,
      TauCeti.map_diagramSchurPoly, TauCeti.map_skewSchurPoly]
  rw [← map_hookSchurPoly m n (Nat.castRingHom R) μ, hnat, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_mul, MvPolynomial.map_rename, MvPolynomial.map_rename,
    TauCeti.map_diagramSchurPoly, TauCeti.map_skewSchurPoly]

/-! ### Berele–Regev conjugation duality and explicit specializations -/

/-- Berele–Regev conjugation duality: exchanging the `m` even variables and `n` odd variables sends
`μ.hookSchurPoly m n R` to `μ.transpose.hookSchurPoly n m R`. -/
theorem rename_sumComm_hookSchurPoly (m n : ℕ) (R : Type*) [CommSemiring R] (μ : YoungDiagram) :
    MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin n)) (μ.hookSchurPoly m n R) =
      μ.transpose.hookSchurPoly n m R := by
  rw [hookSchurPoly_eq_sum_diagramSchurPoly_mul_skewSchurPoly_transpose, map_sum, hookSchurPoly_def]
  refine Finset.sum_bij (fun τ _ ↦ τ.transpose)
    (fun τ hτ ↦ mem_subdiagrams.mpr (transpose_le_transpose (mem_subdiagrams.mp hτ)))
    (fun τ₁ _ τ₂ _ h ↦ by simpa only [transpose_transpose] using congrArg transpose h)
    (fun σ hσ ↦ ⟨σ.transpose,
      mem_subdiagrams.mpr (by
        simpa only [transpose_transpose] using transpose_le_transpose (mem_subdiagrams.mp hσ)),
      transpose_transpose σ⟩)
    fun τ _ ↦ ?_
  have hinl : (Equiv.sumComm (Fin m) (Fin n) : Fin m ⊕ Fin n → Fin n ⊕ Fin m) ∘ Sum.inl =
      Sum.inr := funext fun _ ↦ rfl
  have hinr : (Equiv.sumComm (Fin m) (Fin n) : Fin m ⊕ Fin n → Fin n ⊕ Fin m) ∘ Sum.inr =
      Sum.inl := funext fun _ ↦ rfl
  rw [map_mul, rename_rename, rename_rename, hinl, hinr, mul_comm, transpose_transpose]

/-- Algebra-evaluation form of Berele–Regev conjugation duality. -/
theorem aeval_sum_elim_hookSchurPoly_transpose {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (m n : ℕ) (μ : YoungDiagram) (x : Fin m → A) (y : Fin n → A) :
    MvPolynomial.aeval (Sum.elim y x) (μ.transpose.hookSchurPoly n m R) =
      MvPolynomial.aeval (Sum.elim x y) (μ.hookSchurPoly m n R) := by
  rw [← rename_sumComm_hookSchurPoly, aeval_rename]
  exact congrArg (fun f ↦ MvPolynomial.aeval f (μ.hookSchurPoly m n R))
    (funext fun s ↦ by cases s <;> rfl)

/-- At `n = 0` odd variables, `μ.hookSchurPoly m 0 R` specializes to `diagramSchurPoly m R μ`. -/
theorem hookSchurPoly_zero_right (m : ℕ) (R : Type*) [CommSemiring R] (μ : YoungDiagram) :
    MvPolynomial.rename (Equiv.sumEmpty (Fin m) (Fin 0)) (μ.hookSchurPoly m 0 R) =
      TauCeti.diagramSchurPoly m R μ := by
  rw [hookSchurPoly_def, map_sum, Finset.sum_eq_single ⊥]
  · have hinl : (Equiv.sumEmpty (Fin m) (Fin 0) : Fin m ⊕ Fin 0 → Fin m) ∘ Sum.inl = id :=
      funext fun _ ↦ rfl
    rw [transpose_bot_eq, TauCeti.diagramSchurPoly_bot, TauCeti.skewSchurPoly_bot,
      map_one, mul_one, rename_rename, hinl, rename_id_apply]
  · intro τ _ hne
    have hpos : 0 < τ.transpose.colLen 0 := by
      refine Nat.pos_of_ne_zero fun hzero ↦ hne ?_
      refine YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, j⟩ hc ↦ ?_)
      have hlt := lt_colLen_zero_of_mem (mem_transpose_mk.mpr ((mem_cells _).mp hc))
      omega
    rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hpos, map_zero, mul_zero, map_zero]
  · exact fun hnot ↦ absurd (bot_mem_subdiagrams μ) hnot

/-- Setting all `y`-variables to `0` in `μ.hookSchurPoly m n R` recovers `diagramSchurPoly m R μ`.
-/
theorem aeval_sum_elim_zero_right_hookSchurPoly (m n : ℕ) (R : Type*) [CommSemiring R]
    (μ : YoungDiagram) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (0 : Fin n → MvPolynomial (Fin m) R))
        (μ.hookSchurPoly m n R) = TauCeti.diagramSchurPoly m R μ := by
  rw [hookSchurPoly_def, map_sum, Finset.sum_eq_single ⊥]
  · rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, transpose_bot_eq,
      TauCeti.diagramSchurPoly_bot, map_one, mul_one, TauCeti.skewSchurPoly_bot, aeval_X_left_apply]
  · intro τ _ hne
    have hpos : 0 < τ.transpose.card := by
      rw [card_transpose]
      exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
        hne (YoungDiagram.ext hemp))
    have hzero : MvPolynomial.aeval (0 : Fin n → MvPolynomial (Fin m) R)
          (TauCeti.diagramSchurPoly n R τ.transpose) = 0 := by
      rw [TauCeti.diagramSchurPoly_eq_sum, map_sum]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      rw [aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hsum : ∑ i : Fin n, T.weight i = τ.transpose.card := T.sum_weight
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, T.weight i ≠ 0)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inr, hzero, mul_zero]
  · exact fun hnot ↦ absurd (bot_mem_subdiagrams μ) hnot

/-- At `m = 0` even variables, `μ.hookSchurPoly 0 n R` specializes to
`diagramSchurPoly n R μ.transpose`. -/
theorem hookSchurPoly_zero_left (n : ℕ) (R : Type*) [CommSemiring R] (μ : YoungDiagram) :
    MvPolynomial.rename (Equiv.emptySum (Fin 0) (Fin n)) (μ.hookSchurPoly 0 n R) =
      TauCeti.diagramSchurPoly n R μ.transpose := by
  have heq : (Equiv.emptySum (Fin 0) (Fin n) : Fin 0 ⊕ Fin n → Fin n) =
      Equiv.sumEmpty (Fin n) (Fin 0) ∘ Equiv.sumComm (Fin 0) (Fin n) :=
    funext fun s ↦ by
      cases s with
      | inl i => exact Fin.elim0 i
      | inr j => rfl
  rw [heq, ← rename_rename, rename_sumComm_hookSchurPoly, hookSchurPoly_zero_right]

/-- Setting all `x`-variables to `0` in `μ.hookSchurPoly m n R` recovers
`diagramSchurPoly n R μ.transpose`. -/
theorem aeval_sum_elim_zero_left_hookSchurPoly (m n : ℕ) (R : Type*) [CommSemiring R]
    (μ : YoungDiagram) :
    MvPolynomial.aeval (Sum.elim (0 : Fin m → MvPolynomial (Fin n) R) MvPolynomial.X)
        (μ.hookSchurPoly m n R) = TauCeti.diagramSchurPoly n R μ.transpose := by
  rw [← aeval_sum_elim_hookSchurPoly_transpose, aeval_sum_elim_zero_right_hookSchurPoly]

private lemma shapePartition_eq_indiscrete_of_colLen_le_one {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 1) (hk : μ.card ≠ 0) :
    TauCeti.shapePartition μ = Nat.Partition.indiscrete μ.card := by
  apply Nat.Partition.ext
  rw [TauCeti.shapePartition_parts, Nat.Partition.indiscrete_parts hk,
    YoungDiagram.coe_rowLens]
  have hcol : μ.colLen 0 = 1 := by
    refine le_antisymm hμ (Nat.pos_of_ne_zero fun hzero ↦ hk ?_)
    simpa [hzero] using card_eq_sum_range_rowLen μ hzero.le
  rw [hcol, card_eq_rowLen_of_colLen_le_one hμ]
  rfl

private lemma stableSchur_indiscrete {R : Type*} [CommSemiring R] (k : ℕ) :
    TauCeti.stableSchur R (Nat.Partition.indiscrete k) = TauCeti.stableHsymm R k :=
  TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.coe_stableSymmetricProj_stableHsymm,
      TauCeti.schurPoly_indiscrete]

private lemma hookSchurPoly_of_colLen_le_one_int (m n : ℕ) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 1) :
    μ.hookSchurPoly m n ℤ =
      ∑ p ∈ Finset.antidiagonal μ.card,
        MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin m) ℤ p.1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin n) ℤ p.2) := by
  by_cases hk : μ.card = 0
  · have hbot : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp hk)
    subst hbot
    change (⊥ : YoungDiagram).hookSchurPoly m n ℤ =
      ∑ p ∈ Finset.antidiagonal 0,
        MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin m) ℤ p.1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin n) ℤ p.2)
    rw [hookSchurPoly_bot, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      MvPolynomial.hsymm_zero, MvPolynomial.esymm_zero, map_one, map_one, mul_one]
  · rw [← superSpecialization_of_stableSchur_shapePartition m n ℤ μ,
      shapePartition_eq_indiscrete_of_colLen_le_one hμ hk, stableSchur_indiscrete,
      superSpecialization_of_stableHsymm]

/-- Single-row expansion: when `μ` has at most one row (`μ.colLen 0 ≤ 1`),
`μ.hookSchurPoly m n R = ∑_{p + q = |μ|} h_p(x) e_q(y)`. -/
theorem hookSchurPoly_of_colLen_le_one (m n : ℕ) (R : Type*) [CommSemiring R] {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 1) :
    μ.hookSchurPoly m n R =
      ∑ p ∈ Finset.antidiagonal μ.card,
        MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin m) R p.1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin n) R p.2) := by
  have hnat : μ.hookSchurPoly m n ℕ =
      ∑ p ∈ Finset.antidiagonal μ.card,
        MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin m) ℕ p.1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin n) ℕ p.2) := by
    refine MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    rw [map_hookSchurPoly, hookSchurPoly_of_colLen_le_one_int m n hμ, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, MvPolynomial.map_rename, MvPolynomial.map_rename,
      MvPolynomial.map_hsymm, MvPolynomial.map_esymm]
  rw [← map_hookSchurPoly m n (Nat.castRingHom R) μ, hnat, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, MvPolynomial.map_rename, MvPolynomial.map_rename,
    MvPolynomial.map_hsymm, MvPolynomial.map_esymm]

/-- Single-row formula at `n = 1` odd variable when `1 ≤ μ.card`:
`μ.hookSchurPoly m 1 R = h_k(x) + y_0 * h_{k - 1}(x)`. -/
theorem hookSchurPoly_one_right_of_colLen_le_one (m : ℕ) (R : Type*) [CommSemiring R]
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 1) (hk : 1 ≤ μ.card) :
    μ.hookSchurPoly m 1 R =
      MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin m) R μ.card) +
        MvPolynomial.X (Sum.inr 0) *
          MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin m) R (μ.card - 1)) := by
  rw [hookSchurPoly_of_colLen_le_one m 1 R hμ]
  have hsub : ({(μ.card, 0), (μ.card - 1, 1)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal μ.card := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [Finset.mem_antidiagonal, Nat.sub_add_cancel hk]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by intro h; injection h with _ h01; exact zero_ne_one h01),
      MvPolynomial.esymm_zero, map_one, mul_one, MvPolynomial.esymm_one,
      Fin.sum_univ_one, rename_X, mul_comm]
  · intro p hp hnot
    simp only [Finset.mem_antidiagonal] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hp2 : 2 ≤ p.2 := by
      rcases p with ⟨p₁, _ | _ | p₂⟩
      · dsimp only at hp; exact False.elim (hnot.1 (Prod.ext (by omega) rfl))
      · dsimp only at hp; exact False.elim (hnot.2 (Prod.ext (by omega) rfl))
      · omega
    have hesymm : MvPolynomial.esymm (Fin 1) R p.2 = 0 := by
      rw [MvPolynomial.esymm_eq_sum_monomial,
        Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]
    rw [hesymm, map_zero, mul_zero]

private lemma skewSchurPoly_one_of_horizontalStrip (R : Type*) [CommSemiring R]
    {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (hstrip : ∀ i₁ i₂ j, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer → False) :
    TauCeti.skewSchurPoly 1 R inner outer =
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ (outer.card - inner.card) := by
  let S₀ : TauCeti.SkewSemistandardYoungTableau inner outer :=
    { entry := fun _ _ ↦ 0
      le := hle
      row_weak' := fun _ _ _ ↦ le_rfl
      col_strict' := fun hi h₁ h₂ ↦ False.elim (hstrip _ _ _ hi h₁ h₂)
      zeros_inner' := fun _ ↦ rfl
      zeros' := fun _ ↦ rfl }
  let T₀ : TauCeti.BoundedSkewSSYT 1 inner outer := ⟨S₀, fun _ _ _ ↦ Nat.zero_lt_one⟩
  have huniq : ∀ T : TauCeti.BoundedSkewSSYT 1 inner outer, T = T₀ := fun T ↦
    TauCeti.BoundedSkewSSYT.ext fun i j hc ↦ Nat.lt_one_iff.mp (T.entry_lt hc)
  have hw : T₀.weight = Finsupp.single 0 (outer.card - inner.card) :=
    Finsupp.ext fun k ↦ by
      rw [Subsingleton.elim k 0]
      have hsum := T₀.sum_weight
      simpa only [Fin.sum_univ_one, Finsupp.single_eq_same] using hsum
  have huniv : (Finset.univ : Finset (TauCeti.BoundedSkewSSYT 1 inner outer)) = {T₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ T₀, fun T _ ↦ huniq T⟩
  rw [TauCeti.skewSchurPoly_eq_sum, huniv, Finset.sum_singleton, hw,
    MvPolynomial.X_pow_eq_monomial]

private lemma diagramSchurPoly_one_of_colLen_le_one (R : Type*) [CommSemiring R]
    {τ : YoungDiagram} (hτ : τ.colLen 0 ≤ 1) :
    TauCeti.diagramSchurPoly 1 R τ = (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ τ.card := by
  have hcard0 : (⊥ : YoungDiagram).card = 0 := rfl
  rw [← TauCeti.skewSchurPoly_bot, skewSchurPoly_one_of_horizontalStrip R bot_le, hcard0,
    Nat.sub_zero]
  intro i₁ i₂ j hi _ h₂
  have := lt_colLen_zero_of_mem h₂
  omega

/-- Explicit two-monomial formula for any Young diagram `μ` in the `(1, 1)`-hook with
`1 ≤ μ.rowLen 0`: `HS_μ(x_0; y_0) = x_0^a y_0^b + x_0^{a - 1} y_0^{b + 1}` where `a = μ.rowLen 0`
and `b = μ.colLen 0 - 1`. -/
theorem hookSchurPoly_one_one_of_isInHook (R : Type*) [CommSemiring R] {μ : YoungDiagram}
    (h : μ.IsInHook 1 1) (ha : 1 ≤ μ.rowLen 0) :
    μ.hookSchurPoly 1 1 R =
      MvPolynomial.X (Sum.inl 0) ^ μ.rowLen 0 *
          MvPolynomial.X (Sum.inr 0) ^ (μ.colLen 0 - 1) +
        MvPolynomial.X (Sum.inl 0) ^ (μ.rowLen 0 - 1) *
          MvPolynomial.X (Sum.inr 0) ^ μ.colLen 0 := by
  classical
  have h00 : (0, 0) ∈ μ := mem_iff_lt_rowLen.mpr ha
  have hcol0 : 1 ≤ μ.colLen 0 := lt_colLen_zero_of_mem h00
  have hcard : μ.card = μ.rowLen 0 + (μ.colLen 0 - 1) := by
    rw [← card_hookTop_add_card_hookTail 1 μ]
    have htop1 : (μ.hookTop 1).card = μ.rowLen 0 := by
      rw [card_eq_rowLen_of_colLen_le_one (μ.colLen_zero_hookTop_le 1), rowLen_hookTop]
      simp
    have htail1 : (μ.hookTail 1).card = μ.colLen 0 - 1 := by
      rw [← card_transpose,
        card_eq_rowLen_of_colLen_le_one (colLen_zero_transpose_hookTail_le_iff.mpr h),
        rowLen_transpose, colLen_hookTail]
    rw [htop1, htail1]
  let τ₁ := μ.hookTop 1
  let τ₂ := hookShape (μ.rowLen 0 - 1) 0
  have hτ₂_le_top : τ₂ ≤ τ₁ := fun ⟨i, j⟩ hc ↦ by
    rcases mem_hookShape.mp hc with ⟨hi, hj, -⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact mem_hookTop.mpr ⟨mem_iff_lt_rowLen.mpr (by omega), Nat.zero_lt_one⟩
  have hτ₂_mem : τ₂ ∈ μ.subdiagrams := mem_subdiagrams.mpr (hτ₂_le_top.trans (μ.hookTop_le 1))
  have hcard₁ : τ₁.card = μ.rowLen 0 := by
    rw [card_eq_rowLen_of_colLen_le_one (μ.colLen_zero_hookTop_le 1), rowLen_hookTop]; simp
  have hcard₂ : τ₂.card = μ.rowLen 0 - 1 := by
    have hcol₂ : τ₂.colLen 0 ≤ 1 :=
      (colLen_le_of_le hτ₂_le_top 0).trans (μ.colLen_zero_hookTop_le 1)
    rw [card_eq_rowLen_of_colLen_le_one hcol₂, rowLen_zero_hookShape]
  have hne : τ₁ ≠ τ₂ := fun heq ↦ by
    have := congrArg YoungDiagram.card heq; omega
  rw [hookSchurPoly_eq_sum_diagramSchurPoly_mul_skewSchurPoly_transpose]
  have hsub : ({τ₁, τ₂} : Finset YoungDiagram) ⊆ μ.subdiagrams := by
    intro τ hτ
    rcases Finset.mem_insert.mp hτ with rfl | hτ'
    · exact μ.hookTop_mem_subdiagrams 1
    · rw [Finset.mem_singleton.mp hτ']; exact hτ₂_mem
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    have hcol₂ : τ₂.colLen 0 ≤ 1 :=
      (colLen_le_of_le hτ₂_le_top 0).trans (μ.colLen_zero_hookTop_le 1)
    have hs₁ : TauCeti.skewSchurPoly 1 R τ₁.transpose μ.transpose =
        MvPolynomial.X 0 ^ (μ.colLen 0 - 1) := by
      rw [skewSchurPoly_one_of_horizontalStrip R (transpose_le_transpose (μ.hookTop_le 1))]
      · rw [card_transpose, card_transpose, hcard, hcard₁, Nat.add_sub_cancel_left]
      · intro i₁ i₂ j hi hnot hmem
        have hjμ : (j, i₂) ∈ μ := mem_transpose_mk.mp hmem
        by_cases hj0 : j = 0
        · subst hj0
          exact hnot (mem_transpose_mk.mpr (mem_hookTop.mpr
            ⟨μ.up_left_mem le_rfl hi.le hjμ, Nat.zero_lt_one⟩))
        · exact isInHook_iff.mp h (μ.up_left_mem (by omega) (by omega) hjμ)
    have hs₂ : TauCeti.skewSchurPoly 1 R τ₂.transpose μ.transpose =
        MvPolynomial.X 0 ^ μ.colLen 0 := by
      rw [skewSchurPoly_one_of_horizontalStrip R
        (transpose_le_transpose (hτ₂_le_top.trans (μ.hookTop_le 1)))]
      · rw [card_transpose, card_transpose, hcard, hcard₂]; congr 1; omega
      · intro i₁ i₂ j hi hnot hmem
        have hjμ : (j, i₂) ∈ μ := mem_transpose_mk.mp hmem
        by_cases hj0 : j = 0
        · subst hj0
          have hi₂ : i₂ < μ.rowLen 0 := mem_iff_lt_rowLen.mp hjμ
          have hge : μ.rowLen 0 - 1 ≤ i₁ := by
            by_contra hlt
            exact hnot (mem_transpose_mk.mpr (mem_hookShape.mpr
              ⟨Nat.zero_lt_one, not_le.mp hlt, Or.inl rfl⟩))
          omega
        · exact isInHook_iff.mp h (μ.up_left_mem (by omega) (by omega) hjμ)
    rw [diagramSchurPoly_one_of_colLen_le_one R (μ.colLen_zero_hookTop_le 1), hcard₁,
      diagramSchurPoly_one_of_colLen_le_one R hcol₂, hcard₂, hs₁, hs₂,
      map_pow, map_pow, map_pow, map_pow, rename_X, rename_X]
  · intro τ hτ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_cases hcol : τ.colLen 0 ≤ 1
    · have hτle : τ ≤ τ₁ := le_hookTop_iff.mpr ⟨mem_subdiagrams.mp hτ, hcol⟩
      have hlen_le : τ.rowLen 0 ≤ μ.rowLen 0 := by
        simpa [τ₁] using rowLen_le_of_le hτle 0
      have hlen_ne1 : τ.rowLen 0 ≠ μ.rowLen 0 := fun heq ↦ hnot.1 <| by
        ext ⟨i, j⟩
        simp only [mem_cells]
        rw [mem_iff_of_colLen_le_one hcol,
          mem_iff_of_colLen_le_one (μ.colLen_zero_hookTop_le 1)]
        simp [heq]
      have hlen_ne2 : τ.rowLen 0 ≠ μ.rowLen 0 - 1 := fun heq ↦ hnot.2 <| by
        ext ⟨i, j⟩
        simp only [mem_cells]
        rw [mem_iff_of_colLen_le_one hcol, mem_hookShape]
        omega
      have hlt2 : τ.rowLen 0 + 1 < μ.rowLen 0 := by omega
      have hempty : IsEmpty (TauCeti.BoundedSkewSSYT 1 τ.transpose μ.transpose) :=
        ⟨fun T ↦ by
          have hc₁ : (τ.rowLen 0, 0) ∉ τ.transpose := fun hm ↦
            lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_transpose_mk.mp hm))
          have hc₂ : (τ.rowLen 0 + 1, 0) ∈ μ.transpose :=
            mem_transpose_mk.mpr (mem_iff_lt_rowLen.mpr hlt2)
          have hs₁ : (τ.rowLen 0, 0) ∈ μ.transpose.cells \ τ.transpose.cells :=
            Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr
              (mem_transpose_mk.mpr (mem_iff_lt_rowLen.mpr (by omega))),
              mt (mem_cells _).mp hc₁⟩
          have hs₂ : (τ.rowLen 0 + 1, 0) ∈ μ.transpose.cells \ τ.transpose.cells :=
            Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hc₂, fun hm ↦ by
              have := mem_iff_lt_rowLen.mp (mem_transpose_mk.mp ((mem_cells _).mp hm)); omega⟩
          have hlt := T.1.col_strict (show τ.rowLen 0 < τ.rowLen 0 + 1 by omega) hc₁ hc₂
          have he₁ := T.entry_lt hs₁
          have he₂ := T.entry_lt hs₂
          omega⟩
      have hskew0 : TauCeti.skewSchurPoly 1 R τ.transpose μ.transpose = 0 := by
        rw [TauCeti.skewSchurPoly_eq_sum]; simp
      rw [hskew0, map_zero, mul_zero]
    · rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hcol), map_zero, zero_mul]

/-- Closed two-monomial formula for the hook shape `(a, 1^b)` (`1 ≤ a`) in the `(1, 1)`-hook:
`(hookShape a b).hookSchurPoly 1 1 R = x_0^a y_0^b + x_0^{a - 1} y_0^{b + 1}`. -/
theorem hookSchurPoly_one_one_hookShape {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (R : Type*)
    [CommSemiring R] :
    (hookShape a b).hookSchurPoly 1 1 R =
      MvPolynomial.X (Sum.inl 0) ^ a * MvPolynomial.X (Sum.inr 0) ^ b +
        MvPolynomial.X (Sum.inl 0) ^ (a - 1) * MvPolynomial.X (Sum.inr 0) ^ (b + 1) := by
  rw [hookSchurPoly_one_one_of_isInHook R (isInHook_one_one_hookShape a b)
    (by simpa only [rowLen_zero_hookShape] using ha),
    rowLen_zero_hookShape, colLen_zero_hookShape ha b, Nat.add_sub_cancel]

/-! ### Hook vanishing, leading hook monomial, and linear independence -/

/-- Hook vanishing: if `¬ μ.IsInHook m n` (i.e., `(m, n) ∈ μ`), then
`μ.hookSchurPoly m n R = 0`. -/
theorem hookSchurPoly_eq_zero_of_not_isInHook {m n : ℕ} (R : Type*) [CommSemiring R]
    {μ : YoungDiagram} (h : ¬ μ.IsInHook m n) :
    μ.hookSchurPoly m n R = 0 := by
  have hmn : (m, n) ∈ μ := not_not.mp (mt isInHook_iff.mpr h)
  rw [hookSchurPoly_def]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  by_cases hcol : τ.transpose.colLen 0 ≤ n
  · have hrow : τ.rowLen 0 ≤ n := by simpa only [colLen_transpose] using hcol
    have hnotτ : ∀ i : ℕ, (i, n) ∉ τ := fun i hm ↦
      not_lt.mpr hrow (mem_iff_lt_rowLen.mp (τ.up_left_mem (Nat.zero_le i) le_rfl hm))
    have hempty : IsEmpty (TauCeti.BoundedSkewSSYT m τ μ) :=
      ⟨fun T ↦ by
        have hmemμ : ∀ i : Fin (m + 1), (i.1, n) ∈ μ := fun i ↦
          μ.up_left_mem (Nat.lt_succ_iff.mp i.2) le_rfl hmn
        have hsdiff : ∀ i : Fin (m + 1), (i.1, n) ∈ μ.cells \ τ.cells := fun i ↦
          Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr (hmemμ i), mt (mem_cells _).mp (hnotτ i.1)⟩
        let f : Fin (m + 1) → Fin m := fun i ↦ ⟨T.1 i.1 n, T.entry_lt (hsdiff i)⟩
        have hstrict : StrictMono f := fun i₁ i₂ hi ↦
          T.1.col_strict hi (hnotτ i₁.1) (hmemμ i₂)
        have hcard := Fintype.card_le_of_injective f hstrict.injective
        simp only [Fintype.card_fin] at hcard
        omega⟩
    have hskew0 : TauCeti.skewSchurPoly m R τ μ = 0 := by
      rw [TauCeti.skewSchurPoly_eq_sum]; simp
    rw [hskew0, map_zero, zero_mul]
  · rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hcol), map_zero, mul_zero]

private def hookTailShiftToSSYT (m n : ℕ) (μ : YoungDiagram)
    (T : TauCeti.BoundedSkewSSYT n (μ.hookTop m).transpose μ.transpose) :
    TauCeti.BoundedSSYT n (μ.hookTail m).transpose :=
  let S : _root_.SemistandardYoungTableau (μ.hookTail m).transpose :=
    { entry := fun i k ↦ T.1 i (k + m)
      row_weak' := fun {i k₁ k₂} hk hc₂ ↦
        T.1.row_weak (Nat.add_lt_add_right hk m)
          (mem_transpose_mk.mpr (mem_hookTail.mp (mem_transpose_mk.mp hc₂)))
      col_strict' := fun {i₁ i₂ k} hi hc₂ ↦
        T.1.col_strict hi
          (fun hm ↦ by
            have hlt : k + m < m := (mem_hookTop.mp (mem_transpose_mk.mp hm)).2
            omega)
          (mem_transpose_mk.mpr (mem_hookTail.mp (mem_transpose_mk.mp hc₂)))
      zeros' := fun {i k} hc ↦
        T.1.zeros fun hm ↦ hc (mem_transpose_mk.mpr (mem_hookTail.mpr (mem_transpose_mk.mp hm))) }
  ⟨S, fun i k hc ↦ T.entry_lt (Finset.mem_sdiff.mpr
    ⟨(mem_cells _).mpr (mem_transpose_mk.mpr (mem_hookTail.mp (mem_transpose_mk.mp hc))),
      fun hm ↦ by
        have hlt : k + m < m := (mem_hookTop.mp (mem_transpose_mk.mp ((mem_cells _).mp hm))).2
        omega⟩)⟩

private def hookTailShiftFromSSYT (m n : ℕ) (μ : YoungDiagram)
    (U : TauCeti.BoundedSSYT n (μ.hookTail m).transpose) :
    TauCeti.BoundedSkewSSYT n (μ.hookTop m).transpose μ.transpose :=
  let S : TauCeti.SkewSemistandardYoungTableau (μ.hookTop m).transpose μ.transpose :=
    { entry := fun i j ↦ if m ≤ j then U.1 i (j - m) else 0
      le := transpose_le_transpose (μ.hookTop_le m)
      row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
        have hm₁ : m ≤ j₁ := by
          by_contra hlt
          exact h₁ (mem_transpose_mk.mpr (mem_hookTop.mpr
            ⟨mem_transpose_mk.mp (μ.transpose.up_left_mem le_rfl hj.le h₂), not_le.mp hlt⟩))
        have hm₂ : m ≤ j₂ := hm₁.trans hj.le
        simp only [hm₁, hm₂, ↓reduceIte]
        have hc₂ : (j₂ - m + m, i) ∈ μ := by
          simpa only [Nat.sub_add_cancel hm₂] using mem_transpose_mk.mp h₂
        exact U.1.row_weak (by omega) (mem_transpose_mk.mpr (mem_hookTail.mpr hc₂))
      col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
        have hmj : m ≤ j := by
          by_contra hlt
          exact h₁ (mem_transpose_mk.mpr (mem_hookTop.mpr
            ⟨mem_transpose_mk.mp (μ.transpose.up_left_mem hi.le le_rfl h₂), not_le.mp hlt⟩))
        simp only [hmj, ↓reduceIte]
        have hc₂ : (j - m + m, i₂) ∈ μ := by
          simpa only [Nat.sub_add_cancel hmj] using mem_transpose_mk.mp h₂
        exact U.1.col_strict hi (mem_transpose_mk.mpr (mem_hookTail.mpr hc₂))
      zeros_inner' := fun {i j} hc ↦ by
        have hlt : j < m := (mem_hookTop.mp (mem_transpose_mk.mp hc)).2
        exact ite_eq_right_iff.mpr fun hmj ↦ absurd hlt (not_lt.mpr hmj)
      zeros' := fun {i j} hc ↦ by
        split_ifs with hmj
        · refine U.1.zeros fun hm ↦ hc (mem_transpose_mk.mpr ?_)
          have hm' : (j - m + m, i) ∈ μ := mem_hookTail.mp (mem_transpose_mk.mp hm)
          simpa only [Nat.sub_add_cancel hmj] using hm'
        · rfl }
  ⟨S, fun i j hc ↦ by
    rcases Finset.mem_sdiff.mp hc with ⟨ho, hni⟩
    have hmj : m ≤ j := by
      by_contra hlt
      exact hni ((mem_cells _).mpr (mem_transpose_mk.mpr (mem_hookTop.mpr
        ⟨mem_transpose_mk.mp ((mem_cells _).mp ho), not_le.mp hlt⟩)))
    change (if m ≤ j then U.1 i (j - m) else 0) < n
    simp only [hmj, ↓reduceIte]
    have ho' : (j - m + m, i) ∈ μ := by
      simpa only [Nat.sub_add_cancel hmj] using mem_transpose_mk.mp ((mem_cells _).mp ho)
    exact U.entry_lt (mem_transpose_mk.mpr (mem_hookTail.mpr ho'))⟩

private def hookTailShiftEquiv (m n : ℕ) (μ : YoungDiagram) :
    TauCeti.BoundedSkewSSYT n (μ.hookTop m).transpose μ.transpose ≃
      TauCeti.BoundedSSYT n (μ.hookTail m).transpose where
  toFun := hookTailShiftToSSYT m n μ
  invFun := hookTailShiftFromSSYT m n μ
  left_inv T := TauCeti.BoundedSkewSSYT.ext fun i j hc ↦ by
    rcases Finset.mem_sdiff.mp hc with ⟨ho, hni⟩
    have hmj : m ≤ j := by
      by_contra hlt
      exact hni ((mem_cells _).mpr (mem_transpose_mk.mpr (mem_hookTop.mpr
        ⟨mem_transpose_mk.mp ((mem_cells _).mp ho), not_le.mp hlt⟩)))
    change (if m ≤ j then T.1 i (j - m + m) else 0) = T.1 i j
    simp [hmj, Nat.sub_add_cancel hmj]
  right_inv U := Subtype.ext (_root_.SemistandardYoungTableau.ext fun i k ↦ by
    change (if m ≤ k + m then U.1 i (k + m - m) else 0) = U.1 i k
    simp)

private lemma weight_hookTailShiftEquiv (m n : ℕ) (μ : YoungDiagram)
    (T : TauCeti.BoundedSkewSSYT n (μ.hookTop m).transpose μ.transpose) :
    (hookTailShiftEquiv m n μ T).weight = T.weight := by
  ext a
  rw [TauCeti.BoundedSSYT.weight_apply, TauCeti.BoundedSkewSSYT.weight_apply,
    SemistandardYoungTableau.content_apply, TauCeti.SkewSemistandardYoungTableau.content_apply]
  refine Finset.card_bij (fun c _ ↦ (c.1, c.2 + m))
    (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ h ↦ by
      rcases c₁ with ⟨i₁, k₁⟩; rcases c₂ with ⟨i₂, k₂⟩
      simp only [Prod.mk.injEq] at h ⊢; omega)
    (fun c hc ↦ ?_)
  · rcases c with ⟨i, k⟩
    rcases Finset.mem_filter.mp hc with ⟨hc_mem, hc_eq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(mem_cells _).mpr (mem_transpose_mk.mpr (mem_hookTail.mp
          (mem_transpose_mk.mp ((mem_cells _).mp hc_mem)))),
        fun hm ↦ by
          have hlt : k + m < m := (mem_hookTop.mp (mem_transpose_mk.mp ((mem_cells _).mp hm))).2
          omega⟩, hc_eq⟩
  · rcases c with ⟨i, j⟩
    rcases Finset.mem_filter.mp hc with ⟨hc_sdiff, hc_eq⟩
    rcases Finset.mem_sdiff.mp hc_sdiff with ⟨ho, hni⟩
    have hmj : m ≤ j := by
      by_contra hlt
      exact hni ((mem_cells _).mpr (mem_transpose_mk.mpr (mem_hookTop.mpr
        ⟨mem_transpose_mk.mp ((mem_cells _).mp ho), not_le.mp hlt⟩)))
    have ho' : (j - m + m, i) ∈ μ := by
      simpa only [Nat.sub_add_cancel hmj] using mem_transpose_mk.mp ((mem_cells _).mp ho)
    have hmem_tail : (i, j - m) ∈ (μ.hookTail m).transpose.cells :=
      (mem_cells _).mpr (mem_transpose_mk.mpr (mem_hookTail.mpr ho'))
    have heq_entry : (hookTailShiftEquiv m n μ T).1 i (j - m) = (a : ℕ) := by
      change T.1 i (j - m + m) = (a : ℕ)
      rwa [Nat.sub_add_cancel hmj]
    exact ⟨(i, j - m), Finset.mem_filter.mpr ⟨hmem_tail, heq_entry⟩,
      Prod.ext rfl (Nat.sub_add_cancel hmj)⟩

/-- Horizontal-shift identity: the skew Schur polynomial of `μ' / (μ.hookTop m)'` equals the
straight Schur polynomial of `(μ.hookTail m)'`. -/
theorem skewSchurPoly_transpose_hookTop (m n : ℕ) (R : Type*) [CommSemiring R]
    (μ : YoungDiagram) :
    TauCeti.skewSchurPoly n R (μ.hookTop m).transpose μ.transpose =
      TauCeti.diagramSchurPoly n R (μ.hookTail m).transpose := by
  rw [TauCeti.skewSchurPoly_eq_sum, TauCeti.diagramSchurPoly_eq_sum,
    ← Equiv.sum_comp (hookTailShiftEquiv m n μ).symm]
  refine Fintype.sum_congr _ _ fun U ↦ ?_
  have hw := weight_hookTailShiftEquiv m n μ ((hookTailShiftEquiv m n μ).symm U)
  rw [Equiv.apply_symm_apply] at hw
  rw [← hw]

/-- The hook exponent vector `μ.hookWeight m n : Fin m ⊕ Fin n →₀ ℕ`, sending `Sum.inl i` to
`(μ.hookTop m).rowLen i = μ.rowLen i` and `Sum.inr j` to
`(μ.hookTail m).transpose.rowLen j = μ.colLen j - m`. -/
noncomputable def hookWeight (m n : ℕ) (μ : YoungDiagram) : Fin m ⊕ Fin n →₀ ℕ :=
  Finsupp.mapDomain Sum.inl (TauCeti.rowLenWeight m (μ.hookTop m)) +
    Finsupp.mapDomain Sum.inr (TauCeti.rowLenWeight n (μ.hookTail m).transpose)

/-- Definitional expansion of `YoungDiagram.hookWeight`. -/
theorem hookWeight_def (m n : ℕ) (μ : YoungDiagram) :
    μ.hookWeight m n =
      Finsupp.mapDomain Sum.inl (TauCeti.rowLenWeight m (μ.hookTop m)) +
        Finsupp.mapDomain Sum.inr (TauCeti.rowLenWeight n (μ.hookTail m).transpose) := by rfl

@[simp, grind =]
theorem hookWeight_inl (m n : ℕ) (μ : YoungDiagram) (i : Fin m) :
    μ.hookWeight m n (Sum.inl i) = μ.rowLen i := by
  rw [hookWeight_def, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_of_notMem_range (f := Sum.inr) _ (Sum.inl i) (by simp), add_zero,
    TauCeti.rowLenWeight_apply, rowLen_hookTop, ite_eq_left_iff.mpr fun h ↦ absurd i.2 h]

@[simp, grind =]
theorem hookWeight_inr (m n : ℕ) (μ : YoungDiagram) (j : Fin n) :
    μ.hookWeight m n (Sum.inr j) = μ.colLen j - m := by
  rw [hookWeight_def, Finsupp.add_apply,
    Finsupp.mapDomain_of_notMem_range (f := Sum.inl) _ (Sum.inr j) (by simp),
    zero_add, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, TauCeti.rowLenWeight_apply,
    rowLen_transpose, colLen_hookTail]

private lemma mapDomain_inl_add_mapDomain_inr_inj {m n : ℕ} {a₁ d₁ : Fin m →₀ ℕ}
    {a₂ d₂ : Fin n →₀ ℕ} :
    Finsupp.mapDomain Sum.inl a₁ + Finsupp.mapDomain Sum.inr a₂ =
        Finsupp.mapDomain Sum.inl d₁ + Finsupp.mapDomain Sum.inr d₂ ↔
      a₁ = d₁ ∧ a₂ = d₂ := by
  refine ⟨fun h ↦ ⟨Finsupp.ext fun i ↦ ?_, Finsupp.ext fun j ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · have hi := DFunLike.congr_fun h (Sum.inl i)
    rw [Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range (f := Sum.inr) a₂ (Sum.inl i) (by simp),
      Finsupp.mapDomain_of_notMem_range (f := Sum.inr) d₂ (Sum.inl i) (by simp),
      add_zero, add_zero] at hi
    exact hi
  · have hj := DFunLike.congr_fun h (Sum.inr j)
    rw [Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.mapDomain_of_notMem_range (f := Sum.inl) a₁ (Sum.inr j) (by simp),
      Finsupp.mapDomain_of_notMem_range (f := Sum.inl) d₁ (Sum.inr j) (by simp),
      zero_add, zero_add,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hj
    exact hj

private lemma coeff_rename_inl_mul_rename_inr {m n : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin m) R) (Q : MvPolynomial (Fin n) R) (d₁ : Fin m →₀ ℕ)
    (d₂ : Fin n →₀ ℕ) :
    (MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q).coeff
        (Finsupp.mapDomain Sum.inl d₁ + Finsupp.mapDomain Sum.inr d₂) =
      P.coeff d₁ * Q.coeff d₂ := by
  let d := Finsupp.mapDomain Sum.inl d₁ + Finsupp.mapDomain Sum.inr d₂
  change MvPolynomial.coeffAddMonoidHom d
      (MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q) =
    MvPolynomial.coeffAddMonoidHom d₁ P * MvPolynomial.coeffAddMonoidHom d₂ Q
  induction P using MvPolynomial.induction_on' with
  | monomial a₁ r₁ =>
    induction Q using MvPolynomial.induction_on' with
    | monomial a₂ r₂ =>
      simp only [coeffAddMonoidHom_apply, d, rename_monomial, MvPolynomial.monomial_mul_monomial,
        coeff_monomial]
      by_cases h₁₂ : a₁ = d₁ ∧ a₂ = d₂
      · rcases h₁₂ with ⟨rfl, rfl⟩; simp
      · have hne : ¬ (Finsupp.mapDomain Sum.inl a₁ + Finsupp.mapDomain Sum.inr a₂ =
            Finsupp.mapDomain Sum.inl d₁ + Finsupp.mapDomain Sum.inr d₂) :=
          mt mapDomain_inl_add_mapDomain_inr_inj.mp h₁₂
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        by_cases h₁ : a₁ = d₁
        · have h₂ : a₂ ≠ d₂ := fun h₂ ↦ h₁₂ ⟨h₁, h₂⟩
          simp [h₁, h₂]
        · simp [h₁]
    | add Q₁ Q₂ hQ₁ hQ₂ =>
      rw [map_add, mul_add, map_add, map_add, mul_add, hQ₁, hQ₂]
  | add P₁ P₂ hP₁ hP₂ =>
    rw [map_add, add_mul, map_add, map_add, add_mul, hP₁, hP₂]

private lemma weight_one_rowLenWeight {N : ℕ} {γ : YoungDiagram} (hγ : γ.colLen 0 ≤ N) :
    (Finsupp.weight 1) (TauCeti.rowLenWeight N γ) = γ.card := by
  rw [Finsupp.weight_apply]
  simp only [smul_eq_mul, Pi.one_apply, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), card_eq_sum_range_rowLen γ hγ,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ γ.rowLen i) N]
  exact Finset.sum_congr rfl fun i _ ↦ TauCeti.rowLenWeight_apply (N := N) (μ := γ) i

private lemma card_eq_and_le_hookTop_of_coeff_rowLenWeight_ne_zero {m : ℕ} {R : Type*}
    [CommSemiring R] {τ μ ν : YoungDiagram} (hτ : τ ≤ μ)
    (hcoeff : (TauCeti.diagramSchurPoly m R τ).coeff
      (TauCeti.rowLenWeight m (ν.hookTop m)) ≠ 0) :
    τ.card = (ν.hookTop m).card ∧ τ ≤ μ.hookTop m := by
  have hcol : τ.colLen 0 ≤ m := by
    by_contra hgt
    rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hgt)] at hcoeff
    exact hcoeff (by simp)
  have hdeg : (Finsupp.weight 1) (TauCeti.rowLenWeight m (ν.hookTop m)) = τ.card :=
    TauCeti.isHomogeneous_diagramSchurPoly hcoeff
  rw [weight_one_rowLenWeight (ν.colLen_zero_hookTop_le m)] at hdeg
  exact ⟨hdeg.symm, le_hookTop_iff.mpr ⟨hτ, hcol⟩⟩

private lemma coeff_hookWeight_eq_zero_of_card_hookTop_lt {m n : ℕ} {R : Type*} [CommSemiring R]
    {μ ν : YoungDiagram} (hlt : (μ.hookTop m).card < (ν.hookTop m).card) :
    (μ.hookSchurPoly m n R).coeff (ν.hookWeight m n) = 0 := by
  rw [hookSchurPoly_eq_sum_diagramSchurPoly_mul_skewSchurPoly_transpose, hookWeight_def,
    MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  rw [coeff_rename_inl_mul_rename_inr]
  by_cases hc : (TauCeti.diagramSchurPoly m R τ).coeff
      (TauCeti.rowLenWeight m (ν.hookTop m)) = 0
  · rw [hc, zero_mul]
  · obtain ⟨hcard, hle⟩ :=
      card_eq_and_le_hookTop_of_coeff_rowLenWeight_ne_zero (mem_subdiagrams.mp hτ) hc
    have hle_card : τ.card ≤ (μ.hookTop m).card :=
      Finset.card_le_card (cells_subset_iff.mpr hle)
    omega

private lemma coeff_hookWeight_of_card_hookTop_eq {m n : ℕ} {R : Type*} [CommSemiring R]
    {μ ν : YoungDiagram} (heq : (μ.hookTop m).card = (ν.hookTop m).card) :
    (μ.hookSchurPoly m n R).coeff (ν.hookWeight m n) =
      (TauCeti.diagramSchurPoly m R (μ.hookTop m)).coeff
          (TauCeti.rowLenWeight m (ν.hookTop m)) *
        (TauCeti.diagramSchurPoly n R (μ.hookTail m).transpose).coeff
          (TauCeti.rowLenWeight n (ν.hookTail m).transpose) := by
  rw [hookSchurPoly_eq_sum_diagramSchurPoly_mul_skewSchurPoly_transpose, hookWeight_def,
    MvPolynomial.coeff_sum, Finset.sum_eq_single (μ.hookTop m)]
  · rw [coeff_rename_inl_mul_rename_inr, skewSchurPoly_transpose_hookTop]
  · intro τ hτ hne
    rw [coeff_rename_inl_mul_rename_inr]
    by_cases hc : (TauCeti.diagramSchurPoly m R τ).coeff
        (TauCeti.rowLenWeight m (ν.hookTop m)) = 0
    · rw [hc, zero_mul]
    · obtain ⟨hcard, hle⟩ :=
        card_eq_and_le_hookTop_of_coeff_rowLenWeight_ne_zero (mem_subdiagrams.mp hτ) hc
      have hle' : (μ.hookTop m).cells.card ≤ τ.cells.card := by
        change (μ.hookTop m).card ≤ τ.card
        omega
      exact absurd (YoungDiagram.ext (Finset.eq_of_subset_of_card_le
        (cells_subset_iff.mpr hle) hle')) hne
  · exact fun hnot ↦ absurd (μ.hookTop_mem_subdiagrams m) hnot

/-- Whenever `μ.IsInHook m n`, the coefficient of `μ.hookWeight m n` in `μ.hookSchurPoly m n R`
equals `1`. -/
theorem coeff_hookWeight_hookSchurPoly_self {m n : ℕ} (R : Type*) [CommSemiring R]
    {μ : YoungDiagram} (h : μ.IsInHook m n) :
    (μ.hookSchurPoly m n R).coeff (μ.hookWeight m n) = 1 := by
  rw [coeff_hookWeight_of_card_hookTop_eq rfl,
    TauCeti.coeff_diagramSchurPoly_rowLenWeight (μ.colLen_zero_hookTop_le m),
    TauCeti.coeff_diagramSchurPoly_rowLenWeight (colLen_zero_transpose_hookTail_le_iff.mpr h),
    mul_one]

/-- Over a nontrivial commutative semiring `R`, `μ.hookSchurPoly m n R ≠ 0` whenever
`μ.IsInHook m n`. -/
theorem hookSchurPoly_ne_zero {m n : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    {μ : YoungDiagram} (h : μ.IsInHook m n) :
    μ.hookSchurPoly m n R ≠ 0 := by
  intro hzero
  have h1 := coeff_hookWeight_hookSchurPoly_self R h
  rw [hzero] at h1
  simp at h1

/-- Exact vanishing characterization of `μ.hookSchurPoly m n R` over a nontrivial commutative
semiring `R`. -/
@[simp]
theorem hookSchurPoly_eq_zero_iff {m n : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]
    {μ : YoungDiagram} :
    μ.hookSchurPoly m n R = 0 ↔ ¬ μ.IsInHook m n :=
  ⟨fun hzero h ↦ hookSchurPoly_ne_zero R h hzero, hookSchurPoly_eq_zero_of_not_isInHook R⟩

private lemma rowLens_le_of_coeff_rowLenWeight_ne_zero {N : ℕ} {R : Type*} [CommSemiring R]
    {α β : YoungDiagram} (hβ : β.colLen 0 ≤ N)
    (h : (TauCeti.diagramSchurPoly N R α).coeff (TauCeti.rowLenWeight N β) ≠ 0) :
    β.rowLens ≤ α.rowLens := by
  by_cases heq : α.rowLens = β.rowLens
  · exact le_of_eq heq.symm
  · refine le_of_lt (List.lex_lt_of_sum_take_le (pos_of_mem_rowLens β) (fun k ↦ ?_) heq)
    by_contra hlt
    refine h (TauCeti.coeff_diagramSchurPoly_eq_zero_of_sum_lt (k := k) ?_)
    rw [TauCeti.mapDomain_rowLenWeight hβ, sum_range_rowLen_eq_card_filter_fst,
      ← sum_take_rowLens_eq_card_filter_fst]
    exact not_le.mp hlt

private abbrev HookLexKey := ℕ ×ₗ List ℕ ×ₗ List ℕ

private def hookLexKey (m : ℕ) (μ : YoungDiagram) : HookLexKey :=
  toLex ((μ.hookTop m).card, toLex ((μ.hookTop m).rowLens, (μ.hookTail m).transpose.rowLens))

private lemma hookLexKey_injective (m : ℕ) : Function.Injective (hookLexKey m) := by
  intro μ ν h
  have h' : (μ.hookTop m).card = (ν.hookTop m).card ∧
      (μ.hookTop m).rowLens = (ν.hookTop m).rowLens ∧
      (μ.hookTail m).transpose.rowLens = (ν.hookTail m).transpose.rowLens := by
    simpa [hookLexKey] using h
  have rowLens_inj : ∀ {α β : YoungDiagram}, α.rowLens = β.rowLens → α = β := fun {α β} hr ↦
    rowLen_injective (funext fun i ↦ by rw [← getD_rowLens, ← getD_rowLens, hr])
  exact hookTop_and_transpose_hookTail_injective (rowLens_inj h'.2.1) (rowLens_inj h'.2.2)

private lemma hookLexKey_le_of_coeff_hookWeight_ne_zero {m n : ℕ} {R : Type*} [CommSemiring R]
    {μ ν : YoungDiagram} (hν : ν.IsInHook m n)
    (h : (μ.hookSchurPoly m n R).coeff (ν.hookWeight m n) ≠ 0) :
    hookLexKey m ν ≤ hookLexKey m μ := by
  rcases lt_trichotomy (ν.hookTop m).card (μ.hookTop m).card with hlt | heq | hgt
  · exact le_of_lt (Prod.Lex.lt_iff.mpr (Or.inl hlt))
  · rw [coeff_hookWeight_of_card_hookTop_eq heq.symm] at h
    have h₁ : (TauCeti.diagramSchurPoly m R (μ.hookTop m)).coeff
        (TauCeti.rowLenWeight m (ν.hookTop m)) ≠ 0 := left_ne_zero_of_mul h
    have h₂ : (TauCeti.diagramSchurPoly n R (μ.hookTail m).transpose).coeff
        (TauCeti.rowLenWeight n (ν.hookTail m).transpose) ≠ 0 := right_ne_zero_of_mul h
    have hle₁ := rowLens_le_of_coeff_rowLenWeight_ne_zero (ν.colLen_zero_hookTop_le m) h₁
    have hle₂ := rowLens_le_of_coeff_rowLenWeight_ne_zero
      (colLen_zero_transpose_hookTail_le_iff.mpr hν) h₂
    rcases lt_or_eq_of_le hle₁ with hlt₁ | heq₁
    · exact le_of_lt (Prod.Lex.lt_iff.mpr
        (Or.inr ⟨heq, Prod.Lex.lt_iff.mpr (Or.inl hlt₁)⟩))
    · rcases lt_or_eq_of_le hle₂ with hlt₂ | heq₂
      · exact le_of_lt (Prod.Lex.lt_iff.mpr
          (Or.inr ⟨heq, Prod.Lex.lt_iff.mpr (Or.inr ⟨heq₁, hlt₂⟩)⟩))
      · exact le_of_eq (by simp [hookLexKey, heq, heq₁, heq₂])
  · exact absurd (coeff_hookWeight_eq_zero_of_card_hookTop_lt hgt) h

/-- Over any commutative ring `R`, the family of hook-Schur polynomials indexed by all Young
diagrams in the `(m, n)`-hook is `R`-linearly independent. -/
theorem linearIndependent_hookSchurPoly_diagram (m n : ℕ) (R : Type*) [CommRing R] :
    LinearIndependent R
      (fun μ : {μ : YoungDiagram // μ.IsInHook m n} ↦ μ.1.hookSchurPoly m n R) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hci
  let t := s.filter fun j ↦ c j ≠ 0
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨ν, hνt, hmax⟩ := t.exists_max_image (fun j ↦ hookLexKey m j.1) ht
  rcases Finset.mem_filter.mp hνt with ⟨hνs, hcν⟩
  have hcoeff := congrArg (MvPolynomial.lcoeff R (ν.1.hookWeight m n)) hsum
  rw [map_zero, map_sum, Finset.sum_eq_single ν] at hcoeff
  · rw [map_smul, lcoeff_apply, coeff_hookWeight_hookSchurPoly_self R ν.2,
      smul_eq_mul, mul_one] at hcoeff
    exact hcν hcoeff
  · intro μ hμs hne
    rw [map_smul, lcoeff_apply, smul_eq_mul]
    by_cases hcμ : c μ = 0
    · rw [hcμ, zero_mul]
    · have hμt : μ ∈ t := Finset.mem_filter.mpr ⟨hμs, hcμ⟩
      by_cases hco : (μ.1.hookSchurPoly m n R).coeff (ν.1.hookWeight m n) = 0
      · rw [hco, mul_zero]
      · have hle := hookLexKey_le_of_coeff_hookWeight_ne_zero ν.2 hco
        have hge := hmax μ hμt
        exact absurd (Subtype.ext (hookLexKey_injective m (le_antisymm hge hle))) hne
  · exact fun hnot ↦ absurd hνs hnot

/-- Over any commutative ring `R`, the degree-`d` hook-Schur polynomials indexed by partitions
`μ : d.Partition` in the `(m, n)`-hook are `R`-linearly independent. -/
theorem linearIndependent_hookSchurPoly (m n d : ℕ) (R : Type*) [CommRing R] :
    LinearIndependent R
      (fun μ : {μ : d.Partition // (ofPartition μ).IsInHook m n} ↦
        (ofPartition μ.1).hookSchurPoly m n R) := by
  change LinearIndependent R
    ((fun ν : {ν : YoungDiagram // ν.IsInHook m n} ↦ ν.1.hookSchurPoly m n R) ∘
      fun μ : {μ : d.Partition // (ofPartition μ).IsInHook m n} ↦ ⟨ofPartition μ.1, μ.2⟩)
  exact (linearIndependent_hookSchurPoly_diagram m n R).comp _
    fun μ₁ μ₂ h ↦ Subtype.ext (ofPartition_injective (congrArg Subtype.val h))

/-- Concrete non-vacuity and separation witness at `(m, n) = (1, 1)` over any nontrivial
commutative semiring `R`: the hook shape `(2, 1)` lies in the `(1, 1)`-hook with nonzero
hook-Schur polynomial `x_0^2 y_0 + x_0 y_0^2`, whereas the `2 × 2` square diagram lies outside the
`(1, 1)`-hook and has vanishing hook-Schur polynomial. -/
theorem exists_hookSchurPoly_separation_witness (R : Type*) [CommSemiring R] [Nontrivial R] :
    (hookShape 2 1).IsInHook 1 1 ∧
      (hookShape 2 1).hookSchurPoly 1 1 R =
        MvPolynomial.X (Sum.inl 0) ^ 2 * MvPolynomial.X (Sum.inr 0) +
          MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) ^ 2 ∧
      (hookShape 2 1).hookSchurPoly 1 1 R ≠ 0 ∧
      ¬ (ofRowLens [2, 2] (by decide)).IsInHook 1 1 ∧
      (ofRowLens [2, 2] (by decide)).hookSchurPoly 1 1 R = 0 := by
  have h21 : (hookShape 2 1).IsInHook 1 1 := isInHook_one_one_hookShape 2 1
  have hsq : ¬ (ofRowLens [2, 2] (by decide)).IsInHook 1 1 := by
    rw [isInHook_iff, not_not, mem_ofRowLens]
    exact ⟨by decide, by decide⟩
  refine ⟨h21, ?_, hookSchurPoly_ne_zero R h21, hsq,
    hookSchurPoly_eq_zero_of_not_isInHook R hsq⟩
  simpa using hookSchurPoly_one_one_hookShape (by decide : 1 ≤ 2) 1 R

end YoungDiagram
