module

public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Positive-(Semi)Definite Hadamard Powers, Hadamard Power Rank, and Horn–Yang Stabilization

This module develops the positive-(semi)definite theory of entrywise Hadamard powers
`Matrix.entrywisePow` ($A^{\circ d}$), defines the Hadamard power rank `Matrix.hadamardPowerRank`,
establishes Gram column-dependence invariance over $\mathbb{R}$, and proves the Horn–Yang (2020)
rank-stabilization and positive-definiteness characterization for real positive-semidefinite
matrices:

1. **Positive-(semi)definite closure under entrywise Hadamard powers** (`[RCLike 𝕜]`):
   - `Matrix.PosSemidef.entrywisePow`: every `d : ℕ` preserves `PosSemidef`.
   - `Matrix.PosDef.entrywisePow`: every `1 ≤ d` preserves `PosDef`.
   - `Matrix.not_posDef_entrywisePow_zero_of_nontrivial` and `Matrix.not_posDef_entrywisePow_zero`:
     sharpness at `d = 0` whenever the index type has at least two elements.
2. **Hadamard power rank and Gram invariance**:
   - `Matrix.hadamardPowerRank` over an arbitrary field `K`, with its API (`hadamardPowerRank_def`,
     `hadamardPowerRank_eq_rank_of_rank_lt_two`, `hadamardPowerRank_le_card`,
     `rank_le_hadamardPowerRank`, `two_le_hadamardPowerRank_of_two_le_rank`,
     `exists_finset_card_eq_hadamardPowerRank`, `hadamardPowerRank_eq_card_of_two_le_kruskalRank`,
     and the universal upper bound `rank_entrywisePow_le_hadamardPowerRank` for `1 ≤ d`).
   - Real Gram column-dependence invariance: `Matrix.linearIndependent_col_transpose_mul_self_iff`,
     `Matrix.kruskalRank_col_transpose_mul_self`, `Matrix.hadamardPowerRank_transpose_mul_self`,
     `Matrix.PosSemidef.kruskalRank_col_eq_gram`, and `Matrix.PosSemidef.hadamardPowerRank_eq_gram`.
3. **Horn–Yang (2020) rank stabilization and positive definiteness criterion** (over `ℝ`):
   - `Matrix.PosSemidef.rank_entrywisePow_eq_hadamardPowerRank`: for `A : Matrix n n ℝ` with
     `A.PosSemidef` and `max (A.hadamardPowerRank - 1) 1 ≤ d`,
     `(A.entrywisePow d).rank = A.hadamardPowerRank`.
   - `Matrix.PosSemidef.two_le_kruskalRank_iff_forall_posDef_entrywisePow`: for `A : Matrix n n ℝ`
     with `A.PosSemidef` and `2 ≤ Fintype.card n`,
     `2 ≤ Module.kruskalRank ℝ A.col ↔ ∀ d : ℕ, Fintype.card n - 1 ≤ d → (A.entrywisePow d).PosDef`.
4. **Concrete non-vacuity and sharpness witnesses** on `Fin 3` and `Fin 2`.

## Main declarations

- `Matrix.PosSemidef.entrywisePow`, `Matrix.PosDef.entrywisePow`,
  `Matrix.not_posDef_entrywisePow_zero_of_nontrivial`, `Matrix.not_posDef_entrywisePow_zero`.
- `Matrix.hadamardPowerRank`, `Matrix.hadamardPowerRank_def`,
  `Matrix.hadamardPowerRank_eq_rank_of_rank_lt_two`, `Matrix.hadamardPowerRank_le_card`,
  `Matrix.rank_le_hadamardPowerRank`, `Matrix.two_le_hadamardPowerRank_of_two_le_rank`,
  `Matrix.two_le_hadamardPowerRank_iff`, `Matrix.hadamardPowerRank_zero`,
  `Matrix.hadamardPowerRank_one`, `Matrix.hadamardPowerRank_eq_zero_iff`,
  `Matrix.hadamardPowerRank_eq_one_iff`, `Matrix.exists_finset_card_eq_hadamardPowerRank`,
  `Matrix.hadamardPowerRank_eq_card_of_two_le_kruskalRank`,
  `Matrix.rank_entrywisePow_le_hadamardPowerRank`.
- `Matrix.linearIndependent_col_transpose_mul_self_iff`,
  `Matrix.linearIndepOn_col_transpose_mul_self_iff`,
  `Matrix.kruskalRank_col_transpose_mul_self`, `Matrix.hadamardPowerRank_transpose_mul_self`,
  `Matrix.PosSemidef.kruskalRank_col_eq_gram`, `Matrix.PosSemidef.hadamardPowerRank_eq_gram`,
  `Matrix.PosSemidef.exists_transpose_mul_self_of_rank_le`.
- `Matrix.PosSemidef.rank_entrywisePow_eq_hadamardPowerRank`,
  `Matrix.PosSemidef.two_le_kruskalRank_iff_forall_posDef_entrywisePow`.
- `Matrix.exists_hornYang_posDef_entrywisePow_fin_three`,
  `Matrix.exists_hornYang_stagnant_rank_fin_three`,
  `Matrix.exists_posDef_not_posDef_entrywisePow_zero_fin_two`.
-/

public section

open scoped ComplexOrder Matrix InnerProductSpace

namespace Matrix

/-! ### 1. Positive-(Semi)Definite Closure under Entrywise Hadamard Powers -/

section PosDefClosure

/-- Entrywise natural-number Hadamard powers preserve positive semidefiniteness over any `RCLike`
scalar field `𝕜`, for every exponent `d : ℕ` (including `d = 0`). -/
theorem PosSemidef.entrywisePow {ι 𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (d : ℕ) : (A.entrywisePow d).PosSemidef := by
  induction d with
  | zero =>
    rw [entrywisePow_zero]
    refine ⟨IsHermitian.ext fun _ _ ↦ by simp, fun x ↦ ?_⟩
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * (Matrix.of fun _ _ : ι ↦ (1 : 𝕜)) i j * xj) =
        star (x.sum fun _ xi ↦ xi) * (x.sum fun _ xj ↦ xj) := by
      calc (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * (Matrix.of fun _ _ : ι ↦ (1 : 𝕜)) i j * xj)
          = ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * x j := by
            simp [Finsupp.sum]
        _ = ∑ i ∈ x.support, star (x i) * ∑ j ∈ x.support, x j := by
            simp only [Finset.mul_sum]
        _ = (∑ i ∈ x.support, star (x i)) * ∑ j ∈ x.support, x j :=
            (Finset.sum_mul _ _ _).symm
        _ = star (x.sum fun _ xi ↦ xi) * (x.sum fun _ xj ↦ xj) := by
            simp [Finsupp.sum, star_sum]
    rw [hsum]
    exact star_mul_self_nonneg _
  | succ k ih =>
    have hmul : A.entrywisePow (k + 1) = A.entrywisePow k ⊙ A := by
      ext i j
      simp [entrywisePow_apply, hadamard_apply, pow_succ]
    rw [hmul]
    exact ih.hadamard hA

/-- Entrywise natural-number Hadamard powers preserve positive definiteness over any `RCLike`
scalar field `𝕜` for every positive exponent `1 ≤ d`. -/
theorem PosDef.entrywisePow {ι 𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜}
    (hA : A.PosDef) {d : ℕ} (hd : 1 ≤ d) : (A.entrywisePow d).PosDef := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero =>
    simpa [entrywisePow_one] using hA
  | succ k ih =>
    have hmul : A.entrywisePow (k + 1 + 1) = A.entrywisePow (k + 1) ⊙ A := by
      ext i j
      simp [entrywisePow_apply, hadamard_apply, pow_succ]
    rw [hmul]
    exact ih.hadamard hA

/-- Sharpness of the `1 ≤ d` hypothesis in `PosDef.entrywisePow`: whenever the index type `ι` is
nontrivial, the zeroth Hadamard power `A.entrywisePow 0` (the all-ones matrix) is never positive
definite. -/
theorem not_posDef_entrywisePow_zero_of_nontrivial {ι 𝕜 : Type*} [Nontrivial ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) : ¬ (A.entrywisePow 0).PosDef := by
  classical
  intro hpd
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let x : ι →₀ 𝕜 := Finsupp.single a 1 - Finsupp.single b 1
  have hx : x ≠ 0 := by
    intro hx0
    have hxa := DFunLike.congr_fun hx0 a
    simp [x, hab.symm] at hxa
  have hpos := hpd.2 hx
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (A.entrywisePow 0) i j * xj) = 0 := by
    have h1 : (x.sum fun _ xi ↦ xi) = 0 := by
      change (Finsupp.single a (1 : 𝕜) - Finsupp.single b 1).sum (fun _ xi ↦ xi) = 0
      rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl, sub_self]
    have hfac : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * (A.entrywisePow 0) i j * xj) =
        star (x.sum fun _ xi ↦ xi) * (x.sum fun _ xj ↦ xj) := by
      calc (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * (A.entrywisePow 0) i j * xj)
          = ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * x j := by
            simp [Finsupp.sum]
        _ = ∑ i ∈ x.support, star (x i) * ∑ j ∈ x.support, x j := by
            simp only [Finset.mul_sum]
        _ = (∑ i ∈ x.support, star (x i)) * ∑ j ∈ x.support, x j :=
            (Finset.sum_mul _ _ _).symm
        _ = star (x.sum fun _ xi ↦ xi) * (x.sum fun _ xj ↦ xj) := by
            simp [Finsupp.sum, star_sum]
    rw [hfac, h1, mul_zero]
  rw [hsum] at hpos
  exact lt_irrefl 0 hpos

/-- Finite-index form of `not_posDef_entrywisePow_zero_of_nontrivial`: when `2 ≤ Fintype.card ι`,
the zeroth Hadamard power `A.entrywisePow 0` is never positive definite. -/
theorem not_posDef_entrywisePow_zero {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (hι : 2 ≤ Fintype.card ι) (A : Matrix ι ι 𝕜) : ¬ (A.entrywisePow 0).PosDef := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact not_posDef_entrywisePow_zero_of_nontrivial A

end PosDefClosure

/-! ### 2. Hadamard Power Rank and Gram Column-Dependence Invariance -/

section HadamardPowerRank

variable {m n K : Type*} [Field K] [Fintype n]

/-- The **Hadamard power rank** $h_A$ of a matrix $A \in M_{m \times n}(K)$: if
$\mathrm{rank}(A) < 2$ then $h_A = \mathrm{rank}(A)$, and otherwise $h_A$ is the largest
cardinality $h$ of a finset $S$ of columns of $A$ that are pairwise $K$-linearly independent. -/
@[expose]
noncomputable def hadamardPowerRank (A : Matrix m n K) : ℕ :=
  if A.rank < 2 then A.rank
  else sSup {h : ℕ | ∃ S : Finset n, S.card = h ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → LinearIndepOn K A.col ({a, b} : Set n)}

/-- Definitional expansion of `Matrix.hadamardPowerRank`. -/
theorem hadamardPowerRank_def (A : Matrix m n K) :
    A.hadamardPowerRank =
      if A.rank < 2 then A.rank
      else sSup {h : ℕ | ∃ S : Finset n, S.card = h ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → LinearIndepOn K A.col ({a, b} : Set n)} :=
  rfl

/-- When `A.rank < 2`, `A.hadamardPowerRank = A.rank`. -/
theorem hadamardPowerRank_eq_rank_of_rank_lt_two {A : Matrix m n K} (hr : A.rank < 2) :
    A.hadamardPowerRank = A.rank := by
  rw [hadamardPowerRank_def]
  simp only [hr, ↓reduceIte]

omit [Fintype n] in
private lemma bddAbove_hadamardPowerRankSet [Finite n] (A : Matrix m n K) :
    BddAbove {h : ℕ | ∃ S : Finset n, S.card = h ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → LinearIndepOn K A.col ({a, b} : Set n)} := by
  let _ := Fintype.ofFinite n
  exact ⟨Fintype.card n, by
    rintro h ⟨S, hS, _⟩
    exact hS ▸ Finset.card_le_univ S⟩

omit [Fintype n] in
private lemma zero_mem_hadamardPowerRankSet (A : Matrix m n K) :
    0 ∈ {h : ℕ | ∃ S : Finset n, S.card = h ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → LinearIndepOn K A.col ({a, b} : Set n)} :=
  ⟨∅, Finset.card_empty, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩

/-- The Hadamard power rank of `A : Matrix m n K` is at most the number of columns
`Fintype.card n`. -/
theorem hadamardPowerRank_le_card (A : Matrix m n K) :
    A.hadamardPowerRank ≤ Fintype.card n := by
  rw [hadamardPowerRank_def]
  split_ifs with hr
  · exact A.rank_le_card_width
  · exact csSup_le ⟨0, zero_mem_hadamardPowerRankSet A⟩ fun h ⟨S, hS, _⟩ ↦
      hS ▸ Finset.card_le_univ S

/-- The Hadamard power rank of `A` is always at least `A.rank`. -/
theorem rank_le_hadamardPowerRank (A : Matrix m n K) :
    A.rank ≤ A.hadamardPowerRank := by
  classical
  by_cases hr : A.rank < 2
  · rw [hadamardPowerRank_eq_rank_of_rank_lt_two hr]
  · rw [hadamardPowerRank_def]
    simp only [hr, ↓reduceIte]
    obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = A.rank := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
        ← A.rank_eq_finrank_span_cols]
    let S : Finset n := Finset.univ.image a
    have hScard : S.card = A.rank := by
      rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hcard]
    have hSli : LinearIndepOn K A.col (S : Set n) := by
      let ψ : ↥(S : Set n) → κ :=
        fun x ↦ Classical.choose (Finset.mem_image.mp (Finset.mem_coe.mp x.2))
      have hψ_spec : ∀ x : ↥(S : Set n), a (ψ x) = x.1 := fun x ↦
        (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp x.2))).2
      have hψ_inj : Function.Injective ψ := fun x y hxy ↦
        Subtype.ext (by rw [← hψ_spec x, ← hψ_spec y, hxy])
      have hcomp : (fun x : ↥(S : Set n) ↦ A.col x.1) = (A.col ∘ a) ∘ ψ := by
        ext x r
        simp [hψ_spec x]
      rw [LinearIndepOn, hcomp]
      exact hli.comp ψ hψ_inj
    refine le_csSup (bddAbove_hadamardPowerRankSet A) ⟨S, hScard, fun a' ha' b' hb' _ ↦ ?_⟩
    exact hSli.mono (Set.pair_subset ha' hb')

/-- When `2 ≤ A.rank`, one also has `2 ≤ A.hadamardPowerRank`. -/
theorem two_le_hadamardPowerRank_of_two_le_rank {A : Matrix m n K} (hr : 2 ≤ A.rank) :
    2 ≤ A.hadamardPowerRank :=
  hr.trans A.rank_le_hadamardPowerRank

/-- Characterization of `2 ≤ A.hadamardPowerRank`: it holds iff `2 ≤ A.rank`. -/
theorem two_le_hadamardPowerRank_iff (A : Matrix m n K) :
    2 ≤ A.hadamardPowerRank ↔ 2 ≤ A.rank := by
  refine ⟨fun h ↦ ?_, two_le_hadamardPowerRank_of_two_le_rank⟩
  by_contra hr
  push Not at hr
  rw [hadamardPowerRank_eq_rank_of_rank_lt_two hr] at h
  omega

/-- The Hadamard power rank of the zero matrix is `0`. -/
@[simp]
theorem hadamardPowerRank_zero : (0 : Matrix m n K).hadamardPowerRank = 0 := by
  rw [hadamardPowerRank_eq_rank_of_rank_lt_two (by simp), Matrix.rank_zero]

/-- The Hadamard power rank of the identity matrix is `Fintype.card n`. -/
@[simp]
theorem hadamardPowerRank_one [DecidableEq n] :
    (1 : Matrix n n K).hadamardPowerRank = Fintype.card n := by
  by_cases hn : Fintype.card n < 2
  · rw [hadamardPowerRank_eq_rank_of_rank_lt_two (by simpa [Matrix.rank_one] using hn),
      Matrix.rank_one]
  · push Not at hn
    refine le_antisymm (hadamardPowerRank_le_card _) ?_
    have hli : LinearIndependent K (1 : Matrix n n K).col :=
      Matrix.linearIndependent_col_iff_isUnit.mpr isUnit_one
    have hhr : (1 : Matrix n n K).hadamardPowerRank =
        sSup {h : ℕ | ∃ S : Finset n, S.card = h ∧
          ∀ a ∈ S, ∀ b ∈ S, a ≠ b → LinearIndepOn K (1 : Matrix n n K).col ({a, b} : Set n)} := by
      have hnot : ¬ (1 : Matrix n n K).rank < 2 := by
        rw [Matrix.rank_one]
        omega
      rw [hadamardPowerRank_def]
      simp only [hnot, ↓reduceIte]
    rw [hhr]
    exact le_csSup (bddAbove_hadamardPowerRankSet (1 : Matrix n n K))
      ⟨Finset.univ, Finset.card_univ, fun a _ b _ _ ↦
        (linearIndepOn_univ_iff.mpr hli).mono (Set.subset_univ _)⟩

/-- `A.hadamardPowerRank = 0` if and only if `A = 0`. -/
theorem hadamardPowerRank_eq_zero_iff (A : Matrix m n K) :
    A.hadamardPowerRank = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hadamardPowerRank_zero⟩
  have hlt : A.rank < 2 := by
    by_contra hge
    push Not at hge
    have := two_le_hadamardPowerRank_of_two_le_rank hge
    omega
  rw [hadamardPowerRank_eq_rank_of_rank_lt_two hlt] at h
  have : Module.Finite K (Submodule.span K (Set.range A.col)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range A.col)
  have hspan : Submodule.span K (Set.range A.col) = ⊥ :=
    Submodule.finrank_eq_zero.mp (A.rank_eq_finrank_span_cols ▸ h)
  ext i j
  have hcol : A.col j = 0 := (Submodule.mem_bot K).mp (hspan ▸ Submodule.subset_span ⟨j, rfl⟩)
  exact congrFun hcol i

/-- `A.hadamardPowerRank = 1` if and only if `A.rank = 1`. -/
theorem hadamardPowerRank_eq_one_iff (A : Matrix m n K) :
    A.hadamardPowerRank = 1 ↔ A.rank = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : A.rank < 2 := by
      by_contra hge
      push Not at hge
      have := two_le_hadamardPowerRank_of_two_le_rank hge
      omega
    rwa [hadamardPowerRank_eq_rank_of_rank_lt_two hlt] at h
  · rw [hadamardPowerRank_eq_rank_of_rank_lt_two (by omega), h]

/-- Existence of a witnessing column finset of cardinality `A.hadamardPowerRank` whose columns are
all nonzero and pairwise linearly independent. -/
theorem exists_finset_card_eq_hadamardPowerRank (A : Matrix m n K) :
    ∃ S : Finset n, S.card = A.hadamardPowerRank ∧
      (∀ a ∈ S, A.col a ≠ 0) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → LinearIndepOn K A.col ({a, b} : Set n) := by
  classical
  by_cases hr : A.rank < 2
  · rw [hadamardPowerRank_eq_rank_of_rank_lt_two hr]
    interval_cases h : A.rank
    · exact ⟨∅, Finset.card_empty, fun _ ha ↦ (Finset.notMem_empty _ ha).elim,
        fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
    · have hne : A ≠ 0 := fun h0 ↦ by simp [h0] at h
      obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hne (Matrix.ext h0)
      have hj : A.col j ≠ 0 := fun hcol ↦ hij (congrFun hcol i)
      refine ⟨{j}, Finset.card_singleton j, fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
      · rw [Finset.mem_singleton.mp ha]; exact hj
      · rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
        exact (hab rfl).elim
  · push Not at hr
    have hmem := Nat.sSup_mem ⟨0, zero_mem_hadamardPowerRankSet A⟩ (bddAbove_hadamardPowerRankSet A)
    have hhr : A.hadamardPowerRank =
        sSup {h : ℕ | ∃ S : Finset n, S.card = h ∧
          ∀ a ∈ S, ∀ b ∈ S, a ≠ b → LinearIndepOn K A.col ({a, b} : Set n)} := by
      rw [hadamardPowerRank_def]
      simp only [not_lt.mpr hr, ↓reduceIte]
    rw [← hhr] at hmem
    obtain ⟨S, hScard, hSli⟩ := hmem
    have h2S : 2 ≤ S.card := hScard.symm ▸ two_le_hadamardPowerRank_of_two_le_rank hr
    refine ⟨S, hScard, fun a ha ha0 ↦ ?_, hSli⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hex : ∃ b ∈ S, a ≠ b := if hax : a = x then ⟨y, hy, hax ▸ hxy⟩ else ⟨x, hx, hax⟩
    obtain ⟨b, hb, hab⟩ := hex
    exact (hSli a ha b hb hab).ne_zero (by simp) ha0

/-- If the columns of `A : Matrix m n K` have Kruskal rank at least `2`, then
`A.hadamardPowerRank = Fintype.card n`. -/
theorem hadamardPowerRank_eq_card_of_two_le_kruskalRank {A : Matrix m n K}
    (hkr : 2 ≤ Module.kruskalRank K A.col) : A.hadamardPowerRank = Fintype.card n := by
  classical
  have h2rank : 2 ≤ A.rank := by
    rw [A.rank_eq_finrank_span_cols]
    exact hkr.trans (Module.kruskalRank_le_finrank_span A.col)
  refine le_antisymm (hadamardPowerRank_le_card A) ?_
  rw [hadamardPowerRank_def]
  simp only [not_lt.mpr h2rank, ↓reduceIte]
  refine le_csSup (bddAbove_hadamardPowerRankSet A) ⟨Finset.univ, Finset.card_univ, ?_⟩
  intro a _ b _ hab
  simpa only [Finset.coe_pair] using Module.linearIndepOn_of_card_le_kruskalRank
    ((Finset.card_pair hab).le.trans hkr)

/-- Universal upper bound on the rank of positive entrywise Hadamard powers over any field `K`:
for every matrix `A : Matrix m n K` and every exponent `1 ≤ d`,
`(A.entrywisePow d).rank ≤ A.hadamardPowerRank`. -/
theorem rank_entrywisePow_le_hadamardPowerRank (A : Matrix m n K) {d : ℕ} (hd : 1 ≤ d) :
    (A.entrywisePow d).rank ≤ A.hadamardPowerRank := by
  classical
  obtain ⟨S, hScard, hSne, hSli⟩ := exists_finset_card_eq_hadamardPowerRank A
  rw [← hScard, Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span K (Set.range (A.entrywisePow d).col) ≤
      Submodule.span K ((A.entrywisePow d).col '' (S : Set n)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj0 : A.col j = 0
    · have hpow0 : (A.entrywisePow d).col j = 0 := by
        ext i
        have hAi : A i j = 0 := congrFun hj0 i
        rw [col_apply, entrywisePow_apply, hAi, zero_pow (by omega : d ≠ 0), Pi.zero_apply]
      rw [hpow0]
      exact Submodule.zero_mem _
    · by_cases hjS : j ∈ S
      · exact Submodule.subset_span ⟨j, hjS, rfl⟩
      · have hex : ∃ s ∈ S, ¬ LinearIndepOn K A.col ({s, j} : Set n) := by
          by_cases hr : A.rank < 2
          · rw [hadamardPowerRank_eq_rank_of_rank_lt_two hr] at hScard
            have hA1 : A.rank = 1 := by
              by_contra hne
              have hA0 : A.rank = 0 := by omega
              have : Module.Finite K (Submodule.span K (Set.range A.col)) :=
                FiniteDimensional.span_of_finite K (Set.finite_range A.col)
              have hbot : Submodule.span K (Set.range A.col) = ⊥ :=
                Submodule.finrank_eq_zero.mp (A.rank_eq_finrank_span_cols ▸ hA0)
              have hj0' : A.col j = 0 :=
                (Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span ⟨j, rfl⟩)
              exact hj0 hj0'
            obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (hScard.trans hA1)
            refine ⟨s, Finset.mem_singleton_self s, fun hli ↦ ?_⟩
            have hhs : s ≠ j := fun h ↦ hjS (h ▸ Finset.mem_singleton_self s)
            have h2 := linearIndependent_iff_card_eq_finrank_span.mp hli
            have hle : Module.finrank K (Submodule.span K (A.col '' ({s, j} : Set n))) ≤ 1 := by
              have : FiniteDimensional K (Submodule.span K (Set.range A.col)) :=
                FiniteDimensional.span_of_finite K (Set.finite_range A.col)
              calc Module.finrank K (Submodule.span K (A.col '' ({s, j} : Set n)))
                  ≤ Module.finrank K (Submodule.span K (Set.range A.col)) :=
                    Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _))
                _ = A.rank := A.rank_eq_finrank_span_cols.symm
                _ = 1 := hA1
            have hcard2 : Fintype.card (({s, j} : Set n)) = 2 := by
              convert (Fintype.card_coe ({s, j} : Finset n)).trans (Finset.card_pair hhs)
              simp
            rw [← Set.image_eq_range, Set.finrank, hcard2] at h2
            omega
          · push Not at hr
            by_contra hall
            push Not at hall
            let S' : Finset n := insert j S
            have hS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → LinearIndepOn K A.col ({a, b} : Set n) := by
              intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | haS <;>
                rcases Finset.mem_insert.mp hb with rfl | hbS
              · exact (hab rfl).elim
              · simpa only [Set.pair_comm] using hall b hbS
              · exact hall a haS
              · exact hSli a haS b hbS hab
            have hmem : S'.card ∈ {h : ℕ | ∃ T : Finset n, T.card = h ∧
                ∀ a ∈ T, ∀ b ∈ T, a ≠ b → LinearIndepOn K A.col ({a, b} : Set n)} :=
              ⟨S', rfl, hS'⟩
            have hhr : A.hadamardPowerRank =
                sSup {h : ℕ | ∃ T : Finset n, T.card = h ∧
                  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → LinearIndepOn K A.col ({a, b} : Set n)} := by
              rw [hadamardPowerRank_def]
              simp only [not_lt.mpr hr, ↓reduceIte]
            have hle := le_csSup (bddAbove_hadamardPowerRankSet A) hmem
            rw [← hhr, Finset.card_insert_of_notMem hjS, hScard] at hle
            omega
        obtain ⟨s, hs, hnli⟩ := hex
        have hsj : s ≠ j := fun h ↦ hjS (h ▸ hs)
        have hmem_span : A.col j ∈ Submodule.span K {A.col s} := by
          rw [LinearIndepOn.pair_iff A.col hsj] at hnli
          push Not at hnli
          obtain ⟨c, e, hce, hne⟩ := hnli
          by_cases he : e = 0
          · have hc : c ≠ 0 := fun hc0 ↦ hne hc0 he
            rw [he, zero_smul, add_zero, smul_eq_zero] at hce
            exact (hSne s hs (hce.resolve_left hc)).elim
          · rw [Submodule.mem_span_singleton]
            refine ⟨-(e⁻¹ * c), ?_⟩
            have h2 := congrArg (e⁻¹ • ·) (eq_neg_of_add_eq_zero_right hce)
            rw [inv_smul_smul₀ he, smul_neg, smul_smul, ← neg_smul] at h2
            exact h2.symm
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
        have hcol_eq : (A.entrywisePow d).col j = c ^ d • (A.entrywisePow d).col s := by
          ext i
          have hi : A i j = c * A i s := by
            simpa [smul_eq_mul, mul_comm] using congrFun hc.symm i
          simp [entrywisePow_apply, hi, mul_pow, smul_eq_mul]
        rw [hcol_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  have hfin : FiniteDimensional K (Submodule.span K ((A.entrywisePow d).col '' (S : Set n))) :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet S).image _)
  refine (Submodule.finrank_mono hspan).trans ?_
  rw [Set.image_eq_range]
  simpa only [Set.finrank, Finset.coe_sort_coe, Fintype.card_coe] using
    finrank_range_le_card (R := K) (fun a : S ↦ (A.entrywisePow d).col a.1)

end HadamardPowerRank

/-! ### 3. Gram Column-Dependence Invariance over `ℝ` -/

section GramInvariance

private lemma sum_smul_col_transpose_mul_self_eq_zero_iff {m n κ : Type*} [Fintype m]
    (B : Matrix m n ℝ) (f : κ → n) (s : Finset κ) (g : κ → ℝ) :
    ∑ i ∈ s, g i • (Bᵀ * B).col (f i) = 0 ↔ ∑ i ∈ s, g i • B.col (f i) = 0 := by
  constructor
  · intro hv
    have hsq : ∑ r : m, (∑ i ∈ s, g i * B r (f i)) ^ 2 = 0 := by
      have hquad : ∑ j ∈ s, g j * (∑ i ∈ s, g i • (Bᵀ * B).col (f i)) (f j) = 0 := by
        rw [hv]
        simp
      have hid : (∑ j ∈ s, g j * (∑ i ∈ s, g i • (Bᵀ * B).col (f i)) (f j)) =
          ∑ r : m, (∑ i ∈ s, g i * B r (f i)) ^ 2 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, Matrix.mul_apply,
          transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := s) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      linarith
    have hcoord := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hsq
    ext r
    have hr := sq_eq_zero_iff.mp (hcoord r (Finset.mem_univ r))
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hr
  · intro hx
    ext k
    have hsum_eq : (∑ i ∈ s, g i • (Bᵀ * B).col (f i)) k =
        ∑ r : m, B r k * (∑ i ∈ s, g i • B.col (f i)) r := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, Matrix.mul_apply,
        transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, hx]
    simp

/-- Over `ℝ`, a family of columns of a Gram matrix `Bᵀ * B` is linearly independent if and only
if the corresponding columns of `B` are linearly independent. -/
theorem linearIndependent_col_transpose_mul_self_iff {m n κ : Type*} [Fintype m]
    (B : Matrix m n ℝ) (f : κ → n) :
    LinearIndependent ℝ ((Bᵀ * B).col ∘ f) ↔ LinearIndependent ℝ (B.col ∘ f) := by
  rw [linearIndependent_iff', linearIndependent_iff']
  refine forall_congr' fun s ↦ forall_congr' fun g ↦ ?_
  simp only [Function.comp_apply, sum_smul_col_transpose_mul_self_eq_zero_iff]

/-- Set-indexed `LinearIndepOn` invariance for columns of a real Gram matrix `Bᵀ * B`. -/
theorem linearIndepOn_col_transpose_mul_self_iff {m n : Type*} [Fintype m]
    (B : Matrix m n ℝ) (S : Set n) :
    LinearIndepOn ℝ (Bᵀ * B).col S ↔ LinearIndepOn ℝ B.col S :=
  linearIndependent_col_transpose_mul_self_iff B (Subtype.val : S → n)

/-- Over `ℝ`, the Kruskal rank of the columns of a Gram matrix `Bᵀ * B` equals the Kruskal
rank of the columns of `B`. -/
theorem kruskalRank_col_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    Module.kruskalRank ℝ (Bᵀ * B).col = Module.kruskalRank ℝ B.col := by
  simp only [Module.kruskalRank_def, linearIndepOn_col_transpose_mul_self_iff]

/-- Over `ℝ`, the Hadamard power rank of a Gram matrix `Bᵀ * B` equals the Hadamard power
rank of `B`. -/
theorem hadamardPowerRank_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    (Bᵀ * B).hadamardPowerRank = B.hadamardPowerRank := by
  simp only [hadamardPowerRank_def, Matrix.rank_transpose_mul_self,
    linearIndepOn_col_transpose_mul_self_iff]

/-- Over `ℝ`, the Kruskal rank of the columns of a Gram matrix `A = Bᵀ * B` equals the Kruskal
rank of the columns of `B`. -/
theorem PosSemidef.kruskalRank_col_eq_gram {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hAB : A = Bᵀ * B) :
    Module.kruskalRank ℝ A.col = Module.kruskalRank ℝ B.col := by
  subst hAB
  exact kruskalRank_col_transpose_mul_self B

/-- Over `ℝ`, the Hadamard power rank of a Gram matrix `A = Bᵀ * B` equals the Hadamard power
rank of `B`. -/
theorem PosSemidef.hadamardPowerRank_eq_gram {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hAB : A = Bᵀ * B) :
    A.hadamardPowerRank = B.hadamardPowerRank := by
  subst hAB
  exact hadamardPowerRank_transpose_mul_self B

/-- Real Gram factorization with rank control: if `A : Matrix n n ℝ` is positive semidefinite and
`A.rank ≤ Fintype.card m`, then `A = Bᵀ * B` for some `B : Matrix m n ℝ`. -/
theorem PosSemidef.exists_transpose_mul_self_of_rank_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (hr : A.rank ≤ Fintype.card m) :
    ∃ B : Matrix m n ℝ, A = Bᵀ * B := by
  obtain ⟨B, hB⟩ := hA.exists_eq_conjTranspose_mul_self_of_rank_le hr
  refine ⟨B, ?_⟩
  simpa [conjTranspose_eq_transpose_of_trivial] using hB

end GramInvariance

/-! ### 4. Horn–Yang (2020) Rank Stabilization and Positive Definiteness Criterion -/

section HornYang

private def khatriRaoPow {m n : Type*} (B : Matrix m n ℝ) (d : ℕ) :
    Matrix (Fin d → m) n ℝ :=
  Matrix.of fun α j ↦ ∏ k : Fin d, B (α k) j

private lemma transpose_khatriRaoPow_mul_self {m n : Type*} [Fintype m]
    (B : Matrix m n ℝ) (d : ℕ) :
    (khatriRaoPow B d)ᵀ * khatriRaoPow B d = (Bᵀ * B).entrywisePow d := by
  classical
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, khatriRaoPow, Matrix.of_apply, entrywisePow_apply]
  have hpow : (∑ r : m, B r i * B r j) ^ d =
      ∑ α : Fin d → m, ∏ k : Fin d, (B (α k) i * B (α k) j) := by
    simpa only [Fintype.piFinset_univ] using
      Finset.sum_pow' (Finset.univ : Finset m) (fun r ↦ B r i * B r j) d
  rw [hpow]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.prod_mul_distrib]

private lemma linearIndependent_khatriRaoPow_col {m ι : Type*} [Finite m] [Fintype ι]
    {u : ι → (m → ℝ)} (hu0 : ∀ i, u i ≠ 0)
    (huncol : ∀ i j, i ≠ j → u i ∉ Submodule.span ℝ {u j})
    {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    LinearIndependent ℝ (fun i (α : Fin d → m) ↦ ∏ k : Fin d, u i (α k)) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact linearIndependent_empty_type
  let w : ι → EuclideanSpace ℝ m := fun i ↦ WithLp.toLp 2 (u i)
  have hw0 : ∀ i, w i ≠ 0 := fun i h ↦ hu0 i (by
    ext r
    have hr := congrFun (congrArg WithLp.ofLp h) r
    simpa [w] using hr)
  obtain ⟨a, ha⟩ := InnerProductSpace.exists_forall_inner_ne_zero hw0
  let aVec : m → ℝ := a.ofLp
  have haDot : ∀ i : ι, aVec ⬝ᵥ u i ≠ 0 := by
    intro i h0
    apply ha i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [w, aVec, dotProduct_comm] using h0
  let P := {p : ι × ι // p.1 ≠ p.2}
  let wtilde : ι → EuclideanSpace ℝ m := fun i ↦ (aVec ⬝ᵥ u i)⁻¹ • w i
  have hP0 : ∀ p : P, wtilde p.1.1 - wtilde p.1.2 ≠ 0 := by
    intro ⟨⟨i, j⟩, hij⟩ h0
    have heq : wtilde i = wtilde j := sub_eq_zero.mp h0
    have hvec : (aVec ⬝ᵥ u i)⁻¹ • u i = (aVec ⬝ᵥ u j)⁻¹ • u j := by
      ext r
      have hr := congrFun (congrArg WithLp.ofLp heq) r
      simpa [wtilde, w] using hr
    apply huncol i j hij
    rw [Submodule.mem_span_singleton]
    refine ⟨(aVec ⬝ᵥ u i) * (aVec ⬝ᵥ u j)⁻¹, ?_⟩
    have hscaled := congrArg ((aVec ⬝ᵥ u i) • ·) hvec
    rw [smul_smul, mul_inv_cancel₀ (haDot i), one_smul, smul_smul] at hscaled
    exact hscaled.symm
  obtain ⟨b, hb⟩ := InnerProductSpace.exists_forall_inner_ne_zero hP0
  let bVec : m → ℝ := b.ofLp
  let t : ι → ℝ := fun i ↦ (bVec ⬝ᵥ u i) / (aVec ⬝ᵥ u i)
  have ht_inj : Function.Injective t := by
    intro i j hij
    by_contra hne
    have hinner : ∀ x : ι, ⟪wtilde x, b⟫_ℝ = t x := fun x ↦ by
      change ⟪(aVec ⬝ᵥ u x)⁻¹ • w x, b⟫_ℝ = t x
      rw [inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp [w, bVec, t, div_eq_inv_mul]
    have hsub : ⟪wtilde i - wtilde j, b⟫_ℝ = 0 := by
      rw [inner_sub_left, hinner i, hinner j, hij, sub_self]
    exact hb ⟨(i, j), hne⟩ hsub
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let h := Fintype.card ι
  have hvan : ∀ k : Fin h, ∑ i : ι, (c i * (aVec ⬝ᵥ u i) ^ d) * (t i) ^ (k : ℕ) = 0 := by
    intro k
    have hk_le : (k : ℕ) ≤ d := by
      have hk_lt : (k : ℕ) < h := k.isLt
      omega
    let φ : (Fin d → m) → ℝ := fun α ↦
      ∏ r : Fin d, if (r : ℕ) < (k : ℕ) then bVec (α r) else aVec (α r)
    have h0 : ∑ α : Fin d → m, φ α * (∑ i : ι, c i * ∏ r : Fin d, u i (α r)) = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hα := congrFun hc α
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hα
      simp [hα]
    have hswap : (∑ α : Fin d → m, φ α * (∑ i : ι, c i * ∏ r : Fin d, u i (α r))) =
        ∑ i : ι, (c i * (aVec ⬝ᵥ u i) ^ d) * (t i) ^ (k : ℕ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : (∑ α : Fin d → m, φ α * (c i * ∏ r : Fin d, u i (α r))) =
          c i * ∑ α : Fin d → m, ∏ r : Fin d,
            ((if (r : ℕ) < (k : ℕ) then bVec (α r) else aVec (α r)) * u i (α r)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp [φ]
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
      rw [hterm]
      have hprod_sum : (∑ α : Fin d → m, ∏ r : Fin d,
            ((if (r : ℕ) < (k : ℕ) then bVec (α r) else aVec (α r)) * u i (α r))) =
          ∏ r : Fin d, ∑ x : m,
            ((if (r : ℕ) < (k : ℕ) then bVec x else aVec x) * u i x) :=
        (Fintype.prod_sum (κ := fun _ : Fin d ↦ m) fun r x ↦
          (if (r : ℕ) < (k : ℕ) then bVec x else aVec x) * u i x).symm
      rw [hprod_sum]
      have hfactor : ∀ r : Fin d,
          (∑ x : m, (if (r : ℕ) < (k : ℕ) then bVec x else aVec x) * u i x) =
            if (r : ℕ) < (k : ℕ) then bVec ⬝ᵥ u i else aVec ⬝ᵥ u i := by
        intro r
        by_cases hr : (r : ℕ) < (k : ℕ) <;> simp [hr, dotProduct]
      simp_rw [hfactor, Finset.prod_ite, Finset.prod_const]
      have hcard_lt : (Finset.univ.filter fun r : Fin d ↦ (r : ℕ) < (k : ℕ)).card = (k : ℕ) := by
        have himg : (Finset.univ.filter fun r : Fin d ↦ (r : ℕ) < (k : ℕ)) =
            (Finset.univ : Finset (Fin k)).image (Fin.castLE hk_le) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hr
            exact ⟨⟨r.1, hr⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩
            exact j.isLt
        rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk_le), Finset.card_univ,
          Fintype.card_fin]
      have hcard_nlt :
          (Finset.univ.filter fun r : Fin d ↦ ¬ (r : ℕ) < (k : ℕ)).card = d - (k : ℕ) := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin d))) (p := fun r : Fin d ↦ (r : ℕ) < (k : ℕ))
        rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at hpart
        omega
      rw [hcard_lt, hcard_nlt]
      have hpow_eq : (bVec ⬝ᵥ u i) ^ (k : ℕ) * (aVec ⬝ᵥ u i) ^ (d - (k : ℕ)) =
          (aVec ⬝ᵥ u i) ^ d * (t i) ^ (k : ℕ) := by
        have hmul : (aVec ⬝ᵥ u i) ^ (k : ℕ) * (t i) ^ (k : ℕ) = (bVec ⬝ᵥ u i) ^ (k : ℕ) := by
          dsimp [t]
          rw [← mul_pow, mul_div_cancel₀ _ (haDot i)]
        calc (bVec ⬝ᵥ u i) ^ (k : ℕ) * (aVec ⬝ᵥ u i) ^ (d - (k : ℕ))
            = (aVec ⬝ᵥ u i) ^ (k : ℕ) * (aVec ⬝ᵥ u i) ^ (d - (k : ℕ)) * (t i) ^ (k : ℕ) := by
              rw [← hmul]; ring
          _ = (aVec ⬝ᵥ u i) ^ d * (t i) ^ (k : ℕ) := by
              rw [← pow_add, Nat.add_sub_cancel' hk_le]
      rw [hpow_eq]
      ring
    rw [← hswap, h0]
  let e : Fin h ≃ ι := (Fintype.equivFin ι).symm
  have hlin := TauCeti.linearIndependent_vandermondeVec (K := ℝ) (ht_inj.comp e.injective)
  rw [Fintype.linearIndependent_iff] at hlin
  have hsum_van : ∑ j : Fin h, (c (e j) * (aVec ⬝ᵥ u (e j)) ^ d) •
      TauCeti.vandermondeVec h (t (e j)) = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TauCeti.vandermondeVec_apply,
      Pi.zero_apply]
    rw [← hvan k]
    exact Fintype.sum_equiv e _ (fun i ↦ (c i * (aVec ⬝ᵥ u i) ^ d) * (t i) ^ (k : ℕ))
      fun _ ↦ rfl
  have hcoeff := hlin (fun j ↦ c (e j) * (aVec ⬝ᵥ u (e j)) ^ d) hsum_van
  intro i
  have hi := hcoeff (e.symm i)
  simp only [Equiv.apply_symm_apply, mul_eq_zero] at hi
  exact hi.resolve_right (pow_ne_zero _ (haDot i))

/-- **Horn–Yang theorem (rank stabilization, 2020)**: for any real positive-semidefinite matrix
`A : Matrix n n ℝ`, once `d ≥ max (A.hadamardPowerRank - 1) 1`, the rank of the `d`-th entrywise
Hadamard power stabilizes at the Hadamard power rank:
`(A.entrywisePow d).rank = A.hadamardPowerRank`. -/
theorem PosSemidef.rank_entrywisePow_eq_hadamardPowerRank {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {d : ℕ}
    (hd : max (A.hadamardPowerRank - 1) 1 ≤ d) :
    (A.entrywisePow d).rank = A.hadamardPowerRank := by
  classical
  have hd1 : 1 ≤ d := (le_max_right _ _).trans hd
  refine le_antisymm (A.rank_entrywisePow_le_hadamardPowerRank hd1) ?_
  by_cases h0 : A.hadamardPowerRank = 0
  · rw [h0]; exact Nat.zero_le _
  by_cases h1 : A.hadamardPowerRank = 1
  · rw [h1]
    have hAne : A ≠ 0 := fun h ↦ by simp [h] at h1
    obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hAne (Matrix.ext hall)
    have hpow_ne : A.entrywisePow d ≠ 0 := fun h ↦ by
      have h0' : (A.entrywisePow d) i j = 0 := congrFun (congrFun h i) j
      rw [entrywisePow_apply, pow_eq_zero_iff (by omega : d ≠ 0)] at h0'
      exact hij h0'
    by_contra hr0
    have hrz : (A.entrywisePow d).rank = 0 := by omega
    have : Module.Finite ℝ (Submodule.span ℝ (Set.range (A.entrywisePow d).col)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hbot : Submodule.span ℝ (Set.range (A.entrywisePow d).col) = ⊥ :=
      Submodule.finrank_eq_zero.mp ((A.entrywisePow d).rank_eq_finrank_span_cols ▸ hrz)
    have hcol : ∀ k, (A.entrywisePow d).col k = 0 := fun k ↦
      (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span ⟨k, rfl⟩)
    exact hpow_ne (Matrix.ext fun i' j' ↦ congrFun (hcol j') i')
  have h2 : 2 ≤ A.hadamardPowerRank := by omega
  obtain ⟨S, hScard, hSne, hSli⟩ := A.exists_finset_card_eq_hadamardPowerRank
  obtain ⟨B, hAB⟩ := hA.exists_transpose_mul_self_of_rank_le (m := Fin A.rank) (by simp)
  have hBu0 : ∀ a : S, B.col a.1 ≠ 0 := fun a ha0 ↦ by
    have hAcol : A.col a.1 = 0 := by
      ext i
      rw [col_apply, hAB, Matrix.mul_apply, Pi.zero_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by
        have har : B r a.1 = 0 := congrFun ha0 r
        rw [har, mul_zero]
    exact hSne a.1 a.2 hAcol
  have hBuncol : ∀ a b : S, a ≠ b → B.col a.1 ∉ Submodule.span ℝ {B.col b.1} := by
    intro a b hab hmem
    have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hliA : LinearIndepOn ℝ A.col ({a.1, b.1} : Set n) := hSli a.1 a.2 b.1 b.2 hab'
    rw [hAB, linearIndepOn_col_transpose_mul_self_iff] at hliA
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact one_ne_zero ((LinearIndepOn.pair_iff B.col hab').mp hliA 1 (-c)
      (by rw [one_smul, neg_smul, hc, add_neg_cancel])).1
  have hS_d : Fintype.card S - 1 ≤ d := by
    rw [Fintype.card_coe, hScard]
    exact (le_max_left _ _).trans hd
  have hli_KR : LinearIndependent ℝ (fun a : S ↦ (khatriRaoPow B d).col a.1) := by
    exact linearIndependent_khatriRaoPow_col hBu0 hBuncol hS_d
  have hli_pow : LinearIndependent ℝ (fun a : S ↦ (A.entrywisePow d).col a.1) := by
    have hgram : A.entrywisePow d = (khatriRaoPow B d)ᵀ * khatriRaoPow B d := by
      rw [transpose_khatriRaoPow_mul_self, ← hAB]
    rw [hgram]
    exact (linearIndependent_col_transpose_mul_self_iff (khatriRaoPow B d) Subtype.val).mpr hli_KR
  rw [← hScard, ← Fintype.card_coe S, Matrix.rank_eq_finrank_span_cols]
  have hdim : Fintype.card S =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun a : S ↦ (A.entrywisePow d).col a.1)) := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli_pow, Set.finrank]
  rw [hdim]
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (A.entrywisePow d).col)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨a.1, rfl⟩))

/-- **Horn–Yang theorem (positive-definiteness criterion, 2020)**: for a real
positive-semidefinite matrix `A : Matrix n n ℝ` with `2 ≤ Fintype.card n`, the columns of `A` have
Kruskal rank at least `2` if and only if `A.entrywisePow d` is positive definite for every
`d ≥ Fintype.card n - 1`. -/
theorem PosSemidef.two_le_kruskalRank_iff_forall_posDef_entrywisePow {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (hn : 2 ≤ Fintype.card n) :
    2 ≤ Module.kruskalRank ℝ A.col ↔
      ∀ d : ℕ, Fintype.card n - 1 ≤ d → (A.entrywisePow d).PosDef := by
  classical
  constructor
  · intro hkr d hd
    have hhr : A.hadamardPowerRank = Fintype.card n :=
      hadamardPowerRank_eq_card_of_two_le_kruskalRank hkr
    have hmax : max (A.hadamardPowerRank - 1) 1 ≤ d := by
      rw [hhr]
      exact max_le hd (by omega)
    have hrank : (A.entrywisePow d).rank = Fintype.card n := by
      rw [hA.rank_entrywisePow_eq_hadamardPowerRank hmax, hhr]
    have hinj : Function.Injective (A.entrywisePow d).mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective (A.entrywisePow d)).mp hrank
    have hli : LinearIndependent ℝ (A.entrywisePow d).col :=
      Matrix.mulVec_injective_iff.mp hinj
    have hisUnit : IsUnit (A.entrywisePow d) :=
      Matrix.linearIndependent_col_iff_isUnit.mp hli
    exact (Matrix.PosSemidef.entrywisePow hA d).posDef_iff_isUnit.mpr hisUnit
  · intro hpd
    let d₀ := Fintype.card n - 1
    have hd₀_1 : 1 ≤ d₀ := by omega
    have hpd₀ : (A.entrywisePow d₀).PosDef := hpd d₀ le_rfl
    have hli : LinearIndependent ℝ (A.entrywisePow d₀).col :=
      Matrix.linearIndependent_col_iff_isUnit.mpr hpd₀.isUnit
    rw [Module.two_le_kruskalRank_iff hn]
    refine ⟨fun a ha0 ↦ ?_, fun a b hab hmem ↦ ?_⟩
    · have hpow0 : (A.entrywisePow d₀).col a = 0 := by
        ext i
        have hAi : A i a = 0 := congrFun ha0 i
        rw [col_apply, entrywisePow_apply, hAi, zero_pow (by omega : d₀ ≠ 0), Pi.zero_apply]
      exact hli.ne_zero a hpow0
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hpow_col : (A.entrywisePow d₀).col a = c ^ d₀ • (A.entrywisePow d₀).col b := by
        ext i
        have hi : A i a = c * A i b := by
          simpa [smul_eq_mul, mul_comm] using congrFun hc.symm i
        simp [entrywisePow_apply, hi, mul_pow, smul_eq_mul]
      have hpair : LinearIndepOn ℝ (A.entrywisePow d₀).col ({a, b} : Set n) :=
        (linearIndepOn_univ_iff.mpr hli).mono (Set.subset_univ _)
      exact one_ne_zero ((LinearIndepOn.pair_iff (A.entrywisePow d₀).col hab).mp hpair 1 (-(c ^ d₀))
        (by rw [one_smul, neg_smul, hpow_col, add_neg_cancel])).1

end HornYang

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def hornYangPositiveFactor : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, _ => 1
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 2

/-- Positive Horn–Yang `Fin 3` witness: there exists a `3 × 3` real positive-semidefinite
matrix `A` of rank `2` (hence not positive definite at `d = 1`) with `A.hadamardPowerRank = 3`
such that `A.entrywisePow d` is positive definite for every `2 ≤ d`. -/
theorem exists_hornYang_posDef_entrywisePow_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.PosSemidef ∧
        A.rank = 2 ∧
        A.hadamardPowerRank = 3 ∧
        ¬ A.PosDef ∧
        ∀ d : ℕ, 2 ≤ d → (A.entrywisePow d).PosDef := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := hornYangPositiveFactorᵀ * hornYangPositiveFactor
  have hpsd : A.PosSemidef := by
    simpa [A, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self hornYangPositiveFactor
  have hrankF : hornYangPositiveFactor.rank = 2 := by
    refine le_antisymm hornYangPositiveFactor.rank_le_height ?_
    let f : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
    let g : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
    have hdet : (hornYangPositiveFactor.submatrix f g).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [hornYangPositiveFactor, f, g]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨f, g, hdet⟩
  have hrank : A.rank = 2 := by
    rw [show A = hornYangPositiveFactorᵀ * hornYangPositiveFactor from rfl,
      Matrix.rank_transpose_mul_self, hrankF]
  have hkrF : 2 ≤ Module.kruskalRank ℝ hornYangPositiveFactor.col := by
    rw [Module.two_le_kruskalRank_iff (by decide)]
    refine ⟨fun j hj ↦ ?_, fun a b hab hmem ↦ ?_⟩
    · fin_cases j <;>
        [have := congrFun hj 0; have := congrFun hj 0; have := congrFun hj 0] <;>
        simp [hornYangPositiveFactor] at this
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have h0 : hornYangPositiveFactor 0 a = c * hornYangPositiveFactor 0 b := by
        simpa [smul_eq_mul, mul_comm] using congrFun hc.symm 0
      have h1 : hornYangPositiveFactor 1 a = c * hornYangPositiveFactor 1 b := by
        simpa [smul_eq_mul, mul_comm] using congrFun hc.symm 1
      fin_cases a <;> fin_cases b <;>
        simp [hornYangPositiveFactor] at hab h0 h1 <;> linarith
  have hkr : 2 ≤ Module.kruskalRank ℝ A.col := by
    dsimp only [A]
    rwa [kruskalRank_col_transpose_mul_self]
  have hhr : A.hadamardPowerRank = 3 := by
    simpa using hadamardPowerRank_eq_card_of_two_le_kruskalRank hkr
  have hnotpd : ¬ A.PosDef := fun hpd ↦ by
    have h3 : A.rank = 3 := by
      simpa using Matrix.rank_of_isUnit _ hpd.isUnit
    omega
  have hpd : ∀ d : ℕ, 2 ≤ d → (A.entrywisePow d).PosDef := by
    intro d hd
    exact (hpsd.two_le_kruskalRank_iff_forall_posDef_entrywisePow (by decide)).mp hkr d
      (by simpa using hd)
  exact ⟨A, hpsd, hrank, hhr, hnotpd, hpd⟩

private def hornYangStagnantFactor : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 0

/-- Sharpness Horn–Yang `Fin 3` witness: there exists a `3 × 3` real positive-semidefinite
matrix `A` with `A.rank = 2` and `A.hadamardPowerRank = 2` whose entrywise Hadamard powers
`A.entrywisePow d` stay of rank `2` and singular for every `1 ≤ d`. -/
theorem exists_hornYang_stagnant_rank_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.PosSemidef ∧
        A.rank = 2 ∧
        A.hadamardPowerRank = 2 ∧
        ∀ d : ℕ, 1 ≤ d → (A.entrywisePow d).rank = 2 ∧ ¬ (A.entrywisePow d).PosDef := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := hornYangStagnantFactorᵀ * hornYangStagnantFactor
  have hpsd : A.PosSemidef := by
    simpa [A, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self hornYangStagnantFactor
  have hrankF : hornYangStagnantFactor.rank = 2 := by
    refine le_antisymm hornYangStagnantFactor.rank_le_height ?_
    let f : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
    let g : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
    have hdet : (hornYangStagnantFactor.submatrix f g).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [hornYangStagnantFactor, f, g]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨f, g, hdet⟩
  have hrank : A.rank = 2 := by
    rw [show A = hornYangStagnantFactorᵀ * hornYangStagnantFactor from rfl,
      Matrix.rank_transpose_mul_self, hrankF]
  have hcol2 : hornYangStagnantFactor.col 2 = (2 : ℝ) • hornYangStagnantFactor.col 0 := by
    ext i
    fin_cases i <;> simp [hornYangStagnantFactor, smul_eq_mul]
  have hhrF : hornYangStagnantFactor.hadamardPowerRank = 2 := by
    refine le_antisymm ?_ (two_le_hadamardPowerRank_of_two_le_rank (by omega))
    rw [hadamardPowerRank_def]
    simp only [show ¬ hornYangStagnantFactor.rank < 2 by omega, ↓reduceIte]
    refine csSup_le ⟨0, zero_mem_hadamardPowerRankSet hornYangStagnantFactor⟩ ?_
    rintro h ⟨S, rfl, hS⟩
    by_contra hlt
    push Not at hlt
    have hS3 : S.card = 3 := le_antisymm (Finset.card_le_univ S) (by omega)
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS3)
    have h0S : (0 : Fin 3) ∈ S := hSuniv ▸ Finset.mem_univ 0
    have h2S : (2 : Fin 3) ∈ S := hSuniv ▸ Finset.mem_univ 2
    have hli := hS 2 h2S 0 h0S (by decide)
    exact one_ne_zero ((LinearIndepOn.pair_iff hornYangStagnantFactor.col (by decide)).mp hli
      1 (-2) (by rw [one_smul, neg_smul, hcol2, add_neg_cancel])).1
  have hhr : A.hadamardPowerRank = 2 := by
    dsimp only [A]
    rw [hadamardPowerRank_transpose_mul_self, hhrF]
  have hpow : ∀ d : ℕ, 1 ≤ d →
      (A.entrywisePow d).rank = 2 ∧ ¬ (A.entrywisePow d).PosDef := by
    intro d hd
    have hrd : (A.entrywisePow d).rank = 2 := by
      rw [hpsd.rank_entrywisePow_eq_hadamardPowerRank (by rw [hhr]; exact max_le hd hd), hhr]
    refine ⟨hrd, fun hpd ↦ ?_⟩
    have h3 : (A.entrywisePow d).rank = 3 := by
      simpa using Matrix.rank_of_isUnit _ hpd.isUnit
    omega
  exact ⟨A, hpsd, hrank, hhr, hpow⟩

/-- Concrete `2 × 2` separation witness for `not_posDef_entrywisePow_zero`: the identity matrix
`1 : Matrix (Fin 2) (Fin 2) ℝ` is positive definite and preserves positive definiteness for every
`1 ≤ d`, whereas its zeroth Hadamard power `entrywisePow 0` is not positive definite. -/
theorem exists_posDef_not_posDef_entrywisePow_zero_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧ ¬ (A.entrywisePow 0).PosDef ∧ ∀ d : ℕ, 1 ≤ d → (A.entrywisePow d).PosDef :=
  ⟨1, Matrix.PosDef.one, not_posDef_entrywisePow_zero (by decide) 1,
    fun _ hd ↦ Matrix.PosDef.entrywisePow (ι := Fin 2) Matrix.PosDef.one hd⟩

end Witnesses

end Matrix
