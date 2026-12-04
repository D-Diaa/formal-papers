/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ClusterAlgebra.QuiverFolding

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Sign-Coherent Blocks, Constant/Double-Constant Blocks, and Block Matrix Unfolding

This module develops sign-coherent integer matrix blocks, constant and double-constant block
algebras, block group mutation on dependent sigma-indexed extended exchange matrices
`Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ`, and Felikson–Shapiro–Tumarkin
block matrix unfoldings on top of `PaperLib.Algebra.ClusterAlgebra.QuiverFolding`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Positive/negative block parts and sign-coherent block products**:
   `PaperLib.ClusterAlgebra.posPartMatrix`, `PaperLib.ClusterAlgebra.negPartMatrix`,
   `PaperLib.ClusterAlgebra.IsBlockSignCoherent`, and `PaperLib.ClusterAlgebra.blockSign`
   yielding the closed-form signed block-product identity
   `posPartMatrix A * posPartMatrix C - negPartMatrix A * negPartMatrix C =
     ((blockSign A + blockSign C) / 2) • (A * C)`.
2. **Constant and double-constant blocks**: `PaperLib.ClusterAlgebra.constantBlock`
   ($a \cdot \mathbf{1}$) and `PaperLib.ClusterAlgebra.doubleConstantBlock`
   ($a \cdot \mathbf{1} + b \cdot I$), sign coherence for `b.natAbs ≤ 1`, and closed-form
   positive/negative block products.
3. **Block group mutation and Felikson–Shapiro–Tumarkin block unfoldings**:
   `PaperLib.ClusterAlgebra.principalBlock`, `PaperLib.ClusterAlgebra.frozenBlock`,
   `PaperLib.ClusterAlgebra.blockGroupMutate`, `PaperLib.ClusterAlgebra.blockGroupMutateWord`,
   preservation of constant and double-constant block structures across mutation words
   (`PaperLib.ClusterAlgebra.constantBlock_blockGroupMutateWord`,
   `PaperLib.ClusterAlgebra.doubleConstantBlock_blockGroupMutate`), column-sum preservation
   `PaperLib.ClusterAlgebra.hasBlockColSum_blockGroupMutate`, unconditional constant-block
   unfoldings `PaperLib.ClusterAlgebra.isBlockUnfolding_of_constantBlocks`, and a concrete
   non-skew-symmetric rank-$2$ unfolding witness of total rank $5$ with weights `d = ![2, 3]`.

## Main definitions

- `PaperLib.ClusterAlgebra.posPartMatrix`, `PaperLib.ClusterAlgebra.negPartMatrix`,
  `PaperLib.ClusterAlgebra.IsBlockSignCoherent`, `PaperLib.ClusterAlgebra.blockSign`:
  entrywise positive/negative matrix blocks, sign-coherence predicate, and block sign.
- `PaperLib.ClusterAlgebra.constantBlock`, `PaperLib.ClusterAlgebra.doubleConstantBlock`:
  constant and double-constant integer matrix blocks.
- `PaperLib.ClusterAlgebra.principalBlock`, `PaperLib.ClusterAlgebra.frozenBlock`,
  `PaperLib.ClusterAlgebra.HasBlockColSum`, `PaperLib.ClusterAlgebra.IsBlockSignCompatible`,
  `PaperLib.ClusterAlgebra.blockFiber`, `PaperLib.ClusterAlgebra.blockGroupMutate`,
  `PaperLib.ClusterAlgebra.blockGroupMutateWord`, `PaperLib.ClusterAlgebra.IsBlockUnfolding`:
  block projections, block column-sum/sign-compatibility predicates, group mutation, and
  Felikson–Shapiro–Tumarkin block unfoldings.
- `PaperLib.ClusterAlgebra.unfoldingExampleWeights`,
  `PaperLib.ClusterAlgebra.unfoldingExampleBase`,
  `PaperLib.ClusterAlgebra.unfoldingExampleFolded`,
  `PaperLib.ClusterAlgebra.unfoldingExampleBlockMatrix`:
  rank-$2$ skew-symmetrizable unfolding witness of total rank $5$ with weights `d = ![2, 3]`.

## Main results

- `PaperLib.ClusterAlgebra.posPartMatrix_sub_negPartMatrix`,
  `PaperLib.ClusterAlgebra.posPartMatrix_mul_sub_negPartMatrix_mul_eq`,
  `PaperLib.ClusterAlgebra.two_smul_div_two_blockSign_mul`: signed block-product formula and
  exact divisibility by `2`.
- `PaperLib.ClusterAlgebra.isBlockSignCoherent_constantBlock`,
  `PaperLib.ClusterAlgebra.constantBlock_mul_constantBlock`,
  `PaperLib.ClusterAlgebra.posPartMatrix_constantBlock_mul_sub`,
  `PaperLib.ClusterAlgebra.isBlockSignCoherent_doubleConstantBlock`,
  `PaperLib.ClusterAlgebra.constantBlock_mul_doubleConstantBlock`,
  `PaperLib.ClusterAlgebra.posPartMatrix_constantBlock_mul_doubleConstantBlock`: sign coherence
  and signed product identities for constant and double-constant blocks.
- `PaperLib.ClusterAlgebra.blockGroupMutate_blockGroupMutate`,
  `PaperLib.ClusterAlgebra.principalBlock_blockGroupMutate`,
  `PaperLib.ClusterAlgebra.principalBlock_blockGroupMutate_of_ne_sign`,
  `PaperLib.ClusterAlgebra.frozenBlock_blockGroupMutate`,
  `PaperLib.ClusterAlgebra.frozenBlock_blockGroupMutate_of_ne_sign`,
  `PaperLib.ClusterAlgebra.constantBlock_blockGroupMutate`,
  `PaperLib.ClusterAlgebra.constantBlock_blockGroupMutateWord`,
  `PaperLib.ClusterAlgebra.doubleConstantBlock_blockGroupMutate`,
  `PaperLib.ClusterAlgebra.hasBlockColSum_blockGroupMutate`,
  `PaperLib.ClusterAlgebra.isBlockUnfolding_of_constantBlocks`: block group mutation rules,
  preservation of constant and double-constant blocks, and constant-block unfoldings.
- `PaperLib.ClusterAlgebra.card_unfoldingExampleIndex`,
  `PaperLib.ClusterAlgebra.isSkewSymmetrizer_unfoldingExampleFolded`,
  `PaperLib.ClusterAlgebra.unfoldingExampleFolded_not_skewSymmetric`,
  `PaperLib.ClusterAlgebra.isBlockUnfolding_unfoldingExample`: verification of the rank-$2$
  unfolding witness.

## References

- A. Felikson, M. Shapiro, and P. Tumarkin, *Cluster algebras of finite mutation type via
  unfoldings*, Int. Math. Res. Not. IMRN (2011), `doi:10.1093/imrn/rnr072`, `arXiv:1006.4276`.
- A. Felikson, M. Shapiro, and P. Tumarkin, *Skew-symmetric cluster algebras of finite mutation
  type*, J. Eur. Math. Soc. (JEMS) (2012), `doi:10.4171/jems/329`, `arXiv:0811.1703`.
- S. Fomin, M. Shapiro, and D. Thurston, *Cluster algebras and triangulated surfaces. Part I:
  Cluster complexes*, Acta Math. **201** (2008), 83–146, `doi:10.1007/s11511-008-0030-7`.
- R. J. Marsh, *Lecture Notes on Cluster Algebras*, Zurich Lectures in Advanced Mathematics,
  European Mathematical Society, 2014, `doi:10.4171/130`.
- M. Gekhtman, M. Shapiro, and A. Vainshtein, *Cluster Algebras and Poisson Geometry*,
  Mathematical Surveys and Monographs **167**, AMS, 2010, `doi:10.1090/surv/167`.

## Tags

cluster algebra, quiver folding, block unfolding, sign-coherent blocks, matrix mutation
-/

public section

namespace PaperLib

open Matrix TauCeti
open _root_.ClusterAlgebra

namespace ClusterAlgebra

/-! ### 1. Sign-Coherent Blocks, Constant Blocks, and Double-Constant Blocks -/

section SignAndConstantBlocks

variable {α β γ : Type*}

/-- Entrywise positive-part matrix `(A r c)⁺` of `A : Matrix α β ℤ`. -/
@[expose] def posPartMatrix (A : Matrix α β ℤ) : Matrix α β ℤ :=
  Matrix.of fun r c ↦ (A r c)⁺

theorem posPartMatrix_def (A : Matrix α β ℤ) :
    posPartMatrix A = Matrix.of fun r c ↦ (A r c)⁺ := rfl

@[simp, grind =]
theorem posPartMatrix_apply (A : Matrix α β ℤ) (r : α) (c : β) :
    posPartMatrix A r c = (A r c)⁺ := rfl

/-- Entrywise negative-part matrix `(A r c)⁻` of `A : Matrix α β ℤ`. -/
@[expose] def negPartMatrix (A : Matrix α β ℤ) : Matrix α β ℤ :=
  Matrix.of fun r c ↦ (A r c)⁻

theorem negPartMatrix_def (A : Matrix α β ℤ) :
    negPartMatrix A = Matrix.of fun r c ↦ (A r c)⁻ := rfl

@[simp, grind =]
theorem negPartMatrix_apply (A : Matrix α β ℤ) (r : α) (c : β) :
    negPartMatrix A r c = (A r c)⁻ := rfl

/-- Every integer matrix decomposes as `posPartMatrix A - negPartMatrix A = A`. -/
@[simp, grind =]
theorem posPartMatrix_sub_negPartMatrix (A : Matrix α β ℤ) :
    posPartMatrix A - negPartMatrix A = A := by
  ext r c; simp [posPart_sub_negPart]

/-- An integer block `A : Matrix α β ℤ` is *block sign-coherent* if all entries are nonnegative or
all entries are nonpositive. -/
@[expose] def IsBlockSignCoherent (A : Matrix α β ℤ) : Prop :=
  (∀ r c, 0 ≤ A r c) ∨ (∀ r c, A r c ≤ 0)

theorem isBlockSignCoherent_def (A : Matrix α β ℤ) :
    IsBlockSignCoherent A ↔ (∀ r c, 0 ≤ A r c) ∨ (∀ r c, A r c ≤ 0) := Iff.rfl

/-- Characterization of `IsBlockSignCoherent` in terms of uniform entrywise nonnegativity or
nonpositivity. -/
theorem isBlockSignCoherent_iff (A : Matrix α β ℤ) :
    IsBlockSignCoherent A ↔ (∀ r c, 0 ≤ A r c) ∨ (∀ r c, A r c ≤ 0) := Iff.rfl

/-- The sign `blockSign A ∈ {-1, 0, 1}` of a finite integer block `A : Matrix α β ℤ`. -/
@[expose] def blockSign [Fintype α] [Fintype β] (A : Matrix α β ℤ) : ℤ :=
  if 0 < ∑ r : α, ∑ c : β, (A r c)⁺ then 1
  else if 0 < ∑ r : α, ∑ c : β, (A r c)⁻ then -1 else 0

theorem blockSign_def [Fintype α] [Fintype β] (A : Matrix α β ℤ) :
    blockSign A = if 0 < ∑ r : α, ∑ c : β, (A r c)⁺ then 1
      else if 0 < ∑ r : α, ∑ c : β, (A r c)⁻ then -1 else 0 := rfl

@[simp, grind =]
theorem blockSign_zero [Fintype α] [Fintype β] :
    blockSign (0 : Matrix α β ℤ) = 0 := by
  simp [blockSign_def]

private lemma signCoherent_cases [Fintype α] [Fintype β] {A : Matrix α β ℤ}
    (hA : IsBlockSignCoherent A) :
    (blockSign A = 1 ∧ posPartMatrix A = A ∧ negPartMatrix A = 0) ∨
      (blockSign A = -1 ∧ posPartMatrix A = 0 ∧ negPartMatrix A = -A) ∨
      (blockSign A = 0 ∧ A = 0 ∧ posPartMatrix A = 0 ∧ negPartMatrix A = 0) := by
  have hp_nn : ∀ r : α, 0 ≤ ∑ c : β, (A r c)⁺ :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ posPart_nonneg _
  have hn_nn : ∀ r : α, 0 ≤ ∑ c : β, (A r c)⁻ :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ negPart_nonneg _
  by_cases hp : 0 < ∑ r : α, ∑ c : β, (A r c)⁺
  · have hnn : ∀ r c, 0 ≤ A r c := hA.resolve_right fun hnp ↦ hp.ne' <|
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ posPart_eq_zero.mpr (hnp r c)
    exact Or.inl ⟨by simp [blockSign_def, hp], Matrix.ext fun r c ↦ posPart_eq_self.mpr (hnn r c),
      Matrix.ext fun r c ↦ negPart_eq_zero.mpr (hnn r c)⟩
  · have hp0 : ∀ r c, A r c ≤ 0 := fun r c ↦ posPart_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ posPart_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hp_nn r').mp
          (le_antisymm (not_lt.mp hp) (Finset.sum_nonneg fun r' _ ↦ hp_nn r')) r
          (Finset.mem_univ r)) c (Finset.mem_univ c)
    by_cases hn : 0 < ∑ r : α, ∑ c : β, (A r c)⁻
    · refine Or.inr (Or.inl ⟨by simp [blockSign_def, hp, hn],
        Matrix.ext fun r c ↦ posPart_eq_zero.mpr (hp0 r c), Matrix.ext fun r c ↦ ?_⟩)
      simp [negPart_def, max_eq_left (neg_nonneg.mpr (hp0 r c))]
    · have hz : A = 0 := Matrix.ext fun r c ↦ le_antisymm (hp0 r c) <| negPart_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ negPart_nonneg _).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hn_nn r').mp
            (le_antisymm (not_lt.mp hn) (Finset.sum_nonneg fun r' _ ↦ hn_nn r')) r
            (Finset.mem_univ r)) c (Finset.mem_univ c)
      subst hz; exact Or.inr (Or.inr ⟨by simp, rfl, by ext; simp, by ext; simp⟩)

/-- For sign-coherent blocks `A` and `C`,
`posPartMatrix A * posPartMatrix C - negPartMatrix A * negPartMatrix C =
((blockSign A + blockSign C) / 2) • (A * C)`. -/
theorem posPartMatrix_mul_sub_negPartMatrix_mul_eq [Fintype α] [Fintype β] [Fintype γ]
    {A : Matrix α β ℤ} {C : Matrix β γ ℤ} (hA : IsBlockSignCoherent A)
    (hC : IsBlockSignCoherent C) :
    posPartMatrix A * posPartMatrix C - negPartMatrix A * negPartMatrix C =
      ((blockSign A + blockSign C) / 2) • (A * C) := by
  rcases signCoherent_cases hA with ⟨sA, pA, nA⟩ | ⟨sA, pA, nA⟩ | ⟨sA, rfl, pA, nA⟩ <;>
  rcases signCoherent_cases hC with ⟨sC, pC, nC⟩ | ⟨sC, pC, nC⟩ | ⟨sC, rfl, pC, nC⟩ <;>
  simp [sA, sC, pA, nA, pC, nC]

/-- Exactness of division by `2` in `((blockSign A + blockSign C) / 2) • (A * C)`. -/
theorem two_smul_div_two_blockSign_mul [Fintype α] [Fintype β] [Fintype γ]
    {A : Matrix α β ℤ} {C : Matrix β γ ℤ} (hA : IsBlockSignCoherent A)
    (hC : IsBlockSignCoherent C) :
    2 • (((blockSign A + blockSign C) / 2) • (A * C)) =
      blockSign A • (A * C) + blockSign C • (A * C) := by
  rcases signCoherent_cases hA with ⟨sA, _, _⟩ | ⟨sA, _, _⟩ | ⟨sA, rfl, _, _⟩ <;>
  rcases signCoherent_cases hC with ⟨sC, _, _⟩ | ⟨sC, _, _⟩ | ⟨sC, rfl, _, _⟩ <;>
  simp [sA, sC, two_smul]

/-- Constant integer block $a \cdot \mathbf{1}^{\alpha \times \beta}$ with all entries `a`. -/
@[expose] def constantBlock (α β : Type*) (a : ℤ) : Matrix α β ℤ :=
  Matrix.of fun _ _ ↦ a

theorem constantBlock_def (α β : Type*) (a : ℤ) :
    constantBlock α β a = Matrix.of fun _ _ ↦ a := rfl

@[simp, grind =]
theorem constantBlock_apply (a : ℤ) (r : α) (c : β) :
    constantBlock α β a r c = a := rfl

@[simp, grind =]
theorem constantBlock_zero : constantBlock α β 0 = 0 := by ext; rfl

@[simp, grind =]
theorem neg_constantBlock (a : ℤ) :
    -constantBlock α β a = constantBlock α β (-a) := by ext; rfl

@[simp, grind =]
theorem constantBlock_add (a b : ℤ) :
    constantBlock α β a + constantBlock α β b = constantBlock α β (a + b) := by ext; rfl

/-- The matrix product of two constant blocks is a constant block scaled by `Fintype.card β`. -/
@[simp, grind =]
theorem constantBlock_mul_constantBlock [Fintype β] (a b : ℤ) :
    constantBlock α β a * constantBlock β γ b =
      constantBlock α γ ((Fintype.card β : ℤ) * a * b) := by
  ext r c; rw [Matrix.mul_apply, constantBlock_apply]
  simp only [constantBlock_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Every `constantBlock` is block sign-coherent. -/
theorem isBlockSignCoherent_constantBlock (a : ℤ) : IsBlockSignCoherent (constantBlock α β a) :=
  (le_total 0 a).imp (fun h _ _ ↦ h) (fun h _ _ ↦ h)

/-- Signed positive/negative block product of two constant blocks. -/
@[simp, grind =]
theorem posPartMatrix_constantBlock_mul_sub [Fintype β] (a b : ℤ) :
    posPartMatrix (constantBlock α β a) * posPartMatrix (constantBlock β γ b) -
      negPartMatrix (constantBlock α β a) * negPartMatrix (constantBlock β γ b) =
      constantBlock α γ ((Fintype.card β : ℤ) * (a⁺ * b⁺ - a⁻ * b⁻)) := by
  ext r c
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, constantBlock_apply,
    ← Finset.sum_sub_distrib]
  simp only [posPartMatrix_apply, negPartMatrix_apply, constantBlock_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- Double-constant square block $a \cdot \mathbf{1}^{\alpha \times \alpha} + b \cdot I_\alpha$. -/
@[expose] def doubleConstantBlock (α : Type*) [DecidableEq α] (a b : ℤ) : Matrix α α ℤ :=
  constantBlock α α a + b • (1 : Matrix α α ℤ)

theorem doubleConstantBlock_def (α : Type*) [DecidableEq α] (a b : ℤ) :
    doubleConstantBlock α a b = constantBlock α α a + b • (1 : Matrix α α ℤ) := rfl

@[simp, grind =]
theorem doubleConstantBlock_apply [DecidableEq α] (a b : ℤ) (r c : α) :
    doubleConstantBlock α a b r c = a + if r = c then b else 0 := by
  rw [doubleConstantBlock_def, Matrix.add_apply, Matrix.smul_apply, constantBlock_apply,
    Matrix.one_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem doubleConstantBlock_zero_right [DecidableEq α] (a : ℤ) :
    doubleConstantBlock α a 0 = constantBlock α α a := by
  simp [doubleConstantBlock_def]

@[simp, grind =]
theorem neg_doubleConstantBlock [DecidableEq α] (a b : ℤ) :
    -doubleConstantBlock α a b = doubleConstantBlock α (-a) (-b) := by
  ext r c; rw [Matrix.neg_apply]; by_cases h : r = c <;> simp [h]; ring

@[simp, grind =]
theorem doubleConstantBlock_add_constantBlock [DecidableEq α] (a b c : ℤ) :
    doubleConstantBlock α a b + constantBlock α α c = doubleConstantBlock α (a + c) b := by
  ext r s; rw [Matrix.add_apply]; by_cases h : r = s <;> simp [h]; ring

@[simp, grind =]
theorem doubleConstantBlock_add_neg_diag [DecidableEq α] (a₁ a₂ b : ℤ) :
    doubleConstantBlock α a₁ b + doubleConstantBlock α a₂ (-b) = constantBlock α α (a₁ + a₂) := by
  ext r c; rw [Matrix.add_apply]; by_cases h : r = c <;> simp [h]; ring

/-- Every `doubleConstantBlock α a b` with `b.natAbs ≤ 1` (`b ∈ {-1, 0, 1}`) is sign-coherent. -/
theorem isBlockSignCoherent_doubleConstantBlock [DecidableEq α] (a : ℤ) {b : ℤ}
    (hb : b.natAbs ≤ 1) : IsBlockSignCoherent (doubleConstantBlock α a b) := by
  have hcases : (0 ≤ a ∧ 0 ≤ a + b) ∨ (a ≤ 0 ∧ a + b ≤ 0) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl fun r c ↦ by by_cases h : r = c <;> simp [h, h1, h2]
  · exact Or.inr fun r c ↦ by by_cases h : r = c <;> simp [h, h1, h2]

/-- Multiplying a `constantBlock` on the right by a `doubleConstantBlock` yields a
`constantBlock`. -/
@[simp, grind =]
theorem constantBlock_mul_doubleConstantBlock [Fintype β] [DecidableEq β] (p a b : ℤ) :
    constantBlock α β p * doubleConstantBlock β a b =
      constantBlock α β (p * ((Fintype.card β : ℤ) * a + b)) := by
  ext r c; rw [Matrix.mul_apply, constantBlock_apply]
  simp only [constantBlock_apply, doubleConstantBlock_apply, mul_add, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Positive/negative block product of `constantBlock α β p` with `doubleConstantBlock β a b` is
always a `constantBlock`. -/
theorem posPartMatrix_constantBlock_mul_doubleConstantBlock [Fintype β] [DecidableEq β]
    (p a b : ℤ) :
    posPartMatrix (constantBlock α β p) * posPartMatrix (doubleConstantBlock β a b) -
      negPartMatrix (constantBlock α β p) * negPartMatrix (doubleConstantBlock β a b) =
      constantBlock α β (((Fintype.card β - 1 : ℕ) : ℤ) * (p⁺ * a⁺ - p⁻ * a⁻) +
        (p⁺ * (a + b)⁺ - p⁻ * (a + b)⁻)) := by
  ext r c
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, constantBlock_apply,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  simp only [posPartMatrix_apply, negPartMatrix_apply, constantBlock_apply,
    doubleConstantBlock_apply, ↓reduceIte]
  have hrest : ∑ x ∈ Finset.univ.erase c,
      (p⁺ * (a + if x = c then b else 0)⁺ - p⁻ * (a + if x = c then b else 0)⁻) =
      ((Fintype.card β - 1 : ℕ) : ℤ) * (p⁺ * a⁺ - p⁻ * a⁻) := by
    trans ∑ _x ∈ Finset.univ.erase c, (p⁺ * a⁺ - p⁻ * a⁻)
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
        nsmul_eq_mul]
  rw [hrest, add_comm]

end SignAndConstantBlocks

/-! ### 2. Block Group Mutation and Felikson--Shapiro--Tumarkin Block Unfolding -/

section BlockUnfolding

variable {K M L : Type*} {d : K → ℕ}

/-- The `(i, j)` principal `Fin (d i) × Fin (d j)` subblock of `ℳ`. -/
@[expose] def principalBlock
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (i j : K) :
    Matrix (Fin (d i)) (Fin (d j)) ℤ :=
  Matrix.of fun r c ↦ ℳ ⟨i, r⟩ (Sum.inl ⟨j, c⟩)

theorem principalBlock_def (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ)
    (i j : K) : principalBlock ℳ i j = Matrix.of fun r c ↦ ℳ ⟨i, r⟩ (Sum.inl ⟨j, c⟩) := rfl

@[simp, grind =]
theorem principalBlock_apply
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (i j : K)
    (r : Fin (d i)) (c : Fin (d j)) :
    principalBlock ℳ i j r c = ℳ ⟨i, r⟩ (Sum.inl ⟨j, c⟩) := rfl

/-- The `Fin (d i) × L` frozen subblock of `ℳ` in mutable row group `i` along `col : L → M`. -/
@[expose] def frozenBlock
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (i : K)
    (col : L → M) : Matrix (Fin (d i)) L ℤ :=
  Matrix.of fun r c ↦ ℳ ⟨i, r⟩ (Sum.inr (col c))

theorem frozenBlock_def (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (i : K)
    (col : L → M) : frozenBlock ℳ i col = Matrix.of fun r c ↦ ℳ ⟨i, r⟩ (Sum.inr (col c)) := rfl

@[simp, grind =]
theorem frozenBlock_apply
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (i : K) (col : L → M)
    (r : Fin (d i)) (c : L) :
    frozenBlock ℳ i col r c = ℳ ⟨i, r⟩ (Sum.inr (col c)) := rfl

/-- Felikson–Shapiro–Tumarkin column-sum condition: each column of `principalBlock ℳ i j`
sums to `B i j`. -/
@[expose] def HasBlockColSum (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ)
    (B : Matrix K K ℤ) : Prop :=
  ∀ (i j : K) (c : Fin (d j)), ∑ r : Fin (d i), principalBlock ℳ i j r c = B i j

theorem hasBlockColSum_def (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ)
    (B : Matrix K K ℤ) : HasBlockColSum ℳ B ↔
      ∀ (i j : K) (c : Fin (d j)), ∑ r : Fin (d i), principalBlock ℳ i j r c = B i j := Iff.rfl

/-- Characterization of `HasBlockColSum` by column sums of every principal block. -/
theorem hasBlockColSum_iff
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (B : Matrix K K ℤ) :
    HasBlockColSum ℳ B ↔
      ∀ (i j : K) (c : Fin (d j)), ∑ r : Fin (d i), principalBlock ℳ i j r c = B i j := Iff.rfl

/-- Block sign-compatibility condition between `principalBlock ℳ` and `B`. -/
@[expose] def IsBlockSignCompatible
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ)
    (B : Matrix K K ℤ) : Prop :=
  ∀ (i j : K) (r : Fin (d i)) (c : Fin (d j)),
    (0 ≤ B i j → 0 ≤ principalBlock ℳ i j r c) ∧ (B i j ≤ 0 → principalBlock ℳ i j r c ≤ 0)

theorem isBlockSignCompatible_def (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ)
    (B : Matrix K K ℤ) : IsBlockSignCompatible ℳ B ↔
      ∀ (i j : K) (r : Fin (d i)) (c : Fin (d j)),
        (0 ≤ B i j → 0 ≤ principalBlock ℳ i j r c) ∧
          (B i j ≤ 0 → principalBlock ℳ i j r c ≤ 0) := Iff.rfl

/-- Characterization of `IsBlockSignCompatible` by entrywise weak sign agreement with `B`. -/
theorem isBlockSignCompatible_iff
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (B : Matrix K K ℤ) :
    IsBlockSignCompatible ℳ B ↔
      ∀ (i j : K) (r : Fin (d i)) (c : Fin (d j)),
        (0 ≤ B i j → 0 ≤ principalBlock ℳ i j r c) ∧
          (B i j ≤ 0 → principalBlock ℳ i j r c ≤ 0) := Iff.rfl

/-- The `Finset` of all indices `⟨k, a⟩` (`a : Fin (d k)`) in block group `k : K`. -/
@[expose] def blockFiber (d : K → ℕ) (k : K) : Finset (Σ i : K, Fin (d i)) :=
  Finset.univ.map ⟨fun a : Fin (d k) ↦ ⟨k, a⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

theorem blockFiber_def (d : K → ℕ) (k : K) :
    blockFiber d k =
      Finset.univ.map ⟨fun a : Fin (d k) ↦ (⟨k, a⟩ : Σ i : K, Fin (d i)),
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ := rfl

@[simp, grind =]
theorem mem_blockFiber {k : K} {x : Σ i : K, Fin (d i)} :
    x ∈ blockFiber d k ↔ x.1 = k := by
  rcases x with ⟨i, r⟩; simp only [blockFiber, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ (Sigma.mk.inj_iff.mp h).1.symm, fun h ↦ h ▸ ⟨r, rfl⟩⟩

private lemma blockFiber_zero_of_principalBlock_eq_zero
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) {k : K}
    (hk : principalBlock ℳ k k = 0) :
    ∀ a ∈ blockFiber d k, ∀ b ∈ blockFiber d k, a ≠ b → ℳ a (Sum.inl b) = 0 := by
  rintro ⟨i₁, r₁⟩ hi₁ ⟨i₂, r₂⟩ hi₂ _
  rw [mem_blockFiber] at hi₁ hi₂
  subst hi₁; subst hi₂
  exact congr_fun₂ hk r₁ r₂

private lemma sum_posPart_of_signCompatible
    {ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ} {B : Matrix K K ℤ}
    (hcol : HasBlockColSum ℳ B) (hsgn : IsBlockSignCompatible ℳ B) (i j : K) (c : Fin (d j)) :
    ∑ r : Fin (d i), (principalBlock ℳ i j r c)⁺ = (B i j)⁺ := by
  rcases le_total 0 (B i j) with h | h
  · rw [posPart_eq_self.mpr h, ← hcol i j c]
    exact Finset.sum_congr rfl fun r _ ↦ posPart_eq_self.mpr ((hsgn i j r c).1 h)
  · rw [posPart_eq_zero.mpr h]
    exact Finset.sum_eq_zero fun r _ ↦ posPart_eq_zero.mpr ((hsgn i j r c).2 h)

private lemma sum_negPart_of_signCompatible
    {ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ} {B : Matrix K K ℤ}
    (hcol : HasBlockColSum ℳ B) (hsgn : IsBlockSignCompatible ℳ B) (i j : K) (c : Fin (d j)) :
    ∑ r : Fin (d i), (principalBlock ℳ i j r c)⁻ = (B i j)⁻ := by
  rcases le_total 0 (B i j) with h | h
  · rw [negPart_eq_zero.mpr h]
    exact Finset.sum_eq_zero fun r _ ↦ negPart_eq_zero.mpr ((hsgn i j r c).1 h)
  · rw [negPart_def, max_eq_left (neg_nonneg.mpr h), ← hcol i j c, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [negPart_def, max_eq_left (neg_nonneg.mpr ((hsgn i j r c).2 h))]

private lemma natCast_mul_posPart (n : ℕ) (a : ℤ) : ((n : ℤ) * a)⁺ = (n : ℤ) * a⁺ := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero]

private lemma natCast_mul_negPart (n : ℕ) (a : ℤ) : ((n : ℤ) * a)⁻ = (n : ℤ) * a⁻ := by
  rw [negPart_def, negPart_def, ← mul_neg, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero]

private lemma natCast_mul_generalizedMatrixMutation [DecidableEq K]
    (d : K → ℕ) {B P : Matrix K K ℤ} (k : K)
    (hPB : ∀ i j, (d i : ℤ) * P i j = B i j) (i j : K) :
    (d i : ℤ) * generalizedMatrixMutation d P k i j =
      matrixMutation (Function.Embedding.refl K) B k i j := by
  by_cases hi : i = k
  · subst hi; simp [← hPB i j]
  by_cases hj : j = k
  · subst hj; simp [← hPB i j]
  simp only [generalizedMatrixMutation_apply_of_ne d P hi hj,
    matrixMutation_refl_apply_of_ne hi hj, ← hPB i j, ← hPB i k, ← hPB k j,
    natCast_mul_posPart, natCast_mul_negPart]
  ring

section DecidableK

variable [DecidableEq K]

/-- Group mutation of `ℳ` along `blockFiber d k`. -/
@[expose] noncomputable def blockGroupMutate
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (k : K) :
    Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ :=
  wideFinsetMatrixMutation ℳ (blockFiber d k)

theorem blockGroupMutate_def
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (k : K) :
    blockGroupMutate ℳ k = wideFinsetMatrixMutation ℳ (blockFiber d k) := rfl

/-- Left-to-right iterated `blockGroupMutate` along a word `w : List K`. -/
@[expose] noncomputable def blockGroupMutateWord
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (w : List K) :
    Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ :=
  w.foldl blockGroupMutate ℳ

theorem blockGroupMutateWord_def
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (w : List K) :
    blockGroupMutateWord ℳ w = w.foldl blockGroupMutate ℳ := rfl

@[simp, grind =]
theorem blockGroupMutateWord_nil
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) :
    blockGroupMutateWord ℳ [] = ℳ := rfl

@[simp, grind =]
theorem blockGroupMutateWord_cons
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (k : K) (w : List K) :
    blockGroupMutateWord ℳ (k :: w) = blockGroupMutateWord (blockGroupMutate ℳ k) w := rfl

@[simp, grind =]
theorem blockGroupMutateWord_append
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (w₁ w₂ : List K) :
    blockGroupMutateWord ℳ (w₁ ++ w₂) =
      blockGroupMutateWord (blockGroupMutateWord ℳ w₁) w₂ :=
  List.foldl_append

/-- When `principalBlock ℳ k k = 0`, `blockGroupMutate` in group `k` is an involution. -/
theorem blockGroupMutate_blockGroupMutate
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) {k : K}
    (hk : principalBlock ℳ k k = 0) :
    blockGroupMutate (blockGroupMutate ℳ k) k = ℳ :=
  wideFinsetMatrixMutation_wideFinsetMatrixMutation ℳ
    (blockFiber_zero_of_principalBlock_eq_zero ℳ hk)

/-- Unconditional blockwise formula for `principalBlock (blockGroupMutate ℳ k) i j` when
`principalBlock ℳ k k = 0`. -/
theorem principalBlock_blockGroupMutate
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) {k : K}
    (hk : principalBlock ℳ k k = 0) (i j : K) :
    principalBlock (blockGroupMutate ℳ k) i j =
      if i = k ∨ j = k then -principalBlock ℳ i j
      else principalBlock ℳ i j +
        (posPartMatrix (principalBlock ℳ i k) * posPartMatrix (principalBlock ℳ k j) -
          negPartMatrix (principalBlock ℳ i k) * negPartMatrix (principalBlock ℳ k j)) := by
  have hzero := blockFiber_zero_of_principalBlock_eq_zero ℳ hk
  by_cases h : i = k ∨ j = k
  · simp only [h, ↓reduceIte]; ext r c
    rw [principalBlock_apply, Matrix.neg_apply, principalBlock_apply, blockGroupMutate_def,
      wideFinsetMatrixMutation_apply_inl ℳ hzero]
    simp [h]
  · simp only [h, ↓reduceIte]; ext r c
    rw [principalBlock_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.mul_apply, principalBlock_apply, blockGroupMutate_def,
      wideFinsetMatrixMutation_apply_inl ℳ hzero]
    simp only [mem_blockFiber, h, ↓reduceIte]
    simp only [posPartMatrix_apply, negPartMatrix_apply, principalBlock_apply, blockFiber,
      Finset.sum_map, Finset.sum_sub_distrib]
    rfl

/-- Sign-coherent block-product formula for `principalBlock (blockGroupMutate ℳ k) i j`
(`i, j ≠ k`). -/
theorem principalBlock_blockGroupMutate_of_ne_sign
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) {k i j : K}
    (hk : principalBlock ℳ k k = 0) (hi : i ≠ k) (hj : j ≠ k)
    (hik : IsBlockSignCoherent (principalBlock ℳ i k))
    (hkj : IsBlockSignCoherent (principalBlock ℳ k j)) :
    principalBlock (blockGroupMutate ℳ k) i j =
      principalBlock ℳ i j +
        ((blockSign (principalBlock ℳ i k) + blockSign (principalBlock ℳ k j)) / 2) •
          (principalBlock ℳ i k * principalBlock ℳ k j) := by
  rw [principalBlock_blockGroupMutate ℳ hk i j]
  simp only [hi, hj, or_self, ↓reduceIte, posPartMatrix_mul_sub_negPartMatrix_mul_eq hik hkj]

/-- Unconditional blockwise formula for `frozenBlock (blockGroupMutate ℳ k) i col` when
`principalBlock ℳ k k = 0`. -/
theorem frozenBlock_blockGroupMutate
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) {k : K}
    (hk : principalBlock ℳ k k = 0) (i : K) (col : L → M) :
    frozenBlock (blockGroupMutate ℳ k) i col =
      if i = k then -frozenBlock ℳ i col
      else frozenBlock ℳ i col +
        (posPartMatrix (principalBlock ℳ i k) * posPartMatrix (frozenBlock ℳ k col) -
          negPartMatrix (principalBlock ℳ i k) * negPartMatrix (frozenBlock ℳ k col)) := by
  have hzero := blockFiber_zero_of_principalBlock_eq_zero ℳ hk
  by_cases h : i = k
  · simp only [h, ↓reduceIte]; ext r c
    rw [frozenBlock_apply, Matrix.neg_apply, frozenBlock_apply, blockGroupMutate_def,
      wideFinsetMatrixMutation_apply_inr ℳ hzero]
    simp [h]
  · simp only [h, ↓reduceIte]; ext r c
    rw [frozenBlock_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      frozenBlock_apply, blockGroupMutate_def, wideFinsetMatrixMutation_apply_inr ℳ hzero]
    simp only [mem_blockFiber, h, ↓reduceIte]
    simp only [posPartMatrix_apply, negPartMatrix_apply, principalBlock_apply, frozenBlock_apply,
      blockFiber, Finset.sum_map, Finset.sum_sub_distrib]
    rfl

/-- Sign-coherent block-product formula for `frozenBlock (blockGroupMutate ℳ k) i col` (`i ≠ k`). -/
theorem frozenBlock_blockGroupMutate_of_ne_sign [Fintype L]
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) {k i : K} (col : L → M)
    (hk : principalBlock ℳ k k = 0) (hi : i ≠ k)
    (hik : IsBlockSignCoherent (principalBlock ℳ i k))
    (hkc : IsBlockSignCoherent (frozenBlock ℳ k col)) :
    frozenBlock (blockGroupMutate ℳ k) i col =
      frozenBlock ℳ i col +
        ((blockSign (principalBlock ℳ i k) + blockSign (frozenBlock ℳ k col)) / 2) •
          (principalBlock ℳ i k * frozenBlock ℳ k col) := by
  rw [frozenBlock_blockGroupMutate ℳ hk i col]
  simp only [hi, ↓reduceIte, posPartMatrix_mul_sub_negPartMatrix_mul_eq hik hkc]

/-- One-step constant-block preservation under `blockGroupMutate`. -/
theorem constantBlock_blockGroupMutate
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ)
    (P : Matrix K K ℤ) (S : Matrix K M ℤ) {k : K} (hPk : P k k = 0)
    (hP : ∀ i j, principalBlock ℳ i j = constantBlock (Fin (d i)) (Fin (d j)) (P i j))
    (hS : ∀ i m, frozenBlock ℳ i (fun _ : Unit ↦ m) = constantBlock (Fin (d i)) Unit (S i m)) :
    (∀ i j, principalBlock (blockGroupMutate ℳ k) i j =
        constantBlock (Fin (d i)) (Fin (d j)) (generalizedMatrixMutation d P k i j)) ∧
      (∀ i m, frozenBlock (blockGroupMutate ℳ k) i (fun _ : Unit ↦ m) =
        constantBlock (Fin (d i)) Unit
          (if i = k then -S i m
           else S i m + (d k : ℤ) * ((P i k)⁺ * (S k m)⁺ - (P i k)⁻ * (S k m)⁻))) := by
  have hk : principalBlock ℳ k k = 0 := by rw [hP k k, hPk, constantBlock_zero]
  refine ⟨fun i j ↦ ?_, fun i m ↦ ?_⟩
  · rw [principalBlock_blockGroupMutate ℳ hk i j, hP i j, hP i k, hP k j]
    by_cases h : i = k ∨ j = k <;> simp [h, generalizedMatrixMutation_apply]
  · rw [frozenBlock_blockGroupMutate ℳ hk i, hS i m, hP i k, hS k m]
    by_cases h : i = k <;> simp [h]

/-- Multi-step Hadamard constant-block correspondence across arbitrary words `w : List K`. -/
theorem constantBlock_blockGroupMutateWord {s : K → ℤ} (hd : ∀ i, 0 < d i)
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ)
    (B : Matrix K (K ⊕ M) ℤ) (P : Matrix K K ℤ) (S : Matrix K M ℤ) (D : ℕ)
    (hs : (principalPart B).IsSkewSymmetrizer s)
    (hPB : ∀ i j, (d i : ℤ) * P i j = B i (Sum.inl j))
    (hSB : ∀ i m, (d i : ℤ) * S i m = (D : ℤ) * B i (Sum.inr m))
    (hP : ∀ i j, principalBlock ℳ i j = constantBlock (Fin (d i)) (Fin (d j)) (P i j))
    (hS : ∀ i m, frozenBlock ℳ i (fun _ : Unit ↦ m) = constantBlock (Fin (d i)) Unit (S i m))
    (w : List K) :
    ∃ (P' : Matrix K K ℤ) (S' : Matrix K M ℤ),
      (∀ i j, (d i : ℤ) * P' i j = wideMatrixMutationWord B w i (Sum.inl j)) ∧
      (∀ i m, (d i : ℤ) * S' i m = (D : ℤ) * wideMatrixMutationWord B w i (Sum.inr m)) ∧
      (∀ i j, principalBlock (blockGroupMutateWord ℳ w) i j =
        constantBlock (Fin (d i)) (Fin (d j)) (P' i j)) ∧
      (∀ i m, frozenBlock (blockGroupMutateWord ℳ w) i (fun _ : Unit ↦ m) =
        constantBlock (Fin (d i)) Unit (S' i m)) := by
  induction w generalizing ℳ B P S with
  | nil => exact ⟨P, S, hPB, hSB, hP, hS⟩
  | cons k _w ih =>
    -- Step 1: One-step constant-block preservation at pivot `k`.
    have hPk : P k k = 0 := (mul_eq_zero.mp ((hPB k k).trans (hs.apply_self k))).resolve_left
      (Nat.cast_ne_zero.mpr (hd k).ne')
    rcases constantBlock_blockGroupMutate ℳ P S hPk hP hS with ⟨hP1, hS1⟩
    let P₁ := generalizedMatrixMutation d P k
    let S₁ : Matrix K M ℤ := Matrix.of fun i m ↦
      if i = k then -S i m else S i m + (d k : ℤ) * ((P i k)⁺ * (S k m)⁺ - (P i k)⁻ * (S k m)⁻)
    -- Step 2: Update the principal and frozen Hadamard scaling relations.
    have hPB₁ : ∀ i j, (d i : ℤ) * P₁ i j = wideMatrixMutation B k i (Sum.inl j) := fun i j ↦ by
      rw [← principalPart_apply (wideMatrixMutation B k), principalPart_wideMatrixMutation]
      exact natCast_mul_generalizedMatrixMutation d k hPB i j
    have hSB₁ : ∀ i m, (d i : ℤ) * S₁ i m = (D : ℤ) * wideMatrixMutation B k i (Sum.inr m) := by
      intro i m; by_cases hik : i = k
      · subst hik; simp [S₁, hSB]
      · simp only [S₁, of_apply, hik, ↓reduceIte, wideMatrixMutation_apply_inr]
        have hp : (d k : ℤ) * (S k m)⁺ = (D : ℤ) * (B k (Sum.inr m))⁺ := by
          rw [← natCast_mul_posPart, ← natCast_mul_posPart, hSB k m]
        have hn : (d k : ℤ) * (S k m)⁻ = (D : ℤ) * (B k (Sum.inr m))⁻ := by
          rw [← natCast_mul_negPart, ← natCast_mul_negPart, hSB k m]
        calc (d i : ℤ) * (S i m + (d k : ℤ) * ((P i k)⁺ * (S k m)⁺ - (P i k)⁻ * (S k m)⁻))
            = (d i : ℤ) * S i m + ((d i : ℤ) * (P i k)⁺) * ((d k : ℤ) * (S k m)⁺) -
                ((d i : ℤ) * (P i k)⁻) * ((d k : ℤ) * (S k m)⁻) := by ring
          _ = (D : ℤ) * (B i (Sum.inr m) + (B i (Sum.inl k))⁺ * (B k (Sum.inr m))⁺ -
                (B i (Sum.inl k))⁻ * (B k (Sum.inr m))⁻) := by
              rw [hSB i m, hp, hn, ← natCast_mul_posPart, ← natCast_mul_negPart, hPB i k]; ring
    exact ih (blockGroupMutate ℳ k) (wideMatrixMutation B k) P₁ S₁
      (hs.wideMatrixMutation k) hPB₁ hSB₁ hP1 hS1

/-- Preservation of double-constant diagonal and constant off-diagonal frozen block structure under
`blockGroupMutate`. -/
theorem doubleConstantBlock_blockGroupMutate
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ)
    {k j : K} (col : Fin (d j) → M) (hk : principalBlock ℳ k k = 0)
    (hP : ∀ i, i ≠ k → ∃ p, principalBlock ℳ i k = constantBlock (Fin (d i)) (Fin (d k)) p)
    (hoff : ∀ i, i ≠ j → ∃ c, frozenBlock ℳ i col = constantBlock (Fin (d i)) (Fin (d j)) c)
    {c₀ b : ℤ} (hdiag : frozenBlock ℳ j col = doubleConstantBlock (Fin (d j)) c₀ b) :
    (∀ i, i ≠ j →
        ∃ c', frozenBlock (blockGroupMutate ℳ k) i col =
          constantBlock (Fin (d i)) (Fin (d j)) c') ∧
      ∃ c', frozenBlock (blockGroupMutate ℳ k) j col =
        doubleConstantBlock (Fin (d j)) c' (if k = j then -b else b) := by
  refine ⟨fun i hij ↦ ?_, ?_⟩
  · rw [frozenBlock_blockGroupMutate ℳ hk i col]; rcases hoff i hij with ⟨ci, hci⟩
    by_cases hik : i = k
    · exact ⟨-ci, by simp [hik, hci]⟩
    · rcases hP i hik with ⟨pi, hpi⟩
      by_cases hkj : k = j
      · subst hkj; simp only [hik, ↓reduceIte]
        rw [hci, hpi, hdiag, posPartMatrix_constantBlock_mul_doubleConstantBlock, constantBlock_add]
        exact ⟨_, rfl⟩
      · rcases hoff k hkj with ⟨ck, hck⟩; simp only [hik, ↓reduceIte]
        rw [hci, hpi, hck, posPartMatrix_constantBlock_mul_sub, constantBlock_add]; exact ⟨_, rfl⟩
  · rw [frozenBlock_blockGroupMutate ℳ hk j col]
    by_cases hjk : j = k
    · subst hjk; exact ⟨-c₀, by simp [hdiag]⟩
    · have hkj : k ≠ j := Ne.symm hjk
      rcases hP j hjk with ⟨pj, hpj⟩; rcases hoff k hkj with ⟨ck, hck⟩
      simp only [hjk, hkj, ↓reduceIte]
      rw [hdiag, hpj, hck, posPartMatrix_constantBlock_mul_sub,
        doubleConstantBlock_add_constantBlock]
      exact ⟨_, rfl⟩

/-- Felikson–Shapiro–Tumarkin column-sum preservation under `blockGroupMutate`. -/
theorem hasBlockColSum_blockGroupMutate
    {ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ} {B : Matrix K K ℤ} {k : K}
    (hBk : B k k = 0) (hcol : HasBlockColSum ℳ B) (hsgn : IsBlockSignCompatible ℳ B) :
    HasBlockColSum (blockGroupMutate ℳ k) (matrixMutation (Function.Embedding.refl K) B k) := by
  have hk : principalBlock ℳ k k = 0 :=
    Matrix.ext fun r c ↦ le_antisymm ((hsgn k k r c).2 hBk.le) ((hsgn k k r c).1 hBk.ge)
  intro i j c
  by_cases hi : i = k
  · subst hi; rw [principalBlock_blockGroupMutate ℳ hk i j]
    simp only [true_or, ↓reduceIte, Matrix.neg_apply, Finset.sum_neg_distrib, hcol i j c,
      matrixMutation_refl_apply_row]
  by_cases hj : j = k
  · subst hj; rw [principalBlock_blockGroupMutate ℳ hk i j]
    simp only [or_true, ↓reduceIte, Matrix.neg_apply, Finset.sum_neg_distrib, hcol i j c,
      matrixMutation_apply_col]
  rw [principalBlock_blockGroupMutate ℳ hk i j, matrixMutation_refl_apply_of_ne hi hj]
  simp only [hi, hj, or_self, ↓reduceIte, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    posPartMatrix_apply, negPartMatrix_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hcol i j c]
  rw [Finset.sum_comm (f := fun r a ↦ (principalBlock ℳ i k r a)⁺ * (principalBlock ℳ k j a c)⁺),
    Finset.sum_comm (f := fun r a ↦ (principalBlock ℳ i k r a)⁻ * (principalBlock ℳ k j a c)⁻)]
  have hp : ∑ a : Fin (d k), ∑ r : Fin (d i),
      (principalBlock ℳ i k r a)⁺ * (principalBlock ℳ k j a c)⁺ = (B i k)⁺ * (B k j)⁺ := by
    trans ∑ a : Fin (d k), (B i k)⁺ * (principalBlock ℳ k j a c)⁺
    · exact Finset.sum_congr rfl fun a _ ↦ by
        rw [← Finset.sum_mul, sum_posPart_of_signCompatible hcol hsgn i k a]
    · rw [← Finset.mul_sum, sum_posPart_of_signCompatible hcol hsgn k j c]
  have hn : ∑ a : Fin (d k), ∑ r : Fin (d i),
      (principalBlock ℳ i k r a)⁻ * (principalBlock ℳ k j a c)⁻ = (B i k)⁻ * (B k j)⁻ := by
    trans ∑ a : Fin (d k), (B i k)⁻ * (principalBlock ℳ k j a c)⁻
    · exact Finset.sum_congr rfl fun a _ ↦ by
        rw [← Finset.sum_mul, sum_negPart_of_signCompatible hcol hsgn i k a]
    · rw [← Finset.mul_sum, sum_negPart_of_signCompatible hcol hsgn k j c]
  rw [hp, hn]; ring

/-- `ℳ` is a *block unfolding* of `B : Matrix K K ℤ` if `HasBlockColSum` and
`IsBlockSignCompatible` hold between `blockGroupMutateWord ℳ w` and
`w.foldl (matrixMutation (Function.Embedding.refl K)) B` for every word `w : List K`. -/
@[expose] def IsBlockUnfolding
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (B : Matrix K K ℤ) : Prop :=
  ∀ w : List K,
    HasBlockColSum (blockGroupMutateWord ℳ w)
      (w.foldl (matrixMutation (Function.Embedding.refl K)) B) ∧
    IsBlockSignCompatible (blockGroupMutateWord ℳ w)
      (w.foldl (matrixMutation (Function.Embedding.refl K)) B)

theorem isBlockUnfolding_def
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (B : Matrix K K ℤ) :
    IsBlockUnfolding ℳ B ↔
      ∀ w : List K,
        HasBlockColSum (blockGroupMutateWord ℳ w)
          (w.foldl (matrixMutation (Function.Embedding.refl K)) B) ∧
        IsBlockSignCompatible (blockGroupMutateWord ℳ w)
          (w.foldl (matrixMutation (Function.Embedding.refl K)) B) := Iff.rfl

/-- Characterization of `IsBlockUnfolding` by block column sums and sign compatibility along every
mutation word. -/
theorem isBlockUnfolding_iff
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ) (B : Matrix K K ℤ) :
    IsBlockUnfolding ℳ B ↔
      ∀ w : List K,
        HasBlockColSum (blockGroupMutateWord ℳ w)
          (w.foldl (matrixMutation (Function.Embedding.refl K)) B) ∧
        IsBlockSignCompatible (blockGroupMutateWord ℳ w)
          (w.foldl (matrixMutation (Function.Embedding.refl K)) B) := Iff.rfl

/-- Constant-block Hadamard scalings `(d i : ℤ) * P i j = B i j` of skew-symmetrizable matrices `B`
yield unconditional Felikson–Shapiro–Tumarkin block unfoldings `IsBlockUnfolding ℳ B`. -/
theorem isBlockUnfolding_of_constantBlocks {s : K → ℤ} (hd : ∀ i, 0 < d i)
    (ℳ : Matrix (Σ i : K, Fin (d i)) ((Σ j : K, Fin (d j)) ⊕ M) ℤ)
    (B P : Matrix K K ℤ) (hs : B.IsSkewSymmetrizer s)
    (hPB : ∀ i j, (d i : ℤ) * P i j = B i j)
    (hP : ∀ i j, principalBlock ℳ i j = constantBlock (Fin (d i)) (Fin (d j)) (P i j)) :
    IsBlockUnfolding ℳ B := by
  intro w; induction w generalizing ℳ B P with
  | nil =>
    simp only [blockGroupMutateWord_nil, List.foldl_nil]
    refine ⟨fun i j c ↦ by rw [hP i j]; simp [hPB i j], fun i j r c ↦ ?_⟩
    have hdi : (0 : ℤ) < d i := Nat.cast_pos.mpr (hd i)
    rw [hP i j, constantBlock_apply, ← hPB i j]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h hdi, fun h ↦ nonpos_of_mul_nonpos_right h hdi⟩
  | cons k _w ih =>
    have hPk : P k k = 0 := (mul_eq_zero.mp ((hPB k k).trans (hs.apply_self k))).resolve_left
      (Nat.cast_ne_zero.mpr (hd k).ne')
    have hk : principalBlock ℳ k k = 0 := by rw [hP k k, hPk, constantBlock_zero]
    let P₁ := generalizedMatrixMutation d P k
    have hP₁ : ∀ i j, principalBlock (blockGroupMutate ℳ k) i j =
        constantBlock (Fin (d i)) (Fin (d j)) (P₁ i j) := fun i j ↦ by
      rw [principalBlock_blockGroupMutate ℳ hk i j, hP i j, hP i k, hP k j]
      by_cases h : i = k ∨ j = k <;> simp [P₁, h, generalizedMatrixMutation_apply]
    have hPB₁ : ∀ i j, (d i : ℤ) * P₁ i j =
        matrixMutation (Function.Embedding.refl K) B k i j :=
      natCast_mul_generalizedMatrixMutation d k hPB
    exact ih (blockGroupMutate ℳ k) (matrixMutation (Function.Embedding.refl K) B k) P₁
      (hs.matrixMutation k) hPB₁ hP₁

end DecidableK

end BlockUnfolding

/-! ### 3. Concrete Non-Degenerate Rank-2 Block Unfolding Witness (`d = ![2, 3]`) -/

section Witness

/-- Distinct positive block sizes `d = ![2, 3]` on `Fin 2` yielding total unfolded rank `5`. -/
@[expose] def unfoldingExampleWeights : Fin 2 → ℕ := ![2, 3]

/-- Skew-symmetric base matrix `P` on `Fin 2` with `P 0 1 = 1` and `P 1 0 = -1`. -/
@[expose] def unfoldingExampleBase : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Non-skew-symmetric, skew-symmetrizable `2 × 2` exchange matrix `B` with `B 0 1 = 2` and
`B 1 0 = -3`. -/
@[expose] def unfoldingExampleFolded : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ (unfoldingExampleWeights i : ℤ) * unfoldingExampleBase i j

/-- Extended `5 × (5 + 2)` unfolded block matrix whose `(i, j)` principal block is the constant
`Fin (d i) × Fin (d j)` block with entry `unfoldingExampleBase i j`. -/
@[expose] def unfoldingExampleBlockMatrix :
    Matrix (Σ i : Fin 2, Fin (unfoldingExampleWeights i))
      ((Σ j : Fin 2, Fin (unfoldingExampleWeights j)) ⊕ Fin 2) ℤ :=
  Matrix.of fun ⟨i, _⟩ col ↦ match col with
    | Sum.inl ⟨j, _⟩ => unfoldingExampleBase i j
    | Sum.inr m => if i = m then 1 else 0

/-- The unfolded mutable index type `Σ i : Fin 2, Fin (unfoldingExampleWeights i)` has cardinality
`2 + 3 = 5`. -/
theorem card_unfoldingExampleIndex :
    Fintype.card (Σ i : Fin 2, Fin (unfoldingExampleWeights i)) = 5 := by
  decide

/-- `unfoldingExampleFolded` is skew-symmetrized by `![3, 2]`. -/
theorem isSkewSymmetrizer_unfoldingExampleFolded :
    unfoldingExampleFolded.IsSkewSymmetrizer ![3, 2] := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> decide

/-- `unfoldingExampleFolded` is genuinely skew-symmetrizable rather than skew-symmetric. -/
theorem unfoldingExampleFolded_not_skewSymmetric :
    unfoldingExampleFoldedᵀ ≠ -unfoldingExampleFolded := by
  intro h
  have h01 : unfoldingExampleFoldedᵀ 0 1 = (-unfoldingExampleFolded) 0 1 := congr_fun₂ h 0 1
  revert h01; decide

/-- `unfoldingExampleBlockMatrix` is a valid Felikson–Shapiro–Tumarkin block unfolding of
`unfoldingExampleFolded` across all mutation words `w : List (Fin 2)`. -/
theorem isBlockUnfolding_unfoldingExample :
    IsBlockUnfolding unfoldingExampleBlockMatrix unfoldingExampleFolded := by
  refine isBlockUnfolding_of_constantBlocks (fun i ↦ by fin_cases i <;> decide)
    unfoldingExampleBlockMatrix unfoldingExampleFolded unfoldingExampleBase
    isSkewSymmetrizer_unfoldingExampleFolded (fun _ _ ↦ rfl) fun i j ↦ ?_
  ext r c
  rfl

end Witness

end ClusterAlgebra

end PaperLib
