/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.QuantumLTCPPADCore.GeneralizedCircuitNash
public import PaperLib.Optimization.GameTheory.BimatrixRational

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Imitation / Hide-and-Seek Reduction from Binary Polymatrix Games to Bimatrix Games

Develops the imitation / hide-and-seek polynomial-time reduction from $n$-player binary polymatrix
games (`GameTheory.PolymatrixGame`) to two-player bimatrix games and rational bimatrix games
(`GameTheory.RatBimatrixGame`), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.GameTheory.IsApproxBimatrixNash`: algebraic $\varepsilon$-approximate mixed-strategy
  Nash equilibrium for a two-player bimatrix game $(A, B)$ over a preordered commutative semiring.
* `PaperLib.GameTheory.polymatrixDiffReward`: bilateral pure-action reward difference
  $A_{v,w}(0, a) - A_{v,w}(1, a)$ along an edge $(v, w)$ of a binary polymatrix game.
* `PaperLib.GameTheory.imitationBimatrixPayoff1`, `PaperLib.GameTheory.imitationBimatrixPayoff2`,
  `PaperLib.GameTheory.imitationBimatrixPayoff`: row, column, and paired payoff matrices for the
  two-player imitation/hide-and-seek simulation with coupling parameter $M$.
* `PaperLib.GameTheory.blockMass`: total probability mass on block $v$ of a strategy vector over
  $\mathrm{Fin}\ n \times \mathrm{Fin}\ 2$.
* `PaperLib.GameTheory.ratImitationBimatrixGame`: rational `GameTheory.RatBimatrixGame`
  realization of the imitation reduction.
* `PaperLib.GameTheory.matchingPenniesPolymatrix`: two-player Matching Pennies encoded as a
  binary polymatrix game on two vertices.

## Main results

* `PaperLib.GameTheory.IsApproxBimatrixNash.row_nonneg`,
  `PaperLib.GameTheory.IsApproxBimatrixNash.row_sum`,
  `PaperLib.GameTheory.IsApproxBimatrixNash.col_nonneg`,
  `PaperLib.GameTheory.IsApproxBimatrixNash.col_sum`,
  `PaperLib.GameTheory.IsApproxBimatrixNash.row_bestResponse`,
  `PaperLib.GameTheory.IsApproxBimatrixNash.col_bestResponse`,
  `PaperLib.GameTheory.IsApproxBimatrixNash.mono`,
  `PaperLib.GameTheory.isApproxBimatrixNash_zero_iff`,
  `PaperLib.GameTheory.isApproxBimatrixNash_submatrix_iff`: component projections, tolerance
  monotonicity, exact ($\varepsilon = 0$) correspondence with `GameTheory.IsBimatrixNash`, and
  bijection reindexing invariance.
* `PaperLib.GameTheory.blockMass_nonneg`, `PaperLib.GameTheory.sum_blockMass_eq_one`:
  nonnegativity and unit-sum conservation for block probability masses.
* `PaperLib.GameTheory.imitationBimatrix_blockMass_bounds`,
  `PaperLib.GameTheory.imitationBimatrix_sound`: quantitative block-mass uniformity and
  unconditional polymatrix-to-bimatrix reduction soundness.
* `PaperLib.GameTheory.ratImitationBimatrixGame_exists_rat_isNash`,
  `PaperLib.GameTheory.ratImitationBimatrixGame_sound_of_isNash`: rational mixed Nash equilibrium
  existence and exact-to-approximate polymatrix equilibrium transfer.
* `PaperLib.GameTheory.exists_ratImitationBimatrixGame_matchingPennies`,
  `PaperLib.GameTheory.not_imitationBimatrix_uniform_of_M_zero`: positive realization at $M = 640$
  and $M = 0$ nonuniformity sharpness witness on `PaperLib.GameTheory.matchingPenniesPolymatrix`.

## References

* X. Chen, X. Deng, and S.-H. Teng, *Settling the complexity of computing two-player Nash
  equilibria*, J. ACM **56** (2009), no. 3, Art. 14.
* C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. **39** (2009), no. 1, 195--259.
* Y. Cai, O. Candogan, C. Daskalakis, and C. H. Papadimitriou, *Zero-Sum Polymatrix Games: A
  Generalization of Minmax*, Math. Oper. Res. **41** (2016), no. 2, 648--655.
* [J. von Neumann, *Zur Theorie der Gesellschaftsspiele*][vonNeumann-1928] (1928), Mathematische
  Annalen **100** (1928), no. 1, 295--320, Section 1, doi:10.1007/BF01448847.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Ch. 2 & Ch. 5, ISBN 978-0-521-83378-3.

## Tags

game theory, polymatrix game, bimatrix game, Nash equilibrium, imitation game
-/

public section

open scoped BigOperators
open Matrix ProbabilityTheory
open _root_.GameTheory

namespace PaperLib.GameTheory

section DefinitionsAndAPI

/-- Algebraic `ε`-approximate mixed-strategy Nash equilibrium for a bimatrix game `(A, B)`. -/
@[expose] def IsApproxBimatrixNash {K α β : Type*} [CommSemiring K] [Preorder K]
    [Fintype α] [Fintype β] (A B : Matrix α β K) (ε : K) (x : α → K) (y : β → K) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j = 1) ∧
    (∀ i, (A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y) + ε) ∧ (∀ j, (Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x) + ε)

/-- Definitional expansion of `IsApproxBimatrixNash`. -/
theorem isApproxBimatrixNash_def {K α β : Type*} [CommSemiring K] [Preorder K]
    [Fintype α] [Fintype β] (A B : Matrix α β K) (ε : K) (x : α → K) (y : β → K) :
    IsApproxBimatrixNash A B ε x y = ((∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ (∀ j, 0 ≤ y j) ∧
      (∑ j, y j = 1) ∧ (∀ i, (A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y) + ε) ∧
      (∀ j, (Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x) + ε)) := rfl

/-- Characterization of `IsApproxBimatrixNash`. -/
@[grind =] theorem isApproxBimatrixNash_iff {K α β : Type*} [CommSemiring K] [Preorder K]
    [Fintype α] [Fintype β] {A B : Matrix α β K} {ε : K} {x : α → K} {y : β → K} :
    IsApproxBimatrixNash A B ε x y ↔ (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ (∀ j, 0 ≤ y j) ∧
      (∑ j, y j = 1) ∧ (∀ i, (A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y) + ε) ∧
      (∀ j, (Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x) + ε) := Iff.rfl

/-- Row strategy coordinates are nonnegative in an approximate bimatrix Nash equilibrium. -/
theorem IsApproxBimatrixNash.row_nonneg {K α β : Type*} [CommSemiring K] [Preorder K]
    [Fintype α] [Fintype β] {A B : Matrix α β K} {ε : K} {x : α → K} {y : β → K}
    (h : IsApproxBimatrixNash A B ε x y) (i : α) : 0 ≤ x i :=
  h.1 i

/-- Row strategy coordinates sum to `1` in an approximate bimatrix Nash equilibrium. -/
theorem IsApproxBimatrixNash.row_sum {K α β : Type*} [CommSemiring K] [Preorder K]
    [Fintype α] [Fintype β] {A B : Matrix α β K} {ε : K} {x : α → K} {y : β → K}
    (h : IsApproxBimatrixNash A B ε x y) : ∑ i, x i = 1 :=
  h.2.1

/-- Column strategy coordinates are nonnegative in an approximate bimatrix Nash equilibrium. -/
theorem IsApproxBimatrixNash.col_nonneg {K α β : Type*} [CommSemiring K] [Preorder K]
    [Fintype α] [Fintype β] {A B : Matrix α β K} {ε : K} {x : α → K} {y : β → K}
    (h : IsApproxBimatrixNash A B ε x y) (j : β) : 0 ≤ y j :=
  h.2.2.1 j

/-- Column strategy coordinates sum to `1` in an approximate bimatrix Nash equilibrium. -/
theorem IsApproxBimatrixNash.col_sum {K α β : Type*} [CommSemiring K] [Preorder K]
    [Fintype α] [Fintype β] {A B : Matrix α β K} {ε : K} {x : α → K} {y : β → K}
    (h : IsApproxBimatrixNash A B ε x y) : ∑ j, y j = 1 :=
  h.2.2.2.1

/-- Row best-response inequality `(A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y) + ε` in an approximate bimatrix Nash
equilibrium. -/
theorem IsApproxBimatrixNash.row_bestResponse {K α β : Type*} [CommSemiring K] [Preorder K]
    [Fintype α] [Fintype β] {A B : Matrix α β K} {ε : K} {x : α → K} {y : β → K}
    (h : IsApproxBimatrixNash A B ε x y) (i : α) : (A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y) + ε :=
  h.2.2.2.2.1 i

/-- Column best-response inequality `(Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x) + ε` in an approximate bimatrix
Nash equilibrium. -/
theorem IsApproxBimatrixNash.col_bestResponse {K α β : Type*} [CommSemiring K] [Preorder K]
    [Fintype α] [Fintype β] {A B : Matrix α β K} {ε : K} {x : α → K} {y : β → K}
    (h : IsApproxBimatrixNash A B ε x y) (j : β) : (Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x) + ε :=
  h.2.2.2.2.2 j

/-- Monotonicity of `IsApproxBimatrixNash` in the approximation tolerance `ε`. -/
theorem IsApproxBimatrixNash.mono {K α β : Type*} [CommSemiring K] [Preorder K]
    [AddLeftMono K] [Fintype α] [Fintype β] {A B : Matrix α β K} {ε₁ ε₂ : K}
    {x : α → K} {y : β → K} (h : IsApproxBimatrixNash A B ε₁ x y) (hε : ε₁ ≤ ε₂) :
    IsApproxBimatrixNash A B ε₂ x y :=
  ⟨h.row_nonneg, h.row_sum, h.col_nonneg, h.col_sum,
    fun i ↦ (h.row_bestResponse i).trans (add_le_add_right hε _),
    fun j ↦ (h.col_bestResponse j).trans (add_le_add_right hε _)⟩

/-- `0`-approximate bimatrix Nash equilibrium coincides with exact `IsBimatrixNash`. -/
theorem isApproxBimatrixNash_zero_iff {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} {x : Fin m → K} {y : Fin n → K} :
    IsApproxBimatrixNash A B 0 x y ↔ IsBimatrixNash A B x y := by
  simp only [isApproxBimatrixNash_iff, isBimatrixNash_iff, add_zero]

/-- Reindexing equivalence for `IsApproxBimatrixNash` along strategy-space bijections. -/
theorem isApproxBimatrixNash_submatrix_iff {K α₁ β₁ α₂ β₂ : Type*} [CommSemiring K]
    [Preorder K] [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂] (e₁ : α₁ ≃ α₂)
    (e₂ : β₁ ≃ β₂) {A B : Matrix α₂ β₂ K} {ε : K} {x : α₂ → K} {y : β₂ → K} :
    IsApproxBimatrixNash (A.submatrix e₁ e₂) (B.submatrix e₁ e₂) ε (x ∘ e₁) (y ∘ e₂) ↔
      IsApproxBimatrixNash A B ε x y := by
  have hAy (i : α₁) : ((A.submatrix e₁ e₂) *ᵥ (y ∘ e₂)) i = (A *ᵥ y) (e₁ i) :=
    e₂.sum_comp fun j ↦ A (e₁ i) j * y j
  have hBx (j : β₁) : ((B.submatrix e₁ e₂)ᵀ *ᵥ (x ∘ e₁)) j = (Bᵀ *ᵥ x) (e₂ j) :=
    e₁.sum_comp fun i ↦ B i (e₂ j) * x i
  simp only [isApproxBimatrixNash_iff, dotProduct, Function.comp_apply, e₁.forall_congr_left,
    e₂.forall_congr_left, Equiv.apply_symm_apply, e₁.sum_comp, e₂.sum_comp, hAy, hBx,
    e₁.sum_comp (fun i ↦ x i * (A *ᵥ y) i), e₂.sum_comp (fun j ↦ y j * (Bᵀ *ᵥ x) j)]

/-- Bilateral pure-action reward difference along edge `(v, w)` of `Γ`. -/
noncomputable def polymatrixDiffReward {n : ℕ} (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2))
    (v w : Fin n) (a : Fin 2) : ℝ := by
  classical exact if Γ.graph.Adj v w then Γ.payoffMatrix v w 0 a - Γ.payoffMatrix v w 1 a else 0

/-- Definitional expansion of `polymatrixDiffReward`. -/
theorem polymatrixDiffReward_def {n : ℕ} (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2))
    [DecidableRel Γ.graph.Adj] (v w : Fin n) (a : Fin 2) :
    polymatrixDiffReward Γ v w a =
      if Γ.graph.Adj v w then Γ.payoffMatrix v w 0 a - Γ.payoffMatrix v w 1 a else 0 := by
  classical
  dsimp only [polymatrixDiffReward]
  split_ifs <;> rfl

/-- Row player's payoff matrix in the two-player imitation/hide-and-seek simulation. -/
@[expose] def imitationBimatrixPayoff1 (n : ℕ) (M : ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ := Matrix.of fun p q ↦
  (if p.1 = q.1 ∧ p.2 = 0 then (if q.2 = 0 then (2 : ℝ) else -2) else 0) -
    M * (if p.1 = q.1 then 1 else 0)

/-- Definitional expansion of `imitationBimatrixPayoff1`. -/
theorem imitationBimatrixPayoff1_def (n : ℕ) (M : ℝ) :
    imitationBimatrixPayoff1 n M = Matrix.of fun p q ↦
      (if p.1 = q.1 ∧ p.2 = 0 then (if q.2 = 0 then (2 : ℝ) else -2) else 0) -
        M * (if p.1 = q.1 then 1 else 0) := rfl

/-- Entrywise evaluation of `imitationBimatrixPayoff1`. -/
@[grind =] theorem imitationBimatrixPayoff1_apply (n : ℕ) (M : ℝ) (p q : Fin n × Fin 2) :
    imitationBimatrixPayoff1 n M p q =
      (if p.1 = q.1 ∧ p.2 = 0 then (if q.2 = 0 then (2 : ℝ) else -2) else 0) -
        M * (if p.1 = q.1 then 1 else 0) := rfl

/-- Column player's payoff matrix in the two-player imitation/hide-and-seek simulation of `Γ`. -/
noncomputable def imitationBimatrixPayoff2 {n : ℕ} (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2))
    (M : ℝ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ := Matrix.of fun p q ↦
  (if q.2 = 0 then polymatrixDiffReward Γ q.1 p.1 p.2 else 0) + M * (if p.1 = q.1 then 1 else 0)

/-- Definitional expansion of `imitationBimatrixPayoff2`. -/
theorem imitationBimatrixPayoff2_def {n : ℕ} (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2))
    (M : ℝ) :
    imitationBimatrixPayoff2 Γ M = Matrix.of fun p q ↦
      (if q.2 = 0 then polymatrixDiffReward Γ q.1 p.1 p.2 else 0) +
        M * (if p.1 = q.1 then 1 else 0) := by rfl

/-- Entrywise evaluation of `imitationBimatrixPayoff2`. -/
@[grind =] theorem imitationBimatrixPayoff2_apply {n : ℕ}
    (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2)) (M : ℝ) (p q : Fin n × Fin 2) :
    imitationBimatrixPayoff2 Γ M p q =
      (if q.2 = 0 then polymatrixDiffReward Γ q.1 p.1 p.2 else 0) +
        M * (if p.1 = q.1 then 1 else 0) := by rfl

/-- Pair of payoff matrices `(A, B)` reducing `Γ` to a two-player bimatrix game. -/
@[expose] noncomputable def imitationBimatrixPayoff {n : ℕ}
    (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2)) (M : ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ × Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  (imitationBimatrixPayoff1 n M, imitationBimatrixPayoff2 Γ M)

/-- Definitional expansion of `imitationBimatrixPayoff`. -/
theorem imitationBimatrixPayoff_def {n : ℕ} (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2))
    (M : ℝ) :
    imitationBimatrixPayoff Γ M =
      (imitationBimatrixPayoff1 n M, imitationBimatrixPayoff2 Γ M) := rfl

/-- First (row-player) matrix of `imitationBimatrixPayoff`. -/
@[simp] theorem imitationBimatrixPayoff_fst {n : ℕ} (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2))
    (M : ℝ) : (imitationBimatrixPayoff Γ M).1 = imitationBimatrixPayoff1 n M := rfl

/-- Second (column-player) matrix of `imitationBimatrixPayoff`. -/
@[simp] theorem imitationBimatrixPayoff_snd {n : ℕ} (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2))
    (M : ℝ) : (imitationBimatrixPayoff Γ M).2 = imitationBimatrixPayoff2 Γ M := rfl

/-- Total probability mass placed by `z : Fin n × Fin 2 → ℝ` on block `v : Fin n`. -/
@[expose] def blockMass {n : ℕ} (z : Fin n × Fin 2 → ℝ) (v : Fin n) : ℝ := z (v, 0) + z (v, 1)

/-- Definitional expansion of `blockMass`. -/
theorem blockMass_def {n : ℕ} (z : Fin n × Fin 2 → ℝ) (v : Fin n) :
    blockMass z v = z (v, 0) + z (v, 1) := rfl

/-- Evaluation equation for `blockMass`. -/
@[grind =] theorem blockMass_apply {n : ℕ} (z : Fin n × Fin 2 → ℝ) (v : Fin n) :
    blockMass z v = z (v, 0) + z (v, 1) := rfl

/-- Nonnegativity of `blockMass z v` for a coordinatewise nonnegative vector `z`. -/
theorem blockMass_nonneg {n : ℕ} {z : Fin n × Fin 2 → ℝ} (hz : ∀ k, 0 ≤ z k) (v : Fin n) :
    0 ≤ blockMass z v :=
  add_nonneg (hz (v, 0)) (hz (v, 1))

/-- Conservation of unit total probability mass across blocks. -/
theorem sum_blockMass_eq_one {n : ℕ} {z : Fin n × Fin 2 → ℝ} (hz : ∑ k, z k = 1) :
    ∑ v : Fin n, blockMass z v = 1 := by
  rw [Fintype.sum_prod_type] at hz
  simpa only [Fin.sum_univ_two, Fin.isValue, blockMass_apply] using hz

end DefinitionsAndAPI

section Soundness

private lemma eq_blockMass_mul {n : ℕ} {z : Fin n × Fin 2 → ℝ} {w : Fin n}
    (hw : 0 < blockMass z w) :
    z (w, 0) = blockMass z w * (z (w, 0) / blockMass z w) ∧
      z (w, 1) = blockMass z w * (1 - z (w, 0) / blockMass z w) :=
  ⟨by field_simp, by simp only [blockMass_apply] at hw ⊢; field_simp; ring⟩

private lemma sum_erase_const {n : ℕ} (hn : 0 < n) (u : Fin n) (c : ℝ) :
    ∑ _w ∈ Finset.univ.erase u, c = ((n : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

private lemma div_le_mul_of_ge_half_inv {n : ℕ} (hn : 0 < n) {m a : ℝ} (ha : 0 ≤ a)
    (hm : 1 / (2 * (n : ℝ)) ≤ m) : a / m ≤ 2 * (n : ℝ) * a := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_le_iff₀ (lt_of_lt_of_le (by positivity) hm)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * (n : ℝ) * a),
      show (1 / (2 * (n : ℝ))) * (2 * (n : ℝ) * a) = a by field_simp])

private lemma imitationBimatrix_mulVec_zero {n : ℕ} (M : ℝ) (y : Fin n × Fin 2 → ℝ)
    (v : Fin n) :
    (imitationBimatrixPayoff1 n M *ᵥ y) (v, 0) = 2 * (y (v, 0) - y (v, 1)) - M * blockMass y v := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single v
    (fun w _ hw ↦ by
      simp only [imitationBimatrixPayoff1_apply, Fin.sum_univ_two, Fin.isValue, hw.symm, false_and,
        ↓reduceIte, mul_zero, sub_self, zero_mul, add_zero])
    (fun hv ↦ absurd (Finset.mem_univ v) hv)]
  simp only [imitationBimatrixPayoff1_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte,
    true_and, mul_one, blockMass_apply]
  ring

private lemma imitationBimatrix_mulVec_one {n : ℕ} (M : ℝ) (y : Fin n × Fin 2 → ℝ) (v : Fin n) :
    (imitationBimatrixPayoff1 n M *ᵥ y) (v, 1) = -M * blockMass y v := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single v
    (fun w _ hw ↦ by
      simp only [imitationBimatrixPayoff1_apply, Fin.sum_univ_two, Fin.isValue, hw.symm, false_and,
        ↓reduceIte, mul_zero, sub_self, zero_mul, add_zero])
    (fun hv ↦ absurd (Finset.mem_univ v) hv)]
  simp only [imitationBimatrixPayoff1_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, and_false,
    ↓reduceIte, mul_one, zero_sub, blockMass_apply]
  ring

private lemma imitationBimatrix_transpose_mulVec_zero {n : ℕ}
    (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2)) (M : ℝ) (x : Fin n × Fin 2 → ℝ) (w : Fin n) :
    ((imitationBimatrixPayoff2 Γ M)ᵀ *ᵥ x) (w, 0) =
      (∑ v : Fin n,
        (polymatrixDiffReward Γ w v 0 * x (v, 0) + polymatrixDiffReward Γ w v 1 * x (v, 1))) +
        M * blockMass x w := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.transpose_apply, imitationBimatrixPayoff2_apply,
    ↓reduceIte, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, blockMass_apply]
  ring

private lemma imitationBimatrix_transpose_mulVec_one {n : ℕ}
    (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2)) (M : ℝ) (x : Fin n × Fin 2 → ℝ) (w : Fin n) :
    ((imitationBimatrixPayoff2 Γ M)ᵀ *ᵥ x) (w, 1) = M * blockMass x w := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single w
    (fun v _ hv ↦ by
      simp only [Matrix.transpose_apply, imitationBimatrixPayoff2_apply, Fin.sum_univ_two,
        Fin.isValue, one_ne_zero, ↓reduceIte, hv, mul_zero, zero_mul, add_zero])
    (fun hw ↦ absurd (Finset.mem_univ w) hw)]
  simp only [Matrix.transpose_apply, imitationBimatrixPayoff2_apply, Fin.sum_univ_two, Fin.isValue,
    one_ne_zero, ↓reduceIte, mul_one, zero_add, blockMass_apply]
  ring

private lemma diffReward_convex_bound {n : ℕ} (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2))
    {D : ℝ} (hD : ∀ v w a, |polymatrixDiffReward Γ v w a| ≤ D) (v w : Fin n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |polymatrixDiffReward Γ v w 0 * p + polymatrixDiffReward Γ v w 1 * (1 - p)| ≤ D := by
  have h0 := abs_mul (polymatrixDiffReward Γ v w 0) p
  have h1 := abs_mul (polymatrixDiffReward Γ v w 1) (1 - p)
  rw [abs_of_nonneg hp0] at h0
  rw [abs_of_nonneg (sub_nonneg.mpr hp1)] at h1
  linarith [abs_add_le (polymatrixDiffReward Γ v w 0 * p) (polymatrixDiffReward Γ v w 1 * (1 - p)),
    mul_le_mul_of_nonneg_right (hD v w 0) hp0,
    mul_le_mul_of_nonneg_right (hD v w 1) (sub_nonneg.mpr hp1)]

private lemma imitationBimatrix_dot_upper {n : ℕ} {M : ℝ} {x y : Fin n × Fin 2 → ℝ}
    (hx_nn : ∀ k, 0 ≤ x k) (hy_nn : ∀ k, 0 ≤ y k) (hx_sum : ∑ k, x k = 1)
    (hy_sum : ∑ k, y k = 1) :
    x ⬝ᵥ (imitationBimatrixPayoff1 n M *ᵥ y) ≤
      2 - M * ∑ u : Fin n, blockMass x u * blockMass y u := by
  have hX_sum := sum_blockMass_eq_one hx_sum
  have hY_sum := sum_blockMass_eq_one hy_sum
  have hterm (u : Fin n) :
      x (u, 0) * (2 * (y (u, 0) - y (u, 1)) - M * blockMass y u) +
          x (u, 1) * (-M * blockMass y u) ≤
        2 * blockMass x u - M * (blockMass x u * blockMass y u) := by
    have hY_le := hY_sum ▸ Finset.single_le_sum (fun w _ ↦ blockMass_nonneg hy_nn w)
      (Finset.mem_univ u)
    have h2y : x (u, 0) * (2 * (y (u, 0) - y (u, 1))) ≤ x (u, 0) * 2 :=
      mul_le_mul_of_nonneg_left (by simp only [blockMass_apply] at hY_le; linarith [hy_nn (u, 1)])
        (hx_nn (u, 0))
    have hx1_nn : (0 : ℝ) ≤ 2 * x (u, 1) := mul_nonneg (by norm_num) (hx_nn (u, 1))
    simp only [blockMass_apply]
    linarith
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, imitationBimatrix_mulVec_zero,
    imitationBimatrix_mulVec_one]
  exact (Finset.sum_le_sum fun u _ ↦ hterm u).trans_eq
    (by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hX_sum, mul_one])

private lemma imitationBimatrix_transpose_dot_upper {n : ℕ}
    (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2)) {M D : ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ v w a, |polymatrixDiffReward Γ v w a| ≤ D) {x y : Fin n × Fin 2 → ℝ}
    (hx_nn : ∀ k, 0 ≤ x k) (hy_nn : ∀ k, 0 ≤ y k) (hx_sum : ∑ k, x k = 1)
    (hy_sum : ∑ k, y k = 1) :
    y ⬝ᵥ ((imitationBimatrixPayoff2 Γ M)ᵀ *ᵥ x) ≤
      D + M * ∑ u : Fin n, blockMass x u * blockMass y u := by
  have hX_sum := sum_blockMass_eq_one hx_sum
  have hY_sum := sum_blockMass_eq_one hy_sum
  have hterm (w : Fin n) :
      y (w, 0) * ((∑ u : Fin n, (polymatrixDiffReward Γ w u 0 * x (u, 0) +
          polymatrixDiffReward Γ w u 1 * x (u, 1))) + M * blockMass x w) +
          y (w, 1) * (M * blockMass x w) ≤
        D * blockMass y w + M * (blockMass x w * blockMass y w) := by
    have hsum_bd : ∑ u : Fin n, (polymatrixDiffReward Γ w u 0 * x (u, 0) +
        polymatrixDiffReward Γ w u 1 * x (u, 1)) ≤ D :=
      (Finset.sum_le_sum fun u _ ↦ add_le_add
        (mul_le_mul_of_nonneg_right ((abs_le.mp (hD w u 0)).2) (hx_nn (u, 0)))
        (mul_le_mul_of_nonneg_right ((abs_le.mp (hD w u 1)).2) (hx_nn (u, 1)))).trans_eq
          (by simp_rw [← mul_add, ← blockMass_apply, ← Finset.mul_sum, hX_sum, mul_one])
    have hy0_bd := mul_le_mul_of_nonneg_left hsum_bd (hy_nn (w, 0))
    have hy1_nn : 0 ≤ D * y (w, 1) := mul_nonneg hD_nn (hy_nn (w, 1))
    simp only [blockMass_apply]
    linarith
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, imitationBimatrix_transpose_mulVec_zero,
    imitationBimatrix_transpose_mulVec_one]
  exact (Finset.sum_le_sum fun w _ ↦ hterm w).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hY_sum, mul_one])

/-- Block-mass uniformity bounds: every block mass `blockMass x v` and `blockMass y v` in an
`ε`-approximate bimatrix Nash equilibrium lies within `n^2 * (D + 2 + 2 * ε) / M` of `1 / n`. -/
theorem imitationBimatrix_blockMass_bounds {n : ℕ} (hn : 0 < n)
    (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2)) {M D ε : ℝ} (hM : 0 < M)
    (hD : ∀ v w a, |polymatrixDiffReward Γ v w a| ≤ D) {x y : Fin n × Fin 2 → ℝ}
    (hNash : IsApproxBimatrixNash (imitationBimatrixPayoff Γ M).1
      (imitationBimatrixPayoff Γ M).2 ε x y) (hε : 0 ≤ ε) (v : Fin n) :
    |blockMass x v - 1 / (n : ℝ)| ≤ (n : ℝ) ^ 2 * (D + 2 + 2 * ε) / M ∧
      |blockMass y v - 1 / (n : ℝ)| ≤ (n : ℝ) ^ 2 * (D + 2 + 2 * ε) / M := by
  -- Step 1: Extract block-mass nonnegativity, unit sums, and expected payoff bounds.
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hD ⟨0, hn⟩ ⟨0, hn⟩ 0)
  have hX_nn (u : Fin n) : 0 ≤ blockMass x u := blockMass_nonneg hNash.row_nonneg u
  have hX_sum := sum_blockMass_eq_one hNash.row_sum
  have hY_sum := sum_blockMass_eq_one hNash.col_sum
  have hA_dot := imitationBimatrix_dot_upper (M := M)
    hNash.row_nonneg hNash.col_nonneg hNash.row_sum hNash.col_sum
  have hB_dot := imitationBimatrix_transpose_dot_upper (M := M) Γ hD_nn hD
    hNash.row_nonneg hNash.col_nonneg hNash.row_sum hNash.col_sum
  -- Step 2: Compare against pure evasion/imitation actions `(u, 1)`.
  have hY_inf (u : Fin n) : M * ∑ k, blockMass x k * blockMass y k ≤ M * blockMass y u + 2 + ε := by
    have hu := hNash.row_bestResponse (u, 1)
    rw [imitationBimatrixPayoff_fst, imitationBimatrix_mulVec_one] at hu
    linarith [hA_dot]
  have hX_sup (u : Fin n) : M * blockMass x u ≤ D + M * ∑ k, blockMass x k * blockMass y k + ε := by
    have hu := hNash.col_bestResponse (u, 1)
    rw [imitationBimatrixPayoff_snd, imitationBimatrix_transpose_mulVec_one] at hu
    linarith [hB_dot]
  -- Step 3: Derive the lower bound on `blockMass y` from a heavy row block `w0`.
  obtain ⟨w0, hw0⟩ : ∃ w0 : Fin n, 1 / (n : ℝ) ≤ blockMass x w0 := by
    by_contra hlt
    push Not at hlt
    have hs := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun w _ ↦ hlt w
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_self hnR.ne', hX_sum] at hs
    exact lt_irrefl 1 hs
  set δ0 := (D + 2 + 2 * ε) / M
  have hδ0_nn : 0 ≤ δ0 := by positivity
  have hMδ0 : M * δ0 = D + 2 + 2 * ε := by
    dsimp only [δ0]
    field_simp
  have hY_low (u : Fin n) : 1 / (n : ℝ) - δ0 ≤ blockMass y u := by
    have hXw0 := (div_eq_mul_one_div M n ▸ mul_le_mul_of_nonneg_left hw0 hM.le).trans (hX_sup w0)
    have hMn : M * (1 / (n : ℝ)) = M / n := by ring
    linarith [le_of_mul_le_mul_left (by linarith [hY_inf u, hMδ0] :
      M * (1 / (n : ℝ)) ≤ M * (blockMass y u + δ0)) hM]
  -- Step 4: Transfer block-mass bounds via complement sums on `Finset.univ.erase u`.
  have hinv : ((n : ℝ) - 1) * (1 / (n : ℝ)) = 1 - 1 / (n : ℝ) := by field_simp
  have hY_up (u : Fin n) : blockMass y u ≤ 1 / (n : ℝ) + ((n : ℝ) - 1) * δ0 := by
    have hs := (sum_erase_const hn u _).symm.trans_le (Finset.sum_le_sum fun w _ ↦ hY_low w)
    linarith [(Finset.add_sum_erase Finset.univ (blockMass y) (Finset.mem_univ u)).trans hY_sum]
  have hXY_up : ∑ k, blockMass x k * blockMass y k ≤ 1 / (n : ℝ) + ((n : ℝ) - 1) * δ0 :=
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hY_up k) (hX_nn k)).trans_eq
      (by rw [← Finset.sum_mul, hX_sum, one_mul])
  have hX_up (u : Fin n) : blockMass x u ≤ 1 / (n : ℝ) + (n : ℝ) * δ0 := le_of_mul_le_mul_left
    (by linarith [mul_le_mul_of_nonneg_left hXY_up hM.le, hX_sup u, hMδ0]) hM
  have hX_low (u : Fin n) : 1 / (n : ℝ) - ((n : ℝ) - 1) * ((n : ℝ) * δ0) ≤ blockMass x u := by
    have hs := (Finset.sum_le_sum fun w _ ↦ hX_up w).trans_eq (sum_erase_const hn u _)
    linarith [(Finset.add_sum_erase Finset.univ (blockMass x) (Finset.mem_univ u)).trans hX_sum]
  have hδ_eq : (n : ℝ) * ((n : ℝ) * δ0) = (n : ℝ) ^ 2 * (D + 2 + 2 * ε) / M := by
    dsimp only [δ0]
    ring
  have hY_bd := hδ_eq ▸ le_mul_of_one_le_left (mul_nonneg hnR.le hδ0_nn) hn1
  have hδ0_bd := (le_mul_of_one_le_left hδ0_nn hn1).trans hY_bd
  have hY_up_bd := (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) - 1 ≤ n) hδ0_nn).trans hY_bd
  have hX_low_bd := (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) - 1 ≤ n)
    (mul_nonneg hnR.le hδ0_nn)).trans hδ_eq.le
  exact ⟨abs_sub_le_iff.mpr ⟨by linarith [hX_up v], by linarith [hX_low v]⟩,
    abs_sub_le_iff.mpr ⟨by linarith [hY_up v], by linarith [hY_low v]⟩⟩

private lemma block_markov_regret {n : ℕ} {z : Fin n × Fin 2 → ℝ} {r : Fin n × Fin 2 → ℝ}
    {ε : ℝ} (hz_nn : ∀ k, 0 ≤ z k) (hz_sum : ∑ k, z k = 1) (hbr : ∀ k, r k ≤ z ⬝ᵥ r + ε)
    (v : Fin n) (hv : 0 < blockMass z v) :
    let q := z (v, 0) / blockMass z v
    (1 - q) * (r (v, 0) - r (v, 1)) ≤ ε / blockMass z v ∧
      q * (r (v, 1) - r (v, 0)) ≤ ε / blockMass z v := by
  intro q
  set V := z ⬝ᵥ r + ε
  have hterm_nn (u : Fin n) :
      0 ≤ blockMass z u * V - (z (u, 0) * r (u, 0) + z (u, 1) * r (u, 1)) := by
    have h0 := mul_le_mul_of_nonneg_left (hbr (u, 0)) (hz_nn (u, 0))
    have h1 := mul_le_mul_of_nonneg_left (hbr (u, 1)) (hz_nn (u, 1))
    simp only [blockMass_apply]
    linarith
  have hsum_eq : ∑ u : Fin n,
      (blockMass z u * V - (z (u, 0) * r (u, 0) + z (u, 1) * r (u, 1))) = ε := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_blockMass_eq_one hz_sum, one_mul,
      show ∑ u : Fin n, (z (u, 0) * r (u, 0) + z (u, 1) * r (u, 1)) = z ⬝ᵥ r by
        rw [dotProduct, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]]
    dsimp only [V]
    ring
  have hterm_le := hsum_eq ▸ Finset.single_le_sum (fun u _ ↦ hterm_nn u) (Finset.mem_univ v)
  have hbr0 := mul_le_mul_of_nonneg_left (hbr (v, 0)) hv.le
  have hbr1 := mul_le_mul_of_nonneg_left (hbr (v, 1)) hv.le
  obtain ⟨hz0, hz1⟩ := eq_blockMass_mul hv
  constructor <;> rw [le_div_iff₀ hv]
  · linarith [show (1 - q) * (r (v, 0) - r (v, 1)) * blockMass z v =
      blockMass z v * r (v, 0) - (z (v, 0) * r (v, 0) + z (v, 1) * r (v, 1)) by rw [hz0, hz1]; ring]
  · linarith [show q * (r (v, 1) - r (v, 0)) * blockMass z v =
      blockMass z v * r (v, 1) - (z (v, 0) * r (v, 0) + z (v, 1) * r (v, 1)) by rw [hz0, hz1]; ring]

private lemma imitationBimatrix_branch {nR D ε₁ ε₂ Yv Δv η B : ℝ} {GB GA : ℝ}
    (hnR : 0 < nR) (hYv : 0 < Yv) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hη : 0 ≤ η)
    {pv qv : ℝ} (_hp0 : 0 ≤ pv) (hp1 : pv ≤ 1)
    (hGB_approx : 1 / nR * Δv - (η / nR - 4 * ε₂) ≤ GB)
    (hGA : 4 * Yv * (qv - 1 / 2) = GA) (hq_reg : (1 - qv) * GB ≤ ε₂)
    (hp_reg : (1 - pv) * GA ≤ ε₁) (hΔ_le : Δv ≤ nR * D) (hηB : η ≤ B)
    (hε1Y_B : ε₁ / Yv * (nR * D) ≤ B) : (1 - pv) * Δv ≤ B := by
  by_cases hgt : η < Δv
  · have hscaled : η / nR < 1 / nR * Δv := by
      rw [one_div, inv_mul_eq_div]
      exact (div_lt_div_iff_of_pos_right hnR).mpr hgt
    have hGB_pos : 0 < GB := lt_of_le_of_lt (by positivity) (by linarith : 4 * ε₂ < GB)
    have hqv_ge : 1 - ε₂ / GB ≤ qv := by linarith [(le_div_iff₀ hGB_pos).mpr hq_reg]
    have hratio : ε₂ / GB < 1 / 4 := (div_lt_iff₀ hGB_pos).mpr (by linarith)
    have hGA_gt : Yv < GA := by
      rw [← hGA]
      nlinarith
    have hpv_le : 1 - pv ≤ ε₁ / Yv := (le_div_iff₀ hYv).mpr
      ((mul_le_mul_of_nonneg_left hGA_gt.le (sub_nonneg.mpr hp1)).trans hp_reg)
    exact (mul_le_mul hpv_le hΔ_le (by linarith) (div_nonneg hε₁ hYv.le)).trans hε1Y_B
  · push Not at hgt
    rcases le_total Δv 0 with hle | hge
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1) hle).trans (hη.trans hηB)
    · exact ((mul_le_of_le_one_left hge (by linarith)).trans hgt).trans hηB

/-- Unconditional polymatrix-to-bimatrix reduction soundness: for `M ≥ 2 * n^3 * (D + 2 + 2 * ε)`,
the block-normalized profile of any `ε`-approximate bimatrix Nash equilibrium is an
`(8 * n^2 * ε + 4 * n^3 * D * ε + n^4 * D * (D + 2 + 2 * ε) / M)`-approximate mixed Nash
equilibrium of `Γ`. -/
theorem imitationBimatrix_sound {n : ℕ} (hn : 0 < n)
    (Γ : PolymatrixGame (Fin n) (fun _ ↦ Fin 2)) {M D ε : ℝ} (hM : 0 < M)
    (hε : 0 ≤ ε) (hD : ∀ v w a, |polymatrixDiffReward Γ v w a| ≤ D)
    (hM_big : 2 * (n : ℝ) ^ 3 * (D + 2 + 2 * ε) ≤ M) {x y : Fin n × Fin 2 → ℝ}
    (hNash : IsApproxBimatrixNash (imitationBimatrixPayoff Γ M).1
      (imitationBimatrixPayoff Γ M).2 ε x y) :
    Γ.IsApproxMixedNash (8 * (n : ℝ) ^ 2 * ε + 4 * (n : ℝ) ^ 3 * D * ε +
      (n : ℝ) ^ 4 * D * (D + 2 + 2 * ε) / M)
      (binaryMixedProfile fun v ↦ x (v, 0) / blockMass x v) := by
  -- Step 1: Establish uniform `1 / (2 * n)` lower bounds on block masses and normalization weights.
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hD ⟨0, hn⟩ ⟨0, hn⟩ 0)
  set δ := (n : ℝ) ^ 2 * (D + 2 + 2 * ε) / M
  have hmass (v : Fin n) : 1 / (2 * (n : ℝ)) ≤ blockMass x v ∧
      1 / (2 * (n : ℝ)) ≤ blockMass y v := by
    obtain ⟨hx_bd, hy_bd⟩ := imitationBimatrix_blockMass_bounds hn Γ hM hD hNash hε v
    have hδ_le : δ ≤ 1 / (2 * (n : ℝ)) := by
      dsimp only [δ]
      rw [div_le_div_iff₀ hM (by positivity : 0 < 2 * (n : ℝ))]
      nlinarith
    have hhalf : 1 / (n : ℝ) - 1 / (2 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
      field_simp
      ring
    exact ⟨by linarith [(abs_le.mp hx_bd).1], by linarith [(abs_le.mp hy_bd).1]⟩
  let p : Fin n → ℝ := fun v ↦ x (v, 0) / blockMass x v
  let q : Fin n → ℝ := fun v ↦ y (v, 0) / blockMass y v
  have hp_bd (v : Fin n) : 0 ≤ p v ∧ p v ≤ 1 := by
    have hXv : 0 < blockMass x v := lt_of_lt_of_le (by positivity) (hmass v).1
    exact ⟨div_nonneg (hNash.row_nonneg (v, 0)) hXv.le,
      (div_le_one hXv).mpr (by simp only [blockMass_apply]; linarith [hNash.row_nonneg (v, 1)])⟩
  rw [PolymatrixGame.isApproxMixedNash_iff]
  refine ⟨isProbDist_binaryMixedProfile_iff.mpr hp_bd, fun v i ↦ ?_⟩
  -- Step 2: Apply Markov regret within block `v` and express row/column payoff gaps `GA` and `GB`.
  have hXv : 0 < blockMass x v := lt_of_lt_of_le (by positivity) (hmass v).1
  have hYv : 0 < blockMass y v := lt_of_lt_of_le (by positivity) (hmass v).2
  have hreg1 := block_markov_regret hNash.row_nonneg hNash.row_sum hNash.row_bestResponse v hXv
  have hreg2 := block_markov_regret hNash.col_nonneg hNash.col_sum hNash.col_bestResponse v hYv
  dsimp only at hreg1 hreg2
  set ε₁ := ε / blockMass x v
  set ε₂ := ε / blockMass y v
  have hε₁_le := div_le_mul_of_ge_half_inv hn hε (hmass v).1
  have hε₂_le := div_le_mul_of_ge_half_inv hn hε (hmass v).2
  classical
  set Δv := Γ.pureActionReward v (binaryMixedProfile p) 0 -
    Γ.pureActionReward v (binaryMixedProfile p) 1
  have hΔv_eq : Δv = ∑ w : Fin n,
      (polymatrixDiffReward Γ v w 0 * p w + polymatrixDiffReward Γ v w 1 * (1 - p w)) := by
    dsimp only [Δv]
    rw [PolymatrixGame.pureActionReward_binaryMixedProfile_sub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [polymatrixDiffReward_def]
    split_ifs <;> ring
  have hΔv_bd : |Δv| ≤ (n : ℝ) * D := by
    rw [hΔv_eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ ↦
      diffReward_convex_bound Γ hD v w (hp_bd w).1 (hp_bd w).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  set GB := ((imitationBimatrixPayoff Γ M).2ᵀ *ᵥ x) (v, 0) -
    ((imitationBimatrixPayoff Γ M).2ᵀ *ᵥ x) (v, 1)
  have hGB_approx : |GB - (1 / (n : ℝ)) * Δv| ≤ (n : ℝ) * D * δ := by
    have hGB_eq : GB = ∑ w : Fin n, blockMass x w *
        (polymatrixDiffReward Γ v w 0 * p w + polymatrixDiffReward Γ v w 1 * (1 - p w)) := by
      dsimp only [GB]
      rw [imitationBimatrixPayoff_snd, imitationBimatrix_transpose_mulVec_zero,
        imitationBimatrix_transpose_mulVec_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      obtain ⟨hx0, hx1⟩ := eq_blockMass_mul (lt_of_lt_of_le (by positivity) (hmass w).1)
      rw [hx0, hx1]
      dsimp only [p]
      ring
    have hbd (w : Fin n) : |(blockMass x w - 1 / (n : ℝ)) *
        (polymatrixDiffReward Γ v w 0 * p w + polymatrixDiffReward Γ v w 1 * (1 - p w))| ≤
        δ * D := by
      rw [abs_mul]
      exact mul_le_mul (imitationBimatrix_blockMass_bounds hn Γ hM hD hNash hε w).1
        (diffReward_convex_bound Γ hD v w (hp_bd w).1 (hp_bd w).2) (abs_nonneg _) (by positivity)
    rw [hGB_eq, hΔv_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ ↦ hbd w).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [δ]
          ring))
  set GA := ((imitationBimatrixPayoff Γ M).1 *ᵥ y) (v, 0) -
    ((imitationBimatrixPayoff Γ M).1 *ᵥ y) (v, 1)
  have hGA_eq : 4 * blockMass y v * (q v - 1 / 2) = GA := by
    dsimp only [GA]
    rw [imitationBimatrixPayoff_fst, imitationBimatrix_mulVec_zero, imitationBimatrix_mulVec_one]
    obtain ⟨hy0, hy1⟩ := eq_blockMass_mul hYv
    rw [hy0, hy1]
    dsimp only [q]
    ring
  -- Step 3: Bound the threshold error `η` and regret product `ε₁ / Y_v * (n * D)` by `B`.
  set SB := (n : ℝ) * D * δ
  set η := (n : ℝ) * (4 * ε₂ + SB)
  set B := 8 * (n : ℝ) ^ 2 * ε + 4 * (n : ℝ) ^ 3 * D * ε + (n : ℝ) ^ 4 * D * (D + 2 + 2 * ε) / M
  have hε₂_nn : 0 ≤ ε₂ := div_nonneg hε hYv.le
  have hη_nn : 0 ≤ η := by positivity
  have hη_B : η ≤ B := by
    have h4ε₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hε₂_le (by norm_num : (0 : ℝ) ≤ 4)) hnR.le
    have hnSB : (n : ℝ) * SB = (n : ℝ) ^ 4 * D * (D + 2 + 2 * ε) / M := by
      dsimp only [SB, δ]
      ring
    dsimp only [η, B]
    rw [mul_add]
    linarith [show 0 ≤ 4 * (n : ℝ) ^ 3 * D * ε by positivity]
  have hε1Y_B : ε₁ / blockMass y v * ((n : ℝ) * D) ≤ B := by
    have hdiv : ε₁ / blockMass y v ≤ 4 * (n : ℝ) ^ 2 * ε :=
      (div_le_mul_of_ge_half_inv hn (div_nonneg hε hXv.le) (hmass v).2).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hε₁_le (by positivity : 0 ≤ 2 * (n : ℝ))])
    have hmul : ε₁ / blockMass y v * ((n : ℝ) * D) ≤ 4 * (n : ℝ) ^ 3 * D * ε :=
      (mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ (n : ℝ) * D)).trans_eq (by ring)
    exact hmul.trans (by
      dsimp only [B]
      linarith [show 0 ≤ 8 * (n : ℝ) ^ 2 * ε by positivity,
        show 0 ≤ (n : ℝ) ^ 4 * D * (D + 2 + 2 * ε) / M by positivity])
  have hη_eq : η / (n : ℝ) - 4 * ε₂ = SB := by
    dsimp only [η]
    field_simp
    ring
  -- Step 4: Conclude the binary best-response bound for pure actions `0` and `1`.
  have hmix := PolymatrixGame.mixedPayoff_binaryMixedProfile Γ p v
  fin_cases i
  · have hbr := imitationBimatrix_branch hnR hYv (div_nonneg hε hXv.le) hε₂_nn hη_nn
      (hp_bd v).1 (hp_bd v).2 (by rw [hη_eq]; linarith [(abs_le.mp hGB_approx).1])
      hGA_eq hreg2.1 hreg1.1 (abs_le.mp hΔv_bd).2 hη_B hε1Y_B
    change Γ.pureActionReward v (binaryMixedProfile p) 0 ≤ Γ.mixedPayoff v _ + B
    rw [hmix]
    dsimp only [Δv] at hbr
    linarith
  · have hbr := imitationBimatrix_branch (Δv := -Δv) (GB := -GB) (GA := -GA) (qv := 1 - q v)
      hnR hYv (div_nonneg hε hXv.le) hε₂_nn hη_nn (sub_nonneg.mpr (hp_bd v).2)
      (by linarith [(hp_bd v).1]) (by rw [hη_eq]; linarith [(abs_le.mp hGB_approx).2])
      (by linarith) (by rw [sub_sub_cancel]; convert hreg2.2 using 2; dsimp only [GB]; ring)
      (by rw [sub_sub_cancel]; convert hreg1.2 using 2; dsimp only [GA]; ring)
      (by linarith [(abs_le.mp hΔv_bd).1]) hη_B hε1Y_B
    change Γ.pureActionReward v (binaryMixedProfile p) 1 ≤ Γ.mixedPayoff v _ + B
    rw [hmix]
    dsimp only [Δv] at hbr
    linarith

/-- Rational `RatBimatrixGame` realization of the imitation/hide-and-seek simulation. -/
@[expose] def ratImitationBimatrixGame {n₀ : ℕ} (adj : Fin (n₀ + 1) → Fin (n₀ + 1) → Bool)
    (payoffs : Fin (n₀ + 1) → Fin (n₀ + 1) → Matrix (Fin 2) (Fin 2) ℚ) (M : ℚ) :
    RatBimatrixGame where
  rowsMinusOne := 2 * n₀ + 1
  colsMinusOne := 2 * n₀ + 1
  payoff1 := Matrix.of fun r c ↦
    let p := (finProdFinEquiv (m := n₀ + 1) (n := 2)).symm (Fin.cast (by omega) r)
    let q := (finProdFinEquiv (m := n₀ + 1) (n := 2)).symm (Fin.cast (by omega) c)
    (if p.1 = q.1 ∧ p.2 = 0 then (if q.2 = 0 then (2 : ℚ) else -2) else 0) -
      M * (if p.1 = q.1 then 1 else 0)
  payoff2 := Matrix.of fun r c ↦
    let p := (finProdFinEquiv (m := n₀ + 1) (n := 2)).symm (Fin.cast (by omega) r)
    let q := (finProdFinEquiv (m := n₀ + 1) (n := 2)).symm (Fin.cast (by omega) c)
    (if q.2 = 0 ∧ adj q.1 p.1 then payoffs q.1 p.1 0 p.2 - payoffs q.1 p.1 1 p.2 else 0) +
      M * (if p.1 = q.1 then 1 else 0)

/-- Definitional expansion of `ratImitationBimatrixGame`. -/
theorem ratImitationBimatrixGame_def {n₀ : ℕ} (adj : Fin (n₀ + 1) → Fin (n₀ + 1) → Bool)
    (payoffs : Fin (n₀ + 1) → Fin (n₀ + 1) → Matrix (Fin 2) (Fin 2) ℚ) (M : ℚ) :
    ratImitationBimatrixGame adj payoffs M = {
      rowsMinusOne := 2 * n₀ + 1
      colsMinusOne := 2 * n₀ + 1
      payoff1 := Matrix.of fun r c ↦
        let p := (finProdFinEquiv (m := n₀ + 1) (n := 2)).symm (Fin.cast (by omega) r)
        let q := (finProdFinEquiv (m := n₀ + 1) (n := 2)).symm (Fin.cast (by omega) c)
        (if p.1 = q.1 ∧ p.2 = 0 then (if q.2 = 0 then (2 : ℚ) else -2) else 0) -
          M * (if p.1 = q.1 then 1 else 0)
      payoff2 := Matrix.of fun r c ↦
        let p := (finProdFinEquiv (m := n₀ + 1) (n := 2)).symm (Fin.cast (by omega) r)
        let q := (finProdFinEquiv (m := n₀ + 1) (n := 2)).symm (Fin.cast (by omega) c)
        (if q.2 = 0 ∧ adj q.1 p.1 then payoffs q.1 p.1 0 p.2 - payoffs q.1 p.1 1 p.2 else 0) +
          M * (if p.1 = q.1 then 1 else 0) } := rfl

/-- Row count minus one of `ratImitationBimatrixGame` is `2 * n₀ + 1`. -/
@[simp, grind =] theorem ratImitationBimatrixGame_rowsMinusOne {n₀ : ℕ}
    (adj : Fin (n₀ + 1) → Fin (n₀ + 1) → Bool)
    (payoffs : Fin (n₀ + 1) → Fin (n₀ + 1) → Matrix (Fin 2) (Fin 2) ℚ) (M : ℚ) :
    (ratImitationBimatrixGame adj payoffs M).rowsMinusOne = 2 * n₀ + 1 := rfl

/-- Column count minus one of `ratImitationBimatrixGame` is `2 * n₀ + 1`. -/
@[simp, grind =] theorem ratImitationBimatrixGame_colsMinusOne {n₀ : ℕ}
    (adj : Fin (n₀ + 1) → Fin (n₀ + 1) → Bool)
    (payoffs : Fin (n₀ + 1) → Fin (n₀ + 1) → Matrix (Fin 2) (Fin 2) ℚ) (M : ℚ) :
    (ratImitationBimatrixGame adj payoffs M).colsMinusOne = 2 * n₀ + 1 := rfl

/-- Every `ratImitationBimatrixGame` admits a rational mixed Nash equilibrium. -/
theorem ratImitationBimatrixGame_exists_rat_isNash {n₀ : ℕ}
    (adj : Fin (n₀ + 1) → Fin (n₀ + 1) → Bool)
    (payoffs : Fin (n₀ + 1) → Fin (n₀ + 1) → Matrix (Fin 2) (Fin 2) ℚ) (M : ℚ) :
    ∃ (x y : Fin ((2 * n₀ + 1) + 1) → ℚ), (ratImitationBimatrixGame adj payoffs M).IsNash x y :=
  (ratImitationBimatrixGame adj payoffs M).exists_rat_isNash

/-- Every exact rational Nash equilibrium `(x, y)` of `ratImitationBimatrixGame adj payoffs M`
with `M ≥ 2 * (n₀ + 1)^3 * (D + 2)` normalizes to an `((n₀ + 1)^4 * D * (D + 2) / M)`-approximate
mixed Nash equilibrium of the matching binary polymatrix game `Γ`. -/
theorem ratImitationBimatrixGame_sound_of_isNash {n₀ : ℕ}
    (adj : Fin (n₀ + 1) → Fin (n₀ + 1) → Bool)
    (payoffs : Fin (n₀ + 1) → Fin (n₀ + 1) → Matrix (Fin 2) (Fin 2) ℚ)
    (Γ : PolymatrixGame (Fin (n₀ + 1)) (fun _ ↦ Fin 2))
    (hadj : ∀ v w, Γ.graph.Adj v w ↔ adj v w = true)
    (hpay : ∀ v w a b, Γ.payoffMatrix v w a b = (payoffs v w a b : ℝ))
    {M : ℚ} {D : ℝ} (hM : 0 < M) (hD : ∀ v w a, |polymatrixDiffReward Γ v w a| ≤ D)
    (hM_big : 2 * ((n₀ + 1 : ℕ) : ℝ) ^ 3 * (D + 2) ≤ (M : ℝ))
    {x y : Fin ((2 * n₀ + 1) + 1) → ℚ}
    (hNash : (ratImitationBimatrixGame adj payoffs M).IsNash x y) :
    let e : Fin (n₀ + 1) × Fin 2 ≃ Fin ((2 * n₀ + 1) + 1) :=
      finProdFinEquiv.trans (finCongr (by omega))
    let xR : Fin (n₀ + 1) × Fin 2 → ℝ := fun k ↦ (x (e k) : ℝ)
    Γ.IsApproxMixedNash (((n₀ + 1 : ℕ) : ℝ) ^ 4 * D * (D + 2) / (M : ℝ))
      (binaryMixedProfile fun v ↦ xR (v, 0) / blockMass xR v) := by
  intro e xR
  let G := ratImitationBimatrixGame adj payoffs M
  have hsub1 : (G.payoff1.map (Rat.cast : ℚ → ℝ)).submatrix e e =
      (imitationBimatrixPayoff Γ (M : ℝ)).1 := by
    ext p q
    simp only [G, ratImitationBimatrixGame, Matrix.submatrix_apply, Matrix.map_apply,
      Matrix.of_apply, e, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.symm_apply_apply, imitationBimatrixPayoff_fst, imitationBimatrixPayoff1_apply,
      Rat.cast_sub, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_ofNat, Rat.cast_neg,
      Rat.cast_one, Rat.cast_zero]
  have hsub2 : (G.payoff2.map (Rat.cast : ℚ → ℝ)).submatrix e e =
      (imitationBimatrixPayoff Γ (M : ℝ)).2 := by
    ext p q
    classical
    simp only [G, ratImitationBimatrixGame, Matrix.submatrix_apply, Matrix.map_apply,
      Matrix.of_apply, e, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.symm_apply_apply, imitationBimatrixPayoff_snd, imitationBimatrixPayoff2_apply,
      polymatrixDiffReward_def, Rat.cast_add, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ),
      Rat.cast_sub, Rat.cast_one, Rat.cast_zero, hadj]
    by_cases hq : q.2 = 0 <;> by_cases had : adj q.1 p.1 = true <;> simp only [hq, had, hpay,
      and_self, and_true, and_false, ↓reduceIte, Bool.false_eq_true]
  have hApprox0 : IsApproxBimatrixNash (G.payoff1.map (Rat.cast : ℚ → ℝ))
      (G.payoff2.map (Rat.cast : ℚ → ℝ)) 0 (fun k ↦ (x k : ℝ)) (fun k ↦ (y k : ℝ)) :=
    isApproxBimatrixNash_zero_iff.mpr (IsBimatrixNash.map_ratCast.mp hNash)
  have hApprox : IsApproxBimatrixNash (imitationBimatrixPayoff Γ (M : ℝ)).1
      (imitationBimatrixPayoff Γ (M : ℝ)).2 0 xR ((fun k ↦ (y k : ℝ)) ∘ e) := by
    rw [← hsub1, ← hsub2]
    exact (isApproxBimatrixNash_submatrix_iff e e).mpr hApprox0
  simpa using imitationBimatrix_sound (Nat.succ_pos n₀) Γ (Rat.cast_pos.mpr hM) le_rfl hD
    (by simpa using hM_big) hApprox

end Soundness

section MatchingPennies

/-- Standard two-player Matching Pennies as a `PolymatrixGame (Fin 2) (fun _ ↦ Fin 2)`. -/
def matchingPenniesPolymatrix : PolymatrixGame (Fin 2) (fun _ ↦ Fin 2) where
  graph := ⊤
  payoffMatrix v w :=
    if v = 0 ∧ w = 1 then !![1, -1; -1, 1] else if v = 1 ∧ w = 0 then !![-1, 1; 1, -1] else 0

/-- Definitional expansion of `matchingPenniesPolymatrix`. -/
theorem matchingPenniesPolymatrix_def : matchingPenniesPolymatrix =
    { graph := ⊤
      payoffMatrix := fun v w ↦
        if v = 0 ∧ w = 1 then !![1, -1; -1, 1] else
          if v = 1 ∧ w = 0 then !![-1, 1; 1, -1] else 0 } := by rfl

/-- The interaction graph of `matchingPenniesPolymatrix` is the complete graph `⊤`. -/
@[simp, grind =] theorem matchingPenniesPolymatrix_graph :
    matchingPenniesPolymatrix.graph = ⊤ := by rfl

/-- Payoff matrix evaluation for `matchingPenniesPolymatrix`. -/
@[grind =] theorem matchingPenniesPolymatrix_payoffMatrix (v w : Fin 2) :
    matchingPenniesPolymatrix.payoffMatrix v w =
      if v = 0 ∧ w = 1 then !![1, -1; -1, 1] else
        if v = 1 ∧ w = 0 then !![-1, 1; 1, -1] else 0 := by rfl

/-- Positive bimatrix-reduction realization on `matchingPenniesPolymatrix` at `M = 640`. -/
theorem exists_ratImitationBimatrixGame_matchingPennies :
    ∃ (x y : Fin 4 → ℚ),
      let adj : Fin 2 → Fin 2 → Bool := fun v w ↦ v != w
      let payoffs : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := fun v w ↦
        if v = 0 ∧ w = 1 then !![1, -1; -1, 1] else if v = 1 ∧ w = 0 then !![-1, 1; 1, -1] else 0
      (ratImitationBimatrixGame adj payoffs 640).IsNash x y ∧
      let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv.trans (finCongr (by omega))
      let xR : Fin 2 × Fin 2 → ℝ := fun k ↦ (x (e k) : ℝ)
      matchingPenniesPolymatrix.IsApproxMixedNash (1 / 5)
        (binaryMixedProfile fun v ↦ xR (v, 0) / blockMass xR v) := by
  let adj : Fin 2 → Fin 2 → Bool := fun v w ↦ v != w
  let payoffs : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := fun v w ↦
    if v = 0 ∧ w = 1 then !![1, -1; -1, 1] else if v = 1 ∧ w = 0 then !![-1, 1; 1, -1] else 0
  obtain ⟨x, y, hNash⟩ := ratImitationBimatrixGame_exists_rat_isNash adj payoffs 640
  have hadj (v w : Fin 2) : matchingPenniesPolymatrix.graph.Adj v w ↔ adj v w = true := by
    fin_cases v <;> fin_cases w <;> simp [matchingPenniesPolymatrix_graph, adj]
  have hpay (v w a b : Fin 2) : matchingPenniesPolymatrix.payoffMatrix v w a b =
      (payoffs v w a b : ℝ) := by
    fin_cases v <;> fin_cases w <;> fin_cases a <;> fin_cases b <;>
      norm_num [matchingPenniesPolymatrix_payoffMatrix, payoffs]
  have hD (v w a) : |polymatrixDiffReward matchingPenniesPolymatrix v w a| ≤ (2 : ℝ) := by
    classical
    fin_cases v <;> fin_cases w <;> fin_cases a <;>
      norm_num [polymatrixDiffReward_def, matchingPenniesPolymatrix_graph,
        matchingPenniesPolymatrix_payoffMatrix, SimpleGraph.top_adj]
  have hs := ratImitationBimatrixGame_sound_of_isNash adj payoffs matchingPenniesPolymatrix
    hadj hpay (by norm_num : (0 : ℚ) < 640) hD (by norm_num) hNash
  rw [show (((1 + 1 : ℕ) : ℝ) ^ 4 * 2 * (2 + 2) / ((640 : ℚ) : ℝ)) = 1 / 5 by norm_num] at hs
  exact ⟨x, y, hNash, hs⟩

/-- Negative sharpness witness (`M = 0`): nonuniform Nash equilibrium at `M = 0` in the imitation
bimatrix game. -/
theorem not_imitationBimatrix_uniform_of_M_zero :
    let x : Fin 2 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let y : Fin 2 × Fin 2 → ℝ := Pi.single (1, 1) 1
    IsApproxBimatrixNash (imitationBimatrixPayoff matchingPenniesPolymatrix 0).1
      (imitationBimatrixPayoff matchingPenniesPolymatrix 0).2 0 x y ∧
      blockMass x 0 = 1 ∧ blockMass x 1 = 0 := by
  intro x y
  refine ⟨⟨fun _ ↦ by simp only [x, Pi.single_apply]; split_ifs <;> norm_num, by simp [x],
    fun _ ↦ by simp only [y, Pi.single_apply]; split_ifs <;> norm_num, by simp [y],
    fun i ↦ ?_, fun j ↦ ?_⟩, by simp [blockMass_apply, x], by simp [blockMass_apply, x]⟩
  · rw [imitationBimatrixPayoff_fst, show x ⬝ᵥ (imitationBimatrixPayoff1 2 0 *ᵥ y) = 0 by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        imitationBimatrixPayoff1_apply, x, y], add_zero]
    rcases i with ⟨a, b⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, imitationBimatrixPayoff1_apply, y]
  · rw [imitationBimatrixPayoff_snd, show y ⬝ᵥ ((imitationBimatrixPayoff2
        matchingPenniesPolymatrix 0)ᵀ *ᵥ x) = 0 by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        imitationBimatrixPayoff2_apply, x, y], add_zero]
    rcases j with ⟨a, b⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    classical
    fin_cases b
    · fin_cases a
      · simp [Fin.sum_univ_two, imitationBimatrixPayoff2_apply, polymatrixDiffReward_def,
          matchingPenniesPolymatrix_graph, x]
      · simp [Fin.sum_univ_two, imitationBimatrixPayoff2_apply, polymatrixDiffReward_def,
          matchingPenniesPolymatrix_graph, matchingPenniesPolymatrix_payoffMatrix,
          SimpleGraph.top_adj, x]
    · fin_cases a <;> simp [imitationBimatrixPayoff2_apply, x]

end MatchingPennies

end PaperLib.GameTheory
