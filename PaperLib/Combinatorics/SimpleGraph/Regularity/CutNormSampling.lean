module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Data.Fintype.CardEmbedding
public import TauCeti.Combinatorics.Regularity.Graph.FriezeKannan

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Rectangle Cut-Norm, Quasirandomness, and Lovász Sampling Lemmas

Finite rectangle cut-norm (`PaperLib.SimpleGraph.rectMax`), four-cycle functional
(`PaperLib.SimpleGraph.c4Sum`), equivalence with `SimpleGraph.IsUniform`, Lovász First and
Second Sampling Lemmas, and finite couplings (`PaperLib.SimpleGraph.IsFinCoupling`,
`PaperLib.SimpleGraph.HasCouplingCutNormLe`), proved under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.rectMax`, `PaperLib.SimpleGraph.c4Sum`,
  `PaperLib.SimpleGraph.centeredMatrix`, `PaperLib.SimpleGraph.IsFinCoupling`,
  `PaperLib.SimpleGraph.HasCouplingCutNormLe`.

## Main results

- `PaperLib.SimpleGraph.abs_sum_sum_mul_le_rectMax`,
  `PaperLib.SimpleGraph.abs_sum_sum_mul_le_four_mul_rectMax`: bilinear cut-norm bounds.
- `PaperLib.SimpleGraph.isUniform_of_c4Sum_centeredMatrix_le`,
  `PaperLib.SimpleGraph.c4Sum_centeredMatrix_le_of_isUniform`: uniformity vs. `c4Sum`.
- `PaperLib.SimpleGraph.exists_threshold_rectMax_approx`,
  `PaperLib.SimpleGraph.card_filter_sample_rectMax_gt_le`,
  `PaperLib.SimpleGraph.exists_coupling_cutNorm_le_of_friezeKannan`: Lovász sampling lemmas.

## References

- L. Lovász, *Large Networks and Graph Limits*, Amer. Math. Soc. Colloq. Publ. 60, 2012, Ch. 10.
- A. Frieze and R. Kannan, *Quick approximation to matrices and applications*, Combinatorica 19
  (1999), 175–220.
-/

public section

open Finset
open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Section 1: Finite Rectangle Cut-Norm and Extreme-Point Bounds -/

/-- The finite rectangle cut-norm of a matrix `M : α → β → ℝ`, defined as the maximum of
`|∑ a ∈ S, ∑ b ∈ T, M a b|` over all rectangles `(S, T) : Finset α × Finset β`. -/
noncomputable def rectMax {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) : ℝ :=
  (Finset.univ : Finset (Finset α × Finset β)).sup' Finset.univ_nonempty
    fun ST ↦ |∑ a ∈ ST.1, ∑ b ∈ ST.2, M a b|

private lemma rectMax_def {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) :
    rectMax M = (Finset.univ : Finset (Finset α × Finset β)).sup' Finset.univ_nonempty
      fun ST ↦ |∑ a ∈ ST.1, ∑ b ∈ ST.2, M a b| := (rfl)

/-- Every rectangle sum is bounded in absolute value by `rectMax M`. -/
theorem abs_sum_sum_le_rectMax {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℝ) (S : Finset α) (T : Finset β) :
    |∑ a ∈ S, ∑ b ∈ T, M a b| ≤ rectMax M :=
  le_sup' (fun ST : Finset α × Finset β ↦ |∑ a ∈ ST.1, ∑ b ∈ ST.2, M a b|) (mem_univ (S, T))

/-- The finite rectangle cut-norm is nonnegative. -/
theorem rectMax_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) :
    0 ≤ rectMax M := (abs_nonneg _).trans (abs_sum_sum_le_rectMax M ∅ ∅)

/-- The rectangle cut-norm of the zero matrix vanishes. -/
@[simp] theorem rectMax_zero {α β : Type*} [Fintype α] [Fintype β] :
    rectMax (0 : α → β → ℝ) = 0 := by simp [rectMax_def]

/-- A bound on `rectMax M` is equivalent to a uniform bound over all rectangles. -/
theorem rectMax_le_iff {α β : Type*} [Fintype α] [Fintype β] {M : α → β → ℝ} {c : ℝ} :
    rectMax M ≤ c ↔ ∀ S : Finset α, ∀ T : Finset β, |∑ a ∈ S, ∑ b ∈ T, M a b| ≤ c := by
  simp [rectMax_def, Prod.forall]

/-- Strict exceedance of `rectMax M` is witnessed by a rectangle. -/
theorem lt_rectMax_iff {α β : Type*} [Fintype α] [Fintype β] {M : α → β → ℝ} {c : ℝ} :
    c < rectMax M ↔ ∃ S : Finset α, ∃ T : Finset β, c < |∑ a ∈ S, ∑ b ∈ T, M a b| := by
  simp [rectMax_def, lt_sup'_iff, Prod.exists]

private lemma exists_subset_abs_sum_mul_le {α : Type*} [Fintype α]
    {f w : α → ℝ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    ∃ S : Finset α, |∑ a : α, f a * w a| ≤ |∑ a ∈ S, w a| := by
  classical
  let Spos := univ.filter fun a : α ↦ 0 ≤ w a; let Sneg := univ.filter fun a : α ↦ w a < 0
  have hsplit : ∑ a : α, f a * w a = ∑ a ∈ Spos, f a * w a + ∑ a ∈ Sneg, f a * w a := by
    rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun a ↦ 0 ≤ w a)]
    exact congrArg _ (sum_congr (by ext a; simp [Sneg]) fun _ _ ↦ rfl)
  have hle : ∑ a : α, f a * w a ≤ ∑ a ∈ Spos, w a := by
    linarith [sum_le_sum fun a (ha : a ∈ Spos) ↦ mul_le_of_le_one_left (mem_filter.1 ha).2 (hf a).2,
      sum_nonpos fun a (ha : a ∈ Sneg) ↦ mul_nonpos_of_nonneg_of_nonpos (hf a).1
        (mem_filter.1 ha).2.le]
  have hge : ∑ a ∈ Sneg, w a ≤ ∑ a : α, f a * w a := by
    have hns : ∑ a ∈ Sneg, w a ≤ ∑ a ∈ Sneg, f a * w a := sum_le_sum fun a ha ↦ by
      have hw : w a ≤ 0 := (mem_filter.1 ha).2.le; nlinarith [(hf a).2]
    linarith [sum_nonneg fun a (ha : a ∈ Spos) ↦ mul_nonneg (hf a).1 (mem_filter.1 ha).2]
  rcases le_or_gt 0 (∑ a : α, f a * w a) with h0 | h0
  · exact ⟨Spos, by rw [abs_of_nonneg h0]; exact hle.trans (le_abs_self _)⟩
  · exact ⟨Sneg, by rw [abs_of_neg h0]; exact (neg_le_neg hge).trans (neg_le_abs _)⟩

/-- Extreme-point `[0, 1]` bilinear bound for `rectMax`: any weighted sum with `[0, 1]`-valued
weights is bounded in absolute value by `rectMax M`. -/
theorem abs_sum_sum_mul_le_rectMax {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℝ) {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1) :
    |∑ a : α, ∑ b : β, f a * g b * M a b| ≤ rectMax M := by
  rw [show ∑ a : α, ∑ b : β, f a * g b * M a b = ∑ a : α, f a * (∑ b : β, g b * M a b) from
    sum_congr rfl fun a _ ↦ by rw [mul_sum]; exact sum_congr rfl fun b _ ↦ by ring]
  obtain ⟨S, hS⟩ := exists_subset_abs_sum_mul_le (w := fun a ↦ ∑ b : β, g b * M a b) hf
  rw [show ∑ a ∈ S, ∑ b : β, g b * M a b = ∑ b : β, g b * (∑ a ∈ S, M a b) by
    rw [sum_comm]; exact sum_congr rfl fun b _ ↦ (mul_sum _ _ _).symm] at hS
  obtain ⟨T, hT⟩ := exists_subset_abs_sum_mul_le (w := fun b ↦ ∑ a ∈ S, M a b) hg
  exact hS.trans (hT.trans (by rw [sum_comm]; exact abs_sum_sum_le_rectMax M S T))

/-- Extreme-point `[-1, 1]` bilinear bound for `rectMax`. -/
theorem abs_sum_sum_mul_le_four_mul_rectMax {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℝ) {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, -1 ≤ f a ∧ f a ≤ 1) (hg : ∀ b, -1 ≤ g b ∧ g b ≤ 1) :
    |∑ a : α, ∑ b : β, f a * g b * M a b| ≤ 4 * rectMax M := by
  let fp := fun a ↦ max (f a) 0; let fm := fun a ↦ max (-f a) 0
  let gp := fun b ↦ max (g b) 0; let gm := fun b ↦ max (-g b) 0
  have hfp : ∀ a, 0 ≤ fp a ∧ fp a ≤ 1 := fun a ↦ ⟨le_max_right _ _, max_le (hf a).2 zero_le_one⟩
  have hfm : ∀ a, 0 ≤ fm a ∧ fm a ≤ 1 := fun a ↦
    ⟨le_max_right _ _, max_le (by linarith [(hf a).1]) zero_le_one⟩
  have hgp : ∀ b, 0 ≤ gp b ∧ gp b ≤ 1 := fun b ↦ ⟨le_max_right _ _, max_le (hg b).2 zero_le_one⟩
  have hgm : ∀ b, 0 ≤ gm b ∧ gm b ≤ 1 := fun b ↦
    ⟨le_max_right _ _, max_le (by linarith [(hg b).1]) zero_le_one⟩
  rw [show ∑ a : α, ∑ b : β, f a * g b * M a b =
      (∑ a, ∑ b, fp a * gp b * M a b - ∑ a, ∑ b, fp a * gm b * M a b) -
      (∑ a, ∑ b, fm a * gp b * M a b - ∑ a, ∑ b, fm a * gm b * M a b) by
    simp only [← sum_sub_distrib]; refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    have hfa : f a = fp a - fm a := by rcases le_total 0 (f a) with h | h <;> simp [fp, fm, h]
    have hgb : g b = gp b - gm b := by rcases le_total 0 (g b) with h | h <;> simp [gp, gm, h]
    rw [hfa, hgb]; ring]
  linarith [abs_sum_sum_mul_le_rectMax M hfp hgp, abs_sum_sum_mul_le_rectMax M hfp hgm,
    abs_sum_sum_mul_le_rectMax M hfm hgp, abs_sum_sum_mul_le_rectMax M hfm hgm,
    abs_sub (∑ a, ∑ b, fp a * gp b * M a b - ∑ a, ∑ b, fp a * gm b * M a b)
      (∑ a, ∑ b, fm a * gp b * M a b - ∑ a, ∑ b, fm a * gm b * M a b),
    abs_sub (∑ a, ∑ b, fp a * gp b * M a b) (∑ a, ∑ b, fp a * gm b * M a b),
    abs_sub (∑ a, ∑ b, fm a * gp b * M a b) (∑ a, ∑ b, fm a * gm b * M a b)]

private lemma card_interedges_eq_sum_ite {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (#(G.interedges A B) : ℝ) = ∑ v ∈ A, ∑ w ∈ B, (if G.Adj v w then (1 : ℝ) else 0) := by
  rw [G.interedges_def, card_filter, sum_product]; push_cast
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ by split_ifs <;> norm_num

/-- The rectangle cut-norm of the edge residual relative to a partition `P` equals the cut
discrepancy `G.cutDiscrepancy P`. -/
theorem rectMax_sub_edgeDensity_part_eq_cutDiscrepancy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V)) :
    rectMax (fun v w ↦ (if G.Adj v w then (1 : ℝ) else 0) -
      (G.edgeDensity (P.part v) (P.part w) : ℝ)) = G.cutDiscrepancy P := by
  rw [rectMax_def]; refine le_antisymm (sup'_le _ _ fun ⟨A, B⟩ _ ↦ ?_) ?_
  · simp only [sum_sub_distrib, ← card_interedges_eq_sum_ite,
      ← G.steppedCount_eq_sum_edgeDensity_part]
    exact G.abs_card_interedges_sub_steppedCount_le_cutDiscrepancy P A B
  · rw [cutDiscrepancy_le_iff]; intro A B
    simpa only [sum_sub_distrib, ← card_interedges_eq_sum_ite,
      ← G.steppedCount_eq_sum_edgeDensity_part] using le_sup' (fun ST : Finset V × Finset V ↦
        |∑ v ∈ ST.1, ∑ w ∈ ST.2, ((if G.Adj v w then (1 : ℝ) else 0) -
          (G.edgeDensity (P.part v) (P.part w) : ℝ))|) (mem_univ (A, B))

/-- The rectangle cut-norm of the edge residual relative to a partition `P` is at most
`G.cutDiscrepancy P`. -/
theorem rectMax_sub_edgeDensity_part_le_cutDiscrepancy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V)) :
    rectMax (fun v w ↦ (if G.Adj v w then (1 : ℝ) else 0) -
      (G.edgeDensity (P.part v) (P.part w) : ℝ)) ≤ G.cutDiscrepancy P :=
  (rectMax_sub_edgeDensity_part_eq_cutDiscrepancy G P).le

/-! ### Section 2: `C₄` Functional and Equivalence with `SimpleGraph.IsUniform` -/

/-- The `C₄` sum functional of a matrix `M : α → β → ℝ`. -/
noncomputable def c4Sum {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) : ℝ :=
  ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β, M a₁ b₁ * M a₁ b₂ * M a₂ b₁ * M a₂ b₂

/-- Unfolding lemma for `SimpleGraph.c4Sum`. -/
theorem c4Sum_def {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) :
    c4Sum M = ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
      M a₁ b₁ * M a₁ b₂ * M a₂ b₁ * M a₂ b₂ := (rfl)

/-- Expression of `c4Sum M` as a sum of squares of row inner products. -/
theorem c4Sum_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) :
    c4Sum M = ∑ a₁ : α, ∑ a₂ : α, (∑ b : β, M a₁ b * M a₂ b) ^ 2 := by
  rw [c4Sum_def]; refine sum_congr rfl fun a₁ _ ↦ sum_congr rfl fun a₂ _ ↦ ?_
  rw [sq, sum_mul_sum]; exact sum_congr rfl fun b₁ _ ↦ sum_congr rfl fun b₂ _ ↦ by ring

/-- The `C₄` functional is nonnegative. -/
theorem c4Sum_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) : 0 ≤ c4Sum M := by
  rw [c4Sum_eq_sum_sq]; exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The `C₄` functional of the zero matrix vanishes. -/
@[simp] theorem c4Sum_zero {α β : Type*} [Fintype α] [Fintype β] :
    c4Sum (0 : α → β → ℝ) = 0 := by simp [c4Sum_def]

/-- Fourth-power rectangle bound by `c4Sum` via two applications of Cauchy–Schwarz. -/
theorem pow_four_abs_sum_sum_le_c4Sum {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℝ) (X : Finset α) (Y : Finset β) :
    |∑ a ∈ X, ∑ b ∈ Y, M a b| ^ 4 ≤ (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 * c4Sum M := by
  have h1 : (∑ a ∈ X, ∑ b ∈ Y, M a b) ^ 2 ≤
    (#X : ℝ) * ∑ p ∈ Y ×ˢ Y, ∑ a : α, M a p.1 * M a p.2 := by
    have hcs := (sq_sum_le_card_mul_sum_sq (s := X) (f := fun a ↦ ∑ b ∈ Y, M a b)).trans
      (mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
        (Nat.cast_nonneg _))
    rwa [show ∑ a : α, (∑ b ∈ Y, M a b) ^ 2 = ∑ p ∈ Y ×ˢ Y, ∑ a : α, M a p.1 * M a p.2 by
      simp only [sq, sum_mul_sum,
        sum_product]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm]
      at hcs
  have h3 : (∑ p ∈ Y ×ˢ Y, ∑ a : α, M a p.1 * M a p.2) ^ 2 ≤ (#Y : ℝ) ^ 2 * c4Sum M := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Y ×ˢ Y) (f := fun p ↦ ∑ a : α, M a p.1 * M a p.2)
    rw [card_product, Nat.cast_mul, ← sq] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (product_subset_product (subset_univ _) (subset_univ _)) fun _ _ _ ↦ sq_nonneg _).trans_eq ?_)
      (sq_nonneg _))
    rw [sum_product, c4Sum_def]; simp only [sq, sum_mul_sum]
    exact ((sum_congr rfl fun _ _ ↦ sum_comm).trans (sum_comm.trans (sum_congr rfl fun _ _ ↦
      (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm))).trans (sum_congr rfl fun _ _ ↦
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
  calc |∑ a ∈ X, ∑ b ∈ Y, M a b| ^ 4 = ((∑ a ∈ X, ∑ b ∈ Y, M a b) ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    _ ≤ ((#X : ℝ) * ∑ p ∈ Y ×ˢ Y, ∑ a : α, M a p.1 * M a p.2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ (#X : ℝ) ^ 2 * ((#Y : ℝ) ^ 2 * c4Sum M) := by rw [mul_pow]; gcongr
    _ = (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 * c4Sum M := by ring

/-- Fourth-power rectangle cut-norm bound by `c4Sum`. -/
theorem rectMax_pow_four_le_c4Sum {α β : Type*} [Fintype α] [Fintype β] (M : α → β → ℝ) :
    rectMax M ^ 4 ≤ (Fintype.card α : ℝ) ^ 2 * (Fintype.card β : ℝ) ^ 2 * c4Sum M := by
  obtain ⟨⟨X, Y⟩, _, hXY⟩ := exists_mem_eq_sup' (s := (univ : Finset (Finset α × Finset β)))
    univ_nonempty (fun ST ↦ |∑ a ∈ ST.1, ∑ b ∈ ST.2, M a b|)
  rw [rectMax_def, hXY]
  have hX : (#X : ℝ) ≤ Fintype.card α := Nat.cast_le.2 (card_le_univ X)
  have hY : (#Y : ℝ) ≤ Fintype.card β := Nat.cast_le.2 (card_le_univ Y)
  have hc4 := c4Sum_nonneg M; exact (pow_four_abs_sum_sum_le_c4Sum M X Y).trans (by gcongr)

/-- Tight bound of `c4Sum M` by `4 * rectMax M * |α| * |β|` when `|M| ≤ 1`. -/
theorem c4Sum_le_four_mul_rectMax_mul_card {α β : Type*} [Fintype α] [Fintype β]
    {M : α → β → ℝ} (hM : ∀ a b, |M a b| ≤ 1) :
    c4Sum M ≤ 4 * rectMax M * (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by
  rw [c4Sum_def]
  have hterm : ∀ a₂ : α, ∀ b₂ : β,
      ∑ a₁ : α, ∑ b₁ : β, M a₁ b₁ * M a₁ b₂ * M a₂ b₁ * M a₂ b₂ ≤ 4 * rectMax M := fun a₂ b₂ ↦ by
    rw [show ∑ a₁ : α, ∑ b₁ : β, M a₁ b₁ * M a₁ b₂ * M a₂ b₁ * M a₂ b₂ =
        M a₂ b₂ * ∑ a₁ : α, ∑ b₁ : β, M a₁ b₂ * M a₂ b₁ * M a₁ b₁ by
      rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
    have hbd := abs_sum_sum_mul_le_four_mul_rectMax M (f := fun a₁ ↦ M a₁ b₂)
      (g := fun b₁ ↦ M a₂ b₁) (fun a₁ ↦ abs_le.1 (hM a₁ b₂)) (fun b₁ ↦ abs_le.1 (hM a₂ b₁))
    exact (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul (hM a₂ b₂) hbd
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [sum_comm.trans (sum_congr rfl fun _ _ ↦
    (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm)]
  exact (sum_le_sum fun a₂ _ ↦ sum_le_sum fun b₂ _ ↦ hterm a₂ b₂).trans_eq
    (by simp only [sum_const, card_univ, nsmul_eq_mul]; ring)

/-- Bound of `c4Sum M` by `4 * rectMax M * |α|² * |β|²` when `|M| ≤ 1`. -/
theorem c4Sum_le_rectMax {α β : Type*} [Fintype α] [Fintype β]
    {M : α → β → ℝ} (hM : ∀ a b, |M a b| ≤ 1) :
    c4Sum M ≤ 4 * rectMax M * (Fintype.card α : ℝ) ^ 2 * (Fintype.card β : ℝ) ^ 2 := by
  have hnn : 0 ≤ 4 * rectMax M := mul_nonneg (by norm_num) (rectMax_nonneg M)
  have hsq : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) ^ 2 := fun n ↦ by
    rw [sq]; exact_mod_cast Nat.le_mul_self n
  have ha := hsq (Fintype.card α); have hb := hsq (Fintype.card β)
  exact (c4Sum_le_four_mul_rectMax_mul_card hM).trans (by gcongr)

/-- The `p`-centered adjacency matrix restricted to `A × B`. -/
noncomputable def centeredMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (p : ℝ) : A → B → ℝ :=
  fun a b ↦ (if G.Adj a.1 b.1 then (1 : ℝ) else 0) - p

/-- Evaluation lemma for `PaperLib.SimpleGraph.centeredMatrix`. -/
theorem centeredMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (p : ℝ) (a : A) (b : B) :
    centeredMatrix G A B p a b = (if G.Adj a.1 b.1 then (1 : ℝ) else 0) - p := (rfl)

private lemma sum_sum_centeredMatrix_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (p : ℝ) (S : Finset A) (T : Finset B) :
    ∑ a ∈ S, ∑ b ∈ T, centeredMatrix G A B p a b =
      (#(G.interedges (S.image Subtype.val) (T.image Subtype.val)) : ℝ) -
        p * (#(S.image Subtype.val) : ℝ) * (#(T.image Subtype.val) : ℝ) := by
  rw [card_interedges_eq_sum_ite, sum_image (fun _ _ _ _ h ↦ Subtype.ext h),
    card_image_of_injective S Subtype.coe_injective,
    card_image_of_injective T Subtype.coe_injective]
  simp_rw [sum_image (fun _ _ _ _ h ↦ Subtype.ext h), centeredMatrix_apply, sum_sub_distrib,
    sum_const, nsmul_eq_mul]; ring

private lemma abs_interedges_sub_of_subset {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B s' t' : Finset V} (hs' : s' ⊆ A) (ht' : t' ⊆ B) (p : ℝ) :
    |(#(G.interedges s' t') : ℝ) - p * (#s' : ℝ) * (#t' : ℝ)| ≤
      rectMax (centeredMatrix G A B p) := by
  classical
  let S := A.attach.filter fun a ↦ a.1 ∈ s'; let T := B.attach.filter fun b ↦ b.1 ∈ t'
  have himS : S.image Subtype.val = s' := by
    ext x; exact ⟨fun hx ↦ by obtain ⟨_, ha, rfl⟩ := mem_image.1 hx; exact (mem_filter.1 ha).2,
      fun hx ↦ mem_image.2 ⟨⟨x, hs' hx⟩, mem_filter.2 ⟨mem_attach _ _, hx⟩, rfl⟩⟩
  have himT : T.image Subtype.val = t' := by
    ext y; exact ⟨fun hy ↦ by obtain ⟨_, hb, rfl⟩ := mem_image.1 hy; exact (mem_filter.1 hb).2,
      fun hy ↦ mem_image.2 ⟨⟨y, ht' hy⟩, mem_filter.2 ⟨mem_attach _ _, hy⟩, rfl⟩⟩
  rw [← himS, ← himT, ← sum_sum_centeredMatrix_eq G A B p S T]; exact abs_sum_sum_le_rectMax _ S T

/-- Small rectangle cut-norm of the `p`-centered matrix implies `SimpleGraph.IsUniform`. -/
theorem isUniform_of_rectMax_centeredMatrix_le {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {p ε : ℝ} (hε : 0 < ε)
    (hrect : rectMax (centeredMatrix G A B p) ≤ (ε ^ 3 / 4) * (#A : ℝ) * (#B : ℝ)) :
    G.IsUniform ε A B := by
  rcases le_or_gt 1 ε with h1ε | hε1; · exact G.isUniform_one.mono h1ε
  intro s' hs' t' ht' hcs hct
  by_cases hAne : A = ∅; · subst hAne; rw [subset_empty.1 hs']; simpa using hε
  by_cases hBne : B = ∅; · subst hBne; rw [subset_empty.1 ht']; simpa using hε
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 (nonempty_iff_ne_empty.2 hAne).card_pos
  have hBpos : (0 : ℝ) < #B := Nat.cast_pos.2 (nonempty_iff_ne_empty.2 hBne).card_pos
  have hspos : (0 : ℝ) < #s' := lt_of_lt_of_le (mul_pos hApos hε) hcs
  have htpos : (0 : ℝ) < #t' := lt_of_lt_of_le (mul_pos hBpos hε) hct
  have hdiff : ∀ {X Y : Finset V}, X ⊆ A → Y ⊆ B →
      |(G.edgeDensity X Y : ℝ) - p| * (#X * #Y) ≤ (ε ^ 3 / 4) * #A * #B := fun {X Y} hX hY ↦ by
    have hbd := (abs_interedges_sub_of_subset G hX hY p).trans hrect
    have hed : (#(G.interedges X Y) : ℝ) = (G.edgeDensity X Y : ℝ) * #X * #Y := by
      rw [← G.card_mul_card_mul_edgeDensity_real X Y]; ring
    have hmul : |((G.edgeDensity X Y : ℝ) - p) * (#X * #Y)| = |(G.edgeDensity X Y : ℝ) - p| *
        (#X * #Y) := by rw [abs_mul]; congr 1; exact abs_of_nonneg (by positivity)
    rw [hed, show (G.edgeDensity X Y : ℝ) * #X * #Y - p * #X * #Y =
      ((G.edgeDensity X Y : ℝ) - p) * (#X * #Y) by ring, hmul] at hbd; exact hbd
  have hd_sub : |(G.edgeDensity s' t' : ℝ) - p| ≤ ε / 4 := le_of_mul_le_mul_right ((hdiff hs'
      ht').trans ((show (ε ^ 3 / 4) * (#A : ℝ) * (#B : ℝ) = (ε / 4) * ((#A : ℝ) * (#B : ℝ) *
      ε ^ 2) by ring).trans_le (mul_le_mul_of_nonneg_left ((show (#A : ℝ) * (#B : ℝ) * ε ^ 2 =
      ((#A : ℝ) * ε) * ((#B : ℝ) * ε) by ring).trans_le (mul_le_mul hcs hct (by positivity)
      (by positivity))) (by positivity)))) (mul_pos hspos htpos)
  have hd_main : |(G.edgeDensity A B : ℝ) - p| ≤ ε ^ 3 / 4 :=
    le_of_mul_le_mul_right (by linarith [hdiff (Subset.refl A) (Subset.refl B)])
      (mul_pos hApos hBpos)
  have htri : |(G.edgeDensity s' t' : ℝ) - (G.edgeDensity A B : ℝ)| ≤
      |(G.edgeDensity s' t' : ℝ) - p| + |(G.edgeDensity A B : ℝ) - p| := by
    simpa [sub_sub_sub_cancel_right] using
      abs_sub ((G.edgeDensity s' t' : ℝ) - p) ((G.edgeDensity A B : ℝ) - p)
  have hpow : ε ^ 3 < ε := by nlinarith [sq_nonneg ε]
  linarith

private lemma rectMax_centeredMatrix_le_of_isUniform_tight {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {ε : ℝ}
    (h : G.IsUniform ε A B) :
    rectMax (centeredMatrix G A B (G.edgeDensity A B)) ≤ ε * (#A : ℝ) * (#B : ℝ) := by
  classical
  rw [rectMax_le_iff]; intro S T; let s' := S.image Subtype.val; let t' := T.image Subtype.val
  have hs' : s' ⊆ A := fun x hx ↦ by obtain ⟨a, _, rfl⟩ := mem_image.1 hx; exact a.2
  have ht' : t' ⊆ B := fun y hy ↦ by obtain ⟨b, _, rfl⟩ := mem_image.1 hy; exact b.2
  rw [sum_sum_centeredMatrix_eq]
  change |(#(G.interedges s' t') : ℝ) - (G.edgeDensity A B : ℝ) * #s' * #t'| ≤ ε * #A * #B
  have hs0 : (0 : ℝ) ≤ #s' := Nat.cast_nonneg _; have ht0 : (0 : ℝ) ≤ #t' := Nat.cast_nonneg _
  have htriv : |(#(G.interedges s' t') : ℝ) - (G.edgeDensity A B : ℝ) * #s' * #t'| ≤
      (#s' : ℝ) * (#t' : ℝ) := by
    have hc : (#(G.interedges s' t') : ℝ) ≤ #s' * #t' := mod_cast G.card_interedges_le_mul s' t'
    have hd0 : (0 : ℝ) ≤ G.edgeDensity A B := mod_cast G.edgeDensity_nonneg A B
    have hd1 : (G.edgeDensity A B : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one A B
    have hprod1 : (G.edgeDensity A B : ℝ) * #s' * #t' ≤ #s' * #t' := by
      nlinarith [mul_nonneg hs0 ht0]
    rw [abs_sub_le_iff]; constructor <;> linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
      #(G.interedges s' t')), show 0 ≤ (G.edgeDensity A B : ℝ) * #s' * #t' by positivity]
  have hsA : (#s' : ℝ) ≤ #A := mod_cast card_le_card hs'
  have htB : (#t' : ℝ) ≤ #B := mod_cast card_le_card ht'
  by_cases hcs : (#A : ℝ) * ε ≤ #s'
  · by_cases hct : (#B : ℝ) * ε ≤ #t'
    · have hunif := (h hs' ht' hcs hct).le
      have hed : (#(G.interedges s' t') : ℝ) = (G.edgeDensity s' t' : ℝ) * #s' * #t' := by
        rw [← G.card_mul_card_mul_edgeDensity_real s' t']; ring
      rw [hed, show (G.edgeDensity s' t' : ℝ) * #s' * #t' - (G.edgeDensity A B : ℝ) * #s' * #t' =
        ((G.edgeDensity s' t' : ℝ) - G.edgeDensity A B) * (#s' * #t') by ring, abs_mul,
        abs_of_nonneg (mul_nonneg hs0 ht0)]
      exact ((mul_le_mul_of_nonneg_right hunif (mul_nonneg hs0 ht0)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul hsA htB ht0 (Nat.cast_nonneg _)) h.pos.le)).trans_eq
        (by ring)
    · exact htriv.trans
        ((mul_le_mul hsA (not_le.1 hct).le ht0 (Nat.cast_nonneg _)).trans_eq (by ring))
  · exact htriv.trans ((mul_le_mul (not_le.1 hcs).le htB ht0
      (mul_nonneg (Nat.cast_nonneg _) h.pos.le)).trans_eq (by ring))

/-- `SimpleGraph.IsUniform` implies a linear bound on `rectMax` of the centered matrix. -/
theorem rectMax_centeredMatrix_le_of_isUniform {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {ε : ℝ} (h : G.IsUniform ε A B) :
    rectMax (centeredMatrix G A B (G.edgeDensity A B)) ≤ 2 * ε * (#A : ℝ) * (#B : ℝ) := by
  have := h.pos
  linarith [rectMax_centeredMatrix_le_of_isUniform_tight G h, (by positivity : 0 ≤ ε * #A * #B)]

/-- Small `C₄` norm of the `p`-centered matrix implies `SimpleGraph.IsUniform`. -/
theorem isUniform_of_c4Sum_centeredMatrix_le {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {p ε : ℝ} (hε : 0 < ε)
    (hc4 : c4Sum (centeredMatrix G A B p) ≤ (ε ^ 12 / 256) * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2) :
    G.IsUniform ε A B := by
  refine isUniform_of_rectMax_centeredMatrix_le (p := p) G hε ?_
  have hpow := rectMax_pow_four_le_c4Sum (centeredMatrix G A B p)
  simp only [Fintype.card_coe] at hpow
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hpow.trans
    ((mul_le_mul_of_nonneg_left hc4 (by positivity)).trans_eq (by ring)))

/-- `SimpleGraph.IsUniform` implies a linear bound on `c4Sum` of the centered matrix. -/
theorem c4Sum_centeredMatrix_le_of_isUniform {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {ε : ℝ}
    (h : G.IsUniform ε A B) :
    c4Sum (centeredMatrix G A B (G.edgeDensity A B)) ≤ 4 * ε * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 := by
  have hM : ∀ a : A, ∀ b : B, |centeredMatrix G A B (G.edgeDensity A B) a b| ≤ 1 := fun a b ↦ by
    rw [centeredMatrix_apply, abs_sub_le_iff]
    have hd0 : (0 : ℝ) ≤ G.edgeDensity A B := mod_cast G.edgeDensity_nonneg A B
    have hd1 : (G.edgeDensity A B : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one A B
    split_ifs <;> constructor <;> linarith
  have hc := c4Sum_le_four_mul_rectMax_mul_card hM; simp only [Fintype.card_coe] at hc
  have hrm := rectMax_centeredMatrix_le_of_isUniform_tight G h
  calc c4Sum (centeredMatrix G A B (G.edgeDensity A B))
      ≤ 4 * rectMax (centeredMatrix G A B (G.edgeDensity A B)) * #A * #B := hc
    _ ≤ 4 * (ε * #A * #B) * #A * #B := by gcongr
    _ = 4 * ε * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 := by ring

/-! ### Section 3: Lovász First Sampling Lemma -/

private lemma sum_pi_single {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (r : ι) (g : α → ℝ) :
    ∑ I : ι → α, g (I r) = (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) * ∑ a : α, g a := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i = r) (fun _ ↦ α)
  let : Unique {i : ι // i = r} := ⟨⟨⟨r, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  rw [Fintype.sum_equiv e (fun I : ι → α ↦ g (I r)) (fun p ↦ g (p.1 ⟨r, rfl⟩)) fun _ ↦ rfl,
    Fintype.sum_prod_type]
  have hc : Fintype.card {i : ι // i ≠ r} = Fintype.card ι - 1 := by
    simp [Fintype.card_unique, Fintype.card_subtype_compl]
  simp only [sum_const, card_univ, Fintype.card_fun, hc, nsmul_eq_mul, Nat.cast_pow, ← mul_sum]
  exact congrArg _ (Fintype.sum_equiv (Equiv.funUnique {i : ι // i = r} α) _ g fun _ ↦ rfl)

private lemma sum_pi_mul_eq_zero_of_ne {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    {r₁ r₂ : ι} (hne : r₁ ≠ r₂) {g : α → ℝ} (hg : ∑ a : α, g a = 0) :
    ∑ I : ι → α, g (I r₁) * g (I r₂) = 0 := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i = r₂) (fun _ ↦ α)
  let : Unique {i : ι // i = r₂} := ⟨⟨⟨r₂, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  rw [Fintype.sum_equiv e (fun I : ι → α ↦ g (I r₁) * g (I r₂))
      (fun p ↦ g (p.1 ⟨r₂, rfl⟩) * g (p.2 ⟨r₁, hne⟩)) fun _ ↦ mul_comm _ _,
    Fintype.sum_prod_type]; dsimp only
  rw [← sum_mul_sum, Fintype.sum_equiv (Equiv.funUnique {i : ι // i = r₂} α)
    (fun i ↦ g (i ⟨r₂, rfl⟩)) g fun _ ↦ rfl, hg, zero_mul]

private lemma sum_sq_sum_apply_eq_of_sum_eq_zero {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] {g : α → ℝ} (hg : ∑ a : α, g a = 0) :
    ∑ I : ι → α, (∑ r : ι, g (I r)) ^ 2 =
      (Fintype.card ι : ℝ) * (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) * ∑ a : α, g a ^ 2 := by
  simp_rw [sq, sum_mul_sum]; rw [sum_comm]
  have hrow : ∀ r₁ : ι, ∑ I : ι → α, ∑ r₂ : ι, g (I r₁) * g (I r₂) =
      (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) * ∑ a : α, g a ^ 2 := fun r₁ ↦ by
    rw [sum_comm, sum_eq_single r₁ (fun r₂ _ hr ↦ sum_pi_mul_eq_zero_of_ne hr.symm hg)
      (fun hr ↦ (hr (mem_univ r₁)).elim)]
    exact (sum_congr rfl fun _ _ ↦ (sq _).symm).trans (sum_pi_single r₁ fun a ↦ g a ^ 2)
  simp_rw [hrow, sum_const, card_univ, nsmul_eq_mul, mul_assoc, ← sq]

private lemma sum_row_l1_sample_error_le {N q : ℕ} (hq : 0 < q)
    {M : Fin N → Fin N → ℝ} (hM : ∀ i j, |M i j| ≤ 1) (T : Finset (Fin N)) :
    ∑ I : Fin q → Fin N, ∑ a : Fin N,
        |(∑ b ∈ T, M a b) - ((N : ℝ) / q) * ∑ r ∈ univ.filter (fun r ↦ I r ∈ T), M a (I r)| ≤
      (N : ℝ) ^ q * ((N : ℝ) ^ 2 / Real.sqrt q) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq; have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hrow : ∀ a : Fin N, ∑ I : Fin q → Fin N,
      |(∑ b ∈ T, M a b) - ((N : ℝ) / q) * ∑ r ∈ univ.filter (fun r ↦ I r ∈ T), M a (I r)| ≤
      (N : ℝ) ^ q * (N : ℝ) / Real.sqrt q := fun a ↦ by
    let f : Fin N → ℝ := fun b ↦ if b ∈ T then M a b else 0
    let g : Fin N → ℝ := fun b ↦ (N : ℝ) * f b - ∑ c : Fin N, f c
    have hg0 : ∑ b : Fin N, g b = 0 := by
      simp [g, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have hdiff : ∀ I : Fin q → Fin N, (∑ b ∈ T, M a b) -
        ((N : ℝ) / q) * ∑ r ∈ univ.filter (fun r ↦ I r ∈ T), M a (I r) =
          -(1 / (q : ℝ)) * ∑ r : Fin q, g (I r) := fun I ↦ by
      rw [show ∑ b ∈ T, M a b = ∑ b : Fin N, f b from (by
          simp only [f, ← sum_filter]; exact sum_congr (by ext b; simp) fun _ _ ↦ rfl),
        show ∑ r ∈ univ.filter (fun r ↦ I r ∈ T), M a (I r) = ∑ r : Fin q, f (I r) from by
          simp only [f, ← sum_filter]]
      simp only [g, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp; ring
    have hgb : ∑ b : Fin N, g b ^ 2 ≤ (N : ℝ) ^ 3 := by
      have hid : ∑ b : Fin N, g b ^ 2 = (N : ℝ) ^ 2 * ∑ b : Fin N, f b ^ 2 -
          (N : ℝ) * (∑ c : Fin N, f c) ^ 2 := by
        simp_rw [show ∀ b : Fin N, g b ^ 2 = (N : ℝ) ^ 2 * f b ^ 2 - 2 * (N : ℝ) *
            (∑ c : Fin N, f c) * f b + (∑ c : Fin N, f c) ^ 2 from fun b ↦ by dsimp [g]; ring,
          sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
      have hf2 : ∑ b : Fin N, f b ^ 2 ≤ N := (sum_le_sum fun b _ ↦ by
        dsimp [f]; split_ifs; exacts [(sq_le_one_iff_abs_le_one _).2 (hM a b),
          by norm_num]).trans_eq
        (by simp)
      rw [hid]; nlinarith [mul_nonneg hN0.le (sq_nonneg (∑ c : Fin N, f c))]
    have hvar : ∑ I : Fin q → Fin N, ((∑ b ∈ T, M a b) - ((N : ℝ) / q) *
        ∑ r ∈ univ.filter (fun r ↦ I r ∈ T), M a (I r)) ^ 2 ≤ (N : ℝ) ^ q * ((N : ℝ) ^ 2 / q) := by
      simp_rw [hdiff, mul_pow, ← mul_sum]; rw [sum_sq_sum_apply_eq_of_sum_eq_zero hg0,
        Fintype.card_fin, Fintype.card_fin]
      calc (-(1 / (q : ℝ))) ^ 2 * ((q : ℝ) * (N : ℝ) ^ (q - 1) * ∑ b : Fin N, g b ^ 2)
          ≤ (-(1 / (q : ℝ))) ^ 2 * ((q : ℝ) * (N : ℝ) ^ (q - 1) * (N : ℝ) ^ 3) := by gcongr
        _ = (N : ℝ) ^ (q - 1) * N * ((N : ℝ) ^ 2 / q) := by field_simp
        _ = (N : ℝ) ^ q * ((N : ℝ) ^ 2 / q) := by rw [← pow_succ, Nat.sub_add_cancel hq]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin q → Fin N))) (f := fun I ↦
      |(∑ b ∈ T, M a b) - ((N : ℝ) / q) * ∑ r ∈ univ.filter (fun r ↦ I r ∈ T), M a (I r)|)
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, sq_abs] at hcs
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hcs.trans ((mul_le_mul_of_nonneg_left
      hvar (by positivity)).trans_eq (by rw [div_pow, Real.sq_sqrt hq0.le]; ring)))
  rw [sum_comm]; exact (sum_le_sum fun a _ ↦ hrow a).trans_eq
    (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private lemma threshold_sum_sub_err {α : Type*} [Fintype α] (w wHat : α → ℝ) (S : Finset α) :
    ∑ a ∈ S, w a - ∑ a : α, |w a - wHat a| ≤
      ∑ a ∈ @Finset.filter _ (fun a ↦ 0 ≤ wHat a) (Classical.decPred _) univ, w a := by
  classical
  let Astar := univ.filter (fun a : α ↦ 0 ≤ wHat a)
  have h1 : ∀ a ∈ Astar \ S, -|w a - wHat a| ≤ w a := fun a ha ↦ by
    linarith [(mem_filter.1 (mem_sdiff.1 ha).1).2, neg_abs_le (w a - wHat a)]
  have h2 : ∀ a ∈ S \ Astar, -|w a - wHat a| ≤ -w a := fun a ha ↦ by
    have hwa : wHat a < 0 := not_le.1 fun h ↦ (mem_sdiff.1 ha).2 (mem_filter.2 ⟨mem_univ a, h⟩)
    linarith [le_abs_self (w a - wHat a)]
  have hdiff : ∑ a ∈ Astar, w a - ∑ a ∈ S, w a = ∑ a ∈ Astar \ S, w a - ∑ a ∈ S \ Astar, w a :=
    sum_sdiff_sub_sum_sdiff.symm
  have hsum : -(∑ a : α, |w a - wHat a|) ≤ ∑ a ∈ Astar \ S, w a - ∑ a ∈ S \ Astar, w a :=
    (neg_le_neg (sum_le_sum_of_subset_of_nonneg (subset_univ ((Astar \ S) ∪ (S \ Astar)))
      fun _ _ _ ↦ abs_nonneg _)).trans (by
      rw [sum_union (disjoint_sdiff_self_right.mono_left sdiff_subset), neg_add]
      simp_rw [← sum_neg_distrib]
      exact (add_le_add (sum_le_sum h1) (sum_le_sum h2)).trans_eq
        (by rw [sum_neg_distrib, ← sub_eq_add_neg]))
  linarith

private lemma card_filter_le_of_sum_le {Ω : Type*} [Fintype Ω] {f : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x) (t : ℝ) :
    (#(@Finset.filter _ (fun x : Ω ↦ t ≤ f x) (Classical.decPred _) univ) : ℝ) * t ≤
      ∑ x : Ω, f x := by
  classical
  exact ((show (#(univ.filter fun x : Ω ↦ t ≤ f x) : ℝ) * t = ∑ _x ∈ univ.filter
    (fun x : Ω ↦ t ≤ f x), t by simp only [sum_const, nsmul_eq_mul]).trans_le (sum_le_sum
      fun x hx ↦ (mem_filter.1 hx).2)).trans (sum_le_univ_sum_of_nonneg hf)

private lemma half_card_le_filter_le_two_mul {Ω : Type*} [Fintype Ω] {f : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x) {μ : ℝ} (hμ : 0 ≤ μ)
    (hsum : ∑ x : Ω, f x ≤ (Fintype.card Ω : ℝ) * μ) :
    (Fintype.card Ω : ℝ) / 2 ≤
      #(@Finset.filter _ (fun x : Ω ↦ f x ≤ 2 * μ) (Classical.decPred _) univ) := by
  classical
  have hpart : (#(univ.filter fun x : Ω ↦ f x ≤ 2 * μ) : ℝ) +
      #(univ.filter fun x : Ω ↦ 2 * μ < f x) = Fintype.card Ω := by
    have h := card_filter_add_card_filter_not (s := univ) (fun x : Ω ↦ f x ≤ 2 * μ)
    simp only [not_le, card_univ] at h; exact_mod_cast h
  rcases eq_or_lt_of_le hμ with rfl | hμpos
  · rw [show univ.filter (fun x : Ω ↦ f x ≤ 2 * (0 : ℝ)) = univ from by
      ext x; simp only [mem_filter, mem_univ, true_and, mul_zero, iff_true]
      linarith [single_le_sum (fun y _ ↦ hf y) (mem_univ x), hsum], card_univ]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)]
  · have hbad : (#(univ.filter fun x : Ω ↦ 2 * μ < f x) : ℝ) ≤ (Fintype.card Ω : ℝ) / 2 :=
      le_of_mul_le_mul_right (((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun x hx ↦
        mem_filter.2 ⟨mem_univ x, (mem_filter.1 hx).2.le⟩)) (by positivity)).trans
        ((card_filter_le_of_sum_le hf (2 * μ)).trans hsum)).trans_eq (by ring))
        (by positivity : 0 < 2 * μ)
    linarith

/-- One-sided threshold rectangle approximation (Lovász Lemma 10.4): for any rectangle `(S, T)`
in a bounded matrix `M : Fin N → Fin N → ℝ`, at least half of all `q`-element row and column
samples produce threshold subsets approximating `∑ a ∈ S, ∑ b ∈ T, M a b` within `4 N² / √q`. -/
theorem exists_threshold_sum_approx {N q : ℕ} (hq : 0 < q)
    {M : Fin N → Fin N → ℝ} (hM : ∀ i j, |M i j| ≤ 1) (S T : Finset (Fin N)) :
    (Fintype.card ((Fin q → Fin N) × (Fin q → Fin N)) : ℝ) / 2 ≤
      #(@Finset.filter _ (fun p : (Fin q → Fin N) × (Fin q → Fin N) ↦
        ∃ S₁ S₂ : Finset (Fin q),
          let Astar := @Finset.filter _ (fun a : Fin N ↦ 0 ≤ ∑ r ∈ S₂, M a (p.2 r))
            (Classical.decPred _) univ
          let Bstar := @Finset.filter _ (fun b : Fin N ↦ 0 ≤ ∑ r ∈ S₁, M (p.1 r) b)
            (Classical.decPred _) univ
          ∑ a ∈ S, ∑ b ∈ T, M a b - 4 * (N : ℝ) ^ 2 / Real.sqrt q ≤
            ∑ a ∈ Astar, ∑ b ∈ Bstar, M a b) (Classical.decPred _) univ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [@filter_true_of_mem _ _ (Classical.decPred _) _ fun _ _ ↦
      ⟨∅, ∅, by simp [eq_empty_of_isEmpty S]⟩, card_univ]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ((Fin q → Fin 0) × (Fin q → Fin 0)))]
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq; have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let S₂of : (Fin q → Fin N) → Finset (Fin q) := fun I₂ ↦ univ.filter fun r ↦ I₂ r ∈ T
  let Aof : (Fin q → Fin N) → Finset (Fin N) :=
    fun I₂ ↦ univ.filter fun a ↦ 0 ≤ ∑ r ∈ S₂of I₂, M a (I₂ r)
  let S₁of : (Fin q → Fin N) × (Fin q → Fin N) → Finset (Fin q) :=
    fun p ↦ univ.filter fun r ↦ p.1 r ∈ Aof p.2
  let err₁ : (Fin q → Fin N) → ℝ := fun I₂ ↦
    ∑ a : Fin N, |(∑ b ∈ T, M a b) - ((N : ℝ) / q) * ∑ r ∈ S₂of I₂, M a (I₂ r)|
  let err₂ : (Fin q → Fin N) × (Fin q → Fin N) → ℝ := fun p ↦
    ∑ b : Fin N, |(∑ a ∈ Aof p.2, M a b) - ((N : ℝ) / q) * ∑ r ∈ S₁of p, M (p.1 r) b|
  have hsum1 : ∑ p : (Fin q → Fin N) × (Fin q → Fin N), err₁ p.2 ≤
      (N : ℝ) ^ q * ((N : ℝ) ^ q * ((N : ℝ) ^ 2 / Real.sqrt q)) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (sum_row_l1_sample_error_le hq hM T) (by positivity)
  have hsum2 : ∑ p : (Fin q → Fin N) × (Fin q → Fin N), err₂ p ≤
      (N : ℝ) ^ q * ((N : ℝ) ^ q * ((N : ℝ) ^ 2 / Real.sqrt q)) := by
    rw [Fintype.sum_prod_type, sum_comm]; refine (sum_le_sum fun I₂ _ ↦ sum_row_l1_sample_error_le
      hq (M := fun b a ↦ M a b) (fun b a ↦ hM a b) (Aof I₂)).trans_eq
      (by simp [sum_const, card_univ, Fintype.card_fin])
  have hsum_err : ∑ p : (Fin q → Fin N) × (Fin q → Fin N), (err₁ p.2 + err₂ p) ≤
      (Fintype.card ((Fin q → Fin N) × (Fin q → Fin N)) : ℝ) *
        (2 * (N : ℝ) ^ 2 / Real.sqrt q) := by
    have hadd : ∑ p : (Fin q → Fin N) × (Fin q → Fin N), (err₁ p.2 + err₂ p) =
        (∑ p : (Fin q → Fin N) × (Fin q → Fin N), err₁ p.2) +
          ∑ p : (Fin q → Fin N) × (Fin q → Fin N), err₂ p := sum_add_distrib
    rw [hadd, show (Fintype.card ((Fin q → Fin N) × (Fin q → Fin N)) : ℝ) = (N : ℝ) ^ q *
      (N : ℝ) ^ q by simp [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]]
    linarith [hsum1, hsum2, show (N : ℝ) ^ q * (N : ℝ) ^ q * (2 * (N : ℝ) ^ 2 / Real.sqrt q) =
      2 * ((N : ℝ) ^ q * ((N : ℝ) ^ q * ((N : ℝ) ^ 2 / Real.sqrt q))) by ring]
  refine (half_card_le_filter_le_two_mul (fun p ↦ add_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)
    (sum_nonneg fun _ _ ↦ abs_nonneg _)) (by positivity) hsum_err).trans
    (Nat.cast_le.2 (card_le_card fun p hp ↦ ?_))
  have herr_le : err₁ p.2 + err₂ p ≤ 4 * (N : ℝ) ^ 2 / Real.sqrt q :=
    ((mem_filter.1 hp).2).trans_eq (by ring)
  have hscale : (0 : ℝ) < (N : ℝ) / q := div_pos hN0 hq0
  have hmul_iff : ∀ x : ℝ, 0 ≤ ((N : ℝ) / q) * x ↔ 0 ≤ x :=
    fun x ↦ ⟨fun h ↦ nonneg_of_mul_nonneg_right h hscale, mul_nonneg hscale.le⟩
  have hAstar : Aof p.2 = univ.filter (fun a : Fin N ↦ 0 ≤ ((N : ℝ) / q) * ∑ r ∈ S₂of p.2,
      M a (p.2 r)) := by ext a; simp only [Aof, mem_filter, mem_univ, true_and, hmul_iff]
  have hBstar : univ.filter (fun b : Fin N ↦ 0 ≤ ∑ r ∈ S₁of p, M (p.1 r) b) = univ.filter
      (fun b : Fin N ↦ 0 ≤ ((N : ℝ) / q) * ∑ r ∈ S₁of p, M (p.1 r) b) := by
    ext b; simp only [mem_filter, mem_univ, true_and, hmul_iff]
  have hstep1 := threshold_sum_sub_err (fun a ↦ ∑ b ∈ T, M a b)
    (fun a ↦ ((N : ℝ) / q) * ∑ r ∈ S₂of p.2, M a (p.2 r)) S
  have hstep2 := threshold_sum_sub_err (fun b ↦ ∑ a ∈ Aof p.2, M a b)
    (fun b ↦ ((N : ℝ) / q) * ∑ r ∈ S₁of p, M (p.1 r) b) T
  rw [← hAstar] at hstep1; rw [← hBstar] at hstep2
  have hstep2' : ∑ a ∈ Aof p.2, ∑ b ∈ T, M a b - err₂ p ≤ ∑ a ∈ Aof p.2, ∑ b ∈ univ.filter
      (fun b : Fin N ↦ 0 ≤ ∑ r ∈ S₁of p, M (p.1 r) b), M a b :=
    (show ∑ a ∈ Aof p.2, ∑ b ∈ T, M a b = ∑ b ∈ T, ∑ a ∈ Aof p.2, M a b from
      sum_comm).symm ▸ hstep2.trans_eq sum_comm
  exact (@mem_filter _ _ (Classical.decPred _) _ _).2 ⟨mem_univ _, S₁of p, S₂of p.2, by linarith⟩

/-- Two-sided threshold rectangle approximation for `rectMax` (Lovász Lemma 10.4): at least half
of all `q`-element row and column samples produce threshold subsets (up to a sign `σ ∈ {1, -1}`)
capturing `rectMax M` within `4 N² / √q`. -/
theorem exists_threshold_rectMax_approx {N q : ℕ} (hq : 0 < q)
    {M : Fin N → Fin N → ℝ} (hM : ∀ i j, |M i j| ≤ 1) :
    (Fintype.card ((Fin q → Fin N) × (Fin q → Fin N)) : ℝ) / 2 ≤
      #(@Finset.filter _ (fun p : (Fin q → Fin N) × (Fin q → Fin N) ↦
        ∃ S₁ S₂ : Finset (Fin q), ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          let Astar := @Finset.filter _ (fun a : Fin N ↦ 0 ≤ σ * ∑ r ∈ S₂, M a (p.2 r))
            (Classical.decPred _) univ
          let Bstar := @Finset.filter _ (fun b : Fin N ↦ 0 ≤ σ * ∑ r ∈ S₁, M (p.1 r) b)
            (Classical.decPred _) univ
          rectMax M - 4 * (N : ℝ) ^ 2 / Real.sqrt q ≤
            |∑ a ∈ Astar, ∑ b ∈ Bstar, M a b|) (Classical.decPred _) univ) := by
  classical
  obtain ⟨⟨S, T⟩, _, hST⟩ := exists_mem_eq_sup' (s :=
    (univ : Finset (Finset (Fin N) × Finset (Fin N))))
    univ_nonempty (fun ST ↦ |∑ a ∈ ST.1, ∑ b ∈ ST.2, M a b|)
  have hrect_abs : rectMax M = |∑ a ∈ S, ∑ b ∈ T, M a b| := by rw [rectMax_def, hST]
  rcases le_or_gt 0 (∑ a ∈ S, ∑ b ∈ T, M a b) with hpos | hneg
  · refine (exists_threshold_sum_approx hq hM S T).trans
      (Nat.cast_le.2 (card_le_card fun p hp ↦ ?_))
    obtain ⟨S₁, S₂, hbd⟩ := ((@mem_filter _ _ (Classical.decPred _) _ _).1 hp).2
    refine (@mem_filter _ _ (Classical.decPred _) _ _).2 ⟨mem_univ _, S₁, S₂, 1, Or.inl rfl, ?_⟩
    simp only [one_mul]; rw [hrect_abs, abs_of_nonneg hpos]; exact hbd.trans (le_abs_self _)
  · refine (exists_threshold_sum_approx hq (M := -M) (fun i j ↦ by simpa using hM i j) S T).trans
      (Nat.cast_le.2 (card_le_card fun p hp ↦ ?_))
    obtain ⟨S₁, S₂, hbd⟩ := ((@mem_filter _ _ (Classical.decPred _) _ _).1 hp).2
    refine (@mem_filter _ _ (Classical.decPred _) _ _).2 ⟨mem_univ _, S₁, S₂, -1, Or.inr rfl, ?_⟩
    have hA : (univ.filter fun a : Fin N ↦ 0 ≤ (-1 : ℝ) * ∑ r ∈ S₂, M a (p.2 r)) =
        univ.filter fun a : Fin N ↦ 0 ≤ ∑ r ∈ S₂, (-M) a (p.2 r) := by ext; simp [sum_neg_distrib]
    have hB : (univ.filter fun b : Fin N ↦ 0 ≤ (-1 : ℝ) * ∑ r ∈ S₁, M (p.1 r) b) =
        univ.filter fun b : Fin N ↦ 0 ≤ ∑ r ∈ S₁, (-M) (p.1 r) b := by ext; simp [sum_neg_distrib]
    simpa [hA, hB, Pi.neg_apply, sum_neg_distrib, hrect_abs, abs_of_neg hneg] using
      hbd.trans (le_abs_self _)

private lemma sum_sq_sum_offDiag_le {F' V : Type*} [Fintype F'] [DecidableEq F'] [Fintype V]
    {h : V → V → ℝ} (hh0 : ∑ u : V, ∑ v : V, h u v = 0) (hhb : ∀ u v, |h u v| ≤ 2) :
    ∑ y : F' → V, (∑ p ∈ (univ : Finset F').offDiag, h (y p.1) (y p.2)) ^ 2 ≤
      16 * (Fintype.card F' : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ Fintype.card F' := by
  let off := (univ : Finset F').offDiag
  have hdisj_zero : ∀ p ∈ off, ∀ q ∈ off, Disjoint ({p.1, p.2} : Finset F') {q.1, q.2} →
      ∑ y : F' → V, h (y p.1) (y p.2) * h (y q.1) (y q.2) = 0 := by
    intro p _ q hq hdisj; have hqne : q.1 ≠ q.2 := (mem_offDiag.1 hq).2.2
    let S : Finset F' := {q.1, q.2}
    have hq1 : q.1 ∈ S := mem_insert_self _ _
    have hq2 : q.2 ∈ S := mem_insert_of_mem (mem_singleton_self _)
    have hp1 : p.1 ∉ S := Finset.disjoint_left.1 hdisj (by simp)
    have hp2 : p.2 ∉ S := Finset.disjoint_left.1 hdisj (by simp)
    let e := Equiv.piEquivPiSubtypeProd (fun i : F' ↦ i ∈ S) (fun _ ↦ V)
    let e2 : ({i : F' // i ∈ S} → V) ≃ V × V := ⟨fun y₁ ↦ (y₁ ⟨q.1, hq1⟩, y₁ ⟨q.2, hq2⟩),
      fun uv i ↦ if i.1 = q.1 then uv.1 else uv.2, fun y₁ ↦ funext fun ⟨i, hi⟩ ↦ by
        rcases mem_insert.1 hi with rfl | hi2; · simp
        · have hiq2 : i = q.2 := mem_singleton.1 hi2; subst hiq2; simp [hqne.symm],
      fun ⟨u, v⟩ ↦ by ext <;> simp [hqne.symm]⟩
    have hzero : ∑ y₁ : {i : F' // i ∈ S} → V, h (y₁ ⟨q.1, hq1⟩) (y₁ ⟨q.2, hq2⟩) = 0 := by
      rw [Fintype.sum_equiv e2 (fun y₁ ↦ h (y₁ ⟨q.1, hq1⟩) (y₁ ⟨q.2, hq2⟩))
        (fun uv ↦ h uv.1 uv.2) fun _ ↦ rfl, Fintype.sum_prod_type, hh0]
    rw [Fintype.sum_equiv e (fun y : F' → V ↦ h (y p.1) (y p.2) * h (y q.1) (y q.2))
        (fun xy : ({i : F' // i ∈ S} → V) × ({i : F' // i ∉ S} → V) ↦
          h (xy.1 ⟨q.1, hq1⟩) (xy.1 ⟨q.2, hq2⟩) * h (xy.2 ⟨p.1, hp1⟩) (xy.2 ⟨p.2, hp2⟩))
        fun _ ↦ mul_comm _ _, Fintype.sum_prod_type]; dsimp only
    rw [← sum_mul_sum, hzero, zero_mul]
  have hbd_pair : ∀ p q : F' × F', ∑ y : F' → V, h (y p.1) (y p.2) * h (y q.1) (y q.2) ≤
      4 * (Fintype.card V : ℝ) ^ Fintype.card F' := fun p q ↦
    (sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun y _ ↦ by
      have h1 := abs_le.1 (hhb (y p.1) (y p.2)); have h2 := abs_le.1 (hhb (y q.1) (y q.2))
      nlinarith).trans_eq (by simp [sum_const, card_univ]; ring)
  have hcount : ∀ p : F' × F', (#(off.filter fun q ↦
      ¬Disjoint ({p.1, p.2} : Finset F') {q.1, q.2}) : ℝ) ≤ 4 * Fintype.card F' := fun p ↦ by
    have hsub : off.filter (fun q ↦ ¬Disjoint ({p.1, p.2} : Finset F') {q.1, q.2}) ⊆
        (({p.1, p.2} ×ˢ (univ : Finset F')) ∪ ((univ : Finset F') ×ˢ {p.1, p.2})) := fun q hq ↦ by
      obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 (mem_filter.1 hq).2
      simp only [mem_union, mem_product, mem_univ, and_true, true_and]
      rcases mem_insert.1 hx2 with rfl | hx2'; · exact Or.inl hx1
      · rw [mem_singleton.1 hx2'] at hx1; exact Or.inr hx1
    have hc2 : #({p.1, p.2} ×ˢ (univ : Finset F')) + #((univ : Finset F') ×ˢ {p.1, p.2}) ≤
        4 * Fintype.card F' := by
      simp only [card_product, card_univ]; have h2 := card_le_two (a := p.1) (b := p.2); nlinarith
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans hc2)
  have hoff_card : (#off : ℝ) ≤ (Fintype.card F' : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast (offDiag_card (s := (univ : Finset F'))).trans_le
      (by rw [card_univ]; exact Nat.sub_le _ _)
  simp_rw [sq, sum_mul_sum]; rw [sum_comm]
  calc ∑ p ∈ off, ∑ y : F' → V, ∑ q ∈ off, h (y p.1) (y p.2) * h (y q.1) (y q.2)
      = ∑ p ∈ off, ∑ q ∈ off.filter (fun q ↦ ¬Disjoint ({p.1, p.2} : Finset F') {q.1, q.2}),
          ∑ y : F' → V, h (y p.1) (y p.2) * h (y q.1) (y q.2) :=
        sum_congr rfl fun p hp ↦ sum_comm.trans (by
          rw [← sum_filter_add_sum_filter_not off (fun q ↦ ¬Disjoint ({p.1, p.2} : Finset F')
            {q.1, q.2}), sum_eq_zero fun q hq ↦ hdisj_zero p hp q (mem_filter.1 hq).1
            (not_not.1 (mem_filter.1 hq).2), add_zero])
    _ ≤ ∑ _p ∈ off, (4 * (Fintype.card F' : ℝ)) * (4 * (Fintype.card V : ℝ) ^ Fintype.card F') :=
        sum_le_sum fun p _ ↦ (sum_le_sum fun q _ ↦ hbd_pair p q).trans (by
          rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcount p) (by positivity))
    _ ≤ (Fintype.card F' : ℝ) ^ 2 *
          ((4 * (Fintype.card F' : ℝ)) * (4 * (Fintype.card V : ℝ) ^ Fintype.card F')) := by
        rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hoff_card (by positivity)
    _ = 16 * (Fintype.card F' : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ Fintype.card F' := by ring

private lemma card_filter_offDiag_gt_le {F' V : Type*} [Fintype F'] [DecidableEq F'] [Fintype V]
    {N : ℕ} (hN : Fintype.card F' ≤ N) (hVpos : 0 < Fintype.card V)
    {K : V → V → ℝ} (hK : ∀ x y, |K x y| ≤ 1) {ε : ℝ} (hε : 0 < ε) (hNpos : 0 < N)
    (U₁ U₂ : Finset V) :
    (#(@Finset.filter _ (fun yF : F' → V ↦
        (ε / 4) * (N : ℝ) ^ 2 < |∑ q' ∈ (univ : Finset F').offDiag,
          (@ite _ (yF q'.1 ∈ U₁ ∧ yF q'.2 ∈ U₂) (Classical.dec _) (K (yF q'.1) (yF q'.2)) 0) -
          (Fintype.card F' : ℝ) * ((Fintype.card F' : ℝ) - 1) *
            ((∑ u : V, ∑ v : V, @ite _ (u ∈ U₁ ∧ v ∈ U₂) (Classical.dec _) (K u v) 0) /
              (Fintype.card V : ℝ) ^ 2)|) (Classical.decPred _) univ) : ℝ) ≤
      (256 / (ε ^ 2 * N)) * (Fintype.card V : ℝ) ^ Fintype.card F' := by
  classical
  have hV0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hVpos
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  let g : V → V → ℝ := fun u v ↦ @ite _ (u ∈ U₁ ∧ v ∈ U₂) (Classical.dec _) (K u v) 0
  let μ : ℝ := (∑ u : V, ∑ v : V, g u v) / (Fintype.card V : ℝ) ^ 2
  let m : ℕ := Fintype.card F'; let h : V → V → ℝ := fun u v ↦ g u v - μ
  have hh0 : ∑ u : V, ∑ v : V, h u v = 0 := by
    simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, μ]; field_simp; ring
  have hhb : ∀ u v, |h u v| ≤ 2 := fun u v ↦ by
    have hg1 : ∀ a b, |g a b| ≤ 1 := fun a b ↦ by dsimp [g]; split_ifs <;> [exact hK a b; norm_num]
    have hμ1 : |μ| ≤ 1 := by
      dsimp [μ]; rw [abs_div, abs_of_pos (pow_pos hV0 2), div_le_one (pow_pos hV0 2)]
      exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _)).trans
        ((sum_le_sum fun u _ ↦ sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun v _ ↦ hg1 u v).trans_eq
          (by simp [sum_const, card_univ, sq]))
    exact (abs_sub _ _).trans (by linarith [hg1 u v])
  have hdiff_id : ∀ yF : F' → V, (∑ q' ∈ (univ : Finset F').offDiag, g (yF q'.1) (yF q'.2)) -
        (m : ℝ) * ((m : ℝ) - 1) * μ = ∑ q' ∈ (univ : Finset F').offDiag, h (yF q'.1) (yF q'.2) :=
    fun yF ↦ by
      simp only [h, sum_sub_distrib, sum_const, nsmul_eq_mul]
      rw [show (#((univ : Finset F').offDiag) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) by
        rw [offDiag_card, card_univ, Nat.cast_sub (Nat.le_mul_self _)]; dsimp [m]; push_cast; ring]
  let S (yF : F' → V) := ∑ q' ∈ (univ : Finset F').offDiag, g (yF q'.1) (yF q'.2) -
    (m : ℝ) * ((m : ℝ) - 1) * μ
  have hsub : univ.filter (fun yF : F' → V ↦ (ε / 4) * (N : ℝ) ^ 2 < |S yF|) ⊆
      univ.filter (fun yF : F' → V ↦ ((ε / 4) * (N : ℝ) ^ 2) ^ 2 ≤ S yF ^ 2) := fun yF hyF ↦ by
    simp only [mem_filter, mem_univ, true_and] at hyF ⊢
    exact (pow_le_pow_left₀ (by positivity) hyF.le 2).trans_eq (sq_abs _)
  have hmark := card_filter_le_of_sum_le (Ω := F' → V) (f := fun yF ↦ S yF ^ 2)
    (fun _ ↦ sq_nonneg _) (((ε / 4) * (N : ℝ) ^ 2) ^ 2)
  have hvar' : ∑ yF : F' → V, S yF ^ 2 ≤ 16 * (N : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ m := by
    simp_rw [S, hdiff_id]; have hmN : (m : ℝ) ≤ N := Nat.cast_le.2 hN
    exact (sum_sq_sum_offDiag_le (F' := F') hh0 hhb).trans (by gcongr)
  have h1 := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card hsub)) (sq_nonneg _)).trans
    (hmark.trans hvar')
  exact le_of_mul_le_mul_right (h1.trans_eq (by field_simp; ring)) (by positivity)

private noncomputable def sampleThreshPair {N q : ℕ} {V : Type*} [Fintype V] (K : V → V → ℝ)
    (p : (Fin q → Fin N) × (Fin q → Fin N))
    (yR : {i : Fin N // i ∈ univ.image p.1 ∪ univ.image p.2} → V)
    (t : Finset (Fin q) × Finset (Fin q) × Bool) : Finset V × Finset V :=
  let σ : ℝ := if t.2.2 then 1 else -1
  (@Finset.filter _ (fun v : V ↦ 0 ≤
      σ * ∑ r ∈ t.2.1, K v (yR ⟨p.2 r, mem_union_right _ (mem_image_of_mem _ (mem_univ r))⟩))
      (Classical.decPred _) univ,
   @Finset.filter _ (fun w : V ↦ 0 ≤
      σ * ∑ r ∈ t.1, K (yR ⟨p.1 r, mem_union_left _ (mem_image_of_mem _ (mem_univ r))⟩) w)
      (Classical.decPred _) univ)

private def offDiagGood {F' V : Type*} [Fintype F'] [Fintype V]
    (K : V → V → ℝ) (ε : ℝ) (N : ℕ) (U : Finset V × Finset V) (yF : F' → V) : Prop :=
  (ε / 4) * (N : ℝ) ^ 2 < |∑ q' ∈ (univ : Finset F').offDiag,
      (@ite _ (yF q'.1 ∈ U.1 ∧ yF q'.2 ∈ U.2) (Classical.dec _) (K (yF q'.1) (yF q'.2)) 0) -
    (Fintype.card F' : ℝ) * ((Fintype.card F' : ℝ) - 1) *
      ((∑ u : V, ∑ v : V, @ite _ (u ∈ U.1 ∧ v ∈ U.2) (Classical.dec _) (K u v) 0) /
        (Fintype.card V : ℝ) ^ 2)|

private lemma sum_ite_le_of_equiv_exists {α β γ κ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype κ] (e : α ≃ β × γ) (Bad : α → Prop) [instBad : DecidablePred Bad]
    (P : β → κ → γ → Prop) [∀ b k c, Decidable (P b k c)]
    (h : ∀ a, Bad a → ∃ k, P (e a).1 k (e a).2) :
    (∑ a : α, if Bad a then (1 : ℝ) else 0) ≤
      ∑ b : β, ∑ k : κ, (#(univ.filter fun c : γ ↦ P b k c) : ℝ) := by
  let fInd : β × γ → ℝ := fun bc ↦ ∑ k : κ, if P bc.1 k bc.2 then (1 : ℝ) else 0
  calc ∑ a : α, (if Bad a then (1 : ℝ) else 0)
      ≤ ∑ a : α, fInd (e a) := sum_le_sum fun a _ ↦ by
        by_cases ha : Bad a
        · obtain ⟨k, hk⟩ := h a ha; simp only [ha, ↓reduceIte]
          have h1 := single_le_sum (f := fun k' : κ ↦ if P (e a).1 k' (e a).2 then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) (mem_univ k)
          simp only [hk, ↓reduceIte] at h1; exact h1
        · simp only [ha, ↓reduceIte]; exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    _ = ∑ bc : β × γ, fInd bc := Fintype.sum_equiv e _ fInd fun _ ↦ rfl
    _ = ∑ b : β, ∑ k : κ, (#(univ.filter fun c : γ ↦ P b k c) : ℝ) := by
        rw [Fintype.sum_prod_type]; refine sum_congr rfl fun b _ ↦ sum_comm.trans
          (sum_congr rfl fun k _ ↦ by rw [card_filter]; push_cast; rfl)

private lemma sample_rectMax_hsub.{u} {N q : ℕ} (hN1 : 1 ≤ N)
    {V : Type u} [Fintype V] (hVpos : 0 < Fintype.card V)
    {K : V → V → ℝ} (hK : ∀ x y, |K x y| ≤ 1) {η ε : ℝ}
    (hKrect : rectMax K ≤ η * (Fintype.card V : ℝ) ^ 2)
    (hq_sqrt : 4 / Real.sqrt q ≤ ε / 2) (hN_lin : 4 * (q : ℝ) + 1 ≤ (ε / 4) * N)
    (p : (Fin q → Fin N) × (Fin q → Fin N)) (y : Fin N → V)
    (hgt : (η + ε) * (N : ℝ) ^ 2 < rectMax (fun i j ↦ K (y i) (y j)))
    (S₁ S₂ : Finset (Fin q)) (b : Bool)
    (hbd : rectMax (fun i j ↦ K (y i) (y j)) - 4 * (N : ℝ) ^ 2 / Real.sqrt q ≤
      |∑ a ∈ @Finset.filter _ (fun a : Fin N ↦ 0 ≤ (if b then (1 : ℝ) else -1) *
          ∑ r ∈ S₂, K (y a) (y (p.2 r))) (Classical.decPred _) univ,
        ∑ b' ∈ @Finset.filter _ (fun b' : Fin N ↦ 0 ≤ (if b then (1 : ℝ) else -1) *
          ∑ r ∈ S₁, K (y (p.1 r)) (y b')) (Classical.decPred _) univ, K (y a) (y b')|) :
    let R : Finset (Fin N) := univ.image p.1 ∪ univ.image p.2
    let e := Equiv.piEquivPiSubtypeProd (fun i : Fin N ↦ i ∈ R) (fun _ ↦ V)
    offDiagGood K ε N (sampleThreshPair K p (e y).1 (S₁, S₂, b)) (e y).2 := by
  intro R e; classical
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  have hV0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hVpos
  have hRcard : #R ≤ 2 * q := (card_union_le _ _).trans ((add_le_add card_image_le
    card_image_le).trans_eq (by simp only [card_univ, Fintype.card_fin, two_mul]))
  let F' := {i : Fin N // i ∉ R}; let U := sampleThreshPair K p (e y).1 (S₁, S₂, b)
  let g : V → V → ℝ := fun u v ↦ @ite _ (u ∈ U.1 ∧ v ∈ U.2) (Classical.dec _) (K u v) 0
  let μ : ℝ := (∑ u : V, ∑ v : V, g u v) / (Fintype.card V : ℝ) ^ 2; let m : ℕ := Fintype.card F'
  let Y := ∑ q' ∈ (univ : Finset F').offDiag, g ((e y).2 q'.1) ((e y).2 q'.2)
  change (ε / 4) * (N : ℝ) ^ 2 < |Y - (m : ℝ) * ((m : ℝ) - 1) * μ|
  have hA_eq : univ.filter (fun a : Fin N ↦ 0 ≤ (if b then (1 : ℝ) else -1) *
      ∑ r ∈ S₂, K (y a) (y (p.2 r))) = univ.filter (fun a : Fin N ↦ y a ∈ U.1) := by
    ext a; dsimp only [U, sampleThreshPair]; simp only [mem_filter, mem_univ, true_and]; rfl
  have hB_eq : univ.filter (fun b' : Fin N ↦ 0 ≤ (if b then (1 : ℝ) else -1) *
      ∑ r ∈ S₁, K (y (p.1 r)) (y b')) = univ.filter (fun b' : Fin N ↦ y b' ∈ U.2) := by
    ext b'; dsimp only [U, sampleThreshPair]; simp only [mem_filter, mem_univ, true_and]; rfl
  have hsum_eq : ∑ a ∈ univ.filter (fun a : Fin N ↦ 0 ≤ (if b then (1 : ℝ) else -1) *
        ∑ r ∈ S₂, K (y a) (y (p.2 r))), ∑ b' ∈ univ.filter (fun b' : Fin N ↦
        0 ≤ (if b then (1 : ℝ) else -1) * ∑ r ∈ S₁, K (y (p.1 r)) (y b')), K (y a) (y b') =
      ∑ a : Fin N, ∑ b' : Fin N, g (y a) (y b') := by
    rw [hA_eq, hB_eq, sum_filter]; refine sum_congr rfl fun a _ ↦ ?_; by_cases ha : y a ∈ U.1
    · simp only [ha, ↓reduceIte, sum_filter]; exact sum_congr rfl fun _ _ ↦ by simp [g, ha]
    · simp only [ha, ↓reduceIte]; exact (sum_eq_zero fun b' _ ↦ by
        dsimp only [g]; split_ifs with h <;> [exact absurd h.1 ha; rfl]).symm
  let Fset := univ.filter (fun i : Fin N ↦ i ∉ R)
  have hY_eq : Y = ∑ ab ∈ Fset.offDiag, g (y ab.1) (y ab.2) := sum_bij
    (fun q' _ ↦ (q'.1.1, q'.2.1)) (fun q' hq' ↦ mem_offDiag.2 ⟨mem_filter.2 ⟨mem_univ _, q'.1.2⟩,
      mem_filter.2 ⟨mem_univ _, q'.2.2⟩, fun h ↦ (mem_offDiag.1 hq').2.2 (Subtype.ext h)⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Subtype.ext (Prod.ext_iff.1 h).2))
    (fun ab hab ↦ have h := mem_offDiag.1 hab; ⟨(⟨ab.1, (mem_filter.1 h.1).2⟩,
      ⟨ab.2, (mem_filter.1 h.2.1).2⟩), mem_offDiag.2 ⟨mem_univ _, mem_univ _,
      fun heq ↦ h.2.2 (congr_arg Subtype.val heq)⟩, rfl⟩) fun _ _ ↦ rfl
  have hdiff_sum : |∑ a : Fin N, ∑ b' : Fin N, g (y a) (y b') - Y| ≤ (4 * (q : ℝ) + 1) * N := by
    rw [hY_eq, ← Fintype.sum_prod_type (f := fun ab : Fin N × Fin N ↦ g (y ab.1) (y ab.2)),
      ← sum_sdiff (subset_univ Fset.offDiag), add_sub_cancel_right]
    have hcomp : (univ \ Fset.offDiag : Finset (Fin N × Fin N)) ⊆
        (R ×ˢ univ) ∪ (univ ×ˢ R) ∪ (univ.image fun i : Fin N ↦ (i, i)) := fun ab hab ↦ by
      obtain ⟨_, hnot⟩ := mem_sdiff.1 hab
      by_cases h1 : ab.1 ∈ R
      · exact mem_union_left _ (mem_union_left _ (mem_product.2 ⟨h1, mem_univ _⟩))
      by_cases h2 : ab.2 ∈ R
      · exact mem_union_left _ (mem_union_right _ (mem_product.2 ⟨mem_univ _, h2⟩))
      exact mem_union_right _ (mem_image.2 ⟨ab.1, mem_univ _, Prod.ext rfl (by
        by_contra hne; exact hnot (mem_offDiag.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩,
          mem_filter.2 ⟨mem_univ _, h2⟩, hne⟩))⟩)
    have hc_comp : #(univ \ Fset.offDiag : Finset (Fin N × Fin N)) ≤ (4 * q + 1) * N := by
      have h1 := (card_le_card hcomp).trans ((card_union_le _ _).trans
        (add_le_add (card_union_le _ _) card_image_le))
      simp only [card_product, card_univ, Fintype.card_fin] at h1; nlinarith
    exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun ab _ ↦ by
      dsimp only [g]; split_ifs <;> [exact hK _ _; norm_num])).trans
      (by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc_comp)
  have hμ_bd : |μ| ≤ η := by
    have hguv : ∑ u : V, ∑ v : V, g u v = ∑ u ∈ U.1, ∑ v ∈ U.2, K u v := by
      symm; rw [← univ_inter U.1, ← filter_mem_eq_inter, sum_filter]
      refine sum_congr rfl fun u _ ↦ ?_; by_cases hu : u ∈ U.1
      · simp only [hu, ↓reduceIte]; rw [← univ_inter U.2, ← filter_mem_eq_inter, sum_filter]
        exact sum_congr rfl fun v _ ↦ by dsimp only [g]; split_ifs <;> tauto
      · simp only [hu, ↓reduceIte]; exact (sum_eq_zero fun v _ ↦ by
          dsimp only [g]; split_ifs with h <;> [exact absurd h.1 hu; rfl]).symm
    dsimp only [μ]; rw [abs_div, abs_of_pos (pow_pos hV0 2), div_le_iff₀ (pow_pos hV0 2), hguv]
    exact (abs_sum_sum_le_rectMax K U.1 U.2).trans hKrect
  have hm_prod : |(m : ℝ) * ((m : ℝ) - 1) * μ| ≤ η * (N : ℝ) ^ 2 := by
    have hmN : (m : ℝ) ≤ N :=
      Nat.cast_le.2 ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N))
    have hm1 : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos; · simp [hm0]
      · have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hmpos; nlinarith
    rw [abs_mul, abs_of_nonneg hm1]
    exact (mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) hμ_bd (abs_nonneg _)
      (by positivity)).trans_eq (mul_comm _ _)
  have htri1 := abs_sub_abs_le_abs_sub (∑ a : Fin N, ∑ b' : Fin N, g (y a) (y b')) Y
  have htri2 := abs_sub_abs_le_abs_sub Y ((m : ℝ) * ((m : ℝ) - 1) * μ)
  have hsqrt_N : 4 * (N : ℝ) ^ 2 / Real.sqrt q ≤ (ε / 2) * (N : ℝ) ^ 2 := (show 4 * (N : ℝ) ^ 2 /
    Real.sqrt q = (4 / Real.sqrt q) * (N : ℝ) ^ 2 by ring).trans_le (mul_le_mul_of_nonneg_right
      hq_sqrt (sq_nonneg _))
  have hlin_N : (4 * (q : ℝ) + 1) * N ≤ (ε / 4) * (N : ℝ) ^ 2 := by nlinarith [hN_lin, hN0]
  rw [hsum_eq] at hbd
  linarith [abs_nonneg Y, abs_nonneg (∑ a : Fin N, ∑ b' : Fin N, g (y a) (y b'))]

private lemma sample_rectMax_slice_le.{u} {N q : ℕ} (hN1 : 1 ≤ N)
    {V : Type u} [Fintype V] (hVpos : 0 < Fintype.card V)
    {K : V → V → ℝ} (hK : ∀ x y, |K x y| ≤ 1) {η ε : ℝ} (hε : 0 < ε)
    (hKrect : rectMax K ≤ η * (Fintype.card V : ℝ) ^ 2)
    (hq_sqrt : 4 / Real.sqrt q ≤ ε / 2) (hN_lin : 4 * (q : ℝ) + 1 ≤ (ε / 4) * N)
    (p : (Fin q → Fin N) × (Fin q → Fin N)) :
    ∑ y : Fin N → V,
        (@ite _ ((η + ε) * (N : ℝ) ^ 2 < rectMax (fun i j ↦ K (y i) (y j)) ∧
          ∃ (S₁ S₂ : Finset (Fin q)) (b : Bool),
            let σ : ℝ := if b then 1 else -1
            let Astar := @Finset.filter _ (fun a : Fin N ↦
              0 ≤ σ * ∑ r ∈ S₂, K (y a) (y (p.2 r))) (Classical.decPred _) univ
            let Bstar := @Finset.filter _ (fun b' : Fin N ↦
              0 ≤ σ * ∑ r ∈ S₁, K (y (p.1 r)) (y b')) (Classical.decPred _) univ
            rectMax (fun i j ↦ K (y i) (y j)) - 4 * (N : ℝ) ^ 2 / Real.sqrt q ≤
              |∑ a ∈ Astar, ∑ b' ∈ Bstar, K (y a) (y b')|) (Classical.dec _) (1 : ℝ) 0) ≤
      (2 : ℝ) ^ (2 * q + 1) * (256 / (ε ^ 2 * N)) * (Fintype.card V : ℝ) ^ N := by
  classical
  let R : Finset (Fin N) := univ.image p.1 ∪ univ.image p.2
  let R' := {i : Fin N // i ∈ R}; let F' := {i : Fin N // i ∉ R}
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin N ↦ i ∈ R) (fun _ ↦ V)
  have hcard_prod : (Fintype.card V : ℝ) ^ Fintype.card R' *
      (Fintype.card V : ℝ) ^ Fintype.card F' = (Fintype.card V : ℝ) ^ N := by
    rw [← pow_add]; congr 1
    have hc1 := Fintype.card_subtype_compl (fun i : Fin N ↦ i ∈ R); rw [Fintype.card_fin] at hc1
    rw [hc1]; exact Nat.add_sub_cancel' ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N))
  have hF_le : Fintype.card F' ≤ N := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N)
  refine (sum_ite_le_of_equiv_exists (instBad := Classical.decPred _) e _
    (fun yR (t : Finset (Fin q) × Finset (Fin q) × Bool) yF ↦
      offDiagGood K ε N (sampleThreshPair K p yR t) yF)
    fun y ⟨hgt, S₁, S₂, b, hbd⟩ ↦ ⟨(S₁, S₂, b),
      sample_rectMax_hsub hN1 hVpos hK hKrect hq_sqrt hN_lin p y hgt S₁ S₂ b hbd⟩).trans ?_
  calc ∑ yR : R' → V, ∑ t : Finset (Fin q) × Finset (Fin q) × Bool,
          (#(univ.filter fun yF : F' → V ↦
            offDiagGood K ε N (sampleThreshPair K p yR t) yF) : ℝ)
      ≤ ∑ _yR : R' → V, ∑ _t : Finset (Fin q) × Finset (Fin q) × Bool,
          ((256 / (ε ^ 2 * N)) * (Fintype.card V : ℝ) ^ Fintype.card F') :=
        sum_le_sum fun yR _ ↦ sum_le_sum fun t _ ↦ card_filter_offDiag_gt_le hF_le hVpos hK hε
          hN1 (sampleThreshPair K p yR t).1 (sampleThreshPair K p yR t).2
    _ = (2 : ℝ) ^ (2 * q + 1) * (256 / (ε ^ 2 * N)) * (Fintype.card V : ℝ) ^ N := by
        rw [← hcard_prod]; simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_finset, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]; ring

/-- Lovász First Sampling Lemma (Lovász Lemma 10.5): if a `[-1, 1]`-valued kernel `K : V → V → ℝ`
satisfies `rectMax K ≤ η * |V|²`, then for any `ε, δ > 0`, for all sufficiently large `N`
(independent of `V` and `K`), at most a `δ`-fraction of samples `y : Fin N → V` have
`rectMax (fun i j ↦ K (y i) (y j)) > (η + ε) * N²`. -/
theorem card_filter_sample_rectMax_gt_le.{u} {η ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {V : Type u} [Fintype V], 0 < Fintype.card V →
      ∀ K : V → V → ℝ, (∀ x y, |K x y| ≤ 1) → rectMax K ≤ η * (Fintype.card V : ℝ) ^ 2 →
      (#(@Finset.filter _ (fun y : Fin N → V ↦
          (η + ε) * (N : ℝ) ^ 2 < rectMax (fun i j ↦ K (y i) (y j)))
          (Classical.decPred _) univ) : ℝ) ≤
        δ * (Fintype.card (Fin N → V) : ℝ) := by
  classical
  let q : ℕ := Nat.ceil (64 / ε ^ 2) + 1; have hq : 0 < q := Nat.succ_pos _
  have hq_sqrt : 4 / Real.sqrt q ≤ ε / 2 := by
    have hsq : (8 / ε) ^ 2 ≤ (q : ℝ) := ((show (8 / ε) ^ 2 = 64 / ε ^ 2 by ring).trans_le
      (Nat.le_ceil _)).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hq))]
    exact (show (4 : ℝ) = (ε / 2) * (8 / ε) by field_simp; norm_num).trans_le
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (by positivity))
  refine ⟨max (Nat.ceil ((4 * (q : ℝ) + 1) / (ε / 4)) + 1)
      (Nat.ceil (512 * (2 : ℝ) ^ (2 * q + 1) / (ε ^ 2 * δ)) + 1),
    fun N hN {V} _ hVpos K hK hKrect ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_trans (Nat.le_add_left 1 _) (le_max_left _ _)) hN
  have hN_lin : (4 * (q : ℝ) + 1) ≤ (ε / 4) * N := ((div_le_iff₀ (by positivity : 0 < ε / 4)).1
    ((Nat.le_ceil _).trans (Nat.cast_le.2 ((Nat.le_add_right _ 1).trans
      ((le_max_left _ _).trans hN))))).trans_eq (mul_comm _ _)
  have hN_prob : 512 * (2 : ℝ) ^ (2 * q + 1) / (ε ^ 2 * δ) ≤ N := (Nat.le_ceil _).trans
    (by exact_mod_cast (Nat.le_add_right _ 1).trans ((le_max_right _ _).trans hN))
  let Bad (y : Fin N → V) : Prop := (η + ε) * (N : ℝ) ^ 2 < rectMax (fun i j ↦ K (y i) (y j))
  let GoodPair (y : Fin N → V) (p : (Fin q → Fin N) × (Fin q → Fin N)) : Prop :=
    ∃ (S₁ S₂ : Finset (Fin q)) (b : Bool),
      let σ : ℝ := if b then 1 else -1
      let Astar := univ.filter fun a : Fin N ↦ 0 ≤ σ * ∑ r ∈ S₂, K (y a) (y (p.2 r))
      let Bstar := univ.filter fun b' : Fin N ↦ 0 ≤ σ * ∑ r ∈ S₁, K (y (p.1 r)) (y b')
      rectMax (fun i j ↦ K (y i) (y j)) - 4 * (N : ℝ) ^ 2 / Real.sqrt q ≤
        |∑ a ∈ Astar, ∑ b' ∈ Bstar, K (y a) (y b')|
  have hE_lower : (#(univ.filter Bad) : ℝ) * ((N : ℝ) ^ (2 * q) / 2) ≤
      ∑ y : Fin N → V, ∑ p : (Fin q → Fin N) × (Fin q → Fin N),
        if Bad y ∧ GoodPair y p then (1 : ℝ) else 0 := by
    have hstep1 : (#(univ.filter Bad) : ℝ) * ((N : ℝ) ^ (2 * q) / 2) ≤
        ∑ y ∈ univ.filter Bad, (#(univ.filter fun p ↦ GoodPair y p) : ℝ) :=
      (by simp only [sum_const, nsmul_eq_mul] : (#(univ.filter Bad) : ℝ) *
        ((N : ℝ) ^ (2 * q) / 2) = ∑ _y ∈ univ.filter Bad, ((N : ℝ) ^ (2 * q) / 2)).trans_le
        (sum_le_sum fun y _ ↦ by
          have h104 := exists_threshold_rectMax_approx (N := N) hq
            (M := fun i j ↦ K (y i) (y j)) (fun i j ↦ hK (y i) (y j))
          rw [show (Fintype.card ((Fin q → Fin N) × (Fin q → Fin N)) : ℝ) / 2 =
            (N : ℝ) ^ (2 * q) / 2 by simp only [Fintype.card_prod, Fintype.card_fun,
              Fintype.card_fin, Nat.cast_pow, ← pow_add, two_mul]] at h104
          refine h104.trans (Nat.cast_le.2 (card_le_card fun p hp ↦ ?_))
          obtain ⟨S₁, S₂, σ, hσ, hbd⟩ := ((@mem_filter _ _ (Classical.decPred _) _ _).1 hp).2
          rcases hσ with rfl | rfl
          · exact mem_filter.2 ⟨mem_univ _, S₁, S₂, true, by simpa using hbd⟩
          · exact mem_filter.2 ⟨mem_univ _, S₁, S₂, false, by simpa using hbd⟩)
    refine hstep1.trans_eq (by
      rw [sum_filter]; refine sum_congr rfl fun y _ ↦ ?_; dsimp only [Bad]
      by_cases hy : (η + ε) * (N : ℝ) ^ 2 < rectMax (fun i j ↦ K (y i) (y j))
      · simp only [hy, ↓reduceIte, true_and, card_filter, Nat.cast_sum]
        exact sum_congr rfl fun p _ ↦ by split_ifs <;> norm_num
      · simp only [hy, ↓reduceIte, false_and, sum_const_zero])
  have hBad_le : (#(univ.filter Bad) : ℝ) ≤
      (512 * (2 : ℝ) ^ (2 * q + 1) / (ε ^ 2 * N)) * (Fintype.card V : ℝ) ^ N :=
    le_of_mul_le_mul_right ((hE_lower.trans_eq sum_comm).trans ((sum_le_sum fun p _ ↦ by
      convert sample_rectMax_slice_le hN1 hVpos hK hε hKrect hq_sqrt hN_lin p).trans_eq (by
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← pow_add, two_mul]; ring))) (by positivity)
  have hprob : 512 * (2 : ℝ) ^ (2 * q + 1) / (ε ^ 2 * N) ≤ δ := (div_le_iff₀ (by positivity)).2
    (((div_le_iff₀ (by positivity)).1 hN_prob).trans_eq (by ring))
  simpa [Fintype.card_fun, Fintype.card_fin] using
    hBad_le.trans (mul_le_mul_of_nonneg_right hprob (by positivity))

/-! ### Section 4: Finite Coupling Cut-Norm and Lovász Second Sampling Lemma -/

/-- A finite coupling between `α` and `β` is a nonnegative matrix with uniform row marginals
`|α|⁻¹` and uniform column marginals `|β|⁻¹`. -/
def IsFinCoupling {α β : Type*} [Fintype α] [Fintype β] (π : α → β → ℝ) : Prop :=
  (∀ a b, 0 ≤ π a b) ∧
    (∀ a, ∑ b : β, π a b = (Fintype.card α : ℝ)⁻¹) ∧
    (∀ b, ∑ a : α, π a b = (Fintype.card β : ℝ)⁻¹)

/-- Specification equivalence for `PaperLib.SimpleGraph.IsFinCoupling`. -/
theorem isFinCoupling_iff {α β : Type*} [Fintype α] [Fintype β] (π : α → β → ℝ) :
    IsFinCoupling π ↔ (∀ a b, 0 ≤ π a b) ∧
      (∀ a, ∑ b : β, π a b = (Fintype.card α : ℝ)⁻¹) ∧
      (∀ b, ∑ a : α, π a b = (Fintype.card β : ℝ)⁻¹) := Iff.rfl

/-- A finite coupling `π : α → β → ℝ` witnesses coupling cut-distance at most `ε` between `H`
and `G` when every pair of `[0, 1]`-valued test functions `f, g : α × β → ℝ` has coupled
adjacency discrepancy bounded by `ε`. -/
def HasCouplingCutNormLe {α β : Type*} [Fintype α] [Fintype β]
    (H : SimpleGraph α) (G : SimpleGraph β) (π : α → β → ℝ) (ε : ℝ) : Prop :=
  ∀ (f g : α × β → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
    |∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β, π a b * π a' b' * f (a, b) * g (a', b') *
      (@ite _ (H.Adj a a') (Classical.dec _) (1 : ℝ) 0 -
        @ite _ (G.Adj b b') (Classical.dec _) 1 0)| ≤ ε

/-- Characterization of `PaperLib.SimpleGraph.HasCouplingCutNormLe` for arbitrary decidable
adjacency relations. -/
theorem hasCouplingCutNormLe_iff {α β : Type*} [Fintype α] [Fintype β]
    (H : SimpleGraph α) (G : SimpleGraph β) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (π : α → β → ℝ) (ε : ℝ) :
    HasCouplingCutNormLe H G π ε ↔
      ∀ (f g : α × β → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β, π a b * π a' b' * f (a, b) * g (a', b') *
          ((if H.Adj a a' then (1 : ℝ) else 0) - (if G.Adj b b' then (1 : ℝ) else 0))| ≤ ε := by
  unfold HasCouplingCutNormLe; convert Iff.rfl

private lemma card_filter_not_injective_le {s : ℕ} {V : Type*} [Fintype V]
    [DecidablePred fun y : Fin s → V ↦ ¬Function.Injective y] :
    (#(univ.filter fun y : Fin s → V ↦ ¬Function.Injective y) : ℝ) ≤
      (s : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (s - 1) := by
  classical
  have hsub : univ.filter (fun y : Fin s → V ↦ ¬Function.Injective y) ⊆
      (univ : Finset (Fin s)).offDiag.biUnion
        (fun p ↦ univ.filter fun y : Fin s → V ↦ y p.1 = y p.2) := fun y hy ↦ by
    obtain ⟨i, j, hij, hne⟩ := by simpa [Function.Injective] using (mem_filter.1 hy).2
    exact mem_biUnion.2 ⟨(i, j), mem_offDiag.2 ⟨mem_univ _, mem_univ _, hne⟩,
      mem_filter.2 ⟨mem_univ _, hij⟩⟩
  have hpair : ∀ p ∈ (univ : Finset (Fin s)).offDiag,
      #(univ.filter fun y : Fin s → V ↦ y p.1 = y p.2) ≤ Fintype.card V ^ (s - 1) := fun p hp ↦ by
    rw [show Fintype.card V ^ (s - 1) = Fintype.card ({k : Fin s // k ≠ p.1} → V) by
      rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_subtype_eq p.1], ← card_univ]
    refine card_le_card_of_injOn (fun y k ↦ y k.1) (fun _ _ ↦ mem_univ _) fun y₁ hy₁ y₂ hy₂ hf ↦ ?_
    ext k; by_cases hk : k = p.1
    · subst hk; exact (mem_filter.1 hy₁).2.trans
        ((congrFun hf ⟨p.2, (mem_offDiag.1 hp).2.2.symm⟩).trans (mem_filter.1 hy₂).2.symm)
    · exact congrFun hf ⟨k, hk⟩
  calc (#(univ.filter fun y : Fin s → V ↦ ¬Function.Injective y) : ℝ)
      ≤ ∑ p ∈ (univ : Finset (Fin s)).offDiag,
          (#(univ.filter fun y : Fin s → V ↦ y p.1 = y p.2) : ℝ) :=
        (Nat.cast_le.2 (card_le_card hsub)).trans (mod_cast card_biUnion_le)
    _ ≤ ∑ _p ∈ (univ : Finset (Fin s)).offDiag, (Fintype.card V : ℝ) ^ (s - 1) :=
        sum_le_sum fun p hp ↦ mod_cast hpair p hp
    _ ≤ (s : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (s - 1) := by
        rw [sum_const, nsmul_eq_mul, offDiag_card, card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right
          (mod_cast (Nat.sub_le (s * s) s).trans_eq (sq s).symm) (by positivity)

private lemma card_filter_part_l1_gt_le {s : ℕ} (hs : 0 < s) {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 0 < Fintype.card V) (P : Finpartition (univ : Finset V)) {K₀ : ℕ}
    (hPcard : #P.parts ≤ K₀) {ε : ℝ} (hε : 0 < ε) :
    (#(@Finset.filter _ (fun y : Fin s → V ↦ (ε / 4) <
        ∑ C ∈ P.parts, |(#(univ.filter fun i : Fin s ↦ y i ∈ C) : ℝ) / s -
          (#C : ℝ) / Fintype.card V|) (Classical.decPred _) univ) : ℝ) ≤
      (16 * (K₀ : ℝ) / (ε ^ 2 * s)) * (Fintype.card V : ℝ) ^ s := by
  classical
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hV0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hV
  let qC : (Fin s → V) → Finset V → ℝ := fun y C ↦ (#(univ.filter fun i : Fin s ↦ y i ∈ C) : ℝ) / s
  let pC : Finset V → ℝ := fun C ↦ (#C : ℝ) / Fintype.card V
  have hpart_var : ∀ C ∈ P.parts, ∑ y : Fin s → V, (qC y C - pC C) ^ 2 ≤
      (s : ℝ)⁻¹ * (Fintype.card V : ℝ) ^ (s - 1) * (#C : ℝ) := fun C _ ↦ by
    let gC : V → ℝ := fun v ↦ (if v ∈ C then (1 : ℝ) else 0) - pC C
    have hCsub : ∑ v : V, (if v ∈ C then (1 : ℝ) else 0) = (#C : ℝ) := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    have hg0 : ∑ v : V, gC v = 0 := by
      simp only [gC, sum_sub_distrib, hCsub, sum_const, card_univ, nsmul_eq_mul]; dsimp [pC]
      field_simp; ring
    have hgsq : ∑ v : V, gC v ^ 2 ≤ (#C : ℝ) := by
      simp_rw [show ∀ v : V, gC v ^ 2 = (if v ∈ C then (1 : ℝ) else 0) -
          2 * pC C * (if v ∈ C then (1 : ℝ) else 0) + pC C ^ 2 from
        fun v ↦ by dsimp only [gC]; split_ifs <;> ring,
        sum_add_distrib, sum_sub_distrib, ← mul_sum, hCsub, sum_const, card_univ, nsmul_eq_mul]
      have hid : (#C : ℝ) - 2 * pC C * #C + (Fintype.card V : ℝ) * pC C ^ 2 =
          (#C : ℝ) - (#C : ℝ) ^ 2 / Fintype.card V := by dsimp only [pC]; field_simp; ring
      linarith [show 0 ≤ (#C : ℝ) ^ 2 / Fintype.card V by positivity]
    have hdiff : ∀ y : Fin s → V, qC y C - pC C = (s : ℝ)⁻¹ * ∑ i : Fin s, gC (y i) := fun y ↦ by
      simp only [qC, gC, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; field_simp
    simp_rw [hdiff, mul_pow, ← mul_sum]
    rw [sum_sq_sum_apply_eq_of_sum_eq_zero hg0, Fintype.card_fin]
    exact (show ((s : ℝ)⁻¹) ^ 2 * ((s : ℝ) * (Fintype.card V : ℝ) ^ (s - 1) * ∑ v : V, gC v ^ 2) =
        (s : ℝ)⁻¹ * (Fintype.card V : ℝ) ^ (s - 1) * ∑ v : V, gC v ^ 2 by field_simp).trans_le
      (mul_le_mul_of_nonneg_left hgsq (by positivity))
  have hsum_var : ∑ y : Fin s → V, ∑ C ∈ P.parts, (qC y C - pC C) ^ 2 ≤
      (s : ℝ)⁻¹ * (Fintype.card V : ℝ) ^ s := by
    rw [sum_comm]; refine (sum_le_sum hpart_var).trans_eq ?_
    rw [← mul_sum, show (∑ C ∈ P.parts, (#C : ℝ)) = Fintype.card V from
      mod_cast P.sum_card_parts.trans card_univ, mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
  have hmark := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card (fun y hy ↦
    mem_filter.2 ⟨mem_univ _, pow_le_pow_left₀ (by positivity) (mem_filter.1 hy).2.le 2⟩ :
    univ.filter (fun y : Fin s → V ↦ (ε / 4) < ∑ C ∈ P.parts, |qC y C - pC C|) ⊆
    univ.filter (fun y : Fin s → V ↦ (ε / 4) ^ 2 ≤ (∑ C ∈ P.parts, |qC y C - pC C|) ^ 2))))
    (sq_nonneg (ε / 4))).trans (card_filter_le_of_sum_le (fun _ ↦ sq_nonneg _) ((ε / 4) ^ 2))
  have htot : ∑ y : Fin s → V, (∑ C ∈ P.parts, |qC y C - pC C|) ^ 2 ≤
      (K₀ : ℝ) * ((s : ℝ)⁻¹ * (Fintype.card V : ℝ) ^ s) :=
    (sum_le_sum fun y _ ↦ by
      have h1 := sq_sum_le_card_mul_sum_sq (s := P.parts) (f := fun C ↦ |qC y C - pC C|)
      simp_rw [sq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hPcard)
        (sum_nonneg fun _ _ ↦ sq_nonneg _))).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum_var (Nat.cast_nonneg _))
  exact le_of_mul_le_mul_right ((hmark.trans htot).trans_eq (by field_simp; ring)) (by positivity)

private lemma abs_sum_coupling_row_le {α β : Type*} [Fintype α] [Fintype β]
    (hα : 0 < Fintype.card α) {π : α → β → ℝ} (hπ0 : ∀ a b, 0 ≤ π a b)
    (hπr : ∀ a, ∑ b : β, π a b = (Fintype.card α : ℝ)⁻¹)
    {f g : α × β → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (M : α → α → ℝ) {B : ℝ} (hM : rectMax M ≤ B * (Fintype.card α : ℝ) ^ 2) :
    |∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β,
        π a b * π a' b' * f (a, b) * g (a', b') * M a a'| ≤ B := by
  have hα0 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 hα
  let f₁ : α → ℝ := fun a ↦ (Fintype.card α : ℝ) * ∑ b : β, π a b * f (a, b)
  let g₁ : α → ℝ := fun a' ↦ (Fintype.card α : ℝ) * ∑ b' : β, π a' b' * g (a', b')
  have hbd : ∀ h : α × β → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ 1) → ∀ a,
      0 ≤ (Fintype.card α : ℝ) * ∑ b : β, π a b * h (a, b) ∧
        (Fintype.card α : ℝ) * ∑ b : β, π a b * h (a, b) ≤ 1 := fun h hh a ↦
    ⟨mul_nonneg hα0.le (sum_nonneg fun b _ ↦ mul_nonneg (hπ0 a b) (hh (a, b)).1),
      (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ mul_le_of_le_one_right (hπ0 a b)
        (hh (a, b)).2) hα0.le).trans_eq (by rw [hπr a]; field_simp)⟩
  have hfac : ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β,
        π a b * π a' b' * f (a, b) * g (a', b') * M a a' =
      ((Fintype.card α : ℝ) ^ 2)⁻¹ * ∑ a : α, ∑ a' : α, f₁ a * g₁ a' * M a a' := by
    refine (sum_congr rfl fun _ _ ↦ sum_comm).trans ?_
    simp_rw [show ∀ a a' : α, ∑ b : β, ∑ b' : β, π a b * π a' b' * f (a, b) * g (a', b') * M a a' =
        ((Fintype.card α : ℝ) ^ 2)⁻¹ * (f₁ a * g₁ a' * M a a') from fun a a' ↦ by
      dsimp only [f₁, g₁]; rw [show ((Fintype.card α : ℝ) ^ 2)⁻¹ * (((Fintype.card α : ℝ) *
          ∑ b, π a b * f (a, b)) * ((Fintype.card α : ℝ) * ∑ b', π a' b' * g (a', b')) * M a a') =
        (∑ b, π a b * f (a, b)) * (∑ b', π a' b' * g (a', b')) * M a a' by field_simp,
        sum_mul_sum, sum_mul]
      exact sum_congr rfl fun b _ ↦ by rw [sum_mul]; exact sum_congr rfl fun b' _ ↦ by ring,
      ← mul_sum]
  rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((abs_sum_sum_mul_le_rectMax M (fun a ↦ hbd f hf a)
    (fun a' ↦ hbd g hg a')).trans hM) (by positivity)).trans_eq (by field_simp)

private noncomputable def partEdgeResidual {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V))
    (u v : V) : ℝ :=
  (if G.Adj u v then (1 : ℝ) else 0) - (G.edgeDensity (P.part u) (P.part v) : ℝ)

private lemma exists_coupling_of_rect_and_part {s : ℕ} (hs : 0 < s) {V : Type*} [Fintype V]
    [DecidableEq V] (hV : 0 < Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) (σ : Fin s ↪ V) {ε : ℝ}
    (hrectE : rectMax (fun i j : Fin s ↦ partEdgeResidual G P (σ i) (σ j)) ≤ (ε / 2) * (s : ℝ) ^ 2)
    (hrectV : rectMax (partEdgeResidual G P) ≤ (ε / 4) * (Fintype.card V : ℝ) ^ 2)
    (hpart : ∑ C ∈ P.parts, |(#(univ.filter fun i : Fin s ↦ σ i ∈ C) : ℝ) / s -
      (#C : ℝ) / Fintype.card V| ≤ ε / 4) :
    ∃ π : Fin s → V → ℝ, IsFinCoupling π ∧ HasCouplingCutNormLe (G.comap σ) G π ε := by
  classical
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hV0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hV
  let U : V → V → ℝ := fun u v ↦ (G.edgeDensity (P.part u) (P.part v) : ℝ)
  let Ipart : Finset V → Finset (Fin s) := fun C ↦ univ.filter fun i ↦ σ i ∈ C
  let qC : Finset V → ℝ := fun C ↦ (#(Ipart C) : ℝ) / s
  let pC : Finset V → ℝ := fun C ↦ (#C : ℝ) / Fintype.card V
  let mC : Finset V → ℝ := fun C ↦ min (qC C) (pC C)
  let π₀ : Fin s → V → ℝ := fun i v ↦ if P.part (σ i) = P.part v
    then mC (P.part v) / ((#(Ipart (P.part v)) : ℝ) * (#(P.part v) : ℝ)) else 0
  have hπ₀_nonneg : ∀ i v, 0 ≤ π₀ i v := fun i v ↦ by dsimp only [π₀]; split_ifs <;> positivity
  have hpart_iff : ∀ C ∈ P.parts, ∀ v : V, v ∈ C ↔ P.part v = C := fun C hC v ↦
    ⟨fun hv ↦ P.eq_of_mem_parts (P.part_mem.2 (mem_univ v)) hC (P.mem_part (mem_univ v)) hv,
      fun heq ↦ heq ▸ P.mem_part (mem_univ v)⟩
  have hπ₀_row_eq : ∀ i : Fin s,
      ∑ v : V, π₀ i v = mC (P.part (σ i)) / (#(Ipart (P.part (σ i))) : ℝ) := fun i ↦ by
    let C := P.part (σ i); change ∑ v : V, π₀ i v = mC C / (#(Ipart C) : ℝ)
    have hC : C ∈ P.parts := P.part_mem.2 (mem_univ _)
    have hCpos : (0 : ℝ) < #C := Nat.cast_pos.2 (P.nonempty_of_mem_parts hC).card_pos
    have hIpos : (0 : ℝ) < #(Ipart C) :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, P.mem_part (mem_univ _)⟩⟩)
    rw [show ∑ v : V, π₀ i v = ∑ v : V, if v ∈ C then mC C / ((#(Ipart C) : ℝ) * (#C : ℝ)) else 0
      from sum_congr rfl fun v _ ↦ by
        have heq : P.part (σ i) = P.part v ↔ v ∈ C := by rw [hpart_iff C hC v, eq_comm]
        dsimp only [π₀]; by_cases h₂ : v ∈ C
        · simp only [heq.2 h₂, h₂, ↓reduceIte, (hpart_iff C hC v).1 h₂]
        · simp only [mt heq.1 h₂, h₂, ↓reduceIte],
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]; field_simp
  have hπ₀_row_le : ∀ i : Fin s, ∑ v : V, π₀ i v ≤ (s : ℝ)⁻¹ := fun i ↦ by
    have hIpos : (0 : ℝ) < #(Ipart (P.part (σ i))) :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, P.mem_part (mem_univ _)⟩⟩)
    rw [hπ₀_row_eq i]
    exact (div_le_div_of_nonneg_right (min_le_left _ _) hIpos.le).trans_eq
      (by dsimp [qC]; field_simp)
  have hπ₀_col_le : ∀ v : V, ∑ i : Fin s, π₀ i v ≤ (Fintype.card V : ℝ)⁻¹ := fun v ↦ by
    let D := P.part v; have hD : D ∈ P.parts := P.part_mem.2 (mem_univ _)
    have hDpos : (0 : ℝ) < #D := Nat.cast_pos.2 (P.nonempty_of_mem_parts hD).card_pos
    rw [show ∑ i : Fin s, π₀ i v = (#(Ipart D) : ℝ) * (mC D / ((#(Ipart D) : ℝ) * (#D : ℝ))) by
      rw [show ∑ i : Fin s, π₀ i v = ∑ i : Fin s, if i ∈ Ipart D then mC D / ((#(Ipart D) : ℝ) *
          (#D : ℝ)) else 0 from sum_congr rfl fun i _ ↦ by
          have heq : P.part (σ i) = P.part v ↔ i ∈ Ipart D := by
            rw [mem_filter]; simp only [mem_univ, true_and, hpart_iff D hD (σ i)]; rfl
          dsimp only [π₀]; by_cases h₂ : i ∈ Ipart D
          · simp only [heq.2 h₂, h₂, ↓reduceIte]; rfl
          · simp only [mt heq.1 h₂, h₂, ↓reduceIte],
        ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]]
    rcases Nat.eq_zero_or_pos #(Ipart D) with h0 | hpos; · simp [h0]
    have hIpos : (0 : ℝ) < #(Ipart D) := Nat.cast_pos.2 hpos
    rw [show (#(Ipart D) : ℝ) * (mC D / ((#(Ipart D) : ℝ) * (#D : ℝ))) = mC D / (#D : ℝ) by
      field_simp]
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hDpos.le).trans_eq
      (by dsimp [pC]; field_simp)
  have hgroup : ∀ f : Fin s → ℝ, ∑ C ∈ P.parts, ∑ i ∈ Ipart C, f i = ∑ i : Fin s, f i := fun f ↦ by
    simp_rw [Ipart, sum_filter]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single (P.part (σ i)) (fun C hC hne ↦ by simp only [show σ i ∉ C from fun hm ↦
        hne ((hpart_iff C hC (σ i)).1 hm).symm, ↓reduceIte])
      (fun hnot ↦ absurd (P.part_mem.2 (mem_univ _)) hnot),
      ite_eq_left_iff.mpr fun h ↦ absurd (P.mem_part (mem_univ _)) h]
  have htot_eq : ∑ i : Fin s, ∑ v : V, π₀ i v = ∑ C ∈ P.parts, mC C := by
    rw [← hgroup]; refine sum_congr rfl fun C hC ↦ ?_
    rcases (Ipart C).eq_empty_or_nonempty with h0 | hne
    · rw [h0, sum_empty]
      simp [mC, show qC C = 0 by simp [qC, h0], min_eq_left (by positivity : 0 ≤ pC C)]
    · have hIpos : (0 : ℝ) < #(Ipart C) := Nat.cast_pos.2 hne.card_pos
      rw [show ∑ i ∈ Ipart C, ∑ v : V, π₀ i v = ∑ _i ∈ Ipart C, mC C / (#(Ipart C) : ℝ) from
        sum_congr rfl fun i hi ↦ by rw [hπ₀_row_eq i, (hpart_iff C hC (σ i)).1 (mem_filter.1 hi).2],
        sum_const, nsmul_eq_mul]; field_simp
  let Δ : ℝ := 1 - ∑ C ∈ P.parts, mC C
  have hsum_q : ∑ C ∈ P.parts, qC C = 1 := by
    simp only [qC, div_eq_mul_inv, ← sum_mul, show (∑ C ∈ P.parts, (#(Ipart C) : ℝ)) = s by
      simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] using
        hgroup fun _ ↦ 1]; field_simp
  have hsum_p : ∑ C ∈ P.parts, pC C = 1 := by
    simp only [pC, div_eq_mul_inv, ← sum_mul, show (∑ C ∈ P.parts, (#C : ℝ)) = Fintype.card V from
      mod_cast P.sum_card_parts.trans card_univ]; field_simp
  have hΔ_eq : 2 * Δ = ∑ C ∈ P.parts, |qC C - pC C| := by
    have hpt : ∀ C, qC C + pC C - 2 * mC C = |qC C - pC C| := fun C ↦ by
      dsimp only [mC]; rcases le_total (qC C) (pC C) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    simp_rw [← hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum_q, hsum_p]; dsimp [Δ]; ring
  have hΔ0 : 0 ≤ Δ := by linarith [sum_nonneg fun C (_ : C ∈ P.parts) ↦ abs_nonneg (qC C - pC C)]
  have hΔ_bd : Δ ≤ ε / 8 := by linarith
  let r : Fin s → ℝ := fun i ↦ (s : ℝ)⁻¹ - ∑ v : V, π₀ i v
  let c : V → ℝ := fun v ↦ (Fintype.card V : ℝ)⁻¹ - ∑ i : Fin s, π₀ i v
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ sub_nonneg.2 (hπ₀_row_le i)
  have hc0 : ∀ v, 0 ≤ c v := fun v ↦ sub_nonneg.2 (hπ₀_col_le v)
  have hr_sum : ∑ i : Fin s, r i = Δ := by
    simp only [r, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, htot_eq]
    dsimp [Δ]; field_simp
  have hc_sum : ∑ v : V, c v = Δ := by
    simp only [c, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; rw [sum_comm, htot_eq]
    dsimp [Δ]; field_simp
  let π : Fin s → V → ℝ := fun i v ↦ if Δ = 0 then π₀ i v else π₀ i v + r i * c v / Δ
  have hcoup : IsFinCoupling π := ⟨fun i v ↦ by
      dsimp only [π]; split_ifs; exacts [hπ₀_nonneg i v,
        add_nonneg (hπ₀_nonneg i v) (div_nonneg (mul_nonneg (hr0 i) (hc0 v)) hΔ0)],
    fun i ↦ by
      dsimp only [π]; rw [Fintype.card_fin]; split_ifs with h0
      · have hri0 : r i = 0 := le_antisymm
          (by linarith [single_le_sum (fun j _ ↦ hr0 j) (mem_univ i), hr_sum]) (hr0 i)
        dsimp only [r] at hri0; linarith
      · rw [sum_add_distrib, show ∑ v : V, r i * c v / Δ = r i * (∑ v : V, c v) / Δ by
          simp only [div_eq_mul_inv, mul_assoc, ← mul_sum, ← sum_mul], hc_sum,
          mul_div_cancel_right₀ _ h0]; dsimp [r]; ring,
    fun v ↦ by
      dsimp only [π]; split_ifs with h0
      · have hcv0 : c v = 0 := le_antisymm
          (by linarith [single_le_sum (fun w _ ↦ hc0 w) (mem_univ v), hc_sum]) (hc0 v)
        dsimp only [c] at hcv0; linarith
      · rw [sum_add_distrib, show ∑ i : Fin s, r i * c v / Δ = (∑ i : Fin s, r i) * c v / Δ by
          simp only [div_eq_mul_inv, ← sum_mul], hr_sum, mul_div_cancel_left₀ _ h0]
        dsimp [c]; ring⟩
  refine ⟨π, hcoup, ?_⟩; rw [hasCouplingCutNormLe_iff]; intro f g hf hg
  let πrem : Fin s → V → ℝ := fun i v ↦ π i v - π₀ i v
  have hrem0 : ∀ i v, 0 ≤ πrem i v := fun i v ↦ by
    dsimp only [πrem, π]; split_ifs; · simp
    · rw [add_sub_cancel_left]; exact div_nonneg (mul_nonneg (hr0 i) (hc0 v)) hΔ0
  have hπ_sum : ∑ i : Fin s, ∑ v : V, π i v = 1 := by
    simp_rw [hcoup.2.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hrem_sum : ∑ i : Fin s, ∑ v : V, πrem i v = Δ := by
    simp only [πrem, sum_sub_distrib, hπ_sum, htot_eq]; rfl
  have hπ₀_sum_le : ∑ i : Fin s, ∑ v : V, π₀ i v ≤ 1 := by rw [htot_eq]; linarith
  let S₁ := ∑ i : Fin s, ∑ v : V, ∑ i' : Fin s, ∑ v' : V,
    π i v * π i' v' * f (i, v) * g (i', v') * partEdgeResidual G P (σ i) (σ i')
  let S₂ := ∑ i : Fin s, ∑ v : V, ∑ i' : Fin s, ∑ v' : V,
    π i v * π i' v' * f (i, v) * g (i', v') * partEdgeResidual G P v v'
  let S₃ := ∑ i : Fin s, ∑ v : V, ∑ i' : Fin s, ∑ v' : V,
    π i v * π i' v' * f (i, v) * g (i', v') * (U (σ i) (σ i') - U v v')
  have hT1 : |S₁| ≤ ε / 2 := abs_sum_coupling_row_le (by simpa [Fintype.card_fin] using hs)
    hcoup.1 (fun i ↦ by simpa [Fintype.card_fin] using hcoup.2.1 i) hf hg
    (fun i j ↦ partEdgeResidual G P (σ i) (σ j)) (by simpa [Fintype.card_fin] using hrectE)
  have hT2 : |S₂| ≤ ε / 4 := by
    dsimp only [S₂]; rw [show ∑ i : Fin s, ∑ v : V, ∑ i' : Fin s, ∑ v' : V, π i v * π i' v' *
          f (i, v) * g (i', v') * partEdgeResidual G P v v' = ∑ v : V, ∑ i : Fin s, ∑ v' : V,
          ∑ i' : Fin s, π i v * π i' v' * f (i, v) * g (i', v') * partEdgeResidual G P v v' by
      rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm]
    exact abs_sum_coupling_row_le hV (fun v i ↦ hcoup.1 i v) hcoup.2.2
      (f := fun p : V × Fin s ↦ f (p.2, p.1)) (g := fun p : V × Fin s ↦ g (p.2, p.1))
      (fun p ↦ hf (p.2, p.1)) (fun p ↦ hg (p.2, p.1)) (partEdgeResidual G P) hrectV
  have hT3 : |S₃| ≤ ε / 4 := by
    have hpt : ∀ i i' : Fin s, ∀ v v' : V, |π i v * π i' v' * f (i, v) * g (i', v') *
        (U (σ i) (σ i') - U v v')| ≤ πrem i v * π i' v' + π₀ i v * πrem i' v' := fun i i' v v' ↦ by
      have hU : ∀ a b : V, 0 ≤ U a b ∧ U a b ≤ 1 := fun a b ↦
        ⟨Rat.cast_nonneg.2 (G.edgeDensity_nonneg _ _),
          (Rat.cast_le.2 (G.edgeDensity_le_one _ _)).trans_eq Rat.cast_one⟩
      have hUdiff : |U (σ i) (σ i') - U v v'| ≤ 1 := abs_sub_le_iff.2
        ⟨by linarith [hU (σ i) (σ i'), hU v v'], by linarith [hU (σ i) (σ i'), hU v v']⟩
      have hfg : 0 ≤ f (i, v) * g (i', v') ∧ f (i, v) * g (i', v') ≤ 1 :=
        ⟨mul_nonneg (hf (i, v)).1 (hg (i', v')).1, (mul_le_mul (hf (i, v)).2 (hg (i', v')).2
          (hg (i', v')).1 zero_le_one).trans_eq (mul_one _)⟩
      let w := πrem i v * π i' v' + π₀ i v * πrem i' v'
      have hpos : 0 ≤ w := add_nonneg (mul_nonneg (hrem0 i v) (hcoup.1 i' v'))
        (mul_nonneg (hπ₀_nonneg i v) (hrem0 i' v'))
      by_cases hp : P.part (σ i) = P.part v ∧ P.part (σ i') = P.part v'
      · rw [show U (σ i) (σ i') - U v v' = 0 by simp [U, hp.1, hp.2], mul_zero, abs_zero]
        exact hpos
      · have hzero : π₀ i v * π₀ i' v' = 0 := by
          dsimp only [π₀]; by_cases h1 : P.part (σ i) = P.part v
          · simp [show P.part (σ i') ≠ P.part v' from fun h2 ↦ hp ⟨h1, h2⟩]
          · simp [h1]
        rw [show π i v * π i' v' = π₀ i v * π₀ i' v' + w by dsimp [w, πrem]; ring, hzero, zero_add,
          show w * f (i, v) * g (i', v') * (U (σ i) (σ i') - U v v') =
            (w * (f (i, v) * g (i', v'))) * (U (σ i) (σ i') - U v v') by ring,
          abs_mul, abs_of_nonneg (mul_nonneg hpos hfg.1)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hfg.2 hpos) hUdiff (abs_nonneg _)
          (mul_nonneg hpos zero_le_one)).trans_eq (by ring)
    have hfac2 : ∀ (A B : Fin s → V → ℝ), ∑ i : Fin s, ∑ v : V, ∑ i' : Fin s, ∑ v' : V,
        A i v * B i' v' = (∑ i : Fin s, ∑ v : V, A i v) * (∑ i' : Fin s, ∑ v' : V, B i' v') :=
      fun A B ↦ by simp_rw [← mul_sum, ← sum_mul]
    have hle1 : |S₃| ≤ ∑ i : Fin s, ∑ v : V, ∑ i' : Fin s, ∑ v' : V,
        (πrem i v * π i' v' + π₀ i v * πrem i' v') := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i' _ ↦ (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun v' _ ↦ hpt i i' v v'))))
    have hle2 : |S₃| ≤ (∑ i : Fin s, ∑ v : V, πrem i v) * (∑ i' : Fin s, ∑ v' : V, π i' v') +
        (∑ i : Fin s, ∑ v : V, π₀ i v) * (∑ i' : Fin s, ∑ v' : V, πrem i' v') :=
      hle1.trans_eq (by simp_rw [sum_add_distrib, hfac2])
    rw [hrem_sum, hπ_sum] at hle2
    exact hle2.trans (by linarith [mul_le_mul_of_nonneg_right hπ₀_sum_le hΔ0])
  rw [show ∑ i : Fin s, ∑ v : V, ∑ i' : Fin s, ∑ v' : V, π i v * π i' v' * f (i, v) * g (i', v') *
        ((if (G.comap σ).Adj i i' then (1 : ℝ) else 0) - (if G.Adj v v' then 1 else 0)) =
      S₁ - S₂ + S₃ by
    dsimp only [S₁, S₂, S₃]; simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun i' _ ↦
      sum_congr rfl fun v' _ ↦ ?_; simp only [comap_adj, partEdgeResidual, U]; ring]
  linarith only [hT1, hT2, hT3, abs_add_le (S₁ - S₂) S₃, abs_sub S₁ S₂]

private lemma card_filter_emb_ge_of_bad_le {s : ℕ} {V : Type*} [Fintype V]
    (hV : 0 < Fintype.card V) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ14 : δ' ≤ 1 / 4)
    (hδd4 : 8 / 3 * δ' ≤ δ) (GoodEmb : (Fin s ↪ V) → Prop) [DecidablePred GoodEmb]
    (Bad₁ Bad₂ : (Fin s → V) → Prop) [DecidablePred Bad₁] [DecidablePred Bad₂]
    [DecidablePred fun y : Fin s → V ↦ ¬Function.Injective y]
    (himp : ∀ σ : Fin s ↪ V, ¬GoodEmb σ → Bad₁ σ ∨ Bad₂ σ)
    (h1 : (#(univ.filter Bad₁) : ℝ) ≤ δ' * (Fintype.card V : ℝ) ^ s)
    (h2 : (#(univ.filter Bad₂) : ℝ) ≤ δ' * (Fintype.card V : ℝ) ^ s)
    (hinj : (#(univ.filter fun y : Fin s → V ↦ ¬Function.Injective y) : ℝ) ≤
      δ' * (Fintype.card V : ℝ) ^ s) :
    (#(univ.filter GoodEmb) : ℝ) ≥ (1 - δ) * (Fintype.card (Fin s ↪ V) : ℝ) := by
  classical
  have hV0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hV
  have hbad_emb : (#(univ.filter fun σ : Fin s ↪ V ↦ ¬GoodEmb σ) : ℝ) ≤
      #(univ.filter Bad₁) + #(univ.filter Bad₂) := by
    have hsub : (univ.filter fun σ : Fin s ↪ V ↦ ¬GoodEmb σ).image (DFunLike.coe : (Fin s ↪ V) → _)
        ⊆ univ.filter Bad₁ ∪ univ.filter Bad₂ := fun y hy ↦ by
      obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hy
      exact (himp σ (mem_filter.1 hσ).2).elim (fun h ↦ mem_union_left _ (mem_filter.2
        ⟨mem_univ _, h⟩)) (fun h ↦ mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
    exact_mod_cast ((card_image_of_injective _
      (DFunLike.coe_injective (F := Fin s ↪ V))) ▸ card_le_card hsub).trans (card_union_le _ _)
  have hinj_eq : Fintype.card (Fin s ↪ V) =
      #(univ.filter fun y : Fin s → V ↦ Function.Injective y) := Fintype.card_congr
    (⟨fun σ ↦ ⟨σ, σ.injective⟩, fun y ↦ ⟨y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      (Fin s ↪ V) ≃ {y : Fin s → V // Function.Injective y}) |>.trans (Fintype.card_subtype _)
  have hemb_lower : (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ s ≤ Fintype.card (Fin s ↪ V) := by
    have hpart := card_filter_add_card_filter_not (s := univ)
      (fun y : Fin s → V ↦ Function.Injective y)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hpart
    have hpart' : (Fintype.card V : ℝ) ^ s =
        (#(univ.filter fun y : Fin s → V ↦ Function.Injective y) : ℝ) +
          #(univ.filter fun a : Fin s → V ↦ ¬Function.Injective a) := by exact_mod_cast hpart.symm
    have hlow : (Fintype.card V : ℝ) ^ s ≤ (#(univ.filter fun y : Fin s → V ↦
        Function.Injective y) : ℝ) + δ' * (Fintype.card V : ℝ) ^ s :=
      hpart'.trans_le (add_le_add le_rfl (by convert hinj))
    rw [hinj_eq]; linarith only [hlow, mul_le_mul_of_nonneg_right hδ14 (pow_nonneg hV0.le s)]
  have hbad_final : (#(univ.filter fun σ : Fin s ↪ V ↦ ¬GoodEmb σ) : ℝ) ≤
      δ * (Fintype.card (Fin s ↪ V) : ℝ) :=
    ((by linarith only [hbad_emb, h1, h2] : (#(univ.filter fun σ : Fin s ↪ V ↦ ¬GoodEmb σ) : ℝ) ≤
      2 * δ' * (Fintype.card V : ℝ) ^ s).trans_eq (by ring)).trans
      (mul_le_mul hδd4 hemb_lower (by positivity) hδ)
  have hgood_part : (#(univ.filter GoodEmb) : ℝ) + #(univ.filter fun σ : Fin s ↪ V ↦
      ¬GoodEmb σ) = Fintype.card (Fin s ↪ V) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ) GoodEmb).trans card_univ
  linarith only [hgood_part, hbad_final]

/-- Lovász Second Sampling Lemma via `SimpleGraph.frieze_kannan`: for all `ε, δ > 0`, every
sufficiently large graph `G` has the property that at least a `(1 - δ)`-fraction of `s`-vertex
embeddings `σ : Fin s ↪ V` admit a finite coupling `π : Fin s → V → ℝ` with
`HasCouplingCutNormLe (G.comap σ) G π ε`, for all sufficiently large `s`. -/
theorem exists_coupling_cutNorm_le_of_friezeKannan.{u} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s ≥ s₀, ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V → ∀ G : SimpleGraph V,
        (#(@Finset.filter _ (fun σ : Fin s ↪ V ↦
            ∃ π : Fin s → V → ℝ, IsFinCoupling π ∧ HasCouplingCutNormLe (G.comap σ) G π ε)
            (Classical.decPred _) univ) : ℝ) ≥
          (1 - δ) * (Fintype.card (Fin s ↪ V) : ℝ) := by
  classical
  let δ' : ℝ := min δ 1 / 4; have hδ'pos : 0 < δ' := by positivity
  have hδ'14 : δ' ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hδ'd4 : δ' ≤ δ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  let K₀ : ℕ := 4 ^ ⌈1 / (ε / 4) ^ 2⌉₊
  obtain ⟨s₁, hs₁⟩ := card_filter_sample_rectMax_gt_le.{u} (η := ε / 4) (ε := ε / 4) (δ := δ')
    (by positivity) hδ'pos
  refine ⟨max 1 (max s₁ (Nat.ceil (16 * (K₀ : ℝ) / (ε ^ 2 * δ')) + 1)), le_max_left _ _,
    fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs_s1 : s₁ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs_s2 : Nat.ceil (16 * (K₀ : ℝ) / (ε ^ 2 * δ')) + 1 ≤ s :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  refine ⟨max 1 (Nat.ceil ((s : ℝ) ^ 2 / δ') + 1), fun {V} _ _ hNV G ↦ ?_⟩
  have hVpos : 0 < Fintype.card V := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hNV)
  obtain ⟨P, hPcard, hPdisc⟩ := G.frieze_kannan_cutDiscrepancy (ε := ε / 4) (by positivity)
  have hE1 : ∀ u v, |partEdgeResidual G P u v| ≤ 1 := fun u v ↦ by
    dsimp only [partEdgeResidual]
    have hd0 : (0 : ℝ) ≤ G.edgeDensity (P.part u) (P.part v) :=
      Rat.cast_nonneg.2 (G.edgeDensity_nonneg _ _)
    have hd1 : (G.edgeDensity (P.part u) (P.part v) : ℝ) ≤ 1 :=
      (Rat.cast_le.2 (G.edgeDensity_le_one _ _)).trans_eq Rat.cast_one
    rw [abs_sub_le_iff]; split_ifs <;> constructor <;> linarith
  have hErect : rectMax (partEdgeResidual G P) ≤ (ε / 4) * (Fintype.card V : ℝ) ^ 2 :=
    (rectMax_sub_edgeDensity_part_le_cutDiscrepancy G P).trans hPdisc
  have hrect_le : (#(univ.filter fun y : Fin s → V ↦ (ε / 4 + ε / 4) * (s : ℝ) ^ 2 <
      rectMax (fun i j ↦ partEdgeResidual G P (y i) (y j))) : ℝ) ≤
        δ' * (Fintype.card V : ℝ) ^ s := by
    simpa [Fintype.card_fun, Fintype.card_fin] using
      hs₁ s hs_s1 hVpos (partEdgeResidual G P) hE1 hErect
  have hpart_le : (#(univ.filter fun y : Fin s → V ↦ (ε / 4) < ∑ C ∈ P.parts,
      |(#(univ.filter fun i : Fin s ↦ y i ∈ C) : ℝ) / s - (#C : ℝ) / Fintype.card V|) : ℝ) ≤
        δ' * (Fintype.card V : ℝ) ^ s := by
    have hs_ge : 16 * (K₀ : ℝ) / (ε ^ 2 * δ') ≤ s := (Nat.le_ceil _).trans
      (by exact_mod_cast (Nat.le_add_right _ 1).trans hs_s2)
    have hprob : 16 * (K₀ : ℝ) / (ε ^ 2 * s) ≤ δ' := (div_le_iff₀ (by positivity)).2
      (((div_le_iff₀ (by positivity)).1 hs_ge).trans_eq (by ring))
    exact (card_filter_part_l1_gt_le hs1 hVpos P hPcard hε).trans
      (mul_le_mul_of_nonneg_right hprob (by positivity))
  have hnot_inj : (#(univ.filter fun y : Fin s → V ↦ ¬Function.Injective y) : ℝ) ≤
      δ' * (Fintype.card V : ℝ) ^ s := by
    have hs2 : (s : ℝ) ^ 2 ≤ δ' * (Fintype.card V : ℝ) := ((div_le_iff₀ hδ'pos).1 ((Nat.le_ceil
      ((s : ℝ) ^ 2 / δ')).trans (Nat.cast_le.2 ((Nat.le_add_right _ 1).trans ((le_max_right _
      _).trans hNV))))).trans_eq (mul_comm _ _)
    exact card_filter_not_injective_le.trans ((mul_le_mul_of_nonneg_right hs2
      (by positivity)).trans_eq (by rw [mul_assoc, mul_comm (Fintype.card V : ℝ), ← pow_succ,
      Nat.sub_add_cancel hs1]))
  refine card_filter_emb_ge_of_bad_le hVpos hδ.le hδ'14 (by linarith only [hδ'd4, hδ]) _ _ _
    (fun σ hnot ↦ by_contra fun hboth ↦ hnot (exists_coupling_of_rect_and_part hs1 hVpos G P σ
      (by linarith only [(not_or.mp hboth).1 |> not_lt.mp]) hErect
      (by linarith only [(not_or.mp hboth).2 |> not_lt.mp]))) hrect_le hpart_le hnot_inj

end PaperLib.SimpleGraph
