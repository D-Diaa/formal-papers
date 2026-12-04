/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.SixVertexRational
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Korepin Uniqueness for the Six-Vertex Rational Symmetric Functions

This module develops Korepin's uniqueness characterization for the rational symmetric functions
`Combinatorics.sixVertexF` and the domain-wall partition function `Combinatorics.sixVertexDWPF`
of the stochastic six-vertex model, including the Yang--Baxter exchange relations
(`Combinatorics.sixVertexF_exchange`, `Combinatorics.sixVertexF_exchange_div`), the five Korepin
characterizing properties of `Combinatorics.sixVertexDWPF`, and the uniqueness theorems
`Combinatorics.sixVertexDWPF_unique` and `Combinatorics.sixVertexF_unique`.

All declarations depend only on standard Lean axioms.
-/

public section

open scoped BigOperators Matrix

namespace Combinatorics

open VertexModel

/-! ### 1. Exchange relations -/

section Exchange

/-- Swap entries `k` and `k + 1` of a sequence `z : ℕ → K`. -/
def swapAdjSeq {K : Type*} (k : ℕ) (z : ℕ → K) : ℕ → K :=
  fun i ↦ if i = k then z (k + 1) else if i = k + 1 then z k else z i

/-- Definitional unfolding of `swapAdjSeq`. -/
theorem swapAdjSeq_def {K : Type*} (k : ℕ) (z : ℕ → K) :
    swapAdjSeq k z = fun i ↦ if i = k then z (k + 1) else if i = k + 1 then z k else z i := by
  rfl

/-- Entrywise evaluation of `swapAdjSeq`. -/
@[simp]
theorem swapAdjSeq_apply {K : Type*} (k : ℕ) (z : ℕ → K) (i : ℕ) :
    swapAdjSeq k z i = if i = k then z (k + 1) else if i = k + 1 then z k else z i := by
  rfl

/-- Adjacent sequence swapping is an involution. -/
@[simp]
theorem swapAdjSeq_swapAdjSeq {K : Type*} (k : ℕ) (z : ℕ → K) :
    swapAdjSeq k (swapAdjSeq k z) = z := by
  funext i; simp only [swapAdjSeq_apply]
  by_cases h1 : i = k
  · subst h1; simp
  · by_cases h2 : i = k + 1
    · subst h2; simp
    · simp [h1, h2]

private def twoColWeight {K : Type*} [Semiring K] (w : VertexWeights 2 K) :
    ∀ {M : ℕ}, (Fin M → Fin 2) → (Fin M → Fin 2) → (Fin M → K) → K → K →
      Fin 2 → Fin 2 → Fin 2 → Fin 2 → K
  | 0, _, _, _, _, _, i₀, i₁, j₀, j₁ => if i₀ = j₀ ∧ i₁ = j₁ then 1 else 0
  | _ + 1, a, b, x, z₀, z₁, i₀, i₁, j₀, j₁ =>
    ∑ c : Fin 2, ∑ u₀ : Fin 2, ∑ u₁ : Fin 2,
      w.weight (x 0) z₀ i₀ (a 0) u₀ c * w.weight (x 0) z₁ i₁ c u₁ (b 0) *
        twoColWeight w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ z₁ u₀ u₁ j₀ j₁

private theorem twoColWeight_succ {K : Type*} [Semiring K] (w : VertexWeights 2 K)
    {M : ℕ} (a b : Fin (M + 1) → Fin 2) (x : Fin (M + 1) → K) (z₀ z₁ : K)
    (i₀ i₁ j₀ j₁ : Fin 2) :
    twoColWeight w a b x z₀ z₁ i₀ i₁ j₀ j₁ =
      ∑ c : Fin 2, ∑ u₀ : Fin 2, ∑ u₁ : Fin 2,
        w.weight (x 0) z₀ i₀ (a 0) u₀ c * w.weight (x 0) z₁ i₁ c u₁ (b 0) *
          twoColWeight w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ z₁ u₀ u₁ j₀ j₁ :=
  rfl

private theorem twoColWeight_eq_sum {K : Type*} [CommSemiring K] (w : VertexWeights 2 K) :
    ∀ {M : ℕ} (a b : Fin M → Fin 2) (x : Fin M → K) (z₀ z₁ : K) (i₀ i₁ j₀ j₁ : Fin 2),
      twoColWeight w a b x z₀ z₁ i₀ i₁ j₀ j₁ =
        ∑ c : Fin M → Fin 2,
          colTowerWeight w a c x z₀ i₀ j₀ * colTowerWeight w c b x z₁ i₁ j₁
  | 0, _, _, _, _, _, i₀, i₁, j₀, j₁ => by
    simp only [twoColWeight, colTowerWeight_zero, Fintype.sum_unique]
    by_cases h1 : i₀ = j₀ <;> by_cases h2 : i₁ = j₁ <;> simp [h1, h2]
  | M + 1, a, b, x, z₀, z₁, i₀, i₁, j₀, j₁ => by
    rw [twoColWeight_succ]
    have hsplit : (∑ c : Fin (M + 1) → Fin 2,
          colTowerWeight w a c x z₀ i₀ j₀ * colTowerWeight w c b x z₁ i₁ j₁) =
        ∑ c₀ : Fin 2, ∑ c' : Fin M → Fin 2,
          colTowerWeight w a (Fin.cons c₀ c') x z₀ i₀ j₀ *
            colTowerWeight w (Fin.cons c₀ c') b x z₁ i₁ j₁ := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (M + 1) ↦ Fin 2) _ _
        fun _ ↦ rfl).symm
    rw [hsplit]; refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
    have hcol : ∀ c' : Fin M → Fin 2,
        colTowerWeight w a (Fin.cons c₀ c') x z₀ i₀ j₀ *
          colTowerWeight w (Fin.cons c₀ c') b x z₁ i₁ j₁ =
        ∑ u₀ : Fin 2, ∑ u₁ : Fin 2,
          w.weight (x 0) z₀ i₀ (a 0) u₀ c₀ * w.weight (x 0) z₁ i₁ c₀ u₁ (b 0) *
            (colTowerWeight w (a ∘ Fin.succ) c' (x ∘ Fin.succ) z₀ u₀ j₀ *
              colTowerWeight w c' (b ∘ Fin.succ) (x ∘ Fin.succ) z₁ u₁ j₁) := fun c' ↦ by
      rw [colTowerWeight_succ, colTowerWeight_succ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      have h0 : (Fin.cons c₀ c' : Fin (M + 1) → Fin 2) 0 = c₀ := rfl
      have hs : (Fin.cons c₀ c' : Fin (M + 1) → Fin 2) ∘ Fin.succ = c' := funext fun _ ↦ rfl
      rw [h0, hs]; ring
    simp_rw [hcol]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [twoColWeight_eq_sum w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ z₁ u₀ u₁ j₀ j₁,
      Finset.mul_sum]

private theorem sum_swap2_1 {K α β : Type*} [AddCommMonoid K] [Fintype α] [Fintype β]
    (f : α → α → β → K) :
    (∑ a₀ : α, ∑ a₁ : α, ∑ b : β, f a₀ a₁ b) = ∑ b : β, ∑ a₀ : α, ∑ a₁ : α, f a₀ a₁ b :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem sum_swap2_3 {K α β γ : Type*} [AddCommMonoid K] [Fintype α] [Fintype β]
    [Fintype γ] (f : α → α → β → γ → γ → K) :
    (∑ a₀ : α, ∑ a₁ : α, ∑ b : β, ∑ c₀ : γ, ∑ c₁ : γ, f a₀ a₁ b c₀ c₁) =
      ∑ b : β, ∑ c₀ : γ, ∑ c₁ : γ, ∑ a₀ : α, ∑ a₁ : α, f a₀ a₁ b c₀ c₁ := by
  rw [sum_swap2_1 (fun a₀ a₁ b ↦ ∑ c₀, ∑ c₁, f a₀ a₁ b c₀ c₁)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sum_swap2_1 (fun a₀ a₁ c₀ ↦ ∑ c₁, f a₀ a₁ b c₀ c₁)]
  exact Finset.sum_congr rfl fun c₀ _ ↦ sum_swap2_1 (fun a₀ a₁ c₁ ↦ f a₀ a₁ b c₀ c₁)

private theorem twoColWeight_cross {K : Type*} [Field K] {q : K} {M : ℕ}
    (a b : Fin M → Fin 2) (x : Fin M → K) (z₀ z₁ : K) (i₀ i₁ j₀ j₁ : Fin 2)
    (hz : z₀ - q * z₁ ≠ 0) (hx0 : ∀ r : Fin M, x r - q * z₀ ≠ 0)
    (hx1 : ∀ r : Fin M, x r - q * z₁ ≠ 0) :
    (∑ t₀ : Fin 2, ∑ t₁ : Fin 2,
      twoColWeight (sixVertexWeights q) a b x z₀ z₁ i₀ i₁ t₀ t₁ *
        (sixVertexWeights q).weight z₀ z₁ t₁ t₀ j₀ j₁) =
      ∑ s₀ : Fin 2, ∑ s₁ : Fin 2,
        (sixVertexWeights q).weight z₀ z₁ i₁ i₀ s₁ s₀ *
          twoColWeight (sixVertexWeights q) a b x z₁ z₀ s₁ s₀ j₀ j₁ := by
  induction M generalizing i₀ i₁ with
  | zero => fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;> simp [twoColWeight]
  | succ M ih =>
    let w := sixVertexWeights q
    let tail := fun u₀ u₁ ↦
      twoColWeight w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₁ z₀ u₀ u₁ j₀ j₁
    have hybe := (VertexWeights.satisfiesYBEAt_iff w (x 0) z₀ z₁).mp
      (sixVertexWeights_satisfiesYBEAt (hx0 0) (hx1 0) hz)
    conv_lhs => simp only [twoColWeight_succ, Finset.sum_mul]
    rw [sum_swap2_3]
    have h1 : ∀ c u₀ u₁ : Fin 2, (∑ t₀ : Fin 2, ∑ t₁ : Fin 2,
        w.weight (x 0) z₀ i₀ (a 0) u₀ c * w.weight (x 0) z₁ i₁ c u₁ (b 0) *
          twoColWeight w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ z₁ u₀ u₁ t₀ t₁ *
          w.weight z₀ z₁ t₁ t₀ j₀ j₁) =
        ∑ s₀' : Fin 2, ∑ s₁' : Fin 2, (w.weight (x 0) z₀ i₀ (a 0) u₀ c *
          w.weight (x 0) z₁ i₁ c u₁ (b 0) * w.weight z₀ z₁ u₁ u₀ s₁' s₀') * tail s₁' s₀' :=
      fun c u₀ u₁ ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum]; congr 2
        exact ih (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) u₀ u₁ (fun r ↦ hx0 r.succ)
          (fun r ↦ hx1 r.succ)
    rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u₀ _ ↦
      Finset.sum_congr rfl fun u₁ _ ↦ h1 c u₀ u₁]
    rw [← sum_swap2_3 (fun s₀' s₁' c u₀ u₁ ↦ (w.weight (x 0) z₀ i₀ (a 0) u₀ c *
      w.weight (x 0) z₁ i₁ c u₁ (b 0) * w.weight z₀ z₁ u₁ u₀ s₁' s₀') * tail s₁' s₀')]
    have h2 : ∀ s₀' s₁' : Fin 2, (∑ c : Fin 2, ∑ u₀ : Fin 2, ∑ u₁ : Fin 2,
        (w.weight (x 0) z₀ i₀ (a 0) u₀ c * w.weight (x 0) z₁ i₁ c u₁ (b 0) *
          w.weight z₀ z₁ u₁ u₀ s₁' s₀') * tail s₁' s₀') =
        ∑ s₀ : Fin 2, ∑ s₁ : Fin 2, ∑ c : Fin 2, w.weight z₀ z₁ i₁ i₀ s₁ s₀ *
          (w.weight (x 0) z₁ s₁ (a 0) s₁' c * w.weight (x 0) z₀ s₀ c s₀' (b 0) *
            tail s₁' s₀') :=
      fun s₀' s₁' ↦ by
        have hpull : (∑ c : Fin 2, ∑ u₀ : Fin 2, ∑ u₁ : Fin 2,
            (w.weight (x 0) z₀ i₀ (a 0) u₀ c * w.weight (x 0) z₁ i₁ c u₁ (b 0) *
              w.weight z₀ z₁ u₁ u₀ s₁' s₀') * tail s₁' s₀') =
            (∑ c : Fin 2, ∑ u₀ : Fin 2, ∑ u₁ : Fin 2,
              w.weight (x 0) z₀ i₀ (a 0) u₀ c * w.weight (x 0) z₁ i₁ c u₁ (b 0) *
                w.weight z₀ z₁ u₁ u₀ s₁' s₀') * tail s₁' s₀' := by
          rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u₀ _ ↦
            (Finset.sum_mul _ _ _).symm]
          rw [Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm]
          exact (Finset.sum_mul _ _ _).symm
        rw [hpull, hybe (a 0) i₀ i₁ (b 0) s₀' s₁', Finset.sum_mul]
        rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_mul _ _ _]
        rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_mul _ _ _]
        rw [← sum_swap2_1 (fun s₀ s₁ c ↦
          w.weight z₀ z₁ i₁ i₀ s₁ s₀ * w.weight (x 0) z₁ s₁ (a 0) s₁' c *
            w.weight (x 0) z₀ s₀ c s₀' (b 0) * tail s₁' s₀')]
        exact Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦
          Finset.sum_congr rfl fun c _ ↦ by ring
    rw [Finset.sum_congr rfl fun s₀' _ ↦ Finset.sum_congr rfl fun s₁' _ ↦ h2 s₀' s₁']
    rw [sum_swap2_3]
    refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [twoColWeight_succ, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁' _ ↦ ?_
    rw [Finset.mul_sum]

private def setPair {L : ℕ} (v : Fin L → Fin 2) (k₀ k₁ : Fin L) (a b : Fin 2) : Fin L → Fin 2 :=
  Function.update (Function.update v k₀ a) k₁ b

private theorem setPair_self {L : ℕ} (v : Fin L → Fin 2) (k₀ k₁ : Fin L) :
    setPair v k₀ k₁ (v k₀) (v k₁) = v := by simp [setPair]

private theorem setPair_of_ne {L : ℕ} (v : Fin L → Fin 2) {k₀ k₁ m : Fin L}
    (hm0 : m ≠ k₀) (hm1 : m ≠ k₁) (a b : Fin 2) : setPair v k₀ k₁ a b m = v m := by
  simp [setPair, hm0, hm1]

private theorem multiRowFinOp_twoCol {K : Type*} [CommSemiring K] (w : VertexWeights 2 K)
    {N L' : ℕ} (a : Fin N → Fin 2) (x : Fin N → K) (z : Fin (L' + 2) → K)
    (bot top : Fin (L' + 2) → Fin 2) :
    w.multiRowFinOp (L' + 2) 0 a x z bot top =
      ∑ d : Fin N → Fin 2, twoColWeight w a d x (z 0) (z 1) (bot 0) (bot 1) (top 0) (top 1) *
        w.multiRowFinOp L' 0 d x (z ∘ Fin.succ ∘ Fin.succ)
          (bot ∘ Fin.succ ∘ Fin.succ) (top ∘ Fin.succ ∘ Fin.succ) := by
  have h1 : ∀ c : Fin N → Fin 2, colTowerWeight w a c x (z 0) (bot 0) (top 0) *
      w.multiRowFinOp (L' + 1) 0 c x (z ∘ Fin.succ) (bot ∘ Fin.succ) (top ∘ Fin.succ) =
      ∑ d : Fin N → Fin 2, (colTowerWeight w a c x (z 0) (bot 0) (top 0) *
        colTowerWeight w c d x (z 1) (bot 1) (top 1)) *
        w.multiRowFinOp L' 0 d x (z ∘ Fin.succ ∘ Fin.succ)
          (bot ∘ Fin.succ ∘ Fin.succ) (top ∘ Fin.succ ∘ Fin.succ) := fun c ↦ by
    rw [multiRowFinOp_col_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [← mul_assoc]; rfl
  rw [multiRowFinOp_col_succ]; simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [twoColWeight_eq_sum, Finset.sum_mul]

private theorem multiRowFinOp_cross {K : Type*} [Field K] {q : K} {N L k : ℕ} (hk : k + 1 < L)
    (a : Fin N → Fin 2) (x : Fin N → K) (z : Fin L → K) (bot top' : Fin L → Fin 2)
    (hz : z ⟨k, by omega⟩ - q * z ⟨k + 1, hk⟩ ≠ 0)
    (hx0 : ∀ r : Fin N, x r - q * z ⟨k, by omega⟩ ≠ 0)
    (hx1 : ∀ r : Fin N, x r - q * z ⟨k + 1, hk⟩ ≠ 0) :
    (∑ c₀ : Fin 2, ∑ c₁ : Fin 2,
      (sixVertexWeights q).multiRowFinOp L 0 a x z bot
          (setPair top' ⟨k, by omega⟩ ⟨k + 1, hk⟩ c₀ c₁) *
        (sixVertexWeights q).weight (z ⟨k, by omega⟩) (z ⟨k + 1, hk⟩) c₁ c₀
          (top' ⟨k, by omega⟩) (top' ⟨k + 1, hk⟩)) =
      ∑ b₀ : Fin 2, ∑ b₁ : Fin 2,
        (sixVertexWeights q).weight (z ⟨k, by omega⟩) (z ⟨k + 1, hk⟩)
            (bot ⟨k + 1, hk⟩) (bot ⟨k, by omega⟩) b₁ b₀ *
          (sixVertexWeights q).multiRowFinOp L 0 a x
            (z ∘ Equiv.swap (⟨k, by omega⟩ : Fin L) ⟨k + 1, hk⟩)
            (setPair bot ⟨k, by omega⟩ ⟨k + 1, hk⟩ b₁ b₀) top' := by
  induction k generalizing L a with
  | zero =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
    let w := sixVertexWeights q
    have h0 : (⟨0, by omega⟩ : Fin (L' + 2)) = 0 := rfl
    have h1 : (⟨0 + 1, hk⟩ : Fin (L' + 2)) = 1 := rfl
    change _ = _; rw [h0] at hz hx0 ⊢; rw [h1] at hz hx1 ⊢
    have hm1 : ∀ m : Fin L', m.succ.succ ≠ (1 : Fin (L' + 2)) := fun m h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    have htail : ∀ (v : Fin (L' + 2) → Fin 2) (u₀ u₁ : Fin 2),
        setPair v 0 1 u₀ u₁ ∘ Fin.succ ∘ Fin.succ = v ∘ Fin.succ ∘ Fin.succ := fun v u₀ u₁ ↦
      funext fun m ↦ setPair_of_ne v (Fin.succ_ne_zero _) (hm1 m) u₀ u₁
    have hz_tail : (z ∘ Equiv.swap (0 : Fin (L' + 2)) 1) ∘ Fin.succ ∘ Fin.succ =
        z ∘ Fin.succ ∘ Fin.succ := funext fun m ↦ by
      simp [Function.comp, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (hm1 m)]
    let rest := fun d ↦ w.multiRowFinOp L' 0 d x (z ∘ Fin.succ ∘ Fin.succ)
      (bot ∘ Fin.succ ∘ Fin.succ) (top' ∘ Fin.succ ∘ Fin.succ)
    have hL : ∀ c₀ c₁, w.multiRowFinOp (L' + 2) 0 a x z bot (setPair top' 0 1 c₀ c₁) *
        w.weight (z 0) (z 1) c₁ c₀ (top' 0) (top' 1) = ∑ d : Fin N → Fin 2,
          (twoColWeight w a d x (z 0) (z 1) (bot 0) (bot 1) c₀ c₁ *
            w.weight (z 0) (z 1) c₁ c₀ (top' 0) (top' 1)) * rest d := fun c₀ c₁ ↦ by
      rw [multiRowFinOp_twoCol, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show setPair top' 0 1 c₀ c₁ 0 = c₀ by simp [setPair],
        show setPair top' 0 1 c₀ c₁ 1 = c₁ by simp [setPair], htail]; ring
    have hR : ∀ b₀ b₁, w.weight (z 0) (z 1) (bot 1) (bot 0) b₁ b₀ *
        w.multiRowFinOp (L' + 2) 0 a x (z ∘ Equiv.swap 0 1) (setPair bot 0 1 b₁ b₀) top' =
        ∑ d : Fin N → Fin 2, (w.weight (z 0) (z 1) (bot 1) (bot 0) b₁ b₀ *
          twoColWeight w a d x (z 1) (z 0) b₁ b₀ (top' 0) (top' 1)) * rest d := fun b₀ b₁ ↦ by
      rw [multiRowFinOp_twoCol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show setPair bot 0 1 b₁ b₀ 0 = b₁ by simp [setPair],
        show setPair bot 0 1 b₁ b₀ 1 = b₀ by simp [setPair],
        show (z ∘ Equiv.swap (0 : Fin (L' + 2)) 1) 0 = z 1 by simp,
        show (z ∘ Equiv.swap (0 : Fin (L' + 2)) 1) 1 = z 0 by simp,
        htail, hz_tail]; ring
    conv_lhs => rw [Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ hL c₀ c₁]
    conv_rhs => rw [Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ hR b₀ b₁]
    rw [sum_swap2_1 (fun c₀ c₁ d ↦
        twoColWeight w a d x (z 0) (z 1) (bot 0) (bot 1) c₀ c₁ *
          w.weight (z 0) (z 1) c₁ c₀ (top' 0) (top' 1) * rest d),
      sum_swap2_1 (fun b₀ b₁ d ↦
        w.weight (z 0) (z 1) (bot 1) (bot 0) b₁ b₀ *
          twoColWeight w a d x (z 1) (z 0) b₁ b₀ (top' 0) (top' 1) * rest d)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simpa only [Finset.sum_mul] using congrArg (· * rest d)
      (twoColWeight_cross a d x (z 0) (z 1) (bot 0) (bot 1) (top' 0) (top' 1) hz hx0 hx1)
  | succ k ih =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hk' : k + 1 < L' := by omega
    let k₀ : Fin (L' + 1) := ⟨k + 1, by omega⟩
    let k₁ : Fin (L' + 1) := ⟨k + 2, hk⟩
    let k₀' : Fin L' := ⟨k, by omega⟩
    let k₁' : Fin L' := ⟨k + 1, hk'⟩
    have hne' : k₀' ≠ k₁' := Fin.ne_of_lt (by simp [k₀', k₁'])
    have hk₀_succ : k₀ = k₀'.succ := Fin.ext rfl
    have hk₁_succ : k₁ = k₁'.succ := Fin.ext rfl
    have h0ne0 : (0 : Fin (L' + 1)) ≠ k₀ := fun h ↦ by simp [k₀, Fin.ext_iff] at h
    have h0ne1 : (0 : Fin (L' + 1)) ≠ k₁ := fun h ↦ by simp [k₁, Fin.ext_iff] at h
    have hsp : ∀ (v : Fin (L' + 1) → Fin 2) (c d : Fin 2),
        setPair v k₀ k₁ c d ∘ Fin.succ = setPair (v ∘ Fin.succ) k₀' k₁' c d := fun v c d ↦ by
      funext m; simp only [Function.comp_apply]
      by_cases hm0 : m = k₀'
      · subst hm0; simp [setPair, hk₀_succ, hk₁_succ, hne', Fin.succ_inj]
      · by_cases hm1 : m = k₁'
        · subst hm1; simp [setPair, hk₁_succ]
        · rw [setPair_of_ne _ (fun h ↦ hm0 (Fin.succ_injective _ (hk₀_succ ▸ h)))
            (fun h ↦ hm1 (Fin.succ_injective _ (hk₁_succ ▸ h))), setPair_of_ne _ hm0 hm1]; rfl
    have hzs : (z ∘ Equiv.swap k₀ k₁) ∘ Fin.succ = (z ∘ Fin.succ) ∘ Equiv.swap k₀' k₁' := by
      funext m; simp only [Function.comp_apply]
      by_cases hm0 : m = k₀'
      · subst hm0; simp [hk₀_succ, hk₁_succ]
      · by_cases hm1 : m = k₁'
        · subst hm1; simp [hk₀_succ, hk₁_succ]
        · simp [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hm0 (Fin.succ_injective _ (hk₀_succ ▸ h)))
            (fun h ↦ hm1 (Fin.succ_injective _ (hk₁_succ ▸ h))),
            Equiv.swap_apply_of_ne_of_ne hm0 hm1]
    have hz0 : (z ∘ Equiv.swap k₀ k₁) 0 = z 0 := by
      simp [Function.comp, Equiv.swap_apply_of_ne_of_ne h0ne0 h0ne1]
    have hL : ∀ c₀ c₁, (sixVertexWeights q).multiRowFinOp (L' + 1) 0 a x z bot
          (setPair top' k₀ k₁ c₀ c₁) *
        (sixVertexWeights q).weight (z k₀) (z k₁) c₁ c₀ (top' k₀) (top' k₁) =
        ∑ c : Fin N → Fin 2, colTowerWeight (sixVertexWeights q) a c x (z 0) (bot 0) (top' 0) *
          ((sixVertexWeights q).multiRowFinOp L' 0 c x (z ∘ Fin.succ) (bot ∘ Fin.succ)
              (setPair (top' ∘ Fin.succ) k₀' k₁' c₀ c₁) *
            (sixVertexWeights q).weight ((z ∘ Fin.succ) k₀') ((z ∘ Fin.succ) k₁') c₁ c₀
              ((top' ∘ Fin.succ) k₀') ((top' ∘ Fin.succ) k₁')) := fun c₀ c₁ ↦ by
      rw [multiRowFinOp_col_succ, setPair_of_ne _ h0ne0 h0ne1, hsp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by dsimp [k₀, k₁, k₀', k₁']; ring
    have hR : ∀ b₀ b₁, (sixVertexWeights q).weight (z k₀) (z k₁) (bot k₁) (bot k₀) b₁ b₀ *
        (sixVertexWeights q).multiRowFinOp (L' + 1) 0 a x (z ∘ Equiv.swap k₀ k₁)
          (setPair bot k₀ k₁ b₁ b₀) top' =
        ∑ c : Fin N → Fin 2, colTowerWeight (sixVertexWeights q) a c x (z 0) (bot 0) (top' 0) *
          ((sixVertexWeights q).weight ((z ∘ Fin.succ) k₀') ((z ∘ Fin.succ) k₁')
              ((bot ∘ Fin.succ) k₁') ((bot ∘ Fin.succ) k₀') b₁ b₀ *
            (sixVertexWeights q).multiRowFinOp L' 0 c x ((z ∘ Fin.succ) ∘ Equiv.swap k₀' k₁')
              (setPair (bot ∘ Fin.succ) k₀' k₁' b₁ b₀) (top' ∘ Fin.succ)) := fun b₀ b₁ ↦ by
      rw [multiRowFinOp_col_succ, setPair_of_ne _ h0ne0 h0ne1, hz0, hsp, hzs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by dsimp [k₀, k₁, k₀', k₁']; ring
    conv_lhs => rw [Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ hL c₀ c₁]
    conv_rhs => rw [Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ hR b₀ b₁]
    rw [sum_swap2_1 (fun c₀ c₁ c ↦
        colTowerWeight (sixVertexWeights q) a c x (z 0) (bot 0) (top' 0) *
          ((sixVertexWeights q).multiRowFinOp L' 0 c x (z ∘ Fin.succ) (bot ∘ Fin.succ)
              (setPair (top' ∘ Fin.succ) k₀' k₁' c₀ c₁) *
            (sixVertexWeights q).weight ((z ∘ Fin.succ) k₀') ((z ∘ Fin.succ) k₁') c₁ c₀
              ((top' ∘ Fin.succ) k₀') ((top' ∘ Fin.succ) k₁'))),
      sum_swap2_1 (fun b₀ b₁ c ↦
        colTowerWeight (sixVertexWeights q) a c x (z 0) (bot 0) (top' 0) *
          ((sixVertexWeights q).weight ((z ∘ Fin.succ) k₀') ((z ∘ Fin.succ) k₁')
              ((bot ∘ Fin.succ) k₁') ((bot ∘ Fin.succ) k₀') b₁ b₀ *
            (sixVertexWeights q).multiRowFinOp L' 0 c x ((z ∘ Fin.succ) ∘ Equiv.swap k₀' k₁')
              (setPair (bot ∘ Fin.succ) k₀' k₁' b₁ b₀) (top' ∘ Fin.succ)))]
    exact Finset.sum_congr rfl fun c _ ↦ by
      simpa only [Finset.mul_sum] using
        congrArg (colTowerWeight (sixVertexWeights q) a c x (z 0) (bot 0) (top' 0) * ·)
          (ih hk' c (z ∘ Fin.succ) (bot ∘ Fin.succ) (top' ∘ Fin.succ) hz hx0 hx1)

/-- Yang--Baxter exchange relation (`prop:6-exch` / `eq:6-exchange`) for `sixVertexF`. -/
theorem sixVertexF_exchange {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    (k : ℕ) {S : BoundedString 1} (hSk : S k = 0) (hSk1 : S (k + 1) = 1)
    (hzk : z k - q * z (k + 1) ≠ 0)
    (hxk : ∀ i : Fin N, x i - q * z k ≠ 0)
    (hxk1 : ∀ i : Fin N, x i - q * z (k + 1) ≠ 0) :
    (sixVertexWeights q).weight (z k) (z (k + 1)) 1 0 1 0 * sixVertexF q x z S =
      sixVertexF q x (swapAdjSeq k z) (BoundedString.swapAdj k S) -
        (sixVertexWeights q).weight (z k) (z (k + 1)) 0 1 1 0 *
          sixVertexF q x z (BoundedString.swapAdj k S) := by
  let S' := BoundedString.swapAdj k S
  let L := max S.supportBound (k + 2)
  have hk : k + 1 < L := lt_of_lt_of_le (Nat.lt_succ_self (k + 1)) (le_max_right _ _)
  let k₀ : Fin L := ⟨k, by omega⟩
  let k₁ : Fin L := ⟨k + 1, hk⟩
  have hne : k₀ ≠ k₁ := Fin.ne_of_lt (by simp [k₀, k₁])
  have hSL : S.supportBound ≤ L := le_max_left _ _
  have hS'L : S'.supportBound ≤ L := BoundedString.supportBound_swapAdj_le k S
  have hS'_k0 : S'.toFin L k₀ = 1 := Fin.ext (by simp [S', k₀, hSk1])
  have hS'_k1 : S'.toFin L k₁ = 0 := Fin.ext (by simp [S', k₁, hSk])
  have h_set_01 : setPair (S'.toFin L) k₀ k₁ 0 1 = S.toFin L := funext fun m ↦ by
    by_cases hm0 : m = k₀
    · subst hm0; simp [setPair, Function.update_of_ne hne, k₀, hSk, Fin.ext_iff]
    · by_cases hm1 : m = k₁
      · subst hm1; simp [setPair, k₁, hSk1, Fin.ext_iff]
      · rw [setPair_of_ne _ hm0 hm1]
        exact Fin.ext (by simp [S', show (m : ℕ) ≠ k from fun h ↦ hm0 (Fin.ext h),
          show (m : ℕ) ≠ k + 1 from fun h ↦ hm1 (Fin.ext h)])
  have h_set_10 : setPair (S'.toFin L) k₀ k₁ 1 0 = S'.toFin L := by
    rw [← hS'_k0, ← hS'_k1, setPair_self]
  have h0k0 : ((0 : BoundedString 1).toFin L) k₀ = 0 := Fin.ext (by simp)
  have h0k1 : ((0 : BoundedString 1).toFin L) k₁ = 0 := Fin.ext (by simp)
  have h_set_00 : setPair ((0 : BoundedString 1).toFin L) k₀ k₁ 0 0 =
      (0 : BoundedString 1).toFin L := by
    simpa [h0k0, h0k1] using setPair_self ((0 : BoundedString 1).toFin L) k₀ k₁
  have hz_swap : (fun j : Fin L ↦ z j) ∘ Equiv.swap k₀ k₁ =
      fun j : Fin L ↦ swapAdjSeq k z j := funext fun j ↦ by
    by_cases h1 : j = k₀
    · subst h1; simp [k₀, k₁]
    · by_cases h2 : j = k₁
      · subst h2; simp [k₀, k₁]
      · simp [Function.comp, Equiv.swap_apply_of_ne_of_ne h1 h2,
          show (j : ℕ) ≠ k from fun h ↦ h1 (Fin.ext h),
          show (j : ℕ) ≠ k + 1 from fun h ↦ h2 (Fin.ext h)]
  have hcross := multiRowFinOp_cross (q := q) hk (fun _ ↦ 1) x (fun j : Fin L ↦ z j)
    ((0 : BoundedString 1).toFin L) (S'.toFin L) hzk hxk hxk1
  have hL_eval : (∑ c₀ : Fin 2, ∑ c₁ : Fin 2,
        (sixVertexWeights q).multiRowFinOp L 0 (fun _ ↦ 1) x (fun j : Fin L ↦ z j)
            ((0 : BoundedString 1).toFin L) (setPair (S'.toFin L) k₀ k₁ c₀ c₁) *
          (sixVertexWeights q).weight (z k₀) (z k₁) c₁ c₀ (S'.toFin L k₀) (S'.toFin L k₁)) =
        (sixVertexWeights q).weight (z k) (z (k + 1)) 1 0 1 0 * sixVertexF q x z S +
          (sixVertexWeights q).weight (z k) (z (k + 1)) 0 1 1 0 * sixVertexF q x z S' := by
    rw [hS'_k0, hS'_k1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hc00 : (sixVertexWeights q).weight (z k₀) (z k₁) 0 0 1 0 = 0 :=
      sixVertexWeights_eq_zero_of_ne q _ _ (by decide)
    have hc11 : (sixVertexWeights q).weight (z k₀) (z k₁) 1 1 1 0 = 0 :=
      sixVertexWeights_eq_zero_of_ne q _ _ (by decide)
    simp only [hc00, hc11, mul_zero, zero_add, add_zero, h_set_01, h_set_10]
    rw [sixVertexF_eq_finite q x z hSL, sixVertexF_eq_finite q x z hS'L]; dsimp only [k₀, k₁]; ring
  have hR_eval : (∑ b₀ : Fin 2, ∑ b₁ : Fin 2,
        (sixVertexWeights q).weight (z k₀) (z k₁)
            (((0 : BoundedString 1).toFin L) k₁) (((0 : BoundedString 1).toFin L) k₀) b₁ b₀ *
          (sixVertexWeights q).multiRowFinOp L 0 (fun _ ↦ 1) x
            ((fun j : Fin L ↦ z j) ∘ Equiv.swap k₀ k₁)
            (setPair ((0 : BoundedString 1).toFin L) k₀ k₁ b₁ b₀) (S'.toFin L)) =
        sixVertexF q x (swapAdjSeq k z) S' := by
    rw [h0k0, h0k1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hb01 : (sixVertexWeights q).weight (z k₀) (z k₁) 0 0 1 0 = 0 :=
      sixVertexWeights_eq_zero_of_ne q _ _ (by decide)
    have hb10 : (sixVertexWeights q).weight (z k₀) (z k₁) 0 0 0 1 = 0 :=
      sixVertexWeights_eq_zero_of_ne q _ _ (by decide)
    have hb11 : (sixVertexWeights q).weight (z k₀) (z k₁) 0 0 1 1 = 0 :=
      sixVertexWeights_eq_zero_of_ne q _ _ (by decide)
    simp only [hb01, hb10, hb11, sixVertexWeights_0000, zero_mul, add_zero, one_mul, h_set_00,
      hz_swap]
    exact (sixVertexF_eq_finite q x (swapAdjSeq k z) hS'L).symm
  change _ = _ at hcross; rw [hL_eval, hR_eval] at hcross; exact eq_sub_of_add_eq hcross

/-- Divided form (`eq:6-exchange2`) of the Yang--Baxter exchange relation for `sixVertexF`. -/
theorem sixVertexF_exchange_div {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K)
    (z : ℕ → K) (k : ℕ) {S : BoundedString 1} (hSk : S k = 0) (hSk1 : S (k + 1) = 1)
    (hq : q ≠ 0) (hzz : z k - z (k + 1) ≠ 0) (hzk : z k - q * z (k + 1) ≠ 0)
    (hxk : ∀ i : Fin N, x i - q * z k ≠ 0)
    (hxk1 : ∀ i : Fin N, x i - q * z (k + 1) ≠ 0) :
    sixVertexF q x z S =
      ((z k - q * z (k + 1)) / (q * (z k - z (k + 1)))) *
          sixVertexF q x (swapAdjSeq k z) (BoundedString.swapAdj k S) -
        (((1 - q) * z (k + 1)) / (q * (z k - z (k + 1)))) *
          sixVertexF q x z (BoundedString.swapAdj k S) := by
  have hex := sixVertexF_exchange q x z k hSk hSk1 hzk hxk hxk1
  rw [sixVertexWeights_1010, sixVertexWeights_0110] at hex
  apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero hq hzz) hzk)
  rw [hex]; field_simp [hq, hzz, hzk]

end Exchange

/-! ### 2. Domain-wall partition function and Korepin properties -/

section DomainWall

/-- Domain-wall partition function `F_{(1^N)}(x; z)` of the stochastic six-vertex model. -/
noncomputable def sixVertexDWPF {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K)
    (z : ℕ → K) : K :=
  sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1))

/-- Definitional unfolding of `sixVertexDWPF`. -/
theorem sixVertexDWPF_def {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K) :
    sixVertexDWPF q x z = sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1)) := by rfl

/-- Polynomial-normalized domain-wall partition function
`∏_{i, j} (x_i - q z_j) * F_{(1^N)}(x; z)`. -/
noncomputable def sixVertexDWPFNorm {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K)
    (z : ℕ → K) : K :=
  (∏ i : Fin N, ∏ j : Fin N, (x i - q * z j)) * sixVertexDWPF q x z

/-- Definitional unfolding of `sixVertexDWPFNorm`. -/
theorem sixVertexDWPFNorm_def {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K) :
    sixVertexDWPFNorm q x z =
      (∏ i : Fin N, ∏ j : Fin N, (x i - q * z j)) * sixVertexDWPF q x z := by rfl

/-- Zero-row evaluation of `sixVertexDWPF`. -/
@[simp]
theorem sixVertexDWPF_zero {K : Type*} [Field K] (q : K) (x : Fin 0 → K) (z : ℕ → K) :
    sixVertexDWPF q x z = 1 := by
  rw [sixVertexDWPF_def, sixVertexF_zero]
  simp [show BoundedString.constPrefix 1 0 1 (le_refl 1) = 0 from by ext i; simp]

private theorem sixVertexDWPF_eq_finite {K : Type*} [Field K] {N : ℕ} (q : K)
    (x : Fin N → K) (z : ℕ → K) :
    sixVertexDWPF q x z =
      (sixVertexWeights q).multiRowFinOp N 0 (fun _ ↦ 1) x (fun j : Fin N ↦ z j)
        (fun _ ↦ 0) (fun _ ↦ 1) := by
  rw [sixVertexDWPF_def, sixVertexF_eq_finite q x z
    (BoundedString.supportBound_constPrefix_le 1 N 1 (le_refl 1)),
    show (0 : BoundedString 1).toFin N = fun _ ↦ (0 : Fin 2) from funext fun _ ↦ Fin.ext (by simp),
    show (BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin N = fun _ ↦ (1 : Fin 2) from
      funext fun j ↦ Fin.ext (by simp [j.isLt])]

/-- Korepin property (1): `sixVertexDWPF` is symmetric in `x : Fin N → K`. -/
theorem sixVertexDWPF_perm {K : Type*} [Field K] {N : ℕ} (q : K) (x : Fin N → K)
    (z : ℕ → K) (hx : ∀ i j : Fin N, i ≠ j → x i - q * x j ≠ 0)
    (hxz : ∀ i j : Fin N, x i - q * z j ≠ 0) (π : Equiv.Perm (Fin N)) :
    sixVertexDWPF q (x ∘ π) z = sixVertexDWPF q x z := by
  cases N with
  | zero => simp
  | succ N =>
    let z' : ℕ → K := fun k ↦ z (min k N)
    have hz_eq : (fun j : Fin (N + 1) ↦ z j) = fun j : Fin (N + 1) ↦ z' j := funext fun j ↦ by
      simp [z', Nat.min_eq_left (Nat.lt_succ_iff.mp j.isLt)]
    have hx' : ∀ (i : Fin (N + 1)) (k : ℕ), x i - q * z' k ≠ 0 :=
      fun i k ↦ hxz i ⟨min k N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    rw [sixVertexDWPF_eq_finite, hz_eq, ← sixVertexDWPF_eq_finite, sixVertexDWPF_def,
      sixVertexF_perm q x z' hx hx' π, ← sixVertexDWPF_def, sixVertexDWPF_eq_finite, ← hz_eq,
      ← sixVertexDWPF_eq_finite]

private noncomputable def sixVertexWeightPoly {K : Type*} [CommRing K] (q a : K)
    (i j k l : Fin 2) : Polynomial K :=
  if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then Polynomial.C a - Polynomial.C q * Polynomial.X
  else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then Polynomial.C q * (Polynomial.C a - Polynomial.X)
  else if i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 then Polynomial.C ((1 - q) * a)
  else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then Polynomial.C (1 - q) * Polynomial.X
  else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then Polynomial.C a - Polynomial.X
  else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then Polynomial.C a - Polynomial.C q * Polynomial.X
  else 0

private theorem sixVertexWeightPoly_natDegree_le {K : Type*} [Field K] (q a : K)
    (i j k l : Fin 2) : (sixVertexWeightPoly q a i j k l).natDegree ≤ 1 := by
  have hlin : ∀ u v : K, (Polynomial.C u - Polynomial.C v * Polynomial.X).natDegree ≤ 1 :=
    fun u v ↦ (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X])))
  dsimp only [sixVertexWeightPoly]; split_ifs
  · exact hlin a q
  · exact Polynomial.natDegree_mul_le.trans (by
      simpa using (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) Polynomial.natDegree_X_le))
  · exact (Polynomial.natDegree_C ((1 - q) * a)).trans_le (Nat.zero_le 1)
  · exact Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X])
  · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  · exact hlin a q
  · simp

private theorem sixVertexWeightPoly_eval {K : Type*} [Field K] (q a t : K)
    (ht : a - q * t ≠ 0) (i j k l : Fin 2) :
    (sixVertexWeightPoly q a i j k l).eval t =
      (a - q * t) * (sixVertexWeights q).weight a t i j k l := by
  have ht' : a - t * q ≠ 0 := by simpa [mul_comm] using ht
  dsimp only [sixVertexWeightPoly]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_true, and_false,
      ↓reduceIte, Polynomial.eval_zero, sixVertexWeights_0000, sixVertexWeights_1010,
      sixVertexWeights_1001, sixVertexWeights_0110, sixVertexWeights_0101,
      sixVertexWeights_1111, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_one] <;>
    first | (rw [sixVertexWeights_eq_zero_of_ne q a t (by decide)]; ring) | field_simp [ht, ht']

private theorem colTowerWeight_isPoly {K : Type*} [Field K] {M : ℕ} (q : K)
    (a b : Fin M → Fin 2) (x : Fin M → K) (i k : Fin 2) :
    ∃ P : Polynomial K, P.natDegree ≤ M ∧ ∀ t : K, (∀ r : Fin M, x r - q * t ≠ 0) →
      P.eval t = (∏ r : Fin M, (x r -
        q * t)) * colTowerWeight (sixVertexWeights q) a b x t i k := by
  induction M generalizing i with
  | zero => refine ⟨if i = k then (1 : Polynomial K) else 0, by split_ifs <;> simp,
      fun t _ ↦ by split_ifs with h <;> simp [h]⟩
  | succ M ih =>
    choose Q hQ_deg hQ_ev using fun u : Fin 2 ↦ ih (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) u
    refine ⟨∑ u : Fin 2, sixVertexWeightPoly q (x 0) i (a 0) u (b 0) * Q u,
      le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun u _ ↦
        le_trans Polynomial.natDegree_mul_le (by
          have := sixVertexWeightPoly_natDegree_le q (x 0) i (a 0) u (b 0)
          have := hQ_deg u; omega)),
      fun t ht ↦ ?_⟩
    rw [← Polynomial.coe_evalRingHom, map_sum, Fin.prod_univ_succ, colTowerWeight_succ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      sixVertexWeightPoly_eval q (x 0) t (ht 0), hQ_ev u t (fun r ↦ ht r.succ)]
    simp only [Function.comp_apply]; ring

/-- Korepin property (2): `sixVertexDWPFNorm` is a polynomial in `z 0` of degree at most `N`. -/
theorem sixVertexDWPFNorm_isPoly_z0 {K : Type*} [Field K] {N : ℕ} (q : K)
    (x : Fin N → K) (z : ℕ → K) :
    ∃ P : Polynomial K, P.natDegree ≤ N ∧ ∀ t : K, (∀ i : Fin N, x i - q * t ≠ 0) →
      P.eval t = sixVertexDWPFNorm q x (Function.update z 0 t) := by
  cases N with
  | zero => exact ⟨1, by simp, fun t _ ↦ by simp [sixVertexDWPFNorm_def]⟩
  | succ M =>
    choose Q hQ_deg hQ_ev using fun c : Fin (M + 1) → Fin 2 ↦
      colTowerWeight_isPoly q (fun _ ↦ 1) c x 0 1
    let tailCoeff : (Fin (M + 1) → Fin 2) → K := fun c ↦
      (∏ i : Fin (M + 1), ∏ j : Fin M, (x i - q * z (j + 1))) *
        (sixVertexWeights q).multiRowFinOp M 0 c x (fun j : Fin M ↦ z (j + 1))
          (fun _ ↦ 0) (fun _ ↦ 1)
    refine ⟨∑ c : Fin (M + 1) → Fin 2, Polynomial.C (tailCoeff c) * Q c,
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun c _ ↦
        Polynomial.natDegree_mul_le.trans (by simpa using hQ_deg c)), fun t ht ↦ ?_⟩
    let z' := Function.update z 0 t
    have hprod : (∏ i : Fin (M + 1), ∏ j : Fin (M + 1), (x i - q * z' j)) =
        (∏ i : Fin (M + 1), (x i - q * t)) *
          (∏ i : Fin (M + 1), ∏ j : Fin M, (x i - q * z (j + 1))) := by
      have hsplit : ∀ i : Fin (M + 1), (∏ j : Fin (M + 1), (x i - q * z' j)) =
          (x i - q * t) * (∏ j : Fin M, (x i - q * z (j + 1))) :=
        fun i ↦ by rw [Fin.prod_univ_succ]; simp [z']
      simp_rw [hsplit, Finset.prod_mul_distrib]
    change Polynomial.eval t (∑ c, Polynomial.C (tailCoeff c) * Q c) =
      (∏ i : Fin (M + 1), ∏ j : Fin (M + 1), (x i - q * z' j)) * sixVertexDWPF q x z'
    rw [sixVertexDWPF_eq_finite, multiRowFinOp_col_succ, show z' ((0 : Fin (M + 1)) : ℕ) = t by
        simp [z'], show (fun j : Fin (M + 1) ↦ z' j) ∘ Fin.succ = fun j : Fin M ↦ z (j + 1) from
        funext fun j ↦ by simp [z'], show (fun _ : Fin (M + 1) ↦ (0 : Fin 2)) ∘ Fin.succ =
        fun _ ↦ 0 from rfl, show (fun _ : Fin (M + 1) ↦ (1 : Fin 2)) ∘ Fin.succ = fun _ ↦ 1
        from rfl, hprod, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hQ_ev c t ht]
    dsimp only [tailCoeff]; ring

private theorem colTowerWeight_zero_spec {K : Type*} [Field K] {M : ℕ} (q : K)
    (a c : Fin M → Fin 2) (x : Fin M → K) :
    colTowerWeight (sixVertexWeights q) a c x 0 0 1 = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [colTowerWeight_succ, Fin.sum_univ_two, ih (a ∘ Fin.succ) (c ∘ Fin.succ) (x ∘ Fin.succ)]
    have h1 : (sixVertexWeights q).weight (x 0) 0 0 (a 0) 1 (c 0) = 0 := by
      generalize a 0 = u; generalize c 0 = v; fin_cases u <;> fin_cases v <;>
        first
        | exact sixVertexWeights_eq_zero_of_ne q _ _ (by decide)
        | simp [sixVertexWeights_0110]
    rw [h1, mul_zero, zero_mul, add_zero]

private theorem multiRowFinOp_eq_zero_of_zero_col {K : Type*} [Field K] {N L : ℕ} (q : K)
    (a : Fin N → Fin 2) (x : Fin N → K) (z : Fin L → K) (bot top : Fin L → Fin 2)
    (j : Fin L) (hz : z j = 0) (hb : bot j = 0) (ht : top j = 1) :
    (sixVertexWeights q).multiRowFinOp L 0 a x z bot top = 0 := by
  induction L generalizing a with
  | zero => exact Fin.elim0 j
  | succ L ih =>
    rw [multiRowFinOp_col_succ]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    cases j using Fin.cases with
    | zero => rw [hz, hb, ht, colTowerWeight_zero_spec, zero_mul]
    | succ j' => rw [ih c (z ∘ Fin.succ) (bot ∘ Fin.succ) (top ∘ Fin.succ) j' hz hb ht, mul_zero]

/-- `sixVertexDWPF` vanishes whenever any parameter `z j` (`j : Fin N`) is zero. -/
theorem sixVertexDWPF_eq_zero_of_exists_zero {K : Type*} [Field K] {N : ℕ} (q : K)
    (x : Fin N → K) (z : ℕ → K) (hz : ∃ j : Fin N, z j = 0) : sixVertexDWPF q x z = 0 := by
  obtain ⟨j, hj⟩ := hz; rw [sixVertexDWPF_eq_finite]
  exact multiRowFinOp_eq_zero_of_zero_col q _ x (fun m : Fin N ↦ z m) _ _ j hj rfl rfl

/-- Korepin property (3): `sixVertexDWPF` vanishes at `z 0 = 0` for `N ≥ 1`. -/
theorem sixVertexDWPF_eval_zero {K : Type*} [Field K] {N : ℕ} (q : K)
    (x : Fin (N + 1) → K) (z : ℕ → K) : sixVertexDWPF q x (Function.update z 0 0) = 0 :=
  sixVertexDWPF_eq_zero_of_exists_zero q x _ ⟨0, by simp⟩

private theorem colTowerWeight_one_frozen {K : Type*} [Field K] {M : ℕ} (q : K)
    (c : Fin M → Fin 2) (x : Fin M → K) (z₀ : K) :
    colTowerWeight (sixVertexWeights q) (fun _ ↦ 1) c x z₀ 1 1 =
      if c = fun _ ↦ 1 then 1 else 0 := by
  induction M with
  | zero => simp [show c = fun _ ↦ (1 : Fin 2) from funext fun r ↦ Fin.elim0 r]
  | succ M ih =>
    rw [colTowerWeight_succ, Fin.sum_univ_two]
    have hfr := (VertexWeights.hasFrozenAt_iff (sixVertexWeights q) 1 (x 0) z₀).mp
      sixVertexWeights_hasFrozenAt_one
    rw [hfr.2.1 0 (c 0) (Or.inl (by decide)), zero_mul, zero_add]
    by_cases hc0 : c 0 = 1
    · rw [hc0, sixVertexWeights_1111, one_mul, show (fun _ : Fin (M + 1) ↦ (1 : Fin 2)) ∘ Fin.succ =
        fun _ ↦ 1 from rfl, ih (c ∘ Fin.succ) (x ∘ Fin.succ)]
      split_ifs with h1 h2 h2 <;> try rfl
      · exact absurd (funext (Fin.cases hc0 (fun r ↦ congrFun h1 r))) h2
      · exact absurd (funext fun r : Fin M ↦ congrFun h2 r.succ) h1
    · have hc0_eq : c 0 = 0 := Fin.ext (by have := (c 0).isLt; omega)
      rw [hc0_eq, hfr.2.1 1 0 (Or.inr (by decide)), zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd (by simp [h] : c 0 = 1) hc0)]

/-- Recursion relation at an arbitrary primary parameter `x k`. -/
theorem sixVertexDWPF_rec_at {K : Type*} [Field K] {N : ℕ} (q : K)
    (x : Fin (N + 1) → K) (z : ℕ → K) (k : Fin (N + 1))
    (hx : ∀ i j : Fin (N + 1), i ≠ j → x i - q * x j ≠ 0)
    (hxk : ∀ i : Fin (N + 1), x i - q * x k ≠ 0)
    (hxz : ∀ (i : Fin (N + 1)) (j : Fin N), x i - q * z (j + 1) ≠ 0) :
    sixVertexDWPF q x (Function.update z 0 (x k)) =
      sixVertexDWPF q (x ∘ k.succAbove) (fun m ↦ z (m + 1)) := by
  let π : Equiv.Perm (Fin (N + 1)) := Equiv.ofBijective (Fin.cons k k.succAbove)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      cases a using Fin.cases <;> cases b using Fin.cases
      · rfl
      · exact absurd hab.symm (Fin.succAbove_ne k _)
      · exact absurd hab (Fin.succAbove_ne k _)
      · exact congrArg Fin.succ (Fin.succAbove_right_injective hab), rfl⟩)
  let z' := Function.update z 0 (x k)
  have hxz' : ∀ i j : Fin (N + 1), x i - q * z' j ≠ 0 := fun i j ↦ Fin.cases
    (by simpa [z'] using hxk i)
    (fun j' ↦ by simpa [z', Function.update_of_ne (Nat.succ_ne_zero _)] using hxz i j') j
  rw [← sixVertexDWPF_perm q x z' hx hxz' π]
  let x' := x ∘ π
  have hx'0 : x' 0 = x k := rfl
  have hx's : x' ∘ Fin.succ = x ∘ k.succAbove := by funext r; rfl
  rw [sixVertexDWPF_eq_finite, VertexWeights.multiRowFinOp_succ, Matrix.mul_apply, hx's]
  have hrow_tail : ∀ (M : ℕ) (w' : Fin M → K),
      (sixVertexWeights q).rowWeight M 0 0 (x k) w' (fun _ ↦ 0) (fun _ ↦ 0) = 1 := fun M w' ↦ by
    induction M with
    | zero => simp
    | succ M ihm =>
      rw [VertexWeights.rowWeight_succ, Fin.sum_univ_two, sixVertexWeights_0000, one_mul,
        sixVertexWeights_eq_zero_of_ne q _ _ (by decide), zero_mul, add_zero]
      exact ihm (w' ∘ Fin.succ)
  have hrow0 : ∀ u : Fin (N + 1) → Fin 2,
      (sixVertexWeights q).rowOp (N + 1) 1 0 (x' 0) (fun j : Fin (N + 1) ↦ z' j)
          (fun _ ↦ 0) u = if u = Fin.cons 1 (fun _ ↦ 0) then 1 else 0 := fun u ↦ by
    rw [VertexWeights.rowOp_apply, VertexWeights.rowWeight_succ, Fin.sum_univ_two]
    change (sixVertexWeights q).weight (x' 0) ((fun j : Fin (N + 1) ↦ z' j) 0) 0 1 (u 0) 0 * _ +
      (sixVertexWeights q).weight (x' 0) ((fun j : Fin (N + 1) ↦ z' j) 0) 0 1 (u 0) 1 * _ = _
    rw [hx'0, show (fun j : Fin (N + 1) ↦ z' j) 0 = x k by simp [z']]
    by_cases hu0 : u 0 = 1
    · have hw10 : (sixVertexWeights q).weight (x k) (x k) 0 1 (u 0) 0 = 1 := by
        rw [hu0, sixVertexWeights_0110, show (1 - q) * x k =
          x k - q * x k by ring, div_self (hxk k)]
      rw [show (sixVertexWeights q).weight (x k) (x k) 0 1 (u 0) 1 = 0 by
          rw [hu0]; exact sixVertexWeights_eq_zero_of_ne q _ _ (by decide),
        zero_mul, add_zero, hw10, one_mul]
      by_cases hus : u ∘ Fin.succ = fun _ ↦ (0 : Fin 2)
      · rw [hus, show (fun _ : Fin (N + 1) ↦ (0 : Fin 2)) ∘ Fin.succ = fun _ ↦ (0 : Fin 2) from rfl,
          hrow_tail N _, ite_eq_left_iff.mpr (fun h ↦ (h (funext (Fin.cases hu0 (fun r ↦
            congrFun hus r)))).elim)]
      · have hne : (∑ r : Fin N, ((fun _ : Fin N ↦ (0 : Fin 2)) r : ℕ)) + ((0 : Fin 2) : ℕ) ≠
            (∑ r : Fin N, ((u ∘ Fin.succ) r : ℕ)) + ((0 : Fin 2) : ℕ) := fun heq ↦ hus <| funext
          fun r ↦ by
            simp only [Fin.val_zero, Finset.sum_const_zero, add_zero] at heq
            exact Fin.ext (Finset.sum_eq_zero_iff.mp heq.symm r (Finset.mem_univ r))
        rw [show (fun _ : Fin (N + 1) ↦ (0 : Fin 2)) ∘ Fin.succ = fun _ ↦ (0 : Fin 2) from rfl,
          VertexWeights.rowWeight_eq_zero_of_ne (sixVertexWeights_isConserving q) _ _ _ _ _ _ _ hne,
          ite_eq_right_iff.mpr (fun h ↦ (hus (by funext r; simp [h])).elim)]
    · have hu0' : u 0 = 0 := Fin.ext (by have := (u 0).isLt; omega)
      rw [hu0', sixVertexWeights_eq_zero_of_ne q _ _ (by decide), zero_mul, zero_add,
        sixVertexWeights_0101, sub_self, zero_div, zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ (hu0 (by simp [h])).elim)]
  rw [Finset.sum_congr rfl fun u _ ↦ by rw [hrow0 u, ite_mul, one_mul, zero_mul],
    Finset.sum_ite_eq' Finset.univ (Fin.cons (1 : Fin 2) (fun _ ↦ 0))
      (fun u ↦ (sixVertexWeights q).multiRowFinOp (N + 1) 0 ((fun _ ↦ 1) ∘ Fin.succ)
        (x ∘ k.succAbove) (fun j ↦ z' j) u (fun _ ↦ 1))]
  simp only [Finset.mem_univ, ↓reduceIte, multiRowFinOp_col_succ,
    show (Fin.cons (1 : Fin 2) (fun _ ↦ 0) : Fin (N + 1) → Fin 2) 0 = 1 from rfl,
    show (Fin.cons (1 : Fin 2) (fun _ ↦ 0) : Fin (N + 1) → Fin 2) ∘ Fin.succ = fun _ ↦ 0 from rfl,
    show (fun _ : Fin (N + 1) ↦ (1 : Fin 2)) ∘ Fin.succ = fun _ ↦ 1 from rfl]
  rw [Finset.sum_congr rfl fun c _ ↦ by rw [colTowerWeight_one_frozen, ite_mul, one_mul, zero_mul],
    Finset.sum_ite_eq' Finset.univ (fun _ : Fin N ↦ (1 : Fin 2))
      (fun c ↦ (sixVertexWeights q).multiRowFinOp N 0 c (x ∘ k.succAbove)
        ((fun j : Fin (N + 1) ↦ z' j) ∘ Fin.succ) (fun _ ↦ 0) (fun _ ↦ 1))]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [show (fun j : Fin (N + 1) ↦ z' j) ∘ Fin.succ = fun j : Fin N ↦ z (j + 1) from
    funext fun j ↦ by simp [z']]
  exact (sixVertexDWPF_eq_finite q (x ∘ k.succAbove) (fun m ↦ z (m + 1))).symm

/-- Korepin property (4): recursion `F_{(1^{N+1})}(x; z)|_{z_0 = x_N} = F_{(1^N)}(x'; ẑ_0)`. -/
theorem sixVertexDWPF_rec {K : Type*} [Field K] {N : ℕ} (q : K)
    (x : Fin (N + 1) → K) (z : ℕ → K)
    (hx : ∀ i j : Fin (N + 1), i ≠ j → x i - q * x j ≠ 0)
    (hxlast : ∀ i : Fin (N + 1), x i - q * x (Fin.last N) ≠ 0)
    (hxz : ∀ (i : Fin (N + 1)) (j : Fin N), x i - q * z (j + 1) ≠ 0) :
    sixVertexDWPF q x (Function.update z 0 (x (Fin.last N))) =
      sixVertexDWPF q (x ∘ Fin.castSucc) (fun k ↦ z (k + 1)) := by
  simpa [Fin.succAbove_last] using sixVertexDWPF_rec_at q x z (Fin.last N) hx hxlast hxz

/-- Korepin property (5): explicit evaluation of `sixVertexDWPF` for `N = 1`. -/
theorem sixVertexDWPF_one {K : Type*} [Field K] (q : K) (x : Fin 1 → K) (z : ℕ → K) :
    sixVertexDWPF q x z = (1 - q) * z 0 / (x 0 - q * z 0) :=
  sixVertexF_constOne_one q x z

end DomainWall

/-! ### 3. Korepin uniqueness theorems -/

section Uniqueness

private theorem dwpf_unique_of_admissible {K : Type*} [Field K] (q : K)
    (Z : ∀ {N : ℕ}, (Fin N → K) → (ℕ → K) → K)
    (Adm : ∀ {N : ℕ}, (Fin N → K) → (ℕ → K) → Prop)
    (hadm_tail : ∀ {N : ℕ} {x : Fin (N + 1) → K} {z : ℕ → K} (k : Fin (N + 1)),
      Adm x z → Adm (x ∘ k.succAbove) (fun m ↦ z (m + 1)))
    (hadm_hx0 : ∀ {N : ℕ} {x : Fin N → K} {z : ℕ → K}, Adm x z → ∀ i : Fin N, x i ≠ 0)
    (hadm_hx_inj : ∀ {N : ℕ} {x : Fin N → K} {z : ℕ → K}, Adm x z → Function.Injective x)
    (hadm_hxqx : ∀ {N : ℕ} {x : Fin N → K} {z : ℕ → K}, Adm x z → ∀ i j : Fin N, x i - q * x j ≠ 0)
    (hadm_hxz : ∀ {N : ℕ} {x : Fin N → K} {z : ℕ → K}, Adm x z →
      ∀ (i j : Fin N), x i - q * z j ≠ 0)
    (hpoly : ∀ {N : ℕ} (x : Fin (N + 2) → K) (z : ℕ → K), Adm x z →
      ∃ P : Polynomial K, P.natDegree ≤ N + 2 ∧
        P.eval (z 0) = (∏ i : Fin (N + 2), ∏ j : Fin (N + 2), (x i - q * z j)) * Z x z ∧
        P.eval 0 = 0 ∧ ∀ k : Fin (N + 2), P.eval (x k) =
          (∏ i : Fin (N + 2), ∏ j : Fin (N + 2), (x i - q * Function.update z 0 (x k) j)) *
            Z (x ∘ k.succAbove) (fun m ↦ z (m + 1)))
    (hone : ∀ (x : Fin 1 → K) (z : ℕ → K), Adm x z → Z x z = (1 - q) * z 0 / (x 0 - q * z 0)) :
    ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K), Adm x z → Z x z = sixVertexDWPF q x z := by
  intro N; classical
  induction N with
  | zero => intro x z hadm; rw [hone x z hadm, sixVertexDWPF_one]
  | succ N ih =>
    intro x z hadm
    obtain ⟨PZ, hPZ_deg, hPZ_z0, hPZ_zero, hPZ_xk⟩ := hpoly x z hadm
    obtain ⟨PF, hPF_deg, hPF_eval⟩ := sixVertexDWPFNorm_isPoly_z0 q x z
    let Δ : Polynomial K := PZ - PF
    let pts : Finset K := insert 0 (Finset.image x Finset.univ)
    have h0_not_mem : (0 : K) ∉ Finset.image x Finset.univ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hadm_hx0 hadm
    have hcard : pts.card = N + 3 := by
      rw [Finset.card_insert_of_notMem h0_not_mem,
        Finset.card_image_of_injective _ (hadm_hx_inj hadm),
        Finset.card_univ, Fintype.card_fin]
    have heval : ∀ r ∈ pts, Δ.eval r = 0 := fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr_img
      · rw [Polynomial.eval_sub, hPZ_zero, hPF_eval 0 (fun i ↦ by simpa using hadm_hx0 hadm i),
          sixVertexDWPFNorm_def, sixVertexDWPF_eval_zero, mul_zero, sub_self]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr_img
        have hPFk : PF.eval (x k) = (∏ i : Fin (N + 2), ∏ j : Fin (N + 2),
              (x i - q * Function.update z 0 (x k) j)) *
            sixVertexDWPF q (x ∘ k.succAbove) (fun m ↦ z (m + 1)) := by
          rw [hPF_eval (x k) (fun i ↦ hadm_hxqx hadm i k), sixVertexDWPFNorm_def,
            sixVertexDWPF_rec_at q x z k (fun i j _ ↦ hadm_hxqx hadm i j)
              (fun i ↦ hadm_hxqx hadm i k) (fun i j ↦ hadm_hxz hadm i j.succ)]
        simp [Δ, hPZ_xk k, hPFk, ih (x ∘ k.succAbove) (fun m ↦ z (m + 1)) (hadm_tail k hadm)]
    have hΔ0 : Δ = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Δ pts heval
      (lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le hPZ_deg hPF_deg)) (by omega))
    have hz0_eq := congrArg (Polynomial.eval (z 0)) (sub_eq_zero.mp hΔ0)
    rw [hPZ_z0, hPF_eval (z 0) (fun i ↦ hadm_hxz hadm i 0), Function.update_eq_self 0 z,
      sixVertexDWPFNorm_def] at hz0_eq
    exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr
      fun j _ ↦ hadm_hxz hadm i j) hz0_eq

private noncomputable def swapLastPerm (N : ℕ) (k : Fin (N + 1)) : Equiv.Perm (Fin (N + 1)) :=
  Equiv.ofBijective (Fin.snoc k.succAbove k)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · rfl
      · rw [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (Fin.succAbove_ne k _)
      · rw [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact absurd hab (Fin.succAbove_ne k _)
      · simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (Fin.succAbove_right_injective hab), rfl⟩)

/-- Korepin uniqueness theorem for the domain-wall partition function (`thm:unique-6`, step 1). -/
theorem sixVertexDWPF_unique {K : Type*} [Field K] (q : K)
    (Z : ∀ {N : ℕ}, (Fin N → K) → (ℕ → K) → K)
    (hperm : ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K) (π : Equiv.Perm (Fin (N + 1))),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, x i - q * x j ≠ 0) →
      (∀ i (j : Fin (N + 1)), x i - q * z j ≠ 0) → Z (x ∘ π) z = Z x z)
    (hpoly : ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, x i - q * x j ≠ 0) →
      (∀ i j : Fin (N + 1), j ≠ 0 → x i - q * z j ≠ 0) →
      ∃ P : Polynomial K, P.natDegree ≤ N + 1 ∧ ∀ t : K, (∀ i, x i - q * t ≠ 0) →
        P.eval t = (∏ i : Fin (N + 1), ∏ j : Fin (N + 1),
          (x i - q * Function.update z 0 t j)) * Z x (Function.update z 0 t))
    (hzero : ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, x i - q * x j ≠ 0) →
      (∀ i j : Fin (N + 1), j ≠ 0 → x i - q * z j ≠ 0) → Z x (Function.update z 0 0) = 0)
    (hrec : ∀ {N : ℕ} (x : Fin (N + 2) → K) (z : ℕ → K),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, x i - q * x j ≠ 0) →
      (∀ i (j : Fin (N + 1)), x i - q * z (j + 1) ≠ 0) →
      Z x (Function.update z 0 (x (Fin.last (N + 1)))) = Z (x ∘ Fin.castSucc) (fun k ↦ z (k + 1)))
    (hone : ∀ (x : Fin 1 → K) (z : ℕ → K),
      x 0 ≠ 0 → x 0 - q * x 0 ≠ 0 → x 0 - q * z 0 ≠ 0 → Z x z = (1 - q) * z 0 / (x 0 - q * z 0)) :
    ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, x i - q * x j ≠ 0) →
      (∀ i j : Fin (N + 1), x i - q * z j ≠ 0) → Z x z = sixVertexDWPF q x z := by
  intro N x z h0 hinj hqx hqz
  let Adm : ∀ {N : ℕ}, (Fin N → K) → (ℕ → K) → Prop := fun {N} x z ↦
    (∀ i, x i ≠ 0) ∧ Function.Injective x ∧ (∀ i j, x i - q * x j ≠ 0) ∧
      (∀ i (j : Fin N), x i - q * z j ≠ 0)
  refine dwpf_unique_of_admissible q Z Adm
    (fun k ⟨h0', hinj', hqx', hqz'⟩ ↦ ⟨fun i ↦ h0' _, hinj'.comp Fin.succAbove_right_injective,
      fun i j ↦ hqx' _ _, fun i j ↦ hqz' _ j.succ⟩)
    (fun h ↦ h.1) (fun h ↦ h.2.1) (fun h ↦ h.2.2.1) (fun h ↦ h.2.2.2) ?_
    (fun x' z' ⟨h0', _, hqx', hqz'⟩ ↦ hone x' z' (h0' 0) (hqx' 0 0) (hqz' 0 0)) x z
    ⟨h0, hinj, hqx, hqz⟩
  intro M x' z' ⟨h0', hinj', hqx', hqz'⟩
  obtain ⟨P, hdeg, hev⟩ := hpoly x' z' h0' hinj' hqx' (fun i j _ ↦ hqz' i j)
  refine ⟨P, hdeg, by rw [hev (z' 0) (fun i ↦ hqz' i 0), Function.update_eq_self 0 z'],
    by rw [hev 0 (fun i ↦ by simpa using h0' i),
      hzero x' z' h0' hinj' hqx' (fun i j _ ↦ hqz' i j), mul_zero], fun k ↦ ?_⟩
  let π := swapLastPerm (M + 1) k
  have hxz' : ∀ i (j : Fin (M + 2)), x' i - q * Function.update z' 0 (x' k) j ≠ 0 := fun i j ↦
    Fin.cases (by simpa using hqx' i k)
      (fun j' ↦ by simpa [Function.update_of_ne (Nat.succ_ne_zero _)] using hqz' i j'.succ) j
  rw [hev (x' k) (fun i ↦ hqx' i k),
    ← hperm x' (Function.update z' 0 (x' k)) π h0' hinj' hqx' hxz']
  have hrec_app := hrec (x' ∘ π) z' (fun i ↦ h0' (π i)) (hinj'.comp π.injective)
    (fun i j ↦ hqx' (π i) (π j)) (fun i j ↦ hqz' (π i) j.succ)
  simp only [Function.comp_apply, show π (Fin.last (M + 1)) =
    k by simp [π, swapLastPerm]] at hrec_app
  rw [hrec_app, Function.comp_assoc, show π ∘ Fin.castSucc = k.succAbove from funext fun i ↦ by
    simp [π, swapLastPerm]]

private theorem exists_zero_one_of_ne_constPrefix {N : ℕ} {S : BoundedString 1}
    (hw : S.weight = N) (hne : S ≠ BoundedString.constPrefix 1 N 1 (le_refl 1)) :
    ∃ k : ℕ, S k = 0 ∧ S (k + 1) = 1 := by
  by_contra hno; push Not at hno
  have hzero_prop : ∀ k m : ℕ, S k = 0 → S (k + m) = 0 := fun k m hk ↦ by
    induction m with
    | zero => exact hk
    | succ m ih =>
      have hle : S (k + (m + 1)) ≤ 1 := S.le_bound _
      have hne1 : S (k + (m + 1)) ≠ 1 := hno (k + m) ih
      omega
  have hex : ∃ k : ℕ, S k = 0 :=
    ⟨S.supportBound, BoundedString.apply_eq_zero_of_supportBound_le le_rfl⟩
  classical
  let M := Nat.find hex
  have hS_eq : S = BoundedString.constPrefix 1 M 1 (le_refl 1) := by
    ext i; rw [BoundedString.constPrefix_apply]; split_ifs with hi
    · have hle : S i ≤ 1 := S.le_bound i; have hne0 : S i ≠ 0 := Nat.find_min hex hi; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      exact hzero_prop M m (Nat.find_spec hex)
  have hM : M = N := by simpa [hw] using (congrArg BoundedString.weight hS_eq).symm
  subst hM; exact hne hS_eq

private theorem sum_support_swapAdj_lt {k : ℕ} {S : BoundedString 1}
    (hSk : S k = 0) (hSk1 : S (k + 1) = 1) :
    ∑ j ∈ (BoundedString.swapAdj k S).support, j < ∑ j ∈ S.support, j := by
  have hk_not : k ∉ S.support := by simp [BoundedString.mem_support_iff, hSk]
  have hk1_mem : k + 1 ∈ S.support := by simp [BoundedString.mem_support_iff, hSk1]
  have hsupp : (BoundedString.swapAdj k S).support = insert k (S.support.erase (k + 1)) := by
    ext i; simp only [BoundedString.mem_support_iff, Finset.mem_insert, Finset.mem_erase,
      BoundedString.swapAdj_apply]
    by_cases h1 : i = k
    · subst h1; simp [hSk1]
    · by_cases h2 : i = k + 1 <;> simp_all
  have hsum_erase := Finset.add_sum_erase S.support (fun j ↦ j) hk1_mem
  have hle := Finset.single_le_sum (f := fun j : ℕ ↦ j) (fun _ _ ↦ Nat.zero_le _) hk1_mem
  rw [hsupp, Finset.sum_insert (fun h ↦ hk_not (Finset.mem_of_mem_erase h))]; omega

/-- Korepin uniqueness theorem for general `sixVertexF` (`thm:unique-6`). -/
theorem sixVertexF_unique {K : Type*} [Field K] (q : K) (hq : q ≠ 0)
    (Z : ∀ {N : ℕ}, (Fin N → K) → (ℕ → K) → BoundedString 1 → K)
    (hexch : ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K) (k : ℕ) {S : BoundedString 1},
      S.weight = N + 1 → S k = 0 → S (k + 1) = 1 →
      z k - z (k + 1) ≠ 0 → z k - q * z (k + 1) ≠ 0 →
      (∀ i, x i - q * z k ≠ 0) → (∀ i, x i - q * z (k + 1) ≠ 0) →
      Z x z S = ((z k - q * z (k + 1)) / (q * (z k - z (k + 1)))) *
            Z x (swapAdjSeq k z) (BoundedString.swapAdj k S) -
          (((1 - q) * z (k + 1)) / (q * (z k - z (k + 1)))) *
            Z x z (BoundedString.swapAdj k S))
    (hperm : ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K) (π : Equiv.Perm (Fin (N + 1))),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, x i - q * x j ≠ 0) →
      (∀ i (j : Fin (N + 1)), x i - q * z j ≠ 0) →
      Z (x ∘ π) z (BoundedString.constPrefix 1 (N + 1) 1 (le_refl 1)) =
        Z x z (BoundedString.constPrefix 1 (N + 1) 1 (le_refl 1)))
    (hpoly : ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, x i - q * x j ≠ 0) →
      (∀ i j : Fin (N + 1), j ≠ 0 → x i - q * z j ≠ 0) →
      ∃ P : Polynomial K, P.natDegree ≤ N + 1 ∧ ∀ t : K, (∀ i, x i - q * t ≠ 0) →
        P.eval t = (∏ i : Fin (N + 1), ∏ j : Fin (N + 1), (x i - q * Function.update z 0 t j)) *
          Z x (Function.update z 0 t) (BoundedString.constPrefix 1 (N + 1) 1 (le_refl 1)))
    (hzero : ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, x i - q * x j ≠ 0) →
      (∀ i j : Fin (N + 1), j ≠ 0 → x i - q * z j ≠ 0) →
      Z x (Function.update z 0 0) (BoundedString.constPrefix 1 (N + 1) 1 (le_refl 1)) = 0)
    (hrec : ∀ {N : ℕ} (x : Fin (N + 2) → K) (z : ℕ → K),
      (∀ i, x i ≠ 0) → Function.Injective x → (∀ i j, x i - q * x j ≠ 0) →
      (∀ i (j : Fin (N + 1)), x i - q * z (j + 1) ≠ 0) →
      Z x (Function.update z 0 (x (Fin.last (N + 1))))
          (BoundedString.constPrefix 1 (N + 2) 1 (le_refl 1)) =
        Z (x ∘ Fin.castSucc) (fun k ↦ z (k + 1))
          (BoundedString.constPrefix 1 (N + 1) 1 (le_refl 1)))
    (hone : ∀ (x : Fin 1 → K) (z : ℕ → K),
      x 0 ≠ 0 → x 0 - q * x 0 ≠ 0 → x 0 - q * z 0 ≠ 0 →
      Z x z (BoundedString.constPrefix 1 1 1 (le_refl 1)) = (1 - q) * z 0 / (x 0 - q * z 0)) :
    ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K) (S : BoundedString 1),
      S.weight = N + 1 → (∀ i, x i ≠ 0) → Function.Injective x →
      (∀ i j, x i - q * x j ≠ 0) → (∀ i j : ℕ, i ≠ j → z i ≠ z j) →
      (∀ i j : ℕ, i ≠ j → z i - q * z j ≠ 0) → (∀ (i : Fin (N + 1)) (k : ℕ), x i - q * z k ≠ 0) →
      Z x z S = sixVertexF q x z S := by
  intro N x z S hSw hx0 hxi hqx hz_inj hzqz hxz
  have hdwpf : ∀ z' : ℕ → K, (∀ (i : Fin (N + 1)) (k : ℕ), x i - q * z' k ≠ 0) →
      Z x z' (BoundedString.constPrefix 1 (N + 1) 1 (le_refl 1)) = sixVertexDWPF q x z' :=
    fun z' hxz' ↦ sixVertexDWPF_unique q
      (fun {M} x' z'' ↦ Z x' z'' (BoundedString.constPrefix 1 M 1 (le_refl 1)))
      hperm hpoly hzero hrec hone x z' hx0 hxi hqx (fun i j ↦ hxz' i j)
  have hmain : ∀ (d : ℕ) (S : BoundedString 1) (z' : ℕ → K),
      ∑ j ∈ S.support, j = d → S.weight = N + 1 →
      (∀ i j : ℕ, i ≠ j → z' i ≠ z' j) → (∀ i j : ℕ, i ≠ j → z' i - q * z' j ≠ 0) →
      (∀ (i : Fin (N + 1)) (k : ℕ), x i - q * z' k ≠ 0) → Z x z' S = sixVertexF q x z' S := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro S' z' hd hSw' hz'_inj hz'qz hxz'
      by_cases hcp : S' = BoundedString.constPrefix 1 (N + 1) 1 (le_refl 1)
      · subst hcp; exact hdwpf z' hxz'
      · obtain ⟨k, hSk, hSk1⟩ := exists_zero_one_of_ne_constPrefix hSw' hcp
        let S'' := BoundedString.swapAdj k S'
        have hSw'' : S''.weight = N + 1 := by simp [S'', hSw']
        have hlt : ∑ j ∈ S''.support, j < d := hd ▸ sum_support_swapAdj_lt hSk hSk1
        have hzz' : z' k - z' (k + 1) ≠ 0 := sub_ne_zero.mpr (hz'_inj k (k + 1) (by omega))
        have hzk' : z' k - q * z' (k + 1) ≠ 0 := hz'qz k (k + 1) (by omega)
        have hswap_eq : ∀ m, swapAdjSeq k z' m = z' (Equiv.swap k (k + 1) m) := fun m ↦ by
          simp only [swapAdjSeq_apply, Equiv.swap_apply_def]; split_ifs <;> rfl
        rw [hexch x z' k hSw' hSk hSk1 hzz' hzk' (fun i ↦ hxz' i k) (fun i ↦ hxz' i (k + 1)),
          sixVertexF_exchange_div q x z' k hSk hSk1 hq hzz' hzk'
            (fun i ↦ hxz' i k) (fun i ↦ hxz' i (k + 1)),
          ih _ hlt S'' z' rfl hSw'' hz'_inj hz'qz hxz',
          ih _ hlt S'' (swapAdjSeq k z') rfl hSw''
            (fun i j hij ↦ by
              rw [hswap_eq, hswap_eq]; exact hz'_inj _ _ (fun h ↦ hij ((Equiv.swap k (k +
                1)).injective h)))
            (fun i j hij ↦ by
              rw [hswap_eq, hswap_eq]; exact hz'qz _ _ (fun h ↦ hij ((Equiv.swap k (k +
                1)).injective h)))
            (fun i m ↦ by simp only [swapAdjSeq_apply]; split_ifs <;> exact hxz' i _)]
  exact hmain (∑ j ∈ S.support, j) S z rfl hSw hz_inj hzqz hxz

end Uniqueness

/-! ### 4. Concrete rational witness -/

section Witnesses

/-- Concrete rational evaluation witness verifying `sixVertexDWPF_one` and `sixVertexF_exchange`
at non-degenerate parameters `q = 1/3`, `x = ![5]`, `z k = 2 ^ k`. -/
theorem sixVertexDWPF_rat_witness :
    let q : ℚ := 1 / 3
    let x : Fin 1 → ℚ := ![5]
    let z : ℕ → ℚ := fun k ↦ (2 : ℚ) ^ k
    let S := BoundedString.single 1 1 1 (le_refl 1)
    sixVertexDWPF q x z = 1 / 7 ∧
      (sixVertexWeights q).weight (z 0) (z 1) 1 0 1 0 * sixVertexF q x z S =
        sixVertexF q x (swapAdjSeq 0 z) (BoundedString.swapAdj 0 S) -
          (sixVertexWeights q).weight (z 0) (z 1) 0 1 1 0 *
            sixVertexF q x z (BoundedString.swapAdj 0 S) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [sixVertexDWPF_one]
    norm_num
  · refine sixVertexF_exchange (1 / 3 : ℚ) ![5] (fun k ↦ (2 : ℚ) ^ k) 0
      (by simp) (by simp) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

end Witnesses

end Combinatorics
