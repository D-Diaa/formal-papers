/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VertexModel.Basic

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite-Volume Row Transfer Operators for Vertex Models

This module constructs finite-volume row transfer matrices, single-row operators, and multi-row
products for a spectral-parameter `d`-state planar vertex model `VertexModel.VertexWeights d K`
over an arbitrary scalar carrier `K`. Starting from the single-vertex auxiliary matrices
`vertexMat` of `PaperLib.Algebra.QuantumGroup.VertexModel.Basic`, we establish head and tail
factorizations, rescaling laws, state-sum conservation, the finite-volume RTT (train argument)
relation, frozen-boundary commutativity (including rescaled weights), and finite-volume multi-row
transfer operators.

## Main declarations

* `VertexModel.VertexWeights.rowMat`, `VertexModel.VertexWeights.rowWeight`: finite-volume row
  transfer matrices and their entries, with head/tail factorizations (`rowMat_succ`, `rowMat_snoc`,
  `rowWeight_succ`, `rowWeight_snoc`), rescaling (`rowMat_scale`, `rowWeight_scale`), and
  state-sum conservation (`rowWeight_eq_zero_of_ne`).
* `VertexModel.VertexWeights.rowOp`, `VertexModel.VertexWeights.rowOp_rtt`,
  `VertexModel.VertexWeights.rowOp_comm_of_frozen`,
  `VertexModel.VertexWeights.rowOp_scale_comm_of_frozen`: finite-volume row operators acting on
  `Fin L → Fin d`, the general RTT relation from the quantum Yang--Baxter equation, and
  commutativity for frozen horizontal boundary states (and their pointwise rescalings).
* `VertexModel.VertexWeights.multiRowFinOp`, `VertexModel.VertexWeights.multiRowFinOp_zero`,
  `VertexModel.VertexWeights.multiRowFinOp_succ`,
  `VertexModel.VertexWeights.multiRowFinOp_eq_list_prod`: finite-volume multi-row transfer
  operators and their list-product representation.
-/

public section

open scoped BigOperators Matrix

namespace VertexModel

namespace VertexWeights

/-! ### 1. Finite-volume row transfer matrices and row weights -/

section FiniteRow

variable {d : ℕ} {K : Type*}

/-- Finite-volume row transfer matrix acting on the horizontal edge space `Fin d`, formed by
multiplying the single-vertex auxiliary matrices from column `0` to column `L - 1`.

Here `x` is the horizontal spectral parameter, `z` is the tuple of vertical column spectral
parameters, `j` is the tuple of bottom vertical edge states, and `i` is the tuple of top vertical
edge states. -/
def rowMat [Semiring K] (w : VertexWeights d K) :
    ∀ (L : ℕ), K → (Fin L → K) → (Fin L → Fin d) → (Fin L → Fin d) → Matrix (Fin d) (Fin d) K
  | 0, _, _, _, _ => 1
  | L + 1, x, z, j, i =>
    w.vertexMat x (z 0) (j 0) (i 0) *
      w.rowMat L x (z ∘ Fin.succ) (j ∘ Fin.succ) (i ∘ Fin.succ)

/-- A zero-column row transfer matrix is the identity matrix. -/
@[simp]
theorem rowMat_zero [Semiring K] (w : VertexWeights d K) (x : K) (z : Fin 0 → K)
    (j i : Fin 0 → Fin d) :
    w.rowMat 0 x z j i = 1 := by
  rfl

/-- Head factorization of `rowMat` splitting off column `0`. -/
@[simp]
theorem rowMat_succ [Semiring K] (w : VertexWeights d K) (L : ℕ) (x : K)
    (z : Fin (L + 1) → K) (j i : Fin (L + 1) → Fin d) :
    w.rowMat (L + 1) x z j i =
      w.vertexMat x (z 0) (j 0) (i 0) *
        w.rowMat L x (z ∘ Fin.succ) (j ∘ Fin.succ) (i ∘ Fin.succ) := by
  rfl

/-- Tail factorization of `rowMat` splitting off the rightmost column `Fin.last L`. -/
theorem rowMat_snoc [Semiring K] (w : VertexWeights d K) (L : ℕ) (x : K)
    (z : Fin (L + 1) → K) (j i : Fin (L + 1) → Fin d) :
    w.rowMat (L + 1) x z j i =
      w.rowMat L x (z ∘ Fin.castSucc) (j ∘ Fin.castSucc) (i ∘ Fin.castSucc) *
        w.vertexMat x (z (Fin.last L)) (j (Fin.last L)) (i (Fin.last L)) := by
  induction L with
  | zero =>
    simp [Fin.last]
  | succ L ih =>
    rw [rowMat_succ, ih (z ∘ Fin.succ) (j ∘ Fin.succ) (i ∘ Fin.succ), ← Matrix.mul_assoc]
    have h0z : (z ∘ Fin.castSucc) 0 = z 0 := rfl
    have h0j : (j ∘ Fin.castSucc) 0 = j 0 := rfl
    have h0i : (i ∘ Fin.castSucc) 0 = i 0 := rfl
    have hscz : (z ∘ Fin.succ) ∘ Fin.castSucc = (z ∘ Fin.castSucc) ∘ Fin.succ := by
      funext k
      exact congrArg z (Fin.succ_castSucc k)
    have hscj : (j ∘ Fin.succ) ∘ Fin.castSucc = (j ∘ Fin.castSucc) ∘ Fin.succ := by
      funext k
      exact congrArg j (Fin.succ_castSucc k)
    have hsci : (i ∘ Fin.succ) ∘ Fin.castSucc = (i ∘ Fin.castSucc) ∘ Fin.succ := by
      funext k
      exact congrArg i (Fin.succ_castSucc k)
    rw [rowMat_succ, h0z, h0j, h0i, hscz, hscj, hsci]
    simp only [Function.comp_apply, Fin.succ_last]

/-- Pointwise rescaling of vertex weights scales `rowMat` by the product of column factors. -/
theorem rowMat_scale [CommSemiring K] (f : K → K → K) (w : VertexWeights d K) (L : ℕ) (x : K)
    (z : Fin L → K) (j i : Fin L → Fin d) :
    (w.scale f).rowMat L x z j i = (∏ k : Fin L, f x (z k)) • w.rowMat L x z j i := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [rowMat_succ, rowMat_succ, vertexMat_scale, ih, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Fin.prod_univ_succ]
    rfl

/-- Finite-volume row Boltzmann weight with left horizontal boundary `a`, right horizontal boundary
`b`, horizontal parameter `x`, column parameters `z`, bottom vertical states `j`, and top vertical
states `i`. -/
def rowWeight [Semiring K] (w : VertexWeights d K) (L : ℕ) (a b : Fin d) (x : K)
    (z : Fin L → K) (j i : Fin L → Fin d) : K :=
  w.rowMat L x z j i a b

/-- Definitional unfolding of `VertexWeights.rowWeight`. -/
theorem rowWeight_def [Semiring K] (w : VertexWeights d K) (L : ℕ) (a b : Fin d) (x : K)
    (z : Fin L → K) (j i : Fin L → Fin d) :
    w.rowWeight L a b x z j i = w.rowMat L x z j i a b := by
  rfl

/-- Evaluation of a zero-column row weight as a Kronecker delta on horizontal boundaries. -/
@[simp]
theorem rowWeight_zero [Semiring K] (w : VertexWeights d K) (a b : Fin d) (x : K)
    (z : Fin 0 → K) (j i : Fin 0 → Fin d) :
    w.rowWeight 0 a b x z j i = if a = b then 1 else 0 := by
  rw [rowWeight_def, rowMat_zero, Matrix.one_apply]

/-- Head expansion of `rowWeight` splitting off column `0`. -/
theorem rowWeight_succ [Semiring K] (w : VertexWeights d K) (L : ℕ) (a b : Fin d) (x : K)
    (z : Fin (L + 1) → K) (j i : Fin (L + 1) → Fin d) :
    w.rowWeight (L + 1) a b x z j i =
      ∑ c : Fin d,
        w.weight x (z 0) (j 0) a (i 0) c *
          w.rowWeight L c b x (z ∘ Fin.succ) (j ∘ Fin.succ) (i ∘ Fin.succ) := by
  rw [rowWeight_def, rowMat_succ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [vertexMat_apply, rowWeight_def]

/-- Tail expansion of `rowWeight` splitting off the rightmost column `Fin.last L`. -/
theorem rowWeight_snoc [Semiring K] (w : VertexWeights d K) (L : ℕ) (a b : Fin d) (x : K)
    (z : Fin (L + 1) → K) (j i : Fin (L + 1) → Fin d) :
    w.rowWeight (L + 1) a b x z j i =
      ∑ c : Fin d,
        w.rowWeight L a c x (z ∘ Fin.castSucc) (j ∘ Fin.castSucc) (i ∘ Fin.castSucc) *
          w.weight x (z (Fin.last L)) (j (Fin.last L)) c (i (Fin.last L)) b := by
  rw [rowWeight_def, rowMat_snoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [rowWeight_def, vertexMat_apply]

/-- Pointwise rescaling of vertex weights multiplies `rowWeight` by the product of column
factors. -/
theorem rowWeight_scale [CommSemiring K] (f : K → K → K) (w : VertexWeights d K) (L : ℕ)
    (a b : Fin d) (x : K) (z : Fin L → K) (j i : Fin L → Fin d) :
    (w.scale f).rowWeight L a b x z j i =
      (∏ k : Fin L, f x (z k)) * w.rowWeight L a b x z j i := by
  rw [rowWeight_def, rowMat_scale, Matrix.smul_apply, smul_eq_mul, rowWeight_def]

/-- Global state-sum conservation for finite-volume row weights: if `w` is conserving and the sum
of incoming states `(∑ k, j k) + a` differs from the sum of outgoing states `(∑ k, i k) + b`, then
the row weight vanishes. -/
theorem rowWeight_eq_zero_of_ne [Semiring K] {w : VertexWeights d K} (hc : w.IsConserving)
    (L : ℕ) (a b : Fin d) (x : K) (z : Fin L → K) (j i : Fin L → Fin d)
    (hne : (∑ k : Fin L, (j k : ℕ)) + (a : ℕ) ≠ (∑ k : Fin L, (i k : ℕ)) + (b : ℕ)) :
    w.rowWeight L a b x z j i = 0 := by
  induction L generalizing a with
  | zero =>
    rw [rowWeight_zero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hne
    have hab : a ≠ b := fun h ↦ hne (congrArg Fin.val h)
    exact ite_eq_right_iff.mpr fun h ↦ (hab h).elim
  | succ L ih =>
    rw [rowWeight_succ]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h0 : (j 0 : ℕ) + (a : ℕ) = (i 0 : ℕ) + (c : ℕ)
    · have htail :
          (∑ k : Fin L, ((j ∘ Fin.succ) k : ℕ)) + (c : ℕ) ≠
            (∑ k : Fin L, ((i ∘ Fin.succ) k : ℕ)) + (b : ℕ) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hne
        simp only [Function.comp_apply]
        omega
      rw [ih c (z ∘ Fin.succ) (j ∘ Fin.succ) (i ∘ Fin.succ) htail, mul_zero]
    · rw [hc.eq_zero_of_ne h0, zero_mul]

end FiniteRow

/-! ### 2. Finite-volume row operator, RTT relation, and frozen-boundary commutativity -/

section FiniteRowOp

variable {d : ℕ} {K : Type*}

/-- Finite-volume row transfer operator acting on vertical column configurations `Fin L → Fin d`,
with fixed left boundary `a`, right boundary `b`, horizontal spectral parameter `x`, and column
parameters `z`. -/
def rowOp [Semiring K] (w : VertexWeights d K) (L : ℕ) (a b : Fin d) (x : K)
    (z : Fin L → K) : Matrix (Fin L → Fin d) (Fin L → Fin d) K :=
  Matrix.of fun j i ↦ w.rowWeight L a b x z j i

/-- Definitional unfolding of `VertexWeights.rowOp`. -/
theorem rowOp_def [Semiring K] (w : VertexWeights d K) (L : ℕ) (a b : Fin d) (x : K)
    (z : Fin L → K) :
    w.rowOp L a b x z = Matrix.of fun j i ↦ w.rowWeight L a b x z j i := by
  rfl

/-- Entrywise evaluation of `VertexWeights.rowOp`. -/
@[simp, grind =]
theorem rowOp_apply [Semiring K] (w : VertexWeights d K) (L : ℕ) (a b : Fin d) (x : K)
    (z : Fin L → K) (j i : Fin L → Fin d) :
    w.rowOp L a b x z j i = w.rowWeight L a b x z j i := by
  rfl

/-- Pointwise rescaling of vertex weights scales `rowOp` by the product of column factors. -/
theorem rowOp_scale [CommSemiring K] (f : K → K → K) (w : VertexWeights d K) (L : ℕ)
    (a b : Fin d) (x : K) (z : Fin L → K) :
    (w.scale f).rowOp L a b x z = (∏ k : Fin L, f x (z k)) • w.rowOp L a b x z := by
  ext j i
  simp [rowWeight_scale]

private theorem sum_fin_succ_fun {α : Type*} [Fintype α] {L : ℕ} {M : Type*}
    [AddCommMonoid M] (f : (Fin (L + 1) → α) → M) :
    (∑ m : Fin (L + 1) → α, f m) =
      ∑ m₀ : α, ∑ m' : Fin L → α, f (Fin.cons m₀ m') := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (L + 1) ↦ α) _ _ ?_).symm
  intro p
  rfl

/-- General finite-volume RTT (train argument) relation: if the vertex weights satisfy the quantum
Yang--Baxter equation at `(x, y, z k)` for every column `k : Fin L`, then the row operators obey
the quadratic exchange relation
$$\sum_{c_1, c_2} W(x, y; a_2, a_1; c_2, c_1)\,T_{c_1, b_1}(x)\,T_{c_2, b_2}(y)
  = \sum_{c_1, c_2} W(x, y; c_2, c_1; b_2, b_1)\,T_{a_2, c_2}(y)\,T_{a_1, c_1}(x).$$ -/
theorem rowOp_rtt [CommSemiring K] {w : VertexWeights d K} {L : ℕ} {x y : K} {z : Fin L → K}
    (hybe : ∀ k : Fin L, w.SatisfiesYBEAt x y (z k)) (a₁ a₂ b₁ b₂ : Fin d) :
    ∑ c₁ : Fin d, ∑ c₂ : Fin d,
        w.weight x y a₂ a₁ c₂ c₁ • (w.rowOp L c₁ b₁ x z * w.rowOp L c₂ b₂ y z) =
      ∑ c₁ : Fin d, ∑ c₂ : Fin d,
        w.weight x y c₂ c₁ b₂ b₁ • (w.rowOp L a₂ c₂ y z * w.rowOp L a₁ c₁ x z) := by
  induction L generalizing a₁ a₂ b₁ b₂ with
  | zero =>
    ext j i
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, rowOp_apply,
      rowWeight_zero, Fintype.sum_unique]
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single b₂]
      · simp only [ite_true, mul_one]
        symm
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single a₂]
          · simp
          · intro c₂ _ hc₂
            simp [Ne.symm hc₂]
          · intro h
            exact absurd (Finset.mem_univ a₂) h
        · intro c₁ _ hc₁
          apply Finset.sum_eq_zero
          intro c₂ _
          simp [Ne.symm hc₁]
        · intro h
          exact absurd (Finset.mem_univ a₁) h
      · intro c₂ _ hc₂
        simp [hc₂]
      · intro h
        exact absurd (Finset.mem_univ b₂) h
    · intro c₁ _ hc₁
      apply Finset.sum_eq_zero
      intro c₂ _
      simp [hc₁]
    · intro h
      exact absurd (Finset.mem_univ b₁) h
  | succ L ih =>
    ext j i
    let z₀ : K := z 0
    let z' : Fin L → K := z ∘ Fin.succ
    let j₀ : Fin d := j 0
    let j' : Fin L → Fin d := j ∘ Fin.succ
    let i₀ : Fin d := i 0
    let i' : Fin L → Fin d := i ∘ Fin.succ
    have hybe0 : w.SatisfiesYBEAt x y z₀ := hybe 0
    have hybe' : ∀ k : Fin L, w.SatisfiesYBEAt x y (z' k) := fun k ↦ hybe k.succ
    have hLHS :
        (∑ c₁ : Fin d, ∑ c₂ : Fin d,
            w.weight x y a₂ a₁ c₂ c₁ • (w.rowOp (L + 1) c₁ b₁ x z * w.rowOp (L + 1) c₂ b₂ y z))
          j i =
        ∑ d₁ : Fin d, ∑ d₂ : Fin d,
          (∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
            w.weight x y a₂ a₁ c₂ c₁ * w.weight x z₀ j₀ c₁ m₀ d₁ * w.weight y z₀ m₀ c₂ i₀ d₂) *
          (w.rowOp L d₁ b₁ x z' * w.rowOp L d₂ b₂ y z') j' i' := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, rowOp_apply]
      have hexp :
          ∀ c₁ c₂ : Fin d,
            w.weight x y a₂ a₁ c₂ c₁ *
              (∑ m : Fin (L + 1) → Fin d,
                w.rowWeight (L + 1) c₁ b₁ x z j m * w.rowWeight (L + 1) c₂ b₂ y z m i) =
            ∑ d₁ : Fin d, ∑ d₂ : Fin d, ∑ m₀ : Fin d,
              (w.weight x y a₂ a₁ c₂ c₁ * w.weight x z₀ j₀ c₁ m₀ d₁ * w.weight y z₀ m₀ c₂ i₀ d₂) *
              (∑ m' : Fin L → Fin d,
                w.rowWeight L d₁ b₁ x z' j' m' * w.rowWeight L d₂ b₂ y z' m' i') := by
        intro c₁ c₂
        rw [sum_fin_succ_fun]
        have hstep :
            ∀ m₀ : Fin d,
              ∑ m' : Fin L → Fin d,
                w.rowWeight (L + 1) c₁ b₁ x z j (Fin.cons m₀ m') *
                  w.rowWeight (L + 1) c₂ b₂ y z (Fin.cons m₀ m') i =
              ∑ d₁ : Fin d, ∑ d₂ : Fin d,
                w.weight x z₀ j₀ c₁ m₀ d₁ * w.weight y z₀ m₀ c₂ i₀ d₂ *
                  (∑ m' : Fin L → Fin d,
                    w.rowWeight L d₁ b₁ x z' j' m' * w.rowWeight L d₂ b₂ y z' m' i') := by
          intro m₀
          have hterm :
              ∀ m' : Fin L → Fin d,
                w.rowWeight (L + 1) c₁ b₁ x z j (Fin.cons m₀ m') *
                  w.rowWeight (L + 1) c₂ b₂ y z (Fin.cons m₀ m') i =
                ∑ d₁ : Fin d, ∑ d₂ : Fin d,
                  (w.weight x z₀ j₀ c₁ m₀ d₁ * w.weight y z₀ m₀ c₂ i₀ d₂) *
                    (w.rowWeight L d₁ b₁ x z' j' m' * w.rowWeight L d₂ b₂ y z' m' i') := by
            intro m'
            rw [rowWeight_succ, rowWeight_succ, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
            have hc0 : (Fin.cons m₀ m' : Fin (L + 1) → Fin d) 0 = m₀ := rfl
            have hcs : (Fin.cons m₀ m' : Fin (L + 1) → Fin d) ∘ Fin.succ = m' := by
              funext k
              simp
            rw [hc0, hcs]
            change w.weight x z₀ j₀ c₁ m₀ d₁ * w.rowWeight L d₁ b₁ x z' j' m' *
              (w.weight y z₀ m₀ c₂ i₀ d₂ * w.rowWeight L d₂ b₂ y z' m' i') = _
            ac_rfl
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
          rw [Finset.mul_sum]
        simp_rw [hstep, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
        ac_rfl
      simp_rw [hexp]
      calc
        ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ d₁ : Fin d, ∑ d₂ : Fin d, ∑ m₀ : Fin d,
            (w.weight x y a₂ a₁ c₂ c₁ * w.weight x z₀ j₀ c₁ m₀ d₁ * w.weight y z₀ m₀ c₂ i₀ d₂) *
              (∑ m' : Fin L → Fin d,
                w.rowWeight L d₁ b₁ x z' j' m' * w.rowWeight L d₂ b₂ y z' m' i')
            = ∑ c₁ : Fin d, ∑ d₁ : Fin d, ∑ d₂ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
                (w.weight x y a₂ a₁ c₂ c₁ * w.weight x z₀ j₀ c₁ m₀ d₁ *
                  w.weight y z₀ m₀ c₂ i₀ d₂) *
                (∑ m' : Fin L → Fin d,
                  w.rowWeight L d₁ b₁ x z' j' m' * w.rowWeight L d₂ b₂ y z' m' i') := by
          refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [Finset.sum_comm]
        _ = ∑ d₁ : Fin d, ∑ d₂ : Fin d, ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
              (w.weight x y a₂ a₁ c₂ c₁ * w.weight x z₀ j₀ c₁ m₀ d₁ *
                w.weight y z₀ m₀ c₂ i₀ d₂) *
              (∑ m' : Fin L → Fin d,
                w.rowWeight L d₁ b₁ x z' j' m' * w.rowWeight L d₂ b₂ y z' m' i') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [Finset.sum_comm]
        _ = ∑ d₁ : Fin d, ∑ d₂ : Fin d,
              (∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
                w.weight x y a₂ a₁ c₂ c₁ * w.weight x z₀ j₀ c₁ m₀ d₁ *
                  w.weight y z₀ m₀ c₂ i₀ d₂) *
              (∑ m' : Fin L → Fin d,
                w.rowWeight L d₁ b₁ x z' j' m' * w.rowWeight L d₂ b₂ y z' m' i') := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
          simp_rw [Finset.sum_mul]
    have hRHS :
        (∑ c₁ : Fin d, ∑ c₂ : Fin d,
            w.weight x y c₂ c₁ b₂ b₁ • (w.rowOp (L + 1) a₂ c₂ y z * w.rowOp (L + 1) a₁ c₁ x z))
          j i =
        ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
          (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
            (∑ d₁ : Fin d, ∑ d₂ : Fin d,
              w.weight x y d₂ d₁ b₂ b₁ *
                (w.rowOp L c₂ d₂ y z' * w.rowOp L c₁ d₁ x z') j' i') := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, rowOp_apply]
      have hexp :
          ∀ d₁ d₂ : Fin d,
            w.weight x y d₂ d₁ b₂ b₁ *
              (∑ m : Fin (L + 1) → Fin d,
                w.rowWeight (L + 1) a₂ d₂ y z j m * w.rowWeight (L + 1) a₁ d₁ x z m i) =
            ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
              (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
                (w.weight x y d₂ d₁ b₂ b₁ *
                  (∑ m' : Fin L → Fin d,
                    w.rowWeight L c₂ d₂ y z' j' m' * w.rowWeight L c₁ d₁ x z' m' i')) := by
        intro d₁ d₂
        rw [sum_fin_succ_fun]
        have hstep :
            ∀ m₀ : Fin d,
              ∑ m' : Fin L → Fin d,
                w.rowWeight (L + 1) a₂ d₂ y z j (Fin.cons m₀ m') *
                  w.rowWeight (L + 1) a₁ d₁ x z (Fin.cons m₀ m') i =
              ∑ c₁ : Fin d, ∑ c₂ : Fin d,
                w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁ *
                  (∑ m' : Fin L → Fin d,
                    w.rowWeight L c₂ d₂ y z' j' m' * w.rowWeight L c₁ d₁ x z' m' i') := by
          intro m₀
          have hterm :
              ∀ m' : Fin L → Fin d,
                w.rowWeight (L + 1) a₂ d₂ y z j (Fin.cons m₀ m') *
                  w.rowWeight (L + 1) a₁ d₁ x z (Fin.cons m₀ m') i =
                ∑ c₁ : Fin d, ∑ c₂ : Fin d,
                  (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
                    (w.rowWeight L c₂ d₂ y z' j' m' * w.rowWeight L c₁ d₁ x z' m' i') := by
            intro m'
            rw [rowWeight_succ, rowWeight_succ, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
            have hc0 : (Fin.cons m₀ m' : Fin (L + 1) → Fin d) 0 = m₀ := rfl
            have hcs : (Fin.cons m₀ m' : Fin (L + 1) → Fin d) ∘ Fin.succ = m' := by
              funext k
              simp
            rw [hc0, hcs]
            change w.weight y z₀ j₀ a₂ m₀ c₂ * w.rowWeight L c₂ d₂ y z' j' m' *
              (w.weight x z₀ m₀ a₁ i₀ c₁ * w.rowWeight L c₁ d₁ x z' m' i') = _
            ac_rfl
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
          rw [Finset.mul_sum]
        simp_rw [hstep, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
        ac_rfl
      simp_rw [hexp]
      calc
        ∑ d₁ : Fin d, ∑ d₂ : Fin d, ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
            (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
              (w.weight x y d₂ d₁ b₂ b₁ *
                (∑ m' : Fin L → Fin d,
                  w.rowWeight L c₂ d₂ y z' j' m' * w.rowWeight L c₁ d₁ x z' m' i'))
            = ∑ d₁ : Fin d, ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d, ∑ d₂ : Fin d,
                (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
                  (w.weight x y d₂ d₁ b₂ b₁ *
                    (∑ m' : Fin L → Fin d,
                      w.rowWeight L c₂ d₂ y z' j' m' * w.rowWeight L c₁ d₁ x z' m' i')) := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
          rw [Finset.sum_comm]
        _ = ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d, ∑ d₁ : Fin d, ∑ d₂ : Fin d,
              (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
                (w.weight x y d₂ d₁ b₂ b₁ *
                  (∑ m' : Fin L → Fin d,
                    w.rowWeight L c₂ d₂ y z' j' m' * w.rowWeight L c₁ d₁ x z' m' i')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
          rw [Finset.sum_comm]
        _ = ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
              (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
                (∑ d₁ : Fin d, ∑ d₂ : Fin d,
                  w.weight x y d₂ d₁ b₂ b₁ *
                    (∑ m' : Fin L → Fin d,
                      w.rowWeight L c₂ d₂ y z' j' m' * w.rowWeight L c₁ d₁ x z' m' i')) := by
          refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
            Finset.sum_congr rfl fun m₀ _ ↦ ?_
          simp_rw [Finset.mul_sum]
    rw [hLHS, hRHS]
    calc
      ∑ d₁ : Fin d, ∑ d₂ : Fin d,
          (∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
            w.weight x y a₂ a₁ c₂ c₁ * w.weight x z₀ j₀ c₁ m₀ d₁ * w.weight y z₀ m₀ c₂ i₀ d₂) *
          (w.rowOp L d₁ b₁ x z' * w.rowOp L d₂ b₂ y z') j' i'
          = ∑ d₁ : Fin d, ∑ d₂ : Fin d,
              (∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
                w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁ *
                  w.weight x y c₂ c₁ d₂ d₁) *
              (w.rowOp L d₁ b₁ x z' * w.rowOp L d₂ b₂ y z') j' i' := by
        refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [(satisfiesYBEAt_iff ..).mp hybe0 a₁ a₂ j₀ d₁ d₂ i₀]
      _ = ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
            (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
              (∑ d₁ : Fin d, ∑ d₂ : Fin d,
                w.weight x y c₂ c₁ d₂ d₁ *
                  (w.rowOp L d₁ b₁ x z' * w.rowOp L d₂ b₂ y z') j' i') := by
        have hpull :
            ∀ d₁ d₂ : Fin d,
              (∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
                w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁ *
                  w.weight x y c₂ c₁ d₂ d₁) *
              (w.rowOp L d₁ b₁ x z' * w.rowOp L d₂ b₂ y z') j' i' =
              ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
                (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
                  (w.weight x y c₂ c₁ d₂ d₁ *
                    (w.rowOp L d₁ b₁ x z' * w.rowOp L d₂ b₂ y z') j' i') := by
          intro d₁ d₂
          simp_rw [Finset.sum_mul, mul_assoc]
        simp_rw [hpull]
        calc
          ∑ d₁ : Fin d, ∑ d₂ : Fin d, ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
              (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
                (w.weight x y c₂ c₁ d₂ d₁ *
                  (w.rowOp L d₁ b₁ x z' * w.rowOp L d₂ b₂ y z') j' i')
              = ∑ d₁ : Fin d, ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d, ∑ d₂ : Fin d,
                  (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
                    (w.weight x y c₂ c₁ d₂ d₁ *
                      (w.rowOp L d₁ b₁ x z' * w.rowOp L d₂ b₂ y z') j' i') := by
            refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
            rw [Finset.sum_comm]
          _ = ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d, ∑ d₁ : Fin d, ∑ d₂ : Fin d,
                (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
                  (w.weight x y c₂ c₁ d₂ d₁ *
                    (w.rowOp L d₁ b₁ x z' * w.rowOp L d₂ b₂ y z') j' i') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
            rw [Finset.sum_comm]
          _ = _ := by
            refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
              Finset.sum_congr rfl fun m₀ _ ↦ ?_
            simp_rw [Finset.mul_sum]
      _ = ∑ c₁ : Fin d, ∑ c₂ : Fin d, ∑ m₀ : Fin d,
            (w.weight y z₀ j₀ a₂ m₀ c₂ * w.weight x z₀ m₀ a₁ i₀ c₁) *
              (∑ d₁ : Fin d, ∑ d₂ : Fin d,
                w.weight x y d₂ d₁ b₂ b₁ *
                  (w.rowOp L c₂ d₂ y z' * w.rowOp L c₁ d₁ x z') j' i') := by
        refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
          Finset.sum_congr rfl fun m₀ _ ↦ ?_
        have hih := congr_fun (congr_fun (ih hybe' c₁ c₂ b₁ b₂) j') i'
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hih
        rw [hih]

/-- Frozen-boundary commutativity of finite-volume row operators: if `w` satisfies the quantum
Yang--Baxter equation at `(x, y, z k)` for every column `k` and both `a` and `b` are frozen
boundary states at `(x, y)`, then `rowOp L a b x z` and `rowOp L a b y z` commute. -/
theorem rowOp_comm_of_frozen [CommSemiring K] {w : VertexWeights d K} {L : ℕ} {a b : Fin d}
    {x y : K} {z : Fin L → K} (hybe : ∀ k : Fin L, w.SatisfiesYBEAt x y (z k))
    (ha : w.HasFrozenAt a x y) (hb : w.HasFrozenAt b x y) :
    w.rowOp L a b x z * w.rowOp L a b y z = w.rowOp L a b y z * w.rowOp L a b x z := by
  have ⟨ha1, ha2, _⟩ := (hasFrozenAt_iff ..).mp ha
  have ⟨hb1, _, hb3⟩ := (hasFrozenAt_iff ..).mp hb
  have hrtt := rowOp_rtt hybe a a b b
  rw [Finset.sum_eq_single a] at hrtt
  · rw [Finset.sum_eq_single a] at hrtt
    · rw [ha1, one_smul] at hrtt
      rw [hrtt]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single b]
        · rw [hb1, one_smul]
        · intro c₂ _ hc₂
          rw [hb3 c₂ b (Or.inl hc₂), zero_smul]
        · intro h
          exact absurd (Finset.mem_univ b) h
      · intro c₁ _ hc₁
        refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
        rw [hb3 c₂ c₁ (Or.inr hc₁), zero_smul]
      · intro h
        exact absurd (Finset.mem_univ b) h
    · intro c₂ _ hc₂
      rw [ha2 c₂ a (Or.inl hc₂), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · intro c₁ _ hc₁
    refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
    rw [ha2 c₂ c₁ (Or.inr hc₁), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Frozen-boundary commutativity for rescaled finite-volume row operators: pointwise rescaling of
vertex weights preserves commutativity of row operators with frozen boundaries `a` and `b`. -/
theorem rowOp_scale_comm_of_frozen [CommSemiring K] (f : K → K → K) {w : VertexWeights d K}
    {L : ℕ} {a b : Fin d} {x y : K} {z : Fin L → K}
    (hybe : ∀ k : Fin L, w.SatisfiesYBEAt x y (z k))
    (ha : w.HasFrozenAt a x y) (hb : w.HasFrozenAt b x y) :
    (w.scale f).rowOp L a b x z * (w.scale f).rowOp L a b y z =
      (w.scale f).rowOp L a b y z * (w.scale f).rowOp L a b x z := by
  rw [rowOp_scale, rowOp_scale, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, mul_comm (∏ k : Fin L, f x (z k)),
    rowOp_comm_of_frozen hybe ha hb]

end FiniteRowOp

/-! ### 3. Finite-volume multi-row transfer operators -/

section FiniteMultiRow

variable {d : ℕ} {K : Type*}

/-- Finite-volume multi-row transfer operator obtained by multiplying `N` row operators with
left boundary states `a : Fin N → Fin d`, common right boundary state `b : Fin d`, horizontal
parameters `x : Fin N → K`, and column parameters `z : Fin L → K`. -/
def multiRowFinOp [Semiring K] (w : VertexWeights d K) (L : ℕ) (b : Fin d) :
    ∀ {N : ℕ}, (Fin N → Fin d) → (Fin N → K) → (Fin L → K) →
      Matrix (Fin L → Fin d) (Fin L → Fin d) K
  | 0, _, _, _ => 1
  | _ + 1, a, x, z =>
    w.rowOp L (a 0) b (x 0) z * w.multiRowFinOp L b (a ∘ Fin.succ) (x ∘ Fin.succ) z

/-- A zero-row finite-volume multi-row transfer operator is the identity matrix. -/
@[simp]
theorem multiRowFinOp_zero [Semiring K] (w : VertexWeights d K) (L : ℕ) (b : Fin d)
    (a : Fin 0 → Fin d) (x : Fin 0 → K) (z : Fin L → K) :
    w.multiRowFinOp L b a x z = 1 := by
  rfl

/-- Head factorization of `multiRowFinOp` splitting off row `0`. -/
@[simp]
theorem multiRowFinOp_succ [Semiring K] (w : VertexWeights d K) (L : ℕ) (b : Fin d) {N : ℕ}
    (a : Fin (N + 1) → Fin d) (x : Fin (N + 1) → K) (z : Fin L → K) :
    w.multiRowFinOp L b a x z =
      w.rowOp L (a 0) b (x 0) z * w.multiRowFinOp L b (a ∘ Fin.succ) (x ∘ Fin.succ) z := by
  rfl

/-- Express `multiRowFinOp` as the ordered list product of the single-row operators. -/
theorem multiRowFinOp_eq_list_prod [Semiring K] (w : VertexWeights d K) (L : ℕ) (b : Fin d)
    {N : ℕ} (a : Fin N → Fin d) (x : Fin N → K) (z : Fin L → K) :
    w.multiRowFinOp L b a x z =
      (List.ofFn fun r : Fin N ↦ w.rowOp L (a r) b (x r) z).prod := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [multiRowFinOp_succ, List.ofFn_succ, List.prod_cons, ih]
    rfl

end FiniteMultiRow

end VertexWeights

end VertexModel
