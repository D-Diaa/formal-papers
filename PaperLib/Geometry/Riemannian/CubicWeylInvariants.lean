/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CurvatureDecomposition

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases

/-!
# Pointwise Cubic Curvature Invariants and the Dimension-Five Weyl Syzygy

Pointwise multilinear-algebraic cubic curvature invariants `quadCubicA` and `quadCubicB` on
finite-dimensional real inner product spaces (`namespace LinearMap.BilinForm`), including
orthonormal-basis independence, Lichnerowicz contraction reductions, invariance under
constant-curvature Kulkarni–Nomizu shifts `W + (c / 2) • (g ⊙ g)` for trace-free curvature
tensors, and the six-index antisymmetrization proof of the dimension-`≤ 5` cubic Weyl syzygy
`quadCubicA W = 2 * quadCubicB W` under standard Lean axioms.

## Main declarations

* `LinearMap.BilinForm.quadCubicA`, `LinearMap.BilinForm.quadCubicB`,
  `LinearMap.BilinForm.quadCubicA_eq_sum`, `LinearMap.BilinForm.quadCubicB_eq_sum`.
* `LinearMap.BilinForm.sum_lichnerowicz_pair2`, `LinearMap.BilinForm.sum_lichnerowicz_pair3`.
* `LinearMap.BilinForm.quadCubicA_add_four_mul_quadCubicB_add_normSq_of_trace_free`.
* `LinearMap.BilinForm.quadCubicA_eq_two_mul_quadCubicB_of_finrank_le_five`.
-/

public section

open Function LinearMap.BilinForm Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LinearMap.BilinForm

section CubicInvariants

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem sum_lin_mul_lin_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f g : W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) (c : OrthonormalBasis κ ℝ W) :
    ∑ i, f (b i) * g (b i) = ∑ k, f (c k) * g (c k) := by
  classical
  have hb (i : ι) : b i = ∑ k, ⟪c k, b i⟫_ℝ • c k := (c.sum_repr' (b i)).symm
  have horth (k l : κ) : ∑ i, ⟪c k, b i⟫_ℝ * ⟪c l, b i⟫_ℝ = ⟪c k, c l⟫_ℝ := by
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (c k) (c l)
  calc ∑ i, f (b i) * g (b i)
      = ∑ k, ∑ l, f (c k) * g (c l) * ∑ i, ⟪c k, b i⟫_ℝ * ⟪c l, b i⟫_ℝ := by
          trans ∑ i, (∑ k, ⟪c k, b i⟫_ℝ * f (c k)) * (∑ l, ⟪c l, b i⟫_ℝ * g (c l))
          · exact Finset.sum_congr rfl fun i _ ↦ by
              conv_lhs => rw [hb i]; simp only [map_sum, map_smul, smul_eq_mul]
          · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)
    _ = ∑ k, f (c k) * g (c k) := by
          simp only [horth, orthonormal_iff_ite.mp c.orthonormal, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem sum6_swap_last {ι₁ ι₂ ι₃ ι₄ ι₅ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] [Fintype ι₅] [Fintype κ₁] [Fintype κ₂]
    (b₁ : ι₁ → W) (b₂ : ι₂ → W) (b₃ : ι₃ → W) (b₄ : ι₄ → W) (b₅ : ι₅ → W)
    (c₁ : OrthonormalBasis κ₁ ℝ W) (c₂ : OrthonormalBasis κ₂ ℝ W)
    (F : W → W → W → W → W → W → ℝ)
    (hF : ∀ v₁ v₂ v₃ v₄ v₅,
      ∃ f g : W →ₗ[ℝ] ℝ, ∃ h : ℝ, ∀ x, F v₁ v₂ v₃ v₄ v₅ x = f x * g x * h) :
    ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, ∑ i₅, ∑ k, F (b₁ i₁) (b₂ i₂) (b₃ i₃) (b₄ i₄) (b₅ i₅) (c₁ k) =
    ∑ k, ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, ∑ i₅, F (b₁ i₁) (b₂ i₂) (b₃ i₃) (b₄ i₄) (b₅ i₅) (c₂ k) := by
  have hinner :
      ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, ∑ i₅, ∑ k, F (b₁ i₁) (b₂ i₂) (b₃ i₃) (b₄ i₄) (b₅ i₅) (c₁ k) =
      ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, ∑ i₅, ∑ k, F (b₁ i₁) (b₂ i₂) (b₃ i₃) (b₄ i₄) (b₅ i₅) (c₂ k) :=
    Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦
      Finset.sum_congr rfl fun i₅ _ ↦ by
        obtain ⟨f, g, h, hEq⟩ := hF (b₁ i₁) (b₂ i₂) (b₃ i₃) (b₄ i₄) (b₅ i₅)
        simp_rw [hEq, ← Finset.sum_mul, sum_lin_mul_lin_eq f g c₁ c₂]
  rw [hinner]
  let e : (ι₁ × ι₂ × ι₃ × ι₄ × ι₅ × κ₂) ≃ (κ₂ × ι₁ × ι₂ × ι₃ × ι₄ × ι₅) :=
    { toFun := fun x ↦ (x.2.2.2.2.2, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1)
      invFun := fun x ↦ (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
    (fun x ↦ F (b₁ x.1) (b₂ x.2.1) (b₃ x.2.2.1) (b₄ x.2.2.2.1) (b₅ x.2.2.2.2.1) (c₂ x.2.2.2.2.2))
    (fun x ↦ F (b₁ x.2.1) (b₂ x.2.2.1) (b₃ x.2.2.2.1) (b₄ x.2.2.2.2.1) (b₅ x.2.2.2.2.2) (c₂ x.1))
    fun _ ↦ rfl

private theorem sum6_eq_sum_fin {ι : Type*} [Fintype ι] (F : (Fin 6 → ι) → ℝ) :
    ∑ a : Fin 6 → ι, F a = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, F ![i, j, k, l, p, q] := by
  let e₆ : (Fin 6 → ι) ≃ (ι × ι × ι × ι × ι × ι) :=
    { toFun := fun a ↦ (a 0, a 1, a 2, a 3, a 4, a 5)
      invFun := fun x ↦ ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2]
      left_inv := fun a ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e₆ F (fun x ↦ F (e₆.symm x)) fun a ↦ by simp]
  simp only [Fintype.sum_prod_type]; rfl

private theorem sum6_reindex {ι : Type*} [Fintype ι] (F G : (Fin 6 → ι) → ℝ)
    (perm : Equiv.Perm (Fin 6)) (h : ∀ a : Fin 6 → ι, F a = G (a ∘ perm)) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, F ![i, j, k, l, p, q]) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, G ![i, j, k, l, p, q] := by
  rw [← sum6_eq_sum_fin F, ← sum6_eq_sum_fin G]
  exact Fintype.sum_equiv
    { toFun := fun a ↦ a ∘ perm
      invFun := fun a ↦ a ∘ perm.symm
      left_inv := fun a ↦ funext fun i ↦ by simp
      right_inv := fun a ↦ funext fun i ↦ by simp } F G h

private theorem sum4_reindex {ι : Type*} [Fintype ι] (F G : (Fin 4 → ι) → ℝ)
    (perm : Equiv.Perm (Fin 4)) (h : ∀ a : Fin 4 → ι, F a = G (a ∘ perm)) :
    (∑ i, ∑ j, ∑ k, ∑ l, F ![i, j, k, l]) = ∑ i, ∑ j, ∑ k, ∑ l, G ![i, j, k, l] := by
  let e₄ : (Fin 4 → ι) ≃ (ι × ι × ι × ι) :=
    { toFun := fun a ↦ (a 0, a 1, a 2, a 3)
      invFun := fun x ↦ ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      left_inv := fun a ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have h1 (H : (Fin 4 → ι) → ℝ) : ∑ a : Fin 4 → ι, H a = ∑ i, ∑ j, ∑ k, ∑ l, H ![i, j, k, l] := by
    rw [Fintype.sum_equiv e₄ H (fun x ↦ H (e₄.symm x)) fun a ↦ by simp]
    simp only [Fintype.sum_prod_type]; rfl
  rw [← h1 F, ← h1 G]
  exact Fintype.sum_equiv
    { toFun := fun a ↦ a ∘ perm
      invFun := fun a ↦ a ∘ perm.symm
      left_inv := fun a ↦ funext fun i ↦ by simp
      right_inv := fun a ↦ funext fun i ↦ by simp } F G h

private def permCubicEval {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W)
    (σ : Equiv.Perm (Fin 6)) : ℝ :=
  (Equiv.Perm.sign σ : ℝ) *
    ∑ a : Fin 6 → ι,
      T (b (a 0)) (b (a 1)) (b (a (σ 0))) (b (a (σ 1))) *
      T (b (a 2)) (b (a 3)) (b (a (σ 2))) (b (a (σ 3))) *
      T (b (a 4)) (b (a 5)) (b (a (σ 4))) (b (a (σ 5)))

private theorem permCubicEval_mul_swap_left {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (h1 : ∀ u v w z, T u v w z = -T v u w z)
    (b : OrthonormalBasis ι ℝ W) (σ : Equiv.Perm (Fin 6))
    (u v : Fin 6) (huv : (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5)) :
    permCubicEval T b (Equiv.swap u v * σ) = permCubicEval T b σ := by
  dsimp only [permCubicEval]
  have hne : u ≠ v := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Int.cast_mul, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_one_mul]
  let τ : Equiv.Perm (Fin 6) := Equiv.swap u v
  have hsum : ∑ a : Fin 6 → ι,
        T (b (a 0)) (b (a 1)) (b (a ((τ * σ) 0))) (b (a ((τ * σ) 1))) *
        T (b (a 2)) (b (a 3)) (b (a ((τ * σ) 2))) (b (a ((τ * σ) 3))) *
        T (b (a 4)) (b (a 5)) (b (a ((τ * σ) 4))) (b (a ((τ * σ) 5))) =
      -∑ a : Fin 6 → ι,
        T (b (a 0)) (b (a 1)) (b (a (σ 0))) (b (a (σ 1))) *
        T (b (a 2)) (b (a 3)) (b (a (σ 2))) (b (a (σ 3))) *
        T (b (a 4)) (b (a 5)) (b (a (σ 4))) (b (a (σ 5))) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv
      { toFun := fun a ↦ a ∘ τ
        invFun := fun a ↦ a ∘ τ
        left_inv := fun a ↦ funext fun k ↦ by simp [τ]
        right_inv := fun a ↦ funext fun k ↦ by simp [τ] } _ _ fun a ↦ ?_
    change T (b (a 0)) (b (a 1)) (b (a (τ (σ 0)))) (b (a (τ (σ 1)))) *
        T (b (a 2)) (b (a 3)) (b (a (τ (σ 2)))) (b (a (τ (σ 3)))) *
        T (b (a 4)) (b (a 5)) (b (a (τ (σ 4)))) (b (a (τ (σ 5)))) =
      -(T (b (a (τ 0))) (b (a (τ 1))) (b (a (τ (σ 0)))) (b (a (τ (σ 1)))) *
        T (b (a (τ 2))) (b (a (τ 3))) (b (a (τ (σ 2)))) (b (a (τ (σ 3)))) *
        T (b (a (τ 4))) (b (a (τ 5))) (b (a (τ (σ 4)))) (b (a (τ (σ 5)))))
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hτ : τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2 ∧ τ 3 = 3 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
      rw [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2, h1 (b (a 1))]; ring
    · have hτ : τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 3 ∧ τ 3 = 2 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
      rw [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2, h1 (b (a 3))]; ring
    · have hτ : τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2 ∧ τ 3 = 3 ∧ τ 4 = 5 ∧ τ 5 = 4 := by decide
      rw [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2, h1 (b (a 5))]; ring
  rw [hsum]; ring

private theorem permCubicEval_mul_swap_right {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (b : OrthonormalBasis ι ℝ W) (σ : Equiv.Perm (Fin 6))
    (u v : Fin 6) (huv : (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5)) :
    permCubicEval T b (σ * Equiv.swap u v) = permCubicEval T b σ := by
  dsimp only [permCubicEval]
  have hne : u ≠ v := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Int.cast_mul, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, mul_neg_one]
  let τ : Equiv.Perm (Fin 6) := Equiv.swap u v
  have hsum : ∑ a : Fin 6 → ι,
        T (b (a 0)) (b (a 1)) (b (a ((σ * τ) 0))) (b (a ((σ * τ) 1))) *
        T (b (a 2)) (b (a 3)) (b (a ((σ * τ) 2))) (b (a ((σ * τ) 3))) *
        T (b (a 4)) (b (a 5)) (b (a ((σ * τ) 4))) (b (a ((σ * τ) 5))) =
      -∑ a : Fin 6 → ι,
        T (b (a 0)) (b (a 1)) (b (a (σ 0))) (b (a (σ 1))) *
        T (b (a 2)) (b (a 3)) (b (a (σ 2))) (b (a (σ 3))) *
        T (b (a 4)) (b (a 5)) (b (a (σ 4))) (b (a (σ 5))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Equiv.Perm.mul_apply]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hτ : τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2 ∧ τ 3 = 3 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
      rw [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2,
        h2 (b (a 0)) (b (a 1)) (b (a (σ 1)))]; ring
    · have hτ : τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 3 ∧ τ 3 = 2 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
      rw [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2,
        h2 (b (a 2)) (b (a 3)) (b (a (σ 3)))]; ring
    · have hτ : τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2 ∧ τ 3 = 3 ∧ τ 4 = 5 ∧ τ 5 = 4 := by decide
      rw [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2,
        h2 (b (a 4)) (b (a 5)) (b (a (σ 5)))]; ring
  rw [hsum]; ring

private def pairSwapElem (g : Bool × Bool × Bool) : Equiv.Perm (Fin 6) :=
  (if g.1 then Equiv.swap (0 : Fin 6) 1 else 1) *
    ((if g.2.1 then Equiv.swap (2 : Fin 6) 3 else 1) *
      (if g.2.2 then Equiv.swap (4 : Fin 6) 5 else 1))

private theorem permCubicEval_pairSwap_left {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (h1 : ∀ u v w z, T u v w z = -T v u w z)
    (b : OrthonormalBasis ι ℝ W) (g : Bool × Bool × Bool) (σ : Equiv.Perm (Fin 6)) :
    permCubicEval T b (pairSwapElem g * σ) = permCubicEval T b σ := by
  rcases g with ⟨g1, g2, g3⟩; simp only [pairSwapElem, mul_assoc]
  have h01 (τ) := permCubicEval_mul_swap_left T h1 b τ 0 1 (Or.inl ⟨rfl, rfl⟩)
  have h23 (τ) := permCubicEval_mul_swap_left T h1 b τ 2 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h45 (τ) := permCubicEval_mul_swap_left T h1 b τ 4 5 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  cases g1 <;> cases g2 <;> cases g3 <;>
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, h01, h23, h45]

private theorem permCubicEval_pairSwap_right {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (b : OrthonormalBasis ι ℝ W) (g : Bool × Bool × Bool) (σ : Equiv.Perm (Fin 6)) :
    permCubicEval T b (σ * pairSwapElem g) = permCubicEval T b σ := by
  rcases g with ⟨g1, g2, g3⟩; simp only [pairSwapElem, ← mul_assoc]
  have h01 (τ) := permCubicEval_mul_swap_right T h2 b τ 0 1 (Or.inl ⟨rfl, rfl⟩)
  have h23 (τ) := permCubicEval_mul_swap_right T h2 b τ 2 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h45 (τ) := permCubicEval_mul_swap_right T h2 b τ 4 5 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  cases g1 <;> cases g2 <;> cases g3 <;>
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, h01, h23, h45]

private theorem permCubicEval_eq_zero_of_hit_block {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h1 : ∀ u v w z, T u v w z = -T v u w z) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (b : OrthonormalBasis ι ℝ W) (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (σ : Equiv.Perm (Fin 6))
    (hhit : (σ 0).1 / 2 = 0 ∨ (σ 1).1 / 2 = 0 ∨ (σ 2).1 / 2 = 1 ∨
            (σ 3).1 / 2 = 1 ∨ (σ 4).1 / 2 = 2 ∨ (σ 5).1 / 2 = 2) :
    permCubicEval T b σ = 0 := by
  have htr4 (x y : W) :
      (∑ m, T (b m) x (b m) y = 0) ∧ (∑ m, T (b m) x y (b m) = 0) ∧
      (∑ m, T x (b m) (b m) y = 0) ∧ (∑ m, T x (b m) y (b m) = 0) := by
    refine ⟨?_, htr x y, ?_, ?_⟩
    · simpa only [h2 (b _) x y (b _), Finset.sum_neg_distrib, neg_eq_zero] using htr x y
    · have h' : ∑ m, T x (b m) (b m) y = ∑ m, T (b m) x y (b m) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [h1 x (b m), h2 (b m) x (b m) y]; ring
      rw [h', htr x y]
    · simpa only [h1 (b _) x y (b _), Finset.sum_neg_distrib, neg_eq_zero] using htr x y
  have hsplit (k : Fin 6) (F : (Fin 6 → ι) → ℝ)
      (hzero : ∀ a : Fin 6 → ι, ∑ m : ι, F (Function.update a k m) = 0) :
      ∑ a : Fin 6 → ι, F a = 0 := by
    classical
    let e : (Fin 6 → ι) ≃ (ι × ({j : Fin 6 // j ≠ k} → ι)) :=
      { toFun := fun a ↦ (a k, fun j ↦ a j.1)
        invFun := fun p j ↦ if h : j = k then p.1 else p.2 ⟨j, h⟩
        left_inv := fun a ↦ funext fun j ↦ by by_cases h : j = k <;> simp [h]
        right_inv := fun p ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
    rw [Fintype.sum_equiv e F (fun p ↦ F (e.symm p)) fun a ↦ by simp, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    let j₀ : {j : Fin 6 // j ≠ k} :=
      ⟨if k = 0 then 1 else 0, by fin_cases k <;> decide⟩
    let a₀ : Fin 6 → ι := fun j ↦ if h : j = k then g j₀ else g ⟨j, h⟩
    have hEq (m : ι) : e.symm (m, g) = Function.update a₀ k m := by
      ext j; by_cases h : j = k <;> simp [e, a₀, h]
    simp_rw [hEq]; exact hzero a₀
  dsimp only [permCubicEval]
  suffices hsum : ∑ a : Fin 6 → ι,
      T (b (a 0)) (b (a 1)) (b (a (σ 0))) (b (a (σ 1))) *
      T (b (a 2)) (b (a 3)) (b (a (σ 2))) (b (a (σ 3))) *
      T (b (a 4)) (b (a 5)) (b (a (σ 4))) (b (a (σ 5))) = 0 by rw [hsum, mul_zero]
  have hblk (p q r₁ r₂ r₃ r₄ : Fin 6) (hpq : p ≠ q)
      (hdisj : ∀ j ∈ ({r₁, r₂, r₃, r₄} : Finset (Fin 6)), j ≠ p ∧ j ≠ q)
      (k : Fin 6) (hk : k = p ∨ k = q) (hσk : σ p = k ∨ σ q = k)
      (hrew : ∀ a : Fin 6 → ι,
        T (b (a 0)) (b (a 1)) (b (a (σ 0))) (b (a (σ 1))) *
        T (b (a 2)) (b (a 3)) (b (a (σ 2))) (b (a (σ 3))) *
        T (b (a 4)) (b (a 5)) (b (a (σ 4))) (b (a (σ 5))) =
        T (b (a p)) (b (a q)) (b (a (σ p))) (b (a (σ q))) *
        (T (b (a r₁)) (b (a r₂)) (b (a (σ r₁))) (b (a (σ r₂))) *
         T (b (a r₃)) (b (a r₄)) (b (a (σ r₃))) (b (a (σ r₄))))) :
      ∑ a : Fin 6 → ι,
        T (b (a 0)) (b (a 1)) (b (a (σ 0))) (b (a (σ 1))) *
        T (b (a 2)) (b (a 3)) (b (a (σ 2))) (b (a (σ 3))) *
        T (b (a 4)) (b (a 5)) (b (a (σ 4))) (b (a (σ 5))) = 0 := by
    classical
    simp_rw [hrew]; refine hsplit k _ fun a ↦ ?_
    have hne_k (j : Fin 6) (hj : j ∈ ({r₁, r₂, r₃, r₄} : Finset (Fin 6))) : j ≠ k := by
      have ⟨hjp, hjq⟩ := hdisj j hj; rcases hk with rfl | rfl <;> assumption
    have hσne_k (j : Fin 6) (hj : j ∈ ({r₁, r₂, r₃, r₄} : Finset (Fin 6))) : σ j ≠ k := by
      have ⟨hjp, hjq⟩ := hdisj j hj
      intro h; rcases hσk with hp' | hq'
      · exact hjp (σ.injective (h.trans hp'.symm))
      · exact hjq (σ.injective (h.trans hq'.symm))
    simp only [Function.update_of_ne (hne_k r₁ (by simp)),
      Function.update_of_ne (hne_k r₂ (by simp)), Function.update_of_ne (hne_k r₃ (by simp)),
      Function.update_of_ne (hne_k r₄ (by simp)), Function.update_of_ne (hσne_k r₁ (by simp)),
      Function.update_of_ne (hσne_k r₂ (by simp)), Function.update_of_ne (hσne_k r₃ (by simp)),
      Function.update_of_ne (hσne_k r₄ (by simp)), ← Finset.sum_mul]
    suffices hfac : ∑ m : ι, T (b (Function.update a k m p)) (b (Function.update a k m q))
        (b (Function.update a k m (σ p))) (b (Function.update a k m (σ q))) = 0 by
      rw [hfac, zero_mul]
    rcases hk with rfl | rfl <;> rcases hσk with hσ | hσ
    · have hσq : σ q ≠ k := fun h ↦ hpq (σ.injective (hσ.trans h.symm))
      simp only [hσ, Function.update_self, Function.update_of_ne hpq.symm,
        Function.update_of_ne hσq]; exact (htr4 _ _).1
    · have hσp : σ k ≠ k := fun h ↦ hpq (σ.injective (h.trans hσ.symm))
      simp only [hσ, Function.update_self, Function.update_of_ne hpq.symm,
        Function.update_of_ne hσp]; exact (htr4 _ _).2.1
    · have hσq : σ k ≠ k := fun h ↦ hpq (σ.injective (hσ.trans h.symm))
      simp only [hσ, Function.update_self, Function.update_of_ne hpq,
        Function.update_of_ne hσq]; exact (htr4 _ _).2.2.1
    · have hσp : σ p ≠ k := fun h ↦ hpq (σ.injective (h.trans hσ.symm))
      simp only [hσ, Function.update_self, Function.update_of_ne hpq,
        Function.update_of_ne hσp]; exact (htr4 _ _).2.2.2
  have hdiv0 : ∀ x : Fin 6, x.1 / 2 = 0 → x = 0 ∨ x = 1 := by decide
  have hdiv1 : ∀ x : Fin 6, x.1 / 2 = 1 → x = 2 ∨ x = 3 := by decide
  have hdiv2 : ∀ x : Fin 6, x.1 / 2 = 2 → x = 4 ∨ x = 5 := by decide
  rcases hhit with h | h | h | h | h | h
  · exact hblk 0 1 2 3 4 5 (by decide) (by decide) (σ 0) (hdiv0 _ h) (Or.inl rfl) fun _ ↦ by ring
  · exact hblk 0 1 2 3 4 5 (by decide) (by decide) (σ 1) (hdiv0 _ h) (Or.inr rfl) fun _ ↦ by ring
  · exact hblk 2 3 0 1 4 5 (by decide) (by decide) (σ 2) (hdiv1 _ h) (Or.inl rfl) fun _ ↦ by ring
  · exact hblk 2 3 0 1 4 5 (by decide) (by decide) (σ 3) (hdiv1 _ h) (Or.inr rfl) fun _ ↦ by ring
  · exact hblk 4 5 0 1 2 3 (by decide) (by decide) (σ 4) (hdiv2 _ h) (Or.inl rfl) fun _ ↦ by ring
  · exact hblk 4 5 0 1 2 3 (by decide) (by decide) (σ 5) (hdiv2 _ h) (Or.inr rfl) fun _ ↦ by ring

variable [FiniteDimensional ℝ W]

/-- First cubic curvature invariant of a quadrilinear form `T` on `W`:
`A(T) = ∑_{i,j,k,l,p,q} T(e_i, e_j, e_k, e_l) T(e_k, e_l, e_p, e_q) T(e_p, e_q, e_i, e_j)`. -/
def quadCubicA (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
    T (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)
      (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W l) *
    T (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W l)
      (stdOrthonormalBasis ℝ W p) (stdOrthonormalBasis ℝ W q) *
    T (stdOrthonormalBasis ℝ W p) (stdOrthonormalBasis ℝ W q)
      (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)

/-- Unfolding identity for `quadCubicA` in the standard orthonormal basis. -/
theorem quadCubicA_def (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadCubicA T =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)
          (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W l) *
        T (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W l)
          (stdOrthonormalBasis ℝ W p) (stdOrthonormalBasis ℝ W q) *
        T (stdOrthonormalBasis ℝ W p) (stdOrthonormalBasis ℝ W q)
          (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j) := (rfl)

/-- Second cubic curvature invariant of a quadrilinear form `T` on `W`:
`B(T) = ∑_{i,j,k,l,p,q} T(e_i, e_p, e_j, e_q) T(e_k, e_p, e_l, e_q) T(e_i, e_k, e_j, e_l)`. -/
def quadCubicB (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
    T (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W p)
      (stdOrthonormalBasis ℝ W j) (stdOrthonormalBasis ℝ W q) *
    T (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W p)
      (stdOrthonormalBasis ℝ W l) (stdOrthonormalBasis ℝ W q) *
    T (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W k)
      (stdOrthonormalBasis ℝ W j) (stdOrthonormalBasis ℝ W l)

/-- Unfolding identity for `quadCubicB` in the standard orthonormal basis. -/
theorem quadCubicB_def (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadCubicB T =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W p)
          (stdOrthonormalBasis ℝ W j) (stdOrthonormalBasis ℝ W q) *
        T (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W p)
          (stdOrthonormalBasis ℝ W l) (stdOrthonormalBasis ℝ W q) *
        T (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W k)
          (stdOrthonormalBasis ℝ W j) (stdOrthonormalBasis ℝ W l) := (rfl)

@[simp, grind =] theorem quadCubicA_zero :
    quadCubicA (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by simp [quadCubicA_def]

@[simp, grind =] theorem quadCubicB_zero :
    quadCubicB (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by simp [quadCubicB_def]

@[simp, grind =] theorem quadCubicA_smul (c : ℝ) (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadCubicA (c • T) = c ^ 3 * quadCubicA T := by
  simp only [quadCubicA_def, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem quadCubicB_smul (c : ℝ) (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadCubicB (c • T) = c ^ 3 * quadCubicB T := by
  simp only [quadCubicB_def, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthonormal-basis independence of `quadCubicA`. -/
theorem quadCubicA_eq_sum {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) :
    quadCubicA T =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b j) (b k) (b l) * T (b k) (b l) (b p) (b q) * T (b p) (b q) (b i) (b j) := by
  let e := stdOrthonormalBasis ℝ W
  rw [quadCubicA_def]
  exact (sum6_swap_last e e e e e e b (fun i j k l p q ↦ T i j k l * T k l p q * T p q i j)
      (fun i j k l p ↦ ⟨T k l p, ((T p).flip i).flip j, T i j k l, fun q ↦ by
        simp only [LinearMap.flip_apply]; ring⟩)).trans <|
    (sum6_swap_last b e e e e e b (fun q i j k l p ↦ T i j k l * T k l p q * T p q i j)
      (fun q i j k l ↦ ⟨(T k l).flip q, ((T.flip q).flip i).flip j, T i j k l, fun p ↦ by
        simp only [LinearMap.flip_apply]; ring⟩)).trans <|
    (sum6_swap_last b b e e e e b (fun p q i j k l ↦ T i j k l * T k l p q * T p q i j)
      (fun p q i j k ↦ ⟨T i j k, ((T k).flip p).flip q, T p q i j, fun l ↦ by
        simp only [LinearMap.flip_apply]⟩)).trans <|
    (sum6_swap_last b b b e e e b (fun l p q i j k ↦ T i j k l * T k l p q * T p q i j)
      (fun l p q i j ↦ ⟨(T i j).flip l, ((T.flip l).flip p).flip q, T p q i j, fun k ↦ by
        simp only [LinearMap.flip_apply]⟩)).trans <|
    (sum6_swap_last b b b b e e b (fun k l p q i j ↦ T i j k l * T k l p q * T p q i j)
      (fun k l p q i ↦ ⟨((T i).flip k).flip l, T p q i, T k l p q, fun j ↦ by
        simp only [LinearMap.flip_apply]; ring⟩)).trans
    (sum6_swap_last b b b b b e b (fun j k l p q i ↦ T i j k l * T k l p q * T p q i j)
      (fun j k l p q ↦ ⟨((T.flip j).flip k).flip l, (T p q).flip j, T k l p q, fun i ↦ by
        simp only [LinearMap.flip_apply]; ring⟩))

/-- Orthonormal-basis independence of `quadCubicB`. -/
theorem quadCubicB_eq_sum {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) :
    quadCubicB T =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b p) (b j) (b q) * T (b k) (b p) (b l) (b q) * T (b i) (b k) (b j) (b l) := by
  let e := stdOrthonormalBasis ℝ W
  rw [quadCubicB_def]
  exact (sum6_swap_last e e e e e e b (fun i j k l p q ↦ T i p j q * T k p l q * T i k j l)
      (fun i j k l p ↦ ⟨T i p j, T k p l, T i k j l, fun _ ↦ rfl⟩)).trans <|
    (sum6_swap_last b e e e e e b (fun q i j k l p ↦ T i p j q * T k p l q * T i k j l)
      (fun q i j k l ↦ ⟨((T i).flip j).flip q, ((T k).flip l).flip q, T i k j l, fun p ↦ by
        simp only [LinearMap.flip_apply]⟩)).trans <|
    (sum6_swap_last b b e e e e b (fun p q i j k l ↦ T i p j q * T k p l q * T i k j l)
      (fun p q i j k ↦ ⟨(T k p).flip q, T i k j, T i p j q, fun l ↦ by
        simp only [LinearMap.flip_apply]; ring⟩)).trans <|
    (sum6_swap_last b b b e e e b (fun l p q i j k ↦ T i p j q * T k p l q * T i k j l)
      (fun l p q i j ↦ ⟨((T.flip p).flip l).flip q, ((T i).flip j).flip l, T i p j q, fun k ↦ by
        simp only [LinearMap.flip_apply]; ring⟩)).trans <|
    (sum6_swap_last b b b b e e b (fun k l p q i j ↦ T i p j q * T k p l q * T i k j l)
      (fun k l p q i ↦ ⟨(T i p).flip q, (T i k).flip l, T k p l q, fun j ↦ by
        simp only [LinearMap.flip_apply]; ring⟩)).trans
    (sum6_swap_last b b b b b e b (fun j k l p q i ↦ T i p j q * T k p l q * T i k j l)
      (fun j k l p q ↦ ⟨((T.flip p).flip j).flip q, ((T.flip k).flip j).flip l, T k p l q,
        fun i ↦ by simp only [LinearMap.flip_apply]; ring⟩))

/-- **First Lichnerowicz contraction reduction**: for any algebraic curvature tensor `T`,
`2 ∑_{i,j,k,l,m,u} T(e_i,e_j,e_k,e_l) T(e_m,e_i,e_j,e_u) T(e_u,e_m,e_k,e_l) = A(T)`. -/
theorem sum_lichnerowicz_pair2 {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h1 : ∀ u v w z, T u v w z = -T v u w z) (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    (b : OrthonormalBasis ι ℝ W) :
    2 * ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        T (b i) (b j) (b k) (b l) * T (b m) (b i) (b j) (b u) * T (b u) (b m) (b k) (b l) =
      quadCubicA T := by
  let S : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
    T (b i) (b j) (b k) (b l) * T (b m) (b i) (b j) (b u) * T (b u) (b m) (b k) (b l)
  have hS_eq : S = ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
      T (b i) (b j) (b k) (b l) * T (b j) (b m) (b i) (b u) * T (b u) (b m) (b k) (b l) := by
    dsimp only [S]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        rw [h1 (b i) (b j), h1 (b m) (b i)]; ring
  have hA_eq : -quadCubicA T = ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
      T (b i) (b j) (b k) (b l) * T (b i) (b j) (b m) (b u) * T (b u) (b m) (b k) (b l) := by
    rw [quadCubicA_eq_sum T b]; simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        rw [hswap (b k) (b l) (b m) (b u), hswap (b m) (b u) (b i) (b j), h1 (b u) (b m)]; ring
  have hsum : S + (-quadCubicA T) + S = 0 := by
    conv_lhs => arg 1; arg 2; rw [hA_eq]
    conv_lhs => arg 2; rw [hS_eq]
    dsimp only [S]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun u _ ↦ by
        linear_combination T (b i) (b j) (b k) (b l) * T (b u) (b m) (b k) (b l) *
          hcyc (b m) (b i) (b j) (b u)
  linarith

/-- **Second Lichnerowicz contraction reduction**: for any algebraic curvature tensor `T`,
`∑_{i,j,k,l,m,u} T(e_i,e_j,e_k,e_l) T(e_m,e_i,e_k,e_u) T(e_j,e_m,e_u,e_l) = B(T)`. -/
theorem sum_lichnerowicz_pair3 {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h1 : ∀ u v w z, T u v w z = -T v u w z) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        T (b i) (b j) (b k) (b l) * T (b m) (b i) (b k) (b u) * T (b j) (b m) (b u) (b l) =
      quadCubicB T := by
  rw [quadCubicB_eq_sum T b]
  refine sum6_reindex
    (fun a ↦ T (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) *
      T (b (a 4)) (b (a 0)) (b (a 2)) (b (a 5)) * T (b (a 1)) (b (a 4)) (b (a 5)) (b (a 3)))
    (fun a ↦ T (b (a 0)) (b (a 4)) (b (a 1)) (b (a 5)) *
      T (b (a 2)) (b (a 4)) (b (a 3)) (b (a 5)) * T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
    (Equiv.swap 1 2) fun a ↦ ?_
  have hπ : (Equiv.swap (1 : Fin 6) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 6) 2) 1 = 2 ∧
      (Equiv.swap (1 : Fin 6) 2) 2 = 1 ∧ (Equiv.swap (1 : Fin 6) 2) 3 = 3 ∧
      (Equiv.swap (1 : Fin 6) 2) 4 = 4 ∧ (Equiv.swap (1 : Fin 6) 2) 5 = 5 := by decide
  simp only [Function.comp_apply, hπ]
  rw [h1 (b (a 4)) (b (a 0)), h2 (b (a 1)) (b (a 4)) (b (a 5)) (b (a 3))]; ring

private theorem two_mul_sum_cross_eq_normSq {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h1 : ∀ u v w z, T u v w z = -T v u w z) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    (b : OrthonormalBasis ι ℝ W) :
    2 * ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b l) (b j) (b k) * T (b i) (b k) (b j) (b l) =
      quadHilbertSchmidtNormSq T := by
  let U : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b l) (b j) (b k) * T (b i) (b k) (b j) (b l)
  have hU_eq : U = ∑ i, ∑ j, ∑ k, ∑ l, T (b j) (b i) (b l) (b k) * T (b i) (b k) (b j) (b l) := by
    refine sum4_reindex
      (fun a ↦ T (b (a 0)) (b (a 3)) (b (a 1)) (b (a 2)) *
        T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (fun a ↦ T (b (a 1)) (b (a 0)) (b (a 3)) (b (a 2)) *
        T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (Equiv.swap 1 3) fun a ↦ ?_
    have hπ : (Equiv.swap (1 : Fin 4) 3) 0 = 0 ∧ (Equiv.swap (1 : Fin 4) 3) 1 = 3 ∧
        (Equiv.swap (1 : Fin 4) 3) 2 = 2 ∧ (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
    simp only [Function.comp_apply, hπ]
    rw [h1 (b (a 3)) (b (a 0)), h2 (b (a 0)) (b (a 3)) (b (a 1)),
      h2 (b (a 0)) (b (a 2)) (b (a 3))]; ring
  have hN_eq : -quadHilbertSchmidtNormSq T =
      ∑ i, ∑ j, ∑ k, ∑ l, T (b l) (b j) (b i) (b k) * T (b i) (b k) (b j) (b l) := by
    rw [quadHilbertSchmidtNormSq_eq_sum T b]; simp_rw [← Finset.sum_neg_distrib]
    refine sum4_reindex
      (fun a ↦ -(T (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) ^ 2))
      (fun a ↦ T (b (a 3)) (b (a 1)) (b (a 0)) (b (a 2)) *
        T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (Equiv.swap 1 2) fun a ↦ ?_
    have hπ : (Equiv.swap (1 : Fin 4) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 4) 2) 1 = 2 ∧
        (Equiv.swap (1 : Fin 4) 2) 2 = 1 ∧ (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
    simp only [Function.comp_apply, hπ]
    rw [h1 (b (a 3)) (b (a 2)), hswap (b (a 2)) (b (a 3)) (b (a 0)) (b (a 1))]; ring
  have hsum : U + (-quadHilbertSchmidtNormSq T) + U = 0 := by
    conv_lhs => arg 1; arg 2; rw [hN_eq]
    conv_lhs => arg 2; rw [hU_eq]
    dsimp only [U]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        linear_combination T (b i) (b k) (b j) (b l) * hcyc (b i) (b l) (b j) (b k)
  linarith

private theorem trilin_expand {M : Type*} [AddCommMonoid M] [Module ℝ M] (F : M → M → M → ℝ)
    (h1a : ∀ x₁ x₂ y z, F (x₁ + x₂) y z = F x₁ y z + F x₂ y z)
    (h2a : ∀ x y₁ y₂ z, F x (y₁ + y₂) z = F x y₁ z + F x y₂ z)
    (h3a : ∀ x y z₁ z₂, F x y (z₁ + z₂) = F x y z₁ + F x y z₂)
    (h1s : ∀ r x y z, F (r • x) y z = r * F x y z)
    (h2s : ∀ r x y z, F x (r • y) z = r * F x y z)
    (h3s : ∀ r x y z, F x y (r • z) = r * F x y z) (X Y : M) (r : ℝ) :
    F (X + r • Y) (X + r • Y) (X + r • Y) =
      F X X X + r * (F X X Y + F X Y X + F Y X X) +
      r ^ 2 * (F X Y Y + F Y X Y + F Y Y X) + r ^ 3 * F Y Y Y := by
  rw [h1a, h2a, h2a, h3a, h3a, h3a, h3a, h1s, h1s, h1s, h1s, h2s, h2s, h2s, h2s,
    h3s, h3s, h3s, h3s]; ring

private theorem shift_quadCubicA_and_normSq
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h1 : ∀ u v w z, T u v w z = -T v u w z) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (htr : ∀ u v, ∑ k, T (stdOrthonormalBasis ℝ W k) u v (stdOrthonormalBasis ℝ W k) = 0)
    (c : ℝ) :
    let G : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • kulkarniNomizu (innerₗ W) (innerₗ W)
    let n : ℝ := (Module.finrank ℝ W : ℝ)
    quadHilbertSchmidtNormSq (T + c • G) = quadHilbertSchmidtNormSq T + 2 * n * (n - 1) * c ^ 2 ∧
    quadCubicA (T + c • G) =
      quadCubicA T - 6 * c * quadHilbertSchmidtNormSq T - 4 * n * (n - 1) * c ^ 3 := by
  intro G n
  classical
  let b := stdOrthonormalBasis ℝ W
  have hG_eval (i j k l : Fin (Module.finrank ℝ W)) :
      G (b i) (b j) (b k) (b l) =
        (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
          (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
    simp only [G, LinearMap.smul_apply, kulkarniNomizu_apply, innerₗ_apply_apply, smul_eq_mul,
      orthonormal_iff_ite.mp b.orthonormal]; ring
  have hG1 : ∀ u v w z, G u v w z = -G v u w z := fun u v w z ↦ by
    simp only [G, LinearMap.smul_apply, smul_eq_mul]; rw [kulkarniNomizu_antisymm_first]; ring
  have hGswap : ∀ u v w z, G u v w z = G w z u v := fun u v w z ↦ by
    simp only [G, LinearMap.smul_apply, smul_eq_mul]
    rw [(isSymm_iff.mpr isSymm_inner).kulkarniNomizu_swap_pairs (isSymm_iff.mpr isSymm_inner)]
  have hG_contract (X : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
      (hX1 : ∀ u v w z, X u v w z = -X v u w z) (k l i j : Fin (Module.finrank ℝ W)) :
      ∑ p, ∑ q, G (b k) (b l) (b p) (b q) * X (b p) (b q) (b i) (b j) =
        -2 * X (b k) (b l) (b i) (b j) := by
    simp only [hG_eval, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [hX1 (b l) (b k)]; ring
  have hG_norm : quadHilbertSchmidtNormSq G = 2 * n * (n - 1) := by
    rw [show G = (1 / 2 : ℝ) • kulkarniNomizu (innerₗ W) (innerₗ W) from rfl,
      quadHilbertSchmidtNormSq_smul, quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ_self]; ring
  have hTG_orth : quadHilbertSchmidtInner T G = 0 := by
    rw [show G = (1 / 2 : ℝ) • kulkarniNomizu (innerₗ W) (innerₗ W) from rfl,
      quadHilbertSchmidtInner_smul_right,
      quadHilbertSchmidtInner_kulkarniNomizu_innerₗ_eq_zero h1 h2 htr (innerₗ W), mul_zero]
  have hNorm : quadHilbertSchmidtNormSq (T + c • G) =
      quadHilbertSchmidtNormSq T + 2 * n * (n - 1) * c ^ 2 := by
    have hCG : quadHilbertSchmidtInner (c • G) T = 0 := by
      rw [quadHilbertSchmidtInner_smul_left, quadHilbertSchmidtInner_comm G T, hTG_orth, mul_zero]
    rw [quadHilbertSchmidtNormSq_def, quadHilbertSchmidtInner_add_left,
      quadHilbertSchmidtInner_add_right, quadHilbertSchmidtInner_add_right,
      quadHilbertSchmidtInner_smul_right, hCG, hTG_orth,
      quadHilbertSchmidtInner_smul_left, quadHilbertSchmidtInner_smul_right,
      ← quadHilbertSchmidtNormSq_def, ← quadHilbertSchmidtNormSq_def, hG_norm]; ring
  let A3 (X Y Z : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ℝ :=
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      X (b i) (b j) (b k) (b l) * Y (b k) (b l) (b p) (b q) * Z (b p) (b q) (b i) (b j)
  have hA3_cyc (X Y Z) : A3 X Y Z = A3 Y Z X := by
    refine sum6_reindex
      (fun a ↦ X (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) *
        Y (b (a 2)) (b (a 3)) (b (a 4)) (b (a 5)) * Z (b (a 4)) (b (a 5)) (b (a 0)) (b (a 1)))
      (fun a ↦ Y (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) *
        Z (b (a 2)) (b (a 3)) (b (a 4)) (b (a 5)) * X (b (a 4)) (b (a 5)) (b (a 0)) (b (a 1)))
      (Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide)) fun a ↦ ?_
    have hπ : (Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide) : Equiv.Perm (Fin 6)) 0 = 2 ∧
        (Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide) : Equiv.Perm (Fin 6)) 1 = 3 ∧
        (Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide) : Equiv.Perm (Fin 6)) 2 = 4 ∧
        (Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide) : Equiv.Perm (Fin 6)) 3 = 5 ∧
        (Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide) : Equiv.Perm (Fin 6)) 4 = 0 ∧
        (Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide) : Equiv.Perm (Fin 6)) 5 = 1 := by
      decide
    simp only [Function.comp_apply, hπ]; ring
  have hA3_eval (X Z : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
      (hZ1 : ∀ u v w z, Z u v w z = -Z v u w z) (hZswap : ∀ u v w z, Z u v w z = Z w z u v) :
      A3 X G Z = -2 * quadHilbertSchmidtInner X Z := by
    calc A3 X G Z
        = ∑ i, ∑ j, ∑ k, ∑ l, X (b i) (b j) (b k) (b l) *
            ∑ p, ∑ q, G (b k) (b l) (b p) (b q) * Z (b p) (b q) (b i) (b j) := by
          dsimp only [A3]; simp_rw [Finset.mul_sum, mul_assoc]
      _ = -2 * quadHilbertSchmidtInner X Z := by
          simp_rw [hG_contract Z hZ1, quadHilbertSchmidtInner_eq_sum X Z b, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [hZswap (b _) (b _) (b _) (b _)]; ring
  have h6eq {f g : Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ W) →
      Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ W) →
      Fin (Module.finrank ℝ W) → ℝ} (h : ∀ i j k l p q, f i j k l p q = g i j k l p q) :
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, f i j k l p q) =
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, g i j k l p q :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ h i j k l p q
  have hA3_add1 (X₁ X₂ Y Z) : A3 (X₁ + X₂) Y Z = A3 X₁ Y Z + A3 X₂ Y Z := by
    dsimp only [A3]; simp_rw [← Finset.sum_add_distrib]
    exact h6eq fun _ _ _ _ _ _ ↦ by simp only [LinearMap.add_apply]; ring
  have hA3_smul1 (r : ℝ) (X Y Z) : A3 (r • X) Y Z = r * A3 X Y Z := by
    dsimp only [A3]; simp_rw [Finset.mul_sum]
    exact h6eq fun _ _ _ _ _ _ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul]; ring
  have h4' : A3 T G G = 0 := by rw [hA3_eval T G hG1 hGswap, hTG_orth, mul_zero]
  have htril := trilin_expand A3 hA3_add1
    (fun X Y₁ Y₂ Z ↦ by rw [hA3_cyc X (Y₁ + Y₂) Z, hA3_add1, ← hA3_cyc X Y₁ Z, ← hA3_cyc X Y₂ Z])
    (fun X Y Z₁ Z₂ ↦ by rw [hA3_cyc X Y (Z₁ + Z₂), hA3_cyc Y (Z₁ + Z₂) X, hA3_add1,
      ← hA3_cyc Y Z₁ X, ← hA3_cyc X Y Z₁, ← hA3_cyc Y Z₂ X, ← hA3_cyc X Y Z₂])
    hA3_smul1 (fun r X Y Z ↦ by rw [hA3_cyc X (r • Y) Z, hA3_smul1, ← hA3_cyc X Y Z])
    (fun r X Y Z ↦ by rw [hA3_cyc X Y (r • Z), hA3_cyc Y (r • Z) X, hA3_smul1,
      ← hA3_cyc Y Z X, ← hA3_cyc X Y Z]) T G c
  refine ⟨hNorm, ?_⟩
  rw [quadCubicA_eq_sum _ b, show (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      (T + c • G) (b i) (b j) (b k) (b l) * (T + c • G) (b k) (b l) (b p) (b q) *
        (T + c • G) (b p) (b q) (b i) (b j)) = A3 (T + c • G) (T + c • G) (T + c • G) from rfl,
    htril, show A3 T T T = quadCubicA T from (quadCubicA_eq_sum T b).symm,
    show A3 T T G = -2 * quadHilbertSchmidtNormSq T from by
      rw [hA3_cyc T T G, hA3_eval T T h1 hswap, quadHilbertSchmidtNormSq_def],
    show A3 T G T = -2 * quadHilbertSchmidtNormSq T from by
      rw [hA3_eval T T h1 hswap, quadHilbertSchmidtNormSq_def],
    show A3 G T T = -2 * quadHilbertSchmidtNormSq T from by
      rw [hA3_cyc G T T, hA3_cyc T T G, hA3_eval T T h1 hswap, quadHilbertSchmidtNormSq_def],
    show A3 G G T = 0 from by rw [hA3_cyc G G T, hA3_cyc G T G, h4'],
    show A3 G T G = 0 from by rw [hA3_cyc G T G, h4'], h4',
    show A3 G G G = -4 * n * (n - 1) from by
      rw [hA3_eval G G hG1 hGswap, ← quadHilbertSchmidtNormSq_def, hG_norm]; ring]; ring

private def B3 {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W)
    (X Y Z : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
    X (b i) (b p) (b j) (b q) * Y (b k) (b p) (b l) (b q) * Z (b i) (b k) (b j) (b l)

private theorem sum6_eq {ι : Type*} [Fintype ι] {f g : ι → ι → ι → ι → ι → ι → ℝ}
    (h : ∀ i j k l p q, f i j k l p q = g i j k l p q) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, f i j k l p q) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, g i j k l p q :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ h i j k l p q

omit [FiniteDimensional ℝ W] in
private theorem B3_trilin {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W)
    (X Y : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (c : ℝ) :
    B3 b (X + c • Y) (X + c • Y) (X + c • Y) =
      B3 b X X X + c * (B3 b X X Y + B3 b X Y X + B3 b Y X X) +
      c ^ 2 * (B3 b X Y Y + B3 b Y X Y + B3 b Y Y X) + c ^ 3 * B3 b Y Y Y := by
  have ha1 (A₁ A₂ C D) : B3 b (A₁ + A₂) C D = B3 b A₁ C D + B3 b A₂ C D := by
    dsimp only [B3]; simp_rw [LinearMap.add_apply, add_mul, Finset.sum_add_distrib]
  have ha2 (A C₁ C₂ D) : B3 b A (C₁ + C₂) D = B3 b A C₁ D + B3 b A C₂ D := by
    dsimp only [B3]
    have hs : ∀ i j k l p q, A (b i) (b p) (b j) (b q) *
        (C₁ + C₂) (b k) (b p) (b l) (b q) * D (b i) (b k) (b j) (b l) =
        A (b i) (b p) (b j) (b q) * C₁ (b k) (b p) (b l) (b q) * D (b i) (b k) (b j) (b l) +
        A (b i) (b p) (b j) (b q) * C₂ (b k) (b p) (b l) (b q) * D (b i) (b k) (b j) (b l) :=
      fun _ _ _ _ _ _ ↦ by simp only [LinearMap.add_apply]; ring
    rw [sum6_eq hs]; simp_rw [Finset.sum_add_distrib]
  have ha3 (A C D₁ D₂) : B3 b A C (D₁ + D₂) = B3 b A C D₁ + B3 b A C D₂ := by
    dsimp only [B3]
    have hs : ∀ i j k l p q, A (b i) (b p) (b j) (b q) * C (b k) (b p) (b l) (b q) *
        (D₁ + D₂) (b i) (b k) (b j) (b l) =
        A (b i) (b p) (b j) (b q) * C (b k) (b p) (b l) (b q) * D₁ (b i) (b k) (b j) (b l) +
        A (b i) (b p) (b j) (b q) * C (b k) (b p) (b l) (b q) * D₂ (b i) (b k) (b j) (b l) :=
      fun _ _ _ _ _ _ ↦ by simp only [LinearMap.add_apply]; ring
    rw [sum6_eq hs]; simp_rw [Finset.sum_add_distrib]
  have hs1 (r : ℝ) (A C D) : B3 b (r • A) C D = r * B3 b A C D := by
    dsimp only [B3]
    have hs : ∀ i j k l p q, (r • A) (b i) (b p) (b j) (b q) *
        C (b k) (b p) (b l) (b q) * D (b i) (b k) (b j) (b l) =
        r * (A (b i) (b p) (b j) (b q) * C (b k) (b p) (b l) (b q) * D (b i) (b k) (b j) (b l)) :=
      fun _ _ _ _ _ _ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul]; ring
    rw [sum6_eq hs]; simp_rw [← Finset.mul_sum]
  have hs2 (r : ℝ) (A C D) : B3 b A (r • C) D = r * B3 b A C D := by
    dsimp only [B3]
    have hs : ∀ i j k l p q, A (b i) (b p) (b j) (b q) *
        (r • C) (b k) (b p) (b l) (b q) * D (b i) (b k) (b j) (b l) =
        r * (A (b i) (b p) (b j) (b q) * C (b k) (b p) (b l) (b q) * D (b i) (b k) (b j) (b l)) :=
      fun _ _ _ _ _ _ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul]; ring
    rw [sum6_eq hs]; simp_rw [← Finset.mul_sum]
  have hs3 (r : ℝ) (A C D) : B3 b A C (r • D) = r * B3 b A C D := by
    dsimp only [B3]
    have hs : ∀ i j k l p q, A (b i) (b p) (b j) (b q) *
        C (b k) (b p) (b l) (b q) * (r • D) (b i) (b k) (b j) (b l) =
        r * (A (b i) (b p) (b j) (b q) * C (b k) (b p) (b l) (b q) * D (b i) (b k) (b j) (b l)) :=
      fun _ _ _ _ _ _ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul]; ring
    rw [sum6_eq hs]; simp_rw [← Finset.mul_sum]
  exact trilin_expand (B3 b) ha1 ha2 ha3 hs1 hs2 hs3 X Y c

private theorem shift_quadCubicB
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h1 : ∀ u v w z, T u v w z = -T v u w z) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    (htr : ∀ u v, ∑ k, T (stdOrthonormalBasis ℝ W k) u v (stdOrthonormalBasis ℝ W k) = 0)
    (c : ℝ) :
    let G : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • kulkarniNomizu (innerₗ W) (innerₗ W)
    let n : ℝ := (Module.finrank ℝ W : ℝ)
    quadCubicB (T + c • G) =
      quadCubicB T + (3 / 2 : ℝ) * c * quadHilbertSchmidtNormSq T -
        n * (n - 1) * (n - 2) * c ^ 3 := by
  intro G n
  classical
  let b := stdOrthonormalBasis ℝ W
  have hG_eval (i j k l : Fin (Module.finrank ℝ W)) :
      G (b i) (b j) (b k) (b l) =
        (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
          (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
    simp only [G, LinearMap.smul_apply, kulkarniNomizu_apply, innerₗ_apply_apply, smul_eq_mul,
      orthonormal_iff_ite.mp b.orthonormal]; ring
  have hG1 : ∀ u v w z, G u v w z = -G v u w z := fun u v w z ↦ by
    simp only [G, LinearMap.smul_apply, smul_eq_mul]; rw [kulkarniNomizu_antisymm_first]; ring
  have hG2 : ∀ u v w z, G u v w z = -G u v z w := fun u v w z ↦ by
    simp only [G, LinearMap.smul_apply, smul_eq_mul]; rw [kulkarniNomizu_antisymm_last]; ring
  have hGswap : ∀ u v w z, G u v w z = G w z u v := fun u v w z ↦ by
    simp only [G, LinearMap.smul_apply, smul_eq_mul]
    rw [(isSymm_iff.mpr isSymm_inner).kulkarniNomizu_swap_pairs (isSymm_iff.mpr isSymm_inner)]
  have hGcyc : ∀ u v w z, G u v w z + G v w u z + G w u v z = 0 := fun u v w z ↦ by
    have hc := (isSymm_iff.mpr isSymm_inner).kulkarniNomizu_cyclic_eq_zero
      (isSymm_iff.mpr isSymm_inner) u v w z
    simp only [G, LinearMap.smul_apply, smul_eq_mul]; linear_combination (1 / 2 : ℝ) * hc
  have hcard : (∑ _ : Fin (Module.finrank ℝ W), (1 : ℝ)) = n := by simp [n]
  have hT_tr13 (u v : W) : ∑ k, T (b k) u (b k) v = 0 := by
    have h : ∑ k, T (b k) u (b k) v = -∑ k, T (b k) u v (b k) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ h2 (b k) u (b k) v
    rw [h, htr u v, neg_zero]
  have hT_tr24 (u v : W) : ∑ k, T u (b k) v (b k) = 0 := by
    have h : ∑ k, T u (b k) v (b k) = -∑ k, T (b k) u v (b k) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ h1 u (b k) v (b k)
    rw [h, htr u v, neg_zero]
  have hG_norm : quadHilbertSchmidtNormSq G = 2 * n * (n - 1) := by
    rw [show G = (1 / 2 : ℝ) • kulkarniNomizu (innerₗ W) (innerₗ W) from rfl,
      quadHilbertSchmidtNormSq_smul, quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ_self]; ring
  have hB3_swap12 (X Y Z : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
      (hZ1 : ∀ u v w z, Z u v w z = -Z v u w z) (hZ2 : ∀ u v w z, Z u v w z = -Z u v z w) :
      B3 b X Y Z = B3 b Y X Z := by
    refine sum6_reindex
      (fun a ↦ X (b (a 0)) (b (a 4)) (b (a 1)) (b (a 5)) *
        Y (b (a 2)) (b (a 4)) (b (a 3)) (b (a 5)) * Z (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (fun a ↦ Y (b (a 0)) (b (a 4)) (b (a 1)) (b (a 5)) *
        X (b (a 2)) (b (a 4)) (b (a 3)) (b (a 5)) * Z (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (Equiv.ofBijective ![2, 3, 0, 1, 4, 5] (by decide)) fun a ↦ ?_
    have hπ : (Equiv.ofBijective ![2, 3, 0, 1, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 0 = 2 ∧
        (Equiv.ofBijective ![2, 3, 0, 1, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 1 = 3 ∧
        (Equiv.ofBijective ![2, 3, 0, 1, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 2 = 0 ∧
        (Equiv.ofBijective ![2, 3, 0, 1, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 3 = 1 ∧
        (Equiv.ofBijective ![2, 3, 0, 1, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 4 = 4 ∧
        (Equiv.ofBijective ![2, 3, 0, 1, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 5 = 5 := by
      decide
    simp only [Function.comp_apply, hπ]
    rw [hZ1 (b (a 2)) (b (a 0)), hZ2 (b (a 0)) (b (a 2)) (b (a 3)) (b (a 1))]; ring
  have hTG_mid (i j k l : Fin (Module.finrank ℝ W)) :
      ∑ p, ∑ q, T (b i) (b p) (b j) (b q) * G (b k) (b p) (b l) (b q) =
        T (b i) (b l) (b j) (b k) := by
    simp only [hG_eval, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases hkl : k = l
    · subst hkl; simp [hT_tr24 (b i) (b j)]
    · simp [hkl]
  have hG_tr (i j : Fin (Module.finrank ℝ W)) :
      ∑ p, G (b i) (b p) (b j) (b p) = -(n - 1) * (if i = j then (1 : ℝ) else 0) := by
    have h1' : ∑ p, (if i = p then (1 : ℝ) else 0) * (if p = j then 1 else 0) =
        if i = j then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    have h2' : ∑ _p : Fin (Module.finrank ℝ W),
          (if i = j then (1 : ℝ) else 0) * (1 : ℝ) = n * (if i = j then 1 else 0) := by
      simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n]
    have hexp : ∑ p, G (b i) (b p) (b j) (b p) =
        (∑ p, (if i = p then (1 : ℝ) else 0) * (if p = j then 1 else 0)) -
        (∑ _p : Fin (Module.finrank ℝ W), (if i = j then (1 : ℝ) else 0) * (1 : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hG_eval i p j p]; simp
    rw [hexp, h1', h2']; ring
  have hGG_mid (i j k l : Fin (Module.finrank ℝ W)) :
      ∑ p, ∑ q, G (b i) (b p) (b j) (b q) * G (b k) (b p) (b l) (b q) =
        G (b i) (b l) (b j) (b k) +
          (n - 1) * (if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) := by
    have hterm1 : ∑ p, ∑ q, G (b i) (b p) (b j) (b q) *
          ((if k = q then (1 : ℝ) else 0) * (if p = l then 1 else 0)) =
        G (b i) (b l) (b j) (b k) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]
    have hterm2 : ∑ p, ∑ q, G (b i) (b p) (b j) (b q) *
          ((if k = l then (1 : ℝ) else 0) * (if p = q then 1 else 0)) =
        -(n - 1) * (if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hkl : k = l
      · simp [hkl, hG_tr i j]
      · simp [hkl]
    have hexp : ∑ p, ∑ q, G (b i) (b p) (b j) (b q) * G (b k) (b p) (b l) (b q) =
        (∑ p, ∑ q, G (b i) (b p) (b j) (b q) *
          ((if k = q then (1 : ℝ) else 0) * (if p = l then 1 else 0))) -
        (∑ p, ∑ q, G (b i) (b p) (b j) (b q) *
          ((if k = l then (1 : ℝ) else 0) * (if p = q then 1 else 0))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [hG_eval k p l q]; ring
    rw [hexp, hterm1, hterm2]; ring
  have hGT_zero :
      ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b l) (b j) (b k) * G (b i) (b k) (b j) (b l) = 0 := by
    have hexp : ∀ i j k l,
        T (b i) (b l) (b j) (b k) * G (b i) (b k) (b j) (b l) =
          T (b i) (b l) (b j) (b k) * ((if i = l then (1 : ℝ) else 0) * (if k = j then 1 else 0)) -
          T (b i) (b l) (b j) (b k) * ((if i = j then 1 else 0) * (if k = l then 1 else 0)) :=
      fun i j k l ↦ by rw [hG_eval i k j l]; ring
    simp_rw [hexp, Finset.sum_sub_distrib]
    have hz1 : ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b l) (b j) (b k) *
        ((if i = l then (1 : ℝ) else 0) * (if k = j then 1 else 0)) = 0 := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        have := h1 (b i) (b i) (b j) (b j); linarith
    have hz2 : ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b l) (b j) (b k) *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0)) = 0 := by
      have hkl (i j : Fin (Module.finrank ℝ W)) :
          ∑ k, ∑ l, T (b i) (b l) (b j) (b k) *
            ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0)) =
          if i = j then ∑ k, T (b i) (b k) (b j) (b k) else 0 := by
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
      simp only [hkl, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ ↦ hT_tr13 (b k) (b k)
    rw [hz1, hz2, sub_self]
  have hB3_TGT : B3 b T G T = (1 / 2 : ℝ) * quadHilbertSchmidtNormSq T := by
    have hU := two_mul_sum_cross_eq_normSq T h1 h2 hswap hcyc b
    have hEq : B3 b T G T =
        ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b l) (b j) (b k) * T (b i) (b k) (b j) (b l) := by
      dsimp only [B3]; simp_rw [← Finset.sum_mul, hTG_mid]
    linarith
  have hB3_TTG : B3 b T T G = (1 / 2 : ℝ) * quadHilbertSchmidtNormSq T := by
    have hU := two_mul_sum_cross_eq_normSq T h1 h2 hswap hcyc b
    have hterm1 : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
          T (b i) (b p) (b j) (b q) * T (b k) (b p) (b l) (b q) *
            ((if i = l then (1 : ℝ) else 0) * (if k = j then 1 else 0)) =
        ∑ i, ∑ j, ∑ p, ∑ q, T (b i) (b p) (b j) (b q) * T (b j) (b p) (b i) (b q) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      trans ∑ k, ∑ l, (if i = l then (1 : ℝ) else 0) * (if k = j then 1 else 0) *
          ∑ p, ∑ q, T (b i) (b p) (b j) (b q) * T (b k) (b p) (b l) (b q)
      · simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
    have hterm2 : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
          T (b i) (b p) (b j) (b q) * T (b k) (b p) (b l) (b q) *
            ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0)) = 0 := by
      trans ∑ p, ∑ q, (∑ i, T (b i) (b p) (b i) (b q)) * (∑ k, T (b k) (b p) (b k) (b q))
      · simp_rw [Finset.sum_mul, Finset.mul_sum]
        trans ∑ i, ∑ j, ∑ k, ∑ l,
            (if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) *
            ∑ p, ∑ q, T (b i) (b p) (b j) (b q) * T (b k) (b p) (b l) (b q)
        · simp_rw [Finset.mul_sum]; exact sum6_eq fun _ _ _ _ _ _ ↦ by ring
        · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.sum_ite_irrel, Finset.sum_const_zero]
          refine sum4_reindex
            (fun a ↦ T (b (a 0)) (b (a 2)) (b (a 0)) (b (a 3)) *
              T (b (a 1)) (b (a 2)) (b (a 1)) (b (a 3)))
            (fun a ↦ T (b (a 2)) (b (a 0)) (b (a 2)) (b (a 1)) *
              T (b (a 3)) (b (a 0)) (b (a 3)) (b (a 1)))
            (Equiv.ofBijective ![2, 3, 0, 1] (by decide)) fun a ↦ ?_
          have hπ : (Equiv.ofBijective ![2, 3, 0, 1] (by decide) : Equiv.Perm (Fin 4)) 0 = 2 ∧
              (Equiv.ofBijective ![2, 3, 0, 1] (by decide) : Equiv.Perm (Fin 4)) 1 = 3 ∧
              (Equiv.ofBijective ![2, 3, 0, 1] (by decide) : Equiv.Perm (Fin 4)) 2 = 0 ∧
              (Equiv.ofBijective ![2, 3, 0, 1] (by decide) : Equiv.Perm (Fin 4)) 3 = 1 := by
            decide
          simp only [Function.comp_apply, hπ]
      · exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by rw [hT_tr13, zero_mul]
    have hB_exp : B3 b T T G =
        ∑ i, ∑ j, ∑ p, ∑ q, T (b i) (b p) (b j) (b q) * T (b j) (b p) (b i) (b q) := by
      have hexp : B3 b T T G =
          (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, T (b i) (b p) (b j) (b q) * T (b k) (b p) (b l) (b q) *
            ((if i = l then (1 : ℝ) else 0) * (if k = j then 1 else 0))) -
          (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, T (b i) (b p) (b j) (b q) * T (b k) (b p) (b l) (b q) *
            ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0))) := by
        dsimp only [B3]; simp_rw [← Finset.sum_sub_distrib]
        exact sum6_eq fun i j k l p q ↦ by rw [hG_eval i k j l]; ring
      rw [hexp, hterm1, hterm2, sub_zero]
    have hV : ∑ i, ∑ j, ∑ p, ∑ q, T (b i) (b p) (b j) (b q) * T (b j) (b p) (b i) (b q) =
        ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b l) (b j) (b k) * T (b i) (b k) (b j) (b l) := by
      refine sum4_reindex
        (fun a ↦ T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)) *
          T (b (a 1)) (b (a 2)) (b (a 0)) (b (a 3)))
        (fun a ↦ T (b (a 0)) (b (a 3)) (b (a 1)) (b (a 2)) *
          T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
        (Equiv.swap 2 3) fun a ↦ ?_
      have hπ : (Equiv.swap (2 : Fin 4) 3) 0 = 0 ∧ (Equiv.swap (2 : Fin 4) 3) 1 = 1 ∧
          (Equiv.swap (2 : Fin 4) 3) 2 = 3 ∧ (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
      simp only [Function.comp_apply, hπ]; rw [hswap (b (a 1)) (b (a 2)) (b (a 0)) (b (a 3))]
    linarith
  have hB3_TGG : B3 b T G G = 0 := by
    have hEq : B3 b T G G =
        ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b l) (b j) (b k) * G (b i) (b k) (b j) (b l) := by
      dsimp only [B3]; simp_rw [← Finset.sum_mul, hTG_mid]
    rw [hEq, hGT_zero]
  have hB3_GGT : B3 b G G T = 0 := by
    have hEq : B3 b G G T =
        (∑ i, ∑ j, ∑ k, ∑ l, G (b i) (b l) (b j) (b k) * T (b i) (b k) (b j) (b l)) +
        (∑ i, ∑ j, ∑ k, ∑ l, (n - 1) * (if i = j then (1 : ℝ) else 0) *
          (if k = l then 1 else 0) * T (b i) (b k) (b j) (b l)) := by
      dsimp only [B3]; simp_rw [← Finset.sum_mul, hGG_mid, add_mul, Finset.sum_add_distrib]
    have hpart1 :
        ∑ i, ∑ j, ∑ k, ∑ l, G (b i) (b l) (b j) (b k) * T (b i) (b k) (b j) (b l) = 0 := by
      rw [← hGT_zero]
      refine sum4_reindex
        (fun a ↦ G (b (a 0)) (b (a 3)) (b (a 1)) (b (a 2)) *
          T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
        (fun a ↦ T (b (a 0)) (b (a 3)) (b (a 1)) (b (a 2)) *
          G (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
        (Equiv.swap 2 3) fun a ↦ ?_
      have hπ : (Equiv.swap (2 : Fin 4) 3) 0 = 0 ∧ (Equiv.swap (2 : Fin 4) 3) 1 = 1 ∧
          (Equiv.swap (2 : Fin 4) 3) 2 = 3 ∧ (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
      simp only [Function.comp_apply, hπ]; ring
    have hpart2 : ∑ i, ∑ j, ∑ k, ∑ l, (n - 1) * (if i = j then (1 : ℝ) else 0) *
        (if k = l then 1 else 0) * T (b i) (b k) (b j) (b l) = 0 := by
      have hpull : ∑ i, ∑ j, ∑ k, ∑ l, (n - 1) * (if i = j then (1 : ℝ) else 0) *
            (if k = l then 1 else 0) * T (b i) (b k) (b j) (b l) =
          (n - 1) * ∑ i, ∑ j, ∑ k, ∑ l,
            (if i = j then (1 : ℝ) else 0) * ((if k = l then 1 else 0) *
              T (b i) (b k) (b j) (b l)) := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      have hzero : ∑ i, ∑ j, ∑ k, ∑ l,
          (if i = j then (1 : ℝ) else 0) * ((if k = l then 1 else 0) *
            T (b i) (b k) (b j) (b l)) = 0 := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_ite_irrel, Finset.sum_const_zero]
        rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun k _ ↦ hT_tr13 (b k) (b k)
      rw [hpull, hzero, mul_zero]
    rw [hEq, hpart1, hpart2, add_zero]
  have hB3_GGG : B3 b G G G = -n * (n - 1) * (n - 2) := by
    have hEq : B3 b G G G =
        (∑ i, ∑ j, ∑ k, ∑ l, G (b i) (b l) (b j) (b k) * G (b i) (b k) (b j) (b l)) +
        (∑ i, ∑ j, ∑ k, ∑ l, (n - 1) * (if i = j then (1 : ℝ) else 0) *
          (if k = l then 1 else 0) * G (b i) (b k) (b j) (b l)) := by
      dsimp only [B3]; simp_rw [← Finset.sum_mul, hGG_mid, add_mul, Finset.sum_add_distrib]
    have hpart1 : ∑ i, ∑ j, ∑ k, ∑ l, G (b i) (b l) (b j) (b k) * G (b i) (b k) (b j) (b l) =
        n * (n - 1) := by
      have hU := two_mul_sum_cross_eq_normSq G hG1 hG2 hGswap hGcyc b; linarith [hG_norm]
    have hpart2 : ∑ i, ∑ j, ∑ k, ∑ l, (n - 1) * (if i = j then (1 : ℝ) else 0) *
        (if k = l then 1 else 0) * G (b i) (b k) (b j) (b l) = -n * (n - 1) ^ 2 := by
      have hpull : ∑ i, ∑ j, ∑ k, ∑ l, (n - 1) * (if i = j then (1 : ℝ) else 0) *
            (if k = l then 1 else 0) * G (b i) (b k) (b j) (b l) =
          (n - 1) * ∑ i, ∑ j, ∑ k, ∑ l,
            (if i = j then (1 : ℝ) else 0) * ((if k = l then 1 else 0) *
              G (b i) (b k) (b j) (b l)) := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      have heq : ∑ i, ∑ k, G (b i) (b k) (b i) (b k) =
          ∑ i, ∑ k, ((if i = k then (1 : ℝ) else 0) - 1) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [hG_eval i k i k]; by_cases h : i = k <;> simp [h]
      have htrG : ∑ i, ∑ j, ∑ k, ∑ l,
          (if i = j then (1 : ℝ) else 0) * ((if k = l then 1 else 0) *
            G (b i) (b k) (b j) (b l)) = -n * (n - 1) := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_ite_irrel, Finset.sum_const_zero]
        rw [heq]; simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard, n]; ring
      rw [hpull, htrG]; ring
    rw [hEq, hpart1, hpart2]; ring
  rw [quadCubicB_eq_sum _ b]
  change B3 b (T + c • G) (T + c • G) (T + c • G) = _
  rw [B3_trilin b T G c, show B3 b T T T = quadCubicB T from (quadCubicB_eq_sum T b).symm,
    hB3_swap12 G T T h1 h2, hB3_swap12 G T G hG1 hG2,
    hB3_TTG, hB3_TGT, hB3_TGG, hB3_GGT, hB3_GGG]; ring

/-- **Constant-curvature shift invariance of the Einstein Lichnerowicz cubic-plus-quadratic form**:
for any trace-free algebraic curvature tensor `T` on `W` (of dimension `n`) and any scalar `c`,
setting `S = T + (c / 2) • (g ⊙ g)`,
`A(S) + 4 B(S) + 2(n - 1) c ‖S‖_HS² = A(T) + 4 B(T) + 2(n - 1) c ‖T‖_HS²`. -/
theorem quadCubicA_add_four_mul_quadCubicB_add_normSq_of_trace_free
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h1 : ∀ u v w z, T u v w z = -T v u w z) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    (htr : ∀ u v, ∑ k, T (stdOrthonormalBasis ℝ W k) u v (stdOrthonormalBasis ℝ W k) = 0)
    (c : ℝ) :
    quadCubicA (T + (c / 2) • kulkarniNomizu (innerₗ W) (innerₗ W)) +
        4 * quadCubicB (T + (c / 2) • kulkarniNomizu (innerₗ W) (innerₗ W)) +
        2 * ((Module.finrank ℝ W : ℝ) - 1) * c *
          quadHilbertSchmidtNormSq (T + (c / 2) • kulkarniNomizu (innerₗ W) (innerₗ W)) =
      quadCubicA T + 4 * quadCubicB T +
        2 * ((Module.finrank ℝ W : ℝ) - 1) * c * quadHilbertSchmidtNormSq T := by
  let G : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • kulkarniNomizu (innerₗ W) (innerₗ W)
  have hshift : T + (c / 2) • kulkarniNomizu (innerₗ W) (innerₗ W) = T + c • G := by
    ext u v w z; simp only [G, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [hshift]
  obtain ⟨hN, hA⟩ := shift_quadCubicA_and_normSq T h1 h2 hswap htr c
  have hB := shift_quadCubicB T h1 h2 hswap hcyc htr c
  dsimp only at hN hA hB
  rw [hN, hA, hB]; ring

private theorem permCubicEval_split_rep {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h1 : ∀ u v w z, T u v w z = -T v u w z) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b j) (b k) (b p) * T (b k) (b l) (b i) (b q) * T (b p) (b q) (b j) (b l) =
      quadCubicB T - (1 / 4 : ℝ) * quadCubicA T := by
  let S0 : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
    T (b i) (b j) (b k) (b p) * T (b k) (b l) (b i) (b q) * T (b p) (b q) (b j) (b l)
  let P1 : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
    T (b k) (b j) (b i) (b p) * T (b k) (b l) (b i) (b q) * T (b p) (b q) (b j) (b l)
  let P2 : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
    T (b i) (b k) (b j) (b p) * T (b k) (b l) (b i) (b q) * T (b p) (b q) (b j) (b l)
  have hS0_split : S0 = P1 + P2 := by
    dsimp only [S0, P1, P2]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        have hc := hcyc (b i) (b j) (b k) (b p)
        rw [h1 (b j) (b k) (b i) (b p), h1 (b k) (b i) (b j) (b p)] at hc
        linear_combination T (b k) (b l) (b i) (b q) * T (b p) (b q) (b j) (b l) * hc
  have hP1 : P1 = quadCubicB T := by
    rw [quadCubicB_eq_sum T b]
    refine sum6_reindex
      (fun a ↦ T (b (a 2)) (b (a 1)) (b (a 0)) (b (a 4)) *
        T (b (a 2)) (b (a 3)) (b (a 0)) (b (a 5)) * T (b (a 4)) (b (a 5)) (b (a 1)) (b (a 3)))
      (fun a ↦ T (b (a 0)) (b (a 4)) (b (a 1)) (b (a 5)) *
        T (b (a 2)) (b (a 4)) (b (a 3)) (b (a 5)) * T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (Equiv.ofBijective ![1, 4, 3, 5, 2, 0] (by decide)) fun a ↦ ?_
    have hπ : (Equiv.ofBijective ![1, 4, 3, 5, 2, 0] (by decide) : Equiv.Perm (Fin 6)) 0 = 1 ∧
        (Equiv.ofBijective ![1, 4, 3, 5, 2, 0] (by decide) : Equiv.Perm (Fin 6)) 1 = 4 ∧
        (Equiv.ofBijective ![1, 4, 3, 5, 2, 0] (by decide) : Equiv.Perm (Fin 6)) 2 = 3 ∧
        (Equiv.ofBijective ![1, 4, 3, 5, 2, 0] (by decide) : Equiv.Perm (Fin 6)) 3 = 5 ∧
        (Equiv.ofBijective ![1, 4, 3, 5, 2, 0] (by decide) : Equiv.Perm (Fin 6)) 4 = 2 ∧
        (Equiv.ofBijective ![1, 4, 3, 5, 2, 0] (by decide) : Equiv.Perm (Fin 6)) 5 = 0 := by
      decide
    simp only [Function.comp_apply, hπ]
    rw [h1 (b (a 2)) (b (a 1)), h2 (b (a 1)) (b (a 2)) (b (a 0)), h1 (b (a 2)) (b (a 3)),
      h2 (b (a 3)) (b (a 2)) (b (a 0)), hswap (b (a 4)) (b (a 5)) (b (a 1))]; ring
  have hQ1 : P2 = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      T (b i) (b k) (b j) (b p) * T (b l) (b i) (b k) (b q) * T (b p) (b q) (b j) (b l) := by
    refine sum6_reindex
      (fun a ↦ T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 4)) *
        T (b (a 2)) (b (a 3)) (b (a 0)) (b (a 5)) * T (b (a 4)) (b (a 5)) (b (a 1)) (b (a 3)))
      (fun a ↦ T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 4)) *
        T (b (a 3)) (b (a 0)) (b (a 2)) (b (a 5)) * T (b (a 4)) (b (a 5)) (b (a 1)) (b (a 3)))
      (Equiv.swap 0 2) fun a ↦ ?_
    have hπ : (Equiv.swap (0 : Fin 6) 2) 0 = 2 ∧ (Equiv.swap (0 : Fin 6) 2) 1 = 1 ∧
        (Equiv.swap (0 : Fin 6) 2) 2 = 0 ∧ (Equiv.swap (0 : Fin 6) 2) 3 = 3 ∧
        (Equiv.swap (0 : Fin 6) 2) 4 = 4 ∧ (Equiv.swap (0 : Fin 6) 2) 5 = 5 := by decide
    simp only [Function.comp_apply, hπ]; rw [h1 (b (a 0)) (b (a 2)), h1 (b (a 2)) (b (a 3))]; ring
  have hQ2 : (1 / 2 : ℝ) * quadCubicA T = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      T (b i) (b k) (b j) (b p) * T (b i) (b k) (b l) (b q) * T (b p) (b q) (b j) (b l) := by
    have hpair := sum_lichnerowicz_pair2 T h1 hswap hcyc b
    have hEq : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
          T (b i) (b j) (b k) (b l) * T (b m) (b i) (b j) (b u) * T (b u) (b m) (b k) (b l) =
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
          T (b i) (b k) (b j) (b p) * T (b i) (b k) (b l) (b q) * T (b p) (b q) (b j) (b l) := by
      refine sum6_reindex
        (fun a ↦ T (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) *
          T (b (a 4)) (b (a 0)) (b (a 1)) (b (a 5)) * T (b (a 5)) (b (a 4)) (b (a 2)) (b (a 3)))
        (fun a ↦ T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 4)) *
          T (b (a 0)) (b (a 2)) (b (a 3)) (b (a 5)) * T (b (a 4)) (b (a 5)) (b (a 1)) (b (a 3)))
        (Equiv.ofBijective ![2, 4, 3, 0, 5, 1] (by decide)) fun a ↦ ?_
      have hπ : (Equiv.ofBijective ![2, 4, 3, 0, 5, 1] (by decide) : Equiv.Perm (Fin 6)) 0 = 2 ∧
          (Equiv.ofBijective ![2, 4, 3, 0, 5, 1] (by decide) : Equiv.Perm (Fin 6)) 1 = 4 ∧
          (Equiv.ofBijective ![2, 4, 3, 0, 5, 1] (by decide) : Equiv.Perm (Fin 6)) 2 = 3 ∧
          (Equiv.ofBijective ![2, 4, 3, 0, 5, 1] (by decide) : Equiv.Perm (Fin 6)) 3 = 0 ∧
          (Equiv.ofBijective ![2, 4, 3, 0, 5, 1] (by decide) : Equiv.Perm (Fin 6)) 4 = 5 ∧
          (Equiv.ofBijective ![2, 4, 3, 0, 5, 1] (by decide) : Equiv.Perm (Fin 6)) 5 = 1 := by
        decide
      simp only [Function.comp_apply, hπ]
      rw [hswap (b (a 0)) (b (a 1)) (b (a 2)), hswap (b (a 4)) (b (a 0)) (b (a 1)),
        h1 (b (a 1)) (b (a 5)), hswap (b (a 5)) (b (a 4)) (b (a 2)),
        h2 (b (a 2)) (b (a 3)) (b (a 5))]; ring
    linarith
  have hP2_sum : P2 + P2 + (1 / 2 : ℝ) * quadCubicA T = 0 := by
    conv_lhs => arg 1; arg 2; rw [hQ1]
    conv_lhs => arg 2; rw [hQ2]
    dsimp only [P2]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        linear_combination T (b i) (b k) (b j) (b p) * T (b p) (b q) (b j) (b l) *
          hcyc (b k) (b l) (b i) (b q)
  linarith

private theorem classify_sorted_avoid_blocks (v0 v1 v2 v3 v4 v5 : ℕ)
    (hlt0 : v0 < 6) (hlt1 : v1 < 6) (hlt2 : v2 < 6) (hlt3 : v3 < 6) (hlt4 : v4 < 6) (hlt5 : v5 < 6)
    (ha0 : v0 / 2 ≠ 0) (ha1 : v1 / 2 ≠ 0) (ha2 : v2 / 2 ≠ 1) (ha3 : v3 / 2 ≠ 1)
    (ha4 : v4 / 2 ≠ 2) (ha5 : v5 / 2 ≠ 2) (hs01 : v0 < v1) (hs23 : v2 < v3) (hs45 : v4 < v5)
    (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) :
    (v0 = 2 ∧ v1 = 3 ∧ v2 = 4 ∧ v3 = 5 ∧ v4 = 0 ∧ v5 = 1) ∨
    (v0 = 4 ∧ v1 = 5 ∧ v2 = 0 ∧ v3 = 1 ∧ v4 = 2 ∧ v5 = 3) ∨
    ((v0 = 2 ∨ v0 = 3) ∧ (v1 = 4 ∨ v1 = 5) ∧ (v2 = 0 ∨ v2 = 1) ∧
     v3 = 9 - v1 ∧ v4 = 1 - v2 ∧ v5 = 5 - v0) := by
  have h0_range : v0 = 2 ∨ v0 = 3 ∨ v0 = 4 := by omega
  rcases h0_range with rfl | rfl | rfl
  · by_cases hv1 : v1 = 3
    · subst hv1; exact Or.inl ⟨rfl, rfl, by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨Or.inl rfl, by omega, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨Or.inr rfl, by omega, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩)

private theorem mem_double_coset_of_avoid_blocks (σ : Equiv.Perm (Fin 6))
    (h0 : (σ 0).1 / 2 ≠ 0) (h1 : (σ 1).1 / 2 ≠ 0) (h2 : (σ 2).1 / 2 ≠ 1)
    (h3 : (σ 3).1 / 2 ≠ 1) (h4 : (σ 4).1 / 2 ≠ 2) (h5 : (σ 5).1 / 2 ≠ 2) :
    (∃ g : Bool × Bool × Bool,
        σ = Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide) * pairSwapElem g) ∨
    (∃ g : Bool × Bool × Bool,
        σ = Equiv.ofBijective ![4, 5, 0, 1, 2, 3] (by decide) * pairSwapElem g) ∨
    (∃ g₁ g₂ : Bool × Bool × Bool,
        σ = pairSwapElem g₁ * Equiv.ofBijective ![2, 4, 0, 5, 1, 3] (by decide) *
          pairSwapElem g₂) := by
  let c₁ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide)
  let c₂ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![4, 5, 0, 1, 2, 3] (by decide)
  let p₀ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 4, 0, 5, 1, 3] (by decide)
  let g₂ : Bool × Bool × Bool := (decide (σ 1 < σ 0), decide (σ 3 < σ 2), decide (σ 5 < σ 4))
  let τ : Equiv.Perm (Fin 6) := σ * pairSwapElem g₂
  have hg2_sq : ∀ g : Bool × Bool × Bool, pairSwapElem g * pairSwapElem g = 1 := by decide
  have hσ_eq : σ = τ * pairSwapElem g₂ := by simp only [τ, mul_assoc, hg2_sq, mul_one]
  have hps : ∀ g : Bool × Bool × Bool,
      (pairSwapElem g 0 = if g.1 then 1 else 0) ∧ (pairSwapElem g 1 = if g.1 then 0 else 1) ∧
      (pairSwapElem g 2 = if g.2.1 then 3 else 2) ∧ (pairSwapElem g 3 = if g.2.1 then 2 else 3) ∧
      (pairSwapElem g 4 = if g.2.2 then 5 else 4) ∧
      (pairSwapElem g 5 = if g.2.2 then 4 else 5) := by decide
  have h01 := hps g₂
  have hsort (p q : Fin 6) (hpq : p ≠ q) :
      (σ (if decide (σ q < σ p) then q else p)).1 <
        (σ (if decide (σ q < σ p) then p else q)).1 := by
    have hne : σ p ≠ σ q := fun h ↦ hpq (σ.injective h)
    by_cases h : σ q < σ p
    · simp only [h, decide_true, ite_true]; exact h
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      exact (lt_or_gt_of_ne hne).resolve_right h
  have hne (i j : Fin 6) (hij : i ≠ j) : (τ i).1 ≠ (τ j).1 :=
    fun h ↦ hij (τ.injective (Fin.ext h))
  have hs01 : (τ 0).1 < (τ 1).1 := by
    simpa only [τ, Equiv.Perm.mul_apply, h01.1, h01.2.1, g₂] using hsort 0 1 (by decide)
  have hs23 : (τ 2).1 < (τ 3).1 := by
    simpa only [τ, Equiv.Perm.mul_apply, h01.2.2.1, h01.2.2.2.1, g₂] using hsort 2 3 (by decide)
  have hs45 : (τ 4).1 < (τ 5).1 := by
    simpa only [τ, Equiv.Perm.mul_apply, h01.2.2.2.2.1, h01.2.2.2.2.2, g₂] using
      hsort 4 5 (by decide)
  have hcl := classify_sorted_avoid_blocks (τ 0).1 (τ 1).1 (τ 2).1 (τ 3).1 (τ 4).1 (τ 5).1
    (τ 0).2 (τ 1).2 (τ 2).2 (τ 3).2 (τ 4).2 (τ 5).2
    (by simp only [τ, Equiv.Perm.mul_apply, h01.1, g₂]; split_ifs <;> assumption)
    (by simp only [τ, Equiv.Perm.mul_apply, h01.2.1, g₂]; split_ifs <;> assumption)
    (by simp only [τ, Equiv.Perm.mul_apply, h01.2.2.1, g₂]; split_ifs <;> assumption)
    (by simp only [τ, Equiv.Perm.mul_apply, h01.2.2.2.1, g₂]; split_ifs <;> assumption)
    (by simp only [τ, Equiv.Perm.mul_apply, h01.2.2.2.2.1, g₂]; split_ifs <;> assumption)
    (by simp only [τ, Equiv.Perm.mul_apply, h01.2.2.2.2.2, g₂]; split_ifs <;> assumption)
    hs01 hs23 hs45
    (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 0 5 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 1 5 (by decide))
    (hne 2 4 (by decide)) (hne 2 5 (by decide)) (hne 3 4 (by decide)) (hne 3 5 (by decide))
  have hpf (α : Equiv.Perm (Fin 6)) (n0 n1 n2 n3 n4 n5 : ℕ)
      (ha : (α 0).1 = n0 ∧ (α 1).1 = n1 ∧ (α 2).1 = n2 ∧ (α 3).1 = n3 ∧ (α 4).1 = n4 ∧
        (α 5).1 = n5) (e0 : (τ 0).1 = n0) (e1 : (τ 1).1 = n1) (e2 : (τ 2).1 = n2)
      (e3 : (τ 3).1 = n3) (e4 : (τ 4).1 = n4) (e5 : (τ 5).1 = n5) : τ = α := by
    ext i; fin_cases i <;> [exact e0.trans ha.1.symm; exact e1.trans ha.2.1.symm;
      exact e2.trans ha.2.2.1.symm; exact e3.trans ha.2.2.2.1.symm;
      exact e4.trans ha.2.2.2.2.1.symm; exact e5.trans ha.2.2.2.2.2.symm]
  have hτ_cases : τ = c₁ ∨ τ = c₂ ∨ ∃ g₁ : Bool × Bool × Bool, τ = pairSwapElem g₁ * p₀ := by
    rcases hcl with ⟨e0, e1, e2, e3, e4, e5⟩ | ⟨e0, e1, e2, e3, e4, e5⟩ |
      ⟨hv0, hv1, hv2, e3, e4, e5⟩
    · exact Or.inl (hpf c₁ 2 3 4 5 0 1 (by decide) e0 e1 e2 e3 e4 e5)
    · exact Or.inr (Or.inl (hpf c₂ 4 5 0 1 2 3 (by decide) e0 e1 e2 e3 e4 e5))
    · right; right
      rcases hv2 with e2 | e2 <;> rcases hv0 with e0 | e0 <;> rcases hv1 with e1 | e1
      · exact ⟨(false, false, false), hpf _ 2 4 0 5 1 3 (by decide) e0 e1 e2
          (by omega) (by omega) (by omega)⟩
      · exact ⟨(false, false, true), hpf _ 2 5 0 4 1 3 (by decide) e0 e1 e2
          (by omega) (by omega) (by omega)⟩
      · exact ⟨(false, true, false), hpf _ 3 4 0 5 1 2 (by decide) e0 e1 e2
          (by omega) (by omega) (by omega)⟩
      · exact ⟨(false, true, true), hpf _ 3 5 0 4 1 2 (by decide) e0 e1 e2
          (by omega) (by omega) (by omega)⟩
      · exact ⟨(true, false, false), hpf _ 2 4 1 5 0 3 (by decide) e0 e1 e2
          (by omega) (by omega) (by omega)⟩
      · exact ⟨(true, false, true), hpf _ 2 5 1 4 0 3 (by decide) e0 e1 e2
          (by omega) (by omega) (by omega)⟩
      · exact ⟨(true, true, false), hpf _ 3 4 1 5 0 2 (by decide) e0 e1 e2
          (by omega) (by omega) (by omega)⟩
      · exact ⟨(true, true, true), hpf _ 3 5 1 4 0 2 (by decide) e0 e1 e2
          (by omega) (by omega) (by omega)⟩
  rcases hτ_cases with hτ | hτ | ⟨g₁, hτ⟩
  · exact Or.inl ⟨g₂, by rw [hσ_eq, hτ]⟩
  · exact Or.inr (Or.inl ⟨g₂, by rw [hσ_eq, hτ]⟩)
  · exact Or.inr (Or.inr ⟨g₁, g₂, by rw [hσ_eq, hτ]⟩)

/-- **Dimension `≤ 5` cubic Weyl syzygy**: for any trace-free algebraic curvature tensor `T` on an
inner product space `W` of dimension `≤ 5`, `A(T) = 2 B(T)`. -/
theorem quadCubicA_eq_two_mul_quadCubicB_of_finrank_le_five
    (hdim : Module.finrank ℝ W ≤ 5)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h1 : ∀ u v w z, T u v w z = -T v u w z) (h2 : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    (htr : ∀ u v, ∑ k, T (stdOrthonormalBasis ℝ W k) u v (stdOrthonormalBasis ℝ W k) = 0) :
    quadCubicA T = 2 * quadCubicB T := by
  classical
  let b := stdOrthonormalBasis ℝ W
  have htotal_zero : ∑ σ : Equiv.Perm (Fin 6), permCubicEval T b σ = 0 := by
    simp only [permCubicEval, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hcard : Fintype.card (Fin (Module.finrank ℝ W)) < Fintype.card (Fin 6) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨u, v, huv, ha⟩ := Fintype.exists_ne_map_eq_of_card_lt a hcard
    let τ : Equiv.Perm (Fin 6) := Equiv.swap u v
    have hτsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap huv
    have haτ (k : Fin 6) : a (τ k) = a k := by
      by_cases hku : k = u
      · subst hku; simp [τ, ha]
      · by_cases hkv : k = v
        · subst hkv; simp [τ, ha]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hku hkv]
    let f (σ : Equiv.Perm (Fin 6)) : ℝ :=
      (Equiv.Perm.sign σ : ℝ) *
        (T (b (a 0)) (b (a 1)) (b (a (σ 0))) (b (a (σ 1))) *
         T (b (a 2)) (b (a 3)) (b (a (σ 2))) (b (a (σ 3))) *
         T (b (a 4)) (b (a 5)) (b (a (σ 4))) (b (a (σ 5))))
    have hneg : ∑ σ : Equiv.Perm (Fin 6), f σ = -∑ σ : Equiv.Perm (Fin 6), f σ := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft τ) f (fun σ ↦ -f σ) fun σ ↦ ?_
      change f σ = -f (τ * σ)
      simp only [f, map_mul, hτsign, Units.val_mul, Int.cast_mul, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, Equiv.Perm.mul_apply, haτ]; ring
    linarith
  let c₁ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 3, 4, 5, 0, 1] (by decide)
  let c₂ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![4, 5, 0, 1, 2, 3] (by decide)
  let p₀ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 4, 0, 5, 1, 3] (by decide)
  let f₁ (g : Bool × Bool × Bool) : Equiv.Perm (Fin 6) := c₁ * pairSwapElem g
  let f₂ (g : Bool × Bool × Bool) : Equiv.Perm (Fin 6) := c₂ * pairSwapElem g
  let f₃ (p : (Bool × Bool × Bool) × (Bool × Bool × Bool)) : Equiv.Perm (Fin 6) :=
    pairSwapElem p.1 * p₀ * pairSwapElem p.2
  have hf1_inj : Function.Injective f₁ := by intro g₁ g₂ h; revert g₁ g₂ h; decide
  have hf2_inj : Function.Injective f₂ := by intro g₁ g₂ h; revert g₁ g₂ h; decide
  have hb_blk : ∀ (g : Bool × Bool × Bool) (k : Fin 6), (pairSwapElem g k).1 / 2 = k.1 / 2 := by
    decide
  have hf3_inj : Function.Injective f₃ := by
    intro p₁ p₂ h
    have h012 : ∀ a c : Bool × Bool × Bool, pairSwapElem a = pairSwapElem c → a = c := by decide
    have hp0g2 : ∀ (g : Bool × Bool × Bool),
        ((p₀ * pairSwapElem g) 0).1 / 2 = (if g.1 then 2 else 1) ∧
        ((p₀ * pairSwapElem g) 2).1 / 2 = (if g.2.1 then 2 else 0) ∧
        ((p₀ * pairSwapElem g) 4).1 / 2 = (if g.2.2 then 1 else 0) := by decide
    have hblock (g₁ g₂ : Bool × Bool × Bool) :
        ((pairSwapElem g₁ * p₀ * pairSwapElem g₂) 0).1 / 2 = (if g₂.1 then 2 else 1) ∧
        ((pairSwapElem g₁ * p₀ * pairSwapElem g₂) 2).1 / 2 = (if g₂.2.1 then 2 else 0) ∧
        ((pairSwapElem g₁ * p₀ * pairSwapElem g₂) 4).1 / 2 = (if g₂.2.2 then 1 else 0) := by
      have hcomp (k : Fin 6) : ((pairSwapElem g₁ * p₀ * pairSwapElem g₂) k).1 / 2 =
          ((p₀ * pairSwapElem g₂) k).1 / 2 := by
        rw [mul_assoc, Equiv.Perm.mul_apply]; exact hb_blk g₁ _
      rw [hcomp 0, hcomp 2, hcomp 4]; exact hp0g2 g₂
    have h1' := hblock p₁.1 p₁.2; have h2' := hblock p₂.1 p₂.2
    rw [show pairSwapElem p₁.1 * p₀ * pairSwapElem p₁.2 =
        pairSwapElem p₂.1 * p₀ * pairSwapElem p₂.2 from h] at h1'
    have hite {x y : ℕ} (hxy : x ≠ y) {a c : Bool}
        (he : (if a then x else y) = (if c then x else y)) : a = c := by
      cases a <;> cases c <;> first | rfl | exact absurd he hxy | exact absurd he.symm hxy
    have hp2 : p₁.2 = p₂.2 := Prod.ext (hite (by decide) (h1'.1.symm.trans h2'.1))
      (Prod.ext (hite (by decide) (h1'.2.1.symm.trans h2'.2.1))
        (hite (by decide) (h1'.2.2.symm.trans h2'.2.2)))
    have hmul : pairSwapElem p₁.1 * p₀ * pairSwapElem p₂.2 =
        pairSwapElem p₂.1 * p₀ * pairSwapElem p₂.2 := by
      have h' : f₃ p₁ = f₃ p₂ := h
      dsimp only [f₃] at h'; rwa [hp2] at h'
    exact Prod.ext (h012 _ _ (mul_right_cancel (mul_right_cancel hmul))) hp2
  let S₁ : Finset (Equiv.Perm (Fin 6)) := Finset.univ.image f₁
  let S₂ : Finset (Equiv.Perm (Fin 6)) := Finset.univ.image f₂
  let S₃ : Finset (Equiv.Perm (Fin 6)) := Finset.univ.image f₃
  have h3ne : ∀ (a c : Bool × Bool × Bool), (f₃ (a, c) 0).1 / 2 ≠ (f₃ (a, c) 1).1 / 2 := by
    intro a c
    have hp0c : ∀ g : Bool × Bool × Bool,
        ((p₀ * pairSwapElem g) 0).1 / 2 ≠ ((p₀ * pairSwapElem g) 1).1 / 2 := by decide
    have h0 : (f₃ (a, c) 0).1 / 2 = ((p₀ * pairSwapElem c) 0).1 / 2 := by
      change ((pairSwapElem a * (p₀ * pairSwapElem c)) 0).1 / 2 = _
      rw [Equiv.Perm.mul_apply]; exact hb_blk a _
    have h1' : (f₃ (a, c) 1).1 / 2 = ((p₀ * pairSwapElem c) 1).1 / 2 := by
      change ((pairSwapElem a * (p₀ * pairSwapElem c)) 1).1 / 2 = _
      rw [Equiv.Perm.mul_apply]; exact hb_blk a _
    rw [h0, h1']; exact hp0c c
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1' h2' ↦ by
    obtain ⟨g₁, -, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨g₂, -, hEq⟩ := Finset.mem_image.mp h2'
    have h0 : ∀ g : Bool × Bool × Bool, (f₁ g 0).1 / 2 = 1 ∧ (f₂ g 0).1 / 2 = 2 := by decide
    have h0' := congrArg (fun perm : Equiv.Perm (Fin 6) ↦ (perm 0).1 / 2) hEq
    rw [(h0 g₁).1, (h0 g₂).2] at h0'; omega
  have hdisj13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun _ h1' h3' ↦ by
    obtain ⟨g₁, -, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨⟨a, c⟩, -, hEq⟩ := Finset.mem_image.mp h3'
    have h1eq : ∀ g : Bool × Bool × Bool, (f₁ g 0).1 / 2 = (f₁ g 1).1 / 2 := by decide
    exact h3ne a c (by rw [hEq]; exact h1eq g₁)
  have hdisj23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun _ h2' h3' ↦ by
    obtain ⟨g₂, -, rfl⟩ := Finset.mem_image.mp h2'
    obtain ⟨⟨a, c⟩, -, hEq⟩ := Finset.mem_image.mp h3'
    have h2eq : ∀ g : Bool × Bool × Bool, (f₂ g 0).1 / 2 = (f₂ g 1).1 / 2 := by decide
    exact h3ne a c (by rw [hEq]; exact h2eq g₂)
  have hval1 (σ : Equiv.Perm (Fin 6)) (hσ : σ ∈ S₁) : permCubicEval T b σ = quadCubicA T := by
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hσ
    rw [show f₁ g = c₁ * pairSwapElem g from rfl, permCubicEval_pairSwap_right T h2 b g c₁]
    dsimp only [permCubicEval]
    have hsign : Equiv.Perm.sign c₁ = 1 := by decide
    have hc : c₁ 0 = 2 ∧ c₁ 1 = 3 ∧ c₁ 2 = 4 ∧ c₁ 3 = 5 ∧ c₁ 4 = 0 ∧ c₁ 5 = 1 := by decide
    rw [hsign, Units.val_one, Int.cast_one, one_mul, quadCubicA_eq_sum T b,
      sum6_eq_sum_fin (fun a ↦ T (b (a 0)) (b (a 1)) (b (a (c₁ 0))) (b (a (c₁ 1))) *
        T (b (a 2)) (b (a 3)) (b (a (c₁ 2))) (b (a (c₁ 3))) *
        T (b (a 4)) (b (a 5)) (b (a (c₁ 4))) (b (a (c₁ 5))))]
    simp only [hc]; rfl
  have hval2 (σ : Equiv.Perm (Fin 6)) (hσ : σ ∈ S₂) : permCubicEval T b σ = quadCubicA T := by
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hσ
    rw [show f₂ g = c₂ * pairSwapElem g from rfl, permCubicEval_pairSwap_right T h2 b g c₂]
    dsimp only [permCubicEval]
    have hsign : Equiv.Perm.sign c₂ = 1 := by decide
    have hc : c₂ 0 = 4 ∧ c₂ 1 = 5 ∧ c₂ 2 = 0 ∧ c₂ 3 = 1 ∧ c₂ 4 = 2 ∧ c₂ 5 = 3 := by decide
    rw [hsign, Units.val_one, Int.cast_one, one_mul, quadCubicA_eq_sum T b,
      sum6_eq_sum_fin (fun a ↦ T (b (a 0)) (b (a 1)) (b (a (c₂ 0))) (b (a (c₂ 1))) *
        T (b (a 2)) (b (a 3)) (b (a (c₂ 2))) (b (a (c₂ 3))) *
        T (b (a 4)) (b (a 5)) (b (a (c₂ 4))) (b (a (c₂ 5))))]
    refine sum6_reindex
      (fun a ↦ T (b (a 0)) (b (a 1)) (b (a (c₂ 0))) (b (a (c₂ 1))) *
        T (b (a 2)) (b (a 3)) (b (a (c₂ 2))) (b (a (c₂ 3))) *
        T (b (a 4)) (b (a 5)) (b (a (c₂ 4))) (b (a (c₂ 5))))
      (fun a ↦ T (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) *
        T (b (a 2)) (b (a 3)) (b (a 4)) (b (a 5)) * T (b (a 4)) (b (a 5)) (b (a 0)) (b (a 1)))
      (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide)) fun a ↦ ?_
    have hπ : (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 0 = 0 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 1 = 1 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 2 = 4 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 3 = 5 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 4 = 2 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 5 = 3 := by
      decide
    simp only [Function.comp_apply, hc, hπ]; ring
  have hval3 (σ : Equiv.Perm (Fin 6)) (hσ : σ ∈ S₃) :
      permCubicEval T b σ = (1 / 4 : ℝ) * quadCubicA T - quadCubicB T := by
    obtain ⟨⟨g₁, g₂⟩, -, rfl⟩ := Finset.mem_image.mp hσ
    rw [show f₃ (g₁, g₂) = pairSwapElem g₁ * p₀ * pairSwapElem g₂ from rfl,
      permCubicEval_pairSwap_right T h2 b g₂, permCubicEval_pairSwap_left T h1 b g₁ p₀]
    dsimp only [permCubicEval]
    have hsign : Equiv.Perm.sign p₀ = -1 := by decide
    have hp : p₀ 0 = 2 ∧ p₀ 1 = 4 ∧ p₀ 2 = 0 ∧ p₀ 3 = 5 ∧ p₀ 4 = 1 ∧ p₀ 5 = 3 := by decide
    rw [hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      sum6_eq_sum_fin (fun a ↦ T (b (a 0)) (b (a 1)) (b (a (p₀ 0))) (b (a (p₀ 1))) *
        T (b (a 2)) (b (a 3)) (b (a (p₀ 2))) (b (a (p₀ 3))) *
        T (b (a 4)) (b (a 5)) (b (a (p₀ 4))) (b (a (p₀ 5))))]
    simp only [hp]
    have hS0 := permCubicEval_split_rep T h1 h2 hswap hcyc b
    change (-1 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b j) (b k) (b p) * T (b k) (b l) (b i) (b q) * T (b p) (b q) (b j) (b l)) = _
    rw [hS0]; ring
  have hsum_eq : ∑ σ : Equiv.Perm (Fin 6), permCubicEval T b σ =
      32 * (quadCubicA T - 2 * quadCubicB T) := by
    have hsub : ∑ σ : Equiv.Perm (Fin 6), permCubicEval T b σ =
        ∑ σ ∈ S₁ ∪ S₂ ∪ S₃, permCubicEval T b σ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
      simp only [Finset.mem_union, not_or] at hnot
      refine permCubicEval_eq_zero_of_hit_block T h1 h2 b htr σ ?_
      by_contra h; push Not at h
      rcases mem_double_coset_of_avoid_blocks σ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
        with ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g₁, g₂, rfl⟩
      · exact hnot.1.1 (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
      · exact hnot.1.2 (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
      · exact hnot.2 (Finset.mem_image.mpr ⟨(g₁, g₂), Finset.mem_univ _, rfl⟩)
    have hc1 : S₁.card = 8 := by rw [Finset.card_image_of_injective _ hf1_inj]; decide
    have hc2 : S₂.card = 8 := by rw [Finset.card_image_of_injective _ hf2_inj]; decide
    have hc3 : S₃.card = 64 := by rw [Finset.card_image_of_injective _ hf3_inj]; decide
    rw [hsub, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.sum_union hdisj12, Finset.sum_congr rfl fun σ hσ ↦ hval1 σ hσ,
      Finset.sum_congr rfl fun σ hσ ↦ hval2 σ hσ, Finset.sum_congr rfl fun σ hσ ↦ hval3 σ hσ,
      Finset.sum_const, Finset.sum_const, Finset.sum_const, hc1, hc2, hc3]
    simp only [nsmul_eq_mul]; norm_num; ring
  linarith

end CubicInvariants

end LinearMap.BilinForm

end
