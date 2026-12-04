/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Variational
public import PaperLib.LinearAlgebra.Tensor.TensorNorm.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Higher-Order Cauchy–Green Strain Tensors and Flow Taylor Expansions

Higher-order Cauchy–Green strain tensors `PaperLib.ODE.cauchyGreenTensor`, truncated
Cauchy-product identities, multivariate Taylor expansion bridges in state transition tensors
and rectangular map derivative tensors `PaperLib.ODE.mapDerivTensor`, and a concrete 2D
nonlinear flow example:

1. **Higher-order Cauchy–Green strain tensors** (`PaperLib.ODE.cauchyGreenTensor`,
   `PaperLib.ODE.cauchyGreenTensor_two_toMatrix`, `PaperLib.ODE.homogForm_cauchyGreenTensor`,
   `PaperLib.ODE.sum_sq_homogForm_eq_cauchyGreenTensor`,
   `PaperLib.ODE.sum_cauchyGreenTensor_homogForm_eq`).
2. **Multivariate Taylor expansion bridge in coordinates**
   (`PaperLib.ODE.taylor_iteratedFDeriv_eq_stateTransitionTensor`,
   `PaperLib.ODE.exists_taylor_remainder_bound_of_contDiffAt`,
   `PaperLib.ODE.exists_taylor_remainder_bound_stateTransitionTensor`,
   `PaperLib.ODE.mapDerivTensor`, `PaperLib.ODE.rectJacobian`,
   `PaperLib.ODE.taylor_iteratedFDeriv_eq_mapDerivTensor`,
   `PaperLib.ODE.exists_taylor_remainder_bound_mapDerivTensor`).
3. **Concrete 2D nonlinear flow** on `F(x₀, x₁) = (x₀ + x₁², 2 x₁)` (`PaperLib.ODE.quadShear2D`,
   `PaperLib.ODE.quadShear2DFlow`).

## Main declarations

* `PaperLib.ODE.cauchyGreenTensor`, `PaperLib.ODE.cauchyGreenTensor_def`,
  `PaperLib.ODE.cauchyGreenTensor_apply`, `PaperLib.ODE.cauchyGreenTensor_zero`,
  `PaperLib.ODE.cauchyGreenTensor_one`, `PaperLib.ODE.cauchyGreenTensor_two_toMatrix`,
  `PaperLib.ODE.cauchyGreenTensor_two_stateTransitionTensor`,
  `PaperLib.ODE.homogForm_cauchyGreenTensor`,
  `PaperLib.ODE.sum_sq_homogForm_eq_cauchyGreenTensor`,
  `PaperLib.ODE.sum_cauchyGreenTensor_homogForm_eq`.
* `PaperLib.ODE.taylor_iteratedFDeriv_eq_stateTransitionTensor_apply`,
  `PaperLib.ODE.taylor_iteratedFDeriv_eq_stateTransitionTensor`,
  `PaperLib.ODE.exists_taylor_remainder_bound_of_contDiffAt`,
  `PaperLib.ODE.exists_taylor_remainder_bound_stateTransitionTensor`.
* `PaperLib.ODE.mapDerivTensor`, `PaperLib.ODE.rectJacobian`,
  `PaperLib.ODE.rectJacobian_apply_eq_fderiv`, `PaperLib.ODE.rectJacobian_mulVec`,
  `PaperLib.ODE.isCovSymmetric_mapDerivTensor`,
  `PaperLib.ODE.taylor_iteratedFDeriv_eq_mapDerivTensor`,
  `PaperLib.ODE.exists_taylor_remainder_bound_mapDerivTensor`.
* `PaperLib.ODE.quadShear2D`, `PaperLib.ODE.quadShear2D_def`, `PaperLib.ODE.quadShear2D_apply`,
  `PaperLib.ODE.quadShear2DFlow`, `PaperLib.ODE.quadShear2DFlow_def`,
  `PaperLib.ODE.quadShear2DFlow_apply`, `PaperLib.ODE.quadShear2DFlow_zero`,
  `PaperLib.ODE.hasDerivAt_quadShear2DFlow`, `PaperLib.ODE.contDiff_quadShear2DFlow`,
  `PaperLib.ODE.contDiff_quadShear2D`, `PaperLib.ODE.stateTransitionMatrix_quadShear2DFlow`,
  `PaperLib.ODE.stateTransitionTensor_quadShear2DFlow_two`,
  `PaperLib.ODE.cauchyGreenTensor_quadShear2DFlow_two`.
-/

public section

noncomputable section

open Asymptotics Filter Finset Matrix MultiIndex _root_.ODE PaperLib.TensorNorm Set Topology
open scoped ContDiff Interval Nat

namespace PaperLib.ODE

/-! ### 1. Higher-Order Cauchy–Green Strain Tensors -/

section CauchyGreen

private def splitIdxEquiv (p m n : ℕ) (hp : p ≤ m) :
    (Fin m → Fin n) ≃ (Fin p → Fin n) × (Fin (m - p) → Fin n) where
  toFun idx :=
    (fun a : Fin p ↦ idx ⟨a.1, lt_of_lt_of_le a.2 hp⟩,
      fun b : Fin (m - p) ↦ idx ⟨p + b.1, Nat.add_lt_of_lt_sub' b.2⟩)
  invFun pair k :=
    if hk : k.1 < p then pair.1 ⟨k.1, hk⟩
    else pair.2 ⟨k.1 - p, Nat.sub_lt_sub_right (Nat.not_lt.mp hk) k.2⟩
  left_inv idx := by
    ext k; by_cases hk : k.1 < p
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]
      have hfin : (⟨p + (k.1 - p), Nat.add_lt_of_lt_sub'
          (Nat.sub_lt_sub_right (Nat.not_lt.mp hk) k.2)⟩ : Fin m) = k :=
        Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp hk))
      rw [hfin]
  right_inv pair := by
    ext a
    · simp only [Fin.is_lt, ↓reduceDIte]
    · have hnot : ¬ (p + a.1 < p) := Nat.not_lt.mpr (Nat.le_add_right p a.1)
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

private lemma prod_splitIdxEquiv {p m n : ℕ} (hp : p ≤ m) (x : Fin n → ℝ)
    (idx : Fin m → Fin n) :
    (∏ k : Fin m, x (idx k)) =
      (∏ a : Fin p, x ((splitIdxEquiv p m n hp idx).1 a)) *
        (∏ b : Fin (m - p), x ((splitIdxEquiv p m n hp idx).2 b)) := by
  let e : Fin p ⊕ Fin (m - p) ≃ Fin m :=
    { toFun := Sum.elim (fun a : Fin p ↦ ⟨a.1, lt_of_lt_of_le a.2 hp⟩)
        (fun b : Fin (m - p) ↦ ⟨p + b.1, Nat.add_lt_of_lt_sub' b.2⟩)
      invFun := fun k : Fin m ↦
        if hk : k.1 < p then Sum.inl ⟨k.1, hk⟩
        else Sum.inr ⟨k.1 - p, Nat.sub_lt_sub_right (Nat.not_lt.mp hk) k.2⟩
      left_inv := fun s ↦ by
        rcases s with a | b
        · simp only [Sum.elim_inl, Fin.is_lt, ↓reduceDIte]
        · have hnot : ¬ (p + b.1 < p) := Nat.not_lt.mpr (Nat.le_add_right p b.1)
          simp only [Sum.elim_inr, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      right_inv := fun k ↦ by
        by_cases hk : k.1 < p
        · simp only [hk, ↓reduceDIte, Sum.elim_inl]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp hk)) }
  rw [← Equiv.prod_comp e (fun k ↦ x (idx k)), Fintype.prod_sum_type]; rfl

private lemma sum_Icc_cauchy_product (M : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 M, f p q) =
      (∑ m ∈ Finset.Icc 2 (M + 1), ∑ p ∈ Finset.Icc 1 (m - 1), f p (m - p)) +
        ∑ m ∈ Finset.Icc (M + 2) (2 * M),
          ∑ p ∈ Finset.Icc (m - M) M, f p (m - p) := by
  let branch : ℕ → Finset ℕ := fun m ↦
    if m ≤ M + 1 then Finset.Icc 1 (m - 1) else Finset.Icc (m - M) M
  have hbij : (∑ p ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 M, f p q) =
      ∑ m ∈ Finset.Icc 2 (2 * M), ∑ p ∈ branch m, f p (m - p) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun (pq : Σ _ : ℕ, ℕ) _ ↦ (⟨pq.1 + pq.2, pq.1⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ (fun _ _ ↦ by simp)
    · intro x hx; rcases x with ⟨p, q⟩
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
      rw [Finset.mem_sigma, Finset.mem_Icc]
      dsimp only [branch] at *
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      split_ifs <;> rw [Finset.mem_Icc] <;> omega
    · intro x₁ _ x₂ _ heq; rcases x₁ with ⟨p₁, q₁⟩; rcases x₂ with ⟨p₂, q₂⟩
      have h1 : p₁ + q₁ = p₂ + q₂ := congrArg Sigma.fst heq
      have h2 : p₁ = p₂ := by simpa using (Sigma.ext_iff.mp heq).2
      have h3 : q₁ = q₂ := by omega
      subst h2; subst h3; rfl
    · intro x hx; rcases x with ⟨m, p⟩
      rw [Finset.mem_sigma, Finset.mem_Icc] at hx
      dsimp only [branch] at hx
      refine ⟨⟨p, m - p⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
        dsimp only
        split_ifs at hx <;> rw [Finset.mem_Icc] at hx <;> omega
      · have hmp_le : p ≤ m := by split_ifs at hx <;> rw [Finset.mem_Icc] at hx <;> omega
        ext
        · exact Nat.add_sub_cancel' hmp_le
        · rfl
  rw [hbij]
  rcases Nat.eq_zero_or_pos M with rfl | _
  · simp
  have hsplit : Finset.Icc 2 (2 * M) = Finset.Icc 2 (M + 1) ∪ Finset.Icc (M + 2) (2 * M) := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 2 (M + 1)) (Finset.Icc (M + 2) (2 * M)) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by rw [Finset.mem_Icc] at hm1 hm2; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_congr rfl fun m hm ↦ by rw [Finset.mem_Icc] at hm; simp [branch, hm.2]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hnot : ¬ (m ≤ M + 1) := by omega
    dsimp only [branch]; rw [ite_eq_right (fun h ↦ absurd h hnot)]

private lemma sum_Icc_triangle_product (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 2 N, ∑ p ∈ Finset.Icc 1 (m - 1), f p (m - p)) =
      ∑ p ∈ Finset.Icc 1 (N - 1), ∑ q ∈ Finset.Icc 1 (N - p), f p q := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun (mp : Σ _ : ℕ, ℕ) _ ↦ (⟨mp.2, mp.1 - mp.2⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx; rcases x with ⟨m, p⟩
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only at *
    omega
  · intro x₁ hx₁ x₂ hx₂ heq; rcases x₁ with ⟨m₁, p₁⟩; rcases x₂ with ⟨m₂, p₂⟩
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx₁ hx₂
    dsimp only at hx₁ hx₂
    have h2 : p₁ = p₂ := congrArg Sigma.fst heq
    have h1 : m₁ - p₁ = m₂ - p₂ := by simpa using (Sigma.ext_iff.mp heq).2
    have h3 : m₁ = m₂ := by omega
    subst h2; subst h3; rfl
  · intro x hx; rcases x with ⟨p, q⟩
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
    dsimp only at hx
    refine ⟨⟨p + q, p⟩, ?_, by ext <;> simp⟩
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only
    omega

/-- Order-`m` higher-order Cauchy–Green strain tensor associated with `Ψ`. -/
def cauchyGreenTensor {n : ℕ} (Ψ : (p : ℕ) → Fin n → CubicTensor p n ℝ) (m : ℕ) :
    CubicTensor m n ℝ :=
  fun idx ↦ ∑ p ∈ Finset.Icc 1 (m - 1),
    if hp : p ≤ m then
      ((p.factorial * (m - p).factorial : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin n, Ψ p j (fun a : Fin p ↦ idx ⟨a.1, lt_of_lt_of_le a.2 hp⟩) *
          Ψ (m - p) j (fun b : Fin (m - p) ↦ idx ⟨p + b.1, by omega⟩)
    else 0

/-- Defining formula for `PaperLib.ODE.cauchyGreenTensor`. -/
theorem cauchyGreenTensor_def {n : ℕ} (Ψ : (p : ℕ) → Fin n → CubicTensor p n ℝ) (m : ℕ) :
    cauchyGreenTensor Ψ m = fun idx ↦ ∑ p ∈ Finset.Icc 1 (m - 1),
      if hp : p ≤ m then
        ((p.factorial * (m - p).factorial : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin n, Ψ p j (fun a : Fin p ↦ idx ⟨a.1, lt_of_lt_of_le a.2 hp⟩) *
            Ψ (m - p) j (fun b : Fin (m - p) ↦ idx ⟨p + b.1, by omega⟩)
      else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.ODE.cauchyGreenTensor`. -/
@[grind =]
theorem cauchyGreenTensor_apply {n : ℕ} (Ψ : (p : ℕ) → Fin n → CubicTensor p n ℝ)
    (m : ℕ) (idx : Fin m → Fin n) :
    cauchyGreenTensor Ψ m idx = ∑ p ∈ Finset.Icc 1 (m - 1),
      if hp : p ≤ m then
        ((p.factorial * (m - p).factorial : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin n, Ψ p j (fun a : Fin p ↦ idx ⟨a.1, lt_of_lt_of_le a.2 hp⟩) *
            Ψ (m - p) j (fun b : Fin (m - p) ↦ idx ⟨p + b.1, by omega⟩)
      else 0 := by rfl

/-- The zero-order Cauchy–Green strain tensor vanishes identically. -/
@[simp]
theorem cauchyGreenTensor_zero {n : ℕ} (Ψ : (p : ℕ) → Fin n → CubicTensor p n ℝ) :
    cauchyGreenTensor Ψ 0 = 0 := by ext idx; simp [cauchyGreenTensor_apply]

/-- The first-order Cauchy–Green strain tensor vanishes identically. -/
@[simp]
theorem cauchyGreenTensor_one {n : ℕ} (Ψ : (p : ℕ) → Fin n → CubicTensor p n ℝ) :
    cauchyGreenTensor Ψ 1 = 0 := by ext idx; simp [cauchyGreenTensor_apply]

/-- For `m = 2`, `(cauchyGreenTensor Ψ 2).toMatrix = Φᵀ * Φ` where `Φ_{j, i} = Ψ 1 j ![i]`. -/
theorem cauchyGreenTensor_two_toMatrix {n : ℕ}
    (Ψ : (p : ℕ) → Fin n → CubicTensor p n ℝ) :
    (cauchyGreenTensor Ψ 2).toMatrix =
      (Matrix.of fun j i ↦ Ψ 1 j ![i])ᵀ * (Matrix.of fun j i ↦ Ψ 1 j ![i]) := by
  ext i k
  rw [CubicTensor.toMatrix_apply, cauchyGreenTensor_apply]
  have h12 : (1 : ℕ) ≤ 2 := by omega
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, h12, ↓reduceDIte,
    Nat.factorial_one, mul_one, Nat.cast_one, inv_one, one_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha : (fun a : Fin 1 ↦ ![i, k] ⟨a.1, lt_of_lt_of_le a.2 h12⟩) = ![i] := by
    ext a; fin_cases a; rfl
  have hb : (fun b : Fin (2 - 1) ↦ ![i, k] ⟨1 + b.1, by omega⟩) = ![k] := by
    ext b; fin_cases b; rfl
  rw [ha, hb]

/-- Specialization of `PaperLib.ODE.cauchyGreenTensor_two_toMatrix` to state transition tensors. -/
theorem cauchyGreenTensor_two_stateTransitionTensor {n : ℕ}
    (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (t_f t_0 : ℝ) :
    (cauchyGreenTensor (fun p ↦ stateTransitionTensor flow p x₀ t_f t_0) 2).toMatrix =
      (stateTransitionMatrix flow x₀ t_f t_0)ᵀ * stateTransitionMatrix flow x₀ t_f t_0 := by
  rw [cauchyGreenTensor_two_toMatrix, ← stateTransitionTensor_one_toMatrix flow x₀ t_f t_0]

/-- Homogeneous polynomial form of `PaperLib.ODE.cauchyGreenTensor Ψ m` evaluated at
`x : Fin n → ℝ`. -/
theorem homogForm_cauchyGreenTensor {n : ℕ}
    (Ψ : (p : ℕ) → Fin n → CubicTensor p n ℝ) (m : ℕ) (x : Fin n → ℝ) :
    (cauchyGreenTensor Ψ m).homogForm x =
      ∑ p ∈ Finset.Icc 1 (m - 1),
        ((p.factorial * (m - p).factorial : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin n, (Ψ p j).homogForm x * (Ψ (m - p) j).homogForm x := by
  rw [CubicTensor.homogForm_def]
  simp_rw [cauchyGreenTensor_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ m := by have := (Finset.mem_Icc.mp hp).2; omega
  have hdite : (fun idx : Fin m → Fin n ↦ (if hp' : p ≤ m then
      ((p.factorial * (m - p).factorial : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin n, Ψ p j (fun a : Fin p ↦ idx ⟨a.1, lt_of_lt_of_le a.2 hp'⟩) *
          Ψ (m - p) j (fun b : Fin (m - p) ↦ idx ⟨p + b.1, by omega⟩) else 0) *
      ∏ k : Fin m, x (idx k)) =
      fun idx : Fin m → Fin n ↦ (((p.factorial * (m - p).factorial : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin n, Ψ p j (fun a : Fin p ↦ idx ⟨a.1, lt_of_lt_of_le a.2 hp_le⟩) *
          Ψ (m - p) j (fun b : Fin (m - p) ↦ idx ⟨p + b.1, by omega⟩)) *
      ∏ k : Fin m, x (idx k) := funext fun idx ↦ by split_ifs; rfl
  rw [hdite]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [CubicTensor.homogForm_def, CubicTensor.homogForm_def]
  have hprod_sum : (∑ idx₁ : Fin p → Fin n, Ψ p j idx₁ * ∏ a : Fin p, x (idx₁ a)) *
      (∑ idx₂ : Fin (m - p) → Fin n, Ψ (m - p) j idx₂ * ∏ b : Fin (m - p), x (idx₂ b)) =
      ∑ pair : (Fin p → Fin n) × (Fin (m - p) → Fin n),
        Ψ p j pair.1 * Ψ (m - p) j pair.2 *
          ((∏ a : Fin p, x (pair.1 a)) * (∏ b : Fin (m - p), x (pair.2 b))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx₂ _ ↦ by ring
  rw [hprod_sum, ← Equiv.sum_comp (splitIdxEquiv p m n hp_le)]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [prod_splitIdxEquiv hp_le x idx]; rfl

/-- **Truncated Cauchy-product identity** for
`∑ j, (∑ p ∈ Finset.Icc 1 M, (p!)⁻¹ * (Ψ p j).homogForm x) ^ 2`. -/
theorem sum_sq_homogForm_eq_cauchyGreenTensor {n : ℕ}
    (Ψ : (p : ℕ) → Fin n → CubicTensor p n ℝ) (M : ℕ) (x : Fin n → ℝ) :
    (∑ j : Fin n,
        (∑ p ∈ Finset.Icc 1 M, (p.factorial : ℝ)⁻¹ * (Ψ p j).homogForm x) ^ 2) =
      (∑ m ∈ Finset.Icc 2 (M + 1), (cauchyGreenTensor Ψ m).homogForm x) +
        ∑ m ∈ Finset.Icc (M + 2) (2 * M),
          ∑ p ∈ Finset.Icc (m - M) M,
            ((p.factorial * (m - p).factorial : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin n, (Ψ p j).homogForm x * (Ψ (m - p) j).homogForm x := by
  have hsq : ∀ j : Fin n,
      (∑ p ∈ Finset.Icc 1 M, (p.factorial : ℝ)⁻¹ * (Ψ p j).homogForm x) ^ 2 =
        ∑ p ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 M,
          ((p.factorial * q.factorial : ℕ) : ℝ)⁻¹ *
            ((Ψ p j).homogForm x * (Ψ q j).homogForm x) := fun j ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by push_cast; ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 M), ← Finset.mul_sum]
  rw [sum_Icc_cauchy_product M (fun p q ↦
    ((p.factorial * q.factorial : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin n, (Ψ p j).homogForm x * (Ψ q j).homogForm x)]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ (homogForm_cauchyGreenTensor Ψ m x).symm

/-- **Degree-truncated Cauchy–Green expansion** up to total order `N`. -/
theorem sum_cauchyGreenTensor_homogForm_eq {n : ℕ}
    (Ψ : (p : ℕ) → Fin n → CubicTensor p n ℝ) (N : ℕ) (x : Fin n → ℝ) :
    (∑ m ∈ Finset.Icc 2 N, (cauchyGreenTensor Ψ m).homogForm x) =
      ∑ p ∈ Finset.Icc 1 (N - 1), ∑ q ∈ Finset.Icc 1 (N - p),
        ((p.factorial * q.factorial : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin n, (Ψ p j).homogForm x * (Ψ q j).homogForm x := by
  simp_rw [homogForm_cauchyGreenTensor]
  exact sum_Icc_triangle_product N (fun p q ↦
    ((p.factorial * q.factorial : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin n, (Ψ p j).homogForm x * (Ψ q j).homogForm x)

end CauchyGreen

/-! ### 2. Multivariate Taylor Expansion Bridge in Coordinates -/

section MultivariateTaylor

/-- Coordinatewise identification of
`iteratedFDeriv ℝ p (fun x ↦ flow x (t_f - t_0) i) x₀ (fun _ ↦ dx)` with
`(stateTransitionTensor flow p x₀ t_f t_0 i).homogForm dx`. -/
theorem taylor_iteratedFDeriv_eq_stateTransitionTensor_apply {n : ℕ}
    (flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (p : ℕ) (x₀ : Fin n → ℝ) (t_f t_0 : ℝ)
    (dx : Fin n → ℝ) (i : Fin n) :
    iteratedFDeriv ℝ p (fun x ↦ flow x (t_f - t_0) i) x₀ (fun _ ↦ dx) =
      (stateTransitionTensor flow p x₀ t_f t_0 i).homogForm dx := by
  let B := iteratedFDeriv ℝ p (fun x ↦ flow x (t_f - t_0) i) x₀
  have hdx : dx = ∑ k : Fin n, dx k • Pi.single k (1 : ℝ) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have harg : (fun _ : Fin p ↦ dx) =
      fun _ : Fin p ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)), dx k • Pi.single k (1 : ℝ) := by
    ext _ a; exact congrFun hdx a
  change B (fun _ : Fin p ↦ dx) = _
  rw [harg, B.map_sum_finset, CubicTensor.homogForm_def, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [B.map_smul_univ, smul_eq_mul, mul_comm, stateTransitionTensor_apply]

/-- Vector-valued identification of `iteratedFDeriv ℝ p (fun x ↦ flow x (t_f - t_0)) x₀` on
the diagonal `(fun _ ↦ dx)` with
`fun i ↦ (stateTransitionTensor flow p x₀ t_f t_0 i).homogForm dx`. -/
theorem taylor_iteratedFDeriv_eq_stateTransitionTensor {n : ℕ}
    {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {p : ℕ} {x₀ : Fin n → ℝ} {t_f t_0 : ℝ}
    (hflow : ContDiffAt ℝ (p : ℕ∞ω) (fun x ↦ flow x (t_f - t_0)) x₀) (dx : Fin n → ℝ) :
    iteratedFDeriv ℝ p (fun x ↦ flow x (t_f - t_0)) x₀ (fun _ ↦ dx) =
      fun i ↦ (stateTransitionTensor flow p x₀ t_f t_0 i).homogForm dx := by
  ext i
  have hproj :
      iteratedFDeriv ℝ p (fun x ↦ flow x (t_f - t_0) i) x₀ (fun _ ↦ dx) =
        (iteratedFDeriv ℝ p (fun x ↦ flow x (t_f - t_0)) x₀ (fun _ ↦ dx)) i :=
    congrArg (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ Fin n → ℝ) ℝ ↦
        m (fun _ ↦ dx))
      ((ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left
        hflow le_rfl)
  rw [← hproj]
  exact taylor_iteratedFDeriv_eq_stateTransitionTensor_apply flow p x₀ t_f t_0 dx i

/-- **Multivariate Taylor expansion with explicit ball remainder bound** for a `C^{m+2}` map
`g : E → F`. -/
theorem exists_taylor_remainder_bound_ball_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E → F} {x₀ : E} {m : ℕ}
    (hg : ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞ω) g x₀) :
    ∃ r > 0, ∃ C ≥ 0, ∃ R : E → F,
      (∀ dx : E,
        g (x₀ + dx) - g x₀ =
          (∑ p ∈ Finset.Icc 1 m, (p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p g x₀ (fun _ ↦ dx)) +
            ((m + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 1) g x₀ (fun _ ↦ dx) + R dx) ∧
      ∀ dx : E, ‖dx‖ < r → ‖R dx‖ ≤ C * ‖dx‖ ^ (m + 2) := by
  let P : E → F := fun dx ↦
    (∑ p ∈ Finset.Icc 1 m, (p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p g x₀ (fun _ ↦ dx)) +
      ((m + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 1) g x₀ (fun _ ↦ dx)
  let R : E → F := fun dx ↦ g (x₀ + dx) - g x₀ - P dx
  have hm2_top : ((m + 2 : ℕ) : ℕ∞ω) ≠ ∞ :=
    fun h ↦ ENat.natCast_ne_top (m + 2) (WithTop.coe_injective h)
  obtain ⟨u, hux, hu⟩ := hg.contDiffOn le_rfl (fun h ↦ absurd h hm2_top)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hux
  have hcont_m2 : ContinuousAt (iteratedFDeriv ℝ (m + 2) g) x₀ :=
    hg.continuousAt_iteratedFDeriv (by simp)
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hcont_m2.norm.eventually (ge_mem_nhds (lt_add_one ‖iteratedFDeriv ℝ (m + 2) g x₀‖)))
  set r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  set C : ℝ := ‖iteratedFDeriv ℝ (m + 2) g x₀‖ + 1
  have _hC : 0 ≤ C := by positivity
  refine ⟨r, hr, C / ((m + 2).factorial : ℝ), by positivity, R, fun dx ↦ by simp [R, P], ?_⟩
  intro dx hdx
  have hseg_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • dx ∈ Metric.ball x₀ r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg dx) ht.2) hdx
  have hg_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞ω) g (x₀ + t • dx) := fun t ht ↦
    (hu _ (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hseg_sub t ht)))).contDiffAt
      (Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) (hseg_sub t ht)))
        hr₀_sub)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := m + 1) hg_seg
  have hsum_split : (∑ k ∈ Finset.range (m + 2),
      (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g x₀ (fun _ ↦ dx)) = g x₀ + P dx := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, one_smul]
    have hIcc : Finset.Icc 1 m = (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_h1, _h2⟩ ↦ ⟨k - 1, by omega, by omega⟩,
        fun ⟨a, _ha, _heq⟩ ↦ ⟨by omega, by omega⟩⟩
    dsimp only [P]; rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]; abel
  have hR_eq : R dx = ((m + 1).factorial : ℝ)⁻¹ •
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (m + 1) •
        iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx) (fun _ ↦ dx) := by
    simp only [R]; rw [htay, hsum_split]; abel
  rw [hR_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hbound_int : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ (m + 1) • iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx) (fun _ ↦ dx)‖ ≤
        (C * ‖dx‖ ^ (m + 2)) * (1 - t) ^ (m + 1) := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h1t _)]
    have hnorm_deriv : ‖iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx)‖ ≤ C :=
      hr₁_bound (Metric.ball_subset_ball (min_le_right _ _) (hseg_sub t ⟨ht.1.le, ht.2⟩))
    have hnorm_op : ‖iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx) (fun _ ↦ dx)‖ ≤
        C * ‖dx‖ ^ (m + 2) := calc
      ‖iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx) (fun _ ↦ dx)‖
          ≤ ‖iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx)‖ * ∏ _ : Fin (m + 2), ‖dx‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx)‖ * ‖dx‖ ^ (m + 2) := by simp
      _ ≤ C * ‖dx‖ ^ (m + 2) := mul_le_mul_of_nonneg_right hnorm_deriv (by positivity)
    calc (1 - t) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx) (fun _ ↦ dx)‖
        ≤ (1 - t) ^ (m + 1) * (C * ‖dx‖ ^ (m + 2)) :=
          mul_le_mul_of_nonneg_left hnorm_op (pow_nonneg h1t _)
      _ = (C * ‖dx‖ ^ (m + 2)) * (1 - t) ^ (m + 1) := by ring
  have hint_norm : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (m + 1) •
      iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx) (fun _ ↦ dx)‖ ≤
      (C * ‖dx‖ ^ (m + 2)) * ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall hbound_int)
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow (m + 1))).intervalIntegrable
        0 1)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (m + 1)) 1,
      sub_self, sub_zero, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero (m + 1)), sub_zero]
    rw [Nat.cast_add, Nat.cast_add]; ring
  have hfac1 : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
  have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  calc ((m + 1).factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (m + 1) •
          iteratedFDeriv ℝ (m + 2) g (x₀ + t • dx) (fun _ ↦ dx)‖
      ≤ ((m + 1).factorial : ℝ)⁻¹ *
          ((C * ‖dx‖ ^ (m + 2)) * ((1 : ℝ) / ((m + 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr hfac1.le)
    _ = (C / ((m + 2).factorial : ℝ)) * ‖dx‖ ^ (m + 2) := by
        rw [Nat.factorial_succ (m + 1), Nat.cast_mul]; push_cast
        field_simp [hfac1.ne', hm2.ne']; ring

/-- **Multivariate Taylor expansion with `O(‖dx‖^{m+2})` remainder** for a `C^{m+2}` map
`g : E → F`. -/
theorem exists_taylor_remainder_bound_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E → F} {x₀ : E} {m : ℕ}
    (hg : ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞ω) g x₀) :
    ∃ R : E → F,
      (∀ dx : E,
        g (x₀ + dx) - g x₀ =
          (∑ p ∈ Finset.Icc 1 m, (p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p g x₀ (fun _ ↦ dx)) +
            ((m + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 1) g x₀ (fun _ ↦ dx) + R dx) ∧
      Asymptotics.IsBigO (𝓝 0) R (fun dx ↦ ‖dx‖ ^ (m + 2)) := by
  obtain ⟨r, hr, C, _, R, hR_eq, hR_ball⟩ := exists_taylor_remainder_bound_ball_of_contDiffAt hg
  refine ⟨R, hR_eq, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with dx hdx
  rw [Metric.mem_ball, dist_zero_right] at hdx
  exact (hR_ball dx hdx).trans_eq (by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg dx) _)])

/-- **Flow Taylor expansion in state transition tensors** with `O(‖dx‖^{m+2})` remainder. -/
theorem exists_taylor_remainder_bound_stateTransitionTensor {n : ℕ}
    {flow : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {t_f t_0 : ℝ} {m : ℕ}
    (hflow : ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞ω) (fun x ↦ flow x (t_f - t_0)) x₀) :
    ∃ R : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ dx : Fin n → ℝ,
        flow (x₀ + dx) (t_f - t_0) - flow x₀ (t_f - t_0) =
          (∑ p ∈ Finset.Icc 1 m, (p.factorial : ℝ)⁻¹ •
              fun i ↦ (stateTransitionTensor flow p x₀ t_f t_0 i).homogForm dx) +
            ((m + 1).factorial : ℝ)⁻¹ •
              (fun i ↦ (stateTransitionTensor flow (m + 1) x₀ t_f t_0 i).homogForm dx) + R dx) ∧
      Asymptotics.IsBigO (𝓝 0) R (fun dx ↦ ‖dx‖ ^ (m + 2)) := by
  obtain ⟨R, hR_eq, hR_bigO⟩ := exists_taylor_remainder_bound_of_contDiffAt hflow
  refine ⟨R, fun dx ↦ ?_, hR_bigO⟩
  have h1 : ∀ p ∈ Finset.Icc 1 m,
      iteratedFDeriv ℝ p (fun x ↦ flow x (t_f - t_0)) x₀ (fun _ ↦ dx) =
        fun i ↦ (stateTransitionTensor flow p x₀ t_f t_0 i).homogForm dx := fun p hp ↦
    taylor_iteratedFDeriv_eq_stateTransitionTensor
      (hflow.of_le (by have := (Finset.mem_Icc.mp hp).2; exact_mod_cast (by omega : p ≤ m + 2)))
      dx
  have hm1_le : ((m + 1 : ℕ) : ℕ∞ω) ≤ ((m + 2 : ℕ) : ℕ∞ω) :=
    by exact_mod_cast (by omega : m + 1 ≤ m + 2)
  have h2 := taylor_iteratedFDeriv_eq_stateTransitionTensor (p := m + 1) (hflow.of_le hm1_le) dx
  rw [hR_eq dx, h2]; congr 1; congr 1
  exact Finset.sum_congr rfl fun p hp ↦ congrArg _ (h1 p hp)

end MultivariateTaylor

/-! ### 3. Rectangular Map Derivative Tensors and Taylor Expansions -/

section RectangularMapTensors

/-- Rectangular Jacobian matrix of `g : (Fin n → ℝ) → (Fin d → ℝ)` at `x`. -/
def rectJacobian {n d : ℕ} (g : (Fin n → ℝ) → (Fin d → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j ↦ MultiIndex.coordDeriv ℝ j (fun y ↦ g y i) x

/-- Defining formula for `PaperLib.ODE.rectJacobian`. -/
theorem rectJacobian_def {n d : ℕ} (g : (Fin n → ℝ) → (Fin d → ℝ)) (x : Fin n → ℝ) :
    rectJacobian g x = Matrix.of fun i j ↦ MultiIndex.coordDeriv ℝ j (fun y ↦ g y i) x := by rfl

/-- Entrywise evaluation of `PaperLib.ODE.rectJacobian`. -/
@[simp, grind =]
theorem rectJacobian_apply {n d : ℕ} (g : (Fin n → ℝ) → (Fin d → ℝ)) (x : Fin n → ℝ)
    (i : Fin d) (j : Fin n) :
    rectJacobian g x i j = MultiIndex.coordDeriv ℝ j (fun y ↦ g y i) x := by rfl

/-- When `g : (Fin n → ℝ) → (Fin d → ℝ)` is differentiable at `x`,
`rectJacobian g x i j = fderiv ℝ g x (Pi.single j 1) i`. -/
theorem rectJacobian_apply_eq_fderiv {n d : ℕ} {g : (Fin n → ℝ) → (Fin d → ℝ)} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g x) (i : Fin d) (j : Fin n) :
    rectJacobian g x i j = fderiv ℝ g x (Pi.single j 1) i := by
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  rw [rectJacobian_apply, MultiIndex.coordDeriv_apply]
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
    (p.hasFDerivAt.comp x hg.hasFDerivAt).fderiv

/-- Matrix-vector action of `PaperLib.ODE.rectJacobian g x` equals `fderiv ℝ g x v` when `g` is
differentiable. -/
theorem rectJacobian_mulVec {n d : ℕ} {g : (Fin n → ℝ) → (Fin d → ℝ)} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g x) (v : Fin n → ℝ) :
    rectJacobian g x *ᵥ v = fderiv ℝ g x v := by
  ext i
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [Matrix.mulVec, dotProduct, rectJacobian_apply_eq_fderiv hg, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Order-`p` derivative `(1, p)`-tensor of a smooth map `g : (Fin n → ℝ) → (Fin d → ℝ)` at `x`. -/
def mapDerivTensor {n d : ℕ} (g : (Fin n → ℝ) → (Fin d → ℝ)) (p : ℕ) (x : Fin n → ℝ) :
    Tensor1M d p n ℝ :=
  fun i idx ↦ iteratedFDeriv ℝ p (fun y ↦ g y i) x (fun k ↦ Pi.single (idx k) 1)

/-- Defining formula for `PaperLib.ODE.mapDerivTensor`. -/
theorem mapDerivTensor_def {n d : ℕ} (g : (Fin n → ℝ) → (Fin d → ℝ)) (p : ℕ) (x : Fin n → ℝ) :
    mapDerivTensor g p x =
      fun i idx ↦ iteratedFDeriv ℝ p (fun y ↦ g y i) x (fun k ↦ Pi.single (idx k) 1) := by rfl

/-- Entrywise evaluation of `PaperLib.ODE.mapDerivTensor`. -/
@[simp, grind =]
theorem mapDerivTensor_apply {n d : ℕ} (g : (Fin n → ℝ) → (Fin d → ℝ)) (p : ℕ)
    (x : Fin n → ℝ) (i : Fin d) (idx : Fin p → Fin n) :
    mapDerivTensor g p x i idx =
      iteratedFDeriv ℝ p (fun y ↦ g y i) x (fun k ↦ Pi.single (idx k) 1) := by rfl

/-- First-order entrywise evaluation of `PaperLib.ODE.mapDerivTensor` via
`PaperLib.ODE.rectJacobian`. -/
theorem mapDerivTensor_one_apply {n d : ℕ} (g : (Fin n → ℝ) → (Fin d → ℝ)) (x : Fin n → ℝ)
    (i : Fin d) (j : Fin n) :
    mapDerivTensor g 1 x i ![j] = rectJacobian g x i j := by
  simp [iteratedFDeriv_one_apply, MultiIndex.coordDeriv_apply]

/-- First-order contraction `(mapDerivTensor g 1 x).contractVec v` equals
`rectJacobian g x *ᵥ v`. -/
theorem contractVec_mapDerivTensor_one {n d : ℕ} (g : (Fin n → ℝ) → (Fin d → ℝ))
    (x v : Fin n → ℝ) :
    (mapDerivTensor g 1 x).contractVec v = rectJacobian g x *ᵥ v := by
  ext i
  rw [Tensor1M.contractVec_apply, CubicTensor.homogForm_def, Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (Equiv.funUnique (Fin 1) (Fin n)).symm j = ![j] :=
    funext fun a ↦ by fin_cases a; rfl
  rw [hfun, mapDerivTensor_one_apply, Fin.prod_univ_one]
  rfl

/-- When `g : (Fin n → ℝ) → (Fin d → ℝ)` is `C^p` at `x`, `PaperLib.ODE.mapDerivTensor g p x` is
covariantly symmetric. -/
theorem isCovSymmetric_mapDerivTensor {n d p : ℕ} {g : (Fin n → ℝ) → (Fin d → ℝ)}
    {x : Fin n → ℝ} (hg : ContDiffAt ℝ (p : ℕ∞ω) g x) :
    (mapDerivTensor g p x).IsCovSymmetric := by
  rw [Tensor1M.isCovSymmetric_iff_perm]
  intro i π idx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · congr 1; ext k; exact Fin.elim0 k
    · exact Fin.elim0 (idx ⟨0, hp⟩)
  · have hgi : ContDiffAt ℝ (p : ℕ∞ω) (fun y ↦ g y i) x :=
      (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hg
    let F : (Fin n → ℝ) → (Fin n → ℝ) := fun y _ ↦ g y i
    have hF : ContDiffAt ℝ (p : ℕ∞ω) F x := contDiffAt_pi.mpr fun _ ↦ hgi
    exact (CubicTensor.isSymmetric_iff _).mp
      (isSymmetric_localDynamicsTensor hF ⟨0, hn⟩) π idx

/-- Coordinatewise identification of `iteratedFDeriv ℝ p (fun y ↦ g y i) x (fun _ ↦ dx)`
with `(mapDerivTensor g p x i).homogForm dx`. -/
theorem taylor_iteratedFDeriv_eq_mapDerivTensor_apply {n d : ℕ}
    (g : (Fin n → ℝ) → (Fin d → ℝ)) (p : ℕ) (x dx : Fin n → ℝ) (i : Fin d) :
    iteratedFDeriv ℝ p (fun y ↦ g y i) x (fun _ ↦ dx) =
      (mapDerivTensor g p x i).homogForm dx := by
  let B := iteratedFDeriv ℝ p (fun y ↦ g y i) x
  have hdx : dx = ∑ k : Fin n, dx k • Pi.single k (1 : ℝ) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have harg : (fun _ : Fin p ↦ dx) =
      fun _ : Fin p ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)), dx k • Pi.single k (1 : ℝ) := by
    ext _ a; exact congrFun hdx a
  change B (fun _ : Fin p ↦ dx) = _
  rw [harg, B.map_sum_finset, CubicTensor.homogForm_def, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [B.map_smul_univ, smul_eq_mul, mul_comm, mapDerivTensor_apply]

/-- Vector-valued identification of `iteratedFDeriv ℝ p g x (fun _ ↦ dx)` with
`(mapDerivTensor g p x).contractVec dx`. -/
theorem taylor_iteratedFDeriv_eq_mapDerivTensor {n d p : ℕ}
    {g : (Fin n → ℝ) → (Fin d → ℝ)} {x : Fin n → ℝ}
    (hg : ContDiffAt ℝ (p : ℕ∞ω) g x) (dx : Fin n → ℝ) :
    iteratedFDeriv ℝ p g x (fun _ ↦ dx) = (mapDerivTensor g p x).contractVec dx := by
  ext i
  have hproj :
      iteratedFDeriv ℝ p (fun y ↦ g y i) x (fun _ ↦ dx) =
        (iteratedFDeriv ℝ p g x (fun _ ↦ dx)) i :=
    congrArg (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ Fin n → ℝ) ℝ ↦
        m (fun _ ↦ dx))
      ((ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left
        hg le_rfl)
  rw [← hproj, Tensor1M.contractVec_apply]
  exact taylor_iteratedFDeriv_eq_mapDerivTensor_apply g p x dx i

/-- **Rectangular map Taylor expansion with explicit ball remainder bound** in
`PaperLib.ODE.mapDerivTensor`. -/
theorem exists_taylor_remainder_bound_ball_mapDerivTensor {n d : ℕ}
    {g : (Fin n → ℝ) → (Fin d → ℝ)} {x₀ : Fin n → ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞ω) g x₀) :
    ∃ r > 0, ∃ C ≥ 0, ∃ R : (Fin n → ℝ) → (Fin d → ℝ),
      (∀ dx : Fin n → ℝ,
        g (x₀ + dx) - g x₀ =
          (∑ p ∈ Finset.Icc 1 (m + 1),
            (p.factorial : ℝ)⁻¹ • (mapDerivTensor g p x₀).contractVec dx) + R dx) ∧
      ∀ dx : Fin n → ℝ, ‖dx‖ < r → ‖R dx‖ ≤ C * ‖dx‖ ^ (m + 2) := by
  obtain ⟨r, hr, C, hC, R, hR_eq, hR_ball⟩ := exists_taylor_remainder_bound_ball_of_contDiffAt hg
  refine ⟨r, hr, C, hC, R, fun dx ↦ ?_, hR_ball⟩
  have h1 : ∀ p ∈ Finset.Icc 1 m,
      iteratedFDeriv ℝ p g x₀ (fun _ ↦ dx) = (mapDerivTensor g p x₀).contractVec dx :=
    fun p hp ↦ taylor_iteratedFDeriv_eq_mapDerivTensor
      (hg.of_le (by have := (Finset.mem_Icc.mp hp).2; exact_mod_cast (by omega : p ≤ m + 2))) dx
  have hm1_le : ((m + 1 : ℕ) : ℕ∞ω) ≤ ((m + 2 : ℕ) : ℕ∞ω) :=
    by exact_mod_cast (by omega : m + 1 ≤ m + 2)
  have h2 := taylor_iteratedFDeriv_eq_mapDerivTensor (p := m + 1) (hg.of_le hm1_le) dx
  have hsum_succ :
      (∑ p ∈ Finset.Icc 1 (m + 1),
          (p.factorial : ℝ)⁻¹ • (mapDerivTensor g p x₀).contractVec dx) =
        (∑ p ∈ Finset.Icc 1 m, (p.factorial : ℝ)⁻¹ • (mapDerivTensor g p x₀).contractVec dx) +
          ((m + 1).factorial : ℝ)⁻¹ • (mapDerivTensor g (m + 1) x₀).contractVec dx := by
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), add_comm]
  rw [hR_eq dx, h2, hsum_succ]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun p hp ↦ congrArg _ (h1 p hp)

/-- **Rectangular map Taylor expansion with `O(‖dx‖^{m+2})` remainder** in
`PaperLib.ODE.mapDerivTensor`. -/
theorem exists_taylor_remainder_bound_mapDerivTensor {n d : ℕ}
    {g : (Fin n → ℝ) → (Fin d → ℝ)} {x₀ : Fin n → ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ ((m + 2 : ℕ) : ℕ∞ω) g x₀) :
    ∃ R : (Fin n → ℝ) → (Fin d → ℝ),
      (∀ dx : Fin n → ℝ,
        g (x₀ + dx) - g x₀ =
          (∑ p ∈ Finset.Icc 1 (m + 1),
            (p.factorial : ℝ)⁻¹ • (mapDerivTensor g p x₀).contractVec dx) + R dx) ∧
      Asymptotics.IsBigO (𝓝 0) R (fun dx ↦ ‖dx‖ ^ (m + 2)) := by
  obtain ⟨r, hr, C, _, R, hR_eq, hR_ball⟩ :=
    exists_taylor_remainder_bound_ball_mapDerivTensor hg
  refine ⟨R, hR_eq, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hr] with dx hdx
  rw [Metric.mem_ball, dist_zero_right] at hdx
  exact (hR_ball dx hdx).trans_eq (by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg dx) _)])

end RectangularMapTensors

/-! ### 4. Concrete 2D Nonlinear Flow Example -/

section ConcreteExample

/-- Nonlinear 2D autonomous vector field `F(x₀, x₁) = (x₀ + x₁², 2 x₁)` on `Fin 2 → ℝ`. -/
def quadShear2D (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0 + x 1 ^ 2, 2 * x 1]

/-- Defining formula for `PaperLib.ODE.quadShear2D`. -/
theorem quadShear2D_def (x : Fin 2 → ℝ) : quadShear2D x = ![x 0 + x 1 ^ 2, 2 * x 1] := by rfl

/-- Pointwise evaluation of `PaperLib.ODE.quadShear2D`. -/
@[simp, grind =]
theorem quadShear2D_apply (x : Fin 2 → ℝ) : quadShear2D x = ![x 0 + x 1 ^ 2, 2 * x 1] := by rfl

/-- Exact global polynomial-in-state flow of `PaperLib.ODE.quadShear2D`:
`flow(x, t) = (x₀ e^t + x₁² (e^{4t} - e^t) / 3, x₁ e^{2t})`. -/
def quadShear2DFlow (x : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![x 0 * Real.exp t + x 1 ^ 2 * (Real.exp (4 * t) - Real.exp t) / 3, x 1 * Real.exp (2 * t)]

/-- Defining formula for `PaperLib.ODE.quadShear2DFlow`. -/
theorem quadShear2DFlow_def (x : Fin 2 → ℝ) (t : ℝ) :
    quadShear2DFlow x t =
      ![x 0 * Real.exp t + x 1 ^ 2 * (Real.exp (4 * t) - Real.exp t) / 3,
        x 1 * Real.exp (2 * t)] := by rfl

/-- Pointwise evaluation of `PaperLib.ODE.quadShear2DFlow`. -/
@[simp, grind =]
theorem quadShear2DFlow_apply (x : Fin 2 → ℝ) (t : ℝ) :
    quadShear2DFlow x t =
      ![x 0 * Real.exp t + x 1 ^ 2 * (Real.exp (4 * t) - Real.exp t) / 3,
        x 1 * Real.exp (2 * t)] := by rfl

/-- Initial condition identity `quadShear2DFlow x 0 = x`. -/
theorem quadShear2DFlow_zero (x : Fin 2 → ℝ) : quadShear2DFlow x 0 = x := by
  ext i; fin_cases i <;> simp

/-- `PaperLib.ODE.quadShear2DFlow` solves `x'(t) = quadShear2D(x(t))` globally. -/
theorem hasDerivAt_quadShear2DFlow (x : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (quadShear2DFlow x) (quadShear2D (quadShear2DFlow x t)) t := by
  have hpi : HasFDerivAt (quadShear2DFlow x)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (quadShear2D (quadShear2DFlow x t) i)) t := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · have h4 : HasDerivAt (fun s : ℝ ↦ Real.exp (4 * s)) (4 * Real.exp (4 * t)) t :=
        ((Real.hasDerivAt_exp (4 * t)).comp t ((hasDerivAt_id t).const_mul 4)).congr_deriv (by ring)
      have h0 : HasDerivAt
          (fun s : ℝ ↦ x 0 * Real.exp s + x 1 ^ 2 * (Real.exp (4 * s) - Real.exp s) / 3)
          (x 0 * Real.exp t + x 1 ^ 2 * (4 * Real.exp (4 * t) - Real.exp t) / 3) t :=
        ((Real.hasDerivAt_exp t).const_mul (x 0)).add
          (((h4.sub (Real.hasDerivAt_exp t)).const_mul (x 1 ^ 2)).div_const 3)
      refine (h0.congr_deriv ?_).hasFDerivAt
      have hexp4 : Real.exp (4 * t) = (Real.exp (2 * t)) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      change x 0 * Real.exp t + x 1 ^ 2 * (4 * Real.exp (4 * t) - Real.exp t) / 3 =
        (x 0 * Real.exp t + x 1 ^ 2 * (Real.exp (4 * t) - Real.exp t) / 3) +
          (x 1 * Real.exp (2 * t)) ^ 2
      rw [hexp4]; ring
    · have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t :=
        ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
      refine ((h2.const_mul (x 1)).congr_deriv ?_).hasFDerivAt
      change x 1 * (2 * Real.exp (2 * t)) = 2 * (x 1 * Real.exp (2 * t))
      ring
  refine hpi.hasDerivAt.congr_deriv ?_
  ext i; simp

/-- Joint `C^∞` smoothness of `PaperLib.ODE.quadShear2DFlow` in `(x, t)`. -/
theorem contDiff_quadShear2DFlow :
    ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ ↦ quadShear2DFlow p.1 p.2) := by
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [quadShear2DFlow] <;> fun_prop

/-- `C^∞` smoothness of `PaperLib.ODE.quadShear2D`. -/
theorem contDiff_quadShear2D : ContDiff ℝ ∞ quadShear2D := by
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [quadShear2D] <;> fun_prop

private lemma coordDeriv_quadShear2DFlow0 (x : Fin 2 → ℝ) (t : ℝ) :
    MultiIndex.coordDeriv ℝ 0 (fun y ↦ quadShear2DFlow y t 0) x = Real.exp t ∧
    MultiIndex.coordDeriv ℝ 1 (fun y ↦ quadShear2DFlow y t 0) x =
      2 * x 1 * (Real.exp (4 * t) - Real.exp t) / 3 := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p1 x := p1.hasFDerivAt
  have hf : HasFDerivAt (fun y : Fin 2 → ℝ ↦ quadShear2DFlow y t 0)
      ((Real.exp t) • p0 + ((2 * x 1 * (Real.exp (4 * t) - Real.exp t) / 3)) • p1) x := by
    convert (hp0.const_mul (Real.exp t)).add
      ((hp1.pow 2).const_mul ((Real.exp (4 * t) - Real.exp t) / 3)) using 1
    · ext y; simp [quadShear2DFlow]; ring
    · ext v; simp [p0, p1]; ring
  constructor <;> (rw [MultiIndex.coordDeriv_apply, hf.fderiv]; simp [p0, p1])

private lemma coordDeriv_quadShear2DFlow1 (x : Fin 2 → ℝ) (t : ℝ) :
    MultiIndex.coordDeriv ℝ 0 (fun y ↦ quadShear2DFlow y t 1) x = 0 ∧
    MultiIndex.coordDeriv ℝ 1 (fun y ↦ quadShear2DFlow y t 1) x = Real.exp (2 * t) := by
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p1 x := p1.hasFDerivAt
  have hf : HasFDerivAt (fun y : Fin 2 → ℝ ↦ quadShear2DFlow y t 1)
      ((Real.exp (2 * t)) • p1) x := by
    convert hp1.const_mul (Real.exp (2 * t)) using 1
    ext y; simp [quadShear2DFlow]; ring
  constructor <;> (rw [MultiIndex.coordDeriv_apply, hf.fderiv]; simp [p1])

/-- Explicit state transition matrix `Φ(t, 0)` of `PaperLib.ODE.quadShear2DFlow`. -/
theorem stateTransitionMatrix_quadShear2DFlow (x : Fin 2 → ℝ) (t : ℝ) :
    stateTransitionMatrix quadShear2DFlow x t 0 =
      Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => Real.exp t
        | 0, 1 => 2 * x 1 * (Real.exp (4 * t) - Real.exp t) / 3
        | 1, 0 => 0
        | 1, 1 => Real.exp (2 * t)) := by
  ext i j; rw [stateTransitionMatrix_apply, sub_zero]
  fin_cases i <;> fin_cases j
  · exact (coordDeriv_quadShear2DFlow0 x t).1
  · exact (coordDeriv_quadShear2DFlow0 x t).2
  · exact (coordDeriv_quadShear2DFlow1 x t).1
  · exact (coordDeriv_quadShear2DFlow1 x t).2

/-- Explicit second-order state transition tensor entries of `PaperLib.ODE.quadShear2DFlow`
at `(t, 0)`. -/
theorem stateTransitionTensor_quadShear2DFlow_two (x : Fin 2 → ℝ) (t : ℝ) :
    stateTransitionTensor quadShear2DFlow 2 x t 0 0 ![1, 1] =
      2 * (Real.exp (4 * t) - Real.exp t) / 3 ∧
    stateTransitionTensor quadShear2DFlow 2 x t 0 0 ![0, 0] = 0 ∧
    stateTransitionTensor quadShear2DFlow 2 x t 0 0 ![0, 1] = 0 ∧
    stateTransitionTensor quadShear2DFlow 2 x t 0 0 ![1, 0] = 0 ∧
    ∀ j k : Fin 2, stateTransitionTensor quadShear2DFlow 2 x t 0 1 ![j, k] = 0 := by
  have hst : ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ ↦ quadShear2DFlow y (t - 0)) x :=
    (contDiff_quadShear2DFlow.of_le (by norm_num)).contDiffAt.comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have h00 : MultiIndex.coordDeriv ℝ 0 (fun z ↦ quadShear2DFlow z (t - 0) 0) =
      fun _ ↦ Real.exp t :=
    funext fun y ↦ by simpa using (coordDeriv_quadShear2DFlow0 y t).1
  have h01 : MultiIndex.coordDeriv ℝ 1 (fun z ↦ quadShear2DFlow z (t - 0) 0) =
      fun y ↦ 2 * y 1 * (Real.exp (4 * t) - Real.exp t) / 3 :=
    funext fun y ↦ by simpa using (coordDeriv_quadShear2DFlow0 y t).2
  have h10 : MultiIndex.coordDeriv ℝ 0 (fun z ↦ quadShear2DFlow z (t - 0) 1) = fun _ ↦ 0 :=
    funext fun y ↦ by simpa using (coordDeriv_quadShear2DFlow1 y t).1
  have h11 : MultiIndex.coordDeriv ℝ 1 (fun z ↦ quadShear2DFlow z (t - 0) 1) =
      fun _ ↦ Real.exp (2 * t) :=
    funext fun y ↦ by simpa using (coordDeriv_quadShear2DFlow1 y t).2
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p1 x := p1.hasFDerivAt
  have hd01 : HasFDerivAt
      (fun y : Fin 2 → ℝ ↦ 2 * y 1 * (Real.exp (4 * t) - Real.exp t) / 3)
      ((2 * (Real.exp (4 * t) - Real.exp t) / 3) • p1) x := by
    convert hp1.const_mul (2 * (Real.exp (4 * t) - Real.exp t) / 3) using 1
    ext y; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stateTransitionTensor_two_apply hst 0 1 1, h01, MultiIndex.coordDeriv_apply, hd01.fderiv]
    simp [p1]
  · rw [stateTransitionTensor_two_apply hst 0 0 0, h00, coordDeriv_const]
  · rw [stateTransitionTensor_two_apply hst 0 0 1, h01, MultiIndex.coordDeriv_apply, hd01.fderiv]
    simp [p1]
  · rw [stateTransitionTensor_two_apply hst 0 1 0, h00, coordDeriv_const]
  · intro j k; rw [stateTransitionTensor_two_apply hst 1 j k]
    fin_cases k
    · change MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ 0
          (fun z ↦ quadShear2DFlow z (t - 0) 1)) x = 0
      rw [h10, coordDeriv_const]
    · change MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ 1
          (fun z ↦ quadShear2DFlow z (t - 0) 1)) x = 0
      rw [h11, coordDeriv_const]

/-- Explicit order-2 Cauchy–Green strain matrix of `PaperLib.ODE.quadShear2DFlow`
at `(x, t, 0)`. -/
theorem cauchyGreenTensor_quadShear2DFlow_two (x : Fin 2 → ℝ) (t : ℝ) :
    (cauchyGreenTensor (fun p ↦ stateTransitionTensor quadShear2DFlow p x t 0) 2).toMatrix =
      Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => Real.exp (2 * t)
        | 0, 1 => 2 * x 1 * Real.exp t * (Real.exp (4 * t) - Real.exp t) / 3
        | 1, 0 => 2 * x 1 * Real.exp t * (Real.exp (4 * t) - Real.exp t) / 3
        | 1, 1 => 4 * x 1 ^ 2 * (Real.exp (4 * t) - Real.exp t) ^ 2 / 9 + Real.exp (4 * t)) := by
  rw [cauchyGreenTensor_two_stateTransitionTensor, stateTransitionMatrix_quadShear2DFlow]
  ext i j
  have hexp2 : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
  have hexp4 : Real.exp (2 * t) * Real.exp (2 * t) = Real.exp (4 * t) := by
    rw [← Real.exp_add]; ring_nf
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hexp2, hexp4] <;> ring

end ConcreteExample

end PaperLib.ODE
