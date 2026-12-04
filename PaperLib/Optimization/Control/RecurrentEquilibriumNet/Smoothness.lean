/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.RecurrentEquilibriumNet.DirectParameterization

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $C^\infty$-Smoothness of the Direct Acyclic REN Parameterization

This module proves global $C^\infty$-smoothness (`ContDiff ℝ (⊤ : ℕ∞ω)`) of the direct acyclic REN
parameterization constructed in
`PaperLib.Optimization.Control.RecurrentEquilibriumNet.DirectParameterization`:

1. General spectral-power composition smoothness for `storageMatrix`, `iqcMultiplier`, and
   `dynamicsBlock` over any normed real vector space `E`.
2. Global $C^\infty$-smoothness of every constructed matrix/scalar map composed with the
   unconstrained Euclidean bijection `equivEuclidean`: `storageMatrix`, `iqcMultiplier`,
   `multiplierLowerBound`, `strictLowerMatrix`, `baseFloor`, `couplingScale`, `residualMatrix`,
   `dynamicsBlock`, `stateMatrix`, `matrixB₁`, and `matrixB₂`.
3. `DirectAcyclicRENParams.unconstrained_euclidean_acyclic_ren_l2Gain_parameterization`:
   bundled unconstrained Euclidean theorem combining acyclicity, well-posedness, strict
   `ℓ₂`-gain dissipation LMI, incremental `ℓ₂`-gain at most `γ > 0`, global exponential contraction,
   and global $C^\infty$-smoothness of `P`, `Λ`, and all 9 REN blocks `(A, B₁, B₂, C₁, D₁₁, D₁₂,
   C₂, D₂₁, D₂₂)`.

## Main declarations

- `PaperLib.Optimization.DirectAcyclicRENParams.contDiff_storageMatrix`, `.contDiff_iqcMultiplier`,
  `.contDiff_dynamicsBlock`.
- `PaperLib.Optimization.DirectAcyclicRENParams.contDiff_euclidean_storageMatrix`,
  `.contDiff_euclidean_iqcMultiplier`, `.contDiff_euclidean_multiplierLowerBound`,
  `.contDiff_euclidean_strictLowerMatrix`, `.contDiff_euclidean_baseFloor`,
  `.contDiff_euclidean_couplingScale`, `.contDiff_euclidean_residualMatrix`,
  `.contDiff_euclidean_dynamicsBlock`, `.contDiff_euclidean_stateMatrix`,
  `.contDiff_euclidean_matrixB₁`, `.contDiff_euclidean_matrixB₂`.
- `PaperLib.Optimization.DirectAcyclicRENParams` theorem
  `unconstrained_euclidean_acyclic_ren_l2Gain_parameterization`.
-/

public section

noncomputable section

open Matrix
open scoped ContDiff Matrix

namespace PaperLib.Optimization

namespace DirectAcyclicRENParams

section SmoothnessHelpers

open scoped Matrix.Norms.Frobenius

private lemma frobSq_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    ‖M‖ ^ 2 = ∑ i : ι, ∑ j : κ, M i j ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : κ, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.rpow_two, ← Real.rpow_mul hsum_nn,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma strictLowerMatrix_apply_eq_sum {n_x n_v n_u n_y : ℕ}
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) (i j : Fin n_v) :
    let M : Matrix (Fin n_v) (Fin n_v) ℝ :=
      Matrix.diagonal p.iqcMultiplier * p.strictLowerRaw +
        p.strictLowerRawᵀ * Matrix.diagonal p.iqcMultiplier
    p.strictLowerMatrix i j =
      (p.multiplierLowerBound / Real.sqrt (1 + ∑ r, ∑ c, M r c ^ 2)) *
        p.strictLowerRaw i j := by
  simp [strictLowerMatrix_apply, frobSq_eq]

private lemma couplingScale_eq_sum {n_x n_v n_u n_y : ℕ}
    (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    let diagΛ := Matrix.diagonal p.iqcMultiplier
    let off := Matrix.fromBlocks (0 : Matrix (Fin n_x) (Fin n_x) ℝ)
      (Matrix.fromCols (-(p.rawC₁ᵀ * diagΛ)) (p.rawC₂ᵀ * Sᵀ))
      (Matrix.fromRows (-(diagΛ * p.rawC₁)) (S * p.rawC₂))
      (Matrix.fromBlocks (0 : Matrix (Fin n_v) (Fin n_v) ℝ) (p.rawD₂₁ᵀ * Sᵀ - diagΛ * p.rawD₁₂)
        (S * p.rawD₂₁ - p.rawD₁₂ᵀ * diagΛ) (S * p.rawD₂₂ + p.rawD₂₂ᵀ * Sᵀ))
    let qterm := (Matrix.fromCols p.rawC₂ (Matrix.fromCols p.rawD₂₁ p.rawD₂₂))ᵀ * Q *
      Matrix.fromCols p.rawC₂ (Matrix.fromCols p.rawD₂₁ p.rawD₂₂)
    p.couplingScale ε r_min Q S = p.baseFloor ε r_min /
      (2 * (1 + Real.sqrt (1 + ∑ i, ∑ j, off i j ^ 2) +
        Real.sqrt (1 + ∑ i, ∑ j, qterm i j ^ 2))) := by
  simp only [couplingScale_def, frobSq_eq]

private lemma dynamicsBlock_eq_sum {n_x n_v n_u n_y : ℕ}
    (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.dynamicsBlock ε r_min Q S R =
      (1 / Real.sqrt (1 + (∑ i, ∑ j, p.dynFactor i j ^ 2) + ε)) •
        (Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (p.storageMatrix ε) * p.dynFactor *
          Matrix.posSemidefRpow (1 / 2 : ℝ) (p.residualMatrix ε r_min Q S R)) := by
  simp only [dynamicsBlock_def, frobSq_eq]

end SmoothnessHelpers

/-! ### $C^\infty$-Smoothness of the Direct Parameterization Maps -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n_x n_v n_u n_y : ℕ}

private lemma contDiff_matrix_entry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : E → Matrix ι κ ℝ} (hf : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ f θ i j)) :
    open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) f := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let e : (ι → κ → ℝ) ≃L[ℝ] Matrix ι κ ℝ :=
    (LinearEquiv.refl ℝ (ι → κ → ℝ)).toContinuousLinearEquiv
  exact e.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hf i j)

private lemma contDiff_entry_of_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : E → Matrix ι κ ℝ}
    (hf : open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) f) (i : ι) (j : κ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ f θ i j) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix ι κ ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.contDiff.comp hf

private lemma contDiff_euclidean_field {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y := by intros; rfl)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c * f x := by intros; rfl) :
    ContDiff ℝ (⊤ : ℕ∞ω) f :=
  ({ toFun := f, map_add' := hadd, map_smul' := hsmul } :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff

private lemma contDiff_entry_smul {ι κ : Type*} {c : E → ℝ} {A : E → Matrix ι κ ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞ω) c) (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ A θ i j)) :
    ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (c θ • A θ) i j) := fun i j ↦ hc.mul (hA i j)

private lemma contDiff_entry_mul {ι κ μ : Type*} [Fintype κ]
    {A : E → Matrix ι κ ℝ} {B : E → Matrix κ μ ℝ}
    (hA : ∀ i k, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ A θ i k))
    (hB : ∀ k j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ B θ k j)) :
    ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (A θ * B θ) i j) := fun i j ↦ by
  simpa only [Matrix.mul_apply] using ContDiff.sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma contDiff_entry_diagonal {ι : Type*} [DecidableEq ι] {d : E → ι → ℝ}
    (hd : ∀ i, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ d θ i)) :
    ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Matrix.diagonal (d θ) i j) := fun i j ↦ by
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq] using hd i
  · simpa only [Matrix.diagonal_apply_ne _ hij] using
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞ω) (fun _ : E ↦ (0 : ℝ)))

private lemma contDiff_entry_fromCols {ι κ₁ κ₂ : Type*}
    {A : E → Matrix ι κ₁ ℝ} {B : E → Matrix ι κ₂ ℝ}
    (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ A θ i j))
    (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ B θ i j)) :
    ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Matrix.fromCols (A θ) (B θ) i j) := fun i j ↦ by
  rcases j with j | j
  · simpa only [Matrix.fromCols_apply_inl] using hA i j
  · simpa only [Matrix.fromCols_apply_inr] using hB i j

private lemma contDiff_entry_fromRows {ι₁ ι₂ κ : Type*}
    {A : E → Matrix ι₁ κ ℝ} {B : E → Matrix ι₂ κ ℝ}
    (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ A θ i j))
    (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ B θ i j)) :
    ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Matrix.fromRows (A θ) (B θ) i j) := fun i j ↦ by
  rcases i with i | i
  · simpa only [Matrix.fromRows_apply_inl] using hA i j
  · simpa only [Matrix.fromRows_apply_inr] using hB i j

private lemma contDiff_entry_fromBlocks {ι₁ ι₂ κ₁ κ₂ : Type*}
    {A₁₁ : E → Matrix ι₁ κ₁ ℝ} {A₁₂ : E → Matrix ι₁ κ₂ ℝ}
    {A₂₁ : E → Matrix ι₂ κ₁ ℝ} {A₂₂ : E → Matrix ι₂ κ₂ ℝ}
    (h₁₁ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ A₁₁ θ i j))
    (h₁₂ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ A₁₂ θ i j))
    (h₂₁ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ A₂₁ θ i j))
    (h₂₂ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ A₂₂ θ i j)) :
    ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Matrix.fromBlocks (A₁₁ θ) (A₁₂ θ) (A₂₁ θ) (A₂₂ θ) i j) :=
  fun i j ↦ by
    rcases i with i | i <;> rcases j with j | j
    · simpa only [Matrix.fromBlocks_apply₁₁] using h₁₁ i j
    · simpa only [Matrix.fromBlocks_apply₁₂] using h₁₂ i j
    · simpa only [Matrix.fromBlocks_apply₂₁] using h₂₁ i j
    · simpa only [Matrix.fromBlocks_apply₂₂] using h₂₂ i j

private lemma contDiff_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] {f : E → Matrix ι κ ℝ}
    (hf : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ f θ i j)) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ ∑ i : ι, ∑ j : κ, f θ i j ^ 2) :=
  ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hf i j).pow 2

private lemma contDiff_entry_couplingBlocks {Λ : E → Fin n_v → ℝ}
    (hΛ : ∀ i, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Λ θ i))
    {C₁ : E → Matrix (Fin n_v) (Fin n_x) ℝ} (hC₁ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ C₁ θ i j))
    {D₁₂ : E → Matrix (Fin n_v) (Fin n_u) ℝ}
    (hD₁₂ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ D₁₂ θ i j))
    {C₂ : E → Matrix (Fin n_y) (Fin n_x) ℝ} (hC₂ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ C₂ θ i j))
    {D₂₁ : E → Matrix (Fin n_y) (Fin n_v) ℝ}
    (hD₂₁ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ D₂₁ θ i j))
    {D₂₂ : E → Matrix (Fin n_y) (Fin n_u) ℝ}
    (hD₂₂ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ D₂₂ θ i j))
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ) :
    (∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦
      let diagΛ := Matrix.diagonal (Λ θ)
      (Matrix.fromBlocks (0 : Matrix (Fin n_x) (Fin n_x) ℝ)
        (Matrix.fromCols (-((C₁ θ)ᵀ * diagΛ)) ((C₂ θ)ᵀ * Sᵀ))
        (Matrix.fromRows (-(diagΛ * C₁ θ)) (S * C₂ θ))
        (Matrix.fromBlocks (0 : Matrix (Fin n_v) (Fin n_v) ℝ)
          ((D₂₁ θ)ᵀ * Sᵀ - diagΛ * D₁₂ θ) (S * D₂₁ θ - (D₁₂ θ)ᵀ * diagΛ)
          (S * D₂₂ θ + (D₂₂ θ)ᵀ * Sᵀ))) i j)) ∧
    (∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦
      let Cblk := Matrix.fromCols (C₂ θ) (Matrix.fromCols (D₂₁ θ) (D₂₂ θ))
      (Cblkᵀ * Q * Cblk) i j)) := by
  have hS : ∀ r c, ContDiff ℝ (⊤ : ℕ∞ω) (fun _ : E ↦ S r c) := fun _ _ ↦ contDiff_const
  have hSt : ∀ r c, ContDiff ℝ (⊤ : ℕ∞ω) (fun _ : E ↦ Sᵀ r c) := fun _ _ ↦ contDiff_const
  have hQ : ∀ r c, ContDiff ℝ (⊤ : ℕ∞ω) (fun _ : E ↦ Q r c) := fun _ _ ↦ contDiff_const
  have hZxx : ∀ r c, ContDiff ℝ (⊤ : ℕ∞ω)
      (fun _ : E ↦ (0 : Matrix (Fin n_x) (Fin n_x) ℝ) r c) := fun _ _ ↦ contDiff_const
  have hZvv : ∀ r c, ContDiff ℝ (⊤ : ℕ∞ω)
      (fun _ : E ↦ (0 : Matrix (Fin n_v) (Fin n_v) ℝ) r c) := fun _ _ ↦ contDiff_const
  have hdΛ := contDiff_entry_diagonal hΛ
  have hC1Λ := contDiff_entry_mul (A := fun θ ↦ (C₁ θ)ᵀ) (fun r c ↦ hC₁ c r) hdΛ
  have hΛC1 := contDiff_entry_mul hdΛ hC₁
  have hC2S := contDiff_entry_mul (A := fun θ ↦ (C₂ θ)ᵀ) (B := fun _ ↦ Sᵀ) (fun r c ↦ hC₂ c r) hSt
  have hSC2 := contDiff_entry_mul (A := fun _ ↦ S) hS hC₂
  have hD21S := contDiff_entry_mul (A := fun θ ↦ (D₂₁ θ)ᵀ) (B := fun _ ↦ Sᵀ)
    (fun r c ↦ hD₂₁ c r) hSt
  have hSD21 := contDiff_entry_mul (A := fun _ ↦ S) hS hD₂₁
  have hΛD12 := contDiff_entry_mul hdΛ hD₁₂
  have hD12Λ := contDiff_entry_mul (A := fun θ ↦ (D₁₂ θ)ᵀ) (fun r c ↦ hD₁₂ c r) hdΛ
  have hSD22 := contDiff_entry_mul (A := fun _ ↦ S) hS hD₂₂
  have hD22S := contDiff_entry_mul (A := fun θ ↦ (D₂₂ θ)ᵀ) (B := fun _ ↦ Sᵀ)
    (fun r c ↦ hD₂₂ c r) hSt
  have hCblk := contDiff_entry_fromCols hC₂ (contDiff_entry_fromCols hD₂₁ hD₂₂)
  let Cblk := fun θ ↦ Matrix.fromCols (C₂ θ) (Matrix.fromCols (D₂₁ θ) (D₂₂ θ))
  refine ⟨contDiff_entry_fromBlocks (A₁₁ := fun _ ↦ 0) hZxx
      (contDiff_entry_fromCols (A := fun θ ↦ -((C₁ θ)ᵀ * Matrix.diagonal (Λ θ)))
        (fun r c ↦ (hC1Λ r c).neg) hC2S)
      (contDiff_entry_fromRows (A := fun θ ↦ -(Matrix.diagonal (Λ θ) * C₁ θ))
        (fun r c ↦ (hΛC1 r c).neg) hSC2)
      (contDiff_entry_fromBlocks (A₁₁ := fun _ ↦ 0) hZvv
        (fun r c ↦ (hD21S r c).sub (hΛD12 r c)) (fun r c ↦ (hSD21 r c).sub (hD12Λ r c))
        (fun r c ↦ (hSD22 r c).add (hD22S r c))),
    contDiff_entry_mul (contDiff_entry_mul (A := fun θ ↦ (Cblk θ)ᵀ) (B := fun _ ↦ Q)
      (fun r c ↦ hCblk c r) hQ) hCblk⟩

/-- Smoothness of `θ ↦ P(θ) = storageFactor(θ)ᵀ storageFactor(θ) + ε • 1`. -/
theorem contDiff_storageMatrix (ε : ℝ) {storageFactor : E → Matrix (Fin n_x) (Fin n_x) ℝ}
    (hXP : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ storageFactor θ i j)) :
    open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦
      (storageFactor θ)ᵀ * storageFactor θ + ε • (1 : Matrix (Fin n_x) (Fin n_x) ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  refine contDiff_matrix_entry fun i j ↦ ?_
  have hmul : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun θ ↦ ∑ k : Fin n_x, storageFactor θ k i * storageFactor θ k j) :=
    ContDiff.sum fun k _ ↦ (hXP k i).mul (hXP k j)
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply] using
    hmul.add contDiff_const

/-- Smoothness of `θ ↦ (fun i ↦ exp (logMultiplier θ i))`. -/
theorem contDiff_iqcMultiplier {logMultiplier : E → Fin n_v → ℝ}
    (hΛ : ∀ i, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ logMultiplier θ i)) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ i ↦ Real.exp (logMultiplier θ i)) :=
  contDiff_pi.mpr fun i ↦ (hΛ i).exp

/-- Smoothness of `θ ↦ (P(θ))^{-1/2} * Z(θ) * (ℛ(θ))^{1/2} / √(1 + ‖Z(θ)‖_F² + ε)`. -/
theorem contDiff_dynamicsBlock {ε : ℝ} (hε : 0 < ε)
    {P : E → Matrix (Fin n_x) (Fin n_x) ℝ}
    {ℛ : E → Matrix (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ}
    {Z : E → Matrix (Fin n_x) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ}
    (hP_cd : open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) P)
    (hP_pd : ∀ θ, (P θ).PosDef)
    (hℛ_cd : open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) ℛ)
    (hℛ_pd : ∀ θ, (ℛ θ).PosDef)
    (hZ_cd : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Z θ i j)) :
    open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦
      (1 / Real.sqrt (1 + (∑ i, ∑ j, Z θ i j ^ 2) + ε)) •
        (Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (P θ) * Z θ *
          Matrix.posSemidefRpow (1 / 2 : ℝ) (ℛ θ))) := by
  open scoped Matrix.Norms.L2Operator in
  have hP_rpow : ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (P θ)) :=
    contDiffOn_univ.mp
      (Matrix.contDiffOn_posSemidefRpow_comp_posDef _ hP_cd.contDiffOn (fun θ _ ↦ hP_pd θ))
  have hℛ_rpow : ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Matrix.posSemidefRpow (1 / 2 : ℝ) (ℛ θ)) :=
    contDiffOn_univ.mp
      (Matrix.contDiffOn_posSemidefRpow_comp_posDef _ hℛ_cd.contDiffOn (fun θ _ ↦ hℛ_pd θ))
  have hrad_pos : ∀ θ, 0 < 1 + (∑ i, ∑ j, Z θ i j ^ 2) + ε := fun θ ↦ by
    have : 0 ≤ ∑ i, ∑ j, Z θ i j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hden := ((contDiff_const.add (contDiff_sum_sq hZ_cd)).add contDiff_const).sqrt
    fun θ ↦ (hrad_pos θ).ne'
  have hscale : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun θ ↦ 1 / Real.sqrt (1 + (∑ i, ∑ j, Z θ i j ^ 2) + ε)) :=
    (contDiff_const : ContDiff ℝ (⊤ : ℕ∞ω) (fun _ : E ↦ (1 : ℝ))).div hden
      fun θ ↦ (Real.sqrt_pos.mpr (hrad_pos θ)).ne'
  refine contDiff_matrix_entry fun i j ↦ ?_
  exact hscale.mul (contDiff_entry_mul
    (contDiff_entry_mul (fun r c ↦ contDiff_entry_of_matrix hP_rpow r c) hZ_cd)
    (fun r c ↦ contDiff_entry_of_matrix hℛ_rpow r c) i j)

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).storageMatrix ε`. -/
theorem contDiff_euclidean_storageMatrix (n_x n_v n_u n_y : ℕ) (ε : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).storageMatrix ε) := by
  open scoped Matrix.Norms.L2Operator in
  simp only [storageMatrix_def]
  exact contDiff_storageMatrix ε fun _ _ ↦ contDiff_euclidean_field _

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).iqcMultiplier`. -/
theorem contDiff_euclidean_iqcMultiplier (n_x n_v n_u n_y : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).iqcMultiplier) := by
  simp only [iqcMultiplier_def]
  exact contDiff_iqcMultiplier fun _ ↦ contDiff_euclidean_field _

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).multiplierLowerBound`. -/
theorem contDiff_euclidean_multiplierLowerBound (n_x n_v n_u n_y : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).multiplierLowerBound) := by
  simp only [multiplierLowerBound_def]
  have hexp : ∀ i : Fin n_v, ContDiff ℝ (⊤ : ℕ∞ω)
      (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
        Real.exp (-(equivEuclidean n_x n_v n_u n_y θ).logMultiplier i)) :=
    fun i ↦ (contDiff_euclidean_field _).neg.exp
  have hden_pos : ∀ θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)),
      0 < 1 + ∑ i : Fin n_v, Real.exp (-(equivEuclidean n_x n_v n_u n_y θ).logMultiplier i) :=
    fun θ ↦ by
      have : 0 ≤ ∑ i : Fin n_v, Real.exp (-(equivEuclidean n_x n_v n_u n_y θ).logMultiplier i) :=
        Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      linarith
  exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun _ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦ (1 : ℝ))).div
    (contDiff_const.add (ContDiff.sum fun i _ ↦ hexp i)) fun θ ↦ (hden_pos θ).ne'

private lemma contDiff_entry_euclidean_strictLowerMatrix (n_x n_v n_u n_y : ℕ) (i j : Fin n_v) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).strictLowerMatrix i j) := by
  let pOf := equivEuclidean n_x n_v n_u n_y
  have hΛ : ∀ k : Fin n_v, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (pOf θ).iqcMultiplier k) :=
    fun k ↦ by
      simpa only [iqcMultiplier_apply] using
        (contDiff_euclidean_field (fun θ ↦ (pOf θ).logMultiplier k)).exp
  have hdiag := contDiff_entry_diagonal hΛ
  have hraw : ∀ r c : Fin n_v, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (pOf θ).strictLowerRaw r c) :=
    fun r c ↦ by
      by_cases hrc : c < r
      · simpa only [strictLowerRaw_apply, hrc, ↓reduceIte] using
          contDiff_euclidean_field (fun θ ↦ (pOf θ).X₁₁ r c)
      · simpa only [strictLowerRaw_apply, hrc, ↓reduceIte] using (contDiff_const :
          ContDiff ℝ (⊤ : ℕ∞ω)
            (fun _ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦ (0 : ℝ)))
  let M := fun θ ↦ Matrix.diagonal (pOf θ).iqcMultiplier * (pOf θ).strictLowerRaw +
    (pOf θ).strictLowerRawᵀ * Matrix.diagonal (pOf θ).iqcMultiplier
  have hM : ∀ r c, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ M θ r c) := fun r c ↦
    (contDiff_entry_mul hdiag hraw r c).add
      (contDiff_entry_mul (A := fun θ ↦ (pOf θ).strictLowerRawᵀ) (fun a b ↦ hraw b a) hdiag r c)
  have hrad_pos : ∀ θ, 0 < 1 + ∑ r : Fin n_v, ∑ c : Fin n_v, M θ r c ^ 2 := fun θ ↦ by
    have : 0 ≤ ∑ r : Fin n_v, ∑ c : Fin n_v, M θ r c ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun θ ↦ Real.sqrt (1 + ∑ r : Fin n_v, ∑ c : Fin n_v, M θ r c ^ 2)) :=
    (contDiff_const.add (contDiff_sum_sq hM)).sqrt fun θ ↦ (hrad_pos θ).ne'
  have hs : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun θ ↦ (pOf θ).multiplierLowerBound /
        Real.sqrt (1 + ∑ r : Fin n_v, ∑ c : Fin n_v, M θ r c ^ 2)) :=
    (contDiff_euclidean_multiplierLowerBound n_x n_v n_u n_y).div hsqrt
      fun θ ↦ (Real.sqrt_pos.mpr (hrad_pos θ)).ne'
  simp_rw [strictLowerMatrix_apply_eq_sum]
  exact hs.mul (hraw i j)

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).strictLowerMatrix`. -/
theorem contDiff_euclidean_strictLowerMatrix (n_x n_v n_u n_y : ℕ) :
    open scoped Matrix.Norms.L2Operator in
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).strictLowerMatrix) :=
  contDiff_matrix_entry (contDiff_entry_euclidean_strictLowerMatrix n_x n_v n_u n_y)

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).baseFloor ε r_min` for `ε > 0`, `r_min > 0`. -/
theorem contDiff_euclidean_baseFloor (n_x n_v n_u n_y : ℕ) {ε r_min : ℝ}
    (hε : 0 < ε) (hr : 0 < r_min) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).baseFloor ε r_min) := by
  simp only [baseFloor_def]
  have hm_cd := contDiff_euclidean_multiplierLowerBound n_x n_v n_u n_y
  have hden : ∀ θ, 0 < 1 / ε + 1 / (equivEuclidean n_x n_v n_u n_y θ).multiplierLowerBound +
      1 / r_min := fun θ ↦ by
    have := (equivEuclidean n_x n_v n_u n_y θ).multiplierLowerBound_pos; positivity
  exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun _ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦ (1 / 2 : ℝ))).div
    ((contDiff_const.add (contDiff_const.div hm_cd
      fun θ ↦ (equivEuclidean n_x n_v n_u n_y θ).multiplierLowerBound_pos.ne')).add contDiff_const)
    fun θ ↦ (hden θ).ne'

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).couplingScale ε r_min Q S`. -/
theorem contDiff_euclidean_couplingScale (n_x n_v n_u n_y : ℕ) {ε r_min : ℝ}
    (hε : 0 < ε) (hr : 0 < r_min)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).couplingScale ε r_min Q S) := by
  let pOf := equivEuclidean n_x n_v n_u n_y
  have hΛ : ∀ k : Fin n_v, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (pOf θ).iqcMultiplier k) :=
    fun k ↦ by
      simpa only [iqcMultiplier_apply] using
        (contDiff_euclidean_field (fun θ ↦ (pOf θ).logMultiplier k)).exp
  obtain ⟨hoff, hqterm⟩ := contDiff_entry_couplingBlocks hΛ
    (fun r c ↦ contDiff_euclidean_field (fun θ ↦ (pOf θ).rawC₁ r c))
    (fun r c ↦ contDiff_euclidean_field (fun θ ↦ (pOf θ).rawD₁₂ r c))
    (fun r c ↦ contDiff_euclidean_field (fun θ ↦ (pOf θ).rawC₂ r c))
    (fun r c ↦ contDiff_euclidean_field (fun θ ↦ (pOf θ).rawD₂₁ r c))
    (fun r c ↦ contDiff_euclidean_field (fun θ ↦ (pOf θ).rawD₂₂ r c)) Q S
  let off := fun θ ↦ Matrix.fromBlocks (0 : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Matrix.fromCols (-((pOf θ).rawC₁ᵀ * Matrix.diagonal (pOf θ).iqcMultiplier))
      ((pOf θ).rawC₂ᵀ * Sᵀ))
    (Matrix.fromRows (-(Matrix.diagonal (pOf θ).iqcMultiplier * (pOf θ).rawC₁)) (S * (pOf θ).rawC₂))
    (Matrix.fromBlocks (0 : Matrix (Fin n_v) (Fin n_v) ℝ)
      ((pOf θ).rawD₂₁ᵀ * Sᵀ - Matrix.diagonal (pOf θ).iqcMultiplier * (pOf θ).rawD₁₂)
      (S * (pOf θ).rawD₂₁ - (pOf θ).rawD₁₂ᵀ * Matrix.diagonal (pOf θ).iqcMultiplier)
      (S * (pOf θ).rawD₂₂ + (pOf θ).rawD₂₂ᵀ * Sᵀ))
  let qterm := fun θ ↦ (Matrix.fromCols (pOf θ).rawC₂ (Matrix.fromCols (pOf θ).rawD₂₁
    (pOf θ).rawD₂₂))ᵀ * Q * Matrix.fromCols (pOf θ).rawC₂ (Matrix.fromCols (pOf θ).rawD₂₁
      (pOf θ).rawD₂₂)
  have h1_off : ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Real.sqrt (1 + ∑ i, ∑ j, off θ i j ^ 2)) :=
    (contDiff_const.add (contDiff_sum_sq hoff)).sqrt fun θ ↦ by
      have : 0 ≤ ∑ i, ∑ j, off θ i j ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  have h1_q : ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ Real.sqrt (1 + ∑ i, ∑ j, qterm θ i j ^ 2)) :=
    (contDiff_const.add (contDiff_sum_sq hqterm)).sqrt fun θ ↦ by
      have : 0 ≤ ∑ i, ∑ j, qterm θ i j ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  simp_rw [couplingScale_eq_sum]
  exact (contDiff_euclidean_baseFloor n_x n_v n_u n_y hε hr).div
    (contDiff_const.mul ((contDiff_const.add h1_off).add h1_q)) fun θ ↦ by positivity

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).residualMatrix ε r_min Q S R`. -/
theorem contDiff_euclidean_residualMatrix (n_x n_v n_u n_y : ℕ) {ε r_min : ℝ}
    (hε : 0 < ε) (hr : 0 < r_min) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).residualMatrix ε r_min Q S R) := by
  open scoped Matrix.Norms.L2Operator in
  let pOf := equivEuclidean n_x n_v n_u n_y
  have hα := contDiff_euclidean_couplingScale n_x n_v n_u n_y hε hr Q S
  have hP := fun i j ↦
    contDiff_entry_of_matrix (contDiff_euclidean_storageMatrix n_x n_v n_u n_y ε) i j
  have hΛ : ∀ k : Fin n_v, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (pOf θ).iqcMultiplier k) :=
    fun k ↦ by
      simpa only [iqcMultiplier_apply] using
        (contDiff_euclidean_field (fun θ ↦ (pOf θ).logMultiplier k)).exp
  have hdiagΛ := contDiff_entry_diagonal hΛ
  have hD11 := contDiff_entry_euclidean_strictLowerMatrix n_x n_v n_u n_y
  have hW : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦
      ((2 : ℝ) • Matrix.diagonal (pOf θ).iqcMultiplier -
        Matrix.diagonal (pOf θ).iqcMultiplier * (pOf θ).strictLowerMatrix -
        (pOf θ).strictLowerMatrixᵀ * Matrix.diagonal (pOf θ).iqcMultiplier) i j) :=
    fun i j ↦ (((contDiff_const.mul (hdiagΛ i j)).sub (contDiff_entry_mul hdiagΛ hD11 i j)).sub
      (contDiff_entry_mul (A := fun θ ↦ (pOf θ).strictLowerMatrixᵀ)
        (fun r c ↦ hD11 c r) hdiagΛ i j))
  have hdiagBlk := contDiff_entry_fromBlocks hP
    (A₁₂ := fun _ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (0 : Matrix (Fin n_x) (Fin n_v ⊕ Fin n_u) ℝ)) (fun _ _ ↦ contDiff_const)
    (A₂₁ := fun _ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (0 : Matrix (Fin n_v ⊕ Fin n_u) (Fin n_x) ℝ)) (fun _ _ ↦ contDiff_const)
    (contDiff_entry_fromBlocks hW
      (A₁₂ := fun _ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
        (0 : Matrix (Fin n_v) (Fin n_u) ℝ)) (fun _ _ ↦ contDiff_const)
      (A₂₁ := fun _ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
        (0 : Matrix (Fin n_u) (Fin n_v) ℝ)) (fun _ _ ↦ contDiff_const)
      (A₂₂ := fun _ ↦ R) fun _ _ ↦ contDiff_const)
  obtain ⟨hoff, hquad⟩ := contDiff_entry_couplingBlocks hΛ
    (C₁ := fun θ ↦ (pOf θ).matrixC₁ ε r_min Q S)
    (fun r c ↦ hα.mul (contDiff_euclidean_field (fun θ ↦ (pOf θ).rawC₁ r c)))
    (D₁₂ := fun θ ↦ (pOf θ).matrixD₁₂ ε r_min Q S)
    (fun r c ↦ hα.mul (contDiff_euclidean_field (fun θ ↦ (pOf θ).rawD₁₂ r c)))
    (C₂ := fun θ ↦ (pOf θ).matrixC₂ ε r_min Q S)
    (fun r c ↦ hα.mul (contDiff_euclidean_field (fun θ ↦ (pOf θ).rawC₂ r c)))
    (D₂₁ := fun θ ↦ (pOf θ).matrixD₂₁ ε r_min Q S)
    (fun r c ↦ hα.mul (contDiff_euclidean_field (fun θ ↦ (pOf θ).rawD₂₁ r c)))
    (D₂₂ := fun θ ↦ (pOf θ).matrixD₂₂ ε r_min Q S)
    (fun r c ↦ hα.mul (contDiff_euclidean_field (fun θ ↦ (pOf θ).rawD₂₂ r c))) Q S
  refine contDiff_matrix_entry fun i j ↦ ?_
  have hsum := ((hdiagBlk i j).add (hoff i j)).add (hquad i j)
  convert hsum using 2 with θ
  rcases i with ix | (iv | iu) <;> rcases j with jx | (jv | ju) <;>
    simp only [residualMatrix_def, Matrix.add_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.zero_apply] <;> ring

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).dynamicsBlock ε r_min Q S R`. -/
theorem contDiff_euclidean_dynamicsBlock (n_x n_v n_u n_y : ℕ) {ε r_min : ℝ}
    (hε : 0 < ε) (hr : 0 < r_min)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR_symm : R.IsSymm)
    (hR_lb : ∀ u : Fin n_u → ℝ, r_min * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u)) :
    open scoped Matrix.Norms.L2Operator in
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).dynamicsBlock ε r_min Q S R) := by
  open scoped Matrix.Norms.L2Operator in
  simp_rw [dynamicsBlock_eq_sum]
  exact contDiff_dynamicsBlock hε (contDiff_euclidean_storageMatrix n_x n_v n_u n_y ε)
    (fun θ ↦ (equivEuclidean n_x n_v n_u n_y θ).storageMatrix_posDef hε)
    (contDiff_euclidean_residualMatrix n_x n_v n_u n_y hε hr Q S R)
    (fun θ ↦ (equivEuclidean n_x n_v n_u n_y θ).residualMatrix_posDef hε hr hQ S hR_symm hR_lb)
    (fun _ _ ↦ contDiff_euclidean_field _)

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).stateMatrix ε r_min Q S R`. -/
theorem contDiff_euclidean_stateMatrix (n_x n_v n_u n_y : ℕ) {ε r_min : ℝ}
    (hε : 0 < ε) (hr : 0 < r_min)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR_symm : R.IsSymm)
    (hR_lb : ∀ u : Fin n_u → ℝ, r_min * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u)) :
    open scoped Matrix.Norms.L2Operator in
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).stateMatrix ε r_min Q S R) := by
  open scoped Matrix.Norms.L2Operator in
  have hdyn := contDiff_euclidean_dynamicsBlock n_x n_v n_u n_y hε hr hQ S hR_symm hR_lb
  exact contDiff_matrix_entry fun i j ↦ contDiff_entry_of_matrix hdyn i (Sum.inl j)

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).matrixB₁ ε r_min Q S R`. -/
theorem contDiff_euclidean_matrixB₁ (n_x n_v n_u n_y : ℕ) {ε r_min : ℝ}
    (hε : 0 < ε) (hr : 0 < r_min)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR_symm : R.IsSymm)
    (hR_lb : ∀ u : Fin n_u → ℝ, r_min * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u)) :
    open scoped Matrix.Norms.L2Operator in
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).matrixB₁ ε r_min Q S R) := by
  open scoped Matrix.Norms.L2Operator in
  have hdyn := contDiff_euclidean_dynamicsBlock n_x n_v n_u n_y hε hr hQ S hR_symm hR_lb
  exact contDiff_matrix_entry fun i j ↦ contDiff_entry_of_matrix hdyn i (Sum.inr (Sum.inl j))

/-- Smoothness of `θ ↦ (equivEuclidean ... θ).matrixB₂ ε r_min Q S R`. -/
theorem contDiff_euclidean_matrixB₂ (n_x n_v n_u n_y : ℕ) {ε r_min : ℝ}
    (hε : 0 < ε) (hr : 0 < r_min)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR_symm : R.IsSymm)
    (hR_lb : ∀ u : Fin n_u → ℝ, r_min * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u)) :
    open scoped Matrix.Norms.L2Operator in
    ContDiff ℝ (⊤ : ℕ∞ω) (fun θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ↦
      (equivEuclidean n_x n_v n_u n_y θ).matrixB₂ ε r_min Q S R) := by
  open scoped Matrix.Norms.L2Operator in
  have hdyn := contDiff_euclidean_dynamicsBlock n_x n_v n_u n_y hε hr hQ S hR_symm hR_lb
  exact contDiff_matrix_entry fun i j ↦ contDiff_entry_of_matrix hdyn i (Sum.inr (Sum.inr j))

/-- **Unconstrained Euclidean direct parameterization of acyclic RENs with `ℓ₂`-gain `γ > 0`.** -/
theorem unconstrained_euclidean_acyclic_ren_l2Gain_parameterization
    (n_x n_v n_u n_y : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act) :
    let Q : Matrix (Fin n_y) (Fin n_y) ℝ := -γ⁻¹ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ)
    let R : Matrix (Fin n_u) (Fin n_u) ℝ := γ • (1 : Matrix (Fin n_u) (Fin n_u) ℝ)
    let netOf := euclideanL2GainNet n_x n_v n_u n_y γ act hact
    let POf := fun θ ↦ (equivEuclidean n_x n_v n_u n_y θ).storageMatrix 1
    let ΛOf := fun θ ↦ (equivEuclidean n_x n_v n_u n_y θ).iqcMultiplier
    (∀ θ, (netOf θ).act = act ∧ (netOf θ).IsAcyclic ∧ (netOf θ).IsWellPosed ∧
      (POf θ).PosDef ∧ (∀ i, 0 < ΛOf θ i) ∧
      ((netOf θ).dissipationLMIMatrix (POf θ) (ΛOf θ) Q 0 R).PosDef) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)))
      (x₀ : Fin n_x → ℝ) (u₁ u₂ : ℕ → Fin n_u → ℝ) (T : ℕ),
      let hwp := euclideanL2GainNet_isWellPosed n_x n_v n_u n_y γ act hact θ
      let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ (netOf θ).nextState hwp) x₀ u₁
      let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ (netOf θ).nextState hwp) x₀ u₂
      ∑ t ∈ Finset.range (T + 1),
        ((netOf θ).output hwp (x₁ t) (u₁ t) - (netOf θ).output hwp (x₂ t) (u₂ t)) ⬝ᵥ
          ((netOf θ).output hwp (x₁ t) (u₁ t) - (netOf θ).output hwp (x₂ t) (u₂ t)) ≤
        γ ^ 2 * ∑ t ∈ Finset.range (T + 1), (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t)) ∧
    (∀ θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)),
      let hwp := euclideanL2GainNet_isWellPosed n_x n_v n_u n_y γ act hact θ
      ∃ κ ρ : ℝ, 1 ≤ κ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (x₀₁ x₀₂ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (t : ℕ),
          ‖(WithLp.toLp 2
            (PaperLib.Dynamics.stateRollout (fun _ ↦ (netOf θ).nextState hwp) x₀₁ u t -
              PaperLib.Dynamics.stateRollout (fun _ ↦ (netOf θ).nextState hwp) x₀₂ u t) :
            EuclideanSpace ℝ (Fin n_x))‖ ≤
            κ * ρ ^ t * ‖(WithLp.toLp 2 (x₀₁ - x₀₂) : EuclideanSpace ℝ (Fin n_x))‖) ∧
    ((open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) POf) ∧
     ContDiff ℝ (⊤ : ℕ∞ω) ΛOf ∧
     (open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (netOf θ).A)) ∧
     (open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (netOf θ).B₁)) ∧
     (open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (netOf θ).B₂)) ∧
     (open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (netOf θ).C₁)) ∧
     (open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (netOf θ).D₁₁)) ∧
     (open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (netOf θ).D₁₂)) ∧
     (open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (netOf θ).C₂)) ∧
     (open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (netOf θ).D₂₁)) ∧
     (open scoped Matrix.Norms.L2Operator in ContDiff ℝ (⊤ : ℕ∞ω) (fun θ ↦ (netOf θ).D₂₂))) := by
  intro Q R netOf POf ΛOf
  have hQ_symm : Q.IsSymm := by simp [Q, Matrix.IsSymm]
  have hQ_neg : (-Q).PosSemidef := by
    rw [show -Q = γ⁻¹ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ) by simp [Q]]
    exact (Matrix.PosDef.one.smul (inv_pos.mpr hγ)).posSemidef
  have hR_symm : R.IsSymm := by simp [R, Matrix.IsSymm]
  have hR_lb : ∀ u : Fin n_u → ℝ, γ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u) := fun u ↦ by
    simp [R, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hα := contDiff_euclidean_couplingScale n_x n_v n_u n_y zero_lt_one hγ Q 0
  refine ⟨fun θ ↦ ?_, fun θ x₀ u₁ u₂ T ↦ ?_, fun θ ↦ ?_, ?_⟩
  · exact ⟨rfl, euclideanL2GainNet_isAcyclic _ _ _ _ _ _ _ θ,
      euclideanL2GainNet_isWellPosed _ _ _ _ _ _ _ θ,
      (equivEuclidean n_x n_v n_u n_y θ).storageMatrix_posDef zero_lt_one,
      (equivEuclidean n_x n_v n_u n_y θ).iqcMultiplier_pos,
      ((equivEuclidean n_x n_v n_u n_y θ).incrementalL2Gain zero_lt_one hγ act hact).1⟩
  · exact ((equivEuclidean n_x n_v n_u n_y θ).incrementalL2Gain zero_lt_one hγ act hact).2
      x₀ u₁ u₂ T
  · exact (equivEuclidean n_x n_v n_u n_y θ).contraction zero_lt_one hγ hQ_neg 0 hR_symm hR_lb
      act hact
  · open scoped Matrix.Norms.L2Operator in
    refine ⟨contDiff_euclidean_storageMatrix n_x n_v n_u n_y 1,
      contDiff_euclidean_iqcMultiplier n_x n_v n_u n_y,
      contDiff_euclidean_stateMatrix n_x n_v n_u n_y zero_lt_one hγ hQ_symm 0 hR_symm hR_lb,
      contDiff_euclidean_matrixB₁ n_x n_v n_u n_y zero_lt_one hγ hQ_symm 0 hR_symm hR_lb,
      contDiff_euclidean_matrixB₂ n_x n_v n_u n_y zero_lt_one hγ hQ_symm 0 hR_symm hR_lb,
      contDiff_matrix_entry (contDiff_entry_smul hα (fun _ _ ↦ contDiff_euclidean_field _)),
      contDiff_euclidean_strictLowerMatrix n_x n_v n_u n_y,
      contDiff_matrix_entry (contDiff_entry_smul hα (fun _ _ ↦ contDiff_euclidean_field _)),
      contDiff_matrix_entry (contDiff_entry_smul hα (fun _ _ ↦ contDiff_euclidean_field _)),
      contDiff_matrix_entry (contDiff_entry_smul hα (fun _ _ ↦ contDiff_euclidean_field _)),
      contDiff_matrix_entry (contDiff_entry_smul hα (fun _ _ ↦ contDiff_euclidean_field _))⟩

end Smoothness

end DirectAcyclicRENParams

end PaperLib.Optimization
