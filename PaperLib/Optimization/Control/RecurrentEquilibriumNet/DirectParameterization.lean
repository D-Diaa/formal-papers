/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Optimization.Control.RecurrentEquilibriumNet.DissipationIQC
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unconstrained Direct Parameterization of Acyclic RENs

This module constructs an explicit unconstrained parameterization of acyclic recurrent equilibrium
networks (aRENs) that automatically satisfy the strict discrete-time $(Q, S, R)$-dissipation LMI
`RecurrentEquilibriumNet.dissipationLMIMatrix P Λ Q S R` positive definite for every unconstrained
parameter tuple (and every unconstrained Euclidean parameter vector $\theta \in \mathbb{R}^N$).
Global $C^\infty$-smoothness of these maps is proved in
`PaperLib.Optimization.Control.RecurrentEquilibriumNet.Smoothness`.

## Construction overview

Given dimensions `(n_x, n_v, n_u, n_y)`, a strict margin `ε > 0`, and a supply-rate specification
`(Q, S, R)` with `Q.IsSymm`, `R.IsSymm`, and `r_min (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u)` (`r_min > 0`):

1. **Positive storage matrix and positive diagonal multiplier**:
   From unconstrained `storageFactor : Matrix (Fin n_x) (Fin n_x) ℝ` and
   `logMultiplier : Fin n_v → ℝ`, set `P = storageFactorᵀ * storageFactor + ε • 1`
   (so `P.PosDef`) and `Λ i = Real.exp (logMultiplier i)` (so `0 < Λ i`).
2. **Acyclic strictly lower-triangular coupling**:
   From unconstrained `X₁₁ : Matrix (Fin n_v) (Fin n_v) ℝ`, take its strictly lower-triangular part
   `D₁₁_raw` and rescale smoothly using the Mathlib Frobenius norm (`Matrix.Norms.Frobenius`) so
   that `W := 2 • diag Λ - diag Λ * D₁₁ - D₁₁ᵀ * diag Λ ≻ m_Λ • 1` strictly for all `θ`.
3. **Schur-safe rescaling of coupling/output blocks**:
   From unconstrained `(rawC₁, rawD₁₂, rawC₂, rawD₂₁, rawD₂₂)`, rescale the off-diagonal and output
   coupling perturbations by a Frobenius denominator so that the symmetric residual matrix
   `ℛ := base + Cblkᵀ * Q * Cblk` satisfies `ℛ.PosDef` for every unconstrained parameter tuple.
4. **Spectral-square-root dynamics block and Euclidean embedding**:
   From unconstrained `Z : Matrix (Fin n_x) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ`, set
   `Ablk := (1 / √(1 + ‖Z‖_F² + ε)) • (P^{-1/2} * Z * ℛ^{1/2})` using `Matrix.posSemidefRpow`
   at `s = -1/2` and `s = 1/2`. Then `ℛ - Ablkᵀ * P * Ablk ≻ 0` holds universally, and
   `equivEuclidean` identifies the parameter tuple with `EuclideanSpace ℝ (Fin paramDim)`.

## Main declarations

- `PaperLib.Optimization.DirectAcyclicRENParams`: unconstrained parameter tuple structure.
- `PaperLib.Optimization.DirectAcyclicRENParams.storageMatrix`, `.iqcMultiplier`,
  `.strictLowerMatrix`, `.couplingScale`, `.residualMatrix`, `.dynamicsBlock`,
  `.toRecurrentEquilibriumNet`.
- `PaperLib.Optimization.DirectAcyclicRENParams.storageMatrix_posDef`, `.iqcMultiplier_pos`,
  `.residualMatrix_posDef`, `.isAcyclic_toRecurrentEquilibriumNet`,
  `.isWellPosed_toRecurrentEquilibriumNet`, `.dissipationLMIMatrix_posDef`,
  `.satisfiesIncrementalQSRIQC`, `.contraction`, `.incrementalL2Gain`.
- `PaperLib.Optimization.DirectAcyclicRENParams.paramDim`, `.equivEuclidean`,
  `.euclideanL2GainNet`, `.euclideanL2GainNet_isAcyclic`, `.euclideanL2GainNet_isWellPosed`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace PaperLib.Optimization

/-! ### 1. Private Frobenius-Norm and Positive-Definiteness Helpers -/

section PrivateHelpers

open scoped Matrix.Norms.Frobenius

variable {ι κ : Type*}

private lemma frobSq_eq [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    ‖M‖ ^ 2 = ∑ i : ι, ∑ j : κ, M i j ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : κ, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.rpow_two, ← Real.rpow_mul hsum_nn,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma mulVec_dotProduct_le_frobSq [Fintype ι] [Fintype κ]
    (Z : Matrix ι κ ℝ) (x : κ → ℝ) :
    (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) ≤ ‖Z‖ ^ 2 * (x ⬝ᵥ x) := by
  rw [frobSq_eq]; unfold dotProduct mulVec; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun j ↦ Z i j) (g := x)

private lemma dotProduct_mulVec_abs_le_sqrt_frobSq [Fintype ι]
    (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ Real.sqrt (‖M‖ ^ 2) * (x ⬝ᵥ x) := by
  have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs : (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := by
    simpa [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := x) (g := M *ᵥ x)
  have hsq : |x ⬝ᵥ (M *ᵥ x)| ^ 2 ≤ (Real.sqrt (‖M‖ ^ 2) * (x ⬝ᵥ x)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (sq_nonneg _)]
    calc (x ⬝ᵥ (M *ᵥ x)) ^ 2
        ≤ (x ⬝ᵥ x) * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := hcs
      _ ≤ (x ⬝ᵥ x) * (‖M‖ ^ 2 * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left (mulVec_dotProduct_le_frobSq M x) hxx_nn
      _ = ‖M‖ ^ 2 * (x ⬝ᵥ x) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hxx_nn)

private lemma dotProduct_transpose_mul_self_nonneg [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (x : κ → ℝ) : 0 ≤ x ⬝ᵥ ((Xᵀ * X) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma posDef_transpose_mul_add_smul_one [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Xᵀ * X + ε • (1 : Matrix ι ι ℝ)).PosDef := by
  have hsymm : (Xᵀ * X + ε • (1 : Matrix ι ι ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, ?_⟩
  intro x hx
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := by_contra fun h ↦ hx (funext fun i ↦ not_not.mp (not_exists.mp h i))
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩
  have h1 := dotProduct_transpose_mul_self_nonneg X x
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  nlinarith

private lemma dotProduct_elim3 {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

end PrivateHelpers

/-! ### 2. Unconstrained Acyclic REN Parameter Space and Induced Matrices -/

/-- Unconstrained real parameter tuple for an acyclic recurrent equilibrium network (aREN) of
dimensions `(n_x, n_v, n_u, n_y)`. Every field is an arbitrary real matrix or vector with no
inequality or positive-definiteness constraints. -/
@[ext]
structure DirectAcyclicRENParams (n_x n_v n_u n_y : ℕ) where
  /-- Unconstrained factor for `P = storageFactorᵀ * storageFactor + ε • 1`. -/
  storageFactor : Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Unconstrained log-multipliers `λ_raw` defining `Λ_i = exp(λ_raw i) > 0`. -/
  logMultiplier : Fin n_v → ℝ
  /-- Unconstrained matrix whose strictly lower-triangular part defines the acyclic coupling. -/
  X₁₁ : Matrix (Fin n_v) (Fin n_v) ℝ
  /-- Unconstrained raw state-to-neuron weight matrix. -/
  rawC₁ : Matrix (Fin n_v) (Fin n_x) ℝ
  /-- Unconstrained raw input-to-neuron weight matrix. -/
  rawD₁₂ : Matrix (Fin n_v) (Fin n_u) ℝ
  /-- Unconstrained raw state-to-output weight matrix. -/
  rawC₂ : Matrix (Fin n_y) (Fin n_x) ℝ
  /-- Unconstrained raw neuron-to-output weight matrix. -/
  rawD₂₁ : Matrix (Fin n_y) (Fin n_v) ℝ
  /-- Unconstrained raw direct feedthrough matrix. -/
  rawD₂₂ : Matrix (Fin n_y) (Fin n_u) ℝ
  /-- Unconstrained dynamics factor `Z` mapped smoothly into `[A, B₁, B₂]`. -/
  dynFactor : Matrix (Fin n_x) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ
  /-- State bias `b_x`. -/
  bx : Fin n_x → ℝ
  /-- Neuron bias `b_v`. -/
  bv : Fin n_v → ℝ
  /-- Output bias `b_y`. -/
  by_ : Fin n_y → ℝ

namespace DirectAcyclicRENParams

section Construction

open scoped Matrix.Norms.Frobenius

variable {n_x n_v n_u n_y : ℕ}

/-- Positive-definite quadratic storage matrix `P(θ) = storageFactorᵀ storageFactor + ε • 1`. -/
def storageMatrix (ε : ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  p.storageFactorᵀ * p.storageFactor + ε • (1 : Matrix (Fin n_x) (Fin n_x) ℝ)

theorem storageMatrix_def (ε : ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.storageMatrix ε =
      p.storageFactorᵀ * p.storageFactor + ε • (1 : Matrix (Fin n_x) (Fin n_x) ℝ) := by rfl

/-- Positive diagonal neuron-IQC multiplier `Λ(θ)_i = exp(logMultiplier i) > 0`. -/
def iqcMultiplier (p : DirectAcyclicRENParams n_x n_v n_u n_y) : Fin n_v → ℝ :=
  fun i ↦ Real.exp (p.logMultiplier i)

theorem iqcMultiplier_def (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.iqcMultiplier = fun i ↦ Real.exp (p.logMultiplier i) := by rfl

@[simp, grind =] theorem iqcMultiplier_apply (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (i : Fin n_v) : p.iqcMultiplier i = Real.exp (p.logMultiplier i) := by rfl

/-- Strict positivity of every diagonal IQC multiplier coordinate `Λ(θ)_i > 0`. -/
theorem iqcMultiplier_pos (p : DirectAcyclicRENParams n_x n_v n_u n_y) (i : Fin n_v) :
    0 < p.iqcMultiplier i := Real.exp_pos _

/-- Strict positive-definiteness of the storage matrix `P(θ)` for every `ε > 0`. -/
theorem storageMatrix_posDef {ε : ℝ} (hε : 0 < ε)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) : (p.storageMatrix ε).PosDef :=
  posDef_transpose_mul_add_smul_one p.storageFactor hε

/-- Smooth lower bound `m_Λ(θ) = 1 / (1 + ∑_i exp(-logMultiplier i))` (`0 < m_Λ(θ) ≤ Λ(θ)_i`). -/
def multiplierLowerBound (p : DirectAcyclicRENParams n_x n_v n_u n_y) : ℝ :=
  1 / (1 + ∑ i : Fin n_v, Real.exp (-p.logMultiplier i))

theorem multiplierLowerBound_def (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.multiplierLowerBound = 1 / (1 + ∑ i : Fin n_v, Real.exp (-p.logMultiplier i)) := by rfl

/-- Positivity of `multiplierLowerBound p`. -/
theorem multiplierLowerBound_pos (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    0 < p.multiplierLowerBound := by
  have : 0 ≤ ∑ i : Fin n_v, Real.exp (-p.logMultiplier i) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  unfold multiplierLowerBound; positivity

/-- Every coordinate `iqcMultiplier p i` dominates `multiplierLowerBound p`. -/
theorem multiplierLowerBound_le_iqcMultiplier (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (i : Fin n_v) : p.multiplierLowerBound ≤ p.iqcMultiplier i := by
  unfold multiplierLowerBound iqcMultiplier
  have hden : 0 < 1 + ∑ j : Fin n_v, Real.exp (-p.logMultiplier j) := by
    have : 0 ≤ ∑ j : Fin n_v, Real.exp (-p.logMultiplier j) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    linarith
  rw [div_le_iff₀ hden]
  have hle : Real.exp (-p.logMultiplier i) ≤ ∑ j : Fin n_v, Real.exp (-p.logMultiplier j) :=
    Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (-p.logMultiplier j)).le) (Finset.mem_univ i)
  have h1 : Real.exp (p.logMultiplier i) * Real.exp (-p.logMultiplier i) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (p.logMultiplier i)]

/-- Unscaled strictly lower-triangular projection of `X₁₁`. -/
def strictLowerRaw (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_v) (Fin n_v) ℝ :=
  Matrix.of fun i j ↦ if j < i then p.X₁₁ i j else 0

theorem strictLowerRaw_def (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.strictLowerRaw = Matrix.of fun i j ↦ if j < i then p.X₁₁ i j else 0 := by rfl

@[simp, grind =] theorem strictLowerRaw_apply (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (i j : Fin n_v) : p.strictLowerRaw i j = if j < i then p.X₁₁ i j else 0 := by rfl

/-- Smooth strictly lower-triangular neuron coupling matrix `D₁₁(θ)`, rescaled so that
`2 • diag Λ - diag Λ * D₁₁ - D₁₁ᵀ * diag Λ ≻ m_Λ • 1` strictly for all `θ`. -/
def strictLowerMatrix (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_v) (Fin n_v) ℝ :=
  let M : Matrix (Fin n_v) (Fin n_v) ℝ :=
    Matrix.diagonal p.iqcMultiplier * p.strictLowerRaw +
      p.strictLowerRawᵀ * Matrix.diagonal p.iqcMultiplier
  (p.multiplierLowerBound / Real.sqrt (1 + ‖M‖ ^ 2)) • p.strictLowerRaw

theorem strictLowerMatrix_def (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.strictLowerMatrix =
      (p.multiplierLowerBound /
        Real.sqrt (1 + ‖Matrix.diagonal p.iqcMultiplier * p.strictLowerRaw +
          p.strictLowerRawᵀ * Matrix.diagonal p.iqcMultiplier‖ ^ 2)) • p.strictLowerRaw := by rfl

@[simp, grind =] theorem strictLowerMatrix_apply (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (i j : Fin n_v) : p.strictLowerMatrix i j =
      (p.multiplierLowerBound /
        Real.sqrt (1 + ‖Matrix.diagonal p.iqcMultiplier * p.strictLowerRaw +
          p.strictLowerRawᵀ * Matrix.diagonal p.iqcMultiplier‖ ^ 2)) *
        p.strictLowerRaw i j := by rfl

/-- Strict lower-triangularity of `strictLowerMatrix p`. -/
theorem strictLowerMatrix_apply_of_le (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    {i j : Fin n_v} (hij : i ≤ j) : p.strictLowerMatrix i j = 0 := by
  simp [not_lt.mpr hij]

/-- Smooth scalar reserve floor `m_base(θ) = (1 / 2) / (1 / ε + 1 / m_Λ + 1 / r_min)`. -/
def baseFloor (ε r_min : ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) : ℝ :=
  (1 / 2 : ℝ) / (1 / ε + 1 / p.multiplierLowerBound + 1 / r_min)

theorem baseFloor_def (ε r_min : ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.baseFloor ε r_min = (1 / 2 : ℝ) / (1 / ε + 1 / p.multiplierLowerBound + 1 / r_min) := by rfl

/-- Smooth coupling scale factor `α(θ) ∈ (0, 1]` ensuring `residualMatrix.PosDef` for all `θ`. -/
def couplingScale (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) : ℝ :=
  let diagΛ := Matrix.diagonal p.iqcMultiplier
  let off := Matrix.fromBlocks (0 : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Matrix.fromCols (-(p.rawC₁ᵀ * diagΛ)) (p.rawC₂ᵀ * Sᵀ))
    (Matrix.fromRows (-(diagΛ * p.rawC₁)) (S * p.rawC₂))
    (Matrix.fromBlocks (0 : Matrix (Fin n_v) (Fin n_v) ℝ) (p.rawD₂₁ᵀ * Sᵀ - diagΛ * p.rawD₁₂)
      (S * p.rawD₂₁ - p.rawD₁₂ᵀ * diagΛ) (S * p.rawD₂₂ + p.rawD₂₂ᵀ * Sᵀ))
  let Cblk := Matrix.fromCols p.rawC₂ (Matrix.fromCols p.rawD₂₁ p.rawD₂₂)
  p.baseFloor ε r_min /
    (2 * (1 + Real.sqrt (1 + ‖off‖ ^ 2) + Real.sqrt (1 + ‖Cblkᵀ * Q * Cblk‖ ^ 2)))

theorem couplingScale_def (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.couplingScale ε r_min Q S =
      let diagΛ := Matrix.diagonal p.iqcMultiplier
      let off := Matrix.fromBlocks (0 : Matrix (Fin n_x) (Fin n_x) ℝ)
        (Matrix.fromCols (-(p.rawC₁ᵀ * diagΛ)) (p.rawC₂ᵀ * Sᵀ))
        (Matrix.fromRows (-(diagΛ * p.rawC₁)) (S * p.rawC₂))
        (Matrix.fromBlocks (0 : Matrix (Fin n_v) (Fin n_v) ℝ)
          (p.rawD₂₁ᵀ * Sᵀ - diagΛ * p.rawD₁₂) (S * p.rawD₂₁ - p.rawD₁₂ᵀ * diagΛ)
          (S * p.rawD₂₂ + p.rawD₂₂ᵀ * Sᵀ))
      let Cblk := Matrix.fromCols p.rawC₂ (Matrix.fromCols p.rawD₂₁ p.rawD₂₂)
      p.baseFloor ε r_min /
        (2 * (1 + Real.sqrt (1 + ‖off‖ ^ 2) + Real.sqrt (1 + ‖Cblkᵀ * Q * Cblk‖ ^ 2))) := by rfl

/-- Scaled `C₁(θ)` matrix. -/
@[expose] def matrixC₁ (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_v) (Fin n_x) ℝ :=
  p.couplingScale ε r_min Q S • p.rawC₁

@[simp, grind =] theorem matrixC₁_apply (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (i : Fin n_v) (j : Fin n_x) :
    p.matrixC₁ ε r_min Q S i j = p.couplingScale ε r_min Q S * p.rawC₁ i j := by rfl

/-- Scaled `D₁₂(θ)` matrix. -/
@[expose] def matrixD₁₂ (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_v) (Fin n_u) ℝ :=
  p.couplingScale ε r_min Q S • p.rawD₁₂

@[simp, grind =] theorem matrixD₁₂_apply (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (i : Fin n_v) (j : Fin n_u) :
    p.matrixD₁₂ ε r_min Q S i j = p.couplingScale ε r_min Q S * p.rawD₁₂ i j := by rfl

/-- Scaled `C₂(θ)` matrix. -/
@[expose] def matrixC₂ (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_y) (Fin n_x) ℝ :=
  p.couplingScale ε r_min Q S • p.rawC₂

@[simp, grind =] theorem matrixC₂_apply (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (i : Fin n_y) (j : Fin n_x) :
    p.matrixC₂ ε r_min Q S i j = p.couplingScale ε r_min Q S * p.rawC₂ i j := by rfl

/-- Scaled `D₂₁(θ)` matrix. -/
@[expose] def matrixD₂₁ (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_y) (Fin n_v) ℝ :=
  p.couplingScale ε r_min Q S • p.rawD₂₁

@[simp, grind =] theorem matrixD₂₁_apply (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (i : Fin n_y) (j : Fin n_v) :
    p.matrixD₂₁ ε r_min Q S i j = p.couplingScale ε r_min Q S * p.rawD₂₁ i j := by rfl

/-- Scaled `D₂₂(θ)` matrix. -/
@[expose] def matrixD₂₂ (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_y) (Fin n_u) ℝ :=
  p.couplingScale ε r_min Q S • p.rawD₂₂

@[simp, grind =] theorem matrixD₂₂_apply (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (i : Fin n_y) (j : Fin n_u) :
    p.matrixD₂₂ ε r_min Q S i j = p.couplingScale ε r_min Q S * p.rawD₂₂ i j := by rfl

/-- Symmetric residual matrix `ℛ(θ) = base(θ) + Cblk(θ)ᵀ Q Cblk(θ)` preceding the subtraction
of `Ablk(θ)ᵀ P(θ) Ablk(θ)` in `dissipationLMIMatrix`. -/
def residualMatrix (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ :=
  let diagΛ := Matrix.diagonal p.iqcMultiplier
  let D₁₁ := p.strictLowerMatrix
  let C₁ := p.matrixC₁ ε r_min Q S; let D₁₂ := p.matrixD₁₂ ε r_min Q S
  let C₂ := p.matrixC₂ ε r_min Q S; let D₂₁ := p.matrixD₂₁ ε r_min Q S
  let D₂₂ := p.matrixD₂₂ ε r_min Q S
  let base := Matrix.fromBlocks (p.storageMatrix ε)
    (Matrix.fromCols (-(C₁ᵀ * diagΛ)) (C₂ᵀ * Sᵀ))
    (Matrix.fromRows (-(diagΛ * C₁)) (S * C₂))
    (Matrix.fromBlocks ((2 : ℝ) • diagΛ - diagΛ * D₁₁ - D₁₁ᵀ * diagΛ)
      (D₂₁ᵀ * Sᵀ - diagΛ * D₁₂) (S * D₂₁ - D₁₂ᵀ * diagΛ) (R + S * D₂₂ + D₂₂ᵀ * Sᵀ))
  let Cblk := Matrix.fromCols C₂ (Matrix.fromCols D₂₁ D₂₂)
  base + Cblkᵀ * Q * Cblk

theorem residualMatrix_def (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.residualMatrix ε r_min Q S R =
      let diagΛ := Matrix.diagonal p.iqcMultiplier
      let D₁₁ := p.strictLowerMatrix
      let C₁ := p.matrixC₁ ε r_min Q S; let D₁₂ := p.matrixD₁₂ ε r_min Q S
      let C₂ := p.matrixC₂ ε r_min Q S; let D₂₁ := p.matrixD₂₁ ε r_min Q S
      let D₂₂ := p.matrixD₂₂ ε r_min Q S
      let base := Matrix.fromBlocks (p.storageMatrix ε)
        (Matrix.fromCols (-(C₁ᵀ * diagΛ)) (C₂ᵀ * Sᵀ))
        (Matrix.fromRows (-(diagΛ * C₁)) (S * C₂))
        (Matrix.fromBlocks ((2 : ℝ) • diagΛ - diagΛ * D₁₁ - D₁₁ᵀ * diagΛ)
          (D₂₁ᵀ * Sᵀ - diagΛ * D₁₂) (S * D₂₁ - D₁₂ᵀ * diagΛ)
          (R + S * D₂₂ + D₂₂ᵀ * Sᵀ))
      let Cblk := Matrix.fromCols C₂ (Matrix.fromCols D₂₁ D₂₂)
      base + Cblkᵀ * Q * Cblk := by rfl

/-- Smooth spectral-square-root dynamics block
`[A(θ), B₁(θ), B₂(θ)] = (1 / √(1 + ‖Z‖_F² + ε)) • P(θ)^{-1/2} * Z * ℛ(θ)^{1/2}`. -/
def dynamicsBlock (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    Matrix (Fin n_x) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ :=
  (1 / Real.sqrt (1 + ‖p.dynFactor‖ ^ 2 + ε)) •
    (Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (p.storageMatrix ε) * p.dynFactor *
      Matrix.posSemidefRpow (1 / 2 : ℝ) (p.residualMatrix ε r_min Q S R))

theorem dynamicsBlock_def (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.dynamicsBlock ε r_min Q S R =
      (1 / Real.sqrt (1 + ‖p.dynFactor‖ ^ 2 + ε)) •
        (Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (p.storageMatrix ε) * p.dynFactor *
          Matrix.posSemidefRpow (1 / 2 : ℝ) (p.residualMatrix ε r_min Q S R)) := by rfl

/-- State transition matrix `A(θ)` extracted from `dynamicsBlock`. -/
@[expose] def stateMatrix (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  Matrix.of fun i j ↦ p.dynamicsBlock ε r_min Q S R i (Sum.inl j)

@[simp, grind =] theorem stateMatrix_apply (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) (i j : Fin n_x) :
    p.stateMatrix ε r_min Q S R i j = p.dynamicsBlock ε r_min Q S R i (Sum.inl j) := by rfl

/-- Neuron-to-state matrix `B₁(θ)` extracted from `dynamicsBlock`. -/
@[expose] def matrixB₁ (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) : Matrix (Fin n_x) (Fin n_v) ℝ :=
  Matrix.of fun i j ↦ p.dynamicsBlock ε r_min Q S R i (Sum.inr (Sum.inl j))

@[simp, grind =] theorem matrixB₁_apply (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) (i : Fin n_x) (j : Fin n_v) :
    p.matrixB₁ ε r_min Q S R i j = p.dynamicsBlock ε r_min Q S R i (Sum.inr (Sum.inl j)) := by rfl

/-- Input-to-state matrix `B₂(θ)` extracted from `dynamicsBlock`. -/
@[expose] def matrixB₂ (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) : Matrix (Fin n_x) (Fin n_u) ℝ :=
  Matrix.of fun i j ↦ p.dynamicsBlock ε r_min Q S R i (Sum.inr (Sum.inr j))

@[simp, grind =] theorem matrixB₂_apply (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) (i : Fin n_x) (j : Fin n_u) :
    p.matrixB₂ ε r_min Q S R i j = p.dynamicsBlock ε r_min Q S R i (Sum.inr (Sum.inr j)) := by rfl

/-- Acyclic REN `toRecurrentEquilibriumNet` induced by an unconstrained parameter tuple `p`,
strict margin `ε > 0`, lower bound `r_min > 0` for `R`, supply triple `(Q, S, R)`, and
slope-restricted activation `act`. -/
@[expose] def toRecurrentEquilibriumNet (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) : RecurrentEquilibriumNet n_x n_v n_u n_y where
  A := p.stateMatrix ε r_min Q S R; B₁ := p.matrixB₁ ε r_min Q S R
  B₂ := p.matrixB₂ ε r_min Q S R; C₁ := p.matrixC₁ ε r_min Q S; D₁₁ := p.strictLowerMatrix
  D₁₂ := p.matrixD₁₂ ε r_min Q S; C₂ := p.matrixC₂ ε r_min Q S; D₂₁ := p.matrixD₂₁ ε r_min Q S
  D₂₂ := p.matrixD₂₂ ε r_min Q S; bx := p.bx; bv := p.bv; by_ := p.by_; act := act; hact := hact

section NetSimp
variable (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
  (R : Matrix (Fin n_u) (Fin n_u) ℝ) (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
  (p : DirectAcyclicRENParams n_x n_v n_u n_y)
@[simp, grind =] theorem toRecurrentEquilibriumNet_A :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).A = p.stateMatrix ε r_min Q S R := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_B₁ :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).B₁ = p.matrixB₁ ε r_min Q S R := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_B₂ :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).B₂ = p.matrixB₂ ε r_min Q S R := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_C₁ :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).C₁ = p.matrixC₁ ε r_min Q S := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_D₁₁ :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).D₁₁ = p.strictLowerMatrix := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_D₁₂ :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).D₁₂ = p.matrixD₁₂ ε r_min Q S := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_C₂ :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).C₂ = p.matrixC₂ ε r_min Q S := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_D₂₁ :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).D₂₁ = p.matrixD₂₁ ε r_min Q S := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_D₂₂ :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).D₂₂ = p.matrixD₂₂ ε r_min Q S := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_bx :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).bx = p.bx := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_bv :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).bv = p.bv := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_by_ :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).by_ = p.by_ := by rfl

@[simp, grind =] theorem toRecurrentEquilibriumNet_act :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).act = act := by rfl
end NetSimp

/-- Every directly parameterized network is acyclic (`D₁₁` strictly lower triangular). -/
theorem isAcyclic_toRecurrentEquilibriumNet (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).IsAcyclic := by
  exact (RecurrentEquilibriumNet.isAcyclic_iff _).mpr fun _ _ hij ↦
    p.strictLowerMatrix_apply_of_le hij

/-- Every directly parameterized acyclic network is automatically well-posed. -/
theorem isWellPosed_toRecurrentEquilibriumNet (ε r_min : ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    (p.toRecurrentEquilibriumNet ε r_min Q S R act hact).IsWellPosed :=
  RecurrentEquilibriumNet.isWellPosed_of_isAcyclic
    (p.isAcyclic_toRecurrentEquilibriumNet ε r_min Q S R act hact)

end Construction

/-! ### 3. Strict Dissipation LMI and Stability Guarantees -/

section StrictLMI

open scoped Matrix.Norms.Frobenius

variable {n_x n_v n_u n_y : ℕ}

private lemma baseFloor_pos {ε r_min : ℝ} (hε : 0 < ε) (hr : 0 < r_min)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) : 0 < p.baseFloor ε r_min := by
  have hm := p.multiplierLowerBound_pos; unfold baseFloor; positivity

private lemma baseFloor_le_all {ε r_min : ℝ} (hε : 0 < ε) (hr : 0 < r_min)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    p.baseFloor ε r_min ≤ ε ∧ p.baseFloor ε r_min ≤ p.multiplierLowerBound ∧
      p.baseFloor ε r_min ≤ r_min := by
  unfold baseFloor
  have hm := p.multiplierLowerBound_pos
  have hden : 0 < 1 / ε + 1 / p.multiplierLowerBound + 1 / r_min := by positivity
  have hb : ∀ x : ℝ, 0 < x → 1 / x ≤ 1 / ε + 1 / p.multiplierLowerBound + 1 / r_min →
      (1 / 2 : ℝ) / (1 / ε + 1 / p.multiplierLowerBound + 1 / r_min) ≤ x := fun x hx hle ↦ by
    rw [div_le_iff₀ hden]
    have : 1 ≤ x * (1 / ε + 1 / p.multiplierLowerBound + 1 / r_min) :=
      calc (1 : ℝ) = x * (1 / x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hle hx.le
    linarith
  exact ⟨hb ε hε
      (by linarith [show (0 : ℝ) ≤ 1 / p.multiplierLowerBound + 1 / r_min by positivity]),
    hb _ hm (by linarith [show (0 : ℝ) ≤ 1 / ε + 1 / r_min by positivity]),
    hb r_min hr (by linarith [show (0 : ℝ) ≤ 1 / ε + 1 / p.multiplierLowerBound by positivity])⟩

private lemma neuronBlock_lower_bound (p : DirectAcyclicRENParams n_x n_v n_u n_y)
    (dw : Fin n_v → ℝ) :
    p.multiplierLowerBound * (dw ⬝ᵥ dw) ≤
      dw ⬝ᵥ (((2 : ℝ) • Matrix.diagonal p.iqcMultiplier -
        Matrix.diagonal p.iqcMultiplier * p.strictLowerMatrix -
        p.strictLowerMatrixᵀ * Matrix.diagonal p.iqcMultiplier) *ᵥ dw) := by
  let diagΛ := Matrix.diagonal p.iqcMultiplier
  let M : Matrix (Fin n_v) (Fin n_v) ℝ := diagΛ * p.strictLowerRaw + p.strictLowerRawᵀ * diagΛ
  let s : ℝ := p.multiplierLowerBound / Real.sqrt (1 + ‖M‖ ^ 2)
  have hW : (2 : ℝ) • diagΛ - diagΛ * p.strictLowerMatrix - p.strictLowerMatrixᵀ * diagΛ =
      (2 : ℝ) • diagΛ - s • M := by
    simp only [strictLowerMatrix, M, s, diagΛ, Matrix.mul_smul, Matrix.transpose_smul,
      Matrix.smul_mul, smul_add]; abel
  rw [hW, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hdiag : (2 * p.multiplierLowerBound) * (dw ⬝ᵥ dw) ≤ 2 * (dw ⬝ᵥ (diagΛ *ᵥ dw)) := by
    rw [mul_assoc, mul_le_mul_iff_right₀ zero_lt_two]
    simp only [diagΛ, dotProduct, mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      linarith [mul_le_mul_of_nonneg_right (p.multiplierLowerBound_le_iqcMultiplier i)
        (mul_self_nonneg (dw i))]
  have hM : s * (dw ⬝ᵥ (M *ᵥ dw)) ≤ p.multiplierLowerBound * (dw ⬝ᵥ dw) := by
    have hsqp : 0 < Real.sqrt (1 + ‖M‖ ^ 2) := Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖M‖])
    have hnn : 0 ≤ dw ⬝ᵥ dw := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h1 : dw ⬝ᵥ (M *ᵥ dw) ≤ Real.sqrt (1 + ‖M‖ ^ 2) * (dw ⬝ᵥ dw) :=
      ((le_abs_self _).trans (dotProduct_mulVec_abs_le_sqrt_frobSq M dw)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hnn)
    calc s * (dw ⬝ᵥ (M *ᵥ dw))
        ≤ s * (Real.sqrt (1 + ‖M‖ ^ 2) * (dw ⬝ᵥ dw)) :=
          mul_le_mul_of_nonneg_left h1 (div_pos p.multiplierLowerBound_pos hsqp).le
      _ = p.multiplierLowerBound * (dw ⬝ᵥ dw) := by dsimp only [s]; field_simp [hsqp.ne']
  linarith

/-- Strict positive-definiteness of the residual matrix `residualMatrix ε r_min Q S R p`. -/
theorem residualMatrix_posDef {ε r_min : ℝ} (hε : 0 < ε) (hr : 0 < r_min)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR_symm : R.IsSymm)
    (hR_lb : ∀ u : Fin n_u → ℝ, r_min * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u))
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) : (p.residualMatrix ε r_min Q S R).PosDef := by
  let P := p.storageMatrix ε; let diagΛ := Matrix.diagonal p.iqcMultiplier
  let D₁₁ := p.strictLowerMatrix; let α := p.couplingScale ε r_min Q S
  let W : Matrix (Fin n_v) (Fin n_v) ℝ := (2 : ℝ) • diagΛ - diagΛ * D₁₁ - D₁₁ᵀ * diagΛ
  let baseDiag : Matrix (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ :=
    Matrix.fromBlocks P 0 0 (Matrix.fromBlocks W 0 0 R)
  let off : Matrix (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin n_x) (Fin n_x) ℝ)
      (Matrix.fromCols (-(p.rawC₁ᵀ * diagΛ)) (p.rawC₂ᵀ * Sᵀ))
      (Matrix.fromRows (-(diagΛ * p.rawC₁)) (S * p.rawC₂))
      (Matrix.fromBlocks (0 : Matrix (Fin n_v) (Fin n_v) ℝ)
        (p.rawD₂₁ᵀ * Sᵀ - diagΛ * p.rawD₁₂) (S * p.rawD₂₁ - p.rawD₁₂ᵀ * diagΛ)
        (S * p.rawD₂₂ + p.rawD₂₂ᵀ * Sᵀ))
  let Cblk_raw := Matrix.fromCols p.rawC₂ (Matrix.fromCols p.rawD₂₁ p.rawD₂₂)
  let qterm := Cblk_rawᵀ * Q * Cblk_raw
  have hres_decomp : p.residualMatrix ε r_min Q S R = baseDiag + α • off + (α ^ 2) • qterm := by
    have hCblk : Matrix.fromCols (p.matrixC₂ ε r_min Q S)
        (Matrix.fromCols (p.matrixD₂₁ ε r_min Q S) (p.matrixD₂₂ ε r_min Q S)) = α • Cblk_raw := by
      ext i j; rcases j with jx | (jv | ju) <;> simp [Cblk_raw, α]
    have hCquad : (α • Cblk_raw)ᵀ * Q * (α • Cblk_raw) = (α ^ 2) • qterm := by
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, qterm]
    have hbase_split : p.residualMatrix ε r_min Q S R - (α • Cblk_raw)ᵀ * Q * (α • Cblk_raw) =
        baseDiag + α • off := by
      rw [← hCblk]; ext i j
      rcases i with ix | (iv | iu) <;> rcases j with jx | (jv | ju) <;>
        simp [residualMatrix, baseDiag, off, P, diagΛ, D₁₁, W, α,
          matrixC₁, matrixD₁₂, matrixC₂, matrixD₂₁, matrixD₂₂,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul] <;> ring
    rw [← hCquad, ← hbase_split]; abel
  have hW_symm : W.IsSymm := by
    rw [Matrix.IsSymm]; simp only [W, diagΛ, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose]; abel
  have hP_symm : P.IsSymm := (p.storageMatrix_posDef hε).isHermitian.isSymm
  have hbase_symm : baseDiag.IsSymm := by
    simp only [Matrix.IsSymm, baseDiag, Matrix.fromBlocks_transpose,
      hP_symm.eq, Matrix.transpose_zero, hW_symm.eq, hR_symm.eq]
  have hoff_symm : off.IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero]; congr 1
    · simp [Matrix.transpose_fromRows, diagΛ]
    · simp [Matrix.transpose_fromCols, diagΛ]
    · rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
      congr 1 <;> simp [diagΛ]; abel
  have hq_symm : qterm.IsSymm := by
    dsimp only [qterm]; rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun ξ hξ ↦ ?_⟩
  · rw [hres_decomp]; exact (hbase_symm.add (hoff_symm.smul α)).add (hq_symm.smul (α ^ 2))
  rw [star_trivial, hres_decomp, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
    dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  let dx : Fin n_x → ℝ := fun i ↦ ξ (Sum.inl i)
  let dw : Fin n_v → ℝ := fun i ↦ ξ (Sum.inr (Sum.inl i))
  let du : Fin n_u → ℝ := fun i ↦ ξ (Sum.inr (Sum.inr i))
  have hξ_eq : ξ = Sum.elim dx (Sum.elim dw du) := by ext (i | (i | i)) <;> rfl
  have hξ_dot : ξ ⬝ᵥ ξ = dx ⬝ᵥ dx + dw ⬝ᵥ dw + du ⬝ᵥ du := by
    rw [hξ_eq, dotProduct_elim3, dotProduct_elim3]; ring
  have hξ_pos : 0 < ξ ⬝ᵥ ξ := by
    obtain ⟨i₀, hi₀⟩ := by_contra fun h ↦ hξ (funext fun i ↦ not_not.mp (not_exists.mp h i))
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩
  have hfl_pos : 0 < p.baseFloor ε r_min := baseFloor_pos hε hr p
  obtain ⟨hfl_ε, hfl_m, hfl_r⟩ := baseFloor_le_all hε hr p
  have hP_lb : ε * (dx ⬝ᵥ dx) ≤ dx ⬝ᵥ (P *ᵥ dx) := by
    have h1 := dotProduct_transpose_mul_self_nonneg p.storageFactor dx
    simp only [P, storageMatrix, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; linarith
  have hbase_lb : p.baseFloor ε r_min * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (baseDiag *ᵥ ξ) := by
    have heval : ξ ⬝ᵥ (baseDiag *ᵥ ξ) =
        dx ⬝ᵥ (P *ᵥ dx) + dw ⬝ᵥ (W *ᵥ dw) + du ⬝ᵥ (R *ᵥ du) := by
      rw [hξ_eq]; simp only [baseDiag, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
        zero_add, dotProduct_elim3, Sum.elim_comp_inl, Sum.elim_comp_inr]; ring
    rw [heval, hξ_dot]
    have hdx_nn : 0 ≤ dx ⬝ᵥ dx := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hdw_nn : 0 ≤ dw ⬝ᵥ dw := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hdu_nn : 0 ≤ du ⬝ᵥ du := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith [(mul_le_mul_of_nonneg_right hfl_ε hdx_nn).trans hP_lb,
      (mul_le_mul_of_nonneg_right hfl_m hdw_nn).trans (neuronBlock_lower_bound p dw),
      (mul_le_mul_of_nonneg_right hfl_r hdu_nn).trans (hR_lb du)]
  let D : ℝ := 1 + Real.sqrt (1 + ‖off‖ ^ 2) + Real.sqrt (1 + ‖qterm‖ ^ 2)
  have hD_ge_one : 1 ≤ D := by
    dsimp only [D]; linarith [Real.sqrt_nonneg (1 + ‖off‖ ^ 2), Real.sqrt_nonneg (1 + ‖qterm‖ ^ 2)]
  have hα_eq : α = p.baseFloor ε r_min / (2 * D) := by
    simp only [α, couplingScale, D, off, qterm, Cblk_raw, diagΛ]
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_le_one : α ≤ 1 := by
    rw [hα_eq, div_le_one (by positivity)]
    have : p.multiplierLowerBound ≤ 1 := by
      unfold multiplierLowerBound
      have : 0 ≤ ∑ i : Fin n_v, Real.exp (-p.logMultiplier i) :=
        Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  have hαsq_le : α ^ 2 ≤ α := by nlinarith
  have hquad_le : ∀ (M : Matrix _ _ ℝ),
      -(Real.sqrt (1 + ‖M‖ ^ 2) * (ξ ⬝ᵥ ξ)) ≤ ξ ⬝ᵥ (M *ᵥ ξ) := fun M ↦ by
    have h1 := (abs_le.mp (dotProduct_mulVec_abs_le_sqrt_frobSq M ξ)).1
    have h2 : Real.sqrt (‖M‖ ^ 2) ≤ Real.sqrt (1 + ‖M‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [hξ_pos.le]
  have hoff_b : -(α * (Real.sqrt (1 + ‖off‖ ^ 2) * (ξ ⬝ᵥ ξ))) ≤ α * (ξ ⬝ᵥ (off *ᵥ ξ)) := by
    nlinarith [mul_le_mul_of_nonneg_left (hquad_le off) hα_pos.le]
  have hq_b : -(α * (Real.sqrt (1 + ‖qterm‖ ^ 2) * (ξ ⬝ᵥ ξ))) ≤
      α ^ 2 * (ξ ⬝ᵥ (qterm *ᵥ ξ)) := by
    have h1 := mul_le_mul_of_nonneg_left (hquad_le qterm) (sq_nonneg α)
    have h2 : 0 ≤ Real.sqrt (1 + ‖qterm‖ ^ 2) * (ξ ⬝ᵥ ξ) :=
      mul_nonneg (Real.sqrt_nonneg _) hξ_pos.le
    nlinarith
  have hαD : α * (Real.sqrt (1 + ‖off‖ ^ 2) + Real.sqrt (1 + ‖qterm‖ ^ 2)) ≤
      p.baseFloor ε r_min / 2 := by
    have hlt : Real.sqrt (1 + ‖off‖ ^ 2) + Real.sqrt (1 + ‖qterm‖ ^ 2) ≤ D := by
      dsimp only [D]; linarith
    have hDc : α * D = p.baseFloor ε r_min / 2 := by
      rw [hα_eq]; field_simp [(by linarith : (D : ℝ) ≠ 0)]
    linarith [mul_le_mul_of_nonneg_left hlt hα_pos.le]
  have hfl_x : 0 < p.baseFloor ε r_min * (ξ ⬝ᵥ ξ) := mul_pos hfl_pos hξ_pos
  have hsum_off :
      -(p.baseFloor ε r_min / 2 * (ξ ⬝ᵥ ξ)) ≤
        α * (ξ ⬝ᵥ (off *ᵥ ξ)) + α ^ 2 * (ξ ⬝ᵥ (qterm *ᵥ ξ)) := by
    have hmul := mul_le_mul_of_nonneg_right hαD hξ_pos.le
    linarith
  linarith

/-- **Strict REN dissipation LMI for every unconstrained parameter tuple `p`.** -/
theorem dissipationLMIMatrix_posDef {ε r_min : ℝ} (hε : 0 < ε) (hr : 0 < r_min)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR_symm : R.IsSymm)
    (hR_lb : ∀ u : Fin n_u → ℝ, r_min * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u))
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    ((p.toRecurrentEquilibriumNet ε r_min Q S R act hact).dissipationLMIMatrix
      (p.storageMatrix ε) p.iqcMultiplier Q S R).PosDef := by
  let net := p.toRecurrentEquilibriumNet ε r_min Q S R act hact
  let P := p.storageMatrix ε; let ℛ := p.residualMatrix ε r_min Q S R
  have hP := p.storageMatrix_posDef hε; have hℛ := p.residualMatrix_posDef hε hr hQ S hR_symm hR_lb
  have hAblk : Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂) =
      p.dynamicsBlock ε r_min Q S R := by
    ext i j; rcases j with jx | (jv | ju) <;>
      simp [net, toRecurrentEquilibriumNet, stateMatrix, matrixB₁, matrixB₂]
  have hL_eq : net.dissipationLMIMatrix P p.iqcMultiplier Q S R =
      ℛ - (p.dynamicsBlock ε r_min Q S R)ᵀ * P * p.dynamicsBlock ε r_min Q S R := by
    rw [RecurrentEquilibriumNet.dissipationLMIMatrix_def, hAblk]
    dsimp only [ℛ, residualMatrix, net, toRecurrentEquilibriumNet, P]; abel
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (net.isSymm_dissipationLMIMatrix
    hP.isHermitian.isSymm p.iqcMultiplier hQ S hR_symm), fun ξ hξ ↦ ?_⟩
  rw [star_trivial, hL_eq, Matrix.sub_mulVec, dotProduct_sub]
  let s : ℝ := 1 / Real.sqrt (1 + ‖p.dynFactor‖ ^ 2 + ε)
  let P_inv_sqrt := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) P
  let R_sqrt := Matrix.posSemidefRpow (1 / 2 : ℝ) ℛ; let y := R_sqrt *ᵥ ξ
  have hR_sym : R_sqrt.IsSymm := Matrix.isSymm_posSemidefRpow (1 / 2 : ℝ) ℛ
  have hP_sym : P_inv_sqrt.IsSymm := Matrix.isSymm_posSemidefRpow (-(1 / 2 : ℝ)) P
  have hR_sq : R_sqrt * R_sqrt = ℛ := by
    dsimp only [R_sqrt]; rw [Matrix.posSemidefRpow_mul_posSemidefRpow hℛ.posSemidef,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Matrix.posSemidefRpow_one hℛ.isHermitian]
  have hP1 : Matrix.posSemidefRpow 1 P = P := Matrix.posSemidefRpow_one hP.isHermitian
  have hP_cancel : P_inv_sqrt * P * P_inv_sqrt = 1 := by
    dsimp only [P_inv_sqrt]
    nth_rw 2 [← hP1]
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hP.posSemidef,
      Matrix.posSemidefRpow_mul_posSemidefRpow hP.posSemidef,
      show (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) = 0 by norm_num,
      Matrix.posSemidefRpow_zero_of_posDef hP]
  have hT1 : ξ ᵥ* R_sqrt = y := by rw [← Matrix.mulVec_transpose, hR_sym.eq]
  have hℛ_eval : ξ ⬝ᵥ (ℛ *ᵥ ξ) = y ⬝ᵥ y := by
    rw [← hR_sq, ← Matrix.mulVec_mulVec, dotProduct_mulVec, hT1]
  have hquad_A : ξ ⬝ᵥ (((p.dynamicsBlock ε r_min Q S R)ᵀ * P *
      p.dynamicsBlock ε r_min Q S R) *ᵥ ξ) =
      s ^ 2 * ((p.dynFactor *ᵥ y) ⬝ᵥ (p.dynFactor *ᵥ y)) := by
    have hdyn : p.dynamicsBlock ε r_min Q S R = s • (P_inv_sqrt * p.dynFactor * R_sqrt) := rfl
    have hprod : (s • (P_inv_sqrt * p.dynFactor * R_sqrt))ᵀ * P *
        (s • (P_inv_sqrt * p.dynFactor * R_sqrt)) =
        (s ^ 2) • (R_sqrt * p.dynFactorᵀ * p.dynFactor * R_sqrt) := by
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq,
        Matrix.transpose_mul, hR_sym.eq, hP_sym.eq]
      congr 1
      calc R_sqrt * (p.dynFactorᵀ * P_inv_sqrt) * P * (P_inv_sqrt * p.dynFactor * R_sqrt)
          = R_sqrt * p.dynFactorᵀ * (P_inv_sqrt * P * P_inv_sqrt) * p.dynFactor * R_sqrt := by
            simp only [Matrix.mul_assoc]
        _ = R_sqrt * p.dynFactorᵀ * p.dynFactor * R_sqrt := by
            rw [hP_cancel]; simp [Matrix.mul_assoc]
    rw [hdyn, hprod, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hT2 : y ᵥ* p.dynFactorᵀ = p.dynFactor *ᵥ y := by
      rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    congr 1
    calc ξ ⬝ᵥ ((R_sqrt * p.dynFactorᵀ * p.dynFactor * R_sqrt) *ᵥ ξ)
        = ξ ⬝ᵥ (R_sqrt *ᵥ (p.dynFactorᵀ *ᵥ (p.dynFactor *ᵥ y))) := by
          simp only [y, ← Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ (p.dynFactorᵀ *ᵥ (p.dynFactor *ᵥ y)) := by rw [dotProduct_mulVec, hT1]
      _ = (p.dynFactor *ᵥ y) ⬝ᵥ (p.dynFactor *ᵥ y) := by rw [dotProduct_mulVec, hT2]
  have hy_pos : 0 < y ⬝ᵥ y := by
    rw [← hℛ_eval]; simpa [star_trivial] using hℛ.dotProduct_mulVec_pos hξ
  have hhs : s ^ 2 = 1 / (1 + ‖p.dynFactor‖ ^ 2 + ε) := by
    dsimp only [s]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith [sq_nonneg ‖p.dynFactor‖])]
  have hcl : s ^ 2 * ‖p.dynFactor‖ ^ 2 < 1 := by
    rw [hhs, one_div_mul_eq_div, div_lt_one (by linarith [sq_nonneg ‖p.dynFactor‖])]; linarith
  have hbound : s ^ 2 * ((p.dynFactor *ᵥ y) ⬝ᵥ (p.dynFactor *ᵥ y)) ≤
      (s ^ 2 * ‖p.dynFactor‖ ^ 2) * (y ⬝ᵥ y) := by
    have h1 := mul_le_mul_of_nonneg_left (mulVec_dotProduct_le_frobSq p.dynFactor y) (sq_nonneg s)
    linarith
  have hlt : (s ^ 2 * ‖p.dynFactor‖ ^ 2) * (y ⬝ᵥ y) < y ⬝ᵥ y := by
    simpa using mul_lt_mul_of_pos_right hcl hy_pos
  rw [hℛ_eval, hquad_A]; linarith

/-- Every directly parameterized acyclic REN satisfies the incremental `(Q, S, R)`-IQC. -/
theorem satisfiesIncrementalQSRIQC {ε r_min : ℝ} (hε : 0 < ε) (hr : 0 < r_min)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR_symm : R.IsSymm)
    (hR_lb : ∀ u : Fin n_u → ℝ, r_min * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u))
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    let net := p.toRecurrentEquilibriumNet ε r_min Q S R act hact
    let hwp := p.isWellPosed_toRecurrentEquilibriumNet ε r_min Q S R act hact
    SatisfiesIncrementalQSRIQC (net.nextState hwp) (net.output hwp) Q S R :=
  RecurrentEquilibriumNet.satisfiesIncrementalQSRIQC_of_dissipationLMIMatrix_posDef _
    (p.storageMatrix_posDef hε).posSemidef (fun i ↦ (p.iqcMultiplier_pos i).le) Q S R
    (p.dissipationLMIMatrix_posDef hε hr hQ S hR_symm hR_lb act hact)
    (p.isWellPosed_toRecurrentEquilibriumNet ε r_min Q S R act hact)

/-- Every directly parameterized acyclic REN is globally exponentially contracting
(`(-Q).PosSemidef`). -/
theorem contraction {ε r_min : ℝ} (hε : 0 < ε) (hr : 0 < r_min)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : (-Q).PosSemidef) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR_symm : R.IsSymm)
    (hR_lb : ∀ u : Fin n_u → ℝ, r_min * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u))
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    let net := p.toRecurrentEquilibriumNet ε r_min Q S R act hact
    let hwp := p.isWellPosed_toRecurrentEquilibriumNet ε r_min Q S R act hact
    ∃ κ ρ : ℝ, 1 ≤ κ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (x₀₁ x₀₂ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (t : ℕ),
        ‖(WithLp.toLp 2 (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₁ u t -
            PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₂ u t) :
          EuclideanSpace ℝ (Fin n_x))‖ ≤
          κ * ρ ^ t * ‖(WithLp.toLp 2 (x₀₁ - x₀₂) : EuclideanSpace ℝ (Fin n_x))‖ := by
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm]; simpa using congrArg Neg.neg hQ.isHermitian.isSymm.eq
  exact RecurrentEquilibriumNet.contraction_of_dissipationLMIMatrix_posDef _
    (p.storageMatrix_posDef hε) (fun i ↦ (p.iqcMultiplier_pos i).le) hQ S R
    (p.dissipationLMIMatrix_posDef hε hr hQ_symm S hR_symm hR_lb act hact)
    (p.isWellPosed_toRecurrentEquilibriumNet ε r_min Q S R act hact)

/-- Specialization to the incremental `ℓ₂`-gain supply triple `(-γ⁻¹ • 1, 0, γ • 1)` (`γ > 0`). -/
theorem incrementalL2Gain {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (p : DirectAcyclicRENParams n_x n_v n_u n_y) :
    let Q : Matrix (Fin n_y) (Fin n_y) ℝ := -γ⁻¹ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ)
    let R : Matrix (Fin n_u) (Fin n_u) ℝ := γ • (1 : Matrix (Fin n_u) (Fin n_u) ℝ)
    let net := p.toRecurrentEquilibriumNet ε γ Q 0 R act hact
    let hwp := p.isWellPosed_toRecurrentEquilibriumNet ε γ Q 0 R act hact
    (net.dissipationLMIMatrix (p.storageMatrix ε) p.iqcMultiplier Q 0 R).PosDef ∧
    (∀ (x₀ : Fin n_x → ℝ) (u₁ u₂ : ℕ → Fin n_u → ℝ) (T : ℕ),
      let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁
      let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂
      ∑ t ∈ Finset.range (T + 1),
        (net.output hwp (x₁ t) (u₁ t) - net.output hwp (x₂ t) (u₂ t)) ⬝ᵥ
          (net.output hwp (x₁ t) (u₁ t) - net.output hwp (x₂ t) (u₂ t)) ≤
        γ ^ 2 * ∑ t ∈ Finset.range (T + 1), (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t)) := by
  intro Q R net hwp
  have hQ_symm : Q.IsSymm := by simp [Q, Matrix.IsSymm]
  have hR_symm : R.IsSymm := by simp [R, Matrix.IsSymm]
  have hR_lb : ∀ u : Fin n_u → ℝ, γ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u) := fun u ↦ by
    simp [R, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hL := p.dissipationLMIMatrix_posDef hε hγ hQ_symm 0 hR_symm hR_lb act hact
  exact ⟨hL, (RecurrentEquilibriumNet.incrementalL2Gain_of_dissipationLMIMatrix_posDef net
    (p.storageMatrix_posDef hε) (fun i ↦ (p.iqcMultiplier_pos i).le) hγ hL hwp).1⟩

end StrictLMI

/-! ### 4. Unconstrained Euclidean Coordinate Embedding $\mathbb{R}^N$ -/

section EuclideanEmbedding

variable {n_x n_v n_u n_y : ℕ}

/-- Explicit dimension count `N(n_x, n_v, n_u, n_y)` of the unconstrained Euclidean parameter
space. -/
@[expose] def paramDim (n_x n_v n_u n_y : ℕ) : ℕ :=
  n_x * n_x + n_v + n_v * n_v + n_v * n_x + n_v * n_u + n_y * n_x + n_y * n_v + n_y * n_u +
    n_x * (n_x + n_v + n_u) + n_x + n_v + n_y

theorem paramDim_def (n_x n_v n_u n_y : ℕ) :
    paramDim n_x n_v n_u n_y =
      n_x * n_x + n_v + n_v * n_v + n_v * n_x + n_v * n_u + n_y * n_x + n_y * n_v + n_y * n_u +
        n_x * (n_x + n_v + n_u) + n_x + n_v + n_y := by rfl

/-- Canonical bijection identifying `DirectAcyclicRENParams n_x n_v n_u n_y` with
`EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y))`. -/
@[expose] def equivEuclidean (n_x n_v n_u n_y : ℕ) :
    EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y)) ≃
      DirectAcyclicRENParams n_x n_v n_u n_y :=
  let eIdx :
      (((Fin n_x × Fin n_x) ⊕ (Fin n_v ⊕ (Fin n_v × Fin n_v))) ⊕
        ((Fin n_v × Fin n_x) ⊕ ((Fin n_v × Fin n_u) ⊕ (Fin n_y × Fin n_x)))) ⊕
      (((Fin n_y × Fin n_v) ⊕ ((Fin n_y × Fin n_u) ⊕
        (Fin n_x × (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u))))) ⊕
        (Fin n_x ⊕ (Fin n_v ⊕ Fin n_y))) ≃
      Fin (paramDim n_x n_v n_u n_y) := by
    refine Fintype.equivFinOfCardEq ?_
    simp only [paramDim, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  let eVec : (Fin (paramDim n_x n_v n_u n_y) → ℝ) ≃ DirectAcyclicRENParams n_x n_v n_u n_y :=
    { toFun := fun v ↦
        let w := fun k ↦ v (eIdx k)
        { storageFactor := Matrix.of fun i j ↦ w (Sum.inl (Sum.inl (Sum.inl (i, j))))
          logMultiplier := fun i ↦ w (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))
          X₁₁ := Matrix.of fun i j ↦ w (Sum.inl (Sum.inl (Sum.inr (Sum.inr (i, j)))))
          rawC₁ := Matrix.of fun i j ↦ w (Sum.inl (Sum.inr (Sum.inl (i, j))))
          rawD₁₂ := Matrix.of fun i j ↦ w (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, j)))))
          rawC₂ := Matrix.of fun i j ↦ w (Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j)))))
          rawD₂₁ := Matrix.of fun i j ↦ w (Sum.inr (Sum.inl (Sum.inl (i, j))))
          rawD₂₂ := Matrix.of fun i j ↦ w (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, j)))))
          dynFactor := Matrix.of fun i j ↦ w (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, j)))))
          bx := fun i ↦ w (Sum.inr (Sum.inr (Sum.inl i)))
          bv := fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
          by_ := fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) }
      invFun := fun p idx ↦ match eIdx.symm idx with
        | Sum.inl (Sum.inl (Sum.inl (i, j))) => p.storageFactor i j
        | Sum.inl (Sum.inl (Sum.inr (Sum.inl i))) => p.logMultiplier i
        | Sum.inl (Sum.inl (Sum.inr (Sum.inr (i, j)))) => p.X₁₁ i j
        | Sum.inl (Sum.inr (Sum.inl (i, j))) => p.rawC₁ i j
        | Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, j)))) => p.rawD₁₂ i j
        | Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j)))) => p.rawC₂ i j
        | Sum.inr (Sum.inl (Sum.inl (i, j))) => p.rawD₂₁ i j
        | Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, j)))) => p.rawD₂₂ i j
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, j)))) => p.dynFactor i j
        | Sum.inr (Sum.inr (Sum.inl i)) => p.bx i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => p.bv i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => p.by_ i
      left_inv := fun v ↦ by
        funext idx; generalize hk : eIdx.symm idx = k
        have hk' : idx = eIdx k := by rw [← hk, Equiv.apply_symm_apply]
        rcases k with (((⟨i, j⟩ | (i | ⟨i, j⟩)) | (⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩))) |
          ((⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)) | (i | (i | i)))) <;> simp [hk']
      right_inv := fun p ↦ by
        cases p; ext <;> simp only [Equiv.symm_apply_apply] <;> rfl }
  (WithLp.equiv 2 (Fin (paramDim n_x n_v n_u n_y) → ℝ)).trans eVec

/-- Concrete unconstrained Euclidean parameterization of acyclic RENs with `ℓ₂`-gain `γ > 0`. -/
@[expose] def euclideanL2GainNet (n_x n_v n_u n_y : ℕ) (γ : ℝ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y))) :
    RecurrentEquilibriumNet n_x n_v n_u n_y :=
  (equivEuclidean n_x n_v n_u n_y θ).toRecurrentEquilibriumNet 1 γ
    (-γ⁻¹ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ)) 0 (γ • (1 : Matrix (Fin n_u) (Fin n_u) ℝ))
    act hact

theorem euclideanL2GainNet_def (n_x n_v n_u n_y : ℕ) (γ : ℝ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y))) :
    euclideanL2GainNet n_x n_v n_u n_y γ act hact θ =
      (equivEuclidean n_x n_v n_u n_y θ).toRecurrentEquilibriumNet 1 γ
        (-γ⁻¹ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ)) 0
        (γ • (1 : Matrix (Fin n_u) (Fin n_u) ℝ)) act hact := by rfl

@[simp, grind =] theorem euclideanL2GainNet_act (n_x n_v n_u n_y : ℕ) (γ : ℝ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y))) :
    (euclideanL2GainNet n_x n_v n_u n_y γ act hact θ).act = act := by rfl

theorem euclideanL2GainNet_isAcyclic (n_x n_v n_u n_y : ℕ) (γ : ℝ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y))) :
    (euclideanL2GainNet n_x n_v n_u n_y γ act hact θ).IsAcyclic :=
  (equivEuclidean n_x n_v n_u n_y θ).isAcyclic_toRecurrentEquilibriumNet _ _ _ _ _ _ _

theorem euclideanL2GainNet_isWellPosed (n_x n_v n_u n_y : ℕ) (γ : ℝ)
    (act : ℝ → ℝ) (hact : IsSlopeRestrictedOnZeroOne act)
    (θ : EuclideanSpace ℝ (Fin (paramDim n_x n_v n_u n_y))) :
    (euclideanL2GainNet n_x n_v n_u n_y γ act hact θ).IsWellPosed :=
  (equivEuclidean n_x n_v n_u n_y θ).isWellPosed_toRecurrentEquilibriumNet _ _ _ _ _ _ _

/-- Concrete nontrivial `Fin 2` non-vacuity witness for `DirectAcyclicRENParams`. -/
private theorem exists_directAcyclicREN_fin_two_witness :
    ∃ p : DirectAcyclicRENParams 2 2 2 2,
      let Q : Matrix (Fin 2) (Fin 2) ℝ := -(2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let R : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let net := p.toRecurrentEquilibriumNet 1 2 Q 0 R Real.relu isSlopeRestrictedOnZeroOne_relu
      net.IsAcyclic ∧ net.IsWellPosed ∧ net.D₁₁ 1 0 ≠ 0 ∧ (p.storageMatrix 1).PosDef ∧
      (net.dissipationLMIMatrix (p.storageMatrix 1) p.iqcMultiplier Q 0 R).PosDef := by
  let p : DirectAcyclicRENParams 2 2 2 2 :=
    { storageFactor := 1, logMultiplier := 0, X₁₁ := Matrix.of ![![0, 0], ![1, 0]],
      rawC₁ := 1, rawD₁₂ := 1, rawC₂ := 1, rawD₂₁ := 1, rawD₂₂ := 0, dynFactor := 0,
      bx := 0, bv := 0, by_ := 0 }
  refine ⟨p,
    p.isAcyclic_toRecurrentEquilibriumNet 1 2 _ 0 _ Real.relu isSlopeRestrictedOnZeroOne_relu,
    p.isWellPosed_toRecurrentEquilibriumNet 1 2 _ 0 _ Real.relu isSlopeRestrictedOnZeroOne_relu,
    ?_, p.storageMatrix_posDef zero_lt_one,
    (p.incrementalL2Gain zero_lt_one (by norm_num : (0 : ℝ) < 2) Real.relu
      isSlopeRestrictedOnZeroOne_relu).1⟩
  rw [toRecurrentEquilibriumNet_D₁₁, strictLowerMatrix_apply, strictLowerRaw_apply]
  have hraw : p.X₁₁ 1 0 = 1 := rfl
  simp only [Fin.isValue, Fin.zero_lt_one, ↓reduceIte, hraw, mul_one]
  exact (div_pos p.multiplierLowerBound_pos (Real.sqrt_pos.mpr (by positivity))).ne'

end EuclideanEmbedding

end DirectAcyclicRENParams

end PaperLib.Optimization
