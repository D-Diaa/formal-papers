/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Diagonal and Full-Matrix AdaGrad Regret Bounds

Adaptive subgradient mirror descent (Diagonal and Full-Matrix AdaGrad) on nonempty closed convex
subsets `K ⊆ EuclideanSpace ℝ (Fin d)` with weighted positive-definite quadratic projections:

1. **PSD quadratic norms, dual norms, and trace-bounded sets**: `Optimization.psdQuadNormSq`,
   `Optimization.psdDualNormSq`, `Optimization.traceBoundedPSDSet`,
   `Optimization.traceBoundedPDSet`, the trace-norm upper bound
   `Optimization.psdQuadNormSq_le_trace_mul_norm_sq`, and the Cauchy–Schwarz inequality
   `Optimization.inner_le_sqrt_psdDualNormSq_mul_sqrt_psdQuadNormSq`.
2. **Matrix fractional-power potential and trace inequalities**: the rank-one inverse-square-root
   potential step `Optimization.matrix_adaGrad_potential_step` and the Frobenius trace bound
   `Optimization.trace_rpow_half_le_sqrt_dim_mul_trace_inv_mul`.
3. **Weighted PSD projection**: `Optimization.psdProj`, existence of minimizers on nonempty closed
   sets for positive definite metrics (`Optimization.exists_isMinOn_psdQuadNormSq`), variational
   inequality (`Optimization.psdProj_var_ineq`), Pythagorean contraction
   (`Optimization.psdProj_pythagorean_le`), and one-step mirror descent inequality
   (`Optimization.psdProj_one_step_inner_le`).
4. **Diagonal and Full-Matrix AdaGrad rollouts and regret bounds**:
   `Optimization.diagAdaGradGram`, `Optimization.diagAdaGradSeq`,
   `Optimization.diagAdaGrad_regret_le`, `Optimization.fullAdaGradGram`,
   `Optimization.fullAdaGradSeq`, and `Optimization.fullAdaGrad_regret_le`.
5. **Non-vacuity and sharpness witnesses**: concrete rollout witnesses
   `Optimization.diagAdaGrad_regret_real_witness`, `Optimization.fullAdaGrad_regret_real_witness`,
   and the unbounded-domain counterexample
   `Optimization.exists_not_diagAdaGrad_regret_of_unbounded`.

## Main declarations

- `Optimization.psdQuadNormSq`, `Optimization.psdQuadNormSq_nonneg`,
  `Optimization.psdQuadNormSq_le_trace_mul_norm_sq`.
- `Optimization.psdDualNormSq`, `Optimization.psdDualNormSq_nonneg`,
  `Optimization.inner_le_sqrt_psdDualNormSq_mul_sqrt_psdQuadNormSq`,
  `Optimization.inner_sq_le_psdDualNormSq_mul_psdQuadNormSq`.
- `Optimization.traceBoundedPSDSet`, `Optimization.traceBoundedPDSet`.
- `Optimization.matrix_adaGrad_potential_step`,
  `Optimization.trace_rpow_half_le_sqrt_dim_mul_trace_inv_mul`.
- `Optimization.psdProj`, `Optimization.psdProj_mem`, `Optimization.psdProj_var_ineq`,
  `Optimization.psdProj_pythagorean_le`, `Optimization.psdProj_one_step_inner_le`.
- `Optimization.diagAdaGradGram`, `Optimization.diagAdaGradSeq`,
  `Optimization.diagAdaGrad_regret_le`.
- `Optimization.fullAdaGradGram`, `Optimization.fullAdaGradSeq`,
  `Optimization.fullAdaGrad_regret_le`.
- `Optimization.diagAdaGrad_regret_real_witness`, `Optimization.fullAdaGrad_regret_real_witness`,
  `Optimization.exists_not_diagAdaGrad_regret_of_unbounded`.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Optimization

/-! ### PSD Quadratic Norms, Dual Norms, and Trace-Bounded Matrix Sets -/

/-- The squared quadratic seminorm `vᵀ H v` induced by a real matrix `H` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def psdQuadNormSq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct v.ofLp (H *ᵥ v.ofLp)

@[simp]
theorem psdQuadNormSq_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    psdQuadNormSq H v = dotProduct v.ofLp (H *ᵥ v.ofLp) := rfl

theorem psdQuadNormSq_zero {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    psdQuadNormSq H 0 = 0 := by
  simp [psdQuadNormSq]

/-- Nonnegativity of `psdQuadNormSq H v` when `H` is positive semidefinite. -/
theorem psdQuadNormSq_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ psdQuadNormSq H v := by
  simpa [psdQuadNormSq] using hH.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity characterization of `psdQuadNormSq H v` for positive definite `H`. -/
theorem psdQuadNormSq_eq_zero_iff {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) : psdQuadNormSq H v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    by_contra hne
    have hvo : v.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective _ h)
    have hpos : 0 < dotProduct v.ofLp (H *ᵥ v.ofLp) := by
      simpa using hH.dotProduct_mulVec_pos hvo
    linarith [psdQuadNormSq_def H v]
  · rintro rfl
    exact psdQuadNormSq_zero H

private lemma dotProduct_symm_mulVec_comm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (x y : Fin d → ℝ) :
    dotProduct x (H *ᵥ y) = dotProduct y (H *ᵥ x) := by
  calc dotProduct x (H *ᵥ y) = dotProduct (x ᵥ* H) y := Matrix.dotProduct_mulVec x H y
    _ = dotProduct (Hᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
    _ = dotProduct y (H *ᵥ x) := by rw [hH.eq, dotProduct_comm]

/-- Quadratic expansion of `psdQuadNormSq H (u + v)` for symmetric `H`. -/
theorem psdQuadNormSq_add {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) :
    psdQuadNormSq H (u + v) =
      psdQuadNormSq H u + 2 * dotProduct u.ofLp (H *ᵥ v.ofLp) + psdQuadNormSq H v := by
  simp only [psdQuadNormSq_def, WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct,
    dotProduct_add]
  linarith [dotProduct_symm_mulVec_comm hH u.ofLp v.ofLp]

/-- Quadratic expansion of `psdQuadNormSq H (u - v)` for symmetric `H`. -/
theorem psdQuadNormSq_sub {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) :
    psdQuadNormSq H (u - v) =
      psdQuadNormSq H u - 2 * dotProduct u.ofLp (H *ᵥ v.ofLp) + psdQuadNormSq H v := by
  simp only [psdQuadNormSq_def, WithLp.ofLp_sub, Matrix.mulVec_sub, sub_dotProduct,
    dotProduct_sub]
  linarith [dotProduct_symm_mulVec_comm hH u.ofLp v.ofLp]

/-- Quadratic homogeneity of `psdQuadNormSq H (c • v)`. -/
theorem psdQuadNormSq_smul {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    psdQuadNormSq H (c • v) = c ^ 2 * psdQuadNormSq H v := by
  simp only [psdQuadNormSq_def, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

private lemma parseval_eigenvectorUnitary {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (x : Fin d → ℝ) :
    ∑ i, ((star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) i) ^ 2 =
      dotProduct x x := by
  set U : Matrix (Fin d) (Fin d) ℝ := ↑hH.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.prop
  have hvec : x ᵥ* U = star U *ᵥ x := by
    ext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  calc ∑ i, ((star U *ᵥ x) i) ^ 2 = dotProduct (star U *ᵥ x) (star U *ᵥ x) := by
        simp [dotProduct, sq]
    _ = dotProduct x ((U * star U) *ᵥ x) := by
        conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    _ = dotProduct x x := by rw [hU, Matrix.one_mulVec]

/-- Trace-norm upper bound for a positive semidefinite quadratic form:
`vᵀ H v ≤ tr(H) ‖v‖²`. -/
theorem psdQuadNormSq_le_trace_mul_norm_sq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    psdQuadNormSq H v ≤ H.trace * ‖v‖ ^ 2 := by
  have h1 : H = Matrix.posSemidefRpow 1 H := (Matrix.posSemidefRpow_one hH.isHermitian).symm
  rw [psdQuadNormSq_def]
  conv_lhs => rw [h1, Matrix.dotProduct_posSemidefRpow_mulVec hH.isHermitian 1 v.ofLp]
  have htr : H.trace = ∑ j, hH.isHermitian.eigenvalues j := by
    simpa using hH.isHermitian.trace_eq_sum_eigenvalues
  have hnorm : ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq, Real.norm_eq_abs]
  rw [hnorm, ← parseval_eigenvectorUnitary hH.isHermitian v.ofLp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig_id :
      (if hH.isHermitian.eigenvalues i = 0 then (0 : ℝ)
       else hH.isHermitian.eigenvalues i ^ (1 : ℝ)) =
        hH.isHermitian.eigenvalues i := by
    by_cases hi : hH.isHermitian.eigenvalues i = 0 <;> simp [hi]
  rw [heig_id]
  have hle : hH.isHermitian.eigenvalues i ≤ H.trace := by
    rw [htr]
    exact Finset.single_le_sum (fun j _ ↦ hH.eigenvalues_nonneg j) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- The squared dual quadratic seminorm `vᵀ H⁻¹ v` induced by a real matrix `H` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def psdDualNormSq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct v.ofLp (H⁻¹ *ᵥ v.ofLp)

@[simp]
theorem psdDualNormSq_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    psdDualNormSq H v = dotProduct v.ofLp (H⁻¹ *ᵥ v.ofLp) := rfl

/-- Nonnegativity of `psdDualNormSq H v` when `H` is positive definite. -/
theorem psdDualNormSq_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ psdDualNormSq H v :=
  psdQuadNormSq_nonneg hH.inv.posSemidef v

private lemma posSemidefRpow_half_mul_self {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    Matrix.posSemidefRpow (1 / 2 : ℝ) H * Matrix.posSemidefRpow (1 / 2 : ℝ) H = H := by
  have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hH.posSemidef, h1,
    Matrix.posSemidefRpow_one hH.isHermitian]

private lemma posSemidefRpow_neg_half_mul_self {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    Matrix.posSemidefRpow (-1 / 2 : ℝ) H * Matrix.posSemidefRpow (-1 / 2 : ℝ) H = H⁻¹ := by
  have h1 : (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1 = 0 := by norm_num
  have hmul :
      (Matrix.posSemidefRpow (-1 / 2 : ℝ) H * Matrix.posSemidefRpow (-1 / 2 : ℝ) H) * H = 1 := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hH.posSemidef]
    conv_lhs => rhs; rw [← Matrix.posSemidefRpow_one hH.isHermitian]
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hH.posSemidef, h1,
      Matrix.posSemidefRpow_zero_of_posDef hH]
  exact (Matrix.inv_eq_left_inv hmul).symm

private lemma posSemidefRpow_neg_half_mul_half {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    Matrix.posSemidefRpow (-1 / 2 : ℝ) H * Matrix.posSemidefRpow (1 / 2 : ℝ) H = 1 := by
  have h1 : (-1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 := by norm_num
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hH.posSemidef, h1,
    Matrix.posSemidefRpow_zero_of_posDef hH]

private lemma posSemidefRpow_half_inv {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    (Matrix.posSemidefRpow (1 / 2 : ℝ) H)⁻¹ = Matrix.posSemidefRpow (-1 / 2 : ℝ) H :=
  Matrix.inv_eq_left_inv (posSemidefRpow_neg_half_mul_half hH)

/-- Dual-primal Cauchy–Schwarz inequality for a positive definite matrix `H`:
`|⟪g, v⟫| ≤ √(gᵀ H⁻¹ g) √(vᵀ H v)`. -/
theorem inner_le_sqrt_psdDualNormSq_mul_sqrt_psdQuadNormSq {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (g v : EuclideanSpace ℝ (Fin d)) :
    |inner ℝ g v| ≤ Real.sqrt (psdDualNormSq H g) * Real.sqrt (psdQuadNormSq H v) := by
  have hHhalf_symm : (Matrix.posSemidefRpow (1 / 2 : ℝ) H).IsSymm :=
    Matrix.isSymm_posSemidefRpow (1 / 2) H
  have hHnhalf_symm : (Matrix.posSemidefRpow (-1 / 2 : ℝ) H).IsSymm :=
    Matrix.isSymm_posSemidefRpow (-1 / 2) H
  have hmul1 : Matrix.posSemidefRpow (-1 / 2 : ℝ) H * Matrix.posSemidefRpow (1 / 2 : ℝ) H = 1 :=
    posSemidefRpow_neg_half_mul_half hH
  have hmul2 : Matrix.posSemidefRpow (-1 / 2 : ℝ) H * Matrix.posSemidefRpow (-1 / 2 : ℝ) H = H⁻¹ :=
    posSemidefRpow_neg_half_mul_self hH
  have hmul3 : Matrix.posSemidefRpow (1 / 2 : ℝ) H * Matrix.posSemidefRpow (1 / 2 : ℝ) H = H :=
    posSemidefRpow_half_mul_self hH
  generalize Matrix.posSemidefRpow (1 / 2 : ℝ) H = Hhalf at hHhalf_symm hmul1 hmul3
  generalize Matrix.posSemidefRpow (-1 / 2 : ℝ) H = Hnhalf at hHnhalf_symm hmul1 hmul2
  set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Hnhalf *ᵥ g.ofLp)
  set y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Hhalf *ᵥ v.ofLp)
  have hinner : inner ℝ x y = inner ℝ g v := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have h1 : dotProduct (Hnhalf *ᵥ g.ofLp) (Hhalf *ᵥ v.ofLp) = dotProduct g.ofLp v.ofLp := by
      calc dotProduct (Hnhalf *ᵥ g.ofLp) (Hhalf *ᵥ v.ofLp)
          = dotProduct ((Hnhalf *ᵥ g.ofLp) ᵥ* Hhalf) v.ofLp :=
            Matrix.dotProduct_mulVec (Hnhalf *ᵥ g.ofLp) Hhalf v.ofLp
        _ = dotProduct (g.ofLp ᵥ* (Hnhalfᵀ * Hhalf)) v.ofLp := by
            rw [Matrix.vecMul_mulVec]
        _ = dotProduct (g.ofLp ᵥ* (Hnhalf * Hhalf)) v.ofLp := by rw [hHnhalf_symm.eq]
        _ = dotProduct g.ofLp v.ofLp := by rw [hmul1, Matrix.vecMul_one]
    simpa [dotProduct, mul_comm] using h1
  have hx_sq : ‖x‖ ^ 2 = psdDualNormSq H g := by
    rw [EuclideanSpace.norm_sq_eq, psdDualNormSq_def]
    calc ∑ i, ‖x i‖ ^ 2 = dotProduct (Hnhalf *ᵥ g.ofLp) (Hnhalf *ᵥ g.ofLp) := by
          simp [x, dotProduct, sq, Real.norm_eq_abs]
      _ = dotProduct ((Hnhalf *ᵥ g.ofLp) ᵥ* Hnhalf) g.ofLp :=
          Matrix.dotProduct_mulVec (Hnhalf *ᵥ g.ofLp) Hnhalf g.ofLp
      _ = dotProduct (g.ofLp ᵥ* (Hnhalfᵀ * Hnhalf)) g.ofLp := by rw [Matrix.vecMul_mulVec]
      _ = dotProduct (g.ofLp ᵥ* H⁻¹) g.ofLp := by rw [hHnhalf_symm.eq, hmul2]
      _ = dotProduct g.ofLp (H⁻¹ *ᵥ g.ofLp) := (Matrix.dotProduct_mulVec g.ofLp H⁻¹ g.ofLp).symm
  have hy_sq : ‖y‖ ^ 2 = psdQuadNormSq H v := by
    rw [EuclideanSpace.norm_sq_eq, psdQuadNormSq_def]
    calc ∑ i, ‖y i‖ ^ 2 = dotProduct (Hhalf *ᵥ v.ofLp) (Hhalf *ᵥ v.ofLp) := by
          simp [y, dotProduct, sq, Real.norm_eq_abs]
      _ = dotProduct ((Hhalf *ᵥ v.ofLp) ᵥ* Hhalf) v.ofLp :=
          Matrix.dotProduct_mulVec (Hhalf *ᵥ v.ofLp) Hhalf v.ofLp
      _ = dotProduct (v.ofLp ᵥ* (Hhalfᵀ * Hhalf)) v.ofLp := by rw [Matrix.vecMul_mulVec]
      _ = dotProduct (v.ofLp ᵥ* H) v.ofLp := by rw [hHhalf_symm.eq, hmul3]
      _ = dotProduct v.ofLp (H *ᵥ v.ofLp) := (Matrix.dotProduct_mulVec v.ofLp H v.ofLp).symm
  have hx_norm : ‖x‖ = Real.sqrt (psdDualNormSq H g) := by
    rw [← hx_sq, Real.sqrt_sq (norm_nonneg x)]
  have hy_norm : ‖y‖ = Real.sqrt (psdQuadNormSq H v) := by
    rw [← hy_sq, Real.sqrt_sq (norm_nonneg y)]
  rw [← hinner, ← hx_norm, ← hy_norm]
  exact abs_real_inner_le_norm x y

/-- Squared dual-primal Cauchy–Schwarz inequality for a positive definite matrix `H`:
`⟪g, v⟫² ≤ (gᵀ H⁻¹ g) (vᵀ H v)`. -/
theorem inner_sq_le_psdDualNormSq_mul_psdQuadNormSq {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (g v : EuclideanSpace ℝ (Fin d)) :
    (inner ℝ g v) ^ 2 ≤ psdDualNormSq H g * psdQuadNormSq H v := by
  have h := inner_le_sqrt_psdDualNormSq_mul_sqrt_psdQuadNormSq hH g v
  have hsq : |inner ℝ g v| ^ 2 ≤
      (Real.sqrt (psdDualNormSq H g) * Real.sqrt (psdQuadNormSq H v)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (psdDualNormSq_nonneg hH g),
    Real.sq_sqrt (psdQuadNormSq_nonneg hH.posSemidef v)] at hsq
  exact hsq

/-- Positive semidefinite `d × d` real matrices with trace at most `d`. -/
@[expose] def traceBoundedPSDSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {H | H.PosSemidef ∧ H.trace ≤ (d : ℝ)}

@[simp]
theorem mem_traceBoundedPSDSet {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} :
    H ∈ traceBoundedPSDSet d ↔ H.PosSemidef ∧ H.trace ≤ (d : ℝ) := Iff.rfl

/-- Positive definite `d × d` real matrices with trace at most `d`. -/
@[expose] def traceBoundedPDSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {H | H.PosDef ∧ H.trace ≤ (d : ℝ)}

@[simp]
theorem mem_traceBoundedPDSet {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} :
    H ∈ traceBoundedPDSet d ↔ H.PosDef ∧ H.trace ≤ (d : ℝ) := Iff.rfl

/-- The `d × d` identity matrix belongs to `traceBoundedPDSet d`. -/
theorem one_mem_traceBoundedPDSet (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℝ) ∈ traceBoundedPDSet d := by
  simp [Matrix.PosDef.one]

/-- Every matrix in `traceBoundedPDSet d` belongs to `traceBoundedPSDSet d`. -/
theorem traceBoundedPDSet_subset_traceBoundedPSDSet (d : ℕ) :
    traceBoundedPDSet d ⊆ traceBoundedPSDSet d :=
  fun _ h ↦ ⟨h.1.posSemidef, h.2⟩

/-! ### Matrix Fractional-Power Potential and Trace Inequalities -/

private lemma posSemidef_vecMulVec_self_real {d : ℕ} (g : Fin d → ℝ) :
    (Matrix.vecMulVec g g).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star g

private lemma trace_mul_vecMulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    (M * Matrix.vecMulVec g g).trace = dotProduct g (M *ᵥ g) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma trace_mul_transpose_self_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_self_nonneg (M i j)

/-- Rank-one inverse-square-root potential inequality for full-matrix AdaGrad:
for `A.PosDef` and `B = A + g gᵀ`,
`gᵀ B^{-1/2} g ≤ 2 (tr(B^{1/2}) - tr(A^{1/2}))`. -/
theorem matrix_adaGrad_potential_step {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (g : Fin d → ℝ) :
    dotProduct g (Matrix.posSemidefRpow (-1 / 2 : ℝ) (A + Matrix.vecMulVec g g) *ᵥ g) ≤
      2 * ((Matrix.posSemidefRpow (1 / 2 : ℝ) (A + Matrix.vecMulVec g g)).trace -
        (Matrix.posSemidefRpow (1 / 2 : ℝ) A).trace) := by
  set B : Matrix (Fin d) (Fin d) ℝ := A + Matrix.vecMulVec g g
  have hB : B.PosDef := hA.add_posSemidef (posSemidef_vecMulVec_self_real g)
  have hBnhalf_B :
      Matrix.posSemidefRpow (-1 / 2 : ℝ) B * B = Matrix.posSemidefRpow (1 / 2 : ℝ) B := by
    conv_lhs => rhs; rw [← Matrix.posSemidefRpow_one hB.isHermitian]
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hB.posSemidef]
    norm_num
  have hBq_sq :
      Matrix.posSemidefRpow (1 / 4 : ℝ) B * Matrix.posSemidefRpow (1 / 4 : ℝ) B =
        Matrix.posSemidefRpow (1 / 2 : ℝ) B := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hB.posSemidef]; norm_num
  have hBnq_sq :
      Matrix.posSemidefRpow (-1 / 4 : ℝ) B * Matrix.posSemidefRpow (-1 / 4 : ℝ) B =
        Matrix.posSemidefRpow (-1 / 2 : ℝ) B := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hB.posSemidef]; norm_num
  have hBq_Bnq :
      Matrix.posSemidefRpow (1 / 4 : ℝ) B * Matrix.posSemidefRpow (-1 / 4 : ℝ) B = 1 := by
    have h0 : (1 / 4 : ℝ) + (-1 / 4 : ℝ) = 0 := by norm_num
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hB.posSemidef, h0,
      Matrix.posSemidefRpow_zero_of_posDef hB]
  have hBnq_Bq :
      Matrix.posSemidefRpow (-1 / 4 : ℝ) B * Matrix.posSemidefRpow (1 / 4 : ℝ) B = 1 := by
    have h0 : (-1 / 4 : ℝ) + (1 / 4 : ℝ) = 0 := by norm_num
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hB.posSemidef, h0,
      Matrix.posSemidefRpow_zero_of_posDef hB]
  have hAhalf_sq := posSemidefRpow_half_mul_self hA
  have hBq_symm := Matrix.isSymm_posSemidefRpow (1 / 4) B
  have hBnq_symm := Matrix.isSymm_posSemidefRpow (-1 / 4) B
  have hAhalf_symm := Matrix.isSymm_posSemidefRpow (1 / 2) A
  generalize Matrix.posSemidefRpow (1 / 2 : ℝ) B = Bhalf at hBnhalf_B hBq_sq
  generalize Matrix.posSemidefRpow (-1 / 2 : ℝ) B = Bnhalf at hBnhalf_B hBnq_sq
  generalize Matrix.posSemidefRpow (1 / 4 : ℝ) B = Bq at hBq_sq hBq_Bnq hBnq_Bq hBq_symm
  generalize Matrix.posSemidefRpow (-1 / 4 : ℝ) B = Bnq at hBnq_sq hBq_Bnq hBnq_Bq hBnq_symm
  generalize Matrix.posSemidefRpow (1 / 2 : ℝ) A = Ahalf at hAhalf_sq hAhalf_symm
  have hdot : dotProduct g (Bnhalf *ᵥ g) = Bhalf.trace - (Bnhalf * A).trace := by
    have hvec : Matrix.vecMulVec g g = B - A := (add_sub_cancel_left A _).symm
    rw [← trace_mul_vecMulVec Bnhalf g, hvec, Matrix.mul_sub, Matrix.trace_sub, hBnhalf_B]
  set M : Matrix (Fin d) (Fin d) ℝ := Bq - Ahalf * Bnq
  have hMMT :
      M * Mᵀ = Bhalf - Ahalf - Ahalf + Ahalf * Bnhalf * Ahalf := by
    have hMT : Mᵀ = Bq - Bnq * Ahalf := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, hBq_symm.eq, hBnq_symm.eq, hAhalf_symm.eq]
    rw [hMT]
    calc (Bq - Ahalf * Bnq) * (Bq - Bnq * Ahalf)
        = Bq * Bq - (Bq * Bnq) * Ahalf - Ahalf * (Bnq * Bq) +
            Ahalf * (Bnq * Bnq) * Ahalf := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
      _ = Bhalf - Ahalf - Ahalf + Ahalf * Bnhalf * Ahalf := by
          rw [hBq_sq, hBq_Bnq, hBnq_Bq, hBnq_sq, one_mul, mul_one]
  have htr_cycl : (Ahalf * Bnhalf * Ahalf).trace = (Bnhalf * A).trace := by
    calc (Ahalf * Bnhalf * Ahalf).trace
        = (Ahalf * (Bnhalf * Ahalf)).trace := by rw [Matrix.mul_assoc]
      _ = ((Bnhalf * Ahalf) * Ahalf).trace := Matrix.trace_mul_comm _ _
      _ = (Bnhalf * (Ahalf * Ahalf)).trace := by rw [Matrix.mul_assoc]
      _ = (Bnhalf * A).trace := by rw [hAhalf_sq]
  have htr_nonneg : 0 ≤ (M * Mᵀ).trace := trace_mul_transpose_self_nonneg M
  rw [hMMT, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr_cycl] at htr_nonneg
  linarith

/-- Frobenius Cauchy–Schwarz trace bound: for positive definite `G` and `H` with `tr(H) ≤ d`,
`tr(G^{1/2}) ≤ √d √(tr(H⁻¹ G))`. -/
theorem trace_rpow_half_le_sqrt_dim_mul_trace_inv_mul {d : ℕ}
    {G H : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (hH : H.PosDef)
    (hHtr : H.trace ≤ (d : ℝ)) :
    (Matrix.posSemidefRpow (1 / 2 : ℝ) G).trace ≤ Real.sqrt d * Real.sqrt (H⁻¹ * G).trace := by
  have hGhalf_nonneg : 0 ≤ (Matrix.posSemidefRpow (1 / 2 : ℝ) G).trace :=
    (Matrix.posSemidefRpow_posSemidef hG.posSemidef (1 / 2)).trace_nonneg
  have hGhalf_symm : (Matrix.posSemidefRpow (1 / 2 : ℝ) G).IsSymm :=
    Matrix.isSymm_posSemidefRpow (1 / 2) G
  have hHhalf_symm : (Matrix.posSemidefRpow (1 / 2 : ℝ) H).IsSymm :=
    Matrix.isSymm_posSemidefRpow (1 / 2) H
  have hHnhalf_symm : (Matrix.posSemidefRpow (-1 / 2 : ℝ) H).IsSymm :=
    Matrix.isSymm_posSemidefRpow (-1 / 2) H
  have hGhalf_sq :
      Matrix.posSemidefRpow (1 / 2 : ℝ) G * Matrix.posSemidefRpow (1 / 2 : ℝ) G = G :=
    posSemidefRpow_half_mul_self hG
  have hHhalf_sq :
      Matrix.posSemidefRpow (1 / 2 : ℝ) H * Matrix.posSemidefRpow (1 / 2 : ℝ) H = H :=
    posSemidefRpow_half_mul_self hH
  have hHnhalf_sq :
      Matrix.posSemidefRpow (-1 / 2 : ℝ) H * Matrix.posSemidefRpow (-1 / 2 : ℝ) H = H⁻¹ :=
    posSemidefRpow_neg_half_mul_self hH
  have hHnhalf_Hhalf :
      Matrix.posSemidefRpow (-1 / 2 : ℝ) H * Matrix.posSemidefRpow (1 / 2 : ℝ) H = 1 :=
    posSemidefRpow_neg_half_mul_half hH
  generalize Matrix.posSemidefRpow (1 / 2 : ℝ) G = Ghalf at hGhalf_nonneg hGhalf_symm hGhalf_sq
  generalize Matrix.posSemidefRpow (1 / 2 : ℝ) H = Hhalf at hHhalf_symm hHhalf_sq hHnhalf_Hhalf
  generalize Matrix.posSemidefRpow (-1 / 2 : ℝ) H = Hnhalf at hHnhalf_symm hHnhalf_sq hHnhalf_Hhalf
  have hXT : (Hnhalf * Ghalf)ᵀ = Ghalf * Hnhalf := by
    rw [Matrix.transpose_mul, hGhalf_symm.eq, hHnhalf_symm.eq]
  have hXTY : ((Hnhalf * Ghalf)ᵀ * Hhalf).trace = Ghalf.trace := by
    rw [hXT, Matrix.mul_assoc, hHnhalf_Hhalf, mul_one]
  have hXTX : ((Hnhalf * Ghalf)ᵀ * (Hnhalf * Ghalf)).trace = (H⁻¹ * G).trace := by
    calc ((Hnhalf * Ghalf)ᵀ * (Hnhalf * Ghalf)).trace
        = ((Ghalf * Hnhalf) * (Hnhalf * Ghalf)).trace := by rw [hXT]
      _ = ((Ghalf * (Hnhalf * Hnhalf)) * Ghalf).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Ghalf * H⁻¹) * Ghalf).trace := by rw [hHnhalf_sq]
      _ = (Ghalf * (Ghalf * H⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = ((Ghalf * Ghalf) * H⁻¹).trace := by rw [Matrix.mul_assoc]
      _ = (G * H⁻¹).trace := by rw [hGhalf_sq]
      _ = (H⁻¹ * G).trace := Matrix.trace_mul_comm G H⁻¹
  have hYTY : (Hhalfᵀ * Hhalf).trace = H.trace := by
    rw [hHhalf_symm.eq, hHhalf_sq]
  generalize Hnhalf * Ghalf = X at hXTY hXTX
  have hcs : ((Xᵀ * Hhalf).trace) ^ 2 ≤ (Xᵀ * X).trace * (Hhalfᵀ * Hhalf).trace := by
    have h1 : (Xᵀ * Hhalf).trace = ∑ p : Fin d × Fin d, X p.1 p.2 * Hhalf p.1 p.2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h2 : (Xᵀ * X).trace = ∑ p : Fin d × Fin d, X p.1 p.2 ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h3 : (Hhalfᵀ * Hhalf).trace = ∑ p : Fin d × Fin d, Hhalf p.1 p.2 ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [h1, h2, h3]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p ↦ X p.1 p.2) (fun p ↦ Hhalf p.1 p.2)
  rw [hXTY, hXTX, hYTY] at hcs
  have hHG_nonneg : 0 ≤ (H⁻¹ * G).trace := by
    rw [← hXTX]
    have hXT_eq : Xᵀ * X = Xᵀ * Xᵀᵀ := by rw [Matrix.transpose_transpose]
    rw [hXT_eq]
    exact trace_mul_transpose_self_nonneg Xᵀ
  have hsq_le : Ghalf.trace ^ 2 ≤ (d : ℝ) * (H⁻¹ * G).trace := by
    calc Ghalf.trace ^ 2 ≤ (H⁻¹ * G).trace * H.trace := hcs
      _ ≤ (H⁻¹ * G).trace * (d : ℝ) := mul_le_mul_of_nonneg_left hHtr hHG_nonneg
      _ = (d : ℝ) * (H⁻¹ * G).trace := mul_comm _ _
  have hsqrt : Ghalf.trace ≤ Real.sqrt ((d : ℝ) * (H⁻¹ * G).trace) :=
    Real.le_sqrt_of_sq_le hsq_le
  rwa [Real.sqrt_mul (Nat.cast_nonneg d)] at hsqrt

/-! ### Weighted PSD Projection onto Nonempty Closed Convex Sets -/

/-- Weighted quadratic projection of `z` onto `K ⊆ EuclideanSpace ℝ (Fin d)` with respect to the
metric matrix `S`: returns a minimizer in `K` of `x ↦ psdQuadNormSq S (x - z)` when one exists,
and `z` otherwise. -/
noncomputable def psdProj {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (S : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ y ∈ K, ∀ u ∈ K, psdQuadNormSq S (y - z) ≤ psdQuadNormSq S (u - z) then
    Classical.choose h
  else z

private lemma exists_pos_mul_norm_sq_le_psdQuadNormSq {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∃ μ > 0, ∀ w : EuclideanSpace ℝ (Fin d), μ * ‖w‖ ^ 2 ≤ psdQuadNormSq S w := by
  obtain ⟨μ, hμ, hbound⟩ :=
    Matrix.exists_pos_le_dotProduct_posSemidefRpow_mulVec_of_ortho_ker hS.posSemidef 1
  refine ⟨μ, hμ, fun w ↦ ?_⟩
  have hker : ∀ v : Fin d → ℝ, S *ᵥ v = 0 → dotProduct v w.ofLp = 0 := by
    intro v hv
    have hv0 : v = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct v (S *ᵥ v) := by simpa using hS.dotProduct_mulVec_pos hne
      simp [hv] at hpos
    simp [hv0]
  have h1 := hbound w.ofLp hker
  rw [Matrix.posSemidefRpow_one hS.isHermitian] at h1
  have hnorm : ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq, Real.norm_eq_abs]
  rw [psdQuadNormSq_def, hnorm]
  exact h1

private lemma continuous_psdQuadNormSq_sub {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ psdQuadNormSq S (x - z)) := by
  have hcoord :
      ∀ i : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (x - z).ofLp i) :=
    fun i ↦ ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
      (continuous_id.sub continuous_const)
  simp only [psdQuadNormSq_def, dotProduct, Matrix.mulVec]
  fun_prop

/-- Existence of a weighted quadratic minimizer on any nonempty closed subset `K` when `S` is
positive definite. -/
theorem exists_isMinOn_psdQuadNormSq {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ K, ∀ u ∈ K, psdQuadNormSq S (y - z) ≤ psdQuadNormSq S (u - z) := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  obtain ⟨μ, hμ, hcoerc⟩ := exists_pos_mul_norm_sq_le_psdQuadNormSq hS
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ psdQuadNormSq S (x - z)
  set R : ℝ := Real.sqrt (f x₀ / μ)
  set C : Set (EuclideanSpace ℝ (Fin d)) := K ∩ Metric.closedBall z R
  have hx₀_C : x₀ ∈ C := by
    refine ⟨hx₀, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖x₀ - z‖ ^ 2 ≤ f x₀ / μ := by
      rw [le_div_iff₀ hμ, mul_comm]
      exact hcoerc (x₀ - z)
    exact Real.le_sqrt_of_sq_le h1
  have hC_compact : IsCompact C :=
    (isCompact_closedBall z R).of_isClosed_subset
      (hK_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  obtain ⟨y, hyC, hy_min⟩ :=
    hC_compact.exists_isMinOn ⟨x₀, hx₀_C⟩ (continuous_psdQuadNormSq_sub S z).continuousOn
  refine ⟨y, hyC.1, fun u hu ↦ ?_⟩
  by_cases huC : u ∈ C
  · exact hy_min huC
  · have hu_far : R < dist u z := by
      by_contra hle
      exact huC ⟨hu, Metric.mem_closedBall.mpr (not_lt.mp hle)⟩
    rw [dist_eq_norm] at hu_far
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = f x₀ / μ :=
      Real.sq_sqrt (div_nonneg (psdQuadNormSq_nonneg hS.posSemidef _) hμ.le)
    have hR_lt_sq : R ^ 2 < ‖u - z‖ ^ 2 := pow_lt_pow_left₀ hu_far hR_nonneg (by decide)
    have hfx₀_lt : f x₀ < f u := by
      have h2 : f x₀ < μ * ‖u - z‖ ^ 2 := by
        rw [hR_sq, div_lt_iff₀ hμ, mul_comm] at hR_lt_sq
        exact hR_lt_sq
      exact lt_of_lt_of_le h2 (hcoerc (u - z))
    exact (hy_min hx₀_C).trans hfx₀_lt.le

private lemma psdProj_eq_choose {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {S : Matrix (Fin d) (Fin d) ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hex : ∃ y ∈ K, ∀ u ∈ K, psdQuadNormSq S (y - z) ≤ psdQuadNormSq S (u - z)) :
    psdProj K S z = Classical.choose hex := by
  unfold psdProj
  split_ifs
  rfl

/-- `psdProj K S z` belongs to `K` whenever `K` is nonempty and closed and `S` is positive
definite. -/
theorem psdProj_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    psdProj K S z ∈ K := by
  have hex := exists_isMinOn_psdQuadNormSq hK_ne hK_closed hS z
  rw [psdProj_eq_choose hex]
  exact (Classical.choose_spec hex).1

/-- Optimality of `psdProj K S z` over `K`. -/
theorem psdProj_isMinOn {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    psdQuadNormSq S (psdProj K S z - z) ≤ psdQuadNormSq S (u - z) := by
  have hex := exists_isMinOn_psdQuadNormSq hK_ne hK_closed hS z
  rw [psdProj_eq_choose hex]
  exact (Classical.choose_spec hex).2 u hu

/-- If `z ∈ K` and `S` is positive definite, then `psdProj K S z = z`. -/
theorem psdProj_eq_self_of_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ K) :
    psdProj K S z = z := by
  have hex : ∃ y ∈ K, ∀ u ∈ K, psdQuadNormSq S (y - z) ≤ psdQuadNormSq S (u - z) := by
    refine ⟨z, hz, fun u _ ↦ ?_⟩
    rw [sub_self, psdQuadNormSq_zero]
    exact psdQuadNormSq_nonneg hS.posSemidef _
  rw [psdProj_eq_choose hex]
  have hle := (Classical.choose_spec hex).2 z hz
  simp only [sub_self, psdQuadNormSq_zero] at hle
  have heq0 : psdQuadNormSq S (Classical.choose hex - z) = 0 :=
    le_antisymm hle (psdQuadNormSq_nonneg hS.posSemidef _)
  exact sub_eq_zero.mp ((psdQuadNormSq_eq_zero_iff hS _).mp heq0)

/-- First-order variational inequality for `psdProj K S z` on a closed convex set `K`:
`0 ≤ (psdProj K S z - z)ᵀ S (u - psdProj K S z)` for every `u ∈ K`. -/
theorem psdProj_var_ineq {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    0 ≤ dotProduct (psdProj K S z - z).ofLp (S *ᵥ (u - psdProj K S z).ofLp) := by
  set y := psdProj K S z
  have hy : y ∈ K := psdProj_mem hK_ne hK_closed hS z
  by_contra hlt
  push Not at hlt
  set b : ℝ := dotProduct (y - z).ofLp (S *ᵥ (u - y).ofLp)
  set c : ℝ := psdQuadNormSq S (u - y)
  have hc_nonneg : 0 ≤ c := psdQuadNormSq_nonneg hS.posSemidef (u - y)
  set t : ℝ := min 1 (-b / (c + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have hw_mem : (1 - t) • y + t • u ∈ K :=
    hK_conv hy hu (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  have hw_eq : (1 - t) • y + t • u - z = (y - z) + t • (u - y) := by
    module
  have hmin := psdProj_isMinOn hK_ne hK_closed hS z hw_mem
  rw [hw_eq, psdQuadNormSq_add hS.isHermitian.isSymm, psdQuadNormSq_smul, WithLp.ofLp_smul,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hmin
  change psdQuadNormSq S (y - z) ≤ psdQuadNormSq S (y - z) + 2 * (t * b) + t ^ 2 * c at hmin
  have ht_sq_le : t ^ 2 * c ≤ t * c :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one ht_pos.le ht_le_one (by decide)) hc_nonneg
  have htc_le : t * (c + 1) ≤ -b := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hnonneg : 0 ≤ t * (2 * b + t * c) := by linarith
  have hneg : t * (2 * b + t * c) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
  linarith

/-- Pythagorean nonexpansiveness of `psdProj K S z` on a closed convex set `K`:
`‖psdProj K S z - u‖_S² ≤ ‖z - u‖_S²` for every `u ∈ K`. -/
theorem psdProj_pythagorean_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    psdQuadNormSq S (psdProj K S z - u) ≤ psdQuadNormSq S (z - u) := by
  set y := psdProj K S z
  have hdecomp : z - u = (z - y) + (y - u) := (sub_add_sub_cancel z y u).symm
  have hzy : psdQuadNormSq S (z - y) = psdQuadNormSq S (y - z) := by
    have hneg : z - y = (-1 : ℝ) • (y - z) := by module
    rw [hneg, psdQuadNormSq_smul]
    ring
  have hcross : dotProduct (z - y).ofLp (S *ᵥ (y - u).ofLp) =
      dotProduct (y - z).ofLp (S *ᵥ (u - y).ofLp) := by
    simp only [WithLp.ofLp_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [hdecomp, psdQuadNormSq_add hS.isHermitian.isSymm, hzy, hcross]
  have hyz_nonneg : 0 ≤ psdQuadNormSq S (y - z) := psdQuadNormSq_nonneg hS.posSemidef (y - z)
  have hvar : 0 ≤ dotProduct (y - z).ofLp (S *ᵥ (u - y).ofLp) :=
    psdProj_var_ineq hK_ne hK_closed hK_conv hS z hu
  linarith

/-- One-step mirror-descent linear regret inequality for a weighted quadratic projection step
`y = psdProj K S (x - η S⁻¹ g)`:
`⟪g, x - u⟫ ≤ (1 / (2 η)) (‖x - u‖_S² - ‖y - u‖_S²) + (η / 2) ‖g‖_{S⁻¹}²`. -/
theorem psdProj_one_step_inner_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {η : ℝ} (hη : 0 < η) (x g : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    inner ℝ g (x - u) ≤
      (1 / (2 * η)) *
          (psdQuadNormSq S (x - u) -
            psdQuadNormSq S (psdProj K S (x - WithLp.toLp 2 (η • (S⁻¹ *ᵥ g.ofLp))) - u)) +
        (η / 2) * psdDualNormSq S g := by
  set step : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (η • (S⁻¹ *ᵥ g.ofLp))
  set z : EuclideanSpace ℝ (Fin d) := x - step
  have hpyth := psdProj_pythagorean_le hK_ne hK_closed hK_conv hS z hu
  have hzu : z - u = (x - u) - step := sub_right_comm x step u
  have hS_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hS_step : S *ᵥ step.ofLp = η • g.ofLp := by
    dsimp only [step]
    rw [WithLp.ofLp_toLp, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hS_inv, Matrix.one_mulVec]
  have hcross : dotProduct (x - u).ofLp (S *ᵥ step.ofLp) = η * inner ℝ g (x - u) := by
    rw [hS_step, dotProduct_smul, smul_eq_mul, PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  have hstep_sq : psdQuadNormSq S step = η ^ 2 * psdDualNormSq S g := by
    rw [psdQuadNormSq_def, hS_step, psdDualNormSq_def]
    simp only [step, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm]
    ring
  rw [hzu] at hpyth
  conv_rhs at hpyth => rw [psdQuadNormSq_sub hS.isHermitian.isSymm, hcross, hstep_sq]
  have h2η : 0 < 2 * η := by linarith
  rw [← sub_le_iff_le_add, one_div_mul_eq_div, le_div_iff₀ h2η]
  nlinarith

/-! ### Diagonal AdaGrad Rollout and Regret Bound -/

/-- Diagonal AdaGrad preconditioner `diag(√(δ² + ∑_{r=s}^τ g_{r,i}²))` at round `τ ≥ s`. -/
@[expose] noncomputable def diagAdaGradGram {d : ℕ} (δ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (δ ^ 2 + ∑ r ∈ Finset.Icc s τ, (g r i) ^ 2)

@[simp]
theorem diagAdaGradGram_def {d : ℕ} (δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) :
    diagAdaGradGram δ g s τ =
      Matrix.diagonal fun i ↦ Real.sqrt (δ ^ 2 + ∑ r ∈ Finset.Icc s τ, (g r i) ^ 2) := rfl

private lemma diagAdaGradGram_diag_pos {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) (i : Fin d) :
    0 < Real.sqrt (δ ^ 2 + ∑ r ∈ Finset.Icc s τ, (g r i) ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  have hsum : 0 ≤ ∑ r ∈ Finset.Icc s τ, (g r i) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  positivity

/-- Positive definiteness of `diagAdaGradGram δ g s τ` whenever `0 < δ`. -/
theorem diagAdaGradGram_posDef {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) :
    (diagAdaGradGram δ g s τ).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ diagAdaGradGram_diag_pos hδ g s τ i

/-- Diagonal AdaGrad iterate sequence initialized at `x₀` at round `s` and updated via weighted
quadratic projections onto `K` for rounds `τ ≥ s`. -/
noncomputable def diagAdaGradSeq {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (s : ℕ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | τ + 1 =>
    if τ < s then x₀
    else
      let x := diagAdaGradSeq K x₀ η δ g s τ
      let S := diagAdaGradGram δ g s τ
      psdProj K S (x - WithLp.toLp 2 (η • (S⁻¹ *ᵥ (g τ).ofLp)))

@[simp]
theorem diagAdaGradSeq_zero {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    diagAdaGradSeq K x₀ η δ g s 0 = x₀ := by
  simp [diagAdaGradSeq]

/-- For every `τ ≤ s`, `diagAdaGradSeq K x₀ η δ g s τ = x₀`. -/
theorem diagAdaGradSeq_of_le {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    {s τ : ℕ} (hτ : τ ≤ s) :
    diagAdaGradSeq K x₀ η δ g s τ = x₀ := by
  cases τ with
  | zero => exact diagAdaGradSeq_zero K x₀ η δ g s
  | succ k =>
    simp [diagAdaGradSeq, Nat.succ_le_iff.mp hτ]

/-- One-step recurrence of `diagAdaGradSeq` for `s ≤ τ`. -/
theorem diagAdaGradSeq_succ_of_ge {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    {s τ : ℕ} (hτ : s ≤ τ) :
    diagAdaGradSeq K x₀ η δ g s (τ + 1) =
      psdProj K (diagAdaGradGram δ g s τ)
        (diagAdaGradSeq K x₀ η δ g s τ -
          WithLp.toLp 2 (η • ((diagAdaGradGram δ g s τ)⁻¹ *ᵥ (g τ).ofLp))) := by
  simp [diagAdaGradSeq, not_lt.mpr hτ]

/-- Feasibility of all iterates of `diagAdaGradSeq` when `x₀ ∈ K` and `0 < δ`. -/
theorem diagAdaGradSeq_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (η : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) :
    diagAdaGradSeq K x₀ η δ g s τ ∈ K := by
  induction τ with
  | zero => simpa using hx₀
  | succ k ih =>
    by_cases hk : k < s
    · simp [diagAdaGradSeq, hk, hx₀]
    · rw [diagAdaGradSeq_succ_of_ge K x₀ η δ g (not_lt.mp hk)]
      exact psdProj_mem hK_ne hK_closed (diagAdaGradGram_posDef hδ g s k) _

private lemma psdQuadNormSq_diagAdaGradGram {d : ℕ} (δ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    psdQuadNormSq (diagAdaGradGram δ g s τ) w =
      ∑ i : Fin d, Real.sqrt (δ ^ 2 + ∑ r ∈ Finset.Icc s τ, (g r i) ^ 2) * (w i) ^ 2 := by
  simp only [psdQuadNormSq_def, diagAdaGradGram_def, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma psdDualNormSq_diagAdaGradGram {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    psdDualNormSq (diagAdaGradGram δ g s τ) v =
      ∑ i : Fin d, (v i) ^ 2 / Real.sqrt (δ ^ 2 + ∑ r ∈ Finset.Icc s τ, (g r i) ^ 2) := by
  have hinv :
      (diagAdaGradGram δ g s τ)⁻¹ =
        Matrix.diagonal fun i ↦
          (Real.sqrt (δ ^ 2 + ∑ r ∈ Finset.Icc s τ, (g r i) ^ 2))⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagAdaGradGram_def, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (diagAdaGradGram_diag_pos hδ g s τ i).ne']
    · simp [hij]
  rw [psdDualNormSq_def, hinv]
  simp only [dotProduct, Matrix.mulVec_diagonal, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_Icc_eq_sum_range_add {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {s t : ℕ} (hst : s ≤ t) :
    ∑ r ∈ Finset.Icc s t, f r = ∑ k ∈ Finset.range (t - s + 1), f (s + k) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ s + k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ hab
    exact Nat.add_left_cancel hab
  · intro r hr
    rw [Finset.mem_Icc] at hr
    refine ⟨r - s, Finset.mem_range.mpr (by omega), by omega⟩

private lemma telescoping_diag_quad_bound {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {Dinf : ℝ} (hK_bdd : ∀ x ∈ K, ∀ i : Fin d, |x i| ≤ Dinf)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hx : ∀ τ, x τ ∈ K)
    (w : ℕ → Fin d → ℝ) (hw_nonneg : ∀ k i, 0 ≤ w k i)
    (hw_mono : ∀ k i, w k i ≤ w (k + 1) i) (s T : ℕ) :
    ∑ k ∈ Finset.range (T + 1),
      ((∑ i : Fin d, w k i * (x (s + k) i - u i) ^ 2) -
        (∑ i : Fin d, w k i * (x (s + k + 1) i - u i) ^ 2)) ≤
      4 * Dinf ^ 2 * ∑ i : Fin d, w T i := by
  have hcoord : ∀ i : Fin d,
      ∑ k ∈ Finset.range (T + 1),
        (w k i * (x (s + k) i - u i) ^ 2 - w k i * (x (s + k + 1) i - u i) ^ 2) ≤
      4 * Dinf ^ 2 * w T i := by
    intro i
    have hdiff_sq : ∀ τ, (x τ i - u i) ^ 2 ≤ 4 * Dinf ^ 2 := by
      intro τ
      have habs : |x τ i - u i| ≤ 2 * Dinf := by
        calc |x τ i - u i| ≤ |x τ i| + |u i| := abs_sub _ _
          _ ≤ Dinf + Dinf := add_le_add (hK_bdd (x τ) (hx τ) i) (hK_bdd u hu i)
          _ = 2 * Dinf := by ring
      have hsq : |x τ i - u i| ^ 2 ≤ (2 * Dinf) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      linarith
    have hinv : ∀ m : ℕ,
        (∑ k ∈ Finset.range (m + 1),
            (w k i * (x (s + k) i - u i) ^ 2 - w k i * (x (s + k + 1) i - u i) ^ 2)) +
          w m i * (x (s + m + 1) i - u i) ^ 2 ≤
        4 * Dinf ^ 2 * w m i := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero, sub_add_cancel]
        calc w 0 i * (x s i - u i) ^ 2 ≤ w 0 i * (4 * Dinf ^ 2) :=
              mul_le_mul_of_nonneg_left (hdiff_sq s) (hw_nonneg 0 i)
          _ = 4 * Dinf ^ 2 * w 0 i := mul_comm _ _
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hs_eq : s + (m + 1) = s + m + 1 := by omega
        have h1 :
            (w (m + 1) i - w m i) * (x (s + m + 1) i - u i) ^ 2 ≤
              4 * Dinf ^ 2 * (w (m + 1) i - w m i) :=
          (mul_le_mul_of_nonneg_left (hdiff_sq (s + m + 1))
            (sub_nonneg.mpr (hw_mono m i))).trans_eq (mul_comm _ _)
        rw [hs_eq]
        linarith
    have htail : 0 ≤ w T i * (x (s + T + 1) i - u i) ^ 2 :=
      mul_nonneg (hw_nonneg T i) (sq_nonneg _)
    have hT := hinv T
    linarith
  calc ∑ k ∈ Finset.range (T + 1),
        ((∑ i : Fin d, w k i * (x (s + k) i - u i) ^ 2) -
          (∑ i : Fin d, w k i * (x (s + k + 1) i - u i) ^ 2))
      = ∑ i : Fin d, ∑ k ∈ Finset.range (T + 1),
          (w k i * (x (s + k) i - u i) ^ 2 - w k i * (x (s + k + 1) i - u i) ^ 2) := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_comm
    _ ≤ ∑ i : Fin d, 4 * Dinf ^ 2 * w T i := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 4 * Dinf ^ 2 * ∑ i : Fin d, w T i := (Finset.mul_sum _ _ _).symm

/-- Diagonal AdaGrad regret bound: on a nonempty closed convex set `K ⊆ EuclideanSpace ℝ (Fin d)`
contained in the `ℓ∞`-box `[-Dinf, Dinf]^d` (`Dinf > 0`), with step scale `η = Dinf` and damping
`δ > 0`, the cumulative linearized regret from `s` to `t` (`s ≤ t`) satisfies
`∑_{τ=s}^t (ℓ_τ(x_τ) - ℓ_τ(u)) ≤ 3 Dinf ∑_{i=1}^d √(δ² + ∑_{τ=s}^t g_{τ,i}²)`. -/
theorem diagAdaGrad_regret_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {x₀ u : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (hu : u ∈ K)
    {Dinf δ η : ℝ} (hDinf : 0 < Dinf) (hK_bdd : ∀ x ∈ K, ∀ i : Fin d, |x i| ≤ Dinf)
    (hδ : 0 < δ) (hη : η = Dinf) {s t : ℕ} (hst : s ≤ t)
    {ℓ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g : ℕ → EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ τ, ℓ τ (diagAdaGradSeq K x₀ η δ g s τ) - ℓ τ u ≤
      inner ℝ (g τ) (diagAdaGradSeq K x₀ η δ g s τ - u)) :
    ∑ τ ∈ Finset.Icc s t, (ℓ τ (diagAdaGradSeq K x₀ η δ g s τ) - ℓ τ u) ≤
      3 * Dinf * ∑ i : Fin d, Real.sqrt (δ ^ 2 + ∑ τ ∈ Finset.Icc s t, (g τ i) ^ 2) := by
  rw [hη] at hsub ⊢
  set x := diagAdaGradSeq K x₀ Dinf δ g s
  set T := t - s
  have hx_mem : ∀ τ, x τ ∈ K := diagAdaGradSeq_mem hK_ne hK_closed hx₀ Dinf hδ g s
  have hone_step : ∀ k : ℕ,
      inner ℝ (g (s + k)) (x (s + k) - u) ≤
        (1 / (2 * Dinf)) *
            (psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k) - u) -
              psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k + 1) - u)) +
          (Dinf / 2) * psdDualNormSq (diagAdaGradGram δ g s (s + k)) (g (s + k)) := by
    intro k
    have hge : s ≤ s + k := Nat.le_add_right s k
    have hsucc : x (s + k + 1) =
        psdProj K (diagAdaGradGram δ g s (s + k))
          (x (s + k) -
            WithLp.toLp 2 (Dinf • ((diagAdaGradGram δ g s (s + k))⁻¹ *ᵥ (g (s + k)).ofLp))) :=
      diagAdaGradSeq_succ_of_ge K x₀ Dinf δ g hge
    rw [hsucc]
    exact psdProj_one_step_inner_le hK_ne hK_closed hK_conv
      (diagAdaGradGram_posDef hδ g s (s + k)) hDinf (x (s + k)) (g (s + k)) hu
  set w : ℕ → Fin d → ℝ := fun k i ↦
    Real.sqrt (δ ^ 2 + ∑ j ∈ Finset.range (k + 1), (g (s + j) i) ^ 2)
  have hw_eq : ∀ k i,
      Real.sqrt (δ ^ 2 + ∑ r ∈ Finset.Icc s (s + k), (g r i) ^ 2) = w k i := by
    intro k i
    simp only [w]
    congr 2
    rw [sum_Icc_eq_sum_range_add (fun r ↦ (g r i) ^ 2) (Nat.le_add_right s k)]
    simp
  have hw_nonneg : ∀ k i, 0 ≤ w k i := fun _ _ ↦ Real.sqrt_nonneg _
  have hw_mono : ∀ k i, w k i ≤ w (k + 1) i := by
    intro k i
    refine Real.sqrt_le_sqrt ?_
    have hsum :
        ∑ j ∈ Finset.range (k + 1 + 1), (g (s + j) i) ^ 2 =
          (∑ j ∈ Finset.range (k + 1), (g (s + j) i) ^ 2) + (g (s + (k + 1)) i) ^ 2 :=
      Finset.sum_range_succ _ (k + 1)
    linarith [sq_nonneg (g (s + (k + 1)) i)]
  have hprimal_sum :
      ∑ k ∈ Finset.range (T + 1),
        (psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k) - u) -
          psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k + 1) - u)) ≤
        4 * Dinf ^ 2 * ∑ i : Fin d, w T i := by
    have hrew : ∀ k,
        psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k) - u) -
          psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k + 1) - u) =
        (∑ i : Fin d, w k i * (x (s + k) i - u i) ^ 2) -
          (∑ i : Fin d, w k i * (x (s + k + 1) i - u i) ^ 2) := by
      intro k
      simp only [psdQuadNormSq_diagAdaGradGram, hw_eq, WithLp.ofLp_sub, Pi.sub_apply]
    simp_rw [hrew]
    exact telescoping_diag_quad_bound hK_bdd hu hx_mem w hw_nonneg hw_mono s T
  have hdual_sum :
      ∑ k ∈ Finset.range (T + 1), psdDualNormSq (diagAdaGradGram δ g s (s + k)) (g (s + k)) ≤
        2 * ∑ i : Fin d, w T i := by
    have hrew : ∀ k,
        psdDualNormSq (diagAdaGradGram δ g s (s + k)) (g (s + k)) =
          ∑ i : Fin d, (g (s + k) i) ^ 2 / w k i := by
      intro k
      simp only [psdDualNormSq_diagAdaGradGram hδ, hw_eq]
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact sum_div_sqrt_add_partialSum_le (sq_pos_of_pos hδ) (fun j ↦ sq_nonneg (g (s + j) i)) T
  have hst_eq : s + T = t := Nat.add_sub_of_le hst
  have htarget :
      ∑ i : Fin d, Real.sqrt (δ ^ 2 + ∑ τ ∈ Finset.Icc s t, (g τ i) ^ 2) =
        ∑ i : Fin d, w T i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hst_eq, hw_eq]
  calc ∑ τ ∈ Finset.Icc s t, (ℓ τ (x τ) - ℓ τ u)
      ≤ ∑ τ ∈ Finset.Icc s t, inner ℝ (g τ) (x τ - u) :=
        Finset.sum_le_sum fun τ _ ↦ hsub τ
    _ = ∑ k ∈ Finset.range (T + 1), inner ℝ (g (s + k)) (x (s + k) - u) :=
        sum_Icc_eq_sum_range_add (fun τ ↦ inner ℝ (g τ) (x τ - u)) hst
    _ ≤ ∑ k ∈ Finset.range (T + 1),
          ((1 / (2 * Dinf)) *
              (psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k) - u) -
                psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k + 1) - u)) +
            (Dinf / 2) * psdDualNormSq (diagAdaGradGram δ g s (s + k)) (g (s + k))) :=
        Finset.sum_le_sum fun k _ ↦ hone_step k
    _ = (1 / (2 * Dinf)) *
          ∑ k ∈ Finset.range (T + 1),
            (psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k) - u) -
              psdQuadNormSq (diagAdaGradGram δ g s (s + k)) (x (s + k + 1) - u)) +
        (Dinf / 2) *
          ∑ k ∈ Finset.range (T + 1),
            psdDualNormSq (diagAdaGradGram δ g s (s + k)) (g (s + k)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 / (2 * Dinf)) * (4 * Dinf ^ 2 * ∑ i : Fin d, w T i) +
          (Dinf / 2) * (2 * ∑ i : Fin d, w T i) :=
        add_le_add (mul_le_mul_of_nonneg_left hprimal_sum (by positivity))
          (mul_le_mul_of_nonneg_left hdual_sum (by positivity))
    _ = 3 * Dinf * ∑ i : Fin d, w T i := by
        field_simp [hDinf.ne']
        ring
    _ = 3 * Dinf * ∑ i : Fin d, Real.sqrt (δ ^ 2 + ∑ τ ∈ Finset.Icc s t, (g τ i) ^ 2) := by
        rw [htarget]

/-! ### Full-Matrix AdaGrad Rollout and Regret Bound -/

/-- Full-matrix AdaGrad Gram matrix `G_τ = δ² I + ∑_{r=s}^τ g_r g_rᵀ` at round `τ ≥ s`. -/
@[expose] noncomputable def fullAdaGradGram {d : ℕ} (δ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (δ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    ∑ r ∈ Finset.Icc s τ, Matrix.vecMulVec (g r).ofLp (g r).ofLp

@[simp]
theorem fullAdaGradGram_def {d : ℕ} (δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) :
    fullAdaGradGram δ g s τ =
      (δ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ r ∈ Finset.Icc s τ, Matrix.vecMulVec (g r).ofLp (g r).ofLp := rfl

private lemma posSemidef_sum_vecMulVec {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d))
    (S : Finset ℕ) :
    (∑ r ∈ S, Matrix.vecMulVec (g r).ofLp (g r).ofLp).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (posSemidef_vecMulVec_self_real (g a).ofLp).add ih

/-- Positive definiteness of `fullAdaGradGram δ g s τ` whenever `0 < δ`. -/
theorem fullAdaGradGram_posDef {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) :
    (fullAdaGradGram δ g s τ).PosDef :=
  (Matrix.PosDef.one.smul (sq_pos_of_pos hδ)).add_posSemidef
    (posSemidef_sum_vecMulVec g (Finset.Icc s τ))

/-- Full-matrix AdaGrad iterate sequence initialized at `x₀` at round `s` and updated via
weighted quadratic projections with metric `S_τ = (fullAdaGradGram δ g s τ)^{1/2}`. -/
noncomputable def fullAdaGradSeq {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (s : ℕ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | τ + 1 =>
    if τ < s then x₀
    else
      let x := fullAdaGradSeq K x₀ η δ g s τ
      let S := Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s τ)
      psdProj K S (x - WithLp.toLp 2 (η • (S⁻¹ *ᵥ (g τ).ofLp)))

@[simp]
theorem fullAdaGradSeq_zero {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    fullAdaGradSeq K x₀ η δ g s 0 = x₀ := by
  simp [fullAdaGradSeq]

/-- For every `τ ≤ s`, `fullAdaGradSeq K x₀ η δ g s τ = x₀`. -/
theorem fullAdaGradSeq_of_le {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    {s τ : ℕ} (hτ : τ ≤ s) :
    fullAdaGradSeq K x₀ η δ g s τ = x₀ := by
  cases τ with
  | zero => exact fullAdaGradSeq_zero K x₀ η δ g s
  | succ k =>
    simp [fullAdaGradSeq, Nat.succ_le_iff.mp hτ]

/-- One-step recurrence of `fullAdaGradSeq` for `s ≤ τ`. -/
theorem fullAdaGradSeq_succ_of_ge {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    {s τ : ℕ} (hτ : s ≤ τ) :
    fullAdaGradSeq K x₀ η δ g s (τ + 1) =
      psdProj K (Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s τ))
        (fullAdaGradSeq K x₀ η δ g s τ -
          WithLp.toLp 2
            (η • ((Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s τ))⁻¹ *ᵥ
              (g τ).ofLp))) := by
  simp [fullAdaGradSeq, not_lt.mpr hτ]

/-- Feasibility of all iterates of `fullAdaGradSeq` when `x₀ ∈ K` and `0 < δ`. -/
theorem fullAdaGradSeq_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (η : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s τ : ℕ) :
    fullAdaGradSeq K x₀ η δ g s τ ∈ K := by
  induction τ with
  | zero => simpa using hx₀
  | succ k ih =>
    by_cases hk : k < s
    · simp [fullAdaGradSeq, hk, hx₀]
    · rw [fullAdaGradSeq_succ_of_ge K x₀ η δ g (not_lt.mp hk)]
      exact psdProj_mem hK_ne hK_closed
        (Matrix.posSemidefRpow_posDef (fullAdaGradGram_posDef hδ g s k) (1 / 2)) _

private lemma fullAdaGradGram_succ {d : ℕ} (δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (s k : ℕ) :
    fullAdaGradGram δ g s (s + (k + 1)) =
      fullAdaGradGram δ g s (s + k) +
        Matrix.vecMulVec (g (s + (k + 1))).ofLp (g (s + (k + 1))).ofLp := by
  have hIcc : Finset.Icc s (s + (k + 1)) = insert (s + (k + 1)) (Finset.Icc s (s + k)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : s + (k + 1) ∉ Finset.Icc s (s + k) := by
    simp only [Finset.mem_Icc]
    omega
  simp only [fullAdaGradGram_def, hIcc, Finset.sum_insert hnot]
  abel

private lemma fullAdaGradGram_zero {d : ℕ} (δ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    fullAdaGradGram δ g s s =
      (δ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        Matrix.vecMulVec (g s).ofLp (g s).ofLp := by
  simp [fullAdaGradGram_def]

private lemma posSemidef_rpow_half_sub_of_add_vecMulVec {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (v : Fin d → ℝ) :
    (Matrix.posSemidefRpow (1 / 2 : ℝ) (A + Matrix.vecMulVec v v) -
      Matrix.posSemidefRpow (1 / 2 : ℝ) A).PosSemidef := by
  set B : Matrix (Fin d) (Fin d) ℝ := A + Matrix.vecMulVec v v
  have hB : B.PosDef := hA.add_posSemidef (posSemidef_vecMulVec_self_real v)
  set SA : Matrix (Fin d) (Fin d) ℝ := Matrix.posSemidefRpow (1 / 2 : ℝ) A
  set SB : Matrix (Fin d) (Fin d) ℝ := Matrix.posSemidefRpow (1 / 2 : ℝ) B
  have hSA_pd : SA.PosDef := Matrix.posSemidefRpow_posDef hA (1 / 2)
  have hSB_pd : SB.PosDef := Matrix.posSemidefRpow_posDef hB (1 / 2)
  have hSA_sq : SA * SA = A := posSemidefRpow_half_mul_self hA
  have hSB_sq : SB * SB = B := posSemidefRpow_half_mul_self hB
  set D : Matrix (Fin d) (Fin d) ℝ := SB - SA
  have hD_herm : D.IsHermitian := hSB_pd.isHermitian.sub hSA_pd.isHermitian
  have hBA_eq : B - A = SB * D + D * SA := by
    dsimp only [D]
    rw [Matrix.mul_sub, Matrix.sub_mul, hSB_sq, hSA_sq]
    abel
  have heig_nonneg : ∀ i : Fin d, 0 ≤ hD_herm.eigenvalues i := by
    intro i
    set u : Fin d → ℝ := (hD_herm.eigenvectorBasis i).ofLp
    set lam : ℝ := hD_herm.eigenvalues i
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have h1 := hD_herm.eigenvectorBasis.orthonormal.1 i
      rw [WithLp.ofLp_injective _ hu0] at h1
      simp at h1
    have hDu : D *ᵥ u = lam • u := hD_herm.mulVec_eigenvectorBasis i
    have hpsd_nonneg : 0 ≤ dotProduct u ((B - A) *ᵥ u) := by
      rw [show B - A = Matrix.vecMulVec v v from add_sub_cancel_left A _]
      exact (posSemidef_vecMulVec_self_real v).dotProduct_mulVec_nonneg u
    have hterm1 : dotProduct u (SB *ᵥ (D *ᵥ u)) = lam * dotProduct u (SB *ᵥ u) := by
      rw [hDu, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hterm2 : dotProduct u (D *ᵥ (SA *ᵥ u)) = lam * dotProduct u (SA *ᵥ u) := by
      rw [dotProduct_symm_mulVec_comm hD_herm.isSymm u (SA *ᵥ u), hDu, dotProduct_smul,
        smul_eq_mul, dotProduct_comm]
    have hquad_eq :
        dotProduct u ((B - A) *ᵥ u) =
          lam * (dotProduct u (SB *ᵥ u) + dotProduct u (SA *ᵥ u)) := by
      rw [hBA_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_add, hterm1, hterm2]
      ring
    have hpos1 : 0 < dotProduct u (SB *ᵥ u) := by simpa using hSB_pd.dotProduct_mulVec_pos hu_ne
    have hpos2 : 0 < dotProduct u (SA *ᵥ u) := by simpa using hSA_pd.dotProduct_mulVec_pos hu_ne
    nlinarith
  exact hD_herm.posSemidef_iff_eigenvalues_nonneg.mpr heig_nonneg

private lemma telescoping_full_quad_bound {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ D)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hx : ∀ τ, x τ ∈ K)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hS_psd : ∀ k, (S k).PosSemidef)
    (hS_mono : ∀ k, (S (k + 1) - S k).PosSemidef) (s T : ℕ) :
    ∑ k ∈ Finset.range (T + 1),
      (psdQuadNormSq (S k) (x (s + k) - u) - psdQuadNormSq (S k) (x (s + k + 1) - u)) ≤
      4 * D ^ 2 * (S T).trace := by
  have hnorm_sq : ∀ τ, ‖x τ - u‖ ^ 2 ≤ 4 * D ^ 2 := by
    intro τ
    have hnorm : ‖x τ - u‖ ≤ 2 * D := by
      calc ‖x τ - u‖ ≤ ‖x τ‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ D + D := add_le_add (hK_bdd (x τ) (hx τ)) (hK_bdd u hu)
        _ = 2 * D := by ring
    have hsq : ‖x τ - u‖ ^ 2 ≤ (2 * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  have hinv : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1),
          (psdQuadNormSq (S k) (x (s + k) - u) - psdQuadNormSq (S k) (x (s + k + 1) - u))) +
        psdQuadNormSq (S m) (x (s + m + 1) - u) ≤
      4 * D ^ 2 * (S m).trace := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero, sub_add_cancel]
      calc psdQuadNormSq (S 0) (x s - u) ≤ (S 0).trace * ‖x s - u‖ ^ 2 :=
            psdQuadNormSq_le_trace_mul_norm_sq (hS_psd 0) (x s - u)
        _ ≤ (S 0).trace * (4 * D ^ 2) :=
            mul_le_mul_of_nonneg_left (hnorm_sq s) (hS_psd 0).trace_nonneg
        _ = 4 * D ^ 2 * (S 0).trace := mul_comm _ _
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hs_eq : s + (m + 1) = s + m + 1 := by omega
      have hdiff_eq :
          psdQuadNormSq (S (m + 1)) (x (s + m + 1) - u) -
            psdQuadNormSq (S m) (x (s + m + 1) - u) =
          psdQuadNormSq (S (m + 1) - S m) (x (s + m + 1) - u) := by
        simp [psdQuadNormSq_def, Matrix.sub_mulVec, dotProduct_sub]
      have h1 : psdQuadNormSq (S (m + 1) - S m) (x (s + m + 1) - u) ≤
          4 * D ^ 2 * ((S (m + 1)).trace - (S m).trace) := by
        rw [← Matrix.trace_sub]
        exact ((psdQuadNormSq_le_trace_mul_norm_sq (hS_mono m) _).trans
          (mul_le_mul_of_nonneg_left (hnorm_sq (s + m + 1))
            (hS_mono m).trace_nonneg)).trans_eq (mul_comm _ _)
      rw [hs_eq]
      linarith
  have htail : 0 ≤ psdQuadNormSq (S T) (x (s + T + 1) - u) :=
    psdQuadNormSq_nonneg (hS_psd T) _
  have hT := hinv T
  linarith

private lemma telescoping_full_dual_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s T : ℕ) :
    ∑ k ∈ Finset.range (T + 1),
      psdDualNormSq (Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s (s + k)))
        (g (s + k)) ≤
      2 * (Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s (s + T))).trace := by
  have hterm : ∀ k,
      psdDualNormSq (Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s (s + k)))
        (g (s + k)) =
      dotProduct (g (s + k)).ofLp
        (Matrix.posSemidefRpow (-1 / 2 : ℝ) (fullAdaGradGram δ g s (s + k)) *ᵥ
          (g (s + k)).ofLp) := by
    intro k
    rw [psdDualNormSq_def, posSemidefRpow_half_inv (fullAdaGradGram_posDef hδ g s (s + k))]
  simp_rw [hterm]
  have hmain :
      ∑ k ∈ Finset.range (T + 1),
        dotProduct (g (s + k)).ofLp
          (Matrix.posSemidefRpow (-1 / 2 : ℝ) (fullAdaGradGram δ g s (s + k)) *ᵥ
            (g (s + k)).ofLp) ≤
      2 * ((Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s (s + T))).trace -
        (Matrix.posSemidefRpow (1 / 2 : ℝ) ((δ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).trace) := by
    induction T with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
      have h0 : (δ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
        Matrix.PosDef.one.smul (sq_pos_of_pos hδ)
      have hstep := matrix_adaGrad_potential_step h0 (g s).ofLp
      rwa [← fullAdaGradGram_zero δ g s] at hstep
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : (fullAdaGradGram δ g s (s + m)).PosDef := fullAdaGradGram_posDef hδ g s (s + m)
      have hstep := matrix_adaGrad_potential_step hm (g (s + (m + 1))).ofLp
      rw [← fullAdaGradGram_succ δ g s m] at hstep
      linarith
  have hinit_nonneg :
      0 ≤ (Matrix.posSemidefRpow (1 / 2 : ℝ) ((δ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).trace :=
    (Matrix.posSemidefRpow_posSemidef
      (Matrix.PosDef.one.smul (sq_pos_of_pos hδ)).posSemidef (1 / 2)).trace_nonneg
  linarith

private lemma trace_inv_mul_fullAdaGradGram {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (s t : ℕ) :
    (H⁻¹ * fullAdaGradGram δ g s t).trace =
      δ ^ 2 * H⁻¹.trace + ∑ τ ∈ Finset.Icc s t, psdDualNormSq H (g τ) := by
  simp only [fullAdaGradGram_def, Matrix.mul_add, Matrix.mul_smul, mul_one, Matrix.mul_sum,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum, trace_mul_vecMulVec,
    psdDualNormSq_def]

/-- Full-matrix AdaGrad regret bound: on a nonempty closed convex set `K ⊆ EuclideanSpace ℝ (Fin d)`
contained in the Euclidean ball of radius `D > 0` around the origin, with step scale `η = D` and
damping `δ > 0`, for any `H ∈ traceBoundedPDSet d` and `s ≤ t`,
`∑_{τ=s}^t (ℓ_τ(x_τ) - ℓ_τ(u)) ≤ 3 D √d √(δ² tr(H⁻¹) + ∑_{τ=s}^t g_τᵀ H⁻¹ g_τ)`. -/
theorem fullAdaGrad_regret_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {x₀ u : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (hu : u ∈ K)
    {D δ η : ℝ} (hD : 0 < D) (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ D)
    (hδ : 0 < δ) (hη : η = D) {s t : ℕ} (hst : s ≤ t)
    {ℓ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g : ℕ → EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ τ, ℓ τ (fullAdaGradSeq K x₀ η δ g s τ) - ℓ τ u ≤
      inner ℝ (g τ) (fullAdaGradSeq K x₀ η δ g s τ - u))
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H ∈ traceBoundedPDSet d) :
    ∑ τ ∈ Finset.Icc s t, (ℓ τ (fullAdaGradSeq K x₀ η δ g s τ) - ℓ τ u) ≤
      3 * D * Real.sqrt d *
        Real.sqrt (δ ^ 2 * H⁻¹.trace + ∑ τ ∈ Finset.Icc s t, psdDualNormSq H (g τ)) := by
  rw [hη] at hsub ⊢
  set x := fullAdaGradSeq K x₀ D δ g s
  set T := t - s
  set S : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦
    Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s (s + k))
  have hx_mem : ∀ τ, x τ ∈ K := fullAdaGradSeq_mem hK_ne hK_closed hx₀ D hδ g s
  have hS_pd : ∀ k, (S k).PosDef := fun k ↦
    Matrix.posSemidefRpow_posDef (fullAdaGradGram_posDef hδ g s (s + k)) (1 / 2)
  have hS_mono : ∀ k, (S (k + 1) - S k).PosSemidef := by
    intro k
    simp only [S, fullAdaGradGram_succ]
    exact posSemidef_rpow_half_sub_of_add_vecMulVec (fullAdaGradGram_posDef hδ g s (s + k)) _
  have hone_step : ∀ k : ℕ,
      inner ℝ (g (s + k)) (x (s + k) - u) ≤
        (1 / (2 * D)) *
            (psdQuadNormSq (S k) (x (s + k) - u) - psdQuadNormSq (S k) (x (s + k + 1) - u)) +
          (D / 2) * psdDualNormSq (S k) (g (s + k)) := by
    intro k
    have hge : s ≤ s + k := Nat.le_add_right s k
    have hsucc : x (s + k + 1) =
        psdProj K (S k) (x (s + k) - WithLp.toLp 2 (D • ((S k)⁻¹ *ᵥ (g (s + k)).ofLp))) :=
      fullAdaGradSeq_succ_of_ge K x₀ D δ g hge
    rw [hsucc]
    exact psdProj_one_step_inner_le hK_ne hK_closed hK_conv (hS_pd k) hD (x (s + k)) (g (s + k)) hu
  have hprimal_sum :
      ∑ k ∈ Finset.range (T + 1),
        (psdQuadNormSq (S k) (x (s + k) - u) - psdQuadNormSq (S k) (x (s + k + 1) - u)) ≤
        4 * D ^ 2 * (S T).trace :=
    telescoping_full_quad_bound hK_bdd hu hx_mem S (fun k ↦ (hS_pd k).posSemidef) hS_mono s T
  have hdual_sum :
      ∑ k ∈ Finset.range (T + 1), psdDualNormSq (S k) (g (s + k)) ≤ 2 * (S T).trace :=
    telescoping_full_dual_bound hδ g s T
  have hst_eq : s + T = t := Nat.add_sub_of_le hst
  have hST_eq : S T = Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s t) := by
    simp [S, hst_eq]
  have htrace_bound :
      (Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s t)).trace ≤
        Real.sqrt d *
          Real.sqrt (δ ^ 2 * H⁻¹.trace + ∑ τ ∈ Finset.Icc s t, psdDualNormSq H (g τ)) := by
    rw [← trace_inv_mul_fullAdaGradGram H δ g s t]
    exact trace_rpow_half_le_sqrt_dim_mul_trace_inv_mul
      (fullAdaGradGram_posDef hδ g s t) hH.1 hH.2
  calc ∑ τ ∈ Finset.Icc s t, (ℓ τ (x τ) - ℓ τ u)
      ≤ ∑ τ ∈ Finset.Icc s t, inner ℝ (g τ) (x τ - u) :=
        Finset.sum_le_sum fun τ _ ↦ hsub τ
    _ = ∑ k ∈ Finset.range (T + 1), inner ℝ (g (s + k)) (x (s + k) - u) :=
        sum_Icc_eq_sum_range_add (fun τ ↦ inner ℝ (g τ) (x τ - u)) hst
    _ ≤ ∑ k ∈ Finset.range (T + 1),
          ((1 / (2 * D)) *
              (psdQuadNormSq (S k) (x (s + k) - u) - psdQuadNormSq (S k) (x (s + k + 1) - u)) +
            (D / 2) * psdDualNormSq (S k) (g (s + k))) :=
        Finset.sum_le_sum fun k _ ↦ hone_step k
    _ = (1 / (2 * D)) *
          ∑ k ∈ Finset.range (T + 1),
            (psdQuadNormSq (S k) (x (s + k) - u) - psdQuadNormSq (S k) (x (s + k + 1) - u)) +
        (D / 2) * ∑ k ∈ Finset.range (T + 1), psdDualNormSq (S k) (g (s + k)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 / (2 * D)) * (4 * D ^ 2 * (S T).trace) + (D / 2) * (2 * (S T).trace) :=
        add_le_add (mul_le_mul_of_nonneg_left hprimal_sum (by positivity))
          (mul_le_mul_of_nonneg_left hdual_sum (by positivity))
    _ = 3 * D * (Matrix.posSemidefRpow (1 / 2 : ℝ) (fullAdaGradGram δ g s t)).trace := by
        rw [hST_eq]
        field_simp [hD.ne']
        ring
    _ ≤ 3 * D * (Real.sqrt d *
          Real.sqrt (δ ^ 2 * H⁻¹.trace + ∑ τ ∈ Finset.Icc s t, psdDualNormSq H (g τ))) :=
        mul_le_mul_of_nonneg_left htrace_bound (by positivity)
    _ = 3 * D * Real.sqrt d *
          Real.sqrt (δ ^ 2 * H⁻¹.trace + ∑ τ ∈ Finset.Icc s t, psdDualNormSq H (g τ)) := by
        ring

/-! ### Non-Vacuity and Sharpness Witnesses -/

private lemma unitBoxOne_nonempty :
    ({x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1}).Nonempty :=
  ⟨0, fun i ↦ by simp⟩

private lemma unitBoxOne_isClosed :
    IsClosed {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  have heq :
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1} =
        ⋂ i : Fin 1, (fun x : EuclideanSpace ℝ (Fin 1) ↦ x i) ⁻¹' Set.Icc (-1) 1 := by
    ext x
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_Icc.preimage ?_
  exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

private lemma unitBoxOne_convex :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  intro x hx y hy a b ha hb hab i
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hxi := hx i
  have hyi := hy i
  constructor <;> nlinarith

private lemma unitBoxOne_abs_le {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1})
    (i : Fin 1) : |x i| ≤ 1 :=
  abs_le.mpr (hx i)

private lemma unitBoxOne_norm_le {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1}) :
    ‖x‖ ≤ 1 := by
  have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs]
    have habs : |x 0| ≤ 1 := unitBoxOne_abs_le hx 0
    nlinarith [abs_nonneg (x 0)]
  nlinarith [norm_nonneg x]

/-- Nontrivial positive witness for `diagAdaGrad_regret_le` on the `1`-dimensional interval
`[-1, 1]` with linear losses `ℓ_τ(x) = x_0`, unit gradients, and `t = 1`. -/
theorem diagAdaGrad_regret_real_witness :
    let K : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1}
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -1
    let ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
    let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let x := diagAdaGradSeq K x₀ 1 1 g 0
    x 0 = 0 ∧
      x 1 ∈ K ∧
      ∑ τ ∈ Finset.Icc 0 1, (ℓ τ (x τ) - ℓ τ u) ≤
        3 * 1 * ∑ i : Fin 1, Real.sqrt (1 ^ 2 + ∑ τ ∈ Finset.Icc 0 1, (g τ i) ^ 2) := by
  intro K x₀ u ℓ g x
  have hx₀ : x₀ ∈ K := fun _ ↦ by simp [x₀]
  have hu : u ∈ K := fun _ ↦ by simp [u]
  refine ⟨diagAdaGradSeq_zero K x₀ 1 1 g 0,
    diagAdaGradSeq_mem unitBoxOne_nonempty unitBoxOne_isClosed hx₀ 1 zero_lt_one g 0 1, ?_⟩
  refine diagAdaGrad_regret_le unitBoxOne_nonempty unitBoxOne_isClosed unitBoxOne_convex hx₀ hu
    zero_lt_one (fun z hz i ↦ unitBoxOne_abs_le hz i) zero_lt_one rfl (Nat.zero_le 1) (fun τ ↦ ?_)
  simp only [ℓ, g, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
  linarith

/-- Nontrivial positive witness for `fullAdaGrad_regret_le` on the `1`-dimensional unit ball
`[-1, 1]` with `H = I_1 ∈ traceBoundedPDSet 1` and `t = 1`. -/
theorem fullAdaGrad_regret_real_witness :
    let K : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x | ∀ i : Fin 1, x i ∈ Set.Icc (-1 : ℝ) 1}
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -1
    let ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
    let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x := fullAdaGradSeq K x₀ 1 1 g 0
    H ∈ traceBoundedPDSet 1 ∧
      x 0 = 0 ∧
      x 1 ∈ K ∧
      ∑ τ ∈ Finset.Icc 0 1, (ℓ τ (x τ) - ℓ τ u) ≤
        3 * 1 * Real.sqrt 1 *
          Real.sqrt (1 ^ 2 * H⁻¹.trace + ∑ τ ∈ Finset.Icc 0 1, psdDualNormSq H (g τ)) := by
  intro K x₀ u ℓ g H x
  have hx₀ : x₀ ∈ K := fun _ ↦ by simp [x₀]
  have hu : u ∈ K := fun _ ↦ by simp [u]
  refine ⟨one_mem_traceBoundedPDSet 1, fullAdaGradSeq_zero K x₀ 1 1 g 0,
    fullAdaGradSeq_mem unitBoxOne_nonempty unitBoxOne_isClosed hx₀ 1 zero_lt_one g 0 1, ?_⟩
  have hmain := fullAdaGrad_regret_le (ℓ := ℓ) (g := g) unitBoxOne_nonempty unitBoxOne_isClosed
    unitBoxOne_convex hx₀ hu zero_lt_one (fun z hz ↦ unitBoxOne_norm_le hz) zero_lt_one rfl
    (Nat.zero_le 1) (fun τ ↦ ?_) (one_mem_traceBoundedPDSet 1)
  · simpa only [Nat.cast_one] using hmain
  · simp only [ℓ, g, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    linarith

/-- Sharpness witness: dropping the domain boundedness hypothesis on `K` falsifies
`diagAdaGrad_regret_le` even on `K = Set.univ ⊆ EuclideanSpace ℝ (Fin 1)` at `s = t = 0`. -/
theorem exists_not_diagAdaGrad_regret_of_unbounded :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))) (x₀ u : EuclideanSpace ℝ (Fin 1))
      (ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin 1)),
      K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ x₀ ∈ K ∧ u ∈ K ∧
        (∀ τ, ℓ τ (diagAdaGradSeq K x₀ 1 1 g 0 τ) - ℓ τ u ≤
          inner ℝ (g τ) (diagAdaGradSeq K x₀ 1 1 g 0 τ - u)) ∧
        3 * (1 : ℝ) * ∑ i : Fin 1, Real.sqrt ((1 : ℝ) ^ 2 + ∑ τ ∈ Finset.Icc 0 0, (g τ i) ^ 2) <
          ∑ τ ∈ Finset.Icc 0 0, (ℓ τ (diagAdaGradSeq K x₀ 1 1 g 0 τ) - ℓ τ u) := by
  refine ⟨Set.univ, 0, WithLp.toLp 2 fun _ ↦ -10, fun _ x ↦ x 0,
    fun _ ↦ WithLp.toLp 2 fun _ ↦ 1,
    Set.univ_nonempty, isClosed_univ, convex_univ, Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
  · intro τ
    simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    linarith
  · simp only [Finset.Icc_self, Finset.sum_singleton, diagAdaGradSeq_zero, PiLp.zero_apply,
      Finset.univ_unique, Fin.default_eq_zero, one_pow, zero_sub, neg_neg]
    have hsqrt : Real.sqrt (1 + 1) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

end Optimization
