/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Exponential.Log

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Real Powers and Polar Conjugation of Positive-Definite Matrices

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) the real-power
identities, scaling laws, determinant positivity, and $K$-unitarity of polar conjugation factors on
positive-definite matrices over `ℝ` or `ℂ` (`[RCLike 𝕜]`):

- `posDef_rpow`, `posDef_rpow_add`, `posDef_rpow_zero`, `posDef_rpow_one`, `posDef_rpow_neg_one`,
  `one_rpow`, `posDef_rpow_smul`, `posDef_rpow_smul_conj`: multiplicative and scaling laws for real
  powers $P^s = \exp(s \log P)$ of positive-definite matrices.
- `isSelfAdjoint_conj`, `isSelfAdjoint_rpow_conj`, `posDef_det_eq_algebraMap_pos`,
  `sl_mul_posDef_conj_posDef`: self-adjoint conjugation and $\mathrm{SL}_N$-action preservation.
- `polar_factor_spec`, `polar_frame_conj`, `posDef_scale_factor`: unitarity and determinant-$1$
  property of $(g P g^*)^{-1/2} g P^{1/2}$ and transitive scaling factorization
  $P = c (g \cdot I \cdot g^*)$.
- `sl_inv_mem_unitary`, `sl_conj_inv_eq`, `posDef_smul_inv_eq`, `contDiff_conjCLM`: Cartan
  involution identities $P \mapsto P^{-1}$ and smoothness of matrix conjugation.
- `blockPairAlgHom`, `blockPairAlgHom_posDef`, `posDef_blockPair_rpow`, `contDiff_det_l2`,
  `hasFDerivAt_det_one_l2`, `hasFDerivAt_det_posDef`, `detScale`, `hasFDerivAt_detNorm_mat`,
  `contDiffOn_detScale`, `sl_conj_det`: block-diagonal real powers and determinant-normalization
  calculus on positive-definite matrices.
-/

public noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix MatrixGroups Matrix.Norms.L2Operator ComplexOrder
  MatrixOrder

namespace PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar

attribute [local instance] Matrix.l2OpNormedAlgebraReal

section
variable {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Every real power `P ^ s` of a positive-definite matrix `P` is positive definite
(`\label{prop:br-pdp-rpow}`). -/
theorem posDef_rpow {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).PosDef := by
  rw [hP.rpow_eq_exp_smul_cfc_log s]
  have hsa : IsSelfAdjoint (s • cfc Real.log P) := by
    rw [IsSelfAdjoint, star_smul, star_trivial]
    exact congrArg (s • ·) (cfc_predicate Real.log P)
  exact (Matrix.isHermitian_iff_isSelfAdjoint.mpr hsa).posDef_exp

/-- Multiplicativity `P ^ (s + t) = P ^ s * P ^ t` for positive-definite matrices
(`\label{prop:br-pdp-rpow}`). -/
theorem posDef_rpow_add {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) (s t : ℝ) :
    P ^ (s + t) = P ^ s * P ^ t := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) 𝕜) := .restrictScalars ℚ ℝ _
  rw [hP.rpow_eq_exp_smul_cfc_log, hP.rpow_eq_exp_smul_cfc_log, hP.rpow_eq_exp_smul_cfc_log,
    add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

/-- Zeroth real power `P ^ 0 = 1` for positive-definite `P` (`\label{prop:br-pdp-rpow}`). -/
@[simp]
theorem posDef_rpow_zero {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) : P ^ (0 : ℝ) = 1 := by
  rw [hP.rpow_eq_exp_smul_cfc_log, zero_smul, NormedSpace.exp_zero]

/-- First real power `P ^ 1 = P` for positive-definite `P` (`\label{prop:br-pdp-rpow}`). -/
@[simp]
theorem posDef_rpow_one {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) : P ^ (1 : ℝ) = P := by
  rw [hP.rpow_eq_exp_smul_cfc_log, one_smul, hP.exp_cfc_log]

/-- Reciprocal real power `P ^ (-1) = P⁻¹` for positive-definite `P`
(`\label{prop:br-pdp-rpow}`). -/
@[simp]
theorem posDef_rpow_neg_one {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    P ^ (-1 : ℝ) = P⁻¹ := by
  rw [hP.rpow_eq_exp_smul_cfc_log, neg_one_smul, ← hP.cfc_log_inv, hP.inv.exp_cfc_log]

/-- Real powers of the identity matrix equal `1` (`\label{prop:br-pdp-rpow}`). -/
theorem one_rpow (s : ℝ) : ((1 : Matrix (Fin N) (Fin N) 𝕜) ^ s) = 1 := by
  have h0 := (Matrix.isHermitian_zero (n := Fin N) (α := 𝕜)).cfc_log_exp
  rw [NormedSpace.exp_zero] at h0
  rw [(Matrix.PosDef.one (n := Fin N) (R := 𝕜)).rpow_eq_exp_smul_cfc_log, h0, smul_zero,
    NormedSpace.exp_zero]

private theorem exp_smul_one (r : ℝ) :
    NormedSpace.exp (r • (1 : Matrix (Fin N) (Fin N) 𝕜)) = Real.exp r • 1 := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) 𝕜) := .restrictScalars ℚ ℝ _
  have h : r • (1 : Matrix (Fin N) (Fin N) 𝕜) =
      Algebra.ofId ℝ (Matrix (Fin N) (Fin N) 𝕜) r := (Algebra.algebraMap_eq_smul_one r).symm
  rw [h, ← NormedSpace.map_exp (Algebra.ofId ℝ (Matrix (Fin N) (Fin N) 𝕜))
      (continuous_algebraMap ℝ (Matrix (Fin N) (Fin N) 𝕜)),
    Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]

/-- Scaling law `(c • P) ^ s = (c ^ s) • (P ^ s)` for `0 < c` (`\label{prop:br-pdp-rpow}`). -/
theorem posDef_rpow_smul {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) {c : ℝ}
    (hc : 0 < c) (s : ℝ) : (c • P) ^ s = (c ^ s) • (P ^ s) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) 𝕜) := .restrictScalars ℚ ℝ _
  have hexp : NormedSpace.exp (Real.log c • (1 : Matrix (Fin N) (Fin N) 𝕜) + cfc Real.log P) =
      c • P := by
    rw [NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _), exp_smul_one,
      Real.exp_log hc, hP.exp_cfc_log, smul_mul_assoc, one_mul]
  have hsa : (Real.log c • (1 : Matrix (Fin N) (Fin N) 𝕜) + cfc Real.log P).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr
      ((show IsSelfAdjoint (Real.log c • (1 : Matrix (Fin N) (Fin N) 𝕜)) by
        rw [IsSelfAdjoint, star_smul, star_trivial, star_one]).add (cfc_predicate Real.log P))
  rw [(hP.smul hc).rpow_eq_exp_smul_cfc_log, ← hexp, hsa.cfc_log_exp, smul_add, smul_smul,
    NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _),
    exp_smul_one, ← hP.rpow_eq_exp_smul_cfc_log, smul_mul_assoc, one_mul,
    Real.rpow_def_of_pos hc, mul_comm]

/-- Scale invariance of the Cartan frame conjugation `(cP)^{-1/2} (cV) (cP)^{-1/2}`
(`\label{prop:br-pdp-rpow}`). -/
theorem posDef_rpow_smul_conj {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) {c : ℝ}
    (hc : 0 < c) (V : Matrix (Fin N) (Fin N) 𝕜) :
    (c • P) ^ (-(1 / 2 : ℝ)) * (c • V) * (c • P) ^ (-(1 / 2 : ℝ)) =
      P ^ (-(1 / 2 : ℝ)) * V * P ^ (-(1 / 2 : ℝ)) := by
  calc (c • P) ^ (-(1 / 2 : ℝ)) * (c • V) * (c • P) ^ (-(1 / 2 : ℝ))
      = (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) * c) •
          (P ^ (-(1 / 2 : ℝ)) * V * P ^ (-(1 / 2 : ℝ))) := by
        rw [posDef_rpow_smul hP hc]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
    _ = P ^ (-(1 / 2 : ℝ)) * V * P ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hc, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
          Real.rpow_neg_one, inv_mul_cancel₀ hc.ne', one_smul]

/-- Congruence `A * V * Aᴴ` preserves self-adjointness (`\label{prop:br-pdp-polar}`). -/
theorem isSelfAdjoint_conj (A : Matrix (Fin N) (Fin N) 𝕜)
    {V : Matrix (Fin N) (Fin N) 𝕜} (hV : IsSelfAdjoint V) : IsSelfAdjoint (A * V * Aᴴ) := by
  have hVH : Vᴴ = V := hV
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hVH, Matrix.mul_assoc]

/-- Conjugation by `P ^ (-1/2)` preserves self-adjointness (`\label{prop:br-pdp-polar}`). -/
theorem isSelfAdjoint_rpow_conj {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef)
    {V : Matrix (Fin N) (Fin N) 𝕜} (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (P ^ (-(1 / 2 : ℝ)) * V * P ^ (-(1 / 2 : ℝ))) := by
  have hA : (P ^ (-(1 / 2 : ℝ)))ᴴ = P ^ (-(1 / 2 : ℝ)) := (posDef_rpow hP (-(1 / 2))).1
  have h := isSelfAdjoint_conj (P ^ (-(1 / 2 : ℝ))) hV; rwa [hA] at h

/-- The determinant of a positive-definite matrix is the image of a strictly positive real
(`\label{prop:br-pdp-polar}`). -/
theorem posDef_det_eq_algebraMap_pos {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    ∃ r : ℝ, 0 < r ∧ P.det = algebraMap ℝ 𝕜 r :=
  ⟨∏ i : Fin N, hP.isHermitian.eigenvalues i, Finset.prod_pos fun i _ ↦ hP.eigenvalues_pos i,
    by rw [hP.isHermitian.det_eq_prod_eigenvalues, map_prod]⟩

/-- Congruence by `g ∈ SL_N(𝕜)` preserves positive definiteness
(`\label{prop:br-pdp-polar}`). -/
theorem sl_mul_posDef_conj_posDef (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) : (g.1 * P * g.1ᴴ).PosDef :=
  hP.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det g.1).2 (by rw [g.2]; exact isUnit_one)))

/-- **Polar Unitarity**: for `g ∈ SL_N(𝕜)` and `P.PosDef`, the polar factor
`k = (g P gᴴ)^{-1/2} g P^{1/2}` is unitary with `det k = 1` (`\label{thm:br-pdp-polar}`). -/
theorem polar_factor_spec (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    let Q := g.1 * P * g.1ᴴ
    let k := Q ^ (-(1 / 2 : ℝ)) * g.1 * P ^ (1 / 2 : ℝ)
    k ∈ Matrix.unitaryGroup (Fin N) 𝕜 ∧ k.det = 1 := by
  intro Q k; set G : Matrix (Fin N) (Fin N) 𝕜 := g.1
  have hQ : Q.PosDef := sl_mul_posDef_conj_posDef g hP
  have hPsa : (P ^ (1 / 2 : ℝ))ᴴ = P ^ (1 / 2 : ℝ) := (posDef_rpow hP (1 / 2)).1
  have hQsa : (Q ^ (-(1 / 2 : ℝ)))ᴴ = Q ^ (-(1 / 2 : ℝ)) := (posDef_rpow hQ (-(1 / 2))).1
  have hPsq : P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) = P := by
    rw [← posDef_rpow_add hP, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hP]
  have hQsq : Q ^ (-(1 / 2 : ℝ)) * Q ^ (-(1 / 2 : ℝ)) = Q⁻¹ := by
    rw [← posDef_rpow_add hQ, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
      posDef_rpow_neg_one hQ]
  have hunit : k ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff]; change k * kᴴ = 1
    have hk_eq : k = Q ^ (-(1 / 2 : ℝ)) * G * P ^ (1 / 2 : ℝ) := rfl
    have hQ_eq : Q = G * P * Gᴴ := rfl
    calc k * kᴴ
        = (Q ^ (-(1 / 2 : ℝ)) * G * P ^ (1 / 2 : ℝ)) *
            ((P ^ (1 / 2 : ℝ))ᴴ * (Gᴴ * (Q ^ (-(1 / 2 : ℝ)))ᴴ)) := by
            rw [hk_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      _ = Q ^ (-(1 / 2 : ℝ)) * (G * (P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ)) * Gᴴ) *
            Q ^ (-(1 / 2 : ℝ)) := by rw [hPsa, hQsa]; simp only [Matrix.mul_assoc]
      _ = Q ^ (-(1 / 2 : ℝ)) * Q ^ (1 : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by
            rw [hPsq, ← hQ_eq, posDef_rpow_one hQ]
      _ = 1 := by
            rw [← posDef_rpow_add hQ, ← posDef_rpow_add hQ,
              show -(1 / 2 : ℝ) + 1 + -(1 / 2) = 0 by norm_num, posDef_rpow_zero hQ]
  refine ⟨hunit, ?_⟩
  obtain ⟨r₁, hr₁, hdetQ⟩ := posDef_det_eq_algebraMap_pos (posDef_rpow hQ (-(1 / 2)))
  obtain ⟨r₂, hr₂, hdetP⟩ := posDef_det_eq_algebraMap_pos (posDef_rpow hP (1 / 2))
  have hkdet : k.det = algebraMap ℝ 𝕜 (r₁ * r₂) := by
    simp only [k, Matrix.det_mul, g.2, mul_one, hdetQ, hdetP, map_mul]
  have hQdet : Q.det = P.det := by
    simp only [Q, Matrix.det_mul, Matrix.det_conjTranspose, g.2, one_mul, star_one, mul_one]
  have hPne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P |>.1 hP.isUnit).ne_zero
  have hkdet_sq : k.det * k.det = 1 := by
    calc k.det * k.det
        = (Q ^ (-(1 / 2 : ℝ)) * Q ^ (-(1 / 2 : ℝ))).det *
            (P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ)).det := by
            simp only [k, Matrix.det_mul, g.2, mul_one]; ring
      _ = Q.det⁻¹ * P.det := by rw [hQsq, hPsq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      _ = 1 := by rw [hQdet, inv_mul_cancel₀ hPne]
  have hr_sq : (r₁ * r₂) * (r₁ * r₂) = 1 :=
    (algebraMap ℝ 𝕜).injective (by rw [map_mul, map_one, ← hkdet, hkdet_sq])
  have hr_eq : r₁ * r₂ = 1 := by nlinarith [mul_pos hr₁ hr₂]
  rw [hkdet, hr_eq, map_one]

/-- Polar equivariance of the Cartan frame conjugation (`\label{thm:br-pdp-polar}`). -/
theorem polar_frame_conj (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) (V : Matrix (Fin N) (Fin N) 𝕜) :
    let Q := g.1 * P * g.1ᴴ
    let k := Q ^ (-(1 / 2 : ℝ)) * g.1 * P ^ (1 / 2 : ℝ)
    Q ^ (-(1 / 2 : ℝ)) * (g.1 * V * g.1ᴴ) * Q ^ (-(1 / 2 : ℝ)) =
      k * (P ^ (-(1 / 2 : ℝ)) * V * P ^ (-(1 / 2 : ℝ))) * kᴴ := by
  intro Q k; set G : Matrix (Fin N) (Fin N) 𝕜 := g.1
  have hQ : Q.PosDef := sl_mul_posDef_conj_posDef g hP
  have hPsa : (P ^ (1 / 2 : ℝ))ᴴ = P ^ (1 / 2 : ℝ) := (posDef_rpow hP (1 / 2)).1
  have hQsa : (Q ^ (-(1 / 2 : ℝ)))ᴴ = Q ^ (-(1 / 2 : ℝ)) := (posDef_rpow hQ (-(1 / 2))).1
  have hP1 : P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← posDef_rpow_add hP, show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num, posDef_rpow_zero hP]
  have hP2 : P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) = 1 := by
    rw [← posDef_rpow_add hP, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, posDef_rpow_zero hP]
  have hk_eq : k = Q ^ (-(1 / 2 : ℝ)) * G * P ^ (1 / 2 : ℝ) := rfl
  symm
  calc k * (P ^ (-(1 / 2 : ℝ)) * V * P ^ (-(1 / 2 : ℝ))) * kᴴ
      = Q ^ (-(1 / 2 : ℝ)) * G * (P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ))) * V *
          (P ^ (-(1 / 2 : ℝ)) * (P ^ (1 / 2 : ℝ))ᴴ) * Gᴴ * (Q ^ (-(1 / 2 : ℝ)))ᴴ := by
          rw [hk_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = Q ^ (-(1 / 2 : ℝ)) * (G * V * Gᴴ) * Q ^ (-(1 / 2 : ℝ)) := by
          rw [hPsa, hQsa, hP1, hP2, mul_one, mul_one]; simp only [Matrix.mul_assoc]

/-- Transitive scaling factorization `P = c • (g * 1 * gᴴ)` for `1 ≤ N`
(`\label{thm:br-pdp-polar}`). -/
theorem posDef_scale_factor (hN : 1 ≤ N)
    {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    ∃ (c : ℝ) (_ : 0 < c) (g : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      c • (g.1 * 1 * g.1ᴴ) = P := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, hr, hdet⟩ := posDef_det_eq_algebraMap_pos hP
  let c : ℝ := r ^ ((N : ℝ)⁻¹); have hc : 0 < c := Real.rpow_pos_of_pos hr _
  have hpos : (c⁻¹ • P).PosDef := hP.smul (inv_pos.mpr hc)
  have hdet_eq : (c⁻¹ • P).det = 1 := by
    have hsm : c⁻¹ • P = algebraMap ℝ 𝕜 c⁻¹ • P := by
      ext i j; simp [Algebra.smul_def]
    rw [hsm, Matrix.det_smul, Fintype.card_fin, hdet, ← map_pow, ← map_mul]
    have h1 : (c⁻¹) ^ N * r = 1 := by
      simp only [inv_pow, c, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
        inv_mul_cancel₀ hNne, Real.rpow_one, inv_mul_cancel₀ hr.ne']
    rw [h1, map_one]
  let g : Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
    ⟨(c⁻¹ • P) ^ (1 / 2 : ℝ), by
      obtain ⟨d, hd, hdeq⟩ := posDef_det_eq_algebraMap_pos (posDef_rpow hpos (1 / 2))
      have hsq : d * d = 1 := (algebraMap ℝ 𝕜).injective (by
        rw [map_mul, map_one, ← hdeq, ← Matrix.det_mul, ← posDef_rpow_add hpos,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hpos, hdet_eq])
      have hd1 : d = 1 := by nlinarith
      rw [hdeq, hd1, map_one]⟩
  refine ⟨c, hc, g, ?_⟩
  rw [mul_one, (posDef_rpow hpos (1 / 2)).1]
  change c • ((c⁻¹ • P) ^ (1 / 2 : ℝ) * (c⁻¹ • P) ^ (1 / 2 : ℝ)) = P
  rw [← posDef_rpow_add hpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hpos,
    smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- Unitary `SL_N` elements have unitary inverses (`\label{prop:br-pdp-inv}`). -/
theorem sl_inv_mem_unitary {g : Matrix.SpecialLinearGroup (Fin N) 𝕜}
    (hg : g.1 ∈ Matrix.unitaryGroup (Fin N) 𝕜) :
    (g⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
  have hmul : g.1 * star g.1 = 1 := Matrix.mem_unitaryGroup_iff.1 hg
  have hinv : (g⁻¹).1 = star g.1 := by
    calc (g⁻¹).1 = (g⁻¹).1 * (g.1 * star g.1) := by rw [hmul, mul_one]
      _ = ((g⁻¹ * g).1) * star g.1 := (Matrix.mul_assoc _ _ _).symm
      _ = star g.1 := by
          rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
  rw [hinv]; exact Unitary.star_mem hg

/-- Inversion equivariance `(g P gᴴ)⁻¹ = (g⁻¹)ᴴ P⁻¹ (g⁻¹)ᴴᴴ`
(`\label{prop:br-pdp-inv}`). -/
theorem sl_conj_inv_eq (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    (g.1 * P * g.1ᴴ)⁻¹ = (g⁻¹).1ᴴ * P⁻¹ * (g⁻¹).1ᴴᴴ := by
  rw [Matrix.conjTranspose_conjTranspose]
  have hgg1 : g.1 * (g⁻¹).1 = 1 := by change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
  have hgg2 : (g⁻¹).1 * g.1 = 1 := by change (g⁻¹ * g).1 = 1; rw [inv_mul_cancel]; rfl
  have hggH : g.1ᴴ * (g⁻¹).1ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hgg2, Matrix.conjTranspose_one]
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P
    ((Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit)
  exact Matrix.inv_eq_right_inv <| by
    calc (g.1 * P * g.1ᴴ) * ((g⁻¹).1ᴴ * P⁻¹ * (g⁻¹).1)
        = g.1 * P * (g.1ᴴ * (g⁻¹).1ᴴ) * P⁻¹ * (g⁻¹).1 := by
            simp only [Matrix.mul_assoc]
      _ = g.1 * (P * P⁻¹) * (g⁻¹).1 := by
            rw [hggH, mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPP, mul_one, hgg1]

/-- Scaling law for matrix inverses `(c • P)⁻¹ = c⁻¹ • P⁻¹`
(`\label{prop:br-pdp-inv}`). -/
theorem posDef_smul_inv_eq {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • P)⁻¹ = c⁻¹ • P⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit)]

/-- Smoothness of the bilinear conjugation operator `A ↦ (V ↦ A * V * A)`
(`\label{prop:br-pdp-inv}`). -/
theorem contDiff_conjCLM :
    ContDiff ℝ ∞ (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦
      (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜) A).comp
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip A)) :=
  (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).contDiff.clm_comp
    (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip.contDiff

private lemma finiteDim_real_matrix (n : ℕ) :
    FiniteDimensional ℝ (Matrix (Fin n) (Fin n) 𝕜) :=
  Module.Finite.trans 𝕜 (Matrix (Fin n) (Fin n) 𝕜)

private lemma contDiff_finset_prod_aux {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → 𝕜) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : 𝕜))
  | insert a s ha ih =>
    have hmul : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivAt_finset_sum_aux {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} (s : Finset ι) (f : ι → E → F)
    (L : ι → E →L[ℝ] F) (hf : ∀ i ∈ s, HasFDerivAt (f i) (L i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, L i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : F) x
  | insert a s ha ih =>
    have hadd : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hadd, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivAt_finset_prod_aux {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] {x : E} (s : Finset ι) (f : ι → E → 𝕜) (L : ι → E →L[ℝ] 𝕜)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (L i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • L i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : 𝕜) x
  | insert a s ha ih =>
    have hmul : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hmul]
    have h1 := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert h1 using 1
    ext v
    simp only [add_apply, smul_apply, sum_apply, Finset.sum_insert ha, Finset.erase_insert ha,
      smul_eq_mul, Finset.mul_sum]
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_assoc]

end

/-- Block-diagonal `ℝ`-algebra embedding `(A, B) ↦ diag(A, B)` reindexed along `finSumFinEquiv`
(`\label{prop:br-pdp-block}`). -/
def blockPairAlgHom (𝕜 : Type*) [RCLike 𝕜] (N M : ℕ) :
    (Matrix (Fin N) (Fin N) 𝕜 × Matrix (Fin M) (Fin M) 𝕜) →ₐ[ℝ]
      Matrix (Fin (N + M)) (Fin (N + M)) 𝕜 where
  toFun p := Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv (Matrix.fromBlocks p.1 0 0 p.2)
  map_one' := by
    change Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' p q := by
    change Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv
        (Matrix.fromBlocks (p.1 * q.1) 0 0 (p.2 * q.2)) =
      Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv (Matrix.fromBlocks p.1 0 0 p.2) *
        Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv (Matrix.fromBlocks q.1 0 0 q.2)
    rw [← map_mul, Matrix.fromBlocks_multiply]; simp
  map_zero' := by
    change Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv (Matrix.fromBlocks 0 0 0 0) = 0
    rw [Matrix.fromBlocks_zero, map_zero]
  map_add' p q := by
    change Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv
        (Matrix.fromBlocks (p.1 + q.1) 0 0 (p.2 + q.2)) =
      Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv (Matrix.fromBlocks p.1 0 0 p.2) +
        Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv (Matrix.fromBlocks q.1 0 0 q.2)
    rw [← map_add, Matrix.fromBlocks_add]; simp
  commutes' r := by
    have h1 (n : ℕ) : algebraMap ℝ (Matrix (Fin n) (Fin n) 𝕜) r =
        (r : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j; simp [Matrix.one_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    change Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv
        (Matrix.fromBlocks (algebraMap ℝ _ r) 0 0 (algebraMap ℝ _ r)) = algebraMap ℝ _ r
    rw [h1 N, h1 M, h1 (N + M),
      show Matrix.fromBlocks ((r : 𝕜) • (1 : Matrix (Fin N) (Fin N) 𝕜)) 0 0
          ((r : 𝕜) • (1 : Matrix (Fin M) (Fin M) 𝕜)) =
        (r : 𝕜) • (1 : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) 𝕜) by
        ext (i | i) (j | j) <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.one_apply, Matrix.zero_apply, smul_zero, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, ↓reduceIte],
      map_smul, map_one]

section
variable {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Evaluation formula for `blockPairAlgHom` (`\label{prop:br-pdp-block}`). -/
theorem blockPairAlgHom_apply {M : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin M) (Fin M) 𝕜) :
    blockPairAlgHom 𝕜 N M (A, B) =
      Matrix.reindexAlgEquiv 𝕜 𝕜 finSumFinEquiv (Matrix.fromBlocks A 0 0 B) := by rfl

/-- Conjugate transpose of `blockPairAlgHom` (`\label{prop:br-pdp-block}`). -/
theorem blockPairAlgHom_conjTranspose {M : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin M) (Fin M) 𝕜) :
    (blockPairAlgHom 𝕜 N M (A, B))ᴴ = blockPairAlgHom 𝕜 N M (Aᴴ, Bᴴ) := by
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B))ᴴ = _
  rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_zero]; rfl

/-- Trace additivity of `blockPairAlgHom` (`\label{prop:br-pdp-block}`). -/
theorem blockPairAlgHom_trace {M : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin M) (Fin M) 𝕜) :
    (blockPairAlgHom 𝕜 N M (A, B)).trace = A.trace + B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, blockPairAlgHom_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp

/-- Determinant multiplicativity and unitary conjugation for `blockPairAlgHom`
(`\label{prop:br-pdp-block}`). -/
theorem blockPairAlgHom_det_and_unitary {M : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin M) (Fin M) 𝕜) :
    (blockPairAlgHom 𝕜 N M (A, B)).det = A.det * B.det ∧
    (A * Aᴴ = 1 → B * Bᴴ = 1 →
      blockPairAlgHom 𝕜 N M (A, B) * (blockPairAlgHom 𝕜 N M (A, B))ᴴ = 1) ∧
    (∀ P Q, blockPairAlgHom 𝕜 N M (A * P * Aᴴ, B * Q * Bᴴ) =
      blockPairAlgHom 𝕜 N M (A, B) * blockPairAlgHom 𝕜 N M (P, Q) *
        (blockPairAlgHom 𝕜 N M (A, B))ᴴ) :=
  ⟨by change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)).det = _
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁],
   fun hA hB ↦ by
      rw [blockPairAlgHom_conjTranspose, ← map_mul, Prod.mk_mul_mk, hA, hB]; exact map_one _,
   fun P Q ↦ by rw [blockPairAlgHom_conjTranspose, ← map_mul, ← map_mul]; rfl⟩

/-- Positive definiteness of block-diagonal pairs (`\label{prop:br-pdp-block}`). -/
theorem blockPairAlgHom_posDef {M : ℕ}
    {P : Matrix (Fin N) (Fin N) 𝕜} {Q : Matrix (Fin M) (Fin M) 𝕜}
    (hP : P.PosDef) (hQ : Q.PosDef) : (blockPairAlgHom 𝕜 N M (P, Q)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, blockPairAlgHom_conjTranspose, hP.1.eq, hQ.1.eq],
    fun {v} hv ↦ ?_⟩
  let u₁ : Fin N → 𝕜 := fun i ↦ v (finSumFinEquiv (Sum.inl i))
  let u₂ : Fin M → 𝕜 := fun j ↦ v (finSumFinEquiv (Sum.inr j))
  have hval : star v ⬝ᵥ (blockPairAlgHom 𝕜 N M (P, Q)) *ᵥ v =
      star u₁ ⬝ᵥ P *ᵥ u₁ + star u₂ ⬝ᵥ Q *ᵥ u₂ := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, blockPairAlgHom_apply,
      Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] <;> simp [u₁, u₂]
  rw [hval]
  by_cases h1 : u₁ = 0
  · have h2 : u₂ ≠ 0 := fun h2 ↦ hv <| funext fun k ↦ by
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
      cases s with
      | inl i => exact congrFun h1 i
      | inr j => exact congrFun h2 j
    rw [h1, star_zero, zero_dotProduct, zero_add]
    exact (Matrix.posDef_iff_dotProduct_mulVec.1 hQ).2 h2
  · by_cases h2 : u₂ = 0
    · rw [h2, star_zero, zero_dotProduct, add_zero]
      exact (Matrix.posDef_iff_dotProduct_mulVec.1 hP).2 h1
    · exact add_pos ((Matrix.posDef_iff_dotProduct_mulVec.1 hP).2 h1)
        ((Matrix.posDef_iff_dotProduct_mulVec.1 hQ).2 h2)

end

/-- Continuous real-linear block-diagonal pairing on self-adjoint matrices
(`\label{prop:br-pdp-block}`). -/
def blockPairSelfAdjointL (𝕜 : Type*) [RCLike 𝕜] (N M : ℕ) :
    (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ×
      selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) 𝕜)) →L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin (N + M)) (Fin (N + M)) 𝕜) :=
  let _ := finiteDim_real_matrix (𝕜 := 𝕜) N
  let _ := finiteDim_real_matrix (𝕜 := 𝕜) M
  LinearMap.toContinuousLinearMap
    ({ toFun := fun P ↦ ⟨blockPairAlgHom 𝕜 N M (P.1.1, P.2.1), by
        change (blockPairAlgHom 𝕜 N M (P.1.1, P.2.1))ᴴ = blockPairAlgHom 𝕜 N M (P.1.1, P.2.1)
        rw [blockPairAlgHom_conjTranspose, ← Matrix.star_eq_conjTranspose,
          ← Matrix.star_eq_conjTranspose, P.1.2, P.2.2]⟩
       map_add' := fun A B ↦ Subtype.ext (by
         change blockPairAlgHom 𝕜 N M (A.1.1 + B.1.1, A.2.1 + B.2.1) =
           blockPairAlgHom 𝕜 N M (A.1.1, A.2.1) + blockPairAlgHom 𝕜 N M (B.1.1, B.2.1)
         rw [← map_add]; rfl)
       map_smul' := fun c A ↦ Subtype.ext (by
         change blockPairAlgHom 𝕜 N M (c • A.1.1, c • A.2.1) =
           c • blockPairAlgHom 𝕜 N M (A.1.1, A.2.1)
         rw [← map_smul]; rfl) } :
      (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ×
        selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) 𝕜)) →ₗ[ℝ]
        selfAdjoint.submodule ℝ (Matrix (Fin (N + M)) (Fin (N + M)) 𝕜))

/-- Underlying matrix value of `blockPairSelfAdjointL` (`\label{prop:br-pdp-block}`). -/
theorem blockPairSelfAdjointL_apply (𝕜 : Type*) [RCLike 𝕜] (N M : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜))
    (B : selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) 𝕜)) :
    (blockPairSelfAdjointL 𝕜 N M (A, B)).1 = blockPairAlgHom 𝕜 N M (A.1, B.1) := by rfl

section
variable {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Real-power compatibility with block-diagonal pairs (`\label{prop:br-pdp-block}`). -/
theorem posDef_blockPair_rpow {M : ℕ}
    {P : Matrix (Fin N) (Fin N) 𝕜} {Q : Matrix (Fin M) (Fin M) 𝕜}
    (hP : P.PosDef) (hQ : Q.PosDef) (s : ℝ) :
    (blockPairAlgHom 𝕜 N M (P, Q)) ^ s = blockPairAlgHom 𝕜 N M (P ^ s, Q ^ s) := by
  have _ := finiteDim_real_matrix (𝕜 := 𝕜) N
  have _ := finiteDim_real_matrix (𝕜 := 𝕜) M
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) 𝕜) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin M) (Fin M) 𝕜) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin (N + M)) (Fin (N + M)) 𝕜) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) 𝕜 × Matrix (Fin M) (Fin M) 𝕜) :=
    .restrictScalars ℚ ℝ _
  have hmap (A : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin M) (Fin M) 𝕜) :
      blockPairAlgHom 𝕜 N M (NormedSpace.exp A, NormedSpace.exp B) =
        NormedSpace.exp (blockPairAlgHom 𝕜 N M (A, B)) := by
    have hprod : NormedSpace.exp (A, B) = (NormedSpace.exp A, NormedSpace.exp B) :=
      Prod.ext
        (NormedSpace.map_exp (AlgHom.fst ℝ _ _) continuous_fst (A, B))
        (NormedSpace.map_exp (AlgHom.snd ℝ _ _) continuous_snd (A, B))
    rw [← hprod]
    exact NormedSpace.map_exp (blockPairAlgHom 𝕜 N M)
      (blockPairAlgHom 𝕜 N M).toLinearMap.continuous_of_finiteDimensional (A, B)
  let L₁ := cfc Real.log P; let L₂ := cfc Real.log Q
  have hH : (blockPairAlgHom 𝕜 N M (L₁, L₂)).IsHermitian := by
    rw [Matrix.IsHermitian, blockPairAlgHom_conjTranspose]
    exact congrArg (blockPairAlgHom 𝕜 N M) <| Prod.ext
      (Matrix.isHermitian_iff_isSelfAdjoint.2 (cfc_predicate Real.log P)).eq
      (Matrix.isHermitian_iff_isSelfAdjoint.2 (cfc_predicate Real.log Q)).eq
  have hexp : NormedSpace.exp (blockPairAlgHom 𝕜 N M (L₁, L₂)) = blockPairAlgHom 𝕜 N M (P, Q) := by
    rw [← hmap, hP.exp_cfc_log, hQ.exp_cfc_log]
  rw [(blockPairAlgHom_posDef hP hQ).rpow_eq_exp_smul_cfc_log, ← hexp, hH.cfc_log_exp,
    ← map_smul, Prod.smul_mk, ← hmap, ← hP.rpow_eq_exp_smul_cfc_log,
    ← hQ.rpow_eq_exp_smul_cfc_log]

/-- Smoothness of `Matrix.det` in the `L²` operator norm (`\label{prop:br-pdp-detnorm}`). -/
theorem contDiff_det_l2 :
    ContDiff ℝ ∞ (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜) := by
  have _ := finiteDim_real_matrix (𝕜 := 𝕜) N
  have heq : (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin N, A (σ i) i :=
    funext fun A ↦ by
      rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ (contDiff_finset_prod_aux Finset.univ _ fun i _ ↦ ?_).const_smul _
  exact (LinearMap.toContinuousLinearMap
    ({ toFun := fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A (σ i) i
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] 𝕜)).contDiff

/-- Fréchet derivative of `Matrix.det` at the identity matrix equals `Matrix.trace`
(`\label{prop:br-pdp-detnorm}`). -/
theorem hasFDerivAt_det_one_l2 :
    ∃ L : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] 𝕜,
      (∀ V, L V = V.trace) ∧ HasFDerivAt (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜) L 1 := by
  have _ := finiteDim_real_matrix (𝕜 := 𝕜) N
  let ent (i j : Fin N) : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] 𝕜 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] 𝕜)
  have hsum := hasFDerivAt_finset_sum_aux Finset.univ
    (fun σ : Equiv.Perm (Fin N) ↦ fun A : Matrix (Fin N) (Fin N) 𝕜 ↦
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin N, A (σ i) i)
    (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin N) (Fin N) 𝕜) (σ j) j) •
        ent (σ i) i)
    (fun σ _ ↦ by
      simpa only [Pi.smul_def] using
        (hasFDerivAt_finset_prod_aux Finset.univ (fun i (A : Matrix (Fin N) (Fin N) 𝕜) ↦ A (σ i) i)
          (fun i ↦ ent (σ i) i) fun i _ ↦ (ent (σ i) i).hasFDerivAt).const_smul
          ((Equiv.Perm.sign σ : ℤ) : ℝ))
  have hfn : (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin N, A (σ i) i :=
    funext fun A ↦ by
      rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  refine ⟨_, fun V ↦ ?_, hfn ▸ hsum⟩
  simp only [sum_apply, smul_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
  · simp [ent, Matrix.trace, Matrix.diag_apply, Matrix.one_apply]; rfl
  · intro σ _ hσ
    suffices h0 : ∀ i : Fin N,
        ∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin N) (Fin N) 𝕜) (σ j) j = 0 by simp [h0]
    intro i
    have hex : ∃ a : Fin N, σ a ≠ a := by
      by_contra h; push Not at h; exact hσ (Equiv.ext h)
    obtain ⟨a, ha⟩ := hex
    by_cases hia : a = i
    · subst hia
      refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩) ?_
      exact Matrix.one_apply_ne fun h ↦ ha (σ.injective h)
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hia, Finset.mem_univ _⟩)
        (Matrix.one_apply_ne ha)
  · simp

/-- Fréchet derivative of `Matrix.det` at a positive-definite matrix `P`
(`\label{prop:br-pdp-detnorm}`). -/
theorem hasFDerivAt_det_posDef {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    ∃ L : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] 𝕜,
      (∀ V, L V = P.det * (P⁻¹ * V).trace) ∧
      HasFDerivAt (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜) L P := by
  have _ := finiteDim_real_matrix (𝕜 := 𝕜) N
  obtain ⟨L1, hL1, hd1⟩ := hasFDerivAt_det_one_l2 (𝕜 := 𝕜) (N := N)
  let Lmul : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun X ↦ P⁻¹ * X, map_add' := Matrix.mul_add _,
         map_smul' := fun c X ↦ Matrix.mul_smul _ c X } :
        Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] Matrix (Fin N) (Fin N) 𝕜)
  have hunit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit
  have hinv : Lmul P = 1 := Matrix.nonsing_inv_mul P hunit
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hunit
  rw [← hinv] at hd1
  have hcomp := (hd1.comp P Lmul.hasFDerivAt).const_mul P.det
  have hfn : (fun X : Matrix (Fin N) (Fin N) 𝕜 ↦ P.det * (Lmul X).det) = Matrix.det :=
    funext fun X ↦ by
      change P.det * (P⁻¹ * X).det = X.det
      rw [← Matrix.det_mul, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]
  exact ⟨_, fun V ↦ by simp [hL1, Lmul], hfn ▸ hcomp⟩

/-- Determinant-normalization scalar factor `(Re det P)^(-1/N)`
(`\label{prop:br-pdp-detnorm}`). -/
def detScale (N : ℕ) (P : Matrix (Fin N) (Fin N) 𝕜) : ℝ :=
  (RCLike.re P.det) ^ (-(1 / (N : ℝ)))

/-- Strict positivity of `detScale N P` on positive-definite matrices
(`\label{prop:br-pdp-detnorm}`). -/
theorem detScale_pos {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) : 0 < detScale N P := by
  obtain ⟨r, hr, hdet⟩ := posDef_det_eq_algebraMap_pos hP
  have hre : RCLike.re P.det = r := by rw [hdet, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
  rw [detScale, hre]; exact Real.rpow_pos_of_pos hr _

/-- Fréchet derivative of the determinant-normalization map `X ↦ detScale N X • X` at a
positive-definite matrix `P` (`\label{prop:br-pdp-detnorm}`). -/
theorem hasFDerivAt_detNorm_mat {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    ∃ L : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜,
      (∀ V, L V = detScale N P • (V - (RCLike.re (P⁻¹ * V).trace / (N : ℝ)) • P)) ∧
      HasFDerivAt (fun X : Matrix (Fin N) (Fin N) 𝕜 ↦ detScale N X • X) L P := by
  obtain ⟨r, hr, hdet⟩ := posDef_det_eq_algebraMap_pos hP
  obtain ⟨Ld, hLd, hd⟩ := hasFDerivAt_det_posDef hP
  have hreP : RCLike.re P.det = r := by rw [hdet, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
  have hreDet := RCLike.reCLM.hasFDerivAt.comp P hd
  have hsc := (Real.hasDerivAt_rpow_const (p := -(1 / (N : ℝ)))
    (Or.inl (by change RCLike.re P.det ≠ 0; rw [hreP]; exact hr.ne'))).comp_hasFDerivAt P hreDet
  refine ⟨_, fun V ↦ ?_, hsc.smul (hasFDerivAt_id P)⟩
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Function.comp_apply,
    RCLike.reCLM_apply, hLd]
  have hmul : RCLike.re (P.det * (P⁻¹ * V).trace) = r * RCLike.re (P⁻¹ * V).trace := by
    rw [hdet, RCLike.algebraMap_eq_ofReal, RCLike.re_ofReal_mul]
  have hrpow : r ^ (-(1 / (N : ℝ)) - 1) * r = r ^ (-(1 / (N : ℝ))) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hr.ne',
      mul_one]
  rw [hmul, detScale, hreP, smul_sub, smul_smul,
    sub_eq_add_neg (r ^ (-(1 / (N : ℝ))) • V)]
  congr 1; rw [← neg_smul]; congr 1
  simp only [smul_eq_mul]
  calc -(1 / (N : ℝ)) * r ^ (-(1 / (N : ℝ)) - 1) * (r * RCLike.re (P⁻¹ * V).trace)
      = -(1 / (N : ℝ)) * (r ^ (-(1 / (N : ℝ)) - 1) * r) * RCLike.re (P⁻¹ * V).trace := by ring
    _ = -(r ^ (-(1 / (N : ℝ))) * (RCLike.re (P⁻¹ * V).trace / (N : ℝ))) := by rw [hrpow]; ring

/-- Smoothness of `detScale N` on positive-definite matrices (`\label{prop:br-pdp-detnorm}`). -/
theorem contDiffOn_detScale :
    ContDiffOn ℝ ∞ (detScale (𝕜 := 𝕜) N) { P | P.PosDef } := fun P hP ↦ by
  obtain ⟨r, hr, hdet⟩ := posDef_det_eq_algebraMap_pos hP
  have hre : RCLike.re P.det ≠ 0 := by
    rw [hdet, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]; exact hr.ne'
  exact ((Real.contDiffAt_rpow_const_of_ne hre).comp P
    (RCLike.reCLM.contDiff.comp contDiff_det_l2).contDiffAt).contDiffWithinAt

/-- Determinant invariance under `SL_N` congruence (`\label{prop:br-pdp-detnorm}`). -/
theorem sl_conj_det (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (X : Matrix (Fin N) (Fin N) 𝕜) : (g.1 * X * g.1ᴴ).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, g.2, star_one, one_mul, mul_one]

/-- `detScale` invariance under `SL_N` congruence (`\label{prop:br-pdp-detnorm}`). -/
theorem detScale_sl_conj (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (X : Matrix (Fin N) (Fin N) 𝕜) : detScale N (g.1 * X * g.1ᴴ) = detScale N X := by
  rw [detScale, detScale, sl_conj_det]

/-- Block-doubling compatibility with traceless Cartan projection
(`\label{prop:br-pdp-block}`). -/
theorem blockPair_double_rpow_cartan {X : Matrix (Fin N) (Fin N) 𝕜} (hX : X.PosDef)
    (V : Matrix (Fin N) (Fin N) 𝕜) :
    let W := X ^ (-(1 / 2 : ℝ)) * V * X ^ (-(1 / 2 : ℝ))
    let Z := (blockPairAlgHom 𝕜 N N (X, X)) ^ (-(1 / 2 : ℝ)) * blockPairAlgHom 𝕜 N N (V, V) *
      (blockPairAlgHom 𝕜 N N (X, X)) ^ (-(1 / 2 : ℝ))
    Z - (RCLike.re Z.trace / ((N + N : ℕ) : ℝ)) • 1 =
      blockPairAlgHom 𝕜 N N
        (W - (RCLike.re W.trace / (N : ℝ)) • 1, W - (RCLike.re W.trace / (N : ℝ)) • 1) := by
  intro W Z
  have hZ : Z = blockPairAlgHom 𝕜 N N (W, W) := by
    dsimp only [Z, W]; rw [posDef_blockPair_rpow hX hX, ← map_mul, ← map_mul]; rfl
  have hdiv : (RCLike.re W.trace + RCLike.re W.trace) / ((N + N : ℕ) : ℝ) =
      RCLike.re W.trace / (N : ℝ) := by
    rw [← two_mul, Nat.cast_add, show ((N : ℝ) + N) = 2 * N by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rw [hZ, blockPairAlgHom_trace, map_add, hdiv, ← Prod.mk_sub_mk, map_sub, ← Prod.smul_mk,
    map_smul, ← Prod.one_eq_mk, map_one]

/-- Determinant-normalized upper-left Cartan projection identity (`N ≠ 0`)
(`\label{prop:br-pdp-detnorm}`). -/
theorem blockPair_upperLeft_detNorm_cartan {M : ℕ} (hN : N ≠ 0) {X : Matrix (Fin N) (Fin N) 𝕜}
    (hX : X.PosDef) {V : Matrix (Fin N) (Fin N) 𝕜} (hV : IsSelfAdjoint V) :
    let W := X ^ (-(1 / 2 : ℝ)) * V * X ^ (-(1 / 2 : ℝ))
    let U := detScale N X • (V - (RCLike.re (X⁻¹ * V).trace / (N : ℝ)) • X)
    let Z := (blockPairAlgHom 𝕜 N M (detScale N X • X, 1)) ^ (-(1 / 2 : ℝ)) *
      blockPairAlgHom 𝕜 N M (U, 0) *
      (blockPairAlgHom 𝕜 N M (detScale N X • X, 1)) ^ (-(1 / 2 : ℝ))
    Z - (RCLike.re Z.trace / ((N + M : ℕ) : ℝ)) • 1 =
      blockPairAlgHom 𝕜 N M (W - (RCLike.re W.trace / (N : ℝ)) • 1, 0) := by
  intro W U Z
  have hXhalf : X ^ (-(1 / 2 : ℝ)) * X * X ^ (-(1 / 2 : ℝ)) = 1 := by
    calc X ^ (-(1 / 2 : ℝ)) * X * X ^ (-(1 / 2 : ℝ))
        = X ^ (-(1 / 2 : ℝ)) * X ^ (1 : ℝ) * X ^ (-(1 / 2 : ℝ)) := by rw [posDef_rpow_one hX]
      _ = X ^ (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) := by
          rw [← posDef_rpow_add hX, ← posDef_rpow_add hX]
      _ = 1 := by rw [show -(1 / 2 : ℝ) + 1 + -(1 / 2) = 0 by norm_num, posDef_rpow_zero hX]
  have htrW : (X⁻¹ * V).trace = W.trace := by
    dsimp only [W]; rw [Matrix.trace_mul_cycle, ← posDef_rpow_add hX,
      show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, posDef_rpow_neg_one hX]
  have hZ : Z = blockPairAlgHom 𝕜 N M (W - (RCLike.re W.trace / (N : ℝ)) • 1, 0) := by
    dsimp only [Z, U]
    rw [posDef_blockPair_rpow (hX.smul (detScale_pos hX)) Matrix.PosDef.one, one_rpow,
      ← map_mul, ← map_mul]
    simp only [Prod.mk_mul_mk, mul_zero, zero_mul]
    rw [posDef_rpow_smul_conj hX (detScale_pos hX), Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hXhalf, htrW]
  have hW0 : (W - (RCLike.re W.trace / (N : ℝ)) • 1).trace = 0 := by
    have hreW : (RCLike.re W.trace : 𝕜) = W.trace := by
      have hWsa : Wᴴ = W := isSelfAdjoint_rpow_conj hX hV
      exact RCLike.conj_eq_iff_re.1 (by
        change star W.trace = W.trace; rw [← Matrix.trace_conjTranspose, hWsa])
    have hNcast : ((N : ℕ) : 𝕜) = ((N : ℝ) : 𝕜) := by simp
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, hNcast, ← RCLike.ofReal_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hN), hreW, sub_self]
  rw [hZ, blockPairAlgHom_trace, hW0, Matrix.trace_zero, add_zero, map_zero, zero_div,
    zero_smul, sub_zero]

/-- Fréchet derivative of `Q ↦ blockPairAlgHom (detScale N Q • Q, 1)` on self-adjoint matrices
(`\label{prop:br-pdp-detnorm}`). -/
theorem hasFDerivAt_detNorm_upperLeft_selfAdjoint {M : ℕ}
    {P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜)} (hP : P.1.PosDef) :
    ∃ L : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) →L[ℝ]
        selfAdjoint.submodule ℝ (Matrix (Fin (N + M)) (Fin (N + M)) 𝕜),
      (∀ V, (L V).1 = blockPairAlgHom 𝕜 N M (detScale N P.1 •
          (V.1 - (RCLike.re (P.1⁻¹ * V.1).trace / (N : ℝ)) • P.1), 0)) ∧
      HasFDerivAt (fun Q : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦
          (⟨blockPairAlgHom 𝕜 N M (detScale N Q.1 • Q.1, 1),
            by have hQ : (detScale N Q.1 • Q.1)ᴴ = detScale N Q.1 • Q.1 := by
                 rw [← Matrix.star_eq_conjTranspose, star_smul, star_trivial, Q.2]
               change (blockPairAlgHom 𝕜 N M (detScale N Q.1 • Q.1, 1))ᴴ = _
               rw [blockPairAlgHom_conjTranspose, hQ, Matrix.conjTranspose_one]⟩ :
            selfAdjoint.submodule ℝ (Matrix (Fin (N + M)) (Fin (N + M)) 𝕜))) L P := by
  have _ := finiteDim_real_matrix (𝕜 := 𝕜) N
  obtain ⟨L0, hL0, hd0⟩ := hasFDerivAt_detNorm_mat hP
  let subN := (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜)).subtypeL
  let ins : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] Matrix (Fin (N + M)) (Fin (N + M)) 𝕜 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun X ↦ blockPairAlgHom 𝕜 N M (X, 0)
         map_add' := fun _ _ ↦ by rw [← map_add (blockPairAlgHom 𝕜 N M)]; simp
         map_smul' := fun c _ ↦ by rw [← map_smul (blockPairAlgHom 𝕜 N M)]; simp } :
        Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] Matrix (Fin (N + M)) (Fin (N + M)) 𝕜)
  have hins := (ins.hasFDerivAt.comp P (hd0.comp P subN.hasFDerivAt)).add_const
    (blockPairAlgHom 𝕜 N M (0, 1))
  let L : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) →L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin (N + M)) (Fin (N + M)) 𝕜) :=
    { toFun := fun V ↦ ⟨ins (L0 V.1), by
        have hL0sa : (L0 V.1)ᴴ = L0 V.1 := by
          rw [hL0, ← Matrix.star_eq_conjTranspose, star_smul, star_trivial, star_sub, star_smul,
            V.2, star_trivial, P.2]
        change (blockPairAlgHom 𝕜 N M (L0 V.1, 0))ᴴ = _
        rw [blockPairAlgHom_conjTranspose, hL0sa, Matrix.conjTranspose_zero]; rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul])
      cont := continuous_induced_rng.2 (ins.continuous.comp (L0.continuous.comp subN.continuous)) }
  refine ⟨L, fun V ↦ by change blockPairAlgHom 𝕜 N M (L0 V.1, 0) = _; rw [hL0], ?_⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hins ⊢
  intro c hc; filter_upwards [hins hc] with Q hQ
  have heq : blockPairAlgHom 𝕜 N M (detScale N Q.1 • Q.1, 1) -
      blockPairAlgHom 𝕜 N M (detScale N P.1 • P.1, 1) - ins (L0 (Q.1 - P.1)) =
    (ins (detScale N Q.1 • Q.1) + blockPairAlgHom 𝕜 N M (0, 1)) -
      (ins (detScale N P.1 • P.1) + blockPairAlgHom 𝕜 N M (0, 1)) -
      (ins.comp (L0.comp subN)) (Q - P) := by
    change _ = (blockPairAlgHom 𝕜 N M (_, 0) + blockPairAlgHom 𝕜 N M (0, 1)) -
      (blockPairAlgHom 𝕜 N M (_, 0) + blockPairAlgHom 𝕜 N M (0, 1)) - ins (L0 (Q.1 - P.1))
    rw [← map_add (blockPairAlgHom 𝕜 N M), ← map_add (blockPairAlgHom 𝕜 N M)]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  exact (congrArg norm heq).trans_le hQ

end

end PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar

end
