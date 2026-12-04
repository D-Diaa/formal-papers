/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.BuresWasserstein
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Matrix Bures–Wasserstein Support-Function Duality and Optimal Recovery

One-dimensional support-function duality and unique primal-dual optimal recovery for maximizing
linear trace functionals `Ω ↦ (Ω * T).trace` over matrix Bures–Wasserstein balls
`Matrix.buresWassersteinBall Ω₀ ρ`, proved under standard Lean axioms:

1. **Dual objective & Frobenius gap identity (`Matrix.buresWassersteinDualObj`)**: exact
   primal-dual gap formula in terms of Orthogonal Procrustes trace maximizers and squared
   Frobenius norm, yielding unconditional weak duality.
2. **Candidate primal map & dual calculus (`Matrix.buresWassersteinDualCandidate`)**: positive
   semidefiniteness, explicit Bures–Wasserstein divergence formula, exact derivative
   `h'(γ) = ρ - BW(Ω_γ, Ω₀)`, and convexity of `h` on `{γ > 0 | (γ • 1 - T).PosDef}`.
3. **Unconditional strong duality (`Matrix.support_buresWassersteinBall`)**: equality between the
   primal supremum over `buresWassersteinBall Ω₀ ρ` and the dual infimum over
   `{γ > 0 | (γ • 1 - T).PosDef}` for all `Ω₀.PosSemidef`, Hermitian `T`, and `ρ ≥ 0`, including
   singular boundary-rank-one recovery when `Ω₀` vanishes on the top eigenspace of `T`.
4. **Unique interior optimal recovery**: existence and uniqueness of both the dual minimizer `γ⋆`
   and the primal maximizer `Ω⋆ = Ω_{γ⋆}` whenever `ρ > 0`, `0 < hT.maxEigenvalue`, and `Ω₀` does
   not vanish identically on the top eigenspace of `T` (in particular whenever `Ω₀.PosDef`).
5. **Sharpness & attainment witnesses (`Fin 2`)**: interior attainment, singular-reference dual
   non-attainment, and negative-definite target dual non-attainment.

## Main declarations

- **Dual objective & weak duality**: `Matrix.buresWassersteinDualObj`,
  `Matrix.buresWassersteinDualObj_def`, `Matrix.buresWassersteinDualObj_zero_matrix`,
  `Matrix.buresWassersteinDualObj_sub_trace_eq_frobenius_sq`,
  `Matrix.trace_mul_le_buresWassersteinDualObj`.
- **Dual candidate & calculus**: `Matrix.buresWassersteinDualCandidate`,
  `Matrix.buresWassersteinDualCandidate_def`,
  `Matrix.posSemidef_buresWassersteinDualCandidate`, `Matrix.buresWasserstein_dualCandidate_eq`,
  `Matrix.hasDerivAt_buresWassersteinDualObj`, `Matrix.convexOn_buresWassersteinDualObj`.
- **Strong duality & optimal recovery**: `Matrix.support_buresWassersteinBall`,
  `Matrix.exists_isMaxOn_buresWassersteinBall`,
  `Matrix.existsUnique_interior_buresWassersteinDual_and_primal`,
  `Matrix.existsUnique_interior_buresWassersteinDual_of_posDef`.
- **Witnesses (`Fin 2`)**: `Matrix.buresWasserstein_interior_duality_witness_fin_two`,
  `Matrix.buresWasserstein_singular_nonattainment_witness_fin_two`,
  `Matrix.buresWasserstein_negDef_nonattainment_witness_fin_two`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped MatrixOrder

namespace Matrix

/-! ### Private Spectral and Matrix-Inverse Helpers -/

section Helpers

private lemma sqrt_mul_inv_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma inv_sqrt_mul_inv_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
  rw [hP.posSemidef.inv_sqrt]; exact CFC.sqrt_mul_sqrt_self P⁻¹ hP.inv.posSemidef.nonneg

private lemma real_smul_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (M : Matrix ι ι ℝ) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · have : Invertible c := invertibleOfNonzero hc
    by_cases hdet : IsUnit M.det
    · rw [Matrix.inv_smul M c hdet, invOf_eq_inv]
    · have hcdet : ¬ IsUnit (c • M).det := by rw [det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [nonsing_inv_apply_not_isUnit _ hdet, nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

private lemma posSemidef_zero_row_col_of_diag_zero {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {i₀ : ι} (h0 : M i₀ i₀ = 0) :
    (∀ j, M i₀ j = 0) ∧ (∀ k, M k i₀ = 0) := by
  have := Fintype.ofFinite ι; classical
  have hcol : M *ᵥ Pi.single i₀ (1 : ℝ) = 0 := hM.dotProduct_mulVec_zero_iff.mp <| by
    simp [dotProduct, mulVec, Pi.single_apply, star_trivial, h0]
  have hcol' : ∀ k, M k i₀ = 0 := fun k ↦ by
    simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hcol k
  exact ⟨fun j ↦ (hM.isHermitian.apply i₀ j).symm ▸ hcol' j, hcol'⟩

private lemma real_spectral_diag_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsHermitian) :
    let U : Matrix ι ι ℝ := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ T = U * diagonal hT.eigenvalues * Uᵀ := by
  intro U
  have hUU : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hspec := hT.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    show diagonal (RCLike.ofReal ∘ hT.eigenvalues) = diagonal hT.eigenvalues by
      ext i j; simp [diagonal]] at hspec
  exact ⟨mul_eq_one_comm.mp hUU, hUU, hspec⟩

private lemma smul_one_sub_eq_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsHermitian) (γ : ℝ) :
    let U : Matrix ι ι ℝ := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
    γ • (1 : Matrix ι ι ℝ) - T = U * diagonal (fun i ↦ γ - hT.eigenvalues i) * Uᵀ := by
  intro U; obtain ⟨_, hUU, hTspec⟩ := real_spectral_diag_of_isHermitian hT
  conv_lhs => rw [hTspec]
  rw [show (1 : Matrix ι ι ℝ) = U * Uᵀ from hUU.symm, ← Matrix.smul_mul,
    show γ • U * Uᵀ = U * diagonal (fun _ ↦ γ) * Uᵀ by
      ext i j; simp [diagonal, Matrix.mul_apply, mul_comm],
    ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

private lemma posDef_smul_one_sub_iff_maxEigenvalue_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {T : Matrix ι ι ℝ} (hT : T.IsHermitian) (γ : ℝ) :
    (γ • (1 : Matrix ι ι ℝ) - T).PosDef ↔ hT.maxEigenvalue < γ := by
  obtain ⟨hUtU, hUU, _⟩ := real_spectral_diag_of_isHermitian hT
  let U : Matrix ι ι ℝ := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hUtU⟩, rfl⟩
  rw [smul_one_sub_eq_spectral hT γ, show (hT.eigenvectorUnitary : Matrix ι ι ℝ) = U from rfl,
    show Uᵀ = star U by simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial],
    Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit, posDef_diagonal_iff]
  refine ⟨fun h ↦ ?_, fun h i ↦ sub_pos.mpr ((hT.eigenvalues_le_maxEigenvalue i).trans_lt h)⟩
  obtain ⟨i₀, hi₀⟩ := hT.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi₀]; exact sub_pos.mp (h i₀)

private lemma smul_one_sub_inv_eq_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsHermitian) {γ : ℝ}
    (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef) :
    let U : Matrix ι ι ℝ := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
    (∀ i, hT.eigenvalues i < γ) ∧
      (γ • (1 : Matrix ι ι ℝ) - T)⁻¹ = U * diagonal (fun i ↦ (γ - hT.eigenvalues i)⁻¹) * Uᵀ := by
  intro U; obtain ⟨hUtU, hUU, _⟩ := real_spectral_diag_of_isHermitian hT
  have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hUtU⟩, rfl⟩
  have hPdiag := smul_one_sub_eq_spectral hT γ
  have hD : (diagonal (fun i ↦ γ - hT.eigenvalues i)).PosDef := by
    rwa [hPdiag, show (hT.eigenvectorUnitary : Matrix ι ι ℝ) = U from rfl,
      show Uᵀ = star U by simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial],
      Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit] at hP
  have heig : ∀ i, hT.eigenvalues i < γ := fun i ↦ sub_pos.mp (posDef_diagonal_iff.mp hD i)
  refine ⟨heig, Matrix.inv_eq_left_inv ?_⟩; rw [hPdiag]
  have hd : diagonal (fun i ↦ (γ - hT.eigenvalues i)⁻¹) *
      diagonal (fun i ↦ γ - hT.eigenvalues i) = 1 := by
    rw [diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (sub_pos.mpr (heig i)).ne']
    · simp [hij]
  change (U * _ * Uᵀ) * (U * _ * Uᵀ) = 1
  rw [Matrix.mul_assoc (U * _), ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ U, hUtU,
    Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U, hd, Matrix.mul_one, hUU]

private lemma smul_one_sub_inv_mul_trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω₀ T : Matrix ι ι ℝ} (hT : T.IsHermitian) {γ : ℝ}
    (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef) :
    let U : Matrix ι ι ℝ := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
    let c : ι → ℝ := fun i ↦ (Uᵀ * Ω₀ * U) i i
    ((γ • (1 : Matrix ι ι ℝ) - T)⁻¹ * Ω₀).trace = ∑ i, c i / (γ - hT.eigenvalues i) ∧
      ((γ • (1 : Matrix ι ι ℝ) - T)⁻¹ * (γ • (1 : Matrix ι ι ℝ) - T)⁻¹ * Ω₀).trace =
        ∑ i, c i / (γ - hT.eigenvalues i) ^ 2 ∧
      (Ω₀ * T).trace = ∑ i, c i * hT.eigenvalues i ∧ Ω₀.trace = ∑ i, c i := by
  intro U c; obtain ⟨hUtU, hUU, hTspec⟩ := real_spectral_diag_of_isHermitian hT
  obtain ⟨_, hinv⟩ := smul_one_sub_inv_eq_spectral hT hP
  have htr_diag (d : ι → ℝ) : (U * diagonal d * Uᵀ * Ω₀).trace = ∑ i, c i * d i := by
    rw [Matrix.mul_assoc (U * diagonal d), trace_mul_comm (U * diagonal d), ← Matrix.mul_assoc]
    simp [trace, Matrix.mul_apply, diagonal, c]
  have hinv2 : (γ • (1 : Matrix ι ι ℝ) - T)⁻¹ * (γ • (1 : Matrix ι ι ℝ) - T)⁻¹ =
      U * diagonal (fun i ↦ ((γ - hT.eigenvalues i) ^ 2)⁻¹) * Uᵀ := by
    rw [hinv]; change (U * _ * Uᵀ) * (U * _ * Uᵀ) = _
    rw [Matrix.mul_assoc (U * _), ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ U, hUtU,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U, diagonal_mul_diagonal]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [← sq, inv_pow]
    · simp [hij]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinv, htr_diag]; simp_rw [div_eq_mul_inv]
  · rw [hinv2, htr_diag]; simp_rw [div_eq_mul_inv]
  · conv_lhs => rw [trace_mul_comm, hTspec]
    exact htr_diag hT.eigenvalues
  · calc Ω₀.trace = (U * (Uᵀ * Ω₀)).trace := by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      _ = (Uᵀ * Ω₀ * U).trace := by rw [trace_mul_comm U]
      _ = ∑ i, c i := rfl

end Helpers

/-! ### 1. Support-Function Duality and Unique Optimal Recovery -/

section SupportDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dual objective `h(γ) = γ * (ρ - Ω₀.trace) + γ ^ 2 * ((γ • 1 - T)⁻¹ * Ω₀).trace`. -/
def buresWassersteinDualObj (Ω₀ T : Matrix ι ι ℝ) (ρ γ : ℝ) : ℝ :=
  γ * (ρ - Ω₀.trace) + γ ^ 2 * ((γ • (1 : Matrix ι ι ℝ) - T)⁻¹ * Ω₀).trace

/-- Definitional expansion of `Matrix.buresWassersteinDualObj`. -/
theorem buresWassersteinDualObj_def (Ω₀ T : Matrix ι ι ℝ) (ρ γ : ℝ) :
    buresWassersteinDualObj Ω₀ T ρ γ =
      γ * (ρ - Ω₀.trace) + γ ^ 2 * ((γ • (1 : Matrix ι ι ℝ) - T)⁻¹ * Ω₀).trace := by rfl

/-- At `T = 0`, `buresWassersteinDualObj Ω₀ 0 ρ γ` simplifies to `γ * ρ`. -/
@[simp] theorem buresWassersteinDualObj_zero_matrix (Ω₀ : Matrix ι ι ℝ) (ρ γ : ℝ) :
    buresWassersteinDualObj Ω₀ 0 ρ γ = γ * ρ := by
  rw [buresWassersteinDualObj_def, sub_zero, real_smul_inv_eq, inv_one]
  by_cases hγ : γ = 0
  · simp [hγ]
  · simp only [smul_mul, trace_smul, smul_eq_mul, one_mul]; field_simp [hγ]; ring

/-- **Exact Frobenius remainder identity**: for PSD `Ω₀, Ω`, positive definite `P = γ • 1 - T`,
and `Q ∈ traceMaximizerSet (CFC.sqrt Ω * CFC.sqrt Ω₀)`,
`buresWassersteinDualObj Ω₀ T ρ γ - (Ω * T).trace = γ * (ρ - buresWasserstein Ω Ω₀) +
‖CFC.sqrt P * CFC.sqrt Ω - γ • (CFC.sqrt P)⁻¹ * CFC.sqrt Ω₀ * Q‖_F ^ 2`. -/
theorem buresWassersteinDualObj_sub_trace_eq_frobenius_sq
    {Ω₀ Ω T Q : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) (hΩ : Ω.PosSemidef)
    (ρ : ℝ) {γ : ℝ} (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef)
    (hQorth : Qᵀ * Q = 1) (hQmax : Q ∈ traceMaximizerSet (CFC.sqrt Ω * CFC.sqrt Ω₀)) :
    open scoped Matrix.Norms.Frobenius in
    buresWassersteinDualObj Ω₀ T ρ γ - (Ω * T).trace =
      γ * (ρ - buresWasserstein Ω Ω₀) +
        ‖CFC.sqrt (γ • (1 : Matrix ι ι ℝ) - T) * CFC.sqrt Ω -
          γ • (CFC.sqrt (γ • (1 : Matrix ι ι ℝ) - T))⁻¹ * CFC.sqrt Ω₀ * Q‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  let P := γ • (1 : Matrix ι ι ℝ) - T; let S := CFC.sqrt P
  let L := CFC.sqrt Ω; let M := CFC.sqrt Ω₀; let A := S * L; let B := γ • S⁻¹ * M * Q
  have hS_sq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hL_sq : L * L = Ω := CFC.sqrt_mul_sqrt_self Ω hΩ.nonneg
  have hM_sq : M * M = Ω₀ := CFC.sqrt_mul_sqrt_self Ω₀ hΩ₀.nonneg
  have hsqrt_tr (X : Matrix ι ι ℝ) : (CFC.sqrt X)ᵀ = CFC.sqrt X := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hS_tr : Sᵀ = S := hsqrt_tr P
  have hL_tr : Lᵀ = L := hsqrt_tr Ω
  have hM_tr : Mᵀ = M := hsqrt_tr Ω₀
  have hAA : (Aᵀ * A).trace = γ * Ω.trace - (Ω * T).trace := by
    calc (Aᵀ * A).trace = (L * (S * S) * L).trace := by
          simp only [A, transpose_mul, hL_tr, hS_tr, Matrix.mul_assoc]
      _ = ((L * L) * P).trace := by rw [hS_sq, trace_mul_comm (L * P) L, ← Matrix.mul_assoc]
      _ = γ * Ω.trace - (Ω * T).trace := by
          rw [hL_sq]; simp [P, Matrix.mul_sub, trace_sub, trace_smul]
  have hBB : (Bᵀ * B).trace = γ ^ 2 * (P⁻¹ * Ω₀).trace := by
    calc (Bᵀ * B).trace = γ ^ 2 * (Qᵀ * (M * P⁻¹ * M * Q)).trace := by
          rw [← inv_sqrt_mul_inv_sqrt hP]
          simp only [B, transpose_mul, transpose_smul, hM_tr, transpose_nonsing_inv, hS_tr,
            Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]; ring
      _ = γ ^ 2 * (P⁻¹ * Ω₀).trace := by
          rw [trace_mul_comm Qᵀ, Matrix.mul_assoc, mul_eq_one_comm.mp hQorth, Matrix.mul_one,
            trace_mul_comm (M * P⁻¹) M, ← Matrix.mul_assoc, trace_mul_comm _ P⁻¹, hM_sq]
  have hAB : (Aᵀ * B).trace = γ * nuclearNorm (L * M) := by
    have hmul : Aᵀ * B = γ • (L * (S * S⁻¹) * M * Q) := by
      simp only [A, B, transpose_mul, hL_tr, hS_tr, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
    rw [hmul, trace_smul, smul_eq_mul, sqrt_mul_inv_sqrt hP, Matrix.mul_one,
      (mem_traceMaximizerSet_iff.mp hQmax).2]
  have hnuc_eq : nuclearNorm (L * M) = (CFC.sqrt (CFC.sqrt Ω * Ω₀ * CFC.sqrt Ω)).trace := by
    have hbr := trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm Lᵀ M
    rw [transpose_transpose, show Lᵀ * L = Ω by rw [hL_tr, hL_sq], hΩ₀.sqrt_mul_transpose_sqrt]
      at hbr
    exact hbr.symm
  have hnorm_exp : ‖A - B‖ ^ 2 = (Aᵀ * A).trace + (Bᵀ * B).trace - 2 * (Aᵀ * B).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      show (Bᵀ * A).trace = (Aᵀ * B).trace from by
        rw [← trace_transpose (Bᵀ * A), transpose_mul, transpose_transpose]]; ring
  have hbw : buresWasserstein Ω Ω₀ = Ω.trace + Ω₀.trace - 2 * nuclearNorm (L * M) := by
    rw [buresWasserstein_eq_gaussianWassersteinSq hΩ hΩ₀, TauCeti.gaussianWassersteinSq_def,
      hnuc_eq]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  rw [show ‖S * L - γ • S⁻¹ * M * Q‖ ^ 2 = ‖A - B‖ ^ 2 from rfl, hnorm_exp, hAA, hBB, hAB,
    hbw, buresWassersteinDualObj_def]
  change γ * (ρ - Ω₀.trace) + γ ^ 2 * (P⁻¹ * Ω₀).trace - (Ω * T).trace = _; ring

/-- **Weak duality**: for `Ω ∈ buresWassersteinBall Ω₀ ρ` (`Ω₀.PosSemidef`) and `γ ≥ 0` with
`(γ • 1 - T).PosDef`, `(Ω * T).trace ≤ buresWassersteinDualObj Ω₀ T ρ γ`. -/
theorem trace_mul_le_buresWassersteinDualObj {Ω₀ Ω T : Matrix ι ι ℝ}
    (hΩ₀ : Ω₀.PosSemidef) {ρ γ : ℝ} (hγ : 0 ≤ γ)
    (hΩ : Ω ∈ buresWassersteinBall Ω₀ ρ) (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef) :
    (Ω * T).trace ≤ buresWassersteinDualObj Ω₀ T ρ γ := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hΩ_psd, hΩ_le⟩ := mem_buresWassersteinBall_iff.mp hΩ
  obtain ⟨Q, hQorth, hQmax⟩ := exists_orthogonal_mem_traceMaximizerSet (CFC.sqrt Ω * CFC.sqrt Ω₀)
  have hid := buresWassersteinDualObj_sub_trace_eq_frobenius_sq hΩ₀ hΩ_psd ρ hP hQorth hQmax
  linarith [mul_nonneg hγ (sub_nonneg.mpr hΩ_le),
    sq_nonneg ‖CFC.sqrt (γ • (1 : Matrix ι ι ℝ) - T) * CFC.sqrt Ω -
      γ • (CFC.sqrt (γ • (1 : Matrix ι ι ℝ) - T))⁻¹ * CFC.sqrt Ω₀ * Q‖]

/-- Candidate primal matrix `Ω_γ = γ ^ 2 • ((γ • 1 - T)⁻¹ * Ω₀ * (γ • 1 - T)⁻¹)`. -/
def buresWassersteinDualCandidate (Ω₀ T : Matrix ι ι ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  γ ^ 2 • ((γ • (1 : Matrix ι ι ℝ) - T)⁻¹ * Ω₀ * (γ • (1 : Matrix ι ι ℝ) - T)⁻¹)

/-- Definitional expansion of `Matrix.buresWassersteinDualCandidate`. -/
theorem buresWassersteinDualCandidate_def (Ω₀ T : Matrix ι ι ℝ) (γ : ℝ) :
    buresWassersteinDualCandidate Ω₀ T γ =
      γ ^ 2 • ((γ • (1 : Matrix ι ι ℝ) - T)⁻¹ * Ω₀ * (γ • (1 : Matrix ι ι ℝ) - T)⁻¹) := by rfl

/-- For positive semidefinite `Ω₀` and `(γ • 1 - T).PosDef`, the dual candidate matrix
`buresWassersteinDualCandidate Ω₀ T γ` is positive semidefinite. -/
theorem posSemidef_buresWassersteinDualCandidate {Ω₀ T : Matrix ι ι ℝ}
    (hΩ₀ : Ω₀.PosSemidef) {γ : ℝ} (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef) :
    (buresWassersteinDualCandidate Ω₀ T γ).PosSemidef := by
  have hconj := hΩ₀.mul_mul_conjTranspose_same (γ • (1 : Matrix ι ι ℝ) - T)⁻¹
  rw [conjTranspose_eq_transpose_of_trivial, show ((γ • (1 : Matrix ι ι ℝ) - T)⁻¹)ᵀ =
      (γ • (1 : Matrix ι ι ℝ) - T)⁻¹ from by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.inv.isHermitian.eq] at hconj
  exact hconj.smul (sq_nonneg γ)

/-- Explicit trace formula for `buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀`
whenever `Ω₀.PosSemidef`, `0 ≤ γ`, and `(γ • 1 - T).PosDef`. -/
theorem buresWasserstein_dualCandidate_eq {Ω₀ T : Matrix ι ι ℝ}
    (hΩ₀ : Ω₀.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef) :
    let P : Matrix ι ι ℝ := γ • (1 : Matrix ι ι ℝ) - T
    buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀ =
      γ ^ 2 * (P⁻¹ * P⁻¹ * Ω₀).trace + Ω₀.trace - 2 * γ * (P⁻¹ * Ω₀).trace := by
  intro P; let M := CFC.sqrt Ω₀; let R : Matrix ι ι ℝ := γ • (M * P⁻¹ * M)
  have hM_sq : M * M = Ω₀ := CFC.sqrt_mul_sqrt_self Ω₀ hΩ₀.nonneg
  have hM_tr : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ω₀)).isHermitian.eq
  have hR_psd : R.PosSemidef := by
    have hconj := hP.inv.posSemidef.mul_mul_conjTranspose_same M
    rw [conjTranspose_eq_transpose_of_trivial, hM_tr] at hconj; exact hconj.smul hγ
  have hRR : R * R = M * buresWassersteinDualCandidate Ω₀ T γ * M := by
    rw [buresWassersteinDualCandidate_def]
    dsimp only [R, P]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two γ, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 1
    calc M * (γ • 1 - T)⁻¹ * M * (M * (γ • 1 - T)⁻¹ * M)
        = M * (γ • 1 - T)⁻¹ * (M * M) * (γ • 1 - T)⁻¹ * M := by simp only [Matrix.mul_assoc]
      _ = M * ((γ • 1 - T)⁻¹ * Ω₀ * (γ • 1 - T)⁻¹) * M := by
          rw [hM_sq]; simp only [Matrix.mul_assoc]
  have hsqrt_eq : CFC.sqrt (M * buresWassersteinDualCandidate Ω₀ T γ * M) = R := by
    rw [← hRR, ← pow_two R]; exact CFC.sqrt_sq R hR_psd.nonneg
  have hR_tr : R.trace = γ * (P⁻¹ * Ω₀).trace := by
    simp only [R, trace_smul, smul_eq_mul]
    rw [Matrix.mul_assoc M, trace_mul_comm M, Matrix.mul_assoc, hM_sq]
  have hΩ_tr : (buresWassersteinDualCandidate Ω₀ T γ).trace = γ ^ 2 * (P⁻¹ * P⁻¹ * Ω₀).trace := by
    simp only [buresWassersteinDualCandidate_def, P, trace_smul, smul_eq_mul]
    rw [trace_mul_comm (P⁻¹ * Ω₀) P⁻¹, Matrix.mul_assoc]
  rw [buresWasserstein_eq_trace_sub, hsqrt_eq, hR_tr, hΩ_tr]; ring

private lemma buresWassersteinDualObj_eq_spectral {Ω₀ T : Matrix ι ι ℝ}
    (hT : T.IsHermitian) (ρ : ℝ) {γ : ℝ} (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef) :
    let U : Matrix ι ι ℝ := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
    buresWassersteinDualObj Ω₀ T ρ γ =
      γ * ρ + ∑ i, (Uᵀ * Ω₀ * U) i i * (γ * hT.eigenvalues i / (γ - hT.eigenvalues i)) := by
  intro U; obtain ⟨hinv_lt, _⟩ := smul_one_sub_inv_eq_spectral hT hP
  obtain ⟨h1, _, _, htrΩ₀⟩ := smul_one_sub_inv_mul_trace_eq hT hP
  rw [buresWassersteinDualObj_def, htrΩ₀, h1, mul_sub, Finset.mul_sum, Finset.mul_sum,
    sub_add_eq_add_sub, add_sub_assoc]
  congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : γ - hT.eigenvalues i ≠ 0 := (sub_pos.mpr (hinv_lt i)).ne'; field_simp [hne]; ring

private lemma buresWasserstein_dualCandidate_spectral {Ω₀ T : Matrix ι ι ℝ}
    (hΩ₀ : Ω₀.PosSemidef) (hT : T.IsHermitian) {γ : ℝ} (hγ : 0 ≤ γ)
    (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef) :
    let U : Matrix ι ι ℝ := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
    buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀ =
        ∑ i, (Uᵀ * Ω₀ * U) i i * (hT.eigenvalues i / (γ - hT.eigenvalues i)) ^ 2 ∧
      (buresWassersteinDualCandidate Ω₀ T γ * T).trace =
        ∑ i, (Uᵀ * Ω₀ * U) i i * (γ ^ 2 * hT.eigenvalues i / (γ - hT.eigenvalues i) ^ 2) := by
  intro U; obtain ⟨hinv_lt, _⟩ := smul_one_sub_inv_eq_spectral hT hP
  obtain ⟨h1, h2, _, htrΩ₀⟩ := smul_one_sub_inv_mul_trace_eq hT hP; refine ⟨?_, ?_⟩
  · rw [buresWasserstein_dualCandidate_eq hΩ₀ hγ hP, h2, htrΩ₀, h1, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : γ - hT.eigenvalues i ≠ 0 := (sub_pos.mpr (hinv_lt i)).ne'; field_simp [hne]; ring
  · let P := γ • (1 : Matrix ι ι ℝ) - T
    have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
    have hPT : (buresWassersteinDualCandidate Ω₀ T γ * T).trace =
        γ * (buresWassersteinDualCandidate Ω₀ T γ).trace - γ ^ 2 * (P⁻¹ * Ω₀).trace := by
      rw [show T = γ • (1 : Matrix ι ι ℝ) - P by simp [P], Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul]; congr 1
      rw [buresWassersteinDualCandidate_def, sub_sub_cancel, Matrix.smul_mul, trace_smul,
        smul_eq_mul, Matrix.mul_assoc (P⁻¹ * Ω₀) P⁻¹ P, nonsing_inv_mul P hdet, Matrix.mul_one]
    have hΩtr : (buresWassersteinDualCandidate Ω₀ T γ).trace = γ ^ 2 * (P⁻¹ * P⁻¹ * Ω₀).trace := by
      simp only [buresWassersteinDualCandidate_def, P, trace_smul, smul_eq_mul]
      rw [trace_mul_comm (_ * Ω₀), Matrix.mul_assoc]
    rw [hPT, hΩtr, h2, h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : γ - hT.eigenvalues i ≠ 0 := (sub_pos.mpr (hinv_lt i)).ne'; field_simp [hne]; ring

private lemma dualObj_eq_trace_of_bw_eq {Ω₀ T : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef)
    (hT : T.IsHermitian) (ρ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef)
    (hbw : buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀ = ρ) :
    buresWassersteinDualObj Ω₀ T ρ γ = (buresWassersteinDualCandidate Ω₀ T γ * T).trace := by
  obtain ⟨hbw_s, hpr_s⟩ := buresWasserstein_dualCandidate_spectral hΩ₀ hT hγ hP
  obtain ⟨hinv_lt, _⟩ := smul_one_sub_inv_eq_spectral hT hP
  rw [buresWassersteinDualObj_eq_spectral hT ρ hP, hpr_s, ← hbw, hbw_s, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : γ - hT.eigenvalues i ≠ 0 := (sub_pos.mpr (hinv_lt i)).ne'; field_simp [hne]; ring

/-- **Explicit derivative of the dual objective**: whenever `0 ≤ γ` and `(γ • 1 - T).PosDef`,
`HasDerivAt (buresWassersteinDualObj Ω₀ T ρ)
(ρ - buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀) γ`. -/
theorem hasDerivAt_buresWassersteinDualObj {Ω₀ T : Matrix ι ι ℝ}
    (hΩ₀ : Ω₀.PosSemidef) (hT : T.IsHermitian) (ρ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hP : (γ • (1 : Matrix ι ι ℝ) - T).PosDef) :
    HasDerivAt (buresWassersteinDualObj Ω₀ T ρ)
      (ρ - buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀) γ := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have hfn : buresWassersteinDualObj Ω₀ T ρ = fun s ↦ s * ρ := by
      ext s; simp [buresWassersteinDualObj_def, show Ω₀ = 0 from Subsingleton.elim _ _]
    have hbw0 : buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀ = 0 := by
      rw [buresWasserstein_eq_trace_sub]; simp [Matrix.trace]
    rw [hfn, hbw0, sub_zero]; simpa only [one_mul] using (hasDerivAt_id' γ).mul_const ρ
  · let U := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
    let c : ι → ℝ := fun i ↦ (Uᵀ * Ω₀ * U) i i; let μ := hT.eigenvalues
    let g : ℝ → ℝ := fun s ↦ s * ρ + ∑ i, c i * (s * μ i / (s - μ i))
    have hmax_lt : hT.maxEigenvalue < γ := (posDef_smul_one_sub_iff_maxEigenvalue_lt hT γ).mp hP
    have hterm (i : ι) : HasDerivAt (fun s : ℝ ↦ c i * (s * μ i / (s - μ i)))
        (-c i * (μ i / (γ - μ i)) ^ 2) γ := by
      have hne_i : γ - μ i ≠ 0 :=
        (sub_pos.mpr ((hT.eigenvalues_le_maxEigenvalue i).trans_lt hmax_lt)).ne'
      refine ((((hasDerivAt_id' γ).mul_const (μ i)).div
        ((hasDerivAt_id' γ).sub_const (μ i)) hne_i).const_mul (c i)).congr_deriv ?_
      field_simp [hne_i]; ring
    have hg : HasDerivAt g (ρ - ∑ i, c i * (μ i / (γ - μ i)) ^ 2) γ := by
      convert ((hasDerivAt_id' γ).mul_const ρ).add
        (HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i) using 1
      · ext s; simp [g]
      · simp [sub_eq_add_neg, Finset.sum_neg_distrib]
    rw [(buresWasserstein_dualCandidate_spectral hΩ₀ hT hγ hP).1]
    exact hg.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hmax_lt] with s hs
      exact buresWassersteinDualObj_eq_spectral hT ρ
        ((posDef_smul_one_sub_iff_maxEigenvalue_lt hT s).mpr hs))

/-- **Convexity of the dual objective** on `{γ | 0 < γ ∧ (γ • 1 - T).PosDef}`. -/
theorem convexOn_buresWassersteinDualObj {Ω₀ T : Matrix ι ι ℝ}
    (hΩ₀ : Ω₀.PosSemidef) (hT : T.IsHermitian) (ρ : ℝ) :
    ConvexOn ℝ {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef}
      (buresWassersteinDualObj Ω₀ T ρ) := by
  have hconv : Convex ℝ {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef} := by
    intro γ₁ h₁ γ₂ h₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simpa using h₂
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · obtain rfl : a = 1 := by linarith
        simpa using h₁
      · refine ⟨add_pos (mul_pos ha0 h₁.1) (mul_pos hb0 h₂.1), ?_⟩
        rw [show (a • γ₁ + b • γ₂) • (1 : Matrix ι ι ℝ) - T =
            a • (γ₁ • (1 : Matrix ι ι ℝ) - T) + b • (γ₂ • (1 : Matrix ι ι ℝ) - T) by
          simp only [smul_eq_mul, sub_eq_add_neg, smul_add, smul_neg, smul_smul]
          rw [add_add_add_comm, ← add_smul, ← neg_add, ← add_smul, hab, one_smul]]
        exact (h₁.2.smul ha0).add (h₂.2.smul hb0)
  refine ⟨hconv, fun γ₁ h₁ γ₂ h₂ a b ha hb hab ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp [buresWassersteinDualObj_def, show Ω₀ = 0 from Subsingleton.elim _ _]
    ring_nf; exact le_rfl
  · let U := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
    let c : ι → ℝ := fun i ↦ (Uᵀ * Ω₀ * U) i i; let μ := hT.eigenvalues
    have hc : ∀ i, 0 ≤ c i := fun i ↦
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using
        hΩ₀.conjTranspose_mul_mul_same U : (Uᵀ * Ω₀ * U).PosSemidef).diag_nonneg
    have hP12 := hconv h₁ h₂ ha hb hab
    rw [buresWassersteinDualObj_eq_spectral hT ρ h₁.2,
      buresWassersteinDualObj_eq_spectral hT ρ h₂.2,
      buresWassersteinDualObj_eq_spectral hT ρ hP12.2]
    have hlt_eig {s : ℝ} (hs : (s • (1 : Matrix ι ι ℝ) - T).PosDef) (i : ι) : μ i < s :=
      (hT.eigenvalues_le_maxEigenvalue i).trans_lt
        ((posDef_smul_one_sub_iff_maxEigenvalue_lt hT _).mp hs)
    have hterm_le (i : ι) :
        c i * ((a • γ₁ + b • γ₂) * μ i / ((a • γ₁ + b • γ₂) - μ i)) ≤
          a * (c i * (γ₁ * μ i / (γ₁ - μ i))) + b * (c i * (γ₂ * μ i / (γ₂ - μ i))) := by
      have h1 : 0 < γ₁ - μ i := sub_pos.mpr (hlt_eig h₁.2 i)
      have h2 : 0 < γ₂ - μ i := sub_pos.mpr (hlt_eig h₂.2 i)
      have h12 : 0 < a • γ₁ + b • γ₂ - μ i := sub_pos.mpr (hlt_eig hP12.2 i)
      have hinv : (a • γ₁ + b • γ₂ - μ i)⁻¹ ≤ a * (γ₁ - μ i)⁻¹ + b * (γ₂ - μ i)⁻¹ := by
        have hsum : a * (γ₁ - μ i) + b * (γ₂ - μ i) = a • γ₁ + b • γ₂ - μ i := by
          simp only [smul_eq_mul]; linear_combination -μ i * hab
        have hpos : 0 < a * (γ₁ - μ i) + b * (γ₂ - μ i) := hsum.symm ▸ h12
        rw [← hsum, inv_eq_one_div, div_le_iff₀ hpos]
        have hnn : 0 ≤ a * b * ((γ₁ - μ i) - (γ₂ - μ i)) ^ 2 / ((γ₁ - μ i) * (γ₂ - μ i)) := by
          positivity
        have hid : (a * (γ₁ - μ i)⁻¹ + b * (γ₂ - μ i)⁻¹) * (a * (γ₁ - μ i) + b * (γ₂ - μ i)) -
            (a + b) ^ 2 = a * b * ((γ₁ - μ i) - (γ₂ - μ i)) ^ 2 / ((γ₁ - μ i) * (γ₂ - μ i)) := by
          field_simp [h1.ne', h2.ne']; ring
        rw [hab, one_pow] at hid; linarith
      have hdec (s : ℝ) (hs : s - μ i ≠ 0) :
          s * μ i / (s - μ i) = μ i + μ i ^ 2 * (s - μ i)⁻¹ := by field_simp [hs]; ring
      rw [hdec _ h1.ne', hdec _ h2.ne', hdec _ h12.ne']
      have hmul := mul_le_mul_of_nonneg_left hinv (mul_nonneg (hc i) (sq_nonneg (μ i)))
      have hlin : c i * μ i = a * (c i * μ i) + b * (c i * μ i) := by
        linear_combination -(c i * μ i) * hab
      linarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_le i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul] at hsum_le ⊢; linarith

omit [Fintype ι] in
private lemma dualFeasible_nonempty [Finite ι] (T : Matrix ι ι ℝ) (hT : T.IsHermitian) :
    {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef}.Nonempty := by
  have := Fintype.ofFinite ι; classical
  rcases isEmpty_or_nonempty ι with hemp | hne
  · exact ⟨1, one_pos, ⟨(isHermitian_one.smul (rfl : star (1 : ℝ) = 1)).sub hT,
      fun x hx ↦ (hx (Finsupp.ext fun i ↦ IsEmpty.elim hemp i)).elim⟩⟩
  · exact ⟨max 0 hT.maxEigenvalue + 1, by positivity,
      (posDef_smul_one_sub_iff_maxEigenvalue_lt hT _).mpr
        (by linarith [le_max_right (0 : ℝ) hT.maxEigenvalue])⟩

omit [DecidableEq ι] in
private lemma dual_spectral_tendsto_zero (c μ : ι → ℝ) :
    Tendsto (fun γ : ℝ ↦ ∑ i, c i * (μ i / (γ - μ i)) ^ 2) atTop (𝓝 0) := by
  have hterm (i : ι) : Tendsto (fun γ : ℝ ↦ c i * (μ i / (γ - μ i)) ^ 2) atTop (𝓝 0) := by
    have hden : Tendsto (fun γ : ℝ ↦ γ - μ i) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_id.atTop_add (tendsto_const_nhds (x := -μ i))
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.div_atTop hden).pow 2)
  simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i

omit [DecidableEq ι] in
private lemma dual_reach_of_eigen_pos {c μ : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    {i₀ : ι} {γ₀ ρ : ℝ} (hγ₀ : 0 < γ₀) (hμi : μ i₀ = γ₀) (hci : 0 < c i₀) (hρ : 0 < ρ) :
    let δ : ℝ := min 1 (γ₀ * Real.sqrt (c i₀ / ρ) / 2)
    0 < δ ∧ ρ ≤ ∑ i, c i * (μ i / ((γ₀ + δ) - μ i)) ^ 2 := by
  intro δ; have hδ : 0 < δ := lt_min one_pos (by positivity); refine ⟨hδ, ?_⟩
  have hterm : ρ ≤ c i₀ * (μ i₀ / ((γ₀ + δ) - μ i₀)) ^ 2 := by
    rw [hμi, add_sub_cancel_left]
    have hsq : δ ^ 2 ≤ γ₀ ^ 2 * (c i₀ / ρ) / 4 := by
      have h1 := pow_le_pow_left₀ hδ.le (min_le_right _ _ : δ ≤ _) 2
      rw [div_pow, mul_pow, Real.sq_sqrt (div_nonneg hci.le hρ.le)] at h1; linarith
    have hdiv : 4 * ρ ≤ c i₀ * (γ₀ / δ) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hδ)]
      calc 4 * ρ * δ ^ 2 ≤ 4 * ρ * (γ₀ ^ 2 * (c i₀ / ρ) / 4) := by gcongr
        _ = c i₀ * γ₀ ^ 2 := by field_simp [hρ.ne']
    linarith
  exact hterm.trans <| Finset.single_le_sum (f := fun j ↦ c j * (μ j / ((γ₀ + δ) - μ j)) ^ 2)
    (fun j _ ↦ mul_nonneg (hc j) (sq_nonneg _)) (Finset.mem_univ i₀)

private lemma exists_gamma_eq_of_reach [Nonempty ι] {T : Matrix ι ι ℝ} (hT : T.IsHermitian)
    (c : ι → ℝ) {γ₀ a b ρ : ℝ} (hmax_le : hT.maxEigenvalue ≤ γ₀) (ha : γ₀ < a) (hb : γ₀ < b)
    (hfa : ρ ≤ ∑ i, c i * (hT.eigenvalues i / (a - hT.eigenvalues i)) ^ 2)
    (hfb : ∑ i, c i * (hT.eigenvalues i / (b - hT.eigenvalues i)) ^ 2 < ρ) :
    ∃ γopt : ℝ, γ₀ < γopt ∧
      ∑ i, c i * (hT.eigenvalues i / (γopt - hT.eigenvalues i)) ^ 2 = ρ := by
  let f : ℝ → ℝ := fun γ ↦ ∑ i, c i * (hT.eigenvalues i / (γ - hT.eigenvalues i)) ^ 2
  have hne (i : ι) : ∀ γ ∈ Icc (min a b) (max a b), γ - hT.eigenvalues i ≠ 0 := fun γ hγ ↦
    (sub_pos.mpr ((hT.eigenvalues_le_maxEigenvalue i).trans_lt
      (hmax_le.trans_lt ((lt_min ha hb).trans_le hγ.1)))).ne'
  have hf_cont : ContinuousOn f (Icc (min a b) (max a b)) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul <| ContinuousOn.pow
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const) (hne i)) 2
  obtain ⟨γopt, hmem, heq⟩ : ∃ γopt ∈ Icc (min a b) (max a b), f γopt = ρ := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab] at hf_cont ⊢
      exact intermediate_value_Icc' hab hf_cont ⟨hfb.le, hfa⟩
    · rw [min_eq_right hba, max_eq_left hba] at hf_cont ⊢
      exact intermediate_value_Icc hba hf_cont ⟨hfb.le, hfa⟩
  exact ⟨γopt, (lt_min ha hb).trans_le hmem.1, heq⟩

private lemma exists_primal_attain_and_inf_le_trace_of_pos {Ω₀ T : Matrix ι ι ℝ}
    (hΩ₀ : Ω₀.PosSemidef) (hT : T.IsHermitian) [Nonempty ι] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Ωopt ∈ buresWassersteinBall Ω₀ ρ,
      sInf (buresWassersteinDualObj Ω₀ T ρ ''
        {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef}) ≤ (Ωopt * T).trace := by
  let U := (hT.eigenvectorUnitary : Matrix ι ι ℝ); let M := Uᵀ * Ω₀ * U
  let c : ι → ℝ := fun i ↦ M i i; let μ := hT.eigenvalues; let γ₀ := max 0 hT.maxEigenvalue
  have hM_psd : M.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hΩ₀.conjTranspose_mul_mul_same U
  have hc : ∀ i, 0 ≤ c i := fun i ↦ hM_psd.diag_nonneg
  obtain ⟨hUtU, hUU, hTspec⟩ := real_spectral_diag_of_isHermitian hT
  let f : ℝ → ℝ := fun γ ↦ ∑ i, c i * (μ i / (γ - μ i)) ^ 2
  have hfeas_iff (γ : ℝ) :
      γ ∈ {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef} ↔ γ₀ < γ := by
    rw [Set.mem_ofPred_eq, posDef_smul_one_sub_iff_maxEigenvalue_lt hT, max_lt_iff]
  have hf_eq {γ : ℝ} (hγ : γ₀ < γ) :
      buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀ = f γ :=
    (buresWasserstein_dualCandidate_spectral hΩ₀ hT ((le_max_left _ _).trans hγ.le)
      ((hfeas_iff γ).mpr hγ).2).1
  obtain ⟨b, hb_gt, hfb_lt⟩ : ∃ b, γ₀ < b ∧ f b < ρ :=
    ((dual_spectral_tendsto_zero c μ).eventually (gt_mem_nhds hρ)).and
      (eventually_gt_atTop γ₀) |>.exists.elim fun b ⟨h1, h2⟩ ↦ ⟨b, h2, h1⟩
  by_cases hreach : ∃ a, γ₀ < a ∧ ρ ≤ f a
  · obtain ⟨a, ha_gt, hfa_ge⟩ := hreach
    obtain ⟨γopt, hγopt_gt, hγopt_eq⟩ :=
      exists_gamma_eq_of_reach hT c (le_max_right _ _) ha_gt hb_gt hfa_ge hfb_lt
    have hγopt_feas := (hfeas_iff γopt).mpr hγopt_gt
    let Ωopt := buresWassersteinDualCandidate Ω₀ T γopt
    have hbw : buresWasserstein Ωopt Ω₀ = ρ := (hf_eq hγopt_gt).trans hγopt_eq
    have hmem : Ωopt ∈ buresWassersteinBall Ω₀ ρ :=
      mem_buresWassersteinBall_iff.mpr
        ⟨posSemidef_buresWassersteinDualCandidate hΩ₀ hγopt_feas.2, hbw.le⟩
    have hobj_pr := dualObj_eq_trace_of_bw_eq hΩ₀ hT ρ hγopt_feas.1.le hγopt_feas.2 hbw
    refine ⟨Ωopt, hmem, hobj_pr ▸ csInf_le ⟨(Ωopt * T).trace, fun _ ⟨γ, hγ, hy⟩ ↦
      hy ▸ trace_mul_le_buresWassersteinDualObj hΩ₀ hγ.1.le hmem hγ.2⟩ ⟨γopt, hγopt_feas, rfl⟩⟩
  · push Not at hreach
    have hc_zero : ∀ i, 0 < γ₀ → μ i = γ₀ → c i = 0 := fun i hγ₀_pos hμi ↦ by
      by_contra hci
      have ⟨hδ, hbound⟩ := dual_reach_of_eigen_pos hc hγ₀_pos hμi
        (lt_of_le_of_ne (hc i) (Ne.symm hci)) hρ
      exact (hreach (γ₀ + _) (lt_add_of_pos_right γ₀ hδ)).not_ge hbound
    have hM_zero : ∀ i j, 0 < γ₀ → (μ i = γ₀ ∨ μ j = γ₀) → M i j = 0 := fun i j hγ₀_pos hij ↦ by
      rcases hij with hi | hj
      · exact (posSemidef_zero_row_col_of_diag_zero hM_psd (hc_zero i hγ₀_pos hi)).1 j
      · exact (posSemidef_zero_row_col_of_diag_zero hM_psd (hc_zero j hγ₀_pos hj)).2 i
    let w : ι → ℝ := fun i ↦ if μ i < γ₀ then γ₀ / (γ₀ - μ i) else if γ₀ = 0 then 1 else 0
    let Ω_base : Matrix ι ι ℝ := U * (diagonal w * M * diagonal w) * Uᵀ
    have hΩ_base_psd : Ω_base.PosSemidef := by
      have h1 : (diagonal w * M * diagonal w).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial, diagonal_transpose] using
          hM_psd.mul_mul_conjTranspose_same (diagonal w)
      simpa only [Ω_base, conjTranspose_eq_transpose_of_trivial] using
        h1.mul_mul_conjTranspose_same U
    have hlim_cand :
        Tendsto (fun γ ↦ buresWassersteinDualCandidate Ω₀ T γ) (𝓝[>] γ₀) (𝓝 Ω_base) := by
      have hdiag_lim : Tendsto (fun γ ↦ diagonal (fun i ↦ γ / (γ - μ i)) * M *
          diagonal (fun i ↦ γ / (γ - μ i))) (𝓝[>] γ₀) (𝓝 (diagonal w * M * diagonal w)) := by
        refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ ?_
        have hentry (d : ι → ℝ) : (diagonal d * M * diagonal d) k l = d k * M k l * d l := by
          simp [Matrix.mul_apply, diagonal]
        simp_rw [hentry]; by_cases hM0 : M k l = 0
        · simp [hM0]
        · have hw_lim : ∀ r, (μ r = γ₀ → 0 < γ₀ → False) →
              Tendsto (fun γ ↦ γ / (γ - μ r)) (𝓝[>] γ₀) (𝓝 (w r)) := fun r hbad ↦ by
            have hle : μ r ≤ γ₀ := (hT.eigenvalues_le_maxEigenvalue r).trans (le_max_right _ _)
            rcases eq_or_lt_of_le hle with hEq | hLt
            · rcases eq_or_lt_of_le (le_max_left (0 : ℝ) hT.maxEigenvalue) with hγ0 | hγpos
              · have hγ₀_0 : γ₀ = 0 := hγ0.symm; have hr0 : μ r = 0 := hEq.trans hγ₀_0
                rw [show w r = 1 by simp [w, hγ₀_0, hr0]]
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [self_mem_nhdsWithin] with γ hγ
                simp [hr0, div_self (show γ ≠ 0 from hγ₀_0 ▸ (Set.mem_Ioi.mp hγ).ne')]
              · exact (hbad hEq hγpos).elim
            · rw [show w r = γ₀ / (γ₀ - μ r) from ite_eq_left_iff.mpr fun h ↦ absurd hLt h]
              exact (continuousAt_id.div (continuousAt_id.sub continuousAt_const)
                (sub_pos.mpr hLt).ne').tendsto.mono_left nhdsWithin_le_nhds
          exact ((hw_lim k fun hk hpos ↦ hM0 (hM_zero k l hpos (Or.inl hk))).mul_const
            (M k l)).mul (hw_lim l fun hl hpos ↦ hM0 (hM_zero k l hpos (Or.inr hl)))
      have hU_cont : Continuous (fun X : Matrix ι ι ℝ ↦ U * X * Uᵀ) :=
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
      refine (hU_cont.continuousAt.tendsto.comp hdiag_lim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      obtain ⟨_, hinv⟩ := smul_one_sub_inv_eq_spectral hT ((hfeas_iff γ).mpr hγ).2
      rw [buresWassersteinDualCandidate_def, hinv]
      have hsd : γ • diagonal (fun i ↦ (γ - μ i)⁻¹) = diagonal (fun i ↦ γ / (γ - μ i)) := by
        ext i j; simp [diagonal, div_eq_mul_inv]
      simp only [Function.comp_apply, ← hsd, M, U, μ, pow_two, ← smul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
    have hbw_lim : Tendsto (fun γ ↦ buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀)
        (𝓝[>] γ₀) (𝓝 (buresWasserstein Ω_base Ω₀)) :=
      ((continuousOn_buresWasserstein_left hΩ₀).continuousWithinAt hΩ_base_psd).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_cand <| by
          filter_upwards [self_mem_nhdsWithin] with γ hγ
          exact posSemidef_buresWassersteinDualCandidate hΩ₀ ((hfeas_iff γ).mpr hγ).2)
    have hbw_base_le : buresWasserstein Ω_base Ω₀ ≤ ρ := le_of_tendsto hbw_lim <| by
      filter_upwards [self_mem_nhdsWithin] with γ hγ; rw [hf_eq hγ]; exact (hreach γ hγ).le
    have htr_lim : Tendsto (fun γ ↦ (buresWassersteinDualCandidate Ω₀ T γ * T).trace)
        (𝓝[>] γ₀) (𝓝 ((Ω_base * T).trace)) :=
      (((continuous_finsetSum _ fun i _ ↦ continuous_apply_apply i i).comp
        (continuous_id.matrix_mul continuous_const)).continuousAt.tendsto).comp hlim_cand
    have hobj_lim : Tendsto (fun γ ↦ buresWassersteinDualObj Ω₀ T ρ γ) (𝓝[>] γ₀)
        (𝓝 ((Ω_base * T).trace + γ₀ * (ρ - buresWasserstein Ω_base Ω₀))) := by
      refine (htr_lim.add (continuousWithinAt_id.tendsto.mul
        (tendsto_const_nhds.sub hbw_lim))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hP := ((hfeas_iff γ).mpr hγ).2
      obtain ⟨hbw_s, hpr_s⟩ := buresWasserstein_dualCandidate_spectral hΩ₀ hT
        ((le_max_left _ _).trans hγ.le) hP
      rw [buresWassersteinDualObj_eq_spectral hT ρ hP, hpr_s, hbw_s, mul_sub, Finset.mul_sum]
      have hdiff : ∑ i, c i * (γ ^ 2 * μ i / (γ - μ i) ^ 2) -
          ∑ i, γ * (c i * (μ i / (γ - μ i)) ^ 2) = ∑ i, c i * (γ * μ i / (γ - μ i)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : γ - μ i ≠ 0 := (sub_pos.mpr ((hT.eigenvalues_le_maxEigenvalue i).trans_lt
          ((le_max_right _ _).trans_lt hγ))).ne'
        field_simp [hne]
      dsimp only [id]; linarith
    have hbase_mem : Ω_base ∈ buresWassersteinBall Ω₀ ρ :=
      mem_buresWassersteinBall_iff.mpr ⟨hΩ_base_psd, hbw_base_le⟩
    rcases eq_or_lt_of_le (le_max_left (0 : ℝ) hT.maxEigenvalue) with hγ₀_zero | hγ₀_pos
    · refine ⟨Ω_base, hbase_mem, ?_⟩
      have hγ₀_eq : γ₀ = 0 := hγ₀_zero.symm
      rw [hγ₀_eq, zero_mul, add_zero] at hobj_lim
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hobj_lim (by
        filter_upwards [self_mem_nhdsWithin] with γ hγ
        exact csInf_le ⟨(Ω_base * T).trace, fun _ ⟨γ', hγ', hy'⟩ ↦ hy' ▸
          trace_mul_le_buresWassersteinDualObj hΩ₀ hγ'.1.le hbase_mem hγ'.2⟩
          ⟨γ, (hfeas_iff γ).mpr (hγ₀_eq.symm ▸ Set.mem_Ioi.mp hγ), rfl⟩)
    · obtain ⟨i₀, hi₀⟩ := hT.isGreatest_range_eigenvalues_maxEigenvalue.1
      have hmax_nonneg : 0 ≤ hT.maxEigenvalue :=
        ((lt_max_iff.mp hγ₀_pos).resolve_left (lt_irrefl 0)).le
      have hμi₀ : μ i₀ = γ₀ := hi₀.trans (max_eq_right hmax_nonneg).symm
      let u : ι → ℝ := fun k ↦ U k i₀
      have hu_norm : u ⬝ᵥ u = 1 := by
        simpa only [u, dotProduct, Matrix.mul_apply, transpose_apply, one_apply_eq] using
          congrFun (congrFun hUtU i₀) i₀
      have hUtu : Uᵀ *ᵥ u = Pi.single i₀ (1 : ℝ) := by
        ext k; simp only [mulVec, dotProduct, u, Pi.single_apply]
        change (Uᵀ * U) k i₀ = if k = i₀ then 1 else 0; rw [hUtU, Matrix.one_apply]
      have hTu : T *ᵥ u = γ₀ • u := by
        have h1 : T *ᵥ u = U *ᵥ (diagonal μ *ᵥ Pi.single i₀ (1 : ℝ)) := by
          rw [show T = U * diagonal μ * Uᵀ from hTspec, ← mulVec_mulVec, ← mulVec_mulVec, hUtu]
        have h2 : diagonal μ *ᵥ Pi.single i₀ (1 : ℝ) = γ₀ • Pi.single i₀ (1 : ℝ) := by
          ext k; by_cases hk : k = i₀ <;> simp [hk, hμi₀]
        rw [h1, h2, mulVec_smul, ← hUtu, mulVec_mulVec, hUU, one_mulVec]
      have hΩ₀u : Ω₀ *ᵥ u = 0 := by
        have hΩ₀_eq : Ω₀ = U * M * Uᵀ := by
          simp only [M, Matrix.mul_assoc]; rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc, hUU,
            Matrix.one_mul]
        have hM_col : M *ᵥ Pi.single i₀ (1 : ℝ) = 0 := by
          ext k; simp [mulVec, dotProduct, Pi.single_apply,
            (posSemidef_zero_row_col_of_diag_zero hM_psd (hc_zero i₀ hγ₀_pos hμi₀)).2 k]
        rw [hΩ₀_eq, ← mulVec_mulVec, ← mulVec_mulVec, hUtu, hM_col, mulVec_zero]
      have hsqrtΩ₀u : CFC.sqrt Ω₀ *ᵥ u = 0 := dotProduct_star_self_eq_zero.mp <| by
        have htr : (CFC.sqrt Ω₀)ᵀ = CFC.sqrt Ω₀ := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ω₀)).isHermitian.eq
        have hsq0 : (CFC.sqrt Ω₀ *ᵥ u) ⬝ᵥ (CFC.sqrt Ω₀ *ᵥ u) = 0 := calc
          (CFC.sqrt Ω₀ *ᵥ u) ⬝ᵥ (CFC.sqrt Ω₀ *ᵥ u)
              = ((CFC.sqrt Ω₀)ᵀ *ᵥ u) ⬝ᵥ (CFC.sqrt Ω₀ *ᵥ u) := by rw [htr]
          _ = (u ᵥ* CFC.sqrt Ω₀) ⬝ᵥ (CFC.sqrt Ω₀ *ᵥ u) := by rw [mulVec_transpose]
          _ = u ⬝ᵥ (CFC.sqrt Ω₀ *ᵥ (CFC.sqrt Ω₀ *ᵥ u)) := (dotProduct_mulVec _ _ _).symm
          _ = u ⬝ᵥ (CFC.sqrt Ω₀ * CFC.sqrt Ω₀) *ᵥ u := by rw [mulVec_mulVec]
          _ = u ⬝ᵥ Ω₀ *ᵥ u := by rw [CFC.sqrt_mul_sqrt_self Ω₀ hΩ₀.nonneg]
          _ = 0 := by rw [hΩ₀u, dotProduct_zero]
        simpa only [star_trivial] using hsq0
      let t := ρ - buresWasserstein Ω_base Ω₀
      let R1 : Matrix ι Unit ℝ := of fun i _ ↦ u i
      have hrank1_psd : (vecMulVec u u).PosSemidef := by
        rw [show vecMulVec u u = R1 * R1ᵀ by
          ext a b; simp [R1, Matrix.mul_apply, vecMulVec_apply]]
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_self_mul_conjTranspose R1
      let Ω_sol := Ω_base + t • vecMulVec u u
      have hΩ_sol_psd : Ω_sol.PosSemidef :=
        hΩ_base_psd.add (hrank1_psd.smul (sub_nonneg.mpr hbw_base_le))
      have hmid_eq : CFC.sqrt Ω₀ * Ω_sol * CFC.sqrt Ω₀ = CFC.sqrt Ω₀ * Ω_base * CFC.sqrt Ω₀ := by
        have hzero : CFC.sqrt Ω₀ * vecMulVec u u * CFC.sqrt Ω₀ = 0 := by
          have h1 (k b : ι) : (CFC.sqrt Ω₀ * vecMulVec u u) k b = 0 := by
            rw [Matrix.mul_apply]; simp_rw [vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul]
            rw [show ∑ x, CFC.sqrt Ω₀ k x * u x = (CFC.sqrt Ω₀ *ᵥ u) k from rfl,
              hsqrtΩ₀u, Pi.zero_apply, zero_mul]
          ext a b; rw [Matrix.mul_apply]; simp [h1]
        simp only [Ω_sol, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hzero,
          smul_zero, add_zero]
      have hbw_sol : buresWasserstein Ω_sol Ω₀ = ρ := by
        have htr_u : (vecMulVec u u).trace = 1 := by
          simpa only [trace, diag_apply, vecMulVec_apply, dotProduct] using hu_norm
        have htr_sol : Ω_sol.trace = Ω_base.trace + t := by simp [Ω_sol, htr_u]
        have hmid_tr : (CFC.sqrt (CFC.sqrt Ω₀ * Ω_sol * CFC.sqrt Ω₀)).trace =
            (CFC.sqrt (CFC.sqrt Ω₀ * Ω_base * CFC.sqrt Ω₀)).trace := by rw [hmid_eq]
        linarith [buresWasserstein_eq_trace_sub Ω_sol Ω₀,
          buresWasserstein_eq_trace_sub Ω_base Ω₀]
      have htr_sol_T : (Ω_sol * T).trace =
          (Ω_base * T).trace + γ₀ * (ρ - buresWasserstein Ω_base Ω₀) := by
        have htr_r1 : (vecMulVec u u * T).trace = γ₀ := by
          have h1 : (vecMulVec u u * T).trace = u ⬝ᵥ T *ᵥ u := by
            simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
          rw [h1, hTu, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
        simp only [Ω_sol, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul,
          htr_r1, t]; ring
      have hsol_mem : Ω_sol ∈ buresWassersteinBall Ω₀ ρ :=
        mem_buresWassersteinBall_iff.mpr ⟨hΩ_sol_psd, hbw_sol.le⟩
      refine ⟨Ω_sol, hsol_mem, ?_⟩; rw [htr_sol_T]
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hobj_lim (by
        filter_upwards [self_mem_nhdsWithin] with γ hγ
        exact csInf_le ⟨(Ω_sol * T).trace, fun _ ⟨γ', hγ', hy'⟩ ↦ hy' ▸
          trace_mul_le_buresWassersteinDualObj hΩ₀ hγ'.1.le hsol_mem hγ'.2⟩
          ⟨γ, (hfeas_iff γ).mpr hγ, rfl⟩)

/-- **Primal attainment and support-function strong duality**: for every positive semidefinite
`Ω₀`, Hermitian `T`, and `ρ ≥ 0`, `sSup ((fun Ω ↦ (Ω * T).trace) '' buresWassersteinBall Ω₀ ρ)`
equals `sInf (buresWassersteinDualObj Ω₀ T ρ '' {γ | 0 < γ ∧ (γ • 1 - T).PosDef})`. -/
theorem support_buresWassersteinBall {Ω₀ T : Matrix ι ι ℝ}
    (hΩ₀ : Ω₀.PosSemidef) (hT : T.IsHermitian) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun Ω ↦ (Ω * T).trace) '' buresWassersteinBall Ω₀ ρ) =
      sInf (buresWassersteinDualObj Ω₀ T ρ ''
        {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef}) := by
  have hΩ₀_mem : Ω₀ ∈ buresWassersteinBall Ω₀ ρ :=
    mem_buresWassersteinBall_iff.mpr ⟨hΩ₀, by simpa [buresWasserstein_self hΩ₀] using hρ⟩
  have hP_ne : ((fun Ω ↦ (Ω * T).trace) '' buresWassersteinBall Ω₀ ρ).Nonempty :=
    ⟨(Ω₀ * T).trace, Ω₀, hΩ₀_mem, rfl⟩
  have hD_ne : (buresWassersteinDualObj Ω₀ T ρ ''
      {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef}).Nonempty := by
    obtain ⟨γ, hγ⟩ := dualFeasible_nonempty T hT; exact ⟨_, γ, hγ, rfl⟩
  refine le_antisymm (csSup_le hP_ne ?_) ?_
  · rintro _ ⟨Ω, hΩ, rfl⟩
    exact le_csInf hD_ne (by
      rintro _ ⟨γ, hγ, rfl⟩; exact trace_mul_le_buresWassersteinDualObj hΩ₀ hγ.1.le hΩ hγ.2)
  · rcases isEmpty_or_nonempty ι with hemp | hne
    · have hΩ₀0 : Ω₀ = 0 := Subsingleton.elim _ _
      have hsup0 : sSup ((fun Ω ↦ (Ω * T).trace) '' buresWassersteinBall Ω₀ ρ) = 0 :=
        le_antisymm (csSup_le hP_ne (by
          rintro _ ⟨Ω, _, rfl⟩; simp [show Ω = 0 from Subsingleton.elim _ _]))
          (le_csSup ⟨0, fun _ ⟨Ω, _, hy⟩ ↦ hy ▸ by simp [show Ω = 0 from Subsingleton.elim _ _]⟩
            ⟨Ω₀, hΩ₀_mem, by simp [show T = 0 from Subsingleton.elim _ _]⟩)
      rw [hsup0]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; let γ := ε / (ρ + 1)
      have hγ : γ ∈ {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef} :=
        ⟨by positivity, ⟨(isHermitian_one.smul (rfl : star γ = γ)).sub hT,
          fun x hx ↦ (hx (Finsupp.ext fun i ↦ IsEmpty.elim hemp i)).elim⟩⟩
      have hinf_le := csInf_le (s := buresWassersteinDualObj Ω₀ T ρ ''
        {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef})
        ⟨0, fun _ ⟨γ', hγ', hy'⟩ ↦ hy' ▸ by
          rw [buresWassersteinDualObj_def, hΩ₀0]; simp [mul_nonneg hγ'.1.le hρ]⟩ ⟨γ, hγ, rfl⟩
      have hval : buresWassersteinDualObj Ω₀ T ρ γ = γ * ρ := by
        rw [buresWassersteinDualObj_def, hΩ₀0]; simp
      have hle_eps : γ * ρ ≤ ε := by
        dsimp only [γ]; rw [div_mul_eq_mul_div]
        exact div_le_of_le_mul₀ (by positivity) hε.le (by nlinarith)
      linarith
    · rcases eq_or_lt_of_le hρ with rfl | hρ_pos
      · have hsup_ge : (Ω₀ * T).trace ≤
            sSup ((fun Ω ↦ (Ω * T).trace) '' buresWassersteinBall Ω₀ 0) :=
          le_csSup ⟨(Ω₀ * T).trace, fun _ ⟨Ω, hΩ, hy⟩ ↦ hy ▸ by
            rw [buresWassersteinBall_zero hΩ₀] at hΩ; rw [Set.mem_singleton_iff.mp hΩ]⟩
            ⟨Ω₀, (buresWassersteinBall_zero hΩ₀).symm ▸ Set.mem_singleton Ω₀, rfl⟩
        let U := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
        let c : ι → ℝ := fun i ↦ (Uᵀ * Ω₀ * U) i i; let μ := hT.eigenvalues
        have hlim_obj : Tendsto (fun γ ↦ buresWassersteinDualObj Ω₀ T 0 γ) atTop
            (𝓝 ((Ω₀ * T).trace)) := by
          have hev : ∀ᶠ γ in atTop, buresWassersteinDualObj Ω₀ T 0 γ =
              ∑ i, c i * (γ * μ i / (γ - μ i)) := by
            filter_upwards [eventually_gt_atTop (max 0 hT.maxEigenvalue)] with γ hγ
            simpa only [mul_zero, zero_add] using buresWassersteinDualObj_eq_spectral hT 0
              ((posDef_smul_one_sub_iff_maxEigenvalue_lt hT γ).mpr
                (lt_of_le_of_lt (le_max_right _ _) hγ))
          have hterm (i : ι) : Tendsto (fun γ : ℝ ↦ c i * (γ * μ i / (γ - μ i))) atTop
              (𝓝 (c i * μ i)) := by
            have h1 : Tendsto (fun γ : ℝ ↦ (1 : ℝ) - μ i / γ) atTop (𝓝 (1 : ℝ)) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
                (tendsto_const_nhds.div_atTop tendsto_id)
            have hdiv : Tendsto (fun γ : ℝ ↦ μ i / (1 - μ i / γ)) atTop (𝓝 (μ i)) := by
              simpa [Pi.div_def] using (tendsto_const_nhds (x := μ i)).div h1 one_ne_zero
            refine (tendsto_const_nhds.mul hdiv).congr' ?_
            filter_upwards [eventually_gt_atTop (max 0 (μ i))] with γ hγ
            have hγ0 : γ ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hγ).ne'
            have hsub0 : γ - μ i ≠ 0 := (sub_pos.mpr ((le_max_right _ _).trans_lt hγ)).ne'
            field_simp [hγ0, hsub0]
          obtain ⟨γ₁, hγ₁⟩ := dualFeasible_nonempty T hT
          rw [(smul_one_sub_inv_mul_trace_eq hT hγ₁.2).2.2.1]
          exact (tendsto_finsetSum _ fun i _ ↦ hterm i).congr' (hev.mono fun _ h ↦ h.symm)
        have hinf_le : sInf (buresWassersteinDualObj Ω₀ T 0 ''
            {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef}) ≤ (Ω₀ * T).trace := by
          refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_obj ?_
          filter_upwards [eventually_gt_atTop (max 0 hT.maxEigenvalue)] with γ hγ
          have hγF : γ ∈ {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef} :=
            ⟨(le_max_left _ _).trans_lt hγ,
              (posDef_smul_one_sub_iff_maxEigenvalue_lt hT γ).mpr
                ((le_max_right _ _).trans_lt hγ)⟩
          exact csInf_le (s := buresWassersteinDualObj Ω₀ T 0 ''
            {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef})
            ⟨(Ω₀ * T).trace, fun _ ⟨γ', hγ', hy'⟩ ↦ hy' ▸
              trace_mul_le_buresWassersteinDualObj hΩ₀ hγ'.1.le hΩ₀_mem hγ'.2⟩ ⟨γ, hγF, rfl⟩
        exact hinf_le.trans hsup_ge
      · obtain ⟨Ωopt, hΩopt, hinf_le⟩ :=
          exists_primal_attain_and_inf_le_trace_of_pos hΩ₀ hT hρ_pos
        exact hinf_le.trans (le_csSup ⟨buresWassersteinDualObj Ω₀ T ρ
          (dualFeasible_nonempty T hT).some, fun _ ⟨Ω, hΩ, hy⟩ ↦ hy ▸
            trace_mul_le_buresWassersteinDualObj hΩ₀ (dualFeasible_nonempty T hT).some_mem.1.le hΩ
              (dualFeasible_nonempty T hT).some_mem.2⟩ ⟨Ωopt, hΩopt, rfl⟩)

/-- Every Bures–Wasserstein ball with `Ω₀.PosSemidef` and `ρ ≥ 0` attains the maximum of
`Ω ↦ (Ω * T).trace`. -/
theorem exists_isMaxOn_buresWassersteinBall {Ω₀ T : Matrix ι ι ℝ}
    (hΩ₀ : Ω₀.PosSemidef) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ Ωopt ∈ buresWassersteinBall Ω₀ ρ,
      IsMaxOn (fun Ω ↦ (Ω * T).trace) (buresWassersteinBall Ω₀ ρ) Ωopt := by
  have hcont : ContinuousOn (fun Ω : Matrix ι ι ℝ ↦ (Ω * T).trace) (buresWassersteinBall Ω₀ ρ) :=
    ((continuous_finsetSum _ fun i _ ↦ continuous_apply_apply i i).comp
      (continuous_id.matrix_mul continuous_const)).continuousOn
  exact (isCompact_buresWassersteinBall hΩ₀ ρ).exists_isMaxOn
    ((buresWassersteinBall_nonempty_iff hΩ₀).mpr hρ) hcont

/-- **Interior existence and uniqueness of optimal dual multiplier `γ⋆` and primal maximizer
`Ω⋆`**: when `Nonempty ι`, `0 < ρ`, `0 < hT.maxEigenvalue`, and `Ω₀` is positive on some
`hT.maxEigenvalue`-eigenvector of `T`, there exist a unique dual minimizer `γ⋆` and a unique
primal maximizer `Ω⋆ = (γ⋆) ^ 2 • ((γ⋆ • 1 - T)⁻¹ * Ω₀ * (γ⋆ • 1 - T)⁻¹)`. -/
theorem existsUnique_interior_buresWassersteinDual_and_primal [Nonempty ι]
    {Ω₀ T : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) (hT : T.IsHermitian) {ρ : ℝ} (hρ : 0 < ρ)
    (hmax_pos : 0 < hT.maxEigenvalue)
    (hmax_nonvan : ∃ v : ι → ℝ, T *ᵥ v = hT.maxEigenvalue • v ∧ 0 < v ⬝ᵥ Ω₀ *ᵥ v) :
    let F := {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef}
    (∃! γopt : ℝ, γopt ∈ F ∧ IsMinOn (buresWassersteinDualObj Ω₀ T ρ) F γopt) ∧
      (∃! Ωopt : Matrix ι ι ℝ, Ωopt ∈ buresWassersteinBall Ω₀ ρ ∧
        IsMaxOn (fun Ω ↦ (Ω * T).trace) (buresWassersteinBall Ω₀ ρ) Ωopt) ∧
      ∀ γopt ∈ F, IsMinOn (buresWassersteinDualObj Ω₀ T ρ) F γopt →
        buresWassersteinDualCandidate Ω₀ T γopt ∈ buresWassersteinBall Ω₀ ρ ∧
          buresWasserstein (buresWassersteinDualCandidate Ω₀ T γopt) Ω₀ = ρ ∧
          (buresWassersteinDualCandidate Ω₀ T γopt * T).trace =
            buresWassersteinDualObj Ω₀ T ρ γopt ∧
          IsMaxOn (fun Ω ↦ (Ω * T).trace) (buresWassersteinBall Ω₀ ρ)
            (buresWassersteinDualCandidate Ω₀ T γopt) := by
  intro F; let U := (hT.eigenvectorUnitary : Matrix ι ι ℝ); let M := Uᵀ * Ω₀ * U
  let c : ι → ℝ := fun i ↦ M i i; let μ := hT.eigenvalues; let γ₀ := hT.maxEigenvalue
  have hM_psd : M.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hΩ₀.conjTranspose_mul_mul_same U
  have hc : ∀ i, 0 ≤ c i := fun i ↦ hM_psd.diag_nonneg
  obtain ⟨hUtU, hUU, hTspec⟩ := real_spectral_diag_of_isHermitian hT
  have hF_iff (γ : ℝ) : γ ∈ F ↔ γ₀ < γ := by
    rw [Set.mem_ofPred_eq, posDef_smul_one_sub_iff_maxEigenvalue_lt hT]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmax_pos.trans h, h⟩⟩
  obtain ⟨v, hTv, hvΩ⟩ := hmax_nonvan
  obtain ⟨i₀, hi₀_eq, hci₀_pos⟩ : ∃ i₀ : ι, μ i₀ = γ₀ ∧ 0 < c i₀ := by
    by_contra! hall; let w : ι → ℝ := Uᵀ *ᵥ v
    have hdiag_w : diagonal μ *ᵥ w = γ₀ • w := by
      have h1 : T *ᵥ v = U *ᵥ (diagonal μ *ᵥ w) := by
        rw [show T = U * diagonal μ * Uᵀ from hTspec, ← mulVec_mulVec, ← mulVec_mulVec]
      have h2 := congrArg (Uᵀ *ᵥ ·) (h1.symm.trans hTv)
      rw [mulVec_mulVec, show Uᵀ * U = 1 from hUtU, one_mulVec, mulVec_smul] at h2
      exact h2
    have hw_zero : ∀ i, μ i ≠ γ₀ → w i = 0 := fun i hne ↦ by
      have hi := congrFun hdiag_w i; rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hne) (by linarith)
    have hquad0 : v ⬝ᵥ Ω₀ *ᵥ v = 0 := by
      have hΩ₀_eq : Ω₀ = U * M * Uᵀ := by
        simp only [M, Matrix.mul_assoc]; rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc, hUU,
          Matrix.one_mul]
      have hMw_zero : ∀ i, μ i = γ₀ → (M *ᵥ w) i = 0 := fun i hi ↦ by
        have hM_zero := (posSemidef_zero_row_col_of_diag_zero hM_psd
          (le_antisymm (hall i hi) (hc i))).1
        simp only [mulVec, dotProduct, hM_zero, zero_mul, Finset.sum_const_zero]
      have h1 : v ⬝ᵥ Ω₀ *ᵥ v = w ⬝ᵥ M *ᵥ w := by
        rw [hΩ₀_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      rw [h1]; simp only [dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : μ i = γ₀
      · rw [hMw_zero i hi, mul_zero]
      · rw [hw_zero i hi, zero_mul]
    linarith
  let f : ℝ → ℝ := fun γ ↦ ∑ i, c i * (μ i / (γ - μ i)) ^ 2
  have hf_eq {γ : ℝ} (hγ : γ₀ < γ) :
      buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀ = f γ :=
    (buresWasserstein_dualCandidate_spectral hΩ₀ hT (hmax_pos.trans hγ).le
      ((hF_iff γ).mpr hγ).2).1
  have hf_strictAnti : StrictAntiOn f F := fun γ₁ h₁ γ₂ h₂ hlt ↦ by
    rw [hF_iff] at h₁ h₂
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (by
      have hden1 : 0 < γ₁ - μ i := sub_pos.mpr ((hT.eigenvalues_le_maxEigenvalue i).trans_lt h₁)
      have hden2 : 0 < γ₂ - μ i := sub_pos.mpr ((hT.eigenvalues_le_maxEigenvalue i).trans_lt h₂)
      rw [div_pow, div_pow]; gcongr) (hc i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [hi₀_eq]
    have hdiv : γ₀ / (γ₂ - γ₀) < γ₀ / (γ₁ - γ₀) :=
      div_lt_div_of_pos_left hmax_pos (sub_pos.mpr h₁) (by linarith)
    exact mul_lt_mul_of_pos_left (sq_lt_sq' (by
      linarith [div_nonneg hmax_pos.le (sub_pos.mpr h₂).le]) hdiv) hci₀_pos
  obtain ⟨b, hb_gt, hfb_lt⟩ : ∃ b, γ₀ < b ∧ f b < ρ :=
    ((dual_spectral_tendsto_zero c μ).eventually (gt_mem_nhds hρ)).and
      (eventually_gt_atTop γ₀) |>.exists.elim fun b ⟨h1, h2⟩ ↦ ⟨b, h2, h1⟩
  have ⟨hδ, hfa_ge⟩ := dual_reach_of_eigen_pos hc hmax_pos hi₀_eq hci₀_pos hρ
  obtain ⟨γopt, hγopt_gt, hγopt_eq⟩ :=
    exists_gamma_eq_of_reach hT c le_rfl (lt_add_of_pos_right γ₀ hδ) hb_gt hfa_ge hfb_lt
  have hγopt_F : γopt ∈ F := (hF_iff γopt).mpr hγopt_gt
  have hmin_iff : ∀ γ ∈ F, (IsMinOn (buresWassersteinDualObj Ω₀ T ρ) F γ ↔ f γ = ρ) := by
    intro γ hγ; have hγ_gt := (hF_iff γ).mp hγ; refine ⟨fun hmin ↦ ?_, fun hfeq ↦ ?_⟩
    · have hloc : IsLocalMin (buresWassersteinDualObj Ω₀ T ρ) γ := hmin.isLocalMin
        (by rw [show F = Ioi γ₀ from by ext s; exact hF_iff s]; exact isOpen_Ioi.mem_nhds hγ_gt)
      have hderiv0 := hloc.deriv_eq_zero
      rw [(hasDerivAt_buresWassersteinDualObj hΩ₀ hT ρ hγ.1.le hγ.2).deriv, hf_eq hγ_gt]
        at hderiv0; linarith
    · have hbw := (hf_eq hγ_gt).trans hfeq
      have hobj := dualObj_eq_trace_of_bw_eq hΩ₀ hT ρ hγ.1.le hγ.2 hbw
      intro γ' hγ'; rw [hobj]
      exact trace_mul_le_buresWassersteinDualObj hΩ₀ hγ'.1.le
        (mem_buresWassersteinBall_iff.mpr
          ⟨posSemidef_buresWassersteinDualCandidate hΩ₀ hγ.2, hbw.le⟩) hγ'.2
  have hγopt_min : IsMinOn (buresWassersteinDualObj Ω₀ T ρ) F γopt :=
    (hmin_iff γopt hγopt_F).mpr hγopt_eq
  have hprop : ∀ γ ∈ F, IsMinOn (buresWassersteinDualObj Ω₀ T ρ) F γ →
      buresWassersteinDualCandidate Ω₀ T γ ∈ buresWassersteinBall Ω₀ ρ ∧
        buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀ = ρ ∧
        (buresWassersteinDualCandidate Ω₀ T γ * T).trace = buresWassersteinDualObj Ω₀ T ρ γ ∧
        IsMaxOn (fun Ω ↦ (Ω * T).trace) (buresWassersteinBall Ω₀ ρ)
          (buresWassersteinDualCandidate Ω₀ T γ) := by
    intro γ hγ hmin
    have hbw : buresWasserstein (buresWassersteinDualCandidate Ω₀ T γ) Ω₀ = ρ :=
      (hf_eq ((hF_iff γ).mp hγ)).trans ((hmin_iff γ hγ).mp hmin)
    have hmem : buresWassersteinDualCandidate Ω₀ T γ ∈ buresWassersteinBall Ω₀ ρ :=
      mem_buresWassersteinBall_iff.mpr
        ⟨posSemidef_buresWassersteinDualCandidate hΩ₀ hγ.2, hbw.le⟩
    have htr := (dualObj_eq_trace_of_bw_eq hΩ₀ hT ρ hγ.1.le hγ.2 hbw).symm
    refine ⟨hmem, hbw, htr, fun Ω hΩ ↦ ?_⟩
    dsimp only; rw [htr]; exact trace_mul_le_buresWassersteinDualObj hΩ₀ hγ.1.le hΩ hγ.2
  have huniq_γ : ∃! γ : ℝ, γ ∈ F ∧ IsMinOn (buresWassersteinDualObj Ω₀ T ρ) F γ :=
    ⟨γopt, ⟨hγopt_F, hγopt_min⟩, fun γ ⟨hγF, hmin⟩ ↦
      hf_strictAnti.injOn hγF hγopt_F (((hmin_iff γ hγF).mp hmin).trans hγopt_eq.symm)⟩
  let Ωopt := buresWassersteinDualCandidate Ω₀ T γopt
  obtain ⟨hΩopt_mem, _, hΩopt_tr, hΩopt_max⟩ := hprop γopt hγopt_F hγopt_min
  have huniq_Ω : ∃! Ω : Matrix ι ι ℝ, Ω ∈ buresWassersteinBall Ω₀ ρ ∧
      IsMaxOn (fun X ↦ (X * T).trace) (buresWassersteinBall Ω₀ ρ) Ω :=
    ⟨Ωopt, ⟨hΩopt_mem, hΩopt_max⟩, fun Ω ⟨hΩ_mem, hΩ_max⟩ ↦
      uniq_primal_of_attain hΩ₀ hΩ_mem hΩopt_mem hγopt_F hΩopt_tr hΩ_max hΩopt_max⟩
  exact ⟨huniq_γ, huniq_Ω, hprop⟩
where
  uniq_primal_of_attain {Ω₀ T Ω : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) {ρ γopt : ℝ}
      (hΩ_mem : Ω ∈ buresWassersteinBall Ω₀ ρ)
      (hΩopt_mem : buresWassersteinDualCandidate Ω₀ T γopt ∈ buresWassersteinBall Ω₀ ρ)
      (hγopt_F : γopt ∈ {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef})
      (hΩopt_tr : (buresWassersteinDualCandidate Ω₀ T γopt * T).trace =
        buresWassersteinDualObj Ω₀ T ρ γopt)
      (hΩ_max : IsMaxOn (fun X ↦ (X * T).trace) (buresWassersteinBall Ω₀ ρ) Ω)
      (hΩopt_max : IsMaxOn (fun X ↦ (X * T).trace) (buresWassersteinBall Ω₀ ρ)
        (buresWassersteinDualCandidate Ω₀ T γopt)) :
      Ω = buresWassersteinDualCandidate Ω₀ T γopt := by
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨hΩ_psd, hΩ_le⟩ := mem_buresWassersteinBall_iff.mp hΩ_mem
    have htr_eq : (Ω * T).trace = buresWassersteinDualObj Ω₀ T ρ γopt :=
      le_antisymm (by rw [← hΩopt_tr]; exact hΩopt_max hΩ_mem)
        (by rw [← hΩopt_tr]; exact hΩ_max hΩopt_mem)
    obtain ⟨Q, hQorth, hQmax⟩ :=
      exists_orthogonal_mem_traceMaximizerSet (CFC.sqrt Ω * CFC.sqrt Ω₀)
    have hid := buresWassersteinDualObj_sub_trace_eq_frobenius_sq hΩ₀ hΩ_psd ρ hγopt_F.2
      hQorth hQmax
    rw [htr_eq, sub_self] at hid
    have h1 : 0 ≤ γopt * (ρ - buresWasserstein Ω Ω₀) :=
      mul_nonneg hγopt_F.1.le (sub_nonneg.mpr hΩ_le)
    have h2 : 0 ≤ ‖CFC.sqrt (γopt • (1 : Matrix ι ι ℝ) - T) * CFC.sqrt Ω -
        γopt • (CFC.sqrt (γopt • (1 : Matrix ι ι ℝ) - T))⁻¹ * CFC.sqrt Ω₀ * Q‖ ^ 2 := sq_nonneg _
    have hnorm0 : CFC.sqrt (γopt • (1 : Matrix ι ι ℝ) - T) * CFC.sqrt Ω -
        γopt • (CFC.sqrt (γopt • (1 : Matrix ι ι ℝ) - T))⁻¹ * CFC.sqrt Ω₀ * Q = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    let P := γopt • (1 : Matrix ι ι ℝ) - T; let S := CFC.sqrt P
    have hS_inv : S⁻¹ * S = 1 := nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).mp (hγopt_F.2.isStrictlyPositive.isUnit_cfcSqrt P))
    have hS_mul : CFC.sqrt Ω = γopt • (P⁻¹ * CFC.sqrt Ω₀ * Q) := by
      have hmul : S⁻¹ * (S * CFC.sqrt Ω - γopt • S⁻¹ * CFC.sqrt Ω₀ * Q) = S⁻¹ * 0 :=
        congrArg (S⁻¹ * ·) hnorm0
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hS_inv, Matrix.one_mul, Matrix.mul_zero,
        sub_eq_zero] at hmul
      simpa only [P, S, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        inv_sqrt_mul_inv_sqrt hγopt_F.2] using hmul
    calc Ω = CFC.sqrt Ω * (CFC.sqrt Ω)ᵀ := hΩ_psd.sqrt_mul_transpose_sqrt.symm
      _ = (γopt • (P⁻¹ * CFC.sqrt Ω₀ * Q)) * (γopt • (P⁻¹ * CFC.sqrt Ω₀ * Q))ᵀ := by rw [hS_mul]
      _ = γopt ^ 2 • (P⁻¹ * (CFC.sqrt Ω₀ * (Q * Qᵀ) * (CFC.sqrt Ω₀)ᵀ) * (P⁻¹)ᵀ) := by
          simp only [transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            ← sq, Matrix.mul_assoc]
      _ = buresWassersteinDualCandidate Ω₀ T γopt := by
          rw [mul_eq_one_comm.mp hQorth, Matrix.mul_one, hΩ₀.sqrt_mul_transpose_sqrt,
            show (P⁻¹)ᵀ = P⁻¹ by
              simpa only [conjTranspose_eq_transpose_of_trivial] using
                hγopt_F.2.inv.isHermitian.eq]; rfl

/-- Specialization of `existsUnique_interior_buresWassersteinDual_and_primal` when `Ω₀.PosDef` and
`0 < hT.maxEigenvalue`. -/
theorem existsUnique_interior_buresWassersteinDual_of_posDef [Nonempty ι]
    {Ω₀ T : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosDef) (hT : T.IsHermitian) {ρ : ℝ} (hρ : 0 < ρ)
    (hmax_pos : 0 < hT.maxEigenvalue) :
    let F := {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix ι ι ℝ) - T).PosDef}
    (∃! γopt : ℝ, γopt ∈ F ∧ IsMinOn (buresWassersteinDualObj Ω₀ T ρ) F γopt) ∧
      (∃! Ωopt : Matrix ι ι ℝ, Ωopt ∈ buresWassersteinBall Ω₀ ρ ∧
        IsMaxOn (fun Ω ↦ (Ω * T).trace) (buresWassersteinBall Ω₀ ρ) Ωopt) ∧
      ∀ γopt ∈ F, IsMinOn (buresWassersteinDualObj Ω₀ T ρ) F γopt →
        buresWassersteinDualCandidate Ω₀ T γopt ∈ buresWassersteinBall Ω₀ ρ ∧
          buresWasserstein (buresWassersteinDualCandidate Ω₀ T γopt) Ω₀ = ρ ∧
          (buresWassersteinDualCandidate Ω₀ T γopt * T).trace =
            buresWassersteinDualObj Ω₀ T ρ γopt ∧
          IsMaxOn (fun Ω ↦ (Ω * T).trace) (buresWassersteinBall Ω₀ ρ)
            (buresWassersteinDualCandidate Ω₀ T γopt) := by
  obtain ⟨i₀, hi₀⟩ := hT.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : ι → ℝ := (hT.eigenvectorBasis i₀).ofLp
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hn := hT.eigenvectorBasis.norm_eq_one i₀
    rw [show hT.eigenvectorBasis i₀ = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact zero_ne_one hn
  have hTv : T *ᵥ v = hT.maxEigenvalue • v := by
    rw [← hi₀]; simpa only [v] using hT.mulVec_eigenvectorBasis i₀
  have hvΩ : 0 < v ⬝ᵥ Ω₀ *ᵥ v := by simpa only [star_trivial] using hΩ₀.dotProduct_mulVec_pos hv_ne
  exact existsUnique_interior_buresWassersteinDual_and_primal hΩ₀.posSemidef hT hρ hmax_pos
    ⟨v, hTv, hvΩ⟩

end SupportDuality

/-! ### 2. Sharpness and Attainment Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- **Interior support-function duality witness on `Fin 2`**: for `Ω₀ = 1`, `T = diag(1, 0)`, and
`ρ = 1`, `γ⋆ = 2` and `Ω⋆ = diag(4, 1)` give optimal value `4`. -/
theorem buresWasserstein_interior_duality_witness_fin_two :
    let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let Ωopt : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    Ωopt = buresWassersteinDualCandidate Ω₀ T 2 ∧ Ωopt ∈ buresWassersteinBall Ω₀ 1 ∧
      buresWasserstein Ωopt Ω₀ = 1 ∧ (Ωopt * T).trace = 4 ∧
      buresWassersteinDualObj Ω₀ T 1 2 = 4 ∧
      sSup ((fun Ω ↦ (Ω * T).trace) '' buresWassersteinBall Ω₀ 1) = 4 ∧
      sInf (buresWassersteinDualObj Ω₀ T 1 ''
        {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef}) = 4 := by
  intro Ω₀ T Ωopt
  have hΩ₀ : Ω₀.PosDef := PosDef.one
  have hT : T.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext i; rfl)
  have hP2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef := by
    rw [show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T = diagonal ![1, 2] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T]; norm_num]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hinv2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T)⁻¹ = diagonal ![1, 1 / 2] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply]; norm_num
  have hcand : Ωopt = buresWassersteinDualCandidate Ω₀ T 2 := by
    rw [buresWassersteinDualCandidate_def, hinv2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ωopt, Ω₀] <;> norm_num
  have hbw : buresWasserstein Ωopt Ω₀ = 1 := by
    have hsq := buresWasserstein_diagonal_sq (a := (![2, 1] : Fin 2 → ℝ))
      (b := (![1, 1] : Fin 2 → ℝ)) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
    rw [show (diagonal fun i ↦ (![2, 1] : Fin 2 → ℝ) i ^ 2) = Ωopt by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Ωopt]; norm_num,
      show (diagonal fun i ↦ (![1, 1] : Fin 2 → ℝ) i ^ 2) = Ω₀ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Ω₀], Fin.sum_univ_two] at hsq
    norm_num at hsq; exact hsq
  have hΩopt_mem : Ωopt ∈ buresWassersteinBall Ω₀ 1 :=
    mem_buresWassersteinBall_iff.mpr
      ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, hbw.le⟩
  have hpr : (Ωopt * T).trace = 4 := by simp [Ωopt, T, trace, diag_apply, Fin.sum_univ_two]
  have hobj : buresWassersteinDualObj Ω₀ T 1 2 = 4 := by
    rw [buresWassersteinDualObj_def, hinv2]
    simp [Ω₀, trace, diag_apply, Fin.sum_univ_two]; norm_num
  have hsup : sSup ((fun Ω ↦ (Ω * T).trace) '' buresWassersteinBall Ω₀ 1) = 4 :=
    le_antisymm (csSup_le ⟨4, Ωopt, hΩopt_mem, hpr⟩ (by
      rintro _ ⟨Ω, hΩ, rfl⟩
      simpa only [hobj] using trace_mul_le_buresWassersteinDualObj hΩ₀.posSemidef (by norm_num)
        hΩ hP2)) (le_csSup ⟨4, by
      rintro _ ⟨Ω, hΩ, rfl⟩
      simpa only [hobj] using trace_mul_le_buresWassersteinDualObj hΩ₀.posSemidef (by norm_num)
        hΩ hP2⟩ ⟨Ωopt, hΩopt_mem, hpr⟩)
  exact ⟨hcand, hΩopt_mem, hbw, hpr, hobj, hsup,
    (support_buresWassersteinBall hΩ₀.posSemidef hT (by norm_num)).symm.trans hsup⟩

/-- **Singular boundary non-attainment witness on `Fin 2`**: when `Ω₀ = diag(0, 1)` vanishes on
the top eigenspace of `T = diag(1, 0)` and `ρ = 1`, the dual infimum `1` is not attained at any
feasible `γ > 1`, whereas `Ω⋆ = 1` attains `1`. -/
theorem buresWasserstein_singular_nonattainment_witness_fin_two :
    let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    let T : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    (∀ γ : ℝ, 0 < γ → (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef →
      1 < buresWassersteinDualObj Ω₀ T 1 γ) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ buresWassersteinBall Ω₀ 1 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) * T).trace = 1 ∧
      sSup ((fun Ω ↦ (Ω * T).trace) '' buresWassersteinBall Ω₀ 1) = 1 ∧
      sInf (buresWassersteinDualObj Ω₀ T 1 ''
        {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef}) = 1 := by
  intro Ω₀ T
  have hΩ₀ : Ω₀.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hT : T.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext i; rfl)
  have hdual_gt : ∀ γ : ℝ, 0 < γ → (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef →
      1 < buresWassersteinDualObj Ω₀ T 1 γ := by
    intro γ hγ hP
    rw [show γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T = diagonal ![γ - 1, γ] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T], posDef_diagonal_iff] at hP
    have hγ1 : 1 < γ := sub_pos.mp (by simpa using hP 0)
    have hinv : (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T)⁻¹ = diagonal ![(γ - 1)⁻¹, γ⁻¹] := by
      apply Matrix.inv_eq_left_inv; ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, Matrix.mul_apply, hγ.ne', (sub_pos.mpr hγ1).ne']
    rw [buresWassersteinDualObj_def, hinv,
      show Ω₀.trace = 1 by simp [Ω₀, trace_diagonal, Fin.sum_univ_two],
      show (diagonal ![(γ - 1)⁻¹, γ⁻¹] * Ω₀).trace = γ⁻¹ by
        simp [Ω₀, trace, diag_apply, Fin.sum_univ_two],
      sub_self, mul_zero, zero_add, sq, mul_assoc, mul_inv_cancel₀ hγ.ne', mul_one]
    exact hγ1
  have hbw1 : buresWasserstein (1 : Matrix (Fin 2) (Fin 2) ℝ) Ω₀ = 1 := by
    have hsq := buresWasserstein_diagonal_sq (a := (![1, 1] : Fin 2 → ℝ))
      (b := (![0, 1] : Fin 2 → ℝ)) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
    rw [show (diagonal fun i ↦ (![1, 1] : Fin 2 → ℝ) i ^ 2) = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp,
      show (diagonal fun i ↦ (![0, 1] : Fin 2 → ℝ) i ^ 2) = Ω₀ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Ω₀], Fin.sum_univ_two] at hsq
    norm_num at hsq; exact hsq
  have hinf1 : sInf (buresWassersteinDualObj Ω₀ T 1 ''
      {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef}) = 1 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (by obtain ⟨γ, hγ⟩ := dualFeasible_nonempty T hT; exact ⟨_, γ, hγ, rfl⟩)
        fun _ ⟨γ, hγ, hy⟩ ↦ hy ▸ (hdual_gt γ hγ.1 hγ.2).le)
    let γ := 1 + ε
    have hP : (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef := by
      rw [show γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T = diagonal ![ε, 1 + ε] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [T, γ]]
      exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp <;> linarith
    have hinv : (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T)⁻¹ = diagonal ![ε⁻¹, γ⁻¹] := by
      apply Matrix.inv_eq_left_inv; ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, γ, Matrix.mul_apply, hε.ne', (by linarith : γ ≠ 0)]
    have hobj : buresWassersteinDualObj Ω₀ T 1 γ = γ := by
      rw [buresWassersteinDualObj_def, hinv]; simp [Ω₀, trace, diag_apply, Fin.sum_univ_two]
      field_simp [(by linarith : γ ≠ 0)]
    have hle := csInf_le (s := buresWassersteinDualObj Ω₀ T 1 ''
      {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef})
      ⟨1, fun _ ⟨γ', hγ', hy'⟩ ↦ hy' ▸ (hdual_gt γ' hγ'.1 hγ'.2).le⟩ ⟨γ, ⟨by linarith, hP⟩, rfl⟩
    linarith
  exact ⟨hdual_gt, mem_buresWassersteinBall_iff.mpr ⟨PosSemidef.one, hbw1.le⟩,
    by simp [T, trace_diagonal, Fin.sum_univ_two],
    by rw [support_buresWassersteinBall hΩ₀ hT zero_le_one, hinf1], hinf1⟩

/-- **Negative-definite target non-attainment witness on `Fin 2`**: for `Ω₀ = 1 ≻ 0`, `T = -1`,
and `ρ = 4 > 2`, no `γ > 0` attains the dual infimum `0`, while `Ω⋆ = 0` attains `0`. -/
theorem buresWasserstein_negDef_nonattainment_witness_fin_two :
    let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T : Matrix (Fin 2) (Fin 2) ℝ := -1
    (∀ γ : ℝ, 0 < γ → (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef →
      0 < buresWassersteinDualObj Ω₀ T 4 γ) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ buresWassersteinBall Ω₀ 4 ∧
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) * T).trace = 0 ∧
      sSup ((fun Ω ↦ (Ω * T).trace) '' buresWassersteinBall Ω₀ 4) = 0 ∧
      sInf (buresWassersteinDualObj Ω₀ T 4 ''
        {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef}) = 0 := by
  intro Ω₀ T; have hΩ₀ : Ω₀.PosDef := PosDef.one; have hT : T.IsHermitian := isHermitian_one.neg
  have hP_all : ∀ γ : ℝ, 0 < γ → (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef := fun γ hγ ↦ by
    rw [show γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T = (γ + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      simp [T, add_smul]]; exact PosDef.one.smul (by linarith)
  have hval : ∀ γ : ℝ, 0 < γ →
      buresWassersteinDualObj Ω₀ T 4 γ = 2 * γ + 2 * γ ^ 2 / (γ + 1) := fun γ _ ↦ by
    rw [buresWassersteinDualObj_def, show γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T =
      (γ + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [T, add_smul], real_smul_inv_eq, inv_one]
    simp [Ω₀, trace_one, Fintype.card_fin]; ring
  have hpos : ∀ γ : ℝ, 0 < γ → (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef →
      0 < buresWassersteinDualObj Ω₀ T 4 γ := fun γ hγ _ ↦ by rw [hval γ hγ]; positivity
  have h0_mem : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ buresWassersteinBall Ω₀ 4 := by
    rw [mem_buresWassersteinBall_iff]
    refine ⟨PosSemidef.zero, ?_⟩; rw [buresWasserstein_zero_left Ω₀]
    simp [Ω₀, trace_one]; norm_num
  have hinf0 : sInf (buresWassersteinDualObj Ω₀ T 4 ''
      {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef}) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf ⟨_, 1, ⟨one_pos, hP_all 1 one_pos⟩, rfl⟩
        fun _ ⟨γ, hγ, hy⟩ ↦ hy ▸ (hpos γ hγ.1 hγ.2).le)
    let γ := ε / 4; have hγ : 0 < γ := by positivity
    have hle := csInf_le (s := buresWassersteinDualObj Ω₀ T 4 ''
      {γ : ℝ | 0 < γ ∧ (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - T).PosDef})
      ⟨0, fun _ ⟨γ', hγ', hy'⟩ ↦ hy' ▸ (hpos γ' hγ'.1 hγ'.2).le⟩ ⟨γ, ⟨hγ, hP_all γ hγ⟩, rfl⟩
    rw [hval γ hγ] at hle
    have h1 : γ / (γ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have h2 : 2 * γ ^ 2 / (γ + 1) ≤ 2 * γ := by
      rw [show 2 * γ ^ 2 / (γ + 1) = 2 * γ * (γ / (γ + 1)) by ring]
      exact mul_le_of_le_one_right (by positivity) h1
    have hγ_eq : γ = ε / 4 := rfl; linarith
  exact ⟨hpos, h0_mem, by simp,
    by rw [support_buresWassersteinBall hΩ₀.posSemidef hT (by norm_num), hinf0], hinf0⟩

end FinTwoWitnesses

end Matrix

end

end
