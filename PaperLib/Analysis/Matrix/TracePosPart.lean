module

public import PaperLib.Analysis.Matrix.PosSemidefProjection

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral Positive-Part Trace and Matrix-Inversion Linearization

This module develops the spectral positive-part trace functional
$\mathrm{Tr}_+(M) = \mathrm{Tr}(M_+) = \sum_i \max(\lambda_i(M), 0)$ on real symmetric matrices
`M : Matrix n n ℝ`, together with its semidefinite variational characterization, Loewner
monotonicity, conic sublinearity, orthogonal-basis diagonal underestimation (Schur–Horn inequality
for $s \mapsto \sum_i \max(s_i, 0)$) with equality at diagonalizing orthogonal matrices, and the
quadratic-congruence linearization lower bound
$\Lambda^{-1} \succeq \Lambda_0^{-1} (2 \Lambda_0 - \Lambda) \Lambda_0^{-1}$ for Hermitian
positive definite matrices over `ℝ` or `ℂ`. All results are proved under standard Lean axioms.

## Main declarations

- **Spectral positive-part trace (`Matrix.IsHermitian`)**:
  `Matrix.IsHermitian.tracePosPart`, `Matrix.IsHermitian.tracePosPart_def`,
  `Matrix.IsHermitian.tracePosPart_congr`,
  `Matrix.IsHermitian.tracePosPart_zero`, `Matrix.IsHermitian.tracePosPart_one`,
  `Matrix.IsHermitian.tracePosPart_diagonal`, `Matrix.IsHermitian.tracePosPart_posSemidefPart`,
  `Matrix.IsHermitian.tracePosPart_eq_sum_max_eigenvalues`,
  `Matrix.IsHermitian.tracePosPart_eq_sum_max_eigenvalues₀`,
  `Matrix.IsHermitian.tracePosPart_nonneg`,
  `Matrix.IsHermitian.tracePosPart_eq_trace_of_posSemidef`,
  `Matrix.IsHermitian.tracePosPart_eq_zero_of_neg_posSemidef`,
  `Matrix.IsHermitian.posSemidef_posSemidefPart_sub`.
- **Variational minimization, Loewner monotonicity, and convexity**:
  `Matrix.IsHermitian.tracePosPart_le_trace_of_posSemidef_sub`,
  `Matrix.IsHermitian.tracePosPart_mono`,
  `Matrix.IsHermitian.tracePosPart_add_le`,
  `Matrix.IsHermitian.tracePosPart_smul`,
  `Matrix.IsHermitian.tracePosPart_convex_comb_le`.
- **Orthogonal-basis diagonal underestimation and diagonalization equality**:
  `Matrix.IsHermitian.sum_max_diag_conj_le_tracePosPart`,
  `Matrix.IsHermitian.sum_max_diag_conj_eq_tracePosPart`,
  `Matrix.IsHermitian.tracePosPart_eq_sum_max_of_conj_eq_diagonal`.
- **Matrix-inversion linearization lower bound**:
  `Matrix.inv_sub_linearization_eq`,
  `Matrix.posSemidef_inv_sub_linearization`.
-/

public section

namespace Matrix

open scoped ComplexOrder

/-! ### 1. Spectral Positive-Part Trace and Variational Characterization -/

section TracePosPart

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace $\mathrm{Tr}(M_+) = \sum_i \max(\lambda_i(M), 0)$ of the spectral positive part of a
real symmetric matrix `M : Matrix n n ℝ`. -/
noncomputable def IsHermitian.tracePosPart {M : Matrix n n ℝ} (hM : M.IsHermitian) : ℝ :=
  hM.posSemidefPart.trace

/-- Definitional unfolding of `Matrix.IsHermitian.tracePosPart`. -/
theorem IsHermitian.tracePosPart_def {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    hM.tracePosPart = hM.posSemidefPart.trace := by rfl

/-- Congruence of `Matrix.IsHermitian.tracePosPart` with respect to matrix equality. -/
theorem IsHermitian.tracePosPart_congr {M₁ M₂ : Matrix n n ℝ}
    (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (h : M₁ = M₂) :
    h₁.tracePosPart = h₂.tracePosPart := by
  subst h; rfl

/-- Spectral eigenvalue formula: `hM.tracePosPart = ∑ i, max (hM.eigenvalues i) 0`. -/
theorem IsHermitian.tracePosPart_eq_sum_max_eigenvalues {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    hM.tracePosPart = ∑ i, max (hM.eigenvalues i) 0 := by
  rw [tracePosPart_def, hM.posSemidefPart_eq_cfc, hM.trace_cfc (fun t : ℝ ↦ max t 0)]
  rfl

/-- Sorted eigenvalue formula: `hM.tracePosPart = ∑ i, max (hM.eigenvalues₀ i) 0`. -/
theorem IsHermitian.tracePosPart_eq_sum_max_eigenvalues₀ {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    hM.tracePosPart = ∑ i : Fin (Fintype.card n), max (hM.eigenvalues₀ i) 0 := by
  rw [hM.tracePosPart_eq_sum_max_eigenvalues]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm _ _
    fun _ ↦ rfl

/-- The spectral positive-part trace of a real symmetric matrix is nonnegative. -/
theorem IsHermitian.tracePosPart_nonneg {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    0 ≤ hM.tracePosPart := by
  rw [hM.tracePosPart_eq_sum_max_eigenvalues]
  exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- For a positive semidefinite matrix `M`, `tracePosPart` equals `M.trace`. -/
theorem IsHermitian.tracePosPart_eq_trace_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    hM.isHermitian.tracePosPart = M.trace := by
  rw [tracePosPart_def, posSemidefPart_eq_self_of_posSemidef hM]

/-- For a negative semidefinite matrix `M` (`(-M).PosSemidef`), `tracePosPart` vanishes. -/
theorem IsHermitian.tracePosPart_eq_zero_of_neg_posSemidef {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (hneg : (-M).PosSemidef) : hM.tracePosPart = 0 := by
  rw [tracePosPart_def, hM.posSemidefPart_eq_zero_iff.mpr hneg, trace_zero]

/-- The spectral positive-part trace of the zero matrix is `0`. -/
@[simp, grind =]
theorem IsHermitian.tracePosPart_zero (h : (0 : Matrix n n ℝ).IsHermitian) :
    h.tracePosPart = 0 := by
  rw [tracePosPart_congr h isHermitian_zero rfl, tracePosPart_def,
    posSemidefPart_zero, trace_zero]

/-- The spectral positive-part trace of the identity matrix is `Fintype.card n`. -/
@[simp, grind =]
theorem IsHermitian.tracePosPart_one (h : (1 : Matrix n n ℝ).IsHermitian) :
    h.tracePosPart = Fintype.card n := by
  rw [tracePosPart_congr h PosSemidef.one.isHermitian rfl,
    tracePosPart_eq_trace_of_posSemidef PosSemidef.one, trace_one]

/-- The spectral positive-part trace of a real diagonal matrix `diagonal d` is
`∑ i, max (d i) 0`. -/
@[simp, grind =]
theorem IsHermitian.tracePosPart_diagonal (d : n → ℝ) (hd : (diagonal d).IsHermitian) :
    hd.tracePosPart = ∑ i, max (d i) 0 := by
  rw [tracePosPart_def, hd.posSemidefPart_diagonal d, trace_diagonal]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Applying `tracePosPart` to `hM.posSemidefPart` is idempotent. -/
@[simp, grind =]
theorem IsHermitian.tracePosPart_posSemidefPart {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (hP : hM.posSemidefPart.IsHermitian) :
    hP.tracePosPart = hM.tracePosPart := by
  rw [tracePosPart_congr hP hM.posSemidef_posSemidefPart.isHermitian rfl,
    tracePosPart_eq_trace_of_posSemidef hM.posSemidef_posSemidefPart, tracePosPart_def]

/-- For any Hermitian matrix `M`, `M_+ - M` is positive semidefinite. -/
theorem IsHermitian.posSemidef_posSemidefPart_sub {𝕜 : Type*} [RCLike 𝕜] {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) : (hM.posSemidefPart - M).PosSemidef := by
  rw [hM.posSemidefPart_sub_self]
  exact hM.neg.posSemidef_posSemidefPart

/-- **Variational (partial-minimization) optimality of `tracePosPart`**: if `Θ ⪰ 0` and
`Θ - M ⪰ 0`, then `hM.tracePosPart ≤ Θ.trace`. -/
theorem IsHermitian.tracePosPart_le_trace_of_posSemidef_sub {M Θ : Matrix n n ℝ}
    (hM : M.IsHermitian) (hΘ : Θ.PosSemidef) (hsub : (Θ - M).PosSemidef) :
    hM.tracePosPart ≤ Θ.trace := by
  let U : Matrix n n ℝ := hM.eigenvectorUnitary
  have hU_left : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdiag : Uᴴ * M * U = diagonal hM.eigenvalues := by
    have hspec : M = U * diagonal hM.eigenvalues * Uᴴ := by
      have h := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
    calc Uᴴ * M * U
        = Uᴴ * (U * diagonal hM.eigenvalues * Uᴴ) * U := congrArg (fun X ↦ Uᴴ * X * U) hspec
      _ = (Uᴴ * U) * diagonal hM.eigenvalues * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal hM.eigenvalues := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  let B : Matrix n n ℝ := Uᴴ * Θ * U
  have hB : B.PosSemidef := hΘ.conjTranspose_mul_mul_same U
  have hBsub : (B - diagonal hM.eigenvalues).PosSemidef := by
    have heq : B - diagonal hM.eigenvalues = Uᴴ * (Θ - M) * U := by
      rw [← hdiag, Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]; exact hsub.conjTranspose_mul_mul_same U
  have hle : ∀ i, max (hM.eigenvalues i) 0 ≤ B i i := fun i ↦ by
    refine max_le ?_ hB.diag_nonneg
    have hd : 0 ≤ (B - diagonal hM.eigenvalues) i i := hBsub.diag_nonneg
    have hdi : (B - diagonal hM.eigenvalues) i i = B i i - hM.eigenvalues i := by
      change B i i - diagonal hM.eigenvalues i i = B i i - hM.eigenvalues i
      rw [diagonal_apply_eq]
    linarith
  calc hM.tracePosPart
      = ∑ i, max (hM.eigenvalues i) 0 := hM.tracePosPart_eq_sum_max_eigenvalues
    _ ≤ ∑ i, B i i := Finset.sum_le_sum fun i _ ↦ hle i
    _ = B.trace := rfl
    _ = Θ.trace := by dsimp only [B]; rw [trace_mul_cycle, hU_right, Matrix.one_mul]

/-- **Loewner monotonicity of `tracePosPart`**: if `M₁ ⪯ M₂`, then
`hM₁.tracePosPart ≤ hM₂.tracePosPart`. -/
theorem IsHermitian.tracePosPart_mono {M₁ M₂ : Matrix n n ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (h : (M₂ - M₁).PosSemidef) :
    hM₁.tracePosPart ≤ hM₂.tracePosPart := by
  refine hM₁.tracePosPart_le_trace_of_posSemidef_sub hM₂.posSemidef_posSemidefPart ?_
  have heq : hM₂.posSemidefPart - M₁ = (hM₂.posSemidefPart - M₂) + (M₂ - M₁) := by abel
  rw [heq]; exact hM₂.posSemidef_posSemidefPart_sub.add h

/-- Subadditivity of `tracePosPart`: `Tr((M₁ + M₂)_+) ≤ Tr((M₁)_+) + Tr((M₂)_+)`. -/
theorem IsHermitian.tracePosPart_add_le {M₁ M₂ : Matrix n n ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    (hM₁.add hM₂).tracePosPart ≤ hM₁.tracePosPart + hM₂.tracePosPart := by
  have hle := (hM₁.add hM₂).tracePosPart_le_trace_of_posSemidef_sub
    (hM₁.posSemidef_posSemidefPart.add hM₂.posSemidef_posSemidefPart)
    (by
      have heq : hM₁.posSemidefPart + hM₂.posSemidefPart - (M₁ + M₂) =
          (hM₁.posSemidefPart - M₁) + (hM₂.posSemidefPart - M₂) := by abel
      rw [heq]; exact hM₁.posSemidef_posSemidefPart_sub.add hM₂.posSemidef_posSemidefPart_sub)
  simpa only [trace_add, tracePosPart_def] using hle

/-- Positive homogeneity of `tracePosPart`: for `0 ≤ c`, `Tr((c • M)_+) = c * Tr(M_+)`. -/
theorem IsHermitian.tracePosPart_smul {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (hcM : (c • M).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, hM.eq]) :
    hcM.tracePosPart = c * hM.tracePosPart := by
  rw [tracePosPart_def, hM.posSemidefPart_smul hc hcM, trace_smul, smul_eq_mul, tracePosPart_def]

/-- Convexity (conic sublinearity) of `tracePosPart`: for `0 ≤ a` and `0 ≤ b`,
`Tr((a • M₁ + b • M₂)_+) ≤ a * Tr((M₁)_+) + b * Tr((M₂)_+)`. -/
theorem IsHermitian.tracePosPart_convex_comb_le {M₁ M₂ : Matrix n n ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcomb : (a • M₁ + b • M₂).IsHermitian := by
      rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial,
        star_trivial, hM₁.eq, hM₂.eq]) :
    hcomb.tracePosPart ≤ a * hM₁.tracePosPart + b * hM₂.tracePosPart := by
  have haM₁ : (a • M₁).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hM₁.eq]
  have hbM₂ : (b • M₂).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hM₂.eq]
  have hle := haM₁.tracePosPart_add_le hbM₂
  rwa [hM₁.tracePosPart_smul ha haM₁, hM₂.tracePosPart_smul hb hbM₂] at hle

/-! ### 2. Orthogonal-Basis Diagonal Underestimation -/

/-- **Orthogonal-basis diagonal underestimation (Schur–Horn inequality for
$s \mapsto \sum_i \max(s_i, 0)$)**: for any orthogonal matrix `U` (`Uᵀ * U = 1`),
`∑ i, max ((Uᵀ * M * U) i i) 0 ≤ hM.tracePosPart`. -/
theorem IsHermitian.sum_max_diag_conj_le_tracePosPart {M : Matrix n n ℝ} (hM : M.IsHermitian)
    {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) :
    ∑ i, max ((Uᵀ * M * U) i i) 0 ≤ hM.tracePosPart := by
  have hU_right : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let P : Matrix n n ℝ := hM.posSemidefPart
  have hP_conj : (Uᵀ * P * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hM.posSemidef_posSemidefPart.conjTranspose_mul_mul_same U
  have hsub_conj : (Uᵀ * P * U - Uᵀ * M * U).PosSemidef := by
    have heq : Uᵀ * P * U - Uᵀ * M * U = Uᴴ * (P - M) * U := by
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]; exact hM.posSemidef_posSemidefPart_sub.conjTranspose_mul_mul_same U
  have hle : ∀ i, max ((Uᵀ * M * U) i i) 0 ≤ (Uᵀ * P * U) i i := fun i ↦ by
    refine max_le ?_ hP_conj.diag_nonneg
    have hd : 0 ≤ (Uᵀ * P * U - Uᵀ * M * U) i i := hsub_conj.diag_nonneg
    have hdi : (Uᵀ * P * U - Uᵀ * M * U) i i = (Uᵀ * P * U) i i - (Uᵀ * M * U) i i := rfl
    linarith
  calc ∑ i, max ((Uᵀ * M * U) i i) 0
      ≤ ∑ i, (Uᵀ * P * U) i i := Finset.sum_le_sum fun i _ ↦ hle i
    _ = (Uᵀ * P * U).trace := rfl
    _ = ((U * Uᵀ) * P).trace := by rw [trace_mul_cycle]
    _ = hM.tracePosPart := by rw [hU_right, Matrix.one_mul, tracePosPart_def]

/-- Equality in the orthogonal-basis diagonal bound when `U` diagonalizes `M`: if `Uᵀ * U = 1`
and `Uᵀ * M * U = diagonal v`, then `∑ i, max ((Uᵀ * M * U) i i) 0 = hM.tracePosPart`. -/
theorem IsHermitian.sum_max_diag_conj_eq_tracePosPart {M : Matrix n n ℝ} (hM : M.IsHermitian)
    {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) {v : n → ℝ} (hdiag : Uᵀ * M * U = diagonal v) :
    ∑ i, max ((Uᵀ * M * U) i i) 0 = hM.tracePosPart := by
  have hU_right : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hM_eq : M = U * diagonal v * Uᵀ := by
    calc M = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * M * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal v * Uᵀ := by rw [hdiag]
  let Θ : Matrix n n ℝ := U * diagonal (fun i ↦ max (v i) 0) * Uᵀ
  have hΘ : Θ.PosSemidef := by
    have hd : (diagonal (fun i ↦ max (v i) 0)).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i ↦ le_max_right _ _
    simpa only [Θ, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hd.conjTranspose_mul_mul_same Uᵀ
  have hsub : (Θ - M).PosSemidef := by
    have heq : Θ - M = (Uᵀ)ᴴ * diagonal (fun i ↦ max (v i) 0 - v i) * Uᵀ := by
      have hds : diagonal (fun i ↦ max (v i) 0 - v i) =
          diagonal (fun i ↦ max (v i) 0) - diagonal v := (diagonal_sub _ _).symm
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hds,
        Matrix.mul_sub, Matrix.sub_mul, ← hM_eq]
    rw [heq]
    have hd : (diagonal (fun i ↦ max (v i) 0 - v i)).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (le_max_left _ _)
    exact hd.conjTranspose_mul_mul_same Uᵀ
  have hge : hM.tracePosPart ≤ ∑ i, max ((Uᵀ * M * U) i i) 0 := by
    calc hM.tracePosPart
        ≤ Θ.trace := hM.tracePosPart_le_trace_of_posSemidef_sub hΘ hsub
      _ = ((Uᵀ * U) * diagonal (fun i ↦ max (v i) 0)).trace := by
          dsimp only [Θ]; rw [trace_mul_cycle, Matrix.mul_assoc]
      _ = ∑ i, max (v i) 0 := by rw [hU, Matrix.one_mul, trace_diagonal]
      _ = ∑ i, max ((Uᵀ * M * U) i i) 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hdiag, diagonal_apply_eq]
  exact le_antisymm (hM.sum_max_diag_conj_le_tracePosPart hU) hge

/-- If an orthogonal matrix `U` diagonalizes `M` with diagonal entries `v`, then
`hM.tracePosPart = ∑ i, max (v i) 0`. -/
theorem IsHermitian.tracePosPart_eq_sum_max_of_conj_eq_diagonal {M : Matrix n n ℝ}
    (hM : M.IsHermitian) {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) {v : n → ℝ}
    (hdiag : Uᵀ * M * U = diagonal v) :
    hM.tracePosPart = ∑ i, max (v i) 0 := by
  rw [← hM.sum_max_diag_conj_eq_tracePosPart hU hdiag]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiag, diagonal_apply_eq]

end TracePosPart

/-! ### 3. Linearization Lower Bound for Matrix Inversion -/

section InversionLinearization

/-- **Quadratic-congruence identity for matrix-inversion linearization**: for Hermitian positive
definite matrices `Λ₀, Λ : Matrix ν ν 𝕜` over `𝕜 = ℝ` or `ℂ`, the linearization residual
`Λ⁻¹ - Λ₀⁻¹ * ((2 : ℝ) • Λ₀ - Λ) * Λ₀⁻¹` equals `(Λ⁻¹ - Λ₀⁻¹)ᴴ * Λ * (Λ⁻¹ - Λ₀⁻¹)`. -/
theorem inv_sub_linearization_eq {𝕜 ν : Type*} [RCLike 𝕜] [Fintype ν] [DecidableEq ν]
    {Λ₀ Λ : Matrix ν ν 𝕜} (hΛ₀ : Λ₀.PosDef) (hΛ : Λ.PosDef) :
    Λ⁻¹ - Λ₀⁻¹ * ((2 : ℝ) • Λ₀ - Λ) * Λ₀⁻¹ =
      (Λ⁻¹ - Λ₀⁻¹)ᴴ * Λ * (Λ⁻¹ - Λ₀⁻¹) := by
  let _ : Invertible Λ₀ := hΛ₀.isUnit.invertible
  let _ : Invertible Λ := hΛ.isUnit.invertible
  have hconj : (Λ⁻¹ - Λ₀⁻¹)ᴴ = Λ⁻¹ - Λ₀⁻¹ := by
    rw [conjTranspose_sub, hΛ.inv.isHermitian.eq, hΛ₀.inv.isHermitian.eq]
  rw [hconj]
  have hlhs : Λ₀⁻¹ * ((2 : ℝ) • Λ₀ - Λ) * Λ₀⁻¹ = (2 : ℝ) • Λ₀⁻¹ - Λ₀⁻¹ * Λ * Λ₀⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.inv_mul_of_invertible,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have hrhs : (Λ⁻¹ - Λ₀⁻¹) * Λ * (Λ⁻¹ - Λ₀⁻¹) =
      Λ⁻¹ - (2 : ℝ) • Λ₀⁻¹ + Λ₀⁻¹ * Λ * Λ₀⁻¹ := by
    calc (Λ⁻¹ - Λ₀⁻¹) * Λ * (Λ⁻¹ - Λ₀⁻¹)
        = (Λ⁻¹ * Λ - Λ₀⁻¹ * Λ) * (Λ⁻¹ - Λ₀⁻¹) := by rw [Matrix.sub_mul]
      _ = (1 - Λ₀⁻¹ * Λ) * (Λ⁻¹ - Λ₀⁻¹) := by rw [Matrix.inv_mul_of_invertible]
      _ = (1 * Λ⁻¹ - 1 * Λ₀⁻¹) - (Λ₀⁻¹ * Λ * Λ⁻¹ - Λ₀⁻¹ * Λ * Λ₀⁻¹) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = (Λ⁻¹ - Λ₀⁻¹) - (Λ₀⁻¹ * (Λ * Λ⁻¹) - Λ₀⁻¹ * Λ * Λ₀⁻¹) := by
            rw [Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc Λ₀⁻¹ Λ Λ⁻¹]
      _ = (Λ⁻¹ - Λ₀⁻¹) - (Λ₀⁻¹ - Λ₀⁻¹ * Λ * Λ₀⁻¹) := by
            rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = Λ⁻¹ - (2 : ℝ) • Λ₀⁻¹ + Λ₀⁻¹ * Λ * Λ₀⁻¹ := by rw [two_smul]; abel
  rw [hlhs, hrhs]; abel

/-- **Linearization lower bound for matrix inversion**: for Hermitian positive definite matrices
`Λ₀, Λ : Matrix ν ν 𝕜` over `𝕜 = ℝ` or `ℂ`, the difference
`Λ⁻¹ - Λ₀⁻¹ * ((2 : ℝ) • Λ₀ - Λ) * Λ₀⁻¹` is positive semidefinite, being equal to the
congruence `(Λ⁻¹ - Λ₀⁻¹)ᴴ * Λ * (Λ⁻¹ - Λ₀⁻¹)`. -/
theorem posSemidef_inv_sub_linearization {𝕜 ν : Type*} [RCLike 𝕜] [Fintype ν] [DecidableEq ν]
    {Λ₀ Λ : Matrix ν ν 𝕜} (hΛ₀ : Λ₀.PosDef) (hΛ : Λ.PosDef) :
    (Λ⁻¹ - Λ₀⁻¹ * ((2 : ℝ) • Λ₀ - Λ) * Λ₀⁻¹).PosSemidef := by
  rw [inv_sub_linearization_eq hΛ₀ hΛ]
  exact hΛ.posSemidef.conjTranspose_mul_mul_same (Λ⁻¹ - Λ₀⁻¹)

end InversionLinearization

end Matrix
