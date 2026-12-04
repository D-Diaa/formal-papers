/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import PaperLib.LinearAlgebra.Trace.UnimodularTrace.Basic
import PaperLib.LinearAlgebra.Trace.UnimodularTrace.ChebyshevPower
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Classification, Eigenvalue Moduli, and Nonlinear Trace Doubling in `SL(2, ℝ)`

This module develops reflection conjugation symmetry, characteristic polynomial and Cramer
eigenvector identities, extremal eigenvalue moduli, the hyperbolic–parabolic–elliptic spectral
classification of `SL(2, ℝ)`, trace-modulus divergence equivalence, the Euclidean operator norm
lower bound, and nonlinear trace doubling:

1. **Reflection matrix and symmetry conjugation**: the diagonal reflection
   `PaperLib.Matrix.reflectionDiag`, its algebraic and vector-action identities, the `SL(2, R)`
   conjugation criterion
   `M⁻¹ = PaperLib.Matrix.reflectionDiag R * M * PaperLib.Matrix.reflectionDiag R ↔ M 0 0 = M 1 1`,
   and trace evaluation for reflection-symmetric matrices with a coordinate eigenvector.
2. **Characteristic polynomial, transpose eigenvectors, and Cramer decomposition**: the quadratic
   characteristic polynomial `PaperLib.Matrix.SpecialLinearGroup.charpoly_fin_two` over any
   commutative ring, root characterization, eigenvector existence, transpose eigenvector duality
   (`PaperLib.Matrix.SpecialLinearGroup.transpose_mulVec_perp`), the `2 × 2` Cramer eigenvector
   decomposition (`PaperLib.Matrix.cramer_mulVec_eq`), and determinant nonvanishing for distinct
   eigenvalues (`PaperLib.Matrix.eigenvector_det_ne_zero`).
3. **Classification of `SL(2, ℝ)` and eigenvalue moduli**: extremal eigenvalue moduli
   `PaperLib.Matrix.SpecialLinearGroup.minEigNorm` and
   `PaperLib.Matrix.SpecialLinearGroup.maxEigNorm`, their reciprocal and sum identities, complex
   characteristic root modulus bounds and attainment, power laws
   (`PaperLib.Matrix.SpecialLinearGroup.minEigNorm_pow`,
   `PaperLib.Matrix.SpecialLinearGroup.maxEigNorm_pow`), and the three-regime spectral
   classification (`PaperLib.Matrix.SpecialLinearGroup.hyperbolic_real_eigenvalues`,
   `PaperLib.Matrix.SpecialLinearGroup.parabolic_unique_eigenvalue`,
   `PaperLib.Matrix.SpecialLinearGroup.elliptic_complex_conj_eigenvalues`,
   `PaperLib.Matrix.SpecialLinearGroup.sl2r_partition`).
4. **Trace-modulus divergence, operator norm lower bound, and nonlinear doubling**: equivalence of
   `minEigNorm (T N) → 0` and `|(T N).trace| → ∞`, the Euclidean operator norm lower bound
   `1 ≤ ‖(M : Matrix (Fin 2) (Fin 2) ℝ)‖` and `0 ≤ Real.log ‖(M : Matrix (Fin 2) (Fin 2) ℝ)‖`,
   and exponential doubling for solutions of `x (k + 3) = x (k + 2) * x (k + 1) - x k`.

## Main definitions

* `PaperLib.Matrix.reflectionDiag`: diagonal reflection matrix `diag(1, -1)`.
* `PaperLib.Matrix.SpecialLinearGroup.minEigNorm`: smaller eigenvalue modulus of `M : SL(2, ℝ)`.
* `PaperLib.Matrix.SpecialLinearGroup.maxEigNorm`: larger eigenvalue modulus of `M : SL(2, ℝ)`.

## Main results

* `PaperLib.Matrix.reflectionDiag_def`, `PaperLib.Matrix.reflectionDiag_apply_zero_zero`,
  `PaperLib.Matrix.reflectionDiag_apply_zero_one`, `PaperLib.Matrix.reflectionDiag_apply_one_zero`,
  `PaperLib.Matrix.reflectionDiag_apply_one_one`, `PaperLib.Matrix.reflectionDiag_sq`,
  `PaperLib.Matrix.reflectionDiag_mul_self`, `PaperLib.Matrix.reflectionDiag_transpose`,
  `PaperLib.Matrix.det_reflectionDiag`, `PaperLib.Matrix.reflectionDiag_mulVec`.
* `PaperLib.Matrix.SpecialLinearGroup.inv_eq_reflection_mul_self_iff`,
  `PaperLib.Matrix.SpecialLinearGroup.trace_eq_two_mul_of_inv_eq_reflection`,
  `PaperLib.Matrix.SpecialLinearGroup.abs_trace_eq_two_of_inv_eq_reflection_of_coord_eigenvector`.
* `PaperLib.Matrix.isRoot_charpoly_iff_hasEigenvalue`,
  `PaperLib.Matrix.exists_nonzero_mulVec_of_isRoot_charpoly`,
  `PaperLib.Matrix.cramer_mulVec_eq`, `PaperLib.Matrix.eigenvector_det_ne_zero`.
* `PaperLib.Matrix.SpecialLinearGroup.charpoly_fin_two`,
  `PaperLib.Matrix.SpecialLinearGroup.isRoot_charpoly_iff`,
  `PaperLib.Matrix.SpecialLinearGroup.transpose_mulVec_perp`.
* `PaperLib.Matrix.SpecialLinearGroup.minEigNorm_def`,
  `PaperLib.Matrix.SpecialLinearGroup.maxEigNorm_def`,
  `PaperLib.Matrix.SpecialLinearGroup.minEigNorm_pos`,
  `PaperLib.Matrix.SpecialLinearGroup.minEigNorm_le_one`,
  `PaperLib.Matrix.SpecialLinearGroup.one_le_maxEigNorm`,
  `PaperLib.Matrix.SpecialLinearGroup.minEigNorm_mul_maxEigNorm`,
  `PaperLib.Matrix.SpecialLinearGroup.minEigNorm_add_maxEigNorm`,
  `PaperLib.Matrix.SpecialLinearGroup.minEigNorm_lt_one_iff`,
  `PaperLib.Matrix.SpecialLinearGroup.minEigNorm_eq_one_iff`,
  `PaperLib.Matrix.SpecialLinearGroup.maxEigNorm_eq_inv_minEigNorm`,
  `PaperLib.Matrix.SpecialLinearGroup.hyperbolic_real_eigenvalues`,
  `PaperLib.Matrix.SpecialLinearGroup.parabolic_unique_eigenvalue`,
  `PaperLib.Matrix.SpecialLinearGroup.elliptic_complex_conj_eigenvalues`,
  `PaperLib.Matrix.SpecialLinearGroup.sl2r_partition`,
  `PaperLib.Matrix.SpecialLinearGroup.minEigNorm_le_norm_le_maxEigNorm_of_isRoot_charpoly`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_isRoot_charpoly_norm_eq_minEigNorm`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_isRoot_charpoly_norm_eq_maxEigNorm`,
  `PaperLib.Matrix.SpecialLinearGroup.minEigNorm_pow`,
  `PaperLib.Matrix.SpecialLinearGroup.maxEigNorm_pow`.
* `PaperLib.Matrix.SpecialLinearGroup.tendsto_minEigNorm_zero_iff_tendsto_abs_trace_atTop`,
  `PaperLib.Matrix.SpecialLinearGroup.one_le_l2OpNorm`,
  `PaperLib.Matrix.SpecialLinearGroup.trace_recurrence_doubling`,
  `PaperLib.Matrix.SpecialLinearGroup.tendsto_abs_atTop_of_trace_recurrence_doubling`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
* S. Lang, *Algebra*, revised 3rd ed., Springer, 2002, DOI `10.1007/978-1-4613-0041-0`.
* M. Kolář and M. K. Ali, *Trace maps of general substitutional sequences*, Phys. Rev. B **42**
  (1990), 1062–1067, DOI `10.1103/physrevb.42.1062`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped MatrixGroups

/-! ### 1. Reflection Matrix and `2 × 2` Matrix Eigenvalue / Cramer Identities -/

section ReflectionAndTwoByTwo

/-- Diagonal reflection matrix `diag(1, -1)`. -/
@[expose]
def reflectionDiag (R : Type*) [Zero R] [One R] [Neg R] : _root_.Matrix (Fin 2) (Fin 2) R :=
  _root_.Matrix.of ![![1, 0], ![0, -1]]

/-- Definitional expansion of `PaperLib.Matrix.reflectionDiag`. -/
theorem reflectionDiag_def (R : Type*) [Zero R] [One R] [Neg R] :
    reflectionDiag R = _root_.Matrix.of ![![1, 0], ![0, -1]] :=
  rfl

/-- Top-left entry of `reflectionDiag R`. -/
@[simp]
theorem reflectionDiag_apply_zero_zero (R : Type*) [Zero R] [One R] [Neg R] :
    reflectionDiag R 0 0 = 1 :=
  rfl

/-- Top-right entry of `reflectionDiag R`. -/
@[simp]
theorem reflectionDiag_apply_zero_one (R : Type*) [Zero R] [One R] [Neg R] :
    reflectionDiag R 0 1 = 0 :=
  rfl

/-- Bottom-left entry of `reflectionDiag R`. -/
@[simp]
theorem reflectionDiag_apply_one_zero (R : Type*) [Zero R] [One R] [Neg R] :
    reflectionDiag R 1 0 = 0 :=
  rfl

/-- Bottom-right entry of `reflectionDiag R`. -/
@[simp]
theorem reflectionDiag_apply_one_one (R : Type*) [Zero R] [One R] [Neg R] :
    reflectionDiag R 1 1 = -1 :=
  rfl

/-- `reflectionDiag R` squares to `1`. -/
@[simp]
theorem reflectionDiag_sq (R : Type*) [Ring R] : reflectionDiag R ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Multiplying `reflectionDiag R` by itself yields `1`. -/
@[simp]
theorem reflectionDiag_mul_self (R : Type*) [Ring R] :
    reflectionDiag R * reflectionDiag R = 1 := by
  simpa [sq] using reflectionDiag_sq R

/-- `reflectionDiag R` is symmetric. -/
@[simp]
theorem reflectionDiag_transpose (R : Type*) [Zero R] [One R] [Neg R] :
    (reflectionDiag R)ᵀ = reflectionDiag R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Over any commutative ring `R`, `reflectionDiag R` has determinant `-1`. -/
@[simp]
theorem det_reflectionDiag (R : Type*) [CommRing R] : (reflectionDiag R).det = -1 := by
  simp [Matrix.det_fin_two]

/-- Action of `Matrix.reflectionDiag R` on a `2`-vector `![a, b]`. -/
theorem reflectionDiag_mulVec (R : Type*) [Ring R] (a b : R) :
    reflectionDiag R *ᵥ ![a, b] = ![a, -b] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Over any field `F`, `μ : F` is a root of `M.charpoly` if and only if `μ` is an eigenvalue
of `Matrix.toLin' M`. -/
theorem isRoot_charpoly_iff_hasEigenvalue {F : Type*} [Field F]
    (M : Matrix (Fin 2) (Fin 2) F) (μ : F) :
    M.charpoly.IsRoot μ ↔ Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
  rw [← Matrix.charpoly_toLin' M, Module.End.hasEigenvalue_iff_isRoot_charpoly]

/-- Over any field `F`, every root `μ : F` of `M.charpoly` admits a nonzero eigenvector
`v : Fin 2 → F` satisfying `M *ᵥ v = μ • v`. -/
theorem exists_nonzero_mulVec_of_isRoot_charpoly {F : Type*} [Field F]
    (M : Matrix (Fin 2) (Fin 2) F) (μ : F) (hμ : M.charpoly.IsRoot μ) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  have heig : Module.End.HasEigenvalue (Matrix.toLin' M) μ :=
    (isRoot_charpoly_iff_hasEigenvalue M μ).mp hμ
  obtain ⟨v, hv_mem, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp heig)
  exact ⟨v, hv_ne, by simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv_mem⟩

/-- Two-dimensional Cramer eigenvector identity: for any `2 × 2` matrix `M` over a commutative
ring `R` with eigenvectors `M *ᵥ v = l₁ • v` and `M *ᵥ w = l₂ • w`, every vector `x : Fin 2 → R`
satisfies `(v 0 * w 1 - w 0 * v 1) • (M *ᵥ x) = (l₁ * (w 1 * x 0 - w 0 * x 1)) • v +
(l₂ * (-v 1 * x 0 + v 0 * x 1)) • w`. -/
theorem cramer_mulVec_eq {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    {v w : Fin 2 → R} {l₁ l₂ : R}
    (hv : M *ᵥ v = l₁ • v) (hw : M *ᵥ w = l₂ • w) (x : Fin 2 → R) :
    (v 0 * w 1 - w 0 * v 1) • (M *ᵥ x) =
      (l₁ * (w 1 * x 0 - w 0 * x 1)) • v + (l₂ * (-v 1 * x 0 + v 0 * x 1)) • w := by
  have hx : (v 0 * w 1 - w 0 * v 1) • x =
      (w 1 * x 0 - w 0 * x 1) • v + (-v 1 * x 0 + v 0 * x 1) • w := by
    ext i
    fin_cases i <;> simp <;> ring
  have hM := congrArg (M *ᵥ ·) hx
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv, hw,
    smul_smul, smul_smul, mul_comm _ l₁, mul_comm _ l₂] at hM
  exact hM

/-- Over any field `F`, nonzero eigenvectors `v, w : Fin 2 → F` corresponding to distinct
eigenvalues `l₁ ≠ l₂` have nonzero determinant `v 0 * w 1 - w 0 * v 1 ≠ 0`. -/
theorem eigenvector_det_ne_zero {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F)
    {v w : Fin 2 → F} {l₁ l₂ : F}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : M *ᵥ v = l₁ • v) (hw : M *ᵥ w = l₂ • w)
    (hne : l₁ ≠ l₂) :
    v 0 * w 1 - w 0 * v 1 ≠ 0 := by
  intro hdet
  have hcol : ∃ c : F, v = c • w := by
    by_cases hw0' : w 0 = 0
    · have hw1' : w 1 ≠ 0 := by
        intro hw1'
        apply hw0
        ext i
        fin_cases i <;> simp [hw0', hw1']
      refine ⟨v 1 / w 1, ?_⟩
      ext i
      fin_cases i
      · have h0' : v 0 * w 1 = 0 := by simpa [hw0'] using hdet
        simp [mul_eq_zero.mp h0' |>.resolve_right hw1', hw0']
      · simp [div_mul_cancel₀ _ hw1']
    · refine ⟨v 0 / w 0, ?_⟩
      ext i
      fin_cases i
      · simp [div_mul_cancel₀ _ hw0']
      · have h1' : v 1 = (v 0 / w 0) * w 1 := by
          field_simp [hw0']
          linear_combination -hdet
        simpa [smul_eq_mul] using h1'
  obtain ⟨c, rfl⟩ := hcol
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv0 (zero_smul F w)
  have heq : ((l₁ - l₂) * c) • w = 0 := by
    rw [sub_mul, sub_smul, mul_smul, mul_smul, ← hv, Matrix.mulVec_smul, hw, smul_comm c l₂ w,
      sub_self]
  rcases smul_eq_zero.mp heq with hcoef | hwz
  · exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hcoef).resolve_right hc0))
  · exact hw0 hwz

end ReflectionAndTwoByTwo

namespace SpecialLinearGroup

open scoped MatrixGroups

/-! ### 2. `SL(2, R)` Reflection Conjugation, Characteristic Polynomial, and Transpose Duality -/

section ReflectionSymmetry

/-- For `M : SL(2, R)` over a commutative ring `R`,
`M⁻¹ = PaperLib.Matrix.reflectionDiag R * M * PaperLib.Matrix.reflectionDiag R` holds if and only
if the two diagonal entries of `M` coincide. -/
theorem inv_eq_reflection_mul_self_iff {R : Type*} [CommRing R] (M : SL(2, R)) :
    ((M⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
        reflectionDiag R * (M : Matrix (Fin 2) (Fin 2) R) * reflectionDiag R ↔
      (M : Matrix (Fin 2) (Fin 2) R) 0 0 = (M : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  rw [_root_.Matrix.SpecialLinearGroup.coe_inv, _root_.Matrix.adjugate_fin_two]
  constructor
  · intro h
    have h00 := congr_fun₂ h 0 0
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact h00.symm
  · intro hdiag
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [_root_.Matrix.mul_apply, Fin.sum_univ_two, hdiag]

/-- If `M : SL(2, R)` satisfies
`M⁻¹ = PaperLib.Matrix.reflectionDiag R * M * PaperLib.Matrix.reflectionDiag R`, then its trace
equals `2 * M 0 0`. -/
theorem trace_eq_two_mul_of_inv_eq_reflection {R : Type*} [CommRing R] (M : SL(2, R))
    (h : ((M⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      reflectionDiag R * (M : Matrix (Fin 2) (Fin 2) R) * reflectionDiag R) :
    (M : Matrix (Fin 2) (Fin 2) R).trace = 2 * (M : Matrix (Fin 2) (Fin 2) R) 0 0 := by
  have hdiag := (inv_eq_reflection_mul_self_iff M).mp h
  rw [_root_.Matrix.trace_fin_two, ← hdiag, two_mul]

/-- If `M : SL(2, ℝ)` satisfies
`M⁻¹ = PaperLib.Matrix.reflectionDiag ℝ * M * PaperLib.Matrix.reflectionDiag ℝ` and admits either
standard coordinate vector `![1, 0]` or `![0, 1]` as an eigenvector, then `|M.trace| = 2`. -/
theorem abs_trace_eq_two_of_inv_eq_reflection_of_coord_eigenvector (M : SL(2, ℝ)) {μ : ℝ}
    (hinv : ((M⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      reflectionDiag ℝ * (M : Matrix (Fin 2) (Fin 2) ℝ) * reflectionDiag ℝ)
    (hvec : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = μ • ![1, 0] ∨
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] = μ • ![0, 1]) :
    |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 := by
  have hdiag := (inv_eq_reflection_mul_self_iff M).mp hinv
  have htr := trace_eq_two_mul_of_inv_eq_reflection M hinv
  have hdet := M.det_coe
  rw [_root_.Matrix.det_fin_two, ← hdiag, ← sq] at hdet
  have hsq : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 = 1 := by
    rcases hvec with h0 | h1
    · have h10 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
        simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
      linear_combination hdet + (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * h10
    · have h01 : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
        simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
      linear_combination hdet + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * h01
  have habs : |(M : Matrix (Fin 2) (Fin 2) ℝ) 0 0| = 1 := by
    nlinarith [sq_abs ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
      abs_nonneg ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0)]
  rw [htr, abs_mul, abs_two, habs, mul_one]

end ReflectionSymmetry

section CharpolyAndCramer

/-- Characteristic polynomial of `M : SL(2, R)` over any commutative ring `R`:
`charpoly M = X ^ 2 - C (trace M) * X + 1`. -/
theorem charpoly_fin_two {R : Type*} [CommRing R] (M : SL(2, R)) :
    (M : Matrix (Fin 2) (Fin 2) R).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (M : Matrix (Fin 2) (Fin 2) R).trace * Polynomial.X + 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact Subsingleton.elim _ _
  · rw [_root_.Matrix.charpoly_fin_two, M.det_coe, map_one]

/-- Over any commutative ring `R`, `μ : R` is a root of the characteristic polynomial of
`M : SL(2, R)` if and only if `μ ^ 2 - (trace M) * μ + 1 = 0`. -/
theorem isRoot_charpoly_iff {R : Type*} [CommRing R] (M : SL(2, R)) (μ : R) :
    (M : Matrix (Fin 2) (Fin 2) R).charpoly.IsRoot μ ↔
      μ ^ 2 - (M : Matrix (Fin 2) (Fin 2) R).trace * μ + 1 = 0 := by
  rw [Polynomial.IsRoot.def, charpoly_fin_two]
  simp

/-- If `v : Fin 2 → R` is an `l₁`-eigenvector of `M : SL(2, R)` and `l₁ * l₂ = 1`, then the
perpendicular vector `![-v 1, v 0]` is an `l₂`-eigenvector of the transpose `Mᵀ`. -/
theorem transpose_mulVec_perp {R : Type*} [CommRing R] (M : SL(2, R))
    {v : Fin 2 → R} {l₁ l₂ : R}
    (hv : (M : Matrix (Fin 2) (Fin 2) R) *ᵥ v = l₁ • v) (hprod : l₁ * l₂ = 1) :
    (M : Matrix (Fin 2) (Fin 2) R)ᵀ *ᵥ ![-v 1, v 0] = l₂ • ![-v 1, v 0] := by
  have hdet := M.det_coe
  rw [Matrix.det_fin_two] at hdet
  have h0 : (M : Matrix (Fin 2) (Fin 2) R) 0 0 * v 0 + (M : Matrix (Fin 2) (Fin 2) R) 0 1 * v 1 =
      l₁ * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
  have h1 : (M : Matrix (Fin 2) (Fin 2) R) 1 0 * v 0 + (M : Matrix (Fin 2) (Fin 2) R) 1 1 * v 1 =
      l₁ * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
  ext i
  fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  · calc (M : Matrix (Fin 2) (Fin 2) R) 0 0 * -v 1 + (M : Matrix (Fin 2) (Fin 2) R) 1 0 * v 0
        = ((M : Matrix (Fin 2) (Fin 2) R) 0 0 * v 1 -
            (M : Matrix (Fin 2) (Fin 2) R) 1 0 * v 0) * (-1) := by ring
      _ = ((M : Matrix (Fin 2) (Fin 2) R) 0 0 * v 1 -
            (M : Matrix (Fin 2) (Fin 2) R) 1 0 * v 0) * (-(l₁ * l₂)) := by rw [hprod]
      _ = l₂ * ((M : Matrix (Fin 2) (Fin 2) R) 1 0 * (l₁ * v 0) -
            (M : Matrix (Fin 2) (Fin 2) R) 0 0 * (l₁ * v 1)) := by ring
      _ = l₂ * ((M : Matrix (Fin 2) (Fin 2) R) 1 0 *
              ((M : Matrix (Fin 2) (Fin 2) R) 0 0 * v 0 +
                (M : Matrix (Fin 2) (Fin 2) R) 0 1 * v 1) -
            (M : Matrix (Fin 2) (Fin 2) R) 0 0 *
              ((M : Matrix (Fin 2) (Fin 2) R) 1 0 * v 0 +
                (M : Matrix (Fin 2) (Fin 2) R) 1 1 * v 1)) := by rw [h0, h1]
      _ = l₂ * -v 1 * ((M : Matrix (Fin 2) (Fin 2) R) 0 0 * (M : Matrix (Fin 2) (Fin 2) R) 1 1 -
            (M : Matrix (Fin 2) (Fin 2) R) 0 1 * (M : Matrix (Fin 2) (Fin 2) R) 1 0) := by ring
      _ = l₂ * -v 1 := by rw [hdet, mul_one]
  · calc (M : Matrix (Fin 2) (Fin 2) R) 0 1 * -v 1 + (M : Matrix (Fin 2) (Fin 2) R) 1 1 * v 0
        = ((M : Matrix (Fin 2) (Fin 2) R) 1 1 * v 0 -
            (M : Matrix (Fin 2) (Fin 2) R) 0 1 * v 1) * 1 := by ring
      _ = ((M : Matrix (Fin 2) (Fin 2) R) 1 1 * v 0 -
            (M : Matrix (Fin 2) (Fin 2) R) 0 1 * v 1) * (l₁ * l₂) := by rw [hprod]
      _ = l₂ * ((M : Matrix (Fin 2) (Fin 2) R) 1 1 * (l₁ * v 0) -
            (M : Matrix (Fin 2) (Fin 2) R) 0 1 * (l₁ * v 1)) := by ring
      _ = l₂ * ((M : Matrix (Fin 2) (Fin 2) R) 1 1 *
              ((M : Matrix (Fin 2) (Fin 2) R) 0 0 * v 0 +
                (M : Matrix (Fin 2) (Fin 2) R) 0 1 * v 1) -
            (M : Matrix (Fin 2) (Fin 2) R) 0 1 *
              ((M : Matrix (Fin 2) (Fin 2) R) 1 0 * v 0 +
                (M : Matrix (Fin 2) (Fin 2) R) 1 1 * v 1)) := by rw [h0, h1]
      _ = l₂ * v 0 * ((M : Matrix (Fin 2) (Fin 2) R) 0 0 * (M : Matrix (Fin 2) (Fin 2) R) 1 1 -
            (M : Matrix (Fin 2) (Fin 2) R) 0 1 * (M : Matrix (Fin 2) (Fin 2) R) 1 0) := by ring
      _ = l₂ * v 0 := by rw [hdet, mul_one]

end CharpolyAndCramer

/-! ### 3. Classification of `SL(2, ℝ)` and Eigenvalue Moduli -/

section ClassificationAndModuli

/-- Smaller eigenvalue modulus of `M : SL(2, ℝ)`:
`(|tr M| - √((tr M)^2 - 4)) / 2` when `2 ≤ |tr M|`, and `1` when `|tr M| < 2`. -/
@[expose]
noncomputable def minEigNorm (M : SL(2, ℝ)) : ℝ :=
  if 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| then
    (|(M : Matrix (Fin 2) (Fin 2) ℝ).trace| -
      √((M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4)) / 2
  else 1

/-- Definitional expansion of `PaperLib.Matrix.SpecialLinearGroup.minEigNorm`. -/
theorem minEigNorm_def (M : SL(2, ℝ)) :
    minEigNorm M =
      if 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| then
        (|(M : Matrix (Fin 2) (Fin 2) ℝ).trace| -
          √((M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4)) / 2
      else 1 :=
  rfl

/-- Larger eigenvalue modulus of `M : SL(2, ℝ)`:
`(|tr M| + √((tr M)^2 - 4)) / 2` when `2 ≤ |tr M|`, and `1` when `|tr M| < 2`. -/
@[expose]
noncomputable def maxEigNorm (M : SL(2, ℝ)) : ℝ :=
  if 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| then
    (|(M : Matrix (Fin 2) (Fin 2) ℝ).trace| +
      √((M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4)) / 2
  else 1

/-- Definitional expansion of `PaperLib.Matrix.SpecialLinearGroup.maxEigNorm`. -/
theorem maxEigNorm_def (M : SL(2, ℝ)) :
    maxEigNorm M =
      if 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| then
        (|(M : Matrix (Fin 2) (Fin 2) ℝ).trace| +
          √((M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4)) / 2
      else 1 :=
  rfl

private theorem minEigNorm_eq_binetRootMinus {M : SL(2, ℝ)}
    (htr : 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    minEigNorm M =
      PaperLib.Polynomial.Chebyshev.binetRootMinus |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  rw [minEigNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd htr h,
    PaperLib.Polynomial.Chebyshev.binetRootMinus_def, sq_abs]

private theorem maxEigNorm_eq_binetRootPlus {M : SL(2, ℝ)}
    (htr : 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    maxEigNorm M =
      PaperLib.Polynomial.Chebyshev.binetRootPlus |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  rw [maxEigNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd htr h,
    PaperLib.Polynomial.Chebyshev.binetRootPlus_def, sq_abs]

/-- `minEigNorm M` is strictly positive for every `M : SL(2, ℝ)`. -/
theorem minEigNorm_pos (M : SL(2, ℝ)) : 0 < minEigNorm M := by
  by_cases htr : 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|
  · rw [minEigNorm_eq_binetRootMinus htr]
    exact (PaperLib.Polynomial.Chebyshev.binetRoot_bounds htr).2.1
  · rw [minEigNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h htr]
    exact zero_lt_one

/-- `minEigNorm M ≤ 1` for every `M : SL(2, ℝ)`. -/
theorem minEigNorm_le_one (M : SL(2, ℝ)) : minEigNorm M ≤ 1 := by
  by_cases htr : 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|
  · rw [minEigNorm_eq_binetRootMinus htr]
    exact (PaperLib.Polynomial.Chebyshev.binetRoot_bounds htr).2.2
  · rw [minEigNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h htr]

/-- `1 ≤ maxEigNorm M` for every `M : SL(2, ℝ)`. -/
theorem one_le_maxEigNorm (M : SL(2, ℝ)) : 1 ≤ maxEigNorm M := by
  by_cases htr : 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|
  · rw [maxEigNorm_eq_binetRootPlus htr]
    exact (PaperLib.Polynomial.Chebyshev.binetRoot_bounds htr).1
  · rw [maxEigNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h htr]

/-- Product of the extremal eigenvalue moduli of `M : SL(2, ℝ)` is `1`. -/
theorem minEigNorm_mul_maxEigNorm (M : SL(2, ℝ)) : minEigNorm M * maxEigNorm M = 1 := by
  by_cases htr : 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|
  · rw [minEigNorm_eq_binetRootMinus htr, maxEigNorm_eq_binetRootPlus htr, mul_comm]
    exact PaperLib.Polynomial.Chebyshev.binetRootPlus_mul_binetRootMinus htr
  · rw [minEigNorm_def, maxEigNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h htr,
      ite_eq_right_iff.mpr fun h ↦ absurd h htr, mul_one]

/-- Sum of the extremal eigenvalue moduli of `M : SL(2, ℝ)` equals `max 2 |M.trace|`. -/
theorem minEigNorm_add_maxEigNorm (M : SL(2, ℝ)) :
    minEigNorm M + maxEigNorm M = max 2 |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  by_cases htr : 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|
  · rw [minEigNorm_eq_binetRootMinus htr, maxEigNorm_eq_binetRootPlus htr, add_comm,
      PaperLib.Polynomial.Chebyshev.binetRootPlus_add_binetRootMinus, max_eq_right htr]
  · rw [minEigNorm_def, maxEigNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h htr,
      ite_eq_right_iff.mpr fun h ↦ absurd h htr, max_eq_left (le_of_not_ge htr)]
    norm_num

/-- `minEigNorm M < 1` if and only if `M` is hyperbolic (`2 < |M.trace|`). -/
theorem minEigNorm_lt_one_iff (M : SL(2, ℝ)) :
    minEigNorm M < 1 ↔ 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    rcases lt_or_eq_of_le hnot with hlt2 | heq2
    · rw [minEigNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt2)] at hlt
      exact lt_irrefl 1 hlt
    · rw [minEigNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd heq2.ge h, ← sq_abs, heq2] at hlt
      norm_num at hlt
  · intro hgt
    have hge : 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := hgt.le
    have hlt' : minEigNorm M < maxEigNorm M := by
      rw [minEigNorm_eq_binetRootMinus hge, maxEigNorm_eq_binetRootPlus hge]
      exact PaperLib.Polynomial.Chebyshev.binetRootMinus_lt_binetRootPlus hgt
    have hle := minEigNorm_le_one M
    have hmul := minEigNorm_mul_maxEigNorm M
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · rw [h, one_mul] at hmul
      linarith

/-- `minEigNorm M = 1` if and only if `|M.trace| ≤ 2`. -/
theorem minEigNorm_eq_one_iff (M : SL(2, ℝ)) :
    minEigNorm M = 1 ↔ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := by
  have h := (minEigNorm_lt_one_iff M).not
  push Not at h
  exact ⟨fun heq ↦ h.mp (by rw [heq]), fun hle ↦ le_antisymm (minEigNorm_le_one M) (h.mpr hle)⟩

/-- `maxEigNorm M` is the reciprocal `(minEigNorm M)⁻¹`. -/
theorem maxEigNorm_eq_inv_minEigNorm (M : SL(2, ℝ)) :
    maxEigNorm M = (minEigNorm M)⁻¹ :=
  eq_inv_of_mul_eq_one_right (minEigNorm_mul_maxEigNorm M)

private theorem exists_unit_mulVec_of_isRoot_charpoly (M : Matrix (Fin 2) (Fin 2) ℝ)
    (μ : ℝ) (hμ : M.charpoly.IsRoot μ) :
    ∃ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = 1 ∧ M *ᵥ v = μ • v := by
  obtain ⟨v₀, hv₀, hmul⟩ := exists_nonzero_mulVec_of_isRoot_charpoly M μ hμ
  have hsum_pos : 0 < v₀ 0 ^ 2 + v₀ 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : v₀ 0 = 0 := by nlinarith [sq_nonneg (v₀ 0), sq_nonneg (v₀ 1)]
    have h1 : v₀ 1 = 0 := by nlinarith [sq_nonneg (v₀ 0), sq_nonneg (v₀ 1)]
    apply hv₀
    ext i
    fin_cases i <;> simp [h0, h1]
  set r : ℝ := √(v₀ 0 ^ 2 + v₀ 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
  have hr_sq : r ^ 2 = v₀ 0 ^ 2 + v₀ 1 ^ 2 := Real.sq_sqrt hsum_pos.le
  refine ⟨r⁻¹ • v₀, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc (r⁻¹ * v₀ 0) ^ 2 + (r⁻¹ * v₀ 1) ^ 2
        = (v₀ 0 ^ 2 + v₀ 1 ^ 2) / r ^ 2 := by ring
      _ = r ^ 2 / r ^ 2 := by rw [hr_sq]
      _ = 1 := div_self (pow_ne_zero 2 hr_pos.ne')
  · rw [_root_.Matrix.mulVec_smul, hmul, smul_comm]

private theorem isRoot_map_ofRealHom_iff (M : SL(2, ℝ)) (μ : ℂ) :
    (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔
      μ ^ 2 - ((M : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) * μ + 1 = 0 := by
  rw [isRoot_charpoly_iff]
  have htrC : ((M.map Complex.ofRealHom : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((M : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) := by
    simp [_root_.Matrix.trace_fin_two]
  rw [htrC]

private theorem isRoot_map_ofRealHom_ofReal_iff (M : SL(2, ℝ)) (r : ℝ) :
    (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot (r : ℂ) ↔
      (M : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot r := by
  rw [isRoot_map_ofRealHom_iff, isRoot_charpoly_iff]
  have hcast : (r : ℂ) ^ 2 - ((M : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) * (r : ℂ) + 1 =
      ((r ^ 2 - (M : Matrix (Fin 2) (Fin 2) ℝ).trace * r + 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_eq_zero]

/-- **Hyperbolic regime (`2 < |tr M|`)**: `M : SL(2, ℝ)` admits distinct real eigenvalues
`l₁, l₂ : ℝ` with `l₁ * l₂ = 1`, `l₁ + l₂ = tr M`, `|l₁| = minEigNorm M < 1`,
`1 < |l₂| = maxEigNorm M`, characterizing all real roots of `M.charpoly`, together with unit
Euclidean eigenvectors `v, w : Fin 2 → ℝ`. -/
theorem hyperbolic_real_eigenvalues (M : SL(2, ℝ))
    (htr : 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ l₁ l₂ : ℝ, ∃ v w : Fin 2 → ℝ,
      l₁ ≠ l₂ ∧
      l₁ * l₂ = 1 ∧
      l₁ + l₂ = (M : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      |l₁| < 1 ∧
      1 < |l₂| ∧
      |l₁| = minEigNorm M ∧
      |l₂| = maxEigNorm M ∧
      (∀ μ : ℝ, (M : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot μ ↔ μ = l₁ ∨ μ = l₂) ∧
      v 0 ^ 2 + v 1 ^ 2 = 1 ∧
      w 0 ^ 2 + w 1 ^ 2 = 1 ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = l₁ • v ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = l₂ • w := by
  set t : ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ).trace
  set s : ℝ := if 0 ≤ t then 1 else -1
  have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul : s * |t| = t := by
    dsimp [s]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [abs_of_neg (lt_of_not_ge h0)]
      ring
  set l₁ : ℝ := s * PaperLib.Polynomial.Chebyshev.binetRootMinus |t|
  set l₂ : ℝ := s * PaperLib.Polynomial.Chebyshev.binetRootPlus |t|
  have hge : 2 ≤ |t| := htr.le
  have hbounds := PaperLib.Polynomial.Chebyshev.binetRoot_bounds hge
  have hprod : l₁ * l₂ = 1 := by
    calc l₁ * l₂
        = (s * s) * (PaperLib.Polynomial.Chebyshev.binetRootPlus |t| *
            PaperLib.Polynomial.Chebyshev.binetRootMinus |t|) := by ring
      _ = 1 * 1 := by
          rw [hs_sq, PaperLib.Polynomial.Chebyshev.binetRootPlus_mul_binetRootMinus hge]
      _ = 1 := mul_one 1
  have hsum : l₁ + l₂ = t := by
    calc l₁ + l₂
        = s * (PaperLib.Polynomial.Chebyshev.binetRootPlus |t| +
            PaperLib.Polynomial.Chebyshev.binetRootMinus |t|) := by ring
      _ = s * |t| := by rw [PaperLib.Polynomial.Chebyshev.binetRootPlus_add_binetRootMinus]
      _ = t := hs_mul
  have habs1 : |l₁| = minEigNorm M := by
    rw [abs_mul, hs_abs, one_mul, abs_of_pos hbounds.2.1, minEigNorm_eq_binetRootMinus hge]
  have habs2 : |l₂| = maxEigNorm M := by
    rw [abs_mul, hs_abs, one_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one hbounds.1),
      maxEigNorm_eq_binetRootPlus hge]
  have hlt1 : |l₁| < 1 := habs1 ▸ (minEigNorm_lt_one_iff M).mpr htr
  have hgt2 : 1 < |l₂| := by
    have habs_prod : |l₁| * |l₂| = 1 := by rw [← abs_mul, hprod, abs_one]
    nlinarith [abs_nonneg l₁, abs_nonneg l₂]
  have hne : l₁ ≠ l₂ := fun h ↦ by linarith [h ▸ hlt1]
  have hroots : ∀ μ : ℝ, (M : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot μ ↔ μ = l₁ ∨ μ = l₂ := by
    intro μ
    rw [isRoot_charpoly_iff]
    have hfac : μ ^ 2 - t * μ + 1 = (μ - l₁) * (μ - l₂) := by
      rw [← hsum, ← hprod]
      ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  obtain ⟨v, hv_norm, hv_vec⟩ :=
    exists_unit_mulVec_of_isRoot_charpoly M l₁ ((hroots l₁).mpr (Or.inl rfl))
  obtain ⟨w, hw_norm, hw_vec⟩ :=
    exists_unit_mulVec_of_isRoot_charpoly M l₂ ((hroots l₂).mpr (Or.inr rfl))
  exact ⟨l₁, l₂, v, w, hne, hprod, hsum, hlt1, hgt2, habs1, habs2, hroots,
    hv_norm, hw_norm, hv_vec, hw_vec⟩

/-- **Parabolic regime (`|tr M| = 2`)**: `M : SL(2, ℝ)` has a single repeated eigenvalue
`l₁ ∈ {1, -1}` such that every complex root of `(M.map Complex.ofRealHom).charpoly` equals
`(l₁ : ℂ)`. -/
theorem parabolic_unique_eigenvalue (M : SL(2, ℝ))
    (htr : |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2) :
    ∃ l₁ : ℝ, (l₁ = 1 ∨ l₁ = -1) ∧
      ∀ μ : ℂ, (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔
        μ = (l₁ : ℂ) := by
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 2) |>.mp htr with hpos | hneg
  · refine ⟨1, Or.inl rfl, fun μ ↦ ?_⟩
    rw [isRoot_map_ofRealHom_iff, hpos]
    have hfac : μ ^ 2 - ((2 : ℝ) : ℂ) * μ + 1 = (μ - 1) ^ 2 := by
      push_cast
      ring
    rw [hfac, sq_eq_zero_iff, sub_eq_zero]
    simp
  · refine ⟨-1, Or.inr rfl, fun μ ↦ ?_⟩
    rw [isRoot_map_ofRealHom_iff, hneg]
    have hfac : μ ^ 2 - ((-2 : ℝ) : ℂ) * μ + 1 = (μ + 1) ^ 2 := by
      push_cast
      ring
    rw [hfac, sq_eq_zero_iff, add_eq_zero_iff_eq_neg]
    simp

/-- **Elliptic regime (`|tr M| < 2`)**: `M.charpoly` has no real roots, and
`(M.map Complex.ofRealHom).charpoly` has a complex conjugate pair of non-real unit-modulus roots
`l₁, l₂ : ℂ` with `l₂ = star l₁`, `l₁ + l₂ = tr M`, and `l₁ * l₂ = 1`. -/
theorem elliptic_complex_conj_eigenvalues (M : SL(2, ℝ))
    (htr : |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2) :
    (∀ μ : ℝ, ¬ (M : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot μ) ∧
      ∃ l₁ l₂ : ℂ,
        l₁ ∉ Set.range Complex.ofReal ∧
        l₂ = star l₁ ∧
        ‖l₁‖ = 1 ∧
        ‖l₂‖ = 1 ∧
        l₁ + l₂ = ((M : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) ∧
        l₁ * l₂ = 1 ∧
        ∀ μ : ℂ, (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔
          μ = l₁ ∨ μ = l₂ := by
  set t : ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ).trace
  have ht_sq : t ^ 2 < 4 := by
    have h := abs_lt.mp htr
    nlinarith
  have hno_real : ∀ μ : ℝ, ¬ (M : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot μ := by
    intro μ hroot
    rw [isRoot_charpoly_iff] at hroot
    have hpos : 0 < (μ - t / 2) ^ 2 + (4 - t ^ 2) / 4 := by
      nlinarith [sq_nonneg (μ - t / 2)]
    linarith
  set y : ℝ := √(4 - t ^ 2) / 2
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
  have hy_sq : y ^ 2 = (4 - t ^ 2) / 4 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  set l₁ : ℂ := ⟨t / 2, y⟩
  set l₂ : ℂ := star l₁
  have hnot_real : l₁ ∉ Set.range Complex.ofReal := by
    rintro ⟨r, hr⟩
    have him := congrArg Complex.im hr
    simp [l₁] at him
    linarith
  have hnsq : Complex.normSq l₁ = 1 := by
    rw [Complex.normSq_apply]
    change (t / 2) * (t / 2) + y * y = 1
    linear_combination hy_sq
  have hnorm1 : ‖l₁‖ = 1 := by
    nlinarith [norm_nonneg l₁, Complex.normSq_eq_norm_sq l₁]
  have hnorm2 : ‖l₂‖ = 1 := by
    rw [norm_star, hnorm1]
  have hsum : l₁ + l₂ = (t : ℂ) := by
    apply Complex.ext
    · simp [l₁, l₂]
    · simp [l₁, l₂]
  have hprod : l₁ * l₂ = 1 := by
    apply Complex.ext
    · simp only [l₁, l₂, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.one_re]
      linear_combination hy_sq
    · simp only [l₁, l₂, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.one_im]
      ring
  have hroots : ∀ μ : ℂ,
      (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔
        μ = l₁ ∨ μ = l₂ := by
    intro μ
    rw [isRoot_map_ofRealHom_iff]
    have hfac : μ ^ 2 - (t : ℂ) * μ + 1 = (μ - l₁) * (μ - l₂) := by
      rw [← hsum, ← hprod]
      ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨hno_real, l₁, l₂, hnot_real, rfl, hnorm1, hnorm2, hsum, hprod, hroots⟩

/-- **Three-regime spectral partition of `SL(2, ℝ)`**: every `M : SL(2, ℝ)` is either hyperbolic
(`2 < |tr M|`), parabolic (`|tr M| = 2`), or elliptic (`|tr M| < 2`). -/
theorem sl2r_partition (M : SL(2, ℝ)) :
    (2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      ∃ l₁ l₂ : ℝ, ∃ v w : Fin 2 → ℝ,
        l₁ ≠ l₂ ∧ l₁ * l₂ = 1 ∧
        l₁ + l₂ = (M : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
        |l₁| < 1 ∧ 1 < |l₂| ∧
        |l₁| = minEigNorm M ∧ |l₂| = maxEigNorm M ∧
        (∀ μ : ℝ, (M : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot μ ↔ μ = l₁ ∨ μ = l₂) ∧
        v 0 ^ 2 + v 1 ^ 2 = 1 ∧ w 0 ^ 2 + w 1 ^ 2 = 1 ∧
        (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = l₁ • v ∧
        (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = l₂ • w) ∨
    (|(M : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 ∧
      ∃ l₁ : ℝ, (l₁ = 1 ∨ l₁ = -1) ∧
        ∀ μ : ℂ, (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔
          μ = (l₁ : ℂ)) ∨
    (|(M : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 ∧
      (∀ μ : ℝ, ¬ (M : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot μ) ∧
      ∃ l₁ l₂ : ℂ,
        l₁ ∉ Set.range Complex.ofReal ∧ l₂ = star l₁ ∧
        ‖l₁‖ = 1 ∧ ‖l₂‖ = 1 ∧
        l₁ + l₂ = ((M : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) ∧ l₁ * l₂ = 1 ∧
        ∀ μ : ℂ, (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔
          μ = l₁ ∨ μ = l₂) := by
  rcases lt_trichotomy |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · exact Or.inr (Or.inr ⟨hlt, elliptic_complex_conj_eigenvalues M hlt⟩)
  · exact Or.inr (Or.inl ⟨heq, parabolic_unique_eigenvalue M heq⟩)
  · exact Or.inl ⟨hgt, hyperbolic_real_eigenvalues M hgt⟩

/-- Every complex root `μ : ℂ` of `(M.map Complex.ofRealHom).charpoly` satisfies
`minEigNorm M ≤ ‖μ‖ ∧ ‖μ‖ ≤ maxEigNorm M`. -/
theorem minEigNorm_le_norm_le_maxEigNorm_of_isRoot_charpoly (M : SL(2, ℝ)) {μ : ℂ}
    (hμ : (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ) :
    minEigNorm M ≤ ‖μ‖ ∧ ‖μ‖ ≤ maxEigNorm M := by
  rcases lt_trichotomy |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · obtain ⟨_, l₁, l₂, _, _, h1, h2, _, _, hroots⟩ := elliptic_complex_conj_eigenvalues M hlt
    have hmin : minEigNorm M = 1 := (minEigNorm_eq_one_iff M).mpr hlt.le
    have hmax : maxEigNorm M = 1 := by
      rw [maxEigNorm_eq_inv_minEigNorm, hmin, inv_one]
    rcases (hroots μ).mp hμ with rfl | rfl <;> simp [hmin, hmax, h1, h2]
  · obtain ⟨l₁, hpm, hroots⟩ := parabolic_unique_eigenvalue M heq
    have hmin : minEigNorm M = 1 := (minEigNorm_eq_one_iff M).mpr heq.le
    have hmax : maxEigNorm M = 1 := by
      rw [maxEigNorm_eq_inv_minEigNorm, hmin, inv_one]
    rw [(hroots μ).mp hμ]
    rcases hpm with rfl | rfl <;> simp [hmin, hmax]
  · obtain ⟨l₁, l₂, _, _, _, hprod, hsum, _, _, habs1, habs2, _, _⟩ :=
      hyperbolic_real_eigenvalues M hgt
    rw [isRoot_map_ofRealHom_iff] at hμ
    have hsumC : ((l₁ : ℂ) + (l₂ : ℂ)) = ((M : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) := by
      exact_mod_cast hsum
    have hprodC : ((l₁ : ℂ) * (l₂ : ℂ)) = 1 := by
      exact_mod_cast hprod
    have hfac : μ ^ 2 - ((M : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) * μ + 1 =
        (μ - (l₁ : ℂ)) * (μ - (l₂ : ℂ)) := by
      rw [← hsumC, ← hprodC]
      ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
    have hle : minEigNorm M ≤ maxEigNorm M :=
      (minEigNorm_le_one M).trans (one_le_maxEigNorm M)
    rcases hμ with rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, habs1]
      exact ⟨le_rfl, hle⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, habs2]
      exact ⟨hle, le_rfl⟩

/-- There exists a complex root of `(M.map Complex.ofRealHom).charpoly` whose modulus equals
`minEigNorm M`. -/
theorem exists_isRoot_charpoly_norm_eq_minEigNorm (M : SL(2, ℝ)) :
    ∃ μ : ℂ, (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ∧
      ‖μ‖ = minEigNorm M := by
  rcases lt_trichotomy |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · obtain ⟨_, l₁, l₂, _, _, h1, _, _, _, hroots⟩ := elliptic_complex_conj_eigenvalues M hlt
    exact ⟨l₁, (hroots l₁).mpr (Or.inl rfl), by rw [h1, (minEigNorm_eq_one_iff M).mpr hlt.le]⟩
  · obtain ⟨l₁, hpm, hroots⟩ := parabolic_unique_eigenvalue M heq
    refine ⟨(l₁ : ℂ), (hroots (l₁ : ℂ)).mpr rfl, ?_⟩
    rw [(minEigNorm_eq_one_iff M).mpr heq.le]
    rcases hpm with rfl | rfl <;> simp
  · obtain ⟨l₁, l₂, _, _, _, _, _, _, _, habs1, _, hroots, _⟩ :=
      hyperbolic_real_eigenvalues M hgt
    exact ⟨(l₁ : ℂ), (isRoot_map_ofRealHom_ofReal_iff M l₁).mpr ((hroots l₁).mpr (Or.inl rfl)),
      by rw [Complex.norm_real, Real.norm_eq_abs, habs1]⟩

/-- There exists a complex root of `(M.map Complex.ofRealHom).charpoly` whose modulus equals
`maxEigNorm M`. -/
theorem exists_isRoot_charpoly_norm_eq_maxEigNorm (M : SL(2, ℝ)) :
    ∃ μ : ℂ, (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ∧
      ‖μ‖ = maxEigNorm M := by
  rcases lt_trichotomy |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · obtain ⟨_, l₁, l₂, _, _, h1, _, _, _, hroots⟩ := elliptic_complex_conj_eigenvalues M hlt
    have hmin : minEigNorm M = 1 := (minEigNorm_eq_one_iff M).mpr hlt.le
    exact ⟨l₁, (hroots l₁).mpr (Or.inl rfl),
      by rw [h1, maxEigNorm_eq_inv_minEigNorm, hmin, inv_one]⟩
  · obtain ⟨l₁, hpm, hroots⟩ := parabolic_unique_eigenvalue M heq
    have hmin : minEigNorm M = 1 := (minEigNorm_eq_one_iff M).mpr heq.le
    refine ⟨(l₁ : ℂ), (hroots (l₁ : ℂ)).mpr rfl, ?_⟩
    rw [maxEigNorm_eq_inv_minEigNorm, hmin, inv_one]
    rcases hpm with rfl | rfl <;> simp
  · obtain ⟨l₁, l₂, _, _, _, _, _, _, _, _, habs2, hroots, _⟩ :=
      hyperbolic_real_eigenvalues M hgt
    exact ⟨(l₂ : ℂ), (isRoot_map_ofRealHom_ofReal_iff M l₂).mpr ((hroots l₂).mpr (Or.inr rfl)),
      by rw [Complex.norm_real, Real.norm_eq_abs, habs2]⟩

/-- Power law for the smaller eigenvalue modulus: `minEigNorm (M ^ N) = minEigNorm M ^ N` for
every `M : SL(2, ℝ)` and every `N : ℕ`. -/
theorem minEigNorm_pow (M : SL(2, ℝ)) (N : ℕ) :
    minEigNorm (M ^ N) = minEigNorm M ^ N := by
  by_cases htr : 2 ≤ |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|
  · have hC_abs : (Polynomial.Chebyshev.C ℝ (N : ℤ)).eval
        |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| = maxEigNorm M ^ N + minEigNorm M ^ N := by
      rw [PaperLib.Polynomial.Chebyshev.C_eval_eq_pow_binet htr N,
        maxEigNorm_eq_binetRootPlus htr, minEigNorm_eq_binetRootMinus htr]
    set a : ℝ := maxEigNorm M
    set b : ℝ := minEigNorm M
    have ha_ge : 1 ≤ a := one_le_maxEigNorm M
    have hb_pos : 0 < b := minEigNorm_pos M
    have hb_le : b ≤ 1 := minEigNorm_le_one M
    have hab : a * b = 1 := mul_comm b a ▸ minEigNorm_mul_maxEigNorm M
    have habN : a ^ N * b ^ N = 1 := by rw [← mul_pow, hab, one_pow]
    have hsum_pos : 0 < a ^ N + b ^ N := by positivity
    have htr_pow : |((M ^ N : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| = a ^ N + b ^ N := by
      rw [trace_pow_eq_chebyshevC]
      rcases le_total 0 (M : Matrix (Fin 2) (Fin 2) ℝ).trace with h0 | h0
      · rw [abs_of_nonneg h0] at hC_abs
        rw [hC_abs, abs_of_pos hsum_pos]
      · have hneg : (M : Matrix (Fin 2) (Fin 2) ℝ).trace =
            -|(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
          rw [abs_of_nonpos h0, neg_neg]
        rw [hneg, PaperLib.Polynomial.Chebyshev.C_eval_neg, hC_abs, abs_mul, abs_of_pos hsum_pos]
        simp
    have htr_ge : 2 ≤ |((M ^ N : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
      rw [htr_pow]
      nlinarith [sq_nonneg (a ^ N - b ^ N)]
    have hdiff_sq : |((M ^ N : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| ^ 2 - 4 =
        (a ^ N - b ^ N) ^ 2 := by
      calc |((M ^ N : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| ^ 2 - 4
          = (a ^ N + b ^ N) ^ 2 - 4 * (a ^ N * b ^ N) := by rw [htr_pow, habN, mul_one]
        _ = (a ^ N - b ^ N) ^ 2 := by ring
    have hsub_nn : 0 ≤ a ^ N - b ^ N := by
      have haN : 1 ≤ a ^ N := one_le_pow₀ ha_ge
      have hbN : b ^ N ≤ 1 := pow_le_one₀ hb_pos.le hb_le
      linarith
    rw [minEigNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd htr_ge h, ← sq_abs, hdiff_sq,
      Real.sqrt_sq hsub_nn, htr_pow]
    ring
  · have hle : |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := le_of_not_ge htr
    have hpow_le : |((M ^ N : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := by
      rw [_root_.Matrix.SpecialLinearGroup.coe_pow]
      exact _root_.Matrix.abs_trace_pow_le_two M.det_coe hle N
    rw [(minEigNorm_eq_one_iff (M ^ N)).mpr hpow_le, (minEigNorm_eq_one_iff M).mpr hle, one_pow]

/-- Power law for the larger eigenvalue modulus: `maxEigNorm (M ^ N) = maxEigNorm M ^ N` for
every `M : SL(2, ℝ)` and every `N : ℕ`. -/
theorem maxEigNorm_pow (M : SL(2, ℝ)) (N : ℕ) :
    maxEigNorm (M ^ N) = maxEigNorm M ^ N := by
  rw [maxEigNorm_eq_inv_minEigNorm, minEigNorm_pow, ← inv_pow, ← maxEigNorm_eq_inv_minEigNorm]

end ClassificationAndModuli

/-! ### 4. Trace-Modulus Divergence, Operator Norm Lower Bound, and Nonlinear Doubling -/

section DivergenceAndDoubling

/-- For any sequence `T : ℕ → SL(2, ℝ)`, `minEigNorm (T N) → 0` as `N → ∞` if and only if
`|(T N).trace| → ∞` as `N → ∞`. -/
theorem tendsto_minEigNorm_zero_iff_tendsto_abs_trace_atTop (T : ℕ → SL(2, ℝ)) :
    Filter.Tendsto (fun N ↦ minEigNorm (T N)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun N ↦ |(T N : Matrix (Fin 2) (Fin 2) ℝ).trace|)
        Filter.atTop Filter.atTop := by
  constructor
  · intro hmin
    have hwithin : Filter.Tendsto (fun N ↦ minEigNorm (T N))
        Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmin
        (Filter.Eventually.of_forall fun N ↦ minEigNorm_pos (T N))
    have hinv : Filter.Tendsto (fun N ↦ (minEigNorm (T N))⁻¹) Filter.atTop Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp hwithin
    have hev : ∀ᶠ N in Filter.atTop,
        (minEigNorm (T N))⁻¹ ≤ |(T N : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
      filter_upwards [hinv.eventually_gt_atTop 2] with N hN
      have hpos := minEigNorm_pos (T N)
      have hsum := minEigNorm_add_maxEigNorm (T N)
      rw [maxEigNorm_eq_inv_minEigNorm] at hsum
      have hlt : 2 < max 2 |(T N : Matrix (Fin 2) (Fin 2) ℝ).trace| := by linarith
      have hmax : max 2 |(T N : Matrix (Fin 2) (Fin 2) ℝ).trace| =
          |(T N : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
        rcases le_total |(T N : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with h2 | h2
        · rw [max_eq_left h2] at hlt
          exact absurd hlt (lt_irrefl 2)
        · exact max_eq_right h2
      linarith
    exact Filter.tendsto_atTop_mono' Filter.atTop hev hinv
  · intro htr
    have hsub : Filter.Tendsto (fun N ↦ |(T N : Matrix (Fin 2) (Fin 2) ℝ).trace| - 1)
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-1) htr
    have hmax : Filter.Tendsto (fun N ↦ maxEigNorm (T N)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun N ↦ ?_) hsub
      have hsum := minEigNorm_add_maxEigNorm (T N)
      have hle1 := minEigNorm_le_one (T N)
      have hle_max : |(T N : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤
          max 2 |(T N : Matrix (Fin 2) (Fin 2) ℝ).trace| :=
        le_max_right 2 _
      linarith
    have hinv : Filter.Tendsto (fun N ↦ (maxEigNorm (T N))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hmax
    refine hinv.congr fun N ↦ ?_
    rw [maxEigNorm_eq_inv_minEigNorm, inv_inv]

open scoped _root_.Matrix.Norms.L2Operator in
/-- Every matrix `M : SL(2, ℝ)` has Euclidean operator norm at least `1` (`1 ≤ ‖M‖`) and
nonnegative logarithmic norm (`0 ≤ Real.log ‖M‖`). -/
theorem one_le_l2OpNorm (M : SL(2, ℝ)) :
    1 ≤ ‖(M : Matrix (Fin 2) (Fin 2) ℝ)‖ ∧
      0 ≤ Real.log ‖(M : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ)
  have hcol : ∀ j : Fin 2, A 0 j ^ 2 + A 1 j ^ 2 ≤ ‖A‖ ^ 2 := by
    intro j
    let e : Fin 2 → ℝ := fun i ↦ if i = j then 1 else 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 e
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        fin_cases j <;> simp [x, e]
      nlinarith [norm_nonneg x]
    have hmul := _root_.Matrix.l2_opNorm_mulVec A x
    rw [hx_norm, mul_one] at hmul
    have hvec_sq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ x)‖ ^ 2 =
        A 0 j ^ 2 + A 1 j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases j <;>
        simp [x, e, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ x)), norm_nonneg A]
  have h0 := hcol 0
  have h1 := hcol 1
  have hdet := M.det_coe
  change A.det = 1 at hdet
  rw [_root_.Matrix.det_fin_two] at hdet
  have hnorm_sq : 1 ≤ ‖A‖ ^ 2 := by
    have hprod : 1 ≤ ‖A‖ ^ 2 * ‖A‖ ^ 2 := by
      calc (1 : ℝ)
          = (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 := by rw [hdet]; norm_num
        _ ≤ (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 +
              (A 0 0 * A 0 1 + A 1 0 * A 1 1) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
        _ = (A 0 0 ^ 2 + A 1 0 ^ 2) * (A 0 1 ^ 2 + A 1 1 ^ 2) := by ring
        _ ≤ ‖A‖ ^ 2 * ‖A‖ ^ 2 := mul_le_mul h0 h1 (by positivity) (sq_nonneg ‖A‖)
    nlinarith [sq_nonneg ‖A‖]
  have hone_le : 1 ≤ ‖A‖ := by nlinarith [norm_nonneg A]
  exact ⟨hone_le, Real.log_nonneg hone_le⟩

private theorem trace_recurrence_doubling_triple {x : ℕ → ℝ}
    (hx : ∀ k, x (k + 3) = x (k + 2) * x (k + 1) - x k)
    {n : ℕ} (h0 : 2 < |x n|) (h1 : 2 * |x n| < |x (n + 1)|)
    (h2 : 2 * |x (n + 1)| < |x (n + 2)|) :
    ∀ k, n ≤ k → 2 < |x k| ∧ 2 * |x k| < |x (k + 1)| ∧ 2 * |x (k + 1)| < |x (k + 2)| := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨h0, h1, h2⟩
  | succ k _ ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    have hk1 : 2 < |x (k + 1)| := by linarith
    have hrev : |x (k + 2)| * |x (k + 1)| - |x k| ≤ |x (k + 3)| := by
      rw [hx k, ← abs_mul]
      exact abs_sub_abs_le_abs_sub (x (k + 2) * x (k + 1)) (x k)
    have hk3 : 2 * |x (k + 2)| < |x (k + 3)| := by
      nlinarith
    exact ⟨hk1, ih2, hk3⟩

/-- Along any solution of `x (k + 3) = x (k + 2) * x (k + 1) - x k` satisfying
`2 < |x n|`, `2 * |x n| < |x (n + 1)|`, and `2 * |x (n + 1)| < |x (n + 2)|`, strict doubling
`2 * |x k| < |x (k + 1)|` persists for all `k ≥ n`. -/
theorem trace_recurrence_doubling {x : ℕ → ℝ}
    (hx : ∀ k, x (k + 3) = x (k + 2) * x (k + 1) - x k)
    {n : ℕ} (h0 : 2 < |x n|) (h1 : 2 * |x n| < |x (n + 1)|)
    (h2 : 2 * |x (n + 1)| < |x (n + 2)|) :
    ∀ k, n ≤ k → 2 * |x k| < |x (k + 1)| :=
  fun k hk ↦ (trace_recurrence_doubling_triple hx h0 h1 h2 k hk).2.1

/-- Along any solution of `x (k + 3) = x (k + 2) * x (k + 1) - x k` satisfying
`2 < |x n|`, `2 * |x n| < |x (n + 1)|`, and `2 * |x (n + 1)| < |x (n + 2)|`, the modulus
`|x k|` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_abs_atTop_of_trace_recurrence_doubling {x : ℕ → ℝ}
    (hx : ∀ k, x (k + 3) = x (k + 2) * x (k + 1) - x k)
    {n : ℕ} (h0 : 2 < |x n|) (h1 : 2 * |x n| < |x (n + 1)|)
    (h2 : 2 * |x (n + 1)| < |x (n + 2)|) :
    Filter.Tendsto (fun k ↦ |x k|) Filter.atTop Filter.atTop := by
  have hdoub := trace_recurrence_doubling hx h0 h1 h2
  have hgeom : ∀ m : ℕ, (2 : ℝ) ^ m * |x n| ≤ |x (n + m)| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hdoub (n + m) (Nat.le_add_right n m)
      rw [pow_succ', mul_assoc, ← Nat.add_assoc]
      linarith
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k - n) * |x n|)
      Filter.atTop Filter.atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (Filter.tendsto_sub_atTop_nat n)).atTop_mul_const (by linarith)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hpow
  filter_upwards [Filter.eventually_ge_atTop n] with k hk
  have hkm := hgeom (k - n)
  rwa [Nat.add_sub_cancel' hk] at hkm

end DivergenceAndDoubling

/-! ### 5. Active Concrete Witnesses -/

section ConcreteWitnesses

/-- Hyperbolic witness `![![2, 1], ![1, 1]]` in `SL(2, ℝ)` with trace `3`, extremal eigenvalue
moduli `(3 ± √5) / 2`, and unit real eigenvectors. -/
private theorem sl2r_hyperbolic_witness :
    ∃ M : SL(2, ℝ),
      (M : Matrix (Fin 2) (Fin 2) ℝ) = _root_.Matrix.of ![![2, 1], ![1, 1]] ∧
      2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      minEigNorm M = (3 - √5) / 2 ∧
      maxEigNorm M = (3 + √5) / 2 ∧
      minEigNorm M < 1 ∧
      1 < maxEigNorm M ∧
      ∃ l₁ l₂ : ℝ, ∃ v w : Fin 2 → ℝ,
        l₁ ≠ l₂ ∧ l₁ * l₂ = 1 ∧
        l₁ + l₂ = (M : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
        |l₁| = minEigNorm M ∧ |l₂| = maxEigNorm M ∧
        v 0 ^ 2 + v 1 ^ 2 = 1 ∧ w 0 ^ 2 + w 1 ^ 2 = 1 ∧
        (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = l₁ • v ∧
        (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = l₂ • w := by
  let M : SL(2, ℝ) :=
    ⟨_root_.Matrix.of ![![2, 1], ![1, 1]], by norm_num [_root_.Matrix.det_fin_two]⟩
  have htr_val : (M : Matrix (Fin 2) (Fin 2) ℝ).trace = 3 := by
    norm_num [M, _root_.Matrix.trace_fin_two]
  have htr : 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [htr_val]
    norm_num
  have hmin : minEigNorm M = (3 - √5) / 2 := by
    rw [minEigNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd htr.le h, htr_val]
    norm_num
  have hmax : maxEigNorm M = (3 + √5) / 2 := by
    rw [maxEigNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd htr.le h, htr_val]
    norm_num
  obtain ⟨l₁, l₂, v, w, hne, hprod, hsum, hlt1, hgt2, habs1, habs2, _, hv, hw, hMv, hMw⟩ :=
    hyperbolic_real_eigenvalues M htr
  exact ⟨M, rfl, htr, hmin, hmax, habs1 ▸ hlt1, habs2 ▸ hgt2,
    l₁, l₂, v, w, hne, hprod, hsum, habs1, habs2, hv, hw, hMv, hMw⟩

/-- Parabolic witness `![![1, 1], ![0, 1]]` in `SL(2, ℝ)` with trace `2`, reflection conjugation
symmetry `M⁻¹ = PaperLib.Matrix.reflectionDiag ℝ * M * PaperLib.Matrix.reflectionDiag ℝ`, and
unique complex eigenvalue `1`. -/
private theorem sl2r_parabolic_witness :
    ∃ M : SL(2, ℝ),
      (M : Matrix (Fin 2) (Fin 2) ℝ) = _root_.Matrix.of ![![1, 1], ![0, 1]] ∧
      |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 ∧
      ((M⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        reflectionDiag ℝ * (M : Matrix (Fin 2) (Fin 2) ℝ) * reflectionDiag ℝ ∧
      minEigNorm M = 1 ∧
      maxEigNorm M = 1 ∧
      ∀ μ : ℂ, (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔
        μ = 1 := by
  let M : SL(2, ℝ) :=
    ⟨_root_.Matrix.of ![![1, 1], ![0, 1]], by norm_num [_root_.Matrix.det_fin_two]⟩
  have htr_val : (M : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
    norm_num [M, _root_.Matrix.trace_fin_two]
  have htr : |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 := by
    rw [htr_val]
    norm_num
  have hconj : ((M⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      reflectionDiag ℝ * (M : Matrix (Fin 2) (Fin 2) ℝ) * reflectionDiag ℝ :=
    (inv_eq_reflection_mul_self_iff M).mpr rfl
  have hmin : minEigNorm M = 1 := (minEigNorm_eq_one_iff M).mpr htr.le
  have hmax : maxEigNorm M = 1 := by
    rw [maxEigNorm_eq_inv_minEigNorm, hmin, inv_one]
  have hroots : ∀ μ : ℂ,
      (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔ μ = 1 := by
    intro μ
    rw [isRoot_map_ofRealHom_iff, htr_val]
    have hfac : μ ^ 2 - ((2 : ℝ) : ℂ) * μ + 1 = (μ - 1) ^ 2 := by
      push_cast
      ring
    rw [hfac, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨M, rfl, htr, hconj, hmin, hmax, hroots⟩

/-- Elliptic witness `![![0, -1], ![1, 0]]` in `SL(2, ℝ)` with trace `0`, no real eigenvalues,
and complex conjugate unit-modulus eigenvalues `±Complex.I`. -/
private theorem sl2r_elliptic_witness :
    ∃ M : SL(2, ℝ),
      (M : Matrix (Fin 2) (Fin 2) ℝ) = _root_.Matrix.of ![![0, -1], ![1, 0]] ∧
      |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 ∧
      minEigNorm M = 1 ∧
      maxEigNorm M = 1 ∧
      (∀ μ : ℝ, ¬ (M : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot μ) ∧
      ∀ μ : ℂ, (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔
        μ = Complex.I ∨ μ = star Complex.I := by
  let M : SL(2, ℝ) :=
    ⟨_root_.Matrix.of ![![0, -1], ![1, 0]], by norm_num [_root_.Matrix.det_fin_two]⟩
  have htr_val : (M : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
    norm_num [M, _root_.Matrix.trace_fin_two]
  have htr : |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by
    rw [htr_val]
    norm_num
  have hmin : minEigNorm M = 1 := (minEigNorm_eq_one_iff M).mpr htr.le
  have hmax : maxEigNorm M = 1 := by
    rw [maxEigNorm_eq_inv_minEigNorm, hmin, inv_one]
  have hno_real : ∀ μ : ℝ, ¬ (M : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot μ := by
    intro μ hroot
    rw [isRoot_charpoly_iff, htr_val] at hroot
    nlinarith [sq_nonneg μ]
  have hroots : ∀ μ : ℂ,
      (M.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot μ ↔
        μ = Complex.I ∨ μ = star Complex.I := by
    intro μ
    rw [isRoot_map_ofRealHom_iff, htr_val]
    have hfac : μ ^ 2 - ((0 : ℝ) : ℂ) * μ + 1 = (μ - Complex.I) * (μ - star Complex.I) := by
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.star_def, Complex.conj_I]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨M, rfl, htr, hmin, hmax, hno_real, hroots⟩

private def doublingWitnessSeq : ℕ → ℝ
  | 0 => 3
  | 1 => 7
  | 2 => 20
  | k + 3 => doublingWitnessSeq (k + 2) * doublingWitnessSeq (k + 1) - doublingWitnessSeq k

/-- Concrete nonlinear trace-doubling witness with `x 0 = 3`, `x 1 = 7`, `x 2 = 20`, verifying
strict doubling `2 * |x k| < |x (k + 1)|` for all `k` and divergence `|x k| → ∞`. -/
private theorem trace_recurrence_doubling_witness :
    ∃ x : ℕ → ℝ,
      x 0 = 3 ∧ x 1 = 7 ∧ x 2 = 20 ∧ x 3 = 137 ∧
      (∀ k, x (k + 3) = x (k + 2) * x (k + 1) - x k) ∧
      (∀ k, 2 * |x k| < |x (k + 1)|) ∧
      Filter.Tendsto (fun k ↦ |x k|) Filter.atTop Filter.atTop := by
  have hx : ∀ k, doublingWitnessSeq (k + 3) =
      doublingWitnessSeq (k + 2) * doublingWitnessSeq (k + 1) - doublingWitnessSeq k :=
    fun _ ↦ rfl
  have h0 : 2 < |doublingWitnessSeq 0| := by norm_num [doublingWitnessSeq]
  have h1 : 2 * |doublingWitnessSeq 0| < |doublingWitnessSeq 1| := by
    norm_num [doublingWitnessSeq]
  have h2 : 2 * |doublingWitnessSeq 1| < |doublingWitnessSeq 2| := by
    norm_num [doublingWitnessSeq]
  have h3 : doublingWitnessSeq 3 = 137 := by norm_num [doublingWitnessSeq]
  exact ⟨doublingWitnessSeq, rfl, rfl, rfl, h3, hx,
    fun k ↦ trace_recurrence_doubling hx h0 h1 h2 k (Nat.zero_le k),
    tendsto_abs_atTop_of_trace_recurrence_doubling hx h0 h1 h2⟩

end ConcreteWitnesses

end SpecialLinearGroup

end PaperLib.Matrix
