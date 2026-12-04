/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HermitianFourier
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Trace Differential Operators and Eigenvalue Diagonalization on Hermitian Matrices

Entrywise complex matrix derivatives, cyclic trace differential operators `Tr((∂_A)^k)`,
Schwartz-space continuous linear realizations, Fourier multiplier symbols `(i B)^k`, and
Itzykson–Zuber–Zuber Vandermonde diagonalization on smooth unitary-invariant functions on
`selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)`.

## Main declarations

* `HermitianMatrix.hermitianRealDir`, `HermitianMatrix.hermitianImagDir`,
  `HermitianMatrix.trace_hermitianEntryDir_mul`: symmetric real and skew-imaginary coordinate
  directions dual to matrix entries `A_{ji}`.
* `HermitianMatrix.hermitianEntryDeriv`, `HermitianMatrix.hermitianEntryDerivIter`,
  `HermitianMatrix.hermitianTraceDeriv`, `HermitianMatrix.hermitianEntryDerivOp`,
  `HermitianMatrix.hermitianEntryDerivIterOp`, `HermitianMatrix.hermitianTraceDerivOp`:
  matrix-entry and cyclic trace differential operators and their continuous linear Schwartz
  realizations.
* `HermitianMatrix.hermitianEntryDeriv_exp_trace`,
  `HermitianMatrix.deriv_unitary_conj_diag_update`,
  `HermitianMatrix.hermitianTraceDeriv_exp_trace`,
  `HermitianMatrix.hermitianTraceDeriv_schwartz_eq_fourier`: exponential eigenfunction formulas
  and Fourier symbol representation.
* `HermitianMatrix.hermitianTraceDeriv_schwartz_diag`,
  `HermitianMatrix.hermitianTraceDeriv_diag_of_unitaryInvariant`: Vandermonde diagonalization
  `Tr((∂_A)^k) f(diag(a)) = Δ(a)⁻¹ ∑_i ∂_{a_i}^k (f(diag(a)) Δ(a))` for Schwartz and smooth
  unitary-invariant functions.
* `HermitianMatrix.hermitianTraceDeriv_diag_fin_two_witness`,
  `HermitianMatrix.hermitianTraceDeriv_diag_ne_of_not_injective`: explicit `N = 2` non-vacuity
  witness and repeated-eigenvalue sharpness counterexample.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Matrix Module ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContDiff FourierTransform
open scoped HermitianMatrix.Frobenius Matrix RealInnerProductSpace Topology

namespace HermitianMatrix

private lemma isHermitian_coe {N : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    (A : Matrix (Fin N) (Fin N) ℂ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2

section TraceDifferentialOperators

/-- Hermitian direction `(E_{ij} + E_{ji}) / 2` corresponding to `Re(A_{ij})`. -/
@[expose]
def hermitianRealDir {N : ℕ} (i j : Fin N) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  ⟨(1 / 2 : ℂ) • (Matrix.single i j 1 + Matrix.single j i 1), by
    change Matrix.IsHermitian _; ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single_apply, smul_eq_mul, star_mul', star_add, Complex.star_def, map_div₀, map_one,
      map_ofNat]; split_ifs <;> simp_all [eq_comm]⟩

/-- Underlying matrix of `hermitianRealDir i j`. -/
theorem coe_hermitianRealDir {N : ℕ} (i j : Fin N) :
    (hermitianRealDir i j : Matrix (Fin N) (Fin N) ℂ) =
      (1 / 2 : ℂ) • (Matrix.single i j 1 + Matrix.single j i 1) := rfl

/-- Hermitian direction `(i / 2)(E_{ij} - E_{ji})` corresponding to `Im(A_{ij})`. -/
@[expose]
def hermitianImagDir {N : ℕ} (i j : Fin N) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  ⟨(Complex.I / 2 : ℂ) • (Matrix.single i j 1 - Matrix.single j i 1), by
    change Matrix.IsHermitian _; ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, smul_eq_mul, star_mul', star_sub, Complex.star_def, map_div₀,
      Complex.conj_I, map_ofNat]; split_ifs <;> simp_all [eq_comm] <;> ring⟩

/-- Underlying matrix of `hermitianImagDir i j`. -/
theorem coe_hermitianImagDir {N : ℕ} (i j : Fin N) :
    (hermitianImagDir i j : Matrix (Fin N) (Fin N) ℂ) =
      (Complex.I / 2 : ℂ) • (Matrix.single i j 1 - Matrix.single j i 1) := rfl

/-- Trace pairing of `hermitianRealDir i j - i * hermitianImagDir i j` against any complex
matrix `B` extracts the transposed entry `B j i`. -/
theorem trace_hermitianEntryDir_mul {N : ℕ} (i j : Fin N) (B : Matrix (Fin N) (Fin N) ℂ) :
    ((hermitianRealDir i j : Matrix (Fin N) (Fin N) ℂ) * B).trace -
        Complex.I * ((hermitianImagDir i j : Matrix (Fin N) (Fin N) ℂ) * B).trace =
      B j i := by
  have h1 : ((hermitianRealDir i j : Matrix (Fin N) (Fin N) ℂ) * B).trace =
      (1 / 2 : ℂ) * (B j i + B i j) := by
    rw [coe_hermitianRealDir, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_single_mul, Matrix.trace_single_mul, smul_eq_mul]
    simp
  have h2 : ((hermitianImagDir i j : Matrix (Fin N) (Fin N) ℂ) * B).trace =
      (Complex.I / 2 : ℂ) * (B j i - B i j) := by
    rw [coe_hermitianImagDir, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul,
      Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul, smul_eq_mul]
    simp
  rw [h1, h2]
  calc (1 / 2 : ℂ) * (B j i + B i j) - Complex.I * ((Complex.I / 2 : ℂ) * (B j i - B i j))
      = (1 / 2 : ℂ) * (B j i + B i j) - (Complex.I * Complex.I) / 2 * (B j i - B i j) := by ring
    _ = B j i := by rw [Complex.I_mul_I]; ring

/-- Complex matrix-entry differential operator `∂ / ∂A_{ij} = D_{H1} - i D_{H2}`. -/
@[expose]
def hermitianEntryDeriv {N : ℕ} (i j : Fin N)
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : ℂ :=
  fderiv ℝ f A (hermitianRealDir i j) - Complex.I * fderiv ℝ f A (hermitianImagDir i j)

/-- Definitional expansion of `HermitianMatrix.hermitianEntryDeriv`. -/
theorem hermitianEntryDeriv_def {N : ℕ} (i j : Fin N)
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianEntryDeriv i j f A =
      fderiv ℝ f A (hermitianRealDir i j) -
        Complex.I * fderiv ℝ f A (hermitianImagDir i j) := rfl

private lemma hermitianEntryDeriv_const_mul {N : ℕ} (i j : Fin N) (c : ℂ)
    {f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ} (hf : Differentiable ℝ f)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianEntryDeriv i j (fun M ↦ c * f M) A = c * hermitianEntryDeriv i j f A := by
  simp only [hermitianEntryDeriv, show (fun M ↦ c * f M) = c • f from rfl,
    fderiv_const_smul (hf A), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Action of `hermitianEntryDeriv i j` on exponential trace kernels. -/
theorem hermitianEntryDeriv_exp_trace {N : ℕ} (i j : Fin N) (α : ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianEntryDeriv i j (fun M ↦ Complex.exp (α * ((M : Matrix (Fin N) (Fin N) ℂ) * B).trace))
        A =
      α * B j i * Complex.exp (α * ((A : Matrix (Fin N) (Fin N) ℂ) * B).trace) := by
  let L : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun M := α * ((M : Matrix (Fin N) (Fin N) ℂ) * B).trace
        map_add' M₁ M₂ := by simp [Matrix.add_mul, Matrix.trace_add, mul_add]
        map_smul' c M := by
          simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
            RingHom.id_apply]; ring }
  have hf : HasFDerivAt (fun M ↦ Complex.exp (L M)) (Complex.exp (L A) • L) A :=
    (Complex.hasDerivAt_exp (L A)).comp_hasFDerivAt A L.hasFDerivAt
  rw [hermitianEntryDeriv_def]
  change fderiv ℝ (fun M ↦ Complex.exp (L M)) A (hermitianRealDir i j) -
    Complex.I * fderiv ℝ (fun M ↦ Complex.exp (L M)) A (hermitianImagDir i j) = _
  rw [hf.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, L,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  calc Complex.exp (α * ((A : Matrix (Fin N) (Fin N) ℂ) * B).trace) *
          (α * ((hermitianRealDir i j : Matrix (Fin N) (Fin N) ℂ) * B).trace) -
        Complex.I * (Complex.exp (α * ((A : Matrix (Fin N) (Fin N) ℂ) * B).trace) *
          (α * ((hermitianImagDir i j : Matrix (Fin N) (Fin N) ℂ) * B).trace))
      = α * (((hermitianRealDir i j : Matrix (Fin N) (Fin N) ℂ) * B).trace -
          Complex.I * ((hermitianImagDir i j : Matrix (Fin N) (Fin N) ℂ) * B).trace) *
          Complex.exp (α * ((A : Matrix (Fin N) (Fin N) ℂ) * B).trace) := by ring
    _ = _ := by rw [trace_hermitianEntryDir_mul]

/-- Entrywise derivative along diagonal eigenvalue updates under unitary conjugation. -/
theorem deriv_unitary_conj_diag_update {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a : Fin N → ℝ) (p i j : Fin N) :
    deriv (fun t : ℝ ↦
        ((U : Matrix (Fin N) (Fin N) ℂ) *
          (hermitianDiag (Function.update a p t) : Matrix (Fin N) (Fin N) ℂ) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) i j) (a p) =
      (U : Matrix (Fin N) (Fin N) ℂ) i p * star ((U : Matrix (Fin N) (Fin N) ℂ) j p) := by
  have hexpr (t : ℝ) :
      ((U : Matrix (Fin N) (Fin N) ℂ) *
          (hermitianDiag (Function.update a p t) : Matrix (Fin N) (Fin N) ℂ) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) i j =
        (U : Matrix (Fin N) (Fin N) ℂ) i p * star ((U : Matrix (Fin N) (Fin N) ℂ) j p) * (t : ℂ) +
          ∑ r ∈ Finset.univ.erase p,
            (U : Matrix (Fin N) (Fin N) ℂ) i r *
              star ((U : Matrix (Fin N) (Fin N) ℂ) j r) * (a r : ℂ) := by
    rw [coe_hermitianDiag, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun r hr ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]; ring
  simp_rw [hexpr]
  exact ((Complex.ofRealCLM.hasDerivAt.const_mul _).add_const _).deriv.trans (by simp)

/-- Iterated matrix-entry derivative along a list of matrix positions. -/
@[expose]
def hermitianEntryDerivIter {N : ℕ} :
    List (Fin N × Fin N) →
      (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ) →
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ
  | [], f => f
  | (i, j) :: l, f => hermitianEntryDeriv i j (hermitianEntryDerivIter l f)

/-- Empty index list acts trivially under `hermitianEntryDerivIter`. -/
@[simp]
theorem hermitianEntryDerivIter_nil {N : ℕ}
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ) :
    hermitianEntryDerivIter ([] : List (Fin N × Fin N)) f = f := rfl

/-- Step-by-step unfolding of `hermitianEntryDerivIter` on cons. -/
@[simp]
theorem hermitianEntryDerivIter_cons {N : ℕ} (i j : Fin N) (l : List (Fin N × Fin N))
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ) :
    hermitianEntryDerivIter ((i, j) :: l) f =
      hermitianEntryDeriv i j (hermitianEntryDerivIter l f) := rfl

/-- Trace differential operator `Tr((∂_A)^k)`. -/
@[expose]
def hermitianTraceDeriv {N : ℕ} :
    ℕ → (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ) →
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ
  | 0, f, A => (N : ℂ) * f A
  | m + 1, f, A =>
      ∑ ι : Fin (m + 1) → Fin N,
        hermitianEntryDerivIter (List.ofFn fun r : Fin (m + 1) ↦ (ι r, ι (r + 1))) f A

/-- Order-zero evaluation of `hermitianTraceDeriv` scales by dimension `N`. -/
@[simp]
theorem hermitianTraceDeriv_zero {N : ℕ}
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianTraceDeriv 0 f A = (N : ℂ) * f A := rfl

/-- Cyclic index-tuple sum expansion of `hermitianTraceDeriv (m + 1)`. -/
theorem hermitianTraceDeriv_succ {N : ℕ} (m : ℕ)
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianTraceDeriv (m + 1) f A =
      ∑ ι : Fin (m + 1) → Fin N,
        hermitianEntryDerivIter (List.ofFn fun r : Fin (m + 1) ↦ (ι r, ι (r + 1))) f A := rfl

/-- Schwartz-space continuous linear operator for `hermitianEntryDeriv i j`. -/
def hermitianEntryDerivOp {N : ℕ} (i j : Fin N) :
    SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ →L[ℂ]
      SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ :=
  LineDeriv.lineDerivOpCLM ℂ
      (SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ)
      (hermitianRealDir i j) -
    Complex.I • LineDeriv.lineDerivOpCLM ℂ
      (SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ)
      (hermitianImagDir i j)

/-- Schwartz-space continuous linear operator for `hermitianEntryDerivIter`. -/
def hermitianEntryDerivIterOp {N : ℕ} :
    List (Fin N × Fin N) →
      SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ →L[ℂ]
        SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ
  | [] => ContinuousLinearMap.id ℂ _
  | (i, j) :: l => (hermitianEntryDerivOp i j).comp (hermitianEntryDerivIterOp l)

/-- Schwartz-space continuous linear operator for `hermitianTraceDeriv k`. -/
def hermitianTraceDerivOp {N : ℕ} :
    ℕ → SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ →L[ℂ]
      SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ
  | 0 => (N : ℂ) • ContinuousLinearMap.id ℂ _
  | m + 1 => ∑ ι : Fin (m + 1) → Fin N,
      hermitianEntryDerivIterOp (List.ofFn fun r : Fin (m + 1) ↦ (ι r, ι (r + 1)))

/-- Pointwise evaluation of `hermitianEntryDerivOp` matches `hermitianEntryDeriv`. -/
@[simp]
theorem hermitianEntryDerivOp_apply {N : ℕ} (i j : Fin N)
    (f : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianEntryDerivOp i j f A = hermitianEntryDeriv i j f A := by
  simp [hermitianEntryDerivOp, hermitianEntryDeriv, LineDeriv.lineDerivOpCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- Pointwise evaluation of `hermitianEntryDerivIterOp` matches `hermitianEntryDerivIter`. -/
@[simp]
theorem hermitianEntryDerivIterOp_apply {N : ℕ} (l : List (Fin N × Fin N))
    (f : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianEntryDerivIterOp l f A = hermitianEntryDerivIter l f A := by
  induction l generalizing f A with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i, j⟩
    simp only [hermitianEntryDerivIterOp, ContinuousLinearMap.comp_apply,
      hermitianEntryDerivOp_apply, hermitianEntryDerivIter]
    congr 1; ext M; exact ih f M

/-- Pointwise evaluation of `hermitianTraceDerivOp` matches `hermitianTraceDeriv`. -/
@[simp]
theorem hermitianTraceDerivOp_apply {N : ℕ} (k : ℕ)
    (f : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianTraceDerivOp k f A = hermitianTraceDeriv k f A := by
  cases k with
  | zero => simp [hermitianTraceDerivOp, hermitianTraceDeriv]
  | succ m => simp [hermitianTraceDerivOp, hermitianTraceDeriv, sum_apply]

private lemma sum_prod_cycle_eq_trace_pow {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) :
    (∑ ι : Fin (m + 1) → Fin N, ∏ r : Fin (m + 1), B (ι (r + 1)) (ι r)) =
      (B ^ (m + 1)).trace := by
  have hwalk : ∀ (k : ℕ) (i j : Fin N),
      (B ^ (k + 1)) i j = ∑ γ : Fin k → Fin N, ∏ r : Fin (k + 1),
        B (if hr0 : r.1 = 0 then i else γ ⟨r.1 - 1, by omega⟩)
          (if h : r.1 < k then γ ⟨r.1, h⟩ else j) := by
    intro k; induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j; rw [pow_succ', Matrix.mul_apply]; simp_rw [ih _ j, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin N)) _ _ fun p ↦ ?_
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, Nat.zero_lt_succ, Fin.consEquiv_apply]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      have hleft : (if hr0 : r.1 = 0 then p.1 else p.2 ⟨r.1 - 1, by omega⟩) =
          (Fin.cons p.1 p.2 : Fin (k + 1) → Fin N) r := by
        cases r using Fin.cases <;> simp
      have hright : (if h : r.1 < k then p.2 ⟨r.1, h⟩ else j) =
          (if h : r.1 + 1 < k + 1 then
            (Fin.cons p.1 p.2 : Fin (k + 1) → Fin N) ⟨r.1 + 1, h⟩ else j) := by
        by_cases hlt : r.1 < k
        · have hlt' : r.1 + 1 < k + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte]
          exact (@Fin.cons_succ k (fun _ ↦ Fin N) p.1 p.2 ⟨r.1, hlt⟩).symm
        · have hlt' : ¬ r.1 + 1 < k + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte]
      rw [hleft, hright]
  have htr : (B ^ (m + 1)).trace =
      ∑ ψ : Fin (m + 1) → Fin N, ∏ r : Fin (m + 1), B (ψ r) (ψ (r + 1)) := by
    rw [Matrix.trace]; simp_rw [Matrix.diag_apply, hwalk m]; rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin N)) _ _ fun p ↦ ?_
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have h1 : (if hr0 : r.1 = 0 then p.1 else p.2 ⟨r.1 - 1, by omega⟩) =
        (Fin.cons p.1 p.2 : Fin (m + 1) → Fin N) r := by cases r using Fin.cases <;> simp
    have h2 : (if h : r.1 < m then p.2 ⟨r.1, h⟩ else p.1) =
        (Fin.cons p.1 p.2 : Fin (m + 1) → Fin N) (r + 1) := by
      by_cases hlt : r.1 < m
      · have hval : (r + 1 : Fin (m + 1)) = (⟨r.1, hlt⟩ : Fin m).succ :=
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : r.1 + 1 < m + 1)])
        simp only [hlt, ↓reduceDIte, hval, Fin.cons_succ]
      · have hrl : r = Fin.last m := Fin.ext (by have := r.isLt; simp [Fin.last]; omega)
        subst hrl; simp [Fin.last_add_one]
    rw [h1, h2]; simp [Fin.consEquiv_apply]
  rw [htr]
  let e : (Fin (m + 1) → Fin N) ≃ (Fin (m + 1) → Fin N) :=
    { toFun ψ r := ψ (-r)
      invFun ψ r := ψ (-r)
      left_inv ψ := by ext r; simp
      right_inv ψ := by ext r; simp }
  refine (Fintype.sum_equiv e _ _ fun ψ ↦ ?_).symm
  let sEquiv : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun r := -(r + 1)
      invFun s := -(s + 1)
      left_inv r := by dsimp only; rw [neg_add, neg_neg, add_neg_cancel_right]
      right_inv s := by dsimp only; rw [neg_add, neg_neg, add_neg_cancel_right] }
  refine (Fintype.prod_equiv sEquiv _ _ fun r ↦ ?_).symm
  simp only [e, sEquiv, Equiv.coe_fn_mk]
  rw [show -(r + 1) + 1 = -r by rw [neg_add, add_assoc, neg_add_cancel, add_zero]]

/-- Action of `hermitianTraceDeriv k` on exponential trace kernels. -/
theorem hermitianTraceDeriv_exp_trace {N : ℕ} (k : ℕ) (α : ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianTraceDeriv k (fun M ↦ Complex.exp (α * ((M : Matrix (Fin N) (Fin N) ℂ) * B).trace))
        A =
      α ^ k * (B ^ k).trace *
        Complex.exp (α * ((A : Matrix (Fin N) (Fin N) ℂ) * B).trace) := by
  cases k with
  | zero => simp [hermitianTraceDeriv]
  | succ m =>
    let L : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun M := α * ((M : Matrix (Fin N) (Fin N) ℂ) * B).trace
          map_add' M₁ M₂ := by simp [Matrix.add_mul, Matrix.trace_add, mul_add]
          map_smul' c M := by
            simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
              RingHom.id_apply]; ring }
    have hdiff : Differentiable ℝ (fun M : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        Complex.exp (α * ((M : Matrix (Fin N) (Fin N) ℂ) * B).trace)) :=
      L.differentiable.cexp
    have hiter : ∀ (l : List (Fin N × Fin N)) (c : ℂ),
        hermitianEntryDerivIter l
          (fun M : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
            c * Complex.exp (α * ((M : Matrix (Fin N) (Fin N) ℂ) * B).trace)) A =
        c * (l.map fun p ↦ α * B p.2 p.1).prod *
          Complex.exp (α * ((A : Matrix (Fin N) (Fin N) ℂ) * B).trace) := by
      intro l; induction l generalizing A with
      | nil => intro c; simp [hermitianEntryDerivIter]
      | cons q l ih =>
        intro c; rcases q with ⟨i, j⟩
        simp only [hermitianEntryDerivIter, List.map_cons, List.prod_cons]
        have hfn : (fun M : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
              hermitianEntryDerivIter l
                (fun M : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
                  c * Complex.exp (α * ((M : Matrix (Fin N) (Fin N) ℂ) * B).trace)) M) =
            fun M : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
              (c * (l.map fun p ↦ α * B p.2 p.1).prod) *
                Complex.exp (α * ((M : Matrix (Fin N) (Fin N) ℂ) * B).trace) :=
          funext fun M ↦ ih M c
        change hermitianEntryDeriv i j (fun M ↦ hermitianEntryDerivIter l _ M) A = _
        rw [hfn, hermitianEntryDeriv_const_mul i j _ hdiff, hermitianEntryDeriv_exp_trace]; ring
    simp only [hermitianTraceDeriv]
    have h1 (ι : Fin (m + 1) → Fin N) :
        hermitianEntryDerivIter (List.ofFn fun r : Fin (m + 1) ↦ (ι r, ι (r + 1)))
          (fun M ↦ Complex.exp (α * ((M : Matrix (Fin N) (Fin N) ℂ) * B).trace)) A =
        α ^ (m + 1) * (∏ r : Fin (m + 1), B (ι (r + 1)) (ι r)) *
          Complex.exp (α * ((A : Matrix (Fin N) (Fin N) ℂ) * B).trace) := by
      have hh := hiter (List.ofFn fun r : Fin (m + 1) ↦ (ι r, ι (r + 1))) 1
      simp only [one_mul, List.map_ofFn, List.prod_ofFn] at hh
      simpa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] using hh
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, sum_prod_cycle_eq_trace_pow]

private lemma hermEntry_temperate (N : ℕ) (a b : Fin N) :
    Function.HasTemperateGrowth
      (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        ((ξ : Matrix (Fin N) (Fin N) ℂ) a b)) :=
  (LinearMap.toContinuousLinearMap
    { toFun ξ := (ξ : Matrix (Fin N) (Fin N) ℂ) a b
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) →L[ℝ] ℂ).hasTemperateGrowth

private lemma hermTracePow_temperate (N k : ℕ) :
    Function.HasTemperateGrowth
      (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        (2 * Real.pi * Complex.I) ^ k * ((ξ : Matrix (Fin N) (Fin N) ℂ) ^ k).trace) := by
  have hpow_tg : ∀ n : ℕ, ∀ a b : Fin N,
      Function.HasTemperateGrowth
        (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
          ((ξ : Matrix (Fin N) (Fin N) ℂ) ^ n) a b) := by
    intro n; induction n with
    | zero => intro a b; simp only [pow_zero]; fun_prop
    | succ n ih =>
      intro a b; simp_rw [pow_succ, Matrix.mul_apply]
      exact Function.HasTemperateGrowth.sum fun c _ ↦ (ih a c).mul (hermEntry_temperate N c b)
  exact (Function.HasTemperateGrowth.const _).mul
    (Function.HasTemperateGrowth.sum fun a _ ↦ hpow_tg k a a)

private lemma hermitianEntryDerivOp_fourierInv {N : ℕ} (i j : Fin N)
    (g : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ) :
    hermitianEntryDerivOp i j (𝓕⁻ g) =
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
        (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
          2 * Real.pi * Complex.I * ((ξ : Matrix (Fin N) (Fin N) ℂ) j i)) g) := by
  rw [hermitianEntryDerivOp, sub_apply, _root_.smul_apply,
    LineDeriv.lineDerivOpCLM_apply, LineDeriv.lineDerivOpCLM_apply,
    SchwartzMap.lineDerivOp_fourierInv_eq, SchwartzMap.lineDerivOp_fourierInv_eq,
    sub_eq_add_neg, ← neg_smul, ← FourierTransform.fourierInv_smul,
    ← FourierTransform.fourierInv_add]
  refine congrArg (𝓕⁻) ?_; ext ξ
  have ht1 : Function.HasTemperateGrowth
      (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        2 * Real.pi * Complex.I * ((ξ : Matrix (Fin N) (Fin N) ℂ) j i)) :=
    (Function.HasTemperateGrowth.const (2 * Real.pi * Complex.I)).mul (hermEntry_temperate N j i)
  have hinner (m : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
      Function.HasTemperateGrowth (inner ℝ · m) := by fun_prop
  simp only [add_apply, _root_.smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply (hinner _),
    SchwartzMap.smulLeftCLM_apply_apply ht1, Complex.real_smul]
  have hid : (inner ℝ ξ (hermitianRealDir i j) : ℂ) -
        Complex.I * (inner ℝ ξ (hermitianImagDir i j) : ℂ) =
      ((ξ : Matrix (Fin N) (Fin N) ℂ) j i) := by
    rw [← selfAdjoint.hermitian_trace_mul_eq_ofReal_inner,
      ← selfAdjoint.hermitian_trace_mul_eq_ofReal_inner,
      Matrix.trace_mul_comm (ξ : Matrix (Fin N) (Fin N) ℂ),
      Matrix.trace_mul_comm (ξ : Matrix (Fin N) (Fin N) ℂ)]
    exact trace_hermitianEntryDir_mul i j (ξ : Matrix (Fin N) (Fin N) ℂ)
  linear_combination (2 * Real.pi * Complex.I * g ξ) * hid

private lemma hermitianTraceDerivOp_fourierInv {N : ℕ} (k : ℕ)
    (g : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ) :
    hermitianTraceDerivOp k (𝓕⁻ g) =
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
        (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
          (2 * Real.pi * Complex.I) ^ k * ((ξ : Matrix (Fin N) (Fin N) ℂ) ^ k).trace) g) := by
  cases k with
  | zero =>
    rw [hermitianTraceDerivOp, _root_.smul_apply, ContinuousLinearMap.id_apply,
      ← FourierTransform.fourierInv_smul]
    refine congrArg (𝓕⁻) ?_; ext ξ
    simp [Matrix.trace_one]
  | succ m =>
    have hltg (l : List (Fin N × Fin N)) : Function.HasTemperateGrowth
        (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
          (l.map fun p ↦
            2 * Real.pi * Complex.I * ((ξ : Matrix (Fin N) (Fin N) ℂ) p.2 p.1)).prod) := by
      induction l with
      | nil => exact Function.HasTemperateGrowth.const (1 : ℂ)
      | cons q' l' ih' =>
        simp only [List.map_cons, List.prod_cons]
        exact ((Function.HasTemperateGrowth.const _).mul
          (hermEntry_temperate N q'.2 q'.1)).mul ih'
    have hiter : ∀ (l : List (Fin N × Fin N)),
        hermitianEntryDerivIterOp l (𝓕⁻ g) =
          𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
            (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
              (l.map fun p ↦
                2 * Real.pi * Complex.I * ((ξ : Matrix (Fin N) (Fin N) ℂ) p.2 p.1)).prod) g) := by
      intro l; induction l with
      | nil => ext A; simp [hermitianEntryDerivIterOp]
      | cons q l ih =>
        rcases q with ⟨i, j⟩
        rw [hermitianEntryDerivIterOp, ContinuousLinearMap.comp_apply, ih,
          hermitianEntryDerivOp_fourierInv]
        refine congrArg (𝓕⁻) ?_; ext ξ
        have hi : Function.HasTemperateGrowth
            (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
              2 * Real.pi * Complex.I * ((ξ : Matrix (Fin N) (Fin N) ℂ) j i)) :=
          (Function.HasTemperateGrowth.const (2 * Real.pi * Complex.I)).mul
            (hermEntry_temperate N j i)
        rw [SchwartzMap.smulLeftCLM_apply_apply hi,
          SchwartzMap.smulLeftCLM_apply_apply (hltg l),
          SchwartzMap.smulLeftCLM_apply_apply (hltg ((i, j) :: l))]
        simp only [List.map_cons, List.prod_cons]; ring
    simp only [hermitianTraceDerivOp, sum_apply, hiter]
    let finvHom :
        SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ →+
          SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ :=
      AddMonoidHom.mk' (𝓕⁻) FourierTransform.fourierInv_add
    rw [show (∑ ι : Fin (m + 1) → Fin N, 𝓕⁻ _) = ∑ ι : Fin (m + 1) → Fin N, finvHom _ from rfl,
      ← map_sum finvHom]
    refine congrArg
      (𝓕⁻ : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ →
        SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ) ?_
    ext ξ
    rw [sum_apply, SchwartzMap.smulLeftCLM_apply_apply (hermTracePow_temperate N (m + 1))]
    have hsum : (∑ ι : Fin (m + 1) → Fin N, SchwartzMap.smulLeftCLM ℂ
        (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
          ((List.ofFn fun r : Fin (m + 1) ↦ (ι r, ι (r + 1))).map fun p ↦
            2 * Real.pi * Complex.I *
              ((ξ : Matrix (Fin N) (Fin N) ℂ) p.2 p.1)).prod) g ξ) =
        (∑ ι : Fin (m + 1) → Fin N, (2 * Real.pi * Complex.I) ^ (m + 1) *
          ∏ r : Fin (m + 1), (ξ : Matrix (Fin N) (Fin N) ℂ) (ι (r + 1)) (ι r)) * g ξ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [SchwartzMap.smulLeftCLM_apply_apply (hltg _)]
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin, smul_eq_mul]; ring
    rw [hsum, ← Finset.mul_sum, sum_prod_cycle_eq_trace_pow, smul_eq_mul]

/-- Fourier symbol identity for `hermitianTraceDeriv k` on Schwartz functions. -/
theorem hermitianTraceDeriv_schwartz_eq_fourier {N : ℕ} (k : ℕ)
    (f : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianTraceDeriv k f A = ((2 : ℂ) ^ N * (Real.pi : ℂ) ^ (N ^ 2))⁻¹ *
      ∫ B, Complex.I ^ k * ((B : Matrix (Fin N) (Fin N) ℂ) ^ k).trace *
        hermitianFourier f B * Complex.exp (Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
          (B : Matrix (Fin N) (Fin N) ℂ)).trace) ∂hermitianLebesgue N := by
  have h1 := congrFun (congrArg DFunLike.coe (hermitianTraceDerivOp_fourierInv k (𝓕 f))) A
  rw [FourierTransform.fourierInv_fourier_eq, hermitianTraceDerivOp_apply] at h1
  rw [h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  let cV : ℝ := Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2)
  have hcVol : 0 < cV := Real.rpow_pos_of_pos two_pos _
  rw [volume_hermitianMatrix_eq_smul_hermitianLebesgue, integral_smul_measure,
    ENNReal.toReal_ofReal hcVol.le, Complex.real_smul, ← integral_const_mul]
  have hrew : (∫ ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ),
        (cV : ℂ) * (Complex.exp (↑(2 * Real.pi * inner ℝ ξ A) * Complex.I) •
          SchwartzMap.smulLeftCLM ℂ
            (fun ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
              (2 * Real.pi * Complex.I) ^ k *
                ((ξ : Matrix (Fin N) (Fin N) ℂ) ^ k).trace) (𝓕 f) ξ) ∂hermitianLebesgue N) =
      (cV : ℂ) ^ 2 * ∫ ξ, Complex.I ^ k *
        ((((2 * Real.pi) • ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
          Matrix (Fin N) (Fin N) ℂ) ^ k).trace *
        hermitianFourier f ((2 * Real.pi) • ξ) *
        Complex.exp (Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
          (((2 * Real.pi) • ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ)).trace) ∂hermitianLebesgue N := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [cV]
    rw [SchwartzMap.smulLeftCLM_apply_apply (hermTracePow_temperate N k), SchwartzMap.fourier_coe,
      fourier_eq_hermitianFourier]
    simp only [smul_eq_mul, SetLike.val_smul, smul_pow, Matrix.mul_smul, Matrix.trace_smul,
      Complex.real_smul]
    rw [selfAdjoint.hermitian_trace_mul_eq_ofReal_inner, real_inner_comm]
    push_cast; ring_nf
  rw [hrew]
  let G (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : ℂ :=
    Complex.I ^ k * ((B : Matrix (Fin N) (Fin N) ℂ) ^ k).trace * hermitianFourier f B *
      Complex.exp (Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
        (B : Matrix (Fin N) (Fin N) ℂ)).trace)
  have hscale := Measure.integral_comp_smul (hermitianLebesgue N) G (2 * Real.pi)
  rw [finrank_hermitianMatrix, abs_inv, abs_of_pos (by positivity), Complex.real_smul] at hscale
  change ((cV : ℂ) ^ 2 * ∫ ξ, G ((2 * Real.pi) • ξ) ∂hermitianLebesgue N) = _
  rw [hscale, ← mul_assoc]; congr 1
  have hc_eq : ((cV : ℂ) ^ 2) * (((2 * Real.pi) ^ (N ^ 2) : ℝ) : ℂ)⁻¹ =
      ((2 : ℂ) ^ N * (Real.pi : ℂ) ^ (N ^ 2))⁻¹ := by
    have h : cV ^ 2 * ((2 * Real.pi) ^ (N ^ 2))⁻¹ =
        ((2 : ℝ) ^ N * Real.pi ^ (N ^ 2))⁻¹ := by
      have hle : N ≤ N * N := by nlinarith
      have hc2 : cV ^ 2 = (2 : ℝ) ^ (N * N - N) := by
        rw [sq, show cV = (2 : ℝ) ^ ((N : ℝ) * ((N : ℝ) - 1) / 2) from rfl,
          ← Real.rpow_add two_pos,
          show (N : ℝ) * ((N : ℝ) - 1) / 2 + (N : ℝ) * ((N : ℝ) - 1) / 2 =
            ((N * N - N : ℕ) : ℝ) by rw [Nat.cast_sub hle, Nat.cast_mul]; ring,
          Real.rpow_natCast]
      have hpow : (2 : ℝ) ^ (N * N) = (2 : ℝ) ^ (N * N - N) * (2 : ℝ) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hc2, mul_pow, mul_inv, ← mul_assoc, sq, hpow, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, mul_inv]
    exact_mod_cast h
  rw [Complex.ofReal_inv]; exact hc_eq

private lemma integrable_norm_pow_mul_hermitianFourier {N : ℕ}
    (f : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ) (m : ℕ) :
    Integrable (fun B ↦ ‖B‖ ^ m * ‖hermitianFourier f B‖) (hermitianLebesgue N) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcVol : 0 < Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) := Real.rpow_pos_of_pos two_pos _
  have heq : (fun B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        ‖B‖ ^ m * ‖hermitianFourier f B‖) =
      fun B ↦ (Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2))⁻¹ * (2 * Real.pi) ^ m *
        (‖(2 * Real.pi)⁻¹ • B‖ ^ m * ‖(𝓕 f) ((2 * Real.pi)⁻¹ • B)‖) := by
    ext B
    rw [hermitianFourier_eq_fourier, SchwartzMap.fourier_coe, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hcVol.le, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (by positivity)]
    simp only [mul_pow, inv_pow]
    field_simp [h2pi]
  rw [heq]
  exact (((𝓕 f).integrable_pow_mul (hermitianLebesgue N) m).comp_smul (by positivity)).const_mul _

private lemma trace_pow_conj_unitary {N : ℕ} (k : ℕ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    (((U : Matrix (Fin N) (Fin N) ℂ) * B * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) ^ k).trace =
      (B ^ k).trace := by
  have hU1 : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU2 : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hpow : ∀ n : ℕ,
      ((U : Matrix (Fin N) (Fin N) ℂ) * B * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) ^ n =
        (U : Matrix (Fin N) (Fin N) ℂ) * (B ^ n) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    intro n; induction n with
    | zero => simp [hU2]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc ((U : Matrix (Fin N) (Fin N) ℂ) * B ^ n * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
            ((U : Matrix (Fin N) (Fin N) ℂ) * B * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
          = (U : Matrix (Fin N) (Fin N) ℂ) * B ^ n *
              (((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ)) * B) *
              (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [hpow k, Matrix.trace_mul_comm _ (U : Matrix (Fin N) (Fin N) ℂ)ᴴ,
    ← Matrix.mul_assoc, hU1, Matrix.one_mul]

private lemma trace_pow_eq_sum_eigenvalues₀ {N : ℕ} (k : ℕ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    ((B : Matrix (Fin N) (Fin N) ℂ) ^ k).trace =
      ∑ j : Fin N, ((isHermitian_coe B).eigenvalues₀
        (finCongr (Fintype.card_fin N).symm j) : ℂ) ^ k := by
  let hB := isHermitian_coe B
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)
  have hsp : (B : Matrix (Fin N) (Fin N) ℂ) =
      (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) * D *
        (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    simpa [D, Matrix.star_eq_conjTranspose] using hB.spectral_theorem
  have hpow_tr : ((B : Matrix (Fin N) (Fin N) ℂ) ^ k).trace = (D ^ k).trace := by
    rw [hsp]; exact trace_pow_conj_unitary k hB.eigenvectorUnitary D
  rw [hpow_tr, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  let e₁ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  rw [← Fintype.sum_equiv e₁ (fun i ↦ (hB.eigenvalues₀ i : ℂ) ^ k) _
    (fun i ↦ by rw [hB.eigenvalues_apply_equivOfCardEq])]
  exact (Fintype.sum_equiv (finCongr (Fintype.card_fin N).symm) _ _ fun _ ↦ rfl).symm

private lemma abs_eigenvalue₀_le_norm {N : ℕ}
    (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) (j : Fin N) :
    |(isHermitian_coe B).eigenvalues₀ (finCongr (Fintype.card_fin N).symm j)| ≤ ‖B‖ := by
  have heig_sq : ∑ r : Fin N, ((isHermitian_coe B).eigenvalues₀
      (finCongr (Fintype.card_fin N).symm r)) ^ 2 = ‖B‖ ^ 2 := by
    have htr : ((B : Matrix (Fin N) (Fin N) ℂ) ^ 2).trace.re = ‖B‖ ^ 2 := by
      rw [sq, ← selfAdjoint.hermitian_inner_eq_trace_mul_re, real_inner_self_eq_norm_sq]
    rw [← htr, trace_pow_eq_sum_eigenvalues₀ 2 B]; simp [Complex.re_sum, sq]
  have hle : ((isHermitian_coe B).eigenvalues₀
      (finCongr (Fintype.card_fin N).symm j)) ^ 2 ≤ ‖B‖ ^ 2 := by
    rw [← heig_sq]
    exact Finset.single_le_sum (f := fun r : Fin N ↦ ((isHermitian_coe B).eigenvalues₀
      (finCongr (Fintype.card_fin N).symm r)) ^ 2) (fun r _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hle)

private lemma iteratedDeriv_integral_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ℕ → ℝ → Ω → ℂ) (bound : ℕ → Ω → ℝ)
    (hmeas : ∀ m t, AEStronglyMeasurable (F m t) μ)
    (hdiff : ∀ m t x, HasDerivAt (fun s ↦ F m s x) (F (m + 1) t x) t)
    (hbint : ∀ m, Integrable (bound m) μ)
    (hbnd : ∀ m t x, ‖F m t x‖ ≤ bound m x) :
    (∀ m t, HasDerivAt (fun s ↦ ∫ x, F m s x ∂μ) (∫ x, F (m + 1) t x ∂μ) t) ∧
      (∀ n m t, iteratedDeriv n (fun s ↦ ∫ x, F m s x ∂μ) t = ∫ x, F (m + n) t x ∂μ) := by
  have hhas : ∀ m t, HasDerivAt (fun s ↦ ∫ x, F m s x ∂μ) (∫ x, F (m + 1) t x ∂μ) t := by
    intro m t
    have hF_int : Integrable (F m t) μ := (hbint m).mono' (hmeas m t) (ae_of_all _ (hbnd m t))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (Filter.Eventually.of_forall (hmeas m)) hF_int (hmeas (m + 1) t)
      (ae_of_all _ fun x s _ ↦ hbnd (m + 1) s x) (hbint (m + 1))
      (ae_of_all _ fun x s _ ↦ hdiff m s x)).2
  refine ⟨hhas, fun n ↦ ?_⟩
  induction n with
  | zero => intro m t; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro m t
    rw [iteratedDeriv_succ', show deriv (fun s ↦ ∫ x, F m s x ∂μ) =
        fun s ↦ ∫ x, F (m + 1) s x ∂μ from funext fun s ↦ (hhas m s).deriv, ih (m + 1) t,
      add_assoc, add_comm 1 n]

private lemma iteratedDeriv_det_exp_sum {N : ℕ} (a b : Fin N → ℝ) (k : ℕ) :
    ∑ i : Fin N, iteratedDeriv k (fun t : ℝ ↦
        (Matrix.of fun r j : Fin N ↦
          Complex.exp (Complex.I * (Function.update a i t r : ℂ) * (b j : ℂ))).det) (a i) =
      Complex.I ^ k * (∑ j : Fin N, (b j : ℂ) ^ k) *
        (Matrix.of fun r j : Fin N ↦
          Complex.exp (Complex.I * (a r : ℂ) * (b j : ℂ))).det := by
  have hdet_alt (M : Matrix (Fin N) (Fin N) ℂ) :
      M.det = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) * ∏ r : Fin N, M r (σ r) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
  have hdet (i : Fin N) (t : ℝ) :
      (Matrix.of fun r j : Fin N ↦
          Complex.exp (Complex.I * (Function.update a i t r : ℂ) * (b j : ℂ))).det =
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℂ) *
            ∏ r ∈ Finset.univ.erase i, Complex.exp (Complex.I * (a r : ℂ) * (b (σ r) : ℂ))) *
          Complex.exp (Complex.I * (b (σ i) : ℂ) * (t : ℂ)) := by
    rw [hdet_alt]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Matrix.of_apply]
    have hprod : (∏ r ∈ Finset.univ.erase i,
        Complex.exp (Complex.I * (Function.update a i t r : ℂ) * (b (σ r) : ℂ))) =
        ∏ r ∈ Finset.univ.erase i, Complex.exp (Complex.I * (a r : ℂ) * (b (σ r) : ℂ)) :=
      Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
    rw [Function.update_self, hprod]; ring_nf
  have hexp (z : ℂ) (n : ℕ) (t : ℝ) :
      iteratedDeriv n (fun s : ℝ ↦ Complex.exp (z * (s : ℂ))) t =
        z ^ n * Complex.exp (z * (t : ℂ)) := by
    induction n generalizing t with
    | zero => simp [iteratedDeriv_zero]
    | succ n ih =>
      have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)))
          (z * Complex.exp (z * (s : ℂ))) s := by
        simpa [Function.comp_def, mul_comm] using
          (Complex.hasDerivAt_exp (z * (s : ℂ))).comp s (Complex.ofRealCLM.hasDerivAt.const_mul z)
      rw [iteratedDeriv_succ', show deriv (fun s : ℝ ↦ Complex.exp (z * (s : ℂ))) =
          fun s : ℝ ↦ z * Complex.exp (z * (s : ℂ)) from funext fun s ↦ (hd s).deriv,
        iteratedDeriv_const_mul_field, ih t]; ring
  have hrow (i : Fin N) :
      iteratedDeriv k (fun t : ℝ ↦
          (Matrix.of fun r j : Fin N ↦
            Complex.exp (Complex.I * (Function.update a i t r : ℂ) * (b j : ℂ))).det) (a i) =
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) * (Complex.I * (b (σ i) : ℂ)) ^ k *
          ∏ r : Fin N, Complex.exp (Complex.I * (a r : ℂ) * (b (σ r) : ℂ)) := by
    simp_rw [hdet i]
    have hcd_term (σ : Equiv.Perm (Fin N)) :
        ContDiffAt ℝ k (fun t : ℝ ↦
          ((Equiv.Perm.sign σ : ℂ) *
              ∏ r ∈ Finset.univ.erase i, Complex.exp (Complex.I * (a r : ℂ) * (b (σ r) : ℂ))) *
            Complex.exp (Complex.I * (b (σ i) : ℂ) * (t : ℂ))) (a i) :=
      (contDiff_const.mul
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff :
          ContDiff ℝ (k : ℕ∞ω) fun t : ℝ ↦ (t : ℂ))).cexp)).contDiffAt
    rw [iteratedDeriv_fun_sum fun σ _ ↦ hcd_term σ]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, hexp,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring_nf
  simp_rw [hrow]; rw [Finset.sum_comm]
  calc ∑ σ : Equiv.Perm (Fin N), ∑ i : Fin N,
        (Equiv.Perm.sign σ : ℂ) * (Complex.I * (b (σ i) : ℂ)) ^ k *
          ∏ r : Fin N, Complex.exp (Complex.I * (a r : ℂ) * (b (σ r) : ℂ))
      = ∑ σ : Equiv.Perm (Fin N), (Complex.I ^ k * ∑ j : Fin N, (b j : ℂ) ^ k) *
          ((Equiv.Perm.sign σ : ℂ) *
            ∏ r : Fin N, Complex.exp (Complex.I * (a r : ℂ) * (b (σ r) : ℂ))) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hsum_σ : (∑ i : Fin N, (b (σ i) : ℂ) ^ k) = ∑ j : Fin N, (b j : ℂ) ^ k :=
            Equiv.sum_comp σ fun j ↦ (b j : ℂ) ^ k
          have hpull : (∑ i : Fin N,
              (Equiv.Perm.sign σ : ℂ) * (Complex.I * (b (σ i) : ℂ)) ^ k *
                ∏ r : Fin N, Complex.exp (Complex.I * (a r : ℂ) * (b (σ r) : ℂ))) =
              ((Equiv.Perm.sign σ : ℂ) * Complex.I ^ k *
                ∏ r : Fin N, Complex.exp (Complex.I * (a r : ℂ) * (b (σ r) : ℂ))) *
                ∑ i : Fin N, (b (σ i) : ℂ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
          rw [hpull, hsum_σ]; ring
    _ = Complex.I ^ k * (∑ j : Fin N, (b j : ℂ) ^ k) *
          (Matrix.of fun r j : Fin N ↦ Complex.exp (Complex.I * (a r : ℂ) * (b j : ℂ))).det := by
          rw [← Finset.mul_sum, hdet_alt]; simp only [Matrix.of_apply]

private lemma vandermonde_det_ne_zero {N : ℕ} {a : Fin N → ℝ} (ha : Function.Injective a) :
    (Matrix.vandermonde fun i ↦ (a i : ℂ)).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact sub_ne_zero.mpr (fun heq ↦ (Finset.mem_Ioi.mp hj).ne' (ha (Complex.ofReal_injective heq)))

/-- Trace-derivative diagonalization for unitary-invariant Schwartz functions. -/
theorem hermitianTraceDeriv_schwartz_diag {N : ℕ}
    (f : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ)
    (hinv : ∀ U M, f (hermitianConjLinearIsometry U M) = f M)
    (k : ℕ) {a : Fin N → ℝ} (ha : Function.Injective a) :
    hermitianTraceDeriv k f (hermitianDiag a) =
      ((Matrix.vandermonde fun i ↦ (a i : ℂ)).det)⁻¹ *
        ∑ i : Fin N, iteratedDeriv k (fun t : ℝ ↦
          f (hermitianDiag (Function.update a i t)) *
            (Matrix.vandermonde fun r ↦ (Function.update a i t r : ℂ)).det) (a i) := by
  let eigVec (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) (j : Fin N) : ℝ :=
    (isHermitian_coe B).eigenvalues₀ (finCongr (Fintype.card_fin N).symm j)
  let μU := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)
  let cB (i : Fin N) (U : Matrix.unitaryGroup (Fin N) ℂ)
      (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : ℝ :=
    ∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) j i‖ ^ 2 * eigVec B j
  let dB (i : Fin N) (U : Matrix.unitaryGroup (Fin N) ℂ)
      (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : ℝ :=
    ∑ r ∈ Finset.univ.erase i, ∑ j : Fin N,
      ‖(U : Matrix (Fin N) (Fin N) ℂ) j r‖ ^ 2 * a r * eigVec B j
  have hcB_abs (i : Fin N) (U : Matrix.unitaryGroup (Fin N) ℂ)
      (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : |cB i U B| ≤ ‖B‖ := by
    have hUcol : ∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) j i‖ ^ 2 = 1 := by
      have hdiag := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) i) i
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq, Complex.star_def, Complex.conj_mul'] at hdiag
      simpa [Complex.normSq_eq_norm_sq, Complex.re_sum, ← Complex.ofReal_pow] using
        congrArg Complex.re hdiag
    calc |cB i U B| ≤ ∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) j i‖ ^ 2 * |eigVec B j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)])
      _ ≤ ∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) j i‖ ^ 2 * ‖B‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (abs_eigenvalue₀_le_norm B j) (sq_nonneg _)
      _ = ‖B‖ := by rw [← Finset.sum_mul, hUcol, one_mul]
  have htr_update (i : Fin N) (t : ℝ) (U : Matrix.unitaryGroup (Fin N) ℂ)
      (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
      ((U : Matrix (Fin N) (Fin N) ℂ) *
          (Matrix.diagonal fun r ↦ (Function.update a i t r : ℂ)) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
          (Matrix.diagonal fun j ↦ (eigVec B j : ℂ))).trace =
        ((cB i U B * t + dB i U B : ℝ) : ℂ) := by
    have hrot : ((U : Matrix (Fin N) (Fin N) ℂ) *
          (Matrix.diagonal fun r ↦ (Function.update a i t r : ℂ)) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
          (Matrix.diagonal fun j ↦ (eigVec B j : ℂ))).trace =
        ((Matrix.diagonal fun r ↦ (Function.update a i t r : ℂ)) *
          ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
            (Matrix.diagonal fun j ↦ (eigVec B j : ℂ)) *
            (U : Matrix (Fin N) (Fin N) ℂ))).trace := by
      rw [Matrix.mul_assoc (U : Matrix (Fin N) (Fin N) ℂ),
        Matrix.mul_assoc (U : Matrix (Fin N) (Fin N) ℂ),
        Matrix.trace_mul_comm (U : Matrix (Fin N) (Fin N) ℂ)]
      simp only [Matrix.mul_assoc]
    rw [hrot]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]
    have hsum_entry (r : Fin N) :
        (∑ j : Fin N, (if r = j then (Function.update a i t r : ℂ) else 0) *
          ∑ k_1 : Fin N, (∑ k_2 : Fin N, star ((U : Matrix (Fin N) (Fin N) ℂ) k_2 j) *
            if k_2 = k_1 then (eigVec B k_2 : ℂ) else 0) *
              (U : Matrix (Fin N) (Fin N) ℂ) k_1 r) =
          (Function.update a i t r : ℂ) *
            ∑ k_1 : Fin N, (‖(U : Matrix (Fin N) (Fin N) ℂ) k_1 r‖ ^ 2 : ℂ) *
              (eigVec B k_1 : ℂ) := by
      rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs.symm])
        (fun h ↦ absurd (Finset.mem_univ r) h)]
      simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun k1 _ ↦ ?_
      rw [Finset.sum_eq_single k1 (fun k2 _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ k1) h)]
      simp only [↓reduceIte, Complex.star_def]
      calc (Function.update a i t r : ℂ) *
            ((starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) k1 r) * (eigVec B k1 : ℂ)) *
              (U : Matrix (Fin N) (Fin N) ℂ) k1 r)
          = (Function.update a i t r : ℂ) *
              (((U : Matrix (Fin N) (Fin N) ℂ) k1 r *
                starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) k1 r)) * (eigVec B k1 : ℂ)) := by
              ring
        _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hsum_entry]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have hoff : (∑ r ∈ Finset.univ.erase i, (Function.update a i t r : ℂ) *
        ∑ k_1 : Fin N, (‖(U : Matrix (Fin N) (Fin N) ℂ) k_1 r‖ ^ 2 : ℂ) *
          (eigVec B k_1 : ℂ)) = (dB i U B : ℂ) := by
      simp only [dB, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun k1 _ ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]; ring
    rw [hoff]; simp [cB, mul_comm (t : ℂ)]
  let F_U (i : Fin N) (m : ℕ) (t : ℝ)
      (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ))
      (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    (Complex.I * (cB i U B : ℂ)) ^ m *
      Complex.exp (Complex.I * ((cB i U B * t + dB i U B : ℝ) : ℂ))
  have heig_cont : Continuous eigVec := by
    rw [continuous_pi_iff]; intro j
    have hm : Continuous (fun B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        (⟨(B : Matrix (Fin N) (Fin N) ℂ), isHermitian_coe B⟩ :
          {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp hm)
  have hFU_cont (i : Fin N) (m : ℕ) (t : ℝ) :
      Continuous (fun p : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ×
          Matrix.unitaryGroup (Fin N) ℂ ↦ F_U i m t p.1 p.2) := by
    have hUent (j r : Fin N) :
        Continuous (fun p : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ×
            Matrix.unitaryGroup (Fin N) ℂ ↦ (p.2 : Matrix (Fin N) (Fin N) ℂ) j r) := by
      have hval : Continuous
          (fun p : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ×
            Matrix.unitaryGroup (Fin N) ℂ ↦ (p.2 : Matrix (Fin N) (Fin N) ℂ)) :=
        continuous_subtype_val.comp continuous_snd
      exact (continuous_apply_apply j r).comp hval
    have hc : Continuous (fun p : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ×
          Matrix.unitaryGroup (Fin N) ℂ ↦ cB i p.2 p.1) :=
      continuous_finsetSum _ fun j _ ↦
        ((hUent j i).norm.pow 2).mul ((continuous_apply j).comp (heig_cont.comp continuous_fst))
    have hd : Continuous (fun p : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ×
          Matrix.unitaryGroup (Fin N) ℂ ↦ dB i p.2 p.1) :=
      continuous_finsetSum _ fun r _ ↦ continuous_finsetSum _ fun j _ ↦
        (((hUent j r).norm.pow 2).mul continuous_const).mul
          ((continuous_apply j).comp (heig_cont.comp continuous_fst))
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).pow m |>.mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((hc.mul continuous_const).add hd))))
  have hFU_all (i : Fin N) (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
    iteratedDeriv_integral_of_bound (μ := μU) (fun m t U ↦ F_U i m t B U) (fun m _ ↦ ‖B‖ ^ m)
      (fun m t ↦
        ((hFU_cont i m t).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun m t U ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((cB i U B * s + dB i U B : ℝ) : ℂ))
            (Complex.I * (cB i U B : ℂ)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ ((cB i U B * s + dB i U B : ℝ) : ℂ))
              (cB i U B : ℂ) t := by
            have h1' : HasDerivAt (fun s : ℝ ↦ (cB i U B : ℂ) * (s : ℂ) + (dB i U B : ℂ))
                ((cB i U B : ℂ) * 1) t :=
              (Complex.ofRealCLM.hasDerivAt.const_mul (cB i U B : ℂ)).add_const (dB i U B : ℂ)
            convert h1' using 1
            · ext s; push_cast; rfl
            · ring
          simpa using h1.const_mul Complex.I
        have hd :=
          (Complex.hasDerivAt_exp (Complex.I * ((cB i U B * t + dB i U B : ℝ) : ℂ))).comp t hlin
        rw [show (fun s : ℝ ↦ F_U i m s B U) = fun s ↦ (Complex.I * (cB i U B : ℂ)) ^ m *
            (Complex.exp ∘ fun s ↦ Complex.I * ((cB i U B * s + dB i U B : ℝ) : ℂ)) s from rfl]
        convert hd.const_mul ((Complex.I * (cB i U B : ℂ)) ^ m) using 1
        simp only [F_U, pow_succ']; ring)
      (fun m ↦ integrable_const _)
      (fun m t U ↦ by
        simp only [F_U, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcB_abs i U B) m)
  have hU_eq (i : Fin N) (s : ℝ) (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
      (∫ U, F_U i 0 s B U ∂μU) =
        complexHCIZIntegral Complex.I (Function.update a i s) (eigVec B) := by
    rw [complexHCIZIntegral_def]
    exact integral_congr_ae (ae_of_all _ fun U ↦ by simp [F_U, htr_update])
  have hU_deriv (i : Fin N) (m : ℕ) (t : ℝ)
      (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
      iteratedDeriv m (fun s ↦ complexHCIZIntegral Complex.I (Function.update a i s) (eigVec B))
          t =
        ∫ U, F_U i m t B U ∂μU ∧
      ‖iteratedDeriv m (fun s ↦ complexHCIZIntegral Complex.I (Function.update a i s) (eigVec B))
          t‖ ≤
        ‖B‖ ^ m := by
    have h1 := (hFU_all i B).2 m 0 t; simp only [zero_add] at h1; simp_rw [hU_eq] at h1
    refine ⟨h1, ?_⟩; rw [h1]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _) (ae_of_all _ fun U ↦ by
        simp only [F_U, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcB_abs i U B) m)).trans (by simp))
  have hU_cd (i : Fin N) (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
      ContDiff ℝ ∞
        (fun s ↦ complexHCIZIntegral Complex.I (Function.update a i s) (eigVec B)) := by
    rw [contDiff_infty]; intro n
    have hind : ∀ n m : ℕ, ContDiff ℝ n (fun s ↦ ∫ U, F_U i m s B U ∂μU) := by
      intro n; induction n with
      | zero =>
        intro m; rw [Nat.cast_zero, contDiff_zero]
        exact continuous_iff_continuousAt.mpr fun s ↦ ((hFU_all i B).1 m s).continuousAt
      | succ n ih =>
        intro m; rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨fun s ↦ ((hFU_all i B).1 m s).differentiableAt, by simp, ?_⟩
        rw [show deriv (fun s ↦ ∫ U, F_U i m s B U ∂μU) = fun s ↦ ∫ U, F_U i (m + 1) s B U ∂μU
          from funext fun s ↦ ((hFU_all i B).1 m s).deriv]; exact ih (m + 1)
    simpa [hU_eq] using hind n 0
  have hFf_int := integrable_hermitianFourier_schwartz f
  have hFB (i : Fin N) := iteratedDeriv_integral_of_bound (μ := hermitianLebesgue N)
    (fun m t B ↦ hermitianFourier ⇑f B * ∫ U, F_U i m t B U ∂μU)
    (fun m B ↦ ‖B‖ ^ m * ‖hermitianFourier ⇑f B‖)
    (fun m t ↦ hFf_int.aestronglyMeasurable.mul
      ((hFU_cont i m t).stronglyMeasurable.integral_prod_right (ν := μU)).aestronglyMeasurable)
    (fun m t B ↦ ((hFU_all i B).1 m t).const_mul (hermitianFourier ⇑f B))
    (fun m ↦ integrable_norm_pow_mul_hermitianFourier f m)
    (fun m t B ↦ by
      rw [norm_mul, mul_comm (‖B‖ ^ m)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [(hU_deriv i m t B).1] using (hU_deriv i m t B).2) (norm_nonneg _))
  have hFB_int (i : Fin N) (m : ℕ) (t : ℝ) :
      Integrable (fun B ↦ hermitianFourier ⇑f B * ∫ U, F_U i m t B U ∂μU)
        (hermitianLebesgue N) :=
    (integrable_norm_pow_mul_hermitianFourier f m).mono'
      (hFf_int.aestronglyMeasurable.mul
        ((hFU_cont i m t).stronglyMeasurable.integral_prod_right (ν := μU)).aestronglyMeasurable)
      (ae_of_all _ fun B ↦ by
        rw [norm_mul, mul_comm (‖B‖ ^ m)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [(hU_deriv i m t B).1] using (hU_deriv i m t B).2) (norm_nonneg _))
  let C_N : ℂ := ((2 : ℂ) ^ N * (Real.pi : ℂ) ^ (N ^ 2))⁻¹
  let P (i : Fin N) (t : ℝ) : ℂ := (Matrix.vandermonde fun r ↦ (Function.update a i t r : ℂ)).det
  have hP_cd (i : Fin N) : ContDiff ℝ ∞ (P i) := by
    have hdet : ∀ (M : ℝ → Matrix (Fin N) (Fin N) ℂ),
        (∀ r j, ContDiff ℝ ∞ fun t ↦ M t r j) → ContDiff ℝ ∞ fun t ↦ (M t).det := by
      intro M hM; simp_rw [Matrix.det_apply]
      refine ContDiff.sum fun σ _ ↦ ?_
      simpa [Units.smul_def, zsmul_eq_mul] using
        contDiff_const.mul (contDiff_prod fun r _ ↦ hM (σ r) r)
    refine hdet _ fun r j ↦ ?_
    by_cases hri : r = i
    · subst hri; simp only [Matrix.vandermonde_apply, Function.update_self]
      exact Complex.ofRealCLM.contDiff.pow j
    · simp only [Matrix.vandermonde_apply, Function.update_of_ne hri]; exact contDiff_const
  have hH_cd (i : Fin N) : ContDiff ℝ ∞ (fun t ↦ ∫ B, hermitianFourier ⇑f B *
      complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B) ∂hermitianLebesgue N) := by
    rw [contDiff_infty]; intro n
    have hind : ∀ n m : ℕ, ContDiff ℝ n (fun t ↦ ∫ B, hermitianFourier ⇑f B *
        ∫ U, F_U i m t B U ∂μU ∂hermitianLebesgue N) := by
      intro n; induction n with
      | zero =>
        intro m; rw [Nat.cast_zero, contDiff_zero]
        exact continuous_iff_continuousAt.mpr fun t ↦ ((hFB i).1 m t).continuousAt
      | succ n ih =>
        intro m; rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨fun t ↦ ((hFB i).1 m t).differentiableAt, by simp, ?_⟩
        rw [show deriv (fun t ↦ ∫ B, hermitianFourier ⇑f B * ∫ U, F_U i m t B U ∂μU
            ∂hermitianLebesgue N) = fun t ↦ ∫ B, hermitianFourier ⇑f B *
              ∫ U, F_U i (m + 1) t B U ∂μU ∂hermitianLebesgue N from
          funext fun t ↦ ((hFB i).1 m t).deriv]
        exact ih (m + 1)
    simpa [hU_eq] using hind n 0
  have hle_k : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have hrow_eq (i : Fin N) :
      iteratedDeriv k (fun t ↦ f (hermitianDiag (Function.update a i t)) * P i t) (a i) =
        C_N * ∫ B, hermitianFourier ⇑f B *
          iteratedDeriv k (fun t ↦ P i t *
            complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B)) (a i)
          ∂hermitianLebesgue N := by
    have hdiag_fn : (fun t ↦ f (hermitianDiag (Function.update a i t)) * P i t) =
        fun t ↦ C_N * (P i t * ∫ B, hermitianFourier ⇑f B *
          complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B)
            ∂hermitianLebesgue N) := by
      ext t; rw [hermitianFourier_diag_eq_hciz f.continuous
        (f.integrable (μ := hermitianLebesgue N)) hFf_int hinv (Function.update a i t)]; ring
    rw [hdiag_fn, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_mul ((hP_cd i).of_le hle_k).contDiffAt ((hH_cd i).of_le hle_k).contDiffAt]
    congr 1
    have hterm (j : ℕ) : (k.choose j : ℂ) * iteratedDeriv j (P i) (a i) *
        iteratedDeriv (k - j) (fun t ↦ ∫ B, hermitianFourier ⇑f B *
          complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B) ∂hermitianLebesgue N)
            (a i) =
        ∫ B, ((k.choose j : ℂ) * iteratedDeriv j (P i) (a i)) * (hermitianFourier ⇑f B *
          iteratedDeriv (k - j) (fun t ↦ complexHCIZIntegral Complex.I (Function.update a i t)
            (eigVec B)) (a i)) ∂hermitianLebesgue N := by
      have hid := (hFB i).2 (k - j) 0 (a i); simp only [zero_add] at hid
      simp_rw [hU_eq] at hid; simp_rw [(fun B ↦ (hU_deriv i (k - j) (a i) B).1)]
      rw [hid, ← integral_const_mul]
    simp_rw [hterm]
    rw [← integral_finsetSum (Finset.range (k + 1)) fun j _ ↦ by
      simp_rw [(fun B ↦ (hU_deriv i (k - j) (a i) B).1)]
      exact (hFB_int i (k - j) (a i)).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun B ↦ ?_)
    dsimp only
    rw [iteratedDeriv_fun_mul ((hP_cd i).of_le hle_k).contDiffAt
      ((hU_cd i B).of_le hle_k).contDiffAt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_rows :
      ∑ i : Fin N,
          iteratedDeriv k (fun t ↦ f (hermitianDiag (Function.update a i t)) * P i t) (a i) =
        (Matrix.vandermonde fun i ↦ (a i : ℂ)).det * C_N *
          ∫ B, Complex.I ^ k * ((B : Matrix (Fin N) (Fin N) ℂ) ^ k).trace *
            hermitianFourier ⇑f B * complexHCIZIntegral Complex.I a (eigVec B)
            ∂hermitianLebesgue N := by
    simp_rw [hrow_eq, ← Finset.mul_sum]
    have hint_row (i : Fin N) :
        Integrable (fun B ↦ hermitianFourier ⇑f B * iteratedDeriv k (fun t ↦ P i t *
            complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B)) (a i))
          (hermitianLebesgue N) := by
      have heq : (fun B ↦ hermitianFourier ⇑f B * iteratedDeriv k (fun t ↦ P i t *
            complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B)) (a i)) =
          fun B ↦ ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) * iteratedDeriv j (P i) (a i)) *
            (hermitianFourier ⇑f B * ∫ U, F_U i (k - j) (a i) B U ∂μU) := by
        ext B; rw [iteratedDeriv_fun_mul ((hP_cd i).of_le hle_k).contDiffAt
          ((hU_cd i B).of_le hle_k).contDiffAt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [(hU_deriv i (k - j) (a i) B).1]; ring
      rw [heq]; exact integrable_finsetSum _ fun j _ ↦ (hFB_int i (k - j) (a i)).const_mul _
    rw [← integral_finsetSum _ fun i _ ↦ hint_row i]
    have hae : ∀ᵐ B ∂hermitianLebesgue N,
        (∑ i : Fin N, hermitianFourier ⇑f B * iteratedDeriv k (fun t ↦ P i t *
            complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B)) (a i)) =
        (Matrix.vandermonde fun i ↦ (a i : ℂ)).det *
          (Complex.I ^ k * ((B : Matrix (Fin N) (Fin N) ℂ) ^ k).trace * hermitianFourier ⇑f B *
            complexHCIZIntegral Complex.I a (eigVec B)) := by
      filter_upwards [ae_injective_eigenvalues₀_hermitianLebesgue N] with B hB
      have hbinj : Function.Injective (eigVec B) :=
        hB.comp (finCongr (Fintype.card_fin N).symm).injective
      have hdetB : (Matrix.vandermonde fun j ↦ (eigVec B j : ℂ)).det ≠ 0 :=
        vandermonde_det_ne_zero hbinj
      let K : ℂ := (∏ r : Fin N, (r.val.factorial : ℂ)) *
        (Complex.I ^ (N * (N - 1) / 2) * (Matrix.vandermonde fun j ↦ (eigVec B j : ℂ)).det)⁻¹
      have hhciz_eq (i : Fin N) (t : ℝ) :
          P i t * complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B) =
            K * (Matrix.of fun r j : Fin N ↦ Complex.exp
              (Complex.I * (Function.update a i t r : ℂ) * (eigVec B j : ℂ))).det := by
        have hm :=
          complexHCIZIntegral_mul_det_vandermonde Complex.I (Function.update a i t) (eigVec B)
        have hI : Complex.I ^ (N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
        calc P i t * complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B)
            = (Complex.I ^ (N * (N - 1) / 2) *
                  (Matrix.vandermonde fun j ↦ (eigVec B j : ℂ)).det)⁻¹ *
                (Complex.I ^ (N * (N - 1) / 2) * P i t *
                  (Matrix.vandermonde fun j ↦ (eigVec B j : ℂ)).det *
                  complexHCIZIntegral Complex.I (Function.update a i t) (eigVec B)) := by
                field_simp [hI, hdetB]
          _ = K * (Matrix.of fun r j : Fin N ↦
                Complex.exp
                  (Complex.I * (Function.update a i t r : ℂ) * (eigVec B j : ℂ))).det := by
                rw [hm]; ring
      rw [← Finset.mul_sum]
      simp_rw [fun i ↦ congrArg (fun g ↦ iteratedDeriv k g (a i)) (funext (hhciz_eq i)),
        iteratedDeriv_const_mul_field, ← Finset.mul_sum, iteratedDeriv_det_exp_sum a (eigVec B) k]
      have hm0 := complexHCIZIntegral_mul_det_vandermonde Complex.I a (eigVec B)
      have hI : Complex.I ^ (N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      have hK_det : K * (Matrix.of fun r j : Fin N ↦
          Complex.exp (Complex.I * (a r : ℂ) * (eigVec B j : ℂ))).det =
          (Matrix.vandermonde fun i ↦ (a i : ℂ)).det *
            complexHCIZIntegral Complex.I a (eigVec B) := by
        calc K * (Matrix.of fun r j : Fin N ↦
              Complex.exp (Complex.I * (a r : ℂ) * (eigVec B j : ℂ))).det
            = (Complex.I ^ (N * (N - 1) / 2) *
                  (Matrix.vandermonde fun j ↦ (eigVec B j : ℂ)).det)⁻¹ *
                ((∏ r : Fin N, (r.val.factorial : ℂ)) * (Matrix.of fun r j : Fin N ↦
                  Complex.exp (Complex.I * (a r : ℂ) * (eigVec B j : ℂ))).det) := by
                simp only [K]; ring
          _ = (Complex.I ^ (N * (N - 1) / 2) *
                  (Matrix.vandermonde fun j ↦ (eigVec B j : ℂ)).det)⁻¹ *
                (Complex.I ^ (N * (N - 1) / 2) * (Matrix.vandermonde fun i ↦ (a i : ℂ)).det *
                  (Matrix.vandermonde fun j ↦ (eigVec B j : ℂ)).det *
                  complexHCIZIntegral Complex.I a (eigVec B)) := by rw [← hm0]
          _ = _ := by field_simp [hI, hdetB]
      rw [show hermitianFourier ⇑f B * (K * ((Complex.I ^ k * ∑ j : Fin N, (eigVec B j : ℂ) ^ k) *
          (Matrix.of fun r j : Fin N ↦
            Complex.exp (Complex.I * (a r : ℂ) * (eigVec B j : ℂ))).det)) =
          hermitianFourier ⇑f B * (Complex.I ^ k * ∑ j : Fin N, (eigVec B j : ℂ) ^ k) *
            (K * (Matrix.of fun r j : Fin N ↦
              Complex.exp (Complex.I * (a r : ℂ) * (eigVec B j : ℂ))).det) by ring,
        hK_det, ← trace_pow_eq_sum_eigenvalues₀]
      ring
    rw [integral_congr_ae hae, integral_const_mul]; ring
  have htr_avg : hermitianTraceDeriv k f (hermitianDiag a) =
      C_N * ∫ B, Complex.I ^ k * ((B : Matrix (Fin N) (Fin N) ℂ) ^ k).trace *
        hermitianFourier ⇑f B * complexHCIZIntegral Complex.I a (eigVec B)
        ∂hermitianLebesgue N := by
    rw [hermitianTraceDeriv_schwartz_eq_fourier k f (hermitianDiag a)]; congr 1
    refine integral_unitaryInvariant_mul_exp_trace_eq_hciz ?_ (fun U B ↦ ?_) a
    · have hbnd : Integrable (fun B ↦ (N : ℝ) * ‖B‖ ^ k * ‖hermitianFourier ⇑f B‖)
          (hermitianLebesgue N) := by
        simpa [mul_assoc] using (integrable_norm_pow_mul_hermitianFourier f k).const_mul (N : ℝ)
      refine hbnd.mono' ((aestronglyMeasurable_const.mul
        (Continuous.matrix_trace ((continuous_subtype_val).pow k)).aestronglyMeasurable).mul
        hFf_int.aestronglyMeasurable) (ae_of_all _ fun B ↦ ?_)
      have htr_le : ‖((B : Matrix (Fin N) (Fin N) ℂ) ^ k).trace‖ ≤ (N : ℝ) * ‖B‖ ^ k := by
        rw [trace_pow_eq_sum_eigenvalues₀]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖B‖ ^ k)
          fun j _ ↦ ?_).trans (by simp))
        simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalue₀_le_norm B j) k
      simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right htr_le (norm_nonneg _)
    · simp only [coe_hermitianConjLinearIsometry, trace_pow_conj_unitary,
        hermitianFourier_hermitianConj hinv]
  rw [htr_avg, hsum_rows, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (vandermonde_det_ne_zero ha), one_mul]

private lemma hermitianEntryDerivIter_congr_nhds {N : ℕ} (l : List (Fin N × Fin N))
    {f g : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ}
    {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)} (hfg : f =ᶠ[𝓝 A] g) :
    hermitianEntryDerivIter l f =ᶠ[𝓝 A] hermitianEntryDerivIter l g := by
  induction l with
  | nil => exact hfg
  | cons p l ih =>
    rcases p with ⟨i, j⟩
    filter_upwards [ih.eventually_nhds] with B hB
    simp only [hermitianEntryDerivIter, hermitianEntryDeriv, Filter.EventuallyEq.fderiv_eq hB]

/-- **Trace-derivative diagonalization for smooth unitary-invariant functions**. -/
theorem hermitianTraceDeriv_diag_of_unitaryInvariant {N : ℕ}
    {f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (hf_cd : ContDiff ℝ ∞ f)
    (hinv : ∀ U M, f (hermitianConjLinearIsometry U M) = f M)
    (k : ℕ) {a : Fin N → ℝ} (ha : Function.Injective a) :
    hermitianTraceDeriv k f (hermitianDiag a) =
      ((Matrix.vandermonde fun i ↦ (a i : ℂ)).det)⁻¹ *
        ∑ i : Fin N, iteratedDeriv k (fun t : ℝ ↦
          f (hermitianDiag (Function.update a i t)) *
            (Matrix.vandermonde fun r ↦ (Function.update a i t r : ℂ)).det) (a i) := by
  let R : ℝ := ‖hermitianDiag a‖ + 1
  have hR_pos : 0 < R := by positivity
  let χ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℝ :=
    fun M ↦ Real.smoothTransition (2 - ‖M‖ ^ 2 / R ^ 2)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (R ^ 2)))
  let g : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ := fun M ↦ (χ M : ℂ) * f M
  have hg_cd : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp hχ_cd).mul hf_cd
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      fun M hM ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra! hlt
    have hle : 2 - ‖M‖ ^ 2 / R ^ 2 ≤ 0 := by
      have hsq : 4 * R ^ 2 < ‖M‖ ^ 2 := by nlinarith
      have hdiv : 4 < ‖M‖ ^ 2 / R ^ 2 := by rw [lt_div_iff₀ (sq_pos_of_pos hR_pos)]; linarith
      linarith
    have hχ0 : χ M = 0 := Real.smoothTransition.zero_of_nonpos hle
    exact hM (by simp [g, hχ0])
  let gS := hg_supp.toSchwartzMap hg_cd
  have hgS_inv : ∀ U M, gS (hermitianConjLinearIsometry U M) = gS M := fun U M ↦ by
    simp [gS, HasCompactSupport.toSchwartzMap_toFun, g, χ,
      (hermitianConjLinearIsometry U).norm_map M, hinv U M]
  have hχ_one (M : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) (hM : ‖M‖ < R) :
      χ M = 1 := Real.smoothTransition.one_of_one_le (by
    have hdiv : ‖M‖ ^ 2 / R ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hR_pos)).mpr (by nlinarith [norm_nonneg M])
    linarith)
  have hgS_nhds :
      (gS : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ) =ᶠ[𝓝 (hermitianDiag a)]
        f := by
    have haR : ‖hermitianDiag a‖ < R := by dsimp [R]; linarith
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds haR] with M hM
    simp [gS, HasCompactSupport.toSchwartzMap_toFun, g, hχ_one M hM]
  have hLHS : hermitianTraceDeriv k gS (hermitianDiag a) =
      hermitianTraceDeriv k f (hermitianDiag a) := by
    cases k with
    | zero => simp [hermitianTraceDeriv, hgS_nhds.eq_of_nhds]
    | succ m =>
      simp only [hermitianTraceDeriv]
      exact Finset.sum_congr rfl fun ι _ ↦
        (hermitianEntryDerivIter_congr_nhds _ hgS_nhds).eq_of_nhds
  have hRHS (i : Fin N) :
      iteratedDeriv k (fun t : ℝ ↦ gS (hermitianDiag (Function.update a i t)) *
          (Matrix.vandermonde fun r ↦ (Function.update a i t r : ℂ)).det) (a i) =
        iteratedDeriv k (fun t : ℝ ↦ f (hermitianDiag (Function.update a i t)) *
          (Matrix.vandermonde fun r ↦ (Function.update a i t r : ℂ)).det) (a i) := by
    refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
    have hcont : Continuous (fun t : ℝ ↦ hermitianDiag (Function.update a i t)) := by
      refine Continuous.subtype_mk (continuous_pi fun r ↦ continuous_pi fun s ↦ ?_) _
      by_cases hrs : r = s
      · subst hrs; simp only [Matrix.diagonal_apply_eq]
        by_cases hri : r = i
        · subst hri; simp only [Function.update_self]; exact Complex.continuous_ofReal
        · simp only [Function.update_of_ne hri]; exact continuous_const
      · simp only [Matrix.diagonal_apply_ne _ hrs]; exact continuous_const
    have hca : Tendsto (fun t : ℝ ↦ hermitianDiag (Function.update a i t))
        (𝓝 (a i)) (𝓝 (hermitianDiag a)) := by
      have h1 : Tendsto (fun t : ℝ ↦ hermitianDiag (Function.update a i t))
          (𝓝 (a i)) (𝓝 (hermitianDiag (Function.update a i (a i)))) := hcont.continuousAt
      rwa [Function.update_eq_self] at h1
    filter_upwards [hgS_nhds.comp_tendsto hca] with t ht
    rw [show gS (hermitianDiag (Function.update a i t)) =
      f (hermitianDiag (Function.update a i t)) from ht]
  rw [← hLHS, hermitianTraceDeriv_schwartz_diag gS hgS_inv k ha]; simp_rw [hRHS]

private lemma hermitianTraceDeriv_sq_trace_two (a : Fin 2 → ℝ) :
    hermitianTraceDeriv 2
        (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) ↦
          ((M : Matrix (Fin 2) (Fin 2) ℂ) ^ 2).trace)
        (hermitianDiag a) = 8 := by
  let f : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) → ℂ :=
    fun M ↦ ((M : Matrix (Fin 2) (Fin 2) ℂ) ^ 2).trace
  let L (r s : Fin 2) : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun M := (M : Matrix (Fin 2) (Fin 2) ℂ) r s
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  have hL (r s : Fin 2) (M : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :
      L r s M = (M : Matrix (Fin 2) (Fin 2) ℂ) r s := rfl
  have hf_fderiv (A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :
      HasFDerivAt f (∑ r : Fin 2, ∑ s : Fin 2, (L r s A • L s r + L s r A • L r s)) A := by
    have heq : f = ∑ r : Fin 2, ∑ s : Fin 2, fun M ↦ L r s M * L s r M := by
      ext M; simp [f, sq, Matrix.trace, Matrix.mul_apply, hL]
    rw [heq]; exact HasFDerivAt.sum fun r _ ↦ HasFDerivAt.sum fun s _ ↦
      (L r s).hasFDerivAt.mul (L s r).hasFDerivAt
  have hfirst (k l : Fin 2) (A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :
      hermitianEntryDeriv k l f A = 2 * (A : Matrix (Fin 2) (Fin 2) ℂ) l k := by
    rw [hermitianEntryDeriv, (hf_fderiv A).fderiv]
    simp only [sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hL]
    have htr (H : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :
        (∑ r : Fin 2, ∑ s : Fin 2,
          ((A : Matrix (Fin 2) (Fin 2) ℂ) r s * (H : Matrix (Fin 2) (Fin 2) ℂ) s r +
            (A : Matrix (Fin 2) (Fin 2) ℂ) s r * (H : Matrix (Fin 2) (Fin 2) ℂ) r s)) =
          2 * ((H : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r s ↦
          (A : Matrix (Fin 2) (Fin 2) ℂ) s r * (H : Matrix (Fin 2) (Fin 2) ℂ) r s)]
      simp only [mul_comm ((A : Matrix (Fin 2) (Fin 2) ℂ) _ _), ← Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦
          (H : Matrix (Fin 2) (Fin 2) ℂ) i j * (A : Matrix (Fin 2) (Fin 2) ℂ) j i)]
      simp only [← two_mul, ← Finset.mul_sum]
    rw [htr, htr]
    calc 2 * ((hermitianRealDir k l : Matrix (Fin 2) (Fin 2) ℂ) *
            (A : Matrix (Fin 2) (Fin 2) ℂ)).trace -
          Complex.I * (2 * ((hermitianImagDir k l : Matrix (Fin 2) (Fin 2) ℂ) *
            (A : Matrix (Fin 2) (Fin 2) ℂ)).trace)
        = 2 * (((hermitianRealDir k l : Matrix (Fin 2) (Fin 2) ℂ) *
              (A : Matrix (Fin 2) (Fin 2) ℂ)).trace -
            Complex.I * ((hermitianImagDir k l : Matrix (Fin 2) (Fin 2) ℂ) *
              (A : Matrix (Fin 2) (Fin 2) ℂ)).trace) := by ring
      _ = 2 * (A : Matrix (Fin 2) (Fin 2) ℂ) l k := by rw [trace_hermitianEntryDir_mul]
  have hsecond (i j k l : Fin 2) :
      hermitianEntryDeriv i j (hermitianEntryDeriv k l f) (hermitianDiag a) =
        if i = l ∧ j = k then 2 else 0 := by
    have hfeq : hermitianEntryDeriv k l f = fun M ↦ 2 * L l k M := funext (hfirst k l)
    rw [hfeq]
    have hd : HasFDerivAt
        (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) ↦ 2 * L l k M)
        ((2 : ℂ) • L l k) (hermitianDiag a) :=
      (L l k).hasFDerivAt.const_mul 2
    rw [hermitianEntryDeriv, hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hL]
    have htr : ((hermitianRealDir i j : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single k l 1).trace -
        Complex.I *
          ((hermitianImagDir i j : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single k l 1).trace =
        if i = l ∧ j = k then 1 else 0 := by
      rw [trace_hermitianEntryDir_mul]; simp [Matrix.single_apply, eq_comm, and_comm]
    calc 2 * (hermitianRealDir i j : Matrix (Fin 2) (Fin 2) ℂ) l k -
          Complex.I * (2 * (hermitianImagDir i j : Matrix (Fin 2) (Fin 2) ℂ) l k)
        = 2 * (((hermitianRealDir i j : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single k l 1).trace -
            Complex.I * ((hermitianImagDir i j : Matrix (Fin 2) (Fin 2) ℂ) *
              Matrix.single k l 1).trace) := by
            simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]; ring
      _ = _ := by rw [htr]; split_ifs <;> ring
  let all2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ ![p.1, p.2], fun g ↦ (g 0, g 1), fun ⟨_, _⟩ ↦ rfl,
      fun g ↦ funext fun x ↦ by fin_cases x <;> rfl⟩
  change hermitianTraceDeriv 2 f (hermitianDiag a) = 8
  simp only [hermitianTraceDeriv, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
    hermitianEntryDerivIter]
  rw [← Fintype.sum_equiv all2 _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]; simp [all2, hsecond]; norm_num

/-- Explicit `N = 2` non-vacuity witness for `hermitianTraceDeriv_diag_of_unitaryInvariant`
with `f(M) = Tr(M^2)`, `k = 2`, and `a = ![0, 1]`. -/
theorem hermitianTraceDeriv_diag_fin_two_witness :
    let f : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) → ℂ :=
      fun M ↦ ((M : Matrix (Fin 2) (Fin 2) ℂ) ^ 2).trace
    let a : Fin 2 → ℝ := ![0, 1]
    Function.Injective a ∧
      hermitianTraceDeriv 2 f (hermitianDiag a) = 8 ∧
      ((Matrix.vandermonde fun i ↦ (a i : ℂ)).det)⁻¹ *
        ∑ i : Fin 2, iteratedDeriv 2 (fun t : ℝ ↦
          f (hermitianDiag (Function.update a i t)) *
            (Matrix.vandermonde fun r ↦ (Function.update a i t r : ℂ)).det) (a i) = 8 := by
  intro f a
  have ha : Function.Injective a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a]
  have hRHS : ((Matrix.vandermonde fun i ↦ (a i : ℂ)).det)⁻¹ *
      ∑ i : Fin 2, iteratedDeriv 2 (fun t : ℝ ↦
        f (hermitianDiag (Function.update a i t)) *
          (Matrix.vandermonde fun r ↦ (Function.update a i t r : ℂ)).det) (a i) = 8 := by
    have hdet : (Matrix.vandermonde fun i ↦ (a i : ℂ)).det = 1 := by
      simp [Matrix.det_fin_two, Matrix.vandermonde_apply, a]
    have h0 : (fun t : ℝ ↦ f (hermitianDiag (Function.update a 0 t)) *
        (Matrix.vandermonde fun r ↦ (Function.update a 0 t r : ℂ)).det) =
        fun t : ℝ ↦ ((t : ℂ) ^ 2 + 1) * (1 - (t : ℂ)) := by
      ext t; simp [f, a, sq, Matrix.trace, Matrix.mul_apply, Matrix.det_fin_two,
        Matrix.vandermonde_apply]
    have h1 : (fun t : ℝ ↦ f (hermitianDiag (Function.update a 1 t)) *
        (Matrix.vandermonde fun r ↦ (Function.update a 1 t r : ℂ)).det) =
        fun t : ℝ ↦ (t : ℂ) ^ 3 := by
      ext t; simp [f, a, sq, Matrix.trace, Matrix.mul_apply, Matrix.det_fin_two,
        Matrix.vandermonde_apply]; ring
    have hof (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hd2 (p d1 d2 : ℝ → ℂ)
        (h1d : ∀ t, HasDerivAt p (d1 t) t) (h2d : ∀ t, HasDerivAt d1 (d2 t) t) (t : ℝ) :
        iteratedDeriv 2 p t = d2 t := by
      rw [iteratedDeriv_succ', iteratedDeriv_one,
        show deriv p = d1 from funext fun s ↦ (h1d s).deriv]; exact (h2d t).deriv
    have hval0 : iteratedDeriv 2 (fun t : ℝ ↦ ((t : ℂ) ^ 2 + 1) * (1 - (t : ℂ))) (a 0) = 2 := by
      refine (hd2 _ (fun t ↦ -1 + 2 * (t : ℂ) - 3 * (t : ℂ) ^ 2)
        (fun t ↦ 2 - 6 * (t : ℂ)) (fun t ↦ ?_) (fun t ↦ ?_) (a 0)).trans (by simp [a])
      · convert (((hof t).fun_pow 2).add_const 1).mul ((hof t).const_sub 1) using 1; ring
      · convert (((hof t).const_mul 2).const_add (-1)).sub (((hof t).fun_pow 2).const_mul 3)
          using 1; ring
    have hval1 : iteratedDeriv 2 (fun t : ℝ ↦ (t : ℂ) ^ 3) (a 1) = 6 := by
      refine (hd2 _ (fun t ↦ 3 * (t : ℂ) ^ 2) (fun t ↦ 6 * (t : ℂ))
        (fun t ↦ by convert (hof t).fun_pow 3 using 1; ring)
        (fun t ↦ by convert ((hof t).fun_pow 2).const_mul 3 using 1; ring)
        (a 1)).trans (by simp [a])
    rw [hdet, inv_one, one_mul, Fin.sum_univ_two, h0, h1, hval0, hval1]; norm_num
  exact ⟨ha, hermitianTraceDeriv_sq_trace_two a, hRHS⟩

/-- Sharpness counterexample for spectral injectivity in
`hermitianTraceDeriv_diag_of_unitaryInvariant`: at `N = 2`, `a = ![1, 1]` fails injectivity and
the Vandermonde denominator vanishes, making the right-hand side `0` while the left-hand side
equals `8`. -/
theorem hermitianTraceDeriv_diag_ne_of_not_injective :
    let f : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) → ℂ :=
      fun M ↦ ((M : Matrix (Fin 2) (Fin 2) ℂ) ^ 2).trace
    let a : Fin 2 → ℝ := ![1, 1]
    ¬ Function.Injective a ∧
      hermitianTraceDeriv 2 f (hermitianDiag a) ≠
        ((Matrix.vandermonde fun i ↦ (a i : ℂ)).det)⁻¹ *
          ∑ i : Fin 2, iteratedDeriv 2 (fun t : ℝ ↦
            f (hermitianDiag (Function.update a i t)) *
              (Matrix.vandermonde fun r ↦ (Function.update a i t r : ℂ)).det) (a i) := by
  intro f a
  refine ⟨fun h ↦ by have : (0 : Fin 2) = 1 := h rfl; contradiction, ?_⟩
  have hdet0 : (Matrix.vandermonde fun i ↦ (a i : ℂ)).det = 0 := by
    simp [Matrix.det_fin_two, Matrix.vandermonde_apply, a]
  rw [hdet0, hermitianTraceDeriv_sq_trace_two a]; norm_num

end TraceDifferentialOperators

end HermitianMatrix
