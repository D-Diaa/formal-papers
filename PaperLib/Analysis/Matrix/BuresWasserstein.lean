/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Matrix Bures–Wasserstein Divergence, Variational Convexity, and Balls

Real matrix Bures–Wasserstein theory built on `TauCeti.gaussianWassersteinSq`,
`PaperLib.MeasureTheory.OptimalTransport.GaussianBures`, and
`PaperLib.Analysis.Matrix.OrthogonalProcrustes`, proved under standard Lean axioms:

1. **Divergence & indiscernibility (`Matrix.buresWasserstein`)**: trace-square-root formula,
   symmetry, nonnegativity, zero evaluations, indiscernibility for arbitrary positive semidefinite
   matrices (including singular ones), Gaussian $W_2^2$ bridge, orthogonal conjugation invariance,
   and diagonal square-root reduction.
2. **Block-PSD variational characterization & joint convexity**: infimal block-PSD formula, joint
   convexity on $\{A \succeq 0\} \times \{B \succeq 0\}$, and single-argument convexity.
3. **Bures–Wasserstein balls (`Matrix.buresWassersteinBall`)**: joint continuity on PSD cones,
   trace bound $(\sqrt{\mathrm{Tr}(\Omega_1)} - \sqrt{\mathrm{Tr}(\Omega_2)})^2 \le$
   $\mathrm{BW}(\Omega_1, \Omega_2)$, convexity, closedness, boundedness, and compactness.
4. **Singular non-vacuity witness (`Fin 2`)**: explicit rank-deficient positive semidefinite
   evaluations distinguishing singular covariance matrices.

## Main declarations

- **Divergence & invariance**: `Matrix.buresWasserstein`, `Matrix.buresWasserstein_def`,
  `Matrix.buresWasserstein_eq_trace_sub`, `Matrix.buresWasserstein_eq_gaussianWassersteinSq`,
  `Matrix.buresWasserstein_nonneg`, `Matrix.buresWasserstein_comm`,
  `Matrix.buresWasserstein_self`, `Matrix.buresWasserstein_zero_left`,
  `Matrix.buresWasserstein_zero_right`, `Matrix.buresWasserstein_eq_wassersteinEDist_sq`,
  `Matrix.buresWasserstein_eq_frobenius_sub_nuclearNorm`, `Matrix.buresWasserstein_eq_zero_iff`,
  `Matrix.buresWasserstein_mul_orthogonal_conj`, `Matrix.buresWasserstein_diagonal_sq`.
- **Variational block-PSD formula & convexity**:
  `Matrix.buresWasserstein_le_trace_sub_of_posSemidef_fromBlocks`,
  `Matrix.exists_posSemidef_fromBlocks_buresWasserstein_eq`,
  `Matrix.buresWasserstein_eq_sInf_fromBlocks`, `Matrix.buresWasserstein_convex_comb_le`,
  `Matrix.convexOn_buresWasserstein`, `Matrix.convexOn_buresWasserstein_left`,
  `Matrix.convexOn_buresWasserstein_right`.
- **Balls, continuity & compactness**: `Matrix.buresWassersteinBall`,
  `Matrix.buresWassersteinBall_def`, `Matrix.mem_buresWassersteinBall_iff`,
  `Matrix.buresWassersteinBall_nonempty_iff`, `Matrix.buresWassersteinBall_zero`,
  `Matrix.convex_buresWassersteinBall`, `Matrix.continuousOn_buresWasserstein`,
  `Matrix.continuousOn_buresWasserstein_left`, `Matrix.sq_sub_sqrt_trace_le_buresWasserstein`,
  `Matrix.trace_le_of_mem_buresWassersteinBall`, `Matrix.abs_entry_le_trace_of_posSemidef`,
  `Matrix.isClosed_buresWassersteinBall`, `Matrix.isCompact_buresWassersteinBall`,
  `Matrix.buresWasserstein_singular_witness_fin_two`.
-/

public section

noncomputable section

open Set
open scoped MatrixOrder RealInnerProductSpace

namespace Matrix

/-! ### Private Algebraic Helpers -/

section Helpers

open scoped Matrix.Norms.Frobenius in
private lemma abs_trace_transpose_mul_le_frobenius {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) : |(Aᵀ * B).trace| ≤ ‖A‖ * ‖B‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← frobenius_inner_eq_trace_conjTranspose_mul]
  exact abs_real_inner_le_norm A B

end Helpers

/-! ### 1. Matrix Bures–Wasserstein Divergence, Basic Properties, and Indiscernibility -/

section BasicBures

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix Bures–Wasserstein squared divergence
`BW(Ω₁, Ω₂) = Ω₁.trace + Ω₂.trace - 2 * (CFC.sqrt (CFC.sqrt Ω₂ * Ω₁ * CFC.sqrt Ω₂)).trace`. -/
def buresWasserstein (Ω₁ Ω₂ : Matrix ι ι ℝ) : ℝ := TauCeti.gaussianWassersteinSq 0 0 Ω₂ Ω₁

/-- Definitional expansion of `Matrix.buresWasserstein`. -/
theorem buresWasserstein_def (Ω₁ Ω₂ : Matrix ι ι ℝ) :
    buresWasserstein Ω₁ Ω₂ = TauCeti.gaussianWassersteinSq 0 0 Ω₂ Ω₁ := by rfl

/-- Explicit trace-square-root formula for `Matrix.buresWasserstein`. -/
theorem buresWasserstein_eq_trace_sub (Ω₁ Ω₂ : Matrix ι ι ℝ) :
    buresWasserstein Ω₁ Ω₂ =
      Ω₁.trace + Ω₂.trace - 2 * (CFC.sqrt (CFC.sqrt Ω₂ * Ω₁ * CFC.sqrt Ω₂)).trace := by
  rw [buresWasserstein_def, TauCeti.gaussianWassersteinSq_def]
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]; ring

/-- On PSD matrices, `buresWasserstein Ω₁ Ω₂` equals `TauCeti.gaussianWassersteinSq 0 0 Ω₁ Ω₂`.
-/
theorem buresWasserstein_eq_gaussianWassersteinSq {Ω₁ Ω₂ : Matrix ι ι ℝ}
    (hΩ₁ : Ω₁.PosSemidef) (hΩ₂ : Ω₂.PosSemidef) :
    buresWasserstein Ω₁ Ω₂ = TauCeti.gaussianWassersteinSq 0 0 Ω₁ Ω₂ :=
  MeasureTheory.gaussianWassersteinSq_comm hΩ₂ hΩ₁ 0 0

/-- Nonnegativity of `Matrix.buresWasserstein` for positive semidefinite matrices. -/
theorem buresWasserstein_nonneg {Ω₁ Ω₂ : Matrix ι ι ℝ}
    (hΩ₁ : Ω₁.PosSemidef) (hΩ₂ : Ω₂.PosSemidef) : 0 ≤ buresWasserstein Ω₁ Ω₂ :=
  MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef hΩ₂ hΩ₁ 0 0

/-- Symmetry of `Matrix.buresWasserstein` on positive semidefinite matrices. -/
theorem buresWasserstein_comm {Ω₁ Ω₂ : Matrix ι ι ℝ}
    (hΩ₁ : Ω₁.PosSemidef) (hΩ₂ : Ω₂.PosSemidef) :
    buresWasserstein Ω₁ Ω₂ = buresWasserstein Ω₂ Ω₁ :=
  MeasureTheory.gaussianWassersteinSq_comm hΩ₂ hΩ₁ 0 0

/-- `Matrix.buresWasserstein` vanishes on the diagonal for positive semidefinite matrices. -/
@[simp, grind =] theorem buresWasserstein_self {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosSemidef) :
    buresWasserstein Ω Ω = 0 := MeasureTheory.gaussianWassersteinSq_self hΩ 0

/-- Bures–Wasserstein distance from `0` to `Ω` equals `Ω.trace`. -/
@[simp, grind =] theorem buresWasserstein_zero_left (Ω : Matrix ι ι ℝ) :
    buresWasserstein 0 Ω = Ω.trace := by
  rw [buresWasserstein_eq_trace_sub, trace_zero, zero_add, Matrix.mul_zero, Matrix.zero_mul,
    CFC.sqrt_zero, trace_zero, mul_zero, sub_zero]

/-- Bures–Wasserstein distance from `Ω` to `0` equals `Ω.trace`. -/
@[simp, grind =] theorem buresWasserstein_zero_right (Ω : Matrix ι ι ℝ) :
    buresWasserstein Ω 0 = Ω.trace := by
  rw [buresWasserstein_eq_trace_sub, trace_zero, add_zero, CFC.sqrt_zero, Matrix.zero_mul,
    Matrix.zero_mul, CFC.sqrt_zero, trace_zero, mul_zero, sub_zero]

/-- Bridge to optimal transport: `buresWasserstein Ω₁ Ω₂` equals the squared quadratic Wasserstein
distance between centered Gaussian laws `N(0, Ω₁)` and `N(0, Ω₂)`. -/
theorem buresWasserstein_eq_wassersteinEDist_sq {Ω₁ Ω₂ : Matrix ι ι ℝ}
    (hΩ₁ : Ω₁.PosSemidef) (hΩ₂ : Ω₂.PosSemidef) :
    buresWasserstein Ω₁ Ω₂ =
      (TauCeti.wassersteinEDist 2 (ProbabilityTheory.multivariateGaussian 0 Ω₁)
        (ProbabilityTheory.multivariateGaussian 0 Ω₂)).toReal ^ 2 := by
  rw [buresWasserstein_eq_gaussianWassersteinSq hΩ₁ hΩ₂,
    MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hΩ₁ hΩ₂]

/-- Factorized Gram/Cholesky representation of `Matrix.buresWasserstein` via nuclear norm. -/
theorem buresWasserstein_eq_frobenius_sub_nuclearNorm {κ τ : Type*}
    [Fintype κ] [Fintype τ] [DecidableEq τ] (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) :
    open scoped Matrix.Norms.Frobenius in
    buresWasserstein (L * Lᵀ) (M * Mᵀ) = ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * nuclearNorm (Lᵀ * M) := by
  have hL : (L * Lᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose L
  have hM : (M * Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  rw [buresWasserstein_eq_gaussianWassersteinSq hL hM,
    gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm]

/-- **Indiscernibility of `Matrix.buresWasserstein`** for arbitrary (possibly singular) positive
semidefinite matrices: `buresWasserstein Ω₁ Ω₂ = 0 ↔ Ω₁ = Ω₂`. -/
theorem buresWasserstein_eq_zero_iff {Ω₁ Ω₂ : Matrix ι ι ℝ}
    (hΩ₁ : Ω₁.PosSemidef) (hΩ₂ : Ω₂.PosSemidef) : buresWasserstein Ω₁ Ω₂ = 0 ↔ Ω₁ = Ω₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ buresWasserstein_self hΩ₁⟩
  open scoped Matrix.Norms.Frobenius in
  let L := CFC.sqrt Ω₁; let M := CFC.sqrt Ω₂
  have hL : L * Lᵀ = Ω₁ := hΩ₁.sqrt_mul_transpose_sqrt
  have hM : M * Mᵀ = Ω₂ := hΩ₂.sqrt_mul_transpose_sqrt
  have hleast := isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq M L
  rw [hM, hL, ← buresWasserstein_def, h] at hleast
  obtain ⟨Q, hQ, hnorm0⟩ := hleast.1
  have hMLQ : M = L * Q :=
    sub_eq_zero.mp (norm_eq_zero.mp (by simpa [sq_eq_zero_iff] using hnorm0))
  calc Ω₁ = L * (Q * Qᵀ) * Lᵀ := by rw [mul_eq_one_comm.mp hQ, Matrix.mul_one, hL]
    _ = (L * Q) * (L * Q)ᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Ω₂ := by rw [← hMLQ, hM]

/-- **Orthogonal conjugation invariance** of `Matrix.buresWasserstein`. -/
theorem buresWasserstein_mul_orthogonal_conj {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1)
    {Ω₁ Ω₂ : Matrix ι ι ℝ} (hΩ₁ : Ω₁.PosSemidef) (hΩ₂ : Ω₂.PosSemidef) :
    buresWasserstein (P * Ω₁ * Pᵀ) (P * Ω₂ * Pᵀ) = buresWasserstein Ω₁ Ω₂ := by
  open scoped Matrix.Norms.Frobenius in
  let L := CFC.sqrt Ω₁; let M := CFC.sqrt Ω₂
  have hL : L * Lᵀ = Ω₁ := hΩ₁.sqrt_mul_transpose_sqrt
  have hM : M * Mᵀ = Ω₂ := hΩ₂.sqrt_mul_transpose_sqrt
  have hnorm (X : Matrix ι ι ℝ) : ‖P * X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Pᵀ P X, hP, Matrix.one_mul]
  have hcross : (P * L)ᵀ * (P * M) = Lᵀ * M := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P M, hP, Matrix.one_mul]
  rw [show P * Ω₁ * Pᵀ = (P * L) * (P * L)ᵀ by rw [← hL, transpose_mul]; simp [Matrix.mul_assoc],
    show P * Ω₂ * Pᵀ = (P * M) * (P * M)ᵀ by rw [← hM, transpose_mul]; simp [Matrix.mul_assoc],
    buresWasserstein_eq_frobenius_sub_nuclearNorm, hnorm L, hnorm M, hcross,
    ← buresWasserstein_eq_frobenius_sub_nuclearNorm, hL, hM]

/-- For nonnegative diagonal entries `a, b : ι → ℝ`, the Bures–Wasserstein divergence between
`diagonal (fun i ↦ a i ^ 2)` and `diagonal (fun i ↦ b i ^ 2)` equals `∑ i, (a i - b i) ^ 2`. -/
theorem buresWasserstein_diagonal_sq {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    buresWasserstein (diagonal fun i ↦ a i ^ 2) (diagonal fun i ↦ b i ^ 2) =
      ∑ i, (a i - b i) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  let L : Matrix ι ι ℝ := diagonal a
  let M : Matrix ι ι ℝ := diagonal b
  have hL : L * Lᵀ = diagonal fun i ↦ a i ^ 2 := by
    simp only [L, diagonal_transpose, diagonal_mul_diagonal, sq]
  have hM : M * Mᵀ = diagonal fun i ↦ b i ^ 2 := by
    simp only [M, diagonal_transpose, diagonal_mul_diagonal, sq]
  have hLM : Lᵀ * M = diagonal fun i ↦ a i * b i := by
    simp only [L, M, diagonal_transpose, diagonal_mul_diagonal]
  rw [← hL, ← hM, buresWasserstein_eq_frobenius_sub_nuclearNorm, hLM, nuclearNorm_diagonal,
    frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self]
  simp only [L, M, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
  have hab : ∑ i, |a i * b i| = ∑ i, a i * b i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (mul_nonneg (ha i) (hb i))
  rw [hab, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end BasicBures

/-! ### 2. Block-PSD Variational Characterization and Joint Convexity -/

section VariationalConvexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Block-PSD lower bound**: if `fromBlocks A C Cᵀ B` is positive semidefinite, then
`buresWasserstein A B ≤ A.trace + B.trace - 2 * C.trace`. -/
theorem buresWasserstein_le_trace_sub_of_posSemidef_fromBlocks {A B C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hblk : (fromBlocks A C Cᵀ B).PosSemidef) :
    buresWasserstein A B ≤ A.trace + B.trace - 2 * C.trace := by
  rw [buresWasserstein_eq_gaussianWassersteinSq hA hB, TauCeti.gaussianWassersteinSq_def]
  have htr := (le_abs_self C.trace).trans
    (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hblk)
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]; linarith

/-- **Block-PSD attainment**: for PSD `A, B`, there exists `C` with `fromBlocks A C Cᵀ B`
positive semidefinite and `buresWasserstein A B = A.trace + B.trace - 2 * C.trace`. -/
theorem exists_posSemidef_fromBlocks_buresWasserstein_eq {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ C : Matrix ι ι ℝ, (fromBlocks A C Cᵀ B).PosSemidef ∧
      buresWasserstein A B = A.trace + B.trace - 2 * C.trace := by
  let L := CFC.sqrt A; let M := CFC.sqrt B
  have hL : L * Lᵀ = A := hA.sqrt_mul_transpose_sqrt
  have hM : M * Mᵀ = B := hB.sqrt_mul_transpose_sqrt
  obtain ⟨Q, hQ, hQmax⟩ := exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  let C : Matrix ι ι ℝ := L * Qᵀ * Mᵀ
  have hQ_op : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm Qᵀ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose, mul_eq_one_comm.mp hQ, sub_self]
    exact PosSemidef.zero
  have hmid : (fromBlocks (1 : Matrix ι ι ℝ) Qᵀ Q (1 : Matrix ι ι ℝ)).PosSemidef := by
    simpa only [transpose_transpose] using
      (posSemidef_fromBlocks_one_iff_opNorm_le_one Qᵀ).mpr hQ_op
  have hconj : fromBlocks L 0 0 M * fromBlocks (1 : Matrix ι ι ℝ) Qᵀ Q (1 : Matrix ι ι ℝ) *
      (fromBlocks L 0 0 M)ᴴ = fromBlocks A C Cᵀ B := by
    rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_zero,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hL, hM, C,
      transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hCtr : C.trace = (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace := by
    have hbr := trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm L M
    rw [hL, hM] at hbr
    calc C.trace = Cᵀ.trace := (trace_transpose C).symm
      _ = (Lᵀ * M * Q).trace := by
          simp only [C, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
          rw [trace_mul_comm _ Lᵀ, Matrix.mul_assoc]
      _ = nuclearNorm (Lᵀ * M) := (mem_traceMaximizerSet_iff.mp hQmax).2
      _ = (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace := hbr.symm
  refine ⟨C, hconj ▸ hmid.mul_mul_conjTranspose_same _, ?_⟩
  rw [buresWasserstein_eq_gaussianWassersteinSq hA hB, TauCeti.gaussianWassersteinSq_def, hCtr]
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]

/-- **Block-PSD infimum formula**: for positive semidefinite `A, B`, `buresWasserstein A B` is
the infimum of `A.trace + B.trace - 2 * C.trace` over `fromBlocks A C Cᵀ B` PSD. -/
theorem buresWasserstein_eq_sInf_fromBlocks {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresWasserstein A B = sInf {t : ℝ | ∃ C : Matrix ι ι ℝ,
      (fromBlocks A C Cᵀ B).PosSemidef ∧ t = A.trace + B.trace - 2 * C.trace} :=
  (IsLeast.csInf_eq ⟨exists_posSemidef_fromBlocks_buresWasserstein_eq hA hB,
    by rintro _ ⟨C, hblk, rfl⟩
       exact buresWasserstein_le_trace_sub_of_posSemidef_fromBlocks hA hB hblk⟩).symm

/-- **Joint convexity inequality** of `Matrix.buresWasserstein`. -/
theorem buresWasserstein_convex_comb_le {A₁ B₁ A₂ B₂ : Matrix ι ι ℝ}
    (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hB₂ : B₂.PosSemidef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    buresWasserstein ((1 - t) • A₁ + t • A₂) ((1 - t) • B₁ + t • B₂) ≤
      (1 - t) * buresWasserstein A₁ B₁ + t * buresWasserstein A₂ B₂ := by
  obtain ⟨C₁, hblk₁, htr₁⟩ := exists_posSemidef_fromBlocks_buresWasserstein_eq hA₁ hB₁
  obtain ⟨C₂, hblk₂, htr₂⟩ := exists_posSemidef_fromBlocks_buresWasserstein_eq hA₂ hB₂
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hcomb : (fromBlocks ((1 - t) • A₁ + t • A₂) ((1 - t) • C₁ + t • C₂)
      ((1 - t) • C₁ + t • C₂)ᵀ ((1 - t) • B₁ + t • B₂)).PosSemidef := by
    have heq : (1 - t) • fromBlocks A₁ C₁ C₁ᵀ B₁ + t • fromBlocks A₂ C₂ C₂ᵀ B₂ =
        fromBlocks ((1 - t) • A₁ + t • A₂) ((1 - t) • C₁ + t • C₂)
          ((1 - t) • C₁ + t • C₂)ᵀ ((1 - t) • B₁ + t • B₂) := by ext (i | i) (j | j) <;> simp
    exact heq ▸ (hblk₁.smul h1t).add (hblk₂.smul ht.1)
  have hle := buresWasserstein_le_trace_sub_of_posSemidef_fromBlocks
    ((hA₁.smul h1t).add (hA₂.smul ht.1)) ((hB₁.smul h1t).add (hB₂.smul ht.1)) hcomb
  simp only [trace_add, trace_smul, smul_eq_mul] at hle; rw [htr₁, htr₂]; linarith

/-- **Joint convexity** of `(A, B) ↦ buresWasserstein A B` on `{A | A.PosSemidef} ×ˢ
{B | B.PosSemidef}`. -/
theorem convexOn_buresWasserstein :
    ConvexOn ℝ ({A : Matrix ι ι ℝ | A.PosSemidef} ×ˢ {B : Matrix ι ι ℝ | B.PosSemidef})
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ buresWasserstein p.1 p.2) := by
  have hcone : Convex ℝ {A : Matrix ι ι ℝ | A.PosSemidef} :=
    fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb)
  refine ⟨hcone.prod hcone, fun ⟨A₁, B₁⟩ ⟨hA₁, hB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hB₂⟩ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  exact buresWasserstein_convex_comb_le hA₁ hB₁ hA₂ hB₂ ⟨hb, by linarith⟩

/-- Convexity of `Ω ↦ buresWasserstein Ω Ω₀` on the positive semidefinite cone. -/
theorem convexOn_buresWasserstein_left {Ω₀ : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) :
    ConvexOn ℝ {Ω : Matrix ι ι ℝ | Ω.PosSemidef} (fun Ω ↦ buresWasserstein Ω Ω₀) :=
  ⟨fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb), fun A hA B hB a b ha hb hab ↦ by
    simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, ← add_smul, hab,
      one_smul] using convexOn_buresWasserstein.2 (show (A, Ω₀) ∈ _ from ⟨hA, hΩ₀⟩)
        (show (B, Ω₀) ∈ _ from ⟨hB, hΩ₀⟩) ha hb hab⟩

/-- Convexity of `Ω ↦ buresWasserstein Ω₀ Ω` on the positive semidefinite cone. -/
theorem convexOn_buresWasserstein_right {Ω₀ : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) :
    ConvexOn ℝ {Ω : Matrix ι ι ℝ | Ω.PosSemidef} (fun Ω ↦ buresWasserstein Ω₀ Ω) :=
  ⟨fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb), fun A hA B hB a b ha hb hab ↦ by
    simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, ← add_smul, hab,
      one_smul] using convexOn_buresWasserstein.2 (show (Ω₀, A) ∈ _ from ⟨hΩ₀, hA⟩)
        (show (Ω₀, B) ∈ _ from ⟨hΩ₀, hB⟩) ha hb hab⟩

end VariationalConvexity

/-! ### 3. Bures–Wasserstein Balls, Continuity, Boundedness, and Compactness -/

section BallsAndTopology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bures–Wasserstein ball `{Ω | Ω.PosSemidef ∧ buresWasserstein Ω Ω₀ ≤ ρ}`. -/
def buresWassersteinBall (Ω₀ : Matrix ι ι ℝ) (ρ : ℝ) : Set (Matrix ι ι ℝ) :=
  {Ω | Ω.PosSemidef ∧ buresWasserstein Ω Ω₀ ≤ ρ}

/-- Definitional expansion of `Matrix.buresWassersteinBall`. -/
theorem buresWassersteinBall_def (Ω₀ : Matrix ι ι ℝ) (ρ : ℝ) :
    buresWassersteinBall Ω₀ ρ = {Ω | Ω.PosSemidef ∧ buresWasserstein Ω Ω₀ ≤ ρ} := by rfl

/-- Membership characterization for `Matrix.buresWassersteinBall`. -/
@[simp, grind =] theorem mem_buresWassersteinBall_iff {Ω Ω₀ : Matrix ι ι ℝ} {ρ : ℝ} :
    Ω ∈ buresWassersteinBall Ω₀ ρ ↔ Ω.PosSemidef ∧ buresWasserstein Ω Ω₀ ≤ ρ := by exact Iff.rfl

/-- For positive semidefinite `Ω₀`, `buresWassersteinBall Ω₀ ρ` is nonempty iff `0 ≤ ρ`. -/
theorem buresWassersteinBall_nonempty_iff {Ω₀ : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) {ρ : ℝ} :
    (buresWassersteinBall Ω₀ ρ).Nonempty ↔ 0 ≤ ρ :=
  ⟨fun ⟨Ω, hΩ⟩ ↦ (buresWasserstein_nonneg hΩ.1 hΩ₀).trans hΩ.2,
    fun hρ ↦ ⟨Ω₀, hΩ₀, by simpa only [buresWasserstein_self hΩ₀] using hρ⟩⟩

/-- The zero-radius Bures–Wasserstein ball around a positive semidefinite `Ω₀` is `{Ω₀}`. -/
@[simp] theorem buresWassersteinBall_zero {Ω₀ : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) :
    buresWassersteinBall Ω₀ 0 = {Ω₀} := by
  ext Ω; rw [mem_buresWassersteinBall_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hΩ, hle⟩ ↦ (buresWasserstein_eq_zero_iff hΩ hΩ₀).mp
    (le_antisymm hle (buresWasserstein_nonneg hΩ hΩ₀)), ?_⟩
  rintro rfl; exact ⟨hΩ₀, (buresWasserstein_self hΩ₀).le⟩

/-- **Convexity of Bures–Wasserstein balls**: for PSD `Ω₀`, `buresWassersteinBall Ω₀ ρ` is convex.
-/
theorem convex_buresWassersteinBall {Ω₀ : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) (ρ : ℝ) :
    Convex ℝ (buresWassersteinBall Ω₀ ρ) := (convexOn_buresWasserstein_left hΩ₀).convex_le ρ

/-- Joint continuity of `buresWasserstein` on `{A | A.PosSemidef} ×ˢ {B | B.PosSemidef}`. -/
theorem continuousOn_buresWasserstein :
    ContinuousOn (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ buresWasserstein p.1 p.2)
      ({A : Matrix ι ι ℝ | A.PosSemidef} ×ˢ {B : Matrix ι ι ℝ | B.PosSemidef}) := by
  have hsqrt : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {S | 0 ≤ S} := by
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℝ); exact CFC.continuousOn_sqrt
  have htrace : Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply_apply i i
  have hsqrt2 : ContinuousOn (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ CFC.sqrt p.2)
      ({A | A.PosSemidef} ×ˢ {B | B.PosSemidef}) :=
    hsqrt.comp continuous_snd.continuousOn fun p hp ↦ hp.2.nonneg
  have hmid : ContinuousOn
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ (CFC.sqrt (CFC.sqrt p.2 * p.1 * CFC.sqrt p.2)).trace)
      ({A | A.PosSemidef} ×ˢ {B | B.PosSemidef}) :=
    htrace.comp_continuousOn <| hsqrt.comp
      ((hsqrt2.mul continuous_fst.continuousOn).mul hsqrt2)
      fun p hp ↦ by
        have htr : (CFC.sqrt p.2)ᵀ = CFC.sqrt p.2 := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg p.2)).isHermitian.eq
        have hconj := hp.1.mul_mul_conjTranspose_same (CFC.sqrt p.2)
        rw [conjTranspose_eq_transpose_of_trivial, htr] at hconj; exact hconj.nonneg
  rw [show (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ buresWasserstein p.1 p.2) =
      fun p ↦ p.1.trace + p.2.trace -
        2 * (CFC.sqrt (CFC.sqrt p.2 * p.1 * CFC.sqrt p.2)).trace from
      funext fun p ↦ buresWasserstein_eq_trace_sub p.1 p.2]
  exact ((htrace.comp continuous_fst).add (htrace.comp continuous_snd)).continuousOn.sub
    (continuousOn_const.mul hmid)

/-- Continuity of `Ω ↦ buresWasserstein Ω Ω₀` on the positive semidefinite cone. -/
theorem continuousOn_buresWasserstein_left {Ω₀ : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) :
    ContinuousOn (fun Ω ↦ buresWasserstein Ω Ω₀) {Ω : Matrix ι ι ℝ | Ω.PosSemidef} :=
  continuousOn_buresWasserstein.comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ hΩ ↦ ⟨hΩ, hΩ₀⟩

/-- **Trace lower bound**: `(√(Ω₁.trace) - √(Ω₂.trace)) ^ 2 ≤ buresWasserstein Ω₁ Ω₂` for
positive semidefinite `Ω₁, Ω₂`. -/
theorem sq_sub_sqrt_trace_le_buresWasserstein {Ω₁ Ω₂ : Matrix ι ι ℝ}
    (hΩ₁ : Ω₁.PosSemidef) (hΩ₂ : Ω₂.PosSemidef) :
    (Real.sqrt Ω₁.trace - Real.sqrt Ω₂.trace) ^ 2 ≤ buresWasserstein Ω₁ Ω₂ := by
  open scoped Matrix.Norms.Frobenius in
  let L := CFC.sqrt Ω₁; let M := CFC.sqrt Ω₂
  have hsqrt_tr (A : Matrix ι ι ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hL : L * Lᵀ = Ω₁ := hΩ₁.sqrt_mul_transpose_sqrt
  have hM : M * Mᵀ = Ω₂ := hΩ₂.sqrt_mul_transpose_sqrt
  have hnormL : ‖L‖ ^ 2 = Ω₁.trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hsqrt_tr Ω₁,
      CFC.sqrt_mul_sqrt_self Ω₁ hΩ₁.nonneg]
  have hnormM : ‖M‖ ^ 2 = Ω₂.trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hsqrt_tr Ω₂,
      CFC.sqrt_mul_sqrt_self Ω₂ hΩ₂.nonneg]
  obtain ⟨Q, hQ, hQmax⟩ := exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  have hnormMQ : ‖M * Q‖ = ‖M‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul, trace_mul_comm (Qᵀ * Mᵀ),
      ← Matrix.mul_assoc, Matrix.mul_assoc M Q Qᵀ, mul_eq_one_comm.mp hQ, Matrix.mul_one,
      trace_mul_comm M Mᵀ]
  have hnuc_le : nuclearNorm (Lᵀ * M) ≤ Real.sqrt Ω₁.trace * Real.sqrt Ω₂.trace := by
    rw [← (mem_traceMaximizerSet_iff.mp hQmax).2, Matrix.mul_assoc]
    calc (Lᵀ * (M * Q)).trace ≤ |(Lᵀ * (M * Q)).trace| := le_abs_self _
      _ ≤ ‖L‖ * ‖M * Q‖ := abs_trace_transpose_mul_le_frobenius L (M * Q)
      _ = Real.sqrt Ω₁.trace * Real.sqrt Ω₂.trace := by
          rw [hnormMQ, ← hnormL, ← hnormM, Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_sq (norm_nonneg _)]
  rw [← hL, ← hM, buresWasserstein_eq_frobenius_sub_nuclearNorm L M, hL, hM, hnormL, hnormM,
    sub_sq, Real.sq_sqrt hΩ₁.trace_nonneg, Real.sq_sqrt hΩ₂.trace_nonneg]; linarith

/-- **Trace bound on Bures–Wasserstein balls**: every `Ω ∈ buresWassersteinBall Ω₀ ρ` (with
`Ω₀.PosSemidef` and `0 ≤ ρ`) satisfies `Ω.trace ≤ (√(Ω₀.trace) + √ρ) ^ 2`. -/
theorem trace_le_of_mem_buresWassersteinBall {Ω Ω₀ : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hΩ : Ω ∈ buresWassersteinBall Ω₀ ρ) :
    Ω.trace ≤ (Real.sqrt Ω₀.trace + Real.sqrt ρ) ^ 2 := by
  have hsq : (Real.sqrt Ω.trace - Real.sqrt Ω₀.trace) ^ 2 ≤ Real.sqrt ρ ^ 2 := by
    rw [Real.sq_sqrt hρ]; exact (sq_sub_sqrt_trace_le_buresWasserstein hΩ.1 hΩ₀).trans hΩ.2
  have hdiff : Real.sqrt Ω.trace - Real.sqrt Ω₀.trace ≤ Real.sqrt ρ :=
    le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg ρ)).mp
      (by simpa only [sq_abs] using hsq))
  calc Ω.trace = (Real.sqrt Ω.trace) ^ 2 := (Real.sq_sqrt hΩ.1.trace_nonneg).symm
    _ ≤ (Real.sqrt Ω₀.trace + Real.sqrt ρ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2

omit [DecidableEq ι] in
/-- Every entry of a real positive semidefinite matrix is bounded in absolute value by its trace.
-/
theorem abs_entry_le_trace_of_posSemidef {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosSemidef) (i j : ι) :
    |Ω i j| ≤ Ω.trace := by
  classical
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg hΩ.diag_nonneg]
    exact Finset.single_le_sum (f := fun k ↦ Ω k k) (fun k _ ↦ hΩ.diag_nonneg) (Finset.mem_univ i)
  · have hsum_diag : Ω i i + Ω j j ≤ Ω.trace := by
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i, j} : Finset ι))
        (t := Finset.univ) (f := fun k ↦ Ω k k) (Finset.subset_univ _)
        (fun k _ _ ↦ hΩ.diag_nonneg)
      rwa [Finset.sum_pair hij] at hpair
    have hquad (s : ℝ) (hs : s ^ 2 = 1) : 0 ≤ Ω i i + 2 * s * Ω i j + Ω j j := by
      let v : ι → ℝ := fun k ↦ (if k = i then 1 else 0) + (if k = j then s else 0)
      have h0 := hΩ.dotProduct_mulVec_nonneg v
      have hji : Ω j i = Ω i j := by simpa only [star_trivial] using (hΩ.isHermitian.apply j i).symm
      have hexp : star v ⬝ᵥ Ω *ᵥ v = Ω i i + 2 * s * Ω i j + s ^ 2 * Ω j j := by
        simp only [v, dotProduct, mulVec, star_trivial, add_mul, mul_add, mul_ite, ite_mul,
          zero_mul, mul_zero, one_mul, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hji]; ring
      rw [hexp, hs, one_mul] at h0; exact h0
    have hpos := hquad 1 (by norm_num); have hneg := hquad (-1) (by norm_num)
    rcases le_total 0 (Ω i j) with h0 | h0 <;>
      [rw [abs_of_nonneg h0]; rw [abs_of_nonpos h0]] <;> linarith

/-- **Closedness of Bures–Wasserstein balls**: for PSD `Ω₀`, `buresWassersteinBall Ω₀ ρ`
is closed. -/
theorem isClosed_buresWassersteinBall {Ω₀ : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) (ρ : ℝ) :
    IsClosed (buresWassersteinBall Ω₀ ρ) :=
  (continuousOn_buresWasserstein_left hΩ₀).preimage_isClosed_of_isClosed
    isClosed_setOfPred_posSemidef isClosed_Iic

/-- **Compactness of Bures–Wasserstein balls**: for PSD `Ω₀` and any `ρ : ℝ`,
`buresWassersteinBall Ω₀ ρ` is compact. -/
theorem isCompact_buresWassersteinBall {Ω₀ : Matrix ι ι ℝ} (hΩ₀ : Ω₀.PosSemidef) (ρ : ℝ) :
    IsCompact (buresWassersteinBall Ω₀ ρ) := by
  by_cases hρ : 0 ≤ ρ
  · set R : ℝ := (Real.sqrt Ω₀.trace + Real.sqrt ρ) ^ 2
    refine (isCompact_univ_pi fun _ : ι ↦ isCompact_univ_pi fun _ : ι ↦
      isCompact_Icc (a := -R) (b := R)).of_isClosed_subset (isClosed_buresWassersteinBall hΩ₀ ρ)
        fun Ω hΩ i _ j _ ↦ abs_le.mp ((abs_entry_le_trace_of_posSemidef hΩ.1 i j).trans
          (trace_le_of_mem_buresWassersteinBall hΩ₀ hρ hΩ))
  · rw [Set.not_nonempty_iff_eq_empty.mp fun h ↦ hρ ((buresWassersteinBall_nonempty_iff hΩ₀).mp h)]
    exact isCompact_empty

end BallsAndTopology

/-! ### 4. Singular Non-Vacuity Witness on `Fin 2` -/

section FinTwoWitness

/-- **Singular indiscernibility witness on `Fin 2`**: `diag(4, 0)` vs `diag(1, 0)` has `BW = 1`,
while `diag(1, 0)` vs `diag(0, 1)` has `BW = 2`. -/
theorem buresWasserstein_singular_witness_fin_two :
    let Ω₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 0]
    let Ω₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let Ω₃ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    Ω₁.PosSemidef ∧ ¬ Ω₁.PosDef ∧
      buresWasserstein Ω₁ Ω₂ = 1 ∧ buresWasserstein Ω₂ Ω₃ = 2 ∧
      buresWasserstein Ω₁ Ω₁ = 0 := by
  intro Ω₁ Ω₂ Ω₃
  have h1 : Ω₁.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have h2 : Ω₂.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have h3 : Ω₃.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have h12 : buresWasserstein Ω₁ Ω₂ = 1 := by
    have hsq := buresWasserstein_diagonal_sq (a := (![2, 0] : Fin 2 → ℝ))
      (b := (![1, 0] : Fin 2 → ℝ)) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
    rw [show (diagonal fun i ↦ (![2, 0] : Fin 2 → ℝ) i ^ 2) = Ω₁ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Ω₁]; norm_num,
      show (diagonal fun i ↦ (![1, 0] : Fin 2 → ℝ) i ^ 2) = Ω₂ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Ω₂]] at hsq
    rw [Fin.sum_univ_two] at hsq; norm_num at hsq; exact hsq
  have h23 : buresWasserstein Ω₂ Ω₃ = 2 := by
    rw [buresWasserstein_eq_gaussianWassersteinSq h2 h3]
    exact MeasureTheory.wassersteinEDist_two_rankOne_orthogonal_fin_two.2.2.1
  exact ⟨h1, fun h ↦ by have h0 := h.diag_pos (i := 1); simp [Ω₁] at h0, h12, h23,
    buresWasserstein_self h1⟩

end FinTwoWitness

end Matrix

end

end
