/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.VectorBeurling.ModSplit
public import PaperLib.Analysis.Complex.HardySpace.VectorBeurling.MatrixToeplitz

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

/-!
# Range Inclusion, Agler–McCarthy Factorization, and Shift Congruence Matrices

Develops Douglas-factorization commutant lifting and Agler–McCarthy range-inclusion criteria
for analytic and inner matrix Toeplitz operators on
`PiLp 2 (fun _ : Fin m ↦ HardySpace)`, together with their dual model-space invariant
subspace characterizations and the explicit inner shift congruence matrices $\Sigma_{m,\gamma}^k$
intertwining $M_m S^{k m + \gamma} = T_{\Sigma_{m,\gamma}^k} M_m$.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.HardySpace.exists_analyticMatrix_mul_eq_of_range_le`,
  `PaperLib.HardySpace.conjTranspose_mul_eq_of_mul_eq`,
  `PaperLib.HardySpace.range_matrixToeplitzOp_le_iff_analyticMatrix_conjTranspose_mul`: Douglas
  commutant lifting for $\mathrm{ran}(T_A) \subseteq \mathrm{ran}(T_B)$ with $A$ analytic and
  $B$ inner.
- `PaperLib.HardySpace.range_matrixToeplitzOp_le_inner_iff`,
  `PaperLib.HardySpace.range_matrixToeplitzOp_le_of_eq_rank_iff`,
  `PaperLib.HardySpace.range_matrixToeplitzOp_le_inner_of_eq_rank_iff`,
  `PaperLib.HardySpace.range_matrixToeplitzOp_le_inner_of_zero_iff`,
  `PaperLib.HardySpace.range_matrixToeplitzOp_eq_inner_iff_exists_unitary`: Agler–McCarthy inner
  range inclusion $\mathrm{ran}(T_A) \subseteq \mathrm{ran}(T_B) \iff B^* A$ inner,
  simplifications for $r = m$ and $s = 0$, and range equality via constant unitary matrices.
- `PaperLib.HardySpace.matrixModelSpace_le_iff_range_le`,
  `PaperLib.HardySpace.matrixModelSpace_eq_iff_exists_unitary`,
  `PaperLib.HardySpace.adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_iff`,
  `PaperLib.HardySpace.adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_inner_iff`,
  `PaperLib.HardySpace.adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_of_eq_rank_iff`: dual
  model-space inclusion and $T_C^*$-invariance criteria on $K_\Theta$.
- `PaperLib.HardySpace.shiftCongruenceMatrix`, `PaperLib.HardySpace.shiftCongruenceMatrix_def`,
  `PaperLib.HardySpace.shiftCongruenceMatrix_apply`,
  `PaperLib.HardySpace.isAnalyticMatrix_shiftCongruenceMatrix`,
  `PaperLib.HardySpace.isInnerMatrixMultiplier_shiftCongruenceMatrix`,
  `PaperLib.HardySpace.modSplitEquiv_hardyShift_pow_mul_add`,
  `PaperLib.HardySpace.modSplitEquiv_hardyBackwardShift_pow_mul_add`: inner shift congruence
  matrices $\Sigma_{m,\gamma}^k$ and modular shift/backward-shift intertwining.

## References

- J. Agler and J. McCarthy, *Pick Interpolation and Hilbert Function Spaces*, Graduate Studies in
  Mathematics **44**, American Mathematical Society (2002), `doi:10.1090/gsm/044`.
- R. G. Douglas, *On majorization, factorization, and range inclusion of operators on Hilbert
  space*, Proc. Amer. Math. Soc. **17** (1966), 413–415, `doi:10.1090/s0002-9939-1966-0203464-1`.
- P. D. Lax, *Translation invariant spaces*, Acta Math. **101** (1959), 163–178,
  `doi:10.1007/bf02559553`.
- B. Sz.-Nagy, C. Foias, H. Bercovici, and L. Kérchy, *Harmonic Analysis of Operators on Hilbert
  Space*, 2nd ed., Springer (2010), `doi:10.1007/978-1-4419-6094-8`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace PaperLib.HardySpace

open _root_.HardySpace _root_.TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Section 1: Douglas Commutant Lifting and Agler–McCarthy Range Inclusion -/

section RangeInclusion

private lemma complex_matrix_eq_mul_conjTranspose_mul {m r s : ℕ}
    {A₀ : Matrix (Fin m) (Fin s) ℂ} {B₀ : Matrix (Fin m) (Fin r) ℂ}
    (hA₀ : A₀ᴴ * A₀ = 1) (hB₀ : B₀ᴴ * B₀ = 1)
    (hBA₀ : (B₀ᴴ * A₀)ᴴ * (B₀ᴴ * A₀) = 1) :
    A₀ = B₀ * (B₀ᴴ * A₀) := by
  let C : Matrix (Fin m) (Fin s) ℂ := A₀ - B₀ * (B₀ᴴ * A₀)
  have hBC : B₀ᴴ * C = 0 := by
    dsimp only [C]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hB₀, Matrix.one_mul, sub_self]
  have hCC : Cᴴ * C = 0 := by
    have hC_adj : Cᴴ = A₀ᴴ - (B₀ᴴ * A₀)ᴴ * B₀ᴴ := by
      dsimp only [C]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    rw [hC_adj, Matrix.sub_mul, Matrix.mul_assoc (B₀ᴴ * A₀)ᴴ B₀ᴴ C, hBC, Matrix.mul_zero,
      sub_zero]
    dsimp only [C]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc A₀ᴴ B₀ (B₀ᴴ * A₀),
      ← Matrix.conjTranspose_conjTranspose B₀, ← Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA₀, hBA₀, sub_self]
  have hC_zero : C = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    have hdiag : (Cᴴ * C) j j = 0 := by rw [hCC, Matrix.zero_apply]
    rw [Matrix.mul_apply] at hdiag
    have hre : ∑ k : Fin m, ‖C k j‖ ^ 2 = 0 := by
      have h0 := congrArg Complex.re hdiag
      rw [Complex.zero_re, Complex.re_sum] at h0
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h0
      rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hk : ‖C i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ‖C k j‖)).mp hre i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
  exact sub_eq_zero.mp hC_zero

/-- **Douglas Commutant Lifting for Matrix Toeplitz Operators.** For an analytic matrix symbol
$A \in H^\infty_{m\times s}(\mathbb{T})$ and an inner matrix multiplier
$B \in H^\infty_{m\times r}(\mathbb{T})$, $\mathrm{ran}(T_A) \subseteq \mathrm{ran}(T_B)$ if and
only if there exists an analytic matrix multiplier $\Phi \in H^\infty_{r\times s}(\mathbb{T})$
such that $A = B \Phi$. -/
theorem exists_analyticMatrix_mul_eq_of_range_le {m r s : ℕ}
    {A : Matrix (Fin m) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (hB : IsInnerMatrixMultiplier B) :
    LinearMap.range (matrixToeplitzOp A).toLinearMap ≤
        LinearMap.range (matrixToeplitzOp B).toLinearMap ↔
      ∃ Φ : Matrix (Fin r) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
        IsAnalyticMatrix Φ ∧ A = B * Φ := by
  constructor
  · intro h_range
    have h_range' : (matrixToeplitzOp A).range ≤ (matrixToeplitzOp B).range := h_range
    obtain ⟨D, hBD⟩ :=
      (ContinuousLinearMap.range_le_iff_exists_comp_eq (matrixToeplitzOp A)
        (matrixToeplitzOp B)).mp h_range'
    have hintertwine : piLpShift r ∘L D = D ∘L piLpShift s := by
      have h_comp : matrixToeplitzOp B ∘L (piLpShift r ∘L D) =
          matrixToeplitzOp B ∘L (D ∘L piLpShift s) := by
        calc matrixToeplitzOp B ∘L (piLpShift r ∘L D)
            = (matrixToeplitzOp B ∘L piLpShift r) ∘L D :=
              (ContinuousLinearMap.comp_assoc _ _ _).symm
          _ = (piLpShift m ∘L matrixToeplitzOp B) ∘L D := by
              rw [piLpShift_comp_matrixToeplitzOp hB.isAnalyticMatrix]
          _ = piLpShift m ∘L (matrixToeplitzOp B ∘L D) := ContinuousLinearMap.comp_assoc _ _ _
          _ = piLpShift m ∘L matrixToeplitzOp A := by rw [hBD]
          _ = matrixToeplitzOp A ∘L piLpShift s := piLpShift_comp_matrixToeplitzOp hA
          _ = (matrixToeplitzOp B ∘L D) ∘L piLpShift s := by rw [hBD]
          _ = matrixToeplitzOp B ∘L (D ∘L piLpShift s) := ContinuousLinearMap.comp_assoc _ _ _
      ext x : 1
      exact hB.isometry.injective (DFunLike.congr_fun h_comp x)
    obtain ⟨Φ, ⟨hΦ, hTΦ⟩, -⟩ :=
      (existsUnique_matrixToeplitzOp_eq_iff_intertwine D).mpr hintertwine
    refine ⟨Φ, hΦ, ?_⟩
    apply matrixToeplitzOp_injective
    rw [matrixToeplitzOp_mul B hΦ, hTΦ, hBD]
  · rintro ⟨Φ, hΦ, rfl⟩
    rintro _ ⟨x, rfl⟩
    change matrixToeplitzOp (B * Φ) x ∈ LinearMap.range (matrixToeplitzOp B).toLinearMap
    rw [matrixToeplitzOp_mul B hΦ, ContinuousLinearMap.comp_apply]
    exact ⟨matrixToeplitzOp Φ x, rfl⟩

/-- If $B \in H^\infty_{m\times r}(\mathbb{T})$ is inner and $A = B \Phi$, then necessarily
$\Phi = B^* A$. -/
theorem conjTranspose_mul_eq_of_mul_eq {m r s : ℕ}
    {A : Matrix (Fin m) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {Φ : Matrix (Fin r) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hB : IsInnerMatrixMultiplier B) (h : A = B * Φ) :
    Φ = Bᴴ * A := by
  rw [h, ← Matrix.mul_assoc, hB.conjTranspose_mul_self, Matrix.one_mul]

/-- For an analytic matrix $A \in H^\infty_{m\times s}(\mathbb{T})$ and an inner matrix
$B \in H^\infty_{m\times r}(\mathbb{T})$, $\mathrm{ran}(T_A) \subseteq \mathrm{ran}(T_B)$ if and
only if $B^* A$ is analytic and $A = B(B^* A)$. -/
theorem range_matrixToeplitzOp_le_iff_analyticMatrix_conjTranspose_mul {m r s : ℕ}
    {A : Matrix (Fin m) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (hB : IsInnerMatrixMultiplier B) :
    LinearMap.range (matrixToeplitzOp A).toLinearMap ≤
        LinearMap.range (matrixToeplitzOp B).toLinearMap ↔
      IsAnalyticMatrix (Bᴴ * A) ∧ A = B * (Bᴴ * A) := by
  rw [exists_analyticMatrix_mul_eq_of_range_le hA hB]
  constructor
  · rintro ⟨Φ, hΦ, hmul⟩
    have hΦ_eq : Φ = Bᴴ * A := conjTranspose_mul_eq_of_mul_eq hB hmul
    rw [hΦ_eq] at hΦ hmul
    exact ⟨hΦ, hmul⟩
  · rintro ⟨hBA, hmul⟩
    exact ⟨Bᴴ * A, hBA, hmul⟩

/-- **Agler–McCarthy Range Inclusion Theorem.** When both $A \in H^\infty_{m\times s}(\mathbb{T})$
and $B \in H^\infty_{m\times r}(\mathbb{T})$ are inner matrix multipliers,
$\mathrm{ran}(T_A) \subseteq \mathrm{ran}(T_B)$ if and only if $B^* A$ is an inner matrix
multiplier. -/
theorem range_matrixToeplitzOp_le_inner_iff {m r s : ℕ}
    {A : Matrix (Fin m) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsInnerMatrixMultiplier A) (hB : IsInnerMatrixMultiplier B) :
    LinearMap.range (matrixToeplitzOp A).toLinearMap ≤
        LinearMap.range (matrixToeplitzOp B).toLinearMap ↔
      IsInnerMatrixMultiplier (Bᴴ * A) := by
  rw [range_matrixToeplitzOp_le_iff_analyticMatrix_conjTranspose_mul hA.isAnalyticMatrix hB]
  constructor
  · rintro ⟨hBA_an, hmul⟩
    refine ⟨hBA_an, ?_⟩
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← hmul, hA.conjTranspose_mul_self]
  · intro hBA
    refine ⟨hBA.isAnalyticMatrix, ?_⟩
    have hae_eq : ∀ᵐ t ∂μT,
        boundaryMatrix A t = boundaryMatrix (B * (Bᴴ * A)) t := by
      filter_upwards [hA.ae_conjTranspose_mul_self, hB.ae_conjTranspose_mul_self,
        hBA.ae_conjTranspose_mul_self, ae_boundaryMatrix_mul Bᴴ A,
        ae_boundaryMatrix_conjTranspose B, ae_boundaryMatrix_mul B (Bᴴ * A)]
        with t htA htB htBA hmulBA hctB hmulB
      have hBA₀ : ((boundaryMatrix B t)ᴴ * boundaryMatrix A t)ᴴ *
          ((boundaryMatrix B t)ᴴ * boundaryMatrix A t) = 1 := by
        rwa [← hctB, ← hmulBA]
      rw [hmulB, hmulBA, hctB]
      exact complex_matrix_eq_mul_conjTranspose_mul htA htB hBA₀
    refine Matrix.ext fun i j ↦ Lp.ext ?_
    filter_upwards [hae_eq] with t ht
    exact congrArg (fun M : Matrix (Fin m) (Fin s) ℂ ↦ M i j) ht

/-- When the right factor $B \in H^\infty_{m\times m}(\mathbb{T})$ is square inner and
$A \in H^\infty_{m\times s}(\mathbb{T})$ is analytic,
$\mathrm{ran}(T_A) \subseteq \mathrm{ran}(T_B)$ simplifies to analyticity of $B^* A$. -/
theorem range_matrixToeplitzOp_le_of_eq_rank_iff {m s : ℕ}
    {A : Matrix (Fin m) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (hB : IsInnerMatrixMultiplier B) :
    LinearMap.range (matrixToeplitzOp A).toLinearMap ≤
        LinearMap.range (matrixToeplitzOp B).toLinearMap ↔
      IsAnalyticMatrix (Bᴴ * A) := by
  rw [range_matrixToeplitzOp_le_iff_analyticMatrix_conjTranspose_mul hA hB]
  have hmul : A = B * (Bᴴ * A) := by
    rw [← Matrix.mul_assoc, hB.mul_conjTranspose_eq_one, Matrix.one_mul]
  exact and_iff_left hmul

/-- When both $A \in H^\infty_{m\times s}(\mathbb{T})$ and the square matrix
$B \in H^\infty_{m\times m}(\mathbb{T})$ are inner ($r = m$),
$\mathrm{ran}(T_A) \subseteq \mathrm{ran}(T_B)$ simplifies to analyticity of $B^* A$. -/
theorem range_matrixToeplitzOp_le_inner_of_eq_rank_iff {m s : ℕ}
    {A : Matrix (Fin m) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsInnerMatrixMultiplier A) (hB : IsInnerMatrixMultiplier B) :
    LinearMap.range (matrixToeplitzOp A).toLinearMap ≤
        LinearMap.range (matrixToeplitzOp B).toLinearMap ↔
      IsAnalyticMatrix (Bᴴ * A) := by
  rw [range_matrixToeplitzOp_le_inner_iff hA hB, isInnerMatrixMultiplier_iff]
  have hunit : (Bᴴ * A)ᴴ * (Bᴴ * A) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc B Bᴴ A, hB.mul_conjTranspose_eq_one, Matrix.one_mul,
      hA.conjTranspose_mul_self]
  exact and_iff_left hunit

/-- Every $m \times 0$ symbol matrix is trivially an inner matrix multiplier. -/
theorem isInnerMatrixMultiplier_of_zero_right {m : ℕ}
    (A : Matrix (Fin m) (Fin 0) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    IsInnerMatrixMultiplier A :=
  ⟨fun _ j ↦ Fin.elim0 j, Matrix.ext fun i _ ↦ Fin.elim0 i⟩

/-- When $s = 0$, both $\mathrm{ran}(T_A) \subseteq \mathrm{ran}(T_B)$ and analyticity of
$B^* A$ hold trivially. -/
theorem range_matrixToeplitzOp_le_inner_of_zero_iff {m r : ℕ}
    (A : Matrix (Fin m) (Fin 0) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    LinearMap.range (matrixToeplitzOp A).toLinearMap ≤
        LinearMap.range (matrixToeplitzOp B).toLinearMap ↔
      IsAnalyticMatrix (Bᴴ * A) := by
  have h_range : LinearMap.range (matrixToeplitzOp A).toLinearMap ≤
      LinearMap.range (matrixToeplitzOp B).toLinearMap := by
    rintro _ ⟨x, rfl⟩
    have hx : x = 0 := PiLp.ext fun j ↦ Fin.elim0 j
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  have h_an : IsAnalyticMatrix (Bᴴ * A) := fun _ j ↦ Fin.elim0 j
  exact iff_of_true h_range h_an

/-- **Range Equality for Inner Matrix Multipliers.** If both
$A \in H^\infty_{m\times s}(\mathbb{T})$ and $B \in H^\infty_{m\times r}(\mathbb{T})$ are inner,
then $\mathrm{ran}(T_A) = \mathrm{ran}(T_B)$ if and only if there exists a constant unitary matrix
$U \in \mathbb{C}^{r \times s}$ ($U^* U = I_s$, $U U^* = I_r$) such that $A = B U$. -/
theorem range_matrixToeplitzOp_eq_inner_iff_exists_unitary {m r s : ℕ}
    {A : Matrix (Fin m) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsInnerMatrixMultiplier A) (hB : IsInnerMatrixMultiplier B) :
    LinearMap.range (matrixToeplitzOp A).toLinearMap =
        LinearMap.range (matrixToeplitzOp B).toLinearMap ↔
      ∃ U : Matrix (Fin r) (Fin s) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = B * matrixConstLinf U := by
  constructor
  · intro heq
    obtain ⟨hAB_an, hAB_eq⟩ :=
      (range_matrixToeplitzOp_le_iff_analyticMatrix_conjTranspose_mul hA.isAnalyticMatrix hB).mp
        heq.le
    obtain ⟨hBA_an, hBA_eq⟩ :=
      (range_matrixToeplitzOp_le_iff_analyticMatrix_conjTranspose_mul hB.isAnalyticMatrix hA).mp
        heq.symm.le
    have hBA_adj : IsAnalyticMatrix (Bᴴ * A)ᴴ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hBA_an
    obtain ⟨U, hU⟩ := exists_const_of_isAnalyticMatrix_conjTranspose hAB_an hBA_adj
    refine ⟨U, ?_, ?_, ?_⟩
    · apply matrixConstLinf_injective
      rw [matrixConstLinf_mul, ← matrixConstLinf_conjTranspose, ← hU, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← hAB_eq,
        hA.conjTranspose_mul_self, matrixConstLinf_one]
    · apply matrixConstLinf_injective
      rw [matrixConstLinf_mul, ← matrixConstLinf_conjTranspose, ← hU, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← hBA_eq,
        hB.conjTranspose_mul_self, matrixConstLinf_one]
    · rw [← hU]
      exact hAB_eq
  · rintro ⟨U, _, hUU', hAB⟩
    refine le_antisymm ?_ ?_
    · exact (exists_analyticMatrix_mul_eq_of_range_le hA.isAnalyticMatrix hB).mpr
        ⟨matrixConstLinf U, isAnalyticMatrix_matrixConstLinf U, hAB⟩
    · have hBA : B = A * matrixConstLinf Uᴴ := by
        rw [hAB, Matrix.mul_assoc, ← matrixConstLinf_mul, hUU', matrixConstLinf_one,
          Matrix.mul_one]
      exact (exists_analyticMatrix_mul_eq_of_range_le hB.isAnalyticMatrix hA).mpr
        ⟨matrixConstLinf Uᴴ, isAnalyticMatrix_matrixConstLinf Uᴴ, hBA⟩

/-- Inclusion of matrix model spaces $K_B \subseteq K_A$ for inner matrix multipliers $A, B$ is
dual to range inclusion $\mathrm{ran}(T_A) \subseteq \mathrm{ran}(T_B)$. -/
theorem matrixModelSpace_le_iff_range_le {m r s : ℕ}
    {A : Matrix (Fin m) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsInnerMatrixMultiplier A) (hB : IsInnerMatrixMultiplier B) :
    matrixModelSpace B ≤ matrixModelSpace A ↔
      LinearMap.range (matrixToeplitzOp A).toLinearMap ≤
        LinearMap.range (matrixToeplitzOp B).toLinearMap := by
  have hA_closed : IsClosed ((LinearMap.range (matrixToeplitzOp A).toLinearMap) :
      Set (PiLp 2 (fun _ : Fin m ↦ HardySpace))) :=
    isClosed_range_matrixToeplitzOp_of_isInnerMatrixMultiplier hA
  have : CompleteSpace ↥(LinearMap.range (matrixToeplitzOp A).toLinearMap) :=
    hA_closed.completeSpace_coe
  have hB_closed : IsClosed ((LinearMap.range (matrixToeplitzOp B).toLinearMap) :
      Set (PiLp 2 (fun _ : Fin m ↦ HardySpace))) :=
    isClosed_range_matrixToeplitzOp_of_isInnerMatrixMultiplier hB
  have : CompleteSpace ↥(LinearMap.range (matrixToeplitzOp B).toLinearMap) :=
    hB_closed.completeSpace_coe
  constructor
  · intro hle
    rw [← (LinearMap.range (matrixToeplitzOp A).toLinearMap).orthogonal_orthogonal,
      ← (LinearMap.range (matrixToeplitzOp B).toLinearMap).orthogonal_orthogonal]
    exact Submodule.orthogonal_le hle
  · intro hle
    exact Submodule.orthogonal_le hle

/-- Equality of matrix model spaces $K_A = K_B$ for inner matrix multipliers $A, B$ holds if and
only if $A = B U$ for a constant unitary matrix $U$. -/
theorem matrixModelSpace_eq_iff_exists_unitary {m r s : ℕ}
    {A : Matrix (Fin m) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsInnerMatrixMultiplier A) (hB : IsInnerMatrixMultiplier B) :
    matrixModelSpace A = matrixModelSpace B ↔
      ∃ U : Matrix (Fin r) (Fin s) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = B * matrixConstLinf U := by
  rw [le_antisymm_iff, matrixModelSpace_le_iff_range_le hB hA,
    matrixModelSpace_le_iff_range_le hA hB, and_comm, ← le_antisymm_iff]
  exact range_matrixToeplitzOp_eq_inner_iff_exists_unitary hA hB

/-- Invariance of the matrix model space $K_\Theta$ under $T_C^*$ for an $m \times m$ symbol
matrix $C$ and an inner $m \times r$ matrix $\Theta$ is equivalent to the range inclusion
$\mathrm{ran}(T_{C \Theta}) \subseteq \mathrm{ran}(T_\Theta)$. -/
theorem adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_iff {m r : ℕ}
    (C : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsInnerMatrixMultiplier Θ) :
    (∀ f ∈ matrixModelSpace Θ,
        ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈ matrixModelSpace Θ) ↔
      LinearMap.range (matrixToeplitzOp (C * Θ)).toLinearMap ≤
        LinearMap.range (matrixToeplitzOp Θ).toLinearMap := by
  have hΘ_closed : IsClosed ((LinearMap.range (matrixToeplitzOp Θ).toLinearMap) :
      Set (PiLp 2 (fun _ : Fin m ↦ HardySpace))) :=
    isClosed_range_matrixToeplitzOp_of_isInnerMatrixMultiplier hΘ
  have : CompleteSpace ↥(LinearMap.range (matrixToeplitzOp Θ).toLinearMap) :=
    hΘ_closed.completeSpace_coe
  have hmul : matrixToeplitzOp (C * Θ) = matrixToeplitzOp C ∘L matrixToeplitzOp Θ :=
    matrixToeplitzOp_mul C hΘ.isAnalyticMatrix
  simp only [matrixModelSpace_def, Submodule.mem_orthogonal]
  constructor
  · rintro h_inv _ ⟨g, rfl⟩
    rw [ContinuousLinearMap.coe_coe,
      ← (LinearMap.range (matrixToeplitzOp Θ).toLinearMap).orthogonal_orthogonal,
      Submodule.mem_orthogonal]
    intro f hf
    have h_adj : ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈
        (LinearMap.range (matrixToeplitzOp Θ).toLinearMap)ᗮ :=
      h_inv f ((Submodule.mem_orthogonal _ _).mpr hf)
    have h_inner := (Submodule.mem_orthogonal _ _).mp h_adj (matrixToeplitzOp Θ g) ⟨g, rfl⟩
    rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      ← hmul] at h_inner
    exact inner_eq_zero_symm.mp h_inner
  · rintro h_le f hf _ ⟨g, rfl⟩
    have h_mem : matrixToeplitzOp (C * Θ) g ∈
        LinearMap.range (matrixToeplitzOp Θ).toLinearMap := h_le ⟨g, rfl⟩
    have h_inner := hf _ h_mem
    rwa [hmul, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right] at h_inner

/-- When $C \in H^\infty_{m\times m}(\mathbb{T})$ and $\Theta \in H^\infty_{m\times r}(\mathbb{T})$
are both inner matrix multipliers, $K_\Theta$ is $T_C^*$-invariant if and only if
$\Theta^* C \Theta$ is an inner matrix multiplier. -/
theorem adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_inner_iff {m r : ℕ}
    {C : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hC : IsInnerMatrixMultiplier C) (hΘ : IsInnerMatrixMultiplier Θ) :
    (∀ f ∈ matrixModelSpace Θ,
        ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈ matrixModelSpace Θ) ↔
      IsInnerMatrixMultiplier (Θᴴ * C * Θ) := by
  rw [adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_iff C hΘ,
    range_matrixToeplitzOp_le_inner_iff (hC.mul hΘ) hΘ, Matrix.mul_assoc]

/-- When $C \in H^\infty_{m\times m}(\mathbb{T})$ is analytic and
$\Theta \in H^\infty_{m\times m}(\mathbb{T})$ is square inner ($r = m$), $K_\Theta$ is
$T_C^*$-invariant if and only if $\Theta^* C \Theta$ is analytic. -/
theorem adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_of_eq_rank_iff {m : ℕ}
    {C : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {Θ : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hC : IsAnalyticMatrix C) (hΘ : IsInnerMatrixMultiplier Θ) :
    (∀ f ∈ matrixModelSpace Θ,
        ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈ matrixModelSpace Θ) ↔
      IsAnalyticMatrix (Θᴴ * C * Θ) := by
  rw [adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_iff C hΘ,
    range_matrixToeplitzOp_le_of_eq_rank_iff (hC.mul hΘ.isAnalyticMatrix) hΘ, Matrix.mul_assoc]

end RangeInclusion

/-! ### Section 2: Shift Congruence Matrices and Modular Shift Intertwining -/

section ShiftCongruence

private lemma fourierLp_zero : fourierLp (T := 1) ∞ 0 = (1 : LinfT) := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ := μT)] with t h0 h1
  rw [h0, h1, Pi.one_apply, fourier_zero]

private lemma fourierLp_mul_fourierLp (a b : ℤ) :
    fourierLp (T := 1) ∞ a * fourierLp (T := 1) ∞ b = fourierLp (T := 1) ∞ (a + b) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ a) (fourierLp (T := 1) ∞ b),
    coeFn_fourierLp (T := 1) ∞ a, coeFn_fourierLp (T := 1) ∞ b,
    coeFn_fourierLp (T := 1) ∞ (a + b)] with t hm ha hb hab
  rw [hm, Pi.mul_apply, ha, hb, hab, fourier_add]

private lemma star_fourierLp_mul_self (a : ℤ) :
    star (fourierLp (T := 1) ∞ a) * fourierLp (T := 1) ∞ a = 1 := by
  rw [star_fourierLp, fourierLp_mul_fourierLp, neg_add_cancel, fourierLp_zero]

private def shiftPerm (m γ : ℕ) (hγ : γ < m) : Fin m ≃ Fin m where
  toFun j := ⟨if (j : ℕ) + γ < m then (j : ℕ) + γ else (j : ℕ) + γ - m, by
    split_ifs <;> omega⟩
  invFun i := ⟨if (i : ℕ) < γ then (i : ℕ) + m - γ else (i : ℕ) - γ, by
    split_ifs <;> omega⟩
  left_inv j := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv i := by
    ext
    dsimp only
    split_ifs <;> omega

private lemma shiftPerm_symm_val (m γ : ℕ) (hγ : γ < m) (i : Fin m) :
    ((shiftPerm m γ hγ).symm i : ℕ) =
      if (i : ℕ) < γ then (i : ℕ) + m - γ else (i : ℕ) - γ :=
  rfl

/-- The $m \times m$ shift congruence matrix
$\Sigma_{m,\gamma}^k \in H^\infty_{m\times m}(\mathbb{T})$
intertwining $M_m S^{k m + \gamma} = T_{\Sigma_{m,\gamma}^k} M_m$ for $0 \le \gamma < m$. -/
@[expose] def shiftCongruenceMatrix (m γ k : ℕ) :
    Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  Matrix.of fun (i j : Fin m) ↦
    if (i : ℕ) < γ then
      if (j : ℕ) = (i : ℕ) + m - γ then fourierLp (T := 1) ∞ ((k + 1 : ℕ) : ℤ) else 0
    else
      if (j : ℕ) = (i : ℕ) - γ then fourierLp (T := 1) ∞ (k : ℤ) else 0

/-- Definitional unfolding of `PaperLib.HardySpace.shiftCongruenceMatrix`. -/
theorem shiftCongruenceMatrix_def (m γ k : ℕ) :
    shiftCongruenceMatrix m γ k =
      Matrix.of fun (i j : Fin m) ↦
        if (i : ℕ) < γ then
          if (j : ℕ) = (i : ℕ) + m - γ then fourierLp (T := 1) ∞ ((k + 1 : ℕ) : ℤ) else 0
        else
          if (j : ℕ) = (i : ℕ) - γ then fourierLp (T := 1) ∞ (k : ℤ) else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.HardySpace.shiftCongruenceMatrix`. -/
@[simp, grind =]
theorem shiftCongruenceMatrix_apply (m γ k : ℕ) (i j : Fin m) :
    shiftCongruenceMatrix m γ k i j =
      if (i : ℕ) < γ then
        if (j : ℕ) = (i : ℕ) + m - γ then fourierLp (T := 1) ∞ ((k + 1 : ℕ) : ℤ) else 0
      else
        if (j : ℕ) = (i : ℕ) - γ then fourierLp (T := 1) ∞ (k : ℤ) else 0 :=
  rfl

/-- Every shift congruence matrix $\Sigma_{m,\gamma}^k$ is analytic. -/
theorem isAnalyticMatrix_shiftCongruenceMatrix (m γ k : ℕ) :
    IsAnalyticMatrix (shiftCongruenceMatrix m γ k) := fun i j ↦ by
  rw [shiftCongruenceMatrix_apply]
  split_ifs
  · exact (fourierLp_mem_hardyMultiplierAlgebra_iff ((k + 1 : ℕ) : ℤ)).mpr (Int.natCast_nonneg _)
  · exact zero_mem hardyMultiplierAlgebra
  · exact (fourierLp_mem_hardyMultiplierAlgebra_iff (k : ℤ)).mpr (Int.natCast_nonneg _)
  · exact zero_mem hardyMultiplierAlgebra

private lemma shiftCongruenceMatrix_eq_zero_of_ne {m γ k : ℕ} (hγ : γ < m) {i j : Fin m}
    (hij : i ≠ shiftPerm m γ hγ j) :
    shiftCongruenceMatrix m γ k i j = 0 := by
  have hne : j ≠ (shiftPerm m γ hγ).symm i := fun h ↦
    hij (((shiftPerm m γ hγ).symm_apply_eq).mp h.symm)
  have hval_ne : (j : ℕ) ≠ ((shiftPerm m γ hγ).symm i : ℕ) := fun h ↦ hne (Fin.ext h)
  rw [shiftCongruenceMatrix_apply]
  by_cases hi : (i : ℕ) < γ
  · rw [ite_eq_left hi]
    have hval : (j : ℕ) ≠ (i : ℕ) + m - γ := by
      simpa only [shiftPerm_symm_val, ite_eq_left hi] using hval_ne
    exact ite_eq_right hval
  · rw [ite_eq_right hi]
    have hval : (j : ℕ) ≠ (i : ℕ) - γ := by
      simpa only [shiftPerm_symm_val, ite_eq_right hi] using hval_ne
    exact ite_eq_right hval

/-- For $0 \le \gamma < m$, the shift congruence matrix $\Sigma_{m,\gamma}^k$ is an inner matrix
multiplier. -/
theorem isInnerMatrixMultiplier_shiftCongruenceMatrix {m γ k : ℕ} (hγ : γ < m) :
    IsInnerMatrixMultiplier (shiftCongruenceMatrix m γ k) := by
  refine ⟨isAnalyticMatrix_shiftCongruenceMatrix m γ k, Matrix.ext fun j₁ j₂ ↦ ?_⟩
  rw [Matrix.mul_apply]
  let σ := shiftPerm m γ hγ
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Matrix.one_apply_eq, Finset.sum_eq_single (σ j₁)]
    · rw [Matrix.conjTranspose_apply, shiftCongruenceMatrix_apply]
      have hsymm : ((σ.symm (σ j₁) : Fin m) : ℕ) = (j₁ : ℕ) := by
        rw [Equiv.symm_apply_apply]
      by_cases hi : (σ j₁ : ℕ) < γ
      · rw [ite_eq_left hi]
        rw [shiftPerm_symm_val, ite_eq_left hi] at hsymm
        rw [ite_eq_left hsymm.symm, star_fourierLp_mul_self]
      · rw [ite_eq_right hi]
        rw [shiftPerm_symm_val, ite_eq_right hi] at hsymm
        rw [ite_eq_left hsymm.symm, star_fourierLp_mul_self]
    · intro i _ hi
      rw [Matrix.conjTranspose_apply, shiftCongruenceMatrix_eq_zero_of_ne hγ hi, star_zero,
        zero_mul]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  · rw [Matrix.one_apply_ne hj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : i = σ j₁
    · have h2 : i ≠ σ j₂ := fun h ↦ hj (σ.injective (h1.symm.trans h))
      rw [shiftCongruenceMatrix_eq_zero_of_ne hγ h2, mul_zero]
    · rw [Matrix.conjTranspose_apply, shiftCongruenceMatrix_eq_zero_of_ne hγ h1, star_zero,
        zero_mul]

/-- Modular Fourier splitting intertwines $S^{k m + \gamma}$ with the matrix Toeplitz operator
$T_{\Sigma_{m,\gamma}^k}$ for every $m \ge 1$, $0 \le \gamma < m$, and $k \in \mathbb{N}$. -/
theorem modSplitEquiv_hardyShift_pow_mul_add {m γ : ℕ} [NeZero m] (hγ : γ < m) (k : ℕ)
    (f : HardySpace) :
    modSplitEquiv m ((hardyShift ^ (k * m + γ)) f) =
      matrixToeplitzOp (shiftCongruenceMatrix m γ k) (modSplitEquiv m f) := by
  let σ := shiftPerm m γ hγ
  rw [modSplitEquiv_def]
  intro i r
  have hrhs_comp :
      matrixToeplitzOp (shiftCongruenceMatrix m γ k) (modSplitEquiv m f) i =
        toeplitz (shiftCongruenceMatrix m γ k i (σ.symm i)) (modSplitEquiv m f (σ.symm i)) := by
    rw [matrixToeplitzOp_apply, Finset.sum_eq_single (σ.symm i)]
    · intro j _ hj
      have hij : i ≠ σ j := fun h ↦ hj ((σ.symm_apply_eq).mpr h).symm
      rw [shiftCongruenceMatrix_eq_zero_of_ne hγ hij, map_zero, zero_apply]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hrhs_comp, hardyBasis_repr_hardyShift_pow]
  by_cases hi : (i : ℕ) < γ
  · have h_entry : shiftCongruenceMatrix m γ k i (σ.symm i) =
        fourierLp (T := 1) ∞ ((k + 1 : ℕ) : ℤ) := by
      rw [shiftCongruenceMatrix_apply, ite_eq_left hi]
      exact ite_eq_left (by simp [σ, shiftPerm_symm_val, ite_eq_left hi])
    have hj_val : (σ.symm i : ℕ) = (i : ℕ) + m - γ := by
      simp [σ, shiftPerm_symm_val, ite_eq_left hi]
    rw [h_entry, toeplitz_fourierLp_natCast, ← hardyShift_def, hardyBasis_repr_hardyShift_pow]
    by_cases hr : r < k + 1
    · have hlt : m * r + (i : ℕ) < k * m + γ := by
        have hmr : m * r ≤ m * k := Nat.mul_le_mul_left m (Nat.lt_succ_iff.mp hr)
        nlinarith [hi]
      rw [ite_eq_left hr, ite_eq_left hlt]
    · have hge : ¬ (m * r + (i : ℕ) < k * m + γ) := by
        have hmr : m * (k + 1) ≤ m * r := Nat.mul_le_mul_left m (Nat.le_of_not_lt hr)
        nlinarith [hγ]
      rw [ite_eq_right hr, ite_eq_right hge, hardyBasis_repr_modSplitEquiv, hj_val]
      refine congrArg (hardyBasis.repr f) (Nat.sub_eq_of_eq_add ?_).symm
      have hr_eq : r = (r - (k + 1)) + (k + 1) :=
        (Nat.sub_add_cancel (Nat.le_of_not_lt hr)).symm
      have hγm : γ ≤ (i : ℕ) + m := by omega
      calc m * r + (i : ℕ)
          = m * ((r - (k + 1)) + (k + 1)) + (i : ℕ) := by rw [← hr_eq]
        _ = m * (r - (k + 1)) + (m * k + ((i : ℕ) + m)) := by ring
        _ = m * (r - (k + 1)) + (m * k + ((i : ℕ) + m - γ + γ)) := by
            rw [Nat.sub_add_cancel hγm]
        _ = m * (r - (k + 1)) + ((i : ℕ) + m - γ) + (k * m + γ) := by ring
  · have h_entry : shiftCongruenceMatrix m γ k i (σ.symm i) =
        fourierLp (T := 1) ∞ (k : ℤ) := by
      rw [shiftCongruenceMatrix_apply, ite_eq_right hi]
      exact ite_eq_left (by simp [σ, shiftPerm_symm_val, ite_eq_right hi])
    have hj_val : (σ.symm i : ℕ) = (i : ℕ) - γ := by
      simp [σ, shiftPerm_symm_val, ite_eq_right hi]
    rw [h_entry, toeplitz_fourierLp_natCast, ← hardyShift_def, hardyBasis_repr_hardyShift_pow]
    by_cases hr : r < k
    · have hlt : m * r + (i : ℕ) < k * m + γ := by
        have hmr : m * (r + 1) ≤ m * k := Nat.mul_le_mul_left m hr
        have him : (i : ℕ) < m := i.isLt
        nlinarith
      rw [ite_eq_left hr, ite_eq_left hlt]
    · have hge : ¬ (m * r + (i : ℕ) < k * m + γ) := by
        have hmr : m * k ≤ m * r := Nat.mul_le_mul_left m (Nat.le_of_not_lt hr)
        nlinarith [Nat.le_of_not_lt hi]
      rw [ite_eq_right hr, ite_eq_right hge, hardyBasis_repr_modSplitEquiv, hj_val]
      refine congrArg (hardyBasis.repr f) (Nat.sub_eq_of_eq_add ?_).symm
      have hr_eq : r = (r - k) + k := (Nat.sub_add_cancel (Nat.le_of_not_lt hr)).symm
      calc m * r + (i : ℕ)
          = m * ((r - k) + k) + (i : ℕ) := by rw [← hr_eq]
        _ = m * (r - k) + (m * k + ((i : ℕ) - γ + γ)) := by
            rw [Nat.sub_add_cancel (Nat.le_of_not_lt hi)]; ring
        _ = m * (r - k) + ((i : ℕ) - γ) + (k * m + γ) := by ring

private lemma hardyBackwardShift_pow_eq_adjoint (d : ℕ) :
    hardyBackwardShift ^ d = ContinuousLinearMap.adjoint (hardyShift ^ d) := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rfl
  | succ d ih =>
    rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, ← ih, hardyBackwardShift_def]

/-- Modular Fourier splitting intertwines $(S^*)^{k m + \gamma}$ with the adjoint matrix Toeplitz
operator $T_{\Sigma_{m,\gamma}^k}^*$ for every $m \ge 1$, $0 \le \gamma < m$, and
$k \in \mathbb{N}$. -/
theorem modSplitEquiv_hardyBackwardShift_pow_mul_add {m γ : ℕ} [NeZero m] (hγ : γ < m) (k : ℕ)
    (f : HardySpace) :
    modSplitEquiv m ((hardyBackwardShift ^ (k * m + γ)) f) =
      ContinuousLinearMap.adjoint (matrixToeplitzOp (shiftCongruenceMatrix m γ k))
        (modSplitEquiv m f) := by
  refine ext_inner_left ℂ fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (modSplitEquiv m).surjective y
  rw [(modSplitEquiv m).inner_map_map, hardyBackwardShift_pow_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← (modSplitEquiv m).inner_map_map,
    modSplitEquiv_hardyShift_pow_mul_add hγ k x, ContinuousLinearMap.adjoint_inner_right]

end ShiftCongruence

/-! ### Section 3: Non-Vacuity and Sharpness Examples -/

section Examples

-- Sharpness ($r = 1 < m = 2$): with $\Theta = (1, 0)^T$ and $C = \Sigma_{2,1}^1$, both are inner
-- and $\Theta^* C \Theta = 0$ is analytic, yet $\Theta^* C \Theta$ is not inner and $K_\Theta$ is
-- not $T_C^*$-invariant.
example :
    let Θ : Matrix (Fin 2) (Fin 1) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
      Matrix.of ![![1], ![0]]
    let C : Matrix (Fin 2) (Fin 2) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
      shiftCongruenceMatrix 2 1 1
    IsInnerMatrixMultiplier Θ ∧
      IsInnerMatrixMultiplier C ∧
      Θᴴ * C * Θ = 0 ∧
      IsAnalyticMatrix (Θᴴ * C * Θ) ∧
      ¬ IsInnerMatrixMultiplier (Θᴴ * C * Θ) ∧
      ¬ (∀ f ∈ matrixModelSpace Θ,
          ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈ matrixModelSpace Θ) := by
  intro Θ C
  have hΘ : IsInnerMatrixMultiplier Θ := by
    refine ⟨fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Θ, one_mem, zero_mem]
    · fin_cases i; fin_cases j
      simp [Θ, Matrix.mul_apply, Fin.sum_univ_two]
  have hC : IsInnerMatrixMultiplier C :=
    isInnerMatrixMultiplier_shiftCongruenceMatrix (m := 2) (γ := 1) (k := 1) (by decide)
  have hprod : Θᴴ * C * Θ = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [Θ, C, Matrix.mul_apply, Fin.sum_univ_two]
  have h_an : IsAnalyticMatrix (Θᴴ * C * Θ) := by
    rw [hprod]
    exact isAnalyticMatrix_zero
  have h_not_inner : ¬ IsInnerMatrixMultiplier (Θᴴ * C * Θ) := by
    rw [hprod]
    exact not_isInnerMatrixMultiplier_zero (m := 1) (r := 1) le_rfl
  have h_not_inv : ¬ (∀ f ∈ matrixModelSpace Θ,
      ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈ matrixModelSpace Θ) := by
    rw [adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_inner_iff hC hΘ]
    exact h_not_inner
  exact ⟨hΘ, hC, hprod, h_an, h_not_inner, h_not_inv⟩

-- Positive $2 \times 2$ invariance example: with $\Theta = \mathrm{diag}(e_1, 1)$ and
-- $C = \Sigma_{2,1}^0$, $\Theta^* C \Theta$ is analytic, so $K_\Theta$ is $T_C^*$-invariant.
example :
    let Θ : Matrix (Fin 2) (Fin 2) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then fourierLp (T := 1) ∞ 1 else 1
    let C : Matrix (Fin 2) (Fin 2) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
      shiftCongruenceMatrix 2 1 0
    IsInnerMatrixMultiplier Θ ∧
      IsInnerMatrixMultiplier C ∧
      IsAnalyticMatrix (Θᴴ * C * Θ) ∧
      (∀ f ∈ matrixModelSpace Θ,
        ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈ matrixModelSpace Θ) ∧
      LinearMap.range (matrixToeplitzOp (C * Θ)).toLinearMap ≤
        LinearMap.range (matrixToeplitzOp Θ).toLinearMap := by
  intro Θ C
  have hΘ : IsInnerMatrixMultiplier Θ := isInnerMatrixMultiplier_shift_diag_two
  have hC : IsInnerMatrixMultiplier C :=
    isInnerMatrixMultiplier_shiftCongruenceMatrix (m := 2) (γ := 1) (k := 0) (by decide)
  have h_an : IsAnalyticMatrix (Θᴴ * C * Θ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [Θ, C, Matrix.mul_apply, Fin.sum_univ_two, zero_mem, fourierLp_mul_fourierLp,
        fourierLp_zero, one_mem, (fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one]
  have h_inv : ∀ f ∈ matrixModelSpace Θ,
      ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈ matrixModelSpace Θ :=
    (adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_of_eq_rank_iff hC.isAnalyticMatrix hΘ).mpr
      h_an
  have h_le : LinearMap.range (matrixToeplitzOp (C * Θ)).toLinearMap ≤
      LinearMap.range (matrixToeplitzOp Θ).toLinearMap :=
    (adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_iff C hΘ).mp h_inv
  exact ⟨hΘ, hC, h_an, h_inv, h_le⟩

-- Negative $2 \times 2$ non-invariance example: with $\Theta = \mathrm{diag}(e_2, 1)$ and
-- $C = \Sigma_{2,1}^0$, $(\Theta^* C \Theta)_{0,1} = e_{-1} \notin H^\infty$, so $K_\Theta$ is not
-- $T_C^*$-invariant.
example :
    let Θ : Matrix (Fin 2) (Fin 2) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then fourierLp (T := 1) ∞ 2 else 1
    let C : Matrix (Fin 2) (Fin 2) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
      shiftCongruenceMatrix 2 1 0
    IsInnerMatrixMultiplier Θ ∧
      IsInnerMatrixMultiplier C ∧
      ¬ IsAnalyticMatrix (Θᴴ * C * Θ) ∧
      ¬ (∀ f ∈ matrixModelSpace Θ,
          ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈ matrixModelSpace Θ) ∧
      ¬ (LinearMap.range (matrixToeplitzOp (C * Θ)).toLinearMap ≤
          LinearMap.range (matrixToeplitzOp Θ).toLinearMap) := by
  intro Θ C
  have hΘ : IsInnerMatrixMultiplier Θ := by
    refine isInnerMatrixMultiplier_diagonal fun i ↦ ?_
    fin_cases i
    · simpa using isInnerMultiplier_fourierLp_natCast 2
    · simpa using isInnerMultiplier_one
  have hC : IsInnerMatrixMultiplier C :=
    isInnerMatrixMultiplier_shiftCongruenceMatrix (m := 2) (γ := 1) (k := 0) (by decide)
  have h_not_an : ¬ IsAnalyticMatrix (Θᴴ * C * Θ) := by
    intro h
    have h01 := h 0 1
    have hval : (Θᴴ * C * Θ) 0 1 = fourierLp (T := 1) ∞ (-1) := by
      simp [Θ, C, Matrix.mul_apply, Fin.sum_univ_two, fourierLp_mul_fourierLp]
    rw [hval, fourierLp_mem_hardyMultiplierAlgebra_iff] at h01
    omega
  have h_not_inv : ¬ (∀ f ∈ matrixModelSpace Θ,
      ContinuousLinearMap.adjoint (matrixToeplitzOp C) f ∈ matrixModelSpace Θ) := by
    rwa [adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_of_eq_rank_iff hC.isAnalyticMatrix hΘ]
  have h_not_le : ¬ (LinearMap.range (matrixToeplitzOp (C * Θ)).toLinearMap ≤
      LinearMap.range (matrixToeplitzOp Θ).toLinearMap) := by
    rwa [← adjoint_matrixToeplitzOp_mapsTo_matrixModelSpace_iff C hΘ]
  exact ⟨hΘ, hC, h_not_an, h_not_inv, h_not_le⟩

-- Range equality example via non-identity unitary swap: swapping columns of $\Sigma_{2,1}^0$
-- preserves both the Toeplitz range and the matrix model space.
example :
    let B : Matrix (Fin 2) (Fin 2) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
      shiftCongruenceMatrix 2 1 0
    let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
      B * matrixConstLinf U
    IsInnerMatrixMultiplier A ∧
      IsInnerMatrixMultiplier B ∧
      LinearMap.range (matrixToeplitzOp A).toLinearMap =
        LinearMap.range (matrixToeplitzOp B).toLinearMap ∧
      matrixModelSpace A = matrixModelSpace B := by
  intro B U A
  have hB : IsInnerMatrixMultiplier B :=
    isInnerMatrixMultiplier_shiftCongruenceMatrix (m := 2) (γ := 1) (k := 0) (by decide)
  have hU1 : Uᴴ * U = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hU2 : U * Uᴴ = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hCU : IsInnerMatrixMultiplier (matrixConstLinf U) :=
    (isInnerMatrixMultiplier_matrixConstLinf_iff U).mpr hU1
  have hA : IsInnerMatrixMultiplier A := hB.mul hCU
  have h_range : LinearMap.range (matrixToeplitzOp A).toLinearMap =
      LinearMap.range (matrixToeplitzOp B).toLinearMap :=
    (range_matrixToeplitzOp_eq_inner_iff_exists_unitary hA hB).mpr ⟨U, hU1, hU2, rfl⟩
  have h_mod : matrixModelSpace A = matrixModelSpace B :=
    (matrixModelSpace_eq_iff_exists_unitary hA hB).mpr ⟨U, hU1, hU2, rfl⟩
  exact ⟨hA, hB, h_range, h_mod⟩

end Examples

end PaperLib.HardySpace
