/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Subnormalized Quantum States, Support Calculus, Root Fidelity, and Trace Contraction

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops subnormalized density matrices, kernel-range support calculus, Uhlmann's theorem for root
fidelity `Matrix.rootFidelity` (`‖√ρ √σ‖₁`), the Powers–Størmer and general Fuchs–van de Graaf
inequalities, and CPTP / partial-trace data processing:

1. **Subnormalized density matrices, trace norm, and support calculus**:
   `Matrix.PosSemidef.re_trace_nonneg`, `Matrix.IsSubnormalizedDensity` with convexity and
   compactness (`Matrix.convex_setOf_isSubnormalizedDensity`,
   `Matrix.isCompact_setOf_isSubnormalizedDensity`), trace-norm formulas
   (`Matrix.schattenNorm_one_eq_re_trace_abs`, `Matrix.PosSemidef.schattenNorm_one_eq_re_trace`),
   kernel-range projector equivalence (`Matrix.IsHermitian.ker_le_iff_mul_hermitianRangeProj_eq`,
   `Matrix.IsHermitian.ker_le_iff_hermitianRangeProj_mul_eq`,
   `Matrix.PosSemidef.ker_le_iff_hermitianRangeProj_mul_eq`), and fractional pseudoinverse powers
   (`Matrix.PosSemidef.rpow_neg_mul_rpow_eq_hermitianRangeProj`,
   `Matrix.PosSemidef.rpow_mul_rpow_neg_eq_hermitianRangeProj`,
   `Matrix.PosSemidef.rpow_mul_rpow_of_pos`, `Matrix.PosSemidef.rpow_mul_rpow_of_neg`).
2. **Root fidelity, Uhlmann theorem, Fuchs–van de Graaf, and CPTP monotonicity**:
   Uhlmann overlap upper bound and unitary attainment (`Matrix.uhlmann_overlap_le_rootFidelity`,
   `Matrix.exists_unitary_re_trace_sqrt_mul_eq_rootFidelity`), the Powers–Størmer inequality
   (`Matrix.powers_stormer_ineq`), Fuchs–van de Graaf bounds (`Matrix.le_fidelity_tracedist`,
   `Matrix.fidelity_tracedist_le`), CPTP and partial-trace monotonicity of root fidelity
   (`Matrix.rootFidelity_cp_map_ge`, `Matrix.rootFidelity_partialTraceRight_ge`,
   `Matrix.rootFidelity_partialTraceLeft_ge`), and trace-norm contractivity of
   trace-nonincreasing CP maps (`Matrix.schattenNorm_one_cp_map_le`,
   `Matrix.schattenNorm_one_cp_map_le_of_isTracePreserving`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Subnormalized Density Matrices, Trace Norm, and Support Calculus -/

section SubnormalizedAndSupport

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- Every positive semidefinite matrix has nonnegative real trace. -/
theorem PosSemidef.re_trace_nonneg {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.trace := by
  by_cases h0 : A = 0
  · simp [h0]
  · exact (hA.re_trace_pos_of_ne_zero h0).le

/-- A matrix `ρ` is a *subnormalized density matrix* if it is positive semidefinite and satisfies
`RCLike.re ρ.trace ≤ 1`. -/
def IsSubnormalizedDensity (ρ : Matrix m m 𝕜) : Prop :=
  ρ.PosSemidef ∧ RCLike.re ρ.trace ≤ 1

/-- Definitional expansion of `Matrix.IsSubnormalizedDensity`. -/
theorem isSubnormalizedDensity_def (ρ : Matrix m m 𝕜) :
    ρ.IsSubnormalizedDensity = (ρ.PosSemidef ∧ RCLike.re ρ.trace ≤ 1) := rfl

/-- Characterization of `Matrix.IsSubnormalizedDensity`. -/
theorem isSubnormalizedDensity_iff {ρ : Matrix m m 𝕜} :
    ρ.IsSubnormalizedDensity ↔ ρ.PosSemidef ∧ RCLike.re ρ.trace ≤ 1 := Iff.rfl

/-- Every subnormalized density matrix is positive semidefinite. -/
theorem IsSubnormalizedDensity.posSemidef {ρ : Matrix m m 𝕜} (hρ : ρ.IsSubnormalizedDensity) :
    ρ.PosSemidef := hρ.1

/-- Every subnormalized density matrix is Hermitian. -/
theorem IsSubnormalizedDensity.isHermitian {ρ : Matrix m m 𝕜} (hρ : ρ.IsSubnormalizedDensity) :
    ρ.IsHermitian := hρ.1.isHermitian

/-- Every subnormalized density matrix has real trace at most `1`. -/
theorem IsSubnormalizedDensity.re_trace_le_one {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsSubnormalizedDensity) : RCLike.re ρ.trace ≤ 1 := hρ.2

/-- Every subnormalized density matrix has nonnegative real trace. -/
theorem IsSubnormalizedDensity.re_trace_nonneg {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsSubnormalizedDensity) : 0 ≤ RCLike.re ρ.trace :=
  hρ.posSemidef.re_trace_nonneg

/-- The zero matrix is a subnormalized density matrix. -/
@[simp] theorem isSubnormalizedDensity_zero :
    (0 : Matrix m m 𝕜).IsSubnormalizedDensity :=
  ⟨PosSemidef.zero, by simp⟩

/-- Every normalized density matrix is a subnormalized density matrix. -/
theorem IsDensityMatrix.isSubnormalizedDensity {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.IsSubnormalizedDensity := ⟨hρ.posSemidef, hρ.re_trace.le⟩

/-- The set of `m × m` subnormalized density matrices over `𝕜` is convex over `ℝ`. -/
theorem convex_setOf_isSubnormalizedDensity :
    Convex ℝ {ρ : Matrix m m 𝕜 | ρ.IsSubnormalizedDensity} := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  refine ⟨(hρ₁.posSemidef.smul ha).add (hρ₂.posSemidef.smul hb), ?_⟩
  rw [trace_add, trace_smul, trace_smul, map_add, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
  nlinarith [hρ₁.re_trace_le_one, hρ₂.re_trace_le_one]

/-- The trace-norm modulus formula: `‖A‖₁ = RCLike.re (CFC.abs A).trace`. -/
theorem schattenNorm_one_eq_re_trace_abs [DecidableEq m] (A : Matrix m m 𝕜) :
    schattenNorm 1 A = RCLike.re (CFC.abs A).trace := by
  rw [schattenNorm_eq_re_trace_rpow 1 A, CFC.rpow_one (ha := CFC.abs_nonneg A), div_one,
    Real.rpow_one]

/-- The Schatten `1`-norm of a positive semidefinite matrix equals its real trace. -/
theorem PosSemidef.schattenNorm_one_eq_re_trace [DecidableEq m] {A : Matrix m m 𝕜}
    (hA : A.PosSemidef) :
    schattenNorm 1 A = RCLike.re A.trace := by
  rw [schattenNorm_one_eq_re_trace_abs A, abs_of_posSemidef hA]

/-- The set of `m × m` subnormalized density matrices over `𝕜` is compact. -/
theorem isCompact_setOf_isSubnormalizedDensity :
    IsCompact {ρ : Matrix m m 𝕜 | ρ.IsSubnormalizedDensity} := by
  classical
  have hclosed : IsClosed {ρ : Matrix m m 𝕜 | ρ.IsSubnormalizedDensity} := by
    have heq : {ρ : Matrix m m 𝕜 | ρ.IsSubnormalizedDensity} =
        {ρ : Matrix m m 𝕜 | ρ.PosSemidef} ∩
          {ρ : Matrix m m 𝕜 | RCLike.re ρ.trace ≤ 1} := rfl
    rw [heq]
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_le (RCLike.continuous_re.comp (Continuous.matrix_trace continuous_id))
        continuous_const)
  have hsub : {ρ : Matrix m m 𝕜 | ρ.IsSubnormalizedDensity} ⊆
      (Metric.closedBall (0 : 𝕜) 1).matrix := by
    open scoped Matrix.Norms.L2Operator in
    intro ρ hρ i j
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖ρ i j‖ ≤ ‖ρ‖ := norm_apply_le_l2_opNorm ρ i j
      _ ≤ schattenNorm 1 ρ := l2_opNorm_le_schattenNorm zero_lt_one ρ
      _ = RCLike.re ρ.trace := hρ.posSemidef.schattenNorm_one_eq_re_trace
      _ ≤ 1 := hρ.re_trace_le_one
  exact (isCompact_closedBall (0 : 𝕜) 1).matrix.of_isClosed_subset hclosed hsub

/-- For a Hermitian matrix `B` and any conformable matrix `A : Matrix n m 𝕜`,
`ker B.mulVecLin ≤ ker A.mulVecLin` is equivalent to `A * B.hermitianRangeProj = A`. -/
theorem IsHermitian.ker_le_iff_mul_hermitianRangeProj_eq {n : Type*} [DecidableEq m]
    {B : Matrix m m 𝕜} (hB : B.IsHermitian) (A : Matrix n m 𝕜) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      A * B.hermitianRangeProj = A := by
  have hBP : B * (1 - B.hermitianRangeProj) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, mul_hermitianRangeProj_eq hB, sub_self]
  constructor
  · intro hker
    ext i j
    have hmem : (1 - B.hermitianRangeProj) *ᵥ (Pi.single j 1) ∈ LinearMap.ker B.mulVecLin := by
      change B *ᵥ ((1 - B.hermitianRangeProj) *ᵥ Pi.single j 1) = 0
      rw [mulVec_mulVec, hBP, zero_mulVec]
    have hA0 := hker hmem
    change A *ᵥ ((1 - B.hermitianRangeProj) *ᵥ Pi.single j 1) = 0 at hA0
    rw [mulVec_mulVec, mulVec_single] at hA0
    have hij := congrFun hA0 i
    simp only [Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      mul_one, Matrix.mul_sub, Matrix.mul_one, Pi.zero_apply] at hij
    exact (sub_eq_zero.mp hij).symm
  · intro hAB x hx
    change A *ᵥ x = 0
    have hPx : B.hermitianRangeProj *ᵥ x = 0 := by
      rw [hermitianRangeProj_def, (commute_hermitianPseudoInverse B).eq, ← mulVec_mulVec,
        show B *ᵥ x = 0 from hx, mulVec_zero]
    rw [← hAB, ← mulVec_mulVec, hPx, mulVec_zero]

/-- For two Hermitian matrices `A, B`, `ker B.mulVecLin ≤ ker A.mulVecLin` is equivalent to
`B.hermitianRangeProj * A = A`. -/
theorem IsHermitian.ker_le_iff_hermitianRangeProj_mul_eq [DecidableEq m]
    {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      B.hermitianRangeProj * A = A := by
  rw [hB.ker_le_iff_mul_hermitianRangeProj_eq A]
  have hP := isHermitian_hermitianRangeProj B
  exact ⟨fun h ↦ by simpa [conjTranspose_mul, hP.eq, hA.eq] using congrArg (·ᴴ) h,
    fun h ↦ by simpa [conjTranspose_mul, hP.eq, hA.eq] using congrArg (·ᴴ) h⟩

/-- For positive semidefinite `A, B`, `ker B.mulVecLin ≤ ker A.mulVecLin` is equivalent to
`B.hermitianRangeProj * A = A`. -/
theorem PosSemidef.ker_le_iff_hermitianRangeProj_mul_eq [DecidableEq m]
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      B.hermitianRangeProj * A = A :=
  hA.isHermitian.ker_le_iff_hermitianRangeProj_mul_eq hB.isHermitian

/-- For any positive semidefinite matrix `B` and nonzero exponent `r : ℝ`,
`B ^ (-r) * B ^ r = B.hermitianRangeProj`. -/
theorem PosSemidef.rpow_neg_mul_rpow_eq_hermitianRangeProj [DecidableEq m]
    {B : Matrix m m 𝕜} (hB : B.PosSemidef) {r : ℝ} (hr : r ≠ 0) :
    B ^ (-r) * B ^ r = B.hermitianRangeProj := by
  rw [CFC.rpow_eq_cfc_real hB.nonneg, CFC.rpow_eq_cfc_real hB.nonneg,
    ← cfc_mul _ _ _ (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _),
    hermitianRangeProj_eq_cfc_indicator hB.isHermitian]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB.nonneg hx
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp [Real.zero_rpow hr, Real.zero_rpow (neg_ne_zero.mpr hr)]
  · rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    simp [Set.indicator_of_mem, hpos.ne']

/-- For any positive semidefinite matrix `B` and nonzero exponent `r : ℝ`,
`B ^ r * B ^ (-r) = B.hermitianRangeProj`. -/
theorem PosSemidef.rpow_mul_rpow_neg_eq_hermitianRangeProj [DecidableEq m]
    {B : Matrix m m 𝕜} (hB : B.PosSemidef) {r : ℝ} (hr : r ≠ 0) :
    B ^ r * B ^ (-r) = B.hermitianRangeProj := by
  rw [← neg_neg r]
  simpa only [neg_neg] using hB.rpow_neg_mul_rpow_eq_hermitianRangeProj (neg_ne_zero.mpr hr)

private lemma rpow_mul_rpow_of_ne_zero [DecidableEq m] {B : Matrix m m 𝕜} (hB : B.PosSemidef)
    {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0) :
    B ^ p * B ^ q = B ^ (p + q) := by
  rw [CFC.rpow_eq_cfc_real hB.nonneg, CFC.rpow_eq_cfc_real hB.nonneg,
    CFC.rpow_eq_cfc_real hB.nonneg, ← cfc_mul _ _ _ (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  rcases eq_or_lt_of_le (spectrum_nonneg_of_nonneg hB.nonneg hx) with rfl | hpos
  · simp [Real.zero_rpow hp, Real.zero_rpow hq, Real.zero_rpow hpq]
  · exact (Real.rpow_add hpos p q).symm

/-- For positive semidefinite `B` and `p, q > 0`, `B ^ p * B ^ q = B ^ (p + q)`. -/
theorem PosSemidef.rpow_mul_rpow_of_pos [DecidableEq m]
    {B : Matrix m m 𝕜} (hB : B.PosSemidef) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    B ^ p * B ^ q = B ^ (p + q) :=
  rpow_mul_rpow_of_ne_zero hB hp.ne' hq.ne' (add_pos hp hq).ne'

/-- For positive semidefinite `B` and `p, q < 0`, `B ^ p * B ^ q = B ^ (p + q)`. -/
theorem PosSemidef.rpow_mul_rpow_of_neg [DecidableEq m]
    {B : Matrix m m 𝕜} (hB : B.PosSemidef) {p q : ℝ} (hp : p < 0) (hq : q < 0) :
    B ^ p * B ^ q = B ^ (p + q) :=
  rpow_mul_rpow_of_ne_zero hB hp.ne hq.ne (add_neg hp hq).ne

private lemma hermitianRangeProj_mul_of_mul_conjTranspose_eq [DecidableEq m]
    {n : Type*} [Fintype n] {A : Matrix m m 𝕜} (hA : A.IsHermitian) {X : Matrix m n 𝕜}
    (hX : X * Xᴴ = A) : A.hermitianRangeProj * X = X := by
  let Z : Matrix m n 𝕜 := (1 - A.hermitianRangeProj) * X
  have h1PA : (1 - A.hermitianRangeProj).IsHermitian :=
    isHermitian_one.sub (isHermitian_hermitianRangeProj A)
  have hZZ : Z * Zᴴ = 0 := by
    calc Z * Zᴴ
        = (1 - A.hermitianRangeProj) * (X * Xᴴ) * (1 - A.hermitianRangeProj)ᴴ := by
          simp only [Z, conjTranspose_mul, Matrix.mul_assoc]
      _ = ((1 - A.hermitianRangeProj) * A) * (1 - A.hermitianRangeProj) := by
          rw [hX, h1PA.eq]
      _ = 0 := by
          rw [Matrix.sub_mul, Matrix.one_mul, hermitianRangeProj_mul_eq hA, sub_self,
            Matrix.zero_mul]
  have hZ0 : Z = 0 := by
    have hs2 : schattenNorm 2 Zᴴ ^ 2 = 0 := by
      rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, conjTranspose_conjTranspose, hZZ,
        trace_zero, map_zero]
    have hZh : Zᴴ = 0 :=
      (schattenNorm_eq_zero_iff (by norm_num : (0 : ℝ) < 2)).mp (sq_eq_zero_iff.mp hs2)
    simpa using congrArg conjTranspose hZh
  simpa [Z, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] using hZ0

end SubnormalizedAndSupport

private lemma stacked_mul_conjTranspose {𝕜 ι m n : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    [Fintype ι] [Fintype m] (A : ι → Matrix n m 𝕜) :
    (Matrix.of fun i (p : ι × m) ↦ A p.1 i p.2) *
      (Matrix.of fun i (p : ι × m) ↦ A p.1 i p.2)ᴴ =
      ∑ s : ι, A s * (A s)ᴴ := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, of_apply,
    Matrix.sum_apply]

private lemma stacked_conjTranspose_mul_trace {𝕜 ι m n : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype ι] [Fintype m] [Fintype n] (A B : ι → Matrix n m 𝕜) :
    ((Matrix.of fun i (p : ι × m) ↦ A p.1 i p.2)ᴴ *
      (Matrix.of fun i (p : ι × m) ↦ B p.1 i p.2)).trace =
      ∑ s : ι, ((A s)ᴴ * B s).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
    of_apply]

private lemma ofMatrix_symm_kraus {ι m n : Type*} [Fintype ι] [Fintype m]
    (K : ι → CStarMatrix n m ℂ) (X : CStarMatrix m m ℂ) :
    CStarMatrix.ofMatrix.symm (∑ s : ι, K s * X * (K s).conjTranspose) =
      ∑ s : ι, CStarMatrix.ofMatrix.symm (K s) * CStarMatrix.ofMatrix.symm X *
        (CStarMatrix.ofMatrix.symm (K s))ᴴ := by
  ext i j
  simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply,
    CStarMatrix.mul_apply, Matrix.mul_apply, CStarMatrix.conjTranspose_apply, conjTranspose_apply]

/-! ### 2. Quantum Fidelity, Uhlmann Theorem, Fuchs–van de Graaf, and CPTP Processing -/

section FidelityAndFuchsVanDeGraaf

open scoped Matrix.Norms.L2Operator

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma l2_opNorm_sqrt_pinv_mul_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m m 𝕜} (hA : A.PosSemidef) {X : Matrix m n 𝕜} (hX : X * Xᴴ = A) :
    ‖(CFC.sqrt A).hermitianPseudoInverse * X‖ ≤ 1 := by
  let V : Matrix m n 𝕜 := (CFC.sqrt A).hermitianPseudoInverse * X
  have hVV : V * Vᴴ = A.hermitianRangeProj := by
    calc (CFC.sqrt A).hermitianPseudoInverse * X * ((CFC.sqrt A).hermitianPseudoInverse * X)ᴴ
        = (CFC.sqrt A).hermitianPseudoInverse * (X * Xᴴ) *
            (CFC.sqrt A).hermitianPseudoInverse := by
          rw [conjTranspose_mul, (isHermitian_hermitianPseudoInverse _).eq]
          simp [Matrix.mul_assoc]
      _ = (CFC.sqrt A).hermitianPseudoInverse * (CFC.sqrt A * CFC.sqrt A) *
            (CFC.sqrt A).hermitianPseudoInverse := by
          rw [hX, CFC.sqrt_mul_sqrt_self A hA.nonneg]
      _ = ((CFC.sqrt A).hermitianPseudoInverse * CFC.sqrt A) *
            (CFC.sqrt A * (CFC.sqrt A).hermitianPseudoInverse) := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt A).hermitianRangeProj * (CFC.sqrt A).hermitianRangeProj := by
          rw [← (commute_hermitianPseudoInverse (CFC.sqrt A)).eq, ← hermitianRangeProj_def]
      _ = A.hermitianRangeProj := by
          rw [hermitianRangeProj_mul_self, hermitianRangeProj_cfc_sqrt hA]
  have hnorm_proj : ‖A.hermitianRangeProj‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM]
    exact opNorm_toEuclideanCLM_hermitianRangeProj_le_one hA.isHermitian
  have hsq : ‖V‖ ^ 2 ≤ 1 ^ 2 := by
    rw [← l2_opNorm_conjTranspose V, sq, ← l2_opNorm_conjTranspose_mul_self Vᴴ,
      conjTranspose_conjTranspose, hVV]
    simpa using hnorm_proj
  nlinarith [norm_nonneg V]

/-- **Uhlmann overlap upper bound**: for any factorizations `A = X * Xᴴ` and `B = Y * Yᴴ`
of positive semidefinite matrices `A, B`, `‖(Xᴴ * Y).trace‖ ≤ rootFidelity A B`. -/
theorem uhlmann_overlap_le_rootFidelity {n : Type*} [Fintype n]
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {X Y : Matrix m n 𝕜} (hX : X * Xᴴ = A) (hY : Y * Yᴴ = B) :
    ‖(Xᴴ * Y).trace‖ ≤ rootFidelity A B := by
  classical
  have hsA : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  let VA : Matrix m n 𝕜 := (CFC.sqrt A).hermitianPseudoInverse * X
  let VB : Matrix m n 𝕜 := (CFC.sqrt B).hermitianPseudoInverse * Y
  have hVA_fac : CFC.sqrt A * VA = X := by
    dsimp only [VA]
    rw [← Matrix.mul_assoc, ← hermitianRangeProj_def, hermitianRangeProj_cfc_sqrt hA]
    exact hermitianRangeProj_mul_of_mul_conjTranspose_eq hA.isHermitian hX
  have hVB_fac : CFC.sqrt B * VB = Y := by
    dsimp only [VB]
    rw [← Matrix.mul_assoc, ← hermitianRangeProj_def, hermitianRangeProj_cfc_sqrt hB]
    exact hermitianRangeProj_mul_of_mul_conjTranspose_eq hB.isHermitian hY
  have hVA_norm : ‖VA‖ ≤ 1 := l2_opNorm_sqrt_pinv_mul_le_one hA hX
  have hVB_norm : ‖VB‖ ≤ 1 := l2_opNorm_sqrt_pinv_mul_le_one hB hY
  have htr : (Xᴴ * Y).trace = (CFC.sqrt A * CFC.sqrt B * (VB * VAᴴ)).trace := by
    rw [← hVA_fac, ← hVB_fac, conjTranspose_mul, hsA.isHermitian.eq]
    calc (VAᴴ * CFC.sqrt A * (CFC.sqrt B * VB)).trace
        = ((CFC.sqrt A * (CFC.sqrt B * VB)) * VAᴴ).trace := by
          rw [Matrix.mul_assoc VAᴴ, trace_mul_comm VAᴴ]
      _ = (CFC.sqrt A * CFC.sqrt B * (VB * VAᴴ)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  calc ‖(CFC.sqrt A * CFC.sqrt B * (VB * VAᴴ)).trace‖
      ≤ schattenNorm 1 (CFC.sqrt A * CFC.sqrt B * (VB * VAᴴ)) := norm_trace_le_schattenNorm_one _
    _ ≤ schattenNorm 1 (CFC.sqrt A * CFC.sqrt B) * ‖VB * VAᴴ‖ :=
        schattenNorm_mul_le_mul_l2_opNorm zero_lt_one _ _
    _ ≤ schattenNorm 1 (CFC.sqrt A * CFC.sqrt B) * (‖VB‖ * ‖VAᴴ‖) := by
        refine mul_le_mul_of_nonneg_left (l2_opNorm_mul VB VAᴴ) (schattenNorm_nonneg 1 _)
    _ ≤ schattenNorm 1 (CFC.sqrt A * CFC.sqrt B) * (1 * 1) := by
        rw [l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hVB_norm hVA_norm (norm_nonneg VA) zero_le_one) (schattenNorm_nonneg 1 _)
    _ = rootFidelity A B := by rw [mul_one, mul_one, rootFidelity_def]

/-- **Uhlmann unitary attainment**: for all square matrices `A, B`, there exists a unitary `W`
such that `RCLike.re (CFC.sqrt A * CFC.sqrt B * W).trace = rootFidelity A B`. -/
theorem exists_unitary_re_trace_sqrt_mul_eq_rootFidelity (A B : Matrix m m 𝕜) :
    ∃ W : unitaryGroup m 𝕜,
      RCLike.re (CFC.sqrt A * CFC.sqrt B * (W : Matrix m m 𝕜)).trace = rootFidelity A B := by
  have hsA : (CFC.sqrt A).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hsB : (CFC.sqrt B).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  let M : Matrix m m 𝕜 := CFC.sqrt B * CFC.sqrt A
  have hMh : Mᴴ = CFC.sqrt A * CFC.sqrt B := by rw [conjTranspose_mul, hsA.eq, hsB.eq]
  obtain ⟨U, V, σ, hσ, hM⟩ := PaperLib.Matrix.exists_unitary_svd M
  refine ⟨U * star V, ?_⟩
  rw [← hMh, PaperLib.Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_of_svd hσ hM,
    ← schattenNorm_conjTranspose zero_lt_one, hMh, rootFidelity_def]

/-- **Powers–Størmer inequality**: for positive semidefinite matrices `ρ, σ`,
`‖CFC.sqrt ρ - CFC.sqrt σ‖₂² ≤ ‖ρ - σ‖₁`. -/
theorem powers_stormer_ineq {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 ≤ schattenNorm 1 (ρ - σ) := by
  let A := CFC.sqrt ρ
  let B := CFC.sqrt σ
  have hsA : A.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hsB : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  let D : Matrix m m 𝕜 := A - B
  let S : Matrix m m 𝕜 := A + B
  have hD : D.IsHermitian := hsA.isHermitian.sub hsB.isHermitian
  have hS : S.PosSemidef := hsA.add hsB
  let Q : Matrix m m 𝕜 := cfc (fun t : ℝ ↦ if 0 ≤ t then 1 else -1) D
  have hQ_herm : Q.IsHermitian := IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc
  have hQQ : Qᴴ * Q = 1 := by
    rw [hQ_herm.eq, ← cfc_mul _ _ _ (D.finite_real_spectrum.continuousOn _)
      (D.finite_real_spectrum.continuousOn _), ← cfc_const_one ℝ D hD.isSelfAdjoint]
    exact cfc_congr fun x _ ↦ by split_ifs <;> norm_num
  let Qu : unitaryGroup m 𝕜 := ⟨Q, mem_unitaryGroup_iff'.mpr hQQ⟩
  have hSD : S * D + D * S = (2 : 𝕜) • (ρ - σ) := by
    have hAA : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
    have hBB : B * B = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
    simp only [S, D, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, hAA, hBB]
    rw [two_smul]
    abel
  have hQD : Q * D = cfc (abs : ℝ → ℝ) D := by
    have hD_id : D = cfc id D := (cfc_id' ℝ D hD.isSelfAdjoint).symm
    conv_lhs => rw [hD_id]
    rw [← cfc_mul _ _ _ (D.finite_real_spectrum.continuousOn _)
      (D.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by
      dsimp only [id_eq]
      split_ifs with hx
      · rw [one_mul, abs_of_nonneg hx]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hx)]
  have hQ_comm : Q * D = D * Q := by
    have hD_id : D = cfc id D := (cfc_id' ℝ D hD.isSelfAdjoint).symm
    conv_lhs => rw [hD_id]
    conv_rhs => rw [hD_id]
    exact (cfc_commute_cfc (fun t : ℝ ↦ if 0 ≤ t then 1 else -1) id D).eq
  have htr_eq : RCLike.re (Q * (ρ - σ)).trace = RCLike.re (S * cfc (abs : ℝ → ℝ) D).trace := by
    have h2 : (2 : 𝕜) • (Q * (ρ - σ)) = Q * (S * D + D * S) := by rw [hSD, Matrix.mul_smul]
    have ht1 : (Q * (S * D)).trace = (S * cfc (abs : ℝ → ℝ) D).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm (Q * S) D, ← Matrix.mul_assoc, ← hQ_comm, hQD,
        trace_mul_comm (cfc (abs : ℝ → ℝ) D) S]
    have ht2 : (Q * (D * S)).trace = (S * cfc (abs : ℝ → ℝ) D).trace := by
      rw [← Matrix.mul_assoc, hQD, trace_mul_comm (cfc (abs : ℝ → ℝ) D) S]
    have htr2 : (2 : 𝕜) * (Q * (ρ - σ)).trace = (2 : 𝕜) * (S * cfc (abs : ℝ → ℝ) D).trace := by
      calc (2 : 𝕜) * (Q * (ρ - σ)).trace
          = ((2 : 𝕜) • (Q * (ρ - σ))).trace := by rw [trace_smul, smul_eq_mul]
        _ = (Q * (S * D + D * S)).trace := by rw [h2]
        _ = (Q * (S * D)).trace + (Q * (D * S)).trace := by rw [Matrix.mul_add, trace_add]
        _ = (S * cfc (abs : ℝ → ℝ) D).trace + (S * cfc (abs : ℝ → ℝ) D).trace := by rw [ht1, ht2]
        _ = (2 : 𝕜) * (S * cfc (abs : ℝ → ℝ) D).trace := by ring
    exact congrArg RCLike.re (mul_left_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0) htr2)
  let u := hD.eigenvectorBasis
  have hS_cfc : S = cfc id S := (cfc_id' ℝ S hS.isHermitian.isSelfAdjoint).symm
  have hD_norm2 : schattenNorm 2 D ^ 2 = ∑ j : m, hD.eigenvalues j ^ 2 := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hD.eq,
      show D * D = D ^ 2 from (sq D).symm, hD.trace_pow_eq_sum_eigenvalues_pow 2, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  have htr_S : RCLike.re (S * cfc (abs : ℝ → ℝ) D).trace =
      ∑ j : m, |hD.eigenvalues j| * RCLike.re ⟪S.toEuclideanLin (u j), u j⟫_𝕜 := by
    conv_lhs => rw [hS_cfc]
    rw [hS.isHermitian.re_trace_cfc_mul_cfc hD id abs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner := re_inner_toEuclideanLin_cfc_eq_sum hS.isHermitian id (u j)
    rw [← hS_cfc] at hinner
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [id_eq]; ring
  have hle_eig (j : m) : |hD.eigenvalues j| ≤ RCLike.re ⟪S.toEuclideanLin (u j), u j⟫_𝕜 := by
    have hpos (C : Matrix m m 𝕜) (hC : C.PosSemidef) :
        0 ≤ RCLike.re ⟪C.toEuclideanLin (u j), u j⟫_𝕜 := by
      have hC_cfc : C = cfc id C := (cfc_id' ℝ C hC.isHermitian.isSelfAdjoint).symm
      rw [hC_cfc, re_inner_toEuclideanLin_cfc_eq_sum hC.isHermitian id (u j)]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC.eigenvalues_nonneg i) (sq_nonneg _)
    have ha0 := hpos A hsA
    have hb0 := hpos B hsB
    have hDe : hD.eigenvalues j = RCLike.re ⟪D.toEuclideanLin (u j), u j⟫_𝕜 := by
      rw [hD.toEuclideanLin_eigenvectorBasis j, inner_smul_left, u.inner_eq_one j, mul_one,
        RCLike.conj_ofReal, RCLike.ofReal_re]
    have hDsub : RCLike.re ⟪D.toEuclideanLin (u j), u j⟫_𝕜 =
        RCLike.re ⟪A.toEuclideanLin (u j), u j⟫_𝕜 -
          RCLike.re ⟪B.toEuclideanLin (u j), u j⟫_𝕜 := by
      rw [show D.toEuclideanLin (u j) = A.toEuclideanLin (u j) - B.toEuclideanLin (u j) from by
        dsimp only [D]; rw [map_sub]; rfl, inner_sub_left, map_sub]
    have hSadd : RCLike.re ⟪S.toEuclideanLin (u j), u j⟫_𝕜 =
        RCLike.re ⟪A.toEuclideanLin (u j), u j⟫_𝕜 +
          RCLike.re ⟪B.toEuclideanLin (u j), u j⟫_𝕜 := by
      rw [show S.toEuclideanLin (u j) = A.toEuclideanLin (u j) + B.toEuclideanLin (u j) from by
        dsimp only [S]; rw [map_add]; rfl, inner_add_left, map_add]
    rw [hDe, hDsub, hSadd]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc schattenNorm 2 D ^ 2
      = ∑ j : m, |hD.eigenvalues j| * |hD.eigenvalues j| := by
        rw [hD_norm2]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [← sq, sq_abs]
    _ ≤ ∑ j : m, |hD.eigenvalues j| * RCLike.re ⟪S.toEuclideanLin (u j), u j⟫_𝕜 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle_eig j) (abs_nonneg _)
    _ = RCLike.re (S * cfc (abs : ℝ → ℝ) D).trace := htr_S.symm
    _ = RCLike.re (Q * (ρ - σ)).trace := htr_eq.symm
    _ ≤ ‖(Q * (ρ - σ)).trace‖ := RCLike.re_le_norm _
    _ ≤ schattenNorm 1 (Q * (ρ - σ)) := norm_trace_le_schattenNorm_one _
    _ = schattenNorm 1 (ρ - σ) := schattenNorm_unitary_mul 1 Qu (ρ - σ)

/-- **Upper bound on quantum fidelity** via Cauchy–Schwarz:
`F(ρ, σ) ≤ √(re Tr(ρ) * re Tr(σ))`. -/
theorem rootFidelity_le_sqrt_trace_mul {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ Real.sqrt (RCLike.re ρ.trace * RCLike.re σ.trace) := by
  have hsρ : (CFC.sqrt ρ).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hsσ : (CFC.sqrt σ).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hnρ : schattenNorm 2 (CFC.sqrt ρ) ^ 2 = RCLike.re ρ.trace := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hsρ.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  have hnσ : schattenNorm 2 (CFC.sqrt σ) ^ 2 = RCLike.re σ.trace := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hsσ.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  have h1 := schattenNorm_mul_le (𝕜 := 𝕜) (p := 2) (q := 2) (r := 1)
    two_pos two_pos one_pos (by norm_num) (CFC.sqrt ρ) (CFC.sqrt σ)
  rw [← rootFidelity_def] at h1
  have h2 : schattenNorm 2 (CFC.sqrt ρ) = Real.sqrt (RCLike.re ρ.trace) := by
    rw [← hnρ, Real.sqrt_sq (schattenNorm_nonneg 2 _)]
  have h3 : schattenNorm 2 (CFC.sqrt σ) = Real.sqrt (RCLike.re σ.trace) := by
    rw [← hnσ, Real.sqrt_sq (schattenNorm_nonneg 2 _)]
  rwa [h2, h3, ← Real.sqrt_mul hρ.re_trace_nonneg] at h1

/-- For subnormalized density matrices, `rootFidelity ρ σ ≤ 1`. -/
theorem IsSubnormalizedDensity.rootFidelity_le_one {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsSubnormalizedDensity) (hσ : σ.IsSubnormalizedDensity) :
    rootFidelity ρ σ ≤ 1 := by
  calc rootFidelity ρ σ
      ≤ Real.sqrt (RCLike.re ρ.trace * RCLike.re σ.trace) :=
        rootFidelity_le_sqrt_trace_mul hρ.posSemidef hσ.posSemidef
    _ ≤ Real.sqrt (1 * 1) :=
        Real.sqrt_le_sqrt (mul_le_mul hρ.re_trace_le_one hσ.re_trace_le_one
          hσ.re_trace_nonneg zero_le_one)
    _ = 1 := by simp

/-- **Fuchs–van de Graaf lower inequality** for general positive semidefinite matrices:
`(re Tr ρ + re Tr σ) / 2 - F(ρ, σ) ≤ (1 / 2) * ‖ρ - σ‖₁`. -/
theorem le_fidelity_tracedist {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (RCLike.re ρ.trace + RCLike.re σ.trace) / 2 - rootFidelity ρ σ ≤
      (1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) := by
  let A := CFC.sqrt ρ
  let B := CFC.sqrt σ
  have hsA : A.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hsB : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hsq : schattenNorm 2 (A - B) ^ 2 =
      RCLike.re ρ.trace + RCLike.re σ.trace - 2 * RCLike.re (A * B).trace := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
      (hsA.isHermitian.sub hsB.isHermitian).eq]
    have hexp : (A - B) * (A - B) = ρ + σ - (A * B + B * A) := by
      have hAA : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
      have hBB : B * B = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
      simp only [Matrix.mul_sub, Matrix.sub_mul, hAA, hBB]; abel
    rw [hexp, trace_sub, trace_add, trace_add, trace_mul_comm B A, map_sub, map_add, map_add]
    ring
  have htrF : RCLike.re (A * B).trace ≤ rootFidelity ρ σ := by
    calc RCLike.re (A * B).trace ≤ ‖(A * B).trace‖ := RCLike.re_le_norm _
      _ ≤ schattenNorm 1 (A * B) := norm_trace_le_schattenNorm_one _
      _ = rootFidelity ρ σ := by rw [rootFidelity_def]
  have hps := powers_stormer_ineq hρ hσ
  linarith

/-- **Fuchs–van de Graaf upper inequality** for general positive semidefinite matrices:
`(1 / 2) * ‖ρ - σ‖₁ ≤ √(((re Tr ρ + re Tr σ) / 2)^2 - F(ρ, σ)^2)`. -/
theorem fidelity_tracedist_le {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ≤
      Real.sqrt (((RCLike.re ρ.trace + RCLike.re σ.trace) / 2) ^ 2 -
        rootFidelity ρ σ ^ 2) := by
  obtain ⟨W, hW⟩ := exists_unitary_re_trace_sqrt_mul_eq_rootFidelity ρ σ
  let X : Matrix m m 𝕜 := CFC.sqrt ρ
  let Y : Matrix m m 𝕜 := CFC.sqrt σ * (W : Matrix m m 𝕜)
  have hsρ : X.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hsσ : (CFC.sqrt σ).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hXX : X * Xᴴ = ρ := by
    rw [hsρ.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hWW : (W : Matrix m m 𝕜) * (W : Matrix m m 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp W.2
  have hYY : Y * Yᴴ = σ := by
    dsimp only [Y]
    rw [conjTranspose_mul, hsσ.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (W : Matrix m m 𝕜) (W : Matrix m m 𝕜)ᴴ, hWW, Matrix.one_mul]
    exact CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have hdiff : ρ - σ = (1 / 2 : 𝕜) • ((X - Y) * (X + Y)ᴴ + (X + Y) * (X - Y)ᴴ) := by
    have h2 : (X - Y) * (X + Y)ᴴ + (X + Y) * (X - Y)ᴴ = (2 : 𝕜) • (ρ - σ) := by
      simp only [conjTranspose_sub, conjTranspose_add, Matrix.mul_add, Matrix.mul_sub,
        Matrix.add_mul, Matrix.sub_mul, hXX, hYY]
      rw [two_smul]
      abel
    rw [h2, smul_smul, show (1 / 2 : 𝕜) * 2 = 1 by norm_num, one_smul]
  have h1 : schattenNorm 1 (ρ - σ) ≤ schattenNorm 2 (X - Y) * schattenNorm 2 (X + Y) := by
    rw [hdiff, schattenNorm_smul one_pos]
    have hhalf : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by
      have : (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) := by push_cast; rfl
      rw [this, RCLike.norm_ofReal, abs_of_pos (by norm_num)]
    rw [hhalf]
    have htri := schattenNorm_add_le (le_refl (1 : ℝ)) ((X - Y) * (X + Y)ᴴ) ((X + Y) * (X - Y)ᴴ)
    have hmul1 := schattenNorm_mul_le (𝕜 := 𝕜) (p := 2) (q := 2) (r := 1)
      two_pos two_pos one_pos (by norm_num) (X - Y) (X + Y)ᴴ
    have hmul2 := schattenNorm_mul_le (𝕜 := 𝕜) (p := 2) (q := 2) (r := 1)
      two_pos two_pos one_pos (by norm_num) (X + Y) (X - Y)ᴴ
    rw [schattenNorm_conjTranspose two_pos] at hmul1 hmul2
    linarith
  have htrX : RCLike.re (Xᴴ * X).trace = RCLike.re ρ.trace := by rw [trace_mul_comm, hXX]
  have htrY : RCLike.re (Yᴴ * Y).trace = RCLike.re σ.trace := by rw [trace_mul_comm, hYY]
  have htrXY : RCLike.re (Xᴴ * Y).trace = rootFidelity ρ σ := by
    dsimp only [X, Y]; rw [hsρ.isHermitian.eq, ← Matrix.mul_assoc]; exact hW
  have htrYX : RCLike.re (Yᴴ * X).trace = rootFidelity ρ σ := by
    rw [← conjTranspose_conjTranspose (Yᴴ * X), conjTranspose_mul, conjTranspose_conjTranspose,
      trace_conjTranspose, RCLike.star_def, RCLike.conj_re, htrXY]
  have hn_sub : schattenNorm 2 (X - Y) ^ 2 =
      RCLike.re ρ.trace + RCLike.re σ.trace - 2 * rootFidelity ρ σ := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, map_sub, map_sub, map_sub,
      htrX, htrY, htrXY, htrYX]
    ring
  have hn_add : schattenNorm 2 (X + Y) ^ 2 =
      RCLike.re ρ.trace + RCLike.re σ.trace + 2 * rootFidelity ρ σ := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, conjTranspose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add, map_add, map_add, map_add,
      htrX, htrY, htrXY, htrYX]
    ring
  have hsq : ((1 / 2 : ℝ) * schattenNorm 1 (ρ - σ)) ^ 2 ≤
      ((RCLike.re ρ.trace + RCLike.re σ.trace) / 2) ^ 2 - rootFidelity ρ σ ^ 2 := by
    calc ((1 / 2 : ℝ) * schattenNorm 1 (ρ - σ)) ^ 2
        ≤ ((1 / 2 : ℝ) * (schattenNorm 2 (X - Y) * schattenNorm 2 (X + Y))) ^ 2 := by
          gcongr; exact mul_nonneg (by norm_num) (schattenNorm_nonneg 1 _)
      _ = (1 / 4 : ℝ) * (schattenNorm 2 (X - Y) ^ 2 * schattenNorm 2 (X + Y) ^ 2) := by ring
      _ = ((RCLike.re ρ.trace + RCLike.re σ.trace) / 2) ^ 2 - rootFidelity ρ σ ^ 2 := by
          rw [hn_sub, hn_add]; ring
  exact Real.le_sqrt_of_sq_le hsq

/-- **Fuchs–van de Graaf inequalities** (lower bound) for normalized density matrices:
`1 - F(ρ, σ) ≤ (1 / 2) * ‖ρ - σ‖₁`. -/
theorem IsDensityMatrix.le_fidelity_tracedist {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    1 - rootFidelity ρ σ ≤ (1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) := by
  have h := Matrix.le_fidelity_tracedist hρ.posSemidef hσ.posSemidef
  rwa [hρ.re_trace, hσ.re_trace, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h

/-- **Fuchs–van de Graaf upper bound** for subnormalized density matrices:
`(1 / 2) * ‖ρ - σ‖₁ ≤ √(1 - F(ρ, σ)^2)`. -/
theorem IsSubnormalizedDensity.fidelity_tracedist_le {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsSubnormalizedDensity) (hσ : σ.IsSubnormalizedDensity) :
    (1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ≤ Real.sqrt (1 - rootFidelity ρ σ ^ 2) := by
  have h := Matrix.fidelity_tracedist_le hρ.posSemidef hσ.posSemidef
  have havg : (RCLike.re ρ.trace + RCLike.re σ.trace) / 2 ≤ 1 := by
    linarith [hρ.re_trace_le_one, hσ.re_trace_le_one]
  have havg0 : 0 ≤ (RCLike.re ρ.trace + RCLike.re σ.trace) / 2 := by
    linarith [hρ.re_trace_nonneg, hσ.re_trace_nonneg]
  refine h.trans (Real.sqrt_le_sqrt ?_)
  have hsq : ((RCLike.re ρ.trace + RCLike.re σ.trace) / 2) ^ 2 ≤ 1 := by nlinarith
  linarith

/-- **Fuchs–van de Graaf upper bound** for normalized density matrices:
`(1 / 2) * ‖ρ - σ‖₁ ≤ √(1 - F(ρ, σ)^2)`. -/
theorem IsDensityMatrix.fidelity_tracedist_le {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (1 / 2 : ℝ) * schattenNorm 1 (ρ - σ) ≤ Real.sqrt (1 - rootFidelity ρ σ ^ 2) :=
  hρ.isSubnormalizedDensity.fidelity_tracedist_le hσ.isSubnormalizedDensity

private lemma rootFidelity_kraus_ge {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (K : ι → Matrix n m 𝕜) (hsumK : (∑ s : ι, (K s)ᴴ * K s) = 1)
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity A B ≤
      rootFidelity (∑ s : ι, K s * A * (K s)ᴴ) (∑ s : ι, K s * B * (K s)ᴴ) := by
  classical
  obtain ⟨W, hW⟩ := exists_unitary_re_trace_sqrt_mul_eq_rootFidelity A B
  have hWW : (W : Matrix m m 𝕜) * (W : Matrix m m 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp W.2
  let A_f : ι → Matrix n m 𝕜 := fun s ↦ K s * CFC.sqrt A
  let B_f : ι → Matrix n m 𝕜 := fun s ↦ K s * (CFC.sqrt B * (W : Matrix m m 𝕜))
  let X : Matrix n (ι × m) 𝕜 := Matrix.of fun i p ↦ A_f p.1 i p.2
  let Y : Matrix n (ι × m) 𝕜 := Matrix.of fun i p ↦ B_f p.1 i p.2
  have hsA : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsB : (CFC.sqrt B).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hX : X * Xᴴ = ∑ s : ι, K s * A * (K s)ᴴ := by
    rw [stacked_mul_conjTranspose A_f]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [conjTranspose_mul, hsA.isHermitian.eq, Matrix.mul_assoc (K s),
      ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.nonneg,
      Matrix.mul_assoc]
  have hY : Y * Yᴴ = ∑ s : ι, K s * B * (K s)ᴴ := by
    rw [stacked_mul_conjTranspose B_f]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [conjTranspose_mul, conjTranspose_mul, hsB.isHermitian.eq, Matrix.mul_assoc (K s),
      Matrix.mul_assoc (CFC.sqrt B), Matrix.mul_assoc (W : Matrix m m 𝕜)ᴴ,
      ← Matrix.mul_assoc (W : Matrix m m 𝕜) (W : Matrix m m 𝕜)ᴴ,
      hWW, Matrix.one_mul, ← Matrix.mul_assoc (CFC.sqrt B) (CFC.sqrt B),
      CFC.sqrt_mul_sqrt_self B hB.nonneg, Matrix.mul_assoc]
  have hXY : (Xᴴ * Y).trace = (CFC.sqrt A * CFC.sqrt B * (W : Matrix m m 𝕜)).trace := by
    rw [stacked_conjTranspose_mul_trace A_f B_f]
    have hterm (s : ι) : ((A_f s)ᴴ * B_f s).trace =
        (CFC.sqrt A * ((K s)ᴴ * K s) * (CFC.sqrt B * (W : Matrix m m 𝕜))).trace := by
      dsimp only [A_f, B_f]
      rw [conjTranspose_mul, hsA.isHermitian.eq]
      simp only [Matrix.mul_assoc]
    simp_rw [hterm, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hsumK, Matrix.mul_one,
      Matrix.mul_assoc]
  have hA' : (∑ s : ι, K s * A * (K s)ᴴ).PosSemidef :=
    posSemidef_sum Finset.univ fun s _ ↦ hA.mul_mul_conjTranspose_same (K s)
  have hB' : (∑ s : ι, K s * B * (K s)ᴴ).PosSemidef :=
    posSemidef_sum Finset.univ fun s _ ↦ hB.mul_mul_conjTranspose_same (K s)
  have huhl := uhlmann_overlap_le_rootFidelity hA' hB' hX hY
  rw [hXY] at huhl
  calc rootFidelity A B
      = RCLike.re (CFC.sqrt A * CFC.sqrt B * (W : Matrix m m 𝕜)).trace := hW.symm
    _ ≤ ‖(CFC.sqrt A * CFC.sqrt B * (W : Matrix m m 𝕜)).trace‖ := RCLike.re_le_norm _
    _ ≤ _ := huhl

private lemma isTracePreserving_sum_kraus_eq_one {n : Type*} [Fintype n]
    {φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ}
    (hφ : QuantumInformation.IsTracePreserving φ.toLinearMap)
    {K : (m × n) → CStarMatrix n m ℂ}
    (hK : ∀ X, φ X = ∑ s, K s * X * (K s).conjTranspose) :
    (∑ s, (CStarMatrix.ofMatrix.symm (K s))ᴴ * CStarMatrix.ofMatrix.symm (K s)) = 1 := by
  classical
  rw [Matrix.ext_iff_trace_mul_right]
  intro X
  let Km : (m × n) → Matrix n m ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (K s)
  have htr : ((∑ s, (Km s)ᴴ * Km s) * X).trace = (φ (CStarMatrix.ofMatrix X)).trace := by
    rw [Finset.sum_mul, trace_sum]
    change (∑ s, ((Km s)ᴴ * Km s * X).trace) =
      (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix X))).trace
    rw [hK (CStarMatrix.ofMatrix X), ofMatrix_symm_kraus K (CStarMatrix.ofMatrix X),
      Equiv.symm_apply_apply, trace_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_assoc (Km s)ᴴ (Km s) X, trace_mul_comm (Km s)ᴴ (Km s * X)]
  have hφX : CStarMatrix.trace (φ (CStarMatrix.ofMatrix X)) =
      CStarMatrix.trace (CStarMatrix.ofMatrix X) := hφ (CStarMatrix.ofMatrix X)
  change ((∑ s, (Km s)ᴴ * Km s) * X).trace = (1 * X).trace
  rw [htr, Matrix.one_mul]
  exact hφX

/-- **Data-processing inequality for quantum fidelity under CPTP maps**:
`rootFidelity A B ≤ rootFidelity (φ A) (φ B)`. -/
theorem rootFidelity_cp_map_ge {n : Type*} [Fintype n] [DecidableEq n]
    (φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ)
    (hφ : QuantumInformation.IsTracePreserving φ.toLinearMap)
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity A B ≤
      rootFidelity (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix A)))
        (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix B))) := by
  obtain ⟨K, hK⟩ := CompletelyPositiveMap.exists_schrodingerKraus φ
  let Km : (m × n) → Matrix n m ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (K s)
  have hKm (M : Matrix m m ℂ) :
      CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix M)) = ∑ s, Km s * M * (Km s)ᴴ := by
    rw [hK (CStarMatrix.ofMatrix M), ofMatrix_symm_kraus K (CStarMatrix.ofMatrix M),
      Equiv.symm_apply_apply]
  rw [hKm A, hKm B]
  exact rootFidelity_kraus_ge Km (isTracePreserving_sum_kraus_eq_one hφ hK) hA hB

/-- **Partial trace (right subsystem) monotonicity of quantum fidelity**:
`rootFidelity A B ≤ rootFidelity (partialTraceRight A) (partialTraceRight B)`. -/
theorem rootFidelity_partialTraceRight_ge {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] {A B : Matrix (p × q) (p × q) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity A B ≤ rootFidelity A.partialTraceRight B.partialTraceRight := by
  let K : q → Matrix p (p × q) 𝕜 := fun s ↦ Matrix.of fun i r ↦ if r = (i, s) then 1 else 0
  have hT (M : Matrix (p × q) (p × q) 𝕜) :
      (∑ s : q, K s * M * (K s)ᴴ) = M.partialTraceRight := by
    ext i j
    simp only [Matrix.sum_apply, partialTraceRight_apply, Matrix.mul_apply, conjTranspose_apply,
      K, of_apply, ite_mul, one_mul, zero_mul, apply_ite star, star_one, star_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsumK : (∑ s : q, (K s)ᴴ * K s) = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K, of_apply,
      Matrix.one_apply]
    rw [Finset.sum_comm, Fintype.sum_eq_single i₁ (fun y hy ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Prod.ext_iff, Ne.symm hy]),
      Fintype.sum_eq_single j₁ (fun s hs ↦ by simp [Prod.ext_iff, Ne.symm hs])]
    by_cases h : (i₁, j₁) = (i₂, j₂) <;> simp [h, eq_comm]
  rw [← hT A, ← hT B]
  exact rootFidelity_kraus_ge K hsumK hA hB

/-- **Partial trace (left subsystem) monotonicity of quantum fidelity**:
`rootFidelity A B ≤ rootFidelity (partialTraceLeft A) (partialTraceLeft B)`. -/
theorem rootFidelity_partialTraceLeft_ge {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] {A B : Matrix (p × q) (p × q) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity A B ≤ rootFidelity A.partialTraceLeft B.partialTraceLeft := by
  let L : p → Matrix q (p × q) 𝕜 := fun s ↦ Matrix.of fun j r ↦ if r = (s, j) then 1 else 0
  have hL (M : Matrix (p × q) (p × q) 𝕜) :
      (∑ s : p, L s * M * (L s)ᴴ) = M.partialTraceLeft := by
    ext i j
    simp only [Matrix.sum_apply, partialTraceLeft_apply, Matrix.mul_apply, conjTranspose_apply,
      L, of_apply, ite_mul, one_mul, zero_mul, apply_ite star, star_one, star_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsumL : (∑ s : p, (L s)ᴴ * L s) = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, L, of_apply,
      Matrix.one_apply]
    rw [Fintype.sum_eq_single i₁ (fun y hy ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Prod.ext_iff, Ne.symm hy]),
      Fintype.sum_eq_single j₁ (fun s hs ↦ by simp [Prod.ext_iff, Ne.symm hs])]
    by_cases h : (i₁, j₁) = (i₂, j₂) <;> simp [h, eq_comm]
  rw [← hL A, ← hL B]
  exact rootFidelity_kraus_ge L hsumL hA hB

private lemma sqrtDiag_isHermitian_and_mul_self {σ : m → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    (diagonal fun i ↦ ((Real.sqrt (σ i) : ℝ) : ℂ)).IsHermitian ∧
      (diagonal fun i ↦ ((Real.sqrt (σ i) : ℝ) : ℂ)) *
        (diagonal fun i ↦ ((Real.sqrt (σ i) : ℝ) : ℂ)) = diagonal (fun i ↦ (σ i : ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun _ ↦ Complex.conj_ofReal _)
  · rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ by
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ i)])

private lemma re_trace_unitary_mul_diag_sq {U : unitaryGroup m ℂ} {σ : m → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) {M : Matrix m m ℂ} {V : unitaryGroup m ℂ}
    (hM : M = (U : Matrix m m ℂ) * diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix m m ℂ)ᴴ) :
    let sqrtDiag : Matrix m m ℂ := diagonal fun i ↦ ((Real.sqrt (σ i) : ℝ) : ℂ)
    RCLike.re (((U : Matrix m m ℂ) * sqrtDiag) * ((U : Matrix m m ℂ) * sqrtDiag)ᴴ).trace =
      schattenNorm 1 M := by
  intro sqrtDiag
  obtain ⟨hsqrtDiag_herm, hdiag⟩ := sqrtDiag_isHermitian_and_mul_self hσ
  have heq : (((U : Matrix m m ℂ) * sqrtDiag) * ((U : Matrix m m ℂ) * sqrtDiag)ᴴ).trace =
      (diagonal (fun i ↦ (σ i : ℂ))).trace := by
    calc (((U : Matrix m m ℂ) * sqrtDiag) * ((U : Matrix m m ℂ) * sqrtDiag)ᴴ).trace
        = ((U : Matrix m m ℂ) * (sqrtDiag * sqrtDiag) * (U : Matrix m m ℂ)ᴴ).trace := by
          simp only [conjTranspose_mul, sqrtDiag, hsqrtDiag_herm.eq, Matrix.mul_assoc]
      _ = ((U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) * (sqrtDiag * sqrtDiag)).trace := by
          rw [trace_mul_cycle, Matrix.mul_assoc]
      _ = (diagonal (fun i ↦ (σ i : ℂ))).trace := by
          rw [show (U : Matrix m m ℂ)ᴴ = star (U : Matrix m m ℂ) from rfl,
            Unitary.coe_star_mul_self U, Matrix.one_mul]; exact congrArg trace hdiag
  rw [heq, trace_diagonal, map_sum, PaperLib.Matrix.schattenNorm_one_of_unitary_svd hM hσ]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma schattenNorm_two_sq_stacked_kraus_le {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {Km : ι → Matrix n m ℂ} (W : Matrix n n ℂ) (hW : Wᴴ * W = 1)
    (F : Matrix m m ℂ)
    (hP_le : ∀ Z : Matrix m m ℂ, Z.PosSemidef →
      RCLike.re ((∑ s, (Km s)ᴴ * Km s) * Z).trace ≤ RCLike.re Z.trace) :
    schattenNorm 2 (Matrix.of fun i (p : ι × m) ↦ (W * Km p.1 * F) i p.2) ^ 2 ≤
      RCLike.re (F * Fᴴ).trace := by
  let A_f : ι → Matrix n m ℂ := fun s ↦ W * Km s * F
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, stacked_conjTranspose_mul_trace A_f A_f]
  have htr : (∑ s, ((A_f s)ᴴ * A_f s).trace) =
      ((∑ s, (Km s)ᴴ * Km s) * (F * Fᴴ)).trace := by
    rw [Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hm : (A_f s)ᴴ * A_f s = Fᴴ * ((Km s)ᴴ * Km s) * F := by
      dsimp only [A_f]
      rw [conjTranspose_mul (W * Km s) F, conjTranspose_mul W (Km s)]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W (Km s * F), hW, Matrix.one_mul]
    calc ((A_f s)ᴴ * A_f s).trace = (Fᴴ * ((Km s)ᴴ * Km s) * F).trace := by rw [hm]
      _ = (F * Fᴴ * ((Km s)ᴴ * Km s)).trace := by rw [trace_mul_comm _ F, ← Matrix.mul_assoc]
      _ = ((Km s)ᴴ * Km s * (F * Fᴴ)).trace := trace_mul_comm _ _
  rw [htr]
  exact hP_le (F * Fᴴ) (by simpa using posSemidef_conjTranspose_mul_self Fᴴ)

/-- **Trace-norm contractivity of trace-nonincreasing completely positive maps**:
if `φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ` satisfies `Re Tr(φ X) ≤ Re Tr(X)` for all
`X ≥ 0`, then `‖φ M‖₁ ≤ ‖M‖₁` for every matrix `M : Matrix m m ℂ`. -/
theorem schattenNorm_one_cp_map_le {n : Type*} [Fintype n] [DecidableEq n]
    (φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ)
    (hφ : ∀ X : CStarMatrix m m ℂ, 0 ≤ X →
      RCLike.re (CStarMatrix.trace (φ X)) ≤ RCLike.re (CStarMatrix.trace X))
    (M : Matrix m m ℂ) :
    schattenNorm 1 (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix M))) ≤
      schattenNorm 1 M := by
  obtain ⟨K, hK⟩ := CompletelyPositiveMap.exists_schrodingerKraus φ
  let Km : (m × n) → Matrix n m ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (K s)
  let P : Matrix m m ℂ := ∑ s, (Km s)ᴴ * Km s
  have hre_le (Z : Matrix m m ℂ) (hZ : Z.PosSemidef) :
      RCLike.re (P * Z).trace ≤ RCLike.re Z.trace := by
    have htr_le := hφ (CStarMatrix.ofMatrix Z) (CStarMatrix.nonneg_iff_posSemidef.mpr hZ)
    have hPZ : CStarMatrix.trace (φ (CStarMatrix.ofMatrix Z)) = (P * Z).trace := by
      change (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix Z))).trace = (P * Z).trace
      rw [hK (CStarMatrix.ofMatrix Z), ofMatrix_symm_kraus K (CStarMatrix.ofMatrix Z),
        Equiv.symm_apply_apply, trace_sum]
      dsimp only [P]
      rw [Finset.sum_mul, trace_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [trace_mul_comm (Km s * Z), ← Matrix.mul_assoc]
    simpa only [hPZ, CStarMatrix.trace_ofMatrix] using htr_le
  obtain ⟨U, V, σ, hσ, hM⟩ := PaperLib.Matrix.exists_unitary_svd M
  let N : Matrix n n ℂ := CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix M))
  obtain ⟨W₁, W₂, τ, hτ, hN⟩ := PaperLib.Matrix.exists_unitary_svd Nᴴ
  let W : unitaryGroup n ℂ := W₁ * star W₂
  have hWN : RCLike.re ((W : Matrix n n ℂ) * N).trace = schattenNorm 1 N := by
    have hN2 : Nᴴᴴ = N := conjTranspose_conjTranspose N
    rw [trace_mul_comm, show (N * (W : Matrix n n ℂ)).trace = (Nᴴᴴ * (W : Matrix n n ℂ)).trace by
        rw [hN2],
      PaperLib.Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_of_svd hτ hN,
      ← schattenNorm_conjTranspose one_pos, hN2]
  let sqrtDiag : Matrix m m ℂ := diagonal fun i ↦ ((Real.sqrt (σ i) : ℝ) : ℂ)
  obtain ⟨hsqrtDiag_herm, hdiag⟩ := sqrtDiag_isHermitian_and_mul_self hσ
  let A : Matrix m m ℂ := (U : Matrix m m ℂ) * sqrtDiag
  let B : Matrix m m ℂ := (V : Matrix m m ℂ) * sqrtDiag
  have hAB : A * Bᴴ = M := by
    calc A * Bᴴ = (U : Matrix m m ℂ) * (sqrtDiag * sqrtDiag) * (V : Matrix m m ℂ)ᴴ := by
          simp only [A, B, conjTranspose_mul, sqrtDiag, hsqrtDiag_herm.eq, Matrix.mul_assoc]
      _ = (U : Matrix m m ℂ) * diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix m m ℂ)ᴴ := by rw [hdiag]
      _ = M := hM.symm
  have htrAA : RCLike.re (A * Aᴴ).trace = schattenNorm 1 M := re_trace_unitary_mul_diag_sq hσ hM
  have hM_conj : Mᴴ = (V : Matrix m m ℂ) * diagonal (fun i ↦ (σ i : ℂ)) * (U : Matrix m m ℂ)ᴴ := by
    conv_lhs => rw [hM]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc (V : Matrix m m ℂ)]
    congr 2
    ext i j
    by_cases h : j = i <;> simp [h, Ne.symm]
  have htrBB : RCLike.re (B * Bᴴ).trace = schattenNorm 1 M := by
    rw [← schattenNorm_conjTranspose one_pos M]
    exact re_trace_unitary_mul_diag_sq hσ hM_conj
  let A_f : (m × n) → Matrix n m ℂ := fun s ↦ (W : Matrix n n ℂ)ᴴ * Km s * B
  let B_f : (m × n) → Matrix n m ℂ := fun s ↦ (1 : Matrix n n ℂ) * Km s * A
  let X : Matrix n ((m × n) × m) ℂ := Matrix.of fun i p ↦ A_f p.1 i p.2
  let Y : Matrix n ((m × n) × m) ℂ := Matrix.of fun i p ↦ B_f p.1 i p.2
  have hXY : (Xᴴ * Y).trace = ((W : Matrix n n ℂ) * N).trace := by
    have hN_eq : N = ∑ s, Km s * M * (Km s)ᴴ := by
      dsimp only [N]
      rw [hK (CStarMatrix.ofMatrix M), ofMatrix_symm_kraus K (CStarMatrix.ofMatrix M),
        Equiv.symm_apply_apply]
    rw [hN_eq, Finset.mul_sum, trace_sum, stacked_conjTranspose_mul_trace A_f B_f]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hm : (A_f s)ᴴ * B_f s = Bᴴ * (Km s)ᴴ * (W : Matrix n n ℂ) * Km s * A := by
      dsimp only [A_f, B_f]
      simp only [Matrix.one_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hm]
    calc (Bᴴ * (Km s)ᴴ * (W : Matrix n n ℂ) * Km s * A).trace
        = (A * (Bᴴ * (Km s)ᴴ * (W : Matrix n n ℂ) * Km s)).trace := trace_mul_comm _ _
      _ = (M * ((Km s)ᴴ * (W : Matrix n n ℂ) * Km s)).trace := by
          rw [← hAB]; simp only [Matrix.mul_assoc]
      _ = ((Km s)ᴴ * ((W : Matrix n n ℂ) * Km s * M)).trace := by
          rw [trace_mul_comm M]; simp only [Matrix.mul_assoc]
      _ = ((W : Matrix n n ℂ) * (Km s * M * (Km s)ᴴ)).trace := by
          rw [trace_mul_comm (Km s)ᴴ]; simp only [Matrix.mul_assoc]
  have hWW : ((W : Matrix n n ℂ)ᴴ)ᴴ * (W : Matrix n n ℂ)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp W.2
  have hnX : schattenNorm 2 X ^ 2 ≤ schattenNorm 1 M :=
    htrBB ▸ schattenNorm_two_sq_stacked_kraus_le (W : Matrix n n ℂ)ᴴ hWW B hre_le
  have hnY : schattenNorm 2 Y ^ 2 ≤ schattenNorm 1 M :=
    htrAA ▸ schattenNorm_two_sq_stacked_kraus_le (1 : Matrix n n ℂ) (by simp) A hre_le
  have hcs := schattenNorm_mul_le (𝕜 := ℂ) (p := 2) (q := 2) (r := 1)
    two_pos two_pos one_pos (by norm_num) Xᴴ Y
  rw [schattenNorm_conjTranspose two_pos] at hcs
  calc schattenNorm 1 N
      = RCLike.re ((W : Matrix n n ℂ) * N).trace := hWN.symm
    _ ≤ ‖((W : Matrix n n ℂ) * N).trace‖ := RCLike.re_le_norm _
    _ = ‖(Xᴴ * Y).trace‖ := by rw [hXY]
    _ ≤ schattenNorm 1 (Xᴴ * Y) := norm_trace_le_schattenNorm_one _
    _ ≤ schattenNorm 2 X * schattenNorm 2 Y := hcs
    _ ≤ Real.sqrt (schattenNorm 1 M) * Real.sqrt (schattenNorm 1 M) :=
        mul_le_mul (Real.le_sqrt_of_sq_le hnX) (Real.le_sqrt_of_sq_le hnY)
          (schattenNorm_nonneg 2 _) (Real.sqrt_nonneg _)
    _ = schattenNorm 1 M := Real.mul_self_sqrt (schattenNorm_nonneg 1 M)

/-- Trace-norm contractivity of trace-preserving completely positive maps. -/
theorem schattenNorm_one_cp_map_le_of_isTracePreserving {n : Type*} [Fintype n] [DecidableEq n]
    (φ : CStarMatrix m m ℂ →CP CStarMatrix n n ℂ)
    (hφ : QuantumInformation.IsTracePreserving φ.toLinearMap) (M : Matrix m m ℂ) :
    schattenNorm 1 (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix M))) ≤
      schattenNorm 1 M :=
  schattenNorm_one_cp_map_le φ (fun X _ ↦ by
    rw [show CStarMatrix.trace (φ X) = CStarMatrix.trace X from hφ X]) M

end FidelityAndFuchsVanDeGraaf

end Matrix
