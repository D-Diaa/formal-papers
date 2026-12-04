/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.PositiveSpectralGap.Basic

import PaperLib.Analysis.Matrix.PositiveSpectralGap.Kronecker
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Loewner Pseudoinverse Characterization, Spectral Gap Bounds, and Separation Witnesses

Building on `PaperLib.Analysis.Matrix.PositiveSpectralGap.Basic` and
`PaperLib.Analysis.Matrix.PositiveSpectralGap.Kronecker`, this module develops Loewner-order
characterizations of the Hermitian Moore–Penrose pseudoinverse `Matrix.hermitianPseudoInverse`,
quadratic-form bounds on `(ker A)ᗮ` and via `Matrix.hermitianRangeProj`, same-kernel Loewner
monotonicity of `Matrix.lambdaMinPos`, two-sided Loewner sandwich inequalities for `Matrix.pinv`,
`Matrix.lambdaMinPos`, `‖·‖`, and `Matrix.posCondNum`, and explicit low-dimensional singular and
indefinite separation examples. All results are proved unconditionally under standard Lean axioms.

## Main results

All declarations below live in `namespace PaperLib.Matrix`:

* `PosSemidef.hermitianPseudoInverse_le_iff_ker_eq`,
  `PosSemidef.hermitianPseudoInverse_le_iff_range_eq`,
  `PosSemidef.pinv_le_pinv_of_ker_eq`,
  `PosSemidef.pinv_bounds_of_smul_le_of_le`: exact kernel and range equivalences for
  positive-semidefinite pseudoinverse Loewner antitonicity (`A ≤ B → (B⁺ ≤ A⁺ ↔ ker A = ker B ↔
  range A = range B)`) and two-sided Loewner sandwich bounds for `Matrix.pinv`.
* `PosSemidef.re_inner_hermitianPseudoInverse_le`,
  `PosSemidef.dotProduct_hermitianPseudoInverse_mulVec_le`,
  `PosSemidef.inv_opNorm_mul_norm_sq_le_re_inner_hermitianPseudoInverse`,
  `PosSemidef.inv_opNorm_mul_norm_sq_hermitianRangeProj_le_re_inner_hermitianPseudoInverse`:
  upper and lower quadratic-form bounds for `A⁺` on Euclidean space and `(ker A)ᗮ`, together with
  the unconditional range-projected lower bound via `A.hermitianRangeProj`.
* `PosSemidef.lambdaMinPos_le_of_le_of_ker_eq`,
  `PosSemidef.lambdaMinPos_bounds_of_smul_le_of_le`,
  `PosSemidef.l2_opNorm_bounds_of_smul_le_of_le`,
  `PosSemidef.posCondNum_bounds_of_smul_le_of_le`: same-kernel Loewner monotonicity
  of `Matrix.lambdaMinPos` and two-sided Loewner sandwich bounds for `lambdaMinPos`, `‖·‖`, and
  `Matrix.posCondNum`.
* `exists_singular_psd_spectralGap_fin_two`,
  `exists_singular_psd_posCondNum_gt_one_fin_three`,
  `exists_indefinite_lambdaMinPos_ne_minPosSingularValue_fin_two`,
  `exists_loewner_ker_ne_spectralGap_counterexample_fin_two`,
  `exists_singular_complex_psd_spectralGap_fin_two`: real and complex singular PSD
  examples (including Kronecker lifts), indefinite separation of `lambdaMinPos` from
  `minPosSingularValue`, and a Loewner kernel-change counterexample.

## References

* [M. Einsiedler and T. Ward, *Functional Analysis, Spectral Theory, and
  Applications*][EinsiedlerWard2017] (2017), Springer, Ch. 12, doi:10.1007/978-3-319-58540-6.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), Undergraduate Texts in Mathematics, Ch.
  7, ISBN 978-3-031-41025-3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Section 7.7.
* A. Albert, *Conditions for positive and nonnegative definiteness in terms of pseudoinverses*,
  SIAM J. Appl. Math. 17 (1969), no. 2, 434–440.

## Tags

Loewner order, Moore-Penrose pseudoinverse, positive spectral gap, condition number, Rayleigh bound
-/

public section

open Module InnerProductSpace
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix

private lemma ker_eigenvector_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {i : Fin (Fintype.card n)}
    (hi : hA.eigenvalues₀ i = 0) :
    (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace i ∈
      LinearMap.ker A.toEuclideanLin := by
  rw [LinearMap.mem_ker]
  have h1 := (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace i
  change A.toEuclideanLin _ = (hA.eigenvalues₀ i : 𝕜) • _ at h1
  rw [h1, hi, RCLike.ofReal_zero, zero_smul]

private lemma re_dotProduct_mulVec_le_of_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A B : Matrix n n 𝕜} (hle : A ≤ B) (v : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ A *ᵥ v) ≤ RCLike.re (star v ⬝ᵥ B *ᵥ v) := by
  have hq := (_root_.Matrix.le_iff.mp hle).re_dotProduct_nonneg v
  rwa [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hq

private lemma re_inner_toEuclideanLin_le_of_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hle : A ≤ B) (v : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 ≤ RCLike.re ⟪v, B.toEuclideanLin v⟫_𝕜 := by
  have heq (M : Matrix n n 𝕜) :
      RCLike.re (star v.ofLp ⬝ᵥ M *ᵥ v.ofLp) = RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜 := by
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
  simpa only [heq] using re_dotProduct_mulVec_le_of_le hle v.ofLp

/-! ### 1. Loewner Pseudoinverse Characterization and Spectral Gap Bounds -/

section LoewnerAndGapBounds

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Exact kernel equivalence for PSD pseudoinverse Loewner antitonicity**: for positive
semidefinite `A ≤ B`, `B.hermitianPseudoInverse ≤ A.hermitianPseudoInverse` holds if and only if
`LinearMap.ker A.toEuclideanLin = LinearMap.ker B.toEuclideanLin`. -/
theorem PosSemidef.hermitianPseudoInverse_le_iff_ker_eq {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hle : A ≤ B) :
    B.hermitianPseudoInverse ≤ A.hermitianPseudoInverse ↔
      LinearMap.ker A.toEuclideanLin = LinearMap.ker B.toEuclideanLin := by
  refine ⟨fun hpinv ↦ ?_, fun hker ↦ hA.hermitianPseudoInverse_le_of_ker_eq hB hle hker⟩
  refine le_antisymm ?_ (hA.ker_toEuclideanLin_le_of_le hle)
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  -- Step 1: Any `x ∈ ker A` also satisfies `A⁺ x = 0` because `A` and `A⁺` commute.
  have hxA : A *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
  have hAp_x : A.hermitianPseudoInverse *ᵥ x.ofLp = 0 := by
    have hcomm : A.hermitianPseudoInverse * A = A * A.hermitianPseudoInverse :=
      (commute_hermitianPseudoInverse A).symm.eq
    calc A.hermitianPseudoInverse *ᵥ x.ofLp
        = (A.hermitianPseudoInverse * A * A.hermitianPseudoInverse) *ᵥ x.ofLp := by
          rw [hermitianPseudoInverse_mul_self_mul]
      _ = (A.hermitianPseudoInverse * A.hermitianPseudoInverse * A) *ᵥ x.ofLp := by
          rw [_root_.Matrix.mul_assoc, ← hcomm, ← _root_.Matrix.mul_assoc]
      _ = 0 := by rw [← mulVec_mulVec, hxA, mulVec_zero]
  -- Step 2: Squeeze `0 ≤ Re ⟪x, B⁺ x⟫ ≤ Re ⟪x, A⁺ x⟫ = 0` via `B⁺ ≤ A⁺` and `B⁺ ≥ 0`.
  have hBp_psd := posSemidef_hermitianPseudoInverse hB
  have hre_A : RCLike.re (star x.ofLp ⬝ᵥ A.hermitianPseudoInverse *ᵥ x.ofLp) = 0 := by
    rw [hAp_x, dotProduct_zero, map_zero]
  have hre_B_le : RCLike.re (star x.ofLp ⬝ᵥ B.hermitianPseudoInverse *ᵥ x.ofLp) ≤
      RCLike.re (star x.ofLp ⬝ᵥ A.hermitianPseudoInverse *ᵥ x.ofLp) :=
    re_dotProduct_mulVec_le_of_le hpinv x.ofLp
  have hre_B0 : RCLike.re (star x.ofLp ⬝ᵥ B.hermitianPseudoInverse *ᵥ x.ofLp) = 0 :=
    le_antisymm (hre_B_le.trans_eq hre_A) (hBp_psd.re_dotProduct_nonneg x.ofLp)
  -- Step 3: Deduce `B⁺ x = 0`, hence `B x = B^2 (B⁺ x) = 0`.
  have hdot_B0 : star x.ofLp ⬝ᵥ B.hermitianPseudoInverse *ᵥ x.ofLp = 0 := by
    rw [← ofReal_re_star_dotProduct_hermitianPseudoInverse_mulVec, hre_B0, RCLike.ofReal_zero]
  have hBp_x := hBp_psd.dotProduct_mulVec_zero_iff.mp hdot_B0
  have hBx : B *ᵥ x.ofLp = 0 := by
    have hcomm : B.hermitianPseudoInverse * B = B * B.hermitianPseudoInverse :=
      (commute_hermitianPseudoInverse B).symm.eq
    calc B *ᵥ x.ofLp = (B * B.hermitianPseudoInverse * B) *ᵥ x.ofLp := by
          rw [mul_hermitianPseudoInverse_mul hB.isHermitian]
      _ = (B * B * B.hermitianPseudoInverse) *ᵥ x.ofLp := by
          rw [_root_.Matrix.mul_assoc, hcomm, ← _root_.Matrix.mul_assoc]
      _ = 0 := by rw [← mulVec_mulVec, hBp_x, mulVec_zero]
  exact WithLp.ofLp_injective 2 hBx

/-- **Exact range equivalence for PSD pseudoinverse Loewner antitonicity**: for positive
semidefinite `A ≤ B`, `B.hermitianPseudoInverse ≤ A.hermitianPseudoInverse` holds if and only if
`LinearMap.range A.toEuclideanLin = LinearMap.range B.toEuclideanLin`. -/
theorem PosSemidef.hermitianPseudoInverse_le_iff_range_eq {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hle : A ≤ B) :
    B.hermitianPseudoInverse ≤ A.hermitianPseudoInverse ↔
      LinearMap.range A.toEuclideanLin = LinearMap.range B.toEuclideanLin := by
  rw [PosSemidef.hermitianPseudoInverse_le_iff_ker_eq hA hB hle,
    hA.isHermitian.range_toEuclideanLin_eq_iff_ker_eq hB.isHermitian]

/-- Same-kernel Loewner antitonicity for `Matrix.pinv` on positive semidefinite matrices. -/
theorem PosSemidef.pinv_le_pinv_of_ker_eq {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hle : A ≤ B)
    (hker : LinearMap.ker A.toEuclideanLin = LinearMap.ker B.toEuclideanLin) : B.pinv ≤ A.pinv := by
  rw [hA.isHermitian.hermitianPseudoInverse_eq_pinv.symm,
    hB.isHermitian.hermitianPseudoInverse_eq_pinv.symm]
  exact hA.hermitianPseudoInverse_le_of_ker_eq hB hle hker

omit [DecidableEq n] in
/-- Two-sided Loewner sandwich bounds for `Matrix.pinv` on positive semidefinite matrices. -/
theorem PosSemidef.pinv_bounds_of_smul_le_of_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    C⁻¹ • A.pinv ≤ B.pinv ∧ B.pinv ≤ c⁻¹ • A.pinv := by
  classical
  rw [← hA.isHermitian.hermitianPseudoInverse_eq_pinv,
    ← hB.isHermitian.hermitianPseudoInverse_eq_pinv]
  exact hA.hermitianPseudoInverse_bounds_of_smul_le_of_le hB hc hC hlo hhi

/-- **Quadratic-form upper bound for `A⁺`**: for any positive semidefinite `A` and any
`x : EuclideanSpace 𝕜 n`, `RCLike.re ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜 ≤
(A.lambdaMinPos)⁻¹ * ‖x‖ ^ 2`. -/
theorem PosSemidef.re_inner_hermitianPseudoInverse_le {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜 ≤ (A.lambdaMinPos)⁻¹ * ‖x‖ ^ 2 := by
  have hcs := (RCLike.re_le_norm ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜).trans
    (norm_inner_le_norm _ _)
  have hact : ‖A.hermitianPseudoInverse.toEuclideanLin x‖ ≤ (A.lambdaMinPos)⁻¹ * ‖x‖ := by
    rw [← hA.l2_opNorm_hermitianPseudoInverse_eq_inv_lambdaMinPos]
    exact A.hermitianPseudoInverse.l2_opNorm_mulVec x
  calc RCLike.re ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜
      ≤ ‖x‖ * ‖A.hermitianPseudoInverse.toEuclideanLin x‖ := hcs
    _ ≤ ‖x‖ * ((A.lambdaMinPos)⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left hact (norm_nonneg x)
    _ = (A.lambdaMinPos)⁻¹ * ‖x‖ ^ 2 := by ring

/-- Real `dotProduct` upper bound for `A⁺`: `x ⬝ᵥ A.hermitianPseudoInverse *ᵥ x ≤
(A.lambdaMinPos)⁻¹ * (x ⬝ᵥ x)`. -/
theorem PosSemidef.dotProduct_hermitianPseudoInverse_mulVec_le {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ A.hermitianPseudoInverse *ᵥ x ≤ (A.lambdaMinPos)⁻¹ * (x ⬝ᵥ x) := by
  let xE : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hinner : RCLike.re ⟪xE, A.hermitianPseudoInverse.toEuclideanLin xE⟫_ℝ =
      x ⬝ᵥ A.hermitianPseudoInverse *ᵥ x := by
    simpa [xE, dotProduct, mul_comm] using inner_toEuclideanCLM A.hermitianPseudoInverse xE xE
  have hnorm : ‖xE‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [xE, dotProduct, Real.norm_eq_abs, sq]
  simpa only [hinner, hnorm] using PosSemidef.re_inner_hermitianPseudoInverse_le hA xE

/-- **Quadratic-form lower bound for `A⁺` on `(ker A)ᗮ`**: for any positive semidefinite `A` and
`x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ`,
`‖A‖⁻¹ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜`. -/
theorem PosSemidef.inv_opNorm_mul_norm_sq_le_re_inner_hermitianPseudoInverse {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {x : EuclideanSpace 𝕜 n} (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    ‖A‖⁻¹ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜 := by
  rcases eq_or_ne A 0 with rfl | hAne
  · have hx0 : x = 0 := by simpa using hx
    simp [hx0]
  · have hn : Nonempty n := by
      by_contra hne
      have : IsEmpty n := not_nonempty_iff.mp hne
      exact hAne (Subsingleton.elim A 0)
    -- Step 1: Expand `Re ⟪x, A⁺ x⟫` in an orthonormal eigenbasis `{b i}` of `A`.
    have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    have hsym_eq : RCLike.re ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜 =
        RCLike.re ⟪A.hermitianPseudoInverse.toEuclideanLin x, x⟫_𝕜 := by
      rw [← RCLike.conj_re, inner_conj_symm]
    have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
    have hAp_eig (i : Fin (Fintype.card n)) :
        A.hermitianPseudoInverse.toEuclideanLin (b i) =
          (((hA.isHermitian.eigenvalues₀ i)⁻¹ : ℝ) : 𝕜) • b i := by
      rw [hermitianPseudoInverse_def]
      exact hA.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ t⁻¹)
        (hT.apply_eigenvectorBasis finrank_euclideanSpace i)
    have hterm (c : ℝ) (z : 𝕜) :
        RCLike.re ((starRingEnd 𝕜) (z * (c : 𝕜)) * z) = c * ‖z‖ ^ 2 := by
      have h1 : (starRingEnd 𝕜) (z * (c : 𝕜)) * z = (c : 𝕜) * (starRingEnd 𝕜 z * z) := by
        rw [map_mul, RCLike.conj_ofReal]; ring
      rw [h1, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, RCLike.ofReal_re]
    have hquad : RCLike.re ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜 =
        ∑ i : Fin (Fintype.card n), (hA.isHermitian.eigenvalues₀ i)⁻¹ * ‖b.repr x i‖ ^ 2 := by
      rw [hsym_eq]; conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]; simp_rw [map_smul, hAp_eig, smul_smul]; rw [b.orthonormal.inner_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [b.repr_apply_apply, hterm]
    -- Step 2: Drop zero modes via `x ∈ (ker A)ᗮ` and bound positive eigenvalues by `‖A‖`.
    rw [hquad, ← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : hA.isHermitian.eigenvalues₀ i = 0
    · have hbi0 : b.repr x i = 0 := by
        rw [b.repr_apply_apply]
        exact (Submodule.mem_orthogonal _ _).mp hx (b i) (ker_eigenvector_zero hA.isHermitian hi)
      simp [hbi0]
    · have hpos : 0 < hA.isHermitian.eigenvalues₀ i :=
        lt_of_le_of_ne (hA.eigenvalues₀_nonneg i) (Ne.symm hi)
      have hle_norm : hA.isHermitian.eigenvalues₀ i ≤ ‖A‖ := by
        rw [hA.l2_opNorm_eq_eigenvalues₀_zero]
        exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le i)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle_norm) (sq_nonneg _)

/-- **Unconditional range-projected lower bound for `A⁺`**: for any positive semidefinite `A`
and any `x : EuclideanSpace 𝕜 n`,
`‖A‖⁻¹ * ‖A.hermitianRangeProj.toEuclideanLin x‖ ^ 2 ≤
RCLike.re ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜`. -/
theorem PosSemidef.inv_opNorm_mul_norm_sq_hermitianRangeProj_le_re_inner_hermitianPseudoInverse
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (x : EuclideanSpace 𝕜 n) :
    ‖A‖⁻¹ * ‖A.hermitianRangeProj.toEuclideanLin x‖ ^ 2 ≤
      RCLike.re ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜 := by
  let px := A.hermitianRangeProj.toEuclideanLin x
  -- Step 1: Verify `px ∈ (ker A)ᗮ` from `px ∈ range A`.
  have hpx_range : px ∈ LinearMap.range A.toEuclideanLin := by
    rw [← toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA.isHermitian]
    change A.hermitianRangeProj.toEuclideanLin (A.hermitianRangeProj.toEuclideanLin x) = _
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hermitianRangeProj_mul_self]
  have hpx_orth : px ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro y hy; obtain ⟨z, hz⟩ := hpx_range
    rw [← hz, ← (isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian) y z,
      LinearMap.mem_ker.mp hy, inner_zero_left]
  -- Step 2: Reduce `⟪x, A⁺ x⟫` to `⟪px, A⁺ px⟫` using `A⁺ (x - px) = 0`.
  have hAp_px : A.hermitianPseudoInverse.toEuclideanLin px =
      A.hermitianPseudoInverse.toEuclideanLin x := by
    change A.hermitianPseudoInverse.toEuclideanLin (A.hermitianRangeProj.toEuclideanLin x) = _
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hermitianRangeProj_def,
      ← _root_.Matrix.mul_assoc, hermitianPseudoInverse_mul_self_mul]
  have hsym_p :=
    isSymmetric_toEuclideanLin_iff.mpr (posSemidef_hermitianPseudoInverse hA).isHermitian
  have hsub : A.hermitianPseudoInverse.toEuclideanLin (x - px) = 0 := by
    rw [map_sub, hAp_px, sub_self]
  have horth_inner : ⟪x - px, A.hermitianPseudoInverse.toEuclideanLin px⟫_𝕜 = 0 := by
    rw [← hsym_p (x - px) px, hsub, inner_zero_left]
  have hinner_eq : ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜 =
      ⟪px, A.hermitianPseudoInverse.toEuclideanLin px⟫_𝕜 := by
    calc ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_𝕜
        = ⟪(x - px) + px, A.hermitianPseudoInverse.toEuclideanLin ((x - px) + px)⟫_𝕜 := by
          rw [sub_add_cancel]
      _ = ⟪(x - px) + px, A.hermitianPseudoInverse.toEuclideanLin px⟫_𝕜 := by
          rw [map_add, hsub, zero_add]
      _ = ⟪px, A.hermitianPseudoInverse.toEuclideanLin px⟫_𝕜 := by
          rw [inner_add_left, horth_inner, zero_add]
  rw [hinner_eq]
  exact PosSemidef.inv_opNorm_mul_norm_sq_le_re_inner_hermitianPseudoInverse hA hpx_orth

/-- **Same-kernel Loewner monotonicity of `lambdaMinPos`**: if `0 ≤ A ≤ B` and
`ker A.toEuclideanLin = ker B.toEuclideanLin`, then `A.lambdaMinPos ≤ B.lambdaMinPos`. -/
theorem PosSemidef.lambdaMinPos_le_of_le_of_ker_eq {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hle : A ≤ B)
    (hker : LinearMap.ker A.toEuclideanLin = LinearMap.ker B.toEuclideanLin) :
    A.lambdaMinPos ≤ B.lambdaMinPos := by
  rcases eq_or_ne A 0 with rfl | hAne
  · simp [lambdaMinPos_nonneg]
  · have hBne : B ≠ 0 := fun h0 ↦ hAne (le_antisymm (h0 ▸ hle) hA.nonneg)
    obtain ⟨v, hv_orth, hv_norm, _, hv_inner⟩ :=
      hB.isHermitian.exists_unit_eigenvector_lambdaMinPos (hB.lambdaMinPos_pos_iff.mpr hBne)
    have hlow := hA.lambdaMinPos_mul_norm_sq_le_re_inner (by rwa [hker])
    rw [hv_norm, one_pow, mul_one] at hlow
    exact hlow.trans ((re_inner_toEuclideanLin_le_of_le hle v).trans_eq hv_inner)

/-- Two-sided Loewner sandwich bounds for `Matrix.lambdaMinPos`: if `c • A ≤ B ≤ C • A` with
`0 < c`, `0 < C`, and `A.PosSemidef`, then
`c * A.lambdaMinPos ≤ B.lambdaMinPos ≤ C * A.lambdaMinPos`. -/
theorem PosSemidef.lambdaMinPos_bounds_of_smul_le_of_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    c * A.lambdaMinPos ≤ B.lambdaMinPos ∧ B.lambdaMinPos ≤ C * A.lambdaMinPos := by
  have hker := ker_toEuclideanLin_eq_of_smul_le_of_le hc hC hlo hhi
  have hker_smul (t : ℝ) (ht : t ≠ 0) :
      LinearMap.ker (t • A).toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
    ext x
    have hlin : (t • A).toEuclideanLin = (t : 𝕜) • A.toEuclideanLin := by
      ext y i; simp [toLpLin_apply, _root_.Matrix.smul_mulVec]
    have ht' : (t : 𝕜) ≠ 0 := by exact_mod_cast ht
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hlin, LinearMap.smul_apply, smul_eq_zero,
      or_iff_right ht']
  have hlo' := PosSemidef.lambdaMinPos_le_of_le_of_ker_eq (hA.smul hc.le) hB hlo
    ((hker_smul c hc.ne').trans hker.symm)
  have hhi' := PosSemidef.lambdaMinPos_le_of_le_of_ker_eq hB (hA.smul hC.le) hhi
    (hker.trans (hker_smul C hC.ne').symm)
  rw [lambdaMinPos_smul_of_nonneg hc.le] at hlo'
  rw [lambdaMinPos_smul_of_nonneg hC.le] at hhi'
  exact ⟨hlo', hhi'⟩

/-- Two-sided Loewner sandwich bounds for the Euclidean spectral norm `‖·‖` of PSD matrices:
if `c • A ≤ B ≤ C • A` (`0 ≤ c`, `0 ≤ C`, `A.PosSemidef`, `B.PosSemidef`), then
`c * ‖A‖ ≤ ‖B‖ ≤ C * ‖A‖`. -/
theorem PosSemidef.l2_opNorm_bounds_of_smul_le_of_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    c * ‖A‖ ≤ ‖B‖ ∧ ‖B‖ ≤ C * ‖A‖ := by
  have hle_norm : ∀ {X Y : Matrix n n 𝕜}, X.PosSemidef → Y.PosSemidef → X ≤ Y → ‖X‖ ≤ ‖Y‖ := by
    intro X Y hX hY hXY
    rcases isEmpty_or_nonempty n with _ | _
    · simp [Subsingleton.elim X 0, Subsingleton.elim Y 0]
    · rw [hX.l2_opNorm_eq_maxEigenvalue, hY.l2_opNorm_eq_maxEigenvalue]
      obtain ⟨i, hi⟩ := hX.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      let v := hX.isHermitian.eigenvectorBasis i
      have hv1 : ‖v‖ = 1 := hX.isHermitian.eigenvectorBasis.norm_eq_one i
      have hvX : RCLike.re ⟪v, X.toEuclideanLin v⟫_𝕜 = hX.isHermitian.maxEigenvalue := by
        rw [hX.isHermitian.toEuclideanLin_eigenvectorBasis, hi, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hv1]; simp
      have hvY := hY.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v
      rw [hv1, one_pow, mul_one] at hvY
      exact hvX.symm.trans_le ((re_inner_toEuclideanLin_le_of_le hXY v).trans hvY)
  have hnorm_smul (t : ℝ) (ht : 0 ≤ t) : ‖t • A‖ = t * ‖A‖ := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) t A, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht]
  exact ⟨hnorm_smul c hc ▸ hle_norm (hA.smul hc) hB hlo,
    hnorm_smul C hC ▸ hle_norm hB (hA.smul hC) hhi⟩

/-- Two-sided Loewner sandwich bounds for `Matrix.posCondNum`: if `c • A ≤ B ≤ C • A` with
`0 < c`, `0 < C`, and `A, B` positive semidefinite, then
`(c / C) * A.posCondNum ≤ B.posCondNum ≤ (C / c) * A.posCondNum`. -/
theorem PosSemidef.posCondNum_bounds_of_smul_le_of_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    (c / C) * A.posCondNum ≤ B.posCondNum ∧ B.posCondNum ≤ (C / c) * A.posCondNum := by
  rcases eq_or_ne A 0 with rfl | hAne
  · have hB0 : B = 0 := le_antisymm (by simpa using hhi) hB.nonneg
    subst hB0; simp
  · have hBne : B ≠ 0 := fun h0 ↦ hAne <| by
      have hCA : (c • A) = 0 := le_antisymm (h0 ▸ hlo) (hA.smul hc.le).nonneg
      simpa [hc.ne'] using hCA
    have hA_gap := hA.lambdaMinPos_pos_iff.mpr hAne
    have hB_gap := hB.lambdaMinPos_pos_iff.mpr hBne
    obtain ⟨hgap_lo, hgap_hi⟩ :=
      PosSemidef.lambdaMinPos_bounds_of_smul_le_of_le hA hB hc hC hlo hhi
    obtain ⟨hnorm_lo, hnorm_hi⟩ :=
      PosSemidef.l2_opNorm_bounds_of_smul_le_of_le hA hB hc.le hC.le hlo hhi
    rw [posCondNum_def, posCondNum_def]
    refine ⟨?_, ?_⟩
    · calc (c / C) * (‖A‖ / A.lambdaMinPos) = (c * ‖A‖) / (C * A.lambdaMinPos) := by ring
        _ ≤ ‖B‖ / B.lambdaMinPos := div_le_div₀ (norm_nonneg B) hnorm_lo hB_gap hgap_hi
    · calc ‖B‖ / B.lambdaMinPos ≤ (C * ‖A‖) / (c * A.lambdaMinPos) :=
            div_le_div₀ (mul_nonneg hC.le (norm_nonneg A)) hnorm_hi (mul_pos hc hA_gap) hgap_lo
        _ = (C / c) * (‖A‖ / A.lambdaMinPos) := by ring

end LoewnerAndGapBounds

/-! ### 2. Nontrivial Singular and Indefinite Separation Witnesses -/

section Witnesses

private lemma l2_opNorm_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (i₀ : n) (hbound : ∀ i : n, |d i| ≤ |d i₀|) :
    ‖diagonal d‖ = |d i₀| := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ ?_) ?_
  · simpa only [Real.norm_eq_abs] using hbound i
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i₀

private lemma pos_spectrum_diagonal_fin2 {d : Fin 2 → ℝ} :
    {μ : ℝ | μ ∈ spectrum ℝ (diagonal d) ∧ 0 < μ} =
      {μ : ℝ | (μ = d 0 ∨ μ = d 1) ∧ 0 < μ} := by
  rw [_root_.spectrum_diagonal]; ext μ; simp [Fin.exists_fin_succ, eq_comm]

private lemma lambdaMinPos_diagonal_fin2_of_nonpos {d : Fin 2 → ℝ} (h0 : 0 < d 0) (h1 : d 1 ≤ 0) :
    (diagonal d).lambdaMinPos = d 0 := by
  have hspec : {μ : ℝ | μ ∈ spectrum ℝ (diagonal d) ∧ 0 < μ} = {d 0} := by
    rw [pos_spectrum_diagonal_fin2]; ext μ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hp⟩ ↦ h.elim id fun h1' ↦ absurd (h1' ▸ hp) (not_lt.mpr h1),
      fun h ↦ ⟨Or.inl h, h ▸ h0⟩⟩
  rw [lambdaMinPos_def, hspec, csInf_singleton]

private lemma rankOne_pos_spectrum {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {c : ℝ} (hc : 0 < c) (hsq : A * A = c • A)
    {v : n → 𝕜} (hv0 : v ≠ 0) (heig : A *ᵥ v = (c : 𝕜) • v) :
    {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ} = {c} := by
  ext μ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_spectrum_real_iff_exists_mulVec]
  constructor
  · rintro ⟨⟨w, hw0, hAw⟩, _⟩
    have hAw2 : (A * A) *ᵥ w = ((μ * μ : ℝ) : 𝕜) • w := by
      rw [← mulVec_mulVec, hAw, mulVec_smul, hAw, smul_smul, RCLike.ofReal_mul]
    rw [hsq, RCLike.real_smul_eq_coe_smul (K := 𝕜) c A, smul_mulVec, hAw, smul_smul,
      ← RCLike.ofReal_mul] at hAw2
    have hquad : ((c * μ - μ * μ : ℝ) : 𝕜) • w = 0 := by
      rw [RCLike.ofReal_sub, sub_smul, hAw2, sub_self]
    have hcoeff := RCLike.ofReal_eq_zero.mp ((smul_eq_zero.mp hquad).resolve_right hw0)
    nlinarith
  · rintro rfl; exact ⟨⟨v, hv0, heig⟩, hc⟩

private lemma rankOne_opNorm_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hAne : A ≠ 0) {c : ℝ} (hc : 0 < c)
    (hsq : A * A = c • A) : ‖A‖ = c := by
  have hnorm_sq : ‖A‖ ^ 2 = c * ‖A‖ := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hA.eq, hsq,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) c A, norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  nlinarith

/-- Explicit real rank-1 singular PSD `2 × 2` witness `Matrix.of ![![2, 2], ![2, 2]]` with
`A.det = 0`, `A.hermitianPseudoInverse = (1 / 16) • A`, `A.lambdaMinPos = 4`,
`A.minPosSingularValue = 4`, `‖A.hermitianPseudoInverse‖ = 1 / 4`, `A.posCondNum = 1`, and
Kronecker lift invariance on `Fin 2 × Fin 2`. -/
theorem exists_singular_psd_spectralGap_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ A.det = 0 ∧ A ≠ 0 ∧
      A.hermitianPseudoInverse = ((16 : ℝ)⁻¹ : ℝ) • A ∧
      A.lambdaMinPos = 4 ∧ A.minPosSingularValue = 4 ∧
      ‖A.hermitianPseudoInverse‖ = 4⁻¹ ∧ A.posCondNum = 1 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A).lambdaMinPos = 4 ∧
      ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A).hermitianPseudoInverse‖ = 4⁻¹ ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A).posCondNum = 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![1, 1], ![1, 1]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![2, 2], ![2, 2]]
  have hA_eq : A = Bᵀ * B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, B, _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.transpose_apply,
        _root_.Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hA_psd : A.PosSemidef := by
    rw [hA_eq, ← conjTranspose_eq_transpose_of_trivial]; exact posSemidef_conjTranspose_mul_self B
  have hA_ne : A ≠ 0 := fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0
  have hA_sq : A * A = (4 : ℝ) • A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hpinv : A.hermitianPseudoInverse = ((16 : ℝ)⁻¹ : ℝ) • A := by
    symm; refine eq_hermitianPseudoInverse_of_penrose hA_psd.isHermitian ?_ ?_ ?_ ?_
    · rw [_root_.Matrix.mul_smul, _root_.Matrix.smul_mul, hA_sq, _root_.Matrix.smul_mul, hA_sq,
        smul_smul, smul_smul]
      norm_num
    · rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, hA_sq, _root_.Matrix.smul_mul, smul_smul,
        _root_.Matrix.smul_mul, hA_sq, smul_smul, smul_smul]
      norm_num
    · rw [_root_.Matrix.mul_smul, hA_sq, smul_smul]; exact (hA_psd.smul (by norm_num)).isHermitian
    · rw [_root_.Matrix.smul_mul, hA_sq, smul_smul]; exact (hA_psd.smul (by norm_num)).isHermitian
  have hv_eig : A *ᵥ ![1, 1] = (4 : ℝ) • ![1, 1] := by
    ext i; fin_cases i <;>
      simp only [A, mulVec, dotProduct, Fin.sum_univ_two, _root_.Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] <;> norm_num
  have hlmp : A.lambdaMinPos = 4 := by
    rw [lambdaMinPos_def, rankOne_pos_spectrum (by norm_num) hA_sq
      (fun h0 ↦ by simpa using congr_fun h0 0) hv_eig, csInf_singleton]
  have hcond : A.posCondNum = 1 := by
    rw [posCondNum_def, rankOne_opNorm_eq hA_psd.isHermitian hA_ne (by norm_num) hA_sq, hlmp,
      div_self (by norm_num)]
  refine ⟨A, hA_psd, by simp [_root_.Matrix.det_fin_two, A], hA_ne, hpinv, hlmp,
    by rw [← hA_psd.lambdaMinPos_eq_minPosSingularValue, hlmp],
    by rw [hA_psd.l2_opNorm_hermitianPseudoInverse_eq_inv_lambdaMinPos, hlmp], hcond,
    by rw [lambdaMinPos_one_kronecker, hlmp],
    by rw [(_root_.Matrix.PosSemidef.one.kronecker
        hA_psd).l2_opNorm_hermitianPseudoInverse_eq_inv_lambdaMinPos,
      lambdaMinPos_one_kronecker, hlmp],
    by rw [posCondNum_one_kronecker, hcond]⟩

/-- Explicit real rank-2 singular PSD `3 × 3` witness `A = diagonal ![6, 2, 0]` with `A.det = 0`,
`A.lambdaMinPos = 2 < 6 = ‖A‖`, `‖A.hermitianPseudoInverse‖ = 1 / 2`, `A.posCondNum = 3 > 1`, and
Kronecker lift invariance on `Fin 2 × Fin 3`. -/
theorem exists_singular_psd_posCondNum_gt_one_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.PosSemidef ∧ A.det = 0 ∧
      A.lambdaMinPos = 2 ∧ ‖A‖ = 6 ∧
      ‖A.hermitianPseudoInverse‖ = 2⁻¹ ∧ A.posCondNum = 3 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A).lambdaMinPos = 2 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A).posCondNum = 3 := by
  let d : Fin 3 → ℝ := ![6, 2, 0]
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
  have hA_psd : A.PosSemidef :=
    _root_.Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [d]
  have hspec : {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ} = {2, 6} := by
    rw [show A = diagonal d from rfl, _root_.spectrum_diagonal d]
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hpos⟩ <;> simp [d] at hpos ⊢
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by norm_num⟩
      · exact ⟨Or.inl rfl, by norm_num⟩
  have hlmp : A.lambdaMinPos = 2 := by
    rw [lambdaMinPos_def, hspec, csInf_pair]
    norm_num
  have hnorm : ‖A‖ = 6 := by
    rw [show A = diagonal d from rfl,
      l2_opNorm_diagonal_eq 0 fun i ↦ by fin_cases i <;> norm_num [d]]
    norm_num [d]
  have hcond : A.posCondNum = 3 := by rw [posCondNum_def, hnorm, hlmp]; norm_num
  refine ⟨A, hA_psd, by simp [A, det_diagonal, d, Fin.prod_univ_three], hlmp, hnorm,
    by rw [hA_psd.l2_opNorm_hermitianPseudoInverse_eq_inv_lambdaMinPos, hlmp], hcond,
    by rw [lambdaMinPos_one_kronecker, hlmp], by rw [posCondNum_one_kronecker, hcond]⟩

/-- Indefinite Hermitian separation witness `M = diagonal ![2, -1]` on `Fin 2`: `M.IsHermitian`,
`¬ M.PosSemidef`, `M.lambdaMinPos = 2`, while `M.minPosSingularValue = 1` and
`‖M.hermitianPseudoInverse‖ = 1 ≠ (M.lambdaMinPos)⁻¹`. -/
theorem exists_indefinite_lambdaMinPos_ne_minPosSingularValue_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsHermitian ∧ ¬ M.PosSemidef ∧ M.lambdaMinPos = 2 ∧ M.minPosSingularValue = 1 ∧
      ‖M.hermitianPseudoInverse‖ = 1 ∧ ‖M.hermitianPseudoInverse‖ ≠ (M.lambdaMinPos)⁻¹ := by
  let d : Fin 2 → ℝ := ![2, -1]
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hM_h : M.IsHermitian := isHermitian_diagonal_of_self_adjoint d (by ext i; simp)
  have hM_not_psd : ¬ M.PosSemidef := fun h ↦ by
    have hq := h.dotProduct_mulVec_nonneg ![0, 1]
    simp only [M, d, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, diagonal_apply_eq,
      diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, mul_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.star_apply, star_trivial] at hq
    linarith
  have hlmp : M.lambdaMinPos = 2 :=
    lambdaMinPos_diagonal_fin2_of_nonpos (by norm_num [d]) (by norm_num [d])
  have hpinv_eq : M.hermitianPseudoInverse = diagonal (fun i ↦ (d i)⁻¹) := by
    symm; refine eq_hermitianPseudoInverse_of_penrose hM_h ?_ ?_ ?_ ?_
    · rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> norm_num [d]
    · rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> norm_num [d]
    · rw [diagonal_mul_diagonal]; exact isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
    · rw [diagonal_mul_diagonal]; exact isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hnorm_pinv : ‖M.hermitianPseudoInverse‖ = 1 := by
    rw [hpinv_eq, l2_opNorm_diagonal_eq 1 fun i ↦ by fin_cases i <;> norm_num [d]]
    norm_num [d]
  have hmpsv : M.minPosSingularValue = 1 := by
    have hnorm := hM_h.l2_opNorm_hermitianPseudoInverse_eq_inv_minPosSingularValue
    rw [hnorm_pinv] at hnorm; exact inv_eq_one.mp hnorm.symm
  exact ⟨M, hM_h, hM_not_psd, hlmp, hmpsv, hnorm_pinv, by rw [hnorm_pinv, hlmp]; norm_num⟩

/-- Loewner kernel-change counterexample on `Fin 2`: `C = diagonal ![2, 0]` and
`D = diagonal ![2, 1]` satisfy `0 ≤ C ≤ D`, yet `ker C ≠ ker D`,
`¬ D.hermitianPseudoInverse ≤ C.hermitianPseudoInverse`, and `D.lambdaMinPos < C.lambdaMinPos`. -/
theorem exists_loewner_ker_ne_spectralGap_counterexample_fin_two :
    ∃ C D : Matrix (Fin 2) (Fin 2) ℝ,
      C.PosSemidef ∧ D.PosSemidef ∧ C ≤ D ∧
      LinearMap.ker C.toEuclideanLin ≠ LinearMap.ker D.toEuclideanLin ∧
      ¬ D.hermitianPseudoInverse ≤ C.hermitianPseudoInverse ∧
      D.lambdaMinPos < C.lambdaMinPos := by
  let c : Fin 2 → ℝ := ![2, 0]; let d : Fin 2 → ℝ := ![2, 1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal c; let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hC_psd : C.PosSemidef :=
    _root_.Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [c]
  have hD_psd : D.PosSemidef :=
    _root_.Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [d]
  have hCD : C ≤ D := by
    rw [_root_.Matrix.le_iff, show D - C = diagonal (d - c) from diagonal_sub d c]
    exact _root_.Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [c, d]
  have hker_ne : LinearMap.ker C.toEuclideanLin ≠ LinearMap.ker D.toEuclideanLin := by
    intro heq; let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hmem : e₁ ∈ LinearMap.ker C.toEuclideanLin := by
      rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [e₁, C, c, toLpLin_apply]
    rw [heq, LinearMap.mem_ker] at hmem
    have h1 := congr_fun (congrArg WithLp.ofLp hmem) 1; simp [e₁, D, d, toLpLin_apply] at h1
  have hlmpC : C.lambdaMinPos = 2 :=
    lambdaMinPos_diagonal_fin2_of_nonpos (by norm_num [c]) (by norm_num [c])
  have hspecD : {μ : ℝ | μ ∈ spectrum ℝ D ∧ 0 < μ} = {1, 2} := by
    rw [show D = diagonal d from rfl, pos_spectrum_diagonal_fin2]
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, d]
    constructor
    · rintro ⟨rfl | rfl, _⟩ <;> simp
    · rintro (rfl | rfl) <;> norm_num
  have hlmpD : D.lambdaMinPos = 1 := by
    rw [lambdaMinPos_def, hspecD, csInf_pair]
    norm_num
  exact ⟨C, D, hC_psd, hD_psd, hCD, hker_ne,
    fun hpinv ↦ hker_ne ((PosSemidef.hermitianPseudoInverse_le_iff_ker_eq hC_psd hD_psd hCD).mp
      hpinv),
    by rw [hlmpC, hlmpD]; norm_num⟩

/-- Complex rank-1 singular PSD `2 × 2` witness `H = !![1, I; -I, 1]` over `ℂ`: `H.PosSemidef`,
`H.det = 0`, `H.lambdaMinPos = 2`, `‖H.hermitianPseudoInverse‖ = 1 / 2`, and `H.posCondNum = 1`. -/
theorem exists_singular_complex_psd_spectralGap_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      H.PosSemidef ∧ H.det = 0 ∧ H ≠ 0 ∧
      H.lambdaMinPos = 2 ∧ ‖H.hermitianPseudoInverse‖ = 2⁻¹ ∧ H.posCondNum = 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    _root_.Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else Complex.I) else 0
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    _root_.Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else Complex.I) else (if j = 0 then -Complex.I else 1)
  have hH_eq : H = Bᴴ * B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, B, _root_.Matrix.mul_apply, conjTranspose_apply]
  have hH_psd : H.PosSemidef := hH_eq ▸ posSemidef_conjTranspose_mul_self B
  have hH_ne : H ≠ 0 := fun h0 ↦ by simpa [H] using congrFun (congrFun h0 0) 0
  have hH_sq : H * H = (2 : ℝ) • H := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [H, _root_.Matrix.mul_apply, Fin.sum_univ_two]; ring)
  have hv_eig : H *ᵥ ![1, -Complex.I] = ((2 : ℝ) : ℂ) • ![1, -Complex.I] := by
    ext i; fin_cases i <;>
      (simp [H, mulVec, dotProduct, Fin.sum_univ_two]; ring)
  have hlmp : H.lambdaMinPos = 2 := by
    rw [lambdaMinPos_def, rankOne_pos_spectrum (by norm_num) hH_sq
      (fun h0 ↦ by simpa using congr_fun h0 0) hv_eig, csInf_singleton]
  have hcond : H.posCondNum = 1 := by
    rw [posCondNum_def, rankOne_opNorm_eq hH_psd.isHermitian hH_ne (by norm_num) hH_sq, hlmp,
      div_self (by norm_num)]
  exact ⟨H, hH_psd, by simp [_root_.Matrix.det_fin_two, H], hH_ne, hlmp,
    by rw [hH_psd.l2_opNorm_hermitianPseudoInverse_eq_inv_lambdaMinPos, hlmp], hcond⟩

end Witnesses

end PaperLib.Matrix
