module

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Coercive Operator Factorization, Kirsch--Grinberg Range Coincidence, and Picard's Criterion

This module develops range-coincidence and spectral range-membership criteria for positive square
roots of bounded operators on complete Hilbert spaces over `𝕜` (`[RCLike 𝕜]`).

First, for bounded operators `B : E →L[𝕜] F` and `T : F →L[𝕜] F` between complete Hilbert spaces
where `T` is self-adjoint and coercive (`c * ‖y‖ ^ 2 ≤ RCLike.re ⟪T y, y⟫_𝕜` with `0 < c`), the
quadratic form `B.adjoint ∘L T ∘L B` is positive and its positive continuous functional calculus
square root `CFC.sqrt (B.adjoint ∘L T ∘L B)` satisfies the two-sided norm bounds
`Real.sqrt c * ‖B x‖ ≤ ‖CFC.sqrt (B.adjoint ∘L T ∘L B) x‖ ≤ Real.sqrt ‖T‖ * ‖B x‖`. Applying
Douglas's range-inclusion theorem in both directions yields the Kirsch--Grinberg range coincidence
`(CFC.sqrt (B.adjoint ∘L T ∘L B)).range = B.adjoint.range` without any closed-range assumption.

Second, for a positive operator `K : E →L[𝕜] E` diagonalized by an orthonormal Hilbert basis
`b : HilbertBasis ι 𝕜 E` with strictly positive eigenvalues `μ : ι → ℝ`, we identify the action
of `CFC.sqrt K` on `b` (`CFC.sqrt K (b i) = (Real.sqrt (μ i) : 𝕜) • b i`) and establish Picard's
range criterion: `x ∈ (CFC.sqrt K).range` if and only if
`Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)`.

Third, we formalize the Tikhonov-regularized Picard sum
`tikhonovPicardSum μ b x α = ∑' i, (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2` for `α > 0`, the
unregularized Picard indicator `picardIndicator μ b x = (∑' i, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)⁻¹`, and the
regularized Picard indicator `regularizedPicardIndicator μ b x α = (tikhonovPicardSum μ b x α)⁻¹`.
We prove that `tikhonovPicardSum μ b x α` converges as `α → 0⁺` to the Picard series when summable
and diverges to `+∞` otherwise, so that for `x ≠ 0`, membership `x ∈ (CFC.sqrt K).range` is
equivalent to `0 < picardIndicator μ b x`, to convergence of `regularizedPicardIndicator μ b x α`
as `α → 0⁺` to a strictly positive limit, and to strict positivity of its `liminf` at `0⁺`.

Finally, we exhibit concrete witnesses on `lp (fun _ : ℕ ↦ 𝕜) 2` built from
`ContinuousLinearMap.invSuccDiagLp`.

## Main declarations

* `ContinuousLinearMap.isPositive_adjoint_comp_of_coercive`,
  `ContinuousLinearMap.norm_cfc_sqrt_adjoint_comp_le`,
  `ContinuousLinearMap.le_norm_cfc_sqrt_adjoint_comp`,
  `ContinuousLinearMap.range_cfc_sqrt_adjoint_comp_eq_range_adjoint`: positivity, two-sided norm
  inequalities, and Kirsch--Grinberg range coincidence for `CFC.sqrt (B.adjoint ∘L T ∘L B)`.
* `ContinuousLinearMap.cfc_sqrt_apply_hilbertBasis`,
  `ContinuousLinearMap.mem_range_cfc_sqrt_iff_summable`: square-root eigenbasis action and Picard's
  summability criterion for `(CFC.sqrt K).range`.
* `ContinuousLinearMap.tikhonovPicardSum`, `ContinuousLinearMap.picardIndicator`,
  `ContinuousLinearMap.regularizedPicardIndicator`,
  `ContinuousLinearMap.summable_tikhonovPicardSum`,
  `ContinuousLinearMap.tendsto_tikhonovPicardSum_nhdsGT_zero`,
  `ContinuousLinearMap.mem_range_cfc_sqrt_iff_picardIndicator_pos`,
  `ContinuousLinearMap.mem_range_cfc_sqrt_iff_tendsto_regularizedPicardIndicator_pos`,
  `ContinuousLinearMap.mem_range_cfc_sqrt_iff_liminf_regularizedPicardIndicator_pos`:
  Tikhonov-regularized Picard sum, small-parameter asymptotics, and indicator characterizations.
* `ContinuousLinearMap.invSuccSqEig`, `ContinuousLinearMap.invSuccSeqLp`,
  `ContinuousLinearMap.stdHilbertBasisLp`,
  `ContinuousLinearMap.hilbertBasis_mem_range_cfc_sqrt_invSuccDiagLp_real`,
  `ContinuousLinearMap.hilbertBasis_mem_range_cfc_sqrt_invSuccDiagLp_complex`,
  `ContinuousLinearMap.not_mem_range_cfc_sqrt_invSuccDiagLp_real`,
  `ContinuousLinearMap.not_mem_range_cfc_sqrt_invSuccDiagLp_complex`,
  `ContinuousLinearMap.range_cfc_sqrt_invSuccDiagLp_comp_id_eq_range_adjoint_real`,
  `ContinuousLinearMap.range_cfc_sqrt_invSuccDiagLp_comp_id_eq_range_adjoint_complex`:
  non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℝ)` and `ℓ²(ℕ, ℂ)`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal Topology lp

namespace ContinuousLinearMap

/-! ### Coercive quadratic forms and Kirsch--Grinberg range coincidence -/

section CoerciveFactorization

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem inner_adjoint_comp_self (B : E →L[𝕜] F) (T : F →L[𝕜] F) (x : E) :
    ⟪(B.adjoint ∘L T ∘L B) x, x⟫_𝕜 = ⟪T (B x), B x⟫_𝕜 := by
  rw [comp_apply, comp_apply, adjoint_inner_left]

/-- If `T : F →L[𝕜] F` is self-adjoint and coercive with constant `c > 0`, then
`B.adjoint ∘L T ∘L B` is a positive bounded operator on `E`. -/
theorem isPositive_adjoint_comp_of_coercive
    {B : E →L[𝕜] F} {T : F →L[𝕜] F} (hT_sa : IsSelfAdjoint T)
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ y : F, c * ‖y‖ ^ 2 ≤ RCLike.re ⟪T y, y⟫_𝕜) :
    (B.adjoint ∘L T ∘L B).IsPositive := by
  rw [isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint,
      hT_sa.adjoint_eq, comp_assoc]
  · rw [reApplyInnerSelf, inner_adjoint_comp_self]
    exact (mul_nonneg hc.le (sq_nonneg ‖B x‖)).trans (hcoerc (B x))

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Exact quadratic-form identity for the positive square root of `B.adjoint ∘L T ∘L B`. -/
theorem norm_cfc_sqrt_adjoint_comp_sq
    {B : E →L[𝕜] F} {T : F →L[𝕜] F} (hT_sa : IsSelfAdjoint T)
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ y : F, c * ‖y‖ ^ 2 ≤ RCLike.re ⟪T y, y⟫_𝕜) (x : E) :
    ‖CFC.sqrt (B.adjoint ∘L T ∘L B) x‖ ^ 2 = RCLike.re ⟪T (B x), B x⟫_𝕜 := by
  set Q := B.adjoint ∘L T ∘L B
  have hQ : 0 ≤ Q :=
    nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_of_coercive hT_sa hc hcoerc)
  have hA : (CFC.sqrt Q).IsPositive := nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Q)
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), ← hA.inner_left_eq_inner_right,
    ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self Q hQ, inner_adjoint_comp_self]

/-- Upper pointwise norm bound for the square root of a coercive self-adjoint quadratic form:
`‖CFC.sqrt (B.adjoint ∘L T ∘L B) x‖ ≤ Real.sqrt ‖T‖ * ‖B x‖`. -/
theorem norm_cfc_sqrt_adjoint_comp_le
    {B : E →L[𝕜] F} {T : F →L[𝕜] F} (hT_sa : IsSelfAdjoint T)
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ y : F, c * ‖y‖ ^ 2 ≤ RCLike.re ⟪T y, y⟫_𝕜) (x : E) :
    ‖CFC.sqrt (B.adjoint ∘L T ∘L B) x‖ ≤ Real.sqrt ‖T‖ * ‖B x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
    norm_cfc_sqrt_adjoint_comp_sq hT_sa hc hcoerc x, mul_pow, Real.sq_sqrt (norm_nonneg T)]
  calc
    RCLike.re ⟪T (B x), B x⟫_𝕜 ≤ ‖⟪T (B x), B x⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖T (B x)‖ * ‖B x‖ := norm_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖B x‖) * ‖B x‖ :=
      mul_le_mul_of_nonneg_right (T.le_opNorm (B x)) (norm_nonneg _)
    _ = ‖T‖ * ‖B x‖ ^ 2 := by ring

/-- Lower pointwise norm bound for the square root of a coercive self-adjoint quadratic form:
`Real.sqrt c * ‖B x‖ ≤ ‖CFC.sqrt (B.adjoint ∘L T ∘L B) x‖`. -/
theorem le_norm_cfc_sqrt_adjoint_comp
    {B : E →L[𝕜] F} {T : F →L[𝕜] F} (hT_sa : IsSelfAdjoint T)
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ y : F, c * ‖y‖ ^ 2 ≤ RCLike.re ⟪T y, y⟫_𝕜) (x : E) :
    Real.sqrt c * ‖B x‖ ≤ ‖CFC.sqrt (B.adjoint ∘L T ∘L B) x‖ := by
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _),
    norm_cfc_sqrt_adjoint_comp_sq hT_sa hc hcoerc x, mul_pow, Real.sq_sqrt hc.le]
  exact hcoerc (B x)

/-- **Kirsch--Grinberg Range Coincidence.** If `T : F →L[𝕜] F` is self-adjoint and coercive with
constant `c > 0`, then the range of `CFC.sqrt (B.adjoint ∘L T ∘L B)` coincides with
`B.adjoint.range`. -/
theorem range_cfc_sqrt_adjoint_comp_eq_range_adjoint
    {B : E →L[𝕜] F} {T : F →L[𝕜] F} (hT_sa : IsSelfAdjoint T)
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ y : F, c * ‖y‖ ^ 2 ≤ RCLike.re ⟪T y, y⟫_𝕜) :
    (CFC.sqrt (B.adjoint ∘L T ∘L B)).range = B.adjoint.range := by
  set Q : E →L[𝕜] E := B.adjoint ∘L T ∘L B
  set A : E →L[𝕜] E := CFC.sqrt Q
  have hA_pos : A.IsPositive := nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Q)
  have hA_sa : A.adjoint = A := hA_pos.isSelfAdjoint.adjoint_eq
  refine le_antisymm ?_ ?_
  · refine (range_le_iff_exists_adjoint_norm_le A B.adjoint).mpr ?_
    refine ⟨Real.sqrt ‖T‖, Real.sqrt_nonneg _, fun x ↦ ?_⟩
    rw [hA_sa, adjoint_adjoint]
    exact norm_cfc_sqrt_adjoint_comp_le hT_sa hc hcoerc x
  · refine (range_le_iff_exists_adjoint_norm_le B.adjoint A).mpr ?_
    refine ⟨(Real.sqrt c)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _), fun x ↦ ?_⟩
    rw [hA_sa, adjoint_adjoint, le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)]
    exact le_norm_cfc_sqrt_adjoint_comp hT_sa hc hcoerc x

end CoerciveFactorization

/-! ### Picard's range criterion on an orthonormal eigenbasis -/

section PicardCriterion

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Parseval summability of squared Fourier coefficients `‖⟪x, b i⟫_𝕜‖ ^ 2` with respect to a
Hilbert basis `b`. -/
theorem summable_norm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsum := (lp.memℓp (b.repr x)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine hsum.congr fun i ↦ ?_
  rw [h2, Real.rpow_two, b.repr_apply_apply, norm_inner_symm]

/-- Parseval identity `∑' i, ‖⟪x, b i⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2` for a Hilbert basis `b`. -/
theorem tsum_norm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i : ι, ‖⟪x, b i⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsum : HasSum (fun i : ι ↦ (‖⟪x, b i⟫_𝕜‖ ^ 2 : 𝕜)) ⟪x, x⟫_𝕜 := by
    refine (b.hasSum_inner_mul_inner x x).congr_fun fun i ↦ ?_
    rw [← inner_conj_symm (b i) x, RCLike.mul_conj]
  have hre := (RCLike.reCLM.hasSum hsum).tsum_eq
  simpa [RCLike.reCLM_apply, ← norm_sq_eq_re_inner (𝕜 := 𝕜)] using hre

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- If a positive operator `K : E →L[𝕜] E` diagonalizes on a Hilbert basis `b` with strictly
positive eigenvalues `μ`, then `CFC.sqrt K` acts on `b i` by scaling by `Real.sqrt (μ i)`. -/
theorem cfc_sqrt_apply_hilbertBasis
    {K : E →L[𝕜] E} (hK : K.IsPositive) (b : HilbertBasis ι 𝕜 E)
    {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (hK_eig : ∀ i : ι, K (b i) = (μ i : 𝕜) • b i)
    (i : ι) :
    CFC.sqrt K (b i) = (Real.sqrt (μ i) : 𝕜) • b i := by
  have hμ_le (j : ι) : μ j ≤ ‖K‖ := by
    have hj : ‖K (b j)‖ = μ j := by
      rw [hK_eig j, norm_smul, RCLike.norm_ofReal, abs_of_pos (hμ_pos j),
        b.orthonormal.1 j, mul_one]
    exact hj ▸ (K.le_opNorm (b j)).trans_eq (by rw [b.orthonormal.1 j, mul_one])
  let d : ℓ^∞(ι, 𝕜) :=
    ⟨fun j : ι ↦ (Real.sqrt (μ j) : 𝕜),
      memℓp_infty ⟨Real.sqrt ‖K‖, by
        rintro _ ⟨j, rfl⟩
        dsimp only
        rw [RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hμ_le j)⟩⟩
  let M : ℓ²(ι, 𝕜) →L[𝕜] ℓ²(ι, 𝕜) := lp.diagonalCLM (p := 2) d
  let D : E →L[𝕜] E :=
    (b.repr.symm.toContinuousLinearEquiv : ℓ²(ι, 𝕜) →L[𝕜] E) ∘L M ∘L
      (b.repr.toContinuousLinearEquiv : E →L[𝕜] ℓ²(ι, 𝕜))
  have hD_apply (j : ι) : D (b j) = (Real.sqrt (μ j) : 𝕜) • b j := by
    classical
    have h1 : lp.single (E := fun _ : ι ↦ 𝕜) 2 j ((Real.sqrt (μ j) : 𝕜) * 1) =
        (Real.sqrt (μ j) : 𝕜) • lp.single (E := fun _ : ι ↦ 𝕜) 2 j (1 : 𝕜) := by
      simpa only [smul_eq_mul] using
        lp.single_smul (E := fun _ : ι ↦ 𝕜) 2 j (Real.sqrt (μ j) : 𝕜) (1 : 𝕜)
    change b.repr.symm (M (b.repr (b j))) = (Real.sqrt (μ j) : 𝕜) • b j
    rw [b.repr_self, lp.diagonalCLM_single]
    change b.repr.symm (lp.single (E := fun _ : ι ↦ 𝕜) 2 j ((Real.sqrt (μ j) : 𝕜) * 1)) =
      (Real.sqrt (μ j) : 𝕜) • b j
    rw [h1, map_smul, b.repr_symm_single]
  have hM_pos : M.IsPositive :=
    (lp.isPositive_diagonalCLM_iff d).2 fun j ↦
      RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg (μ j))
  have hD_pos : D.IsPositive := by
    rw [isPositive_def']
    refine ⟨isSelfAdjoint_iff_isSymmetric.2 fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪b.repr.symm (M (b.repr x)), y⟫_𝕜 = ⟪x, b.repr.symm (M (b.repr y))⟫_𝕜
      calc
        ⟪b.repr.symm (M (b.repr x)), y⟫_𝕜
            = ⟪b.repr.symm (M (b.repr x)), b.repr.symm (b.repr y)⟫_𝕜 := by
          rw [b.repr.symm_apply_apply]
        _ = ⟪M (b.repr x), b.repr y⟫_𝕜 := b.repr.symm.inner_map_map _ _
        _ = ⟪b.repr x, M (b.repr y)⟫_𝕜 := hM_pos.isSymmetric (b.repr x) (b.repr y)
        _ = ⟪b.repr.symm (b.repr x), b.repr.symm (M (b.repr y))⟫_𝕜 :=
          (b.repr.symm.inner_map_map _ _).symm
        _ = ⟪x, b.repr.symm (M (b.repr y))⟫_𝕜 := by rw [b.repr.symm_apply_apply]
    · change 0 ≤ RCLike.re ⟪b.repr.symm (M (b.repr x)), x⟫_𝕜
      calc
        0 ≤ RCLike.re ⟪M (b.repr x), b.repr x⟫_𝕜 := hM_pos.re_inner_nonneg_left (b.repr x)
        _ = RCLike.re ⟪b.repr.symm (M (b.repr x)), b.repr.symm (b.repr x)⟫_𝕜 := by
          rw [b.repr.symm.inner_map_map]
        _ = RCLike.re ⟪b.repr.symm (M (b.repr x)), x⟫_𝕜 := by rw [b.repr.symm_apply_apply]
  have hDD : D * D = K := by
    ext x
    have hDD_bj (j : ι) : (D * D) (b j) = K (b j) := by
      calc
        (D * D) (b j) = D (D (b j)) := rfl
        _ = D ((Real.sqrt (μ j) : 𝕜) • b j) := by rw [hD_apply]
        _ = (Real.sqrt (μ j) : 𝕜) • D (b j) := map_smul D _ _
        _ = (Real.sqrt (μ j) : 𝕜) • ((Real.sqrt (μ j) : 𝕜) • b j) := by rw [hD_apply]
        _ = ((Real.sqrt (μ j) * Real.sqrt (μ j) : ℝ) : 𝕜) • b j := by
          rw [← mul_smul, RCLike.ofReal_mul]
        _ = K (b j) := by rw [Real.mul_self_sqrt (hμ_pos j).le, hK_eig j]
    have hs1 : HasSum (fun j : ι ↦ b.repr x j • (D * D) (b j)) ((D * D) x) := by
      simpa only [map_smul] using (D * D).hasSum (b.hasSum_repr x)
    have hs2 : HasSum (fun j : ι ↦ b.repr x j • K (b j)) (K x) := by
      simpa only [map_smul] using K.hasSum (b.hasSum_repr x)
    simp_rw [hDD_bj] at hs1
    exact hs1.unique hs2
  have hsqrt : CFC.sqrt K = D :=
    (CFC.sqrt_eq_iff K D (nonneg_iff_isPositive.mpr hK) (nonneg_iff_isPositive.mpr hD_pos)).mpr hDD
  rw [hsqrt, hD_apply]

/-- **Picard's Range Criterion.** For a positive operator `K : E →L[𝕜] E` diagonalized by an
orthonormal Hilbert basis `b : HilbertBasis ι 𝕜 E` with strictly positive eigenvalues `μ`, a vector
`x : E` lies in `(CFC.sqrt K).range` if and only if `∑' i, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i` is summable. -/
theorem mem_range_cfc_sqrt_iff_summable
    {K : E →L[𝕜] E} (hK : K.IsPositive) (b : HilbertBasis ι 𝕜 E)
    {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (hK_eig : ∀ i : ι, K (b i) = (μ i : 𝕜) • b i)
    (x : E) :
    x ∈ (CFC.sqrt K).range ↔ Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i) := by
  set S : E →L[𝕜] E := CFC.sqrt K
  have hS_pos : S.IsPositive := nonneg_iff_isPositive.mp (CFC.sqrt_nonneg K)
  have hS_adj : S.adjoint = S := hS_pos.isSelfAdjoint.adjoint_eq
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    refine (summable_norm_inner_sq b y).congr fun i ↦ ?_
    have hinner : ⟪S y, b i⟫_𝕜 = (Real.sqrt (μ i) : 𝕜) * ⟪y, b i⟫_𝕜 := by
      rw [← adjoint_inner_right, hS_adj,
        cfc_sqrt_apply_hilbertBasis hK b hμ_pos hK_eig i, inner_smul_right]
    change ‖⟪y, b i⟫_𝕜‖ ^ 2 = ‖⟪S y, b i⟫_𝕜‖ ^ 2 / μ i
    rw [hinner, norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.sqrt_pos.mpr (hμ_pos i)),
      mul_pow, Real.sq_sqrt (hμ_pos i).le, mul_div_cancel_left₀ _ (hμ_pos i).ne']
  · intro hsum
    have hmem : Memℓp (fun i : ι ↦ ⟪b i, x⟫_𝕜 / (Real.sqrt (μ i) : 𝕜)) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      refine hsum.congr fun i ↦ ?_
      rw [Real.rpow_two, norm_div, norm_inner_symm, RCLike.norm_ofReal,
        abs_of_pos (Real.sqrt_pos.mpr (hμ_pos i)), div_pow, Real.sq_sqrt (hμ_pos i).le]
    let y : E := b.repr.symm ⟨fun i : ι ↦ ⟪b i, x⟫_𝕜 / (Real.sqrt (μ i) : 𝕜), hmem⟩
    refine ⟨y, ?_⟩
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    change ⟪b i, S y⟫_𝕜 = ⟪b i, x⟫_𝕜
    rw [← adjoint_inner_left, hS_adj, cfc_sqrt_apply_hilbertBasis hK b hμ_pos hK_eig i,
      inner_smul_left, RCLike.conj_ofReal, ← b.repr_apply_apply]
    have hyi : b.repr y i = ⟪b i, x⟫_𝕜 / (Real.sqrt (μ i) : 𝕜) := by
      simp [y]
    have hne : (Real.sqrt (μ i) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hμ_pos i)).ne'
    rw [hyi, mul_div_cancel₀ _ hne]

end PicardCriterion

/-! ### Tikhonov-regularized Picard sum and indicator asymptotics -/

section TikhonovPicard

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The **Tikhonov-regularized Picard sum** at regularization parameter `α : ℝ`:
`∑' i, (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2`. -/
def tikhonovPicardSum (μ : ι → ℝ) (b : HilbertBasis ι 𝕜 E) (x : E) (α : ℝ) : ℝ :=
  ∑' i : ι, (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2

/-- Unfolding characterization of `tikhonovPicardSum`. -/
theorem tikhonovPicardSum_def (μ : ι → ℝ) (b : HilbertBasis ι 𝕜 E) (x : E) (α : ℝ) :
    tikhonovPicardSum μ b x α = ∑' i : ι, (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem tikhonovPicardSum_zero (μ : ι → ℝ) (b : HilbertBasis ι 𝕜 E) (α : ℝ) :
    tikhonovPicardSum μ b 0 α = 0 := by
  simp [tikhonovPicardSum]

/-- For `α > 0` and `μ i > 0`, the Tikhonov-regularized Picard sum is nonnegative. -/
theorem tikhonovPicardSum_nonneg
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (x : E)
    {α : ℝ} (hα : 0 < α) :
    0 ≤ tikhonovPicardSum μ b x α :=
  tsum_nonneg fun i ↦ mul_nonneg (div_nonneg (hμ_pos i).le (by positivity)) (sq_nonneg _)

/-- The **unregularized Picard indicator** `(∑' i, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)⁻¹`, which vanishes
when the Picard series diverges (by Lean's `tsum` and `0⁻¹ = 0` conventions) and is strictly
positive for `x ≠ 0` when the Picard series converges. -/
def picardIndicator (μ : ι → ℝ) (b : HilbertBasis ι 𝕜 E) (x : E) : ℝ :=
  (∑' i : ι, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)⁻¹

/-- Unfolding characterization of `picardIndicator`. -/
theorem picardIndicator_def (μ : ι → ℝ) (b : HilbertBasis ι 𝕜 E) (x : E) :
    picardIndicator μ b x = (∑' i : ι, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)⁻¹ :=
  rfl

@[simp, grind =]
theorem picardIndicator_zero (μ : ι → ℝ) (b : HilbertBasis ι 𝕜 E) :
    picardIndicator μ b 0 = 0 := by
  simp [picardIndicator]

/-- The unregularized Picard indicator is nonnegative whenever `μ i > 0`. -/
theorem picardIndicator_nonneg
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (x : E) :
    0 ≤ picardIndicator μ b x :=
  inv_nonneg.mpr (tsum_nonneg fun i ↦ div_nonneg (sq_nonneg _) (hμ_pos i).le)

/-- The **Tikhonov-regularized Picard indicator** `(tikhonovPicardSum μ b x α)⁻¹` at
regularization parameter `α : ℝ`. -/
def regularizedPicardIndicator (μ : ι → ℝ) (b : HilbertBasis ι 𝕜 E) (x : E) (α : ℝ) : ℝ :=
  (tikhonovPicardSum μ b x α)⁻¹

/-- Unfolding characterization of `regularizedPicardIndicator`. -/
theorem regularizedPicardIndicator_def
    (μ : ι → ℝ) (b : HilbertBasis ι 𝕜 E) (x : E) (α : ℝ) :
    regularizedPicardIndicator μ b x α = (tikhonovPicardSum μ b x α)⁻¹ :=
  rfl

@[simp, grind =]
theorem regularizedPicardIndicator_zero (μ : ι → ℝ) (b : HilbertBasis ι 𝕜 E) (α : ℝ) :
    regularizedPicardIndicator μ b 0 α = 0 := by
  simp [regularizedPicardIndicator]

/-- For `α > 0` and `μ i > 0`, the Tikhonov-regularized Picard indicator is nonnegative. -/
theorem regularizedPicardIndicator_nonneg
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (x : E)
    {α : ℝ} (hα : 0 < α) :
    0 ≤ regularizedPicardIndicator μ b x α :=
  inv_nonneg.mpr (tikhonovPicardSum_nonneg b hμ_pos x hα)

/-- For every `α > 0` and `μ i > 0`, the Tikhonov-regularized Picard series is summable for every
`x : E`, dominated termwise by `(2 * Real.sqrt α)⁻¹ * ‖⟪x, b i⟫_𝕜‖ ^ 2`. -/
theorem summable_tikhonovPicardSum
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (x : E)
    {α : ℝ} (hα : 0 < α) :
    Summable (fun i : ι ↦ (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2) := by
  refine ((summable_norm_inner_sq b x).const_smul (2 * Real.sqrt α)⁻¹).of_nonneg_of_le
    (fun i ↦ mul_nonneg (div_nonneg (hμ_pos i).le (by positivity)) (sq_nonneg _))
    (fun i ↦ ?_)
  rw [smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq : 0 ≤ (Real.sqrt α - μ i) ^ 2 := sq_nonneg _
  have hamgm : 2 * Real.sqrt α * μ i ≤ α + μ i ^ 2 := by
    nlinarith [Real.sq_sqrt hα.le]
  rw [div_le_iff₀ (by positivity), mul_comm (2 * Real.sqrt α)⁻¹ _, le_mul_inv_iff₀ (by positivity)]
  linarith

private theorem tendsto_tikhonovPicardTerm_nhdsGT_zero
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (x : E) (i : ι) :
    Tendsto (fun α : ℝ ↦ (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)) := by
  have hμi : μ i ≠ 0 := (hμ_pos i).ne'
  have hden : 0 + μ i ^ 2 ≠ 0 := by positivity
  have hlim : Tendsto (fun α : ℝ ↦ (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2) (𝓝 (0 : ℝ))
      (𝓝 ((μ i / (0 + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2)) :=
    ((tendsto_const_nhds.div (tendsto_id.add tendsto_const_nhds) hden).mul tendsto_const_nhds)
  have hval : (μ i / (0 + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2 = ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i := by
    field_simp [hμi]
    ring
  rw [← hval]
  exact hlim.mono_left nhdsWithin_le_nhds

/-- When the Picard series converges, `tikhonovPicardSum μ b x α` converges to
`∑' i, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i` as `α → 0⁺`. -/
theorem tendsto_tikhonovPicardSum_nhdsGT_zero_of_summable
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (x : E)
    (hsum : Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)) :
    Tendsto (tikhonovPicardSum μ b x) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : ι, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)) := by
  refine tendsto_tsum_of_dominated_convergence hsum
    (tendsto_tikhonovPicardTerm_nhdsGT_zero b hμ_pos x) ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) i
  have hnonneg : 0 ≤ (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2 :=
    mul_nonneg (div_nonneg (hμ_pos i).le (by positivity)) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnonneg]
  calc
    (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2
        ≤ (μ i)⁻¹ * ‖⟪x, b i⟫_𝕜‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (hμ_pos i)]
      nlinarith
    _ = ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i := by ring

/-- When the Picard series diverges, `tikhonovPicardSum μ b x α` diverges to `+∞` as `α → 0⁺`. -/
theorem tendsto_tikhonovPicardSum_nhdsGT_zero_of_not_summable
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (x : E)
    (hnsum : ¬ Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)) :
    Tendsto (tikhonovPicardSum μ b x) (𝓝[>] (0 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro M
  have hex : ∃ s : Finset ι, M + 1 < ∑ i ∈ s, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i := by
    by_contra! hall
    exact hnsum (summable_of_sum_le (fun i ↦ div_nonneg (sq_nonneg _) (hμ_pos i).le) hall)
  rcases hex with ⟨s, hs⟩
  have hfin : Tendsto (fun α : ℝ ↦ ∑ i ∈ s, (μ i / (α + μ i ^ 2)) * ‖⟪x, b i⟫_𝕜‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)) := by
    classical
    clear hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (tendsto_tikhonovPicardTerm_nhdsGT_zero b hμ_pos x a).add ih
  filter_upwards [self_mem_nhdsWithin, hfin.eventually (lt_mem_nhds (by linarith : M < _))]
    with α (hα : 0 < α) hM
  refine hM.le.trans ?_
  exact (summable_tikhonovPicardSum b hμ_pos x hα).sum_le_tsum s
    (fun i _ ↦ mul_nonneg (div_nonneg (hμ_pos i).le (by positivity)) (sq_nonneg _))

/-- Dichotomy for the small-regularization limit of `tikhonovPicardSum μ b x α` as `α → 0⁺`: it
converges to `∑' i, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i` when summable and diverges to `+∞` otherwise. -/
theorem tendsto_tikhonovPicardSum_nhdsGT_zero
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (x : E) :
    (Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i) ∧
        Tendsto (tikhonovPicardSum μ b x) (𝓝[>] (0 : ℝ))
          (𝓝 (∑' i : ι, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i))) ∨
      (¬ Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i) ∧
        Tendsto (tikhonovPicardSum μ b x) (𝓝[>] (0 : ℝ)) atTop) := by
  by_cases hsum : Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)
  · exact Or.inl ⟨hsum, tendsto_tikhonovPicardSum_nhdsGT_zero_of_summable b hμ_pos x hsum⟩
  · exact Or.inr ⟨hsum, tendsto_tikhonovPicardSum_nhdsGT_zero_of_not_summable b hμ_pos x hsum⟩

private theorem tsum_picard_pos_of_ne_zero
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i)
    {x : E} (hx : x ≠ 0) (hsum : Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)) :
    0 < ∑' i : ι, ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i := by
  refine lt_of_le_of_ne (tsum_nonneg fun i ↦ div_nonneg (sq_nonneg _) (hμ_pos i).le) (fun h0 ↦ ?_)
  have hall (i : ι) : ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i = 0 :=
    le_antisymm (h0 ▸ hsum.le_tsum i fun j _ ↦ div_nonneg (sq_nonneg _) (hμ_pos j).le)
      (div_nonneg (sq_nonneg _) (hμ_pos i).le)
  apply hx
  apply b.repr.injective
  ext i
  have hi : ⟪x, b i⟫_𝕜 = 0 := by
    have := div_eq_zero_iff.mp (hall i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (this.resolve_right (hμ_pos i).ne'))
  rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, ← inner_conj_symm, hi, map_zero]

/-- For every `x ≠ 0`, `regularizedPicardIndicator μ b x α` converges as `α → 0⁺` to
`picardIndicator μ b x`. -/
theorem tendsto_regularizedPicardIndicator_nhdsGT_zero
    (b : HilbertBasis ι 𝕜 E) {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) {x : E} (hx : x ≠ 0) :
    Tendsto (regularizedPicardIndicator μ b x) (𝓝[>] (0 : ℝ)) (𝓝 (picardIndicator μ b x)) := by
  by_cases hsum : Summable (fun i : ι ↦ ‖⟪x, b i⟫_𝕜‖ ^ 2 / μ i)
  · have hpos := tsum_picard_pos_of_ne_zero b hμ_pos hx hsum
    exact (tendsto_tikhonovPicardSum_nhdsGT_zero_of_summable b hμ_pos x hsum).inv₀ hpos.ne'
  · have hlim := tendsto_tikhonovPicardSum_nhdsGT_zero_of_not_summable b hμ_pos x hsum
    have hzero : picardIndicator μ b x = 0 := by
      rw [picardIndicator, tsum_eq_zero_of_not_summable hsum, inv_zero]
    rw [hzero]
    exact tendsto_inv_atTop_zero.comp hlim

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **Picard Indicator Range Criterion.** For `x ≠ 0`, `x ∈ (CFC.sqrt K).range` if and only if
`0 < picardIndicator μ b x`. -/
theorem mem_range_cfc_sqrt_iff_picardIndicator_pos
    {K : E →L[𝕜] E} (hK : K.IsPositive) (b : HilbertBasis ι 𝕜 E)
    {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (hK_eig : ∀ i : ι, K (b i) = (μ i : 𝕜) • b i)
    {x : E} (hx : x ≠ 0) :
    x ∈ (CFC.sqrt K).range ↔ 0 < picardIndicator μ b x := by
  rw [mem_range_cfc_sqrt_iff_summable hK b hμ_pos hK_eig x]
  refine ⟨fun hsum ↦ inv_pos.mpr (tsum_picard_pos_of_ne_zero b hμ_pos hx hsum), fun hpos ↦ ?_⟩
  by_contra hnsum
  rw [picardIndicator, tsum_eq_zero_of_not_summable hnsum, inv_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Regularized Picard Indicator Limit Criterion.** For `x ≠ 0`, `x ∈ (CFC.sqrt K).range` if and
only if `regularizedPicardIndicator μ b x α` converges as `α → 0⁺` to a strictly positive real
limit `L > 0`. -/
theorem mem_range_cfc_sqrt_iff_tendsto_regularizedPicardIndicator_pos
    {K : E →L[𝕜] E} (hK : K.IsPositive) (b : HilbertBasis ι 𝕜 E)
    {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (hK_eig : ∀ i : ι, K (b i) = (μ i : 𝕜) • b i)
    {x : E} (hx : x ≠ 0) :
    x ∈ (CFC.sqrt K).range ↔
      ∃ L : ℝ, 0 < L ∧ Tendsto (regularizedPicardIndicator μ b x) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rw [mem_range_cfc_sqrt_iff_picardIndicator_pos hK b hμ_pos hK_eig hx]
  refine ⟨fun hpos ↦ ⟨picardIndicator μ b x, hpos,
      tendsto_regularizedPicardIndicator_nhdsGT_zero b hμ_pos hx⟩, ?_⟩
  rintro ⟨L, hL, hlim⟩
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have heq : L = picardIndicator μ b x :=
    tendsto_nhds_unique hlim (tendsto_regularizedPicardIndicator_nhdsGT_zero b hμ_pos hx)
  rwa [← heq]

/-- **Regularized Picard Indicator `liminf` Criterion.** For `x ≠ 0`, `x ∈ (CFC.sqrt K).range` if
and only if `0 < Filter.liminf (regularizedPicardIndicator μ b x) (nhdsWithin 0 (Set.Ioi 0))`. -/
theorem mem_range_cfc_sqrt_iff_liminf_regularizedPicardIndicator_pos
    {K : E →L[𝕜] E} (hK : K.IsPositive) (b : HilbertBasis ι 𝕜 E)
    {μ : ι → ℝ} (hμ_pos : ∀ i : ι, 0 < μ i) (hK_eig : ∀ i : ι, K (b i) = (μ i : 𝕜) • b i)
    {x : E} (hx : x ≠ 0) :
    x ∈ (CFC.sqrt K).range ↔
      0 < liminf (regularizedPicardIndicator μ b x) (𝓝[>] (0 : ℝ)) := by
  rw [mem_range_cfc_sqrt_iff_picardIndicator_pos hK b hμ_pos hK_eig hx]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  rw [(tendsto_regularizedPicardIndicator_nhdsGT_zero b hμ_pos hx).liminf_eq]

end TikhonovPicard

/-! ### Concrete witnesses on `lp (fun _ : ℕ ↦ 𝕜) 2` -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The eigenvalue sequence `μ n = ((n + 1) ^ 2)⁻¹` of
`invSuccDiagLp.adjoint ∘L invSuccDiagLp` on `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
def invSuccSqEig (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ 2)⁻¹

/-- Unfolding characterization of `invSuccSqEig`. -/
theorem invSuccSqEig_def (n : ℕ) : invSuccSqEig n = ((n + 1 : ℝ) ^ 2)⁻¹ :=
  rfl

@[simp, grind =]
theorem invSuccSqEig_apply (n : ℕ) : invSuccSqEig n = ((n + 1 : ℝ) ^ 2)⁻¹ :=
  rfl

/-- Every eigenvalue `invSuccSqEig n` is strictly positive. -/
theorem invSuccSqEig_pos (n : ℕ) : 0 < invSuccSqEig n := by
  rw [invSuccSqEig_def]
  positivity

/-- The standard Hilbert basis vector `lp.single 2 n 1` is an eigenvector of
`invSuccDiagLp.adjoint ∘L invSuccDiagLp` with eigenvalue `invSuccSqEig n`. -/
theorem invSuccDiagLp_comp_self_hilbertBasis_eig (n : ℕ) :
    (invSuccDiagLp (𝕜 := 𝕜).adjoint ∘L invSuccDiagLp)
        ((default : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) n) =
      (invSuccSqEig n : 𝕜) • (default : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) n := by
  have hb : (default : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) n =
      lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n 1 := by
    rw [← (default : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)).repr_symm_single n]
    rfl
  rw [hb, comp_apply, isSelfAdjoint_invSuccDiagLp.adjoint_eq, invSuccDiagLp_single,
    invSuccDiagLp_single, mul_one, ← lp.single_smul, smul_eq_mul, mul_one, invSuccSqEig_def]
  congr 1
  push_cast
  rw [sq, mul_inv]

/-- The harmonic sequence `v n = (n + 1)⁻¹` as an element of `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
def invSuccSeqLp : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ⟨fun n : ℕ ↦ ((n + 1 : 𝕜)⁻¹), show Memℓp (fun n : ℕ ↦ ((n + 1 : 𝕜)⁻¹)) 2 by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    refine ((Real.summable_one_div_nat_add_rpow 1 2).mpr one_lt_two).congr fun n ↦ ?_
    have hnorm : ‖(n + 1 : 𝕜)‖ = (n : ℝ) + 1 := by
      have hcast : ((n + 1 : ℕ) : 𝕜) = (n + 1 : 𝕜) := by push_cast; rfl
      rw [← hcast, RCLike.norm_natCast]
      push_cast
      rfl
    rw [norm_inv, hnorm, one_div, Real.inv_rpow (by positivity), Real.rpow_two, Real.rpow_two,
      abs_of_pos (by positivity)]⟩

/-- Coordinatewise evaluation of `invSuccSeqLp`. -/
@[simp, grind =]
theorem invSuccSeqLp_apply (n : ℕ) : (invSuccSeqLp (𝕜 := 𝕜)) n = ((n + 1 : 𝕜)⁻¹) :=
  rfl

/-- The harmonic vector `invSuccSeqLp` is nonzero in `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem invSuccSeqLp_ne_zero : (invSuccSeqLp (𝕜 := 𝕜)) ≠ 0 := by
  intro h0
  have := congr_arg (fun u : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ u 0) h0
  simp at this

/-- The canonical orthonormal Hilbert basis of `lp (fun _ : ℕ ↦ 𝕜) 2` given by coordinate unit
vectors. -/
def stdHilbertBasisLp : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  default

/-- Unfolding characterization of `stdHilbertBasisLp`. -/
theorem stdHilbertBasisLp_def :
    (stdHilbertBasisLp : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) = default :=
  rfl

/-- Non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`: every standard Hilbert basis vector
`stdHilbertBasisLp (𝕜 := ℝ) n` lies in the range of
`CFC.sqrt (invSuccDiagLp.adjoint ∘L invSuccDiagLp)` and has strictly positive Picard indicator. -/
theorem hilbertBasis_mem_range_cfc_sqrt_invSuccDiagLp_real (n : ℕ) :
    stdHilbertBasisLp (𝕜 := ℝ) n ∈
        (CFC.sqrt (invSuccDiagLp (𝕜 := ℝ).adjoint ∘L invSuccDiagLp)).range ∧
      0 < picardIndicator invSuccSqEig (stdHilbertBasisLp (𝕜 := ℝ))
        (stdHilbertBasisLp (𝕜 := ℝ) n) := by
  have hne : stdHilbertBasisLp (𝕜 := ℝ) n ≠ 0 := by
    intro h0
    have hnorm := (stdHilbertBasisLp (𝕜 := ℝ)).orthonormal.1 n
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hsum : Summable (fun m : ℕ ↦
      ‖⟪stdHilbertBasisLp (𝕜 := ℝ) n, stdHilbertBasisLp (𝕜 := ℝ) m⟫_ℝ‖ ^ 2 /
        invSuccSqEig m) := by
    refine ((summable_norm_inner_sq (stdHilbertBasisLp (𝕜 := ℝ))
      (stdHilbertBasisLp (𝕜 := ℝ) n)).const_smul ((n + 1 : ℝ) ^ 2)).congr fun m ↦ ?_
    rw [smul_eq_mul]
    by_cases hmn : m = n
    · subst hmn
      rw [invSuccSqEig_def, div_inv_eq_mul, mul_comm]
    · simp [(stdHilbertBasisLp (𝕜 := ℝ)).orthonormal.inner_eq_zero (Ne.symm hmn)]
  have hmem : stdHilbertBasisLp (𝕜 := ℝ) n ∈
      (CFC.sqrt (invSuccDiagLp (𝕜 := ℝ).adjoint ∘L invSuccDiagLp)).range := by
    rw [mem_range_cfc_sqrt_iff_summable (isPositive_adjoint_comp_self invSuccDiagLp)
      (stdHilbertBasisLp (𝕜 := ℝ)) invSuccSqEig_pos invSuccDiagLp_comp_self_hilbertBasis_eig]
    exact hsum
  exact ⟨hmem, inv_pos.mpr (tsum_picard_pos_of_ne_zero (stdHilbertBasisLp (𝕜 := ℝ))
    invSuccSqEig_pos hne hsum)⟩

/-- Non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`: every standard Hilbert basis vector
`stdHilbertBasisLp (𝕜 := ℂ) n` lies in the range of
`CFC.sqrt (invSuccDiagLp.adjoint ∘L invSuccDiagLp)` and has strictly positive Picard indicator. -/
theorem hilbertBasis_mem_range_cfc_sqrt_invSuccDiagLp_complex (n : ℕ) :
    stdHilbertBasisLp (𝕜 := ℂ) n ∈
        (CFC.sqrt (invSuccDiagLp (𝕜 := ℂ).adjoint ∘L invSuccDiagLp)).range ∧
      0 < picardIndicator invSuccSqEig (stdHilbertBasisLp (𝕜 := ℂ))
        (stdHilbertBasisLp (𝕜 := ℂ) n) := by
  have hne : stdHilbertBasisLp (𝕜 := ℂ) n ≠ 0 := by
    intro h0
    have hnorm := (stdHilbertBasisLp (𝕜 := ℂ)).orthonormal.1 n
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hsum : Summable (fun m : ℕ ↦
      ‖⟪stdHilbertBasisLp (𝕜 := ℂ) n, stdHilbertBasisLp (𝕜 := ℂ) m⟫_ℂ‖ ^ 2 /
        invSuccSqEig m) := by
    refine ((summable_norm_inner_sq (stdHilbertBasisLp (𝕜 := ℂ))
      (stdHilbertBasisLp (𝕜 := ℂ) n)).const_smul ((n + 1 : ℝ) ^ 2)).congr fun m ↦ ?_
    rw [smul_eq_mul]
    by_cases hmn : m = n
    · subst hmn
      rw [invSuccSqEig_def, div_inv_eq_mul, mul_comm]
    · simp [(stdHilbertBasisLp (𝕜 := ℂ)).orthonormal.inner_eq_zero (Ne.symm hmn)]
  have hmem : stdHilbertBasisLp (𝕜 := ℂ) n ∈
      (CFC.sqrt (invSuccDiagLp (𝕜 := ℂ).adjoint ∘L invSuccDiagLp)).range := by
    rw [mem_range_cfc_sqrt_iff_summable (isPositive_adjoint_comp_self invSuccDiagLp)
      (stdHilbertBasisLp (𝕜 := ℂ)) invSuccSqEig_pos invSuccDiagLp_comp_self_hilbertBasis_eig]
    exact hsum
  exact ⟨hmem, inv_pos.mpr (tsum_picard_pos_of_ne_zero (stdHilbertBasisLp (𝕜 := ℂ))
    invSuccSqEig_pos hne hsum)⟩

/-- Sharpness witness on `lp (fun _ : ℕ ↦ ℝ) 2`: `invSuccSeqLp` lies outside
`(CFC.sqrt (invSuccDiagLp.adjoint ∘L invSuccDiagLp)).range`, has `picardIndicator = 0`, and its
regularized Picard indicator tends to `0` as `α → 0⁺`. -/
theorem not_mem_range_cfc_sqrt_invSuccDiagLp_real :
    (invSuccSeqLp (𝕜 := ℝ)) ∉
        (CFC.sqrt (invSuccDiagLp (𝕜 := ℝ).adjoint ∘L invSuccDiagLp)).range ∧
      picardIndicator invSuccSqEig (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
        (invSuccSeqLp (𝕜 := ℝ)) = 0 ∧
      Tendsto (regularizedPicardIndicator invSuccSqEig
          (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (invSuccSeqLp (𝕜 := ℝ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have hterm (n : ℕ) : ‖⟪(invSuccSeqLp (𝕜 := ℝ)), b n⟫_ℝ‖ ^ 2 / invSuccSqEig n = 1 := by
    have hinner : ⟪(invSuccSeqLp (𝕜 := ℝ)), b n⟫_ℝ = ((n + 1 : ℝ)⁻¹) := by
      rw [← inner_conj_symm, ← b.repr_apply_apply]
      rfl
    have hnorm : ‖(n + 1 : ℝ)‖ = (n : ℝ) + 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
    rw [hinner, norm_inv, hnorm, invSuccSqEig_def, div_inv_eq_mul, inv_pow,
      inv_mul_cancel₀ (by positivity)]
  have hnsum :
      ¬ Summable (fun n : ℕ ↦ ‖⟪(invSuccSeqLp (𝕜 := ℝ)), b n⟫_ℝ‖ ^ 2 / invSuccSqEig n) := by
    intro hsum
    have h1 : Summable (fun _ : ℕ ↦ (1 : ℝ)) := hsum.congr hterm
    exact absurd h1.tendsto_atTop_zero (by simp)
  have hnotmem : (invSuccSeqLp (𝕜 := ℝ)) ∉
      (CFC.sqrt (invSuccDiagLp (𝕜 := ℝ).adjoint ∘L invSuccDiagLp)).range := by
    rw [mem_range_cfc_sqrt_iff_summable (isPositive_adjoint_comp_self invSuccDiagLp) b
      invSuccSqEig_pos invSuccDiagLp_comp_self_hilbertBasis_eig]
    exact hnsum
  have hind : picardIndicator invSuccSqEig b (invSuccSeqLp (𝕜 := ℝ)) = 0 := by
    rw [picardIndicator_def, tsum_eq_zero_of_not_summable hnsum, inv_zero]
  have hlim : Tendsto (regularizedPicardIndicator invSuccSqEig b (invSuccSeqLp (𝕜 := ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hind ▸ tendsto_regularizedPicardIndicator_nhdsGT_zero b invSuccSqEig_pos invSuccSeqLp_ne_zero
  exact ⟨hnotmem, hind, hlim⟩

/-- Sharpness witness on `lp (fun _ : ℕ ↦ ℂ) 2`: `invSuccSeqLp` lies outside
`(CFC.sqrt (invSuccDiagLp.adjoint ∘L invSuccDiagLp)).range`, has `picardIndicator = 0`, and its
regularized Picard indicator tends to `0` as `α → 0⁺`. -/
theorem not_mem_range_cfc_sqrt_invSuccDiagLp_complex :
    (invSuccSeqLp (𝕜 := ℂ)) ∉
        (CFC.sqrt (invSuccDiagLp (𝕜 := ℂ).adjoint ∘L invSuccDiagLp)).range ∧
      picardIndicator invSuccSqEig (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (invSuccSeqLp (𝕜 := ℂ)) = 0 ∧
      Tendsto (regularizedPicardIndicator invSuccSqEig
          (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (invSuccSeqLp (𝕜 := ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  have hterm (n : ℕ) : ‖⟪(invSuccSeqLp (𝕜 := ℂ)), b n⟫_ℂ‖ ^ 2 / invSuccSqEig n = 1 := by
    have hinner : ⟪(invSuccSeqLp (𝕜 := ℂ)), b n⟫_ℂ = star ((n + 1 : ℂ)⁻¹) := by
      rw [← inner_conj_symm, ← b.repr_apply_apply]
      rfl
    have hnorm : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
      have hcast : ((n + 1 : ℕ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
      rw [← hcast, Complex.norm_natCast]
      push_cast
      rfl
    rw [hinner, norm_star, norm_inv, hnorm, invSuccSqEig_def, div_inv_eq_mul, inv_pow,
      inv_mul_cancel₀ (by positivity)]
  have hnsum :
      ¬ Summable (fun n : ℕ ↦ ‖⟪(invSuccSeqLp (𝕜 := ℂ)), b n⟫_ℂ‖ ^ 2 / invSuccSqEig n) := by
    intro hsum
    have h1 : Summable (fun _ : ℕ ↦ (1 : ℝ)) := hsum.congr hterm
    exact absurd h1.tendsto_atTop_zero (by simp)
  have hnotmem : (invSuccSeqLp (𝕜 := ℂ)) ∉
      (CFC.sqrt (invSuccDiagLp (𝕜 := ℂ).adjoint ∘L invSuccDiagLp)).range := by
    rw [mem_range_cfc_sqrt_iff_summable (isPositive_adjoint_comp_self invSuccDiagLp) b
      invSuccSqEig_pos invSuccDiagLp_comp_self_hilbertBasis_eig]
    exact hnsum
  have hind : picardIndicator invSuccSqEig b (invSuccSeqLp (𝕜 := ℂ)) = 0 := by
    rw [picardIndicator_def, tsum_eq_zero_of_not_summable hnsum, inv_zero]
  have hlim : Tendsto (regularizedPicardIndicator invSuccSqEig b (invSuccSeqLp (𝕜 := ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hind ▸ tendsto_regularizedPicardIndicator_nhdsGT_zero b invSuccSqEig_pos invSuccSeqLp_ne_zero
  exact ⟨hnotmem, hind, hlim⟩

/-- Concrete Kirsch--Grinberg range coincidence on `lp (fun _ : ℕ ↦ ℝ) 2` for `B = invSuccDiagLp`
and `T = ContinuousLinearMap.id ℝ _`. -/
theorem range_cfc_sqrt_invSuccDiagLp_comp_id_eq_range_adjoint_real :
    (CFC.sqrt (invSuccDiagLp (𝕜 := ℝ).adjoint ∘L
        .id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∘L invSuccDiagLp)).range =
      (invSuccDiagLp (𝕜 := ℝ)).adjoint.range :=
  range_cfc_sqrt_adjoint_comp_eq_range_adjoint (isSelfAdjoint_iff'.2 adjoint_id) zero_lt_one
    fun y ↦ by
      rw [id_apply, one_mul, norm_sq_eq_re_inner (𝕜 := ℝ)]

/-- Concrete Kirsch--Grinberg range coincidence on `lp (fun _ : ℕ ↦ ℂ) 2` for `B = invSuccDiagLp`
and `T = ContinuousLinearMap.id ℂ _`. -/
theorem range_cfc_sqrt_invSuccDiagLp_comp_id_eq_range_adjoint_complex :
    (CFC.sqrt (invSuccDiagLp (𝕜 := ℂ).adjoint ∘L
        .id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∘L invSuccDiagLp)).range =
      (invSuccDiagLp (𝕜 := ℂ)).adjoint.range :=
  range_cfc_sqrt_adjoint_comp_eq_range_adjoint (isSelfAdjoint_iff'.2 adjoint_id) zero_lt_one
    fun y ↦ by
      rw [id_apply, one_mul, norm_sq_eq_re_inner (𝕜 := ℂ)]

end Witnesses

end ContinuousLinearMap
