/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.SpectralPartition.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Local Lebesgue, Absolutely Continuous, and $\mathrm{AUC}_{\mathrm{loc}}$ Matrix Regularity

Foundational function-space and matrix-variation machinery for continuous-time linear
time-varying (LTV) systems on arbitrary order-connected time intervals `T : Set ℝ`:

1. **`matrixL2Norm`**: canonical $\ell^2$-operator norm of a rectangular or square matrix
   `Matrix ι κ 𝕜` via `Matrix.toLpLin 2 2`, independent of scoped `Matrix` norm instances,
   with Rayleigh, entrywise, adjoint, multiplicative, and Loewner sandwich bounds.
2. **Local regularity predicates on `T : Set ℝ`**: `IsLocallyLpOn`, `IsLocallyL1On`,
   `IsLocallyL2On`, `PaperLib.Dynamics.IsLocallyLInfOn`, and `IsLocallyACOn`, together with
   interval monotonicity, piecewise gluing, Hölder $L^2 \times L^2 \to L^1$ pairing, and
   almost-everywhere exhaustion on arbitrary order-connected intervals `T`.
3. **Locally absolutely upper semicontinuous matrix functions (`IsLocallyAUCOn`)**: the
   $\mathrm{AUC}_{\mathrm{loc}}$ class of Hermitian matrix-valued functions having locally
   bounded variation and an $\varepsilon$--$\delta$ upper-variation bound in the Loewner order,
   yielding a.e. differentiability, stability under locally AC congruence of Loewner-antitone
   families, and rank antitonicity for Loewner-antitone positive semidefinite matrices.

## Main declarations

* `PaperLib.Dynamics.matrixL2Norm`, `PaperLib.Dynamics.norm_toEuclideanLin_le`,
  `PaperLib.Dynamics.matrixL2Norm_le_of_posSemidef_le`,
  `PaperLib.Dynamics.IsHermitian.le_matrixL2Norm_smul_one`.
* `PaperLib.Dynamics.IsLocallyLpOn`, `PaperLib.Dynamics.IsLocallyL1On`,
  `PaperLib.Dynamics.IsLocallyL2On`, `PaperLib.Dynamics.IsLocallyLInfOn`,
  `PaperLib.Dynamics.IsLocallyACOn`, `PaperLib.Dynamics.IsLocallyMatrixACOn`,
  `PaperLib.Dynamics.ae_restrict_of_forall_Icc_subset`.
* `PaperLib.Dynamics.IsLocallyAUCOn`,
  `PaperLib.Dynamics.IsLocallyAUCOn.ae_differentiableAt_apply`,
  `PaperLib.Dynamics.IsLocallyAUCOn.ae_hasDerivAt_apply`,
  `PaperLib.Dynamics.IsLocallyAUCOn.of_antitoneOn`,
  `PaperLib.Dynamics.IsLocallyAUCOn.congr_locallyAC`.
* `PaperLib.Dynamics.antitoneOn_rank_of_antitoneOn_posSemidef`,
  `PaperLib.Dynamics.monotoneOn_finrank_ker_of_antitoneOn_posSemidef`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace PaperLib.Dynamics

section MatrixL2Norm

section BasicNorm

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- Canonical $\ell^2$-operator norm of a matrix `M : Matrix ι κ 𝕜`, defined as the operator
norm of its induced continuous linear map `EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 ι`. -/
noncomputable def matrixL2Norm (M : Matrix ι κ 𝕜) : ℝ :=
  let _ := Classical.decEq κ
  ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin (R := 𝕜) 2 2 M)‖

/-- Definitional unfolding of `PaperLib.Dynamics.matrixL2Norm`. -/
theorem matrixL2Norm_def [DecidableEq κ] (M : Matrix ι κ 𝕜) :
    matrixL2Norm M = ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin (R := 𝕜) 2 2 M)‖ := by
  unfold matrixL2Norm
  congr!

@[simp]
theorem matrixL2Norm_nonneg (M : Matrix ι κ 𝕜) : 0 ≤ matrixL2Norm M := by
  classical exact norm_nonneg _

@[simp]
theorem matrixL2Norm_zero : matrixL2Norm (0 : Matrix ι κ 𝕜) = 0 := by
  classical simp [matrixL2Norm_def]

@[simp]
theorem matrixL2Norm_neg (M : Matrix ι κ 𝕜) : matrixL2Norm (-M) = matrixL2Norm M := by
  classical simp [matrixL2Norm_def]

/-- Action norm bound for `Matrix.toEuclideanLin`: `‖M.toEuclideanLin v‖ ≤ matrixL2Norm M * ‖v‖`. -/
theorem norm_toEuclideanLin_le [DecidableEq κ] (M : Matrix ι κ 𝕜) (v : EuclideanSpace 𝕜 κ) :
    ‖M.toEuclideanLin v‖ ≤ matrixL2Norm M * ‖v‖ := by
  simpa [matrixL2Norm_def, Matrix.toEuclideanLin] using
    (LinearMap.toContinuousLinearMap (Matrix.toLpLin (R := 𝕜) 2 2 M)).le_opNorm v

/-- Characterization of `matrixL2Norm M ≤ C` via uniform Euclidean vector norm bounds. -/
theorem matrixL2Norm_le_iff [DecidableEq κ] {M : Matrix ι κ 𝕜} {C : ℝ} (hC : 0 ≤ C) :
    matrixL2Norm M ≤ C ↔ ∀ v : EuclideanSpace 𝕜 κ, ‖M.toEuclideanLin v‖ ≤ C * ‖v‖ := by
  rw [matrixL2Norm_def, ContinuousLinearMap.opNorm_le_iff hC]
  rfl

/-- Triangle inequality for `matrixL2Norm`. -/
theorem matrixL2Norm_add_le (M N : Matrix ι κ 𝕜) :
    matrixL2Norm (M + N) ≤ matrixL2Norm M + matrixL2Norm N := by
  classical
  rw [matrixL2Norm_def, matrixL2Norm_def, matrixL2Norm_def, map_add, map_add]
  exact norm_add_le _ _

/-- Adjoint invariance for `matrixL2Norm`: `matrixL2Norm Mᴴ = matrixL2Norm M`. -/
@[simp]
theorem matrixL2Norm_conjTranspose (M : Matrix ι κ 𝕜) :
    matrixL2Norm Mᴴ = matrixL2Norm M := by
  classical
  let T : EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 ι :=
    LinearMap.toContinuousLinearMap (Matrix.toLpLin (R := 𝕜) 2 2 M)
  let S : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 κ :=
    LinearMap.toContinuousLinearMap (Matrix.toLpLin (R := 𝕜) 2 2 Mᴴ)
  have hadj : T.adjoint = S := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_right 𝕜 fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪y, M.toEuclideanLin x⟫_𝕜 = ⟪Mᴴ.toEuclideanLin y, x⟫_𝕜
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [matrixL2Norm_def, matrixL2Norm_def]
  change ‖S‖ = ‖T‖
  rw [← hadj]
  exact ContinuousLinearMap.adjoint.norm_map T

/-- Every matrix entry is bounded in norm by `matrixL2Norm M`. -/
theorem norm_apply_le_matrixL2Norm (M : Matrix ι κ 𝕜) (i : ι) (j : κ) :
    ‖M i j‖ ≤ matrixL2Norm M := by
  classical
  let e : EuclideanSpace 𝕜 κ := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  have hi : M.toEuclideanLin e i = M i j := by
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
  calc ‖M i j‖ = ‖M.toEuclideanLin e i‖ := by rw [hi]
    _ ≤ ‖M.toEuclideanLin e‖ := PiLp.norm_apply_le _ i
    _ ≤ matrixL2Norm M * ‖e‖ := norm_toEuclideanLin_le M e
    _ = matrixL2Norm M := by rw [he, mul_one]

/-- Euclidean operator norm bound from entrywise norm bounds. -/
theorem matrixL2Norm_le_card_mul_entry (M : Matrix ι κ 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i j, ‖M i j‖ ≤ C) :
    matrixL2Norm M ≤ Real.sqrt (Fintype.card ι * Fintype.card κ) * C := by
  classical
  refine (matrixL2Norm_le_iff (mul_nonneg (Real.sqrt_nonneg _) hC)).mpr fun v ↦ ?_
  have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤
      (Fintype.card ι * Fintype.card κ : ℝ) * C ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : ι, ‖M.toEuclideanLin v i‖ ^ 2 ≤
        (Fintype.card κ : ℝ) * C ^ 2 * ‖v‖ ^ 2 := by
      intro i
      have hsum : ‖∑ j : κ, M i j * v j‖ ≤ (∑ j : κ, ‖M i j‖ * ‖v j‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset κ))
        (f := fun j ↦ ‖v j‖)
      have hmul : (∑ j : κ, ‖M i j‖ * ‖v j‖) ≤ C * ∑ j : κ, ‖v j‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _)
      have h1 : ‖M.toEuclideanLin v i‖ ≤ C * ∑ j : κ, ‖v j‖ := by
        have happly : M.toEuclideanLin v i = ∑ j : κ, M i j * v j := by
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        calc ‖M.toEuclideanLin v i‖ = ‖∑ j : κ, M i j * v j‖ := by rw [happly]
          _ ≤ ∑ j : κ, ‖M i j‖ * ‖v j‖ := hsum
          _ ≤ C * ∑ j : κ, ‖v j‖ := hmul
      have hsq1 : ‖M.toEuclideanLin v i‖ ^ 2 ≤ (C * ∑ j : κ, ‖v j‖) ^ 2 := by
        nlinarith [norm_nonneg (M.toEuclideanLin v i)]
      have hsq2 : (C * ∑ j : κ, ‖v j‖) ^ 2 = C ^ 2 * (∑ j : κ, ‖v j‖) ^ 2 := by ring
      calc ‖M.toEuclideanLin v i‖ ^ 2
          ≤ C ^ 2 * (∑ j : κ, ‖v j‖) ^ 2 := hsq1.trans_eq hsq2
        _ ≤ C ^ 2 * ((Fintype.card κ : ℝ) * ∑ j : κ, ‖v j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (by simpa [Finset.card_univ] using hcs) (sq_nonneg C)
        _ = (Fintype.card κ : ℝ) * C ^ 2 * ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; ring
    calc ∑ i : ι, ‖M.toEuclideanLin v i‖ ^ 2
        ≤ ∑ _i : ι, ((Fintype.card κ : ℝ) * C ^ 2 * ‖v‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (Fintype.card ι * Fintype.card κ : ℝ) * C ^ 2 * ‖v‖ ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]; ring
  have hrhs_sq : (Real.sqrt (Fintype.card ι * Fintype.card κ) * C * ‖v‖) ^ 2 =
      (Fintype.card ι * Fintype.card κ : ℝ) * C ^ 2 * ‖v‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [← hrhs_sq] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end BasicNorm

/-- Submultiplicativity for `matrixL2Norm`. -/
theorem matrixL2Norm_mul_le {𝕜 ι κ μ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [Fintype μ]
    (M : Matrix ι μ 𝕜) (N : Matrix μ κ 𝕜) :
    matrixL2Norm (M * N) ≤ matrixL2Norm M * matrixL2Norm N := by
  classical
  refine (matrixL2Norm_le_iff (mul_nonneg (matrixL2Norm_nonneg M)
    (matrixL2Norm_nonneg N))).mpr fun v ↦ ?_
  have hcomp : (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp]
  calc ‖M.toEuclideanLin (N.toEuclideanLin v)‖
      ≤ matrixL2Norm M * ‖N.toEuclideanLin v‖ := norm_toEuclideanLin_le M _
    _ ≤ matrixL2Norm M * (matrixL2Norm N * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le N v) (matrixL2Norm_nonneg M)
    _ = (matrixL2Norm M * matrixL2Norm N) * ‖v‖ := by ring

section LoewnerNorm

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

private lemma star_dotProduct_mulVec_eq_inner [DecidableEq ι] (M : Matrix ι ι 𝕜)
    (v : EuclideanSpace 𝕜 ι) :
    star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ⟪v, M.toEuclideanLin v⟫_𝕜 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- For a positive semidefinite matrix `Q` bounded above in the Loewner order by `k₂ • 1`,
its $\ell^2$-operator norm satisfies `matrixL2Norm Q ≤ k₂`. -/
theorem matrixL2Norm_le_of_posSemidef_le [DecidableEq ι] {Q : Matrix ι ι 𝕜} {k₂ : ℝ}
    (hQ : Q.PosSemidef) (hk₂ : 0 ≤ k₂) (hle : Q ≤ k₂ • (1 : Matrix ι ι 𝕜)) :
    matrixL2Norm Q ≤ k₂ := by
  classical
  refine (matrixL2Norm_le_iff hk₂).mpr fun v ↦ ?_
  have hQ_herm := hQ.isHermitian
  let b := hQ_herm.eigenvectorBasis
  have hspec : ∀ i : ι, 0 ≤ hQ_herm.eigenvalues i ∧ hQ_herm.eigenvalues i ≤ k₂ := by
    intro i
    refine ⟨hQ.eigenvalues_nonneg i, ?_⟩
    have hle_spec := (hQ_herm.le_smul_one_iff_spectrum_le k₂).mp hle
    exact hle_spec (hQ_herm.eigenvalues i)
      (hQ_herm.spectrum_real_eq_range_eigenvalues ▸ Set.mem_range_self i)
  have hbi : ∀ i : ι, Q.toEuclideanLin (b i) = (hQ_herm.eigenvalues i : 𝕜) • b i := by
    intro i
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), b] using hQ_herm.mulVec_eigenvectorBasis i
  have hQv_eq : Q.toEuclideanLin v =
      ∑ i : ι, ((hQ_herm.eigenvalues i : 𝕜) * ⟪b i, v⟫_𝕜) • b i := by
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, hbi, smul_smul, mul_comm]
  have hnorm_Qv : ‖Q.toEuclideanLin v‖ ^ 2 =
      ∑ i : ι, ‖(hQ_herm.eigenvalues i : 𝕜) * ⟪b i, v⟫_𝕜‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (Q.toEuclideanLin v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hQv_eq, b.orthonormal.inner_right_fintype]
  have hv_sq : ‖v‖ ^ 2 = ∑ i : ι, ‖⟪b i, v⟫_𝕜‖ ^ 2 :=
    (b.sum_sq_norm_inner_right v).symm
  have hsq : ‖Q.toEuclideanLin v‖ ^ 2 ≤ (k₂ * ‖v‖) ^ 2 := by
    rw [hnorm_Qv, mul_pow, hv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hspec i).1, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (hspec i).1 hk₂).mpr (hspec i).2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk₂ (norm_nonneg _))).mp hsq

/-- For a positive semidefinite matrix `Q` bounded below in the Loewner order by `k₁ • 1`,
every vector satisfies `k₁ * ‖h‖ ^ 2 ≤ RCLike.re ⟪h, Q.toEuclideanLin h⟫_𝕜`. -/
theorem smul_norm_sq_le_re_inner_of_le [DecidableEq ι] {Q : Matrix ι ι 𝕜} {k₁ : ℝ}
    (hle : k₁ • (1 : Matrix ι ι 𝕜) ≤ Q) (h : EuclideanSpace 𝕜 ι) :
    k₁ * ‖h‖ ^ 2 ≤ RCLike.re ⟪h, Q.toEuclideanLin h⟫_𝕜 := by
  have hpsd : (Q - k₁ • (1 : Matrix ι ι 𝕜)).PosSemidef := Matrix.le_iff.mp hle
  have hnonneg := hpsd.re_dotProduct_nonneg h.ofLp
  have h1 : RCLike.re (star h.ofLp ⬝ᵥ ((Q - k₁ • (1 : Matrix ι ι 𝕜)) *ᵥ h.ofLp)) =
      RCLike.re ⟪h, Q.toEuclideanLin h⟫_𝕜 - k₁ * ‖h‖ ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, map_sub, RCLike.smul_re, star_dotProduct_mulVec_eq_inner,
      show star h.ofLp ⬝ᵥ h.ofLp = ⟪h, h⟫_𝕜 by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  linarith

/-- For a positive semidefinite matrix `Q` bounded above in the Loewner order by `k₂ • 1`,
every vector satisfies `RCLike.re ⟪h, Q.toEuclideanLin h⟫_𝕜 ≤ k₂ * ‖h‖ ^ 2`. -/
theorem re_inner_le_smul_norm_sq_of_le [DecidableEq ι] {Q : Matrix ι ι 𝕜} {k₂ : ℝ}
    (hle : Q ≤ k₂ • (1 : Matrix ι ι 𝕜)) (h : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪h, Q.toEuclideanLin h⟫_𝕜 ≤ k₂ * ‖h‖ ^ 2 := by
  have hpsd : (k₂ • (1 : Matrix ι ι 𝕜) - Q).PosSemidef := Matrix.le_iff.mp hle
  have hnonneg := hpsd.re_dotProduct_nonneg h.ofLp
  have h1 : RCLike.re (star h.ofLp ⬝ᵥ ((k₂ • (1 : Matrix ι ι 𝕜) - Q) *ᵥ h.ofLp)) =
      k₂ * ‖h‖ ^ 2 - RCLike.re ⟪h, Q.toEuclideanLin h⟫_𝕜 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, map_sub, RCLike.smul_re, star_dotProduct_mulVec_eq_inner,
      show star h.ofLp ⬝ᵥ h.ofLp = ⟪h, h⟫_𝕜 by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  linarith

/-- Any Hermitian matrix `M` satisfies `M ≤ matrixL2Norm M • 1` in the Loewner order. -/
theorem IsHermitian.le_matrixL2Norm_smul_one [DecidableEq ι] {M : Matrix ι ι 𝕜}
    (hM : M.IsHermitian) : M ≤ matrixL2Norm M • (1 : Matrix ι ι 𝕜) := by
  rw [Matrix.le_iff]
  have hHerm : ((matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M)).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul] using hM
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨hHerm, fun v ↦ ?_⟩
  let u : EuclideanSpace 𝕜 ι := WithLp.toLp 2 v
  have hself : star (star v ⬝ᵥ ((matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M) *ᵥ v)) =
      star v ⬝ᵥ ((matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M) *ᵥ v) := by
    calc star (star v ⬝ᵥ ((matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M) *ᵥ v))
        = star ((matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M) *ᵥ v) ⬝ᵥ v := by
          rw [Matrix.star_dotProduct, dotProduct_comm, star_star]
      _ = (star v ᵥ* (matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M)ᴴ) ⬝ᵥ v := by
          rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ ((matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M) *ᵥ v) := by
          rw [hHerm.eq, Matrix.dotProduct_mulVec]
  have him : RCLike.im (star v ⬝ᵥ ((matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M) *ᵥ v)) = 0 :=
    RCLike.conj_eq_iff_im.mp hself
  have hre_eq : RCLike.re (star v ⬝ᵥ ((matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M) *ᵥ v)) =
      matrixL2Norm M * ‖u‖ ^ 2 - RCLike.re ⟪u, M.toEuclideanLin u⟫_𝕜 := by
    change RCLike.re (star u.ofLp ⬝ᵥ ((matrixL2Norm M • (1 : Matrix ι ι 𝕜) - M) *ᵥ u.ofLp)) = _
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, map_sub, RCLike.smul_re, star_dotProduct_mulVec_eq_inner,
      show star u.ofLp ⬝ᵥ u.ofLp = ⟪u, u⟫_𝕜 by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hbound : RCLike.re ⟪u, M.toEuclideanLin u⟫_𝕜 ≤ matrixL2Norm M * ‖u‖ ^ 2 := by
    calc RCLike.re ⟪u, M.toEuclideanLin u⟫_𝕜
        ≤ ‖⟪u, M.toEuclideanLin u⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖u‖ * ‖M.toEuclideanLin u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (matrixL2Norm M * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M u) (norm_nonneg u)
      _ = matrixL2Norm M * ‖u‖ ^ 2 := by ring
  exact RCLike.nonneg_iff.mpr ⟨by linarith, him⟩

end LoewnerNorm

end MatrixL2Norm

section LocalRegularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Local $L^p$ membership on compact subintervals of `T : Set ℝ`. -/
@[expose] def IsLocallyLpOn (p : ℝ≥0∞) (T : Set ℝ) (f : ℝ → E) : Prop :=
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → MemLp f p (volume.restrict (Icc a b))

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyLpOn`. -/
theorem isLocallyLpOn_def (p : ℝ≥0∞) (T : Set ℝ) (f : ℝ → E) :
    IsLocallyLpOn p T f =
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → MemLp f p (volume.restrict (Icc a b)) := rfl

@[grind =]
theorem isLocallyLpOn_iff {p : ℝ≥0∞} {T : Set ℝ} {f : ℝ → E} :
    IsLocallyLpOn p T f ↔
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → MemLp f p (volume.restrict (Icc a b)) := Iff.rfl

/-- Local $L^1$ integrability on `T : Set ℝ`. -/
abbrev IsLocallyL1On (T : Set ℝ) (f : ℝ → E) : Prop := IsLocallyLpOn 1 T f

/-- Local $L^2$ integrability on `T : Set ℝ`. -/
abbrev IsLocallyL2On (T : Set ℝ) (f : ℝ → E) : Prop := IsLocallyLpOn 2 T f

/-- Local $L^\infty$ essential boundedness on `T : Set ℝ`. -/
abbrev IsLocallyLInfOn (T : Set ℝ) (f : ℝ → E) : Prop := IsLocallyLpOn ⊤ T f

/-- Local absolute continuity on every compact subinterval `[a, b] ⊆ T`. -/
@[expose] def IsLocallyACOn (T : Set ℝ) (f : ℝ → E) : Prop :=
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → AbsolutelyContinuousOnInterval f a b

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyACOn`. -/
theorem isLocallyACOn_def (T : Set ℝ) (f : ℝ → E) :
    IsLocallyACOn T f =
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → AbsolutelyContinuousOnInterval f a b := rfl

@[grind =]
theorem isLocallyACOn_iff {T : Set ℝ} {f : ℝ → E} :
    IsLocallyACOn T f ↔
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → AbsolutelyContinuousOnInterval f a b := Iff.rfl

theorem isLocallyLpOn_zero (p : ℝ≥0∞) (T : Set ℝ) : IsLocallyLpOn p T (0 : ℝ → E) :=
  fun _ _ _ _ ↦ MemLp.zero

theorem isLocallyLpOn_const (p : ℝ≥0∞) (T : Set ℝ) (c : E) :
    IsLocallyLpOn p T (fun _ ↦ c) := by
  intro a b _ _
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  exact memLp_const c

theorem IsLocallyLpOn.add {p : ℝ≥0∞} {T : Set ℝ} {f g : ℝ → E}
    (hf : IsLocallyLpOn p T f) (hg : IsLocallyLpOn p T g) :
    IsLocallyLpOn p T (fun t ↦ f t + g t) :=
  fun a b hab hsub ↦ (hf a b hab hsub).add (hg a b hab hsub)

theorem IsLocallyLpOn.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} {T : Set ℝ} {f : ℝ → E} (c : 𝕜) (hf : IsLocallyLpOn p T f) :
    IsLocallyLpOn p T (fun t ↦ c • f t) :=
  fun a b hab hsub ↦ (hf a b hab hsub).const_smul c

theorem IsLocallyLpOn.mono_set {p : ℝ≥0∞} {T₁ T₂ : Set ℝ} {f : ℝ → E}
    (hf : IsLocallyLpOn p T₂ f) (hsub : T₁ ⊆ T₂) : IsLocallyLpOn p T₁ f :=
  fun a b hab h ↦ hf a b hab (h.trans hsub)

theorem IsLocallyLpOn.mono_exponent {p q : ℝ≥0∞} {T : Set ℝ} {f : ℝ → E}
    (hf : IsLocallyLpOn q T f) (hpq : p ≤ q) : IsLocallyLpOn p T f := by
  intro a b hab hsub
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  exact (hf a b hab hsub).mono_exponent hpq

theorem IsLocallyL1On.integrableOn {T : Set ℝ} {f : ℝ → E}
    (hf : IsLocallyL1On T f) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    IntegrableOn f (Icc a b) :=
  memLp_one_iff_integrable.mp (hf a b hab hsub)

theorem IsLocallyL2On.integrableOn {T : Set ℝ} {f : ℝ → E}
    (hf : IsLocallyL2On T f) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    IntegrableOn f (Icc a b) :=
  IsLocallyL1On.integrableOn (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hab hsub

/-- Concatenating two local $L^2$ signals at a split point `τ` preserves `IsLocallyL2On`. -/
theorem IsLocallyL2On.piecewise {T : Set ℝ} {u₁ u₂ : ℝ → E} (τ : ℝ)
    (h₁ : IsLocallyL2On T u₁) (h₂ : IsLocallyL2On T u₂) :
    IsLocallyL2On T (fun t ↦ if t ≤ τ then u₁ t else u₂ t) := by
  intro a b hab hsub
  have heq : (fun t ↦ if t ≤ τ then u₁ t else u₂ t) =
      Set.piecewise (Iic τ) u₁ u₂ := by
    ext t; simp [Set.piecewise]
  rw [heq]
  exact MemLp.piecewise measurableSet_Iic.nullMeasurableSet
    ((h₁ a b hab hsub).mono_measure Measure.restrict_le_self)
    ((h₂ a b hab hsub).mono_measure Measure.restrict_le_self)

/-- Continuous-bilinear pairing of two locally $L^2$ functions is locally integrable. -/
theorem IsLocallyL2On.integrableOn_bilinear {G : Type*} [NormedAddCommGroup G]
    (B : E → F → G) (C : ℝ≥0) (hBc : Continuous B.uncurry)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    {T : Set ℝ} {f : ℝ → E} {g : ℝ → F}
    (hf : IsLocallyL2On T f) (hg : IsLocallyL2On T g)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    IntegrableOn (fun t ↦ B (f t) (g t)) (Icc a b) := by
  have hf2 := hf a b hab hsub
  have hg2 := hg a b hab hsub
  have : ENNReal.HolderTriple 2 2 1 :=
    ⟨by simpa using ENNReal.add_halves (1 : ℝ≥0∞)⟩
  have hmem : MemLp (fun t ↦ B (f t) (g t)) 1 (volume.restrict (Icc a b)) :=
    MemLp.of_bilin B C hf2 hg2 hBc (Eventually.of_forall fun t ↦ by
      exact_mod_cast hB (f t) (g t))
  exact memLp_one_iff_integrable.mp hmem

/-- Product of a locally $L^\infty$ function with a locally $L^2$ function under a bilinear map
is locally $L^2$. -/
theorem IsLocallyL2On.bilinear_of_lInf {G : Type*} [NormedAddCommGroup G]
    (B : E → F → G) (C : ℝ≥0) (hBc : Continuous B.uncurry)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    {T : Set ℝ} {f : ℝ → E} {g : ℝ → F}
    (hf : IsLocallyLInfOn T f) (hg : IsLocallyL2On T g) :
    IsLocallyL2On T (fun t ↦ B (f t) (g t)) := by
  intro a b hab hsub
  have : ENNReal.HolderTriple ⊤ 2 2 := ⟨by simp⟩
  exact MemLp.of_bilin B C (hf a b hab hsub) (hg a b hab hsub) hBc
    (Eventually.of_forall fun t ↦ by exact_mod_cast hB (f t) (g t))

/-- Continuous image of a continuous-on function is locally $L^2$ on `T`. -/
theorem IsLocallyL2On.of_continuousOn {T : Set ℝ} {f : ℝ → E}
    (hf : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → ContinuousOn f (Icc a b)) :
    IsLocallyL2On T f := by
  intro a b hab hsub
  have hcont := hf a b hab hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  exact MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc) (max M 0)
    (by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun t ht ↦ (hM t ht).trans (le_max_left M 0))

theorem IsLocallyACOn.continuousOn {T : Set ℝ} {f : ℝ → E}
    (hf : IsLocallyACOn T f) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    ContinuousOn f (Icc a b) :=
  (hf a b hab hsub).continuousOn.mono (by rw [uIcc_of_le hab])

theorem IsLocallyACOn.add {T : Set ℝ} {f g : ℝ → E}
    (hf : IsLocallyACOn T f) (hg : IsLocallyACOn T g) :
    IsLocallyACOn T (fun t ↦ f t + g t) :=
  fun a b hab hsub ↦ (hf a b hab hsub).add (hg a b hab hsub)

theorem IsLocallyACOn.sub {T : Set ℝ} {f g : ℝ → E}
    (hf : IsLocallyACOn T f) (hg : IsLocallyACOn T g) :
    IsLocallyACOn T (fun t ↦ f t - g t) :=
  fun a b hab hsub ↦ (hf a b hab hsub).sub (hg a b hab hsub)

/-- Any order-connected subset `T ⊆ ℝ` is covered a.e. by countably many compact subintervals
contained in `T`. -/
theorem ae_restrict_of_forall_Icc_subset {T : Set ℝ} (hT : T.OrdConnected)
    {P : ℝ → Prop}
    (hP : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → ∀ᵐ t ∂volume.restrict (Icc a b), P t) :
    ∀ᵐ t ∂volume.restrict T, P t := by
  let S : Set ℝ :=
    ⋃ (p : { q : ℚ × ℚ // (q.1 : ℝ) ≤ q.2 ∧ Icc (q.1 : ℝ) q.2 ⊆ T }),
      Icc (p.1.1 : ℝ) p.1.2
  have hS_ae : ∀ᵐ t ∂volume.restrict S, P t := by
    rw [ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)]
    have h_all : ∀ p : { q : ℚ × ℚ // (q.1 : ℝ) ≤ q.2 ∧ Icc (q.1 : ℝ) q.2 ⊆ T },
        ∀ᵐ t, t ∈ Icc (p.1.1 : ℝ) p.1.2 → P t := fun p ↦
      (ae_restrict_iff' measurableSet_Icc).mp (hP p.1.1 p.1.2 p.2.1 p.2.2)
    filter_upwards [ae_all_iff.mpr h_all] with t ht htS
    rcases mem_iUnion.mp htS with ⟨p, hp⟩
    exact ht p hp
  have hdiff_sub : T \ S ⊆
      { t ∈ T | (∀ x ∈ T, t ≤ x) ∨ (∀ x ∈ T, x ≤ t) } := by
    intro t ⟨htT, htS⟩
    refine ⟨htT, ?_⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨x₁, hx₁T, hx₁lt⟩, ⟨x₂, hx₂T, hx₂gt⟩⟩
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn hx₁lt
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn hx₂gt
    have hq_le : (q₁ : ℝ) ≤ q₂ := hq₁_hi.le.trans hq₂_lo.le
    have hIcc_sub : Icc (q₁ : ℝ) q₂ ⊆ T := fun z hz ↦
      hT.out hx₁T hx₂T ⟨hq₁_lo.le.trans hz.1, hz.2.trans hq₂_hi.le⟩
    exact htS (mem_iUnion.mpr ⟨⟨(q₁, q₂), hq_le, hIcc_sub⟩, hq₁_hi.le, hq₂_lo.le⟩)
  have hL_sub : { t ∈ T | ∀ x ∈ T, t ≤ x }.Subsingleton := fun a ha b hb ↦
    le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
  have hR_sub : { t ∈ T | ∀ x ∈ T, x ≤ t }.Subsingleton := fun a ha b hb ↦
    le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
  have hdiff_null : volume (T \ S) = 0 := by
    refine measure_mono_null (hdiff_sub.trans ?_)
      (measure_union_null (hL_sub.measure_zero volume) (hR_sub.measure_zero volume))
    intro t ⟨htT, ht⟩
    rcases ht with h | h
    · exact Or.inl ⟨htT, h⟩
    · exact Or.inr ⟨htT, h⟩
  rw [ae_restrict_iff' hT.measurableSet]
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have h_ae_diff : ∀ᵐ t, t ∉ T \ S := by
    rw [ae_iff]
    convert hdiff_null using 2
    ext x
    simp
  have hS_ae' := (ae_restrict_iff' hS_meas).mp hS_ae
  filter_upwards [hS_ae', h_ae_diff] with t htS hnotdiff htT
  by_cases hmem : t ∈ S
  · exact htS hmem
  · exact (hnotdiff ⟨htT, hmem⟩).elim

end LocalRegularity

section LocallyAUC

section DefsAndDiff

variable {𝕜 ι κ : Type*} [RCLike 𝕜]

/-- Entrywise local absolute continuity of a matrix-valued map `S : ℝ → Matrix ι κ 𝕜` on `T`:
each matrix entry `t ↦ S t i j` is absolutely continuous on every compact `[a, b] ⊆ T`. -/
@[expose] def IsLocallyMatrixACOn (T : Set ℝ) (S : ℝ → Matrix ι κ 𝕜) : Prop :=
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
    ∀ i : ι, ∀ j : κ, AbsolutelyContinuousOnInterval (fun t ↦ S t i j) a b

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyMatrixACOn`. -/
theorem isLocallyMatrixACOn_def (T : Set ℝ) (S : ℝ → Matrix ι κ 𝕜) :
    IsLocallyMatrixACOn T S =
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
        ∀ i : ι, ∀ j : κ, AbsolutelyContinuousOnInterval (fun t ↦ S t i j) a b) := rfl

@[grind =]
theorem isLocallyMatrixACOn_iff {T : Set ℝ} {S : ℝ → Matrix ι κ 𝕜} :
    IsLocallyMatrixACOn T S ↔
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
        ∀ i : ι, ∀ j : κ, AbsolutelyContinuousOnInterval (fun t ↦ S t i j) a b := Iff.rfl

/-- Every `IsLocallyMatrixACOn` matrix map is continuous on compact subintervals of `T`. -/
theorem IsLocallyMatrixACOn.continuousOn {T : Set ℝ} {S : ℝ → Matrix ι κ 𝕜}
    (hS : IsLocallyMatrixACOn T S) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    ContinuousOn S (Icc a b) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    ((hS a b hab hsub i j).continuousOn.mono (by rw [uIcc_of_le hab]))

/-- **Locally absolutely upper semicontinuous (`AUC_loc`) matrix functions** on `T : Set ℝ`.
A matrix-valued map `Q : ℝ → Matrix ι ι 𝕜` belongs to `AUC_loc(T, S^N(𝕜))` if `Q t` is
Hermitian for all `t ∈ T`, every entry `t ↦ Q t i j` has bounded variation on every compact
subinterval `Icc a b ⊆ T`, and on every `Icc a b ⊆ T` it satisfies the $\varepsilon$--$\delta$
upper-variation condition in the Loewner order: for any finite disjoint family of intervals
`[aₖ, bₖ] ⊆ [a, b]` with total length `< δ`, `∑ₖ (Q bₖ - Q aₖ) ≤ ε • 1`. -/
@[expose] def IsLocallyAUCOn [DecidableEq ι]
    (T : Set ℝ) (Q : ℝ → Matrix ι ι 𝕜) : Prop :=
  (∀ t ∈ T, (Q t).IsHermitian) ∧
  (∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
    (∀ i j : ι, BoundedVariationOn (fun t ↦ Q t i j) (Icc a b)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (aₖ bₖ : Fin m → ℝ),
        (∀ i, aₖ i ≤ bₖ i) →
        (∀ i, Icc (aₖ i) (bₖ i) ⊆ Icc a b) →
        Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j))) →
        (∑ i, (bₖ i - aₖ i)) < δ →
        ∑ i, (Q (bₖ i) - Q (aₖ i)) ≤ ε • (1 : Matrix ι ι 𝕜))

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyAUCOn`. -/
theorem isLocallyAUCOn_def [DecidableEq ι]
    (T : Set ℝ) (Q : ℝ → Matrix ι ι 𝕜) :
    IsLocallyAUCOn T Q =
      ((∀ t ∈ T, (Q t).IsHermitian) ∧
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
        (∀ i j : ι, BoundedVariationOn (fun t ↦ Q t i j) (Icc a b)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (m : ℕ) (aₖ bₖ : Fin m → ℝ),
            (∀ i, aₖ i ≤ bₖ i) →
            (∀ i, Icc (aₖ i) (bₖ i) ⊆ Icc a b) →
            Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j))) →
            (∑ i, (bₖ i - aₖ i)) < δ →
            ∑ i, (Q (bₖ i) - Q (aₖ i)) ≤ ε • (1 : Matrix ι ι 𝕜))) := rfl

@[grind =]
theorem isLocallyAUCOn_iff [DecidableEq ι]
    {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜} :
    IsLocallyAUCOn T Q ↔
      ((∀ t ∈ T, (Q t).IsHermitian) ∧
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
        (∀ i j : ι, BoundedVariationOn (fun t ↦ Q t i j) (Icc a b)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (m : ℕ) (aₖ bₖ : Fin m → ℝ),
            (∀ i, aₖ i ≤ bₖ i) →
            (∀ i, Icc (aₖ i) (bₖ i) ⊆ Icc a b) →
            Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j))) →
            (∑ i, (bₖ i - aₖ i)) < δ →
            ∑ i, (Q (bₖ i) - Q (aₖ i)) ≤ ε • (1 : Matrix ι ι 𝕜))) := Iff.rfl

theorem IsLocallyAUCOn.isHermitian [DecidableEq ι]
    {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜}
    (hQ : IsLocallyAUCOn T Q) {t : ℝ} (ht : t ∈ T) : (Q t).IsHermitian :=
  hQ.1 t ht

theorem IsLocallyAUCOn.boundedVariationOn_apply [DecidableEq ι]
    {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜}
    (hQ : IsLocallyAUCOn T Q) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) (i j : ι) :
    BoundedVariationOn (fun t ↦ Q t i j) (Icc a b) :=
  (hQ.2 a b hab hsub).1 i j

/-- Entrywise a.e. differentiability of an `IsLocallyAUCOn` matrix function on `T`. -/
theorem IsLocallyAUCOn.ae_differentiableAt_apply [Finite ι] [DecidableEq ι]
    {T : Set ℝ} (hT : T.OrdConnected)
    {Q : ℝ → Matrix ι ι 𝕜} (hQ : IsLocallyAUCOn T Q) :
    ∀ᵐ t ∂volume.restrict T, ∀ i j : ι, DifferentiableAt ℝ (fun s ↦ Q s i j) t := by
  have : FiniteDimensional ℝ 𝕜 := by infer_instance
  refine ae_restrict_of_forall_Icc_subset hT fun a b hab hsub ↦ ?_
  have h_ij : ∀ i j : ι, ∀ᵐ t, t ∈ Icc a b → DifferentiableAt ℝ (fun s ↦ Q s i j) t := by
    intro i j
    have hbv : BoundedVariationOn (fun s ↦ Q s i j) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hQ.boundedVariationOn_apply hab hsub i j
    filter_upwards [hbv.ae_differentiableAt_of_mem_uIcc] with t ht hmem
    exact ht (uIcc_of_le hab ▸ hmem)
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ h_ij i j] with t ht hmem i j
  exact ht i j hmem

/-- Almost-everywhere entrywise derivative (`HasDerivAt`) of an `IsLocallyAUCOn` matrix map. -/
theorem IsLocallyAUCOn.ae_hasDerivAt_apply [Finite ι] [DecidableEq ι]
    {T : Set ℝ} (hT : T.OrdConnected)
    {Q : ℝ → Matrix ι ι 𝕜} (hQ : IsLocallyAUCOn T Q) :
    ∀ᵐ t ∂volume.restrict T,
      ∀ i j : ι, HasDerivAt (fun s ↦ Q s i j) (deriv (fun s ↦ Q s i j) t) t := by
  filter_upwards [hQ.ae_differentiableAt_apply hT] with t ht i j
  exact (ht i j).hasDerivAt

end DefsAndDiff

private lemma boundedVariationOn_add {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    {s : Set ℝ} (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t ↦ f t + g t) s := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (iSup_le fun ⟨n, u, hu, hs⟩ ↦ ?_)
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [eDist_eq_eNorm_sub, show (f (u (i + 1)) + g (u (i + 1))) -
          (f (u i) + g (u i)) = (f (u (i + 1)) - f (u i)) + (g (u (i + 1)) - g (u i)) by abel]
        exact eNorm_add_le _ _
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu hs) (eVariationOn.sum_le hu hs)

private lemma boundedVariationOn_sub {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    {s : Set ℝ} (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t ↦ f t - g t) s := by
  have hneg : BoundedVariationOn (fun t ↦ -g t) s :=
    LipschitzWith.id.neg.comp_boundedVariationOn hg
  simpa only [sub_eq_add_neg] using boundedVariationOn_add hf hneg

private lemma boundedVariationOn_real_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ℝ → E} {s : Set ℝ} (hf : BoundedVariationOn f s) :
    BoundedVariationOn (fun t ↦ c • f t) s := by
  have hlip : LipschitzWith ‖c‖₊ (fun x : E ↦ c • x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  exact hlip.comp_boundedVariationOn hf

section CongruenceAndRank

variable {𝕜 ι : Type*} [RCLike 𝕜]

private lemma re_inner_polarization_hermitian [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
    (u v : EuclideanSpace 𝕜 ι) :
    (1 / 4 : ℝ) * (RCLike.re ⟪u + v, M.toEuclideanLin (u + v)⟫_𝕜 -
      RCLike.re ⟪u - v, M.toEuclideanLin (u - v)⟫_𝕜) =
      RCLike.re ⟪u, M.toEuclideanLin v⟫_𝕜 := by
  have hsymm : ⟪v, M.toEuclideanLin u⟫_𝕜 = star ⟪u, M.toEuclideanLin v⟫_𝕜 := by
    calc ⟪v, M.toEuclideanLin u⟫_𝕜
        = ⟪M.toEuclideanLin.adjoint v, u⟫_𝕜 := (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪M.toEuclideanLin v, u⟫_𝕜 := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
      _ = star ⟪u, M.toEuclideanLin v⟫_𝕜 := (inner_conj_symm _ _).symm
  have hexp :
      ⟪u + v, M.toEuclideanLin (u + v)⟫_𝕜 - ⟪u - v, M.toEuclideanLin (u - v)⟫_𝕜 =
        (2 : ℝ) • ⟪u, M.toEuclideanLin v⟫_𝕜 + (2 : ℝ) • ⟪v, M.toEuclideanLin u⟫_𝕜 := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    module
  have hre : RCLike.re (⟪u + v, M.toEuclideanLin (u + v)⟫_𝕜 -
      ⟪u - v, M.toEuclideanLin (u - v)⟫_𝕜) = 4 * RCLike.re ⟪u, M.toEuclideanLin v⟫_𝕜 := by
    rw [hexp, map_add, RCLike.smul_re, RCLike.smul_re, hsymm, RCLike.star_def, RCLike.conj_re]
    ring
  rw [← map_sub, hre]
  ring

private lemma inner_single_toEuclideanLin [Fintype ι] [DecidableEq ι] (M : Matrix ι ι 𝕜) (i j : ι) :
    ⟪EuclideanSpace.single i (1 : 𝕜), M.toEuclideanLin (EuclideanSpace.single j (1 : 𝕜))⟫_𝕜 =
      M i j := by
  simp [EuclideanSpace.inner_single_left, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_single]

private lemma re_neg_I_mul_rclike (z : 𝕜) :
    RCLike.re ((-RCLike.I : 𝕜) * z) = RCLike.im z := by
  rw [neg_mul, map_neg, RCLike.I_mul_re, neg_neg]

private lemma norm_I_le_one_rclike : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rcases RCLike.I_mul_I (K := 𝕜) with h0 | h1
  · simp [h0]
  · have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by
      calc ‖(RCLike.I : 𝕜)‖ ^ 2 = ‖(RCLike.I : 𝕜) * RCLike.I‖ := by rw [sq, norm_mul]
        _ = ‖(-1 : 𝕜)‖ := by rw [h1]
        _ = 1 := by simp
    nlinarith [norm_nonneg (RCLike.I : 𝕜)]

/-- Helper: every Loewner-antitone Hermitian family has entrywise bounded variation on compact
subintervals via quadratic-form polarization. -/
private lemma boundedVariationOn_apply_of_antitoneOn_isHermitian [Finite ι]
    {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜}
    (hHerm : ∀ t ∈ T, (Q t).IsHermitian) (hAnti : AntitoneOn Q T)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) (i j : ι) :
    BoundedVariationOn (fun t ↦ Q t i j) (Icc a b) := by
  classical
  cases nonempty_fintype ι
  have h_re_quad : ∀ v : EuclideanSpace 𝕜 ι,
      BoundedVariationOn (fun t ↦ RCLike.re ⟪v, (Q t).toEuclideanLin v⟫_𝕜) (Icc a b) := by
    intro v
    have hanti_v : AntitoneOn (fun t ↦ RCLike.re ⟪v, (Q t).toEuclideanLin v⟫_𝕜) (Icc a b) := by
      intro s hs t ht hst
      have hle : Q t ≤ Q s := hAnti (hsub hs) (hsub ht) hst
      have hpsd : (Q s - Q t).PosSemidef := Matrix.le_iff.mp hle
      have hnn := hpsd.re_dotProduct_nonneg v.ofLp
      have heq : RCLike.re (star v.ofLp ⬝ᵥ ((Q s - Q t) *ᵥ v.ofLp)) =
          RCLike.re ⟪v, (Q s).toEuclideanLin v⟫_𝕜 - RCLike.re ⟪v, (Q t).toEuclideanLin v⟫_𝕜 := by
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub,
          star_dotProduct_mulVec_eq_inner, star_dotProduct_mulVec_eq_inner]
      linarith
    have hmono : MonotoneOn (fun t ↦ -RCLike.re ⟪v, (Q t).toEuclideanLin v⟫_𝕜) (Icc a b) :=
      fun s hs t ht hst ↦ neg_le_neg (hanti_v hs ht hst)
    have hbdd : ∀ t ∈ Icc a b, |-RCLike.re ⟪v, (Q t).toEuclideanLin v⟫_𝕜| ≤
        max |RCLike.re ⟪v, (Q a).toEuclideanLin v⟫_𝕜|
          |RCLike.re ⟪v, (Q b).toEuclideanLin v⟫_𝕜| := fun t ht ↦ by
      rw [abs_neg]
      have h1 : RCLike.re ⟪v, (Q t).toEuclideanLin v⟫_𝕜 ≤
          RCLike.re ⟪v, (Q a).toEuclideanLin v⟫_𝕜 := hanti_v (left_mem_Icc.mpr hab) ht ht.1
      have h2 : RCLike.re ⟪v, (Q b).toEuclideanLin v⟫_𝕜 ≤
          RCLike.re ⟪v, (Q t).toEuclideanLin v⟫_𝕜 := hanti_v ht (right_mem_Icc.mpr hab) ht.2
      have hlo : -max |RCLike.re ⟪v, (Q a).toEuclideanLin v⟫_𝕜|
          |RCLike.re ⟪v, (Q b).toEuclideanLin v⟫_𝕜| ≤
          RCLike.re ⟪v, (Q b).toEuclideanLin v⟫_𝕜 :=
        (neg_le_neg (le_max_right _ _)).trans (neg_abs_le _)
      have hhi : RCLike.re ⟪v, (Q a).toEuclideanLin v⟫_𝕜 ≤
          max |RCLike.re ⟪v, (Q a).toEuclideanLin v⟫_𝕜|
            |RCLike.re ⟪v, (Q b).toEuclideanLin v⟫_𝕜| :=
        (le_abs_self _).trans (le_max_left _ _)
      exact abs_le.mpr ⟨hlo.trans h2, h1.trans hhi⟩
    have hbv_neg := LipschitzWith.id.neg.comp_boundedVariationOn (hmono.boundedVariationOn hbdd)
    refine ne_top_of_le_ne_top hbv_neg (le_of_eq (eVariationOn.congr fun t _ ↦ ?_))
    exact (neg_neg _).symm
  let ei : EuclideanSpace 𝕜 ι := EuclideanSpace.single i 1
  let ej : EuclideanSpace 𝕜 ι := EuclideanSpace.single j 1
  have h_re_ij : BoundedVariationOn (fun t ↦ RCLike.re (Q t i j)) (Icc a b) := by
    have hbv := boundedVariationOn_real_smul (1 / 4 : ℝ)
      (boundedVariationOn_sub (h_re_quad (ei + ej)) (h_re_quad (ei - ej)))
    refine ne_top_of_le_ne_top hbv (le_of_eq (eVariationOn.congr fun t ht ↦ ?_))
    change RCLike.re (Q t i j) = (1 / 4 : ℝ) *
      (RCLike.re ⟪ei + ej, (Q t).toEuclideanLin (ei + ej)⟫_𝕜 -
        RCLike.re ⟪ei - ej, (Q t).toEuclideanLin (ei - ej)⟫_𝕜)
    rw [re_inner_polarization_hermitian (hHerm t (hsub ht)) ei ej,
      inner_single_toEuclideanLin]
  have h_im_ij : BoundedVariationOn (fun t ↦ RCLike.im (Q t i j)) (Icc a b) := by
    let w : EuclideanSpace 𝕜 ι := (-RCLike.I : 𝕜) • ej
    have hbv := boundedVariationOn_real_smul (1 / 4 : ℝ)
      (boundedVariationOn_sub (h_re_quad (ei + w)) (h_re_quad (ei - w)))
    refine ne_top_of_le_ne_top hbv (le_of_eq (eVariationOn.congr fun t ht ↦ ?_))
    change RCLike.im (Q t i j) = (1 / 4 : ℝ) *
      (RCLike.re ⟪ei + w, (Q t).toEuclideanLin (ei + w)⟫_𝕜 -
        RCLike.re ⟪ei - w, (Q t).toEuclideanLin (ei - w)⟫_𝕜)
    rw [re_inner_polarization_hermitian (hHerm t (hsub ht)) ei w]
    simp only [w, map_smul, inner_smul_right]
    change RCLike.im (Q t i j) = RCLike.re ((-RCLike.I : 𝕜) * ⟪ei, (Q t).toEuclideanLin ej⟫_𝕜)
    rw [inner_single_toEuclideanLin]
    exact (re_neg_I_mul_rclike (Q t i j)).symm
  have h_re_lift : BoundedVariationOn (fun t ↦ (RCLike.re (Q t i j) : 𝕜)) (Icc a b) :=
    (RCLike.lipschitzWith_ofReal (K := 𝕜)).comp_boundedVariationOn h_re_ij
  have h_im_lift :
      BoundedVariationOn (fun t ↦ (RCLike.im (Q t i j) : 𝕜) * RCLike.I) (Icc a b) := by
    have hlip : LipschitzWith 1 (fun r : ℝ ↦ (r : 𝕜) * RCLike.I) :=
      LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm, ← sub_mul, ← RCLike.ofReal_sub, norm_mul,
          RCLike.norm_ofReal, NNReal.coe_one, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) norm_I_le_one_rclike
    exact hlip.comp_boundedVariationOn h_im_ij
  have hsum := boundedVariationOn_add h_re_lift h_im_lift
  refine ne_top_of_le_ne_top hsum (le_of_eq (eVariationOn.congr fun t _ ↦ ?_))
  exact (RCLike.re_add_im (Q t i j)).symm

/-- Every Loewner-antitone Hermitian matrix family on `T` belongs to `AUC_loc(T)`. -/
theorem IsLocallyAUCOn.of_antitoneOn [Finite ι] [DecidableEq ι] {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜}
    (hHerm : ∀ t ∈ T, (Q t).IsHermitian) (hAnti : AntitoneOn Q T) :
    IsLocallyAUCOn T Q := by
  refine ⟨hHerm, fun a b hab hsub ↦ ⟨fun i j ↦ boundedVariationOn_apply_of_antitoneOn_isHermitian
    hHerm hAnti hab hsub i j, fun ε hε ↦ ⟨1, zero_lt_one, fun m aₖ bₖ hle hsubk _ _ ↦ ?_⟩⟩⟩
  have hsum_nonpos : ∑ i : Fin m, (Q (bₖ i) - Q (aₖ i)) ≤ 0 := by
    have hle_zero : ∀ i : Fin m, Q (bₖ i) - Q (aₖ i) ≤ 0 := fun i ↦
      sub_nonpos.mpr (hAnti (hsub (hsubk i (left_mem_Icc.mpr (hle i))))
        (hsub (hsubk i (right_mem_Icc.mpr (hle i)))) (hle i))
    simpa only [Finset.sum_const_zero] using Finset.sum_le_sum fun i _ ↦ hle_zero i
  have hε_nonneg : (0 : Matrix ι ι 𝕜) ≤ ε • (1 : Matrix ι ι 𝕜) :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hε.le)
  exact hsum_nonpos.trans hε_nonneg

variable [Fintype ι]

private lemma boundedVariationOn_apply_matrix_mul
    {A B : ℝ → Matrix ι ι 𝕜} {s : Set ℝ}
    (hA : ∀ i j : ι, BoundedVariationOn (fun t ↦ A t i j) s)
    (hB : ∀ i j : ι, BoundedVariationOn (fun t ↦ B t i j) s) (i j : ι) :
    BoundedVariationOn (fun t ↦ (A t * B t) i j) s := by
  classical
  have hterm : ∀ l : ι, BoundedVariationOn (fun t ↦ A t i l * B t l j) s := fun l ↦
    (hA i l).bilinear_comp (hB l j) (ContinuousLinearMap.mul ℝ 𝕜)
  have hfin : ∀ s' : Finset ι,
      BoundedVariationOn (fun t ↦ ∑ l ∈ s', A t i l * B t l j) s := by
    intro s'
    induction s' using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (show BoundedVariationOn (fun _ : ℝ ↦ (0 : 𝕜)) s from
            ne_top_of_le_ne_top ENNReal.zero_ne_top
              (le_of_eq (eVariationOn.constant_on (Set.subsingleton_of_forall_eq 0
                (by rintro _ ⟨_, _, rfl⟩; rfl)))))
    | @insert l s' hl ih =>
        have hadd := boundedVariationOn_add (hterm l) ih
        refine ne_top_of_le_ne_top hadd (le_of_eq (eVariationOn.congr fun t _ ↦ ?_))
        exact Finset.sum_insert hl
  exact hfin Finset.univ

/-- Stability of `IsLocallyAUCOn` under entrywise locally absolutely continuous congruence of a
Loewner-antitone Hermitian matrix family: if `Q` is `IsLocallyAUCOn`, `AntitoneOn Q T`, and `S`
is `IsLocallyMatrixACOn` on `T`, then `t ↦ (S t)ᴴ * Q t * S t` belongs to `IsLocallyAUCOn T`. -/
theorem IsLocallyAUCOn.congr_locallyAC [DecidableEq ι] {T : Set ℝ} {Q S : ℝ → Matrix ι ι 𝕜}
    (hQ : IsLocallyAUCOn T Q) (hAnti : AntitoneOn Q T) (hS : IsLocallyMatrixACOn T S) :
    IsLocallyAUCOn T (fun t ↦ (S t)ᴴ * Q t * S t) := by
  refine ⟨fun t ht ↦ ?_, fun a b hab hsub ↦ ?_⟩
  · change ((S t)ᴴ * Q t * S t)ᴴ = (S t)ᴴ * Q t * S t
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (hQ.isHermitian ht).eq, Matrix.mul_assoc]
  · have hQ_bv : ∀ i j : ι, BoundedVariationOn (fun t ↦ Q t i j) (Icc a b) :=
      hQ.boundedVariationOn_apply hab hsub
    have hS_ac : ∀ i j : ι, AbsolutelyContinuousOnInterval (fun t ↦ S t i j) a b :=
      hS a b hab hsub
    have hS_bv : ∀ i j : ι, BoundedVariationOn (fun t ↦ S t i j) (Icc a b) := fun i j ↦ by
      simpa only [uIcc_of_le hab] using (hS_ac i j).boundedVariationOn
    have hSh_bv : ∀ i j : ι, BoundedVariationOn (fun t ↦ (S t)ᴴ i j) (Icc a b) := fun i j ↦ by
      refine ne_top_of_le_ne_top (hS_bv j i) (le_of_eq ?_)
      simp only [eVariationOn, edist_dist, dist_eq_norm, Matrix.conjTranspose_apply, ← star_sub,
        norm_star]
    have hShQ_bv : ∀ i j : ι, BoundedVariationOn (fun t ↦ ((S t)ᴴ * Q t) i j) (Icc a b) :=
      boundedVariationOn_apply_matrix_mul hSh_bv hQ_bv
    have hconj_bv : ∀ i j : ι,
        BoundedVariationOn (fun t ↦ ((S t)ᴴ * Q t * S t) i j) (Icc a b) :=
      boundedVariationOn_apply_matrix_mul hShQ_bv hS_bv
    refine ⟨hconj_bv, fun ε hε ↦ ?_⟩
    let CS_ij : ι → ι → ℝ := fun i j ↦
      ‖S a i j‖ + (eVariationOn (fun t ↦ S t i j) (Icc a b)).toReal
    have hCS_ij_nn : ∀ i j : ι, 0 ≤ CS_ij i j := fun i j ↦
      add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
    let CS : ℝ := ∑ i : ι, ∑ j : ι, CS_ij i j
    have hCS_nonneg : 0 ≤ CS :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCS_ij_nn i j
    let CQ_ij : ι → ι → ℝ := fun i j ↦
      ‖Q a i j‖ + (eVariationOn (fun t ↦ Q t i j) (Icc a b)).toReal
    have hCQ_ij_nn : ∀ i j : ι, 0 ≤ CQ_ij i j := fun i j ↦
      add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
    let CQ : ℝ := ∑ i : ι, ∑ j : ι, CQ_ij i j
    have hCQ_nonneg : 0 ≤ CQ :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCQ_ij_nn i j
    have hQ_bdd : ∀ t ∈ Icc a b, ∀ i j : ι, ‖Q t i j‖ ≤ CQ := fun t ht i j ↦ by
      have hed := eVariationOn.edist_le (fun s ↦ Q s i j) ht (left_mem_Icc.mpr hab)
      have hdist : ‖Q t i j - Q a i j‖ ≤ (eVariationOn (fun s ↦ Q s i j) (Icc a b)).toReal := by
        rw [edist_dist, dist_eq_norm] at hed
        have h1 := ENNReal.toReal_mono (hQ_bv i j) hed
        rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h1
      have htri : ‖Q t i j‖ ≤ CQ_ij i j := by
        have h2 := norm_le_norm_add_norm_sub' (Q t i j) (Q a i j)
        dsimp only [CQ_ij]
        linarith
      have h1 : CQ_ij i j ≤ ∑ j' : ι, CQ_ij i j' :=
        Finset.single_le_sum (fun j' _ ↦ hCQ_ij_nn i j') (Finset.mem_univ j)
      have h2 : ∑ j' : ι, CQ_ij i j' ≤ CQ :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hCQ_ij_nn i' j')
          (Finset.mem_univ i)
      exact htri.trans (h1.trans h2)
    have hS_bdd : ∀ t ∈ Icc a b, ∀ i j : ι, ‖S t i j‖ ≤ CS := fun t ht i j ↦ by
      have hed := eVariationOn.edist_le (fun s ↦ S s i j) ht (left_mem_Icc.mpr hab)
      have hdist : ‖S t i j - S a i j‖ ≤ (eVariationOn (fun s ↦ S s i j) (Icc a b)).toReal := by
        rw [edist_dist, dist_eq_norm] at hed
        have h1 := ENNReal.toReal_mono (hS_bv i j) hed
        rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h1
      have htri : ‖S t i j‖ ≤ CS_ij i j := by
        have h2 := norm_le_norm_add_norm_sub' (S t i j) (S a i j)
        dsimp only [CS_ij]
        linarith
      have h1 : CS_ij i j ≤ ∑ j' : ι, CS_ij i j' :=
        Finset.single_le_sum (fun j' _ ↦ hCS_ij_nn i j') (Finset.mem_univ j)
      have h2 : ∑ j' : ι, CS_ij i j' ≤ CS :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hCS_ij_nn i' j')
          (Finset.mem_univ i)
      exact htri.trans (h1.trans h2)
    let K_dim : ℝ := Real.sqrt (Fintype.card ι * Fintype.card ι)
    have hK_dim_nn : 0 ≤ K_dim := Real.sqrt_nonneg _
    let entrySum : Matrix ι ι 𝕜 → ℝ := fun M ↦ ∑ i : ι, ∑ j : ι, ‖M i j‖
    have hentrySum_nn : ∀ M : Matrix ι ι 𝕜, 0 ≤ entrySum M := fun M ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h_l2_le_sum : ∀ M : Matrix ι ι 𝕜, matrixL2Norm M ≤ K_dim * entrySum M := fun M ↦
      matrixL2Norm_le_card_mul_entry M (hentrySum_nn M) fun i j ↦ by
        have h1 : ‖M i j‖ ≤ ∑ j' : ι, ‖M i j'‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
        have h2 : ∑ j' : ι, ‖M i j'‖ ≤ entrySum M :=
          Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ i)
        exact h1.trans h2
    have h_l2_le_const : ∀ (M : Matrix ι ι 𝕜) (B : ℝ), 0 ≤ B → (∀ i j, ‖M i j‖ ≤ B) →
        matrixL2Norm M ≤ K_dim * B := fun M B hB hMB ↦
      matrixL2Norm_le_card_mul_entry M hB hMB
    let C : ℝ := 2 * (K_dim * CQ) * (K_dim * CS) * K_dim + 1
    have hC_pos : 0 < C := by positivity
    by_cases hEmpty : IsEmpty ι
    · refine ⟨1, zero_lt_one, fun m aₖ bₖ _ _ _ _ ↦ ?_⟩
      have : IsEmpty ι := hEmpty
      have hzero : (∑ i : Fin m,
          ((S (bₖ i))ᴴ * Q (bₖ i) * S (bₖ i) - (S (aₖ i))ᴴ * Q (aₖ i) * S (aₖ i))) =
          ε • (1 : Matrix ι ι 𝕜) := by
        ext i; exact isEmptyElim i
      exact hzero.le
    · have hNonempty : Nonempty ι := not_isEmpty_iff.mp hEmpty
      rcases hNonempty with ⟨i₀⟩
      let N_sq : ℝ := (Fintype.card ι : ℝ) * Fintype.card ι
      have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
      have hN_sq_pos : 0 < N_sq := by positivity
      have h_ex_δ : ∀ p : ι × ι, ∃ δ > 0,
          ∀ x ∈ AbsolutelyContinuousOnInterval.disjWithin a b,
            (∑ k ∈ Finset.range x.1, dist (x.2 k).1 (x.2 k).2) < δ →
            (∑ k ∈ Finset.range x.1, dist (S (x.2 k).1 p.1 p.2) (S (x.2 k).2 p.1 p.2)) <
              ε / (C * N_sq) := fun ⟨i, j⟩ ↦ by
        have hac := hS_ac i j
        rw [absolutelyContinuousOnInterval_iff] at hac
        exact hac (ε / (C * N_sq)) (div_pos hε (mul_pos hC_pos hN_sq_pos))
      choose δ_fn hδ_fn_pos hδ_fn using h_ex_δ
      have huniv_ne : (Finset.univ : Finset (ι × ι)).Nonempty :=
        ⟨(i₀, i₀), Finset.mem_univ _⟩
      let δ : ℝ := (Finset.univ : Finset (ι × ι)).inf' huniv_ne δ_fn
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff huniv_ne).mpr fun p _ ↦ hδ_fn_pos p
      refine ⟨δ, hδ_pos, fun m aₖ bₖ hle hsubk hdisj hsum_lt ↦ ?_⟩
      let F : ℕ → ℝ × ℝ := fun k ↦ if hk : k < m then (aₖ ⟨k, hk⟩, bₖ ⟨k, hk⟩) else (a, a)
      have hF_apply : ∀ (k : ℕ) (hk : k < m), F k = (aₖ ⟨k, hk⟩, bₖ ⟨k, hk⟩) := fun k hk ↦
        dite_eq_left hk
      have hF_mem : (m, F) ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
        refine ⟨fun k hk ↦ ?_, fun k hk l hl hkl ↦ ?_⟩
        · have hk' : k < m := Finset.mem_range.mp hk
          dsimp only
          rw [hF_apply k hk', uIcc_of_le hab]
          exact ⟨hsubk ⟨k, hk'⟩ (left_mem_Icc.mpr (hle ⟨k, hk'⟩)),
            hsubk ⟨k, hk'⟩ (right_mem_Icc.mpr (hle ⟨k, hk'⟩))⟩
        · have hk' : k < m := Finset.mem_range.mp hk
          have hl' : l < m := Finset.mem_range.mp hl
          change Disjoint (uIoc (F k).1 (F k).2) (uIoc (F l).1 (F l).2)
          rw [hF_apply k hk', hF_apply l hl', uIoc_of_le (hle ⟨k, hk'⟩),
            uIoc_of_le (hle ⟨l, hl'⟩), Set.disjoint_iff]
          have hne : (⟨k, hk'⟩ : Fin m) ≠ ⟨l, hl'⟩ := fun h ↦ hkl (congrArg Fin.val h)
          have hd := hdisj hne
          rintro x ⟨hx₁, hx₂⟩
          rw [Set.mem_Ioc] at hx₁ hx₂
          let y : ℝ := (max (aₖ ⟨k, hk'⟩) (aₖ ⟨l, hl'⟩) + x) / 2
          have hy₁ : y ∈ Ioo (aₖ ⟨k, hk'⟩) (bₖ ⟨k, hk'⟩) :=
            ⟨by dsimp only [y]; linarith [hx₁.1, le_max_left (aₖ ⟨k, hk'⟩) (aₖ ⟨l, hl'⟩)],
             by dsimp only [y]; linarith [hx₁.2, max_lt hx₁.1 hx₂.1]⟩
          have hy₂ : y ∈ Ioo (aₖ ⟨l, hl'⟩) (bₖ ⟨l, hl'⟩) :=
            ⟨by dsimp only [y]; linarith [hx₂.1, le_max_right (aₖ ⟨k, hk'⟩) (aₖ ⟨l, hl'⟩)],
             by dsimp only [y]; linarith [hx₂.2, max_lt hx₁.1 hx₂.1]⟩
          exact Set.disjoint_left.mp hd hy₁ hy₂
      have hF_len : ∑ k ∈ Finset.range m, dist (F k).1 (F k).2 < δ := by
        have heq : ∑ k ∈ Finset.range m, dist (F k).1 (F k).2 = ∑ k : Fin m, (bₖ k - aₖ k) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k ↦ dist (F k).1 (F k).2)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hF_apply k.1 k.2, Fin.eta, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hle k))]
        rwa [heq]
      have hS_entry_lt : ∀ i j : ι,
          ∑ k : Fin m, ‖S (bₖ k) i j - S (aₖ k) i j‖ ≤ ε / (C * N_sq) := fun i j ↦ by
        have hlen_ij : ∑ k ∈ Finset.range m, dist (F k).1 (F k).2 < δ_fn (i, j) :=
          hF_len.trans_le (Finset.inf'_le δ_fn (Finset.mem_univ (i, j)))
        have hraw := (hδ_fn (i, j) (m, F) hF_mem hlen_ij).le
        have heq : ∑ k ∈ Finset.range m, dist (S (F k).1 i j) (S (F k).2 i j) =
            ∑ k : Fin m, ‖S (bₖ k) i j - S (aₖ k) i j‖ := by
          rw [← Fin.sum_univ_eq_sum_range (fun k ↦ dist (S (F k).1 i j) (S (F k).2 i j))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hF_apply k.1 k.2, Fin.eta, dist_comm, dist_eq_norm]
        rwa [heq] at hraw
      have hS_sum_le : ∑ k : Fin m, entrySum (S (bₖ k) - S (aₖ k)) ≤ ε / C := by
        have hswap : ∑ k : Fin m, entrySum (S (bₖ k) - S (aₖ k)) =
            ∑ i : ι, ∑ j : ι, ∑ k : Fin m, ‖S (bₖ k) i j - S (aₖ k) i j‖ := by
          dsimp only [entrySum, Matrix.sub_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [hswap]
        calc ∑ i : ι, ∑ j : ι, ∑ k : Fin m, ‖S (bₖ k) i j - S (aₖ k) i j‖
            ≤ ∑ _i : ι, ∑ _j : ι, (ε / (C * N_sq)) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hS_entry_lt i j
          _ = N_sq * (ε / (C * N_sq)) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_sq]
              ring
          _ = ε / C := by
              field_simp [hC_pos.ne', hN_sq_pos.ne']
      have h_term : ∀ k : Fin m,
          (S (bₖ k))ᴴ * Q (bₖ k) * S (bₖ k) - (S (aₖ k))ᴴ * Q (aₖ k) * S (aₖ k) ≤
            (C * entrySum (S (bₖ k) - S (aₖ k))) • (1 : Matrix ι ι 𝕜) := by
        intro k
        let D := S (bₖ k) - S (aₖ k)
        let R := Dᴴ * Q (bₖ k) * S (bₖ k) + (S (aₖ k))ᴴ * Q (bₖ k) * D
        have hsplit : (S (bₖ k))ᴴ * Q (bₖ k) * S (bₖ k) - (S (aₖ k))ᴴ * Q (aₖ k) * S (aₖ k) =
            R + (S (aₖ k))ᴴ * (Q (bₖ k) - Q (aₖ k)) * S (aₖ k) := by
          dsimp only [R, D]
          simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
          abel
        have hQb_mem : bₖ k ∈ Icc a b := hsubk k (right_mem_Icc.mpr (hle k))
        have hQa_mem : aₖ k ∈ Icc a b := hsubk k (left_mem_Icc.mpr (hle k))
        have hQb_herm : (Q (bₖ k)).IsHermitian := hQ.isHermitian (hsub hQb_mem)
        have hdiff_nonpos : (S (aₖ k))ᴴ * (Q (bₖ k) - Q (aₖ k)) * S (aₖ k) ≤ 0 := by
          have hanti_k : Q (bₖ k) ≤ Q (aₖ k) :=
            hAnti (hsub hQa_mem) (hsub hQb_mem) (hle k)
          have hpsd : (Q (aₖ k) - Q (bₖ k)).PosSemidef := Matrix.le_iff.mp hanti_k
          have hcong : ((S (aₖ k))ᴴ * (Q (aₖ k) - Q (bₖ k)) * S (aₖ k)).PosSemidef := by
            simpa only [Matrix.mul_assoc, Matrix.conjTranspose_conjTranspose] using
              hpsd.mul_mul_conjTranspose_same (S (aₖ k))ᴴ
          rw [Matrix.le_iff, zero_sub]
          have heq_neg : -((S (aₖ k))ᴴ * (Q (bₖ k) - Q (aₖ k)) * S (aₖ k)) =
              (S (aₖ k))ᴴ * (Q (aₖ k) - Q (bₖ k)) * S (aₖ k) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
            abel
          rwa [heq_neg]
        have hR_herm : R.IsHermitian := by
          have hR_id : R = (S (bₖ k))ᴴ * Q (bₖ k) * S (bₖ k) -
              (S (aₖ k))ᴴ * Q (bₖ k) * S (aₖ k) := by
            dsimp only [R, D]
            simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
            abel
          rw [hR_id]
          change ((S (bₖ k))ᴴ * Q (bₖ k) * S (bₖ k) - (S (aₖ k))ᴴ * Q (bₖ k) * S (aₖ k))ᴴ = _
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hQb_herm.eq, Matrix.mul_assoc, Matrix.mul_assoc]
        have hR_norm : matrixL2Norm R ≤ C * entrySum D := by
          have h1 : matrixL2Norm (Dᴴ * Q (bₖ k) * S (bₖ k)) ≤
              matrixL2Norm D * (matrixL2Norm (Q (bₖ k)) * matrixL2Norm (S (bₖ k))) := by
            calc matrixL2Norm (Dᴴ * Q (bₖ k) * S (bₖ k))
                ≤ matrixL2Norm (Dᴴ * Q (bₖ k)) * matrixL2Norm (S (bₖ k)) := matrixL2Norm_mul_le _ _
              _ ≤ (matrixL2Norm Dᴴ * matrixL2Norm (Q (bₖ k))) * matrixL2Norm (S (bₖ k)) :=
                  mul_le_mul_of_nonneg_right (matrixL2Norm_mul_le _ _) (matrixL2Norm_nonneg _)
              _ = matrixL2Norm D * (matrixL2Norm (Q (bₖ k)) * matrixL2Norm (S (bₖ k))) := by
                  rw [matrixL2Norm_conjTranspose, mul_assoc]
          have h2 : matrixL2Norm ((S (aₖ k))ᴴ * Q (bₖ k) * D) ≤
              matrixL2Norm (S (aₖ k)) * (matrixL2Norm (Q (bₖ k)) * matrixL2Norm D) := by
            calc matrixL2Norm ((S (aₖ k))ᴴ * Q (bₖ k) * D)
                ≤ matrixL2Norm ((S (aₖ k))ᴴ * Q (bₖ k)) * matrixL2Norm D := matrixL2Norm_mul_le _ _
              _ ≤ (matrixL2Norm (S (aₖ k))ᴴ * matrixL2Norm (Q (bₖ k))) * matrixL2Norm D :=
                  mul_le_mul_of_nonneg_right (matrixL2Norm_mul_le _ _) (matrixL2Norm_nonneg _)
              _ = matrixL2Norm (S (aₖ k)) * (matrixL2Norm (Q (bₖ k)) * matrixL2Norm D) := by
                  rw [matrixL2Norm_conjTranspose, mul_assoc]
          have hQ_l2 : matrixL2Norm (Q (bₖ k)) ≤ K_dim * CQ :=
            h_l2_le_const _ CQ hCQ_nonneg (hQ_bdd _ hQb_mem)
          have hSb_l2 : matrixL2Norm (S (bₖ k)) ≤ K_dim * CS :=
            h_l2_le_const _ CS hCS_nonneg (hS_bdd _ hQb_mem)
          have hSa_l2 : matrixL2Norm (S (aₖ k)) ≤ K_dim * CS :=
            h_l2_le_const _ CS hCS_nonneg (hS_bdd _ hQa_mem)
          have hD_l2 : matrixL2Norm D ≤ K_dim * entrySum D := h_l2_le_sum D
          have hp1 : matrixL2Norm D * (matrixL2Norm (Q (bₖ k)) * matrixL2Norm (S (bₖ k))) ≤
              (K_dim * entrySum D) * ((K_dim * CQ) * (K_dim * CS)) :=
            mul_le_mul hD_l2
              (mul_le_mul hQ_l2 hSb_l2 (matrixL2Norm_nonneg _) (mul_nonneg hK_dim_nn hCQ_nonneg))
              (mul_nonneg (matrixL2Norm_nonneg _) (matrixL2Norm_nonneg _))
              (mul_nonneg hK_dim_nn (hentrySum_nn D))
          have hp2 : matrixL2Norm (S (aₖ k)) * (matrixL2Norm (Q (bₖ k)) * matrixL2Norm D) ≤
              (K_dim * CS) * ((K_dim * CQ) * (K_dim * entrySum D)) :=
            mul_le_mul hSa_l2
              (mul_le_mul hQ_l2 hD_l2 (matrixL2Norm_nonneg _) (mul_nonneg hK_dim_nn hCQ_nonneg))
              (mul_nonneg (matrixL2Norm_nonneg _) (matrixL2Norm_nonneg _))
              (mul_nonneg hK_dim_nn hCS_nonneg)
          have hR_sum : matrixL2Norm R ≤ 2 * (K_dim * CQ) * (K_dim * CS) * K_dim * entrySum D := by
            calc matrixL2Norm R
                ≤ matrixL2Norm (Dᴴ * Q (bₖ k) * S (bₖ k)) +
                    matrixL2Norm ((S (aₖ k))ᴴ * Q (bₖ k) * D) := matrixL2Norm_add_le _ _
              _ ≤ (K_dim * entrySum D) * ((K_dim * CQ) * (K_dim * CS)) +
                    (K_dim * CS) * ((K_dim * CQ) * (K_dim * entrySum D)) :=
                  add_le_add (h1.trans hp1) (h2.trans hp2)
              _ = 2 * (K_dim * CQ) * (K_dim * CS) * K_dim * entrySum D := by ring
          calc matrixL2Norm R ≤ 2 * (K_dim * CQ) * (K_dim * CS) * K_dim * entrySum D := hR_sum
            _ ≤ (2 * (K_dim * CQ) * (K_dim * CS) * K_dim + 1) * entrySum D :=
                mul_le_mul_of_nonneg_right (by linarith) (hentrySum_nn D)
        have hR_le : R ≤ (C * entrySum D) • (1 : Matrix ι ι 𝕜) := by
          refine (IsHermitian.le_matrixL2Norm_smul_one hR_herm).trans ?_
          rw [← sub_nonneg, ← sub_smul, Matrix.nonneg_iff_posSemidef]
          exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hR_norm)
        calc (S (bₖ k))ᴴ * Q (bₖ k) * S (bₖ k) - (S (aₖ k))ᴴ * Q (aₖ k) * S (aₖ k)
            = R + (S (aₖ k))ᴴ * (Q (bₖ k) - Q (aₖ k)) * S (aₖ k) := hsplit
          _ ≤ R + 0 := add_le_add_right hdiff_nonpos R
          _ = R := add_zero R
          _ ≤ (C * entrySum D) • (1 : Matrix ι ι 𝕜) := hR_le
      calc ∑ k : Fin m,
            ((S (bₖ k))ᴴ * Q (bₖ k) * S (bₖ k) - (S (aₖ k))ᴴ * Q (aₖ k) * S (aₖ k))
          ≤ ∑ k : Fin m, (C * entrySum (S (bₖ k) - S (aₖ k))) • (1 : Matrix ι ι 𝕜) :=
            Finset.sum_le_sum fun k _ ↦ h_term k
        _ = (C * ∑ k : Fin m, entrySum (S (bₖ k) - S (aₖ k))) • (1 : Matrix ι ι 𝕜) := by
            rw [← Finset.sum_smul, ← Finset.mul_sum]
        _ ≤ ε • (1 : Matrix ι ι 𝕜) := by
            rw [← sub_nonneg, ← sub_smul, Matrix.nonneg_iff_posSemidef]
            refine Matrix.PosSemidef.one.smul (sub_nonneg.mpr ?_)
            have hmul := mul_le_mul_of_nonneg_left hS_sum_le hC_pos.le
            rwa [mul_div_cancel₀ _ hC_pos.ne'] at hmul

/-- Kernel dimension monotonicity: for a Loewner-antitone positive semidefinite matrix family
`Q` on `T`, `t ↦ Module.finrank 𝕜 (LinearMap.ker (Q t).toEuclideanLin)` is monotone on `T`. -/
theorem monotoneOn_finrank_ker_of_antitoneOn_posSemidef [DecidableEq ι]
    {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜}
    (hPSD : ∀ t ∈ T, (Q t).PosSemidef) (hAnti : AntitoneOn Q T) :
    MonotoneOn (fun t ↦ Module.finrank 𝕜 (LinearMap.ker (Q t).toEuclideanLin)) T := by
  intro s hs t ht hst
  exact Submodule.finrank_mono ((hPSD t ht).ker_toEuclideanLin_le_of_le (hAnti hs ht hst))

/-- Rank antitonicity: for a Loewner-antitone positive semidefinite matrix family `Q` on `T`,
`t ↦ (Q t).rank` is antitone on `T`. -/
theorem antitoneOn_rank_of_antitoneOn_posSemidef {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜}
    (hPSD : ∀ t ∈ T, (Q t).PosSemidef) (hAnti : AntitoneOn Q T) :
    AntitoneOn (fun t ↦ (Q t).rank) T := by
  classical
  intro s hs t ht hst
  have hker : Module.finrank 𝕜 (LinearMap.ker (Q s).toEuclideanLin) ≤
      Module.finrank 𝕜 (LinearMap.ker (Q t).toEuclideanLin) :=
    monotoneOn_finrank_ker_of_antitoneOn_posSemidef hPSD hAnti hs ht hst
  have hrs := (Q s).toEuclideanLin.finrank_range_add_finrank_ker
  have hrt := (Q t).toEuclideanLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin] at hrs hrt
  have heq : (Q s).rank + Module.finrank 𝕜 (LinearMap.ker (Q s).toEuclideanLin) =
      (Q t).rank + Module.finrank 𝕜 (LinearMap.ker (Q t).toEuclideanLin) := hrs.trans hrt.symm
  change (Q t).rank ≤ (Q s).rank
  omega

end CongruenceAndRank

end LocallyAUC

end PaperLib.Dynamics
