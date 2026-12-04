module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Contraction–PSD Trace Bound and Stiefel Positive Semidefinite Trace Lower Bounds

Trace inequalities for positive semidefinite matrices under contractions and on the real Stiefel
manifold `Matrix.stiefelMatrixSet`:

1. **Contraction–PSD trace bound** (`Matrix.trace_mul_le_trace_of_opNorm_le_one_of_posSemidef`):
   for a real matrix `M` with `L²` operator norm `‖M‖ ≤ 1` and symmetric positive semidefinite `S`,
   `tr(M * S) ≤ tr(S)`.
2. **Stiefel quadratic trace minimum-eigenvalue lower bound**
   (`Matrix.trace_transpose_mul_posSemidef_ge_mul_eigenvalues₀`): for symmetric positive
   semidefinite `A : Matrix ι ι ℝ`, `0 < k`, and `U ∈ Matrix.stiefelMatrixSet ι (Fin k)`,
   `k * λ_{card ι - 1}(A) ≤ tr(Uᵀ * A * U)`.
3. **Strict positivity of Stiefel quadratic trace under rank condition**
   (`Matrix.trace_transpose_mul_posSemidef_pos_of_rank_gt`): if `A : Matrix ι ι ℝ` is symmetric
   positive semidefinite with `Fintype.card ι - k < A.rank` and `0 < k`, then `tr(Uᵀ * A * U) > 0`
   for every `U ∈ Matrix.stiefelMatrixSet ι (Fin k)`.

## Main declarations

- `Matrix.trace_mul_le_trace_of_opNorm_le_one_of_posSemidef`
- `Matrix.trace_transpose_mul_posSemidef_ge_mul_eigenvalues₀`
- `Matrix.trace_transpose_mul_posSemidef_pos_of_rank_gt`

- R. Bhatia, *Matrix Analysis*, Springer, 1997, Corollary III.1.2 & Theorem III.2.1; companion
  outline.
-/

public section

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

/-- For any real matrix `M` with `L²` operator norm `‖M‖ ≤ 1` and any symmetric positive
semidefinite real matrix `S`, the trace of `M * S` satisfies `(M * S).trace ≤ S.trace`. -/
theorem trace_mul_le_trace_of_opNorm_le_one_of_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M S : Matrix ι ι ℝ} (hM : ‖M‖ ≤ 1) (hS : S.PosSemidef) :
    (M * S).trace ≤ S.trace := by
  calc (M * S).trace
      = (S * M).trace := trace_mul_comm M S
    _ ≤ |(S * M).trace| := le_abs_self _
    _ ≤ S.nuclearNorm := abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hM
    _ = S.trace := nuclearNorm_of_posSemidef hS

private lemma card_le_of_isOrthonormalCols
    {ι : Type*} [Fintype ι] {k : ℕ} {U : Matrix ι (Fin k) ℝ}
    (hU : U.IsOrthonormalCols) : k ≤ Fintype.card ι := by
  have hli : LinearIndependent ℝ (fun (j : Fin k) (i : ι) ↦ U i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hUU : Uᵀ * U = 1 := isOrthonormalCols_iff.mp hU
    have hdot : ∑ i : ι, U i j * (∑ r : Fin k, c r * U i r) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
      simp [hci]
    have hsum : ∑ i : ι, U i j * (∑ r : Fin k, c r * U i r) = c j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm (r : Fin k) : ∑ i : ι, U i j * (c r * U i r) = c r * (Uᵀ * U) j r := by
        simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hterm, hUU, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      simp
    exact hsum.symm.trans hdot
  simpa [Module.finrank_pi] using hli.fintype_card_le_finrank

private noncomputable def isometryOfIsOrthonormalCols
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {U : Matrix ι (Fin k) ℝ} (hU : U.IsOrthonormalCols) :
    EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.isometryOfInner U.toEuclideanLin fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    change ⟪x, (Uᵀ.toEuclideanLin ∘ₗ U.toEuclideanLin) y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
      isOrthonormalCols_iff.mp hU, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma isSymmetric_toEuclideanLin_of_isHermitian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    H.toEuclideanLin.IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin, toLpLin_apply]
  have hHt : Hᵀ = H := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hH.eq
  calc dotProduct y.ofLp (H *ᵥ x.ofLp)
      = dotProduct (y.ofLp ᵥ* H) x.ofLp := Matrix.dotProduct_mulVec y.ofLp H x.ofLp
    _ = dotProduct (Hᵀ *ᵥ y.ofLp) x.ofLp := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (H *ᵥ y.ofLp) x.ofLp := by rw [hHt]

private lemma isometry_quadratic_form_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix ι ι ℝ} {U : Matrix ι (Fin k) ℝ}
    (hU_orth : U.IsOrthonormalCols) (x : EuclideanSpace ℝ (Fin k)) :
    ⟪(Uᵀ * A * U).toEuclideanLin x, x⟫_ℝ =
      ⟪A.toEuclideanLin (isometryOfIsOrthonormalCols hU_orth x),
        isometryOfIsOrthonormalCols hU_orth x⟫_ℝ := by
  have hι : (isometryOfIsOrthonormalCols hU_orth x).ofLp = U *ᵥ x.ofLp := rfl
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin,
    toLpLin_apply, hι]
  calc dotProduct x.ofLp ((Uᵀ * A * U) *ᵥ x.ofLp)
      = dotProduct x.ofLp (Uᵀ *ᵥ (A *ᵥ (U *ᵥ x.ofLp))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = dotProduct (x.ofLp ᵥ* Uᵀ) (A *ᵥ (U *ᵥ x.ofLp)) :=
        Matrix.dotProduct_mulVec x.ofLp Uᵀ (A *ᵥ (U *ᵥ x.ofLp))
    _ = dotProduct (U *ᵥ x.ofLp) (A *ᵥ (U *ᵥ x.ofLp)) := by
        rw [Matrix.vecMul_transpose]

private lemma isHermitian_trace_eq_sum_eigenvalues₀
    {κ : Type*} [Fintype κ] [DecidableEq κ] {H : Matrix κ κ ℝ} (hH : H.IsHermitian) :
    H.trace = ∑ i : Fin (Fintype.card κ), hH.eigenvalues₀ i := by
  rw [hH.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card κ))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ hH.eigenvalues_apply_equivOfCardEq i

/-- For a symmetric positive semidefinite matrix `A : Matrix ι ι ℝ`, `0 < k`, and
`U ∈ Matrix.stiefelMatrixSet ι (Fin k)`, the compressed trace `(Uᵀ * A * U).trace` is bounded
below by `k * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, _⟩`. -/
theorem trace_transpose_mul_posSemidef_ge_mul_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ}
    {U : Matrix ι (Fin k) ℝ} (hU : U ∈ stiefelMatrixSet ι (Fin k))
    (hk : 0 < k) :
    (k : ℝ) * hA.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, by
          have hkn : k ≤ Fintype.card ι :=
            card_le_of_isOrthonormalCols (mem_stiefelMatrixSet_iff.mp hU)
          omega⟩ ≤
      (Uᵀ * A * U).trace := by
  have hU_orth : U.IsOrthonormalCols := mem_stiefelMatrixSet_iff.mp hU
  have hkn : k ≤ Fintype.card ι := card_le_of_isOrthonormalCols hU_orth
  have hUAU_psd : (Uᵀ * A * U).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same U
  have hUAU_herm : (Uᵀ * A * U).IsHermitian := hUAU_psd.isHermitian
  have hsymA := isSymmetric_toEuclideanLin_of_isHermitian hA.isHermitian
  have hsymUAU := isSymmetric_toEuclideanLin_of_isHermitian hUAU_herm
  have hinterlace := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'
    hsymA hsymUAU finrank_euclideanSpace
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
    (isometryOfIsOrthonormalCols hU_orth) (isometry_quadratic_form_eq hU_orth) hkn
  have htr : (Uᵀ * A * U).trace =
      ∑ j : Fin k, hsymUAU.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) j := by
    rw [isHermitian_trace_eq_sum_eigenvalues₀ hUAU_herm]
    refine Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun i ↦ ?_
    exact LinearMap.IsSymmetric.eigenvalues_cast hsymUAU
      finrank_euclideanSpace (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
      (Fintype.card_fin k) i
  rw [htr]
  have hterm (j : Fin k) :
      hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ ≤
        hsymUAU.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) j := by
    have hj :
        hsymA.eigenvalues finrank_euclideanSpace ⟨(j : ℕ) + (Fintype.card ι - k), by omega⟩ ≤
          hsymUAU.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) j := by
      convert hinterlace j using 2
      ext
      simp
    have hmono :
        hsymA.eigenvalues finrank_euclideanSpace ⟨Fintype.card ι - 1, by omega⟩ ≤
          hsymA.eigenvalues finrank_euclideanSpace
            ⟨(j : ℕ) + (Fintype.card ι - k), by omega⟩ :=
      hsymA.eigenvalues_antitone finrank_euclideanSpace (Fin.mk_le_mk.mpr (by omega))
    have heq0 :
        hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ =
          hsymA.eigenvalues finrank_euclideanSpace ⟨Fintype.card ι - 1, by omega⟩ :=
      LinearMap.IsSymmetric.eigenvalues_cast hsymA finrank_euclideanSpace finrank_euclideanSpace
        rfl ⟨Fintype.card ι - 1, by omega⟩
    exact heq0.le.trans (hmono.trans hj)
  calc (k : ℝ) * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩
      = ∑ _j : Fin k, hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ j : Fin k, hsymUAU.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) j :=
        Finset.sum_le_sum fun j _ ↦ hterm j

/-- If `A : Matrix ι ι ℝ` is symmetric positive semidefinite with `Fintype.card ι - k < A.rank`
and `0 < k`, then `tr(Uᵀ * A * U) > 0` for every `U ∈ Matrix.stiefelMatrixSet ι (Fin k)`. -/
theorem trace_transpose_mul_posSemidef_pos_of_rank_gt
    {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ}
    {U : Matrix ι (Fin k) ℝ} (hU : U ∈ stiefelMatrixSet ι (Fin k))
    (hk : 0 < k) (hrank : Fintype.card ι - k < A.rank) :
    0 < (Uᵀ * A * U).trace := by
  classical
  have hU_orth : U.IsOrthonormalCols := mem_stiefelMatrixSet_iff.mp hU
  have hkn : k ≤ Fintype.card ι := card_le_of_isOrthonormalCols hU_orth
  have hnot_le : ¬ A.rank ≤ Fintype.card ι - k := not_le.mpr hrank
  rw [hA.rank_le_iff_eigenvalues₀_eq_zero] at hnot_le
  push Not at hnot_le
  obtain ⟨i₀, hi₀_ge, hi₀_ne⟩ := hnot_le
  have hi₀_pos : 0 < hA.isHermitian.eigenvalues₀ i₀ :=
    lt_of_le_of_ne (hA.eigenvalues₀_nonneg i₀) hi₀_ne.symm
  have hlam_pos : 0 < hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - k, by omega⟩ :=
    lt_of_lt_of_le hi₀_pos
      (hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi₀_ge))
  have hUAU_psd : (Uᵀ * A * U).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same U
  have hUAU_herm : (Uᵀ * A * U).IsHermitian := hUAU_psd.isHermitian
  have hsymA := isSymmetric_toEuclideanLin_of_isHermitian hA.isHermitian
  have hsymUAU := isSymmetric_toEuclideanLin_of_isHermitian hUAU_herm
  have hinterlace := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'
    hsymA hsymUAU finrank_euclideanSpace
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
    (isometryOfIsOrthonormalCols hU_orth) (isometry_quadratic_form_eq hU_orth) hkn
  rw [isHermitian_trace_eq_sum_eigenvalues₀ hUAU_herm]
  refine Finset.sum_pos' (fun j _ ↦ hUAU_psd.eigenvalues₀_nonneg j)
    ⟨⟨0, by simp; omega⟩, Finset.mem_univ _, ?_⟩
  have hj := hinterlace ⟨0, hk⟩
  have heq_lhs :
      hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - k, by omega⟩ =
        hsymA.eigenvalues finrank_euclideanSpace
          (Fin.cast (by omega) ((⟨0, hk⟩ : Fin k).addNat (Fintype.card ι - k))) := by
    refine (LinearMap.IsSymmetric.eigenvalues_cast hsymA finrank_euclideanSpace
      finrank_euclideanSpace rfl ⟨Fintype.card ι - k, by omega⟩).trans ?_
    exact congrArg (hsymA.eigenvalues finrank_euclideanSpace) (Fin.ext (Nat.zero_add _).symm)
  have heq_rhs :
      hUAU_herm.eigenvalues₀ ⟨0, by simp; omega⟩ =
        hsymUAU.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) ⟨0, hk⟩ :=
    LinearMap.IsSymmetric.eigenvalues_cast hsymUAU finrank_euclideanSpace
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) (Fintype.card_fin k)
      ⟨0, by simp; omega⟩
  rw [heq_rhs]
  exact lt_of_lt_of_le (heq_lhs ▸ hlam_pos) hj

end Matrix
