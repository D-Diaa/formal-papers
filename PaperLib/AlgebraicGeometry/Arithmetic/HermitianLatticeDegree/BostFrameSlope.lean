/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ArakelovLatticeDegree
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.BostMorphismSlope

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Source Near-Parseval Frame Bost–Arakelov Evaluation Slope Theorem

Proves Hilbert–Schmidt near-Parseval frame corank bounds, integrates them against the
Harder–Narasimhan layer-cake inequality to obtain the multi-source Bost–Arakelov evaluation slope
lower bound with `u * log (1 + H / u)` spread loss, and verifies tight realizations over `ℚ` and
`ℚ(i)` alongside drop-horizon, drop-spanning, and drop-spread sharpness counterexamples under
standard Lean axioms.

## References

* J.-B. Bost, *Séminaire Bourbaki* Exp. 795, Astérisque **237** (1996), 115--161.
* J.-B. Bost, *Publ. Math. Inst. Hautes Études Sci.* **93** (2001), 161--221 (§4).
* U. Stuhler, *Arch. Math. (Basel)* **27** (1976), 604--610.
* D. R. Grayson, *Comment. Math. Helv.* **59** (1984), 600--634.
-/

noncomputable section
public section

open Finset IsDedekindDomain LinearMap MeasureTheory Module NumberField NumberField.InfinitePlace
open Real
open Submodule (IsArakelovDegree harderNarasimhanFiltration arakelovSlope arakelovSlope_def
  arakelovSlope_le_maximalArakelovSlope maximalArakelovSlope quotientArakelovDegree
  quotientArakelovSlope quotientArakelovSlope_def finrank_quotient_add_finrank
  finrank_add_finrank_orthogonal finrank_sup_add_finrank_inf_eq finrank_le one_le_finrank_iff
  orthogonal_orthogonal starProjection_apply_eq_zero_iff mem_comap comap_equiv_eq_map_symm
  equivMapOfInjective top_orthogonal_eq_bot eq_of_le_of_finrank_eq mem_sup add_mem_sup mem_top
  mem_bot)
open scoped ComplexConjugate Pointwise RealInnerProductSpace TensorProduct nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian
open HermitianMetric (mem_quotientRealSub_iff mem_quotientComplexSub_iff finrank_quotientRealSub
  finrank_quotientComplexSub orthSum_realCore_inner orthSum_complexCore_inner)
open HermitianLattice (muHat_def muMax_def muMax_of_rank_one normMuHat_def normMuMax_def
  normMuMin_def arakelovDeg_orthSum arakelovDeg_trivial arakelovDeg_scaleMetric arakelovHeight_def
  arakelovHeight_eq_finrank_mul_htMap arakelovSlope_subspaceDegree_top htMap_def realFiberCLM_apply
  complexFiberCLM_apply orthSum_metric orthSum_lattice opNormAt_of_isReal subspaceDegree_bot
  subspaceDegree_def)
/-! ### Section 3: Multi-Source Near-Parseval Frame Bost–Arakelov Evaluation Slope Theorem -/
section HilbertSchmidtFrames
variable {𝕜 : Type*} [RCLike 𝕜]
section HSBase
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
/-- Squared Hilbert–Schmidt norm $\mathrm{Re}\,\mathrm{tr}(A^* A)$ of `A`. -/
def hsNormSq (A : E →ₗ[𝕜] F) : ℝ :=
  have _ := FiniteDimensional.completeSpace 𝕜 E; have _ := FiniteDimensional.completeSpace 𝕜 F
  RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ A))

/-- The squared Hilbert–Schmidt norm of the zero linear map is `0`. -/
@[simp] theorem hsNormSq_zero : hsNormSq (0 : E →ₗ[𝕜] F) = 0 := by
  have _ := FiniteDimensional.completeSpace 𝕜 E; have _ := FiniteDimensional.completeSpace 𝕜 F
  rw [hsNormSq, map_zero, LinearMap.zero_comp, map_zero, map_zero]

omit [FiniteDimensional 𝕜 E] in
private lemma trace_eq_sum_orthonormal {ι₀ : Type*} [Fintype ι₀] (b : OrthonormalBasis ι₀ 𝕜 E)
    (f : E →ₗ[𝕜] E) : trace 𝕜 E f = ∑ k : ι₀, inner 𝕜 (b k) (f (b k)) := by classical
  rw [trace_eq_matrix_trace 𝕜 b.toBasis f]
  refine sum_congr rfl fun k _ ↦ ?_; change toMatrix b.toBasis b.toBasis f k k = _
  rw [toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]

/-- Orthonormal-basis formula $\lVert A \rVert_{\mathrm{HS}}^2 = \sum_k \lVert A b_k \rVert^2$. -/
theorem hsNormSq_eq_sum_norm_sq {ι₀ : Type*} [Fintype ι₀] (b : OrthonormalBasis ι₀ 𝕜 E)
    (A : E →ₗ[𝕜] F) : hsNormSq A = ∑ k : ι₀, ‖A (b k)‖ ^ 2 := by
  have _ := FiniteDimensional.completeSpace 𝕜 E; have _ := FiniteDimensional.completeSpace 𝕜 F
  rw [hsNormSq, trace_eq_sum_orthonormal b, map_sum]
  exact sum_congr rfl fun k _ ↦ by
    rw [LinearMap.comp_apply, adjoint_inner_right, norm_sq_eq_re_inner (𝕜 := 𝕜)]

/-- Nonnegativity of `hsNormSq`. -/
lemma hsNormSq_nonneg (A : E →ₗ[𝕜] F) : 0 ≤ hsNormSq A := by classical
  rw [hsNormSq_eq_sum_norm_sq (stdOrthonormalBasis 𝕜 E)]; exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Adjoint invariance of `hsNormSq`. -/
lemma hsNormSq_adjoint (A : E →ₗ[𝕜] F) :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
    let _ : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
    hsNormSq A.adjoint = hsNormSq A := by
  have _ := FiniteDimensional.completeSpace 𝕜 E; have _ := FiniteDimensional.completeSpace 𝕜 F
  dsimp only; rw [hsNormSq, hsNormSq, adjoint_adjoint, trace_comp_comm']

private lemma re_trace_adjoint_comp_le (A B : E →ₗ[𝕜] F) :
    RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ B)) ≤ sqrt (hsNormSq A) * sqrt (hsNormSq B) := by classical
  let b := stdOrthonormalBasis 𝕜 E
  rw [trace_eq_sum_orthonormal b, map_sum, hsNormSq_eq_sum_norm_sq b A, hsNormSq_eq_sum_norm_sq b B]
  refine (sum_le_sum fun k _ ↦ by
      rw [LinearMap.comp_apply, adjoint_inner_right]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    ((le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ (fun k ↦ ‖A (b k)‖)
      (fun k ↦ ‖B (b k)‖))).trans_eq (sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _) _))

private lemma adjoint_starProjection_lm (S : Submodule 𝕜 E) [CompleteSpace S] :
    S.starProjection.toLinearMap.adjoint = S.starProjection.toLinearMap :=
  LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ by
    rw [adjoint_inner_right]; exact S.inner_starProjection_left_eq_right x y

omit [FiniteDimensional 𝕜 E] in
private lemma starProjection_lm_comp_self (S : Submodule 𝕜 E) [CompleteSpace S] :
    S.starProjection.toLinearMap ∘ₗ S.starProjection.toLinearMap = S.starProjection.toLinearMap :=
  LinearMap.ext fun x ↦ S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)

private lemma re_trace_starProjection (S : Submodule 𝕜 E) [CompleteSpace S] :
    RCLike.re (trace 𝕜 E S.starProjection.toLinearMap) = (finrank 𝕜 S : ℝ) := by
  rw [show S.starProjection.toLinearMap = S.subtype.comp S.orthogonalProjectionOnto.toLinearMap
      from rfl, trace_comp_comm', show S.orthogonalProjectionOnto.toLinearMap.comp S.subtype =
      LinearMap.id from LinearMap.ext fun u ↦ Subtype.ext (S.starProjection_eq_self_iff.mpr u.2),
    trace_id, RCLike.natCast_re]

private lemma hsNormSq_starProjection (S : Submodule 𝕜 E) [CompleteSpace S] :
    hsNormSq S.starProjection.toLinearMap = (finrank 𝕜 S : ℝ) := by
  rw [hsNormSq, adjoint_starProjection_lm, starProjection_lm_comp_self, re_trace_starProjection]
end HSBase
section FrameOps
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 F] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
variable [∀ i, InnerProductSpace 𝕜 (H i)] [∀ i, FiniteDimensional 𝕜 (H i)]
variable (T : ∀ i, H i →ₗ[𝕜] F)
/-- Frame operator $S_0 = \sum_i T_i T_i^*$ of `T i : H i →ₗ[𝕜] F`. -/
def frameOp : F →ₗ[𝕜] F :=
  have _ : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  ∑ i : ι, have _ : CompleteSpace (H i) := FiniteDimensional.completeSpace 𝕜 (H i)
    T i ∘ₗ (T i).adjoint

/-- Normalized diagonal Hilbert–Schmidt Gram defect
$N^{-1} \sum_i \lVert T_i^* T_i - I_{H_i} \rVert_{\mathrm{HS}}^2$. -/
def diagGramDefect : ℝ :=
  (∑ i : ι, have _ : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
    have _ : CompleteSpace (H i) := FiniteDimensional.completeSpace 𝕜 (H i)
    hsNormSq ((T i).adjoint ∘ₗ T i - LinearMap.id)) / (finrank 𝕜 F : ℝ)

/-- Normalized off-diagonal squared Hilbert–Schmidt Gram defect
$N^{-1} \sum_{i \ne j} \lVert T_i^* T_j \rVert_{\mathrm{HS}}^2$. -/
def offDiagGramDefectSq : ℝ := by classical
  exact (∑ i : ι, ∑ j ∈ univ.erase i,
    have _ : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
    have _ : CompleteSpace (H i) := FiniteDimensional.completeSpace 𝕜 (H i)
    hsNormSq ((T i).adjoint ∘ₗ T j)) / (finrank 𝕜 F : ℝ)

/-- Orthogonal-complement share of `Mᗮ` inside `(⨆ i, range (T i))ᗮ`:
$\lVert P_{M^\perp} (I - \Pi_{\mathrm{span}}) \rVert_{\mathrm{HS}}^2 / \dim M^\perp$. -/
def orthComplShare (M : Submodule 𝕜 F) : ℝ :=
  let U := ⨆ i : ι, range (T i)
  have _ : CompleteSpace Mᗮ := FiniteDimensional.completeSpace 𝕜 _
  have _ : CompleteSpace Uᗮ := FiniteDimensional.completeSpace 𝕜 _
  hsNormSq (Mᗮ.starProjection.toLinearMap ∘ₗ Uᗮ.starProjection.toLinearMap) / (finrank 𝕜 Mᗮ : ℝ)

/-- For contractions, the diagonal Gram defect is bounded by the diagonal trace defect
$N^{-1}\sum_i (\dim H_i - \lVert T_i \rVert_{\mathrm{HS}}^2)$. -/
theorem diagGramDefect_le_traceDefect_of_opNorm_le_one (hcontr : ∀ i (x : H i), ‖T i x‖ ≤ ‖x‖) :
    diagGramDefect T ≤ (∑ i : ι, ((finrank 𝕜 (H i) : ℝ) - hsNormSq (T i))) / (finrank 𝕜 F : ℝ) := by
  classical have _ := FiniteDimensional.completeSpace 𝕜 F; rw [diagGramDefect]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  have _ := FiniteDimensional.completeSpace 𝕜 (H i); let A := (T i).adjoint ∘ₗ T i
  have hsym := isSymmetric_adjoint_comp_self (T i); let b := hsym.eigenvectorBasis rfl
  rw [hsNormSq_eq_sum_norm_sq b, hsNormSq_eq_sum_norm_sq b,
    show (finrank 𝕜 (H i) : ℝ) = ∑ _k : Fin (finrank 𝕜 (H i)), (1 : ℝ) by simp, ← sum_sub_distrib]
  refine sum_le_sum fun k _ ↦ ?_; let μ := hsym.eigenvalues rfl k
  have hAb : A (b k) = (μ : 𝕜) • b k := hsym.apply_eigenvectorBasis rfl k
  have hμ_eq : μ = ‖T i (b k)‖ ^ 2 := by
    have h1 := congrArg RCLike.re (((show inner 𝕜 (b k) (A (b k)) = (μ : 𝕜) by
      rw [hAb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k, RCLike.ofReal_one,
        one_pow, mul_one]).symm).trans (adjoint_inner_right (T i) (b k) (T i (b k))))
    rwa [RCLike.ofReal_re, ← norm_sq_eq_re_inner (𝕜 := 𝕜)] at h1
  have hμ_le : μ ≤ 1 := by
    have := hcontr i (b k); rw [b.orthonormal.1 k] at this; rw [hμ_eq]
    nlinarith [norm_nonneg (T i (b k))]
  rw [show ‖(A - (LinearMap.id : H i →ₗ[𝕜] H i)) (b k)‖ ^ 2 = (μ - 1) ^ 2 by
      rw [LinearMap.sub_apply, id_apply, hAb, show (μ : 𝕜) • b k - b k = ((μ - 1 : ℝ) : 𝕜) • b k by
          rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul],
        norm_smul, RCLike.norm_ofReal, b.orthonormal.1 k, mul_one, sq_abs], ← hμ_eq]
  nlinarith [hμ_eq ▸ sq_nonneg ‖T i (b k)‖]

private lemma hsNormSq_proj_sub_frameOp_bounds
    (hN : 0 < finrank 𝕜 F) {e η : ℝ} (he : diagGramDefect T ≤ e)
    (hη : offDiagGramDefectSq T ≤ η ^ 2) :
    let U := ⨆ i : ι, range (T i)
    have _ : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
    hsNormSq (U.starProjection.toLinearMap - frameOp T) ≤ (finrank 𝕜 F : ℝ) * (e + η ^ 2) ∧
      (∑ i : ι, (finrank 𝕜 (H i) : ℝ)) ≤ (finrank 𝕜 F : ℝ) * (1 + e + η ^ 2) := by classical
  let U := ⨆ i : ι, range (T i); have _ := FiniteDimensional.completeSpace 𝕜 U
  let PU := U.starProjection.toLinearMap; let S₀ := frameOp T
  have hPU_adj := adjoint_starProjection_lm U; have hPU_sq := starProjection_lm_comp_self U
  have hPUS : PU ∘ₗ S₀ = S₀ := LinearMap.ext fun x ↦ by
    simp only [S₀, frameOp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun i _ ↦ U.starProjection_eq_self_iff.mpr
      (le_iSup (fun j ↦ range (T j)) i ⟨(T i).adjoint x, rfl⟩)
  have hS_adj : S₀.adjoint = S₀ := by
    simp only [S₀, frameOp, map_sum, adjoint_comp, adjoint_adjoint]
  have hSPU : S₀ ∘ₗ PU = S₀ := by
    rw [← adjoint_adjoint (S₀ ∘ₗ PU), adjoint_comp, hPU_adj, hS_adj, hPUS, hS_adj]
  have htr_S : RCLike.re (trace 𝕜 F S₀) = ∑ i : ι, hsNormSq (T i) := by
    simp only [S₀, frameOp, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [trace_comp_comm', hsNormSq]
  have htr_S2 : RCLike.re (trace 𝕜 F (S₀ ∘ₗ S₀)) = (∑ i : ι, hsNormSq ((T i).adjoint ∘ₗ T i)) +
      ∑ i : ι, ∑ j ∈ univ.erase i, hsNormSq ((T i).adjoint ∘ₗ T j) := by
    have hcs : ∀ (f : F →ₗ[𝕜] F) (g : ι → F →ₗ[𝕜] F), f ∘ₗ ∑ j, g j = ∑ j, f ∘ₗ g j := fun _ _ ↦
      LinearMap.ext fun _ ↦ by simp
    have hsc : ∀ (g : ι → F →ₗ[𝕜] F) (f : F →ₗ[𝕜] F), (∑ i, g i) ∘ₗ f = ∑ i, g i ∘ₗ f := fun _ _ ↦
      LinearMap.ext fun _ ↦ by simp
    simp only [S₀, frameOp, hsc, hcs, map_sum]
    rw [sum_congr rfl fun i _ ↦ (add_sum_erase _ _ (mem_univ i)).symm, sum_add_distrib]
    simp_rw [show ∀ i j, RCLike.re (trace 𝕜 F ((T i ∘ₗ (T i).adjoint) ∘ₗ (T j ∘ₗ (T j).adjoint))) =
      hsNormSq ((T i).adjoint ∘ₗ T j) from fun i j ↦ by
        rw [hsNormSq, adjoint_comp, adjoint_adjoint, ← LinearMap.comp_assoc,
          trace_comp_comm' (T j).adjoint]; simp only [LinearMap.comp_assoc]]
  have hdiag : ∀ i : ι, hsNormSq ((T i).adjoint ∘ₗ T i - LinearMap.id) =
      hsNormSq ((T i).adjoint ∘ₗ T i) - 2 * hsNormSq (T i) + (finrank 𝕜 (H i) : ℝ) := fun i ↦ by
    let G := (T i).adjoint ∘ₗ T i
    have hG_adj : G.adjoint = G := by simp [G, adjoint_comp, adjoint_adjoint]
    rw [show hsNormSq (G - LinearMap.id) = RCLike.re (trace 𝕜 (H i) ((G - LinearMap.id) ∘ₗ
        (G - LinearMap.id))) by rw [hsNormSq, map_sub, adjoint_id, hG_adj],
      sub_comp, comp_sub, comp_sub, id_comp, comp_id, id_comp, map_sub, map_sub, map_sub, map_sub,
      map_sub, map_sub, trace_id, RCLike.natCast_re, show RCLike.re (trace 𝕜 (H i) (G ∘ₗ G)) =
        hsNormSq G by rw [hsNormSq, hG_adj], show RCLike.re (trace 𝕜 (H i) G) = hsNormSq (T i)
        from rfl]; ring
  have hid : hsNormSq (PU - S₀) = ((finrank 𝕜 U : ℝ) - ∑ i : ι, (finrank 𝕜 (H i) : ℝ)) +
      (∑ i : ι, hsNormSq ((T i).adjoint ∘ₗ T i - LinearMap.id)) +
      ∑ i : ι, ∑ j ∈ univ.erase i, hsNormSq ((T i).adjoint ∘ₗ T j) := by
    rw [show hsNormSq (PU - S₀) = (finrank 𝕜 U : ℝ) - 2 * RCLike.re (trace 𝕜 F S₀) +
        RCLike.re (trace 𝕜 F (S₀ ∘ₗ S₀)) by rw [hsNormSq, map_sub, hPU_adj, hS_adj, sub_comp,
          comp_sub, comp_sub, hPU_sq, hPUS, hSPU, map_sub, map_sub, map_sub, map_sub, map_sub,
          map_sub, re_trace_starProjection]; ring, htr_S, htr_S2]
    simp_rw [hdiag, sum_add_distrib, sum_sub_distrib, ← mul_sum]; ring
  have hU_le_R : (finrank 𝕜 U : ℝ) ≤ ∑ i : ι, (finrank 𝕜 (H i) : ℝ) := by
    have h1 : ∀ s : Finset ι, finrank 𝕜 ↥(⨆ i ∈ s, range (T i)) ≤
        ∑ i ∈ s, finrank 𝕜 (range (T i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [sum_insert ha, show (⨆ i ∈ insert a s, range (T i)) =
          range (T a) ⊔ ⨆ i ∈ s, range (T i) by simp [mem_insert, iSup_or, iSup_sup_eq]]
        have := finrank_sup_add_finrank_inf_eq (range (T a)) (⨆ i ∈ s, range (T i)); omega
    exact_mod_cast ((show (⨆ i ∈ (univ : Finset ι), range (T i)) = U by simp [U]) ▸
      h1 univ).trans (sum_le_sum fun i _ ↦ by have := finrank_range_add_finrank_ker (T i); omega)
  have hU_le_N : (finrank 𝕜 U : ℝ) ≤ (finrank 𝕜 F : ℝ) := by exact_mod_cast finrank_le U
  rw [diagGramDefect, div_le_iff₀ (Nat.cast_pos.mpr hN)] at he
  rw [offDiagGramDefectSq, div_le_iff₀ (Nat.cast_pos.mpr hN)] at hη
  exact ⟨by linarith [hsNormSq_nonneg (PU - S₀)], by linarith [hsNormSq_nonneg (PU - S₀)]⟩

private lemma re_trace_proj_frameOp_le (M : Submodule 𝕜 F) [CompleteSpace Mᗮ] {e : ℝ}
    (hN : 0 < finrank 𝕜 F) (he : diagGramDefect T ≤ e) :
    let P := Mᗮ.starProjection.toLinearMap
    RCLike.re (trace 𝕜 F (P ∘ₗ frameOp T)) ≤ (∑ i : ι, (finrank 𝕜 (range (P ∘ₗ T i)) : ℝ)) +
      sqrt (∑ i : ι, (finrank 𝕜 (range (P ∘ₗ T i)) : ℝ)) * sqrt ((finrank 𝕜 F : ℝ) * e) := by
  classical
  let P := Mᗮ.starProjection.toLinearMap
  have htr_eq : RCLike.re (trace 𝕜 F (P ∘ₗ frameOp T)) = ∑ i : ι, hsNormSq (P ∘ₗ T i) := by
    rw [show P ∘ₗ frameOp T = ∑ i : ι, P ∘ₗ (T i ∘ₗ (T i).adjoint) by ext; simp [frameOp],
      map_sum, map_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.comp_assoc, trace_comp_comm', hsNormSq, adjoint_comp,
      adjoint_starProjection_lm, LinearMap.comp_assoc, show P ∘ₗ P ∘ₗ T i = P ∘ₗ T i by
        rw [← LinearMap.comp_assoc, starProjection_lm_comp_self]]
  have hpt : ∀ i : ι, hsNormSq (P ∘ₗ T i) ≤ (finrank 𝕜 (range (P ∘ₗ T i)) : ℝ) +
      sqrt (finrank 𝕜 (range (P ∘ₗ T i)) : ℝ) *
        sqrt (hsNormSq ((T i).adjoint ∘ₗ T i - LinearMap.id)) := fun i ↦ by
    let Ki := ker (P ∘ₗ T i); have _ := FiniteDimensional.completeSpace 𝕜 Ki
    have _ := FiniteDimensional.completeSpace 𝕜 Kiᗮ; let Qi := Kiᗮ.starProjection.toLinearMap
    have hQi_rk : (finrank 𝕜 Kiᗮ : ℝ) = (finrank 𝕜 (range (P ∘ₗ T i)) : ℝ) := by
      have h1 : finrank 𝕜 (ker (P ∘ₗ T i)) + finrank 𝕜 Kiᗮ = finrank 𝕜 (H i) :=
        finrank_add_finrank_orthogonal Ki
      have h2 := finrank_range_add_finrank_ker (P ∘ₗ T i); exact_mod_cast (by omega : _ = _)
    have hle1 : hsNormSq (P ∘ₗ T i) ≤ hsNormSq (T i ∘ₗ Qi) := by
      rw [show P ∘ₗ T i = (P ∘ₗ T i) ∘ₗ Qi from LinearMap.ext fun x ↦ sub_eq_zero.mp (by
          change (P ∘ₗ T i) x - (P ∘ₗ T i) (Qi x) = 0; rw [← map_sub]
          change x - Kiᗮ.starProjection x ∈ Ki
          rw [Ki.starProjection_orthogonal_val, sub_sub_cancel]
          exact Ki.starProjection_apply_mem x),
        hsNormSq_eq_sum_norm_sq (stdOrthonormalBasis 𝕜 (H i)),
        hsNormSq_eq_sum_norm_sq (stdOrthonormalBasis 𝕜 (H i))]
      refine sum_le_sum fun k _ ↦ sq_le_sq' (by linarith [norm_nonneg ((T i ∘ₗ Qi)
        (stdOrthonormalBasis 𝕜 (H i) k)), norm_nonneg (((P ∘ₗ T i) ∘ₗ Qi)
        (stdOrthonormalBasis 𝕜 (H i) k))]) (Mᗮ.norm_starProjection_apply_le _)
    have hQi_adj := adjoint_starProjection_lm Kiᗮ
    have hTQ_eq : hsNormSq (T i ∘ₗ Qi) = (finrank 𝕜 Kiᗮ : ℝ) +
        RCLike.re (trace 𝕜 (H i) (Qi ∘ₗ ((T i).adjoint ∘ₗ T i - LinearMap.id))) := by
      rw [hsNormSq, adjoint_comp, hQi_adj, trace_comp_comm', LinearMap.comp_assoc,
        show Qi ∘ₗ Qi ∘ₗ (T i).adjoint = Qi ∘ₗ (T i).adjoint by
          rw [← LinearMap.comp_assoc, starProjection_lm_comp_self],
        trace_comp_comm', LinearMap.comp_assoc, comp_sub, comp_id, map_sub, map_sub,
        re_trace_starProjection]; ring
    have hcs_i := re_trace_adjoint_comp_le Qi ((T i).adjoint ∘ₗ T i - LinearMap.id)
    rw [hQi_adj, hsNormSq_starProjection Kiᗮ, hQi_rk] at hcs_i; rw [hQi_rk] at hTQ_eq; linarith
  dsimp only; rw [htr_eq]; refine (sum_le_sum fun i _ ↦ hpt i).trans ?_; rw [sum_add_distrib]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i : ι ↦ sqrt (finrank 𝕜 (range (P ∘ₗ T i)) : ℝ))
    (fun i : ι ↦ sqrt (hsNormSq ((T i).adjoint ∘ₗ T i - LinearMap.id)))
  simp_rw [sq_sqrt (Nat.cast_nonneg _), sq_sqrt (hsNormSq_nonneg _)] at hcs
  rw [diagGramDefect, div_le_iff₀ (Nat.cast_pos.mpr hN)] at he
  have hcs' := (le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left (he.trans_eq (mul_comm _ _))
    (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)))).trans_eq
    (sqrt_mul (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)
  linarith

/-- **Hilbert–Schmidt Near-Parseval Frame Corank Bound**:
$\dim M^\perp \le (1 - \delta)^{-1} (\eta + 4\alpha + 4\sqrt{e})\,\dim F$. -/
theorem hilbertSchmidt_frame_corank_le (M : Submodule 𝕜 F) {δ η e α : ℝ} (hN : 0 < finrank 𝕜 F)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (he0 : 0 ≤ e) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ : orthComplShare T M ≤ δ) (hη : offDiagGramDefectSq T ≤ η ^ 2) (he : diagGramDefect T ≤ e)
    (hQ : have _ : CompleteSpace Mᗮ := FiniteDimensional.completeSpace 𝕜 _
      (∑ i : ι, (finrank 𝕜 (range (Mᗮ.starProjection.toLinearMap ∘ₗ T i)) : ℝ)) ≤
        α * ∑ i : ι, (finrank 𝕜 (H i) : ℝ)) :
    (finrank 𝕜 F : ℝ) - (finrank 𝕜 M : ℝ) ≤
      (1 - δ)⁻¹ * (η + 4 * α + 4 * sqrt e) * (finrank 𝕜 F : ℝ) := by classical
  have _ := FiniteDimensional.completeSpace 𝕜 F
  have _ := FiniteDimensional.completeSpace 𝕜 M; have _ := FiniteDimensional.completeSpace 𝕜 Mᗮ
  have _ (i) := FiniteDimensional.completeSpace 𝕜 (H i); let U := ⨆ i : ι, range (T i)
  have _ := FiniteDimensional.completeSpace 𝕜 U; have _ := FiniteDimensional.completeSpace 𝕜 Uᗮ
  let P := Mᗮ.starProjection.toLinearMap; let PU := U.starProjection.toLinearMap
  let S₀ := frameOp T; let N : ℝ := finrank 𝕜 F; let k : ℝ := finrank 𝕜 Mᗮ
  have hk_add : (finrank 𝕜 M : ℝ) + k = N := by
    dsimp only [k, N]; exact_mod_cast finrank_add_finrank_orthogonal M
  rw [show (finrank 𝕜 F : ℝ) - (finrank 𝕜 M : ℝ) = k by linarith, mul_assoc, mul_comm (1 - δ)⁻¹,
    ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
  by_cases hbig : 1 ≤ η ∨ (1 / 4 : ℝ) ≤ sqrt e
  · have hge1 : 1 ≤ η + 4 * α + 4 * sqrt e := by rcases hbig with h | h <;> linarith [sqrt_nonneg e]
    nlinarith [Nat.cast_nonneg (α := ℝ) (finrank 𝕜 Mᗮ)]
  · push Not at hbig; obtain ⟨hη1, he1⟩ := hbig
    have hP_adj := adjoint_starProjection_lm Mᗮ; have hP_sq := starProjection_lm_comp_self Mᗮ
    have hlow : (1 - δ) * k ≤ RCLike.re (trace 𝕜 F (P ∘ₗ PU)) := by
      have htrP : k = RCLike.re (trace 𝕜 F (P ∘ₗ PU)) +
          hsNormSq (P ∘ₗ Uᗮ.starProjection.toLinearMap) := by
        dsimp only [k]
        rw [← re_trace_starProjection Mᗮ, show hsNormSq (P ∘ₗ Uᗮ.starProjection.toLinearMap) =
            RCLike.re (trace 𝕜 F (P ∘ₗ Uᗮ.starProjection.toLinearMap)) by
              rw [hsNormSq, adjoint_comp, hP_adj, adjoint_starProjection_lm, LinearMap.comp_assoc,
                show P ∘ₗ P ∘ₗ Uᗮ.starProjection.toLinearMap = P ∘ₗ Uᗮ.starProjection.toLinearMap by
                  rw [← LinearMap.comp_assoc, hP_sq],
                trace_comp_comm' (P ∘ₗ Uᗮ.starProjection.toLinearMap), LinearMap.comp_assoc,
                starProjection_lm_comp_self],
          show Mᗮ.starProjection.toLinearMap = P ∘ₗ PU + P ∘ₗ Uᗮ.starProjection.toLinearMap from
            LinearMap.ext fun x ↦ by simp only [LinearMap.add_apply, LinearMap.comp_apply,
              ContinuousLinearMap.coe_coe, P, PU, U.starProjection_orthogonal_val, map_sub,
              add_sub_cancel], map_add, map_add]
      rcases Nat.eq_zero_or_pos (finrank 𝕜 Mᗮ) with hk0 | hk_pos
      · have _ : Subsingleton Mᗮ := finrank_zero_iff.mp hk0
        have hP0 : P = 0 := LinearMap.ext fun x ↦
          congrArg Subtype.val (Subsingleton.elim (Mᗮ.orthogonalProjectionOnto x) 0)
        simp [k, hk0, hP0]
      · rw [orthComplShare, div_le_iff₀ (Nat.cast_pos.mpr hk_pos)] at hδ; linarith
    have htr_split : RCLike.re (trace 𝕜 F (P ∘ₗ PU)) = RCLike.re (trace 𝕜 F (P ∘ₗ S₀)) +
        RCLike.re (trace 𝕜 F (P ∘ₗ (PU - S₀))) := by rw [comp_sub, map_sub, map_sub]; ring
    obtain ⟨hHS_le, hR_le⟩ := hsNormSq_proj_sub_frameOp_bounds T hN he hη
    have hN_nn : 0 ≤ N := Nat.cast_nonneg _
    have hterm2 : RCLike.re (trace 𝕜 F (P ∘ₗ (PU - S₀))) ≤ (η + sqrt e) * N := by
      have h1 := re_trace_adjoint_comp_le P (PU - S₀); rw [hP_adj, hsNormSq_starProjection Mᗮ] at h1
      have hsq : sqrt (e + η ^ 2) ≤ η + sqrt e := sqrt_le_iff.mpr ⟨by linarith [sqrt_nonneg e],
        by nlinarith [sq_sqrt he0, sqrt_nonneg e]⟩
      calc _ ≤ sqrt k * sqrt (hsNormSq (PU - S₀)) := h1
        _ ≤ sqrt N * (sqrt N * (η + sqrt e)) := mul_le_mul (sqrt_le_sqrt (by
              linarith [Nat.cast_nonneg (α := ℝ) (finrank 𝕜 M)]))
            (((sqrt_le_sqrt hHS_le).trans_eq (sqrt_mul hN_nn _)).trans
              (mul_le_mul_of_nonneg_left hsq (sqrt_nonneg _))) (sqrt_nonneg _) (sqrt_nonneg _)
        _ = (η + sqrt e) * N := by rw [← mul_assoc, mul_self_sqrt hN_nn, mul_comm]
    have ht1 : RCLike.re (trace 𝕜 F (P ∘ₗ S₀)) ≤ _ := re_trace_proj_frameOp_le T M hN he
    have he_lt : e < (1 / 16 : ℝ) := by nlinarith [sq_sqrt he0, sqrt_nonneg e]
    let Q := ∑ i : ι, (finrank 𝕜 (range (P ∘ₗ T i)) : ℝ)
    have hR_94 : (∑ i : ι, (finrank 𝕜 (H i) : ℝ)) ≤ (9 / 4 : ℝ) * N :=
      hR_le.trans ((mul_le_mul_of_nonneg_left (by nlinarith) hN_nn).trans_eq (mul_comm _ _))
    have hQ_le : Q ≤ (9 / 4 : ℝ) * α * N := by
      linarith [hQ.trans (mul_le_mul_of_nonneg_left hR_94 hα0)]
    have hsqrt_Q : sqrt Q * sqrt (N * e) ≤ (3 / 2 : ℝ) * sqrt e * N := by
      rw [sqrt_mul hN_nn]
      calc sqrt Q * (sqrt N * sqrt e) ≤ (3 / 2 : ℝ) * sqrt N * (sqrt N * sqrt e) :=
            mul_le_mul_of_nonneg_right ((sqrt_le_sqrt (show Q ≤ (9 / 4 : ℝ) * N by
              nlinarith)).trans_eq (by rw [sqrt_mul (by norm_num),
                show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]))
              (mul_nonneg (sqrt_nonneg N) (sqrt_nonneg e))
        _ = (3 / 2 : ℝ) * sqrt e * N := by
            rw [show (3 / 2 : ℝ) * sqrt N * (sqrt N * sqrt e) =
              (3 / 2 : ℝ) * sqrt e * (sqrt N * sqrt N) by ring, mul_self_sqrt hN_nn]
    nlinarith [sqrt_nonneg e]
end FrameOps
/-- Exact evaluation $\int_0^H \frac{u}{u + \tau}\,d\tau = u \log(1 + H / u)$ ($u, H \ge 0$). -/
theorem integral_u_div_add_eq {u H : ℝ} (hu : 0 ≤ u) (hH : 0 ≤ H) :
    ∫ τ in (0 : ℝ)..H, u / (u + τ) = u * log (1 + H / u) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have hpos : ∀ τ ∈ Set.uIcc (0 : ℝ) H, 0 < u + τ := fun τ hτ ↦ by
      rw [Set.uIcc_of_le hH] at hτ; linarith [hτ.1]
    have hcont : ContinuousOn (fun τ : ℝ ↦ u / (u + τ)) (Set.uIcc 0 H) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id) fun τ hτ ↦ (hpos τ hτ).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ u * log (u + t))
        (fun τ hτ ↦ by simpa [div_eq_mul_inv, mul_one] using
          (((hasDerivAt_id τ).const_add u).log (hpos τ hτ).ne').const_mul u)
        hcont.intervalIntegrable,
      add_zero, ← mul_sub, ← log_div (by linarith) hu_pos.ne', add_div, div_self hu_pos.ne']
section AbstractFrameBost
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable (degW : Submodule K W → ℝ) [IsArakelovDegree degW] {ι : Type*} [Fintype ι] {V : ι → Type*}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
variable (degV : ∀ i, Submodule K (V i) → ℝ) [∀ i, IsArakelovDegree (degV i)]
variable (B : ∀ i, V i →ₗ[K] W) (h : ι → ℝ) {F : Type*} [NormedAddCommGroup F]
variable [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] {Hsp : ι → Type*}
variable [∀ i, NormedAddCommGroup (Hsp i)] [∀ i, InnerProductSpace 𝕜 (Hsp i)]
variable [∀ i, FiniteDimensional 𝕜 (Hsp i)] (T : ∀ i, Hsp i →ₗ[𝕜] F)
variable (Mmap : Submodule K W → Submodule 𝕜 F)
/-- **Abstract Multi-Source Frame Bost–Arakelov Threshold Corank Bound**. -/
theorem abstract_frame_bost_threshold_corank_le (s u τ δ η e : ℝ) (hN : 0 < finrank K W)
    (hR : 0 < ∑ i : ι, (finrank K (V i) : ℝ)) (hdimF : finrank 𝕜 F = finrank K W)
    (hdimH : ∀ i, finrank 𝕜 (Hsp i) = finrank K (V i))
    (hdimM : ∀ M, finrank 𝕜 (Mmap M) = finrank K M)
    (hdimQ : ∀ M i, have _ : CompleteSpace (Mmap M)ᗮ := FiniteDimensional.completeSpace 𝕜 _
      finrank 𝕜 (range ((Mmap M)ᗮ.starProjection.toLinearMap ∘ₗ T i)) =
        finrank K (V i ⧸ ker (M.mkQ.comp (B i))))
    (hbost : ∀ i (M : Submodule K W), M < ⊤ → ker (M.mkQ.comp (B i)) < ⊤ →
      quotientArakelovSlope (degV i) (ker (M.mkQ.comp (B i))) ⊤ - h i ≤
        maximalArakelovSlope (quotientArakelovDegree degW M) ⊤)
    (hmean : s ≤ (∑ i : ι, (finrank K (V i) : ℝ) * (arakelovSlope (degV i) ⊤ - h i)) /
      (∑ i : ι, (finrank K (V i) : ℝ)))
    (hu : 0 ≤ u) (hspread : ∀ i : ι, 0 < finrank K (V i) →
      maximalArakelovSlope (degV i) ⊤ - h i ≤ s + u)
    (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (he0 : 0 ≤ e)
    (hδ : orthComplShare T (Mmap (hnSlopeSubspace degW s τ)) ≤ δ)
    (hη : offDiagGramDefectSq T ≤ η ^ 2) (he : diagGramDefect T ≤ e) :
    (finrank K W : ℝ) - (finrank K (hnSlopeSubspace degW s τ) : ℝ) ≤
      (1 - δ)⁻¹ * (η + 4 * (u / (u + τ)) + 4 * sqrt e) * (finrank K W : ℝ) := by
  let M := hnSlopeSubspace degW s τ
  have hQ_markov : (∑ i : ι, (finrank K (V i ⧸ ker (M.mkQ.comp (B i))) : ℝ)) ≤
      (u / (u + τ)) * ∑ i : ι, (finrank K (V i) : ℝ) := by
    by_cases hM_top : M = ⊤
    · rw [sum_eq_zero fun i _ ↦ by
        have hker : ker (M.mkQ.comp (B i)) = ⊤ := eq_top_iff.mpr fun _ _ ↦ by simp [hM_top]
        have := finrank_quotient_add_finrank (⊤ : Submodule K (V i)); rw [finrank_top] at this
        rw [hker, show finrank K (V i ⧸ (⊤ : Submodule K (V i))) = 0 by omega, Nat.cast_zero]]
      exact mul_nonneg (div_nonneg hu (by linarith)) hR.le
    · have hlt : M < ⊤ := lt_top_iff_ne_top.mpr hM_top
      exact (div_le_iff₀ hR).mp (markov_quotientRank_share_le degV h
        (fun i ↦ ker (M.mkQ.comp (B i))) s u τ hR hmean hu hspread hτ fun i hi ↦
          (hbost i M hlt hi).trans (maximalArakelovSlope_quotient_hnSlopeSubspace_lt _ s τ hlt).le)
  simpa only [hdimF, hdimM M] using hilbertSchmidt_frame_corank_le T (Mmap M) (α := u / (u + τ))
    (hdimF.symm ▸ hN) hδ0 hδ1 hη0 he0 (div_nonneg hu (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith)) hδ hη he
    (by simp_rw [hdimQ M, hdimH]; exact hQ_markov)

/-- **Abstract Multi-Source Frame Bost–Arakelov Evaluation Slope Theorem**. -/
theorem abstract_frame_bost_slope_ge (s u H δ η e : ℝ) (hN : 0 < finrank K W)
    (hR : 0 < ∑ i : ι, (finrank K (V i) : ℝ)) (hdimF : finrank 𝕜 F = finrank K W)
    (hdimH : ∀ i, finrank 𝕜 (Hsp i) = finrank K (V i))
    (hdimM : ∀ M, finrank 𝕜 (Mmap M) = finrank K M)
    (hdimQ : ∀ M i, have _ : CompleteSpace (Mmap M)ᗮ := FiniteDimensional.completeSpace 𝕜 _
      finrank 𝕜 (range ((Mmap M)ᗮ.starProjection.toLinearMap ∘ₗ T i)) =
        finrank K (V i ⧸ ker (M.mkQ.comp (B i))))
    (hbost : ∀ i (M : Submodule K W), M < ⊤ → ker (M.mkQ.comp (B i)) < ⊤ →
      quotientArakelovSlope (degV i) (ker (M.mkQ.comp (B i))) ⊤ - h i ≤
        maximalArakelovSlope (quotientArakelovDegree degW M) ⊤)
    (hmean : s ≤ (∑ i : ι, (finrank K (V i) : ℝ) * (arakelovSlope (degV i) ⊤ - h i)) /
      (∑ i : ι, (finrank K (V i) : ℝ)))
    (hu : 0 ≤ u) (hspread : ∀ i : ι, 0 < finrank K (V i) →
      maximalArakelovSlope (degV i) ⊤ - h i ≤ s + u)
    (hH : max 0 (s - minimalArakelovSlope degW) ≤ H) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (he0 : 0 ≤ e)
    (hδ : ∀ τ, 0 < τ → τ ≤ H → orthComplShare T (Mmap (hnSlopeSubspace degW s τ)) ≤ δ)
    (hη : offDiagGramDefectSq T ≤ η ^ 2) (he : diagGramDefect T ≤ e) :
    s - (1 - δ)⁻¹ * (4 * u * log (1 + H / u) + (η + 4 * sqrt e) * H) ≤ arakelovSlope degW ⊤ := by
  have hH0 : 0 ≤ H := (le_max_left _ _).trans hH
  let g : ℝ → ℝ := fun τ ↦ (1 - δ)⁻¹ * (η + 4 * (u / (u + τ)) + 4 * sqrt e) * (finrank K W : ℝ)
  have hint_u : IntervalIntegrable (fun τ : ℝ ↦ u / (u + τ)) volume 0 H :=
    hu.eq_or_lt.elim (fun h0 ↦ by subst h0; simp) fun hu_pos ↦
      (continuousOn_const.div (continuousOn_const.add continuousOn_id) fun τ hτ ↦ by
        rw [Set.uIcc_of_le hH0] at hτ; dsimp; linarith [hu_pos, hτ.1]).intervalIntegrable
  have hmono : ∫ τ in (0 : ℝ)..H, ((finrank K W : ℝ) - (finrank K (hnSlopeSubspace degW s τ) : ℝ)) ≤
      ∫ τ in (0 : ℝ)..H, g τ := by
    rw [intervalIntegral.integral_of_le hH0, intervalIntegral.integral_of_le hH0]
    exact setIntegral_mono_on (intervalIntegrable_hnCorank degW s H).1
      ((((intervalIntegrable_const.add (hint_u.const_mul 4)).add intervalIntegrable_const).const_mul
        (1 - δ)⁻¹).mul_const _).1 measurableSet_Ioc fun τ hτ ↦
      abstract_frame_bost_threshold_corank_le degW degV B h T Mmap s u τ δ η e hN hR hdimF hdimH
        hdimM hdimQ hbost hmean hu hspread hτ.1 hδ0 hδ1 hη0 he0 (hδ τ hτ.1 hτ.2) hη he
  have hint_val : ∫ τ in (0 : ℝ)..H, g τ = (finrank K W : ℝ) *
      ((1 - δ)⁻¹ * (4 * u * log (1 + H / u) + (η + 4 * sqrt e) * H)) := by
    simp only [g, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hint_u.const_mul 4))
        intervalIntegrable_const, intervalIntegral.integral_add intervalIntegrable_const
        (hint_u.const_mul 4), intervalIntegral.integral_const_mul, integral_u_div_add_eq hu hH0,
      intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      smul_eq_mul]; ring
  have hdiv := (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hN)).mp
    ((hnLayerCake_le_integral degW s H hH).trans (hmono.trans_eq hint_val)); linarith
end AbstractFrameBost
end HilbertSchmidtFrames
section HermitianFrameBost
variable {K W : Type*} [Field K] [NumberField K]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
private lemma finrank_ker_placeFiberMap {𝕜 A B : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [AddCommGroup A] [Module K A] [FiniteDimensional K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) : finrank 𝕜 (ker (placeFiberMap φ f)) = finrank K (ker f) := by
  let S := ker f; let fbar := (range f).subtype.comp f.quotKerEquivRange.toLinearMap
  rw [show ker (placeFiberMap φ f) = range (placeFiberMap φ S.subtype) by
      rw [← ker_placeFiberMap_mkQ φ S]; ext z
      rw [mem_ker, mem_ker, show f = fbar.comp S.mkQ by ext; rfl, placeFiberMap_comp,
        LinearMap.comp_apply]
      exact ⟨fun h ↦ placeFiberMap_injective φ (show Function.Injective fbar from
          (Submodule.subtype_injective _).comp f.quotKerEquivRange.injective)
        (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩,
    finrank_range_of_inj (placeFiberMap_injective φ S.subtype_injective), finrank_placeFiber]

private lemma hermitian_bost_quotient_transfer {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) (F : HermitianLattice K W)
    (B : V →ₗ[K] W) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, B v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    {hB : ℝ} (hh : E.arakelovHeight F B (FractionalIdeal.absNorm
        (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ hB)
    {M : Submodule K W} (_hM : M < ⊤) (hker : ker (M.mkQ.comp B) < ⊤) :
    let _ : Module.Finite K V := Module.Finite.of_isFullLattice E.lattice
    let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
    quotientArakelovSlope E.subspaceDegree (ker (M.mkQ.comp B)) ⊤ - hB ≤
      maximalArakelovSlope (quotientArakelovDegree F.subspaceDegree M) ⊤ := by
  have _ : Module.Finite K V := Module.Finite.of_isFullLattice E.lattice
  have _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
  dsimp only; have hbost := E.bost_subspaceDegree_quotient_le F B I hint ⊤ M
  rw [top_inf_eq, F.subspaceDegree_quotient_eq_quotientArakelovDegree M] at hbost
  let Q : Submodule K (W ⧸ M) := ((⊤ : Submodule K V).map B).map M.mkQ
  have hQ_eq : Q = range (M.mkQ.comp B) := by ext; simp [Q]
  have hQ_ne : Q ≠ ⊥ := fun hbot ↦ hker.ne (eq_top_iff.mpr fun v _ ↦ by
    rw [mem_ker]; exact (mem_bot K).mp (hbot ▸ hQ_eq ▸ ⟨v, rfl⟩))
  have hrk_eq : (finrank K Q : ℝ) = (finrank K (⊤ : Submodule K V) : ℝ) -
      (finrank K (ker (M.mkQ.comp B)) : ℝ) := by
    have h1 := finrank_range_add_finrank_ker (M.mkQ.comp B); rw [hQ_eq, finrank_top]
    exact eq_sub_of_add_eq (by exact_mod_cast h1)
  have hQ_pos : (0 : ℝ) < (finrank K Q : ℝ) := Nat.cast_pos.mpr (one_le_finrank_iff.mpr hQ_ne)
  exact (by rw [quotientArakelovSlope_def, arakelovSlope_def, ← hrk_eq, sub_le_iff_le_add,
      div_le_iff₀ hQ_pos, add_mul, div_mul_cancel₀ _ hQ_pos.ne']; nlinarith :
    quotientArakelovSlope E.subspaceDegree (ker (M.mkQ.comp B)) ⊤ - hB ≤
      arakelovSlope (quotientArakelovDegree F.subspaceDegree M) Q).trans
    (arakelovSlope_le_maximalArakelovSlope hQ_ne le_top)

omit [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] in
private lemma finrank_range_orthProj_fiber {𝕜 V : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {HV FW : Type*} [NormedAddCommGroup HV] [InnerProductSpace 𝕜 HV] [FiniteDimensional 𝕜 HV]
    [NormedAddCommGroup FW] [InnerProductSpace 𝕜 FW] [FiniteDimensional 𝕜 FW]
    (eV : HV ≃ₗ[𝕜] PlaceFiber φ V) (T : HV →ₗ[𝕜] FW) (M : Submodule K W) (B : V →ₗ[K] W)
    (S : Submodule 𝕜 FW)
    (hS : ∀ x : HV, T x ∈ S ↔ placeFiberMap φ M.mkQ (placeFiberMap φ B (eV x)) = 0) :
    have _ : CompleteSpace Sᗮ := FiniteDimensional.completeSpace 𝕜 _
    finrank 𝕜 (range (Sᗮ.starProjection.toLinearMap ∘ₗ T)) =
      finrank K (V ⧸ ker (M.mkQ.comp B)) := by
  have _ := FiniteDimensional.completeSpace 𝕜 S; have _ := FiniteDimensional.completeSpace 𝕜 Sᗮ
  have hrk_ker : finrank 𝕜 (ker (Sᗮ.starProjection.toLinearMap ∘ₗ T)) =
      finrank K (ker (M.mkQ.comp B)) := by
    rw [show ker (Sᗮ.starProjection.toLinearMap ∘ₗ T) = (ker (placeFiberMap φ (M.mkQ.comp B))).comap
        eV.toLinearMap by ext x; rw [mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          starProjection_apply_eq_zero_iff, orthogonal_orthogonal, hS, mem_comap, mem_ker,
          placeFiberMap_comp, LinearMap.comp_apply]; rfl,
      comap_equiv_eq_map_symm eV, (equivMapOfInjective _ eV.symm.injective _).symm.finrank_eq,
      finrank_ker_placeFiberMap]
  have h1 := finrank_range_add_finrank_ker (Sᗮ.starProjection.toLinearMap ∘ₗ T)
  have h2 := finrank_quotient_add_finrank (ker (M.mkQ.comp B))
  rw [hrk_ker, eV.finrank_eq, finrank_placeFiber] at h1; omega
section HermitianFrameTheorems
variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
variable [∀ i, Module (𝓞 K) (V i)] [∀ i, IsScalarTower (𝓞 K) K (V i)]
variable (E : ∀ i, HermitianLattice K (V i)) (F : HermitianLattice K W) (B : ∀ i, V i →ₗ[K] W)
variable (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
private lemma hermitian_frame_bost_hyp
    (hint : ∀ i, ∀ v ∈ (E i).lattice,
      B i v ∈ (I i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (h : ι → ℝ) (hh : ∀ i, (E i).arakelovHeight F (B i)
      (FractionalIdeal.absNorm (I i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h i) {s u : ℝ}
    (hmean : s ≤ (∑ i : ι, ((E i).rank : ℝ) * ((E i).muHat - h i)) / (∑ i : ι, ((E i).rank : ℝ)))
    (hspread : ∀ i, 0 < (E i).rank → (E i).muMax - h i ≤ s + u) :
    (∀ i (M : Submodule K W), M < ⊤ → ker (M.mkQ.comp (B i)) < ⊤ →
        quotientArakelovSlope (E i).subspaceDegree (ker (M.mkQ.comp (B i))) ⊤ - h i ≤
          maximalArakelovSlope (quotientArakelovDegree F.subspaceDegree M) ⊤) ∧
      (s ≤ (∑ i : ι, (finrank K (V i) : ℝ) * (arakelovSlope (E i).subspaceDegree ⊤ - h i)) /
        (∑ i : ι, (finrank K (V i) : ℝ))) ∧
      (∀ i, 0 < finrank K (V i) → maximalArakelovSlope (E i).subspaceDegree ⊤ - h i ≤ s + u) :=
  ⟨fun i _ hM hker ↦ hermitian_bost_quotient_transfer (E i) F (B i) (I i) (hint i) (hh i) hM hker,
    by simpa [HermitianLattice.rank_def, arakelovSlope_subspaceDegree_top] using hmean,
    fun i hi ↦ by simpa [muMax_def] using hspread i (by rwa [HermitianLattice.rank_def])⟩

omit [Fintype ι] in
private lemma realFiber_orthProj_rank (w : {w : InfinitePlace K // w.IsReal}) (M : Submodule K W)
    (i : ι) : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
    let _ : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
    have _ : CompleteSpace (F.metric.quotientRealSub M w)ᗮ := FiniteDimensional.completeSpace ℝ _
    finrank ℝ (LinearMap.range ((F.metric.quotientRealSub M w)ᗮ.starProjection.toLinearMap ∘ₗ
      ((E i).realFiberCLM F (B i) w).toLinearMap)) = finrank K (V i ⧸ ker (M.mkQ.comp (B i))) := by
  have _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
  have _ : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
  exact finrank_range_orthProj_fiber (w.1.embedding_of_isReal w.2)
    (ArchRealFiber.linearEquiv (E i).metric w) _ M (B i) _ fun x ↦ by
      rw [mem_quotientRealSub_iff, ArchRealFiber.linearEquiv_apply, ContinuousLinearMap.coe_coe,
        realFiberCLM_apply]

/-- **Hermitian Multi-Source Frame Threshold Corank Bound** (at a real infinite place `w`). -/
theorem hermitian_frame_bost_threshold_corank_le_of_isReal
    (hint : ∀ i, ∀ v ∈ (E i).lattice,
      B i v ∈ (I i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (h : ι → ℝ) (hh : ∀ i, (E i).arakelovHeight F (B i)
      (FractionalIdeal.absNorm (I i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h i)
    (w : {w : InfinitePlace K // w.IsReal}) (s u τ δ η e : ℝ)
    (hN : 0 < F.rank) (hR : 0 < ∑ i : ι, ((E i).rank : ℝ))
    (hmean : s ≤ (∑ i : ι, ((E i).rank : ℝ) * ((E i).muHat - h i)) / (∑ i : ι, ((E i).rank : ℝ)))
    (hu : 0 ≤ u) (hspread : ∀ i, 0 < (E i).rank → (E i).muMax - h i ≤ s + u)
    (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (he0 : 0 ≤ e)
    (hδ : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      orthComplShare (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap)
        (F.metric.quotientRealSub (hnSlopeSubspace F.subspaceDegree s τ) w) ≤ δ)
    (hη : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      offDiagGramDefectSq (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) ≤ η ^ 2)
    (he : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      diagGramDefect (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) ≤ e) :
    let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
    (F.rank : ℝ) - (finrank K (hnSlopeSubspace F.subspaceDegree s τ) : ℝ) ≤
      (1 - δ)⁻¹ * (η + 4 * (u / (u + τ)) + 4 * sqrt e) * (F.rank : ℝ) := by
  have _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
  have _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
  obtain ⟨hb, hm, hs⟩ := hermitian_frame_bost_hyp E F B I hint h hh hmean hspread
  dsimp only; rw [F.rank_def]
  exact abstract_frame_bost_threshold_corank_le F.subspaceDegree (fun i ↦ (E i).subspaceDegree) B h
    (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) (fun M ↦ F.metric.quotientRealSub M w)
    s u τ δ η e (F.rank_def ▸ hN) (by simpa [HermitianLattice.rank_def] using hR)
    ((ArchRealFiber.linearEquiv F.metric w).finrank_eq.trans (finrank_placeFiber _))
    (fun i ↦ (ArchRealFiber.linearEquiv (E i).metric w).finrank_eq.trans (finrank_placeFiber _))
    (fun M ↦ finrank_quotientRealSub F.metric M w) (realFiber_orthProj_rank E F B w)
    hb hm hu hs hτ hδ0 hδ1 hη0 he0 hδ hη he

/-- **Multi-Source Near-Parseval Frame Bost–Arakelov Evaluation Slope Theorem** (real place). -/
theorem hermitian_frame_bost_slope_ge_of_isReal
    (hint : ∀ i, ∀ v ∈ (E i).lattice,
      B i v ∈ (I i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (h : ι → ℝ) (hh : ∀ i, (E i).arakelovHeight F (B i)
      (FractionalIdeal.absNorm (I i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h i)
    (w : {w : InfinitePlace K // w.IsReal}) (s u H δ η e : ℝ)
    (hN : 0 < F.rank) (hR : 0 < ∑ i : ι, ((E i).rank : ℝ))
    (hmean : s ≤ (∑ i : ι, ((E i).rank : ℝ) * ((E i).muHat - h i)) / (∑ i : ι, ((E i).rank : ℝ)))
    (hu : 0 ≤ u) (hspread : ∀ i, 0 < (E i).rank → (E i).muMax - h i ≤ s + u)
    (hH : max 0 (s - F.muMin) ≤ H) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (he0 : 0 ≤ e)
    (hδ : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      ∀ τ, 0 < τ → τ ≤ H → orthComplShare (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap)
        (F.metric.quotientRealSub (hnSlopeSubspace F.subspaceDegree s τ) w) ≤ δ)
    (hη : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      offDiagGramDefectSq (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) ≤ η ^ 2)
    (he : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      diagGramDefect (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) ≤ e) :
    s - (1 - δ)⁻¹ * (4 * u * log (1 + H / u) + (η + 4 * sqrt e) * H) ≤ F.muHat := by
  have _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
  have _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
  obtain ⟨hb, hm, hs⟩ := hermitian_frame_bost_hyp E F B I hint h hh hmean hspread
  rw [← F.arakelovSlope_subspaceDegree_top]
  exact abstract_frame_bost_slope_ge F.subspaceDegree (fun i ↦ (E i).subspaceDegree) B h
    (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) (fun M ↦ F.metric.quotientRealSub M w)
    s u H δ η e (F.rank_def ▸ hN) (by simpa [HermitianLattice.rank_def] using hR)
    ((ArchRealFiber.linearEquiv F.metric w).finrank_eq.trans (finrank_placeFiber _))
    (fun i ↦ (ArchRealFiber.linearEquiv (E i).metric w).finrank_eq.trans (finrank_placeFiber _))
    (fun M ↦ finrank_quotientRealSub F.metric M w) (realFiber_orthProj_rank E F B w)
    hb hm hu hs (by rwa [minimalArakelovSlope_subspaceDegree]) hδ0 hδ1 hη0 he0 hδ hη he

/-- **Multi-Source Near-Parseval Frame Bost–Arakelov Evaluation Slope Theorem** (complex place). -/
theorem hermitian_frame_bost_slope_ge_of_isComplex
    (hint : ∀ i, ∀ v ∈ (E i).lattice,
      B i v ∈ (I i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (h : ι → ℝ) (hh : ∀ i, (E i).arakelovHeight F (B i)
      (FractionalIdeal.absNorm (I i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h i)
    (w : {w : InfinitePlace K // w.IsComplex}) (s u H δ η e : ℝ)
    (hN : 0 < F.rank) (hR : 0 < ∑ i : ι, ((E i).rank : ℝ))
    (hmean : s ≤ (∑ i : ι, ((E i).rank : ℝ) * ((E i).muHat - h i)) / (∑ i : ι, ((E i).rank : ℝ)))
    (hu : 0 ≤ u) (hspread : ∀ i, 0 < (E i).rank → (E i).muMax - h i ≤ s + u)
    (hH : max 0 (s - F.muMin) ≤ H) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (he0 : 0 ≤ e)
    (hδ : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      ∀ τ, 0 < τ → τ ≤ H → orthComplShare (fun i ↦ ((E i).complexFiberCLM F (B i) w).toLinearMap)
        (F.metric.quotientComplexSub (hnSlopeSubspace F.subspaceDegree s τ) w) ≤ δ)
    (hη : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      offDiagGramDefectSq (fun i ↦ ((E i).complexFiberCLM F (B i) w).toLinearMap) ≤ η ^ 2)
    (he : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      diagGramDefect (fun i ↦ ((E i).complexFiberCLM F (B i) w).toLinearMap) ≤ e) :
    s - (1 - δ)⁻¹ * (4 * u * log (1 + H / u) + (η + 4 * sqrt e) * H) ≤ F.muHat := by
  have _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
  have _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
  obtain ⟨hb, hm, hs⟩ := hermitian_frame_bost_hyp E F B I hint h hh hmean hspread
  rw [← F.arakelovSlope_subspaceDegree_top]
  exact abstract_frame_bost_slope_ge F.subspaceDegree (fun i ↦ (E i).subspaceDegree) B h
    (fun i ↦ ((E i).complexFiberCLM F (B i) w).toLinearMap) (F.metric.quotientComplexSub · w)
    s u H δ η e (F.rank_def ▸ hN) (by simpa [HermitianLattice.rank_def] using hR)
    ((ArchComplexFiber.linearEquiv F.metric w).finrank_eq.trans (finrank_placeFiber _))
    (fun i ↦ (ArchComplexFiber.linearEquiv (E i).metric w).finrank_eq.trans (finrank_placeFiber _))
    (fun M ↦ finrank_quotientComplexSub F.metric M w) (fun M i ↦ finrank_range_orthProj_fiber
      w.1.embedding (ArchComplexFiber.linearEquiv (E i).metric w) _ M (B i) _ fun x ↦ by
        rw [mem_quotientComplexSub_iff, ArchComplexFiber.linearEquiv_apply,
          ContinuousLinearMap.coe_coe, complexFiberCLM_apply])
    hb hm hu hs (by rwa [minimalArakelovSlope_subspaceDegree]) hδ0 hδ1 hη0 he0 hδ hη he

/-- **Zero-Spread (`u = 0`) Specialization** dropping the `u * log(1 + H / u)` term cleanly. -/
theorem hermitian_frame_bost_slope_ge_zero_spread
    (hint : ∀ i, ∀ v ∈ (E i).lattice,
      B i v ∈ (I i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (h : ι → ℝ) (hh : ∀ i, (E i).arakelovHeight F (B i)
      (FractionalIdeal.absNorm (I i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h i)
    (w : {w : InfinitePlace K // w.IsReal}) (s H δ η e : ℝ)
    (hN : 0 < F.rank) (hR : 0 < ∑ i : ι, ((E i).rank : ℝ))
    (hmean : s ≤ (∑ i : ι, ((E i).rank : ℝ) * ((E i).muHat - h i)) / (∑ i : ι, ((E i).rank : ℝ)))
    (hspread : ∀ i, 0 < (E i).rank → (E i).muMax - h i ≤ s)
    (hH : max 0 (s - F.muMin) ≤ H) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (he0 : 0 ≤ e)
    (hδ : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      ∀ τ, 0 < τ → τ ≤ H → orthComplShare (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap)
        (F.metric.quotientRealSub (hnSlopeSubspace F.subspaceDegree s τ) w) ≤ δ)
    (hη : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      offDiagGramDefectSq (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) ≤ η ^ 2)
    (he : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      diagGramDefect (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) ≤ e) :
    s - (1 - δ)⁻¹ * ((η + 4 * sqrt e) * H) ≤ F.muHat := by
  simpa using hermitian_frame_bost_slope_ge_of_isReal E F B I hint h hh w s 0 H δ η e
    hN hR hmean le_rfl (by simpa using hspread) hH hδ0 hδ1 hη0 he0 hδ hη he

/-- **Field-Normalized Multi-Source Frame Bost–Arakelov Evaluation Slope Theorem** (real). -/
theorem hermitian_frame_bost_normMuHat_ge_of_isReal
    (hint : ∀ i, ∀ v ∈ (E i).lattice,
      B i v ∈ (I i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (h : ι → ℝ) (hh : ∀ i, (E i).htMap F (B i)
      (FractionalIdeal.absNorm (I i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h i)
    (w : {w : InfinitePlace K // w.IsReal}) (s u H δ η e : ℝ)
    (hN : 0 < F.rank) (hR : 0 < ∑ i : ι, ((E i).rank : ℝ))
    (hmean : s ≤ (∑ i : ι, ((E i).rank : ℝ) * ((E i).normMuHat - h i)) /
      (∑ i : ι, ((E i).rank : ℝ)))
    (hu : 0 ≤ u) (hspread : ∀ i, 0 < (E i).rank → (E i).normMuMax - h i ≤ s + u)
    (hH : max 0 (s - F.normMuMin) ≤ H) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (he0 : 0 ≤ e)
    (hδ : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      ∀ τ, 0 < τ → τ ≤ (finrank ℚ K : ℝ) * H →
        orthComplShare (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap)
          (F.metric.quotientRealSub (hnSlopeSubspace F.subspaceDegree ((finrank ℚ K : ℝ) * s) τ)
            w) ≤ δ)
    (hη : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      offDiagGramDefectSq (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) ≤ η ^ 2)
    (he : let _ : Module.Finite K W := Module.Finite.of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := Module.Finite.of_isFullLattice (E i).lattice
      diagGramDefect (fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap) ≤ e) :
    s - (1 - δ)⁻¹ * (4 * u * log (1 + H / u) + (η + 4 * sqrt e) * H) ≤ F.normMuHat := by
  let d : ℝ := finrank ℚ K; have hd_pos : 0 < d := Nat.cast_pos.mpr finrank_pos
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hmain := hermitian_frame_bost_slope_ge_of_isReal E F B I hint (fun i ↦ d * h i) (fun i ↦ by
      have := mul_le_mul_of_nonneg_left (hh i) hd_pos.le
      rwa [← arakelovHeight_eq_finrank_mul_htMap] at this)
    w (d * s) (d * u) (d * H) δ η e hN hR (by
      have := mul_le_mul_of_nonneg_left hmean hd_pos.le; rw [mul_div_assoc', mul_sum] at this
      exact this.trans_eq (congrArg (· / _) (sum_congr rfl fun i _ ↦ by
        rw [normMuHat_def, one_div]; field_simp [show (finrank ℚ K : ℝ) ≠ 0 from hd_ne]
        dsimp only [d]; ring)))
    (mul_nonneg hd_pos.le hu) (fun i hi ↦ by
      have := mul_le_mul_of_nonneg_left (hspread i hi) hd_pos.le
      rw [normMuMax_def, one_div, mul_sub, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul] at this
      linarith)
    (by have := mul_le_mul_of_nonneg_left hH hd_pos.le
        rwa [mul_max_of_nonneg _ _ hd_pos.le, mul_zero, mul_sub, normMuMin_def, one_div,
          ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul] at this) hδ0 hδ1 hη0 he0 hδ hη he
  rw [mul_div_mul_left H u hd_ne] at hmain
  have hmul := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hd_pos.le)
  have hlhs : d⁻¹ * (d * s - (1 - δ)⁻¹ * (4 * (d * u) * log (1 + H / u) +
      (η + 4 * sqrt e) * (d * H))) =
      s - (1 - δ)⁻¹ * (4 * u * log (1 + H / u) + (η + 4 * sqrt e) * H) := by field_simp [hd_ne]
  rw [normMuHat_def, one_div]; linarith
end HermitianFrameTheorems
end HermitianFrameBost
/-! ### Section 4: Concrete Ground Realizations and Drop-One Sharpness Counterexamples -/
section ConcreteRealizationsAndSharpness
private lemma starProjection_lm_congr {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {S₁ S₂ : Submodule 𝕜 F} [CompleteSpace S₁] [CompleteSpace S₂]
    (h : S₁ = S₂) : S₁.starProjection.toLinearMap = S₂.starProjection.toLinearMap := by subst h; rfl

private lemma orthComplShare_zero_of_span {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, FiniteDimensional 𝕜 (H i)] (T : ∀ i, H i →ₗ[𝕜] F)
    (hspan : (⨆ i : ι, range (T i)) = ⊤) (M : Submodule 𝕜 F) : orthComplShare T M = 0 := by
  have _ := FiniteDimensional.completeSpace 𝕜 (⨆ i : ι, range (T i))ᗮ
  rw [orthComplShare, show (⨆ i : ι, range (T i))ᗮ.starProjection.toLinearMap = 0 by
      rw [starProjection_lm_congr (by rw [hspan, top_orthogonal_eq_bot] : _ = ⊥)]
      exact LinearMap.ext fun x ↦ (mem_bot 𝕜).mp ((⊥ : Submodule 𝕜 F).starProjection_apply_mem x),
    comp_zero, hsNormSq_zero, zero_div]

private lemma orthonormal_frame_defects_zero {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, FiniteDimensional 𝕜 (H i)] (T : ∀ i, H i →ₗ[𝕜] F)
    (hiso : ∀ i (x y : H i), inner 𝕜 (T i x) (T i y) = inner 𝕜 x y)
    (horth : ∀ i j, i ≠ j → ∀ (x : H i) (y : H j), inner 𝕜 (T i x) (T j y) = 0)
    (hspan : (⨆ i : ι, range (T i)) = ⊤) :
    diagGramDefect T = 0 ∧ offDiagGramDefectSq T = 0 ∧ ∀ M, orthComplShare T M = 0 := by classical
  have _ := FiniteDimensional.completeSpace 𝕜 F
  have _ (i) := FiniteDimensional.completeSpace 𝕜 (H i)
  have hii : ∀ i, (T i).adjoint ∘ₗ T i = LinearMap.id := fun i ↦ LinearMap.ext fun y ↦
    ext_inner_left 𝕜 fun x ↦ by rw [LinearMap.comp_apply, adjoint_inner_right, id_apply, hiso]
  have hij : ∀ i j, i ≠ j → (T i).adjoint ∘ₗ T j = 0 := fun i j hne ↦ LinearMap.ext fun y ↦
    ext_inner_left 𝕜 fun x ↦ by rw [LinearMap.comp_apply, adjoint_inner_right, LinearMap.zero_apply,
      inner_zero_right, horth i j hne]
  exact ⟨by rw [diagGramDefect, sum_eq_zero fun i _ ↦ by rw [hii i, sub_self, hsNormSq_zero],
      zero_div],
    by rw [offDiagGramDefectSq, sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ by
      rw [hij i j (@Finset.ne_of_mem_erase _ _ _ _ _ hj).symm, hsNormSq_zero], zero_div],
    orthComplShare_zero_of_span T hspan⟩

private lemma norm_le_of_inner_eq {𝕜 A B : Type*} [RCLike 𝕜] [NormedAddCommGroup A]
    [InnerProductSpace 𝕜 A] [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] {x : A} {y : B}
    (h : inner 𝕜 y y = inner 𝕜 x x) : ‖y‖ ≤ 1 * ‖x‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := 𝕜),
    norm_sq_eq_re_inner (𝕜 := 𝕜), h]
section OrthSumHelpers
variable {K V₁ V₂ : Type*} [Field K] [NumberField K]
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
private lemma placeFiberProd_inl {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜) (z : PlaceFiber φ V₁) :
    placeFiberProd φ (placeFiberMap φ (inl K V₁ V₂) z) = (z, 0) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rw [placeFiberMap_tmul, inl_apply, placeFiberProd_tmul, TensorProduct.tmul_zero]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, Prod.mk_add_mk, add_zero]

private lemma placeFiberProd_inr {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜) (z : PlaceFiber φ V₂) :
    placeFiberProd φ (placeFiberMap φ (inr K V₁ V₂) z) = (0, z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rw [placeFiberMap_tmul, inr_apply, placeFiberProd_tmul, TensorProduct.tmul_zero]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, Prod.mk_add_mk, add_zero]

private lemma placeFiberMap_fst {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    (z : PlaceFiber φ (V₁ × V₂)) : placeFiberMap φ (fst K V₁ V₂) z = (placeFiberProd φ z).1 := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rw [placeFiberMap_tmul, placeFiberProd_tmul]; rfl
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]; rfl

private lemma placeFiberMap_snd {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    (z : PlaceFiber φ (V₁ × V₂)) : placeFiberMap φ (snd K V₁ V₂) z = (placeFiberProd φ z).2 := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rw [placeFiberMap_tmul, placeFiberProd_tmul]; rfl
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]; rfl

private lemma placeFiberProd_decomp {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    (z : PlaceFiber φ (V₁ × V₂)) : z = placeFiberMap φ (inl K V₁ V₂) (placeFiberProd φ z).1 +
      placeFiberMap φ (inr K V₁ V₂) (placeFiberProd φ z).2 :=
  (placeFiberProd φ).injective (by
    rw [map_add, placeFiberProd_inl, placeFiberProd_inr, Prod.mk_add_mk, add_zero, zero_add])

private lemma core_inner_zero_left {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (y : F) : c.inner 0 y = 0 := by simpa using c.smul_left 0 y 0

private lemma core_inner_zero_right {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (x : F) : c.inner x 0 = 0 := by
  have h := congrArg (starRingEnd 𝕜) (c.conj_inner_symm 0 x)
  rwa [core_inner_zero_left, map_zero, starRingEnd_self_apply] at h
variable [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
variable [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
variable (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂)
private lemma inner_realFiber_orthSum (w : {w : InfinitePlace K // w.IsReal}) :
    (∀ x y, inner ℝ (E₁.realFiberCLM (E₁.orthSum E₂) (inl K V₁ V₂) w x)
        (E₁.realFiberCLM (E₁.orthSum E₂) (inl K V₁ V₂) w y) = inner ℝ x y) ∧
      (∀ x y, inner ℝ (E₂.realFiberCLM (E₁.orthSum E₂) (inr K V₁ V₂) w x)
        (E₂.realFiberCLM (E₁.orthSum E₂) (inr K V₁ V₂) w y) = inner ℝ x y) ∧
      (∀ x y, inner ℝ (E₁.realFiberCLM (E₁.orthSum E₂) (inl K V₁ V₂) w x)
        (E₂.realFiberCLM (E₁.orthSum E₂) (inr K V₁ V₂) w y) = 0) :=
  ⟨fun ⟨x⟩ ⟨y⟩ ↦ by rw [realFiberCLM_apply, realFiberCLM_apply, ArchRealFiber.inner_of_eq,
      ArchRealFiber.inner_of_eq, orthSum_metric, orthSum_realCore_inner, placeFiberProd_inl,
      placeFiberProd_inl]; exact (congrArg _ (core_inner_zero_left _ _)).trans (add_zero _),
  fun ⟨x⟩ ⟨y⟩ ↦ by rw [realFiberCLM_apply, realFiberCLM_apply, ArchRealFiber.inner_of_eq,
      ArchRealFiber.inner_of_eq, orthSum_metric, orthSum_realCore_inner, placeFiberProd_inr,
      placeFiberProd_inr]; exact (congrArg (· + _) (core_inner_zero_left _ _)).trans (zero_add _),
  fun ⟨x⟩ ⟨y⟩ ↦ by rw [realFiberCLM_apply, realFiberCLM_apply, ArchRealFiber.inner_of_eq,
      orthSum_metric, orthSum_realCore_inner, placeFiberProd_inl, placeFiberProd_inr]; exact
      (congrArg₂ (· + ·) (core_inner_zero_right _ _) (core_inner_zero_left _ _)).trans (add_zero _)⟩

private lemma inner_complexFiber_orthSum (w : {w : InfinitePlace K // w.IsComplex}) :
    (∀ x y, inner ℂ (E₁.complexFiberCLM (E₁.orthSum E₂) (inl K V₁ V₂) w x)
        (E₁.complexFiberCLM (E₁.orthSum E₂) (inl K V₁ V₂) w y) = inner ℂ x y) ∧
      (∀ x y, inner ℂ (E₂.complexFiberCLM (E₁.orthSum E₂) (inr K V₁ V₂) w x)
        (E₂.complexFiberCLM (E₁.orthSum E₂) (inr K V₁ V₂) w y) = inner ℂ x y) ∧
      (∀ x y, inner ℂ (E₁.complexFiberCLM (E₁.orthSum E₂) (inl K V₁ V₂) w x)
        (E₂.complexFiberCLM (E₁.orthSum E₂) (inr K V₁ V₂) w y) = 0) :=
  ⟨fun ⟨x⟩ ⟨y⟩ ↦ by rw [complexFiberCLM_apply, complexFiberCLM_apply, ArchComplexFiber.inner_of_eq,
      ArchComplexFiber.inner_of_eq, orthSum_metric, orthSum_complexCore_inner, placeFiberProd_inl,
      placeFiberProd_inl]; exact (congrArg _ (core_inner_zero_left _ _)).trans (add_zero _),
  fun ⟨x⟩ ⟨y⟩ ↦ by rw [complexFiberCLM_apply, complexFiberCLM_apply, ArchComplexFiber.inner_of_eq,
      ArchComplexFiber.inner_of_eq, orthSum_metric, orthSum_complexCore_inner, placeFiberProd_inr,
      placeFiberProd_inr]; exact (congrArg (· + _) (core_inner_zero_left _ _)).trans (zero_add _),
  fun ⟨x⟩ ⟨y⟩ ↦ by rw [complexFiberCLM_apply, complexFiberCLM_apply, ArchComplexFiber.inner_of_eq,
      orthSum_metric, orthSum_complexCore_inner, placeFiberProd_inl, placeFiberProd_inr]; exact
      (congrArg₂ (· + ·) (core_inner_zero_right _ _) (core_inner_zero_left _ _)).trans (add_zero _)⟩

private lemma opNormAt_orthSum_in_le (w : InfinitePlace K) :
    E₁.opNormAt (E₁.orthSum E₂) (inl K V₁ V₂) w ≤ 1 ∧
      E₂.opNormAt (E₁.orthSum E₂) (inr K V₁ V₂) w ≤ 1 :=
  ⟨E₁.opNormAt_le_of_bound (E₁.orthSum E₂) (inl K V₁ V₂) (fun _ ↦ zero_le_one)
    (fun _ _ ↦ norm_le_of_inner_eq ((inner_realFiber_orthSum E₁ E₂ _).1 _ _))
    (fun _ _ ↦ norm_le_of_inner_eq ((inner_complexFiber_orthSum E₁ E₂ _).1 _ _)) w,
  E₂.opNormAt_le_of_bound (E₁.orthSum E₂) (inr K V₁ V₂) (fun _ ↦ zero_le_one)
    (fun _ _ ↦ norm_le_of_inner_eq ((inner_realFiber_orthSum E₁ E₂ _).2.1 _ _))
    (fun _ _ ↦ norm_le_of_inner_eq ((inner_complexFiber_orthSum E₁ E₂ _).2.1 _ _)) w⟩

private lemma span_range_inl_inr_real (w : {w : InfinitePlace K // w.IsReal}) :
    range (E₁.realFiberCLM (E₁.orthSum E₂) (inl K V₁ V₂) w).toLinearMap ⊔
      range (E₂.realFiberCLM (E₁.orthSum E₂) (inr K V₁ V₂) w).toLinearMap = ⊤ :=
  eq_top_iff.mpr fun ⟨z⟩ _ ↦ by
    rw [show (ArchRealFiber.of z : ArchRealFiber (E₁.orthSum E₂).metric w) = E₁.realFiberCLM _ _ w
        ⟨(placeFiberProd _ z).1⟩ + E₂.realFiberCLM _ _ w ⟨(placeFiberProd _ z).2⟩ by
      rw [realFiberCLM_apply, realFiberCLM_apply]
      exact ArchRealFiber.ext (placeFiberProd_decomp _ z)]; exact add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

private lemma span_range_inl_inr_complex (w : {w : InfinitePlace K // w.IsComplex}) :
    range (E₁.complexFiberCLM (E₁.orthSum E₂) (inl K V₁ V₂) w).toLinearMap ⊔
      range (E₂.complexFiberCLM (E₁.orthSum E₂) (inr K V₁ V₂) w).toLinearMap = ⊤ :=
  eq_top_iff.mpr fun ⟨z⟩ _ ↦ by
    rw [show (ArchComplexFiber.of z : ArchComplexFiber (E₁.orthSum E₂).metric w) =
      E₁.complexFiberCLM _ _ w ⟨(placeFiberProd _ z).1⟩ + E₂.complexFiberCLM _ _ w
        ⟨(placeFiberProd _ z).2⟩ by rw [complexFiberCLM_apply, complexFiberCLM_apply]
                                    exact ArchComplexFiber.ext (placeFiberProd_decomp _ z)]
    exact add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
end OrthSumHelpers
section HeightHelpers
variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
private lemma arakelovHeight_le_zero_of_opNormAt_le_one (E : HermitianLattice K V)
    (F : HermitianLattice K W) (φ : V →ₗ[K] W) (h : ∀ w : InfinitePlace K, E.opNormAt F φ w ≤ 1) :
    E.arakelovHeight F φ (FractionalIdeal.absNorm
      ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ 0 := by
  rw [arakelovHeight_def]
  simp only [Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, log_one, sub_zero]
  exact sum_nonpos fun w _ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (log_nonpos (E.opNormAt_nonneg F φ w) (h w))

private lemma htMap_nonpos_of_arakelovHeight_nonpos {E : HermitianLattice K V}
    {F : HermitianLattice K W} {φ : V →ₗ[K] W} {d : ℝ} (h : E.arakelovHeight F φ d ≤ 0) :
    E.htMap F φ d ≤ 0 := by
  rw [htMap_def]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

omit [NumberField K] in
private lemma mem_one_smul_lattice (Λ : Submodule (𝓞 K) W) {x : W} (hx : x ∈ Λ) :
    x ∈ ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • Λ := by
  rw [Units.val_one]; simpa only [one_smul] using Submodule.smul_mem_smul
    ((FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨1, map_one (algebraMap (𝓞 K) K)⟩) hx
end HeightHelpers
private lemma trivial_slope_data (K : Type*) [Field K] [NumberField K] :
    (HermitianLattice.trivial K).rank = 1 ∧ (HermitianLattice.trivial K).muHat = 0 ∧
      (HermitianLattice.trivial K).muMax = 0 :=
  have hrk : (HermitianLattice.trivial K).rank = 1 := by
    rw [HermitianLattice.rank_def, finrank_self]
  ⟨hrk, by rw [muHat_def, arakelovDeg_trivial, zero_div],
    by rw [muMax_of_rank_one _ hrk, arakelovDeg_trivial]⟩

/-- Every infinite place of `ℚ` is real. -/
theorem rat_infinitePlace_isReal (w : InfinitePlace ℚ) : w.IsReal := by
  have hsum : ∑ u : InfinitePlace ℚ, u.mult = 1 := by rw [sum_mult_eq, finrank_self]
  have hw_le : w.mult ≤ 1 :=
    hsum ▸ single_le_sum (f := InfinitePlace.mult) (fun _ _ ↦ Nat.zero_le _) (mem_univ w)
  rcases w.isReal_or_isComplex with hr | hc
  · exact hr
  · have hm : w.mult = 2 := mult_isComplex ⟨w, hc⟩; omega

/-- Every infinite place of `ℚ(i) = CyclotomicField 4 ℚ` is complex. -/
theorem cyclotomicFour_isComplex (w : InfinitePlace (CyclotomicField 4 ℚ)) : w.IsComplex := by
  rw [← not_isReal_iff_isComplex]; intro hw
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
    convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim _ _
  let ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hprim := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hsq : ζ ^ 2 = -1 := (mul_eq_zero.mp (show (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 by
    have := hprim.pow_eq_one; linear_combination this)).resolve_left
      (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num))) |>
    eq_neg_of_add_eq_zero_left
  have hφ : (w.embedding_of_isReal hw ζ) ^ 2 = -1 := by rw [← map_pow, hsq, map_neg, map_one]
  nlinarith [sq_nonneg (w.embedding_of_isReal hw ζ)]

/-- **(Sec 4a — Rank-2 over `ℚ`)**: Orthonormal 2-source frame into `trivial ℚ ⊕ trivial ℚ`
achieving `u = η = e = δ = 0` and exact tight equality `0 = F.muHat` in the Bost frame theorem. -/
theorem orthonormal_rankTwo_rat_frame_tight (w : InfinitePlace ℚ) :
    let F := (HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)
    let E : Bool → HermitianLattice ℚ ℚ := fun _ ↦ HermitianLattice.trivial ℚ
    let B : Bool → (ℚ →ₗ[ℚ] ℚ × ℚ) := fun b ↦ cond b (inl ℚ ℚ ℚ) (inr ℚ ℚ ℚ)
    let wR : {w : InfinitePlace ℚ // w.IsReal} := ⟨w, rat_infinitePlace_isReal w⟩
    let T : Bool → (ArchRealFiber (HermitianLattice.trivial ℚ).metric wR →ₗ[ℝ]
        ArchRealFiber F.metric wR) := fun b ↦ ((E b).realFiberCLM F (B b) wR).toLinearMap
    F.rank = 2 ∧ F.muHat = 0 ∧ F.normMuHat = 0 ∧
      (∀ b : Bool, (E b).htMap F (B b) (FractionalIdeal.absNorm
        ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℝ) ≤ 0) ∧
      diagGramDefect T = 0 ∧ offDiagGramDefectSq T = 0 ∧ (∀ M, orthComplShare T M = 0) := by
  intro F E B wR T; obtain ⟨hrk1, hmu1, hmax1⟩ := trivial_slope_data ℚ
  have hdef := orthonormal_frame_defects_zero T
    (fun b x y ↦ by cases b <;> [exact (inner_realFiber_orthSum ..).2.1 x y;
      exact (inner_realFiber_orthSum ..).1 x y])
    (fun b₁ b₂ hne x y ↦ by cases b₁ <;> cases b₂ <;> first | exact absurd rfl hne |
      (rw [real_inner_comm]; exact (inner_realFiber_orthSum ..).2.2 y x) |
      exact (inner_realFiber_orthSum ..).2.2 x y)
    (by rw [iSup_bool_eq]; exact span_range_inl_inr_real _ _ wR)
  have hht := fun b ↦ arakelovHeight_le_zero_of_opNormAt_le_one (E b) F (B b) fun u ↦ by
    cases b <;> [exact (opNormAt_orthSum_in_le _ _ u).2; exact (opNormAt_orthSum_in_le _ _ u).1]
  have hrank : F.rank = 2 := by rw [F.rank_def, finrank_prod, finrank_self]
  have htight : 0 ≤ F.muHat := by
    simpa using hermitian_frame_bost_slope_ge_zero_spread E F B (fun _ ↦ 1) (fun b _ hv ↦ by
        cases b <;> refine mem_one_smul_lattice _ (by
          rw [orthSum_lattice]
          first | exact ⟨Submodule.zero_mem _, hv⟩ | exact ⟨hv, Submodule.zero_mem _⟩))
      (fun _ ↦ 0) hht wR 0 (max 0 (0 - F.muMin)) 0 0 0 (by omega) (by simp [E, hrk1])
      (by simp [E, hrk1, hmu1]) (fun b _ ↦ by simp [E, hmax1]) le_rfl le_rfl zero_lt_one le_rfl
      le_rfl (fun _ _ _ ↦ (hdef.2.2 _).le) (by rw [zero_pow two_ne_zero]; exact hdef.2.1.le)
      hdef.1.le
  have hmu : F.muHat = 0 := le_antisymm
    (by rw [muHat_def, arakelovDeg_orthSum, arakelovDeg_trivial, add_zero, zero_div]) htight
  exact ⟨hrank, hmu, by rw [normMuHat_def, hmu, mul_zero],
    fun b ↦ htMap_nonpos_of_arakelovHeight_nonpos (hht b), hdef.1, hdef.2.1, hdef.2.2⟩

/-- **(Sec 4a — Rank-3 over `ℚ`)**: Orthonormal 3-source frame into
`trivial ℚ ⊕ (trivial ℚ ⊕ trivial ℚ)` achieving `u = η = e = δ = 0` and exact `0 = F.muHat`. -/
theorem orthonormal_rankThree_rat_frame_tight (w : InfinitePlace ℚ) :
    let F₂ := (HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)
    let F := (HermitianLattice.trivial ℚ).orthSum F₂
    let E : Fin 3 → HermitianLattice ℚ ℚ := fun _ ↦ HermitianLattice.trivial ℚ
    let B : Fin 3 → (ℚ →ₗ[ℚ] ℚ × (ℚ × ℚ)) := fun i ↦ match i.1 with
      | 0 => inl ℚ ℚ (ℚ × ℚ)
      | 1 => (inr ℚ ℚ (ℚ × ℚ)).comp (inl ℚ ℚ ℚ)
      | _ => (inr ℚ ℚ (ℚ × ℚ)).comp (inr ℚ ℚ ℚ)
    let wR : {w : InfinitePlace ℚ // w.IsReal} := ⟨w, rat_infinitePlace_isReal w⟩
    let T : Fin 3 → (ArchRealFiber (HermitianLattice.trivial ℚ).metric wR →ₗ[ℝ]
        ArchRealFiber F.metric wR) := fun i ↦ ((E i).realFiberCLM F (B i) wR).toLinearMap
    F.rank = 3 ∧ F.muHat = 0 ∧ F.normMuHat = 0 ∧
      (∀ i : Fin 3, (E i).htMap F (B i) (FractionalIdeal.absNorm
        ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℝ) ≤ 0) ∧
      diagGramDefect T = 0 ∧ offDiagGramDefectSq T = 0 ∧ (∀ M, orthComplShare T M = 0) := by
  intro F₂ F E B wR T; obtain ⟨hrk1, hmu1, hmax1⟩ := trivial_slope_data ℚ
  have hcomp : ∀ (u : {u : InfinitePlace ℚ // u.IsReal}) (g : ℚ →ₗ[ℚ] ℚ × ℚ) x,
      (HermitianLattice.trivial ℚ).realFiberCLM F ((inr ℚ ℚ (ℚ × ℚ)).comp g) u x = F₂.realFiberCLM
        F (inr ℚ ℚ (ℚ × ℚ)) u ((HermitianLattice.trivial ℚ).realFiberCLM F₂ g u x) := fun _ _ _ ↦
    ArchRealFiber.ext (by simp only [realFiberCLM_apply, placeFiberMap_comp]; rfl)
  have hiso : ∀ (u : {u : InfinitePlace ℚ // u.IsReal}) (i : Fin 3) x y,
      inner ℝ ((E i).realFiberCLM F (B i) u x) ((E i).realFiberCLM F (B i) u y) = inner ℝ x y :=
    fun u i x y ↦ by fin_cases i <;> simp only [E, B] <;>
      first | exact (inner_realFiber_orthSum ..).1 x y |
        rw [hcomp, hcomp, (inner_realFiber_orthSum ..).2.1, (inner_realFiber_orthSum ..).1] |
        rw [hcomp, hcomp, (inner_realFiber_orthSum ..).2.1, (inner_realFiber_orthSum ..).2.1]
  have hdef := orthonormal_frame_defects_zero T (hiso wR)
    (fun i j hne x y ↦ by fin_cases i <;> fin_cases j <;> simp only [T, E, B,
        ContinuousLinearMap.coe_coe] <;> first | exact absurd rfl hne |
      (rw [hcomp]; exact (inner_realFiber_orthSum ..).2.2 _ _) |
      (rw [hcomp, real_inner_comm]; exact (inner_realFiber_orthSum ..).2.2 _ _) |
      (rw [hcomp, hcomp, (inner_realFiber_orthSum ..).2.1];
        exact (inner_realFiber_orthSum ..).2.2 _ _) |
      (rw [hcomp, hcomp, (inner_realFiber_orthSum ..).2.1, real_inner_comm]
       exact (inner_realFiber_orthSum ..).2.2 _ _))
    (eq_top_iff.mpr fun z _ ↦ by
      obtain ⟨_, ha, _, ⟨u, rfl⟩, rfl⟩ :=
        mem_sup.mp (show z ∈ _ by rw [span_range_inl_inr_real]; exact mem_top)
      obtain ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩ :=
        mem_sup.mp (show u ∈ _ by rw [span_range_inl_inr_real]; exact mem_top)
      rw [map_add]; exact add_mem (le_iSup (fun i ↦ range (T i)) 0 ha) (add_mem
        (le_iSup (fun i ↦ range (T i)) 1 ⟨x₁, hcomp wR _ x₁⟩)
        (le_iSup (fun i ↦ range (T i)) 2 ⟨x₂, hcomp wR _ x₂⟩)))
  have hht := fun i ↦ arakelovHeight_le_zero_of_opNormAt_le_one (E i) F (B i) fun u ↦ by
    have hu := rat_infinitePlace_isReal u; rw [opNormAt_of_isReal _ _ _ hu]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      norm_le_of_inner_eq (hiso ⟨u, hu⟩ i x x)
  have hrank : F.rank = 3 := by rw [F.rank_def, finrank_prod, finrank_prod, finrank_self]
  have htight : 0 ≤ F.muHat := by
    simpa using hermitian_frame_bost_slope_ge_zero_spread E F B (fun _ ↦ 1) (fun i _ hv ↦ by
      fin_cases i <;> refine mem_one_smul_lattice _ (by simpa [F, F₂, B, orthSum_lattice] using hv))
      (fun _ ↦ 0) hht wR 0 (max 0 (0 - F.muMin)) 0 0 0 (by omega) (by simp [E, hrk1])
      (by simp [E, hrk1, hmu1]) (fun i _ ↦ by simp [E, hmax1]) le_rfl le_rfl zero_lt_one le_rfl
      le_rfl (fun _ _ _ ↦ (hdef.2.2 _).le) (by rw [zero_pow two_ne_zero]; exact hdef.2.1.le)
      hdef.1.le
  have hmu : F.muHat = 0 := le_antisymm (by rw [muHat_def, arakelovDeg_orthSum, arakelovDeg_orthSum,
    arakelovDeg_trivial, add_zero, add_zero, zero_div]) htight
  exact ⟨hrank, hmu, by rw [normMuHat_def, hmu, mul_zero],
    fun i ↦ htMap_nonpos_of_arakelovHeight_nonpos (hht i), hdef.1, hdef.2.1, hdef.2.2⟩

/-- **(Sec 4a — Rank-2 over `ℚ(i)`)**: Orthonormal 2-source frame over `CyclotomicField 4 ℚ` at a
complex infinite place achieving `u = η = e = δ = 0` and exact tight equality `0 = F.muHat`. -/
theorem orthonormal_rankTwo_gaussian_frame_tight (w : InfinitePlace (CyclotomicField 4 ℚ)) :
    let K := CyclotomicField 4 ℚ
    let F := (HermitianLattice.trivial K).orthSum (HermitianLattice.trivial K)
    let E : Bool → HermitianLattice K K := fun _ ↦ HermitianLattice.trivial K
    let B : Bool → (K →ₗ[K] K × K) := fun b ↦ cond b (inl K K K) (inr K K K)
    let wC : {w : InfinitePlace K // w.IsComplex} := ⟨w, cyclotomicFour_isComplex w⟩
    let T : Bool → (ArchComplexFiber (HermitianLattice.trivial K).metric wC →ₗ[ℂ]
        ArchComplexFiber F.metric wC) := fun b ↦ ((E b).complexFiberCLM F (B b) wC).toLinearMap
    F.rank = 2 ∧ F.muHat = 0 ∧ F.normMuHat = 0 ∧
      (∀ b : Bool, (E b).htMap F (B b) (FractionalIdeal.absNorm
        ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ 0) ∧
      diagGramDefect T = 0 ∧ offDiagGramDefectSq T = 0 ∧ (∀ M, orthComplShare T M = 0) := by
  intro K F E B wC T; obtain ⟨hrk1, hmu1, hmax1⟩ := trivial_slope_data K
  have hdef := orthonormal_frame_defects_zero T
    (fun b x y ↦ by cases b <;> [exact (inner_complexFiber_orthSum ..).2.1 x y;
      exact (inner_complexFiber_orthSum ..).1 x y])
    (fun b₁ b₂ hne x y ↦ by cases b₁ <;> cases b₂ <;> first | exact absurd rfl hne |
      (rw [← inner_conj_symm]; simp only [T, E, B, Bool.cond_true, Bool.cond_false,
        ContinuousLinearMap.coe_coe]; rw [(inner_complexFiber_orthSum ..).2.2, map_zero]) |
      exact (inner_complexFiber_orthSum ..).2.2 x y)
    (by rw [iSup_bool_eq]; exact span_range_inl_inr_complex _ _ wC)
  have hht := fun b ↦ arakelovHeight_le_zero_of_opNormAt_le_one (E b) F (B b) fun u ↦ by
    cases b <;> [exact (opNormAt_orthSum_in_le _ _ u).2; exact (opNormAt_orthSum_in_le _ _ u).1]
  have hrank : F.rank = 2 := by rw [F.rank_def, finrank_prod, finrank_self]
  have htight : 0 ≤ F.muHat := by
    simpa using hermitian_frame_bost_slope_ge_of_isComplex E F B (fun _ ↦ 1) (fun b _ hv ↦ by
        cases b <;> refine mem_one_smul_lattice _ (by
          rw [orthSum_lattice]
          first | exact ⟨Submodule.zero_mem _, hv⟩ | exact ⟨hv, Submodule.zero_mem _⟩))
      (fun _ ↦ 0) hht wC 0 0 (max 0 (0 - F.muMin)) 0 0 0 (by omega) (by simp [E, hrk1])
      (by simp [E, hrk1, hmu1]) le_rfl (fun b _ ↦ by simp [E, hmax1]) le_rfl le_rfl zero_lt_one
      le_rfl le_rfl (fun _ _ _ ↦ (hdef.2.2 _).le) (by rw [zero_pow two_ne_zero]; exact hdef.2.1.le)
      hdef.1.le
  have hmu : F.muHat = 0 := le_antisymm
    (by rw [muHat_def, arakelovDeg_orthSum, arakelovDeg_trivial, add_zero, zero_div]) htight
  exact ⟨hrank, hmu, by rw [normMuHat_def, hmu, mul_zero],
    fun b ↦ htMap_nonpos_of_arakelovHeight_nonpos (hht b), hdef.1, hdef.2.1, hdef.2.2⟩

/-- **(Sec 4b — Drop-Horizon Sharpness)**: When $H < s - \widehat{\mu}_{\min}(\overline{F})$, the
truncated Harder–Narasimhan layer-cake upper bound fails strictly on `diagRankTwo ℚ (1/2) 2`. -/
theorem drop_horizon_sharpness_rat :
    let F := diagRankTwo ℚ (1 / 2) 2 (by norm_num) (by norm_num)
    let s : ℝ := log 2; let H : ℝ := log 2 / 2
    0 < H ∧ s - F.muMin = 2 * log 2 ∧ H < s - F.muMin ∧
      (∫ τ in (0 : ℝ)..H,
        ((F.rank : ℝ) - (finrank ℚ (hnSlopeSubspace F.subspaceDegree s τ) : ℝ))) = log 2 / 2 ∧
      (F.rank : ℝ) * (s - F.muHat) = 2 * log 2 ∧
      ∫ τ in (0 : ℝ)..H, ((F.rank : ℝ) - (finrank ℚ (hnSlopeSubspace F.subspaceDegree s τ) : ℝ)) <
        (F.rank : ℝ) * (s - F.muHat) := by
  intro F s H; have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hH0 : 0 < H := by dsimp only [H]; linarith
  have hmu : F.muHat = 0 := by
    rw [muHat_diagRankTwo, finrank_self, Nat.cast_one, one_div, log_inv]; ring
  have hmuMin : F.muMin = -log 2 := by
    rw [muMin_diagRankTwo_of_lt ℚ _ _ (by norm_num), finrank_self, Nat.cast_one]; ring
  have hmuMax : F.muMax = log 2 := by
    rw [muMax_diagRankTwo_of_lt ℚ _ _ (by norm_num), finrank_self, Nat.cast_one, one_div, log_inv]
    ring
  have hrk : F.rank = 2 := rank_diagRankTwo ℚ _ _ _ _
  have hint_eq : ∫ τ in (0 : ℝ)..H,
      ((F.rank : ℝ) - (finrank ℚ (hnSlopeSubspace F.subspaceDegree s τ) : ℝ)) = log 2 / 2 := by
    rw [F.rank_def, hnLayerCake_integral_eq F.subspaceDegree s hH0.le]
    generalize hG : harderNarasimhanFiltration F.subspaceDegree = G
    have hG_eq : G = F.hnFiltration := hG ▸ F.hnFiltration_unique _; subst hG_eq
    have hlen : F.hnFiltration.length = 2 :=
      hnFiltration_length_diagRankTwo_of_lt ℚ _ _ (by norm_num)
    let e : Fin 2 ≃ Fin F.hnFiltration.length := finCongr hlen.symm
    have hstep1 : F.hnFiltration.step (e 0).succ = range (inl ℚ ℚ ℚ) :=
      hnFiltration_step_one_diagRankTwo_of_lt ℚ (by norm_num) (by norm_num) (by norm_num)
    rw [← Equiv.sum_comp e, Fin.sum_univ_two, show (e 0).castSucc = 0 from Fin.ext (by simp [e]),
      show (e 1).castSucc = (e 0).succ from Fin.ext (by simp [e]),
      show (e 1).succ = Fin.last F.hnFiltration.length from Fin.ext (by simp [e, hlen]),
      F.hnFiltration.step_zero, F.hnFiltration.step_last, hstep1,
      show e 0 = ⟨0, F.hnFiltration_length_pos (by omega)⟩ from Fin.ext (by simp [e]),
      ← F.muMax_eq_slope_zero (by omega), hmuMax, show e 1 = ⟨F.hnFiltration.length - 1,
        Nat.sub_lt (by omega) zero_lt_one⟩ from Fin.ext (by simp [e, hlen]),
      ← F.muMin_def (by omega), hmuMin, finrank_range_of_inj inl_injective, finrank_bot,
      finrank_top, finrank_prod, finrank_self, show min H (max 0 (s - log 2)) = 0 by
        dsimp only [s, H]; rw [sub_self, max_self, min_eq_right hH0.le],
      show min H (max 0 (s - -log 2)) = log 2 / 2 by
        dsimp only [s, H]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]]; norm_num
  exact ⟨hH0, by dsimp only [s]; rw [hmuMin]; ring, by dsimp only [s, H]; rw [hmuMin]; linarith,
    hint_eq, by rw [hrk, hmu]; dsimp only [s]; norm_num, by
      rw [hint_eq, hrk, hmu]; dsimp only [s]; norm_num; linarith⟩

/-- **(Sec 4c — Drop-Spanning Sharpness)**: A rank-1 source (`u = η = e = 0`, `h = 0`, `s = 0`)
with orthogonal-complement share `δ = 1` on `M = range inl` gives arbitrarily negative `F.muHat`. -/
theorem drop_spanning_sharpness_rat (w : InfinitePlace ℚ) (B : ℝ) :
    ∃ (r₂ : ℝ) (hr₂ : 0 < r₂),
      let E₀ := HermitianLattice.trivial ℚ
      let F := E₀.orthSum (E₀.scaleMetric (fun _ ↦ r₂) (fun _ ↦ hr₂))
      let B₀ : ℚ →ₗ[ℚ] ℚ × ℚ := inl ℚ ℚ ℚ
      let wR : {w : InfinitePlace ℚ // w.IsReal} := ⟨w, rat_infinitePlace_isReal w⟩
      let T : Unit → (ArchRealFiber E₀.metric wR →ₗ[ℝ] ArchRealFiber F.metric wR) :=
        fun _ ↦ (E₀.realFiberCLM F B₀ wR).toLinearMap
      E₀.htMap F B₀ (FractionalIdeal.absNorm
          ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℝ) ≤ 0 ∧
        diagGramDefect T = 0 ∧ offDiagGramDefectSq T = 0 ∧
        orthComplShare T (F.metric.quotientRealSub (range (inl ℚ ℚ ℚ)) wR) = 1 ∧ F.muHat < B := by
  classical
  let t : ℝ := max 1 (-2 * B + 1); refine ⟨exp t, exp_pos t, ?_⟩; intro E₀ F B₀ wR T
  have hT_iso : ∀ x y, inner ℝ (T () x) (T () y) = inner ℝ x y :=
    (inner_realFiber_orthSum E₀ _ wR).1
  have _ := FiniteDimensional.completeSpace ℝ (ArchRealFiber E₀.metric wR)
  have _ := FiniteDimensional.completeSpace ℝ (ArchRealFiber F.metric wR)
  have hdiag : diagGramDefect T = 0 := by
    rw [diagGramDefect, Finset.univ_unique, Finset.sum_singleton, show (T ()).adjoint ∘ₗ T () =
        LinearMap.id from LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ by
          rw [LinearMap.comp_apply, adjoint_inner_right, id_apply, hT_iso],
      sub_self, hsNormSq_zero, zero_div]
  let Msub := F.metric.quotientRealSub (range (inl ℚ ℚ ℚ)) wR
  have hU_eq : (⨆ i : Unit, range (T i)) = Msub := by
    rw [iSup_unique]; refine eq_of_le_of_finrank_eq (by
      rintro _ ⟨x, rfl⟩; rw [mem_quotientRealSub_iff, show T default x = E₀.realFiberCLM F B₀ wR x
        from rfl, realFiberCLM_apply]
      change placeFiberMap _ (range (inl ℚ ℚ ℚ)).mkQ (placeFiberMap _ (inl ℚ ℚ ℚ) x.val) = 0
      rw [← LinearMap.comp_apply, ← placeFiberMap_comp, show (range (inl ℚ ℚ ℚ)).mkQ.comp
        (inl ℚ ℚ ℚ) = 0 from LinearMap.ext fun a ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩,
        placeFiberMap_zero, LinearMap.zero_apply]) ?_
    rw [finrank_range_of_inj (fun x y hxy ↦ by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_eq_re_inner (𝕜 := ℝ),
          RCLike.re_to_real, ← hT_iso, map_sub, hxy, sub_self, inner_zero_left]),
      (ArchRealFiber.linearEquiv E₀.metric wR).finrank_eq, finrank_placeFiber,
      finrank_quotientRealSub, finrank_range_of_inj inl_injective]
  have hδ1 : orthComplShare T Msub = 1 := by
    have _ := FiniteDimensional.completeSpace ℝ Msub
    have _ := FiniteDimensional.completeSpace ℝ Msubᗮ
    have _ := FiniteDimensional.completeSpace ℝ (⨆ i : Unit, range (T i))ᗮ
    have h1 := finrank_add_finrank_orthogonal Msub
    rw [(ArchRealFiber.linearEquiv F.metric wR).finrank_eq, finrank_placeFiber, finrank_prod,
      finrank_self, finrank_quotientRealSub, finrank_range_of_inj inl_injective, finrank_self] at h1
    rw [orthComplShare, starProjection_lm_congr (congrArg (fun S : Submodule ℝ _ ↦ Sᗮ) hU_eq),
      starProjection_lm_comp_self, hsNormSq_starProjection, show finrank ℝ Msubᗮ = 1 by omega,
      Nat.cast_one, div_one]
  exact ⟨htMap_nonpos_of_arakelovHeight_nonpos (arakelovHeight_le_zero_of_opNormAt_le_one E₀ F B₀
      fun u ↦ (opNormAt_orthSum_in_le E₀ _ u).1), hdiag, by simp [offDiagGramDefectSq], hδ1, by
      rw [muHat_def, arakelovDeg_orthSum, arakelovDeg_scaleMetric, arakelovDeg_trivial,
        show E₀.rank = 1 by rw [E₀.rank_def, finrank_self], show F.rank = 2 by
          rw [F.rank_def, finrank_prod, finrank_self], Nat.cast_one, one_mul, zero_sub, zero_add,
        ← sum_mul, ← Nat.cast_sum, sum_mult_eq, finrank_self, Nat.cast_one, one_mul, log_exp]
      linarith [le_max_right (1 : ℝ) (-2 * B + 1)]⟩
section RatOrthSum
variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℚ V₁] [Module (𝓞 ℚ) V₁]
variable [IsScalarTower (𝓞 ℚ) ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂] [Module (𝓞 ℚ) V₂]
variable [IsScalarTower (𝓞 ℚ) ℚ V₂] (E₁ : HermitianLattice ℚ V₁) (E₂ : HermitianLattice ℚ V₂)
private lemma opNormAt_orthSum_proj_le_rat (v : InfinitePlace ℚ) :
    (E₁.orthSum E₂).opNormAt E₁ (fst ℚ V₁ V₂) v ≤ 1 ∧
      (E₁.orthSum E₂).opNormAt E₂ (snd ℚ V₁ V₂) v ≤ 1 := by
  have hv := rat_infinitePlace_isReal v; let vR : {u : InfinitePlace ℚ // u.IsReal} := ⟨v, hv⟩
  refine ⟨?_, ?_⟩ <;> (
    rw [opNormAt_of_isReal _ _ _ hv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ⟨z⟩ ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
      norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, RCLike.re_to_real, realFiberCLM_apply,
      ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq, orthSum_metric, orthSum_realCore_inner])
  · have h := (E₂.metric.realCore vR).re_inner_nonneg (placeFiberProd _ z).2
    rw [RCLike.re_to_real] at h; rw [placeFiberMap_fst]; linarith
  · have h := (E₁.metric.realCore vR).re_inner_nonneg (placeFiberProd _ z).1
    rw [RCLike.re_to_real] at h; rw [placeFiberMap_snd]; linarith

private lemma muMax_orthSum_le_rat {c : ℝ} (hc0 : 0 ≤ c) (h₁ : E₁.muMax ≤ c) (h₂ : E₂.muMax ≤ c)
    (hrk : 0 < (E₁.orthSum E₂).rank) : (E₁.orthSum E₂).muMax ≤ c := by
  let A := E₁.orthSum E₂; have _ : Module.Finite ℚ V₁ := Module.Finite.of_isFullLattice E₁.lattice
  have _ : Module.Finite ℚ V₂ := Module.Finite.of_isFullLattice E₂.lattice
  obtain ⟨U, hU_ne, hU_eq⟩ := A.exists_subspace_muHat_eq_muMax hrk
  have step : ∀ (W' : Type) [AddCommGroup W'] [Module ℚ W'] [Module (𝓞 ℚ) W']
      [IsScalarTower (𝓞 ℚ) ℚ W'] (G : HermitianLattice ℚ W') (f : V₁ × V₂ →ₗ[ℚ] W') S,
      G.muMax ≤ c → (∀ v ∈ A.lattice, f v ∈ G.lattice) → (∀ w, A.opNormAt G f w ≤ 1) →
      A.subspaceDegree S - A.subspaceDegree (S ⊓ ker f) ≤ (finrank ℚ (S.map f) : ℝ) * c :=
    fun W' _ _ _ _ G f S hc hint hop ↦ by
      have _ : Module.Finite ℚ W' := Module.Finite.of_isFullLattice G.lattice
      have hb := A.bost_subspaceDegree_quotient_le G f 1
        (fun _ hv ↦ mem_one_smul_lattice _ (hint _ hv)) S ⊥
      rw [show ker ((⊥ : Submodule ℚ W').mkQ.comp f) = ker f by
          ext; simp [Submodule.Quotient.mk_eq_zero],
        (equivMapOfInjective (⊥ : Submodule ℚ W').mkQ (ker_eq_bot.mp (Submodule.ker_mkQ ⊥))
          (S.map f)).symm.finrank_eq, G.subspaceDegree_quotient_eq_quotientArakelovDegree ⊥,
        Submodule.quotientArakelovDegree_map_mkQ G.subspaceDegree bot_le,
        subspaceDegree_bot, sub_zero] at hb
      have hht := arakelovHeight_le_zero_of_opNormAt_le_one A G f hop
      have hG := Submodule.bostDeg_le_finrank_mul_maximalArakelovSlope (deg := G.subspaceDegree)
        (U := S.map f) (W := ⊤) le_top; rw [← muMax_def] at hG
      nlinarith [Nat.cast_nonneg (α := ℝ) (finrank ℚ (S.map f))]
  have h1 := step V₁ E₁ (fst ℚ V₁ V₂) U h₁ (fun _ hv ↦ (orthSum_lattice E₁ E₂ ▸ hv).1)
    fun w ↦ (opNormAt_orthSum_proj_le_rat E₁ E₂ w).1
  have h2 := step V₂ E₂ (snd ℚ V₁ V₂) (U ⊓ ker (fst ℚ V₁ V₂)) h₂
    (fun _ hv ↦ (orthSum_lattice E₁ E₂ ▸ hv).2) fun w ↦ (opNormAt_orthSum_proj_le_rat E₁ E₂ w).2
  rw [show (U ⊓ ker (fst ℚ V₁ V₂)) ⊓ ker (snd ℚ V₁ V₂) = ⊥ from eq_bot_iff.mpr fun ⟨_, _⟩ h ↦ by
      simp only [Submodule.mem_inf, mem_ker, fst_apply, snd_apply, mem_bot, Prod.mk_eq_zero] at h ⊢
      exact ⟨h.1.2, h.2⟩, subspaceDegree_bot, sub_zero] at h2
  have hrk1 := finrank_range_add_finrank_ker ((fst ℚ V₁ V₂).comp U.subtype)
  rw [range_comp, Submodule.range_subtype, ← Submodule.finrank_map_subtype_eq U,
    show (ker ((fst ℚ V₁ V₂).comp U.subtype)).map U.subtype = U ⊓ ker (fst ℚ V₁ V₂) by
      ext x; simp only [Submodule.mem_map, mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mem_inf]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩, fun ⟨hx, hf⟩ ↦ ⟨⟨x, hx⟩, hf, rfl⟩⟩] at hrk1
  have hrk2 := Submodule.finrank_map_le (snd ℚ V₁ V₂) (U ⊓ ker (fst ℚ V₁ V₂))
  have hrkR : (finrank ℚ (U.map (fst ℚ V₁ V₂)) : ℝ) +
      (finrank ℚ ((U ⊓ ker (fst ℚ V₁ V₂)).map (snd ℚ V₁ V₂)) : ℝ) ≤ (finrank ℚ U : ℝ) :=
    by exact_mod_cast (by omega : _)
  rw [← hU_eq, muHat_def, HermitianLattice.rank_def, ← subspaceDegree_def,
    div_le_iff₀ (Nat.cast_pos.mpr (one_le_finrank_iff.mpr hU_ne))]; nlinarith
end RatOrthSum
private lemma drop_spread_of_rank32 {W : Type} [AddCommGroup W] [Module ℚ W] [Module (𝓞 ℚ) W]
    [IsScalarTower (𝓞 ℚ) ℚ W] (F : HermitianLattice ℚ W) (w : InfinitePlace ℚ)
    (hF_rk : F.rank = 32) (hF_deg : F.arakelovDeg = 0) (hF_max : F.muMax ≤ 0) :
    let E := ((HermitianLattice.trivial ℚ).scaleMetric (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ by norm_num)).orthSum F
    let B := snd ℚ ℚ W; let wR := (⟨w, rat_infinitePlace_isReal w⟩ : {w : InfinitePlace ℚ // _})
    let T : Unit → (ArchRealFiber E.metric wR →ₗ[ℝ] ArchRealFiber F.metric wR) :=
      fun _ ↦ (E.realFiberCLM F B wR).toLinearMap
    let _ : Module.Finite ℚ W := Module.Finite.of_isFullLattice F.lattice
    let _ : Module.Finite ℚ (ℚ × W) := Module.Finite.of_isFullLattice E.lattice
    let s : ℝ := log 2 / 33; let u : ℝ := (32 / 33 : ℝ) * log 2; let H : ℝ := log 2 / 33
    let e : ℝ := 1 / 32
    F.rank = 32 ∧ E.rank = 33 ∧ 0 < u ∧ E.muHat = s ∧ E.muMax ≤ s + u ∧ F.muMin = 0 ∧
      max 0 (s - F.muMin) = H ∧ E.htMap F B (FractionalIdeal.absNorm
        ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℝ) ≤ 0 ∧
      diagGramDefect T = e ∧ offDiagGramDefectSq T = 0 ∧ (∀ M, orthComplShare T M = 0) ∧
      F.muHat = 0 ∧ F.muHat < s - (1 - (0 : ℝ))⁻¹ * ((0 + 4 * sqrt e) * H) ∧
      s - (1 - (0 : ℝ))⁻¹ * (4 * u * log (1 + H / u) + (0 + 4 * sqrt e) * H) ≤ F.muHat := by
  intro E B wR T _ _ s u H e
  let Eh := (HermitianLattice.trivial ℚ).scaleMetric (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
  have hlog2 : 0 < log 2 := log_pos (by norm_num); obtain ⟨hr0, _, _⟩ := trivial_slope_data ℚ
  have hF_mu : F.muHat = 0 := by rw [muHat_def, hF_deg, zero_div]
  have hF_max0 : F.muMax = 0 := le_antisymm hF_max (hF_mu ▸ F.muHat_le_muMax)
  have hF_min : F.muMin = 0 := by
    have hlen := (F.isSemistable_iff_hnFiltration_length_eq_one (by omega)).mp
      ((F.isSemistable_iff_muMax_eq_muHat (by omega)).mpr (hF_max0.trans hF_mu.symm))
    rw [F.muMin_def (by omega), show (⟨F.hnFiltration.length - 1, _⟩ : Fin F.hnFiltration.length) =
      ⟨0, F.hnFiltration_length_pos (by omega)⟩ from Fin.ext (by simp [hlen]),
      ← F.muMax_eq_slope_zero (by omega), hF_max0]
  have hEh_deg : Eh.arakelovDeg = log 2 := by
    rw [arakelovDeg_scaleMetric, arakelovDeg_trivial, hr0, Nat.cast_one, one_mul, zero_sub,
      ← sum_mul, ← Nat.cast_sum, sum_mult_eq, finrank_self, Nat.cast_one, one_mul, one_div,
      log_inv, neg_neg]
  have hE_rk : E.rank = 33 := by rw [E.rank_def, finrank_prod, finrank_self, ← F.rank_def, hF_rk]
  have hE_mu : E.muHat = s := by
    rw [muHat_def, arakelovDeg_orthSum, hEh_deg, hF_deg, add_zero, hE_rk]; norm_num [s]
  have hE_max : E.muMax ≤ s + u := by
    have := muMax_orthSum_le_rat Eh F hlog2.le (by rw [muMax_of_rank_one _ (by
      rw [Eh.rank_def, finrank_self]), hEh_deg]) (by linarith) (show 0 < (Eh.orthSum F).rank by
        change 0 < E.rank; omega)
    dsimp only [s, u]; linarith
  have hht := arakelovHeight_le_zero_of_opNormAt_le_one E F B fun v ↦
    (opNormAt_orthSum_proj_le_rat Eh F v).2
  have _ := FiniteDimensional.completeSpace ℝ (ArchRealFiber Eh.metric wR)
  have _ := FiniteDimensional.completeSpace ℝ (ArchRealFiber F.metric wR)
  have _ := FiniteDimensional.completeSpace ℝ (ArchRealFiber E.metric wR)
  let I1 := (Eh.realFiberCLM E (inl ℚ ℚ W) wR).toLinearMap
  let P1 := (E.realFiberCLM Eh (fst ℚ ℚ W) wR).toLinearMap
  let J := (F.realFiberCLM E (inr ℚ ℚ W) wR).toLinearMap
  have hI1_adj : I1.adjoint = P1 := LinearMap.ext fun ⟨x⟩ ↦ ext_inner_left ℝ fun ⟨a⟩ ↦ by
    rw [adjoint_inner_right]
    change inner ℝ (Eh.realFiberCLM E _ wR ⟨a⟩) ⟨x⟩ = inner ℝ ⟨a⟩ (E.realFiberCLM Eh _ wR ⟨x⟩)
    rw [realFiberCLM_apply, realFiberCLM_apply, ArchRealFiber.inner_of_eq,
      ArchRealFiber.inner_of_eq, orthSum_metric, orthSum_realCore_inner, placeFiberProd_inl,
      placeFiberMap_fst]; exact (congrArg _ (core_inner_zero_left _ _)).trans (add_zero _)
  have hT_adj : (T ()).adjoint = J := LinearMap.ext fun ⟨y⟩ ↦ ext_inner_left ℝ fun ⟨x⟩ ↦ by
    rw [adjoint_inner_right]
    change inner ℝ (E.realFiberCLM F B wR ⟨x⟩) ⟨y⟩ = inner ℝ ⟨x⟩ (F.realFiberCLM E _ wR ⟨y⟩)
    rw [realFiberCLM_apply, realFiberCLM_apply, ArchRealFiber.inner_of_eq,
      ArchRealFiber.inner_of_eq, orthSum_metric, orthSum_realCore_inner, placeFiberProd_inr,
      placeFiberMap_snd]; dsimp only; rw [core_inner_zero_right, zero_add]
  have hI1_iso : I1.adjoint ∘ₗ I1 = LinearMap.id := LinearMap.ext fun y ↦ ext_inner_left ℝ
    fun x ↦ by rw [LinearMap.comp_apply, adjoint_inner_right, id_apply]
               exact (inner_realFiber_orthSum Eh F wR).1 x y
  have hdecomp : (T ()).adjoint ∘ₗ T () - LinearMap.id = -(I1 ∘ₗ I1.adjoint) := by
    rw [hT_adj, hI1_adj]; refine LinearMap.ext fun ⟨x⟩ ↦ eq_neg_of_add_eq_zero_left ?_
    have hx : (ArchRealFiber.of x : ArchRealFiber E.metric wR) = I1 (P1 ⟨x⟩) + J (T () ⟨x⟩) := by
      change _ = Eh.realFiberCLM E _ wR (E.realFiberCLM Eh _ wR ⟨x⟩) +
        F.realFiberCLM E _ wR (E.realFiberCLM F B wR ⟨x⟩)
      rw [realFiberCLM_apply, realFiberCLM_apply, realFiberCLM_apply, realFiberCLM_apply,
        placeFiberMap_fst, placeFiberMap_snd]; exact ArchRealFiber.ext (placeFiberProd_decomp _ x)
    change (J (T () ⟨x⟩) - ⟨x⟩) + I1 (P1 ⟨x⟩) = 0; rw [sub_add_eq_add_sub, add_comm, ← hx, sub_self]
  have hdiag : diagGramDefect T = e := by
    rw [diagGramDefect, Finset.univ_unique, Finset.sum_singleton, hdecomp, hsNormSq, map_neg,
      neg_comp, comp_neg, neg_neg, adjoint_comp, adjoint_adjoint, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc I1.adjoint I1, hI1_iso, id_comp, trace_comp_comm', hI1_iso, trace_id,
      RCLike.natCast_re, (ArchRealFiber.linearEquiv Eh.metric wR).finrank_eq,
      (ArchRealFiber.linearEquiv F.metric wR).finrank_eq, finrank_placeFiber, finrank_placeFiber,
      finrank_self, ← F.rank_def, hF_rk]; norm_num [e]
  have hoff : offDiagGramDefectSq T = 0 := by simp [offDiagGramDefectSq]
  have hδ := orthComplShare_zero_of_span T (eq_top_iff.mpr fun ⟨y⟩ _ ↦ by
    rw [iSup_unique]; exact ⟨J ⟨y⟩, by
      change E.realFiberCLM F B wR (F.realFiberCLM E _ wR ⟨y⟩) = ⟨y⟩
      rw [realFiberCLM_apply, realFiberCLM_apply]
      exact ArchRealFiber.ext (by rw [placeFiberMap_snd, placeFiberProd_inr])⟩)
  have hmaxH : max 0 (s - F.muMin) = H := by
    rw [hF_min, sub_zero, max_eq_right (by dsimp [s]; positivity)]
  have hsq : sqrt e < 1 / 4 := by dsimp only [e]; rw [sqrt_lt' (by norm_num)]; norm_num
  exact ⟨hF_rk, hE_rk, by dsimp [u]; positivity, hE_mu, hE_max, hF_min, hmaxH,
    htMap_nonpos_of_arakelovHeight_nonpos hht, hdiag, hoff, hδ, hF_mu,
    by rw [hF_mu]; dsimp only [s, H]; nlinarith,
    hermitian_frame_bost_slope_ge_of_isReal (fun _ : Unit ↦ E) F (fun _ ↦ B) (fun _ ↦ 1)
      (fun _ _ hv ↦ mem_one_smul_lattice _ ((orthSum_lattice Eh F ▸ hv).2)) (fun _ ↦ 0)
      (fun _ ↦ hht) wR s u H 0 0 e (by omega) (by simp [hE_rk]) (by simp [hE_rk, hE_mu])
      (by dsimp [u]; positivity) (fun _ _ ↦ by simpa using hE_max) hmaxH.le le_rfl zero_lt_one
      le_rfl (by norm_num [e]) (fun _ _ _ ↦ (hδ _).le)
      (by rw [zero_pow two_ne_zero]; exact hoff.le) hdiag.le⟩

/-- **(Sec 4d — Drop-Spread Sharpness)**: Rank-32 depth-5 `orthSum` counterexample to Theorem 3's
zero-spread bound (`δ = 0`, `η = 0`, `e = 1/32`, `4√e < 1`, `s = H = (log 2)/33`,
`u = (32/33) log 2`), where zero-spread fails while `4u log(1 + H/u)` recovers validity. -/
theorem drop_spread_sharpness_rat (w : InfinitePlace ℚ) :
    let L0 := HermitianLattice.trivial ℚ; let L1 := L0.orthSum L0
    let L2 := L1.orthSum L1; let L3 := L2.orthSum L2
    let L4 := L3.orthSum L3; let F := L4.orthSum L4
    let E := (L0.scaleMetric (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)).orthSum F
    let B := snd ℚ ℚ _
    let wR : {w : InfinitePlace ℚ // w.IsReal} := ⟨w, rat_infinitePlace_isReal w⟩
    let T : Unit → (ArchRealFiber E.metric wR →ₗ[ℝ] ArchRealFiber F.metric wR) :=
      fun _ ↦ (E.realFiberCLM F B wR).toLinearMap
    let _ : Module.Finite ℚ _ := Module.Finite.of_isFullLattice F.lattice
    let _ : Module.Finite ℚ _ := Module.Finite.of_isFullLattice E.lattice
    let s : ℝ := log 2 / 33; let u : ℝ := (32 / 33 : ℝ) * log 2; let H : ℝ := log 2 / 33
    let e : ℝ := 1 / 32
    F.rank = 32 ∧ E.rank = 33 ∧ 0 < u ∧ E.muHat = s ∧ E.muMax ≤ s + u ∧ F.muMin = 0 ∧
      max 0 (s - F.muMin) = H ∧ E.htMap F B (FractionalIdeal.absNorm
        ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℝ) ≤ 0 ∧
      diagGramDefect T = e ∧ offDiagGramDefectSq T = 0 ∧ (∀ M, orthComplShare T M = 0) ∧
      F.muHat = 0 ∧ F.muHat < s - (1 - (0 : ℝ))⁻¹ * ((0 + 4 * sqrt e) * H) ∧
      s - (1 - (0 : ℝ))⁻¹ * (4 * u * log (1 + H / u) + (0 + 4 * sqrt e) * H) ≤ F.muHat := by
  intro L0 L1 L2 L3 L4 F E B wR T _ _ s u H e
  have dbl : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [Module (𝓞 ℚ) V]
      [IsScalarTower (𝓞 ℚ) ℚ V] (A : HermitianLattice ℚ V) (n : ℕ), 0 < n →
      (A.rank = n ∧ A.arakelovDeg = 0 ∧ A.muMax ≤ 0) →
      (A.orthSum A).rank = 2 * n ∧ (A.orthSum A).arakelovDeg = 0 ∧ (A.orthSum A).muMax ≤ 0 :=
    fun V _ _ _ _ A n hn ⟨hr, hd, hm⟩ ↦
      have _ : Module.Finite ℚ V := Module.Finite.of_isFullLattice A.lattice
      have hr2 : (A.orthSum A).rank = 2 * n := by
        rw [HermitianLattice.rank_def, finrank_prod, ← A.rank_def, hr]; omega
      ⟨hr2, by rw [arakelovDeg_orthSum, hd, add_zero],
        muMax_orthSum_le_rat A A le_rfl hm hm (by omega)⟩
  obtain ⟨hr0, _, hm0⟩ := trivial_slope_data ℚ
  have ⟨hF_rk, hF_deg, hF_max⟩ := dbl _ L4 16 (by norm_num) (dbl _ L3 8 (by norm_num)
    (dbl _ L2 4 (by norm_num) (dbl _ L1 2 (by norm_num) (dbl _ L0 1 (by norm_num)
      ⟨hr0, arakelovDeg_trivial ℚ, hm0.le⟩))))
  norm_num at hF_rk; exact drop_spread_of_rank32 F w hF_rk hF_deg hF_max
end ConcreteRealizationsAndSharpness
end PaperLib.AlgebraicGeometry.Hermitian
