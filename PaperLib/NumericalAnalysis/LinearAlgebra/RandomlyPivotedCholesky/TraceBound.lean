module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomlyPivotedCholesky.Basic

import PaperLib.Analysis.Matrix.EffectiveRank
import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Randomly Pivoted Cholesky: Projection Step and Expected Trace Error Bounds

Develops the rank-`r` spectral projection inequality and the expected trace error bounds of
Chen, Epperly, Tropp, and Webber (*Randomly Pivoted Cholesky: Practical Approximation of a Kernel
Matrix with Few Entry Evaluations*) for Randomly Pivoted Cholesky (RPC) on real positive
semidefinite matrices `A : Matrix ι ι ℝ`, together with explicit `Fin 2` examples:

1. **Spectral tail and rank-`r` projection step**
   (`Matrix.PosSemidef.posSemidef_sub_truncatedSVD`, `Matrix.PosSemidef.trace_sub_truncatedSVD`,
   `Matrix.PosSemidef.integral_trace_rpcResidualPMF_le_two_pow_mul`,
   `Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_rank_step_le`).
2. **Expected trace error bounds**
   (`Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_le_of_log_bound`,
   `Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_le_of_rank_bound`,
   `Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_le`).
3. **Explicit `Fin 2` examples** (`Matrix.rpc_rank_one_exact_fin_two`,
   `Matrix.exists_rpc_trace_bound_fin_two`, `Matrix.rpc_sharpness_witnesses_fin_two`).

## Main declarations

- `Matrix.PosSemidef.posSemidef_sub_truncatedSVD`, `Matrix.PosSemidef.trace_sub_truncatedSVD`,
  `Matrix.PosSemidef.integral_trace_rpcResidualPMF_le_two_pow_mul`,
  `Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_rank_step_le`.
- `Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_le_of_log_bound`,
  `Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_le_of_rank_bound`,
  `Matrix.PosSemidef.integral_trace_sub_rpcFactorPMF_le`.
- `Matrix.rpc_rank_one_exact_fin_two`, `Matrix.exists_rpc_trace_bound_fin_two`,
  `Matrix.rpc_sharpness_witnesses_fin_two`.
-/

public section

namespace Matrix

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

/-! ### Private PMF, trace, and linear-algebra helpers -/

private lemma integral_bind_of_support_finite
    {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : PMF α} (hp : p.support.Finite) {q : α → PMF β}
    (hq : ∀ a ∈ p.support, (q a).support.Finite) (f : β → E) :
    ∫ b, f b ∂(p.bind q).toMeasure = ∫ a, (∫ b, f b ∂(q a).toMeasure) ∂p.toMeasure := by
  classical
  have hpq : (p.bind q).support.Finite := PMF.support_bind p q ▸ hp.biUnion hq
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hpq,
    PMF.integral_toMeasure_eq_sum_of_support_finite hp]
  have hbind (b : β) :
      ((p.bind q) b).toReal = ∑ a ∈ hp.toFinset, (p a).toReal * (q a b).toReal := by
    rw [PMF.bind_apply, tsum_eq_sum (s := hp.toFinset)]
    · rw [ENNReal.toReal_sum fun a _ ↦
        ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
      simp_rw [ENNReal.toReal_mul]
    · intro a ha; simp [(p.apply_eq_zero_iff a).mpr fun hm ↦ ha (hp.mem_toFinset.mpr hm)]
  simp_rw [hbind, Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_s : a ∈ p.support := hp.mem_toFinset.mp ha
  rw [← Finset.smul_sum, PMF.integral_toMeasure_eq_sum_of_support_finite (hq a ha_s)]
  congr 1; refine (Finset.sum_subset (fun b hb ↦ ?_) fun b _ hb ↦ ?_).symm
  · rw [hpq.mem_toFinset, PMF.mem_support_bind_iff]
    exact ⟨a, ha_s, (hq a ha_s).mem_toFinset.mp hb⟩
  · simp [((q a).apply_eq_zero_iff b).mpr fun hm ↦ hb ((hq a ha_s).mem_toFinset.mpr hm)]

private lemma integral_map_of_support_finite
    {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : PMF α} (hp : p.support.Finite) (g : α → β) (f : β → E) :
    ∫ b, f b ∂(p.map g).toMeasure = ∫ a, f (g a) ∂p.toMeasure := by
  rw [PMF.map, integral_bind_of_support_finite hp
    (fun _ _ ↦ by rw [Function.comp_apply, PMF.support_pure]; exact Set.finite_singleton _)]
  congr 1 with a; simp [PMF.toMeasure_pure, integral_dirac]

private lemma integral_map_fintype
    {α β E : Type*} [Fintype α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (g : α → β) (f : β → E) :
    ∫ b, f b ∂(p.map g).toMeasure = ∑ a : α, (p a).toReal • f (g a) := by
  classical
  have hfin : (p.map g).support.Finite := PMF.support_map g p ▸ (Set.toFinite p.support).image g
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hfin]
  have hmap (b : β) :
      ((p.map g) b).toReal = ∑ a : α, (if b = g a then (p a).toReal else 0) := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top]]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have hmem : g a ∈ hfin.toFinset := by
      rw [hfin.mem_toFinset, PMF.mem_support_map_iff]; exact ⟨a, (p.mem_support_iff a).mpr ha, rfl⟩
    rw [Finset.sum_eq_single (g a) (fun _ _ hne ↦ by simp [hne]) (fun hn ↦ absurd hmem hn)]; simp

private lemma ae_of_forall_mem_support {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : PMF α} {P : α → Prop} (h : ∀ a ∈ p.support, P a) : ∀ᵐ a ∂p.toMeasure, P a := by
  rw [← p.restrict_toMeasure_support]
  exact ae_restrict_of_forall_mem p.support_countable.measurableSet h

private lemma integral_sub_posSemidef_of_ae {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype ι] [DecidableEq ι] {p : PMF α} (hp : p.support.Finite)
    {X Y : α → Matrix ι ι ℝ} (hle : ∀ a ∈ p.support, X a ≤ Y a) :
    ∫ a, X a ∂p.toMeasure ≤ ∫ a, Y a ∂p.toMeasure := by
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hp,
    PMF.integral_toMeasure_eq_sum_of_support_finite hp, Matrix.le_iff, ← Finset.sum_sub_distrib]
  refine posSemidef_sum hp.toFinset fun a ha ↦ ?_
  rw [← smul_sub]
  exact (Matrix.le_iff.mp (hle a (hp.mem_toFinset.mp ha))).smul ENNReal.toReal_nonneg

private lemma integral_trace_id_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : PMF (Matrix ι ι ℝ)} (hp : p.support.Finite) :
    ∫ R, R.trace ∂p.toMeasure = (∫ R, R ∂p.toMeasure).trace := by
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hp,
    PMF.integral_toMeasure_eq_sum_of_support_finite hp, trace_sum]
  simp [trace_smul]

private lemma single_one_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι) (v : ι → ℝ) : Pi.single s (1 : ℝ) ⬝ᵥ v = v s := by simp [dotProduct, Pi.single_apply]

private lemma vecMulVec_mulVec' {ι : Type*} [Fintype ι] (u v x : ι → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i; simp only [vecMulVec_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma toEuclideanLin_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (B₁ * B₂).toEuclideanLin x = B₁.toEuclideanLin (B₂.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2; simp [toLpLin_apply, Matrix.mulVec_mulVec]

private lemma rank_eq_zero_iff_eq_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    A.rank = 0 ↔ A = 0 := by
  classical
  rw [A.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    LinearEquiv.map_eq_zero_iff]

private lemma inner_toEuclideanLin_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hXY : X ≤ Y) (x : EuclideanSpace ℝ ι) :
    ⟪x, X.toEuclideanLin x⟫_ℝ ≤ ⟪x, Y.toEuclideanLin x⟫_ℝ := by
  rw [← sub_nonneg, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub,
    ← toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simpa only [star_trivial] using (Matrix.le_iff.mp hXY).dotProduct_mulVec_nonneg x.ofLp

private lemma posSemidef_of_isHermitian_inner_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (h : ∀ x : EuclideanSpace ℝ ι, 0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ ?_
  rw [star_trivial]
  simpa only [← toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM] using h (WithLp.toLp 2 x)

private lemma rpcResidualPMF_zero_eq_pure {ι : Type*} [Fintype ι] (k : ℕ) :
    (0 : Matrix ι ι ℝ).rpcResidualPMF k = PMF.pure 0 := by
  have h1 : (0 : Matrix ι ι ℝ).rpcResidualPMF 1 = PMF.pure 0 := by
    rw [rpcResidualPMF_def, rpcNStepsPMF_succ, rpcNStepsPMF_zero, PMF.pure_bind]; dsimp only
    rw [rpcStepPMF_zero, PMF.pure_map, PMF.pure_map]
  induction k with
  | zero => exact rpcResidualPMF_zero 0
  | succ k ih => rw [rpcResidualPMF_succ, ih, PMF.pure_bind, h1]

private lemma PosSemidef.mem_support_rpcResidualPMF {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {k : ℕ} {R : Matrix ι ι ℝ} (hR : R ∈ (A.rpcResidualPMF k).support) :
    R.PosSemidef ∧ R ≤ A := by
  rw [rpcResidualPMF_def, PMF.mem_support_map_iff] at hR; rcases hR with ⟨⟨F, R'⟩, hmem, rfl⟩
  have hinv := hA.posSemidef_of_mem_support_rpcNStepsPMF hmem
  refine ⟨hinv.2.1, ?_⟩
  rw [Matrix.le_iff, mem_support_rpcNStepsPMF_eq_sub hmem, sub_sub_cancel]; exact hinv.1

private lemma integral_trace_sub_rpcFactorPMF_eq_residual {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure =
      ∫ R, R.trace ∂(A.rpcResidualPMF k).toMeasure := by
  classical
  rw [rpcFactorPMF_def, rpcResidualPMF_def,
    integral_map_of_support_finite (A.rpcNStepsPMF_support_finite k),
    integral_map_of_support_finite (A.rpcNStepsPMF_support_finite k)]
  refine integral_congr_ae (ae_of_forall_mem_support fun p hp ↦ ?_)
  dsimp only; rw [mem_support_rpcNStepsPMF_eq_sub hp]

private lemma PosSemidef.trace_smul_one_sub_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) : (X.trace • (1 : Matrix ι ι ℝ) - X).PosSemidef := by
  have h2 : ((X.trace - ‖X‖) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    (PosSemidef.one : (1 : Matrix ι ι ℝ).PosSemidef).smul (sub_nonneg.mpr hX.l2_opNorm_le_trace)
  simpa [sub_smul, sub_add_sub_cancel] using h2.add hX.l2_opNorm_smul_one_sub_posSemidef

private lemma iterate_rpcExpectedResidualOp_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∀ m : ℕ, (rpcExpectedResidualOp^[m] A).PosSemidef
  | 0 => hA
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterate_rpcExpectedResidualOp_posSemidef hA m).posSemidef_rpcExpectedResidualOp

private lemma iterate_rpcExpectedResidualOp_le {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∀ m : ℕ, rpcExpectedResidualOp^[m] A ≤ A
  | 0 => le_rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterate_rpcExpectedResidualOp_posSemidef hA m).rpcExpectedResidualOp_le.trans
      (iterate_rpcExpectedResidualOp_le hA m)

private lemma integral_iterate_rpcExpectedResidualOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {D : PMF α}
    (hfin : D.support.Finite) (f : α → Matrix ι ι ℝ) (hpsd : ∀ a ∈ D.support, (f a).PosSemidef)
    (m : ℕ) :
    ∫ a, rpcExpectedResidualOp^[m] (f a) ∂D.toMeasure ≤
      rpcExpectedResidualOp^[m] (∫ a, f a ∂D.toMeasure) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Function.iterate_succ_apply']
    have hfm (a : α) (ha : a ∈ D.support) : (rpcExpectedResidualOp^[m] (f a)).PosSemidef :=
      iterate_rpcExpectedResidualOp_posSemidef (hpsd a ha) m
    have hLHS : (∫ a, rpcExpectedResidualOp^[m] (f a) ∂D.toMeasure).PosSemidef := by
      rw [PMF.integral_toMeasure_eq_sum_of_support_finite hfin]
      exact posSemidef_sum _ fun a ha ↦ (hfm a (hfin.mem_toFinset.mp ha)).smul ENNReal.toReal_nonneg
    have hRHS : (∫ a, f a ∂D.toMeasure).PosSemidef := by
      rw [PMF.integral_toMeasure_eq_sum_of_support_finite hfin]
      exact posSemidef_sum _ fun a ha ↦
        (hpsd a (hfin.mem_toFinset.mp ha)).smul ENNReal.toReal_nonneg
    exact (PosSemidef.integral_rpcExpectedResidualOp_le hfin _ hfm).trans
      (hLHS.rpcExpectedResidualOp_mono (iterate_rpcExpectedResidualOp_posSemidef hRHS m) ih)

/-! ### Spectral truncated SVD, projection step, and trace error bound -/

section TraceErrorBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_rightSingularBasis_of_posSemidef {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι))) :
    A.toEuclideanLin (A.toEuclideanLin.rightSingularBasis i) =
      A.toEuclideanLin.singularValues i • A.toEuclideanLin.rightSingularBasis i := by
  let T := A.toEuclideanLin; let v := T.rightSingularBasis; let σ := T.singularValues i
  have hσ_nn : 0 ≤ σ := T.singularValues_nonneg i
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hadj : LinearMap.adjoint T = T := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq]
  have hTT : (T ∘ₗ T) (v i) = (σ ^ 2) • v i := by
    have h := T.adjoint_comp_self_rightSingularBasis i; rwa [hadj] at h
  refine b.toBasis.ext_elem fun k ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hk_eig : T (b k) = hA.isHermitian.eigenvalues₀ k • b k :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace k
  have hk_nn : 0 ≤ hA.isHermitian.eigenvalues₀ k := hA.eigenvalues₀_nonneg k
  have h1 : ⟪b k, T (v i)⟫_ℝ = hA.isHermitian.eigenvalues₀ k * ⟪b k, v i⟫_ℝ := by
    rw [← hT (b k) (v i), hk_eig, inner_smul_left, RCLike.conj_to_real]
  have h2 : ⟪b k, (T ∘ₗ T) (v i)⟫_ℝ = (hA.isHermitian.eigenvalues₀ k) ^ 2 * ⟪b k, v i⟫_ℝ := by
    rw [LinearMap.comp_apply, ← hT (b k) (T (v i)), hk_eig, inner_smul_left,
      RCLike.conj_to_real, h1]; ring
  rw [hTT, inner_smul_right] at h2
  have hzero : (hA.isHermitian.eigenvalues₀ k - σ) * (hA.isHermitian.eigenvalues₀ k + σ) *
      ⟪b k, v i⟫_ℝ = 0 := by nlinarith
  rw [h1, inner_smul_right]
  rcases mul_eq_zero.mp hzero with hprod | hc
  · rcases mul_eq_zero.mp hprod with hdiff | hsum
    · rw [sub_eq_zero.mp hdiff]
    · rw [show hA.isHermitian.eigenvalues₀ k = 0 from by linarith,
        show T.singularValues i = 0 from by linarith]
  · rw [hc, mul_zero, mul_zero]

private lemma trace_eq_sum_inner_orthonormalBasis {κ : Type*} [Fintype κ]
    (M : Matrix ι ι ℝ) (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) :
    M.trace = ∑ i : κ, ⟪v i, M.toEuclideanLin (v i)⟫_ℝ := by
  classical
  have htr : M.trace = LinearMap.trace ℝ (EuclideanSpace ℝ ι) M.toEuclideanLin := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.trace_toLin_eq M (EuclideanSpace.basisFun ι ℝ).toBasis).symm
  rw [htr, LinearMap.trace_eq_matrix_trace ℝ v.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

private lemma posSemidef_of_diagonal_rightSingularBasis (A B : Matrix ι ι ℝ)
    (μ : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hact : ∀ i, B.toEuclideanLin (A.toEuclideanLin.rightSingularBasis i) =
      μ i • A.toEuclideanLin.rightSingularBasis i) : B.PosSemidef := by
  set v := A.toEuclideanLin.rightSingularBasis
  have hsymm : B.IsHermitian := by
    rw [← isSymmetric_toEuclideanLin_iff]; intro x y
    calc ⟪B.toEuclideanLin x, y⟫_ℝ
        = ∑ i, ⟪B.toEuclideanLin (⟪v i, x⟫_ℝ • v i), y⟫_ℝ := by
            conv_lhs => rw [← v.sum_repr' x, map_sum, sum_inner]
      _ = ∑ i, ⟪v i, x⟫_ℝ * (μ i * ⟪v i, y⟫_ℝ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, hact, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
              RCLike.conj_to_real]
      _ = ∑ i, ⟪v i, y⟫_ℝ * (μ i * ⟪v i, x⟫_ℝ) := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, ⟪x, B.toEuclideanLin (⟪v i, y⟫_ℝ • v i)⟫_ℝ := Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, hact, inner_smul_right, inner_smul_right, real_inner_comm x (v i)]
      _ = ⟪x, B.toEuclideanLin y⟫_ℝ := by conv_rhs => rw [← v.sum_repr' y, map_sum, inner_sum]
  refine posSemidef_of_isHermitian_inner_nonneg hsymm fun x ↦ ?_
  have hre : ⟪B.toEuclideanLin x, x⟫_ℝ = RCLike.re ⟪B.toEuclideanLin x, x⟫_ℝ := rfl
  rw [real_inner_comm, hre, LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis _ v hact x]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (sq_nonneg _)

/-- For PSD `A`, `(A - A.truncatedSVD r).PosSemidef`. -/
theorem PosSemidef.posSemidef_sub_truncatedSVD {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (r : ℕ) :
    (A - A.truncatedSVD r).PosSemidef := by
  refine posSemidef_of_diagonal_rightSingularBasis A (A - A.truncatedSVD r)
    (fun i ↦ if (i : ℕ) < r then 0 else A.toEuclideanLin.singularValues i)
    (fun i ↦ by split_ifs <;> [exact le_rfl; exact A.toEuclideanLin.singularValues_nonneg i])
    fun i ↦ ?_
  rw [map_sub, LinearMap.sub_apply, PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis,
    toEuclideanLin_rightSingularBasis_of_posSemidef hA i]
  by_cases hi : (i : ℕ) < r <;> simp [hi]

/-- For PSD `A`, `(A - A.truncatedSVD r).trace = ∑ i with r ≤ i, hA.isHermitian.eigenvalues₀ i`. -/
theorem PosSemidef.trace_sub_truncatedSVD {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (r : ℕ) :
    (A - A.truncatedSVD r).trace =
      ∑ i : Fin (Fintype.card ι),
        if r ≤ (i : ℕ) then hA.isHermitian.eigenvalues₀ i else 0 := by
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) ≃ Fin (Fintype.card ι) :=
    finCongr finrank_euclideanSpace
  rw [trace_eq_sum_inner_orthonormalBasis (A - A.truncatedSVD r)
    (A.toEuclideanLin.rightSingularBasis.reindex e)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : (e.symm i : ℕ) = (i : ℕ) := rfl
  rw [OrthonormalBasis.reindex_apply, map_sub, LinearMap.sub_apply,
    PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis,
    toEuclideanLin_rightSingularBasis_of_posSemidef hA (e.symm i), hval]
  by_cases hi : (i : ℕ) < r
  · simp [hi, not_le.mpr hi]
  · simp only [hi, ↓reduceIte, sub_zero, not_lt.mp hi, inner_smul_right,
      real_inner_self_eq_norm_sq,
      A.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one (e.symm i), one_pow, mul_one]
    exact singularValues_toEuclideanLin_of_posSemidef hA i

omit [DecidableEq ι] in
private lemma rank_eq_trace_of_isSymm_idem {P : Matrix ι ι ℝ} (hPs : P.IsSymm)
    (hPid : P * P = P) : (P.rank : ℝ) = P.trace := by
  classical
  have hPh : P.IsHermitian := isHermitian_iff_isSymm.mpr hPs
  have hPpsd : P.PosSemidef := by
    rw [← hPid]; nth_rewrite 1 [← hPs.eq, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self P
  have heig (i : ι) : hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := by
    let u := hPh.eigenvectorBasis i
    have hu1 : P.toEuclideanLin u = hPh.eigenvalues i • u := by
      apply WithLp.ofLp_injective 2; simpa [u, toLpLin_apply] using hPh.mulVec_eigenvectorBasis i
    have hu2 : (P * P).toEuclideanLin u = (hPh.eigenvalues i ^ 2) • u := by
      rw [toEuclideanLin_mul, hu1, map_smul, hu1, smul_smul, sq]
    rw [hPid, hu1] at hu2
    have hne : u ≠ 0 := fun h0 ↦ by
      have hn := hPh.eigenvectorBasis.orthonormal.norm_eq_one i
      change ‖u‖ = 1 at hn; rw [h0, norm_zero] at hn; norm_num at hn
    have hcoeff : hPh.eigenvalues i ^ 2 = hPh.eigenvalues i := smul_left_injective ℝ hne hu2.symm
    rcases mul_eq_zero.mp (show hPh.eigenvalues i * (hPh.eigenvalues i - 1) = 0 by linarith) with
      hz | ho
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp ho)
  rw [hPpsd.rank_eq_card_pos_eigenvalues, hPh.trace_eq_sum_eigenvalues,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : hPpsd.isHermitian.eigenvalues i = hPh.eigenvalues i := rfl
  rcases heig i with h0 | h1
  · simp [heq, h0]
  · simp [heq, h1]

private lemma rpc_projection_step_ineq {A P : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hPs : P.IsSymm) (hPid : P * P = P) (htr : 0 < A.trace) {s : ι} (hs : P *ᵥ Pi.single s 1 ≠ 0) :
    ∃ P' : Matrix ι ι ℝ,
      P'.IsSymm ∧ P' * P' = P' ∧ P'.rank = P.rank - 1 ∧
      (A s s / A.trace) * ((1 - P') * A.rpcSchurStep s * (1 - P')).trace ≤
        (A s s / A.trace) * ((1 - P) * A.rpcSchurStep s * (1 - P)).trace +
          ((1 - P) * A * (1 - P)) s s := by
  let e : ι → ℝ := Pi.single s 1; let w : ι → ℝ := P *ᵥ e; let α : ℝ := Real.sqrt (w ⬝ᵥ w)
  have hww_pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    fun h0 ↦ hs (dotProduct_self_eq_zero.mp h0.symm)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hww_pos
  let u : ι → ℝ := α⁻¹ • w
  have hu_norm : u ⬝ᵥ u = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      ← sq, Real.sq_sqrt hww_pos.le, inv_mul_cancel₀ hww_pos.ne']
  have hPu : P *ᵥ u = u := by rw [mulVec_smul]; congr 1; rw [mulVec_mulVec, hPid]
  let P' : Matrix ι ι ℝ := P - vecMulVec u u
  have hP's : P'.IsSymm := by rw [Matrix.IsSymm, transpose_sub, hPs.eq, transpose_vecMulVec]
  have hP_uu : P * vecMulVec u u = vecMulVec u u := by
    ext i j; have hmul : (P * vecMulVec u u) i j = (P *ᵥ u) i * u j := by
      simp [Matrix.mul_apply, mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul, mul_assoc]
    rw [hmul, hPu, vecMulVec_apply]
  have huu_P : vecMulVec u u * P = vecMulVec u u := by
    have h1 := congrArg Matrix.transpose hP_uu
    rwa [transpose_mul, transpose_vecMulVec, hPs.eq] at h1
  have huu_sq : vecMulVec u u * vecMulVec u u = vecMulVec u u := by
    ext i j; simp only [Matrix.mul_apply, vecMulVec_apply]
    calc ∑ k, u i * u k * (u k * u j) = u i * (u ⬝ᵥ u) * u j := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = u i * u j := by rw [hu_norm, mul_one]
  have hP'id : P' * P' = P' := by
    dsimp only [P']; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPid, hP_uu, huu_P, huu_sq]
    abel
  have hP'rank : P'.rank = P.rank - 1 := by
    have htrP := rank_eq_trace_of_isSymm_idem hPs hPid
    have htrP' := rank_eq_trace_of_isSymm_idem hP's hP'id
    have htr_sub : P'.trace = P.trace - 1 := by rw [trace_sub, trace_vecMulVec, hu_norm]
    have hpos_rank : 1 ≤ P.rank := by
      by_contra hlt; have hr0 : P.rank = 0 := by omega
      rw [hr0, Nat.cast_zero] at htrP; have hnn : (0 : ℝ) ≤ P'.rank := Nat.cast_nonneg _; linarith
    exact_mod_cast (by rw [Nat.cast_sub hpos_rank, Nat.cast_one]; linarith :
      (P'.rank : ℝ) = ((P.rank - 1 : ℕ) : ℝ))
  have htr_proj (Q M : Matrix ι ι ℝ) (hQ : Q * Q = Q) :
      ((1 - Q) * M * (1 - Q)).trace = ((1 - Q) * M).trace := by
    have hidem : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ]; abel
    rw [trace_mul_comm, ← Matrix.mul_assoc, hidem]
  have htrace_expand (M : Matrix ι ι ℝ) :
      ((1 - P') * M * (1 - P')).trace = ((1 - P) * M * (1 - P)).trace + u ⬝ᵥ (M *ᵥ u) := by
    rw [htr_proj P' M hP'id, htr_proj P M hPid,
      show 1 - P' = (1 - P) + vecMulVec u u by dsimp only [P']; abel,
      Matrix.add_mul, trace_add, trace_mul_comm (vecMulVec u u) M]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct,
      mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let R := A.rpcSchurStep s; let y : ι → ℝ := (1 - P) *ᵥ e
  have he_decomp : e = α • u + y := by
    have hwu : w = α • u := by rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
    simp only [y, Matrix.sub_mulVec, one_mulVec, ← hwu]; abel
  have hP_symm : (1 - P).IsSymm := isSymm_one.sub hPs
  have hy_diag : ((1 - P) * A * (1 - P)) s s = y ⬝ᵥ (A *ᵥ y) := by
    have hcol : ((1 - P) * A * (1 - P)) s s = e ⬝ᵥ (((1 - P) * A * (1 - P)) *ᵥ e) := by
      rw [single_one_dotProduct, Matrix.mulVec_single_one]; rfl
    rw [hcol, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
    nth_rewrite 1 [← hP_symm.eq]; rw [vecMul_transpose]
  have hAe : A *ᵥ e = A.col s := Matrix.mulVec_single_one A s
  have hAss : A s s = e ⬝ᵥ (A *ᵥ e) := by rw [single_one_dotProduct, hAe]; rfl
  have huy : y ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec]; nth_rewrite 1 [← hA.isHermitian.isSymm.eq]
    rw [vecMul_transpose, dotProduct_comm]
  have huRu : A s s * (u ⬝ᵥ (R *ᵥ u)) =
      (u ⬝ᵥ (A *ᵥ u)) * (y ⬝ᵥ (A *ᵥ y)) - (u ⬝ᵥ (A *ᵥ y)) ^ 2 := by
    have hRu : u ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ (A *ᵥ u) - (A s s)⁻¹ * (u ⬝ᵥ (A *ᵥ e)) ^ 2 := by
      have hrow_col : A.row s = A.col s := by ext j; exact (hA.isHermitian.isSymm.apply s j).symm
      dsimp only [R]
      rw [rpcSchurStep_def,
        Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        vecMulVec_mulVec', dotProduct_smul, smul_eq_mul, hrow_col, ← hAe,
        dotProduct_comm (A *ᵥ e) u, sq]
    rw [hRu]
    rcases eq_or_lt_of_le (hA.diag_nonneg (i := s)) with h0 | hAss_pos
    · have he0 : A *ᵥ e = 0 :=
        hA.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial, ← hAss]; exact h0.symm)
      have hAy : A *ᵥ y = -(α • (A *ᵥ u)) := by
        have hsum : A *ᵥ (α • u + y) = 0 := by rwa [← he_decomp]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul] at hsum; exact eq_neg_of_add_eq_zero_right hsum
      have hyAy_eq : y ⬝ᵥ (A *ᵥ y) = α ^ 2 * (u ⬝ᵥ (A *ᵥ u)) := by
        rw [hAy, dotProduct_neg, dotProduct_smul, smul_eq_mul, huy, hAy, dotProduct_neg,
          dotProduct_smul, smul_eq_mul]; ring
      have huAy_eq : u ⬝ᵥ (A *ᵥ y) = -(α * (u ⬝ᵥ (A *ᵥ u))) := by
        rw [hAy, dotProduct_neg, dotProduct_smul, smul_eq_mul]
      rw [← h0, zero_mul, hyAy_eq, huAy_eq]; ring
    · have hAss_exp :
          A s s = α ^ 2 * (u ⬝ᵥ (A *ᵥ u)) + 2 * α * (u ⬝ᵥ (A *ᵥ y)) + y ⬝ᵥ (A *ᵥ y) := by
        rw [hAss, he_decomp]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
          add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, huy]; ring
      have huAe_exp : u ⬝ᵥ (A *ᵥ e) = α * (u ⬝ᵥ (A *ᵥ u)) + u ⬝ᵥ (A *ᵥ y) := by
        rw [he_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
      have hlhs : A s s * (u ⬝ᵥ (A *ᵥ u) - (A s s)⁻¹ * (u ⬝ᵥ (A *ᵥ e)) ^ 2) =
          A s s * (u ⬝ᵥ (A *ᵥ u)) - (u ⬝ᵥ (A *ᵥ e)) ^ 2 := by field_simp [hAss_pos.ne']
      rw [hlhs, hAss_exp, huAe_exp]; ring
  have huAu_le_tr : u ⬝ᵥ (A *ᵥ u) ≤ A.trace := by
    have hq : 0 ≤ u ⬝ᵥ ((A.trace • (1 : Matrix ι ι ℝ) - A) *ᵥ u) := by
      simpa [star_trivial] using hA.trace_smul_one_sub_posSemidef.dotProduct_mulVec_nonneg u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hu_norm, mul_one] at hq; linarith
  have hyAy_nn : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg y
  have hbound : (A s s / A.trace) * (u ⬝ᵥ (R *ᵥ u)) ≤ ((1 - P) * A * (1 - P)) s s := by
    rw [hy_diag, div_mul_eq_mul_div, huRu, div_le_iff₀ htr]
    nlinarith [sq_nonneg (u ⬝ᵥ (A *ᵥ y)), mul_le_mul_of_nonneg_right huAu_le_tr hyAy_nn]
  refine ⟨P', hP's, hP'id, hP'rank, ?_⟩
  rw [htrace_expand R, mul_add]; exact add_le_add le_rfl hbound

/-- **Projection step bound** (Chen–Epperly–Tropp–Webber): for positive semidefinite `A` and
symmetric idempotent `P` with `P.rank ≤ k`,
`∫ R, R.trace ∂(A.rpcResidualPMF k).toMeasure ≤ 2 ^ P.rank * ((1 - P) * A * (1 - P)).trace`. -/
theorem PosSemidef.integral_trace_rpcResidualPMF_le_two_pow_mul {A P : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hPs : P.IsSymm) (hPid : P * P = P) {k : ℕ} (hPrk : P.rank ≤ k) :
    ∫ R, R.trace ∂(A.rpcResidualPMF k).toMeasure ≤
      (2 : ℝ) ^ P.rank * ((1 - P) * A * (1 - P)).trace := by
  induction k generalizing A P with
  | zero =>
    have hP0 : P = 0 := (rank_eq_zero_iff_eq_zero P).mp (Nat.eq_zero_of_le_zero hPrk)
    subst hP0; simp [PMF.integral_toMeasure_eq_sum_of_support_finite]
  | succ k ih =>
    by_cases hP0 : P.rank = 0
    · have hPzero : P = 0 := (rank_eq_zero_iff_eq_zero P).mp hP0; subst hPzero
      rw [hP0, pow_zero, one_mul, sub_zero, Matrix.one_mul, Matrix.mul_one,
        ← integral_trace_sub_rpcFactorPMF_eq_residual]
      exact (hA.integral_trace_sub_rpcFactorPMF_le_trace_iterate (k + 1)).trans
        (by rw [← sub_nonneg, ← trace_sub]
            exact (Matrix.le_iff.mp (iterate_rpcExpectedResidualOp_le hA (k + 1))).trace_nonneg)
    · have hPpos : 1 ≤ P.rank := Nat.one_le_iff_ne_zero.mpr hP0
      have h1P_symm : (1 - P).IsSymm := isSymm_one.sub hPs
      set Q := (1 - P) * A * (1 - P)
      have hQ_psd : Q.PosSemidef := by
        dsimp only [Q]; nth_rewrite 1 [← h1P_symm.eq, ← conjTranspose_eq_transpose_of_trivial]
        exact hA.conjTranspose_mul_mul_same (1 - P)
      rcases le_or_gt A.trace 0 with htr | htr
      · have hA0 : A = 0 := hA.trace_eq_zero_iff.mp (le_antisymm htr hA.trace_nonneg)
        subst hA0; simp [Q, rpcResidualPMF_zero_eq_pure, PMF.toMeasure_pure, integral_dirac]
      · rw [Nat.add_comm k 1, rpcResidualPMF_add A 1 k,
          integral_bind_of_support_finite (A.rpcResidualPMF_support_finite 1)
            (fun R _ ↦ R.rpcResidualPMF_support_finite k),
          rpcResidualPMF_def, rpcNStepsPMF_succ, rpcNStepsPMF_zero, PMF.pure_bind,
          PMF.map_comp, integral_map_of_support_finite A.rpcStepPMF_support_finite]
        dsimp only [Function.comp_def]
        have hinner :
            ∫ x, (∫ R, R.trace ∂(x.2.rpcResidualPMF k).toMeasure) ∂A.rpcStepPMF.toMeasure =
              ∑ s : ι, (A.rpcPivotPMF (some s)).toReal *
                ∫ R, R.trace ∂((A - vecMulVec (A.rpcPivotCol (some s))
                  (A.rpcPivotCol (some s))).rpcResidualPMF k).toMeasure := by
          rw [rpcStepPMF_def, integral_map_fintype A.rpcPivotPMF, Fintype.sum_option,
            rpcPivotPMF_apply_none_of_trace_pos htr, ENNReal.toReal_zero, zero_smul, zero_add]; rfl
        rw [hinner]
        have hterm (s : ι) :
            (A.rpcPivotPMF (some s)).toReal *
                (∫ R, R.trace ∂((A - vecMulVec (A.rpcPivotCol (some s))
                  (A.rpcPivotCol (some s))).rpcResidualPMF k).toMeasure) ≤
              (2 : ℝ) ^ (P.rank - 1) *
                ((if P *ᵥ Pi.single s 1 = 0 then (0 : ℝ) else
                  (A s s / A.trace) * ((1 - P) * A.rpcSchurStep s * (1 - P)).trace) + Q s s) := by
          rw [hA.rpcPivotPMF_apply_some htr s,
            ENNReal.toReal_ofReal (div_nonneg hA.diag_nonneg htr.le),
            hA.isHermitian.isSymm.vecMulVec_rpcPivotCol_some hA.diag_nonneg, ← rpcSchurStep_def]
          set R_s := A.rpcSchurStep s; have hRs_psd : R_s.PosSemidef := hA.posSemidef_rpcSchurStep s
          by_cases hPs0 : P *ᵥ Pi.single s 1 = 0
          · simp only [hPs0, ↓reduceIte, zero_add]
            have hRs_le : ∫ R, R.trace ∂(R_s.rpcResidualPMF k).toMeasure ≤ A.trace := by
              rw [integral_trace_id_eq (R_s.rpcResidualPMF_support_finite k)]
              have hA_int : A = ∫ _ : Matrix ι ι ℝ, A ∂(R_s.rpcResidualPMF k).toMeasure := by simp
              have hle := integral_sub_posSemidef_of_ae (R_s.rpcResidualPMF_support_finite k)
                fun R hR ↦ (hRs_psd.mem_support_rpcResidualPMF hR).2.trans (hA.rpcSchurStep_le s)
              rw [← hA_int] at hle; rw [← sub_nonneg, ← trace_sub]
              exact (Matrix.le_iff.mp hle).trace_nonneg
            have hdiag_eq : Q s s = A s s := by
              have h1Pe : (1 - P) *ᵥ Pi.single s (1 : ℝ) = Pi.single s 1 := by
                rw [Matrix.sub_mulVec, one_mulVec, hPs0, sub_zero]
              have hcol : Q s s = Pi.single s (1 : ℝ) ⬝ᵥ (Q *ᵥ Pi.single s 1) := by
                rw [single_one_dotProduct, Matrix.mulVec_single_one]; rfl
              rw [hcol]; dsimp only [Q]
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1Pe, dotProduct_mulVec]
              nth_rewrite 1 [← h1P_symm.eq]
              rw [vecMul_transpose, h1Pe, single_one_dotProduct, Matrix.mulVec_single_one]; rfl
            calc (A s s / A.trace) * ∫ R, R.trace ∂(R_s.rpcResidualPMF k).toMeasure
                ≤ (A s s / A.trace) * A.trace :=
                  mul_le_mul_of_nonneg_left hRs_le (div_nonneg hA.diag_nonneg htr.le)
              _ = Q s s := by rw [div_mul_cancel₀ _ htr.ne', hdiag_eq]
              _ ≤ (2 : ℝ) ^ (P.rank - 1) * Q s s :=
                  le_mul_of_one_le_left hQ_psd.diag_nonneg (one_le_pow₀ (by norm_num))
          · simp only [hPs0, ↓reduceIte]
            obtain ⟨P', hP's, hP'id, hP'rk, hP'ineq⟩ :=
              rpc_projection_step_ineq hA hPs hPid htr hPs0
            have hih := ih hRs_psd hP's hP'id (by rw [hP'rk]; omega)
            rw [hP'rk] at hih
            calc (A s s / A.trace) * ∫ R, R.trace ∂(R_s.rpcResidualPMF k).toMeasure
                ≤ (2 : ℝ) ^ (P.rank - 1) *
                    ((A s s / A.trace) * ((1 - P') * R_s * (1 - P')).trace) := by
                  nlinarith [mul_le_mul_of_nonneg_left hih
                    (div_nonneg (hA.diag_nonneg (i := s)) htr.le)]
              _ ≤ (2 : ℝ) ^ (P.rank - 1) *
                    ((A s s / A.trace) * ((1 - P) * R_s * (1 - P)).trace + Q s s) :=
                  mul_le_mul_of_nonneg_left hP'ineq (by positivity)
        have hsum_step := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ hterm s
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_step
        have hfirst_sum :
            (∑ s : ι, if P *ᵥ Pi.single s 1 = 0 then (0 : ℝ) else
              (A s s / A.trace) * ((1 - P) * A.rpcSchurStep s * (1 - P)).trace) ≤ Q.trace := by
          have hite_le (s : ι) :
              (if P *ᵥ Pi.single s 1 = 0 then (0 : ℝ) else
                (A s s / A.trace) * ((1 - P) * A.rpcSchurStep s * (1 - P)).trace) ≤
                (A s s / A.trace) * Q.trace := by
            have hRs_le_A : (1 - P) * A.rpcSchurStep s * (1 - P) ≤ Q := by
              rw [Matrix.le_iff, show Q - (1 - P) * A.rpcSchurStep s * (1 - P) =
                  (1 - P) * (A - A.rpcSchurStep s) * (1 - P) by
                dsimp only [Q]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
              nth_rewrite 1 [← h1P_symm.eq, ← conjTranspose_eq_transpose_of_trivial]
              exact (Matrix.le_iff.mp (hA.rpcSchurStep_le s)).conjTranspose_mul_mul_same (1 - P)
            have htr_le : ((1 - P) * A.rpcSchurStep s * (1 - P)).trace ≤ Q.trace := by
              rw [← sub_nonneg, ← trace_sub]; exact (Matrix.le_iff.mp hRs_le_A).trace_nonneg
            split_ifs
            · exact mul_nonneg (div_nonneg hA.diag_nonneg htr.le) hQ_psd.trace_nonneg
            · exact mul_le_mul_of_nonneg_left htr_le (div_nonneg hA.diag_nonneg htr.le)
          calc (∑ s : ι, if P *ᵥ Pi.single s 1 = 0 then (0 : ℝ) else
                  (A s s / A.trace) * ((1 - P) * A.rpcSchurStep s * (1 - P)).trace)
              ≤ (∑ s : ι, A s s / A.trace) * Q.trace := by
                rw [Finset.sum_mul]; exact Finset.sum_le_sum fun s _ ↦ hite_le s
            _ = Q.trace := by
                rw [← Finset.sum_div, show ∑ s : ι, A s s = A.trace from rfl, div_self htr.ne',
                  one_mul]
        have hpow_eq : (2 : ℝ) ^ (P.rank - 1) + (2 : ℝ) ^ (P.rank - 1) = (2 : ℝ) ^ P.rank := by
          conv_rhs => rw [show P.rank = (P.rank - 1) + 1 from (Nat.sub_add_cancel hPpos).symm,
            pow_succ]
          ring
        refine hsum_step.trans ?_
        rw [show ∑ s : ι, Q s s = Q.trace from rfl]
        calc (2 : ℝ) ^ (P.rank - 1) *
              ((∑ s : ι, if P *ᵥ Pi.single s 1 = 0 then (0 : ℝ) else
                (A s s / A.trace) * ((1 - P) * A.rpcSchurStep s * (1 - P)).trace) + Q.trace)
            ≤ (2 : ℝ) ^ (P.rank - 1) * (Q.trace + Q.trace) :=
              mul_le_mul_of_nonneg_left (add_le_add_left hfirst_sum _) (by positivity)
          _ = (2 : ℝ) ^ P.rank * Q.trace := by rw [← hpow_eq]; ring

/-- Corollary of `Matrix.PosSemidef.integral_trace_rpcResidualPMF_le_two_pow_mul` for
`A.truncatedSVD r`:
`∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF r).toMeasure ≤ 2 ^ r * (A - A.truncatedSVD r).trace`. -/
theorem PosSemidef.integral_trace_sub_rpcFactorPMF_rank_step_le {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (r : ℕ) :
    ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF r).toMeasure ≤
      (2 : ℝ) ^ r * (A - A.truncatedSVD r).trace := by
  let v := A.toEuclideanLin.rightSingularBasis; let V := v.spanIndices {i | (i : ℕ) < r}
  let P : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm (V.starProjection : _ →ₗ[ℝ] _)
  have hP_lin : P.toEuclideanLin = (V.starProjection : _ →ₗ[ℝ] _) :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hPs : P.IsSymm := by
    rw [← isHermitian_iff_isSymm, ← isSymmetric_toEuclideanLin_iff, hP_lin]
    exact V.starProjection_isSymmetric
  have hPid : P * P = P := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    rw [toEuclideanLin_mul, hP_lin, ContinuousLinearMap.coe_coe]
    exact Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)
  have hPrk : P.rank ≤ r := by
    rw [rank_eq_finrank_range_toEuclideanLin, hP_lin]
    have hrange : LinearMap.range (V.starProjection :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≤ V := by
      rintro _ ⟨x, rfl⟩; exact V.starProjection_apply_mem x
    calc Module.finrank ℝ (LinearMap.range (V.starProjection :
            EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
        ≤ Module.finrank ℝ V := Submodule.finrank_mono hrange
      _ = {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) | (i : ℕ) < r}.ncard :=
          v.finrank_spanIndices_set _
      _ ≤ r := by
          rw [← Finset.coe_filter_univ, Set.ncard_coe_finset, Fin.card_filter_val_lt]
          exact min_le_right _ _
  have hdiff : (1 - P) * A * (1 - P) = A - A.truncatedSVD r := by
    refine Matrix.toEuclideanLin.injective (v.toBasis.ext fun i ↦ ?_)
    have h1_lin : (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id := toLpLin_one 2
    rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_mul, toEuclideanLin_mul, map_sub, map_sub,
      LinearMap.sub_apply, LinearMap.sub_apply, h1_lin, LinearMap.id_apply, hP_lin,
      ContinuousLinearMap.coe_coe, map_sub, LinearMap.sub_apply,
      PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis,
      toEuclideanLin_rightSingularBasis_of_posSemidef hA i]
    by_cases hi : (i : ℕ) < r
    · have him : i ∈ {j : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) | (j : ℕ) < r} := hi
      have hPv : V.starProjection (v i) = v i :=
        Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem him)
      rw [LinearMap.id_apply, hPv, sub_self, map_zero, sub_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h), sub_self]
    · have him : i ∈ ({j : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) | (j : ℕ) < r} : Set _)ᶜ :=
        hi
      have horth : v i ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem him
      have hPv : V.starProjection (v i) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff V).mpr horth
      have hAv : A.toEuclideanLin (v i) ∈ Vᗮ := by
        rw [toEuclideanLin_rightSingularBasis_of_posSemidef hA i]
        exact Vᗮ.smul_mem _ horth
      have hPAv : V.starProjection (A.toEuclideanLin (v i)) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff V).mpr hAv
      simp only [LinearMap.id_apply, hPv, sub_zero, map_zero, hPAv, hi, ↓reduceIte]
      exact toEuclideanLin_rightSingularBasis_of_posSemidef hA i
  rw [integral_trace_sub_rpcFactorPMF_eq_residual, ← hdiff]
  have hbound := hA.integral_trace_rpcResidualPMF_le_two_pow_mul hPs hPid hPrk
  have hpow : (2 : ℝ) ^ P.rank ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hPrk
  have htr_nn : 0 ≤ ((1 - P) * A * (1 - P)).trace := by
    rw [hdiff]; exact (hA.posSemidef_sub_truncatedSVD r).trace_nonneg
  exact hbound.trans (mul_le_mul_of_nonneg_right hpow htr_nn)

private noncomputable def rpcScalarStep (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i - (∑ j, x j)⁻¹ * (x i) ^ 2

private lemma rpcScalarStep_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    0 ≤ rpcScalarStep n x i := by
  dsimp only [rpcScalarStep]
  have hS_nn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
  rcases eq_or_lt_of_le hS_nn with h0 | hpos
  · have hxi : x i = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)).trans h0.symm.le) (hx i)
    simp [hxi]
  · have hle : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)
    rw [sub_nonneg, ← div_eq_inv_mul, div_le_iff₀ hpos]; nlinarith [hx i]

private lemma rpcScalarStep_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    rpcScalarStep n x i ≤ x i :=
  sub_le_self _ (mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ hx j)) (sq_nonneg _))

private lemma iterate_rpcScalarStep_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∀ t i, 0 ≤ (rpcScalarStep n)^[t] x i
  | 0, i => hx i
  | t + 1, i => by
    rw [Function.iterate_succ_apply']
    exact rpcScalarStep_nonneg (iterate_rpcScalarStep_nonneg hx t) i

private lemma iterate_rpcScalarStep_anti {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {s t : ℕ} (hst : s ≤ t) (i : Fin n) :
    (rpcScalarStep n)^[t] x i ≤ (rpcScalarStep n)^[s] x i := by
  induction hst with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact (rpcScalarStep_le (iterate_rpcScalarStep_nonneg hx _) i).trans ih

private noncomputable def rpcPotential (r z : ℝ) : ℝ := r * (Real.log z - z⁻¹)

private lemma rpcPotential_step_drop {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hba : r * (1 + b) / b ^ 2 * (b - a) ≥ 1) : 1 ≤ rpcPotential r b - rpcPotential r a := by
  have hlog : (b - a) / b ≤ Real.log b - Real.log a := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h2 : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
    linarith
  have hinv : (b - a) / b ^ 2 ≤ a⁻¹ - b⁻¹ := by
    have hdiff : a⁻¹ - b⁻¹ - (b - a) / b ^ 2 = (b - a) ^ 2 / (a * b ^ 2) := by
      field_simp [ha.ne', hb.ne']
    linarith [show 0 ≤ (b - a) ^ 2 / (a * b ^ 2) by positivity]
  have hleft : r * (1 + b) / b ^ 2 * (b - a) = r * ((b - a) / b + (b - a) / b ^ 2) := by
    field_simp [hb.ne']; ring
  have hpot : rpcPotential r b - rpcPotential r a =
      r * ((Real.log b - Real.log a) + (a⁻¹ - b⁻¹)) := by dsimp [rpcPotential]; ring
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hlog hinv) hr.le; linarith

private lemma scalar_rpc_trace_bound {n r m : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {τ ε B : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hB : 0 < B)
    (htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)), x i) ≤ τ)
    (hinit : (∑ i, x i - τ) / τ < B)
    (hm : (r : ℝ) / ε + (r : ℝ) * Real.log (B / ε) ≤ (m : ℝ)) :
    ∑ i, (rpcScalarStep n)^[m] x i ≤ (1 + ε) * τ := by
  let S : ℕ → ℝ := fun t ↦ ∑ i, (rpcScalarStep n)^[t] x i
  change S m ≤ (1 + ε) * τ; by_contra hbad; rw [not_le] at hbad
  have hr_pos : 0 < r := by
    by_contra hr0; have hr_eq : r = 0 := by omega
    subst hr_eq
    have hSm_le : S m ≤ S 0 :=
      Finset.sum_le_sum fun i _ ↦ iterate_rpcScalarStep_anti hx (Nat.zero_le m) i
    have hS0_le : S 0 ≤ τ := by
      simpa [S, show Finset.univ.filter (fun i : Fin n ↦ 0 ≤ (i : ℕ)) = Finset.univ by
        ext i; simp] using htail
    nlinarith
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  let z : ℕ → ℝ := fun t ↦ (S t - τ) / τ
  have hz_anti {s t : ℕ} (hst : s ≤ t) : z t ≤ z s :=
    div_le_div_of_nonneg_right (sub_le_sub_right
      (Finset.sum_le_sum fun i _ ↦ iterate_rpcScalarStep_anti hx hst i) τ) hτ.le
  have hzm_gt : ε < z m := by dsimp only [z]; rw [lt_div_iff₀ hτ]; linarith
  have hstep_drop (t : ℕ) (ht : t < m) : 1 ≤ rpcPotential r (z t) - rpcPotential r (z (t + 1)) := by
    have hzt1_pos : 0 < z (t + 1) := hε.trans (hzm_gt.trans_le (hz_anti ht))
    have hzt_pos : 0 < z t := hzt1_pos.trans_le (hz_anti (Nat.le_succ t))
    have hSt_gt : τ < S t := by
      have : 0 < (S t - τ) / τ := hzt_pos; rw [lt_div_iff₀ hτ] at this; linarith
    let y := (rpcScalarStep n)^[t] x
    let head := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)
    let tail := Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ))
    have hsplit : S t = (∑ i ∈ head, y i) + ∑ i ∈ tail, y i := by
      dsimp only [S, y, head, tail]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < r)]
      congr 2; ext i; simp [not_lt]
    have htail_le : ∑ i ∈ tail, y i ≤ τ :=
      (Finset.sum_le_sum fun i _ ↦ iterate_rpcScalarStep_anti hx (Nat.zero_le t) i).trans htail
    have hhead_card : head.card ≤ r := by
      have hinj : head.card ≤ (Finset.range r).card :=
        Finset.card_le_card_of_injOn (fun i ↦ (i : ℕ))
          (fun i hi ↦ Finset.mem_range.mpr (by simpa [head] using hi)) (fun _ _ _ _ h ↦ Fin.ext h)
      simpa using hinj
    have hcs : (S t - τ) ^ 2 ≤ (r : ℝ) * ∑ i : Fin n, y i ^ 2 := by
      have h1 : (S t - τ) ^ 2 ≤ (∑ i ∈ head, y i) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (∑ i ∈ head, y i) ^ 2 ≤ (head.card : ℝ) * ∑ i ∈ head, y i ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have h3 : (head.card : ℝ) * ∑ i ∈ head, y i ^ 2 ≤ (r : ℝ) * ∑ i ∈ head, y i ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhead_card)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h4 : ∑ i ∈ head, y i ^ 2 ≤ ∑ i : Fin n, y i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 hr_real.le)))
    have hSt_pos : 0 < S t := hτ.trans hSt_gt
    have hS_rec : S (t + 1) = S t - (S t)⁻¹ * ∑ i : Fin n, y i ^ 2 := by
      dsimp only [S]; rw [Function.iterate_succ_apply']
      change ∑ i : Fin n, (y i - (S t)⁻¹ * y i ^ 2) = _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hS_drop : (S t - τ) ^ 2 / ((r : ℝ) * S t) ≤ S t - S (t + 1) := by
      rw [hS_rec, sub_sub_cancel, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hSt_pos]
      nlinarith [hcs]
    have hdiv : z t ^ 2 / ((r : ℝ) * (1 + z t)) ≤ z t - z (t + 1) := by
      rw [show z t - z (t + 1) = (S t - S (t + 1)) / τ by dsimp [z]; ring,
        show 1 + z t = S t / τ by dsimp [z]; field_simp [hτ.ne']; ring,
        show z t ^ 2 / ((r : ℝ) * (S t / τ)) = ((S t - τ) ^ 2 / ((r : ℝ) * S t)) / τ by
          dsimp [z]; field_simp [hτ.ne', hr_real.ne', hSt_pos.ne']]
      exact div_le_div_of_nonneg_right hS_drop hτ.le
    have hz_drop : (r : ℝ) * (1 + z t) / z t ^ 2 * (z t - z (t + 1)) ≥ 1 := by
      calc (1 : ℝ) = (r : ℝ) * (1 + z t) / z t ^ 2 * (z t ^ 2 / ((r : ℝ) * (1 + z t))) := by
            field_simp [hr_real.ne', hzt_pos.ne', (show 0 < (r : ℝ) * (1 + z t) by positivity).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (by positivity)
    exact rpcPotential_step_drop hr_real hzt1_pos hzt_pos hz_drop
  have hm_le : (m : ℝ) ≤ rpcPotential r (z 0) - rpcPotential r (z m) := by
    have hsum := Finset.sum_le_sum fun t ht ↦ hstep_drop t (Finset.mem_range.mp ht)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_range_sub' (fun t ↦ rpcPotential r (z t)) m] at hsum
  have hz0_pos : 0 < z 0 := (hε.trans hzm_gt).trans_le (hz_anti (Nat.zero_le m))
  have hpot_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) : rpcPotential r a < rpcPotential r b :=
    mul_lt_mul_of_pos_left (by linarith [Real.log_lt_log ha hab, inv_strictAnti₀ ha hab]) hr_real
  have hpot_lt : rpcPotential r (z 0) - rpcPotential r (z m) <
      rpcPotential r B - rpcPotential r ε :=
    sub_lt_sub (hpot_strict hz0_pos hinit) (hpot_strict hε hzm_gt)
  have hpot_upper : rpcPotential r B - rpcPotential r ε <
      (r : ℝ) / ε + (r : ℝ) * Real.log (B / ε) := by
    rw [show rpcPotential r B - rpcPotential r ε =
        (r : ℝ) / ε + (r : ℝ) * Real.log (B / ε) - (r : ℝ) / B by
      dsimp [rpcPotential]; rw [Real.log_div hB.ne' hε.ne']; ring]
    exact sub_lt_self _ (div_pos hr_real hB)
  linarith

private lemma trace_iterate_rpcExpectedResidualOp_eq_sum {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (t : ℕ) :
    (rpcExpectedResidualOp^[t] A).trace =
      ∑ i : Fin (Fintype.card ι),
        (rpcScalarStep (Fintype.card ι))^[t] hA.isHermitian.eigenvalues₀ i := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have haction (k : ℕ) : ∀ i : Fin (Fintype.card ι),
      (rpcExpectedResidualOp^[k] A).toEuclideanLin (b i) =
        ((rpcScalarStep (Fintype.card ι))^[k] hA.isHermitian.eigenvalues₀ i) • b i := by
    induction k with
    | zero => exact fun i ↦ hT.apply_eigenvectorBasis finrank_euclideanSpace i
    | succ k ih =>
      intro i; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set M := rpcExpectedResidualOp^[k] A
      have hM_tr : M.trace = ∑ j : Fin (Fintype.card ι),
          (rpcScalarStep (Fintype.card ι))^[k] hA.isHermitian.eigenvalues₀ j := by
        rw [trace_eq_sum_inner_orthonormalBasis M b]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ih j, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one,
          one_pow, mul_one]
      have hMM : (M * M).toEuclideanLin (b i) =
          (((rpcScalarStep (Fintype.card ι))^[k] hA.isHermitian.eigenvalues₀ i) ^ 2) • b i := by
        rw [toEuclideanLin_mul, ih i, map_smul, ih i, smul_smul, sq]
      rw [rpcExpectedResidualOp_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        ih i, hMM, smul_smul, ← sub_smul, hM_tr]; rfl
  rw [trace_eq_sum_inner_orthonormalBasis (rpcExpectedResidualOp^[t] A) b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [haction t i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one,
    one_pow, mul_one]

/-- **Logarithmic-step branch of the Chen–Epperly–Tropp–Webber trace error bound**:
when `0 < (A - A.truncatedSVD r).trace`, `0 < ε`, and `r / ε + r * Real.log (1 / (ε * η)) ≤ k`
with `η = (A - A.truncatedSVD r).trace / A.trace`,
`∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure ≤ (1 + ε) * (A - A.truncatedSVD r).trace`. -/
theorem PosSemidef.integral_trace_sub_rpcFactorPMF_le_of_log_bound {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {r k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (htr_tail : 0 < (A - A.truncatedSVD r).trace)
    (hk : (r : ℝ) / ε + (r : ℝ) *
        Real.log (1 / (ε * ((A - A.truncatedSVD r).trace / A.trace))) ≤ (k : ℝ)) :
    ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure ≤
      (1 + ε) * (A - A.truncatedSVD r).trace := by
  let τ := (A - A.truncatedSVD r).trace
  have htr_svd_nn : 0 ≤ (A.truncatedSVD r).trace := by
    refine (posSemidef_of_diagonal_rightSingularBasis A (A.truncatedSVD r)
      (fun i ↦ if (i : ℕ) < r then A.toEuclideanLin.singularValues i else 0)
      (fun i ↦ by split_ifs <;> [exact A.toEuclideanLin.singularValues_nonneg i; exact le_rfl])
      fun i ↦ ?_).trace_nonneg
    rw [PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis,
      toEuclideanLin_rightSingularBasis_of_posSemidef hA i]
    split_ifs <;> simp
  have hA_tr_pos : 0 < A.trace := htr_tail.trans_le (by rw [trace_sub] at htr_tail ⊢; linarith)
  let η : ℝ := τ / A.trace; have hη_pos : 0 < η := div_pos htr_tail hA_tr_pos
  have hsum_eq : ∑ i : Fin (Fintype.card ι), hA.isHermitian.eigenvalues₀ i = A.trace := by
    simpa using (trace_iterate_rpcExpectedResidualOp_eq_sum hA 0).symm
  have hinit : (∑ i : Fin (Fintype.card ι), hA.isHermitian.eigenvalues₀ i - τ) / τ < 1 / η := by
    rw [hsum_eq, sub_div, div_self htr_tail.ne',
      show A.trace / τ = 1 / η by dsimp only [η]; field_simp [htr_tail.ne', hA_tr_pos.ne']]
    linarith
  have htail_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ r ≤ (i : ℕ)),
          hA.isHermitian.eigenvalues₀ i ≤ τ := by
    dsimp only [τ]; rw [hA.trace_sub_truncatedSVD r, ← Finset.sum_filter]
  rw [show 1 / (ε * ((A - A.truncatedSVD r).trace / A.trace)) = (1 / η) / ε by
    dsimp only [η, τ]; ring] at hk
  have hscalar := scalar_rpc_trace_bound hA.eigenvalues₀_nonneg htr_tail hε (one_div_pos.mpr hη_pos)
    htail_sum hinit hk
  rw [← trace_iterate_rpcExpectedResidualOp_eq_sum hA k] at hscalar
  exact (hA.integral_trace_sub_rpcFactorPMF_le_trace_iterate k).trans hscalar

/-- **Rank-based branch of the Chen–Epperly–Tropp–Webber trace error bound**:
when `0 < ε` and `r / ε + r + r * max (Real.log (2 ^ r / ε)) 0 ≤ k`,
`∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure ≤ (1 + ε) * (A - A.truncatedSVD r).trace`. -/
theorem PosSemidef.integral_trace_sub_rpcFactorPMF_le_of_rank_bound {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {r k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hk : (r : ℝ) / ε + (r : ℝ) + (r : ℝ) * max (Real.log ((2 : ℝ) ^ r / ε)) 0 ≤ (k : ℝ)) :
    ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure ≤
      (1 + ε) * (A - A.truncatedSVD r).trace := by
  let τ := (A - A.truncatedSVD r).trace
  have hr_le_k : r ≤ k := by
    have h1 : 0 ≤ (r : ℝ) / ε := div_nonneg (Nat.cast_nonneg r) hε.le
    have h2 : 0 ≤ (r : ℝ) * max (Real.log ((2 : ℝ) ^ r / ε)) 0 :=
      mul_nonneg (Nat.cast_nonneg r) (le_max_right _ _)
    exact_mod_cast (by linarith : (r : ℝ) ≤ (k : ℝ))
  let m : ℕ := k - r; have hk_split : k = r + m := (Nat.add_sub_of_le hr_le_k).symm
  rcases eq_or_lt_of_le (hA.posSemidef_sub_truncatedSVD r).trace_nonneg with hτ0 | hτ_pos
  · have hA_eq : A = A.truncatedSVD r :=
      sub_eq_zero.mp ((hA.posSemidef_sub_truncatedSVD r).trace_eq_zero_iff.mp hτ0.symm)
    have hrk_le : A.rank ≤ k :=
      (congrArg Matrix.rank hA_eq ▸ A.rank_truncatedSVD_le r).trans hr_le_k
    have hzero : ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [hA.ae_mul_transpose_eq_of_rank_le hrk_le] with F hF; simp [hF])
    rw [hzero, ← hτ0, mul_zero]
  · set B : Matrix ι ι ℝ := ∫ R, R ∂(A.rpcResidualPMF r).toMeasure
    have hR_psd (R : Matrix ι ι ℝ) (hR : R ∈ (A.rpcResidualPMF r).support) : R.PosSemidef :=
      (hA.mem_support_rpcResidualPMF hR).1
    have hB_psd : B.PosSemidef := by
      rw [show B = ∑ R ∈ (A.rpcResidualPMF_support_finite r).toFinset,
          (A.rpcResidualPMF r R).toReal • R from
        PMF.integral_toMeasure_eq_sum_of_support_finite (A.rpcResidualPMF_support_finite r) id]
      exact posSemidef_sum _ fun R hR ↦
        (hR_psd R ((A.rpcResidualPMF_support_finite r).mem_toFinset.mp hR)).smul
          ENNReal.toReal_nonneg
    have hB_le_A : B ≤ A := by
      have hA_int : A = ∫ _ : Matrix ι ι ℝ, A ∂(A.rpcResidualPMF r).toMeasure := by simp
      rw [hA_int]; exact integral_sub_posSemidef_of_ae (A.rpcResidualPMF_support_finite r)
        fun R hR ↦ (hA.mem_support_rpcResidualPMF hR).2
    have hB_tr_le : B.trace ≤ (2 : ℝ) ^ r * τ := by
      rw [← integral_trace_id_eq (A.rpcResidualPMF_support_finite r),
        ← integral_trace_sub_rpcFactorPMF_eq_residual]
      exact hA.integral_trace_sub_rpcFactorPMF_rank_step_le r
    have hsplit_int : ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure ≤
        (rpcExpectedResidualOp^[m] B).trace := by
      rw [integral_trace_sub_rpcFactorPMF_eq_residual,
        integral_trace_id_eq (A.rpcResidualPMF_support_finite k), ← sub_nonneg, ← trace_sub]
      have hloew : ∫ R, R ∂(A.rpcResidualPMF k).toMeasure ≤ rpcExpectedResidualOp^[m] B := by
        rw [hk_split, rpcResidualPMF_add A r m,
          integral_bind_of_support_finite (A.rpcResidualPMF_support_finite r)
            (fun R _ ↦ R.rpcResidualPMF_support_finite m)]
        refine (integral_sub_posSemidef_of_ae (A.rpcResidualPMF_support_finite r)
          fun R hR ↦ ?_).trans
          (integral_iterate_rpcExpectedResidualOp_le
            (A.rpcResidualPMF_support_finite r) id hR_psd m)
        rw [rpcResidualPMF_def, integral_map_of_support_finite (R.rpcNStepsPMF_support_finite m)]
        exact (hR_psd R hR).integral_rpcNStepsPMF_le_iterate m
      exact (Matrix.le_iff.mp hloew).trace_nonneg
    rcases le_or_gt ((2 : ℝ) ^ r) (1 + ε) with h2_le | h2_gt
    · have hmono_B : (rpcExpectedResidualOp^[m] B).trace ≤ B.trace := by
        rw [← sub_nonneg, ← trace_sub]
        exact (Matrix.le_iff.mp (iterate_rpcExpectedResidualOp_le hB_psd m)).trace_nonneg
      exact hsplit_int.trans (hmono_B.trans (hB_tr_le.trans
        (mul_le_mul_of_nonneg_right h2_le hτ_pos.le)))
    · have hm_bound : (r : ℝ) / ε + (r : ℝ) * Real.log ((2 : ℝ) ^ r / ε) ≤ (m : ℝ) := by
        have hm_cast : (m : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_k
        have hmul := mul_le_mul_of_nonneg_left (le_max_left (Real.log ((2 : ℝ) ^ r / ε)) 0)
          (Nat.cast_nonneg r)
        linarith
      have heig_mono (i : Fin (Fintype.card ι)) :
          hB_psd.isHermitian.eigenvalues₀ i ≤ hA.isHermitian.eigenvalues₀ i :=
        (isSymmetric_toEuclideanLin_iff.mpr hB_psd.isHermitian).eigenvalue_mono
          (isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian) finrank_euclideanSpace
          (fun x ↦ by simpa [real_inner_comm] using inner_toEuclideanLin_le_of_le hB_le_A x) i
      have hB_tail :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ r ≤ (i : ℕ)),
              hB_psd.isHermitian.eigenvalues₀ i ≤ τ := by
        refine (Finset.sum_le_sum fun i _ ↦ heig_mono i).trans_eq ?_
        dsimp only [τ]; rw [hA.trace_sub_truncatedSVD r, ← Finset.sum_filter]
      have hB_sum_eq : ∑ i : Fin (Fintype.card ι), hB_psd.isHermitian.eigenvalues₀ i = B.trace := by
        simpa using (trace_iterate_rpcExpectedResidualOp_eq_sum hB_psd 0).symm
      have hinit : (∑ i : Fin (Fintype.card ι), hB_psd.isHermitian.eigenvalues₀ i - τ) / τ <
          (2 : ℝ) ^ r := by
        rw [hB_sum_eq, sub_div, div_self hτ_pos.ne']; linarith [(div_le_iff₀ hτ_pos).mpr hB_tr_le]
      have hscalar := scalar_rpc_trace_bound hB_psd.eigenvalues₀_nonneg hτ_pos hε
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ r) hB_tail hinit hm_bound
      rw [← trace_iterate_rpcExpectedResidualOp_eq_sum hB_psd m] at hscalar
      exact hsplit_int.trans hscalar

/-- **Chen–Epperly–Tropp–Webber expected trace error bound (`thm:RPC`)**. -/
theorem PosSemidef.integral_trace_sub_rpcFactorPMF_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {r k : ℕ} {ε : ℝ} (hε : 0 < ε) (htr_tail : 0 < (A - A.truncatedSVD r).trace)
    (hk : (r : ℝ) / ε + (r : ℝ) *
        Real.log (1 / (ε * ((A - A.truncatedSVD r).trace / A.trace))) ≤ (k : ℝ) ∨
      (r : ℝ) / ε + (r : ℝ) + (r : ℝ) * max (Real.log ((2 : ℝ) ^ r / ε)) 0 ≤ (k : ℝ)) :
    ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF k).toMeasure ≤
      (1 + ε) * (A - A.truncatedSVD r).trace := by
  rcases hk with hk1 | hk2
  · exact hA.integral_trace_sub_rpcFactorPMF_le_of_log_bound hε htr_tail hk1
  · exact hA.integral_trace_sub_rpcFactorPMF_le_of_rank_bound hε hk2

end TraceErrorBound

/-! ### 6. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Rank-1 non-diagonal exact-recovery witness on `Fin 2`. -/
theorem rpc_rank_one_exact_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![1, 1] ![1, 1]
    A.PosSemidef ∧ A.rank = 1 ∧ A.rpcExpectedResidualOp = 0 ∧
      (∀ F : Matrix (Fin 2) (Fin 1) ℝ, ∀ R : Matrix (Fin 2) (Fin 2) ℝ,
        (F, R) ∈ (A.rpcNStepsPMF 1).support → R = 0 ∧ F * Fᵀ = A) := by
  let v : Fin 2 → ℝ := ![1, 1]; let A : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec v v
  have hA_psd : A.PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h00 : A 0 0 = 0 := by simp [h0]
    simp [A, v] at h00
  have hA_rk : A.rank = 1 := by
    have hfac : A = replicateCol (Fin 1) v * replicateRow (Fin 1) v := by
      ext i j; simp [A, Matrix.mul_apply, vecMulVec_apply]
    have hle : A.rank ≤ 1 :=
      hfac ▸ (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans (by simp))
    have hpos : 0 < A.rank := by
      rw [Nat.pos_iff_ne_zero, ne_eq, rank_eq_zero_iff_eq_zero]; exact hA_ne
    omega
  have hA_op : A.rpcExpectedResidualOp = 0 := by
    have htr : A.trace = 2 := by simp [A, v, Matrix.trace]; norm_num
    have hsq : A * A = (2 : ℝ) • A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, v, Matrix.mul_apply] <;> norm_num
    rw [rpcExpectedResidualOp_def, htr, hsq, smul_smul]; norm_num
  exact ⟨hA_psd, hA_rk, hA_op, fun F R hmem ↦ hA_psd.rpc_eq_self_of_rank_le hA_rk.le hmem⟩

/-- Joint non-vacuity and exactness witness for `thm:RPC` on `Fin 2`. -/
theorem exists_rpc_trace_bound_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    A.PosSemidef ∧ 0 < (A - A.truncatedSVD 1).trace ∧
      A.rpcExpectedResidualOp = (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ((1 : ℝ) / 3 + (1 : ℝ) *
        Real.log (1 / (3 * ((A - A.truncatedSVD 1).trace / A.trace))) ≤ 1) ∧
      ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF 1).toMeasure = 3 / 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hA_psd : A.PosSemidef := by
    have hp (w : Fin 2 → ℝ) : (vecMulVec w w).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star w
    have hdecomp : A = vecMulVec ![1, 1] ![1, 1] + vecMulVec ![1, 0] ![1, 0] +
        vecMulVec ![0, 1] ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    rw [hdecomp]; exact ((hp _).add (hp _)).add (hp _)
  have hA_tr : A.trace = 4 := by simp [A, Matrix.trace]; norm_num
  have hA_op : A.rpcExpectedResidualOp = (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hA_sq : A * A = Matrix.of fun i j ↦ if i = j then 5 else 4 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply] <;> norm_num
    rw [rpcExpectedResidualOp_def, hA_tr, hA_sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c * c = 1 / 2 := by
    dsimp [c]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  let bFun : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 ![c, if k = 0 then c else -c]
  have hb_orth : Orthonormal ℝ bFun := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [bFun]; linarith
    · subst hi; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj), PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [bFun, hj]; ring
    · subst hj; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [bFun, hi]; ring
    · have hij : i = j := by fin_cases i <;> fin_cases j <;> simp_all
      subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [bFun, hi]; linarith
  let e := finCongr (Fintype.card_fin 2).symm
  let w : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (OrthonormalBasis.mk hb_orth (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace, Fintype.card_fin])).ge).reindex e
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun k ↦ if k = 0 then 3 else 1
  have hμ : Antitone μ := fun i j hij ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp [μ, hi, hj]
    · simp [μ, hi, hj]
    · exfalso; have hle := Fin.le_def.mp hij
      have hj0 : (j : ℕ) = 0 := by simp [hj]
      have hi0 : (i : ℕ) = 0 := by omega
      exact hi (Fin.ext hi0)
    · simp [μ, hi, hj]
  have hA_mul (x : Fin 2 → ℝ) : A *ᵥ x = ![2 * x 0 + x 1, x 0 + 2 * x 1] := by
    ext i; fin_cases i <;> (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [A])
  have hw (k : Fin (Fintype.card (Fin 2))) : A.toEuclideanLin (w k) = μ k • w k := by
    have hk_eq : w k = bFun (e.symm k) := by simp [w, OrthonormalBasis.coe_reindex]
    by_cases hk0 : k = 0
    · subst hk0; rw [hk_eq]
      apply WithLp.ofLp_injective 2; simp only [toLpLin_apply, hA_mul, bFun, μ]
      ext idx; fin_cases idx <;> simp [e] <;> ring
    · have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
      have hk1 : e.symm k = 1 := Fin.ext (by
        have hlt : (k : ℕ) < 2 := by simpa [hcard] using k.isLt
        have hne : (k : ℕ) ≠ 0 := fun h ↦ hk0 (Fin.ext (by simp [h]))
        have hval : (e.symm k : ℕ) = (k : ℕ) := rfl
        omega)
      rw [hk_eq, hk1]
      apply WithLp.ofLp_injective 2; simp only [toLpLin_apply, hA_mul, bFun, μ, hk0]
      ext idx; fin_cases idx <;> simp <;> ring
  have heig := (isSymmetric_toEuclideanLin_iff.mpr hA_psd.isHermitian).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace w hμ hw
  have htail_eq : (A - A.truncatedSVD 1).trace = 1 := by
    rw [hA_psd.trace_sub_truncatedSVD 1, show hA_psd.isHermitian.eigenvalues₀ = μ from heig,
      Finset.sum_eq_single ⟨1, by simp⟩]
    · simp [μ]
    · intro b _ hb
      have hb0 : b = 0 := Fin.ext (by
        have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
        have hlt : (b : ℕ) < 2 := by simpa [hcard] using b.isLt
        have hne : (b : ℕ) ≠ 1 := fun h ↦ hb (Fin.ext (by simpa using h))
        have h0val : ((0 : Fin (Fintype.card (Fin 2))) : ℕ) = 0 := rfl
        omega)
      simp [hb0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hk_cond : (1 : ℝ) / 3 + (1 : ℝ) *
      Real.log (1 / (3 * ((A - A.truncatedSVD 1).trace / A.trace))) ≤ 1 := by
    rw [htail_eq, hA_tr, one_mul, show (1 : ℝ) / (3 * (1 / 4 : ℝ)) = 4 / 3 by norm_num]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3); linarith
  have hint_eq : ∫ F, (A - F * Fᵀ).trace ∂(A.rpcFactorPMF 1).toMeasure = 3 / 2 := by
    rw [integral_trace_sub_rpcFactorPMF_eq_residual,
      integral_trace_id_eq (A.rpcResidualPMF_support_finite 1),
      hA_psd.integral_rpcResidualPMF_one_eq, hA_op, trace_smul, smul_eq_mul, trace_one,
      Fintype.card_fin]; norm_num
  exact ⟨hA_psd, by linarith, hA_op, hk_cond, hint_eq⟩

/-- Sharpness and negative witnesses on `Fin 2`. -/
theorem rpc_sharpness_witnesses_fin_two :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    (I2.rpcExpectedResidualOp = (1 / 2 : ℝ) • I2 ∧
      ∫ F, (I2 - F * Fᵀ).trace ∂(I2.rpcFactorPMF 1).toMeasure =
        (I2.rpcExpectedResidualOp).trace) ∧
      (D ≠ 0 ∧ D.trace = 0 ∧ D.rpcPivotPMF = PMF.pure none ∧
        ((0 : Matrix (Fin 2) (Fin 1) ℝ), D) ∈ (D.rpcNStepsPMF 1).support) := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1; let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  have hI2_psd : I2.PosSemidef := PosSemidef.one
  have hI2_op : I2.rpcExpectedResidualOp = (1 / 2 : ℝ) • I2 := by
    rw [rpcExpectedResidualOp_def, show I2.trace = 2 by simp [I2], Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [I2] <;> norm_num
  have hI2_int : ∫ F, (I2 - F * Fᵀ).trace ∂(I2.rpcFactorPMF 1).toMeasure =
      (I2.rpcExpectedResidualOp).trace := by
    rw [integral_trace_sub_rpcFactorPMF_eq_residual,
      integral_trace_id_eq (I2.rpcResidualPMF_support_finite 1),
      hI2_psd.integral_rpcResidualPMF_one_eq]
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have h00 : D 0 0 = 0 := by simp [h0]
    simp [D] at h00
  have hD_tr : D.trace = 0 := by simp [D, trace_diagonal]
  have hD_piv : D.rpcPivotPMF = PMF.pure none := rpcPivotPMF_of_trace_nonpos hD_tr.le
  have hD_mem : ((0 : Matrix (Fin 2) (Fin 1) ℝ), D) ∈ (D.rpcNStepsPMF 1).support := by
    rw [rpcNStepsPMF_succ, rpcNStepsPMF_zero, PMF.pure_bind, PMF.mem_support_map_iff]
    refine ⟨(0, D), ?_, ?_⟩
    · rw [rpcStepPMF_def, hD_piv, PMF.pure_map, PMF.mem_support_pure_iff]; simp
    · apply Prod.ext
      · ext i j; fin_cases j
        change (rpcStepFactorUpdate (0 : Matrix (Fin 2) (Fin 0) ℝ) 0) i (Fin.last 0) = 0
        rw [rpcStepFactorUpdate_apply_last]; rfl
      · rfl
  exact ⟨⟨hI2_op, hI2_int⟩, ⟨hD_ne, hD_tr, hD_piv, hD_mem⟩⟩

end Witnesses

end Matrix
