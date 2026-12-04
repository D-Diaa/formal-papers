module

public import PaperLib.NumericalAnalysis.TensorMethod.TuckerTensorTrain.TtSvdRank

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Oseledets Tensor-Train SVD, Orthogonal Minimal Cores, and Infimal Quasi-Optimality

Infimal `sInf` quasi-optimality, best-approximation attainment, and minimal left- and
right-orthogonal core representations for Oseledets's sequential Tensor-Train Singular Value
Decomposition (TT-SVD) on real finite multiway coordinate tensors
`((k : Fin (d + 1)) → Fin (n k)) → ℝ`.

This module builds directly on the canonical carriers and pointwise TT-SVD / TT-rank API from
`PaperLib.LinearAlgebra.TensorProduct.TtSvd` (`Matrix.HasTTRankAtMost`, `Matrix.ttSvdApprox`,
`Matrix.ttSvdStepTailSq`),
`PaperLib.NumericalAnalysis.TensorMethod.TuckerTensorTrain.TtSvdRank` (`TensorTrainCore`,
`ttExtendRanks`), and `PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank`
(`TensorTrain.AdmitsTTWithRanks`, `TensorTrain.prefixUnfolding`).

## Main results

* `hasTTRankAtMost_iff_exists_ttCore`: direct equivalence between prefix bipartition unfolding rank
  bounds (`Matrix.HasTTRankAtMost`) and bundled `TensorTrainCore` representations.
* `ttSvd_exactUnfoldingRankCores`, `ttSvd_exactUnfoldingRankCores_rightOrthogonal`: existence of
  left-orthogonal and right-orthogonal exact minimal-rank `TensorTrainCore` factorizations whose
  bond dimensions equal the prefix unfolding ranks for every nonzero real tensor.
* `ttSvd_sq_quasiOptimality_sInf`, `ttSvd_quasiOptimality_sInf`,
  `ttSvd_quasiOptimality_sInf_admitsTTWithRanks`, `ttSvd_quasiOptimality_sInf_ttCore`: infimal
  squared and `√d` Frobenius-norm quasi-optimality bounds over prefix-rank, TT-admissibility, and
  bundled-core classes.
* `exists_ttCore_attaining_sInf`, `sInf_frobeniusNorm_eq_zero_iff_hasTTRankAtMost`: attainment of
  the infimal best TT-rank-`≤ r` Frobenius approximation error by a bundled `TensorTrainCore`, and
  closedness characterization of zero infimal error.
* `oseledetsTensorTrain_exactRank_quasiOpt`: combined Oseledets TT-SVD exact-rank, minimal-core,
  and infimal/pointwise `√d`-quasi-optimality theorem.

## References

* I. V. Oseledets, *Tensor-Train Decomposition*, SIAM J. Sci. Comput. 33 (2011), 2295–2317,
  `doi:10.1137/090752286`.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer, 2012,
  `doi:10.1007/978-3-642-28027-6`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, `doi:10.56021/9781421407944`.
-/

public section

namespace PaperLib.NumericalAnalysis.TensorMethod

/-! ### 1. Private infimum helper -/

private lemma le_sqrt_mul_sInf_of_forall {α : Type*} {P : α → Prop} (f : α → ℝ) {x : ℝ}
    (hx : 0 ≤ x) (h0 : ∃ a, P a) (d : ℕ) (hbound : ∀ a, P a → x ≤ Real.sqrt d * f a) :
    x ≤ Real.sqrt d * sInf {e : ℝ | ∃ a, P a ∧ e = f a} := by
  rcases h0 with ⟨a₀, ha₀⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [le_antisymm (by simpa using hbound a₀ ha₀) hx]
  · have hpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hdiv : x / Real.sqrt d ≤ sInf {e : ℝ | ∃ a, P a ∧ e = f a} :=
      le_csInf ⟨f a₀, a₀, ha₀, rfl⟩ <| by
        rintro e ⟨a, ha, rfl⟩
        rw [div_le_iff₀ hpos, mul_comm]
        exact hbound a ha
    calc x = Real.sqrt d * (x / Real.sqrt d) := by field_simp
      _ ≤ Real.sqrt d * sInf {e : ℝ | ∃ a, P a ∧ e = f a} := by gcongr

/-! ### 2. Core-representation equivalence and minimal orthogonal TT cores -/

section OrthogonalMinimalCores

variable {d : ℕ} {n : Fin (d + 1) → ℕ}

/-- Direct characterization of prefix bipartition unfolding rank bounds (`Matrix.HasTTRankAtMost`)
via bundled unit-boundary `TensorTrainCore` representations. -/
theorem hasTTRankAtMost_iff_exists_ttCore (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    Matrix.HasTTRankAtMost A r ↔
      ∃ T : TensorTrainCore (d + 1) n (ttExtendRanks r) ℝ, T.eval = A :=
  (hasTTRankAtMost_iff_admitsTTWithRanks A r).trans (admitsTTWithRanks_iff_exists_ttCore A)

/-- **Left-orthogonal minimal-rank TT cores**: every nonzero real order-`(d + 1)` tensor admits a
left-orthogonal bundled `TensorTrainCore` whose bond dimensions equal the exact prefix unfolding
ranks `(TensorTrain.prefixUnfolding A k.1).rank`. -/
theorem ttSvd_exactUnfoldingRankCores {A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} (hA : A ≠ 0) :
    ∃ T : TensorTrainCore (d + 1) n
        (fun k ↦ (TensorTrain.prefixUnfolding A k.1).rank) ℝ,
      T.IsLeftOrthogonal ∧ T.eval = A := by
  obtain ⟨T₀, hT₀⟩ := exists_minimal_ttCore_of_ne_zero (Nat.succ_pos d) hA
  obtain ⟨r', T, hL, hTeval, hr'le⟩ := exists_leftOrthogonal_ttCore T₀
  have hTA : T.eval = A := hTeval.trans hT₀
  have hr'eq : r' = fun k ↦ (TensorTrain.prefixUnfolding A k.1).rank := by
    funext k
    exact le_antisymm (hr'le k) (hTA ▸ rank_prefixUnfolding_le_of_ttCore T k)
  subst hr'eq
  exact ⟨T, hL, hTA⟩

/-- **Right-orthogonal minimal-rank TT cores**: every nonzero real order-`(d + 1)` tensor admits a
right-orthogonal bundled `TensorTrainCore` whose bond dimensions equal the exact prefix unfolding
ranks `(TensorTrain.prefixUnfolding A k.1).rank`. -/
theorem ttSvd_exactUnfoldingRankCores_rightOrthogonal
    {A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} (hA : A ≠ 0) :
    ∃ T : TensorTrainCore (d + 1) n
        (fun k ↦ (TensorTrain.prefixUnfolding A k.1).rank) ℝ,
      T.IsRightOrthogonal ∧ T.eval = A := by
  obtain ⟨T₀, hT₀⟩ := exists_minimal_ttCore_of_ne_zero (Nat.succ_pos d) hA
  obtain ⟨r', T, hR, hTeval, hr'le⟩ := exists_rightOrthogonal_ttCore T₀
  have hTA : T.eval = A := hTeval.trans hT₀
  have hr'eq : r' = fun k ↦ (TensorTrain.prefixUnfolding A k.1).rank := by
    funext k
    exact le_antisymm (hr'le k) (hTA ▸ rank_prefixUnfolding_le_of_ttCore T k)
  subst hr'eq
  exact ⟨T, hR, hTA⟩

end OrthogonalMinimalCores

/-! ### 3. Infimal quasi-optimality, attainment, and Oseledets TT-SVD synthesis -/

section InfimalQuasiOptimality

variable {d : ℕ} {n : Fin (d + 1) → ℕ}

/-- Infimal squared Frobenius quasi-optimality of TT-SVD for order-`(d + 1)` real tensors. -/
theorem ttSvd_sq_quasiOptimality_sInf (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ^ 2 ≤
      (d : ℝ) * sInf {e : ℝ | ∃ B, Matrix.HasTTRankAtMost B r ∧
        e = Matrix.frobeniusNorm (A - B) ^ 2} := by
  let S : Set ℝ :=
    {e : ℝ | ∃ B, Matrix.HasTTRankAtMost B r ∧ e = Matrix.frobeniusNorm (A - B) ^ 2}
  have hle : ∀ m : Fin d, Matrix.ttSvdStepTailSq A r m ≤ sInf S := fun m ↦
    le_csInf ⟨Matrix.frobeniusNorm (A - 0) ^ 2, 0, Matrix.hasTTRankAtMost_zero r, rfl⟩ <| by
      rintro e ⟨B, hB, rfl⟩
      exact Matrix.ttSvdStepTailSq_le_sq_frobeniusNorm_sub hB m
  rw [Matrix.sq_frobeniusNorm_sub_ttSvdApprox_eq_sum A r]
  exact (Finset.sum_le_sum fun m _ ↦ hle m).trans_eq (by simp [S])

/-- Infimal `√d` Frobenius-norm quasi-optimality of TT-SVD (`√((d + 1) - 1) = √d`) over tensors
satisfying `Matrix.HasTTRankAtMost`. -/
theorem ttSvd_quasiOptimality_sInf (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ≤
      Real.sqrt d * sInf {e : ℝ | ∃ B, Matrix.HasTTRankAtMost B r ∧
        e = Matrix.frobeniusNorm (A - B)} :=
  le_sqrt_mul_sInf_of_forall (fun B ↦ Matrix.frobeniusNorm (A - B))
    (Matrix.frobeniusNorm_nonneg _) ⟨0, Matrix.hasTTRankAtMost_zero r⟩ d
    fun _ hB ↦ Matrix.frobeniusNorm_sub_ttSvdApprox_le_sqrt_mul hB

/-- Infimal `√d` Frobenius-norm quasi-optimality of TT-SVD over tensors admitting a TT
decomposition with boundary-extended rank profile `ttExtendRanks r`. -/
theorem ttSvd_quasiOptimality_sInf_admitsTTWithRanks
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ≤
      Real.sqrt d * sInf {e : ℝ | ∃ B, TensorTrain.AdmitsTTWithRanks (ttExtendRanks r) B ∧
        e = Matrix.frobeniusNorm (A - B)} := by
  have hset : {e : ℝ | ∃ B, TensorTrain.AdmitsTTWithRanks (ttExtendRanks r) B ∧
      e = Matrix.frobeniusNorm (A - B)} =
      {e : ℝ | ∃ B, Matrix.HasTTRankAtMost B r ∧ e = Matrix.frobeniusNorm (A - B)} := by
    ext e; simp only [Set.mem_ofPred_eq, hasTTRankAtMost_iff_admitsTTWithRanks]
  rw [hset]
  exact ttSvd_quasiOptimality_sInf A r

/-- Infimal `√d` Frobenius-norm quasi-optimality of TT-SVD directly over bundled
`TensorTrainCore (d + 1) n (ttExtendRanks r) ℝ` competitors. -/
theorem ttSvd_quasiOptimality_sInf_ttCore (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ≤
      Real.sqrt d * sInf {e : ℝ | ∃ T : TensorTrainCore (d + 1) n (ttExtendRanks r) ℝ,
        e = Matrix.frobeniusNorm (A - T.eval)} := by
  have hset : {e : ℝ | ∃ T : TensorTrainCore (d + 1) n (ttExtendRanks r) ℝ,
      e = Matrix.frobeniusNorm (A - T.eval)} =
      {e : ℝ | ∃ B, Matrix.HasTTRankAtMost B r ∧ e = Matrix.frobeniusNorm (A - B)} := by
    ext e; constructor
    · rintro ⟨T, rfl⟩
      exact ⟨T.eval, (hasTTRankAtMost_iff_exists_ttCore T.eval r).mpr ⟨T, rfl⟩, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨T, rfl⟩ := (hasTTRankAtMost_iff_exists_ttCore B r).mp hB
      exact ⟨T, rfl⟩
  rw [hset]
  exact ttSvd_quasiOptimality_sInf A r

/-- **Attainment of the best TT-rank approximation by bundled cores**: for every real
order-`(d + 1)` tensor `A` and internal bond-rank profile `r`, there exists a bundled
`TensorTrainCore` attaining the infimal Frobenius approximation error over `Matrix.HasTTRankAtMost`
with `Matrix.ttSvdApprox A r` within factor `√d` of that optimum. -/
theorem exists_ttCore_attaining_sInf (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    ∃ T_opt : TensorTrainCore (d + 1) n (ttExtendRanks r) ℝ,
      Matrix.frobeniusNorm (A - T_opt.eval) =
        sInf {e : ℝ | ∃ B, Matrix.HasTTRankAtMost B r ∧
          e = Matrix.frobeniusNorm (A - B)} ∧
      Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ≤
        Real.sqrt d * Matrix.frobeniusNorm (A - T_opt.eval) := by
  obtain ⟨B_opt, hB_opt, hmin⟩ := Matrix.exists_best_hasTTRankAtMost A r
  obtain ⟨T_opt, hT_opt⟩ := (hasTTRankAtMost_iff_exists_ttCore B_opt r).mp hB_opt
  refine ⟨T_opt, ?_, ?_⟩
  · rw [hT_opt]
    refine le_antisymm ?_ ?_
    · exact le_csInf ⟨Matrix.frobeniusNorm (A - B_opt), B_opt, hB_opt, rfl⟩ <| by
        rintro e ⟨B, hB, rfl⟩; exact hmin B hB
    · refine csInf_le ⟨0, ?_⟩ ⟨B_opt, hB_opt, rfl⟩
      rintro e ⟨B, _, rfl⟩; exact Matrix.frobeniusNorm_nonneg _
  · rw [hT_opt]
    exact Matrix.frobeniusNorm_sub_ttSvdApprox_le_sqrt_mul hB_opt

/-- The infimal Frobenius distance from `A` to the set of tensors of TT-rank at most `r` vanishes
if and only if `A` itself satisfies `Matrix.HasTTRankAtMost A r`. -/
theorem sInf_frobeniusNorm_eq_zero_iff_hasTTRankAtMost (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    sInf {e : ℝ | ∃ B, Matrix.HasTTRankAtMost B r ∧ e = Matrix.frobeniusNorm (A - B)} = 0 ↔
      Matrix.HasTTRankAtMost A r := by
  constructor
  · intro h0
    have hle := ttSvd_quasiOptimality_sInf A r
    rw [h0, mul_zero] at hle
    exact Matrix.frobeniusNorm_sub_ttSvdApprox_eq_zero_iff.mp
      (le_antisymm hle (Matrix.frobeniusNorm_nonneg _))
  · intro hA
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨A, hA, by simp⟩
      rintro e ⟨B, _, rfl⟩; exact Matrix.frobeniusNorm_nonneg _
    · refine le_csInf ⟨0, A, hA, by simp⟩ ?_
      rintro e ⟨B, _, rfl⟩; exact Matrix.frobeniusNorm_nonneg _

/-- **Oseledets's TT-SVD exact-rank and `√d`-quasi-optimality theorem** for order-`(d + 1)` real
tensors, synthesizing prefix-unfolding rank equivalence, feasibility, exact recovery, minimal-rank
core existence, and both infimal (`sInf`) and pointwise `√d`-quasi-optimality. -/
theorem oseledetsTensorTrain_exactRank_quasiOpt (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    (Matrix.HasTTRankAtMost A r ↔ TensorTrain.AdmitsTTWithRanks (ttExtendRanks r) A) ∧
    Matrix.HasTTRankAtMost (Matrix.ttSvdApprox A r) r ∧
    TensorTrain.AdmitsTTWithRanks (ttExtendRanks r) (Matrix.ttSvdApprox A r) ∧
    (Matrix.HasTTRankAtMost A r → Matrix.ttSvdApprox A r = A) ∧
    (A ≠ 0 → ∃ T : TensorTrainCore (d + 1) n
      (fun k ↦ (TensorTrain.prefixUnfolding A k.1).rank) ℝ, T.eval = A) ∧
    Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ≤
      Real.sqrt d * sInf {e : ℝ | ∃ B, Matrix.HasTTRankAtMost B r ∧
        e = Matrix.frobeniusNorm (A - B)} ∧
    (∀ B, Matrix.HasTTRankAtMost B r →
      Matrix.frobeniusNorm (A - Matrix.ttSvdApprox A r) ≤
        Real.sqrt d * Matrix.frobeniusNorm (A - B)) :=
  ⟨hasTTRankAtMost_iff_admitsTTWithRanks A r,
    Matrix.hasTTRankAtMost_ttSvdApprox A r,
    admitsTTWithRanks_ttSvdApprox A r,
    fun hA ↦ Matrix.ttSvdApprox_eq_self_of_hasTTRankAtMost hA,
    fun hne ↦ let ⟨T, _, hT⟩ := ttSvd_exactUnfoldingRankCores hne; ⟨T, hT⟩,
    ttSvd_quasiOptimality_sInf A r,
    fun _ hB ↦ Matrix.frobeniusNorm_sub_ttSvdApprox_le_sqrt_mul hB⟩

end InfimalQuasiOptimality

end PaperLib.NumericalAnalysis.TensorMethod
