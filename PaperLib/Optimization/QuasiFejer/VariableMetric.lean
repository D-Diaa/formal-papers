module

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Variable-Metric Quasi-Fejér Monotonicity and Operator Monotone Convergence

This module develops Hilbert-space variable-metric quasi-Fejér monotonicity and strong operator
convergence tools (Combettes–Vũ 2013):

- **Vigier antitone and quasi-decreasing operator convergence**: exact antitone Loewner convergence
  for sequences of symmetric bounded linear operators bounded below by `σ • 1`, norm and
  `MonotoneOperator.IsMetricOperator` preservation under strong operator topology (SOT) limits, and
  Combettes–Vũ's quasi-decreasing operator convergence theorem when `0 ≤ σ` and
  `⟪x, M (k + 1) x⟫_ℝ ≤ (1 + η k) * ⟪x, M k x⟫_ℝ` with `0 ≤ η k` and `Summable η`.
- **Variable-metric Opial weak convergence criterion**: boundedness of iterates under coercive
  metric-norm convergence, cancellation of the quadratic term in difference expansions yielding
  uniqueness of weak sequential cluster points in `C`, and the full equivalence
  `(∃ xStar ∈ C, x_k ⇀ xStar) ↔ Optimization.weakSeqClusterSet x ⊆ C`.
- **General-gauge variable-metric quasi-Fejér convergence**: a continuity-free real-analysis lemma
  extracting convergence of nonnegative sequences from convergence under any strictly increasing
  coercive gauge `φ : [0, ∞) → ℝ`, the general-gauge quasi-Fejér convergence theorem for arbitrary
  `φ`, `Optimization.IsVariableMetricQuasiFejer` with full `_def`/`_iff` API, and uniform
  `MonotoneOperator.metricInfDist` convergence.
- **Domain-authentic witnesses**: a non-antitone quasi-decreasing diagonal sequence on
  `EuclideanSpace ℝ (Fin 2)` with a variable-metric Fejér sequence that is not Euclidean Fejér
  monotone, an alternating `EuclideanSpace ℝ (Fin 2)` metric sequence failing SOT convergence and
  metric-norm convergence, and an `ℓ²(ℕ)` variable-metric Fejér sequence with non-convergent metrics
  admitting two distinct weak sequential cluster points in `C`.

## Main declarations

- Loewner and Vigier limits: `Optimization.opNorm_le_of_isMetricOperator`,
  `Optimization.isMetricOperator_of_opNorm_le`,
  `Optimization.existsUnique_sotLimit_of_antitone_inner`,
  `Optimization.opNorm_sotLimit_le_of_forall_opNorm_le`,
  `Optimization.isMetricOperator_sotLimit_of_forall_isMetricOperator`,
  `Optimization.existsUnique_sotLimit_of_quasiAntitone_inner`,
  `Optimization.opNorm_le_exp_tsum_mul_opNorm_zero_of_quasiAntitone`,
  `Optimization.existsUnique_sotLimit_isMetricOperator_of_quasiAntitone`.
- Variable-metric Opial criterion:
  `Optimization.tendsto_inner_of_tendsto_toWeakSpace_of_tendsto`,
  `Optimization.isBounded_of_forall_tendsto_metricNorm_sub`,
  `Optimization.eq_of_mem_weakSeqClusterSet_of_forall_tendsto_metricNorm_sub`,
  `Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_metricNorm_sub`,
  `Optimization.exists_mem_and_tendsto_toWeakSpace_iff_weakSeqClusterSet_subset_of_variableMetric`.
- General-gauge and squared variable-metric quasi-Fejér theory:
  `Optimization.exists_tendsto_of_tendsto_strictMonoOn`,
  `Optimization.IsVariableMetricQuasiFejer`, `Optimization.isVariableMetricQuasiFejer_def`,
  `Optimization.isVariableMetricQuasiFejer_iff`,
  `Optimization.IsVariableMetricQuasiFejer.mono`,
  `Optimization.isVariableMetricQuasiFejer_id_of_isQuasiFejerMonotone`,
  `Optimization.isVariableMetricQuasiFejer_of_step_le`,
  `Optimization.exists_tendsto_metricNorm_sub_of_gauge_quasiFejer`,
  `Optimization.isBounded_of_gauge_quasiFejer`,
  `Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_gauge_quasiFejer`,
  `Optimization.exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset_of_gauge_quasiFejer`,
  `Optimization.IsVariableMetricQuasiFejer.exists_tendsto_metricNorm_sub`,
  `Optimization.IsVariableMetricQuasiFejer.isBounded_range`,
  `Optimization.IsVariableMetricQuasiFejer.exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset`
  (and `Optimization.exists_tendsto_metricInfDist_of_sq_le`).
- Domain-authentic witnesses:
  `Optimization.exists_quasiAntitone_isMetricOperator_not_antitone_witness`,
  `Optimization.exists_alternating_isMetricOperator_not_sot_convergent_witness`,
  `Optimization.exists_isVariableMetricQuasiFejer_nonunique_weakCluster_without_sotLimit`.
-/

@[expose] public section

open Bornology Filter Finset Real Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Loewner Order Bridges and Vigier Operator Convergence -/

section VigierConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isPositive_of_isSymmetric_inner_nonneg {T : H →L[ℝ] H}
    (hSymm : T.toLinearMap.IsSymmetric) (hnn : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) : T.IsPositive :=
  (ContinuousLinearMap.isPositive_iff T).mpr ⟨hSymm, fun x ↦ by
    have h := hSymm x x
    change ⟪T x, x⟫_ℝ = ⟪x, T x⟫_ℝ at h
    rw [h]
    exact hnn x⟩

private lemma loewner_le_of_isSymmetric_inner_le {A B : H →L[ℝ] H}
    (hA : A.toLinearMap.IsSymmetric) (hB : B.toLinearMap.IsSymmetric)
    (hle : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, B x⟫_ℝ) : A ≤ B := by
  rw [ContinuousLinearMap.le_def]
  refine isPositive_of_isSymmetric_inner_nonneg (hB.sub hA) fun x ↦ ?_
  simp only [sub_apply, inner_sub_right, sub_nonneg]
  exact hle x

private lemma inner_le_of_loewner_le {A B : H →L[ℝ] H} (hle : A ≤ B) (x : H) :
    ⟪x, A x⟫_ℝ ≤ ⟪x, B x⟫_ℝ := by
  have hpos := (ContinuousLinearMap.le_def.mp hle).inner_nonneg_right x
  simp only [sub_apply, inner_sub_right, sub_nonneg] at hpos
  exact hpos

/-- For a metric operator `M` with spectral bounds `(lMin, lMax)` and `0 ≤ lMax`, the operator
norm satisfies `‖M‖ ≤ lMax`. -/
theorem opNorm_le_of_isMetricOperator {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hlMax : 0 ≤ lMax) :
    ‖M‖ ≤ lMax := by
  have hpos : M.IsPositive := isPositive_of_isSymmetric_inner_nonneg hM.isSymmetric hM.inner_nonneg
  refine hpos.opNorm_le_of_re_inner_le hlMax fun x ↦ ?_
  simpa only [RCLike.re_to_real, hM.inner_symm x x] using hM.le_upper x

/-- A symmetric bounded linear operator `M` satisfying `lMin * ‖x‖ ^ 2 ≤ ⟪x, M x⟫_ℝ` (`0 < lMin`)
and `‖M‖ ≤ lMax` is a `MonotoneOperator.IsMetricOperator` with bounds `(lMin, lMax)`. -/
theorem isMetricOperator_of_opNorm_le {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hSymm : M.toLinearMap.IsSymmetric) (hlMin : 0 < lMin)
    (hLower : ∀ x : H, lMin * ‖x‖ ^ 2 ≤ ⟪x, M x⟫_ℝ) (hNorm : ‖M‖ ≤ lMax) :
    MonotoneOperator.IsMetricOperator M lMin lMax := by
  refine ⟨hSymm, hlMin, hLower, fun x ↦ ?_⟩
  calc ⟪x, M x⟫_ℝ ≤ ‖x‖ * ‖M x‖ := real_inner_le_norm x (M x)
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left (M.le_opNorm x) (norm_nonneg x)
    _ ≤ ‖x‖ * (lMax * ‖x‖) := by gcongr
    _ = lMax * ‖x‖ ^ 2 := by ring

/-- Pointwise (strong operator topology) limits preserve uniform operator norm bounds. -/
theorem opNorm_sotLimit_le_of_forall_opNorm_le {M : ℕ → H →L[ℝ] H} {MInf : H →L[ℝ] H} {C : ℝ}
    (hlim : ∀ x, Tendsto (fun k ↦ M k x) atTop (𝓝 (MInf x))) (hNorm : ∀ k, ‖M k‖ ≤ C) :
    ‖MInf‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg (M 0)).trans (hNorm 0)
  refine MInf.opNorm_le_bound hC0 fun x ↦ ?_
  refine le_of_tendsto (hlim x).norm (Eventually.of_forall fun k ↦ ?_)
  exact (M k).le_of_opNorm_le (hNorm k) x

/-- Pointwise (strong operator topology) limits preserve `MonotoneOperator.IsMetricOperator`. -/
theorem isMetricOperator_sotLimit_of_forall_isMetricOperator {M : ℕ → H →L[ℝ] H}
    {MInf : H →L[ℝ] H} {lMin lMax : ℝ}
    (hlim : ∀ x, Tendsto (fun k ↦ M k x) atTop (𝓝 (MInf x)))
    (hM : ∀ k, MonotoneOperator.IsMetricOperator (M k) lMin lMax) :
    MonotoneOperator.IsMetricOperator MInf lMin lMax := by
  refine ⟨fun x y ↦ ?_, (hM 0).pos_lower, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact tendsto_nhds_unique
      (((hlim x).inner tendsto_const_nhds).congr fun k ↦ (hM k).inner_symm x y)
      (tendsto_const_nhds.inner (hlim y))
  · exact ge_of_tendsto (tendsto_const_nhds.inner (hlim x))
      (Eventually.of_forall fun k ↦ (hM k).lower_le x)
  · exact le_of_tendsto (tendsto_const_nhds.inner (hlim x))
      (Eventually.of_forall fun k ↦ (hM k).le_upper x)

/-- Automatic uniform operator-norm bound for a quasi-antitone sequence of positive semidefinite
symmetric operators: `‖M k‖ ≤ Real.exp (∑' i, η i) * ‖M 0‖` for all `k`. -/
theorem opNorm_le_exp_tsum_mul_opNorm_zero_of_quasiAntitone {M : ℕ → H →L[ℝ] H} {η : ℕ → ℝ}
    (hη0 : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (hSymm : ∀ k, (M k).toLinearMap.IsSymmetric)
    (hNonneg : ∀ k x, 0 ≤ ⟪x, M k x⟫_ℝ)
    (hQuasi : ∀ k x, ⟪x, M (k + 1) x⟫_ℝ ≤ (1 + η k) * ⟪x, M k x⟫_ℝ) (k : ℕ) :
    ‖M k‖ ≤ Real.exp (∑' i, η i) * ‖M 0‖ := by
  let P : ℕ → ℝ := fun n ↦ ∏ i ∈ range n, (1 + η i)
  have hP_le : ∀ n, P n ≤ Real.exp (∑' i, η i) := fun n ↦ by
    have hprod_exp : P n ≤ ∏ i ∈ range n, Real.exp (η i) := by
      induction n with
      | zero => simp [P]
      | succ n ih =>
        dsimp only [P] at ih ⊢
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (by simpa only [add_comm] using Real.add_one_le_exp (η n))
          (by linarith [hη0 n]) (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le)
    calc P n ≤ ∏ i ∈ range n, Real.exp (η i) := hprod_exp
      _ = Real.exp (∑ i ∈ range n, η i) := (Real.exp_sum (range n) η).symm
      _ ≤ Real.exp (∑' i, η i) :=
          Real.exp_le_exp.mpr (hη_sum.sum_le_tsum (range n) fun i _ ↦ hη0 i)
  have hquad : ∀ n x, ⟪x, M n x⟫_ℝ ≤ P n * ⟪x, M 0 x⟫_ℝ := fun n x ↦ by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      have hsucc : P (n + 1) = P n * (1 + η n) := Finset.prod_range_succ (fun i ↦ 1 + η i) n
      calc ⟪x, M (n + 1) x⟫_ℝ ≤ (1 + η n) * ⟪x, M n x⟫_ℝ := hQuasi n x
        _ ≤ (1 + η n) * (P n * ⟪x, M 0 x⟫_ℝ) :=
            mul_le_mul_of_nonneg_left ih (by linarith [hη0 n])
        _ = P (n + 1) * ⟪x, M 0 x⟫_ℝ := by rw [hsucc]; ring
  have hpos : (M k).IsPositive := isPositive_of_isSymmetric_inner_nonneg (hSymm k) (hNonneg k)
  refine hpos.opNorm_le_of_re_inner_le (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) fun y ↦ ?_
  have h0 : ⟪y, M 0 y⟫_ℝ ≤ ‖M 0‖ * ‖y‖ ^ 2 := by
    calc ⟪y, M 0 y⟫_ℝ ≤ ‖y‖ * ‖M 0 y‖ := real_inner_le_norm y (M 0 y)
      _ ≤ ‖y‖ * (‖M 0‖ * ‖y‖) := mul_le_mul_of_nonneg_left ((M 0).le_opNorm y) (norm_nonneg y)
      _ = ‖M 0‖ * ‖y‖ ^ 2 := by ring
  have hinner : RCLike.re ⟪M k y, y⟫_ℝ = ⟪y, M k y⟫_ℝ := by
    have hs := hSymm k y y
    change ⟪M k y, y⟫_ℝ = ⟪y, M k y⟫_ℝ at hs
    rw [RCLike.re_to_real, hs]
  rw [hinner]
  calc ⟪y, M k y⟫_ℝ ≤ P k * ⟪y, M 0 y⟫_ℝ := hquad k y
    _ ≤ Real.exp (∑' i, η i) * ⟪y, M 0 y⟫_ℝ :=
        mul_le_mul_of_nonneg_right (hP_le k) (hNonneg 0 y)
    _ ≤ Real.exp (∑' i, η i) * (‖M 0‖ * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h0 (Real.exp_nonneg _)
    _ = Real.exp (∑' i, η i) * ‖M 0‖ * ‖y‖ ^ 2 := by ring

variable [CompleteSpace H]

/-- **Vigier's antitone operator convergence theorem**: every Loewner-antitone sequence `M` of
symmetric bounded linear operators on a real Hilbert space bounded below by `σ • 1` (`σ : ℝ`)
converges strongly (pointwise) to a unique bounded self-adjoint linear operator `MInf`, with
`σ * ‖x‖ ^ 2 ≤ ⟪x, MInf x⟫_ℝ ≤ ⟪x, M k x⟫_ℝ` for all `k` and `x`. -/
theorem existsUnique_sotLimit_of_antitone_inner {M : ℕ → H →L[ℝ] H} {σ : ℝ}
    (hSymm : ∀ k, (M k).toLinearMap.IsSymmetric)
    (hLower : ∀ k x, σ * ‖x‖ ^ 2 ≤ ⟪x, M k x⟫_ℝ)
    (hAnti : ∀ k x, ⟪x, M (k + 1) x⟫_ℝ ≤ ⟪x, M k x⟫_ℝ) :
    ∃! MInf : H →L[ℝ] H,
      (∀ x, Tendsto (fun k ↦ M k x) atTop (𝓝 (MInf x))) ∧
      MInf.toLinearMap.IsSymmetric ∧
      IsSelfAdjoint MInf ∧
      (∀ x, σ * ‖x‖ ^ 2 ≤ ⟪x, MInf x⟫_ℝ) ∧
      (∀ k x, ⟪x, MInf x⟫_ℝ ≤ ⟪x, M k x⟫_ℝ) := by
  let B : H →L[ℝ] H := σ • ContinuousLinearMap.id ℝ H
  have hB_symm : B.toLinearMap.IsSymmetric := fun x y ↦ by
    simp [B, real_inner_smul_left, real_inner_smul_right]
  have hB_sa : IsSelfAdjoint B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hB_symm
  have hM_anti : Antitone M := antitone_nat_of_succ_le fun k ↦
    loewner_le_of_isSymmetric_inner_le (hSymm (k + 1)) (hSymm k) (hAnti k)
  have hB_le : ∀ k, B ≤ M k := fun k ↦
    loewner_le_of_isSymmetric_inner_le hB_symm (hSymm k) fun x ↦ by
      simpa only [B, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq] using hLower k x
  obtain ⟨MInf, hMInf_sa, hMInf_lim, hMInf_le, hB_le_MInf⟩ :=
    ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow hB_sa hM_anti hB_le
  have hMInf_symm : MInf.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hMInf_sa
  refine ⟨MInf, ⟨hMInf_lim, hMInf_symm, hMInf_sa, fun x ↦ ?_, fun k x ↦ ?_⟩, ?_⟩
  · simpa only [B, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq] using inner_le_of_loewner_le hB_le_MInf x
  · exact inner_le_of_loewner_le (hMInf_le k) x
  · rintro L ⟨hL_lim, -⟩
    exact ContinuousLinearMap.ext fun x ↦ tendsto_nhds_unique (hL_lim x) (hMInf_lim x)

/-- **Quasi-decreasing operator monotone convergence**: let `(M_k)` be symmetric bounded linear
operators on a real Hilbert space satisfying `σ * ‖x‖ ^ 2 ≤ ⟪x, M k x⟫_ℝ` (`0 ≤ σ`) and
`⟪x, M (k + 1) x⟫_ℝ ≤ (1 + η k) * ⟪x, M k x⟫_ℝ` for all `k, x`, with `0 ≤ η k` and
`Summable η`. Then `(M_k)` converges strongly (pointwise) to a unique bounded self-adjoint linear
operator `MInf` satisfying `σ * ‖x‖ ^ 2 ≤ ⟪x, MInf x⟫_ℝ` and
`⟪x, MInf x⟫_ℝ ≤ Real.exp (∑' i, η i) * ⟪x, M 0 x⟫_ℝ` for all `x`. -/
theorem existsUnique_sotLimit_of_quasiAntitone_inner {M : ℕ → H →L[ℝ] H} {σ : ℝ} {η : ℕ → ℝ}
    (hσ : 0 ≤ σ) (hη0 : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (hSymm : ∀ k, (M k).toLinearMap.IsSymmetric)
    (hLower : ∀ k x, σ * ‖x‖ ^ 2 ≤ ⟪x, M k x⟫_ℝ)
    (hQuasi : ∀ k x, ⟪x, M (k + 1) x⟫_ℝ ≤ (1 + η k) * ⟪x, M k x⟫_ℝ) :
    ∃! MInf : H →L[ℝ] H,
      (∀ x, Tendsto (fun k ↦ M k x) atTop (𝓝 (MInf x))) ∧
      MInf.toLinearMap.IsSymmetric ∧
      IsSelfAdjoint MInf ∧
      (∀ x, σ * ‖x‖ ^ 2 ≤ ⟪x, MInf x⟫_ℝ) ∧
      (∀ x, ⟪x, MInf x⟫_ℝ ≤ Real.exp (∑' i, η i) * ⟪x, M 0 x⟫_ℝ) := by
  let P : ℕ → ℝ := fun k ↦ ∏ i ∈ range k, (1 + η i)
  let E : ℝ := Real.exp (∑' i, η i)
  have hE_pos : 0 < E := Real.exp_pos _
  have hP_ge_one : ∀ k, 1 ≤ P k := fun k ↦ by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      change 1 ≤ ∏ i ∈ range (k + 1), (1 + η i)
      rw [Finset.prod_range_succ]
      nlinarith [hη0 k]
  have hP_pos : ∀ k, 0 < P k := fun k ↦ lt_of_lt_of_le zero_lt_one (hP_ge_one k)
  have hP_le_E : ∀ k, P k ≤ E := fun k ↦ by
    have hprod_exp : P k ≤ ∏ i ∈ range k, Real.exp (η i) := by
      induction k with
      | zero => simp [P]
      | succ k ih =>
        dsimp only [P] at ih ⊢
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (by simpa only [add_comm] using Real.add_one_le_exp (η k))
          (by linarith [hη0 k]) (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le)
    calc P k ≤ ∏ i ∈ range k, Real.exp (η i) := hprod_exp
      _ = Real.exp (∑ i ∈ range k, η i) := (Real.exp_sum (range k) η).symm
      _ ≤ E := Real.exp_le_exp.mpr (hη_sum.sum_le_tsum (range k) fun i _ ↦ hη0 i)
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun k ↦ by
    change P k ≤ ∏ i ∈ range (k + 1), (1 + η i)
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hP_pos k).le (by linarith [hη0 k])
  have hP_bdd : BddAbove (range P) := ⟨E, by rintro _ ⟨k, rfl⟩; exact hP_le_E k⟩
  have hP_lim : Tendsto P atTop (𝓝 (⨆ k, P k)) := tendsto_atTop_ciSup hP_mono hP_bdd
  set PInf : ℝ := ⨆ k, P k
  have hPInf_le_E : PInf ≤ E := ciSup_le hP_le_E
  let N : ℕ → H →L[ℝ] H := fun k ↦ (P k)⁻¹ • M k
  have hN_symm : ∀ k, (N k).toLinearMap.IsSymmetric := fun k x y ↦ by
    simp only [N, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
      real_inner_smul_left, real_inner_smul_right, hSymm k x y]
  have hN_lower : ∀ k x, (σ * E⁻¹) * ‖x‖ ^ 2 ≤ ⟪x, N k x⟫_ℝ := fun k x ↦ by
    have hinv_pos : 0 < (P k)⁻¹ := inv_pos.mpr (hP_pos k)
    have hEinv_le : E⁻¹ ≤ (P k)⁻¹ := inv_anti₀ (hP_pos k) (hP_le_E k)
    have hstep : (P k)⁻¹ * (σ * ‖x‖ ^ 2) ≤ ⟪x, N k x⟫_ℝ := by
      simp only [N, smul_apply, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hLower k x) hinv_pos.le
    calc (σ * E⁻¹) * ‖x‖ ^ 2 ≤ (σ * (P k)⁻¹) * ‖x‖ ^ 2 := by gcongr
      _ = (P k)⁻¹ * (σ * ‖x‖ ^ 2) := by ring
      _ ≤ ⟪x, N k x⟫_ℝ := hstep
  have hN_anti : ∀ k x, ⟪x, N (k + 1) x⟫_ℝ ≤ ⟪x, N k x⟫_ℝ := fun k x ↦ by
    have hsucc : P (k + 1) = P k * (1 + η k) := Finset.prod_range_succ (fun i ↦ 1 + η i) k
    have hpos1 : 0 < 1 + η k := by linarith [hη0 k]
    simp only [N, smul_apply, real_inner_smul_right, hsucc, mul_inv]
    calc (P k)⁻¹ * (1 + η k)⁻¹ * ⟪x, M (k + 1) x⟫_ℝ
        ≤ (P k)⁻¹ * (1 + η k)⁻¹ * ((1 + η k) * ⟪x, M k x⟫_ℝ) :=
            mul_le_mul_of_nonneg_left (hQuasi k x)
              (mul_nonneg (inv_nonneg.mpr (hP_pos k).le) (inv_nonneg.mpr hpos1.le))
      _ = (P k)⁻¹ * ⟪x, M k x⟫_ℝ := by
          rw [← mul_assoc, mul_assoc (P k)⁻¹, inv_mul_cancel₀ hpos1.ne', mul_one]
  obtain ⟨NInf, ⟨hN_lim, hN_symm_inf, _, hN_low_inf, hN_le⟩, _⟩ :=
    existsUnique_sotLimit_of_antitone_inner hN_symm hN_lower hN_anti
  let MInf : H →L[ℝ] H := PInf • NInf
  have hMInf_lim : ∀ x, Tendsto (fun k ↦ M k x) atTop (𝓝 (MInf x)) := fun x ↦ by
    have hMk : (fun k ↦ M k x) = fun k ↦ P k • N k x := funext fun k ↦ by
      simp [N, smul_smul, mul_inv_cancel₀ (hP_pos k).ne']
    rw [hMk]
    exact hP_lim.smul (hN_lim x)
  have hMInf_symm : MInf.toLinearMap.IsSymmetric := fun x y ↦ by
    simp only [MInf, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
      real_inner_smul_left, real_inner_smul_right, hN_symm_inf x y]
  have hMInf_sa : IsSelfAdjoint MInf :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hMInf_symm
  refine ⟨MInf, ⟨hMInf_lim, hMInf_symm, hMInf_sa, fun x ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · exact ge_of_tendsto (tendsto_const_nhds.inner (hMInf_lim x))
      (Eventually.of_forall fun k ↦ hLower k x)
  · have hN0 : ⟪x, NInf x⟫_ℝ ≤ ⟪x, M 0 x⟫_ℝ := by
      simpa only [N, P, Finset.range_zero, Finset.prod_empty, inv_one, one_smul] using hN_le 0 x
    have hN0_nn : 0 ≤ ⟪x, NInf x⟫_ℝ :=
      (mul_nonneg (mul_nonneg hσ (inv_nonneg.mpr hE_pos.le)) (sq_nonneg ‖x‖)).trans
        (hN_low_inf x)
    simp only [MInf, smul_apply, real_inner_smul_right]
    calc PInf * ⟪x, NInf x⟫_ℝ ≤ E * ⟪x, NInf x⟫_ℝ := mul_le_mul_of_nonneg_right hPInf_le_E hN0_nn
      _ ≤ E * ⟪x, M 0 x⟫_ℝ := mul_le_mul_of_nonneg_left hN0 hE_pos.le
  · rintro L ⟨hL_lim, -⟩
    exact ContinuousLinearMap.ext fun x ↦ tendsto_nhds_unique (hL_lim x) (hMInf_lim x)

/-- Quasi-decreasing convergence for uniformly bounded `IsMetricOperator` sequences: if each
`M k` is a `(lMin, lMax)`-metric operator and `⟪x, M (k + 1) x⟫_ℝ ≤ (1 + η k) * ⟪x, M k x⟫_ℝ`
with `0 ≤ η k` and `Summable η`, then `M k` converges strongly to a unique self-adjoint
`(lMin, lMax)`-metric operator `MInf`. -/
theorem existsUnique_sotLimit_isMetricOperator_of_quasiAntitone {M : ℕ → H →L[ℝ] H}
    {lMin lMax : ℝ} {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (hM : ∀ k, MonotoneOperator.IsMetricOperator (M k) lMin lMax)
    (hQuasi : ∀ k x, ⟪x, M (k + 1) x⟫_ℝ ≤ (1 + η k) * ⟪x, M k x⟫_ℝ) :
    ∃! MInf : H →L[ℝ] H,
      (∀ x, Tendsto (fun k ↦ M k x) atTop (𝓝 (MInf x))) ∧
      MonotoneOperator.IsMetricOperator MInf lMin lMax ∧
      IsSelfAdjoint MInf := by
  obtain ⟨MInf, ⟨hlim, _, hsa, -⟩, -⟩ :=
    existsUnique_sotLimit_of_quasiAntitone_inner (hM 0).pos_lower.le hη0 hη_sum
      (fun k ↦ (hM k).isSymmetric) (fun k x ↦ (hM k).lower_le x) hQuasi
  refine ⟨MInf, ⟨hlim, isMetricOperator_sotLimit_of_forall_isMetricOperator hlim hM, hsa⟩, ?_⟩
  rintro L ⟨hL_lim, -⟩
  exact ContinuousLinearMap.ext fun x ↦ tendsto_nhds_unique (hL_lim x) (hlim x)

end VigierConvergence

/-! ### Variable-Metric Opial Weak Convergence Criterion -/

section VariableMetricOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner product of a weakly convergent sequence `u n ⇀ uLim` with a strongly convergent
sequence `w n → wLim` converges to `⟪uLim, wLim⟫_ℝ`. -/
theorem tendsto_inner_of_tendsto_toWeakSpace_of_tendsto {u w : ℕ → H} {uLim wLim : H}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H uLim)))
    (hw : Tendsto w atTop (𝓝 wLim)) :
    Tendsto (fun n ↦ ⟪u n, w n⟫_ℝ) atTop (𝓝 ⟪uLim, wLim⟫_ℝ) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  have hdiff : Tendsto (fun n ↦ ⟪u n, w n - wLim⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ R * ‖w n - wLim‖) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      calc |⟪u n, w n - wLim⟫_ℝ| ≤ ‖u n‖ * ‖w n - wLim‖ := abs_real_inner_le_norm _ _
        _ ≤ R * ‖w n - wLim‖ := mul_le_mul_of_nonneg_right (hR (u n) (mem_range_self n))
            (norm_nonneg _)
    · simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hw)
  have hmain : Tendsto (fun n ↦ ⟪u n, wLim⟫_ℝ) atTop (𝓝 ⟪uLim, wLim⟫_ℝ) := by
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (innerSL ℝ wLim)
    simpa only [innerSL_apply_apply, real_inner_comm wLim] using heval
  have hcomb := hdiff.add hmain
  simpa only [zero_add, inner_sub_right, sub_add_cancel] using hcomb

/-- Boundedness of a sequence `x` from convergence of `MonotoneOperator.metricNorm (M k) (x k - z)`
for every `z ∈ C` when `C` is nonempty and the metrics `(M k)` are uniformly coercive (`0 < σ`). -/
theorem isBounded_of_forall_tendsto_metricNorm_sub {C : Set H} (hC : C.Nonempty)
    {M : ℕ → H →L[ℝ] H} {σ : ℝ} (hσ : 0 < σ)
    (hLower : ∀ k u, σ * ‖u‖ ^ 2 ≤ ⟪u, M k u⟫_ℝ) {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - z))
      atTop (𝓝 l)) :
    Bornology.IsBounded (range x) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨l, hl⟩ := hlim z₀ hz₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl 1 zero_lt_one
  let B₀ : ℝ := (range (N + 1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - z₀))
  let B : ℝ := max B₀ (l + 1)
  have hB_nn : 0 ≤ B :=
    (MonotoneOperator.metricNorm_nonneg (M 0) (x 0 - z₀)).trans
      ((Finset.le_sup' (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - z₀))
        (mem_range.mpr (Nat.zero_lt_succ N))).trans (le_max_left _ _))
  rw [isBounded_iff_forall_norm_le]
  refine ⟨B / Real.sqrt σ + ‖z₀‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hmk_le : MonotoneOperator.metricNorm (M k) (x k - z₀) ≤ B := by
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' (fun j ↦ MonotoneOperator.metricNorm (M j) (x j - z₀))
        (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hdist := hN k (Nat.le_of_not_ge hk)
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_trans (by linarith) (le_max_right _ _)
  have hnn : 0 ≤ ⟪x k - z₀, M k (x k - z₀)⟫_ℝ :=
    (mul_nonneg hσ.le (sq_nonneg _)).trans (hLower k (x k - z₀))
  have hsq : Real.sqrt σ * ‖x k - z₀‖ ≤ MonotoneOperator.metricNorm (M k) (x k - z₀) := by
    rw [MonotoneOperator.metricNorm_def, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul hσ.le]
    exact Real.sqrt_le_sqrt (hLower k (x k - z₀))
  have hnorm_sub : ‖x k - z₀‖ ≤ B / Real.sqrt σ :=
    (le_div_iff₀' (Real.sqrt_pos.mpr hσ)).mpr (hsq.trans hmk_le)
  calc ‖x k‖ = ‖(x k - z₀) + z₀‖ := by abel_nf
    _ ≤ ‖x k - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ ≤ B / Real.sqrt σ + ‖z₀‖ := add_le_add_left hnorm_sub _

/-- Uniqueness of weak sequential cluster points in `C` under pointwise metric-operator convergence
`M k v → MInf v`: if `M k` are symmetric and uniformly coercive (`0 < σ`), `M k v → MInf v` for
all `v`, and `metricNorm (M k) (x k - z)` converges for every `z ∈ C`, then any two elements of
`weakSeqClusterSet x ∩ C` coincide. -/
theorem eq_of_mem_weakSeqClusterSet_of_forall_tendsto_metricNorm_sub {C : Set H}
    {M : ℕ → H →L[ℝ] H} {MInf : H →L[ℝ] H} {σ : ℝ} (hσ : 0 < σ)
    (hSymm : ∀ k, (M k).toLinearMap.IsSymmetric)
    (hLower : ∀ k u, σ * ‖u‖ ^ 2 ≤ ⟪u, M k u⟫_ℝ)
    (hM_lim : ∀ v, Tendsto (fun k ↦ M k v) atTop (𝓝 (MInf v)))
    {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - z))
      atTop (𝓝 l))
    {z₁ z₂ : H} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hcl₁ : z₁ ∈ weakSeqClusterSet x) (hcl₂ : z₂ ∈ weakSeqClusterSet x) :
    z₁ = z₂ := by
  obtain ⟨φ, hφ, hlim₁⟩ := hcl₁
  obtain ⟨ψ, hψ, hlim₂⟩ := hcl₂
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hsq_eq (k : ℕ) (z : H) :
      MonotoneOperator.metricNorm (M k) (x k - z) ^ 2 = ⟪x k - z, M k (x k - z)⟫_ℝ :=
    Real.sq_sqrt ((mul_nonneg hσ.le (sq_nonneg _)).trans (hLower k (x k - z)))
  have hdiff : Tendsto (fun k ↦ ⟪x k - z₁, M k (x k - z₁)⟫_ℝ - ⟪x k - z₂, M k (x k - z₂)⟫_ℝ)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) := by
    have h := (hl₁.pow 2).sub (hl₂.pow 2)
    refine h.congr fun k ↦ ?_
    rw [hsq_eq k z₁, hsq_eq k z₂]
  have hid (k : ℕ) (w : H) :
      ⟪w - z₁, M k (w - z₁)⟫_ℝ - ⟪w - z₂, M k (w - z₂)⟫_ℝ =
        ⟪z₁, M k z₁⟫_ℝ - ⟪z₂, M k z₂⟫_ℝ - 2 * ⟪w, M k (z₁ - z₂)⟫_ℝ := by
    have hexp (z : H) :
        ⟪w - z, M k (w - z)⟫_ℝ = ⟪w, M k w⟫_ℝ - 2 * ⟪w, M k z⟫_ℝ + ⟪z, M k z⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
      have hs := hSymm k w z
      change ⟪M k w, z⟫_ℝ = ⟪w, M k z⟫_ℝ at hs
      have hcomm : ⟪z, M k w⟫_ℝ = ⟪w, M k z⟫_ℝ := by rw [real_inner_comm (M k w) z, hs]
      linarith
    rw [hexp z₁, hexp z₂, map_sub, inner_sub_right]
    linarith
  have hz_diff : Tendsto (fun k ↦ ⟪z₁, M k z₁⟫_ℝ - ⟪z₂, M k z₂⟫_ℝ)
      atTop (𝓝 (⟪z₁, MInf z₁⟫_ℝ - ⟪z₂, MInf z₂⟫_ℝ)) :=
    (tendsto_const_nhds.inner (hM_lim z₁)).sub (tendsto_const_nhds.inner (hM_lim z₂))
  have hφ_in : Tendsto (fun k ↦ ⟪x (φ k), M (φ k) (z₁ - z₂)⟫_ℝ)
      atTop (𝓝 ⟪z₁, MInf (z₁ - z₂)⟫_ℝ) :=
    tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hlim₁ ((hM_lim (z₁ - z₂)).comp hφ.tendsto_atTop)
  have hψ_in : Tendsto (fun k ↦ ⟪x (ψ k), M (ψ k) (z₁ - z₂)⟫_ℝ)
      atTop (𝓝 ⟪z₂, MInf (z₁ - z₂)⟫_ℝ) :=
    tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hlim₂ ((hM_lim (z₁ - z₂)).comp hψ.tendsto_atTop)
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 =
      ⟪z₁, MInf z₁⟫_ℝ - ⟪z₂, MInf z₂⟫_ℝ - 2 * ⟪z₁, MInf (z₁ - z₂)⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      (((hz_diff.comp hφ.tendsto_atTop).sub (hφ_in.const_mul 2)).congr fun k ↦
        (hid (φ k) (x (φ k))).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 =
      ⟪z₁, MInf z₁⟫_ℝ - ⟪z₂, MInf z₂⟫_ℝ - 2 * ⟪z₂, MInf (z₁ - z₂)⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      (((hz_diff.comp hψ.tendsto_atTop).sub (hψ_in.const_mul 2)).congr fun k ↦
        (hid (ψ k) (x (ψ k))).symm)
  have hzero : ⟪z₁ - z₂, MInf (z₁ - z₂)⟫_ℝ = 0 := by
    rw [inner_sub_left]
    linarith
  have hlow_inf : σ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪z₁ - z₂, MInf (z₁ - z₂)⟫_ℝ :=
    ge_of_tendsto (tendsto_const_nhds.inner (hM_lim (z₁ - z₂)))
      (Eventually.of_forall fun k ↦ hLower k (z₁ - z₂))
  have hnorm_sq : ‖z₁ - z₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))))

/-- **Variable-metric Opial weak convergence theorem**: in a real Hilbert space, if `C` is
nonempty, `(M k)` are symmetric and uniformly coercive (`0 < σ`), `M k v → MInf v` strongly for
all `v`, `metricNorm (M k) (x k - z)` converges for every `z ∈ C`, and every weak sequential
cluster point of `x` lies in `C`, then `x` converges weakly to a unique point in `C`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_metricNorm_sub [CompleteSpace H]
    {C : Set H} (hC : C.Nonempty) {M : ℕ → H →L[ℝ] H} {MInf : H →L[ℝ] H} {σ : ℝ} (hσ : 0 < σ)
    (hSymm : ∀ k, (M k).toLinearMap.IsSymmetric)
    (hLower : ∀ k u, σ * ‖u‖ ^ 2 ≤ ⟪u, M k u⟫_ℝ)
    (hM_lim : ∀ v, Tendsto (fun k ↦ M k v) atTop (𝓝 (MInf v)))
    {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - z))
      atTop (𝓝 l))
    (hsub : weakSeqClusterSet x ⊆ C) :
    ∃! xStar : H, xStar ∈ C ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hbdd : Bornology.IsBounded (range x) :=
    isBounded_of_forall_tendsto_metricNorm_sub hC hσ hLower hlim
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_cl : xStar ∈ weakSeqClusterSet x := ⟨φ₀, hφ₀, hlim₀⟩
  have hxStar_mem : xStar ∈ C := hsub hxStar_cl
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ', -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ' k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ' (τ k))) := hνσ.comp hτ
    have hz_cl : z ∈ weakSeqClusterSet x := ⟨fun k ↦ ν (σ' (τ k)), hψ, hlim_z⟩
    have hz_mem : z ∈ C := hsub hz_cl
    have hz_eq : z = xStar :=
      eq_of_mem_weakSeqClusterSet_of_forall_tendsto_metricNorm_sub hσ hSymm hLower hM_lim hlim
        hz_mem hxStar_mem hz_cl hxStar_cl
    exact ⟨fun k ↦ σ' (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy hfull)

/-- Equivalence `(∃ xStar ∈ C, x_k ⇀ xStar) ↔ weakSeqClusterSet x ⊆ C` in the variable-metric
setting whenever `C` is nonempty, `(M k)` are symmetric and `σ`-coercive (`0 < σ`), `M k v →
MInf v` pointwise, and `metricNorm (M k) (x k - z)` converges for every `z ∈ C`. -/
theorem exists_mem_and_tendsto_toWeakSpace_iff_weakSeqClusterSet_subset_of_variableMetric
    [CompleteSpace H] {C : Set H} (hC : C.Nonempty) {M : ℕ → H →L[ℝ] H} {MInf : H →L[ℝ] H}
    {σ : ℝ} (hσ : 0 < σ) (hSymm : ∀ k, (M k).toLinearMap.IsSymmetric)
    (hLower : ∀ k u, σ * ‖u‖ ^ 2 ≤ ⟪u, M k u⟫_ℝ)
    (hM_lim : ∀ v, Tendsto (fun k ↦ M k v) atTop (𝓝 (MInf v)))
    {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - z))
      atTop (𝓝 l)) :
    (∃ xStar ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ↔
      weakSeqClusterSet x ⊆ C := by
  refine ⟨?_, fun hsub ↦ ?_⟩
  · rintro ⟨xStar, hxStar_mem, hxStar_lim⟩ z hz
    rw [weakSeqClusterSet_eq_singleton_of_tendsto_toWeakSpace hxStar_lim, mem_singleton_iff] at hz
    exact hz ▸ hxStar_mem
  · obtain ⟨xStar, hx, -⟩ :=
      existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_metricNorm_sub
        hC hσ hSymm hLower hM_lim hlim hsub
    exact ⟨xStar, hx⟩

end VariableMetricOpial

/-! ### General-Gauge and Squared Variable-Metric Quasi-Fejér Convergence -/

section GaugeQuasiFejer

/-- **Continuity-free gauge limit extraction**: if `φ : ℝ → ℝ` is strictly increasing on `[0, ∞)`
with `Tendsto φ atTop atTop`, and a nonnegative sequence `u : ℕ → ℝ` satisfies `φ (u k) → L`, then
`u` converges to a nonnegative real limit. -/
theorem exists_tendsto_of_tendsto_strictMonoOn {φ : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hφ_top : Tendsto φ atTop atTop)
    {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) {L : ℝ}
    (hu_lim : Tendsto (fun k ↦ φ (u k)) atTop (𝓝 L)) :
    ∃ l ≥ 0, Tendsto u atTop (𝓝 l) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim 1 zero_lt_one
  let M₀ : ℝ := (range (N + 1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k ↦ φ (u k))
  let M : ℝ := max M₀ (L + 1)
  have hM : ∀ k, φ (u k) ≤ M := fun k ↦ by
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' (fun j ↦ φ (u j))
        (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hdist := hN k (Nat.le_of_not_ge hk)
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hφ_top (M + 1))
  let R : ℝ := max 0 B
  have hu_le : ∀ k, u k ≤ R := fun k ↦ by
    by_contra hgt
    have hlt : R < u k := lt_of_not_ge hgt
    have hB_le : B ≤ u k := (le_max_right 0 B).trans hlt.le
    have hM1 : M + 1 ≤ φ (u k) := hB (u k) hB_le
    linarith [hM k]
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨R, hu_le⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, hu0⟩
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_le atTop hu0
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop u := isCoboundedUnder_ge_of_le atTop hu_le
  set a : ℝ := liminf u atTop
  set b : ℝ := limsup u atTop
  have ha0 : 0 ≤ a := le_liminf_of_le hcobdd_ge (Eventually.of_forall hu0)
  have hab : a ≤ b := liminf_le_limsup hbdd_le hbdd_ge
  have ha_eq_b : a = b := by
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hab hne
    set c₁ : ℝ := (2 * a + b) / 3 with hc₁
    set c₂ : ℝ := (a + 2 * b) / 3 with hc₂
    have hc₁_mem : c₁ ∈ Set.Ici (0 : ℝ) := by change 0 ≤ c₁; linarith [hc₁]
    have hc₂_mem : c₂ ∈ Set.Ici (0 : ℝ) := by change 0 ≤ c₂; linarith [hc₂]
    have hfreq₁ : ∃ᶠ k in atTop, u k < c₁ := by
      by_contra h
      rw [not_frequently] at h
      have hle : c₁ ≤ a := le_liminf_of_le hcobdd_ge (h.mono fun k hk ↦ not_lt.mp hk)
      linarith [hc₁]
    have hfreq₂ : ∃ᶠ k in atTop, c₂ < u k := by
      by_contra h
      rw [not_frequently] at h
      have hle : b ≤ c₂ := limsup_le_of_le hcobdd_le (h.mono fun k hk ↦ not_lt.mp hk)
      linarith [hc₂]
    have hφ_freq₁ : ∃ᶠ k in atTop, φ (u k) < φ c₁ :=
      hfreq₁.mono fun k hk ↦ hφ_mono (hu0 k) hc₁_mem hk
    have hφ_freq₂ : ∃ᶠ k in atTop, φ c₂ < φ (u k) :=
      hfreq₂.mono fun k hk ↦ hφ_mono hc₂_mem (hu0 k) hk
    have hL_le : L ≤ φ c₁ := by
      by_contra hgt
      have hlt_L : φ c₁ < L := lt_of_not_ge hgt
      have hev : ∀ᶠ k in atTop, φ c₁ < φ (u k) := (tendsto_order.mp hu_lim).1 (φ c₁) hlt_L
      obtain ⟨k, hk1, hk2⟩ := (hφ_freq₁.and_eventually hev).exists
      exact lt_asymm hk1 hk2
    have hle_L : φ c₂ ≤ L := by
      by_contra hgt
      have hL_lt : L < φ c₂ := lt_of_not_ge hgt
      have hev : ∀ᶠ k in atTop, φ (u k) < φ c₂ := (tendsto_order.mp hu_lim).2 (φ c₂) hL_lt
      obtain ⟨k, hk1, hk2⟩ := (hφ_freq₂.and_eventually hev).exists
      exact lt_asymm hk1 hk2
    have hφ_lt : φ c₁ < φ c₂ := hφ_mono hc₁_mem hc₂_mem (by linarith [hc₁, hc₂])
    linarith
  refine ⟨b, ha0.trans hab, ?_⟩
  exact tendsto_of_le_liminf_of_limsup_le (le_of_eq ha_eq_b.symm) le_rfl hbdd_le hbdd_ge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A sequence `x : ℕ → H` is *variable-metric quasi-Fejér monotone with respect to `C : Set H`
and operator sequence `M : ℕ → H →L[ℝ] H`* if there exists a nonnegative summable sequence `η`
such that for every `z ∈ C`, there exists a nonnegative summable sequence `ε` satisfying
`metricNorm (M (k + 1)) (x (k + 1) - z) ^ 2 ≤ (1 + η k) * metricNorm (M k) (x k - z) ^ 2 + ε k`
for all `k`. -/
def IsVariableMetricQuasiFejer (M : ℕ → H →L[ℝ] H) (C : Set H) (x : ℕ → H) : Prop :=
  ∃ η : ℕ → ℝ, (∀ k, 0 ≤ η k) ∧ Summable η ∧
    ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k : ℕ, MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z) ^ 2 ≤
        (1 + η k) * MonotoneOperator.metricNorm (M k) (x k - z) ^ 2 + ε k

/-- Definitional equality for `Optimization.IsVariableMetricQuasiFejer`. -/
theorem isVariableMetricQuasiFejer_def (M : ℕ → H →L[ℝ] H) (C : Set H) (x : ℕ → H) :
    IsVariableMetricQuasiFejer M C x =
      (∃ η : ℕ → ℝ, (∀ k, 0 ≤ η k) ∧ Summable η ∧
        ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
          ∀ k : ℕ, MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z) ^ 2 ≤
            (1 + η k) * MonotoneOperator.metricNorm (M k) (x k - z) ^ 2 + ε k) :=
  rfl

/-- Characterization of `Optimization.IsVariableMetricQuasiFejer`. -/
@[simp, grind =]
theorem isVariableMetricQuasiFejer_iff {M : ℕ → H →L[ℝ] H} {C : Set H} {x : ℕ → H} :
    IsVariableMetricQuasiFejer M C x ↔
      ∃ η : ℕ → ℝ, (∀ k, 0 ≤ η k) ∧ Summable η ∧
        ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
          ∀ k : ℕ, MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z) ^ 2 ≤
            (1 + η k) * MonotoneOperator.metricNorm (M k) (x k - z) ^ 2 + ε k :=
  Iff.rfl

/-- Antitonicity of `Optimization.IsVariableMetricQuasiFejer` in the target set. -/
theorem IsVariableMetricQuasiFejer.mono {M : ℕ → H →L[ℝ] H} {C C' : Set H} {x : ℕ → H}
    (hsub : C' ⊆ C) (hx : IsVariableMetricQuasiFejer M C x) :
    IsVariableMetricQuasiFejer M C' x := by
  obtain ⟨η, hη0, hη_sum, hrest⟩ := hx
  exact ⟨η, hη0, hη_sum, fun z hz ↦ hrest z (hsub hz)⟩

/-- Every fixed-metric quasi-Fejér monotone sequence wrt `C` is variable-metric quasi-Fejér
monotone with respect to the constant identity metric sequence. -/
theorem isVariableMetricQuasiFejer_id_of_isQuasiFejerMonotone {C : Set H} {x : ℕ → H}
    (hx : IsQuasiFejerMonotone C x) :
    IsVariableMetricQuasiFejer (fun _ ↦ ContinuousLinearMap.id ℝ H) C x := by
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun z hz ↦ ?_⟩
  obtain ⟨ε, hε0, hε_sum, hrec⟩ := hx z hz
  refine ⟨ε, hε0, hε_sum, fun k ↦ ?_⟩
  simpa only [MonotoneOperator.metricNorm_def, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), add_zero, one_mul] using hrec k

/-- Sufficient criterion for `IsVariableMetricQuasiFejer`: if `0 ≤ ⟪u, M k u⟫_ℝ`,
`⟪u, M (k + 1) u⟫_ℝ ≤ (1 + η k) * ⟪u, M k u⟫_ℝ` with `0 ≤ η k` and `Summable η`, and for every
`z ∈ C` there is a nonnegative summable `ε` such that
`metricNorm (M k) (x (k + 1) - z) ^ 2 ≤ metricNorm (M k) (x k - z) ^ 2 + ε k`, then
`IsVariableMetricQuasiFejer M C x`. -/
theorem isVariableMetricQuasiFejer_of_step_le {M : ℕ → H →L[ℝ] H} {C : Set H} {x : ℕ → H}
    {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (hNonneg : ∀ k u, 0 ≤ ⟪u, M k u⟫_ℝ)
    (hQuasi : ∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ (1 + η k) * ⟪u, M k u⟫_ℝ)
    (hstep : ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k : ℕ, MonotoneOperator.metricNorm (M k) (x (k + 1) - z) ^ 2 ≤
        MonotoneOperator.metricNorm (M k) (x k - z) ^ 2 + ε k) :
    IsVariableMetricQuasiFejer M C x := by
  refine ⟨η, hη0, hη_sum, fun z hz ↦ ?_⟩
  obtain ⟨ε, hε0, hε_sum, hrec⟩ := hstep z hz
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hη_sum.tendsto_atTop_zero 1 zero_lt_one
  let B₀ : ℝ := (range (K + 1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ K)⟩ (fun k ↦ 1 + η k)
  let B : ℝ := max B₀ 2
  have hB : ∀ k, 1 + η k ≤ B := fun k ↦ by
    by_cases hk : k ≤ K
    · exact (Finset.le_sup' (fun j ↦ 1 + η j)
        (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hdist := hK k (Nat.le_of_not_ge hk)
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      exact le_trans (by linarith) (le_max_right _ _)
  have hε'_nn : ∀ k, 0 ≤ (1 + η k) * ε k := fun k ↦ mul_nonneg (by linarith [hη0 k]) (hε0 k)
  have hε'_sum : Summable (fun k ↦ (1 + η k) * ε k) :=
    Summable.of_nonneg_of_le hε'_nn (fun k ↦ mul_le_mul_of_nonneg_right (hB k) (hε0 k))
      (hε_sum.mul_left B)
  refine ⟨fun k ↦ (1 + η k) * ε k, hε'_nn, hε'_sum, fun k ↦ ?_⟩
  have hsq1 : MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z) ^ 2 =
      ⟪x (k + 1) - z, M (k + 1) (x (k + 1) - z)⟫_ℝ := Real.sq_sqrt (hNonneg (k + 1) _)
  have hsq0 : MonotoneOperator.metricNorm (M k) (x (k + 1) - z) ^ 2 =
      ⟪x (k + 1) - z, M k (x (k + 1) - z)⟫_ℝ := Real.sq_sqrt (hNonneg k _)
  calc MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z) ^ 2
      = ⟪x (k + 1) - z, M (k + 1) (x (k + 1) - z)⟫_ℝ := hsq1
    _ ≤ (1 + η k) * ⟪x (k + 1) - z, M k (x (k + 1) - z)⟫_ℝ := hQuasi k _
    _ = (1 + η k) * MonotoneOperator.metricNorm (M k) (x (k + 1) - z) ^ 2 := by rw [hsq0]
    _ ≤ (1 + η k) * (MonotoneOperator.metricNorm (M k) (x k - z) ^ 2 + ε k) :=
        mul_le_mul_of_nonneg_left (hrec k) (by linarith [hη0 k])
    _ = (1 + η k) * MonotoneOperator.metricNorm (M k) (x k - z) ^ 2 + (1 + η k) * ε k := by ring

/-- **General-gauge variable-metric quasi-Fejér convergence of anchor norms**: for any strictly
increasing nonnegative coercive gauge `φ : [0, ∞) → [0, ∞)` (`Tendsto φ atTop atTop`), if for
every `z ∈ C` there exist nonnegative summable `η, ε : ℕ → ℝ` with
`φ (metricNorm (M (k + 1)) (x (k + 1) - z)) ≤ (1 + η k) * φ (metricNorm (M k) (x k - z)) + ε k`,
then `metricNorm (M k) (x k - z)` converges in `[0, ∞)` for every `z ∈ C`. -/
theorem exists_tendsto_metricNorm_sub_of_gauge_quasiFejer {M : ℕ → H →L[ℝ] H} {C : Set H}
    {x : ℕ → H} {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_top : Tendsto φ atTop atTop)
    (hrec : ∀ z ∈ C, ∃ η ε : ℕ → ℝ, (∀ k, 0 ≤ η k) ∧ Summable η ∧ (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k : ℕ, φ (MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z)) ≤
        (1 + η k) * φ (MonotoneOperator.metricNorm (M k) (x k - z)) + ε k)
    {z : H} (hz : z ∈ C) :
    ∃ l ≥ 0, Tendsto (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - z)) atTop (𝓝 l) := by
  obtain ⟨η, ε, hη0, hη_sum, hε0, hε_sum, hstep⟩ := hrec z hz
  obtain ⟨L, _, hL⟩ := robbins_siegmund_exists_tendsto
    (u := fun k ↦ φ (MonotoneOperator.metricNorm (M k) (x k - z)))
    (α := η) (b := fun _ ↦ 0) (ε := ε)
    (fun k ↦ hφ_nonneg _ (MonotoneOperator.metricNorm_nonneg _ _))
    hη0 (fun _ ↦ le_rfl) hε0
    (fun k ↦ by simpa only [sub_zero] using hstep k)
    hη_sum hε_sum
  exact exists_tendsto_of_tendsto_strictMonoOn hφ_mono hφ_top
    (fun k ↦ MonotoneOperator.metricNorm_nonneg _ _) hL

/-- Boundedness of a sequence satisfying a general-gauge variable-metric quasi-Fejér recurrence
with respect to a nonempty set `C` and uniformly coercive (`0 < σ`) metrics `(M k)`. -/
theorem isBounded_of_gauge_quasiFejer {M : ℕ → H →L[ℝ] H} {C : Set H} (hC : C.Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (hLower : ∀ k u, σ * ‖u‖ ^ 2 ≤ ⟪u, M k u⟫_ℝ)
    {x : ℕ → H} {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_top : Tendsto φ atTop atTop)
    (hrec : ∀ z ∈ C, ∃ η ε : ℕ → ℝ, (∀ k, 0 ≤ η k) ∧ Summable η ∧ (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k : ℕ, φ (MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z)) ≤
        (1 + η k) * φ (MonotoneOperator.metricNorm (M k) (x k - z)) + ε k) :
    Bornology.IsBounded (range x) :=
  isBounded_of_forall_tendsto_metricNorm_sub hC hσ hLower fun _ hz ↦
    let ⟨l, _, hl⟩ :=
      exists_tendsto_metricNorm_sub_of_gauge_quasiFejer hφ_mono hφ_nonneg hφ_top hrec hz
    ⟨l, hl⟩

/-- **General-gauge variable-metric Opial weak convergence theorem**: combining Vigier
quasi-decreasing operator convergence, general-gauge quasi-Fejér convergence, and Opial's criterion,
if `weakSeqClusterSet x ⊆ C` then `x` converges weakly to a unique point in `C`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_gauge_quasiFejer [CompleteSpace H]
    {M : ℕ → H →L[ℝ] H} {C : Set H} (hC : C.Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (hSymm : ∀ k, (M k).toLinearMap.IsSymmetric)
    (hLower : ∀ k u, σ * ‖u‖ ^ 2 ≤ ⟪u, M k u⟫_ℝ)
    {ηM : ℕ → ℝ} (hηM0 : ∀ k, 0 ≤ ηM k) (hηM_sum : Summable ηM)
    (hQuasi : ∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ (1 + ηM k) * ⟪u, M k u⟫_ℝ)
    {x : ℕ → H} {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_top : Tendsto φ atTop atTop)
    (hrec : ∀ z ∈ C, ∃ η ε : ℕ → ℝ, (∀ k, 0 ≤ η k) ∧ Summable η ∧ (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k : ℕ, φ (MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z)) ≤
        (1 + η k) * φ (MonotoneOperator.metricNorm (M k) (x k - z)) + ε k)
    (hsub : weakSeqClusterSet x ⊆ C) :
    ∃! xStar : H, xStar ∈ C ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨MInf, ⟨hM_lim, -⟩, -⟩ :=
    existsUnique_sotLimit_of_quasiAntitone_inner hσ.le hηM0 hηM_sum hSymm hLower hQuasi
  exact existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_metricNorm_sub
    hC hσ hSymm hLower hM_lim
    (fun _ hz ↦ let ⟨l, _, hl⟩ :=
      exists_tendsto_metricNorm_sub_of_gauge_quasiFejer hφ_mono hφ_nonneg hφ_top hrec hz; ⟨l, hl⟩)
    hsub

/-- Weak convergence equivalence `(∃ xStar ∈ C, x_k ⇀ xStar) ↔ weakSeqClusterSet x ⊆ C` under a
general-gauge variable-metric quasi-Fejér recurrence and quasi-decreasing metrics `(M k)`. -/
theorem exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset_of_gauge_quasiFejer
    [CompleteSpace H] {M : ℕ → H →L[ℝ] H} {C : Set H} (hC : C.Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (hSymm : ∀ k, (M k).toLinearMap.IsSymmetric)
    (hLower : ∀ k u, σ * ‖u‖ ^ 2 ≤ ⟪u, M k u⟫_ℝ)
    {ηM : ℕ → ℝ} (hηM0 : ∀ k, 0 ≤ ηM k) (hηM_sum : Summable ηM)
    (hQuasi : ∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ (1 + ηM k) * ⟪u, M k u⟫_ℝ)
    {x : ℕ → H} {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_top : Tendsto φ atTop atTop)
    (hrec : ∀ z ∈ C, ∃ η ε : ℕ → ℝ, (∀ k, 0 ≤ η k) ∧ Summable η ∧ (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k : ℕ, φ (MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z)) ≤
        (1 + η k) * φ (MonotoneOperator.metricNorm (M k) (x k - z)) + ε k) :
    (∃ xStar ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ↔
      weakSeqClusterSet x ⊆ C := by
  obtain ⟨MInf, ⟨hM_lim, -⟩, -⟩ :=
    existsUnique_sotLimit_of_quasiAntitone_inner hσ.le hηM0 hηM_sum hSymm hLower hQuasi
  exact exists_mem_and_tendsto_toWeakSpace_iff_weakSeqClusterSet_subset_of_variableMetric
    hC hσ hSymm hLower hM_lim
    (fun _ hz ↦ let ⟨l, _, hl⟩ :=
      exists_tendsto_metricNorm_sub_of_gauge_quasiFejer hφ_mono hφ_nonneg hφ_top hrec hz; ⟨l, hl⟩)

private lemma strictMonoOn_sq_ici : StrictMonoOn (fun t : ℝ ↦ t ^ 2) (Set.Ici 0) :=
  fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha two_ne_zero

private lemma tendsto_sq_atTop : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
  tendsto_pow_atTop two_ne_zero

/-- For every anchor `z ∈ C` of a variable-metric quasi-Fejér monotone sequence,
`MonotoneOperator.metricNorm (M k) (x k - z)` converges to a nonnegative real limit. -/
theorem IsVariableMetricQuasiFejer.exists_tendsto_metricNorm_sub {M : ℕ → H →L[ℝ] H} {C : Set H}
    {x : ℕ → H} (hx : IsVariableMetricQuasiFejer M C x) {z : H} (hz : z ∈ C) :
    ∃ l ≥ 0, Tendsto (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - z)) atTop (𝓝 l) := by
  obtain ⟨η, hη0, hη_sum, hrest⟩ := hx
  exact exists_tendsto_metricNorm_sub_of_gauge_quasiFejer
    strictMonoOn_sq_ici (fun t _ ↦ sq_nonneg t) tendsto_sq_atTop
    (fun w hw ↦ let ⟨ε, hε0, hε_sum, hstep⟩ := hrest w hw
      ⟨η, ε, hη0, hη_sum, hε0, hε_sum, hstep⟩) hz

/-- Boundedness of any variable-metric quasi-Fejér monotone sequence wrt a nonempty set `C`
under uniformly coercive (`0 < σ`) metrics `(M k)`. -/
theorem IsVariableMetricQuasiFejer.isBounded_range {M : ℕ → H →L[ℝ] H} {C : Set H} {x : ℕ → H}
    (hx : IsVariableMetricQuasiFejer M C x) (hC : C.Nonempty) {σ : ℝ} (hσ : 0 < σ)
    (hLower : ∀ k u, σ * ‖u‖ ^ 2 ≤ ⟪u, M k u⟫_ℝ) :
    Bornology.IsBounded (range x) :=
  isBounded_of_forall_tendsto_metricNorm_sub hC hσ hLower fun _ hz ↦
    let ⟨l, _, hl⟩ := hx.exists_tendsto_metricNorm_sub hz; ⟨l, hl⟩

/-- Weak convergence characterization for `IsVariableMetricQuasiFejer`: under symmetric,
`σ`-coercive (`0 < σ`), quasi-decreasing metrics `(M k)`, `x` converges weakly to a point in `C`
if and only if `weakSeqClusterSet x ⊆ C`. -/
theorem IsVariableMetricQuasiFejer.exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset
    [CompleteSpace H] {M : ℕ → H →L[ℝ] H} {C : Set H} (hC : C.Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (hSymm : ∀ k, (M k).toLinearMap.IsSymmetric)
    (hLower : ∀ k u, σ * ‖u‖ ^ 2 ≤ ⟪u, M k u⟫_ℝ)
    {ηM : ℕ → ℝ} (hηM0 : ∀ k, 0 ≤ ηM k) (hηM_sum : Summable ηM)
    (hQuasi : ∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ (1 + ηM k) * ⟪u, M k u⟫_ℝ)
    {x : ℕ → H} (hx : IsVariableMetricQuasiFejer M C x) :
    (∃ xStar ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ↔
      weakSeqClusterSet x ⊆ C := by
  obtain ⟨η, hη0, hη_sum, hrest⟩ := hx
  exact exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset_of_gauge_quasiFejer
    hC hσ hSymm hLower hηM0 hηM_sum hQuasi
    strictMonoOn_sq_ici (fun t _ ↦ sq_nonneg t) tendsto_sq_atTop
    fun w hw ↦ let ⟨ε, hε0, hε_sum, hstep⟩ := hrest w hw
      ⟨η, ε, hη0, hη_sum, hε0, hε_sum, hstep⟩

/-- **Uniform variable-metric set-distance convergence**: if `C` is nonempty and for all `z ∈ C`
and `k` we have `metricNorm (M (k + 1)) (x (k + 1) - z) ^ 2 ≤ (1 + η k) * metricNorm (M k)
(x k - z) ^ 2 + ε k` with `z`-uniform nonnegative summable `η, ε`, then
`MonotoneOperator.metricInfDist (M k) (x k) C` converges to a nonnegative real limit. -/
theorem exists_tendsto_metricInfDist_of_sq_le {M : ℕ → H →L[ℝ] H} {C : Set H}
    (hC : C.Nonempty) {x : ℕ → H} {η ε : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (hε0 : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hle : ∀ z ∈ C, ∀ k : ℕ, MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z) ^ 2 ≤
      (1 + η k) * MonotoneOperator.metricNorm (M k) (x k - z) ^ 2 + ε k) :
    ∃ l ≥ 0, Tendsto (fun k ↦ MonotoneOperator.metricInfDist (M k) (x k) C) atTop (𝓝 l) := by
  have hstep : ∀ k : ℕ, MonotoneOperator.metricInfDist (M (k + 1)) (x (k + 1)) C ^ 2 ≤
      (1 + η k) * MonotoneOperator.metricInfDist (M k) (x k) C ^ 2 + ε k := fun k ↦ by
    refine le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_
    set d := MonotoneOperator.metricInfDist (M k) (x k) C
    have hd_nn : 0 ≤ d := MonotoneOperator.metricInfDist_nonneg (M k) (x k) C
    have hη_pos : 0 < 1 + η k := by linarith [hη0 k]
    set δ : ℝ := min 1 (δ₀ / (2 * (1 + η k) * (2 * d + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hδ₀ (by positivity))
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hδ_le_div : δ ≤ δ₀ / (2 * (1 + η k) * (2 * d + 1)) := min_le_right _ _
    have hlt_sInf : sInf (MonotoneOperator.metricNorm (M k) '' ((x k - ·) '' C)) < d + δ :=
      lt_add_of_pos_right d hδ_pos
    have hbdd_s : BddBelow (MonotoneOperator.metricNorm (M k) '' ((x k - ·) '' C)) :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ MonotoneOperator.metricNorm_nonneg _ _⟩
    have hne_s : (MonotoneOperator.metricNorm (M k) '' ((x k - ·) '' C)).Nonempty :=
      (hC.image _).image _
    obtain ⟨_, ⟨_, ⟨z, hzC, rfl⟩, rfl⟩, hxz⟩ := (csInf_lt_iff hbdd_s hne_s).mp hlt_sInf
    have h1 : MonotoneOperator.metricInfDist (M (k + 1)) (x (k + 1)) C ^ 2 ≤
        MonotoneOperator.metricNorm (M (k + 1)) (x (k + 1) - z) ^ 2 :=
      pow_le_pow_left₀ (MonotoneOperator.metricInfDist_nonneg _ _ _)
        (MonotoneOperator.metricInfDist_le_metricNorm (M (k + 1)) hzC) 2
    have h2 : MonotoneOperator.metricNorm (M k) (x k - z) ^ 2 ≤ (d + δ) ^ 2 :=
      pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg _ _) hxz.le 2
    have hδ_quad : (1 + η k) * (2 * d * δ + δ ^ 2) < δ₀ := by
      have hsq_le : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hδ_pos.le hδ_le_one
      have hcomb : 2 * d * δ + δ ^ 2 ≤ (2 * d + 1) * δ := by linarith
      have hprod : (1 + η k) * ((2 * d + 1) * δ) ≤ δ₀ / 2 := by
        calc (1 + η k) * ((2 * d + 1) * δ)
            ≤ (1 + η k) * ((2 * d + 1) * (δ₀ / (2 * (1 + η k) * (2 * d + 1)))) := by gcongr
          _ = δ₀ / 2 := by
              have hne1 : 1 + η k ≠ 0 := hη_pos.ne'
              have hne2 : 2 * d + 1 ≠ 0 := by positivity
              field_simp
      calc (1 + η k) * (2 * d * δ + δ ^ 2)
          ≤ (1 + η k) * ((2 * d + 1) * δ) := mul_le_mul_of_nonneg_left hcomb hη_pos.le
        _ ≤ δ₀ / 2 := hprod
        _ < δ₀ := half_lt_self hδ₀
    have h3 : (1 + η k) * (d + δ) ^ 2 = (1 + η k) * d ^ 2 + (1 + η k) * (2 * d * δ + δ ^ 2) := by
      ring
    linarith [hle z hzC k, mul_le_mul_of_nonneg_left h2 hη_pos.le]
  obtain ⟨l2, _, hl2⟩ := robbins_siegmund_exists_tendsto
    (u := fun k ↦ MonotoneOperator.metricInfDist (M k) (x k) C ^ 2)
    (α := η) (b := fun _ ↦ 0) (ε := ε)
    (fun _ ↦ sq_nonneg _) hη0 (fun _ ↦ le_rfl) hε0
    (fun k ↦ by simpa only [sub_zero] using hstep k) hη_sum hε_sum
  refine ⟨Real.sqrt l2, Real.sqrt_nonneg _, ?_⟩
  have hsqrt := (Real.continuous_sqrt.tendsto l2).comp hl2
  simpa only [Function.comp_def, Real.sqrt_sq (MonotoneOperator.metricInfDist_nonneg _ _ _)]
    using hsqrt

end GaugeQuasiFejer

/-! ### Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

private noncomputable def diagFin2 (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0, b * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma diagFin2_apply_zero (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    diagFin2 a b v 0 = a * v 0 := rfl

private lemma diagFin2_apply_one (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    diagFin2 a b v 1 = b * v 1 := rfl

private lemma inner_diagFin2 (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, diagFin2 a b v⟫_ℝ = a * (u 0 * v 0) + b * (u 1 * v 1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, diagFin2_apply_zero, diagFin2_apply_one]
  ring

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma isMetricOperator_diagFin2 {a b σ C : ℝ} (hσ : 0 < σ)
    (hσa : σ ≤ a) (hσb : σ ≤ b) (haC : a ≤ C) (hbC : b ≤ C) :
    MonotoneOperator.IsMetricOperator (diagFin2 a b) σ C := by
  refine ⟨fun u v ↦ ?_, hσ, fun v ↦ ?_, fun v ↦ ?_⟩
  · change ⟪diagFin2 a b u, v⟫_ℝ = ⟪u, diagFin2 a b v⟫_ℝ
    rw [real_inner_comm v (diagFin2 a b u), inner_diagFin2, inner_diagFin2]
    ring
  · rw [norm_sq_fin2, inner_diagFin2]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · rw [norm_sq_fin2, inner_diagFin2]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- **Positive anisotropic witness on `EuclideanSpace ℝ (Fin 2)`**:
`M k = diag(2 - 2⁻ᵏ, 3 + 3⁻ᵏ)` consists of `(1, 4)`-metric operators, is not Loewner-antitone,
satisfies `⟪u, M (k + 1) u⟫_ℝ ≤ (1 + 2⁻⁽ᵏ⁺¹⁾) * ⟪u, M k u⟫_ℝ`, and converges strongly to
`diag(2, 3)`. Moreover, `x 0 = (0, 1/2)`, `x (k + 1) = ((3/4) * 2⁻ᵏ, 0)` is variable-metric
quasi-Fejér monotone wrt `{0}` (with exact step non-increase) yet not Euclidean Fejér monotone. -/
theorem exists_quasiAntitone_isMetricOperator_not_antitone_witness :
    ∃ (M : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (MInf : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (η : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ k, MonotoneOperator.IsMetricOperator (M k) 1 4) ∧
      ¬ (∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ ⟪u, M k u⟫_ℝ) ∧
      (∀ k, 0 ≤ η k) ∧ Summable η ∧
      (∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ (1 + η k) * ⟪u, M k u⟫_ℝ) ∧
      (∀ u, Tendsto (fun k ↦ M k u) atTop (𝓝 (MInf u))) ∧
      IsVariableMetricQuasiFejer M ({0} : Set (EuclideanSpace ℝ (Fin 2))) x ∧
      ¬ Metric.IsFejerMonotone ({0} : Set (EuclideanSpace ℝ (Fin 2))) x := by
  let a : ℕ → ℝ := fun k ↦ 2 - (2⁻¹ : ℝ) ^ k
  let b : ℕ → ℝ := fun k ↦ 3 + (3⁻¹ : ℝ) ^ k
  let M : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ diagFin2 (a k) (b k)
  let MInf : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := diagFin2 2 3
  let η : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ (k + 1)
  let x : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![0, 1 / 2]
    | k + 1 => WithLp.toLp 2 ![(3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k, 0]
  have ha_ge : ∀ k, 1 ≤ a k := fun k ↦ by
    have hpow : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [a]; linarith
  have ha_le : ∀ k, a k ≤ 2 := fun k ↦ by
    have hpow : 0 ≤ (2⁻¹ : ℝ) ^ k := by positivity
    dsimp only [a]; linarith
  have hb_ge : ∀ k, 3 ≤ b k := fun k ↦ by
    have hpow : 0 ≤ (3⁻¹ : ℝ) ^ k := by positivity
    dsimp only [b]; linarith
  have hb_le : ∀ k, b k ≤ 4 := fun k ↦ by
    have hpow : (3⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [b]; linarith
  have hM : ∀ k, MonotoneOperator.IsMetricOperator (M k) 1 4 := fun k ↦
    isMetricOperator_diagFin2 zero_lt_one (ha_ge k) ((by norm_num : (1 : ℝ) ≤ 3).trans (hb_ge k))
      ((ha_le k).trans (by norm_num)) (hb_le k)
  have h_not_anti : ¬ (∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ ⟪u, M k u⟫_ℝ) := by
    intro h
    have h0 := h 0 (WithLp.toLp 2 ![1, 0])
    simp only [M, a, b, inner_diagFin2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_zero] at h0
    norm_num at h0
  have hη0 : ∀ k, 0 ≤ η k := fun k ↦ by dsimp only [η]; positivity
  have hη_sum : Summable η := by
    simpa only [η, pow_succ] using (summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (2⁻¹ : ℝ) < 1)).mul_right (2⁻¹ : ℝ)
  have hQuasi : ∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ (1 + η k) * ⟪u, M k u⟫_ℝ := fun k u ↦ by
    have ha_step : a (k + 1) ≤ (1 + η k) * a k := by
      have hpow_nn : 0 ≤ (2⁻¹ : ℝ) ^ (k + 1) := by positivity
      have ha_diff : a (k + 1) = a k + (2⁻¹ : ℝ) ^ (k + 1) := by
        dsimp only [a]; rw [pow_succ]; ring
      have hmul : (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ (k + 1) * a k :=
        le_mul_of_one_le_right hpow_nn (ha_ge k)
      dsimp only [η]; linarith
    have hb_step : b (k + 1) ≤ (1 + η k) * b k := by
      have hb_anti : b (k + 1) ≤ b k := by
        dsimp only [b]; rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (3⁻¹ : ℝ) ^ k by positivity]
      exact hb_anti.trans (le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 3).trans (hb_ge k))
        (by linarith [hη0 k]))
    rw [inner_diagFin2, inner_diagFin2]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hlim_a : Tendsto a atTop (𝓝 2) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simpa only [a, sub_zero] using tendsto_const_nhds.sub h0
  have hlim_b : Tendsto b atTop (𝓝 3) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)
    simpa only [b, add_zero] using tendsto_const_nhds.add h0
  have hM_lim : ∀ u, Tendsto (fun k ↦ M k u) atTop (𝓝 (MInf u)) := fun u ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun k ↦ ‖M k u - MInf u‖ ^ 2) atTop (𝓝 0) := by
      have hsq_eq : (fun k ↦ ‖M k u - MInf u‖ ^ 2) =
          fun k ↦ ((a k - 2) * u 0) ^ 2 + ((b k - 3) * u 1) ^ 2 := funext fun k ↦ by
        rw [norm_sq_fin2]
        simp only [M, MInf, PiLp.sub_apply, diagFin2_apply_zero, diagFin2_apply_one]
        ring
      rw [hsq_eq]
      have h1 : Tendsto (fun k ↦ ((a k - 2) * u 0) ^ 2) atTop (𝓝 0) := by
        simpa only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using (((hlim_a.sub_const 2).mul_const (u 0)).pow 2)
      have h2 : Tendsto (fun k ↦ ((b k - 3) * u 1) ^ 2) atTop (𝓝 0) := by
        simpa only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using (((hlim_b.sub_const 3).mul_const (u 1)).pow 2)
      simpa only [add_zero] using h1.add h2
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hqf : IsVariableMetricQuasiFejer M ({0} : Set (EuclideanSpace ℝ (Fin 2))) x := by
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun z hz ↦ ?_⟩
    rcases mem_singleton_iff.mp hz with rfl
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun k ↦ ?_⟩
    simp only [sub_zero, add_zero, one_mul, MonotoneOperator.metricNorm_def]
    rw [Real.sq_sqrt ((hM (k + 1)).inner_nonneg _), Real.sq_sqrt ((hM k).inner_nonneg _)]
    rcases k with _ | k
    · simp only [x, M, a, b, inner_diagFin2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_zero]
      norm_num
    · have ha_ge1 : (3 / 2 : ℝ) ≤ a (k + 1) := by
        dsimp only [a]
        have hp : (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 / 2 := by
          rw [pow_succ']
          have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) ≤ 1) (n := k)
          linarith
        linarith
      have hstep : 2 * ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 ≤
          (3 / 2 : ℝ) * ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by
        rw [pow_succ (2⁻¹ : ℝ) k]
        nlinarith [sq_nonneg ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k)]
      simp only [x, M, inner_diagFin2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hL : a (k + 2) * (((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ (k + 1)) *
          ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ (k + 1))) + b (k + 2) * (0 * 0) ≤
          2 * ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 := by
        nlinarith [ha_le (k + 2), sq_nonneg ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ (k + 1))]
      have hR : (3 / 2 : ℝ) * ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 ≤
          a (k + 1) * (((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) * ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k)) +
          b (k + 1) * (0 * 0) := by
        nlinarith [sq_nonneg ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k)]
      exact hL.trans (hstep.trans hR)
  have h_not_fejer : ¬ Metric.IsFejerMonotone ({0} : Set (EuclideanSpace ℝ (Fin 2))) x := by
    intro hf
    have h0 := hf 0 (mem_singleton 0) 0
    have hsq : dist (x 1) 0 ^ 2 ≤ dist (x 0) 0 ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h0 2
    simp only [dist_eq_norm, sub_zero, norm_sq_fin2, x, pow_zero, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsq
    norm_num at hsq
  exact ⟨M, MInf, η, x, hM, h_not_anti, hη0, hη_sum, hQuasi, hM_lim, hqf, h_not_fejer⟩

/-- **Alternating sharpness witness on `EuclideanSpace ℝ (Fin 2)`**:
`M k = diag(1, 2)` for even `k` and `diag(2, 1)` for odd `k` satisfies `IsMetricOperator (M k) 1 2`
for every `k`, fails the quasi-decreasing condition for every nonnegative summable `η`, fails
pointwise/SOT convergence, and fails convergence of `metricNorm (M k) (x k - 0)` even along the
constant sequence `x k = (1, 0)`. -/
theorem exists_alternating_isMetricOperator_not_sot_convergent_witness :
    ∃ (M : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ k, MonotoneOperator.IsMetricOperator (M k) 1 2) ∧
      (∀ η : ℕ → ℝ, (∀ k, 0 ≤ η k) → Summable η →
        ¬ ∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ (1 + η k) * ⟪u, M k u⟫_ℝ) ∧
      (¬ ∃ MInf : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        ∀ u, Tendsto (fun k ↦ M k u) atTop (𝓝 (MInf u))) ∧
      (∀ k, x k = WithLp.toLp 2 ![1, 0]) ∧
      ¬ ∃ l : ℝ, Tendsto (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - 0)) atTop (𝓝 l) := by
  let M : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if Even k then diagFin2 1 2 else diagFin2 2 1
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e0
  have hM : ∀ k, MonotoneOperator.IsMetricOperator (M k) 1 2 := fun k ↦ by
    dsimp only [M]; split_ifs
    · exact isMetricOperator_diagFin2 zero_lt_one le_rfl (by norm_num) (by norm_num) le_rfl
    · exact isMetricOperator_diagFin2 zero_lt_one (by norm_num) le_rfl le_rfl (by norm_num)
  have hMe0_even : ∀ m, M (2 * m) e0 = e0 := fun m ↦ by
    ext i
    have hev : Even (2 * m) := ⟨m, by ring⟩
    simp only [M, hev, ↓reduceIte]
    fin_cases i <;> simp [diagFin2_apply_zero, diagFin2_apply_one, e0]
  have hMe0_odd : ∀ m, M (2 * m + 1) e0 = (2 : ℝ) • e0 := fun m ↦ by
    ext i
    have hodd : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
    simp only [M, hodd, ↓reduceIte]
    fin_cases i <;> simp [diagFin2_apply_zero, diagFin2_apply_one, e0]
  have h_not_quasi : ∀ η : ℕ → ℝ, (∀ k, 0 ≤ η k) → Summable η →
      ¬ ∀ k u, ⟪u, M (k + 1) u⟫_ℝ ≤ (1 + η k) * ⟪u, M k u⟫_ℝ := by
    intro η _ hη_sum hq
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hη_sum.tendsto_atTop_zero 1 zero_lt_one
    have hstep := hq (2 * K) e0
    have hev : Even (2 * K) := ⟨K, by ring⟩
    have hodd : ¬ Even (2 * K + 1) := by rintro ⟨r, hr⟩; omega
    simp only [M, hev, hodd, ↓reduceIte, inner_diagFin2, e0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hstep
    have hdist := hK (2 * K) (by omega)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith
  have hφe : StrictMono (fun m : ℕ ↦ 2 * m) := fun _ _ hab ↦
    Nat.mul_lt_mul_of_pos_left hab two_pos
  have hφo : StrictMono (fun m : ℕ ↦ 2 * m + 1) := fun _ _ hab ↦
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab two_pos) 1
  have h_not_sot : ¬ ∃ MInf : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ u, Tendsto (fun k ↦ M k u) atTop (𝓝 (MInf u)) := by
    rintro ⟨MInf, hlim⟩
    have h1 := (hlim e0).comp hφe.tendsto_atTop
    have h2 := (hlim e0).comp hφo.tendsto_atTop
    have h1' : Tendsto (fun _ : ℕ ↦ e0) atTop (𝓝 (MInf e0)) :=
      h1.congr fun m ↦ hMe0_even m
    have h2' : Tendsto (fun _ : ℕ ↦ (2 : ℝ) • e0) atTop (𝓝 (MInf e0)) :=
      h2.congr fun m ↦ hMe0_odd m
    have heq : e0 = (2 : ℝ) • e0 :=
      (tendsto_nhds_unique tendsto_const_nhds h1').trans
        (tendsto_nhds_unique h2' tendsto_const_nhds)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [e0] at h0
  have h_not_norm : ¬ ∃ l : ℝ,
      Tendsto (fun k ↦ MonotoneOperator.metricNorm (M k) (x k - 0)) atTop (𝓝 l) := by
    rintro ⟨l, hl⟩
    have h1 := hl.comp hφe.tendsto_atTop
    have h2 := hl.comp hφo.tendsto_atTop
    have hev_val : ∀ m, MonotoneOperator.metricNorm (M (2 * m)) (x (2 * m) - 0) = 1 := fun m ↦ by
      have hev : Even (2 * m) := ⟨m, by ring⟩
      simp [MonotoneOperator.metricNorm_def, x, M, hev, inner_diagFin2, e0]
    have hodd_val : ∀ m, MonotoneOperator.metricNorm (M (2 * m + 1)) (x (2 * m + 1) - 0) =
        Real.sqrt 2 := fun m ↦ by
      have hodd : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
      simp [MonotoneOperator.metricNorm_def, x, M, hodd, inner_diagFin2, e0]
    have hl1 : l = 1 := tendsto_nhds_unique (h1.congr hev_val) tendsto_const_nhds
    have hl2 : l = Real.sqrt 2 := tendsto_nhds_unique (h2.congr hodd_val) tendsto_const_nhds
    have hsq : (1 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by rw [← hl1, ← hl2]
    norm_num at hsq
  exact ⟨M, x, hM, h_not_quasi, h_not_sot, fun _ ↦ rfl, h_not_norm⟩

private noncomputable def rankOneSelf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u : H) : H →L[ℝ] H :=
  (innerSL ℝ u).smulRight u

private lemma rankOneSelf_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : rankOneSelf u v = ⟪u, v⟫_ℝ • u := rfl

private lemma inner_rankOneSelf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v w : H) : ⟪v, rankOneSelf u w⟫_ℝ = ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ := by
  rw [rankOneSelf_apply, real_inner_smul_right, real_inner_comm v u, mul_comm]

private lemma isSymmetric_rankOneSelf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) : (rankOneSelf u).toLinearMap.IsSymmetric := fun v w ↦ by
  change ⟪rankOneSelf u v, w⟫_ℝ = ⟪v, rankOneSelf u w⟫_ℝ
  rw [real_inner_comm w (rankOneSelf u v), inner_rankOneSelf, inner_rankOneSelf, mul_comm]

private lemma isSymmetric_id_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (ContinuousLinearMap.id ℝ H).toLinearMap.IsSymmetric := fun _ _ ↦ rfl

private lemma isSymmetric_add_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : H →L[ℝ] H} (hA : A.toLinearMap.IsSymmetric) (hB : B.toLinearMap.IsSymmetric) :
    (A + B).toLinearMap.IsSymmetric := fun v w ↦ by
  change ⟪(A + B) v, w⟫_ℝ = ⟪v, (A + B) w⟫_ℝ
  simp only [add_apply, inner_add_left, inner_add_right]
  have ha := hA v w
  have hb := hB v w
  change ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ at ha
  change ⟪B v, w⟫_ℝ = ⟪v, B w⟫_ℝ at hb
  linarith

private lemma isSymmetric_smul_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) {A : H →L[ℝ] H} (hA : A.toLinearMap.IsSymmetric) :
    (c • A).toLinearMap.IsSymmetric := fun v w ↦ by
  change ⟪(c • A) v, w⟫_ℝ = ⟪v, (c • A) w⟫_ℝ
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  have ha := hA v w
  change ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ at ha
  rw [ha]

private lemma lpSingle_inner_self (n : ℕ) :
    ⟪(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      lp.single 2 n (1 : ℝ)⟫_ℝ = 1 := by
  rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_same, real_inner_self_eq_norm_sq]
  norm_num

private lemma lpSingle_inner_ne {m n : ℕ} (h : m ≠ n) :
    ⟪(lp.single 2 m (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      lp.single 2 n (1 : ℝ)⟫_ℝ = 0 := by
  rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne h, inner_zero_right]

private lemma tendsto_lp_apply_zero (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun n : ℕ ↦ y n) atTop (𝓝 0) := by
  have hsum : Summable fun n : ℕ ↦ (y n) ^ 2 := by
    have hs := lp.summable_inner (𝕜 := ℝ) y y
    simpa [RCLike.inner_apply, sq] using hs
  have hzero_sq : Tendsto (fun n : ℕ ↦ (y n) ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hnorm := (Real.continuous_sqrt.tendsto 0).comp hzero_sq
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hnorm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hnorm)

private lemma tendsto_lpSingle_toWeakSpace_zero :
    Tendsto (fun n : ℕ ↦
      toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ))) atTop (𝓝 0) := by
  rw [← map_zero (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm f
  have heq : (fun n : ℕ ↦ f (lp.single 2 n (1 : ℝ))) = fun n : ℕ ↦ y n := funext fun n ↦ by
    have hf := InnerProductSpace.toDual_symm_apply (y := f) (x := lp.single 2 n (1 : ℝ))
    rw [← hf, lp.inner_single_right]
    simp [y]
  rw [heq, map_zero]
  exact tendsto_lp_apply_zero y

/-- **Sharpness of SOT metric convergence for variable-metric Opial uniqueness (`ℓ²(ℕ)`)**:
without pointwise convergence of `(M k)`, there exist uniformly `(1, 11)`-metric operators `M k`
and a sequence `x` on `lp (fun _ : ℕ ↦ ℝ) 2` that is variable-metric Fejér monotone wrt
`C = {0, e₀}` (with `η = 0`, `ε = 0`, and constant metric distances `√6` and `√10`) yet admits
two distinct weak sequential cluster points `0 ≠ e₀` in `C`. -/
theorem exists_isVariableMetricQuasiFejer_nonunique_weakCluster_without_sotLimit :
    ∃ (M : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (C : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
      (z₁ z₂ : lp (fun _ : ℕ ↦ ℝ) 2),
      (∀ k, MonotoneOperator.IsMetricOperator (M k) 1 11) ∧
      IsVariableMetricQuasiFejer M C x ∧
      z₁ ∈ C ∧ z₂ ∈ C ∧ z₁ ∈ weakSeqClusterSet x ∧ z₂ ∈ weakSeqClusterSet x ∧ z₁ ≠ z₂ := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  let M : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦
    if Even k then
      ContinuousLinearMap.id ℝ _ + (1 / 2 : ℝ) • rankOneSelf (e (k + 2)) +
        (3 : ℝ) • rankOneSelf (e 0)
    else
      ContinuousLinearMap.id ℝ _ + rankOneSelf (e 0 - (3 : ℝ) • e (k + 2))
  let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦
    if Even k then (2 : ℝ) • e (k + 2) else e 0 + e (k + 2)
  let C : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {0, e 0}
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
    have hsq : ‖e n‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact lpSingle_inner_self n
    nlinarith [norm_nonneg (e n)]
  have hM : ∀ k, MonotoneOperator.IsMetricOperator (M k) 1 11 := fun k ↦ by
    dsimp only [M]; split_ifs
    · have hsymm :
          (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) +
            (1 / 2 : ℝ) • rankOneSelf (e (k + 2)) +
            (3 : ℝ) • rankOneSelf (e 0)).toLinearMap.IsSymmetric :=
        isSymmetric_add_clm
          (isSymmetric_add_clm isSymmetric_id_clm
            (isSymmetric_smul_clm (1 / 2 : ℝ) (isSymmetric_rankOneSelf (e (k + 2)))))
          (isSymmetric_smul_clm (3 : ℝ) (isSymmetric_rankOneSelf (e 0)))
      refine ⟨hsymm, zero_lt_one, fun w ↦ ?_, fun w ↦ ?_⟩
      · simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, inner_rankOneSelf, one_mul]
        nlinarith [sq_nonneg ⟪e (k + 2), w⟫_ℝ, sq_nonneg ⟪e 0, w⟫_ℝ]
      · simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, inner_rankOneSelf]
        have h1 : ⟪e (k + 2), w⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 := by
          have := abs_real_inner_le_norm (e (k + 2)) w
          rw [he_norm (k + 2), one_mul] at this
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
        have h2 : ⟪e 0, w⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 := by
          have := abs_real_inner_le_norm (e 0) w
          rw [he_norm 0, one_mul] at this
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
        nlinarith [sq_nonneg ‖w‖]
    · let u := e 0 - (3 : ℝ) • e (k + 2)
      have hu_sq : ‖u‖ ^ 2 = 10 := by
        have hne : 0 ≠ k + 2 := by omega
        have h02 : ⟪e 0, e (k + 2)⟫_ℝ = 0 := lpSingle_inner_ne hne
        have h20 : ⟪e (k + 2), e 0⟫_ℝ = 0 := lpSingle_inner_ne hne.symm
        rw [← real_inner_self_eq_norm_sq]
        simp only [u, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, h02, h20, real_inner_self_eq_norm_sq, he_norm, norm_smul,
          Real.norm_ofNat]
        norm_num
      have hsymm :
          (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) +
            rankOneSelf u).toLinearMap.IsSymmetric :=
        isSymmetric_add_clm isSymmetric_id_clm (isSymmetric_rankOneSelf u)
      refine ⟨hsymm, zero_lt_one, fun w ↦ ?_, fun w ↦ ?_⟩
      · simp only [add_apply, ContinuousLinearMap.id_apply, inner_add_right,
          real_inner_self_eq_norm_sq, inner_rankOneSelf, one_mul]
        nlinarith [sq_nonneg ⟪u, w⟫_ℝ]
      · simp only [add_apply, ContinuousLinearMap.id_apply, inner_add_right,
          real_inner_self_eq_norm_sq, inner_rankOneSelf]
        have hcs : ⟪u, w⟫_ℝ ^ 2 ≤ 10 * ‖w‖ ^ 2 := by
          have h := abs_real_inner_le_norm u w
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs, mul_pow, hu_sq] at hsq
          exact hsq
        nlinarith
  have hval0 : ∀ k, ⟪x k - 0, M k (x k - 0)⟫_ℝ = 6 := fun k ↦ by
    have hne : 0 ≠ k + 2 := by omega
    have h02 : ⟪e 0, e (k + 2)⟫_ℝ = 0 := lpSingle_inner_ne hne
    have h20 : ⟪e (k + 2), e 0⟫_ℝ = 0 := lpSingle_inner_ne hne.symm
    dsimp only [M, x]
    split_ifs
    · simp only [sub_zero, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        real_inner_smul_right, inner_rankOneSelf, h02, real_inner_self_eq_norm_sq, he_norm,
        norm_smul, Real.norm_ofNat]
      norm_num
    · simp only [sub_zero, add_apply, ContinuousLinearMap.id_apply, inner_add_left,
        inner_add_right, inner_sub_left, inner_rankOneSelf, real_inner_smul_left, h02, h20,
        real_inner_self_eq_norm_sq, he_norm]
      norm_num
  have hval1 : ∀ k, ⟪x k - e 0, M k (x k - e 0)⟫_ℝ = 10 := fun k ↦ by
    have hne : 0 ≠ k + 2 := by omega
    have h02 : ⟪e 0, e (k + 2)⟫_ℝ = 0 := lpSingle_inner_ne hne
    have h20 : ⟪e (k + 2), e 0⟫_ℝ = 0 := lpSingle_inner_ne hne.symm
    dsimp only [M, x]
    split_ifs
    · simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        inner_rankOneSelf, h02, h20, real_inner_self_eq_norm_sq, he_norm, norm_smul,
        Real.norm_ofNat]
      norm_num
    · rw [add_sub_cancel_left]
      simp only [add_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_sub_left,
        real_inner_smul_left, inner_rankOneSelf, h02, real_inner_self_eq_norm_sq, he_norm]
      norm_num
  have hqf : IsVariableMetricQuasiFejer M C x := by
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun z hz ↦ ?_⟩
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun k ↦ ?_⟩
    simp only [add_zero, one_mul, MonotoneOperator.metricNorm_def]
    rw [Real.sq_sqrt ((hM (k + 1)).inner_nonneg _), Real.sq_sqrt ((hM k).inner_nonneg _)]
    rcases hz with rfl | rfl
    · rw [hval0 (k + 1), hval0 k]
    · rw [hval1 (k + 1), hval1 k]
  have hφ_even : StrictMono (fun m : ℕ ↦ 2 * m) := fun _ _ hab ↦
    Nat.mul_lt_mul_of_pos_left hab two_pos
  have hφ_odd : StrictMono (fun m : ℕ ↦ 2 * m + 1) := fun _ _ hab ↦
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab two_pos) 1
  have hcl0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ weakSeqClusterSet x := by
    refine ⟨fun m ↦ 2 * m, hφ_even, ?_⟩
    have hxeq : (fun m ↦ toWeakSpace ℝ _ (x (2 * m))) =
        fun m ↦ toWeakSpace ℝ _ ((2 : ℝ) • e (2 * m + 2)) := funext fun m ↦ by
      have hev : Even (2 * m) := ⟨m, by ring⟩
      simp only [x, hev, ↓reduceIte]
    have hweak : Tendsto (fun m ↦ toWeakSpace ℝ _ (e (2 * m + 2))) atTop (𝓝 0) :=
      tendsto_lpSingle_toWeakSpace_zero.comp (tendsto_add_atTop_nat 2 |>.comp
        hφ_even.tendsto_atTop)
    have hsmul : Tendsto (fun m ↦ toWeakSpace ℝ _ ((2 : ℝ) • e (2 * m + 2))) atTop
        (𝓝 (toWeakSpace ℝ _ 0)) := by
      simpa only [map_smul, smul_zero, map_zero] using hweak.const_smul (2 : ℝ)
    rw [hxeq]
    exact hsmul
  have hcl1 : e 0 ∈ weakSeqClusterSet x := by
    refine ⟨fun m ↦ 2 * m + 1, hφ_odd, ?_⟩
    have hxeq : (fun m ↦ toWeakSpace ℝ _ (x (2 * m + 1))) =
        fun m ↦ toWeakSpace ℝ _ (e 0 + e (2 * m + 3)) := funext fun m ↦ by
      have hodd : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
      simp only [x, hodd, ↓reduceIte, show 2 * m + 1 + 2 = 2 * m + 3 by omega]
    have hweak : Tendsto (fun m ↦ toWeakSpace ℝ _ (e (2 * m + 3))) atTop (𝓝 0) := by
      have hidx : Tendsto (fun m : ℕ ↦ 2 * m + 3) atTop atTop :=
        (tendsto_add_atTop_nat 2).comp hφ_odd.tendsto_atTop
      exact tendsto_lpSingle_toWeakSpace_zero.comp hidx
    have hadd : Tendsto (fun m ↦ toWeakSpace ℝ _ (e 0 + e (2 * m + 3))) atTop
        (𝓝 (toWeakSpace ℝ _ (e 0))) := by
      simpa only [map_add, add_zero] using tendsto_const_nhds.add hweak
    rw [hxeq]
    exact hadd
  have hne : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ≠ e 0 := fun h ↦ by
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h
    simp [e] at h0
  exact ⟨M, C, x, 0, e 0, hM, hqf, Or.inl rfl, Or.inr rfl, hcl0, hcl1, hne⟩

end Witnesses

end Optimization
