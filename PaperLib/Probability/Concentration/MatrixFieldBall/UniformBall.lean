module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.Concentration.MatrixFieldBall.HessianBound
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Uniform Matrix Bernstein Concentration on Euclidean Balls and Distributed Hessian Similarity

This module establishes:

1. **Uniform Matrix Bernstein concentration on closed Euclidean balls**
   (`ProbabilityTheory.probReal_sup_closedBall_empMatrix_sub_mean_ge_le`,
   `ProbabilityTheory.probReal_forall_closedBall_empMatrix_sub_mean_le_ge`): volumetric
   $\varepsilon$-net discretization of `Metric.closedBall x₀ R` coupled with intrinsic-dimension
   Matrix Bernstein inequalities for i.i.d. symmetric `L_H`-Lipschitz matrix fields bounded by `B`.
2. **Distributed empirical Hessian statistical similarity**
   (`ProbabilityTheory.probReal_forall_worker_closedBall_hessian_similarity_ge`): simultaneous
   high-probability operator-norm closeness of all `m` workers' local empirical Hessians to the
   global empirical Hessian uniformly over `Metric.closedBall x₀ R` for i.i.d. convex
   `L₀`-Lipschitz `L`-Hessian-Lipschitz losses.
3. **Concrete `Fin 2` non-vacuity and sharpness witnesses**: nontrivial Rademacher matrix-field ball
   witness, necessity of `iIndepFun` via identical-copy counterexample, and a non-quadratic
   $C^{2,1}$ Bernoulli-weighted distributed Hessian similarity witness.

## Main declarations

* `ProbabilityTheory.probReal_sup_closedBall_empMatrix_sub_mean_ge_le`,
  `ProbabilityTheory.probReal_forall_closedBall_empMatrix_sub_mean_le_ge`,
  `ProbabilityTheory.probReal_forall_worker_closedBall_hessian_similarity_ge`.
* `ProbabilityTheory.exists_nontrivial_closedBall_empMatrix_witness_fin_two`,
  `ProbabilityTheory.not_closedBall_empMatrix_bound_of_dependent_fin_two`,
  `ProbabilityTheory.exists_nontrivial_worker_closedBall_hessian_similarity_witness_fin_two`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace ProbabilityTheory

section MatrixBallConcentration

private lemma norm_inv_nat_smul_sum_le_mat {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {u : Fin n → F} {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i : Fin n, ‖u i‖ ≤ C) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, u i‖ ≤ C := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  by_cases hn : n = 0
  · subst hn; simpa using hC
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, u i‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hu i) (inv_nonneg.mpr hn_pos.le)
      _ = C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma isSymm_integral_mat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {f : Ω → Matrix (Fin d) (Fin d) ℝ} (hf_int : Integrable f μ)
    (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) :
    (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ
  rw [hT]
  exact integral_congr_ae hf_symm

private lemma integral_mono_loewner_mat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {f g : Ω → Matrix (Fin d) (Fin d) ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ ω, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ ω, (g ω - f ω).PosSemidef := fun ω ↦ Matrix.le_iff.mp (hfg ω)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_integral_mat (hg.sub hf)
      (Eventually.of_forall fun ω ↦ Matrix.isHermitian_iff_isSymm.mp (hpsd ω).1))) fun v ↦ ?_
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hL : star v ⬝ᵥ (∫ ω, (g ω - f ω) ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ (g ω - f ω) *ᵥ v) ∂μ :=
    (L.integral_comp_comm (hg.sub hf)).symm
  rw [hL]
  exact integral_nonneg fun ω ↦ (hpsd ω).re_dotProduct_nonneg v

private lemma sq_le_sq_smul_one_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) {b : ℝ} (hAb : ‖A‖ ≤ b) :
    A ^ 2 ≤ b ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff]
  have hsym : (b ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - A ^ 2).IsSymm :=
    (Matrix.isSymm_one.smul (b ^ 2)).sub (by rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hA.eq])
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun v ↦ ?_
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have h1 : star v ⬝ᵥ (b ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v = b ^ 2 * ‖u‖ ^ 2 := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    congr 1
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [u]
  have h2 : star v ⬝ᵥ (A ^ 2) *ᵥ v = ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ u)‖ ^ 2 := by
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show star v ᵥ* A = A *ᵥ star v from by
        conv_lhs => rw [← hA.eq]
        exact Matrix.vecMul_transpose A (star v)]
    simp only [star_trivial, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  have h3 : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ u)‖ ^ 2 ≤ (b * ‖u‖) ^ 2 := by
    have hnorm := (A.l2_opNorm_mulVec u).trans (mul_le_mul_of_nonneg_right hAb (norm_nonneg u))
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  simp only [Matrix.sub_mulVec, dotProduct_sub, h1, h2]
  nlinarith

private lemma norm_empAvg_sub_mean_lip_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R L_H : ℝ} (hLH : 0 ≤ L_H)
    {M : Fin n → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM_int : ∀ w ∈ Metric.closedBall x₀ R, Integrable (fun ω ↦ M ⟨0, hn⟩ ω w) μ)
    (hM_lip : ∀ i ω, ∀ w ∈ Metric.closedBall x₀ R, ∀ u ∈ Metric.closedBall x₀ R,
      ‖M i ω w - M i ω u‖ ≤ L_H * ‖w - u‖)
    (ω : Ω) {w u : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ Metric.closedBall x₀ R) (hu : u ∈ Metric.closedBall x₀ R) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ‖ ≤
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω u - ∫ ω', M ⟨0, hn⟩ ω' u ∂μ‖ + 2 * L_H * ‖w - u‖ := by
  have h1 : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - (n : ℝ)⁻¹ • ∑ i : Fin n, M i ω u‖ ≤
      L_H * ‖w - u‖ := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact norm_inv_nat_smul_sum_le_mat (mul_nonneg hLH (norm_nonneg _))
      (fun i ↦ hM_lip i ω w hw u hu)
  have h2 : ‖∫ ω', M ⟨0, hn⟩ ω' u ∂μ - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ‖ ≤ L_H * ‖w - u‖ := by
    rw [← integral_sub (hM_int u hu) (hM_int w hw)]
    calc ‖∫ ω', (M ⟨0, hn⟩ ω' u - M ⟨0, hn⟩ ω' w) ∂μ‖
        ≤ ∫ ω', ‖M ⟨0, hn⟩ ω' u - M ⟨0, hn⟩ ω' w‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω', L_H * ‖w - u‖ ∂μ := by
          refine integral_mono ((hM_int u hu).sub (hM_int w hw)).norm (integrable_const _)
            fun ω' ↦ ?_
          rw [norm_sub_rev (M ⟨0, hn⟩ ω' u)]
          exact hM_lip ⟨0, hn⟩ ω' w hw u hu
      _ = L_H * ‖w - u‖ := by simp [probReal_univ]
  have hsplit : (n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - (n : ℝ)⁻¹ • ∑ i : Fin n, M i ω u) +
        ((n : ℝ)⁻¹ • ∑ i : Fin n, M i ω u - ∫ ω', M ⟨0, hn⟩ ω' u ∂μ) +
        (∫ ω', M ⟨0, hn⟩ ω' u ∂μ - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ) := by abel
  calc ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ‖
      ≤ ‖((n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - (n : ℝ)⁻¹ • ∑ i : Fin n, M i ω u) +
          ((n : ℝ)⁻¹ • ∑ i : Fin n, M i ω u - ∫ ω', M ⟨0, hn⟩ ω' u ∂μ)‖ +
          ‖∫ ω', M ⟨0, hn⟩ ω' u ∂μ - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ (L_H * ‖w - u‖ + ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω u - ∫ ω', M ⟨0, hn⟩ ω' u ∂μ‖) +
          L_H * ‖w - u‖ :=
        add_le_add ((norm_add_le _ _).trans (add_le_add h1 le_rfl)) h2
    _ = ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω u - ∫ ω', M ⟨0, hn⟩ ω' u ∂μ‖ +
          2 * L_H * ‖w - u‖ := by ring

private lemma nullMeasurableSet_exists_closedBall_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {R L_F τ : ℝ} (hR : 0 < R)
    {F : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : ∀ w ∈ Metric.closedBall x₀ R, AEMeasurable (fun ω ↦ F ω w) μ)
    (hF_lip : ∀ ω, ∀ w ∈ Metric.closedBall x₀ R, ∀ u ∈ Metric.closedBall x₀ R,
      F ω w - F ω u ≤ L_F * ‖w - u‖)
    (hLF : 0 ≤ L_F) :
    NullMeasurableSet {ω | ∃ w ∈ Metric.closedBall x₀ R, τ < F ω w} μ := by
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  let S : Set (EuclideanSpace ℝ (Fin d)) := D ∩ Metric.ball x₀ R
  have hS_cnt : S.Countable := hD_cnt.mono Set.inter_subset_left
  have hS_sub : S ⊆ Metric.closedBall x₀ R :=
    Set.inter_subset_right.trans Metric.ball_subset_closedBall
  have hset_eq : {ω | ∃ w ∈ Metric.closedBall x₀ R, τ < F ω w} =
      ⋃ u ∈ S, {ω | τ < F ω u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨w, hw, hlt⟩ ↦ ?_, fun ⟨u, huS, hlt⟩ ↦ ⟨u, hS_sub huS, hlt⟩⟩
    set δ : ℝ := (F ω w - τ) / (L_F + 1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by linarith)
    have hw_clos : w ∈ closure (Metric.ball x₀ R) := by rwa [closure_ball x₀ hR.ne']
    have hne_inter : (Metric.ball w δ ∩ Metric.ball x₀ R).Nonempty :=
      Metric.mem_closure_iff.mp hw_clos δ hδ |>.imp fun z hz ↦
        ⟨Metric.mem_ball_comm.mp hz.2, hz.1⟩
    obtain ⟨u, hu_int, huD⟩ := hD_dense.inter_open_nonempty
      (Metric.ball w δ ∩ Metric.ball x₀ R) (Metric.isOpen_ball.inter Metric.isOpen_ball) hne_inter
    refine ⟨u, ⟨huD, hu_int.2⟩, ?_⟩
    have hwu : ‖w - u‖ < δ := by
      rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hu_int.1
    have hdiff := hF_lip ω w hw u (Metric.ball_subset_closedBall hu_int.2)
    have hbound : L_F * ‖w - u‖ < F ω w - τ := by
      have h1 : L_F * ‖w - u‖ ≤ (L_F + 1) * ‖w - u‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h2 : (L_F + 1) * ‖w - u‖ < (L_F + 1) * δ :=
        mul_lt_mul_of_pos_left hwu (by linarith)
      have h3 : (L_F + 1) * δ = F ω w - τ := by
        dsimp only [δ]; field_simp [(by linarith : L_F + 1 ≠ 0)]
      linarith
    linarith
  rw [hset_eq]
  exact NullMeasurableSet.biUnion hS_cnt fun u huS ↦
    (hF_meas u (hS_sub huS)).nullMeasurable measurableSet_Ioi

/-- **Uniform Matrix Bernstein inequality on a closed Euclidean ball (tail bound).**
For `1 ≤ d`, `1 ≤ n`, `0 < R`, `0 ≤ L_H`, `0 ≤ B`, `0 < ε`, and i.i.d. random symmetric
`L_H`-Lipschitz matrix fields `M : Fin n → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ`
with `‖M i ω w‖ ≤ B` on `Metric.closedBall x₀ R`, bounds the uniform supremum exceedance
probability at threshold `s + 2 * L_H * ε` (`0 ≤ s`, `0 < s ∨ 0 < B`). -/
theorem probReal_sup_closedBall_empMatrix_sub_mean_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R L_H B ε s : ℝ}
    (hR : 0 < R) (hLH : 0 ≤ L_H) (hB : 0 ≤ B) (hε : 0 < ε) (hs : 0 ≤ s)
    (hnd : 0 < s ∨ 0 < B)
    {M : Fin n → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM_ind : ∀ w ∈ Metric.closedBall x₀ R, iIndepFun (fun i ω ↦ M i ω w) μ)
    (hM_ident : ∀ i, ∀ w ∈ Metric.closedBall x₀ R,
      IdentDistrib (fun ω ↦ M i ω w) (fun ω ↦ M ⟨0, hn⟩ ω w) μ μ)
    (hM_symm : ∀ i ω, ∀ w ∈ Metric.closedBall x₀ R, (M i ω w).IsSymm)
    (hM_lip : ∀ i ω, ∀ w ∈ Metric.closedBall x₀ R, ∀ u ∈ Metric.closedBall x₀ R,
      ‖M i ω w - M i ω u‖ ≤ L_H * ‖w - u‖)
    (hM_bdd : ∀ i ω, ∀ w ∈ Metric.closedBall x₀ R, ‖M i ω w‖ ≤ B) :
    μ.real {ω | ∃ w ∈ Metric.closedBall x₀ R,
      s + 2 * L_H * ε ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ‖} ≤
      4 * (d : ℝ) * (1 + 2 * R / ε) ^ d *
        Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3)) := by
  let ε₀ : ℝ≥0 := ⟨ε, hε.le⟩
  have hε₀ : ε₀ ≠ 0 := fun h0 ↦ hε.ne' (congrArg NNReal.toReal h0)
  obtain ⟨N, hN_sub, hN_cover, hN_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (E := EuclideanSpace ℝ (Fin d))
      (x := x₀) (r := ⟨R, hR.le⟩) hε₀ (subset_rfl : Metric.closedBall x₀ R ⊆ Metric.closedBall x₀ R)
  rw [finrank_euclideanSpace_fin] at hN_card
  have hM_int : ∀ i, ∀ w ∈ Metric.closedBall x₀ R, Integrable (fun ω ↦ M i ω w) μ :=
    fun i w hw ↦ Integrable.of_bound (hM_ident i w hw).aemeasurable_fst.aestronglyMeasurable B
      (Eventually.of_forall fun ω ↦ hM_bdd i ω w hw)
  let empAvg : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun ω w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w
  let mean : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun w ↦ ∫ ω', M ⟨0, hn⟩ ω' w ∂μ
  have hsub : {ω | ∃ w ∈ Metric.closedBall x₀ R, s + 2 * L_H * ε ≤ ‖empAvg ω w - mean w‖} ⊆
      ⋃ u ∈ N, {ω | s ≤ ‖empAvg ω u - mean u‖} := by
    intro ω ⟨w, hw, hge⟩
    obtain ⟨u, huN, hwu⟩ := hN_cover.exists_norm_sub_le hw
    have hu_mem : u ∈ Metric.closedBall x₀ R := hN_sub huN
    have hwu' : ‖w - u‖ ≤ ε := hwu
    have hbound : ‖empAvg ω w - mean w‖ ≤ ‖empAvg ω u - mean u‖ + 2 * L_H * ‖w - u‖ :=
      norm_empAvg_sub_mean_lip_le hn hLH (hM_int ⟨0, hn⟩) hM_lip ω hw hu_mem
    have hmul : 2 * L_H * ‖w - u‖ ≤ 2 * L_H * ε := mul_le_mul_of_nonneg_left hwu' (by positivity)
    refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨Finset.mem_coe.mp huN, ?_⟩⟩
    simp only [Set.mem_ofPred_eq]
    linarith
  have hpoint : ∀ u ∈ N,
      μ.real {ω | s ≤ ‖empAvg ω u - mean u‖} ≤
        4 * (d : ℝ) * Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3)) := by
    intro u huN
    have hu : u ∈ Metric.closedBall x₀ R := hN_sub huN
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let Z : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ :=
      fun i ω ↦ (n : ℝ)⁻¹ • (M i ω u - mean u)
    have hZ_eq : ∀ ω, empAvg ω u - mean u = ∑ i : Fin n, Z i ω := fun ω ↦ by
      dsimp only [empAvg, Z]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hn_pos.ne', one_smul]
    simp_rw [hZ_eq]
    let φ : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun A ↦ (n : ℝ)⁻¹ • (A - mean u)
    have hφ_meas : Measurable φ :=
      (continuous_const_smul (n : ℝ)⁻¹).measurable.comp
        (continuous_id.sub continuous_const).measurable
    have hZ_ind : iIndepFun Z μ := (hM_ind u hu).comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    have hZ_meas : ∀ i, AEMeasurable (Z i) μ :=
      fun i ↦ hφ_meas.comp_aemeasurable (hM_ident i u hu).aemeasurable_fst
    have hmean_symm : (mean u).IsSymm :=
      isSymm_integral_mat (hM_int ⟨0, hn⟩ u hu)
        (Eventually.of_forall fun ω ↦ hM_symm ⟨0, hn⟩ ω u hu)
    have hmean_bdd : ‖mean u‖ ≤ B := by
      calc ‖∫ ω', M ⟨0, hn⟩ ω' u ∂μ‖
          ≤ ∫ ω', ‖M ⟨0, hn⟩ ω' u‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω', B ∂μ := integral_mono (hM_int ⟨0, hn⟩ u hu).norm (integrable_const B)
            (fun ω' ↦ hM_bdd ⟨0, hn⟩ ω' u hu)
        _ = B := by simp [probReal_univ]
    have hZ_symm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, (Z i ω).IsSymm :=
      fun i _ ↦ Eventually.of_forall fun ω ↦ ((hM_symm i ω u hu).sub hmean_symm).smul _
    have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Z i ω ∂μ = 0 := fun i _ ↦ by
      dsimp only [Z]
      rw [integral_smul, integral_sub (hM_int i u hu) (integrable_const (mean u)),
        integral_const, probReal_univ, one_smul, (hM_ident i u hu).integral_eq]
      simp [mean]
    have hZ_bdd_all : ∀ i ω, ‖Z i ω‖ ≤ 2 * B / n := fun i ω ↦ by
      dsimp only [Z]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hdiff : ‖M i ω u - mean u‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans (by linarith [hM_bdd i ω u hu, hmean_bdd])
      exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by rw [inv_mul_eq_div])
    have hZ_bdd : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 2 * B / n :=
      fun i _ ↦ Eventually.of_forall (hZ_bdd_all i)
    let V : Matrix (Fin d) (Fin d) ℝ := (4 * B ^ 2 / n) • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hV_psd : V.PosSemidef :=
      Matrix.PosSemidef.smul Matrix.PosDef.one.posSemidef (by positivity)
    have hV_le : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
      have hsq_pt : ∀ i ω, (Z i ω) ^ 2 ≤ (4 * B ^ 2 / n ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
        fun i ω ↦ by
          have hb_eq : (2 * B / n) ^ 2 = 4 * B ^ 2 / n ^ 2 := by ring
          rw [← hb_eq]
          exact sq_le_sq_smul_one_of_isSymm (((hM_symm i ω u hu).sub hmean_symm).smul _)
            (hZ_bdd_all i ω)
      have hsq_int : ∀ i, Integrable (fun ω ↦ (Z i ω) ^ 2) μ := fun i ↦
        Integrable.of_bound ((hZ_meas i).pow_const 2).aestronglyMeasurable ((2 * B / n) ^ 2)
          (Eventually.of_forall fun ω ↦
            (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) (hZ_bdd_all i ω) 2))
      have hterm : ∀ i : Fin n, ∫ ω, (Z i ω) ^ 2 ∂μ ≤
          (4 * B ^ 2 / n ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := fun i ↦ by
        refine (integral_mono_loewner_mat (hsq_int i) (integrable_const _) (hsq_pt i)).trans_eq ?_
        simp [probReal_univ]
      calc ∑ i : Fin n, ∫ ω, (Z i ω) ^ 2 ∂μ
          ≤ ∑ _i : Fin n, (4 * B ^ 2 / n ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = V := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
              smul_smul]
            congr 1; field_simp [hn_pos.ne']
    have hnd_V : 0 < s ∨ V ≠ 0 := by
      rcases hnd with hs_pos | hB_pos
      · exact Or.inl hs_pos
      · right
        have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        have hcoef : 4 * B ^ 2 / (n : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 4 * B ^ 2 / n).ne'
        intro hV0
        have h10 : ((4 * B ^ 2 / (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) ⟨0, hd⟩ ⟨0, hd⟩ =
            (0 : Matrix (Fin d) (Fin d) ℝ) ⟨0, hd⟩ ⟨0, hd⟩ := congrFun (congrFun hV0 _) _
        simp [hcoef] at h10
    have hbern := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas (by positivity) hZ_symm
      hZ_mean hZ_bdd hV_psd hV_le hs hnd_V
    have hV_norm : ‖V‖ = 4 * B ^ 2 / n := by
      have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      rw [show V = Matrix.diagonal (fun _ : Fin d ↦ 4 * B ^ 2 / n) by
        ext i j; by_cases hij : i = j <;> simp [V, hij]]
      rw [Matrix.l2_opNorm_diagonal]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]) (by
        have h := norm_le_pi_norm (fun _ : Fin d ↦ 4 * B ^ 2 / (n : ℝ)) ⟨0, hd⟩
        rwa [Real.norm_of_nonneg (by positivity)] at h)
    have hV_dim : V.intrinsicDim ≤ (d : ℝ) := by
      simpa only [Fintype.card_fin] using hV_psd.intrinsicDim_le_card
    rw [hV_norm] at hbern
    refine hbern.trans ?_
    gcongr
  have hcard_le : (N.card : ℝ) ≤ (1 + 2 * R / ε) ^ d := hN_card
  calc μ.real {ω | ∃ w ∈ Metric.closedBall x₀ R, s + 2 * L_H * ε ≤ ‖empAvg ω w - mean w‖}
      ≤ μ.real (⋃ u ∈ N, {ω | s ≤ ‖empAvg ω u - mean u‖}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ u ∈ N, μ.real {ω | s ≤ ‖empAvg ω u - mean u‖} := measureReal_biUnion_finset_le N _
    _ ≤ ∑ _u ∈ N, 4 * (d : ℝ) *
          Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3)) :=
        Finset.sum_le_sum hpoint
    _ = (N.card : ℝ) * (4 * (d : ℝ) *
          Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + 2 * R / ε) ^ d * (4 * (d : ℝ) *
          Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 4 * (d : ℝ) * (1 + 2 * R / ε) ^ d *
          Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3)) := by ring

/-- **Uniform Matrix Bernstein inequality on a closed Euclidean ball (confidence bound).**
For `1 ≤ d`, `1 ≤ n`, `0 < R`, `0 ≤ L_H`, `0 ≤ B`, `0 < ε`, and `0 < δ ≤ 1`, with probability at
least `1 - δ`, uniformly over `w ∈ Metric.closedBall x₀ R`, the empirical average of `n` i.i.d.
symmetric `L_H`-Lipschitz matrix fields bounded by `B` deviates from its mean by at most
`2 * B * √(2 * K / n) + 4 * B * K / (3 * n) + 2 * L_H * ε`, where
`K = d * Real.log (1 + 2 * R / ε) + Real.log (4 * d / δ)`. -/
theorem probReal_forall_closedBall_empMatrix_sub_mean_le_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R L_H B ε δ : ℝ}
    (hR : 0 < R) (hLH : 0 ≤ L_H) (hB : 0 ≤ B) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {M : Fin n → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM_ind : ∀ w ∈ Metric.closedBall x₀ R, iIndepFun (fun i ω ↦ M i ω w) μ)
    (hM_ident : ∀ i, ∀ w ∈ Metric.closedBall x₀ R,
      IdentDistrib (fun ω ↦ M i ω w) (fun ω ↦ M ⟨0, hn⟩ ω w) μ μ)
    (hM_symm : ∀ i ω, ∀ w ∈ Metric.closedBall x₀ R, (M i ω w).IsSymm)
    (hM_lip : ∀ i ω, ∀ w ∈ Metric.closedBall x₀ R, ∀ u ∈ Metric.closedBall x₀ R,
      ‖M i ω w - M i ω u‖ ≤ L_H * ‖w - u‖)
    (hM_bdd : ∀ i ω, ∀ w ∈ Metric.closedBall x₀ R, ‖M i ω w‖ ≤ B) :
    1 - δ ≤ μ.real {ω | ∀ w ∈ Metric.closedBall x₀ R,
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ‖ ≤
        2 * B * √(2 * (d * Real.log (1 + 2 * R / ε) + Real.log (4 * d / δ)) / n) +
          4 * B * (d * Real.log (1 + 2 * R / ε) + Real.log (4 * d / δ)) / (3 * n) +
          2 * L_H * ε} := by
  set K : ℝ := d * Real.log (1 + 2 * R / ε) + Real.log (4 * d / δ)
  set τ : ℝ := 2 * B * √(2 * K / n) + 4 * B * K / (3 * n) + 2 * L_H * ε
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hzero : ∀ ω, ∀ w ∈ Metric.closedBall x₀ R,
        (n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ = 0 := fun ω w hw ↦ by
      have hM0 : ∀ i ω', M i ω' w = 0 := fun i ω' ↦ norm_le_zero_iff.mp (hM_bdd i ω' w hw)
      simp [hM0]
    have huniv : {ω | ∀ w ∈ Metric.closedBall x₀ R,
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ‖ ≤ τ} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro w hw
      rw [hzero ω w hw, norm_zero]
      simp only [τ, mul_zero, zero_mul, zero_div, zero_add]; positivity
    rw [huniv, probReal_univ]; linarith
  · have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1r : 1 < 1 + 2 * R / ε := by linarith [show 0 < 2 * R / ε by positivity]
    have h4d : 4 ≤ 4 * (d : ℝ) / δ := by
      have h1 : 4 ≤ 4 * (d : ℝ) := by linarith
      exact h1.trans (le_div_self (by positivity) hδ0 hδ1)
    have hK_gt : 1 < K := by
      have hlog1 : 0 ≤ Real.log (1 + 2 * R / ε) := (Real.log_pos h1r).le
      have hlog4 : 1 < Real.log 4 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]
        exact Real.exp_one_lt_d9.trans (by norm_num)
      have hlog4d : 1 < Real.log (4 * (d : ℝ) / δ) :=
        hlog4.trans_le (Real.log_le_log (by norm_num) h4d)
      nlinarith
    have hK_pos : 0 < K := zero_lt_one.trans hK_gt
    set s : ℝ := 2 * B * √(2 * K / n) + 4 * B * K / (3 * n)
    have hs_pos : 0 < s := by positivity
    have hK_eq : K = Real.log (4 * (d : ℝ) * (1 + 2 * R / ε) ^ d / δ) := by
      rw [show 4 * (d : ℝ) * (1 + 2 * R / ε) ^ d / δ = (1 + 2 * R / ε) ^ d * (4 * (d : ℝ) / δ) by
        ring, Real.log_mul (pow_pos (by positivity) d).ne' (by positivity), Real.log_pow]
    have hexp_le : Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3)) ≤
        δ / (4 * (d : ℝ) * (1 + 2 * R / ε) ^ d) := by
      have hden_pos : 0 < 4 * B ^ 2 / n + (2 * B / n) * s / 3 := by positivity
      set a : ℝ := 2 * B * √(2 * K / n)
      set b : ℝ := 4 * B * K / (3 * n)
      have ha_sq : a ^ 2 / 2 = K * (4 * B ^ 2 / n) := by
        dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']; ring
      have hb_eq : b / 2 = 2 * B * K / (3 * n) := by dsimp only [b]; ring
      have hs_ab : s = a + b := rfl
      have hquad_gap : K * (4 * B ^ 2 / n + (2 * B / n) * s / 3) ≤ s ^ 2 / 2 := by
        rw [hs_ab]
        have halg : s ^ 2 / 2 - K * (4 * B ^ 2 / n + (2 * B / n) * (a + b) / 3) =
            a * b / 2 := by
          rw [hs_ab]
          have : K * ((2 * B / n) * (a + b) / 3) = (b / 2) * (a + b) := by
            rw [hb_eq]; ring
          linarith [ha_sq]
        have hab_nn : 0 ≤ a * b / 2 := by positivity
        linarith
      have hdiv_le : K ≤ (s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3) :=
        (le_div_iff₀ hden_pos).mpr hquad_gap
      calc Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3))
          = Real.exp (-((s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3))) := by rw [neg_div]
        _ ≤ Real.exp (-K) := Real.exp_le_exp.mpr (neg_le_neg hdiv_le)
        _ = δ / (4 * (d : ℝ) * (1 + 2 * R / ε) ^ d) := by
            rw [hK_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have htail := probReal_sup_closedBall_empMatrix_sub_mean_ge_le hd hn hR hLH hB_pos.le hε
      hs_pos.le (Or.inl hs_pos) hM_ind hM_ident hM_symm hM_lip hM_bdd
    have hrhs_le : 4 * (d : ℝ) * (1 + 2 * R / ε) ^ d *
        Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3)) ≤ δ := by
      calc 4 * (d : ℝ) * (1 + 2 * R / ε) ^ d *
            Real.exp (-(s ^ 2 / 2) / (4 * B ^ 2 / n + (2 * B / n) * s / 3))
          ≤ 4 * (d : ℝ) * (1 + 2 * R / ε) ^ d * (δ / (4 * (d : ℝ) * (1 + 2 * R / ε) ^ d)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = δ := by field_simp [(by positivity : 4 * (d : ℝ) * (1 + 2 * R / ε) ^ d ≠ 0)]
    have hM_int : ∀ w ∈ Metric.closedBall x₀ R, Integrable (fun ω ↦ M ⟨0, hn⟩ ω w) μ :=
      fun w hw ↦ Integrable.of_bound (hM_ident ⟨0, hn⟩ w hw).aemeasurable_fst.aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ hM_bdd ⟨0, hn⟩ ω w hw)
    let F : Ω → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun ω w ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w - ∫ ω', M ⟨0, hn⟩ ω' w ∂μ‖
    have hF_meas : ∀ w ∈ Metric.closedBall x₀ R, AEMeasurable (fun ω ↦ F ω w) μ := fun w hw ↦ by
      have hsum : AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, M i ω w) μ :=
        (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          (hM_ident i w hw).aemeasurable_fst).const_smul (n : ℝ)⁻¹
      exact (hsum.sub aemeasurable_const).norm
    have hF_lip : ∀ ω, ∀ w ∈ Metric.closedBall x₀ R, ∀ u ∈ Metric.closedBall x₀ R,
        F ω w - F ω u ≤ (2 * L_H) * ‖w - u‖ := fun ω w hw u hu ↦ by
      linarith [norm_empAvg_sub_mean_lip_le hn hLH hM_int hM_lip ω hw hu]
    have hnm : NullMeasurableSet {ω | ∃ w ∈ Metric.closedBall x₀ R, τ < F ω w} μ :=
      nullMeasurableSet_exists_closedBall_lt hR hF_meas hF_lip (by positivity)
    have hcomp_eq : {ω | ∀ w ∈ Metric.closedBall x₀ R, F ω w ≤ τ} =
        {ω | ∃ w ∈ Metric.closedBall x₀ R, τ < F ω w}ᶜ := by
      ext ω; simp [not_lt]
    have hstrict_le : μ.real {ω | ∃ w ∈ Metric.closedBall x₀ R, τ < F ω w} ≤
        μ.real {ω | ∃ w ∈ Metric.closedBall x₀ R, s + 2 * L_H * ε ≤ F ω w} :=
      measureReal_mono fun ω ⟨w, hw, hlt⟩ ↦ ⟨w, hw, hlt.le⟩
    rw [hcomp_eq, probReal_compl_eq_one_sub₀ hnm]
    linarith [htail, hrhs_le, hstrict_le]

private lemma tendsto_inv_add_one_nat :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun k ↦ (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne')
  simpa [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))

private lemma measurable_hessianOpMatrix_of_measurable {Z : Type*} [MeasurableSpace Z]
    {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : ∀ x : EuclideanSpace ℝ (Fin d), Measurable (f x))
    (hf_hess : ∀ z : Z, PaperLib.Optimization.HasLipschitzHessian L (fun x ↦ f x z))
    (w : EuclideanSpace ℝ (Fin d)) :
    Measurable fun z : Z ↦ Matrix.hessianOpMatrix (fun x ↦ f x z) w := by
  have hgrad_inner : ∀ y v : EuclideanSpace ℝ (Fin d),
      Measurable fun z : Z ↦ ⟪gradient (fun x ↦ f x z) y, v⟫ := by
    intro y v
    have hseq : ∀ k : ℕ, Measurable fun z : Z ↦
        ((k : ℝ) + 1) * (f (y + ((k : ℝ) + 1)⁻¹ • v) z - f y z) := fun k ↦
      measurable_const.mul ((hf_meas _).sub (hf_meas _))
    have htend : ∀ z : Z, Tendsto (fun k : ℕ ↦
        ((k : ℝ) + 1) * (f (y + ((k : ℝ) + 1)⁻¹ • v) z - f y z))
        atTop (𝓝 ⟪gradient (fun x ↦ f x z) y, v⟫) := fun z ↦ by
      have hpath : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have hd : HasDerivAt (fun t : ℝ ↦ f (y + t • v) z)
          ⟪gradient (fun x ↦ f x z) y, v⟫ 0 := by
        have hfd : HasFDerivAt (fun x ↦ f x z) (fderiv ℝ (fun x ↦ f x z) y) (y + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using ((hf_hess z).differentiable y).hasFDerivAt
        rw [show ⟪gradient (fun x ↦ f x z) y, v⟫ = fderiv ℝ (fun x ↦ f x z) y v by
          simp [gradient]]
        simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hpath
      refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp tendsto_inv_add_one_nat).congr fun k ↦ ?_
      simp [slope_def_field, mul_comm]
    exact measurable_of_tendsto_metrizable hseq (tendsto_pi_nhds.mpr htend)
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ i
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ j
  have hseq : ∀ k : ℕ, Measurable fun z : Z ↦
      ((k : ℝ) + 1) * (⟪gradient (fun x ↦ f x z) (w + ((k : ℝ) + 1)⁻¹ • ej), ei⟫ -
        ⟪gradient (fun x ↦ f x z) w, ei⟫) := fun k ↦
    measurable_const.mul ((hgrad_inner (w + ((k : ℝ) + 1)⁻¹ • ej) ei).sub (hgrad_inner w ei))
  have htend : ∀ z : Z, Tendsto (fun k : ℕ ↦
      ((k : ℝ) + 1) * (⟪gradient (fun x ↦ f x z) (w + ((k : ℝ) + 1)⁻¹ • ej), ei⟫ -
        ⟪gradient (fun x ↦ f x z) w, ei⟫))
      atTop (𝓝 (Matrix.hessianOpMatrix (fun x ↦ f x z) w i j)) := fun z ↦ by
    have hpath : HasDerivAt (fun t : ℝ ↦ w + t • ej) ej 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add w
    have hg : HasFDerivAt (gradient (fun x ↦ f x z))
        (TauCeti.hessianOperator (fun x ↦ f x z) w) (w + (0 : ℝ) • ej) := by
      simpa [TauCeti.fderiv_gradient] using ((hf_hess z).differentiable_gradient w).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ ⟪gradient (fun x ↦ f x z) (w + t • ej), ei⟫)
        ⟪TauCeti.hessianOperator (fun x ↦ f x z) w ej, ei⟫ 0 := by
      have hc := (innerSL ℝ ei).hasFDerivAt.comp_hasDerivAt 0 (hg.comp_hasDerivAt 0 hpath)
      simpa [Function.comp_def, real_inner_comm] using hc
    have hent : ⟪TauCeti.hessianOperator (fun x ↦ f x z) w ej, ei⟫ =
        Matrix.hessianOpMatrix (fun x ↦ f x z) w i j := by
      rw [Matrix.hessianOpMatrix_apply]
      exact real_inner_comm _ _
    rw [hent] at hd
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp tendsto_inv_add_one_nat).congr fun k ↦ ?_
    simp [slope_def_field, mul_comm]
  exact measurable_of_tendsto_metrizable hseq (tendsto_pi_nhds.mpr htend)

/-- **Distributed empirical Hessian statistical similarity on a closed Euclidean ball.**
Suppose `1 ≤ m` workers each hold `1 ≤ n` samples from jointly independent identically distributed
`ξ : Fin m → Fin n → Ω → Z`, and `f : EuclideanSpace ℝ (Fin d) → Z → ℝ` (`1 ≤ d`) is measurable
in `z`, convex, globally `L₀`-Lipschitz (`0 ≤ L₀`), and `L`-Hessian-Lipschitz in `x`. Setting
worker `k`'s empirical loss `f_k x ω = (n : ℝ)⁻¹ * ∑ i, f x (ξ k i ω)`, for every `0 < δ ≤ 1`,
with probability at least `1 - δ`, simultaneously for ALL `k : Fin m` and ALL
`w ∈ Metric.closedBall x₀ R`,
`‖(m : ℝ)⁻¹ • ∑ j, Matrix.hessianOpMatrix (f_j · ω) w -`
`Matrix.hessianOpMatrix (f_k · ω) w‖ ≤ β`
where `β = 12 * √(L * L₀ * K / n) + 4 * √(L * L₀) * K / n` and
`K = d * Real.log (1 + 2 * R * √(L * n / L₀)) + Real.log (4 * d * m / δ)`. -/
theorem probReal_forall_worker_closedBall_hessian_similarity_ge
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n d : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R L₀ L δ : ℝ}
    (hR : 0 < R) (hL₀ : 0 ≤ L₀) (hL : 0 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ξ : Fin m → Fin n → Ω → Z}
    (hindep : iIndepFun (fun p : Fin m × Fin n ↦ ξ p.1 p.2) μ)
    (hident : ∀ k j, IdentDistrib (ξ k j) (ξ ⟨0, hm⟩ ⟨0, hn⟩) μ μ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : ∀ x : EuclideanSpace ℝ (Fin d), Measurable (f x))
    (hf_conv : ∀ z : Z, ConvexOn ℝ univ (fun x ↦ f x z))
    (hf_lip : ∀ z : Z, ∀ x y : EuclideanSpace ℝ (Fin d), |f x z - f y z| ≤ L₀ * ‖x - y‖)
    (hf_hess : ∀ z : Z, PaperLib.Optimization.HasLipschitzHessian L (fun x ↦ f x z)) :
    1 - δ ≤ μ.real {ω | ∀ k : Fin m, ∀ w ∈ Metric.closedBall x₀ R,
      ‖(m : ℝ)⁻¹ • ∑ j : Fin m,
          Matrix.hessianOpMatrix (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f x (ξ j i ω)) w -
        Matrix.hessianOpMatrix (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f x (ξ k i ω)) w‖ ≤
        12 * √(L * L₀ *
            (d * Real.log (1 + 2 * R * √(L * n / L₀)) + Real.log (4 * d * m / δ)) / n) +
          4 * √(L * L₀) *
            (d * Real.log (1 + 2 * R * √(L * n / L₀)) + Real.log (4 * d * m / δ)) / n} := by
  have havg_eq : ∀ k : Fin m, ∀ ω : Ω, ∀ w : EuclideanSpace ℝ (Fin d),
      Matrix.hessianOpMatrix (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f x (ξ k i ω)) w =
        (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.hessianOpMatrix (fun x ↦ f x (ξ k i ω)) w :=
    fun k ω w ↦ Matrix.hessianOpMatrix_avg_eq (fun i x ↦ f x (ξ k i ω))
      (fun i ↦ (hf_hess _).differentiable) (fun i ↦ (hf_hess _).differentiable_gradient w)
  simp_rw [havg_eq]
  set K : ℝ := d * Real.log (1 + 2 * R * √(L * n / L₀)) + Real.log (4 * d * m / δ)
  set β : ℝ := 12 * √(L * L₀ * K / n) + 4 * √(L * L₀) * K / n
  by_cases hLL₀ : L * L₀ = 0
  · have hH0 : ∀ z : Z, ∀ w : EuclideanSpace ℝ (Fin d),
        Matrix.hessianOpMatrix (fun x ↦ f x z) w = 0 := fun z w ↦ by
      have hnorm := Matrix.l2_opNorm_hessianOpMatrix_le_sqrt_two_mul (hf_hess z) (hf_conv z)
        hL₀ (hf_lip z) w
      rw [show 2 * L * L₀ = 2 * (L * L₀) by ring, hLL₀, mul_zero, Real.sqrt_zero] at hnorm
      exact norm_le_zero_iff.mp hnorm
    have huniv : {ω | ∀ k : Fin m, ∀ w ∈ Metric.closedBall x₀ R,
        ‖(m : ℝ)⁻¹ • ∑ j : Fin m,
            ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.hessianOpMatrix (fun x ↦ f x (ξ j i ω)) w) -
          (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.hessianOpMatrix (fun x ↦ f x (ξ k i ω)) w‖ ≤ β} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k w _
      simp only [hH0, Finset.sum_const_zero, smul_zero, sub_self, norm_zero]
      dsimp only [β]
      rw [hLL₀, zero_mul, zero_div, Real.sqrt_zero, mul_zero, zero_add, mul_zero, zero_mul,
        zero_div]
    rw [huniv, probReal_univ]; linarith
  · have hL_pos : 0 < L := hL.lt_of_ne' fun h0 ↦ hLL₀ (by simp [h0])
    have hL₀_pos : 0 < L₀ := hL₀.lt_of_ne' fun h0 ↦ hLL₀ (by simp [h0])
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set B : ℝ := √(2 * L * L₀)
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    set ε : ℝ := √(L₀ / (L * n))
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    set δ' : ℝ := δ / m
    have hδ'0 : 0 < δ' := div_pos hδ0 hm_pos
    have hδ'1 : δ' ≤ 1 := (div_le_one hm_pos).mpr (hδ1.trans (by exact_mod_cast hm))
    have hε_eq : 2 * R / ε = 2 * R * √(L * n / L₀) := by
      rw [div_eq_mul_inv, show ε⁻¹ = √(L * n / L₀) by
        dsimp only [ε]; rw [← Real.sqrt_inv, inv_div], mul_assoc]
    have h4d_eq : 4 * (d : ℝ) / δ' = 4 * (d : ℝ) * m / δ := by
      dsimp only [δ']; field_simp [hm_pos.ne', hδ0.ne']
    have hK_eq : d * Real.log (1 + 2 * R / ε) + Real.log (4 * d / δ') = K := by
      rw [hε_eq, h4d_eq]
    have hK_ge : 1 ≤ K := by
      have h1r : 1 ≤ 1 + 2 * R * √(L * n / L₀) := by
        linarith [show (0 : ℝ) ≤ 2 * R * √(L * n / L₀) by positivity]
      have hlog1 : 0 ≤ d * Real.log (1 + 2 * R * √(L * n / L₀)) :=
        mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg h1r)
      have h4dm : 4 ≤ 4 * (d : ℝ) * m / δ := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hnum : 4 ≤ 4 * (d : ℝ) * m := by nlinarith
        exact hnum.trans (le_div_self (by positivity) hδ0 hδ1)
      have hlog4 : 1 ≤ Real.log 4 := by
        have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
        exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mpr hlt |>.le
      dsimp only [K]
      linarith [hlog4.trans (Real.log_le_log (by norm_num) h4dm)]
    let M : Fin m → Fin n → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun k i ω w ↦ Matrix.hessianOpMatrix (fun x ↦ f x (ξ k i ω)) w
    let H_pop : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun w ↦ ∫ ω', M ⟨0, hm⟩ ⟨0, hn⟩ ω' w ∂μ
    set τ : ℝ := 2 * B * √(2 * K / n) + 4 * B * K / (3 * n) + 2 * L * ε
    have h2τ_le : 2 * τ ≤ β := by
      have hterm1 : 2 * B * √(2 * K / n) = 4 * √(L * L₀ * K / n) := by
        dsimp only [B]
        rw [mul_assoc, ← Real.sqrt_mul (by positivity),
          show (2 * L * L₀) * (2 * K / n) = 4 * (L * L₀ * K / n) by ring,
          Real.sqrt_mul zero_le_four,
          show √(4 : ℝ) = 2 from by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
        ring
      have hterm2 : 2 * L * ε ≤ 2 * √(L * L₀ * K / n) := by
        have heq : 2 * L * ε = 2 * √(L * L₀ / n) := by
          dsimp only [ε]; rw [mul_assoc]; congr 1
          calc L * √(L₀ / (L * n)) = √(L ^ 2) * √(L₀ / (L * n)) := by
                rw [Real.sqrt_sq hL_pos.le]
            _ = √(L ^ 2 * (L₀ / (L * n))) := (Real.sqrt_mul (sq_nonneg L) _).symm
            _ = √(L * L₀ / n) := by congr 1; field_simp [hL_pos.ne']
        rw [heq]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
        rw [div_le_div_iff_of_pos_right hn_pos]
        exact le_mul_of_one_le_right (by positivity) hK_ge
      have hterm3 : 4 * B * K / (3 * n) ≤ 2 * √(L * L₀) * K / n := by
        have hB_eq : B = √2 * √(L * L₀) := by
          dsimp only [B]; rw [mul_assoc, Real.sqrt_mul zero_le_two]
        have hsqrt2 : 4 * √2 / 3 ≤ (2 : ℝ) := by
          have hsq : (4 * √2) ^ 2 ≤ (6 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
          have hle6 : 4 * √2 ≤ 6 := (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
          linarith
        rw [hB_eq]
        calc 4 * (√2 * √(L * L₀)) * K / (3 * n)
            = (4 * √2 / 3) * (√(L * L₀) * K / n) := by ring
          _ ≤ 2 * (√(L * L₀) * K / n) := mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
          _ = 2 * √(L * L₀) * K / n := by ring
      have hsum3 : 2 * B * √(2 * K / n) + 4 * B * K / (3 * n) + 2 * L * ε ≤
          4 * √(L * L₀ * K / n) + 2 * √(L * L₀) * K / n + 2 * √(L * L₀ * K / n) :=
        add_le_add (add_le_add hterm1.le hterm3) hterm2
      calc 2 * τ = 2 * (2 * B * √(2 * K / n) + 4 * B * K / (3 * n) + 2 * L * ε) := rfl
        _ ≤ 2 * (4 * √(L * L₀ * K / n) + 2 * √(L * L₀) * K / n + 2 * √(L * L₀ * K / n)) :=
            mul_le_mul_of_nonneg_left hsum3 zero_le_two
        _ = β := by dsimp only [β]; ring
    have hworker : ∀ k : Fin m,
        1 - δ' ≤ μ.real {ω | ∀ w ∈ Metric.closedBall x₀ R,
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w - H_pop w‖ ≤ τ} := by
      intro k
      have hMk_ind : ∀ w ∈ Metric.closedBall x₀ R, iIndepFun (fun i ω ↦ M k i ω w) μ := by
        intro w _
        have hk_ind : iIndepFun (fun i ω ↦ ξ k i ω) μ :=
          hindep.precomp (g := fun i : Fin n ↦ (k, i)) (fun i j hij ↦ (Prod.ext_iff.mp hij).2)
        exact hk_ind.comp (fun _ z ↦ Matrix.hessianOpMatrix (fun x ↦ f x z) w)
          (fun _ ↦ measurable_hessianOpMatrix_of_measurable hf_meas hf_hess w)
      have hMk_ident : ∀ i, ∀ w ∈ Metric.closedBall x₀ R,
          IdentDistrib (fun ω ↦ M k i ω w) (fun ω ↦ M k ⟨0, hn⟩ ω w) μ μ := by
        intro i w _
        have hhm := measurable_hessianOpMatrix_of_measurable hf_meas hf_hess w
        exact ((hident k i).comp hhm).trans ((hident k ⟨0, hn⟩).comp hhm).symm
      have hMk_mean : ∀ w ∈ Metric.closedBall x₀ R,
          ∫ ω', M k ⟨0, hn⟩ ω' w ∂μ = H_pop w := fun w _ ↦ by
        have hhm := measurable_hessianOpMatrix_of_measurable hf_meas hf_hess w
        exact ((hident k ⟨0, hn⟩).comp hhm).integral_eq
      have hconf := probReal_forall_closedBall_empMatrix_sub_mean_le_ge hd hn hR hL hB_nn hε_pos
        hδ'0 hδ'1 hMk_ind hMk_ident
        (fun i ω w _ ↦ Matrix.isSymm_hessianOpMatrix
          (Eventually.of_forall (hf_hess _).differentiable)
          ((hf_hess _).differentiable_gradient w))
        (fun i ω w _ u _ ↦ Matrix.l2_opNorm_hessianOpMatrix_sub_le (hf_hess _) w u)
        (fun i ω w _ ↦ Matrix.l2_opNorm_hessianOpMatrix_le_sqrt_two_mul
          (hf_hess _) (hf_conv _) hL₀ (hf_lip _) w)
      have hset_eq : {ω | ∀ w ∈ Metric.closedBall x₀ R,
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w - ∫ ω', M k ⟨0, hn⟩ ω' w ∂μ‖ ≤
            2 * B * √(2 * (d * Real.log (1 + 2 * R / ε) + Real.log (4 * d / δ')) / n) +
              4 * B * (d * Real.log (1 + 2 * R / ε) + Real.log (4 * d / δ')) / (3 * n) +
              2 * L * ε} =
          {ω | ∀ w ∈ Metric.closedBall x₀ R,
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w - H_pop w‖ ≤ τ} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        exact forall₂_congr fun w hw ↦ by rw [hK_eq, hMk_mean w hw]
      rwa [hset_eq] at hconf
    let E : Fin m → Set Ω := fun k ↦
      {ω | ∀ w ∈ Metric.closedBall x₀ R, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w - H_pop w‖ ≤ τ}
    have hE_null : ∀ k : Fin m, NullMeasurableSet (E k)ᶜ μ := fun k ↦ by
      have heq : (E k)ᶜ = {ω | ∃ w ∈ Metric.closedBall x₀ R,
          τ < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w - H_pop w‖} := by
        ext ω; simp [E]
      rw [heq]
      refine nullMeasurableSet_exists_closedBall_lt hR (L_F := 2 * L) ?_ ?_ (by positivity)
      · intro w _
        have hhm := measurable_hessianOpMatrix_of_measurable hf_meas hf_hess w
        have hsum : AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w) μ :=
          (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
            hhm.comp_aemeasurable (hident k i).aemeasurable_fst).const_smul (n : ℝ)⁻¹
        exact (hsum.sub aemeasurable_const).norm
      · intro ω w hw u hu
        have hM0_int : ∀ w ∈ Metric.closedBall x₀ R,
            Integrable (fun ω' ↦ M k ⟨0, hn⟩ ω' w) μ := fun x _ ↦
          Integrable.of_bound
            ((measurable_hessianOpMatrix_of_measurable hf_meas hf_hess x).comp_aemeasurable
              (hident k ⟨0, hn⟩).aemeasurable_fst).aestronglyMeasurable B
            (Eventually.of_forall fun ω' ↦ Matrix.l2_opNorm_hessianOpMatrix_le_sqrt_two_mul
              (hf_hess _) (hf_conv _) hL₀ (hf_lip _) x)
        have hMk_mean : ∀ w, ∫ ω', M k ⟨0, hn⟩ ω' w ∂μ = H_pop w := fun x ↦
          ((hident k ⟨0, hn⟩).comp
            (measurable_hessianOpMatrix_of_measurable hf_meas hf_hess x)).integral_eq
        have hbound := norm_empAvg_sub_mean_lip_le hn hL hM0_int
          (fun i ω' w _ u _ ↦ Matrix.l2_opNorm_hessianOpMatrix_sub_le (hf_hess _) w u) ω hw hu
        simp_rw [hMk_mean] at hbound
        linarith
    have hEc_le : ∀ k : Fin m, μ.real (E k)ᶜ ≤ δ' := fun k ↦ by
      have hc := probReal_compl_eq_one_sub₀ (hE_null k)
      have hk := hworker k
      change 1 - δ' ≤ μ.real (E k) at hk
      rw [compl_compl] at hc; linarith
    have hUnion_le : μ.real (⋃ k : Fin m, (E k)ᶜ) ≤ δ := by
      calc μ.real (⋃ k : Fin m, (E k)ᶜ)
          = μ.real (⋃ k ∈ (Finset.univ : Finset (Fin m)), (E k)ᶜ) := by simp
        _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin m)), μ.real (E k)ᶜ :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin m)), δ' :=
            Finset.sum_le_sum fun k _ ↦ hEc_le k
        _ = (m : ℝ) * δ' := by simp
        _ = δ := by dsimp only [δ']; field_simp [hm_pos.ne']
    have hInter_ge : 1 - δ ≤ μ.real (⋂ k : Fin m, E k) := by
      have hcomp_eq : (⋂ k : Fin m, E k) = (⋃ k : Fin m, (E k)ᶜ)ᶜ := by simp
      have hnm_u : NullMeasurableSet (⋃ k : Fin m, (E k)ᶜ) μ :=
        NullMeasurableSet.iUnion hE_null
      rw [hcomp_eq, probReal_compl_eq_one_sub₀ hnm_u]; linarith
    have hInter_sub : (⋂ k : Fin m, E k) ⊆
        {ω | ∀ k : Fin m, ∀ w ∈ Metric.closedBall x₀ R,
          ‖(m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, M j i ω w) -
            (n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w‖ ≤ β} := by
      intro ω hω k w hw
      have hω_all : ∀ j : Fin m, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M j i ω w - H_pop w‖ ≤ τ :=
        fun j ↦ (Set.mem_iInter.mp hω j) w hw
      have havg_pop : ‖(m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, M j i ω w) -
          H_pop w‖ ≤ τ := by
        rw [show (m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, M j i ω w) - H_pop w =
            (m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, M j i ω w - H_pop w) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]]
        exact norm_inv_nat_smul_sum_le_mat (by positivity) hω_all
      have hsplit : (m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, M j i ω w) -
          (n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w =
          ((m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, M j i ω w) - H_pop w) +
            (H_pop w - (n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w) := by abel
      calc ‖(m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, M j i ω w) -
              (n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w‖
          ≤ ‖(m : ℝ)⁻¹ • ∑ j : Fin m, ((n : ℝ)⁻¹ • ∑ i : Fin n, M j i ω w) - H_pop w‖ +
              ‖H_pop w - (n : ℝ)⁻¹ • ∑ i : Fin n, M k i ω w‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ τ + τ := by
            rw [norm_sub_rev (H_pop w)]; exact add_le_add havg_pop (hω_all k)
        _ ≤ β := by linarith
    exact hInter_ge.trans (measureReal_mono hInter_sub)

end MatrixBallConcentration

section FinTwoConcentrationWitnesses

private noncomputable def coinProductMeasure (J : Type*) [Fintype J] : Measure (J → Bool) :=
  Measure.pi fun _ : J ↦ bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance (J : Type*) [Fintype J] : IsProbabilityMeasure (coinProductMeasure J) := by
  dsimp only [coinProductMeasure]; infer_instance

/-- **Positive `Fin 2` witness for uniform Matrix Bernstein on `Metric.closedBall 0 1`:**
an explicit Rademacher-scaled `1`-Lipschitz symmetric matrix field (`d = n = 2`, `R = L_H = B = 1`)
satisfies all hypotheses of `probReal_sup_closedBall_empMatrix_sub_mean_ge_le` with deviation
probability `1 / 2 > 0`. -/
theorem exists_nontrivial_closedBall_empMatrix_witness_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        iIndepFun (fun i ω ↦ M i ω w) μ) ∧
      (∀ i, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        IdentDistrib (fun ω ↦ M i ω w) (fun ω ↦ M 0 ω w) μ μ) ∧
      (∀ i ω, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, (M i ω w).IsSymm) ∧
      (∀ i ω, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖M i ω w - M i ω u‖ ≤ 1 * ‖w - u‖) ∧
      (∀ i ω, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖M i ω w‖ ≤ 1) ∧
      μ.real {ω | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        1 ≤ ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, M i ω w - ∫ ω', M 0 ω' w ∂μ‖} = 1 / 2 := by
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure (Fin 2 → Bool) := coinProductMeasure (Fin 2)
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hD_symm : D.IsSymm := Matrix.isSymm_diagonal _
  have hD_norm : ‖D‖ = 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
  let M : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ω w ↦ ((if ω i then (1 : ℝ) else -1) * max 0 (1 - ‖w‖)) • D
  have hM_ind : ∀ w, iIndepFun (fun i ω ↦ M i ω w) μ := fun w ↦ by
    have hpi : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → Bool) ↦ ω i) μ :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    exact hpi.comp (fun _ b ↦ ((if b then (1 : ℝ) else -1) * max 0 (1 - ‖w‖)) • D)
      (fun _ ↦ Measurable.of_discrete)
  have hM_ident : ∀ i w, IdentDistrib (fun ω ↦ M i ω w) (fun ω ↦ M 0 ω w) μ μ := fun i w ↦ by
    let ψ : Bool → Matrix (Fin 2) (Fin 2) ℝ :=
      fun b ↦ ((if b then (1 : ℝ) else -1) * max 0 (1 - ‖w‖)) • D
    have h1 : IdentDistrib (fun ω : Fin 2 → Bool ↦ ω i) id μ μ₀ :=
      ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by
        dsimp only [μ, coinProductMeasure]
        rw [Measure.map_id, (measurePreserving_eval (fun _ ↦ μ₀) i).map_eq]⟩
    have h0 : IdentDistrib (fun ω : Fin 2 → Bool ↦ ω 0) id μ μ₀ :=
      ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id, by
        dsimp only [μ, coinProductMeasure]
        rw [Measure.map_id, (measurePreserving_eval (fun _ ↦ μ₀) 0).map_eq]⟩
    exact (h1.comp (Measurable.of_discrete : Measurable ψ)).trans
      (h0.comp (Measurable.of_discrete : Measurable ψ)).symm
  have hM_lip : ∀ i ω w u, ‖M i ω w - M i ω u‖ ≤ 1 * ‖w - u‖ := fun i ω w u ↦ by
    dsimp only [M]
    rw [← sub_smul, norm_smul, hD_norm, mul_one, one_mul, Real.norm_eq_abs, ← mul_sub,
      abs_mul, show |if ω i then (1 : ℝ) else -1| = 1 by cases ω i <;> norm_num, one_mul]
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · simp [max_eq_left ha, max_eq_left hb]
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
          abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_right ha, max_eq_right hb]
    calc |max 0 (1 - ‖w‖) - max 0 (1 - ‖u‖)|
        ≤ |(1 - ‖w‖) - (1 - ‖u‖)| := hmax _ _
      _ = |‖u‖ - ‖w‖| := by ring_nf
      _ ≤ ‖u - w‖ := abs_norm_sub_norm_le u w
      _ = ‖w - u‖ := norm_sub_rev u w
  have hM_bdd : ∀ i ω w, ‖M i ω w‖ ≤ 1 := fun i ω w ↦ by
    by_cases hw : ‖w‖ ≤ 1
    · dsimp only [M]
      rw [norm_smul, hD_norm, mul_one, Real.norm_eq_abs, abs_mul,
        show |if ω i then (1 : ℝ) else -1| = 1 by cases ω i <;> norm_num, one_mul,
        abs_of_nonneg (le_max_left 0 (1 - ‖w‖))]
      exact max_le zero_le_one (by linarith [norm_nonneg w])
    · push Not at hw
      dsimp only [M]
      rw [show max 0 (1 - ‖w‖) = 0 from max_eq_left (by linarith), mul_zero, zero_smul, norm_zero]
      exact zero_le_one
  have hmean0 : ∀ w, ∫ ω', M 0 ω' w ∂μ = 0 := fun w ↦ by
    let ψ : Bool → Matrix (Fin 2) (Fin 2) ℝ :=
      fun b ↦ ((if b then (1 : ℝ) else -1) * max 0 (1 - ‖w‖)) • D
    have hmap : ∫ ω' : Fin 2 → Bool, M 0 ω' w ∂μ = ∫ b : Bool, ψ b ∂μ₀ := by
      change ∫ ω', ψ (ω' 0) ∂(Measure.pi fun _ ↦ μ₀) = _
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 0).map_eq]
      exact (integral_map (measurable_pi_apply 0).aemeasurable
        (Measurable.of_discrete : Measurable ψ).aestronglyMeasurable).symm
    rw [hmap, integral_bernoulliMeasure]
    simp [ψ, smul_smul]; norm_num
  have hevent_eq : {ω : Fin 2 → Bool | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      1 ≤ ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, M i ω w - ∫ ω', M 0 ω' w ∂μ‖} =
      {ω : Fin 2 → Bool | ω 0 = ω 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean0, sub_zero]
    constructor
    · rintro ⟨w, _, hge⟩
      by_contra hne
      have hsum0 : ∑ i : Fin 2, M i ω w = 0 := by
        rw [Fin.sum_univ_two]; dsimp only [M]
        cases h0 : ω 0 <;> cases h1 : ω 1 <;> simp_all [← add_smul]
      rw [hsum0, smul_zero, norm_zero] at hge
      linarith
    · intro heq
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      have hsum : (2 : ℝ)⁻¹ • ∑ i : Fin 2, M i ω 0 =
          ((if ω 0 then (1 : ℝ) else -1)) • D := by
        rw [Fin.sum_univ_two]; dsimp only [M]
        simp only [norm_zero, sub_zero, max_eq_right zero_le_one, mul_one, ← heq]
        rw [← add_smul, ← two_mul, smul_smul]; norm_num
      rw [hsum, norm_smul, hD_norm, mul_one, Real.norm_eq_abs,
        show |if ω 0 then (1 : ℝ) else -1| = 1 by cases ω 0 <;> norm_num]
  have hprob : μ.real {ω : Fin 2 → Bool | ω 0 = ω 1} = 1 / 2 := by
    have hsplit : {ω : Fin 2 → Bool | ω 0 = ω 1} =
        ({fun _ ↦ true} : Set (Fin 2 → Bool)) ∪ {fun _ ↦ false} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · intro heq; cases h0 : ω 0
        · right; ext i; fin_cases i <;> simp [h0, ← heq]
        · left; ext i; fin_cases i <;> simp [h0, ← heq]
      · rintro (rfl | rfl) <;> rfl
    have hdisj : Disjoint ({fun _ ↦ true} : Set (Fin 2 → Bool)) {fun _ ↦ false} := by
      rw [Set.disjoint_singleton]; intro h
      have := congrFun h 0; contradiction
    have hmeas_f : ∀ c : Bool, μ ({fun _ ↦ c} : Set (Fin 2 → Bool)) = 1 / 4 := fun c ↦ by
      have hset : ({fun _ ↦ c} : Set (Fin 2 → Bool)) = Set.univ.pi (fun _ ↦ {c}) := by
        ext ω; simp [funext_iff]
      rw [hset]
      change (Measure.pi fun _ : Fin 2 ↦ μ₀) (Set.univ.pi fun _ ↦ {c}) = 1 / 4
      rw [Measure.pi_pi, Fin.prod_univ_two]
      have h1 : μ₀ {c} = 2⁻¹ := by
        rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by
          rw [ENNReal.coe_inv two_ne_zero]; norm_num]
        cases c
        · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
            (by decide) rfl]
          congr 1; ext; simp [unitInterval.coe_symm_eq]; norm_num
        · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
            rfl (by decide)]
          congr 1; ext; simp
      rw [h1, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        show (2 : ℝ≥0∞) * 2 = 4 by norm_num, one_div]
    rw [hsplit, measureReal_union hdisj (measurableSet_singleton _), measureReal_def,
      measureReal_def, hmeas_f true, hmeas_f false]
    norm_num
  exact ⟨Fin 2 → Bool, inferInstance, μ, inferInstance, M, fun w _ ↦ hM_ind w,
    fun i w _ ↦ hM_ident i w, fun i ω w _ ↦ hD_symm.smul _, fun i ω w _ u _ ↦ hM_lip i ω w u,
    fun i ω w _ ↦ hM_bdd i ω w, by rw [hevent_eq, hprob]⟩

/-- **Negative sharpness witness (necessity of independence in uniform Matrix Bernstein):**
an identical-copy dependent symmetric matrix field (`d = 2`, `n = 100`, `R = B = ε = s = 1`,
`L_H = 0`) satisfies every non-independence hypothesis of
`probReal_sup_closedBall_empMatrix_sub_mean_ge_le`, yet attains tail probability `1` exceeding
`4 * 2 * (1 + 2 / 1) ^ 2 * Real.exp (-(1 / 2) / (4 / 100 + (2 / 100) / 3))`. -/
theorem not_closedBall_empMatrix_bound_of_dependent_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : Fin 100 → Ω → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        IdentDistrib (fun ω ↦ M i ω w) (fun ω ↦ M 0 ω w) μ μ) ∧
      (∀ i ω, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, (M i ω w).IsSymm) ∧
      (∀ i ω, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖M i ω w - M i ω u‖ ≤ 0 * ‖w - u‖) ∧
      (∀ i ω, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖M i ω w‖ ≤ 1) ∧
      μ.real {ω | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        1 + 2 * 0 * 1 ≤ ‖(100 : ℝ)⁻¹ • ∑ i : Fin 100, M i ω w - ∫ ω', M 0 ω' w ∂μ‖} = 1 ∧
      4 * (2 : ℝ) * (1 + 2 * 1 / 1) ^ 2 *
          Real.exp (-(1 ^ 2 / 2) / (4 * 1 ^ 2 / 100 + (2 * 1 / 100) * 1 / 3)) <
        μ.real {ω | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          1 + 2 * 0 * 1 ≤ ‖(100 : ℝ)⁻¹ • ∑ i : Fin 100, M i ω w - ∫ ω', M 0 ω' w ∂μ‖} := by
  let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let M : Fin 100 → Bool → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ω _ ↦ (if ω then (1 : ℝ) else -1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hmean0 : ∀ w, ∫ ω', M 0 ω' w ∂μ = 0 := fun w ↦ by
    dsimp only [M, μ]
    rw [integral_bernoulliMeasure]
    simp; norm_num
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num) (by
      have h := norm_le_pi_norm (fun _ : Fin 2 ↦ (1 : ℝ)) 0
      rwa [norm_one] at h)
  have huniv : {ω : Bool | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      1 + 2 * 0 * 1 ≤ ‖(100 : ℝ)⁻¹ • ∑ i : Fin 100, M i ω w - ∫ ω', M 0 ω' w ∂μ‖} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hmean0, sub_zero, mul_zero]
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    have havg : (100 : ℝ)⁻¹ • ∑ _i : Fin 100,
        ((if ω then (1 : ℝ) else -1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (if ω then (1 : ℝ) else -1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      norm_num
    have hnorm_avg : ‖(100 : ℝ)⁻¹ • ∑ _i : Fin 100, M 0 ω 0‖ = 1 := by
      change ‖(100 : ℝ)⁻¹ • ∑ _i : Fin 100,
        ((if ω then (1 : ℝ) else -1) • (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ = 1
      rw [havg, norm_smul, hnorm1, mul_one, Real.norm_eq_abs]
      cases ω <;> norm_num
    change 1 + 0 * 1 ≤ ‖(100 : ℝ)⁻¹ • ∑ _i : Fin 100, M 0 ω 0‖
    rw [hnorm_avg]; norm_num
  have hprob1 : μ.real {ω : Bool | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      1 + 2 * 0 * 1 ≤ ‖(100 : ℝ)⁻¹ • ∑ i : Fin 100, M i ω w - ∫ ω', M 0 ω' w ∂μ‖} = 1 := by
    rw [huniv, probReal_univ]
  have hrhs_lt : 4 * (2 : ℝ) * (1 + 2 * 1 / 1) ^ 2 *
      Real.exp (-(1 ^ 2 / 2) / (4 * 1 ^ 2 / 100 + (2 * 1 / 100) * 1 / 3)) < 1 := by
    have hpow := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 75 / 7) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hpow
    have h72 : (72 : ℝ) < Real.exp (75 / 7) := by norm_num at hpow; linarith
    have hexp_eq : -(1 ^ 2 / 2 : ℝ) / (4 * 1 ^ 2 / 100 + (2 * 1 / 100) * 1 / 3) = -(75 / 7) := by
      norm_num
    rw [hexp_eq, Real.exp_neg, show (4 : ℝ) * 2 * (1 + 2 * 1 / 1) ^ 2 = 72 by norm_num]
    exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by simp [h72])
  exact ⟨Bool, inferInstance, μ, inferInstance, M,
    fun i w _ ↦ IdentDistrib.refl Measurable.of_discrete.aemeasurable,
    fun i ω w _ ↦ Matrix.isSymm_one.smul _,
    fun i ω w _ u _ ↦ by simp [M],
    fun i ω w _ ↦ by
      dsimp only [M]; rw [norm_smul, hnorm1, mul_one, Real.norm_eq_abs]; cases ω <;> norm_num,
    hprob1, by rwa [hprob1]⟩

/-- **Positive `Fin 2` witness for distributed empirical Hessian statistical similarity:**
an explicit non-quadratic $C^{2,1}$ Bernoulli-weighted loss on `EuclideanSpace ℝ (Fin 2)` with
`m = 2`, `n = 1` satisfies all hypotheses of
`probReal_forall_worker_closedBall_hessian_similarity_ge` (`L₀ = 1 / 2`, `L = 1`) and exhibits
nontrivial Hessian variation `hessianOpMatrix (f · true) 0 ≠ hessianOpMatrix (f · false) 0`. -/
theorem exists_nontrivial_worker_closedBall_hessian_similarity_witness_fin_two :
    ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Z)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ξ : Fin 2 → Fin 1 → Ω → Z) (f : EuclideanSpace ℝ (Fin 2) → Z → ℝ),
      iIndepFun (fun p : Fin 2 × Fin 1 ↦ ξ p.1 p.2) μ ∧
      (∀ k j, IdentDistrib (ξ k j) (ξ 0 0) μ μ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), Measurable (f x)) ∧
      (∀ z : Z, ConvexOn ℝ univ (fun x ↦ f x z)) ∧
      (∀ z : Z, ∀ x y : EuclideanSpace ℝ (Fin 2), |f x z - f y z| ≤ (1 / 2) * ‖x - y‖) ∧
      (∀ z : Z, PaperLib.Optimization.HasLipschitzHessian 1 (fun x ↦ f x z)) ∧
      ∃ z₁ z₂ : Z,
        Matrix.hessianOpMatrix (fun x ↦ f x z₁) 0 ≠
          Matrix.hessianOpMatrix (fun x ↦ f x z₂) 0 := by
  obtain ⟨f₀, hf_conv, hf_lip, hf_hess, hnorm0, _, _⟩ :=
    Matrix.hessianOpMatrix_tentCubic_sharpness_fin_two
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure (Fin 2 × Fin 1 → Bool) := coinProductMeasure (Fin 2 × Fin 1)
  let ξ : Fin 2 → Fin 1 → (Fin 2 × Fin 1 → Bool) → Bool := fun k j ω ↦ ω (k, j)
  let f : EuclideanSpace ℝ (Fin 2) → Bool → ℝ := fun x b ↦ if b then f₀ x else 0
  have hindep : iIndepFun (fun p : Fin 2 × Fin 1 ↦ ξ p.1 p.2) μ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hident : ∀ k j, IdentDistrib (ξ k j) (ξ 0 0) μ μ := fun k j ↦ by
    have hk : IdentDistrib (ξ k j) id μ μ₀ :=
      ⟨(measurable_pi_apply (k, j)).aemeasurable, aemeasurable_id, by
        dsimp only [μ, coinProductMeasure]
        rw [Measure.map_id, (measurePreserving_eval (fun _ ↦ μ₀) (k, j)).map_eq]⟩
    have h0 : IdentDistrib (ξ 0 0) id μ μ₀ :=
      ⟨(measurable_pi_apply ((0 : Fin 2), (0 : Fin 1))).aemeasurable, aemeasurable_id, by
        dsimp only [μ, coinProductMeasure]
        rw [Measure.map_id,
          (measurePreserving_eval (fun _ ↦ μ₀) ((0 : Fin 2), (0 : Fin 1))).map_eq]⟩
    exact hk.trans h0.symm
  have hgrad0 : (gradient fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = Function.const _ 0 := by
    ext x; simp [gradient]
  have hf0_conv : ConvexOn ℝ univ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) :=
    convexOn_const _ convex_univ
  have hf0_hess :
      PaperLib.Optimization.HasLipschitzHessian 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := by
    refine ⟨zero_le_one, differentiable_const _, ?_, fun x y ↦ ?_⟩
    · rw [hgrad0]; exact differentiable_const _
    · rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad0]
      simp
  have hdiff_mat : Matrix.hessianOpMatrix (fun x ↦ f x true) 0 ≠
      Matrix.hessianOpMatrix (fun x ↦ f x false) 0 := by
    have ht : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x true) = f₀ := rfl
    have hfalse0 : Matrix.hessianOpMatrix (fun x ↦ f x false) 0 = 0 := by
      ext i j
      rw [Matrix.hessianOpMatrix_apply, ← TauCeti.fderiv_gradient,
        show (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x false) = fun _ ↦ (0 : ℝ) from rfl,
        hgrad0, fderiv_const]
      simp
    rw [ht, hfalse0]
    intro heq
    rw [heq, norm_zero] at hnorm0
    norm_num at hnorm0
  exact ⟨Fin 2 × Fin 1 → Bool, Bool, inferInstance, inferInstance, μ, inferInstance, ξ, f,
    hindep, hident, fun _ ↦ Measurable.of_discrete,
    fun b ↦ by cases b <;> [exact hf0_conv; exact hf_conv],
    fun b x y ↦ by cases b <;> [simp [f]; exact hf_lip x y],
    fun b ↦ by cases b <;> [exact hf0_hess; exact hf_hess],
    true, false, hdiff_mat⟩

end FinTwoConcentrationWitnesses

end ProbabilityTheory
