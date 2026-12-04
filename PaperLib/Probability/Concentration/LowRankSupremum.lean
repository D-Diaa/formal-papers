module

public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Probability.Concentration.SubgaussianMomentClass
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.LinearAlgebra.TensorProduct.Hosvd
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Maximal Sub-Gaussian Tail Bounds and Tensor Low-Rank Supremum Concentration

This module develops strict finite maximal tail bounds and non-asymptotic concentration for
the supremum of inner products of independent centered $L^p$-moment-bounded sub-Gaussian tensors
(`ProbabilityTheory.IsSubgaussianMomentBounded`) over unit-Frobenius-norm tensors with bounded
mode-unfolding ranks.

## Main declarations

* `ProbabilityTheory.measureReal_sup'_abs_gt_le_of_hasSubgaussianMGF`: strict two-sided finite
  maximal tail bound for sub-Gaussian random variables.
* `ProbabilityTheory.exists_const_measureReal_sup_frobeniusInner_lowRank_le`: non-asymptotic tail
  concentration for `sup_{rank(M_(k)) ≤ 2 r_k, ‖M‖_F ≤ 1} ⟨Z, M⟩` via covering nets on the core
  tensor and spectral-norm mode factor balls, using
  `ProbabilityTheory.IsSubgaussianMomentBounded.hasSubgaussianMGF_of_integral_eq_zero`.
* `ProbabilityTheory.exists_nontrivial_lowRank_rademacher_witness` and
  `ProbabilityTheory.exists_nontrivial_lowRank_frobeniusInner_sup_pos`: concrete Rademacher
  product-measure and rank-one tensor non-vacuity witnesses.
-/

open MeasureTheory PaperLib.ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory

public section

namespace ProbabilityTheory

/-! ### 1. Strict Finite Maximal Tail Bound -/

section FiniteMaximalStrict

/-- Strict two-sided finite maximal tail bound for sub-Gaussian random variables: if
`(Z i)_{i ∈ s}` have moment-generating functions bounded with parameter `σ ^ 2` (`σ > 0`) over
a nonempty finite set `s`, then for every `t ≥ 0`,
`P.real {ω | t < s.sup' hs (fun i ↦ |Z i ω|)} ≤ 2 * s.card * Real.exp (-(t ^ 2) / (2 * σ ^ 2))`. -/
theorem measureReal_sup'_abs_gt_le_of_hasSubgaussianMGF
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} (hs : s.Nonempty) {Z : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hZ : ∀ i ∈ s, HasSubgaussianMGF (Z i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < s.sup' hs (fun i ↦ |Z i ω|)} ≤
      2 * (s.card : ℝ) * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) := by
  have hsub : {ω | t < s.sup' hs (fun i ↦ |Z i ω|)} ⊆
      {ω | t ≤ s.sup' hs (fun i ↦ |Z i ω|)} := fun _ (hω : _ < _) ↦ hω.le
  have hc : (0 : ℝ≥0) < ⟨σ ^ 2, sq_nonneg σ⟩ := by exact_mod_cast sq_pos_of_pos hσ
  have hbound := measure_sup'_abs_ge_le_of_hasSubgaussianMGF hs hZ hc ht
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (hbound.trans_eq (by simp only [neg_div]; rfl))

end FiniteMaximalStrict

/-! ### 2. Tensor Low-Rank Supremum Concentration -/

section TensorLowRankSupremum

open scoped Matrix.Norms.L2Operator in
private lemma exists_finset_isCover_spectralNorm_closedBall (m n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (Matrix (Fin m) (Fin n) ℝ), N.Nonempty ∧
      (∀ U ∈ N, Matrix.spectralNorm U ≤ 1) ∧
      (∀ U : Matrix (Fin m) (Fin n) ℝ, Matrix.spectralNorm U ≤ 1 →
        ∃ U₀ ∈ N, Matrix.spectralNorm (U - U₀) ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 2 / ε) ^ (m * n) := by
  let ε' : ℝ≥0 := ⟨ε, hε.le⟩
  have hε' : ε' ≠ 0 := fun h ↦ hε.ne' (congrArg NNReal.toReal h)
  obtain ⟨N, hNsub, hcover, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (E := Matrix (Fin m) (Fin n) ℝ) (x := 0) (r := 1) (ε := ε') hε' subset_rfl
  refine ⟨N, Finset.coe_nonempty.mp (hcover.nonempty ⟨0, Metric.mem_closedBall_self zero_le_one⟩),
    fun U hU ↦ by simpa [Matrix.spectralNorm_eq_l2OpNorm] using hNsub hU,
    fun U hU ↦ ?_, ?_⟩
  · obtain ⟨U₀, hU₀, hdist⟩ := hcover (by simpa [Matrix.spectralNorm_eq_l2OpNorm] using hU)
    refine ⟨U₀, hU₀, ?_⟩
    rw [Matrix.spectralNorm_eq_l2OpNorm, ← coe_nnNorm, ← nnDist_eq_nnNorm]
    exact NNReal.coe_le_coe.mpr (edist_le_coe.mp hdist)
  · have hfin : Module.finrank ℝ (Matrix (Fin m) (Fin n) ℝ) = m * n := by
      simp [Module.finrank_matrix]
    have hcoe : (2 : ℝ) / (ε' : ℝ) = 2 / ε := rfl
    rw [hfin, NNReal.coe_one, mul_one, hcoe] at hcard
    exact hcard

private lemma exists_finset_isCover_euclideanPi_closedBall {d : ℕ} (r : Fin d → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ ((k : Fin d) → Fin (r k))), N.Nonempty ∧
      (∀ x ∈ N, ‖x‖ ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ ((k : Fin d) → Fin (r k)), ‖x‖ ≤ 1 →
        ∃ x₀ ∈ N, ‖x - x₀‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 2 / ε) ^ (∏ k : Fin d, r k) := by
  let ε' : ℝ≥0 := ⟨ε, hε.le⟩
  have hε' : ε' ≠ 0 := fun h ↦ hε.ne' (congrArg NNReal.toReal h)
  obtain ⟨N, hNsub, hcover, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (E := EuclideanSpace ℝ ((k : Fin d) → Fin (r k))) (x := 0) (r := 1) (ε := ε') hε' subset_rfl
  refine ⟨N, Finset.coe_nonempty.mp (hcover.nonempty ⟨0, Metric.mem_closedBall_self zero_le_one⟩),
    fun x hx ↦ by simpa using hNsub hx, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨x₀, hx₀, hdist⟩ := hcover (by simpa using hx)
    refine ⟨x₀, hx₀, ?_⟩
    rw [← coe_nnNorm, ← nnDist_eq_nnNorm]
    exact NNReal.coe_le_coe.mpr (edist_le_coe.mp hdist)
  · have hfin : Module.finrank ℝ (EuclideanSpace ℝ ((k : Fin d) → Fin (r k))) =
        ∏ k : Fin d, r k := by
      simp [finrank_euclideanSpace]
    have hcoe : (2 : ℝ) / (ε' : ℝ) = 2 / ε := rfl
    rw [hfin, NNReal.coe_one, mul_one, hcoe] at hcard
    exact hcard

private lemma frobeniusNorm_modeProd_le {d : ℕ} {n : Fin d → ℕ} (k : Fin d) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) ℝ) (G : ((j : Fin d) → Fin (n j)) → ℝ) :
    Matrix.frobeniusNorm (Matrix.modeProd k M G) ≤
      Matrix.spectralNorm M * Matrix.frobeniusNorm G := by
  refine (sq_le_sq₀ (Matrix.frobeniusNorm_nonneg _)
    (mul_nonneg (Matrix.spectralNorm_nonneg M) (Matrix.frobeniusNorm_nonneg G))).mp ?_
  rw [mul_pow, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
    Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  let n' := Function.update n k m
  let e₁ := Equiv.piSplitAt k (fun j ↦ Fin (n' j))
  let e₂ := Equiv.piSplitAt k (fun j ↦ Fin (n j))
  let eRest : ((j : {j : Fin d // j ≠ k}) → Fin (n' j)) ≃
      ((j : {j : Fin d // j ≠ k}) → Fin (n j)) :=
    { toFun := fun rest j ↦ Fin.cast (Function.update_of_ne j.2 m n) (rest j)
      invFun := fun rest' j ↦ Fin.cast (Function.update_of_ne j.2 m n).symm (rest' j)
      left_inv := fun rest ↦ funext fun j ↦ by simp
      right_inv := fun rest' ↦ funext fun j ↦ by simp }
  let eFirst : Fin (n' k) ≃ Fin m := (Fin.castOrderIso (Function.update_self k m n)).toEquiv
  let v : ((j : {j : Fin d // j ≠ k}) → Fin (n j)) → EuclideanSpace ℝ (Fin (n k)) :=
    fun rest' ↦ WithLp.toLp 2 fun j ↦ G (e₂.symm (j, rest'))
  have hfiber : ∀ (a : Fin (n' k)) (rest : (j : {j : Fin d // j ≠ k}) → Fin (n' j)),
      Matrix.modeProd k M G (e₁.symm (a, rest)) =
        (M.toEuclideanLin (v (eRest rest))).ofLp (eFirst a) := fun a rest ↦ by
    rw [Matrix.modeProd_apply]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha : Fin.cast (Function.update_self k m n) ((e₁.symm (a, rest)) k) = eFirst a := by
      simp [e₁, eFirst]
    have hidx : Matrix.updateModeIndex k (e₁.symm (a, rest)) j = e₂.symm (j, eRest rest) := by
      ext d'
      by_cases hd' : d' = k
      · subst hd'; simp [e₂]
      · rw [Matrix.updateModeIndex_ne hd']
        simp only [e₁, e₂, eRest, Equiv.piSplitAt_symm_apply]
        split_ifs
        rfl
    rw [ha, hidx]
  have hrow : ∀ rest : (j : {j : Fin d // j ≠ k}) → Fin (n' j),
      ∑ a : Fin (n' k), Matrix.modeProd k M G (e₁.symm (a, rest)) *
          Matrix.modeProd k M G (e₁.symm (a, rest)) ≤
        Matrix.spectralNorm M ^ 2 *
          ∑ j : Fin (n k), G (e₂.symm (j, eRest rest)) * G (e₂.symm (j, eRest rest)) :=
            fun rest ↦ by
    have h1 : (∑ a : Fin (n' k), Matrix.modeProd k M G (e₁.symm (a, rest)) *
        Matrix.modeProd k M G (e₁.symm (a, rest))) =
        ‖M.toEuclideanLin (v (eRest rest))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv eFirst _ _ fun a ↦ ?_
      rw [hfiber a rest, Real.norm_eq_abs, sq_abs, sq]
    have h2 : ‖M.toEuclideanLin (v (eRest rest))‖ ^ 2 ≤
        Matrix.spectralNorm M ^ 2 * ‖v (eRest rest)‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (Matrix.norm_toEuclideanLin_le_spectralNorm M (v (eRest rest))) 2
    have h3 : ‖v (eRest rest)‖ ^ 2 =
        ∑ j : Fin (n k), G (e₂.symm (j, eRest rest)) * G (e₂.symm (j, eRest rest)) := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [v, Real.norm_eq_abs, sq]
    exact h1.trans_le (h2.trans_eq (congrArg (Matrix.spectralNorm M ^ 2 * ·) h3))
  calc ∑ i : (j : Fin d) → Fin (n' j), Matrix.modeProd k M G i * Matrix.modeProd k M G i
    _ = ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n' j), ∑ a : Fin (n' k),
        Matrix.modeProd k M G (e₁.symm (a, rest)) *
          Matrix.modeProd k M G (e₁.symm (a, rest)) := by
        rw [← e₁.symm.sum_comp, Fintype.sum_prod_type_right]
    _ ≤ ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n' j), Matrix.spectralNorm M ^ 2 *
        ∑ j : Fin (n k), G (e₂.symm (j, eRest rest)) * G (e₂.symm (j, eRest rest)) :=
        Finset.sum_le_sum fun rest _ ↦ hrow rest
    _ = Matrix.spectralNorm M ^ 2 * ∑ rest' : (j : {j : Fin d // j ≠ k}) → Fin (n j),
        ∑ j : Fin (n k), G (e₂.symm (j, rest')) * G (e₂.symm (j, rest')) := by
        rw [← Finset.mul_sum]
        exact congrArg (Matrix.spectralNorm M ^ 2 * ·) (eRest.sum_comp fun rest' ↦
          ∑ j : Fin (n k), G (e₂.symm (j, rest')) * G (e₂.symm (j, rest')))
    _ = Matrix.spectralNorm M ^ 2 * ∑ θ : (j : Fin d) → Fin (n j), G θ * G θ := by
        rw [← e₂.symm.sum_comp, Fintype.sum_prod_type_right]

private lemma frobeniusNorm_castDimTensor {d : ℕ} {n₁ n₂ : Fin d → ℕ} (h : n₁ = n₂)
    (G : ((k : Fin d) → Fin (n₁ k)) → ℝ) :
    Matrix.frobeniusNorm (Matrix.castDimTensor h G) = Matrix.frobeniusNorm G := by
  subst h; simp [Matrix.castDimTensor_rfl]

private lemma spectralNorm_submatrix_cast_right {m a b : ℕ} (h : a = b)
    (M : Matrix (Fin m) (Fin b) ℝ) :
    Matrix.spectralNorm (M.submatrix id (Fin.cast h)) = Matrix.spectralNorm M := by
  subst h; rfl

private lemma frobeniusNorm_multilinearContract_le {d : ℕ} {n m : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) ℝ)
    (G : ((k : Fin d) → Fin (n k)) → ℝ) :
    Matrix.frobeniusNorm (Matrix.multilinearContract U G) ≤
      (∏ k : Fin d, Matrix.spectralNorm (U k)) * Matrix.frobeniusNorm G := by
  have hseq : ∀ (s : ℕ) (hs : s ≤ d), Matrix.frobeniusNorm (Matrix.seqModeProd U G s hs) ≤
      (∏ k : Fin d, if k.1 < s then Matrix.spectralNorm (U k) else 1) *
        Matrix.frobeniusNorm G := by
    intro s hs; induction s with
    | zero => rw [Matrix.seqModeProd_zero, frobeniusNorm_castDimTensor]; simp
    | succ s ih =>
      rw [Matrix.seqModeProd_succ, frobeniusNorm_castDimTensor]
      have hstep := (frobeniusNorm_modeProd_le ⟨s, hs⟩
        ((U ⟨s, hs⟩).submatrix id (Fin.cast (Matrix.seqModeProdDim_apply_ge n m (Nat.lt_irrefl s))))
        (Matrix.seqModeProd U G s (Nat.le_of_succ_le hs))).trans
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hs)) (Matrix.spectralNorm_nonneg _))
      rw [spectralNorm_submatrix_cast_right] at hstep
      refine hstep.trans_eq ?_; rw [← mul_assoc]; congr 1
      let k₀ : Fin d := ⟨s, hs⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun k : Fin d ↦ if k.1 < s + 1 then Matrix.spectralNorm (U k) else 1)
          (Finset.mem_univ k₀)]
      simp only [Nat.lt_irrefl s, ↓reduceIte, Nat.lt_succ_self s, one_mul, k₀]
      refine congrArg (Matrix.spectralNorm (U k₀) * ·) (Finset.prod_congr rfl fun k hk ↦ ?_)
      have hne : k.1 ≠ s := fun heq ↦ Finset.ne_of_mem_erase hk (Fin.ext heq)
      simp [show k.1 < s ↔ k.1 < s + 1 by omega]
  rw [← Matrix.seqModeProd_eq_multilinearContract U G, frobeniusNorm_castDimTensor]
  exact (hseq d le_rfl).trans_eq (congrArg (· * Matrix.frobeniusNorm G)
    (Finset.prod_congr rfl fun k _ ↦ by simp [k.2]))

private lemma multilinearContract_update_sub {d : ℕ} {n r : Fin d → ℕ}
    (F : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (k₀ : Fin d) (A B : Matrix (Fin (n k₀)) (Fin (r k₀)) ℝ)
    (C : ((k : Fin d) → Fin (r k)) → ℝ) :
    Matrix.multilinearContract (Function.update F k₀ A) C -
        Matrix.multilinearContract (Function.update F k₀ B) C =
      Matrix.multilinearContract (Function.update F k₀ (A - B)) C := by
  ext i
  simp only [Pi.sub_apply, Matrix.multilinearContract_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase Finset.univ
      (fun k : Fin d ↦ Function.update F k₀ B k (i k) (θ k)) (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase Finset.univ
      (fun k : Fin d ↦ Function.update F k₀ (A - B) k (i k) (θ k)) (Finset.mem_univ k₀)]
  simp only [Function.update_self, Matrix.sub_apply]
  have h1 : (∏ k ∈ Finset.univ.erase k₀, Function.update F k₀ A k (i k) (θ k)) =
      ∏ k ∈ Finset.univ.erase k₀, F k (i k) (θ k) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h2 : (∏ k ∈ Finset.univ.erase k₀, Function.update F k₀ B k (i k) (θ k)) =
      ∏ k ∈ Finset.univ.erase k₀, F k (i k) (θ k) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h3 : (∏ k ∈ Finset.univ.erase k₀, Function.update F k₀ (A - B) k (i k) (θ k)) =
      ∏ k ∈ Finset.univ.erase k₀, F k (i k) (θ k) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h1, h2, h3]; ring

private lemma zero_mem_lowRankFrobeniusSup_set {d : ℕ} (n r : Fin d → ℕ)
    (Z : ((k : Fin d) → Fin (n k)) → ℝ) :
    (0 : ℝ) ∈ {t : ℝ | ∃ M : ((k : Fin d) → Fin (n k)) → ℝ,
      (∀ k : Fin d, (Matrix.modeUnfold k M).rank ≤ 2 * r k) ∧
      Matrix.frobeniusNorm M ≤ 1 ∧ t = Matrix.frobeniusInner Z M} := by
  refine ⟨0, fun k ↦ ?_, by simp, by simp⟩
  have h0 : Matrix.modeUnfold k (0 : ((j : Fin d) → Fin (n j)) → ℝ) = 0 := by
    ext i rest; simp [Matrix.modeUnfold_apply]
  rw [h0, Matrix.rank_zero]; exact Nat.zero_le _

private noncomputable def lowRankFrobeniusSup {d : ℕ} (n r : Fin d → ℕ)
    (Z : ((k : Fin d) → Fin (n k)) → ℝ) : ℝ :=
  sSup {t : ℝ | ∃ M : ((k : Fin d) → Fin (n k)) → ℝ,
    (∀ k : Fin d, (Matrix.modeUnfold k M).rank ≤ 2 * r k) ∧
    Matrix.frobeniusNorm M ≤ 1 ∧ t = Matrix.frobeniusInner Z M}

private lemma lowRankFrobeniusSup_nonneg_and_bddAbove {d : ℕ} (n r : Fin d → ℕ)
    (Z : ((k : Fin d) → Fin (n k)) → ℝ) :
    0 ≤ lowRankFrobeniusSup n r Z ∧
      BddAbove {t : ℝ | ∃ M : ((k : Fin d) → Fin (n k)) → ℝ,
        (∀ k : Fin d, (Matrix.modeUnfold k M).rank ≤ 2 * r k) ∧
        Matrix.frobeniusNorm M ≤ 1 ∧ t = Matrix.frobeniusInner Z M} := by
  have hbdd : BddAbove {t : ℝ | ∃ M : ((k : Fin d) → Fin (n k)) → ℝ,
      (∀ k : Fin d, (Matrix.modeUnfold k M).rank ≤ 2 * r k) ∧
      Matrix.frobeniusNorm M ≤ 1 ∧ t = Matrix.frobeniusInner Z M} := by
    refine ⟨Matrix.frobeniusNorm Z, ?_⟩
    rintro t ⟨M, _, hMnorm, rfl⟩
    exact (le_abs_self _).trans ((Matrix.abs_frobeniusInner_le_mul_frobeniusNorm Z M).trans
      ((mul_le_mul_of_nonneg_left hMnorm (Matrix.frobeniusNorm_nonneg Z)).trans_eq (mul_one _)))
  exact ⟨le_csSup hbdd (zero_mem_lowRankFrobeniusSup_set n r Z), hbdd⟩

private lemma aemeasurable_lowRankFrobeniusSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (n r : Fin d → ℕ) {Z : Ω → ((k : Fin d) → Fin (n k)) → ℝ}
    (hZ : ∀ ω, AEMeasurable (fun ω' ↦ Z ω' ω) P) :
    AEMeasurable (fun ω' ↦ lowRankFrobeniusSup n r (Z ω')) P := by
  have hsub_le : ∀ Z₁ Z₂ : ((k : Fin d) → Fin (n k)) → ℝ,
      lowRankFrobeniusSup n r Z₁ - lowRankFrobeniusSup n r Z₂ ≤
        Matrix.frobeniusNorm (Z₁ - Z₂) := fun Z₁ Z₂ ↦ by
    obtain ⟨_, hbdd₂⟩ := lowRankFrobeniusSup_nonneg_and_bddAbove n r Z₂
    have hle : lowRankFrobeniusSup n r Z₁ ≤
        lowRankFrobeniusSup n r Z₂ + Matrix.frobeniusNorm (Z₁ - Z₂) := by
      refine csSup_le ⟨0, zero_mem_lowRankFrobeniusSup_set n r Z₁⟩ ?_
      rintro t ⟨M, hMrank, hMnorm, rfl⟩
      have h1 : Matrix.frobeniusInner Z₂ M ≤ lowRankFrobeniusSup n r Z₂ :=
        le_csSup hbdd₂ ⟨M, hMrank, hMnorm, rfl⟩
      have h2 : Matrix.frobeniusInner (Z₁ - Z₂) M ≤ Matrix.frobeniusNorm (Z₁ - Z₂) :=
        (le_abs_self _).trans ((Matrix.abs_frobeniusInner_le_mul_frobeniusNorm _ _).trans
          ((mul_le_mul_of_nonneg_left hMnorm (Matrix.frobeniusNorm_nonneg _)).trans_eq (mul_one _)))
      have hsplit : Matrix.frobeniusInner Z₁ M =
          Matrix.frobeniusInner Z₂ M + Matrix.frobeniusInner (Z₁ - Z₂) M := by
        rw [← Matrix.frobeniusInner_add_left, add_sub_cancel]
      linarith
    linarith
  let f : EuclideanSpace ℝ ((k : Fin d) → Fin (n k)) → ℝ :=
    fun x ↦ lowRankFrobeniusSup n r x.ofLp
  have hcont : Continuous f := Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hnorm : Matrix.frobeniusNorm (y.ofLp - x.ofLp) < ε := by
      have heq : Matrix.frobeniusNorm (y.ofLp - x.ofLp) = dist y x := by
        rw [dist_eq_norm, ← Matrix.norm_tensorEuclideanEquiv]; congr 1; ext i; simp
      rwa [heq]
    have h1 := hsub_le y.ofLp x.ofLp
    have h2 : lowRankFrobeniusSup n r x.ofLp - lowRankFrobeniusSup n r y.ofLp ≤
        Matrix.frobeniusNorm (y.ofLp - x.ofLp) := by
      have h := hsub_le x.ofLp y.ofLp; rwa [← Matrix.frobeniusNorm_neg, neg_sub] at h
    constructor <;> linarith⟩
  let toLpFun : (((k : Fin d) → Fin (n k)) → ℝ) → EuclideanSpace ℝ ((k : Fin d) → Fin (n k)) :=
    (EuclideanSpace.equiv ((k : Fin d) → Fin (n k)) ℝ).symm
  exact (hcont.aemeasurable (μ := Measure.map (fun ω' ↦ toLpFun (Z ω')) P)).comp_aemeasurable
    (((EuclideanSpace.equiv ((k : Fin d) → Fin (n k)) ℝ).symm.continuous.aemeasurable
      (μ := Measure.map Z P)).comp_aemeasurable (aemeasurable_pi_iff.mpr hZ))

private lemma frobeniusInner_le_frobeniusNorm_mul_sup {d : ℕ} (n r : Fin d → ℕ)
    (Z T : ((k : Fin d) → Fin (n k)) → ℝ)
    (hTrank : ∀ k : Fin d, (Matrix.modeUnfold k T).rank ≤ 2 * r k) :
    Matrix.frobeniusInner Z T ≤ Matrix.frobeniusNorm T * lowRankFrobeniusSup n r Z := by
  rcases eq_or_lt_of_le (Matrix.frobeniusNorm_nonneg T) with h0 | hpos
  · simp [(Matrix.frobeniusNorm_eq_zero T).mp h0.symm]
  · let W : ((k : Fin d) → Fin (n k)) → ℝ := (Matrix.frobeniusNorm T)⁻¹ • T
    have hWrank : ∀ k : Fin d, (Matrix.modeUnfold k W).rank ≤ 2 * r k := fun k ↦ by
      have hunf : Matrix.modeUnfold k W =
          Matrix.diagonal (fun _ : Fin (n k) ↦ (Matrix.frobeniusNorm T)⁻¹) *
            Matrix.modeUnfold k T := by
        ext i rest; simp [W, Matrix.modeUnfold_apply]
      exact hunf ▸ (Matrix.rank_mul_le_right _ (Matrix.modeUnfold k T)).trans (hTrank k)
    have hWnorm : Matrix.frobeniusNorm W ≤ 1 := by
      rw [Matrix.frobeniusNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hle := le_csSup (lowRankFrobeniusSup_nonneg_and_bddAbove n r Z).2 ⟨W, hWrank, hWnorm, rfl⟩
    have hinner : Matrix.frobeniusInner Z T =
        Matrix.frobeniusNorm T * Matrix.frobeniusInner Z W := by
      simp only [W, Matrix.frobeniusInner_smul_right]
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact hinner ▸ mul_le_mul_of_nonneg_left hle hpos.le

private lemma frobeniusInner_multilinearContract_sub_le {d : ℕ} {n r r' : Fin d → ℕ}
    (hr' : ∀ k : Fin d, r' k ≤ 2 * r k)
    (U U_net : (k : Fin d) → Matrix (Fin (n k)) (Fin (r' k)) ℝ)
    (C C_net : ((k : Fin d) → Fin (r' k)) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hU : ∀ k : Fin d, Matrix.spectralNorm (U k) ≤ 1)
    (hU_net : ∀ k : Fin d, Matrix.spectralNorm (U_net k) ≤ 1)
    (hUdiff : ∀ k : Fin d, Matrix.spectralNorm (U k - U_net k) ≤ ε)
    (hC : Matrix.frobeniusNorm C ≤ 1) (hCdiff : Matrix.frobeniusNorm (C - C_net) ≤ ε)
    (Z : ((k : Fin d) → Fin (n k)) → ℝ) :
    Matrix.frobeniusInner Z
        (Matrix.multilinearContract U C - Matrix.multilinearContract U_net C_net) ≤
      (d + 1 : ℝ) * ε * lowRankFrobeniusSup n r Z := by
  obtain ⟨hS_nonneg, _⟩ := lowRankFrobeniusSup_nonneg_and_bddAbove n r Z
  rw [show Matrix.multilinearContract U C - Matrix.multilinearContract U_net C_net =
    (Matrix.multilinearContract U C - Matrix.multilinearContract U_net C) +
      Matrix.multilinearContract U_net (C - C_net) by rw [Matrix.multilinearContract_sub]; abel,
    Matrix.frobeniusInner_add_right]
  have hcore_rank : ∀ k : Fin d,
      (Matrix.modeUnfold k (Matrix.multilinearContract U_net (C - C_net))).rank ≤
        2 * r k := fun k ↦
    ((⟨C - C_net, U_net⟩ : Matrix.TuckerDecomp d n r' ℝ).rank_modeUnfold_eval_le k).trans (hr' k)
  have hcore_norm : Matrix.frobeniusNorm (Matrix.multilinearContract U_net (C - C_net)) ≤ ε := by
    refine (frobeniusNorm_multilinearContract_le U_net (C - C_net)).trans ?_
    have hprod : (∏ k : Fin d, Matrix.spectralNorm (U_net k)) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ Matrix.spectralNorm_nonneg _) fun k _ ↦ hU_net k
    exact (mul_le_mul hprod hCdiff (Matrix.frobeniusNorm_nonneg _) zero_le_one).trans_eq (one_mul ε)
  have hcore_le := (frobeniusInner_le_frobeniusNorm_mul_sup n r Z _ hcore_rank).trans
    (mul_le_mul_of_nonneg_right hcore_norm hS_nonneg)
  let hybrid : ℕ → (k : Fin d) → Matrix (Fin (n k)) (Fin (r' k)) ℝ :=
    fun s k ↦ if k.1 < s then U_net k else U k
  have htel : Matrix.multilinearContract U C - Matrix.multilinearContract U_net C =
      ∑ s ∈ Finset.range d, (Matrix.multilinearContract (hybrid s) C -
        Matrix.multilinearContract (hybrid (s + 1)) C) := by
    rw [show U = hybrid 0 from funext fun k ↦ by simp [hybrid],
      show U_net = hybrid d from funext fun k ↦ by simp [hybrid, k.2]]
    exact (Finset.sum_range_sub' (fun s ↦ Matrix.multilinearContract (hybrid s) C) d).symm
  have hfac_le : Matrix.frobeniusInner Z
      (Matrix.multilinearContract U C - Matrix.multilinearContract U_net C) ≤
      (d : ℝ) * (ε * lowRankFrobeniusSup n r Z) := by
    rw [htel, Matrix.frobeniusInner_sum_right]
    calc ∑ s ∈ Finset.range d, Matrix.frobeniusInner Z
          (Matrix.multilinearContract (hybrid s) C -
            Matrix.multilinearContract (hybrid (s + 1)) C)
      _ ≤ ∑ _s ∈ Finset.range d, ε * lowRankFrobeniusSup n r Z :=
          Finset.sum_le_sum fun s hs ↦ by
            let k₀ : Fin d := ⟨s, Finset.mem_range.mp hs⟩
            have hhyb_s : hybrid s = Function.update (hybrid s) k₀ (U k₀) := funext fun k ↦ by
              by_cases hk : k = k₀
              · subst hk; simp [hybrid, k₀]
              · rw [Function.update_of_ne hk]
            have hhyb_succ : hybrid (s + 1) = Function.update (hybrid s) k₀ (U_net k₀) :=
                funext fun k ↦ by
              by_cases hk : k = k₀
              · subst hk; simp [hybrid, k₀]
              · have hne : k.1 ≠ s := fun heq ↦ hk (Fin.ext heq)
                simp [Function.update_of_ne hk, hybrid, show k.1 < s + 1 ↔ k.1 < s by omega]
            have hdiff_eq : Matrix.multilinearContract (hybrid s) C -
                Matrix.multilinearContract (hybrid (s + 1)) C =
                Matrix.multilinearContract (Function.update (hybrid s) k₀ (U k₀ - U_net k₀))
                  C := by
              conv_lhs => rw [hhyb_s, hhyb_succ]
              exact multilinearContract_update_sub (hybrid s) k₀ (U k₀) (U_net k₀) C
            rw [hdiff_eq]
            have hrank_s : ∀ k : Fin d, (Matrix.modeUnfold k (Matrix.multilinearContract
                (Function.update (hybrid s) k₀ (U k₀ - U_net k₀)) C)).rank ≤ 2 * r k := fun k ↦
              ((⟨C, Function.update (hybrid s) k₀ (U k₀ - U_net k₀)⟩ :
                Matrix.TuckerDecomp d n r' ℝ).rank_modeUnfold_eval_le k).trans (hr' k)
            have hnorm_s : Matrix.frobeniusNorm (Matrix.multilinearContract
                (Function.update (hybrid s) k₀ (U k₀ - U_net k₀)) C) ≤ ε := by
              refine (frobeniusNorm_multilinearContract_le _ C).trans ?_
              have hprod_le : (∏ k : Fin d, Matrix.spectralNorm
                  (Function.update (hybrid s) k₀ (U k₀ - U_net k₀) k)) ≤ ε := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
                  Function.update_self]
                have hrest_le : (∏ k ∈ Finset.univ.erase k₀, Matrix.spectralNorm
                    (Function.update (hybrid s) k₀ (U k₀ - U_net k₀) k)) ≤ 1 := by
                  refine Finset.prod_le_one₀ (fun k _ ↦ Matrix.spectralNorm_nonneg _)
                    fun k hk ↦ ?_
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
                  dsimp only [hybrid]
                  split_ifs <;> [exact hU_net k; exact hU k]
                exact (mul_le_mul (hUdiff k₀) hrest_le
                  (Finset.prod_nonneg fun k _ ↦ Matrix.spectralNorm_nonneg _) hε).trans_eq
                  (mul_one ε)
              exact (mul_le_mul hprod_le hC (Matrix.frobeniusNorm_nonneg C) hε).trans_eq (mul_one ε)
            exact (frobeniusInner_le_frobeniusNorm_mul_sup n r Z _ hrank_s).trans
              (mul_le_mul_of_nonneg_right hnorm_s hS_nonneg)
      _ = (d : ℝ) * (ε * lowRankFrobeniusSup n r Z) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

private lemma ae_eq_zero_of_isSubgaussianMomentBounded_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : IsSubgaussianMomentBounded X P 0) : X =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ X ω ^ 2) P := hX.memLp_two.integrable_sq
  have hmom := hX.integral_abs_rpow_le (p := 2) one_le_two
  simp only [Real.rpow_two, sq_abs, zero_mul, zero_pow (by omega : 2 ≠ 0)] at hmom
  have hzero : ∫ ω, X ω ^ 2 ∂P = 0 :=
    le_antisymm hmom (integral_nonneg fun ω ↦ sq_nonneg (X ω))
  have hae : (fun ω ↦ X ω ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg (X ω)) hint).mp hzero
  filter_upwards [hae] with ω hω using sq_eq_zero_iff.mp hω

/-- Non-asymptotic concentration for the supremum of inner products of a tensor `Z` with
independent centered `IsSubgaussianMomentBounded` entries over the unit Frobenius ball of tensors
with mode-`k` unfolding rank at most `2 * r k`. -/
theorem exists_const_measureReal_sup_frobeniusInner_lowRank_le (d : ℕ) :
    ∃ C_d c_d : ℝ, 0 < C_d ∧ 0 < c_d ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n r : Fin d → ℕ} {Z : Ω → ((k : Fin d) → Fin (n k)) → ℝ} {σ : ℝ},
        0 ≤ σ → iIndepFun (fun ω ω' ↦ Z ω' ω) P →
        (∀ ω, ∫ ω', Z ω' ω ∂P = 0) →
        (∀ ω, IsSubgaussianMomentBounded (fun ω' ↦ Z ω' ω) P σ) →
        1 - Real.exp (-c_d * (∑ k : Fin d, (n k * r k : ℝ))) ≤
          P.real {ω' |
            sSup {t : ℝ | ∃ M : ((k : Fin d) → Fin (n k)) → ℝ,
              (∀ k : Fin d, (Matrix.modeUnfold k M).rank ≤ 2 * r k) ∧
              Matrix.frobeniusNorm M ≤ 1 ∧
              t = Matrix.frobeniusInner (Z ω') M} ≤
            C_d * σ * Real.sqrt ((∏ k : Fin d, (r k : ℝ)) + ∑ k : Fin d, (n k * r k : ℝ))} := by
  let C_d : ℝ := Real.sqrt (256 * ((2 ^ d + 3 : ℝ) * Real.log (4 * d + 5) + 1))
  have hlog_pos : 0 < Real.log (4 * d + 5) := Real.log_pos (by linarith)
  have hCd_pos : 0 < C_d := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C_d, 1, hCd_pos, zero_lt_one, ?_⟩
  intro Ω _ P _ n r Z σ hσ hindep hmean hsubg
  change 1 - Real.exp (-(1 : ℝ) * (∑ k : Fin d, (n k * r k : ℝ))) ≤
    P.real {ω' | lowRankFrobeniusSup n r (Z ω') ≤
      C_d * σ * Real.sqrt ((∏ k : Fin d, (r k : ℝ)) + ∑ k : Fin d, (n k * r k : ℝ))}
  let M_dim : ℝ := (∏ k : Fin d, (r k : ℝ)) + ∑ k : Fin d, (n k * r k : ℝ)
  let τ : ℝ := C_d * σ * Real.sqrt M_dim
  by_cases hsum_zero : ∑ k : Fin d, n k * r k = 0
  · have hsum_real : (∑ k : Fin d, (n k * r k : ℝ)) = 0 := by exact_mod_cast hsum_zero
    simp [hsum_real]
  · have hMdim_ge : 1 ≤ M_dim := by
      have h1 : (1 : ℝ) ≤ ∑ k : Fin d, (n k * r k : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hsum_zero
      have h2 : (0 : ℝ) ≤ ∏ k : Fin d, (r k : ℝ) := Finset.prod_nonneg fun k _ ↦ Nat.cast_nonneg _
      linarith
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · have hτ0 : τ = 0 := by simp [τ]
      have hnull_compl : P ({ω' | lowRankFrobeniusSup n r (Z ω') ≤ τ}ᶜ) = 0 := by
        refine measure_mono_null (fun ω' hmem ↦ ?_)
          (measure_iUnion_null fun ω ↦
            ae_iff.mp (ae_eq_zero_of_isSubgaussianMomentBounded_zero (hsubg ω)))
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hτ0] at hmem
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        by_contra! hall
        have hS0 : lowRankFrobeniusSup n r (Z ω') = 0 := by
          have hZ0 : Z ω' = 0 := funext hall
          rw [hZ0]
          exact le_antisymm
            (csSup_le ⟨0, zero_mem_lowRankFrobeniusSup_set n r 0⟩ fun t ⟨M, _, _, ht⟩ ↦ by
              simp [ht])
            (lowRankFrobeniusSup_nonneg_and_bddAbove n r 0).1
        linarith
      rw [← compl_compl {ω' | lowRankFrobeniusSup n r (Z ω') ≤ τ},
        probReal_compl_eq_one_sub₀ (NullMeasurableSet.of_null hnull_compl)]
      simp only [Measure.real, hnull_compl, ENNReal.toReal_zero, sub_zero]
      linarith [Real.exp_pos (-(1 : ℝ) * (∑ k : Fin d, (n k * r k : ℝ)))]
    · have hτ_pos : 0 < τ := mul_pos (mul_pos hCd_pos hσ_pos) (Real.sqrt_pos.mpr (by linarith))
      let r' : Fin d → ℕ := fun k ↦ min (2 * r k) (n k)
      have hr'_le_2r : ∀ k : Fin d, r' k ≤ 2 * r k := fun k ↦ min_le_left _ _
      let ε : ℝ := 1 / (2 * (d + 1 : ℝ))
      have hε_pos : 0 < ε := by positivity
      obtain ⟨N₀, hN₀_ne, hN₀_ball, hN₀_cov, hN₀_card⟩ :=
        exists_finset_isCover_euclideanPi_closedBall r' hε_pos
      choose N hN_ne hN_ball hN_cov hN_card using
        fun k ↦ exists_finset_isCover_spectralNorm_closedBall (n k) (r' k) hε_pos
      let S_net := N₀ ×ˢ Fintype.piFinset N
      have hS_net_ne : S_net.Nonempty := hN₀_ne.product (Fintype.piFinset_nonempty.mpr hN_ne)
      let tensorOfNet : EuclideanSpace ℝ ((k : Fin d) → Fin (r' k)) ×
          ((k : Fin d) → Matrix (Fin (n k)) (Fin (r' k)) ℝ) →
          ((k : Fin d) → Fin (n k)) → ℝ :=
        fun p ↦ Matrix.multilinearContract p.2 p.1.ofLp
      have hnet_norm : ∀ p ∈ S_net, Matrix.frobeniusNorm (tensorOfNet p) ≤ 1 := fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        rw [Fintype.mem_piFinset] at hp2
        refine (frobeniusNorm_multilinearContract_le p.2 p.1.ofLp).trans ?_
        have hprod : (∏ k : Fin d, Matrix.spectralNorm (p.2 k)) ≤ 1 :=
          Finset.prod_le_one₀ (fun k _ ↦ Matrix.spectralNorm_nonneg _) fun k _ ↦
            hN_ball k (p.2 k) (hp2 k)
        have hcore : Matrix.frobeniusNorm p.1.ofLp ≤ 1 := by
          have hp1_eq : Matrix.tensorEuclideanEquiv p.1.ofLp = p.1 := by ext i; simp
          rw [Matrix.frobeniusNorm_eq_norm, hp1_eq]; exact hN₀_ball p.1 hp1
        exact (mul_le_mul hprod hcore (Matrix.frobeniusNorm_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      have hnet_approx : ∀ ω', lowRankFrobeniusSup n r (Z ω') ≤
          2 * S_net.sup' hS_net_ne (fun p ↦ |Matrix.frobeniusInner (Z ω') (tensorOfNet p)|) := by
        intro ω'
        let supNet := S_net.sup' hS_net_ne (fun p ↦ |Matrix.frobeniusInner (Z ω') (tensorOfNet p)|)
        have hhalf : lowRankFrobeniusSup n r (Z ω') ≤
            supNet + (1 / 2 : ℝ) * lowRankFrobeniusSup n r (Z ω') := by
          refine csSup_le ⟨0, zero_mem_lowRankFrobeniusSup_set n r (Z ω')⟩ ?_
          rintro t ⟨M, hMrank, hMnorm, rfl⟩
          let T := Matrix.hosvd M (fun k ↦ 2 * r k)
          have hTeval : T.eval = M := by
            have hdiff := Matrix.frobeniusNorm_sub_hosvd_eval_le_sqrt_mul_of_rank_le M hMrank
            simp only [sub_self, Matrix.frobeniusNorm_zero, mul_zero] at hdiff
            exact (sub_eq_zero.mp ((Matrix.frobeniusNorm_eq_zero (M - T.eval)).mp
              (le_antisymm hdiff (Matrix.frobeniusNorm_nonneg _)))).symm
          have hTorth : T.IsOrthogonal := Matrix.isOrthogonal_hosvd M (fun k ↦ 2 * r k)
          have hTcore_norm : Matrix.frobeniusNorm T.core ≤ 1 := by
            rw [← Matrix.TuckerDecomp.frobeniusNorm_eval_eq_frobeniusNorm_core hTorth, hTeval]
            exact hMnorm
          obtain ⟨C_net, hC_net_mem, hC_net_dist⟩ := hN₀_cov (Matrix.tensorEuclideanEquiv T.core)
            (by rw [Matrix.norm_tensorEuclideanEquiv]; exact hTcore_norm)
          choose U_net hU_net_mem hU_net_dist using
            fun k ↦ hN_cov k (T.factors k) (hTorth k).spectralNorm_le_one
          have hCdiff : Matrix.frobeniusNorm (T.core - C_net.ofLp) ≤ ε := by
            have heq : Matrix.frobeniusNorm (T.core - C_net.ofLp) =
                ‖Matrix.tensorEuclideanEquiv T.core - C_net‖ := by
              rw [Matrix.frobeniusNorm_eq_norm]; congr 1; ext i
              simp only [Matrix.ofLp_tensorEuclideanEquiv, Pi.sub_apply, WithLp.ofLp_sub]
            exact heq ▸ hC_net_dist
          have hsub_le := frobeniusInner_multilinearContract_sub_le hr'_le_2r T.factors U_net
            T.core C_net.ofLp hε_pos.le (fun k ↦ (hTorth k).spectralNorm_le_one)
            (fun k ↦ hN_ball k (U_net k) (hU_net_mem k)) hU_net_dist hTcore_norm hCdiff (Z ω')
          rw [show (d + 1 : ℝ) * ε = 1 / 2 by
            dsimp only [ε]
            have hne : (d + 1 : ℝ) ≠ 0 := by positivity
            field_simp] at hsub_le
          have hinner_split : Matrix.frobeniusInner (Z ω') M =
              Matrix.frobeniusInner (Z ω') (tensorOfNet (C_net, U_net)) +
              Matrix.frobeniusInner (Z ω')
                (Matrix.multilinearContract T.factors T.core -
                  Matrix.multilinearContract U_net C_net.ofLp) := by
            rw [← Matrix.frobeniusInner_add_right, add_sub_cancel, ← T.eval_def, hTeval]
          have hnet_le : Matrix.frobeniusInner (Z ω') (tensorOfNet (C_net, U_net)) ≤ supNet :=
            (le_abs_self _).trans (Finset.le_sup'
              (fun p ↦ |Matrix.frobeniusInner (Z ω') (tensorOfNet p)|)
              (Finset.mem_product.mpr ⟨hC_net_mem, Fintype.mem_piFinset.mpr hU_net_mem⟩))
          linarith
        change lowRankFrobeniusSup n r (Z ω') ≤ 2 * supNet; linarith
      have hsub_event : {ω' | τ < lowRankFrobeniusSup n r (Z ω')} ⊆
          {ω' | τ / 2 < S_net.sup' hS_net_ne
            (fun p ↦ |Matrix.frobeniusInner (Z ω') (tensorOfNet p)|)} := fun ω' hω' ↦ by
        change τ < lowRankFrobeniusSup n r (Z ω') at hω'
        change τ / 2 < S_net.sup' hS_net_ne
          (fun p ↦ |Matrix.frobeniusInner (Z ω') (tensorOfNet p)|)
        linarith [hnet_approx ω']
      have hsubg_net : ∀ p ∈ S_net,
          HasSubgaussianMGF (fun ω' ↦ Matrix.frobeniusInner (Z ω') (tensorOfNet p))
            ⟨(Real.sqrt 32 * σ) ^ 2, sq_nonneg (Real.sqrt 32 * σ)⟩ P := fun p hp ↦ by
        let w : ((k : Fin d) → Fin (n k)) → ℝ≥0 :=
          fun ω ↦ ⟨tensorOfNet p ω ^ 2, sq_nonneg (tensorOfNet p ω)⟩
        let c₀ : ℝ≥0 := ⟨32 * σ ^ 2, by positivity⟩
        have hsum_p := HasSubgaussianMGF.sum_of_iIndepFun
          (hindep.comp (fun ω x ↦ tensorOfNet p ω * x) fun _ ↦ measurable_const.mul measurable_id)
          (s := Finset.univ) fun ω _ ↦
            (((hsubg ω).hasSubgaussianMGF_of_integral_eq_zero (hmean ω)).const_mul
              (tensorOfNet p ω) :
              HasSubgaussianMGF (fun ω' ↦ tensorOfNet p ω * Z ω' ω) (w ω * c₀) P)
        have hproxy_le : (∑ ω : (k : Fin d) → Fin (n k), w ω * c₀) ≤
            ⟨(Real.sqrt 32 * σ) ^ 2, sq_nonneg (Real.sqrt 32 * σ)⟩ := by
          refine NNReal.coe_le_coe.mp ?_
          rw [NNReal.coe_sum]; simp_rw [NNReal.coe_mul]; rw [← Finset.sum_mul]
          have hnorm_sq : (∑ ω : (k : Fin d) → Fin (n k), (w ω : ℝ)) ≤ 1 := by
            have h1 := pow_le_pow_left₀ (Matrix.frobeniusNorm_nonneg _) (hnet_norm p hp) 2
            rw [one_pow, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def] at h1
            simp_rw [← sq] at h1; exact h1
          exact (mul_le_mul_of_nonneg_right hnorm_sq c₀.coe_nonneg).trans_eq
            (by
              change 1 * (32 * σ ^ 2) = (Real.sqrt 32 * σ) ^ 2
              rw [mul_pow, Real.sq_sqrt (by norm_num), one_mul])
        exact (hsum_p.mono hproxy_le).congr (ae_of_all _ fun ω' ↦ by
          simp only [Function.comp_apply, Matrix.frobeniusInner_def, mul_comm])
      have htail_net := measureReal_sup'_abs_gt_le_of_hasSubgaussianMGF hS_net_ne
        (by positivity : 0 < Real.sqrt 32 * σ) hsubg_net (by positivity : 0 ≤ τ / 2)
      have hB_eq : 1 + 2 / ε = 4 * d + 5 := by
        have hne : (d + 1 : ℝ) ≠ 0 := by positivity
        dsimp only [ε]; field_simp; ring
      have hB_ge_one : (1 : ℝ) ≤ 4 * d + 5 := by linarith
      have hprod_r' : (∏ k : Fin d, r' k) ≤ 2 ^ d * ∏ k : Fin d, r k :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun k _ ↦ hr'_le_2r k).trans_eq
          (by rw [Finset.prod_mul_distrib]; simp)
      have hsum_r' : (∑ k : Fin d, n k * r' k) ≤ 2 * ∑ k : Fin d, n k * r k := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦
          (Nat.mul_le_mul_left (n k) (hr'_le_2r k)).trans_eq (by ring)
      let K : ℕ := 2 ^ d * ∏ k : Fin d, r k + 2 * ∑ k : Fin d, n k * r k
      have hcard_le : 2 * (S_net.card : ℝ) ≤
          Real.exp (((2 ^ d + 3 : ℝ) * Real.log (4 * d + 5)) * M_dim) := by
        have hN₀' : (N₀.card : ℝ) ≤ (4 * d + 5) ^ (2 ^ d * ∏ k : Fin d, r k) :=
          (hB_eq ▸ hN₀_card).trans (pow_le_pow_right₀ hB_ge_one hprod_r')
        have hpi' : ((Fintype.piFinset N).card : ℝ) ≤
            (4 * d + 5) ^ (2 * ∑ k : Fin d, n k * r k) := by
          rw [Fintype.card_piFinset, Nat.cast_prod]
          calc ∏ k : Fin d, ((N k).card : ℝ)
            _ ≤ ∏ k : Fin d, (4 * (d : ℝ) + 5) ^ (n k * r' k) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun k _ ↦
                  hB_eq ▸ hN_card k
            _ = (4 * (d : ℝ) + 5) ^ (∑ k : Fin d, n k * r' k) :=
                Finset.prod_pow_eq_pow_sum Finset.univ (fun k ↦ n k * r' k) (4 * (d : ℝ) + 5)
            _ ≤ (4 * (d : ℝ) + 5) ^ (2 * ∑ k : Fin d, n k * r k) :=
                pow_le_pow_right₀ hB_ge_one hsum_r'
        have hS_le : (S_net.card : ℝ) ≤ (4 * (d : ℝ) + 5) ^ K := by
          rw [Finset.card_product, Nat.cast_mul]
          exact (mul_le_mul hN₀' hpi' (Nat.cast_nonneg _) (by positivity)).trans_eq
            (pow_add (4 * (d : ℝ) + 5) _ _).symm
        have h2S_le : 2 * (S_net.card : ℝ) ≤ (4 * (d : ℝ) + 5) ^ (K + 1) :=
          (mul_le_mul (by linarith : (2 : ℝ) ≤ 4 * d + 5) hS_le
            (Nat.cast_nonneg _) (by positivity)).trans_eq (pow_succ' (4 * (d : ℝ) + 5) K).symm
        have hK_real : (K + 1 : ℝ) ≤ (2 ^ d + 3 : ℝ) * M_dim := by
          have h1 : (2 ^ d : ℝ) ≤ 2 ^ d + 2 := le_add_of_nonneg_right (by norm_num)
          have h2 : (2 : ℝ) ≤ 2 ^ d + 2 := le_add_of_nonneg_left (by positivity)
          have hK_nat : (K : ℝ) ≤ (2 ^ d + 2 : ℝ) * M_dim := by
            dsimp only [K, M_dim]; push_cast
            nlinarith [show (0 : ℝ) ≤ ∏ k : Fin d, (r k : ℝ) from
              Finset.prod_nonneg fun k _ ↦ Nat.cast_nonneg _,
              show (0 : ℝ) ≤ ∑ k : Fin d, (n k * r k : ℝ) from
              Finset.sum_nonneg fun k _ ↦ by positivity]
          linarith
        rw [show (4 * d + 5 : ℝ) ^ (K + 1) =
          Real.exp (((K + 1 : ℕ) : ℝ) * Real.log (4 * d + 5)) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]] at h2S_le
        refine h2S_le.trans (Real.exp_le_exp.mpr ?_)
        rw [show ((K + 1 : ℕ) : ℝ) = (K + 1 : ℝ) by push_cast; ring]
        exact (mul_le_mul_of_nonneg_right hK_real hlog_pos.le).trans_eq (by ring)
      have hexp_arg : -((τ / 2) ^ 2) / (2 * (Real.sqrt 32 * σ) ^ 2) =
          -(((2 ^ d + 3 : ℝ) * Real.log (4 * d + 5) + 1) * M_dim) := by
        have hCd_sq : C_d ^ 2 = 256 * ((2 ^ d + 3 : ℝ) * Real.log (4 * d + 5) + 1) :=
          Real.sq_sqrt (by positivity)
        have hMdim_sq : Real.sqrt M_dim ^ 2 = M_dim := Real.sq_sqrt (by linarith)
        have hsqrt32 : (Real.sqrt 32) ^ 2 = 32 := Real.sq_sqrt (by norm_num)
        have hσ_ne : σ ≠ 0 := hσ_pos.ne'
        calc -((τ / 2) ^ 2) / (2 * (Real.sqrt 32 * σ) ^ 2)
          _ = -(C_d ^ 2 * σ ^ 2 * Real.sqrt M_dim ^ 2) / (256 * σ ^ 2) := by
              dsimp only [τ]; rw [mul_pow, hsqrt32]; ring
          _ = -(((2 ^ d + 3 : ℝ) * Real.log (4 * d + 5) + 1) * M_dim) := by
              rw [hCd_sq, hMdim_sq]; field_simp
      have htail_bound : P.real {ω' | τ < lowRankFrobeniusSup n r (Z ω')} ≤
          Real.exp (-(1 : ℝ) * (∑ k : Fin d, (n k * r k : ℝ))) := by
        calc P.real {ω' | τ < lowRankFrobeniusSup n r (Z ω')}
          _ ≤ P.real {ω' | τ / 2 < S_net.sup' hS_net_ne
              (fun p ↦ |Matrix.frobeniusInner (Z ω') (tensorOfNet p)|)} :=
              measureReal_mono hsub_event (measure_ne_top P _)
          _ ≤ 2 * (S_net.card : ℝ) * Real.exp (-((τ / 2) ^ 2) / (2 * (Real.sqrt 32 * σ) ^ 2)) :=
              htail_net
          _ ≤ Real.exp (((2 ^ d + 3 : ℝ) * Real.log (4 * d + 5)) * M_dim) *
              Real.exp (-(((2 ^ d + 3 : ℝ) * Real.log (4 * d + 5) + 1) * M_dim)) := by
              rw [hexp_arg]; exact mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
          _ = Real.exp (-M_dim) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(1 : ℝ) * (∑ k : Fin d, (n k * r k : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_
              have hprod_nonneg : (0 : ℝ) ≤ ∏ k : Fin d, (r k : ℝ) :=
                Finset.prod_nonneg fun k _ ↦ Nat.cast_nonneg _
              dsimp only [M_dim]; linarith
      have hnm : NullMeasurableSet {ω' | τ < lowRankFrobeniusSup n r (Z ω')} P :=
        (aemeasurable_lowRankFrobeniusSup n r
          fun ω ↦ (hsubg ω).integrable.aestronglyMeasurable.aemeasurable).nullMeasurable
          measurableSet_Ioi
      rw [show {ω' | lowRankFrobeniusSup n r (Z ω') ≤ τ} =
        {ω' | τ < lowRankFrobeniusSup n r (Z ω')}ᶜ by ext ω'; simp [not_lt],
        probReal_compl_eq_one_sub₀ hnm]
      linarith

end TensorLowRankSupremum

/-! ### 3. Concrete Rademacher Product and Tensor Witnesses -/

section Witnesses

/-- Non-vacuous joint-hypothesis witness for
`ProbabilityTheory.exists_const_measureReal_sup_frobeniusInner_lowRank_le` on `2 × 2` rank-`(1, 1)`
tensors with independent centered Rademacher entries (`TauCeti.Probability.rademacherMeasure`,
`σ = 1`). -/
theorem exists_nontrivial_lowRank_rademacher_witness :
    let n : Fin 2 → ℕ := fun _ ↦ 2
    let r : Fin 2 → ℕ := fun _ ↦ 1
    let Ω := ((k : Fin 2) → Fin (n k)) → ℝ
    let P : Measure Ω := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    Nontrivial Ω ∧
      IsProbabilityMeasure P ∧
      (0 : ℝ) ≤ 1 ∧
      iIndepFun (fun ω (ω' : Ω) ↦ ω' ω) P ∧
      (∀ ω, ∫ ω' : Ω, ω' ω ∂P = 0) ∧
      (∀ ω, IsSubgaussianMomentBounded (fun ω' : Ω ↦ ω' ω) P 1) ∧
      (∀ ω, ¬ (fun ω' : Ω ↦ ω' ω) =ᵐ[P] 0) ∧
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        1 - Real.exp (-c * (∑ k : Fin 2, (n k * r k : ℝ))) ≤
          P.real {ω' : Ω |
            sSup {t : ℝ | ∃ M : ((k : Fin 2) → Fin (n k)) → ℝ,
              (∀ k : Fin 2, (Matrix.modeUnfold k M).rank ≤ 2 * r k) ∧
              Matrix.frobeniusNorm M ≤ 1 ∧
              t = Matrix.frobeniusInner ω' M} ≤
            C * 1 * Real.sqrt ((∏ k : Fin 2, (r k : ℝ)) + ∑ k : Fin 2, (n k * r k : ℝ))} := by
  intro n r Ω P
  have hP : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun (fun ω (ω' : Ω) ↦ ω' ω) P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmean : ∀ ω, ∫ ω' : Ω, ω' ω ∂P = 0 := fun ω ↦ by
    have hlaw := (measurePreserving_eval (fun _ : (k : Fin 2) → Fin (n k) ↦
      TauCeti.Probability.rademacherMeasure) ω).hasLaw
    simpa [Function.eval] using
      hlaw.integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hsubg : ∀ ω, IsSubgaussianMomentBounded (fun ω' : Ω ↦ ω' ω) P 1 := fun ω ↦
    isSubgaussianUnitVar_rademacherMeasure.isSubgaussianMomentBounded.comp_measurePreserving
      (measurePreserving_eval _ ω)
  have hne : ∀ ω, ¬ (fun ω' : Ω ↦ ω' ω) =ᵐ[P] 0 := fun ω hae ↦ by
    have hlaw := (measurePreserving_eval (fun _ : (k : Fin 2) → Fin (n k) ↦
      TauCeti.Probability.rademacherMeasure) ω).hasLaw
    have hsq1 : ∫ ω' : Ω, (ω' ω) ^ 2 ∂P = 1 := by
      have h1 := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2)
        (continuous_pow 2).aestronglyMeasurable
      simpa [Function.eval] using h1.trans isSubgaussianUnitVar_rademacherMeasure.integral_sq_eq_one
    have hsq0 : ∫ ω' : Ω, (ω' ω) ^ 2 ∂P = 0 := by
      have hae2 : (fun ω' : Ω ↦ (ω' ω) ^ 2) =ᵐ[P] 0 := by
        filter_upwards [hae] with ω' hω'
        simp [hω']
      simp [integral_congr_ae hae2]
    linarith
  obtain ⟨C, c, hC, hc, hbound⟩ := exists_const_measureReal_sup_frobeniusInner_lowRank_le 2
  exact ⟨inferInstance, hP, zero_le_one, hindep, hmean, hsubg, hne,
    C, c, hC, hc, hbound zero_le_one hindep hmean hsubg⟩

/-- Positive non-vacuity witness for the low-rank tensor Frobenius inner product supremum on
`2 × 2` matrices (`d = 2`, `n = fun _ ↦ 2`, `r = fun _ ↦ 1`). -/
theorem exists_nontrivial_lowRank_frobeniusInner_sup_pos :
    ∃ Z : ((k : Fin 2) → Fin 2) → ℝ,
      0 < sSup {t : ℝ | ∃ M : ((k : Fin 2) → Fin 2) → ℝ,
        (∀ k : Fin 2, (Matrix.modeUnfold k M).rank ≤ 2 * (1 : ℕ)) ∧
        Matrix.frobeniusNorm M ≤ 1 ∧
        t = Matrix.frobeniusInner Z M} := by
  let Z : ((k : Fin 2) → Fin 2) → ℝ :=
    Matrix.outerProd (fun _ : Fin 2 ↦ Pi.single (0 : Fin 2) (1 : ℝ))
  refine ⟨Z, ?_⟩
  obtain ⟨_, hbdd⟩ :=
    lowRankFrobeniusSup_nonneg_and_bddAbove (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 1) Z
  have hrank : ∀ k : Fin 2, (Matrix.modeUnfold k Z).rank ≤ 2 * (1 : ℕ) := fun k ↦
    (Matrix.rank_modeUnfold_le_cpRank k Z).trans
      ((Matrix.cpRank_outerProd_le_one _).trans (by omega))
  have hnorm : Matrix.frobeniusNorm Z ≤ 1 := by rw [Matrix.frobeniusNorm_outerProd]; simp
  have hinner : Matrix.frobeniusInner Z Z = 1 := by rw [Matrix.frobeniusInner_outerProd]; simp
  have hle : (1 : ℝ) ≤ sSup {t : ℝ | ∃ M : ((k : Fin 2) → Fin 2) → ℝ,
      (∀ k : Fin 2, (Matrix.modeUnfold k M).rank ≤ 2 * (1 : ℕ)) ∧
      Matrix.frobeniusNorm M ≤ 1 ∧
      t = Matrix.frobeniusInner Z M} :=
    le_csSup hbdd ⟨Z, hrank, hnorm, hinner.symm⟩
  linarith

end Witnesses

end ProbabilityTheory
