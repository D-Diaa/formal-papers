module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.SparseRandomMatrix.LazyWalk
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration

/-!
# Volumetric Nets, Light-Pair Tails, and Heavy-Block Discrepancy for Sparse Matrices

Reusable concentration and discrepancy components for centered $n \times n$ random matrices $M$
with independent bounded entries ($|M_{i, j}| \le 1$, $\mathbb{E}[M_{i, j}] = 0$,
$\mathbb{E}[|M_{i, j}|] \le \mu$, $\mathbb{E}[M_{i, j}^2] \le \mu$):

1. **Volumetric `1/4`-net and bilinear operator-norm reduction**: `exists_quarter_net_closedBall`
   and `l2_opNorm_le_two_mul_sup_net`.
2. **Light-pair concentration**: `sparseLightPairs` and `measureReal_sparse_net_light_pairs_le`,
   controlling $\sum_{|y_i x_j| \le \sqrt{\mu / n}} y_i x_j M_{i, j}$ over a net via Bennett's
   inequality.
3. **Row and column $\ell^1$ sums**: `measureReal_sparse_row_col_l1_le`, bounding the probability
   that any row or column $\ell^1$ sum exceeds $5 n \mu$.
4. **Heavy-block discrepancy**: `sparseBlockAbsSum`, `sparseHeavyThreshold`, `NoHeavyBlock`, and
   `measureReal_sparse_heavy_block_le`, controlling large-deviation rectangular submatrix sums
   via exponential tilting.
5. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` positive and negative
   witnesses on `Fin 2 × Fin 2`.

## Main declarations

* `ProbabilityTheory.exists_sparse_quarter_net_closedBall`,
  `ProbabilityTheory.l2_opNorm_le_two_mul_sup_net`.
* `ProbabilityTheory.sparseLightPairs`, `ProbabilityTheory.sparseLightPairs_def`,
  `ProbabilityTheory.measureReal_sparse_net_light_pairs_le`.
* `ProbabilityTheory.measureReal_sparse_row_col_l1_le`.
* `ProbabilityTheory.sparseBlockAbsSum`, `ProbabilityTheory.sparseBlockAbsSum_def`,
  `ProbabilityTheory.sparseHeavyThreshold`, `ProbabilityTheory.sparseHeavyThreshold_def`,
  `ProbabilityTheory.NoHeavyBlock`, `ProbabilityTheory.noHeavyBlock_def`,
  `ProbabilityTheory.noHeavyBlock_iff`, `ProbabilityTheory.measureReal_sparse_heavy_block_le`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace ProbabilityTheory

/-! ### 1. Volumetric `1/4`-net and bilinear operator-norm reduction -/

section BilinearQuarterNet

private lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]

private lemma sum_sq_le_one {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) :
    ∑ i : Fin n, v.ofLp i ^ 2 ≤ 1 := by
  simpa [Real.norm_eq_abs] using
    (EuclideanSpace.norm_sq_eq v).symm.trans_le (by nlinarith [norm_nonneg v])

private lemma abs_ofLp_le_one {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) (i : Fin n) :
    |v.ofLp i| ≤ 1 := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v i).trans hv

private lemma card_separated_le_nine_pow {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hball : ∀ x ∈ S, ‖x‖ ≤ 1) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) < ‖x - y‖) :
    S.card ≤ 9 ^ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · by_cases hS : S.card ≤ 1
    · simpa using hS
    · obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hS)
      exact absurd (Subsingleton.elim x y) hxy
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin d)))
        fun x ↦ Metric.ball x (1 / 8 : ℝ) := by
      intro x hx y hy hxy; rw [Function.onFun, Set.disjoint_left]; intro z hzx hzy
      rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
      have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
      rw [norm_sub_rev x z] at htri; linarith [hsep x hx y hy hxy]
    have hsub : (⋃ x ∈ S, Metric.ball x (1 / 8 : ℝ)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (9 / 8 : ℝ) := by
      intro z hz; simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
      rcases hz with ⟨x, hx, hzx⟩
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
      linarith [hball x hx]
    have hvol_le : ∑ x ∈ S, volume (Metric.ball x (1 / 8 : ℝ)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (9 / 8 : ℝ)) := by
      rw [← measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet]
      exact measure_mono hsub
    have hc_pos : 0 < √Real.pi ^ d / Gamma ((d : ℝ) / 2 + 1) :=
      div_pos (pow_pos (sqrt_pos.mpr Real.pi_pos) d) (Gamma_pos_of_pos (by positivity))
    simp only [EuclideanSpace.volume_ball, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
      at hvol_le
    have hvol_r := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hvol_le
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8),
      ENNReal.toReal_ofReal hc_pos.le] at hvol_r
    rw [show (9 / 8 : ℝ) = 9 * (1 / 8) by norm_num, mul_pow, mul_assoc] at hvol_r
    exact_mod_cast (le_of_mul_le_mul_right hvol_r
      (mul_pos (pow_pos (by norm_num) d) hc_pos) : (S.card : ℝ) ≤ (9 : ℝ) ^ d)

/-- Existence of a `1/4`-net `N` of the closed Euclidean unit ball in `EuclideanSpace ℝ (Fin d)`
of cardinality at most `9 ^ d`. -/
theorem exists_sparse_quarter_net_closedBall (d : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)), N.card ≤ 9 ^ d ∧ (∀ x ∈ N, ‖x‖ ≤ 1) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4 := by
  let P : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun S ↦
    (∀ x ∈ S, ‖x‖ ≤ 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) < ‖x - y‖)
  suffices h : ∀ k : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin d)), P S → 9 ^ d - S.card ≤ k →
      ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card ≤ 9 ^ d ∧ (∀ x ∈ T, ‖x‖ ≤ 1) ∧
        ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ y ∈ T, ‖x - y‖ ≤ 1 / 4 from
    h (9 ^ d) ∅ ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩ (by simp)
  have hstep : ∀ S : Finset (EuclideanSpace ℝ (Fin d)), P S →
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → (∀ y ∈ S, (1 / 4 : ℝ) < ‖x - y‖) →
      P (insert x S) ∧ x ∉ S := by
    intro S hS x hx hfar
    refine ⟨⟨fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩,
      fun hxS ↦ by have h0 := hfar x hxS; simp at h0; norm_num at h0⟩
    · rcases Finset.mem_insert.mp hu with rfl | huS; exacts [hx, hS.1 u huS]
    · rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact absurd rfl huv
      · exact hfar v hvS
      · rw [norm_sub_rev]; exact hfar u huS
      · exact hS.2 u huS v hvS huv
  intro k; induction k with
  | zero =>
    intro S hS _; refine ⟨S, card_separated_le_nine_pow S hS.1 hS.2, hS.1, fun x hx ↦ ?_⟩
    by_contra hfar; push Not at hfar; obtain ⟨hS', hx_not⟩ := hstep S hS x hx hfar
    have hcard' := card_separated_le_nine_pow (insert x S) hS'.1 hS'.2
    rw [Finset.card_insert_of_notMem hx_not] at hcard'; omega
  | succ k ih =>
    intro S hS _
    by_cases hcov : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4
    · exact ⟨S, card_separated_le_nine_pow S hS.1 hS.2, hS.1, hcov⟩
    · push Not at hcov; rcases hcov with ⟨x, hx, hfar⟩
      obtain ⟨hS', hx_not⟩ := hstep S hS x hx hfar
      exact ih (insert x S) hS' (by rw [Finset.card_insert_of_notMem hx_not]; omega)

/-- Bilinear `1/4`-net bound for the `ℓ²` operator norm of `A : Matrix (Fin n) (Fin n) ℝ`:
if `|⟪y, A x⟫| ≤ M₀` on a `1/4`-net of the unit ball, then `‖A‖ ≤ 2 * M₀`. -/
theorem l2_opNorm_le_two_mul_sup_net {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {N : Finset (EuclideanSpace ℝ (Fin n))} (hball : ∀ x ∈ N, ‖x‖ ≤ 1)
    (hcov : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hnet : ∀ y ∈ N, ∀ x ∈ N, |⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫| ≤ M₀) :
    ‖A‖ ≤ 2 * M₀ := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) A; rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have hunit : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 → ‖T u‖ ≤ M₀ + (1 / 2) * ‖T‖ := by
    intro u hu; by_cases hTu : T u = 0
    · rw [hTu, norm_zero]; positivity
    · set v : EuclideanSpace ℝ (Fin n) := ‖T u‖⁻¹ • T u
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTu)]
      have hv_inner : ⟪v, T u⟫ = ‖T u‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTu), one_mul]
      obtain ⟨x, hxN, hux⟩ := hcov u hu; obtain ⟨y, hyN, hvy⟩ := hcov v (hv_norm ▸ le_rfl)
      have hdecomp : ⟪v, T u⟫ = ⟪y, T x⟫ + ⟪v - y, T x⟫ + ⟪v, T (u - x)⟫ := by
        rw [map_sub, inner_sub_right, inner_sub_left]; ring
      have h2 : |⟪v - y, T x⟫| ≤ (1 / 4) * ‖T‖ :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul hvy (T.le_opNorm x) (norm_nonneg _)
          (by norm_num)).trans (by nlinarith [hball x hxN, norm_nonneg T]))
      have h3 : |⟪v, T (u - x)⟫| ≤ (1 / 4) * ‖T‖ :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv_norm.le (T.le_opNorm _) (norm_nonneg _)
          zero_le_one).trans (by nlinarith [norm_nonneg T]))
      have hv_nn : 0 ≤ ⟪v, T u⟫ := hv_inner ▸ norm_nonneg _
      have habs : ‖T u‖ ≤ |⟪y, T x⟫| + |⟪v - y, T x⟫| + |⟪v, T (u - x)⟫| := by
        rw [← hv_inner, ← abs_of_nonneg hv_nn, hdecomp]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      linarith [hnet y hyN x hxN]
  have hT_le : ‖T‖ ≤ M₀ + (1 / 2) * ‖T‖ := by
    refine T.opNorm_le_bound (by positivity) fun u ↦ ?_; by_cases hu0 : u = 0
    · simp [hu0]
    · set u' : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
      have hu'_norm : ‖u'‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      rw [show T u = ‖u‖ • T u' by
        rw [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu0), one_smul],
        norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hunit u' (hu'_norm ▸ le_rfl)) (norm_nonneg _)
  linarith

end BilinearQuarterNet

/-! ### 2. Light-pair concentration via Bennett and Bernstein -/

section LightPairsTail

/-- Set of entry index pairs `(i, j)` with small bilinear weight `|y_i x_j| ≤ √(μ / n)`. -/
def sparseLightPairs {n : ℕ} (μ : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ |y.ofLp p.1 * x.ofLp p.2| ≤ sqrt (μ / (n : ℝ))

/-- Definitional expansion of `ProbabilityTheory.sparseLightPairs`. -/
theorem sparseLightPairs_def {n : ℕ} (μ : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    sparseLightPairs μ y x =
      Finset.univ.filter fun p : Fin n × Fin n ↦
        |y.ofLp p.1 * x.ofLp p.2| ≤ sqrt (μ / (n : ℝ)) := by rfl

private lemma measureReal_abs_sum_lightPairs_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) {M : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hM_meas : ∀ i j, Measurable fun ω ↦ M ω i j)
    (hM_indep : iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ M ω p.1 p.2) P)
    (hM_bound : ∀ i j, ∀ᵐ ω ∂P, |M ω i j| ≤ 1)
    (hM_mean : ∀ i j, ∫ ω, M ω i j ∂P = 0) (hM_sq : ∀ i j, ∫ ω, (M ω i j) ^ 2 ∂P ≤ μ)
    {y x : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    P.real {ω | 16 * sqrt ((n : ℝ) * μ) ≤
    |∑ p ∈ sparseLightPairs μ y x, (y.ofLp p.1 * x.ofLp p.2) * M ω p.1 p.2|} ≤
    2 * exp (-20 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let c : Fin n × Fin n → ℝ := fun p ↦ y.ofLp p.1 * x.ofLp p.2
  let X : (Fin n × Fin n) → Ω → ℝ := fun p ω ↦ c p * M ω p.1 p.2
  let b : ℝ := sqrt (μ / (n : ℝ)); let ε : ℝ := 16 * sqrt ((n : ℝ) * μ)
  have hb_pos : 0 < b := sqrt_pos.mpr (div_pos hμ0 hn_pos)
  have hε_pos : 0 < ε := mul_pos (by norm_num) (sqrt_pos.mpr (mul_pos hn_pos hμ0))
  have hX_indep : iIndepFun X P :=
    hM_indep.comp (fun p t ↦ c p * t) fun p ↦ measurable_const.mul measurable_id
  have hX_meas : ∀ p ∈ sparseLightPairs μ y x, AEMeasurable (X p) P :=
    fun p _ ↦ (measurable_const.mul (hM_meas p.1 p.2)).aemeasurable
  have hX_mean : ∀ p ∈ sparseLightPairs μ y x, P[X p] = 0 := fun p _ ↦ by
    dsimp only [X]; rw [integral_const_mul, hM_mean p.1 p.2, mul_zero]
  have hX_bound : ∀ p ∈ sparseLightPairs μ y x, ∀ᵐ ω ∂P, |X p ω| ≤ b := fun p hp ↦ by
    have hcp : |c p| ≤ b := (Finset.mem_filter.mp hp).2
    filter_upwards [hM_bound p.1 p.2] with ω hω; dsimp only [X]; rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans (by nlinarith [abs_nonneg (c p)])
  let v : ℝ := ∑ p ∈ sparseLightPairs μ y x, ∫ ω, (X p ω) ^ 2 ∂P
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun p _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hL2 : ∀ p ∈ sparseLightPairs μ y x, MemLp (X p) 2 P := fun p hp ↦
      MemLp.of_bound (hX_meas p hp).aestronglyMeasurable b (by simpa using hX_bound p hp)
    have hzero1 :=
      hX_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm hε_pos
    have hzero2 := (hX_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
      ).measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (fun p hp ↦ (hL2 p hp).neg) (by simpa only [Function.comp_apply, neg_sq] using hv0.symm)
      hε_pos
    simp only [Function.comp_apply, Finset.sum_neg_distrib] at hzero2
    have hsub_abs : {ω | ε ≤ |∑ p ∈ sparseLightPairs μ y x, X p ω|} ⊆
        {ω | ε ≤ ∑ p ∈ sparseLightPairs μ y x, X p ω} ∪
          {ω | ε ≤ -∑ p ∈ sparseLightPairs μ y x, X p ω} := by
      intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢; exact le_abs.mp hω
    exact ((measureReal_mono hsub_abs (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans (by linarith))).trans
      (mul_nonneg zero_le_two (exp_pos _).le)
  · have hv_le : v ≤ μ := by
      have hterm : ∀ p ∈ sparseLightPairs μ y x, ∫ ω, (X p ω) ^ 2 ∂P ≤ c p ^ 2 * μ := fun p _ ↦ by
        rw [show (fun ω ↦ (X p ω) ^ 2) = fun ω ↦ c p ^ 2 * (M ω p.1 p.2) ^ 2 by
          ext ω; dsimp only [X]; ring, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hM_sq p.1 p.2) (sq_nonneg _)
      have hc_sum : ∑ p : Fin n × Fin n, c p ^ 2 ≤ 1 := by
        rw [Fintype.sum_prod_type, show (∑ i : Fin n, ∑ j : Fin n, c (i, j) ^ 2) =
          (∑ i : Fin n, y.ofLp i ^ 2) * (∑ j : Fin n, x.ofLp j ^ 2) by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring]
        nlinarith [sum_sq_le_one hy, sum_sq_le_one hx,
          show 0 ≤ ∑ i : Fin n, y.ofLp i ^ 2 from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
          show 0 ≤ ∑ j : Fin n, x.ofLp j ^ 2 from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
      exact ((Finset.sum_le_sum hterm).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans_eq
          (by rw [← Finset.sum_mul]))).trans
        ((mul_le_mul_of_nonneg_right hc_sum hμ0.le).trans_eq (one_mul μ))
    have hbε : b * ε = 16 * μ := by
      dsimp only [b, ε]; rw [← mul_assoc, mul_comm _ 16, mul_assoc,
        ← sqrt_mul (div_nonneg hμ0.le hn_pos.le),
        show (μ / (n : ℝ)) * ((n : ℝ) * μ) = μ ^ 2 by field_simp [hn_pos.ne'], sqrt_sq hμ0.le]
    have hε_sq : ε ^ 2 = 256 * ((n : ℝ) * μ) := by
      dsimp only [ε]; rw [mul_pow, sq_sqrt (mul_nonneg hn_pos.le hμ0.le)]; norm_num
    have hexp_le : -ε ^ 2 / (2 * (v + b * ε / 3)) ≤ -20 * (n : ℝ) := by
      rw [hε_sq, hbε, neg_div]
      have hden_le : 2 * (v + 16 * μ / 3) ≤ (38 / 3) * μ := by linarith
      have hpos : 20 * (n : ℝ) ≤ (256 * ((n : ℝ) * μ)) / (2 * (v + 16 * μ / 3)) :=
        (by nlinarith : 20 * (n : ℝ) ≤ (384 / 19) * (n : ℝ)).trans
          ((by field_simp [hμ0.ne']; norm_num :
              (384 / 19) * (n : ℝ) = (256 * ((n : ℝ) * μ)) / ((38 / 3) * μ)).trans_le
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le))
      linarith
    exact (hX_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      hX_meas hX_mean hX_bound hb_pos hv_pos hε_pos.le).trans
      ((mul_le_mul_of_nonneg_left (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos
        hε_pos.le) zero_le_two).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_le) zero_le_two))

/-- Union bound over a `1/4`-net `N` (`|N| ≤ 9^n`) for light-pair bilinear sums exceeding
`16 * √(n * μ)`. -/
theorem measureReal_sparse_net_light_pairs_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM_meas : ∀ i j, Measurable fun ω ↦ M ω i j)
    (hM_indep : iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ M ω p.1 p.2) P)
    (hM_bound : ∀ i j, ∀ᵐ ω ∂P, |M ω i j| ≤ 1) (hM_mean : ∀ i j, ∫ ω, M ω i j ∂P = 0)
    (hM_sq : ∀ i j, ∫ ω, (M ω i j) ^ 2 ∂P ≤ μ) {N : Finset (EuclideanSpace ℝ (Fin n))}
    (hN_card : N.card ≤ 9 ^ n) (hN_ball : ∀ x ∈ N, ‖x‖ ≤ 1) :
    P.real {ω | ∃ y ∈ N, ∃ x ∈ N, 16 * sqrt ((n : ℝ) * μ) <
    |∑ p ∈ sparseLightPairs μ y x, (y.ofLp p.1 * x.ofLp p.2) * M ω p.1 p.2|} ≤
    exp (-(n : ℝ) * μ) := by
  let E : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Set Ω := fun q ↦
    {ω | 16 * sqrt ((n : ℝ) * μ) ≤
      |∑ p ∈ sparseLightPairs μ q.1 q.2, (q.1.ofLp p.1 * q.2.ofLp p.2) * M ω p.1 p.2|}
  have hsub : {ω | ∃ y ∈ N, ∃ x ∈ N, 16 * sqrt ((n : ℝ) * μ) <
      |∑ p ∈ sparseLightPairs μ y x, (y.ofLp p.1 * x.ofLp p.2) * M ω p.1 p.2|} ⊆
      ⋃ q ∈ N ×ˢ N, E q := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω; rcases hω with ⟨y, hy, x, hx, hgt⟩
    exact mem_iUnion₂.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, hgt.le⟩
  have hcard_le : ((N ×ˢ N).card : ℝ) ≤ (81 : ℝ) ^ n := by
    rw [Finset.card_product, Nat.cast_mul]
    exact (mul_self_le_mul_self (Nat.cast_nonneg _) (by exact_mod_cast hN_card :
      (N.card : ℝ) ≤ (9 : ℝ) ^ n)).trans_eq (by rw [← mul_pow]; norm_num)
  have h81_le : (81 : ℝ) ^ n ≤ exp (7 * (n : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) ((by norm_num : (81 : ℝ) ≤ (2 : ℝ) ^ 7).trans
      ((pow_le_pow_left₀ (by norm_num) two_le_exp_one 7).trans_eq
        (by rw [← exp_nat_mul]))) n).trans_eq (by rw [← exp_nat_mul]; ring_nf)
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le _ _)).trans
    (((Finset.sum_le_sum fun q hq ↦ by
        rcases Finset.mem_product.mp hq with ⟨hy, hx⟩
        exact measureReal_abs_sum_lightPairs_ge_le hn hμ0 hM_meas hM_indep hM_bound hM_mean
          hM_sq (hN_ball q.1 hy) (hN_ball q.2 hx)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    (((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans
      (mul_le_mul h81_le (mul_le_mul_of_nonneg_right
        (two_le_exp_one.trans (exp_le_exp.mpr (by exact_mod_cast hn))) (exp_pos _).le)
        (by positivity) (exp_pos _).le)).trans
    ((by rw [← exp_add, ← exp_add]; congr 1; ring :
        exp (7 * (n : ℝ)) * (exp (n : ℝ) * exp (-20 * (n : ℝ))) = exp (-12 * (n : ℝ))).trans_le
      (exp_le_exp.mpr (by nlinarith)))))

end LightPairsTail

/-! ### 3. Row and column `ℓ¹`-sum concentration -/

section RowColSumsTail

private lemma exp_one_le_four : exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
  rw [exp_neg, le_inv_comm₀ (by positivity) (exp_pos _)] at hhalf
  have h1 : exp 1 = exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) := by rw [← exp_add]; norm_num
  nlinarith [exp_pos (1 / 2 : ℝ)]

private lemma exp_mul_le_one_add_exp_sub_one_mul {t u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    exp (t * u) ≤ 1 + (exp t - 1) * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero] at hconv; rw [mul_comm t u]; linarith

private lemma integrable_exp_mul_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_bound : ∀ᵐ ω ∂P, |X ω| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ exp (t * |X ω|)) P :=
  (integrable_const (exp t)).mono' (measurable_const.mul hX_meas.norm).exp.aestronglyMeasurable
    (by filter_upwards [hX_bound] with ω hω; rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hω ht).trans_eq (mul_one t)))

private lemma integral_exp_mul_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_bound : ∀ᵐ ω ∂P, |X ω| ≤ 1) {μ t : ℝ} (hX_abs : ∫ ω, |X ω| ∂P ≤ μ) (ht : 0 ≤ t) :
    ∫ ω, exp (t * |X ω|) ∂P ≤ exp ((exp t - 1) * μ) := by
  have habs_int : Integrable (fun ω ↦ |X ω|) P := Integrable.of_bound
    hX_meas.norm.aestronglyMeasurable 1 (by filter_upwards [hX_bound] with ω hω; simpa using hω)
  have hexp_t_nn : 0 ≤ exp t - 1 := sub_nonneg.mpr (one_le_exp ht)
  have hmono := integral_mono_ae (integrable_exp_mul_abs hX_meas hX_bound ht)
    ((integrable_const 1).add (habs_int.const_mul (exp t - 1)))
    (by filter_upwards [hX_bound] with ω hω
        exact exp_mul_le_one_add_exp_sub_one_mul (abs_nonneg _) hω)
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const 1) (habs_int.const_mul (exp t - 1)),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  exact hmono.trans ((by nlinarith : 1 + (exp t - 1) * ∫ ω, |X ω| ∂P ≤ 1 + (exp t - 1) * μ).trans
    (by linarith [add_one_le_exp ((exp t - 1) * μ)]))

private lemma integrable_exp_mul_sum_abs {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ι → Ω → ℝ} (s : Finset ι) (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, |X i ω| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ exp (t * ∑ i ∈ s, |X i ω|)) P :=
  (integrable_const (exp (t * (s.card : ℝ)))).mono'
    (measurable_const.mul
      (Finset.measurable_sum s fun i hi ↦ (hX_meas i hi).norm)).exp.aestronglyMeasurable
    (by filter_upwards [(Filter.eventually_all_finset s).mpr hX_bound] with ω hω
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hω).trans_eq (by simp)) ht))

private lemma measureReal_row_sum_abs_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {μ : ℝ} {M : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hM_meas : ∀ i j, Measurable fun ω ↦ M ω i j)
    (hM_indep : iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ M ω p.1 p.2) P)
    (hM_bound : ∀ i j, ∀ᵐ ω ∂P, |M ω i j| ≤ 1)
    (hM_abs : ∀ i j, ∫ ω, |M ω i j| ∂P ≤ μ) (i : Fin n) :
    P.real {ω | 5 * (n : ℝ) * μ < ∑ j : Fin n, |M ω i j|} ≤ exp (-2 * (n : ℝ) * μ) := by
  let Y : Fin n → Ω → ℝ := fun j ω ↦ exp (1 * |M ω i j|); have hY_indep : iIndepFun Y P :=
    (hM_indep.precomp (g := fun j : Fin n ↦ (i, j)) fun _ _ h ↦ congrArg Prod.snd h).comp
      (fun _ t ↦ exp (1 * |t|)) fun _ ↦
        (continuous_exp.comp (continuous_const.mul continuous_abs)).measurable
  have hprod_eq : (fun ω ↦ exp (1 * ∑ j : Fin n, |M ω i j|)) = fun ω ↦ ∏ j : Fin n, Y j ω := by
    ext ω; dsimp only [Y]; rw [Finset.mul_sum, exp_sum]
  have htot_le : ∫ ω, exp (1 * ∑ j : Fin n, |M ω i j|) ∂P ≤ exp (3 * (n : ℝ) * μ) := by
    rw [hprod_eq, hY_indep.integral_fun_prod_eq_prod_integral
      fun j ↦ (measurable_const.mul (hM_meas i j).norm).exp.aestronglyMeasurable]
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ exp (3 * μ))
      (fun _ _ ↦ integral_nonneg fun _ ↦ (exp_pos _).le) fun j _ ↦ ?_).trans_eq ?_
    · have hμ_nn : 0 ≤ μ := (integral_nonneg fun ω ↦ abs_nonneg (M ω i j)).trans (hM_abs i j)
      exact (integral_exp_mul_abs_le (hM_meas i j) (hM_bound i j) (hM_abs i j) zero_le_one).trans
        (exp_le_exp.mpr (by nlinarith [exp_one_le_four]))
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul]; congr 1; ring
  have hsub : {ω | 5 * (n : ℝ) * μ < ∑ j : Fin n, |M ω i j|} ⊆
      {ω | exp (5 * (n : ℝ) * μ) ≤ exp (1 * ∑ j : Fin n, |M ω i j|)} := fun ω hω ↦
    exp_le_exp.mpr (by linarith [show 5 * (n : ℝ) * μ < ∑ j : Fin n, |M ω i j| from hω])
  have hmul : exp (5 * (n : ℝ) * μ) * P.real {ω | 5 * (n : ℝ) * μ < ∑ j : Fin n, |M ω i j|} ≤
      exp (3 * (n : ℝ) * μ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _))
      (exp_pos _).le).trans ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ ↦ (exp_pos _).le) (integrable_exp_mul_sum_abs Finset.univ
        (fun j _ ↦ hM_meas i j) (fun j _ ↦ hM_bound i j) zero_le_one)
      (exp (5 * (n : ℝ) * μ))).trans htot_le)
  exact ((le_div_iff₀' (exp_pos _)).mpr hmul).trans_eq (by rw [← exp_sub]; congr 1; ring)

/-- Union bound showing that with probability at least `1 - exp(-n * μ)`, every row and every
column of `M` has `ℓ¹` norm at most `5 * n * μ`. -/
theorem measureReal_sparse_row_col_l1_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ_lb : 2 * log (n : ℝ) / (n : ℝ) ≤ μ)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM_meas : ∀ i j, Measurable fun ω ↦ M ω i j)
    (hM_indep : iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ M ω p.1 p.2) P)
    (hM_bound : ∀ i j, ∀ᵐ ω ∂P, |M ω i j| ≤ 1) (hM_abs : ∀ i j, ∫ ω, |M ω i j| ∂P ≤ μ) :
    P.real {ω | (∃ i : Fin n, 5 * (n : ℝ) * μ < ∑ j : Fin n, |M ω i j|) ∨
    (∃ j : Fin n, 5 * (n : ℝ) * μ < ∑ i : Fin n, |M ω i j|)} ≤ exp (-(n : ℝ) * μ) := by
  let E_row : Fin n → Set Ω := fun i ↦ {ω | 5 * (n : ℝ) * μ < ∑ j : Fin n, |M ω i j|}
  let E_col : Fin n → Set Ω := fun j ↦ {ω | 5 * (n : ℝ) * μ < ∑ i : Fin n, |M ω i j|}
  have hsub : {ω | (∃ i : Fin n, 5 * (n : ℝ) * μ < ∑ j : Fin n, |M ω i j|) ∨
      (∃ j : Fin n, 5 * (n : ℝ) * μ < ∑ i : Fin n, |M ω i j|)} ⊆
      (⋃ i : Fin n, E_row i) ∪ (⋃ j : Fin n, E_col j) := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω; rcases hω with ⟨i, hi⟩ | ⟨j, hj⟩
    exacts [Or.inl (mem_iUnion.mpr ⟨i, hi⟩), Or.inr (mem_iUnion.mpr ⟨j, hj⟩)]
  have hrow_all : P.real (⋃ i : Fin n, E_row i) ≤ (n : ℝ) * exp (-2 * (n : ℝ) * μ) :=
    (measureReal_iUnion_fintype_le E_row).trans ((Finset.sum_le_sum fun i _ ↦
      measureReal_row_sum_abs_ge_le hM_meas hM_indep hM_bound hM_abs i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have hcol_all : P.real (⋃ j : Fin n, E_col j) ≤ (n : ℝ) * exp (-2 * (n : ℝ) * μ) :=
    (measureReal_iUnion_fintype_le E_col).trans ((Finset.sum_le_sum fun j _ ↦
      measureReal_row_sum_abs_ge_le (fun a b ↦ hM_meas b a) (hM_indep.precomp Prod.swap_injective)
        (fun a b ↦ hM_bound b a) (fun a b ↦ hM_abs b a) j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_le : log (2 * (n : ℝ)) ≤ (n : ℝ) * μ := by
    have h1 : log (2 * (n : ℝ)) ≤ 2 * log (n : ℝ) := by
      simpa [log_pow] using log_le_log (by positivity) (by nlinarith : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2)
    have h2 : 2 * log (n : ℝ) ≤ (n : ℝ) * μ :=
      ((div_le_iff₀ hn_pos).mp hμ_lb).trans_eq (mul_comm _ _)
    linarith
  have hunion := (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hrow_all hcol_all))
  exact (by rw [exp_log (by positivity)]; linarith :
    P.real {ω | (∃ i : Fin n, 5 * (n : ℝ) * μ < ∑ j : Fin n, |M ω i j|) ∨
      (∃ j : Fin n, 5 * (n : ℝ) * μ < ∑ i : Fin n, |M ω i j|)} ≤
      exp (log (2 * (n : ℝ))) * exp (-2 * (n : ℝ) * μ)).trans
    ((by rw [← exp_add]; ring_nf :
      exp (log (2 * (n : ℝ))) * exp (-2 * (n : ℝ) * μ) =
        exp (log (2 * (n : ℝ)) - 2 * (n : ℝ) * μ)).trans_le (exp_le_exp.mpr (by linarith)))

end RowColSumsTail

/-! ### 4. Heavy-block discrepancy concentration via exponential tilting -/

section HeavyDiscrepancyTail

/-- Total `ℓ¹` entry weight `∑_{(i, j) ∈ S × T} |A_{i, j}|` of a submatrix block `S × T`. -/
def sparseBlockAbsSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∑ p ∈ S ×ˢ T, |A p.1 p.2|

/-- Definitional expansion of `ProbabilityTheory.sparseBlockAbsSum`. -/
theorem sparseBlockAbsSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S T : Finset (Fin n)) :
    sparseBlockAbsSum A S T = ∑ p ∈ S ×ˢ T, |A p.1 p.2| := by rfl

/-- Entropic heavy-block discrepancy threshold `max(m log(e n / m), n μ)` where
`m = max S.card T.card`. -/
def sparseHeavyThreshold (n : ℕ) (μ : ℝ) (S T : Finset (Fin n)) : ℝ :=
  max (((max S.card T.card : ℕ) : ℝ) *
    log (exp 1 * (n : ℝ) / ((max S.card T.card : ℕ) : ℝ))) ((n : ℝ) * μ)

/-- Definitional expansion of `ProbabilityTheory.sparseHeavyThreshold`. -/
theorem sparseHeavyThreshold_def (n : ℕ) (μ : ℝ) (S T : Finset (Fin n)) :
    sparseHeavyThreshold n μ S T =
      max (((max S.card T.card : ℕ) : ℝ) *
        log (exp 1 * (n : ℝ) / ((max S.card T.card : ℕ) : ℝ))) ((n : ℝ) * μ) := by rfl

/-- Kahn–Szemerédi discrepancy property: no nonempty rectangular block `S × T` has both
`e^2 * |S| * |T| * μ < sparseBlockAbsSum A S T` and
`128 * sparseHeavyThreshold n μ S T < sparseBlockAbsSum A S T * log(...)`. -/
def NoHeavyBlock {n : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty →
    ¬(exp 2 * (((S.card * T.card : ℕ) : ℝ) * μ) < sparseBlockAbsSum A S T ∧
      128 * sparseHeavyThreshold n μ S T < sparseBlockAbsSum A S T *
        log (sparseBlockAbsSum A S T / (exp 1 * (((S.card * T.card : ℕ) : ℝ) * μ))))

/-- Definitional expansion of `ProbabilityTheory.NoHeavyBlock`. -/
theorem noHeavyBlock_def {n : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    NoHeavyBlock μ A =
      (∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty →
        ¬(exp 2 * (((S.card * T.card : ℕ) : ℝ) * μ) < sparseBlockAbsSum A S T ∧
          128 * sparseHeavyThreshold n μ S T < sparseBlockAbsSum A S T *
            log (sparseBlockAbsSum A S T /
              (exp 1 * (((S.card * T.card : ℕ) : ℝ) * μ))))) := by rfl

/-- Characterization of `ProbabilityTheory.NoHeavyBlock`. -/
@[simp, grind =]
theorem noHeavyBlock_iff {n : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    NoHeavyBlock μ A ↔
      ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty →
        ¬(exp 2 * (((S.card * T.card : ℕ) : ℝ) * μ) < sparseBlockAbsSum A S T ∧
          128 * sparseHeavyThreshold n μ S T < sparseBlockAbsSum A S T *
            log (sparseBlockAbsSum A S T /
              (exp 1 * (((S.card * T.card : ℕ) : ℝ) * μ)))) := Iff.rfl

private lemma measureReal_blockAbsSum_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {μ : ℝ} (hμ0 : 0 < μ) {M : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hM_meas : ∀ i j, Measurable fun ω ↦ M ω i j)
    (hM_indep : iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ M ω p.1 p.2) P)
    (hM_bound : ∀ i j, ∀ᵐ ω ∂P, |M ω i j| ≤ 1) (hM_abs : ∀ i j, ∫ ω, |M ω i j| ∂P ≤ μ)
    {S T : Finset (Fin n)} (hS : S.Nonempty) (hT : T.Nonempty) :
    let ν := ((S.card * T.card : ℕ) : ℝ) * μ; let L := sparseHeavyThreshold n μ S T
    P.real {ω | exp 2 * ν < sparseBlockAbsSum (M ω) S T ∧
    128 * L < sparseBlockAbsSum (M ω) S T * log (sparseBlockAbsSum (M ω) S T / (exp 1 * ν))} ≤
    exp (-64 * L) := by
  intro ν L
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hT_pos : 0 < T.card := Finset.card_pos.mpr hT
  have hm_pos : 1 ≤ max S.card T.card := le_max_of_le_left hS_pos
  have hm_le : max S.card T.card ≤ n :=
    max_le (by simpa using Finset.card_le_univ S) (by simpa using Finset.card_le_univ T)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos hn_pos hμ0) (le_max_right _ _)
  have hν_pos : 0 < ν := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hS_pos hT_pos)) hμ0
  let B₀ : ℝ := exp 2 * ν; have hB₀_pos : 0 < B₀ := mul_pos (exp_pos 2) hν_pos
  have hB₀_div : B₀ / (exp 1 * ν) = exp 1 := by
    dsimp only [B₀]; rw [show exp 2 = exp (1 + 1) by norm_num, exp_add]
    field_simp [hν_pos.ne', (exp_pos 1).ne']
  let f : ℝ → ℝ := fun x ↦ x * log (x / (exp 1 * ν))
  have hf_B₀ : f B₀ = B₀ := by dsimp only [f]; rw [hB₀_div, log_exp, mul_one]
  have hexists_Bt : ∃ B t : ℝ, 0 < B ∧ 1 ≤ t ∧ 64 * L ≤ t * B - (exp t - 1) * ν ∧
      {ω | exp 2 * ν < sparseBlockAbsSum (M ω) S T ∧
        128 * L < f (sparseBlockAbsSum (M ω) S T)} ⊆
        {ω | B ≤ sparseBlockAbsSum (M ω) S T} := by
    by_cases hcase : 128 * L ≤ B₀
    · refine ⟨B₀, 1, hB₀_pos, le_rfl, ?_, fun ω hω ↦ hω.1.le⟩
      have hquad : (1 / 2 : ℝ) * exp 2 ≤ exp 2 - exp 1 + 1 := by
        rw [show exp 2 = exp 1 ^ 2 by rw [sq, ← exp_add]; norm_num]
        nlinarith [sq_nonneg (exp 1 - 1)]
      have hdiff : 1 * B₀ - (exp 1 - 1) * ν = (exp 2 - exp 1 + 1) * ν := by dsimp only [B₀]; ring
      nlinarith [mul_le_mul_of_nonneg_right hquad hν_pos.le]
    · push Not at hcase; let B₁ : ℝ := B₀ + 128 * L
      have hf_cont : ContinuousOn f (Icc B₀ B₁) := fun x hx ↦
        (continuousAt_id.mul ((continuousAt_id.div_const (exp 1 * ν)).log
          (div_ne_zero (lt_of_lt_of_le hB₀_pos hx.1).ne' (by positivity)))).continuousWithinAt
      have hf_B₁ : 128 * L ≤ f B₁ := by
        have hdiv_ge : exp 1 ≤ B₁ / (exp 1 * ν) := hB₀_div.symm.trans_le
          (div_le_div_of_nonneg_right (by dsimp only [B₁]; linarith)
            (mul_nonneg (exp_pos 1).le hν_pos.le))
        have hlog1 : 1 ≤ log (B₁ / (exp 1 * ν)) := by
          simpa [log_exp] using log_le_log (exp_pos 1) hdiv_ge
        have hB₁_pos : 0 < B₁ := by positivity
        dsimp only [f]; nlinarith
      obtain ⟨B, hB_mem, hB_eq⟩ := intermediate_value_Icc (by dsimp only [B₁]; linarith)
        hf_cont ⟨hf_B₀.le.trans hcase.le, hf_B₁⟩
      have hB_pos : 0 < B := lt_of_lt_of_le hB₀_pos hB_mem.1; let t : ℝ := log (B / (exp 1 * ν))
      have hdiv_ge : exp 1 ≤ B / (exp 1 * ν) := hB₀_div.symm.trans_le
        (div_le_div_of_nonneg_right hB_mem.1 (mul_nonneg (exp_pos 1).le hν_pos.le))
      have ht_ge1 : 1 ≤ t := by
        dsimp only [t]; simpa [log_exp] using log_le_log (exp_pos 1) hdiv_ge
      have hexp_t : exp t = B / (exp 1 * ν) := exp_log (lt_of_lt_of_le (exp_pos 1) hdiv_ge)
      have hrate : 64 * L ≤ t * B - (exp t - 1) * ν := by
        have htB : t * B = 128 * L := by have : B * t = 128 * L := hB_eq; linarith
        have hexp_mul : (exp t - 1) * ν ≤ (1 / 2) * B := by
          rw [hexp_t, show (B / (exp 1 * ν) - 1) * ν = B / exp 1 - ν by
            field_simp [hν_pos.ne', (exp_pos 1).ne']]
          have hdiv2 : B / exp 1 ≤ B / 2 :=
            div_le_div_of_nonneg_left hB_pos.le zero_lt_two two_le_exp_one
          linarith
        nlinarith
      refine ⟨B, t, hB_pos, ht_ge1, hrate, fun ω hω ↦ ?_⟩
      by_contra hnot; have hlt : sparseBlockAbsSum (M ω) S T < B := not_le.mp hnot
      have hx_pos : 0 < sparseBlockAbsSum (M ω) S T := lt_trans hB₀_pos hω.1
      have hdiv_x : 1 ≤ sparseBlockAbsSum (M ω) S T / (exp 1 * ν) :=
        (Real.one_le_exp zero_le_one).trans (hB₀_div.symm.trans_le
          (div_le_div_of_nonneg_right hω.1.le (mul_nonneg (exp_pos 1).le hν_pos.le)))
      have hlog_mono : log (sparseBlockAbsSum (M ω) S T / (exp 1 * ν)) ≤ t :=
        log_le_log (by positivity)
          (div_le_div_of_nonneg_right hlt.le (mul_nonneg (exp_pos 1).le hν_pos.le))
      have hf_le : f (sparseBlockAbsSum (M ω) S T) ≤ B * t := by
        dsimp only [f]; exact mul_le_mul hlt.le hlog_mono (log_nonneg hdiv_x) hB_pos.le
      have hBt : B * t = 128 * L := hB_eq; linarith [hω.2]
  obtain ⟨B, t, _, ht_ge1, hrate, hsub_B⟩ := hexists_Bt; have ht_pos : 0 < t := by linarith
  let Z : (Fin n × Fin n) → Ω → ℝ := fun p ω ↦ exp (t * |M ω p.1 p.2|)
  have hZ_indep : iIndepFun Z P := hM_indep.comp (fun _ u ↦ exp (t * |u|)) fun _ ↦
    (continuous_exp.comp (continuous_const.mul continuous_abs)).measurable
  have hprod_eq :
      (fun ω ↦ exp (t * sparseBlockAbsSum (M ω) S T)) = fun ω ↦ ∏ p : (S ×ˢ T), Z p.1 ω := by
    ext ω; dsimp only [Z, sparseBlockAbsSum]; rw [Finset.mul_sum, exp_sum, ← Finset.prod_coe_sort]
  have htot_le : ∫ ω, exp (t * sparseBlockAbsSum (M ω) S T) ∂P ≤ exp ((exp t - 1) * ν) := by
    rw [hprod_eq, (hZ_indep.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral
      fun p ↦ (measurable_const.mul (hM_meas p.1.1 p.1.2).norm).exp.aestronglyMeasurable]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (exp_pos _).le)
      fun p _ ↦ integral_exp_mul_abs_le (hM_meas p.1.1 p.1.2) (hM_bound p.1.1 p.1.2)
        (hM_abs p.1.1 p.1.2) ht_pos.le).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_product, ← exp_nat_mul]
    dsimp only [ν]; congr 1; push_cast; ring
  have hsub_exp : {ω | exp 2 * ν < sparseBlockAbsSum (M ω) S T ∧
        128 * L < sparseBlockAbsSum (M ω) S T * log (sparseBlockAbsSum (M ω) S T / (exp 1 * ν))} ⊆
      {ω | exp (t * B) ≤ exp (t * sparseBlockAbsSum (M ω) S T)} := fun ω hω ↦
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsub_B hω) ht_pos.le)
  have hmul : exp (t * B) * P.real {ω | exp 2 * ν < sparseBlockAbsSum (M ω) S T ∧
        128 * L < sparseBlockAbsSum (M ω) S T * log (sparseBlockAbsSum (M ω) S T / (exp 1 * ν))} ≤
      exp ((exp t - 1) * ν) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub_exp (measure_ne_top P _))
      (exp_pos _).le).trans ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ ↦ (exp_pos _).le) (integrable_exp_mul_sum_abs (S ×ˢ T)
        (fun p _ ↦ hM_meas p.1 p.2) (fun p _ ↦ hM_bound p.1 p.2) ht_pos.le)
      (exp (t * B))).trans htot_le)
  have hrate' : (exp t - 1) * ν - t * B ≤ -64 * sparseHeavyThreshold n μ S T := by
    dsimp only [L] at hrate; have := neg_le_neg hrate; linear_combination this
  exact ((le_div_iff₀' (exp_pos _)).mpr hmul).trans
    ((by rw [← exp_sub] :
        exp ((exp t - 1) * ν) / exp (t * B) = exp ((exp t - 1) * ν - t * B)).trans_le
      (exp_le_exp.mpr hrate'))

private lemma nat_choose_le_exp_mul_div_pow {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : k ≤ m) :
    (Nat.choose n k : ℝ) ≤ (exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  set x : ℝ := (m : ℝ) / (n : ℝ); have hx_pos : 0 < x := div_pos hm_pos hn_pos
  have hterm_le : (Nat.choose n k : ℝ) * x ^ k ≤ (1 + x) ^ n := by
    have hsum := Finset.single_le_sum
      (f := fun j ↦ x ^ j * (1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega) : k ∈ Finset.range (n + 1))
    rw [← add_pow, add_comm x 1] at hsum; simpa [mul_comm] using hsum
  have hexp_le : (1 + x) ^ n ≤ exp (m : ℝ) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp x] : 1 + x ≤ exp x) n).trans_eq
      (by rw [← exp_nat_mul]; congr 1; dsimp only [x]; field_simp [hn_pos.ne'])
  have hchoose_le : (Nat.choose n k : ℝ) ≤ exp (m : ℝ) * ((n : ℝ) / (m : ℝ)) ^ k :=
    (by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx_pos.ne', one_pow, mul_one] :
      (Nat.choose n k : ℝ) = ((Nat.choose n k : ℝ) * x ^ k) * (x⁻¹) ^ k).trans_le
      (by rw [show x⁻¹ = (n : ℝ) / (m : ℝ) by dsimp only [x]; rw [inv_div]]
          exact mul_le_mul_of_nonneg_right (hterm_le.trans hexp_le) (by positivity))
  exact hchoose_le.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_div hm_pos).mpr hmn_r) hk) (exp_pos _).le).trans_eq
    (by rw [mul_div_assoc, mul_pow, ← exp_nat_mul]; simp))

private lemma card_finset_card_le_bound {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty ∧ S.card ≤ m)).card : ℝ) ≤
    (exp 1 * (n : ℝ) / (m : ℝ)) ^ (2 * m) := by
  let F := Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty ∧ S.card ≤ m)
  have hsub : F ⊆ (Finset.Icc 1 m).biUnion fun k ↦ Finset.univ.powersetCard k := fun S hS ↦ by
    rcases (Finset.mem_filter.mp hS).2 with ⟨hne, hle⟩
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hne, hle⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩⟩
  have hcard_nat : F.card ≤ ∑ k ∈ Finset.Icc 1 m, Nat.choose n k :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq
      (Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]))
  have hcard_r : (F.card : ℝ) ≤ (m : ℝ) * (exp 1 * (n : ℝ) / (m : ℝ)) ^ m :=
    (by exact_mod_cast hcard_nat : (F.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (Nat.choose n k : ℝ)).trans
      ((Finset.sum_le_sum fun k hk ↦
        nat_choose_le_exp_mul_div_pow hm hmn (Finset.mem_Icc.mp hk).2).trans_eq
        (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hbase : (2 : ℝ) ≤ exp 1 * (n : ℝ) / (m : ℝ) := by
    rw [mul_div_assoc]; exact two_le_exp_one.trans (le_mul_of_one_le_right (by positivity)
      ((one_le_div hm_pos).mpr hmn_r))
  have hm_le_pow : (m : ℝ) ≤ (exp 1 * (n : ℝ) / (m : ℝ)) ^ m :=
    ((by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self : (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)).trans_eq
      (by push_cast; rfl)).trans (pow_le_pow_left₀ zero_le_two hbase m)
  exact hcard_r.trans ((mul_le_mul_of_nonneg_right hm_le_pow (by positivity)).trans_eq
    (by rw [← pow_add, two_mul]))

/-- Probability bound showing that `NoHeavyBlock μ M` holds with probability at least
`1 - exp(-n * μ)` when `μ ≥ 2 * log n / n`. -/
theorem measureReal_sparse_heavy_block_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ_lb : 2 * log (n : ℝ) / (n : ℝ) ≤ μ)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM_meas : ∀ i j, Measurable fun ω ↦ M ω i j)
    (hM_indep : iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ M ω p.1 p.2) P)
    (hM_bound : ∀ i j, ∀ᵐ ω ∂P, |M ω i j| ≤ 1) (hM_abs : ∀ i j, ∫ ω, |M ω i j| ∂P ≤ μ) :
    P.real {ω | ¬NoHeavyBlock μ (M ω)} ≤ exp (-(n : ℝ) * μ) := by
  let E_pair : Finset (Fin n) × Finset (Fin n) → Set Ω := fun q ↦
    {ω | exp 2 * (((q.1.card * q.2.card : ℕ) : ℝ) * μ) < sparseBlockAbsSum (M ω) q.1 q.2 ∧
      128 * sparseHeavyThreshold n μ q.1 q.2 < sparseBlockAbsSum (M ω) q.1 q.2 *
        log (sparseBlockAbsSum (M ω) q.1 q.2 /
          (exp 1 * (((q.1.card * q.2.card : ℕ) : ℝ) * μ)))}
  let F_m : ℕ → Finset (Finset (Fin n)) := fun m ↦
    Finset.univ.filter fun S : Finset (Fin n) ↦ S.Nonempty ∧ S.card ≤ m
  let P_m : ℕ → Finset (Finset (Fin n) × Finset (Fin n)) := fun m ↦
    (F_m m ×ˢ F_m m).filter fun q ↦ max q.1.card q.2.card = m
  have hsub : {ω | ¬NoHeavyBlock μ (M ω)} ⊆
      ⋃ m ∈ Finset.Icc 1 n, ⋃ q ∈ P_m m, E_pair q := fun ω hω ↦ by
    simp only [mem_ofPred_eq, NoHeavyBlock, not_forall, not_not, exists_prop] at hω
    rcases hω with ⟨S, T, hS, hT, h1, h2⟩
    let m := max S.card T.card
    exact mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨le_max_of_le_left (Finset.card_pos.mpr hS),
      max_le (by simpa using Finset.card_le_univ S) (by simpa using Finset.card_le_univ T)⟩,
      mem_iUnion₂.mpr ⟨(S, T), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS, le_max_left _ _⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT, le_max_right _ _⟩⟩, rfl⟩, ⟨h1, h2⟩⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_sum : ∀ m ∈ Finset.Icc 1 n,
      P.real (⋃ q ∈ P_m m, E_pair q) ≤ exp (-28) * exp (-32 * (n : ℝ) * μ) := by
    intro m hm_mem; rcases Finset.mem_Icc.mp hm_mem with ⟨hm1, hmn⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_le_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hlog_ge1 : 1 ≤ log (exp 1 * (n : ℝ) / (m : ℝ)) := by
      rw [mul_div_assoc]
      simpa [log_exp] using log_le_log (exp_pos 1)
        (le_mul_of_one_le_right (exp_pos 1).le ((one_le_div hm_pos).mpr hm_le_r))
    have hq_bound : ∀ q ∈ P_m m, P.real (E_pair q) ≤
        exp (-32 * (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))) * exp (-32 * (n : ℝ) * μ) :=
      fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hprod, hmax_eq⟩
        rcases Finset.mem_product.mp hprod with ⟨hS_mem, hT_mem⟩
        have htail := measureReal_blockAbsSum_tail_le hμ0 hM_meas hM_indep hM_bound hM_abs
          (Finset.mem_filter.mp hS_mem).2.1 (Finset.mem_filter.mp hT_mem).2.1
        have hL_eq : sparseHeavyThreshold n μ q.1 q.2 =
            max ((m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))) ((n : ℝ) * μ) := by
          dsimp only [sparseHeavyThreshold]; rw [hmax_eq]
        have h64_ge : 32 * (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ)) + 32 * (n : ℝ) * μ ≤
            64 * sparseHeavyThreshold n μ q.1 q.2 := by
          rw [hL_eq]
          linarith [le_max_left ((m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))) ((n : ℝ) * μ),
            le_max_right ((m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))) ((n : ℝ) * μ)]
        refine htail.trans ?_; rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have hcard_Pm : ((P_m m).card : ℝ) ≤ exp (4 * (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))) := by
      have hFm := card_finset_card_le_bound (n := n) (m := m) hm1 hmn
      have hbase_pos : 0 < exp 1 * (n : ℝ) / (m : ℝ) := by positivity
      have hpow_eq : (exp 1 * (n : ℝ) / (m : ℝ)) ^ (4 * m) =
          exp (4 * (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))) := by
        conv_lhs => rw [← exp_log hbase_pos, ← exp_nat_mul]
        congr 1; push_cast; ring
      exact ((by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _) :
          ((P_m m).card : ℝ) ≤ ((F_m m).card : ℝ) * ((F_m m).card : ℝ))).trans
        (((mul_self_le_mul_self (Nat.cast_nonneg _) hFm).trans_eq
            (by rw [← pow_add]; congr 1; ring)).trans_eq hpow_eq)
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmlog_ge1 : 1 ≤ (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ)) := by nlinarith
    exact (measureReal_biUnion_finset_le _ _).trans
      (((Finset.sum_le_sum hq_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hcard_Pm (by positivity)).trans
      ((by rw [← mul_assoc, ← exp_add]; congr 2; ring :
          exp (4 * (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))) *
            (exp (-32 * (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))) * exp (-32 * (n : ℝ) * μ)) =
          exp (-28 * ((m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ)))) *
            exp (-32 * (n : ℝ) * μ)).trans_le
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (exp_pos _).le))))
  have hlog_n_le : log (n : ℝ) ≤ (n : ℝ) * μ := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_nn : 0 ≤ log (n : ℝ) := log_nonneg (by linarith)
    have h2 : 2 * log (n : ℝ) ≤ (n : ℝ) * μ :=
      ((div_le_iff₀ hn_pos).mp hμ_lb).trans_eq (mul_comm _ _)
    linarith
  have hnμ_pos : 0 < (n : ℝ) * μ := mul_pos hn_pos hμ0
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le (Finset.Icc 1 n) (fun m ↦ ⋃ q ∈ P_m m, E_pair q))).trans
    (((Finset.sum_le_sum hm_sum).trans_eq
        (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])).trans
    ((by rw [show (n : ℝ) * (exp (-28) * exp (-32 * (n : ℝ) * μ)) =
          exp (log (n : ℝ)) * exp (-28) * exp (-32 * (n : ℝ) * μ) by rw [exp_log hn_pos]; ring,
          ← exp_add, ← exp_add]; congr 1; ring :
        (n : ℝ) * (exp (-28) * exp (-32 * (n : ℝ) * μ)) =
          exp (log (n : ℝ) - 28 - 32 * (n : ℝ) * μ)).trans_le
      (exp_le_exp.mpr (by linarith))))

end HeavyDiscrepancyTail

/-! ### 5. `[Nontrivial]` non-vacuity and sharpness witnesses on `Fin 2 × Fin 2` -/

section Witnesses

/-- **Positive `[Nontrivial]` witness on `Fin 2 × Fin 2`**: on a nontrivial matrix space, the
zero matrix trivially satisfies `NoHeavyBlock 1 0`. -/
theorem exists_nontrivial_noHeavyBlock_witness :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧ NoHeavyBlock 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨inferInstance, fun S T hS hT hbad ↦ ?_⟩
  have hsum : sparseBlockAbsSum (0 : Matrix (Fin 2) (Fin 2) ℝ) S T = 0 := by
    simp [sparseBlockAbsSum]
  have hpos : 0 < exp 2 * (((S.card * T.card : ℕ) : ℝ) * 1) := by
    have := Finset.card_pos.mpr hS; have := Finset.card_pos.mpr hT; positivity
  linarith [hbad.1]

/-- **Negative witness on `Fin 2 × Fin 2`**: the all-ones matrix fails `NoHeavyBlock (exp (-400))`
because the `1 × 1` block `{0} × {0}` violates the entropic discrepancy threshold. -/
theorem not_noHeavyBlock_large_allOnes_fin_two :
    ¬ NoHeavyBlock (exp (-400)) (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
  intro h
  refine h {0} {0} (Finset.singleton_nonempty 0) (Finset.singleton_nonempty 0) ⟨?_, ?_⟩
  · simp only [sparseBlockAbsSum_def, Finset.singleton_product_singleton, Finset.sum_singleton,
      Matrix.of_apply, abs_one, Finset.card_singleton, Nat.cast_one, one_mul]
    rw [← exp_add]
    exact exp_lt_one_iff.mpr (by norm_num : (2 : ℝ) + (-400 : ℝ) < 0)
  · simp only [sparseBlockAbsSum_def, sparseHeavyThreshold_def, Finset.singleton_product_singleton,
      Finset.sum_singleton, Matrix.of_apply, abs_one, Finset.card_singleton, Nat.max_self,
      Nat.cast_one, one_mul, Nat.cast_ofNat]
    have hdiv : 1 / (exp 1 * exp (-400)) = exp 399 := by
      rw [← exp_add, one_div, ← exp_neg]
      congr 1; norm_num
    rw [hdiv, log_exp]
    have hlog2 : log (exp 1 * 2 / 1) ≤ 2 := by
      rw [div_one, log_mul (exp_pos 1).ne' zero_lt_two.ne', log_exp]
      linarith [log_le_sub_one_of_pos zero_lt_two]
    have hexp400 : 2 * exp (-400) ≤ 2 := by
      have : exp (-400) ≤ exp 0 := exp_le_exp.mpr (by norm_num)
      rw [exp_zero] at this; linarith
    have hmax : max (log (exp 1 * 2 / 1)) (2 * exp (-400)) ≤ 2 := max_le hlog2 hexp400
    linarith

end Witnesses

end ProbabilityTheory
