module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Multivariate Conditional-Lindeberg Martingale Array CLT with Matrix Multipliers

Resnick and Samorodnitsky's multivariate martingale difference array central limit theorem with
deterministic uniformly bounded matrix multipliers combines the scalar conditional-Lindeberg
martingale CLT (`IsMartingaleDiffArray.tendstoInDistribution_sum_of_condLindeberg`) with the
Gaussian Cramér–Wold device (`MeasureTheory.tendstoInDistribution_iff_forall_inner`). Given a
square-integrable martingale difference array `Ξ` in `EuclideanSpace ℝ ι` satisfying the
coordinatewise conditional Lindeberg condition (`IsMultivariateCondLindebergArray`) and uniformly
entrywise bounded deterministic matrices `A n : Matrix κ ι ℝ`, convergence in probability of the
transformed predictable covariance matrices `A n * V n * (A n)ᵀ` to a deterministic matrix
`S : Matrix κ κ ℝ` automatically forces `S.PosSemidef` and yields convergence in distribution of
`∑ j ∈ Finset.range (k n), (A n).toEuclideanLin (Ξ n j ω)` to `multivariateGaussian 0 S`. This
module also records uniqueness of limiting Gaussian parameters and concrete examples on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.IsMultivariateCondLindebergArray`,
  `ProbabilityTheory.isMultivariateCondLindebergArray_def`,
  `ProbabilityTheory.isMultivariateCondLindebergArray_iff`,
  `ProbabilityTheory.isMultivariateCondLindebergArray_zero`,
  `ProbabilityTheory.isMultivariateCondLindebergArray_zero_length`: coordinatewise conditional
  Lindeberg condition for vector-valued triangular arrays in `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.posSemidef_of_tendsto_measureReal_matrix`,
  `ProbabilityTheory.IsMartingaleDiffArray.posSemidef_of_matrix_condCov_tendsto`: positive
  semidefiniteness of deterministic probability limits of random symmetric positive semidefinite
  matrices and transformed predictable covariance matrices.
* `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_matrix_of_condLindeberg`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_multivariate_of_condLindeberg`:
  multivariate conditional-Lindeberg martingale difference array central limit theorems with
  uniformly bounded deterministic matrix multipliers and identity specialization.
* `ProbabilityTheory.gaussianReal_variance_eq_of_tendstoInDistribution`,
  `ProbabilityTheory.multivariateGaussian_cov_eq_of_tendstoInDistribution`: uniqueness of mean and
  variance / covariance parameters for univariate and multivariate Gaussian distributional limits.
* `ProbabilityTheory.exists_multivariate_condLindeberg_and_not_condLindeberg`,
  `ProbabilityTheory.exists_multivariate_martingale_matrix_clt_witness`: concrete examples on
  `EuclideanSpace ℝ (Fin 2)` separating the coordinatewise conditional Lindeberg condition and
  instantiating the matrix-multiplier CLT with a non-identity matrix.
-/

public section

open Filter Matrix MeasureTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Private Helpers -/

section Helpers

private lemma tendsto_measureReal_abs_sub_ge_congr {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → ℝ} {c : ℝ} (hXY : ∀ n, X n =ᵐ[P n] Y n)
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Y n ω - c|}) atTop (𝓝 0) :=
  fun ε hε ↦ (hX ε hε).congr fun n ↦
    measureReal_congr ((hXY n).mono fun _ hω ↦ by simp [hω])

private lemma tendsto_measureReal_finsetSum_abs_sub_ge {ι : Type*} {s : Finset ι}
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ι → (n : ℕ) → Ω n → ℝ} {c : ι → ℝ}
    (hX : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X i n ω - c i|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(∑ i ∈ s, X i n ω) - ∑ i ∈ s, c i|}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro ε hε; refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {ω : Ω n | ε ≤ |(∑ i ∈ (∅ : Finset ι), X i n ω) - ∑ i ∈ (∅ : Finset ι), c i|} = ∅ by
      ext ω; simp [not_le_of_gt hε], measureReal_empty]
  | insert a t hat ih =>
    intro ε hε
    have ha := hX a (Finset.mem_insert_self a t) (ε / 2) (half_pos hε)
    have ht := ih (fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)) (ε / 2) (half_pos hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using ha.add ht)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Finset.sum_insert hat] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot; push Not at hnot
    have htri : |(X a n ω + ∑ i ∈ t, X i n ω) - (c a + ∑ i ∈ t, c i)| ≤
        |X a n ω - c a| + |(∑ i ∈ t, X i n ω) - ∑ i ∈ t, c i| := by
      rw [show (X a n ω + ∑ i ∈ t, X i n ω) - (c a + ∑ i ∈ t, c i) =
        (X a n ω - c a) + ((∑ i ∈ t, X i n ω) - ∑ i ∈ t, c i) by ring]
      exact abs_add_le _ _
    linarith [hnot.1, hnot.2]

private lemma tendsto_measureReal_const_mul_abs_sub_ge {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → ℝ} {c α : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |α * X n ω - α * c|}) atTop (𝓝 0) := by
  intro ε hε
  by_cases hα : α = 0
  · subst hα; refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {ω : Ω n | ε ≤ |(0 : ℝ) * X n ω - 0 * c|} = ∅ by ext ω; simp [not_le_of_gt hε],
      measureReal_empty]
  · have hα_pos : 0 < |α| := abs_pos.mpr hα
    refine (hX (ε / |α|) (div_pos hε hα_pos)).congr fun n ↦ ?_
    congr 1; ext ω; simp [← mul_sub, abs_mul, div_le_iff₀' hα_pos]

private lemma tendsto_measureReal_finsetSum_ge_zero {ι : Type*} {s : Finset ι}
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : ι → (n : ℕ) → Ω n → ℝ}
    (hY : ∀ i ∈ s, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ Y i n ω}) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑ i ∈ s, Y i n ω}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro δ hδ; refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {ω : Ω n | δ ≤ ∑ i ∈ (∅ : Finset ι), Y i n ω} = ∅ by
      ext ω; simp [not_le_of_gt hδ], measureReal_empty]
  | insert a t hat ih =>
    intro δ hδ
    have ha := hY a (Finset.mem_insert_self a t) (δ / 2) (half_pos hδ)
    have ht := ih (fun i hi ↦ hY i (Finset.mem_insert_of_mem hi)) (δ / 2) (half_pos hδ)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using ha.add ht)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Finset.sum_insert hat] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot; push Not at hnot
    linarith [hnot.1, hnot.2]

private lemma dotProduct_mul_mul_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (V : Matrix ι ι ℝ) (u : κ → ℝ) :
    u ⬝ᵥ (A * V * Aᵀ) *ᵥ u = (Aᵀ *ᵥ u) ⬝ᵥ V *ᵥ (Aᵀ *ᵥ u) := by
  calc u ⬝ᵥ (A * V * Aᵀ) *ᵥ u
      = u ⬝ᵥ A *ᵥ (V *ᵥ (Aᵀ *ᵥ u)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (u ᵥ* A) ⬝ᵥ V *ᵥ (Aᵀ *ᵥ u) := Matrix.dotProduct_mulVec u A (V *ᵥ (Aᵀ *ᵥ u))
    _ = (Aᵀ *ᵥ u) ⬝ᵥ V *ᵥ (Aᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]

private lemma sq_indicator_sum_le {ι : Type*} [Fintype ι] (c x : ι → ℝ) {ε C : ℝ}
    (hC : 0 < C) (hc : ∀ i : ι, |c i| ≤ C) :
    (∑ i : ι, c i * x i) ^ 2 * Set.indicator {z : ℝ | ε < |z|} 1 (∑ i : ι, c i * x i) ≤
      ((Fintype.card ι : ℝ) * C) ^ 2 *
        ∑ i : ι, x i ^ 2 *
          Set.indicator {z : ℝ | ε / ((Fintype.card ι : ℝ) * C) < |z|} 1 (x i) := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp
  have hd : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  have hdC : 0 < (Fintype.card ι : ℝ) * C := mul_pos hd hC
  by_cases hsum : ε < |∑ i : ι, c i * x i|
  · rw [Set.indicator_of_mem hsum, Pi.one_apply, mul_one]
    have hcs : (∑ i : ι, c i * x i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (c i * x i) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ c i * x i)
      simpa only [Finset.card_univ] using h
    have hex : ∃ i₀ : ι, ε / ((Fintype.card ι : ℝ) * C) < |x i₀| := by
      by_contra hall; push Not at hall
      have hle : |∑ i : ι, c i * x i| ≤ ε := by
        calc |∑ i : ι, c i * x i|
            ≤ ∑ i : ι, |c i * x i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : ι, |c i| * |x i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ ∑ _ : ι, C * (ε / ((Fintype.card ι : ℝ) * C)) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul (hc i) (hall i) (abs_nonneg _) hC.le
          _ = (Fintype.card ι : ℝ) * (C * (ε / ((Fintype.card ι : ℝ) * C))) := by simp
          _ = ε := by field_simp [hd.ne', hC.ne']
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨i_max, _, hi_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset ι) (fun i ↦ |x i|) Finset.univ_nonempty
    have hmax_gt : ε / ((Fintype.card ι : ℝ) * C) < |x i_max| :=
      hi₀.trans_le (hi_max i₀ (Finset.mem_univ i₀))
    have hmax_sq_le : ∑ i : ι, (c i * x i) ^ 2 ≤
        (Fintype.card ι : ℝ) * C ^ 2 * x i_max ^ 2 := by
      calc ∑ i : ι, (c i * x i) ^ 2
          ≤ ∑ _ : ι, C ^ 2 * x i_max ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [mul_pow, ← sq_abs (c i), ← sq_abs (x i), ← sq_abs (x i_max)]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hc i) 2)
              (pow_le_pow_left₀ (abs_nonneg _) (hi_max i (Finset.mem_univ i)) 2)
              (sq_nonneg _) (sq_nonneg _)
        _ = (Fintype.card ι : ℝ) * C ^ 2 * x i_max ^ 2 := by simp [mul_assoc]
    have hterm_le : x i_max ^ 2 ≤ ∑ i : ι, x i ^ 2 *
        Set.indicator {z : ℝ | ε / ((Fintype.card ι : ℝ) * C) < |z|} 1 (x i) := by
      have hsingle : x i_max ^ 2 = x i_max ^ 2 *
          Set.indicator {z : ℝ | ε / ((Fintype.card ι : ℝ) * C) < |z|} 1 (x i_max) := by
        rw [Set.indicator_of_mem hmax_gt, Pi.one_apply, mul_one]
      rw [hsingle]
      exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (Finset.mem_univ i_max)
    calc (∑ i : ι, c i * x i) ^ 2
        ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (c i * x i) ^ 2 := hcs
      _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * C ^ 2 * x i_max ^ 2) :=
          mul_le_mul_of_nonneg_left hmax_sq_le hd.le
      _ = ((Fintype.card ι : ℝ) * C) ^ 2 * x i_max ^ 2 := by ring
      _ ≤ ((Fintype.card ι : ℝ) * C) ^ 2 * ∑ i : ι, x i ^ 2 *
            Set.indicator {z : ℝ | ε / ((Fintype.card ι : ℝ) * C) < |z|} 1 (x i) :=
          mul_le_mul_of_nonneg_left hterm_le (sq_nonneg _)
  · rw [Set.indicator_of_notMem hsum, mul_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))

private lemma isCondLindebergArray_matrix_inner {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {A : ℕ → Matrix κ ι ℝ}
    (hΞ : IsMartingaleDiffArray Ξ ℱ k P) (hA_bdd : ∃ B : ℝ, ∀ n r c, |A n r c| ≤ B)
    (hL : ∀ i : ι, IsCondLindebergArray (fun n j ω ↦ Ξ n j ω i) ℱ k P)
    (u : EuclideanSpace ℝ κ) :
    IsCondLindebergArray (fun n j ω ↦ ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫) ℱ k P := by
  obtain ⟨B, hB⟩ := hA_bdd
  let C : ℝ := 1 + ∑ r : κ, |u r| * max 0 B
  have hC_pos : 0 < C := by
    refine lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right ?_)
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (le_max_left _ _)
  let coeff : ℕ → ι → ℝ := fun n i ↦ ∑ r : κ, u r * A n r i
  have hcoeff_le (n : ℕ) (i : ι) : |coeff n i| ≤ C := by
    calc |∑ r : κ, u r * A n r i|
        ≤ ∑ r : κ, |u r * A n r i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : κ, |u r| * |A n r i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ r : κ, |u r| * max 0 B := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left ((hB n r i).trans (le_max_right _ _)) (abs_nonneg _)
      _ ≤ C := by dsimp only [C]; linarith
  have hinner_eq (n j : ℕ) (ω : Ω n) :
      ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫ = ∑ i : ι, coeff n i * Ξ n j ω i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, coeff, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    rw [isCondLindebergArray_iff]
    intro ε hε δ hδ
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hzero : ∀ j ω, ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫ = 0 := fun j ω ↦ by
      rw [hinner_eq]; simp
    simp [hzero, not_le_of_gt hδ]
  have hd : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  let M : ℝ := (Fintype.card ι : ℝ) * C
  have hM_pos : 0 < M := mul_pos hd hC_pos
  rw [isCondLindebergArray_iff]
  intro ε hε δ hδ
  have hcoord_int (n : ℕ) {j : ℕ} (hj : j < k n) (i : ι) :
      Integrable (fun ω ↦ Ξ n j ω i ^ 2 *
        Set.indicator {z : ℝ | ε / M < |z|} 1 (Ξ n j ω i)) (P n) := by
    have hmem : MemLp (fun ω ↦ Ξ n j ω i) 2 (P n) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hΞ.memLp n hj)
    have hsm : StronglyMeasurable (fun ω ↦ Ξ n j ω i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable
        (hΞ.stronglyMeasurable_ambient n hj)
    have hind_meas : Measurable (fun ω ↦ Set.indicator {z : ℝ | ε / M < |z|} (1 : ℝ → ℝ)
        (Ξ n j ω i)) := by
      have hset : MeasurableSet {ω : Ω n | ε / M < |Ξ n j ω i|} :=
        (continuous_abs.comp_stronglyMeasurable hsm).measurable measurableSet_Ioi
      have heq : (fun ω ↦ Set.indicator {z : ℝ | ε / M < |z|} (1 : ℝ → ℝ) (Ξ n j ω i)) =
          {ω : Ω n | ε / M < |Ξ n j ω i|}.indicator 1 := by
        ext ω; by_cases hω : ε / M < |Ξ n j ω i| <;> simp [hω]
      rw [heq]; exact measurable_const.indicator hset
    refine Integrable.mono' hmem.integrable_sq
      ((hsm.pow 2).aestronglyMeasurable.mul hind_meas.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ Ξ n j ω i ^ 2 *
        Set.indicator {z : ℝ | ε / M < |z|} (1 : ℝ → ℝ) (Ξ n j ω i) :=
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [Real.norm_of_nonneg hnn]
    by_cases hω : ε / M < |Ξ n j ω i| <;> simp [hω, sq_nonneg]
  have hproj_int (n : ℕ) {j : ℕ} (hj : j < k n) :
      Integrable (fun ω ↦ ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫ ^ 2 *
        Set.indicator {ω'' | ε < |⟪(A n).toEuclideanLin (Ξ n j ω''), u⟫|} 1 ω) (P n) := by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      (innerSL ℝ u).comp (LinearMap.toContinuousLinearMap (A n).toEuclideanLin)
    have hL : (fun ω ↦ ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫) = L ∘ Ξ n j := by
      ext ω; exact real_inner_comm u _
    have hmem : MemLp (fun ω ↦ ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫) 2 (P n) := by
      rw [hL]; exact L.comp_memLp' (hΞ.memLp n hj)
    have hsm : StronglyMeasurable (fun ω ↦ ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫) := by
      rw [hL]; exact L.continuous.comp_stronglyMeasurable (hΞ.stronglyMeasurable_ambient n hj)
    have hset : MeasurableSet {ω : Ω n | ε < |⟪(A n).toEuclideanLin (Ξ n j ω), u⟫|} :=
      (continuous_abs.comp_stronglyMeasurable hsm).measurable measurableSet_Ioi
    refine Integrable.mono' hmem.integrable_sq
      ((hsm.pow 2).aestronglyMeasurable.mul
        (measurable_const.indicator hset).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫ ^ 2 *
        Set.indicator {ω'' | ε < |⟪(A n).toEuclideanLin (Ξ n j ω''), u⟫|} (1 : Ω n → ℝ) ω :=
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [Real.norm_of_nonneg hnn]
    by_cases hω : ε < |⟪(A n).toEuclideanLin (Ξ n j ω), u⟫| <;> simp [hω, sq_nonneg]
  have hdom_ae (n : ℕ) :
      (fun ω ↦ ∑ j ∈ Finset.range (k n),
          ((P n)[fun ω' ↦ ⟪(A n).toEuclideanLin (Ξ n j ω'), u⟫ ^ 2 *
            Set.indicator {ω'' | ε < |⟪(A n).toEuclideanLin (Ξ n j ω''), u⟫|} 1 ω' | ℱ n j]) ω)
        ≤ᵐ[P n]
      fun ω ↦ ∑ i : ι, M ^ 2 * ∑ j ∈ Finset.range (k n),
        ((P n)[fun ω' ↦ Ξ n j ω' i ^ 2 *
          Set.indicator {ω'' | ε / M < |Ξ n j ω'' i|} 1 ω' | ℱ n j]) ω := by
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P n,
        ((P n)[fun ω' ↦ ⟪(A n).toEuclideanLin (Ξ n j.1 ω'), u⟫ ^ 2 *
          Set.indicator {ω'' | ε < |⟪(A n).toEuclideanLin (Ξ n j.1 ω''), u⟫|} 1 ω' | ℱ n j.1]) ω ≤
        M ^ 2 * ∑ i : ι, ((P n)[fun ω' ↦ Ξ n j.1 ω' i ^ 2 *
          Set.indicator {ω'' | ε / M < |Ξ n j.1 ω'' i|} 1 ω' | ℱ n j.1]) ω := fun j ↦ by
      have hrhs_int : Integrable (fun ω ↦ M ^ 2 * ∑ i : ι, Ξ n j.1 ω i ^ 2 *
          Set.indicator {z : ℝ | ε / M < |z|} 1 (Ξ n j.1 ω i)) (P n) :=
        (integrable_finsetSum _ fun i _ ↦ hcoord_int n j.2 i).const_mul (M ^ 2)
      have hpt (ω : Ω n) :
          ⟪(A n).toEuclideanLin (Ξ n j.1 ω), u⟫ ^ 2 *
              Set.indicator {ω'' | ε < |⟪(A n).toEuclideanLin (Ξ n j.1 ω''), u⟫|} 1 ω ≤
            M ^ 2 * ∑ i : ι, Ξ n j.1 ω i ^ 2 *
              Set.indicator {z : ℝ | ε / M < |z|} 1 (Ξ n j.1 ω i) := by
        have hind_eq : Set.indicator {ω'' : Ω n | ε < |⟪(A n).toEuclideanLin (Ξ n j.1 ω''), u⟫|}
            (1 : Ω n → ℝ) ω =
            Set.indicator {z : ℝ | ε < |z|} (1 : ℝ → ℝ) ⟪(A n).toEuclideanLin (Ξ n j.1 ω), u⟫ := by
          by_cases hω : ε < |⟪(A n).toEuclideanLin (Ξ n j.1 ω), u⟫| <;> simp [hω]
        rw [hind_eq, hinner_eq n j.1 ω]
        exact sq_indicator_sum_le (coeff n) (fun i ↦ Ξ n j.1 ω i) hC_pos (hcoeff_le n)
      have hmono := condExp_mono (m := ℱ n j.1) (hproj_int n j.2) hrhs_int (.of_forall hpt)
      have hsmul := condExp_smul (μ := P n) (M ^ 2)
        (fun ω ↦ ∑ i : ι, Ξ n j.1 ω i ^ 2 *
          Set.indicator {z : ℝ | ε / M < |z|} 1 (Ξ n j.1 ω i)) (ℱ n j.1)
      have hsum_eq : (fun ω ↦ ∑ i : ι, Ξ n j.1 ω i ^ 2 *
          Set.indicator {z : ℝ | ε / M < |z|} 1 (Ξ n j.1 ω i)) =
          ∑ i : ι, fun ω ↦ Ξ n j.1 ω i ^ 2 *
            Set.indicator {z : ℝ | ε / M < |z|} 1 (Ξ n j.1 ω i) := by ext ω; simp
      have hsum := condExp_finsetSum (μ := P n) (m := ℱ n j.1) (s := Finset.univ)
        (fun i _ ↦ hcoord_int n j.2 i)
      have hind_ae : ∀ i : ι, (P n)[fun ω' ↦ Ξ n j.1 ω' i ^ 2 *
            Set.indicator {z : ℝ | ε / M < |z|} 1 (Ξ n j.1 ω' i) | ℱ n j.1] =ᵐ[P n]
          (P n)[fun ω' ↦ Ξ n j.1 ω' i ^ 2 *
            Set.indicator {ω'' | ε / M < |Ξ n j.1 ω'' i|} 1 ω' | ℱ n j.1] := fun i ↦
        condExp_congr_ae (.of_forall fun ω' ↦ by
          by_cases hω' : ε / M < |Ξ n j.1 ω' i| <;> simp [hω'])
      filter_upwards [hmono, hsmul, hsum_eq ▸ hsum, eventually_all.mpr hind_ae]
        with ω hm hsm hsu hia
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hsm hsu
      calc ((P n)[fun ω' ↦ ⟪(A n).toEuclideanLin (Ξ n j.1 ω'), u⟫ ^ 2 *
              Set.indicator {ω'' | ε < |⟪(A n).toEuclideanLin (Ξ n j.1 ω''), u⟫|} 1 ω' |
              ℱ n j.1]) ω
          ≤ ((P n)[(M ^ 2) • fun ω' ↦ ∑ i : ι, Ξ n j.1 ω' i ^ 2 *
              Set.indicator {z : ℝ | ε / M < |z|} 1 (Ξ n j.1 ω' i) | ℱ n j.1]) ω := hm
        _ = M ^ 2 * ∑ i : ι, ((P n)[fun ω' ↦ Ξ n j.1 ω' i ^ 2 *
              Set.indicator {z : ℝ | ε / M < |z|} 1 (Ξ n j.1 ω' i) | ℱ n j.1]) ω := by
            rw [hsm, hsu]
        _ = M ^ 2 * ∑ i : ι, ((P n)[fun ω' ↦ Ξ n j.1 ω' i ^ 2 *
              Set.indicator {ω'' | ε / M < |Ξ n j.1 ω'' i|} 1 ω' | ℱ n j.1]) ω :=
            congrArg (M ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ hia i)
    filter_upwards [eventually_all.mpr hall] with ω hω
    calc ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ ⟪(A n).toEuclideanLin (Ξ n j ω'), u⟫ ^ 2 *
              Set.indicator {ω'' | ε < |⟪(A n).toEuclideanLin (Ξ n j ω''), u⟫|} 1 ω' | ℱ n j]) ω
        ≤ ∑ j ∈ Finset.range (k n), M ^ 2 * ∑ i : ι,
            ((P n)[fun ω' ↦ Ξ n j ω' i ^ 2 *
              Set.indicator {ω'' | ε / M < |Ξ n j ω'' i|} 1 ω' | ℱ n j]) ω :=
          Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
      _ = ∑ i : ι, M ^ 2 * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ Ξ n j ω' i ^ 2 *
              Set.indicator {ω'' | ε / M < |Ξ n j ω'' i|} 1 ω' | ℱ n j]) ω := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hrhs_tendsto : Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑ i : ι, M ^ 2 *
      ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ Ξ n j ω' i ^ 2 *
        Set.indicator {ω'' | ε / M < |Ξ n j ω'' i|} 1 ω' | ℱ n j]) ω}) atTop (𝓝 0) := by
    refine tendsto_measureReal_finsetSum_ge_zero (fun i _ δ' hδ' ↦ ?_) δ hδ
    refine ((isCondLindebergArray_iff.mp (hL i))
        (ε / M) (div_pos hε hM_pos) (δ' / M ^ 2) (by positivity)).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, div_le_iff₀' (sq_pos_of_pos hM_pos)]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hrhs_tendsto
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae ((hdom_ae n).mono fun _ hω hle ↦ hle.trans hω))

end Helpers

/-! ### 1. Multivariate Conditional Lindeberg Condition -/

section MultivariateCondLindeberg

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- A multivariate triangular array `Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι` satisfies the
**coordinatewise conditional Lindeberg condition** with respect to row filtrations `ℱ`, row
lengths `k`, and measures `P` if every coordinate array `(n, j, ω) ↦ Ξ n j ω i` satisfies
`ProbabilityTheory.IsCondLindebergArray`. -/
def IsMultivariateCondLindebergArray {ι : Type*}
    (Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι) (ℱ : (n : ℕ) → Filtration ℕ (mΩ n))
    (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) : Prop :=
  ∀ i : ι, IsCondLindebergArray (fun n j ω ↦ Ξ n j ω i) ℱ k P

/-- Definitional unfolding of `ProbabilityTheory.IsMultivariateCondLindebergArray`. -/
theorem isMultivariateCondLindebergArray_def {ι : Type*}
    (Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι) (ℱ : (n : ℕ) → Filtration ℕ (mΩ n))
    (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) :
    IsMultivariateCondLindebergArray Ξ ℱ k P =
      (∀ i : ι, IsCondLindebergArray (fun n j ω ↦ Ξ n j ω i) ℱ k P) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsMultivariateCondLindebergArray`. -/
theorem isMultivariateCondLindebergArray_iff {ι : Type*}
    {Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} :
    IsMultivariateCondLindebergArray Ξ ℱ k P ↔
      ∀ i : ι, IsCondLindebergArray (fun n j ω ↦ Ξ n j ω i) ℱ k P := by rfl

/-- The identically zero Euclidean array satisfies `IsMultivariateCondLindebergArray`. -/
theorem isMultivariateCondLindebergArray_zero {ι : Type*}
    (ℱ : (n : ℕ) → Filtration ℕ (mΩ n)) (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) :
    IsMultivariateCondLindebergArray (fun _ _ _ ↦ (0 : EuclideanSpace ℝ ι)) ℱ k P :=
  fun _ ↦ isCondLindebergArray_zero ℱ k P

/-- Any Euclidean array with identically zero row lengths satisfies
`IsMultivariateCondLindebergArray`. -/
theorem isMultivariateCondLindebergArray_zero_length {ι : Type*}
    (Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι) (ℱ : (n : ℕ) → Filtration ℕ (mΩ n))
    (P : (n : ℕ) → Measure (Ω n)) :
    IsMultivariateCondLindebergArray Ξ ℱ (fun _ ↦ 0) P :=
  fun i ↦ isCondLindebergArray_zero_length (fun n j ω ↦ Ξ n j ω i) ℱ P

end MultivariateCondLindeberg

/-! ### 2. Positive Semidefiniteness of Probability Limits of Random Matrices -/

section MatrixProbabilityLimits

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- **Positive semidefiniteness of deterministic probability limits**: if random real matrices
`M n : Ω n → Matrix κ κ ℝ` on probability spaces `(P n)` are almost surely symmetric with
nonnegative quadratic forms and converge entrywise in `(P n).real`-probability to a deterministic
matrix `S : Matrix κ κ ℝ`, then `S.PosSemidef`. -/
theorem posSemidef_of_tendsto_measureReal_matrix {κ : Type*} [Fintype κ]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {M : (n : ℕ) → Ω n → Matrix κ κ ℝ} {S : Matrix κ κ ℝ}
    (hsym : ∀ n a b, ∀ᵐ ω ∂P n, M n ω a b = M n ω b a)
    (hquad : ∀ n (u : κ → ℝ), ∀ᵐ ω ∂P n, 0 ≤ star u ⬝ᵥ M n ω *ᵥ u)
    (hM_prob : ∀ (a b : κ) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |M n ω a b - S a b|}) atTop (𝓝 0)) :
    S.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial]
    by_contra hne
    let ε : ℝ := |S b a - S a b| / 2
    have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hsum : Tendsto (fun n ↦ (P n).real {ω | ε ≤ |M n ω b a - S b a|} +
        (P n).real {ω | ε ≤ |M n ω a b - S a b|}) atTop (𝓝 0) := by
      simpa using (hM_prob b a ε hε).add (hM_prob a b ε hε)
    obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds zero_lt_one)).exists
    have hcompl_lt : (P n).real ({ω | ε ≤ |M n ω b a - S b a|} ∪
        {ω | ε ≤ |M n ω a b - S a b|}) < 1 :=
      (measureReal_union_le _ _).trans_lt hn
    have hne_univ : ({ω | ε ≤ |M n ω b a - S b a|} ∪
        {ω | ε ≤ |M n ω a b - S a b|})ᶜ ∩ {ω | M n ω a b = M n ω b a} ≠ ∅ := by
      intro hemp
      have hsub : {ω | M n ω a b = M n ω b a} ⊆
          {ω | ε ≤ |M n ω b a - S b a|} ∪ {ω | ε ≤ |M n ω a b - S a b|} := fun ω hω ↦ by
        by_contra hnot
        have hmem : ω ∈ ({ω | ε ≤ |M n ω b a - S b a|} ∪
            {ω | ε ≤ |M n ω a b - S a b|})ᶜ ∩ {ω | M n ω a b = M n ω b a} := ⟨hnot, hω⟩
        rw [hemp] at hmem; exact hmem
      have h1 : (P n).real {ω | M n ω a b = M n ω b a} = 1 := by
        have hae : ({ω | M n ω a b = M n ω b a} : Set (Ω n)) =ᵐ[P n] Set.univ :=
          (hsym n a b).mono fun _ hω ↦ by simp [hω]
        rw [measureReal_congr hae, probReal_univ]
      have hle : (P n).real {ω | M n ω a b = M n ω b a} ≤
          (P n).real ({ω | ε ≤ |M n ω b a - S b a|} ∪ {ω | ε ≤ |M n ω a b - S a b|}) :=
        measureReal_mono hsub
      linarith
    obtain ⟨ω, hω_c, hω_sym⟩ := Set.nonempty_iff_ne_empty.mpr hne_univ
    rw [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hω_c
    push Not at hω_c
    have hsym_eq : M n ω a b = M n ω b a := hω_sym
    have htri : |S b a - S a b| ≤ |M n ω b a - S b a| + |M n ω a b - S a b| := by
      rw [show S b a - S a b = (M n ω a b - S a b) - (M n ω b a - S b a) by rw [hsym_eq]; ring]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    have h2ε : 2 * ε = |S b a - S a b| := by dsimp only [ε]; ring
    linarith [hω_c.1, hω_c.2]
  · intro u
    by_contra hlt; push Not at hlt
    let ε : ℝ := -(star u ⬝ᵥ S *ᵥ u)
    have hε : 0 < ε := neg_pos.mpr hlt
    have hq_prob : Tendsto (fun n ↦ (P n).real {ω | ε ≤ |star u ⬝ᵥ M n ω *ᵥ u -
        star u ⬝ᵥ S *ᵥ u|}) atTop (𝓝 0) := by
      have hexp (Q : Matrix κ κ ℝ) : star u ⬝ᵥ Q *ᵥ u =
          ∑ a : κ, ∑ b : κ, u a * u b * Q a b := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hexp]
      exact tendsto_measureReal_finsetSum_abs_sub_ge (fun a _ ↦
        tendsto_measureReal_finsetSum_abs_sub_ge fun b _ ↦
          tendsto_measureReal_const_mul_abs_sub_ge (hM_prob a b)) ε hε
    obtain ⟨n, hn⟩ := (hq_prob.eventually (gt_mem_nhds zero_lt_one)).exists
    have hsub : {ω | 0 ≤ star u ⬝ᵥ M n ω *ᵥ u} ⊆
        {ω | ε ≤ |star u ⬝ᵥ M n ω *ᵥ u - star u ⬝ᵥ S *ᵥ u|} := fun ω hω ↦ by
      change ε ≤ |star u ⬝ᵥ M n ω *ᵥ u - star u ⬝ᵥ S *ᵥ u|
      have hge : 0 ≤ star u ⬝ᵥ M n ω *ᵥ u := hω
      exact le_abs.mpr (Or.inl (by dsimp only [ε]; linarith))
    have h1 : (P n).real {ω | 0 ≤ star u ⬝ᵥ M n ω *ᵥ u} = 1 := by
      have hae : ({ω | 0 ≤ star u ⬝ᵥ M n ω *ᵥ u} : Set (Ω n)) =ᵐ[P n] Set.univ :=
        (hquad n u).mono fun _ hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
      rw [measureReal_congr hae, probReal_univ]
    have hle : (P n).real {ω | 0 ≤ star u ⬝ᵥ M n ω *ᵥ u} ≤
        (P n).real {ω | ε ≤ |star u ⬝ᵥ M n ω *ᵥ u - star u ⬝ᵥ S *ᵥ u|} :=
      measureReal_mono hsub
    linarith

/-- **Positive semidefiniteness of transformed predictable covariance limits**: for a
square-integrable multivariate martingale difference array `Ξ` in `EuclideanSpace ℝ ι` on
probability spaces `(P n)` and deterministic matrices `A n : Matrix κ ι ℝ`, if the transformed
predictable covariance matrices `A n * V n * (A n)ᵀ` converge entrywise in `(P n).real`-probability
to a deterministic matrix `S : Matrix κ κ ℝ`, then `S.PosSemidef`. -/
theorem IsMartingaleDiffArray.posSemidef_of_matrix_condCov_tendsto {ι κ : Type*}
    [Fintype ι] [Finite κ] {Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {A : ℕ → Matrix κ ι ℝ} {S : Matrix κ κ ℝ}
    (hΞ : IsMartingaleDiffArray Ξ ℱ k P)
    (hV_prob : ∀ (a b : κ) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |(A n * (Matrix.of fun p q : ι ↦ ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω) * (A n)ᵀ) a b - S a b|})
        atTop (𝓝 0)) :
    S.PosSemidef := by
  have : Fintype κ := Fintype.ofFinite κ
  let V : (n : ℕ) → Ω n → Matrix ι ι ℝ := fun n ω ↦ Matrix.of fun p q : ι ↦
    ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω
  let M : (n : ℕ) → Ω n → Matrix κ κ ℝ := fun n ω ↦ A n * V n ω * (A n)ᵀ
  refine posSemidef_of_tendsto_measureReal_matrix (M := M) ?_ ?_ hV_prob
  · intro n a b
    have hV_sym (p q : ι) : ∀ᵐ ω ∂P n, V n ω p q = V n ω q p := by
      have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P n,
          ((P n)[fun ω' ↦ Ξ n j.1 ω' p * Ξ n j.1 ω' q | ℱ n j.1]) ω =
            ((P n)[fun ω' ↦ Ξ n j.1 ω' q * Ξ n j.1 ω' p | ℱ n j.1]) ω := fun j ↦
        condExp_congr_ae (.of_forall fun ω' ↦ mul_comm _ _)
      filter_upwards [eventually_all.mpr hall] with ω hω
      exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    filter_upwards [eventually_all.mpr fun p : ι ↦ eventually_all.mpr fun q : ι ↦ hV_sym p q]
      with ω hω
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hω p q]; ring
  · intro n u
    let v : EuclideanSpace ℝ ι := toLp 2 ((A n)ᵀ *ᵥ u)
    have hquad_ae : ∀ᵐ ω ∂P n,
        star u ⬝ᵥ M n ω *ᵥ u =
          rowPredictableQuadVar (fun n' j ω' ↦ ⟪Ξ n' j ω', v⟫) ℱ k P n ω := by
      have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P n,
          ((P n)[fun ω' ↦ ⟪Ξ n j.1 ω', v⟫ ^ 2 | ℱ n j.1]) ω =
            ∑ p : ι, ∑ q : ι, v p * v q *
              ((P n)[fun ω' ↦ Ξ n j.1 ω' p * Ξ n j.1 ω' q | ℱ n j.1]) ω :=
        fun j ↦ hΞ.condExp_inner_sq_ae_eq v n j.2
      filter_upwards [eventually_all.mpr hall] with ω hω
      have hquad_eq : star u ⬝ᵥ M n ω *ᵥ u = ∑ p : ι, ∑ q : ι, v p * v q * V n ω p q := by
        have hstep : star u ⬝ᵥ (A n * V n ω * (A n)ᵀ) *ᵥ u =
            v.ofLp ⬝ᵥ V n ω *ᵥ v.ofLp := by
          rw [star_trivial]
          exact dotProduct_mul_mul_transpose_mulVec (A n) (V n ω) u
        rw [hstep]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hquad_eq, rowPredictableQuadVar_def]
      calc ∑ p : ι, ∑ q : ι, v p * v q *
              ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω
          = ∑ p : ι, ∑ j ∈ Finset.range (k n), ∑ q : ι, v p * v q *
              ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ = ∑ j ∈ Finset.range (k n), ∑ p : ι, ∑ q : ι, v p * v q *
              ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω := Finset.sum_comm
        _ = ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ ⟪Ξ n j ω', v⟫ ^ 2 | ℱ n j]) ω :=
            Finset.sum_congr rfl fun j hj ↦ (hω ⟨j, Finset.mem_range.mp hj⟩).symm
    have hnn_ae : ∀ᵐ ω ∂P n,
        0 ≤ rowPredictableQuadVar (fun n' j ω' ↦ ⟪Ξ n' j ω', v⟫) ℱ k P n ω := by
      have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P n,
          0 ≤ ((P n)[fun ω' ↦ ⟪Ξ n j.1 ω', v⟫ ^ 2 | ℱ n j.1]) ω := fun j ↦
        condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      filter_upwards [eventually_all.mpr hall] with ω hω
      rw [rowPredictableQuadVar_def]
      exact Finset.sum_nonneg fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    filter_upwards [hquad_ae, hnn_ae] with ω h1 h2
    rwa [h1]

end MatrixProbabilityLimits

/-! ### 3. Multivariate Conditional-Lindeberg Martingale Array CLT with Matrix Multipliers -/

section MultivariateMartingaleLindebergCLT

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- **Multivariate conditional-Lindeberg martingale difference array CLT with deterministic
uniformly bounded matrix multipliers** (Resnick–Samorodnitsky): let `Ξ` be a square-integrable
martingale difference array in `EuclideanSpace ℝ ι` on probability spaces `(P n)` satisfying
`IsMultivariateCondLindebergArray Ξ ℱ k P`, and let `A : ℕ → Matrix κ ι ℝ` be uniformly entrywise
bounded. If the transformed predictable covariance matrices `A n * V n * (A n)ᵀ` converge entrywise
in `(P n).real`-probability to a deterministic matrix `S : Matrix κ κ ℝ`, then `S` is automatically
positive semidefinite and the row sums `∑ j ∈ Finset.range (k n), (A n).toEuclideanLin (Ξ n j ω)`
converge in distribution to any `Z` with law `multivariateGaussian 0 S`. -/
theorem IsMartingaleDiffArray.tendstoInDistribution_sum_matrix_of_condLindeberg
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A : ℕ → Matrix κ ι ℝ} (hA_bdd : ∃ B : ℝ, ∀ n r c, |A n r c| ≤ B)
    {S : Matrix κ κ ℝ} {Z : Ω' → EuclideanSpace ℝ κ}
    (hΞ : IsMartingaleDiffArray Ξ ℱ k P)
    (hV_prob : ∀ (a b : κ) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |(A n * (Matrix.of fun p q : ι ↦ ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω) * (A n)ᵀ) a b - S a b|})
        atTop (𝓝 0))
    (hL : IsMultivariateCondLindebergArray Ξ ℱ k P)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), (A n).toEuclideanLin (Ξ n j ω))
      atTop Z P P' := by
  have hS : S.PosSemidef := hΞ.posSemidef_of_matrix_condCov_tendsto hV_prob
  have hAX_mda : IsMartingaleDiffArray (fun n j ω ↦ (A n).toEuclideanLin (Ξ n j ω)) ℱ k P :=
    isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
      let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
        LinearMap.toContinuousLinearMap (A n).toEuclideanLin
      change StronglyMeasurable[ℱ n (j + 1)] (L ∘ Ξ n j) ∧
        MemLp (L ∘ Ξ n j) 2 (P n) ∧ Integrable (L ∘ Ξ n j) (P n) ∧
        (P n)[L ∘ Ξ n j | ℱ n j] =ᵐ[P n] 0
      refine ⟨L.continuous.comp_stronglyMeasurable (hΞ.stronglyMeasurable n hj),
        L.comp_memLp' (hΞ.memLp n hj), L.integrable_comp (hΞ.integrable n hj),
        (L.comp_condExp_comm (hΞ.integrable n hj)).symm.trans
          ((hΞ.condExp_ae_eq_zero n hj).mono fun _ hω ↦ by simp [Function.comp_apply, hω])⟩
  have hmeas_sum (n : ℕ) :
      AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), (A n).toEuclideanLin (Ξ n j ω)) (P n) :=
    Finset.aemeasurable_fun_sum _ fun j hj ↦
      (hAX_mda.memLp n (Finset.mem_range.mp hj)).aemeasurable
  refine (MeasureTheory.tendstoInDistribution_iff_forall_inner hmeas_sum hZ.aemeasurable).mpr
    fun u ↦ ?_
  simp_rw [show ∀ (n : ℕ) (ω : Ω n),
    ⟪∑ j ∈ Finset.range (k n), (A n).toEuclideanLin (Ξ n j ω), u⟫ =
      ∑ j ∈ Finset.range (k n), ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫ from
    fun _ _ ↦ sum_inner _ _ _]
  let vu : ℝ≥0 := ⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩
  have hvu_coe : (vu : ℝ) = ∑ a : κ, ∑ b : κ, u a * u b * S a b := by
    change u.ofLp ⬝ᵥ S.mulVec u.ofLp = ∑ a : κ, ∑ b : κ, u a * u b * S a b
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let V : (n : ℕ) → Ω n → Matrix ι ι ℝ := fun n ω ↦ Matrix.of fun p q : ι ↦
    ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω
  have hVu_ae (n : ℕ) :
      (fun ω ↦ ∑ a : κ, ∑ b : κ, u a * u b * (A n * V n ω * (A n)ᵀ) a b) =ᵐ[P n]
        rowPredictableQuadVar (fun n' j ω' ↦ ⟪(A n').toEuclideanLin (Ξ n' j ω'), u⟫) ℱ k P n := by
    let v : EuclideanSpace ℝ ι := toLp 2 ((A n)ᵀ *ᵥ u.ofLp)
    have hinner_v (j : ℕ) (ω : Ω n) :
        ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫ = ⟪Ξ n j ω, v⟫ := by
      simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P n,
        ((P n)[fun ω' ↦ ⟪(A n).toEuclideanLin (Ξ n j.1 ω'), u⟫ ^ 2 | ℱ n j.1]) ω =
          ∑ p : ι, ∑ q : ι, v p * v q *
            ((P n)[fun ω' ↦ Ξ n j.1 ω' p * Ξ n j.1 ω' q | ℱ n j.1]) ω := fun j ↦ by
      simp_rw [hinner_v j.1]
      exact hΞ.condExp_inner_sq_ae_eq v n j.2
    filter_upwards [eventually_all.mpr hall] with ω hω
    have hquad_eq : ∑ a : κ, ∑ b : κ, u a * u b * (A n * V n ω * (A n)ᵀ) a b =
        ∑ p : ι, ∑ q : ι, v p * v q * V n ω p q := by
      have h1 : ∑ a : κ, ∑ b : κ, u a * u b * (A n * V n ω * (A n)ᵀ) a b =
          u.ofLp ⬝ᵥ (A n * V n ω * (A n)ᵀ) *ᵥ u.ofLp := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : u.ofLp ⬝ᵥ (A n * V n ω * (A n)ᵀ) *ᵥ u.ofLp =
          v.ofLp ⬝ᵥ V n ω *ᵥ v.ofLp :=
        dotProduct_mul_mul_transpose_mulVec (A n) (V n ω) u.ofLp
      rw [h1, h2]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hquad_eq, rowPredictableQuadVar_def]
    calc ∑ p : ι, ∑ q : ι, v p * v q *
            ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω
        = ∑ p : ι, ∑ j ∈ Finset.range (k n), ∑ q : ι, v p * v q *
            ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ j ∈ Finset.range (k n), ∑ p : ι, ∑ q : ι, v p * v q *
            ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ ⟪(A n).toEuclideanLin (Ξ n j ω'), u⟫ ^ 2 | ℱ n j]) ω :=
          Finset.sum_congr rfl fun j hj ↦ (hω ⟨j, Finset.mem_range.mp hj⟩).symm
  have hVu_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |rowPredictableQuadVar (fun n' j ω' ↦ ⟪(A n').toEuclideanLin (Ξ n' j ω'), u⟫)
          ℱ k P n ω - (vu : ℝ)|}) atTop (𝓝 0) := by
    refine tendsto_measureReal_abs_sub_ge_congr hVu_ae ?_; rw [hvu_coe]
    exact tendsto_measureReal_finsetSum_abs_sub_ge fun a _ ↦
      tendsto_measureReal_finsetSum_abs_sub_ge fun b _ ↦
        tendsto_measureReal_const_mul_abs_sub_ge (hV_prob a b)
  have hLu : IsCondLindebergArray (fun n j ω ↦ ⟪(A n).toEuclideanLin (Ξ n j ω), u⟫) ℱ k P :=
    isCondLindebergArray_matrix_inner hΞ hA_bdd (isMultivariateCondLindebergArray_iff.mp hL) u
  have hZu : HasLaw (fun ω' ↦ ⟪Z ω', u⟫) (gaussianReal 0 vu) P' := by
    have h := hasLaw_inner_right_multivariateGaussian hS hZ u
    rwa [inner_zero_left] at h
  exact (hAX_mda.inner_right u).tendstoInDistribution_sum_of_condLindeberg hVu_prob hLu hZu

/-- **Multivariate conditional-Lindeberg martingale difference array CLT (identity-multiplier
specialization)**: taking `A n = 1` in
`IsMartingaleDiffArray.tendstoInDistribution_sum_matrix_of_condLindeberg` shows that if a
square-integrable multivariate martingale difference array `Ξ` in `EuclideanSpace ℝ ι` satisfies
`IsMultivariateCondLindebergArray Ξ ℱ k P` and its predictable conditional covariance matrices
converge entrywise in `(P n).real`-probability to a deterministic matrix `S : Matrix ι ι ℝ`, then
`∑ j ∈ Finset.range (k n), Ξ n j` converges in distribution to any `Z` with law
`multivariateGaussian 0 S`. -/
theorem IsMartingaleDiffArray.tendstoInDistribution_sum_multivariate_of_condLindeberg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ξ : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Matrix ι ι ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hΞ : IsMartingaleDiffArray Ξ ℱ k P)
    (hV_prob : ∀ (a b : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |(∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ n j]) ω) - S a b|})
        atTop (𝓝 0))
    (hL : IsMultivariateCondLindebergArray Ξ ℱ k P)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), Ξ n j ω) atTop Z P P' := by
  have hA_bdd : ∃ B : ℝ, ∀ (_ : ℕ) (r c : ι), |(1 : Matrix ι ι ℝ) r c| ≤ B :=
    ⟨1, fun _ r c ↦ by by_cases h : r = c <;> simp [Matrix.one_apply, h]⟩
  have hV' : ∀ (a b : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |((1 : Matrix ι ι ℝ) * (Matrix.of fun p q : ι ↦ ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ n j]) ω) *
            (1 : Matrix ι ι ℝ)ᵀ) a b - S a b|}) atTop (𝓝 0) := by
    intro a b ε hε
    simpa [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using hV_prob a b ε hε
  have hclt := hΞ.tendstoInDistribution_sum_matrix_of_condLindeberg
    (A := fun _ ↦ (1 : Matrix ι ι ℝ)) hA_bdd hV' hL hZ
  have hlin : (fun (n : ℕ) (ω : Ω n) ↦
      ∑ j ∈ Finset.range (k n), (1 : Matrix ι ι ℝ).toEuclideanLin (Ξ n j ω)) =
      fun n ω ↦ ∑ j ∈ Finset.range (k n), Ξ n j ω := by
    ext n ω i; simp
  rwa [hlin] at hclt

end MultivariateMartingaleLindebergCLT

/-! ### 4. Uniqueness of Limiting Gaussian Parameters -/

section GaussianUniqueness

/-- **Uniqueness of limiting univariate Gaussian mean and variance**: if a sequence of real random
variables `X n` converges in distribution both to `Z₁` with law `gaussianReal m₁ v₁` and to `Z₂`
with law `gaussianReal m₂ v₂`, then `m₁ = m₂` and `v₁ = v₂`. -/
theorem gaussianReal_variance_eq_of_tendstoInDistribution
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : (n : ℕ) → Ω n → ℝ} {Z₁ : Ω₁ → ℝ} {Z₂ : Ω₂ → ℝ}
    {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (h1 : TendstoInDistribution X atTop Z₁ P P₁) (hZ₁ : HasLaw Z₁ (gaussianReal m₁ v₁) P₁)
    (h2 : TendstoInDistribution X atTop Z₂ P P₂) (hZ₂ : HasLaw Z₂ (gaussianReal m₂ v₂) P₂) :
    m₁ = m₂ ∧ v₁ = v₂ := by
  have hmap : P₁.map Z₁ = P₂.map Z₂ := tendstoInDistribution_unique X h1 h2
  rw [hZ₁.map_eq, hZ₂.map_eq] at hmap
  exact gaussianReal_ext_iff.mp hmap

/-- **Uniqueness of limiting multivariate Gaussian mean and covariance matrix**: if a sequence of
random vectors `X n : Ω n → EuclideanSpace ℝ ι` converges in distribution both to `Z₁` with law
`multivariateGaussian m₁ S₁` (`S₁.PosSemidef`) and to `Z₂` with law `multivariateGaussian m₂ S₂`
(`S₂.PosSemidef`), then `m₁ = m₂` and `S₁ = S₂`. -/
theorem multivariateGaussian_cov_eq_of_tendstoInDistribution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {Z₁ : Ω₁ → EuclideanSpace ℝ ι} {Z₂ : Ω₂ → EuclideanSpace ℝ ι}
    {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (h1 : TendstoInDistribution X atTop Z₁ P P₁)
    (hZ₁ : HasLaw Z₁ (multivariateGaussian m₁ S₁) P₁) (hS₁ : S₁.PosSemidef)
    (h2 : TendstoInDistribution X atTop Z₂ P P₂)
    (hZ₂ : HasLaw Z₂ (multivariateGaussian m₂ S₂) P₂) (hS₂ : S₂.PosSemidef) :
    m₁ = m₂ ∧ S₁ = S₂ := by
  have hmap : P₁.map Z₁ = P₂.map Z₂ := tendstoInDistribution_unique X h1 h2
  rw [hZ₁.map_eq, hZ₂.map_eq] at hmap
  refine ⟨?_, ?_⟩
  · have hm := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ ∫ x, x ∂μ) hmap
    simpa [integral_id_multivariateGaussian] using hm
  · ext a b
    have hc := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦
      cov[fun x : EuclideanSpace ℝ ι ↦ x a, fun x : EuclideanSpace ℝ ι ↦ x b; μ]) hmap
    simpa [covariance_eval_multivariateGaussian hS₁,
      covariance_eval_multivariateGaussian hS₂] using hc

end GaussianUniqueness

/-! ### 5. Concrete Examples on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Existence of multivariate martingale difference arrays on `EuclideanSpace ℝ (Fin 2)` both
satisfying and failing `ProbabilityTheory.IsMultivariateCondLindebergArray` under
`TauCeti.Probability.rademacherMeasure` and `rademacherStepFiltration`. -/
theorem exists_multivariate_condLindeberg_and_not_condLindeberg :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : ℕ → Measure ℝ) (ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace ℝ))
        (k : ℕ → ℕ) (Ξ Ζ : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ n, IsProbabilityMeasure (P n)) ∧
        IsMartingaleDiffArray Ξ ℱ k P ∧ IsMultivariateCondLindebergArray Ξ ℱ k P ∧
        IsMartingaleDiffArray Ζ ℱ k P ∧ ¬ IsMultivariateCondLindebergArray Ζ ℱ k P := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  obtain ⟨_, P, ℱ, k, ξ, ζ, hP, hξ_mda, hξ_L, _, hζ_mda, hζ_notL⟩ :=
    exists_condLindebergArray_and_not_condLindebergArray
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ toLp 2 ![x, 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let Ξ : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun n j x ↦ e (ξ n j x)
  let Ζ : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun n j x ↦ e (ζ n j x)
  have hmda_lift {η : ℕ → ℕ → ℝ → ℝ} (hη : IsMartingaleDiffArray η ℱ k P) :
      IsMartingaleDiffArray (fun n j x ↦ e (η n j x)) ℱ k P :=
    isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
      change StronglyMeasurable[ℱ n (j + 1)] (e ∘ η n j) ∧
        MemLp (e ∘ η n j) 2 (P n) ∧ Integrable (e ∘ η n j) (P n) ∧
        (P n)[e ∘ η n j | ℱ n j] =ᵐ[P n] 0
      refine ⟨e.continuous.comp_stronglyMeasurable (hη.stronglyMeasurable n hj),
        e.comp_memLp' (hη.memLp n hj), e.integrable_comp (hη.integrable n hj),
        (e.comp_condExp_comm (hη.integrable n hj)).symm.trans
          ((hη.condExp_ae_eq_zero n hj).mono fun _ hω ↦ by simp [Function.comp_apply, hω])⟩
  have hΞ_L : IsMultivariateCondLindebergArray Ξ ℱ k P := fun i ↦ by
    fin_cases i
    · simpa [Ξ, e] using hξ_L
    · simpa [Ξ, e] using isCondLindebergArray_zero ℱ k P
  have hΖ_notL : ¬ IsMultivariateCondLindebergArray Ζ ℱ k P := fun h ↦
    hζ_notL (by simpa [Ζ, e] using h 0)
  exact ⟨hnt, P, ℱ, k, Ξ, Ζ, hP, hmda_lift hξ_mda, hΞ_L, hmda_lift hζ_mda, hΖ_notL⟩

/-- Example on `EuclideanSpace ℝ (Fin 2)` for
`IsMartingaleDiffArray.tendstoInDistribution_sum_matrix_of_condLindeberg` using a non-identity
matrix multiplier `A n` and an infinite Rademacher product probability space: the
matrix-multiplied martingale difference row sums converge in distribution to
`multivariateGaussian 0 S` with an explicit non-diagonal covariance matrix `S`. -/
theorem exists_multivariate_martingale_matrix_clt_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance) (k : ℕ → ℕ)
        (Ξ : ℕ → ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2))
        (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ n, A n ≠ 1) ∧
        (∃ B : ℝ, ∀ n r c, |A n r c| ≤ B) ∧
        IsMartingaleDiffArray Ξ (fun _ ↦ ℱ) k (fun _ ↦ (P : Measure (ℕ → ℝ))) ∧
        IsMultivariateCondLindebergArray Ξ (fun _ ↦ ℱ) k (fun _ ↦ (P : Measure (ℕ → ℝ))) ∧
        S.PosSemidef ∧
        TendstoInDistribution
          (fun n ω ↦ ∑ j ∈ Finset.range (k n), (A n).toEuclideanLin (Ξ n j ω))
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ (P : Measure (ℕ → ℝ))) (multivariateGaussian 0 S) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hX_sm (j : ℕ) : StronglyMeasurable (X j) := (measurable_pi_apply j).stronglyMeasurable
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural X hX_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
      le' := fun j ↦ by cases j with | zero => exact bot_le | succ j => exact ℱnat.le j }
  let ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ (√((n : ℝ) + 1))⁻¹ * X j ω
  let k : ℕ → ℕ := fun n ↦ n + 1
  have hX_sq_ae (j : ℕ) : ∀ᵐ ω ∂P, X j ω ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp j).map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hX_int (j : ℕ) : Integrable (X j) P :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp
      ((hmp j).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂P = 0 := by
    have hm := integral_map (μ := P) (φ := X j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm; exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hξ_mda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ) k (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      have hsm1 : StronglyMeasurable[ℱ (j + 1)] (X j) :=
        ((comap_measurable (X j)).mono (le_iSup₂ (f := fun i (_ : i ≤ j) ↦
          MeasurableSpace.comap (X i) inferInstance) j le_rfl) le_rfl).stronglyMeasurable
      have hX_mem : MemLp (X j) 2 P :=
        (memLp_two_iff_integrable_sq (hX_sm j).aestronglyMeasurable).mpr
          ((integrable_const (1 : ℝ)).congr ((hX_sq_ae j).mono fun _ h ↦ h.symm))
      have hcondX : P[X j | ℱ j] =ᵐ[P] 0 := by
        cases j with
        | zero =>
          change P[X 0 | ⊥] =ᵐ[P] 0
          rw [condExp_bot, hX_mean 0]; rfl
        | succ j =>
          change P[X (j + 1) | ℱnat j] =ᵐ[P] 0
          refine (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self j)).trans ?_
          simp only [hX_mean (j + 1)]; rfl
      refine ⟨hsm1.const_mul _, hX_mem.const_mul _, (hX_int j).const_mul _, ?_⟩
      filter_upwards [condExp_smul (μ := P) (√((n : ℝ) + 1))⁻¹ (X j) (ℱ j), hcondX] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
      change P[(√((n : ℝ) + 1))⁻¹ • X j | ℱ j] ω = 0
      rw [h1, h2, mul_zero]
  have hξ_L : IsCondLindebergArray ξ (fun _ ↦ ℱ) k (fun _ ↦ P) := by
    refine IsUncondLindebergArray.isCondLindebergArray
      (isUncondLindebergArray_iff.mpr fun ε hε ↦ ?_)
    have hsqrt : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_const_nhds.congr' ((hsqrt.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    symm
    refine Finset.sum_eq_zero fun j _ ↦ setIntegral_measure_zero _ ?_
    rw [show {ω | ε < |ξ n j ω|} = {ω | ¬ |ξ n j ω| ≤ ε} by ext; simp [not_le]]
    refine ae_iff.mp ?_
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hmp j).map_eq] with ω hω
    simp only [ξ, abs_mul, abs_of_pos (by positivity : 0 < (√((n : ℝ) + 1))⁻¹)]
    rcases hω with h | h <;> simpa [X, h] using hn.le
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ toLp 2 ![x, 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let Ξ : ℕ → ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n j ω ↦ e (ξ n j ω)
  have hΞ_mda : IsMartingaleDiffArray Ξ (fun _ ↦ ℱ) k (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
      change StronglyMeasurable[ℱ (j + 1)] (e ∘ ξ n j) ∧
        MemLp (e ∘ ξ n j) 2 P ∧ Integrable (e ∘ ξ n j) P ∧
        P[e ∘ ξ n j | ℱ j] =ᵐ[P] 0
      refine ⟨e.continuous.comp_stronglyMeasurable (hξ_mda.stronglyMeasurable n hj),
        e.comp_memLp' (hξ_mda.memLp n hj), e.integrable_comp (hξ_mda.integrable n hj),
        (e.comp_condExp_comm (hξ_mda.integrable n hj)).symm.trans
          ((hξ_mda.condExp_ae_eq_zero n hj).mono fun _ hω ↦ by simp [Function.comp_apply, hω])⟩
  have hΞ_L : IsMultivariateCondLindebergArray Ξ (fun _ ↦ ℱ) k (fun _ ↦ P) := fun i ↦ by
    fin_cases i
    · simpa [Ξ, e] using hξ_L
    · simpa [Ξ, e] using isCondLindebergArray_zero (fun _ ↦ ℱ) k (fun _ ↦ P)
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then 2 else 1) else (if c = 0 then 1 else 0)
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A₀
  have hA_ne : ∀ n, A n ≠ 1 := fun _ h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [A, A₀] at h00
  have hA_bdd : ∃ B : ℝ, ∀ n r c, |A n r c| ≤ B :=
    ⟨2, fun _ r c ↦ by fin_cases r <;> fin_cases c <;> norm_num [A, A₀]⟩
  let E00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then 1 else 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := A₀ * E00 * A₀ᵀ
  have hV_ae (n : ℕ) : ∀ᵐ ω ∂P,
      (Matrix.of fun p q : Fin 2 ↦ ∑ j ∈ Finset.range (k n),
        (P[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ j]) ω) = E00 := by
    have h00 : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range (k n),
        (P[fun ω' ↦ Ξ n j ω' 0 * Ξ n j ω' 0 | ℱ j]) ω = 1 := by
      have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P,
          (P[fun ω' ↦ Ξ n j.1 ω' 0 * Ξ n j.1 ω' 0 | ℱ j.1]) ω = ((n : ℝ) + 1)⁻¹ := fun j ↦ by
        have hsq : (fun ω' ↦ Ξ n j.1 ω' 0 * Ξ n j.1 ω' 0) =ᵐ[P] fun _ ↦ ((n : ℝ) + 1)⁻¹ :=
          (hX_sq_ae j.1).mono fun ω hω ↦ by
            have h0 : Ξ n j.1 ω 0 = ξ n j.1 ω := rfl
            dsimp only
            rw [h0]; dsimp only [ξ]
            calc (√((n : ℝ) + 1))⁻¹ * X j.1 ω * ((√((n : ℝ) + 1))⁻¹ * X j.1 ω)
                = ((√((n : ℝ) + 1))⁻¹) ^ 2 * X j.1 ω ^ 2 := by ring
              _ = ((n : ℝ) + 1)⁻¹ := by
                  rw [inv_pow, Real.sq_sqrt (by positivity), hω, mul_one]
        filter_upwards [condExp_congr_ae (m := ℱ j.1) hsq] with ω hω
        rwa [condExp_const (ℱ.le j.1)] at hω
      filter_upwards [eventually_all.mpr hall] with ω hω
      calc ∑ j ∈ Finset.range (k n), (P[fun ω' ↦ Ξ n j ω' 0 * Ξ n j ω' 0 | ℱ j]) ω
          = ∑ _ ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ :=
            Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
        _ = 1 := by simp; field_simp
    filter_upwards [h00] with ω hω
    ext p q
    fin_cases p <;> fin_cases q
    · simpa [E00] using hω
    · simp [Ξ, e, E00]
    · simp [Ξ, e, E00]
    · simp [Ξ, e, E00]
  have hV_prob : ∀ (a b : Fin 2) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤
        |(A n * (Matrix.of fun p q : Fin 2 ↦ ∑ j ∈ Finset.range (k n),
            (P[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ j]) ω) * (A n)ᵀ) a b - S a b|})
        atTop (𝓝 0) := fun a b ε hε ↦
    tendsto_const_nhds.congr fun n ↦ by
      have hae : P.real {ω | ε ≤
            |(A n * (Matrix.of fun p q : Fin 2 ↦ ∑ j ∈ Finset.range (k n),
                (P[fun ω' ↦ Ξ n j ω' p * Ξ n j ω' q | ℱ j]) ω) * (A n)ᵀ) a b - S a b|} =
          P.real (∅ : Set (ℕ → ℝ)) := measureReal_congr <|
        (hV_ae n).mono fun ω hω ↦ by simp [A, S, hω, not_le_of_gt hε]
      rw [hae, measureReal_empty]
  have hS_psd : S.PosSemidef := hΞ_mda.posSemidef_of_matrix_condCov_tendsto hV_prob
  have hclt :=
    hΞ_mda.tendstoInDistribution_sum_matrix_of_condLindeberg hA_bdd hV_prob hΞ_L HasLaw.id
  exact ⟨hnt, ⟨P, inferInstance⟩, ℱ, k, Ξ, A, S, hA_ne, hA_bdd, hΞ_mda, hΞ_L, hS_psd, hclt⟩

end Witnesses

end ProbabilityTheory
