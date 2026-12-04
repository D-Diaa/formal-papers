module

public import PaperLib.Probability.RandomMatrix.MetricTriple.IntegralOperator
public import TauCeti.MeasureTheory.Function.Lp.Product

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Strong Law and Hilbert–Schmidt Kernel Approximation for Metric Triples

This module provides the probability and `L^2(μ ⊗ μ)` approximation estimates
supporting `PaperLib.Probability.RandomMatrix.MetricTriple.SpectralLimit`:

## Main declarations

* `PaperLib.MeasureTheory.MetricTriple.ae_tendsto_average_sampleMeasure`: one-dimensional strong
  law of large numbers under `τ.sampleMeasure = μ^ℕ`.
* `PaperLib.MeasureTheory.MetricTriple.ae_tendsto_average_sq_bounded_kernel`: two-dimensional
  bounded U-statistic strong law `(1 / n^2) ∑_{i, j < n} H(ω i, ω j)^2 → ∫ H^2 ∂(μ ⊗ μ)`
  almost surely.
* `PaperLib.MeasureTheory.MetricTriple.exists_finset_norm_sq_kernelLp_sub_sum_lt`: finite-rank
  spectral truncation of the distance kernel in `L^2(μ ⊗ μ)`.
* `PaperLib.MeasureTheory.MetricTriple.tendsto_integral_trunc_excess_sq`: `L^2(μ)` tail decay for
  distance truncation around a basepoint.
* `PaperLib.MeasureTheory.MetricTriple.tendsto_integral_clip_mul` and
  `PaperLib.MeasureTheory.MetricTriple.tendsto_integral_clip_sub_sq`: `L^2(μ)` convergence of
  clipped eigenfunctions as the clip bound tends to infinity.
* `PaperLib.MeasureTheory.MetricTriple.eventually_integral_dist_sub_clipRankKernel_sq_lt`:
  `L^2(μ ⊗ μ)` approximation of the distance kernel by clipped finite-rank eigenfunction
  expansions.

## References

* V. Koltchinskii and E. Giné, *Random Matrix Approximation of Spectra of Integral Operators*,
  Bernoulli **6** (2000), no. 1, 113–167, doi:10.2307/3318636.
* A. M. Vershik, *Random metric spaces and universality*, Russian Math. Surveys **59** (2004),
  no. 2, 259–295, doi:10.1070/rm2004v059n02abeh000718.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.MeasureTheory.MetricTriple

universe u

private lemma inner_L2_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u v : Lp ℝ 2 μ) :
    ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_L2_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_L2_eq]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  ring

private lemma measurable_prod_eval_pair {X : Type*} [MeasurableSpace X] (i j : ℕ) :
    Measurable (fun ω : ℕ → X ↦ (ω i, ω j)) :=
  (measurable_pi_apply i).prodMk (measurable_pi_apply j)

private lemma map_pair_sampleMeasure (τ : MetricTriple.{u}) {i j : ℕ} (hij : i ≠ j) :
    τ.sampleMeasure.map (fun ω : ℕ → τ ↦ (ω i, ω j)) = τ.measure.prod τ.measure := by
  rw [sampleMeasure_def, Measure.infinitePi_map_eval_prod hij]

private lemma indepFun_pair_sampleMeasure (τ : MetricTriple.{u})
    {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ ≠ j₁) (h2 : i₂ ≠ j₂)
    (hdisj : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂) :
    IndepFun (fun ω : ℕ → τ ↦ (ω i₁, ω j₁)) (fun ω : ℕ → τ ↦ (ω i₂, ω j₂))
      τ.sampleMeasure := by
  let S₁ : Finset ℕ := {i₁, j₁}
  let S₂ : Finset ℕ := {i₂, j₂}
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> tauto
  have hind_all : iIndepFun (fun k (ω : ℕ → τ) ↦ ω k) τ.sampleMeasure := by
    rw [sampleMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : τ) ↦ x) fun _ ↦ measurable_id
  have hind_fin : IndepFun (fun ω (k : S₁) ↦ ω k.1) (fun ω (k : S₂) ↦ ω k.1)
      τ.sampleMeasure :=
    hind_all.indepFun_finset S₁ S₂ hS_disj (fun i ↦ measurable_pi_apply i)
  let φ₁ : (S₁ → τ) → τ × τ := fun f ↦
    (f ⟨i₁, Finset.mem_insert_self _ _⟩,
     f ⟨j₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  let φ₂ : (S₂ → τ) → τ × τ := fun f ↦
    (f ⟨i₂, Finset.mem_insert_self _ _⟩,
     f ⟨j₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have hφ₁ : Measurable φ₁ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hφ₂ : Measurable φ₂ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact hind_fin.comp hφ₁ hφ₂

/-- One-dimensional strong law of large numbers for an integrable measurable function under
`τ.sampleMeasure`. -/
theorem ae_tendsto_average_sampleMeasure (τ : MetricTriple.{u}) (h : τ → ℝ)
    (hh_meas : Measurable h) (hh_int : Integrable h τ.measure) :
    ∀ᵐ ω ∂τ.sampleMeasure,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (ω i))
        atTop (𝓝 (∫ x : τ, h x ∂τ.measure)) := by
  have hind : iIndepFun (fun i (ω : ℕ → τ) ↦ h (ω i)) τ.sampleMeasure := by
    rw [sampleMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ ↦ h) fun _ ↦ hh_meas
  have hmap_eval : ∀ i : ℕ, τ.sampleMeasure.map (fun ω : ℕ → τ ↦ ω i) = τ.measure := fun i ↦ by
    rw [sampleMeasure_def, Measure.infinitePi_map_eval]
  have hmap : ∀ i, τ.sampleMeasure.map (fun ω : ℕ → τ ↦ h (ω i)) = τ.measure.map h := fun i ↦ by
    change τ.sampleMeasure.map (h ∘ fun ω : ℕ → τ ↦ ω i) = τ.measure.map h
    rw [← Measure.map_map hh_meas (measurable_pi_apply i), hmap_eval i]
  have hh0 : AEStronglyMeasurable h (τ.sampleMeasure.map fun ω : ℕ → τ ↦ ω 0) := by
    rw [hmap_eval 0]
    exact hh_int.aestronglyMeasurable
  have hint0 : Integrable (fun ω : ℕ → τ ↦ h (ω 0)) τ.sampleMeasure := by
    refine (integrable_map_measure hh0 (measurable_pi_apply 0).aemeasurable).mp ?_
    rw [hmap_eval 0]
    exact hh_int
  have hident : ∀ i, IdentDistrib (fun ω : ℕ → τ ↦ h (ω i)) (fun ω : ℕ → τ ↦ h (ω 0))
      τ.sampleMeasure τ.sampleMeasure := fun i ↦
    ⟨hh_meas.comp (measurable_pi_apply i) |>.aemeasurable,
     hh_meas.comp (measurable_pi_apply 0) |>.aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hslln := ProbabilityTheory.strong_law_ae (fun i (ω : ℕ → τ) ↦ h (ω i))
    hint0 (fun _ _ hij ↦ hind.indepFun hij) hident
  have hexp : ∫ ω : ℕ → τ, h (ω 0) ∂τ.sampleMeasure = ∫ x : τ, h x ∂τ.measure := by
    conv_rhs => rw [← hmap_eval 0]
    exact (integral_map (measurable_pi_apply 0).aemeasurable hh0).symm
  simpa [smul_eq_mul, hexp] using hslln

/-- Strong law of large numbers for the average square of a bounded measurable two-variable
kernel `H : τ × τ → ℝ` evaluated on `τ.sampleMeasure`. -/
theorem ae_tendsto_average_sq_bounded_kernel (τ : MetricTriple.{u})
    (H : τ × τ → ℝ) (hH_meas : Measurable H) (B : ℝ) (hB : 0 ≤ B)
    (hH_bound : ∀ p : τ × τ, |H p| ≤ B) :
    ∀ᵐ ω ∂τ.sampleMeasure,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        H (ω i, ω j) ^ 2) / (n : ℝ) ^ 2)
        atTop (𝓝 (∫ p : τ × τ, H p ^ 2 ∂(τ.measure.prod τ.measure))) := by
  classical
  let μH : ℝ := ∫ p : τ × τ, H p ^ 2 ∂(τ.measure.prod τ.measure)
  have hH2_bound : ∀ p : τ × τ, H p ^ 2 ≤ B ^ 2 := fun p ↦ by
    rw [← sq_abs (H p)]
    exact sq_le_sq' (by linarith [abs_nonneg (H p)]) (hH_bound p)
  have hH2_int : Integrable (fun p : τ × τ ↦ H p ^ 2) (τ.measure.prod τ.measure) := by
    refine Integrable.of_bound (hH_meas.pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hH2_bound p
  have hμH_nn : 0 ≤ μH := integral_nonneg fun _ ↦ sq_nonneg _
  have hμH_le : μH ≤ B ^ 2 := by
    calc μH = ∫ p : τ × τ, H p ^ 2 ∂(τ.measure.prod τ.measure) := rfl
      _ ≤ ∫ _ : τ × τ, B ^ 2 ∂(τ.measure.prod τ.measure) :=
          integral_mono hH2_int (integrable_const _) hH2_bound
      _ = B ^ 2 := by simp
  let Y : ℕ → ℕ → (ℕ → τ) → ℝ := fun i j ω ↦ H (ω i, ω j) ^ 2 - μH
  have hY_meas : ∀ i j, Measurable (Y i j) := fun i j ↦
    ((hH_meas.comp (measurable_prod_eval_pair i j)).pow_const 2).sub measurable_const
  have hY_bound : ∀ i j ω, |Y i j ω| ≤ 2 * B ^ 2 := fun i j ω ↦ by
    dsimp only [Y]
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (H (ω i, ω j)), hH2_bound (ω i, ω j)]
  have hY_int : ∀ i j, Integrable (Y i j) τ.sampleMeasure := fun i j ↦
    Integrable.of_bound (hY_meas i j).aestronglyMeasurable (2 * B ^ 2)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hY_bound i j ω)
  have hY_mean : ∀ {i j : ℕ}, i ≠ j → ∫ ω, Y i j ω ∂τ.sampleMeasure = 0 := by
    intro i j hij
    have hmap := map_pair_sampleMeasure τ hij
    have hint : Integrable (fun p : τ × τ ↦ H p ^ 2 - μH) (τ.measure.prod τ.measure) :=
      hH2_int.sub (integrable_const μH)
    have hint_map : AEStronglyMeasurable (fun p : τ × τ ↦ H p ^ 2 - μH)
        (τ.sampleMeasure.map fun ω : ℕ → τ ↦ (ω i, ω j)) := by
      rw [hmap]
      exact hint.aestronglyMeasurable
    have heq : ∫ ω, Y i j ω ∂τ.sampleMeasure =
        ∫ p : τ × τ, (H p ^ 2 - μH) ∂(τ.measure.prod τ.measure) := by
      conv_rhs => rw [← hmap]
      exact (integral_map (measurable_prod_eval_pair i j).aemeasurable hint_map).symm
    rw [heq, integral_sub hH2_int (integrable_const μH), integral_const]
    simp [μH]
  let P_off : ℕ → Finset (ℕ × ℕ) := fun N ↦
    (Finset.range N ×ˢ Finset.range N).filter fun q ↦ q.1 ≠ q.2
  let S_off : ℕ → (ℕ → τ) → ℝ := fun N ω ↦ ∑ q ∈ P_off N, Y q.1 q.2 ω
  have hS_meas : ∀ N, Measurable (S_off N) := fun N ↦
    Finset.measurable_sum _ fun q _ ↦ hY_meas q.1 q.2
  have hS_sq_int : ∀ N, Integrable (fun ω ↦ S_off N ω ^ 2) τ.sampleMeasure := fun N ↦ by
    refine Integrable.of_bound ((hS_meas N).pow_const 2).aestronglyMeasurable
      ((((P_off N).card : ℝ) * (2 * B ^ 2)) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |S_off N ω| ≤ ((P_off N).card : ℝ) * (2 * B ^ 2) := by
      calc |S_off N ω|
          ≤ ∑ q ∈ P_off N, |Y q.1 q.2 ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ P_off N, (2 * B ^ 2) := Finset.sum_le_sum fun q _ ↦ hY_bound q.1 q.2 ω
        _ = ((P_off N).card : ℝ) * (2 * B ^ 2) := by simp
    rw [← sq_abs (S_off N ω)]
    exact sq_le_sq' (by linarith [abs_nonneg (S_off N ω)]) habs
  have hS_sq_le : ∀ N : ℕ, ∫ ω, S_off N ω ^ 2 ∂τ.sampleMeasure ≤ 16 * B ^ 4 * (N : ℝ) ^ 3 := by
    intro N
    have hexpand : (fun ω ↦ S_off N ω ^ 2) =
        fun ω ↦ ∑ q₁ ∈ P_off N, ∑ q₂ ∈ P_off N, Y q₁.1 q₁.2 ω * Y q₂.1 q₂.2 ω := by
      ext ω
      simp only [S_off, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hterm_int : ∀ q₁ q₂ : ℕ × ℕ,
        Integrable (fun ω ↦ Y q₁.1 q₁.2 ω * Y q₂.1 q₂.2 ω) τ.sampleMeasure := fun q₁ q₂ ↦ by
      refine Integrable.of_bound
        ((hY_meas q₁.1 q₁.2).mul (hY_meas q₂.1 q₂.2)).aestronglyMeasurable
        ((2 * B ^ 2) * (2 * B ^ 2)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hY_bound q₁.1 q₁.2 ω) (hY_bound q₂.1 q₂.2 ω) (abs_nonneg _) (by positivity)
    rw [hexpand, integral_finsetSum _ fun q₁ _ ↦
      integrable_finsetSum _ fun q₂ _ ↦ hterm_int q₁ q₂]
    simp_rw [integral_finsetSum _ fun q₂ _ ↦ hterm_int _ q₂]
    let BadPairs : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (P_off N ×ˢ P_off N).filter fun r ↦
        ¬ (r.1.1 ≠ r.2.1 ∧ r.1.1 ≠ r.2.2 ∧ r.1.2 ≠ r.2.1 ∧ r.1.2 ≠ r.2.2)
    have hsum_eq :
        (∑ q₁ ∈ P_off N, ∑ q₂ ∈ P_off N,
          ∫ ω, Y q₁.1 q₁.2 ω * Y q₂.1 q₂.2 ω ∂τ.sampleMeasure) =
        ∑ r ∈ BadPairs, ∫ ω, Y r.1.1 r.1.2 ω * Y r.2.1 r.2.2 ω ∂τ.sampleMeasure := by
      rw [← Finset.sum_product']
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnBad ↦ ?_).symm
      rw [Finset.mem_product] at hr
      have h1 : r.1.1 ≠ r.1.2 := (Finset.mem_filter.mp hr.1).2
      have h2 : r.2.1 ≠ r.2.2 := (Finset.mem_filter.mp hr.2).2
      have hdisj : r.1.1 ≠ r.2.1 ∧ r.1.1 ≠ r.2.2 ∧ r.1.2 ≠ r.2.1 ∧ r.1.2 ≠ r.2.2 := by
        by_contra hnot
        exact hnBad (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hr, hnot⟩)
      have hind_pair := indepFun_pair_sampleMeasure τ h1 h2 hdisj
      have hsub_meas : Measurable (fun p : τ × τ ↦ H p ^ 2 - μH) :=
        (hH_meas.pow_const 2).sub measurable_const
      have hind_Y : IndepFun (Y r.1.1 r.1.2) (Y r.2.1 r.2.2) τ.sampleMeasure :=
        hind_pair.comp hsub_meas hsub_meas
      have hmul_eq : (∫ ω, Y r.1.1 r.1.2 ω * Y r.2.1 r.2.2 ω ∂τ.sampleMeasure) =
          ∫ ω, (Y r.1.1 r.1.2 * Y r.2.1 r.2.2) ω ∂τ.sampleMeasure := rfl
      rw [hmul_eq, hind_Y.integral_mul_eq_mul_integral (hY_int r.1.1 r.1.2).aestronglyMeasurable
        (hY_int r.2.1 r.2.2).aestronglyMeasurable, hY_mean h1, hY_mean h2, mul_zero]
    rw [hsum_eq]
    have hterm_le : ∀ r : (ℕ × ℕ) × (ℕ × ℕ),
        ∫ ω, Y r.1.1 r.1.2 ω * Y r.2.1 r.2.2 ω ∂τ.sampleMeasure ≤ 4 * B ^ 4 := by
      intro r
      calc ∫ ω, Y r.1.1 r.1.2 ω * Y r.2.1 r.2.2 ω ∂τ.sampleMeasure
          ≤ ∫ _ : ℕ → τ, (4 * B ^ 4) ∂τ.sampleMeasure := by
              refine integral_mono (hterm_int r.1 r.2) (integrable_const _) fun ω ↦ ?_
              calc Y r.1.1 r.1.2 ω * Y r.2.1 r.2.2 ω
                  ≤ |Y r.1.1 r.1.2 ω| * |Y r.2.1 r.2.2 ω| :=
                    le_abs_self _ |>.trans (by rw [abs_mul])
                _ ≤ (2 * B ^ 2) * (2 * B ^ 2) :=
                    mul_le_mul (hY_bound _ _ _) (hY_bound _ _ _) (abs_nonneg _) (by positivity)
                _ = 4 * B ^ 4 := by ring
        _ = 4 * B ^ 4 := by simp
    have hcard_le : BadPairs.card ≤ 4 * N ^ 3 := by
      let T3 := Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
      let f1 : ℕ × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x ↦ ((x.1, x.2.1), (x.1, x.2.2))
      let f2 : ℕ × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x ↦ ((x.1, x.2.1), (x.2.2, x.1))
      let f3 : ℕ × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x ↦ ((x.2.1, x.1), (x.1, x.2.2))
      let f4 : ℕ × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x ↦ ((x.2.1, x.1), (x.2.2, x.1))
      have hsub : BadPairs ⊆ (T3.image f1) ∪ (T3.image f2) ∪ (T3.image f3) ∪ (T3.image f4) := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_product] at hr
        have hq₁ : r.1.1 ∈ Finset.range N ∧ r.1.2 ∈ Finset.range N :=
          Finset.mem_product.mp (Finset.mem_filter.mp hr.1.1).1
        have hq₂ : r.2.1 ∈ Finset.range N ∧ r.2.2 ∈ Finset.range N :=
          Finset.mem_product.mp (Finset.mem_filter.mp hr.1.2).1
        have hnot := hr.2
        push Not at hnot
        rcases eq_or_ne r.1.1 r.2.1 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(r.1.1, r.1.2, r.2.2),
              Finset.mem_product.mpr ⟨hq₁.1, Finset.mem_product.mpr ⟨hq₁.2, hq₂.2⟩⟩,
              by ext <;> simp [f1, h]⟩)))
        · rcases eq_or_ne r.1.1 r.2.2 with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(r.1.1, r.1.2, r.2.1),
                Finset.mem_product.mpr ⟨hq₁.1, Finset.mem_product.mpr ⟨hq₁.2, hq₂.1⟩⟩,
                by ext <;> simp [f2, h2]⟩)))
          · rcases eq_or_ne r.1.2 r.2.1 with h3 | h3
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(r.1.2, r.1.1, r.2.2),
                  Finset.mem_product.mpr ⟨hq₁.2, Finset.mem_product.mpr ⟨hq₁.1, hq₂.2⟩⟩,
                  by ext <;> simp [f3, h3]⟩))
            · have h4 : r.1.2 = r.2.2 := hnot h h2 h3
              exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(r.1.2, r.1.1, r.2.1),
                  Finset.mem_product.mpr ⟨hq₁.2, Finset.mem_product.mpr ⟨hq₁.1, hq₂.1⟩⟩,
                  by ext <;> simp [f4, h4]⟩)
      have hT3_card : T3.card = N ^ 3 := by
        simp [T3, Finset.card_product, pow_three]
      calc BadPairs.card
          ≤ ((T3.image f1) ∪ (T3.image f2) ∪ (T3.image f3) ∪ (T3.image f4)).card :=
            Finset.card_le_card hsub
        _ ≤ (T3.image f1).card + (T3.image f2).card +
              (T3.image f3).card + (T3.image f4).card := by
            have u1 := Finset.card_union_le
              ((T3.image f1) ∪ (T3.image f2) ∪ (T3.image f3)) (T3.image f4)
            have u2 := Finset.card_union_le ((T3.image f1) ∪ (T3.image f2)) (T3.image f3)
            have u3 := Finset.card_union_le (T3.image f1) (T3.image f2)
            omega
        _ ≤ T3.card + T3.card + T3.card + T3.card := by
            gcongr <;> exact Finset.card_image_le
        _ = 4 * N ^ 3 := by rw [hT3_card]; ring
    calc (∑ r ∈ BadPairs, ∫ ω, Y r.1.1 r.1.2 ω * Y r.2.1 r.2.2 ω ∂τ.sampleMeasure)
        ≤ ∑ _ ∈ BadPairs, (4 * B ^ 4) := Finset.sum_le_sum fun r _ ↦ hterm_le r
      _ = (BadPairs.card : ℝ) * (4 * B ^ 4) := by simp
      _ ≤ (4 * (N : ℝ) ^ 3) * (4 * B ^ 4) := by
          gcongr
          exact_mod_cast hcard_le
      _ = 16 * B ^ 4 * (N : ℝ) ^ 3 := by ring
  have hsubseq_off : ∀ᵐ ω ∂τ.sampleMeasure,
      Tendsto (fun k : ℕ ↦ S_off ((k + 1) ^ 2) ω / ((k + 1 : ℝ) ^ 4)) atTop (𝓝 0) := by
    have hfor_m : ∀ m : ℕ, ∀ᵐ ω ∂τ.sampleMeasure,
        ∀ᶠ k : ℕ in atTop, |S_off ((k + 1) ^ 2) ω / ((k + 1 : ℝ) ^ 4)| < 1 / ((m : ℝ) + 1) := by
      intro m
      let E : ℕ → Set (ℕ → τ) := fun k ↦
        {ω | 1 / ((m : ℝ) + 1) ≤ |S_off ((k + 1) ^ 2) ω / ((k + 1 : ℝ) ^ 4)|}
      have hsum_meas : ∑' k : ℕ, τ.sampleMeasure (E k) ≠ ∞ := by
        have hle_k : ∀ k : ℕ, τ.sampleMeasure (E k) ≤
            ENNReal.ofReal (((m : ℝ) + 1) ^ 2 * (16 * B ^ 4)) *
              ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := by
          intro k
          let c : ℝ := 1 / ((m : ℝ) + 1)
          have hc_pos : 0 < c := by positivity
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hsub : E k ⊆ {ω | c ^ 2 * ((k : ℝ) + 1) ^ 8 ≤ S_off ((k + 1) ^ 2) ω ^ 2} := by
            intro ω hω
            simp only [E, Set.mem_ofPred_eq] at hω
            have h1 : c ≤ |S_off ((k + 1) ^ 2) ω| / ((k : ℝ) + 1) ^ 4 := by
              simpa [c, abs_div, abs_of_pos hk_pos] using hω
            have h2 : c * ((k : ℝ) + 1) ^ 4 ≤ |S_off ((k + 1) ^ 2) ω| :=
              (le_div_iff₀ (pow_pos hk_pos 4)).mp h1
            have h3 : (c * ((k : ℝ) + 1) ^ 4) ^ 2 ≤ S_off ((k + 1) ^ 2) ω ^ 2 := by
              rw [← sq_abs (S_off ((k + 1) ^ 2) ω)]
              exact pow_le_pow_left₀ (by positivity) h2 2
            have hpow : c ^ 2 * ((k : ℝ) + 1) ^ 8 = (c * ((k : ℝ) + 1) ^ 4) ^ 2 := by ring
            simp only [Set.mem_ofPred_eq, hpow]
            exact h3
          have hmarkov := @mul_meas_ge_le_lintegral₀ (ℕ → τ) _ τ.sampleMeasure
            (fun ω ↦ ENNReal.ofReal (S_off ((k + 1) ^ 2) ω ^ 2))
            ((hS_meas ((k + 1) ^ 2)).pow_const 2).aemeasurable.ennreal_ofReal
            (ENNReal.ofReal (c ^ 2 * ((k : ℝ) + 1) ^ 8))
          have hE_le : ENNReal.ofReal (c ^ 2 * ((k : ℝ) + 1) ^ 8) * τ.sampleMeasure (E k) ≤
              ENNReal.ofReal (16 * B ^ 4 * ((k + 1 : ℝ) ^ 2) ^ 3) := by
            calc ENNReal.ofReal (c ^ 2 * ((k : ℝ) + 1) ^ 8) * τ.sampleMeasure (E k)
                ≤ ENNReal.ofReal (c ^ 2 * ((k : ℝ) + 1) ^ 8) *
                    τ.sampleMeasure {ω | ENNReal.ofReal (c ^ 2 * ((k : ℝ) + 1) ^ 8) ≤
                      ENNReal.ofReal (S_off ((k + 1) ^ 2) ω ^ 2)} := by
                  gcongr
                  intro ω hω
                  exact ENNReal.ofReal_le_ofReal (hsub hω)
              _ ≤ ∫⁻ ω, ENNReal.ofReal (S_off ((k + 1) ^ 2) ω ^ 2) ∂τ.sampleMeasure := hmarkov
              _ = ENNReal.ofReal (∫ ω, S_off ((k + 1) ^ 2) ω ^ 2 ∂τ.sampleMeasure) :=
                  (ofReal_integral_eq_lintegral_ofReal (hS_sq_int ((k + 1) ^ 2))
                    (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
              _ ≤ ENNReal.ofReal (16 * B ^ 4 * ((k + 1 : ℝ) ^ 2) ^ 3) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hle := hS_sq_le ((k + 1) ^ 2)
                  push_cast at hle
                  exact hle
          have hpos_enn : 0 < ENNReal.ofReal (c ^ 2 * ((k : ℝ) + 1) ^ 8) :=
            ENNReal.ofReal_pos.mpr (by positivity)
          have hne_top_enn : ENNReal.ofReal (c ^ 2 * ((k : ℝ) + 1) ^ 8) ≠ ⊤ :=
            ENNReal.ofReal_ne_top
          rw [mul_comm] at hE_le
          have hdiv_le :=
            (ENNReal.le_div_iff_mul_le (Or.inl hpos_enn.ne') (Or.inl hne_top_enn)).mpr hE_le
          refine hdiv_le.trans_eq ?_
          rw [← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [c]
          field_simp
        have hsum_inv_sq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
          have h : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
            (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
          simpa using (summable_nat_add_iff 1).mpr h
        have hsum_enn : ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) ≠ ∞ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_inv_sq]
          exact ENNReal.ofReal_ne_top
        have htot : (∑' k : ℕ, τ.sampleMeasure (E k)) ≤
            ENNReal.ofReal (((m : ℝ) + 1) ^ 2 * (16 * B ^ 4)) *
              ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_le_tsum hle_k
        exact (htot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum_enn.lt_top)).ne
      have hbc := measure_limsup_atTop_eq_zero hsum_meas
      have hbc_ae : ∀ᵐ ω ∂τ.sampleMeasure, ω ∉ limsup E atTop :=
        ae_iff.mpr (by simpa [not_not] using hbc)
      filter_upwards [hbc_ae] with ω hω
      simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion,
        Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists, E, Set.mem_ofPred_eq,
        not_le] at hω
      obtain ⟨K, hK⟩ := hω
      exact Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ hK k hk⟩
    rw [← ae_all_iff] at hfor_m
    filter_upwards [hfor_m] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hω m)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hK k hk).trans hm
  filter_upwards [hsubseq_off] with ω hω_off
  let S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, H (ω i, ω j) ^ 2
  have hS_split : ∀ n : ℕ, S n = S_off n ω + ((P_off n).card : ℝ) * μH +
      ∑ i ∈ Finset.range n, H (ω i, ω i) ^ 2 := by
    intro n
    dsimp only [S, S_off]
    rw [← Finset.sum_product']
    have hpart : Finset.range n ×ˢ Finset.range n =
        P_off n ∪ (Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 = q.2) := by
      ext q
      simp only [P_off, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (P_off n)
        ((Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 = q.2)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hpart, Finset.sum_union hdisj]
    have hoff_eq : (∑ q ∈ P_off n, H (ω q.1, ω q.2) ^ 2) =
        (∑ q ∈ P_off n, Y q.1 q.2 ω) + ((P_off n).card : ℝ) * μH := by
      have hterm : ∀ q ∈ P_off n, H (ω q.1, ω q.2) ^ 2 = Y q.1 q.2 ω + μH := fun q _ ↦ by
        simp [Y]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hdiag_eq :
        (∑ q ∈ (Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 = q.2),
          H (ω q.1, ω q.2) ^ 2) = ∑ i ∈ Finset.range n, H (ω i, ω i) ^ 2 := by
      refine Finset.sum_bij (fun q _ ↦ q.1)
        (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
        (fun q₁ hq₁ q₂ hq₂ h ↦ by
          ext
          · exact h
          · exact (Finset.mem_filter.mp hq₁).2.symm.trans (h.trans (Finset.mem_filter.mp hq₂).2))
        (fun i hi ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
        (fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2])
    rw [hoff_eq, hdiag_eq]
  have hP_card : ∀ n : ℕ, (P_off n).card = n * n - n := by
    intro n
    have hpart : Finset.range n ×ˢ Finset.range n =
        P_off n ∪ (Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 = q.2) := by
      ext q; simp only [P_off, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (P_off n)
        ((Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 = q.2)) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hdiag_card :
        ((Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 = q.2)).card = n := by
      calc ((Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 = q.2)).card
          = (Finset.range n).card := Finset.card_bij (fun q _ ↦ q.1)
              (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
              (fun q₁ hq₁ q₂ hq₂ h ↦ by
                ext
                · exact h
                · exact (Finset.mem_filter.mp hq₁).2.symm.trans
                    (h.trans (Finset.mem_filter.mp hq₂).2))
              (fun i hi ↦
                ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
        _ = n := Finset.card_range n
    have htot := congrArg Finset.card hpart
    rw [Finset.card_product, Finset.card_range,
      Finset.card_union_of_disjoint hdisj, hdiag_card] at htot
    omega
  have hsubseq : Tendsto (fun k : ℕ ↦ S ((k + 1) ^ 2) / ((k + 1 : ℝ) ^ 4)) atTop (𝓝 μH) := by
    have hadd1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hadd1_sq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (n := 2) (by norm_num)).comp hadd1
    have hcard_lim :
        Tendsto (fun k : ℕ ↦ ((P_off ((k + 1) ^ 2)).card : ℝ) / ((k + 1 : ℝ) ^ 4))
          atTop (𝓝 1) := by
      have heq : (fun k : ℕ ↦ ((P_off ((k + 1) ^ 2)).card : ℝ) / ((k + 1 : ℝ) ^ 4)) =
          fun k : ℕ ↦ 1 - 1 / ((k + 1 : ℝ) ^ 2) := by
        ext k
        have hle : (k + 1) ^ 2 ≤ (k + 1) ^ 2 * (k + 1) ^ 2 := Nat.le_mul_self _
        rw [hP_card, Nat.cast_sub hle]
        push_cast
        have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hadd1_sq)
    have hdiag_lim : Tendsto (fun k : ℕ ↦
        (∑ i ∈ Finset.range ((k + 1) ^ 2), H (ω i, ω i) ^ 2) / ((k + 1 : ℝ) ^ 4))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := B ^ 2)).div_atTop hadd1_sq)
        (fun k ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
        (fun k ↦ ?_)
      have hsum_le : (∑ i ∈ Finset.range ((k + 1) ^ 2), H (ω i, ω i) ^ 2) ≤
          ((k + 1 : ℝ) ^ 2) * B ^ 2 := by
        calc (∑ i ∈ Finset.range ((k + 1) ^ 2), H (ω i, ω i) ^ 2)
            ≤ ∑ _ ∈ Finset.range ((k + 1) ^ 2), B ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hH2_bound (ω i, ω i)
          _ = ((k + 1 : ℝ) ^ 2) * B ^ 2 := by simp
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    have heq_s : (fun k : ℕ ↦ S ((k + 1) ^ 2) / ((k + 1 : ℝ) ^ 4)) =
        fun k : ℕ ↦ S_off ((k + 1) ^ 2) ω / ((k + 1 : ℝ) ^ 4) +
          (((P_off ((k + 1) ^ 2)).card : ℝ) / ((k + 1 : ℝ) ^ 4)) * μH +
          (∑ i ∈ Finset.range ((k + 1) ^ 2), H (ω i, ω i) ^ 2) / ((k + 1 : ℝ) ^ 4) := by
      ext k
      rw [hS_split]
      ring
    rw [heq_s]
    simpa using (hω_off.add (hcard_lim.mul_const μH)).add hdiag_lim
  have hS_mono : Monotone S := by
    intro a b hab
    dsimp only [S]
    calc ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, H (ω i, ω j) ^ 2
        ≤ ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, H (ω i, ω j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, H (ω i, ω j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 4) / ((k + 2 : ℝ) ^ 4)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2) := by
        ext k
        have hk : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    simpa [div_pow] using h1.pow 4
  have hlow : Tendsto (fun k : ℕ ↦
      (((k + 1 : ℝ) ^ 4) / ((k + 2 : ℝ) ^ 4)) * (S ((k + 1) ^ 2) / ((k + 1 : ℝ) ^ 4)))
      atTop (𝓝 μH) := by
    simpa using hratio.mul hsubseq
  have hhigh : Tendsto (fun k : ℕ ↦
      (((k + 2 : ℝ) ^ 4) / ((k + 1 : ℝ) ^ 4)) * (S ((k + 2) ^ 2) / ((k + 2 : ℝ) ^ 4)))
      atTop (𝓝 μH) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ) ^ 4) / ((k + 1 : ℝ) ^ 4)) atTop (𝓝 1) := by
      simpa using hratio.inv₀ one_ne_zero
    have hsub2 := hsubseq.comp (tendsto_add_atTop_nat 1)
    have hsub2' :
        Tendsto (fun k : ℕ ↦ S ((k + 2) ^ 2) / ((k + 2 : ℝ) ^ 4)) atTop (𝓝 μH) := by
      refine hsub2.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      have hn1 : k + 1 + 1 = k + 2 := rfl
      have hr1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hn1, hr1]
    simpa using hinv.mul hsub2'
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlow ε hε
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hhigh ε hε
  let K : ℕ := max K₁ K₂
  refine ⟨(K + 1) ^ 2, fun n hn ↦ ?_⟩
  let m : ℕ := Nat.sqrt n
  have hm_sq : m ^ 2 ≤ n := Nat.sqrt_le' n
  have hn_lt : n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hm_ge : K + 1 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hm_le : m ≤ K := Nat.lt_succ_iff.mp hlt
    have h1 : (m + 1) ^ 2 ≤ (K + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  rw [hk_eq] at hm_sq hn_lt hm_ge
  have hn_lt' : n < (k + 2) ^ 2 := hn_lt
  have hk_ge : K ≤ k := by omega
  have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk_ge
  have hk₂ : K₂ ≤ k := (le_max_right _ _).trans hk_ge
  have hlow_k := (abs_lt.mp (by simpa [Real.dist_eq] using hK₁ k hk₁)).1
  have hhigh_k := (abs_lt.mp (by simpa [Real.dist_eq] using hK₂ k hk₂)).2
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (sq_pos_of_pos (Nat.succ_pos k)) hm_sq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hn_ge_R : (k + 1 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm_sq
  have hn_le_R : (n : ℝ) ≤ (k + 2 : ℝ) ^ 2 := by exact_mod_cast hn_lt'.le
  have hlow_bound :
      (((k + 1 : ℝ) ^ 4) / ((k + 2 : ℝ) ^ 4)) * (S ((k + 1) ^ 2) / ((k + 1 : ℝ) ^ 4)) ≤
      S n / (n : ℝ) ^ 2 := by
    have hS1 : S ((k + 1) ^ 2) ≤ S n := hS_mono hm_sq
    have hn4 : (n : ℝ) ^ 2 ≤ (k + 2 : ℝ) ^ 4 := by
      calc (n : ℝ) ^ 2 ≤ ((k + 2 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le_R 2
        _ = (k + 2 : ℝ) ^ 4 := by ring
    have heq_l :
        (((k + 1 : ℝ) ^ 4) / ((k + 2 : ℝ) ^ 4)) * (S ((k + 1) ^ 2) / ((k + 1 : ℝ) ^ 4)) =
        S ((k + 1) ^ 2) / (k + 2 : ℝ) ^ 4 := by
      have hne : (k + 1 : ℝ) ^ 4 ≠ 0 := by positivity
      field_simp
    rw [heq_l]
    exact div_le_div₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hS1 (by positivity) hn4
  have hhigh_bound :
      S n / (n : ℝ) ^ 2 ≤
      (((k + 2 : ℝ) ^ 4) / ((k + 1 : ℝ) ^ 4)) * (S ((k + 2) ^ 2) / ((k + 2) ^ 4)) := by
    have hS2 : S n ≤ S ((k + 2) ^ 2) := hS_mono hn_lt'.le
    have hn4 : (k + 1 : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 := by
      calc (k + 1 : ℝ) ^ 4 = ((k + 1 : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn_ge_R 2
    have heq_r :
        (((k + 2 : ℝ) ^ 4) / ((k + 1 : ℝ) ^ 4)) * (S ((k + 2) ^ 2) / ((k + 2) ^ 4)) =
        S ((k + 2) ^ 2) / (k + 1 : ℝ) ^ 4 := by
      have hne : (k + 2 : ℝ) ^ 4 ≠ 0 := by positivity
      field_simp
    rw [heq_r]
    exact div_le_div₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hS2 (by positivity) hn4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma inner_kernelLp_eq_integral (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (u v : Lp ℝ 2 τ.measure) :
    ⟪kernelLp τ hL2,
      (MemLp.mul_prod (Lp.memLp u) (Lp.memLp v)).toLp
        (fun p : τ × τ ↦ u p.1 * v p.2)⟫_ℝ =
      ⟪τ.integralOperator hL2 u, v⟫_ℝ := by
  have huv_mem : MemLp (fun p : τ × τ ↦ u p.1 * v p.2) 2 (τ.measure.prod τ.measure) :=
    MemLp.mul_prod (Lp.memLp u) (Lp.memLp v)
  have hprod_int : Integrable (fun p : τ × τ ↦ dist p.1 p.2 * (u p.1 * v p.2))
      (τ.measure.prod τ.measure) :=
    memLp_one_iff_integrable.mp (hL2.fun_mul huv_mem)
  have h1 : ⟪kernelLp τ hL2, huv_mem.toLp (fun p : τ × τ ↦ u p.1 * v p.2)⟫_ℝ =
      ∫ p : τ × τ, dist p.1 p.2 * (u p.1 * v p.2) ∂(τ.measure.prod τ.measure) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hL2.coeFn_toLp, huv_mem.coeFn_toLp] with p hp1 hp2
    have hp1' : (kernelLp τ hL2 : τ × τ → ℝ) p = dist p.1 p.2 := hp1
    have hp2' :
        (huv_mem.toLp (fun q : τ × τ ↦ u q.1 * v q.2) : τ × τ → ℝ) p = u p.1 * v p.2 := hp2
    rw [hp1', hp2', RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 : (∫ p : τ × τ, dist p.1 p.2 * (u p.1 * v p.2) ∂(τ.measure.prod τ.measure)) =
      ⟪τ.integralOperator hL2 u, v⟫_ℝ := by
    rw [integral_prod_symm _ hprod_int, L2.inner_def]
    have hslice := hprod_int.prod_left_ae
    have hleft : (∫ y : τ, ∫ x : τ, dist x y * (u x * v y) ∂τ.measure ∂τ.measure) =
        ∫ y : τ, (∫ x : τ, dist x y * u x ∂τ.measure) * v y ∂τ.measure := by
      refine integral_congr_ae ?_
      filter_upwards [hslice] with y _
      simp_rw [← mul_assoc]
      exact integral_mul_const (v y) (fun x ↦ dist x y * u x)
    rw [hleft]
    refine integral_congr_ae ?_
    filter_upwards [τ.integralOperator_ae_eq hL2 u] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  exact h1.trans h2

private lemma inner_prodLp_eq (τ : MetricTriple.{u}) (u₁ v₁ u₂ v₂ : Lp ℝ 2 τ.measure) :
    ⟪(MemLp.mul_prod (Lp.memLp u₁) (Lp.memLp v₁)).toLp
        (fun p : τ × τ ↦ u₁ p.1 * v₁ p.2),
      (MemLp.mul_prod (Lp.memLp u₂) (Lp.memLp v₂)).toLp
        (fun p : τ × τ ↦ u₂ p.1 * v₂ p.2)⟫_ℝ =
      ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  have hm₁ := MemLp.mul_prod (Lp.memLp u₁) (Lp.memLp v₁)
  have hm₂ := MemLp.mul_prod (Lp.memLp u₂) (Lp.memLp v₂)
  have hint : Integrable (fun p : τ × τ ↦ (u₁ p.1 * u₂ p.1) * (v₁ p.2 * v₂ p.2))
      (τ.measure.prod τ.measure) := by
    have h1 : Integrable (fun x : τ ↦ u₁ x * u₂ x) τ.measure :=
      memLp_one_iff_integrable.mp ((Lp.memLp u₁).fun_mul (Lp.memLp u₂))
    have h2 : Integrable (fun y : τ ↦ v₁ y * v₂ y) τ.measure :=
      memLp_one_iff_integrable.mp ((Lp.memLp v₁).fun_mul (Lp.memLp v₂))
    exact h1.mul_prod h2
  rw [L2.inner_def]
  have hcongr : (fun p : τ × τ ↦
      ⟪(hm₁.toLp (fun q ↦ u₁ q.1 * v₁ q.2)) p,
        (hm₂.toLp (fun q ↦ u₂ q.1 * v₂ q.2)) p⟫_ℝ) =ᵐ[τ.measure.prod τ.measure]
      (fun p : τ × τ ↦ (u₁ p.1 * u₂ p.1) * (v₁ p.2 * v₂ p.2)) := by
    filter_upwards [hm₁.coeFn_toLp, hm₂.coeFn_toLp] with p hp1 hp2
    have hp1' : (hm₁.toLp (fun q ↦ u₁ q.1 * v₁ q.2) : τ × τ → ℝ) p = u₁ p.1 * v₁ p.2 := hp1
    have hp2' : (hm₂.toLp (fun q ↦ u₂ q.1 * v₂ q.2) : τ × τ → ℝ) p = u₂ p.1 * v₂ p.2 := hp2
    rw [hp1', hp2', RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hcongr,
    integral_prod_mul (f := fun x : τ ↦ u₁ x * u₂ x) (g := fun y : τ ↦ v₁ y * v₂ y)]
  congr 1
  · rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]
  · rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_sub_sum_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (F : Finset ι) (x : E) (w : ι → E)
    (hw : Orthonormal ℝ w) :
    ‖x - ∑ i ∈ F, ⟪x, w i⟫_ℝ • w i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ F, ⟪x, w i⟫_ℝ ^ 2 := by
  classical
  have hinner : ∀ i ∈ F, ⟪x - ∑ j ∈ F, ⟪x, w j⟫_ℝ • w j, w i⟫_ℝ = 0 := by
    intro i hi
    rw [inner_sub_left, sum_inner]
    have hsum : (∑ j ∈ F, ⟪⟪x, w j⟫_ℝ • w j, w i⟫_ℝ) = ⟪x, w i⟫_ℝ := by
      have hterm :
          ∀ j ∈ F, ⟪⟪x, w j⟫_ℝ • w j, w i⟫_ℝ = if j = i then ⟪x, w i⟫_ℝ else 0 := by
        intro j _
        rw [inner_smul_left, conj_trivial, orthonormal_iff_ite.mp hw j i]
        split_ifs with hij
        · subst hij; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hi]
    rw [hsum, sub_self]
  have horth : ⟪x - ∑ i ∈ F, ⟪x, w i⟫_ℝ • w i, ∑ i ∈ F, ⟪x, w i⟫_ℝ • w i⟫_ℝ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_smul_right, hinner i hi, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hadd : (x - ∑ i ∈ F, ⟪x, w i⟫_ℝ • w i) + ∑ i ∈ F, ⟪x, w i⟫_ℝ • w i = x :=
    sub_add_cancel _ _
  rw [hadd] at hpyth
  have hsum_norm : ‖∑ i ∈ F, ⟪x, w i⟫_ℝ • w i‖ ^ 2 = ∑ i ∈ F, ⟪x, w i⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hw.inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [conj_trivial, sq]
  linarith

/-- Finite-rank spectral truncation of the distance kernel in `L^2(μ ⊗ μ)` containing a given
finite subset of eigenmodes. -/
theorem exists_finset_norm_sq_kernelLp_sub_sum_lt (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    {s : Set (Lp ℝ 2 τ.measure)} (b : HilbertBasis s ℝ (Lp ℝ 2 τ.measure)) (ν : s → ℝ)
    (hb : ⇑b = ((↑) : s → Lp ℝ 2 τ.measure))
    (hev : ∀ m : s, τ.integralOperator hL2 (m : Lp ℝ 2 τ.measure) =
      ν m • (m : Lp ℝ 2 τ.measure))
    (F₂ : Finset s) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset s, F₂ ⊆ F ∧
      ‖kernelLp τ hL2 - ∑ m ∈ F, ν m •
        (MemLp.mul_prod (Lp.memLp (b m)) (Lp.memLp (b m))).toLp
          (fun p : τ × τ ↦ (b m) p.1 * (b m) p.2)‖ ^ 2 < ε := by
  classical
  have hE := τ.hilbertSchmidtEnergy_integralOperator hL2 b
  have hne : (τ.integralOperator hL2).hilbertSchmidtEnergy b ≠ ∞ := by
    rw [hE]
    exact ENNReal.ofReal_ne_top
  have hhas_op := ((τ.integralOperator hL2).hilbertSchmidtEnergy_ne_top_iff_summable b).mp hne
  have hhas : HasSum (fun m : s ↦ ν m ^ 2) (‖kernelLp τ hL2‖ ^ 2) := by
    have h1 : (∑' m : s, ‖(τ.integralOperator hL2) (b m)‖ ^ 2) = ‖kernelLp τ hL2‖ ^ 2 := by
      have h2 := congrArg ENNReal.toReal hE
      rw [ENNReal.toReal_ofReal (sq_nonneg _),
        ContinuousLinearMap.hilbertSchmidtEnergy_def] at h2
      rw [← h2]
      have htoReal : (∑' m : s, ‖(τ.integralOperator hL2) (b m)‖ₑ ^ 2).toReal =
          ∑' m : s, ‖(τ.integralOperator hL2) (b m)‖ ^ 2 := by
        have hterm : ∀ m : s, ‖(τ.integralOperator hL2) (b m)‖ₑ ^ 2 =
            ENNReal.ofReal (‖(τ.integralOperator hL2) (b m)‖ ^ 2) := fun m ↦ by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas_op,
          ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
      exact htoReal.symm
    rw [← h1]
    have hcongr : (fun m : s ↦ ν m ^ 2) = fun m : s ↦ ‖(τ.integralOperator hL2) (b m)‖ ^ 2 := by
      ext m
      have hbi : ‖b m‖ = 1 := b.orthonormal.1 m
      have hb' : b m = (m : Lp ℝ 2 τ.measure) := congrFun hb m
      rw [hb', hev m, ← hb', norm_smul, Real.norm_eq_abs, hbi, mul_one, sq_abs]
    rw [hcongr]
    exact hhas_op.hasSum
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hhas ε hε
  let F : Finset s := F₀ ∪ F₂
  refine ⟨F, Finset.subset_union_right, ?_⟩
  let w : s → Lp ℝ 2 (τ.measure.prod τ.measure) := fun m ↦
    (MemLp.mul_prod (Lp.memLp (b m)) (Lp.memLp (b m))).toLp
      (fun p : τ × τ ↦ (b m) p.1 * (b m) p.2)
  have hw_ortho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    rw [inner_prodLp_eq, orthonormal_iff_ite.mp b.orthonormal m₁ m₂]
    split_ifs <;> simp
  have hinner_eq : ∀ m : s, ⟪kernelLp τ hL2, w m⟫_ℝ = ν m := fun m ↦ by
    rw [inner_kernelLp_eq_integral τ hL2 (b m) (b m)]
    have hb' : b m = (m : Lp ℝ 2 τ.measure) := congrFun hb m
    rw [hb', hev m, ← hb', inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      b.orthonormal.1 m, one_pow, mul_one]
  have hpyth := norm_sq_sub_sum_orthonormal F (kernelLp τ hL2) w hw_ortho
  simp_rw [hinner_eq] at hpyth
  rw [hpyth]
  have hF₀_le : ∑ m ∈ F₀, ν m ^ 2 ≤ ∑ m ∈ F, ν m ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ sq_nonneg _
  have hle_tot : ∑ m ∈ F, ν m ^ 2 ≤ ‖kernelLp τ hL2‖ ^ 2 :=
    sum_le_hasSum F (fun _ _ ↦ sq_nonneg _) hhas
  have hF₀_lt : ‖kernelLp τ hL2‖ ^ 2 - ε < ∑ m ∈ F₀, ν m ^ 2 := by
    have := (abs_lt.mp (by simpa [Real.dist_eq] using hF₀ F₀ le_rfl)).1
    linarith
  linarith

/-- `L^2(μ)` tail decay for distance truncation around a basepoint `z₀`. -/
theorem tendsto_integral_trunc_excess_sq (τ : MetricTriple.{u}) (z₀ : τ)
    (hz₀ : Integrable (fun x : τ ↦ dist x z₀ ^ 2) τ.measure) :
    Tendsto (fun M : ℕ ↦
      ∫ x : τ, (if (M : ℝ) / 2 < dist x z₀ then 2 * dist x z₀ else 0) ^ 2 ∂τ.measure)
      atTop (𝓝 0) := by
  let g : ℕ → τ → ℝ := fun M x ↦
    (if (M : ℝ) / 2 < dist x z₀ then 2 * dist x z₀ else 0) ^ 2
  have hg_meas : ∀ M, AEStronglyMeasurable (g M) τ.measure := fun M ↦ by
    refine (Measurable.ite ?_
      ((continuous_const.mul (continuous_id.dist continuous_const)).measurable)
      measurable_const).pow_const 2 |>.aestronglyMeasurable
    exact (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hg_bound : ∀ M, ∀ᵐ x ∂τ.measure, ‖g M x‖ ≤ 4 * dist x z₀ ^ 2 := fun M ↦
    ae_of_all _ fun x ↦ by
      dsimp only [g]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      split_ifs
      · nlinarith [sq_nonneg (dist x z₀)]
      · simp
  have hg_lim : ∀ᵐ x ∂τ.measure, Tendsto (fun M ↦ g M x) atTop (𝓝 0) := by
    refine ae_of_all _ fun x ↦ ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * dist x z₀)
    have hev : ∀ᶠ M : ℕ in atTop, g M x = 0 := by
      filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
      have hle : dist x z₀ ≤ (M : ℝ) / 2 := by
        have hM' : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
        linarith
      simp [g, not_lt.mpr hle]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  simpa [g] using tendsto_integral_of_dominated_convergence (fun x : τ ↦ 4 * dist x z₀ ^ 2)
    hg_meas (hz₀.const_mul 4) hg_bound hg_lim

private lemma abs_clip_le (L : ℕ) (t : ℝ) : |max (-(L : ℝ)) (min (L : ℝ) t)| ≤ |t| := by
  rw [abs_le]
  constructor
  · by_cases ht : t ≤ (L : ℝ)
    · rw [min_eq_right ht]
      exact le_trans (by linarith [neg_abs_le t]) (le_max_right _ _)
    · have ht' : (L : ℝ) < t := not_le.mp ht
      rw [min_eq_left ht'.le, max_eq_right (by linarith : -(L : ℝ) ≤ (L : ℝ))]
      linarith [neg_abs_le t, le_abs_self t]
  · exact max_le (by linarith [abs_nonneg t]) (min_le_right _ _ |>.trans (le_abs_self t))

private lemma abs_clip_le_nat (L : ℕ) (t : ℝ) : |max (-(L : ℝ)) (min (L : ℝ) t)| ≤ (L : ℝ) := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- `L^1(μ)` convergence of products of clipped `L^2(μ)` functions as the clip bound tends to
infinity. -/
theorem tendsto_integral_clip_mul (τ : MetricTriple.{u}) (φ₁ φ₂ : τ → ℝ)
    (hφ₁ : MemLp φ₁ 2 τ.measure) (hφ₂ : MemLp φ₂ 2 τ.measure) :
    Tendsto (fun L : ℕ ↦
      ∫ x : τ, max (-(L : ℝ)) (min (L : ℝ) (φ₁ x)) *
        max (-(L : ℝ)) (min (L : ℝ) (φ₂ x)) ∂τ.measure)
      atTop (𝓝 (∫ x : τ, φ₁ x * φ₂ x ∂τ.measure)) := by
  let ψ : ℕ → τ → ℝ := fun L x ↦ max (-(L : ℝ)) (min (L : ℝ) (φ₁ x)) *
    max (-(L : ℝ)) (min (L : ℝ) (φ₂ x))
  have hclip_cont : ∀ L : ℕ, Continuous (fun t : ℝ ↦ max (-(L : ℝ)) (min (L : ℝ) t)) :=
    fun L ↦ continuous_const.max (continuous_const.min continuous_id)
  have hψ_meas : ∀ L, AEStronglyMeasurable (ψ L) τ.measure := fun L ↦
    ((hclip_cont L).comp_aestronglyMeasurable hφ₁.aestronglyMeasurable).mul
      ((hclip_cont L).comp_aestronglyMeasurable hφ₂.aestronglyMeasurable)
  have hdom : Integrable (fun x : τ ↦ |φ₁ x| * |φ₂ x|) τ.measure :=
    memLp_one_iff_integrable.mp (hφ₁.abs.fun_mul hφ₂.abs)
  have hψ_bound : ∀ L, ∀ᵐ x ∂τ.measure, ‖ψ L x‖ ≤ |φ₁ x| * |φ₂ x| := fun L ↦
    ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_clip_le L (φ₁ x)) (abs_clip_le L (φ₂ x)) (abs_nonneg _) (abs_nonneg _)
  have hψ_lim : ∀ᵐ x ∂τ.measure, Tendsto (fun L ↦ ψ L x) atTop (𝓝 (φ₁ x * φ₂ x)) := by
    refine ae_of_all _ fun x ↦ ?_
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (max |φ₁ x| |φ₂ x|)
    have hev : ∀ᶠ L : ℕ in atTop, ψ L x = φ₁ x * φ₂ x := by
      filter_upwards [Filter.eventually_ge_atTop L₀] with L hL
      have hL' : max |φ₁ x| |φ₂ x| ≤ (L : ℝ) := hL₀.le.trans (Nat.cast_le.mpr hL)
      have h1 : |φ₁ x| ≤ (L : ℝ) := (le_max_left _ _).trans hL'
      have h2 : |φ₂ x| ≤ (L : ℝ) := (le_max_right _ _).trans hL'
      have c1 : max (-(L : ℝ)) (min (L : ℝ) (φ₁ x)) = φ₁ x := by
        rw [min_eq_right (abs_le.mp h1).2, max_eq_right (abs_le.mp h1).1]
      have c2 : max (-(L : ℝ)) (min (L : ℝ) (φ₂ x)) = φ₂ x := by
        rw [min_eq_right (abs_le.mp h2).2, max_eq_right (abs_le.mp h2).1]
      simp [ψ, c1, c2]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_integral_of_dominated_convergence (fun x : τ ↦ |φ₁ x| * |φ₂ x|)
    hψ_meas hdom hψ_bound hψ_lim

/-- `L^2(μ)` convergence of clipped functions to the original `L^2(μ)` function as the clip bound
tends to infinity. -/
theorem tendsto_integral_clip_sub_sq (τ : MetricTriple.{u}) (φ : τ → ℝ)
    (hφ : MemLp φ 2 τ.measure) :
    Tendsto (fun L : ℕ ↦
      ∫ x : τ, (max (-(L : ℝ)) (min (L : ℝ) (φ x)) - φ x) ^ 2 ∂τ.measure)
      atTop (𝓝 0) := by
  have hprod : ∀ L : ℕ,
      (fun x : τ ↦ (max (-(L : ℝ)) (min (L : ℝ) (φ x)) - φ x) ^ 2) =
      fun x : τ ↦ max (-(L : ℝ)) (min (L : ℝ) (φ x)) * max (-(L : ℝ)) (min (L : ℝ) (φ x)) -
        2 * (max (-(L : ℝ)) (min (L : ℝ) (φ x)) * φ x) + φ x * φ x := by
    intro L; ext x; ring
  have hclip_cont : ∀ L : ℕ, Continuous (fun t : ℝ ↦ max (-(L : ℝ)) (min (L : ℝ) t)) :=
    fun L ↦ continuous_const.max (continuous_const.min continuous_id)
  have hclip_mem :
      ∀ L : ℕ, MemLp (fun x : τ ↦ max (-(L : ℝ)) (min (L : ℝ) (φ x))) 2 τ.measure := fun L ↦
    MemLp.of_bound ((hclip_cont L).comp_aestronglyMeasurable hφ.aestronglyMeasurable) (L : ℝ)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_clip_le_nat L (φ x))
  have hint1 : ∀ L : ℕ, Integrable
      (fun x : τ ↦ max (-(L : ℝ)) (min (L : ℝ) (φ x)) * max (-(L : ℝ)) (min (L : ℝ) (φ x)))
      τ.measure := fun L ↦ memLp_one_iff_integrable.mp ((hclip_mem L).fun_mul (hclip_mem L))
  have hint2 : ∀ L : ℕ, Integrable
      (fun x : τ ↦ 2 * (max (-(L : ℝ)) (min (L : ℝ) (φ x)) * φ x)) τ.measure := fun L ↦
    (memLp_one_iff_integrable.mp ((hclip_mem L).fun_mul hφ)).const_mul 2
  have hint3 : Integrable (fun x : τ ↦ φ x * φ x) τ.measure :=
    memLp_one_iff_integrable.mp (hφ.fun_mul hφ)
  have heq : (fun L : ℕ ↦
      ∫ x : τ, (max (-(L : ℝ)) (min (L : ℝ) (φ x)) - φ x) ^ 2 ∂τ.measure) =
      fun L : ℕ ↦
        (∫ x : τ, max (-(L : ℝ)) (min (L : ℝ) (φ x)) * max (-(L : ℝ)) (min (L : ℝ) (φ x))
          ∂τ.measure) -
        2 * (∫ x : τ, max (-(L : ℝ)) (min (L : ℝ) (φ x)) * φ x ∂τ.measure) +
        (∫ x : τ, φ x * φ x ∂τ.measure) := by
    ext L
    rw [hprod L,
      integral_add (f := fun x : τ ↦ max (-(L : ℝ)) (min (L : ℝ) (φ x)) *
        max (-(L : ℝ)) (min (L : ℝ) (φ x)) - 2 * (max (-(L : ℝ)) (min (L : ℝ) (φ x)) * φ x))
        (g := fun x : τ ↦ φ x * φ x) ((hint1 L).sub (hint2 L)) hint3,
      integral_sub (f := fun x : τ ↦ max (-(L : ℝ)) (min (L : ℝ) (φ x)) *
        max (-(L : ℝ)) (min (L : ℝ) (φ x)))
        (g := fun x : τ ↦ 2 * (max (-(L : ℝ)) (min (L : ℝ) (φ x)) * φ x))
        (hint1 L) (hint2 L),
      integral_const_mul]
  rw [heq]
  have hlim1 := tendsto_integral_clip_mul τ φ φ hφ hφ
  have hlim2 : Tendsto (fun L : ℕ ↦
      ∫ x : τ, max (-(L : ℝ)) (min (L : ℝ) (φ x)) * φ x ∂τ.measure)
      atTop (𝓝 (∫ x : τ, φ x * φ x ∂τ.measure)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : τ ↦ |φ x| * |φ x|)
      (fun L ↦ (hclip_mem L).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (memLp_one_iff_integrable.mp (hφ.abs.fun_mul hφ.abs))
      (fun L ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_clip_le L (φ x)) (abs_nonneg _))
      (ae_of_all _ fun x ↦ by
        obtain ⟨L₀, hL₀⟩ := exists_nat_gt |φ x|
        have hev :
            ∀ᶠ L : ℕ in atTop, max (-(L : ℝ)) (min (L : ℝ) (φ x)) * φ x = φ x * φ x := by
          filter_upwards [Filter.eventually_ge_atTop L₀] with L hL
          have h1 : |φ x| ≤ (L : ℝ) := hL₀.le.trans (Nat.cast_le.mpr hL)
          rw [min_eq_right (abs_le.mp h1).2, max_eq_right (abs_le.mp h1).1]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hzero : (∫ x : τ, φ x * φ x ∂τ.measure) - 2 * (∫ x : τ, φ x * φ x ∂τ.measure) +
      (∫ x : τ, φ x * φ x ∂τ.measure) = 0 := by ring
  simpa [hzero] using (hlim1.sub (hlim2.const_mul 2)).add
    (tendsto_const_nhds (x := ∫ x : τ, φ x * φ x ∂τ.measure))

/-- For sufficiently large clip threshold `L`, the clipped finite-rank eigenfunction expansion
approximates `dist` in `L^2(μ ⊗ μ)` within any threshold exceeding the unclipped truncation
error. -/
theorem eventually_integral_dist_sub_clipRankKernel_sq_lt (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    {s : Set (Lp ℝ 2 τ.measure)} (b : HilbertBasis s ℝ (Lp ℝ 2 τ.measure)) (ν : s → ℝ)
    (F : Finset s) (φ : s → τ → ℝ) (hφ_meas : ∀ m, Measurable (φ m))
    (hφ_ae : ∀ m, φ m =ᵐ[τ.measure] b m) (hφ_mem : ∀ m, MemLp (φ m) 2 τ.measure) {ε : ℝ}
    (hF_lt : ‖kernelLp τ hL2 - ∑ m ∈ F, ν m •
      (MemLp.mul_prod (Lp.memLp (b m)) (Lp.memLp (b m))).toLp
        (fun p : τ × τ ↦ (b m) p.1 * (b m) p.2)‖ ^ 2 < ε) :
    ∀ᶠ L : ℕ in atTop,
      ∫ p : τ × τ, (dist p.1 p.2 - ∑ m ∈ F, ν m *
        (max (-(L : ℝ)) (min (L : ℝ) (φ m p.1)) *
          max (-(L : ℝ)) (min (L : ℝ) (φ m p.2)))) ^ 2 ∂(τ.measure.prod τ.measure) < ε := by
  classical
  let clip : ℕ → ℝ → ℝ := fun L t ↦ max (-(L : ℝ)) (min (L : ℝ) t)
  have hclip_cont : ∀ L : ℕ, Continuous (clip L) :=
    fun L ↦ continuous_const.max (continuous_const.min continuous_id)
  let K_F : τ × τ → ℝ := fun p ↦ ∑ m ∈ F, ν m * (φ m p.1 * φ m p.2)
  let K_FL : ℕ → τ × τ → ℝ := fun L p ↦
    ∑ m ∈ F, ν m * (clip L (φ m p.1) * clip L (φ m p.2))
  let w : s → Lp ℝ 2 (τ.measure.prod τ.measure) := fun m ↦
    (MemLp.mul_prod (Lp.memLp (b m)) (Lp.memLp (b m))).toLp
      (fun p : τ × τ ↦ (b m) p.1 * (b m) p.2)
  have hprod_ae : ∀ m : s,
      (fun p : τ × τ ↦ φ m p.1 * φ m p.2) =ᵐ[τ.measure.prod τ.measure] (w m : τ × τ → ℝ) := by
    intro m
    have h1 : (fun p : τ × τ ↦ φ m p.1) =ᵐ[τ.measure.prod τ.measure]
        fun p : τ × τ ↦ (b m) p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (hφ_ae m)
    have h2 : (fun p : τ × τ ↦ φ m p.2) =ᵐ[τ.measure.prod τ.measure]
        fun p : τ × τ ↦ (b m) p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (hφ_ae m)
    have h3 : (fun p : τ × τ ↦ (b m) p.1 * (b m) p.2) =ᵐ[τ.measure.prod τ.measure]
        (w m : τ × τ → ℝ) :=
      (MemLp.mul_prod (Lp.memLp (b m)) (Lp.memLp (b m))).coeFn_toLp.symm
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    rw [hp1, hp2, hp3]
  have hKF_ae : K_F =ᵐ[τ.measure.prod τ.measure]
      ((∑ m ∈ F, ν m • w m : Lp ℝ 2 (τ.measure.prod τ.measure)) : τ × τ → ℝ) := by
    clear hF_lt
    induction F using Finset.induction_on with
    | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (τ.measure.prod τ.measure)] with p hp
        simp only [K_F, Finset.sum_empty]
        exact hp.symm
    | insert a F' ha ih =>
        have hadd := Lp.coeFn_add (ν a • w a) (∑ m ∈ F', ν m • w m)
        have hsmul := Lp.coeFn_smul (ν a) (w a)
        filter_upwards [hprod_ae a, ih, hadd, hsmul] with p hpa hpih hpadd hpsmul
        have hpih' : (∑ m ∈ F', ν m * (φ m p.1 * φ m p.2)) =
            ((∑ m ∈ F', ν m • w m : Lp ℝ 2 (τ.measure.prod τ.measure)) : τ × τ → ℝ) p := hpih
        simp only [K_F, Finset.sum_insert ha]
        rw [hpadd, Pi.add_apply, hpsmul, Pi.smul_apply, smul_eq_mul, ← hpa, ← hpih']
  have hKF_mem : MemLp K_F 2 (τ.measure.prod τ.measure) := by
    change MemLp (fun p : τ × τ ↦ ∑ m ∈ F, ν m * (φ m p.1 * φ m p.2)) 2
      (τ.measure.prod τ.measure)
    clear hF_lt hKF_ae
    induction F using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact MemLp.zero
    | insert a F' ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((MemLp.mul_prod (hφ_mem a) (hφ_mem a)).const_smul (ν a)).add ih
  have hKFL_meas : ∀ L : ℕ, Measurable (K_FL L) := fun L ↦ by
    refine Finset.measurable_sum F fun m _ ↦ ?_
    have hm : Measurable (fun x : τ ↦ clip L (φ m x)) :=
      (hclip_cont L).measurable.comp (hφ_meas m)
    exact measurable_const.mul ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
  have hKFL_mem : ∀ L : ℕ, MemLp (K_FL L) 2 (τ.measure.prod τ.measure) := fun L ↦ by
    refine MemLp.of_bound (hKFL_meas L).aestronglyMeasurable (∑ m ∈ F, |ν m| * (L : ℝ) ^ 2)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |K_FL L p|
        ≤ ∑ m ∈ F, |ν m * (clip L (φ m p.1) * clip L (φ m p.2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F, |ν m| * (L : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [abs_mul, abs_mul, sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (abs_clip_le_nat L _) (abs_clip_le_nat L _) (abs_nonneg _)
              (Nat.cast_nonneg L))
            (abs_nonneg _)
  let A₀ : ℝ := ∫ p : τ × τ, (dist p.1 p.2 - K_F p) ^ 2 ∂(τ.measure.prod τ.measure)
  have hA₀_eq : A₀ = ‖kernelLp τ hL2 - ∑ m ∈ F, ν m • w m‖ ^ 2 := by
    rw [norm_sq_L2_eq]
    refine integral_congr_ae ?_
    have hsub := Lp.coeFn_sub (kernelLp τ hL2) (∑ m ∈ F, ν m • w m)
    filter_upwards [hL2.coeFn_toLp, hKF_ae, hsub] with p hp1 hp2 hpsub
    have hp1' : (kernelLp τ hL2 : τ × τ → ℝ) p = dist p.1 p.2 := hp1
    simp only [Pi.sub_apply] at hpsub
    rw [hpsub, hp1', ← hp2]
  have hA₀_nn : 0 ≤ A₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hA₀_lt : A₀ < ε := hA₀_eq ▸ hF_lt
  have hdiff_lim :
      Tendsto (fun L : ℕ ↦ ∫ p : τ × τ, (K_F p - K_FL L p) ^ 2 ∂(τ.measure.prod τ.measure))
        atTop (𝓝 0) := by
    let U : ℕ → τ × τ → ℝ := fun L p ↦
      (F.card : ℝ) * ∑ m ∈ F, ν m ^ 2 *
        (2 * ((clip L (φ m p.1) - φ m p.1) ^ 2 * φ m p.2 ^ 2) +
         2 * (φ m p.1 ^ 2 * (clip L (φ m p.2) - φ m p.2) ^ 2))
    have hclip_sq_le : ∀ (L : ℕ) (t : ℝ), clip L t ^ 2 ≤ t ^ 2 := fun L t ↦ by
      rw [← sq_abs (clip L t), ← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le L t) 2
    have hpt_le : ∀ (L : ℕ) (p : τ × τ), (K_F p - K_FL L p) ^ 2 ≤ U L p := by
      intro L p
      have hsub : K_F p - K_FL L p =
          ∑ m ∈ F, ν m * (φ m p.1 * φ m p.2 - clip L (φ m p.1) * clip L (φ m p.2)) := by
        simp [K_F, K_FL, Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      calc (∑ m ∈ F, ν m * (φ m p.1 * φ m p.2 - clip L (φ m p.1) * clip L (φ m p.2))) ^ 2
          ≤ (F.card : ℝ) * ∑ m ∈ F,
              (ν m * (φ m p.1 * φ m p.2 - clip L (φ m p.1) * clip L (φ m p.2))) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ U L p := by
            dsimp only [U]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_)
              (Nat.cast_nonneg F.card)
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hid :
                φ m p.1 * φ m p.2 - clip L (φ m p.1) * clip L (φ m p.2) =
                (φ m p.1 - clip L (φ m p.1)) * φ m p.2 +
                  clip L (φ m p.1) * (φ m p.2 - clip L (φ m p.2)) := by
              ring
            have h2sq :
                ((φ m p.1 - clip L (φ m p.1)) * φ m p.2 +
                  clip L (φ m p.1) * (φ m p.2 - clip L (φ m p.2))) ^ 2 ≤
                2 * ((clip L (φ m p.1) - φ m p.1) ^ 2 * φ m p.2 ^ 2) +
                  2 * (clip L (φ m p.1) ^ 2 * (clip L (φ m p.2) - φ m p.2) ^ 2) := by
              nlinarith [sq_nonneg
                ((φ m p.1 - clip L (φ m p.1)) * φ m p.2 -
                  clip L (φ m p.1) * (φ m p.2 - clip L (φ m p.2)))]
            rw [hid]
            refine h2sq.trans ?_
            have hc := hclip_sq_le L (φ m p.1)
            nlinarith [sq_nonneg (clip L (φ m p.2) - φ m p.2)]
    have hclip_m : ∀ (L : ℕ) (m : s), MemLp (fun x : τ ↦ clip L (φ m x)) 2 τ.measure := fun L m ↦
      MemLp.of_bound ((hclip_cont L).comp_aestronglyMeasurable (hφ_mem m).aestronglyMeasurable)
        (L : ℝ) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          exact abs_clip_le_nat L (φ m x))
    have hterm_int1 : ∀ (L : ℕ) (m : s),
        Integrable (fun p : τ × τ ↦ (clip L (φ m p.1) - φ m p.1) ^ 2 * φ m p.2 ^ 2)
          (τ.measure.prod τ.measure) := fun L m ↦
      ((memLp_two_iff_integrable_sq ((hclip_m L m).sub (hφ_mem m)).aestronglyMeasurable).mp
        ((hclip_m L m).sub (hφ_mem m))).mul_prod
        ((memLp_two_iff_integrable_sq (hφ_mem m).aestronglyMeasurable).mp (hφ_mem m))
    have hterm_int2 : ∀ (L : ℕ) (m : s),
        Integrable (fun p : τ × τ ↦ φ m p.1 ^ 2 * (clip L (φ m p.2) - φ m p.2) ^ 2)
          (τ.measure.prod τ.measure) := fun L m ↦
      ((memLp_two_iff_integrable_sq (hφ_mem m).aestronglyMeasurable).mp (hφ_mem m)).mul_prod
        ((memLp_two_iff_integrable_sq ((hclip_m L m).sub (hφ_mem m)).aestronglyMeasurable).mp
          ((hclip_m L m).sub (hφ_mem m)))
    have hint_m : ∀ (L : ℕ) (m : s), Integrable
        (fun p : τ × τ ↦ ν m ^ 2 *
          (2 * ((clip L (φ m p.1) - φ m p.1) ^ 2 * φ m p.2 ^ 2) +
           2 * (φ m p.1 ^ 2 * (clip L (φ m p.2) - φ m p.2) ^ 2)))
        (τ.measure.prod τ.measure) := fun L m ↦
      (((hterm_int1 L m).const_mul 2).add ((hterm_int2 L m).const_mul 2)).const_mul (ν m ^ 2)
    have hU_lim :
        Tendsto (fun L : ℕ ↦ ∫ p : τ × τ, U L p ∂(τ.measure.prod τ.measure)) atTop (𝓝 0) := by
      have hU_eq : (fun L : ℕ ↦ ∫ p : τ × τ, U L p ∂(τ.measure.prod τ.measure)) =
          fun L : ℕ ↦ (F.card : ℝ) * ∑ m ∈ F, ν m ^ 2 *
            (2 * ((∫ x : τ, (clip L (φ m x) - φ m x) ^ 2 ∂τ.measure) *
              (∫ y : τ, φ m y ^ 2 ∂τ.measure)) +
             2 * ((∫ x : τ, φ m x ^ 2 ∂τ.measure) *
              (∫ y : τ, (clip L (φ m y) - φ m y) ^ 2 ∂τ.measure))) := by
        ext L
        dsimp only [U]
        rw [integral_const_mul]
        congr 1
        rw [integral_finsetSum F fun m _ ↦ hint_m L m]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_const_mul,
          integral_add ((hterm_int1 L m).const_mul 2) ((hterm_int2 L m).const_mul 2),
          integral_const_mul, integral_const_mul,
          integral_prod_mul (f := fun x : τ ↦ (clip L (φ m x) - φ m x) ^ 2)
            (g := fun y : τ ↦ φ m y ^ 2),
          integral_prod_mul (f := fun x : τ ↦ φ m x ^ 2)
            (g := fun y : τ ↦ (clip L (φ m y) - φ m y) ^ 2)]
      rw [hU_eq]
      have hzero : (0 : ℝ) = (F.card : ℝ) * ∑ _ ∈ F, (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_const_nhds.mul (tendsto_finsetSum F fun m _ ↦ ?_)
      have hlim_m := tendsto_integral_clip_sub_sq τ (φ m) (hφ_mem m)
      have h1 : Tendsto (fun L : ℕ ↦
          (∫ x : τ, (clip L (φ m x) - φ m x) ^ 2 ∂τ.measure) *
            (∫ y : τ, φ m y ^ 2 ∂τ.measure)) atTop (𝓝 0) := by
        simpa using hlim_m.mul tendsto_const_nhds
      have h2 : Tendsto (fun L : ℕ ↦
          (∫ x : τ, φ m x ^ 2 ∂τ.measure) *
            (∫ y : τ, (clip L (φ m y) - φ m y) ^ 2 ∂τ.measure)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hlim_m
      simpa using (tendsto_const_nhds.mul ((h1.const_mul 2).add (h2.const_mul 2)))
    have hU_int : ∀ L : ℕ, Integrable (U L) (τ.measure.prod τ.measure) := fun L ↦
      (integrable_finsetSum F fun m _ ↦ hint_m L m).const_mul (F.card : ℝ)
    have hdiff_int : ∀ L : ℕ,
        Integrable (fun p : τ × τ ↦ (K_F p - K_FL L p) ^ 2) (τ.measure.prod τ.measure) := fun L ↦
      (memLp_two_iff_integrable_sq (hKF_mem.sub (hKFL_mem L)).aestronglyMeasurable).mp
        (hKF_mem.sub (hKFL_mem L))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU_lim
      (fun L ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun L ↦ integral_mono (hdiff_int L) (hU_int L) (hpt_le L))
  let α : ℝ := (ε - A₀) / (2 * (A₀ + 1))
  have hα : 0 < α := div_pos (sub_pos.mpr hA₀_lt) (by linarith)
  have h1α_A₀ : (1 + α) * A₀ < ε := by
    have hαA₀ : α * A₀ ≤ (ε - A₀) / 2 := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
      nlinarith [sub_pos.mpr hA₀_lt]
    linarith
  let δ_rem : ℝ := (ε - (1 + α) * A₀) / (2 * (1 + α⁻¹))
  have hδ_rem : 0 < δ_rem := div_pos (sub_pos.mpr h1α_A₀) (by positivity)
  have hyoung : ∀ x y : ℝ, (x + y) ^ 2 ≤ (1 + α) * x ^ 2 + (1 + α⁻¹) * y ^ 2 := by
    intro x y
    have hsq : 0 ≤ (α * x - y) ^ 2 := sq_nonneg _
    have hmul : α * (x + y) ^ 2 ≤ α * ((1 + α) * x ^ 2 + (1 + α⁻¹) * y ^ 2) := by
      have hinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα.ne'
      nlinarith
    exact le_of_mul_le_mul_left hmul hα
  have hint_A₀ :
      Integrable (fun p : τ × τ ↦ (dist p.1 p.2 - K_F p) ^ 2) (τ.measure.prod τ.measure) :=
    (memLp_two_iff_integrable_sq (hL2.sub hKF_mem).aestronglyMeasurable).mp (hL2.sub hKF_mem)
  filter_upwards [hdiff_lim.eventually (gt_mem_nhds hδ_rem)] with L hL
  have hint_L :
      Integrable (fun p : τ × τ ↦ (dist p.1 p.2 - K_FL L p) ^ 2) (τ.measure.prod τ.measure) :=
    (memLp_two_iff_integrable_sq (hL2.sub (hKFL_mem L)).aestronglyMeasurable).mp
      (hL2.sub (hKFL_mem L))
  have hint_diff :
      Integrable (fun p : τ × τ ↦ (K_F p - K_FL L p) ^ 2) (τ.measure.prod τ.measure) :=
    (memLp_two_iff_integrable_sq (hKF_mem.sub (hKFL_mem L)).aestronglyMeasurable).mp
      (hKF_mem.sub (hKFL_mem L))
  have hle_int :
      ∫ p : τ × τ, (dist p.1 p.2 - K_FL L p) ^ 2 ∂(τ.measure.prod τ.measure) ≤
      (1 + α) * A₀ + (1 + α⁻¹) *
        ∫ p : τ × τ, (K_F p - K_FL L p) ^ 2 ∂(τ.measure.prod τ.measure) := by
    rw [← integral_const_mul (1 + α), ← integral_const_mul (1 + α⁻¹),
      ← integral_add (hint_A₀.const_mul _) (hint_diff.const_mul _)]
    refine integral_mono hint_L ((hint_A₀.const_mul _).add (hint_diff.const_mul _)) fun p ↦ ?_
    have hid : dist p.1 p.2 - K_FL L p = (dist p.1 p.2 - K_F p) + (K_F p - K_FL L p) := by ring
    rw [hid]
    exact hyoung (dist p.1 p.2 - K_F p) (K_F p - K_FL L p)
  have hprod_lt :
      (1 + α⁻¹) * ∫ p : τ × τ, (K_F p - K_FL L p) ^ 2 ∂(τ.measure.prod τ.measure) <
      (ε - (1 + α) * A₀) / 2 := by
    have hpos : 0 < 1 + α⁻¹ := by positivity
    calc (1 + α⁻¹) * ∫ p : τ × τ, (K_F p - K_FL L p) ^ 2 ∂(τ.measure.prod τ.measure)
        < (1 + α⁻¹) * δ_rem := mul_lt_mul_of_pos_left hL hpos
      _ = (ε - (1 + α) * A₀) / 2 := by
          dsimp only [δ_rem]
          field_simp
  linarith

end PaperLib.MeasureTheory.MetricTriple
