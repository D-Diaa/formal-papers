module

public import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import PaperLib.Probability.Independence.KolmogorovMaximal.ThreeSeries
import Mathlib.Probability.Independence.ZeroOne

/-!
# Kolmogorov's Zero-One Law for Independent Series, Symmetric Oscillation, and 1D Three-Series

This module establishes:

1. **Zero-one law for real independent series**: the convergence event of $\sum_{j < n} S_j$ lies
   in the tail $\sigma$-algebra of $(S_j)_{j \in \mathbb{N}}$, hence has probability $0$ or $1$.
2. **Symmetric divergence oscillation**: if $(S_j)_{j \in \mathbb{N}}$ are mutually independent,
   symmetric real random variables whose partial sums diverge almost surely, then almost surely
   $\limsup_{n \to \infty} \sum_{j < n} S_j = +\infty$ and
   $\liminf_{n \to \infty} \sum_{j < n} S_j = -\infty$.
3. **One-dimensional real three-series and nonnegative series criteria**: direct $\mathbb{R}$-valued
   three-series characterization at radius $r > 0$, plus the summability equivalence
   $(\text{a.s. } \sum_j W_j < \infty) \iff \sum_j \int \min(1, W_j)\,\mathrm{d}\mu < \infty$.
4. **Rademacher oscillation and convergence witnesses**: on $(\mathbb{R}^{\mathbb{N}},
   \rho^{\otimes \mathbb{N}})$ with $\rho = \mathrm{rademacherMeasure}$, the simple random walk
   $\sum_{j < n} \omega_j$ oscillates between $-\infty$ and $+\infty$ a.s., whereas
   $\sum_{j < n} (j + 1)^{-1}\,\omega_j$ converges a.s.

## Main declarations

* `ProbabilityTheory.measure_exists_tendsto_sum_range_eq_zero_or_one`
* `ProbabilityTheory.ae_frequently_lt_sum_range_of_symmetric_divergent`
* `ProbabilityTheory.ae_frequently_sum_range_lt_neg_of_symmetric_divergent`
* `ProbabilityTheory.ae_limsup_sum_range_eq_top_of_symmetric_divergent`
* `ProbabilityTheory.ae_liminf_sum_range_eq_bot_of_symmetric_divergent`
* `ProbabilityTheory.ae_exists_tendsto_sum_range_iff_threeSeries_real`
* `ProbabilityTheory.ae_summable_iff_summable_integral_min_one_of_nonneg`
* `ProbabilityTheory.ae_frequently_lt_sum_range_rademacher`
* `ProbabilityTheory.ae_frequently_sum_range_lt_neg_rademacher`
* `ProbabilityTheory.ae_exists_tendsto_sum_range_harmonic_rademacher`
-/

public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory

section RealEmbedHelpers

private noncomputable def realToEuclid1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma norm_realToEuclid1 (x : ℝ) : ‖realToEuclid1 x‖ = |x| := by
  change ‖x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = |x|
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private lemma proj0_realToEuclid1 (x : ℝ) :
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (realToEuclid1 x) = x := by
  simp [realToEuclid1]

private lemma truncClosedBall_realToEuclid1 (r x : ℝ) :
    truncClosedBall r (realToEuclid1 x) = realToEuclid1 (truncClosedBall r x) := by
  simp only [truncClosedBall_apply, norm_realToEuclid1, Real.norm_eq_abs]; split_ifs <;> simp

end RealEmbedHelpers

section TailMeasurabilityAndZeroOne

variable {Ω : Type*}

private lemma measurable_sum_Ico_tail {S : ℕ → Ω → ℝ} (m k n : ℕ) (hmk : m ≤ k) :
    Measurable[⨆ i ≥ m, MeasurableSpace.comap (S i) inferInstance]
      (fun ω ↦ ∑ j ∈ Finset.Ico k n, S j ω) :=
  Finset.measurable_sum (Finset.Ico k n) fun j hj ↦ Measurable.mono (comap_measurable (S j))
    (le_iSup₂_of_le j (hmk.trans (Finset.mem_Ico.mp hj).1) le_rfl) le_rfl

private lemma measurableSet_tail_of_forall_ge {S : ℕ → Ω → ℝ} {A : Set Ω}
    (hA : ∀ m : ℕ, MeasurableSet[⨆ i ≥ m, MeasurableSpace.comap (S i) inferInstance] A) :
    MeasurableSet[limsup (fun n ↦ MeasurableSpace.comap (S n) inferInstance) atTop] A := by
  rw [limsup_eq_iInf_iSup_of_nat]; exact MeasurableSpace.measurableSet_iInf.mpr hA

private lemma measurableSet_exists_tendsto_sum_range_tail {S : ℕ → Ω → ℝ} :
    MeasurableSet[limsup (fun n ↦ MeasurableSpace.comap (S n) inferInstance) atTop]
      {ω : Ω | ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)} := by
  refine measurableSet_tail_of_forall_ge fun m ↦ ?_
  have hEq : {ω : Ω | ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)} =
      ⋂ q : ℕ, ⋃ N ≥ m, ⋂ a ≥ N, ⋂ b ≥ a,
        {ω : Ω | |∑ j ∈ Finset.Ico a b, S j ω| < ((q : ℝ) + 1)⁻¹} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine ⟨fun ⟨L, hL⟩ q ↦ ?_, fun h ↦ cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_)⟩
    · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq ((q : ℝ) + 1)⁻¹ (by positivity)
      refine ⟨max N m, le_max_right N m, fun a ha b hb ↦ ?_⟩
      have hba : (∑ j ∈ Finset.range b, S j ω) - ∑ j ∈ Finset.range a, S j ω =
          ∑ j ∈ Finset.Ico a b, S j ω := by
        rw [← Finset.sum_range_add_sum_Ico (fun j ↦ S j ω) hb, add_sub_cancel_left]
      have hdist := hN b ((le_max_left N m).trans (ha.trans hb)) a ((le_max_left N m).trans ha)
      rwa [Real.dist_eq, hba] at hdist
    · obtain ⟨q, hq⟩ := exists_nat_gt ε⁻¹; obtain ⟨N, _, hN⟩ := h q
      refine ⟨N, fun n hn ↦ ?_⟩
      have hdiff : (∑ j ∈ Finset.range n, S j ω) - ∑ j ∈ Finset.range N, S j ω =
          ∑ j ∈ Finset.Ico N n, S j ω := by
        rw [← Finset.sum_range_add_sum_Ico (fun j ↦ S j ω) hn, add_sub_cancel_left]
      rw [Real.dist_eq, hdiff]
      exact (hN N le_rfl n hn).trans (by rw [inv_lt_comm₀ (by positivity) hε]; linarith)
  rw [hEq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun hNm ↦ MeasurableSet.iInter fun a ↦
    MeasurableSet.iInter fun haN ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (continuous_abs.measurable.comp
        (measurable_sum_Ico_tail (S := S) m a b (hNm.trans haN))) measurable_const

private lemma measurableSet_forall_frequently_lt_sum_range_tail {S : ℕ → Ω → ℝ} :
    MeasurableSet[limsup (fun n ↦ MeasurableSpace.comap (S n) inferInstance) atTop]
      {ω : Ω | ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, S j ω} := by
  refine measurableSet_tail_of_forall_ge fun m ↦ ?_
  have hEq : {ω : Ω | ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, S j ω} =
      ⋂ K : ℕ, ⋂ N : ℕ, ⋃ n ≥ max m N, {ω : Ω | (K : ℝ) < ∑ j ∈ Finset.Ico m n, S j ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iInter, mem_iUnion, Filter.frequently_atTop]
    refine ⟨fun h K N ↦ ?_, fun h M N ↦ ?_⟩
    · obtain ⟨n, hn, hlt⟩ := h ((K : ℝ) + ∑ j ∈ Finset.range m, S j ω) (max m N)
      have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ S j ω) ((le_max_left m N).trans hn)
      exact ⟨n, hn, by linarith⟩
    · obtain ⟨K, hK⟩ := exists_nat_gt (M - ∑ j ∈ Finset.range m, S j ω)
      obtain ⟨n, hn, hlt⟩ := h K N
      have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ S j ω) ((le_max_left m N).trans hn)
      exact ⟨n, (le_max_right m N).trans hn, by linarith⟩
  rw [hEq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_lt measurable_const (measurable_sum_Ico_tail (S := S) m m n le_rfl)

/-- **Kolmogorov's Zero-One Law for Independent Real Series**: for mutually independent,
almost-everywhere measurable real random variables $(S_j)_{j \in \mathbb{N}}$ on a probability
space $(\Omega, \mu)$, the convergence event
$\{\omega \mid \exists L \in \mathbb{R},\; \sum_{j < n} S_j(\omega) \to L\}$ has measure $0$ or
$1$. -/
theorem measure_exists_tendsto_sum_range_eq_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : ℕ → Ω → ℝ} (hS : ∀ j, AEMeasurable (S j) μ)
    (hind : iIndepFun S μ) :
    μ {ω : Ω | ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)} = 0 ∨
      μ {ω : Ω | ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)} = 1 := by
  let S' : ℕ → Ω → ℝ := fun j ↦ (hS j).mk (S j)
  have hcongr : μ {ω : Ω | ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)} =
      μ {ω : Ω | ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S' j ω) atTop (𝓝 L)} :=
    measure_congr ((ae_all_iff.mpr fun j ↦ (hS j).ae_eq_mk.symm).mono fun _ hω ↦
      ⟨fun ⟨L, hL⟩ ↦ ⟨L, hL.congr fun _ ↦ Finset.sum_congr rfl fun j _ ↦ (hω j).symm⟩,
        fun ⟨L, hL⟩ ↦ ⟨L, hL.congr fun _ ↦ Finset.sum_congr rfl fun j _ ↦ hω j⟩⟩)
  rw [hcongr]
  exact measure_zero_or_one_of_measurableSet_limsup_atTop
    (s := fun n ↦ MeasurableSpace.comap (S' n) inferInstance)
    (fun n ↦ (hS n).measurable_mk.comap_le) (hind.congr fun j ↦ (hS j).ae_eq_mk)
    (measurableSet_exists_tendsto_sum_range_tail (S := S'))

end TailMeasurabilityAndZeroOne

section SymmetricOscillation

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_pos_measure_of_ae_mem_iUnion {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ℕ → Set Ω} (hD : ∀ᵐ ω ∂μ, ∃ k : ℕ, ω ∈ D k) : ∃ k : ℕ, 0 < μ (D k) := by
  by_contra h_all; push Not at h_all
  have h_u : μ (⋃ k : ℕ, D k) = 0 := measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (h_all k)
  have h_c : μ (⋃ k : ℕ, D k)ᶜ = 0 := ae_iff.mp (hD.mono fun _ hω ↦ mem_iUnion.mpr hω)
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = μ ((⋃ k : ℕ, D k) ∪ (⋃ k : ℕ, D k)ᶜ) := by rw [union_compl_self, measure_univ]
      _ ≤ μ (⋃ k : ℕ, D k) + μ (⋃ k : ℕ, D k)ᶜ := measure_union_le _ _
      _ = 0 := by rw [h_u, h_c, add_zero]
  exact one_ne_zero (nonpos_iff_eq_zero.mp h1)

private lemma measurableSet_upper_osc_pi :
    MeasurableSet {x : ℕ → ℝ | ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, x j} :=
  (limsup_le_iSup.trans (iSup_le fun n ↦ (measurable_pi_apply n).comap_le)) _
    (measurableSet_forall_frequently_lt_sum_range_tail (S := fun (j : ℕ) (x : ℕ → ℝ) ↦ x j))

private lemma measure_upper_eq_measure_lower_of_symmetric {μ : Measure Ω}
    {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (hind : iIndepFun S μ)
    (hsym : ∀ j, μ.map (S j) = μ.map (fun ω ↦ -S j ω)) :
    μ {ω : Ω | ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, S j ω} =
      μ {ω : Ω | ∀ M : ℝ, ∃ᶠ n in atTop, ∑ j ∈ Finset.range n, S j ω < -M} := by
  have hS_neg : ∀ j, Measurable (fun ω ↦ -S j ω) := fun j ↦ (hS j).neg
  have hmap_eq : μ.map (fun ω j ↦ S j ω) = μ.map (fun ω j ↦ -S j ω) := by
    rw [hind.map_fun_eq_infinitePi_map hS,
      (hind.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)).map_fun_eq_infinitePi_map hS_neg]
    exact congrArg Measure.infinitePi (funext hsym)
  let A : Set (ℕ → ℝ) := {x | ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, x j}
  have h1 : (μ.map (fun ω j ↦ S j ω)) A =
      μ {ω : Ω | ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, S j ω} := by
    rw [Measure.map_apply (measurable_pi_iff.mpr hS) measurableSet_upper_osc_pi]; rfl
  have h2 : (μ.map (fun ω j ↦ -S j ω)) A =
      μ {ω : Ω | ∀ M : ℝ, ∃ᶠ n in atTop, ∑ j ∈ Finset.range n, S j ω < -M} := by
    rw [Measure.map_apply (measurable_pi_iff.mpr hS_neg) measurableSet_upper_osc_pi]
    congr 1; ext ω; simp only [mem_preimage, Set.mem_ofPred_eq, Finset.sum_neg_distrib, lt_neg]
  rw [← h1, ← h2, hmap_eq]

private lemma integral_trunc_eq_zero_of_symmetric {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (hsym : μ.map X = μ.map (fun ω ↦ -X ω)) (R : ℝ) :
    ∫ ω, truncClosedBall R (X ω) ∂μ = 0 := by
  have hT_meas : Measurable (truncClosedBall (E := ℝ) R) := measurable_truncClosedBall R
  have hT_neg : ∀ x : ℝ, truncClosedBall R (-x) = -truncClosedBall R x := fun x ↦ by
    simp only [truncClosedBall_apply, norm_neg]; split_ifs <;> simp
  have h1 := (integral_map (μ := μ) hX.aemeasurable hT_meas.aestronglyMeasurable).symm
  have h2 := (integral_map (μ := μ) hX.neg.aemeasurable hT_meas.aestronglyMeasurable).symm
  have h3 : ∫ ω, truncClosedBall R (-X ω) ∂μ = -∫ ω, truncClosedBall R (X ω) ∂μ := by
    simp_rw [hT_neg, integral_neg]
  linarith [h1.trans ((congrArg (fun ν ↦ ∫ x, truncClosedBall R x ∂ν) hsym).trans
    (h2.symm.trans h3))]

private lemma measurableSet_limsup_nat {E : ℕ → Set Ω} (hE : ∀ j, MeasurableSet (E j)) :
    MeasurableSet (limsup E atTop) := by
  rw [limsup_eq_iInf_iSup_of_nat]; simp only [iInf_eq_iInter, iSup_eq_iUnion]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hE j

private lemma exists_nat_bdd_of_not_osc {a : ℕ → ℝ}
    (hup : ¬ ∀ M : ℝ, ∃ᶠ n in atTop, M < a n) (hlo : ¬ ∀ M : ℝ, ∃ᶠ n in atTop, a n < -M) :
    ∃ M : ℕ, ∀ n : ℕ, |a n| ≤ (M : ℝ) := by
  simp only [not_forall, Filter.not_frequently, not_lt] at hup hlo
  obtain ⟨M₁, hM₁⟩ := hup; obtain ⟨M₂, hM₂⟩ := hlo
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hM₁
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hM₂
  let N := max N₁ N₂; let B₀ := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun n ↦ |a n|)
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max B₀ (|M₁| + |M₂|)) 0)
  refine ⟨M, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact (Finset.le_sup' (f := fun k ↦ |a k|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  · have h1 := hN₁ n ((le_max_left N₁ N₂).trans (le_of_not_ge hn))
    have h2 := hN₂ n ((le_max_right N₁ N₂).trans (le_of_not_ge hn))
    have habs : |a n| ≤ |M₁| + |M₂| := abs_le.mpr
      ⟨by linarith [le_abs_self M₂, abs_nonneg M₁], by linarith [le_abs_self M₁, abs_nonneg M₂]⟩
    exact habs.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hM))

private lemma ae_exists_tendsto_of_ae_bdd_symmetric {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (hind : iIndepFun S μ)
    (hsym : ∀ j, μ.map (S j) = μ.map (fun ω ↦ -S j ω))
    (hae_bdd : ∀ᵐ ω ∂μ, ∃ M : ℕ, ∀ n : ℕ, |∑ j ∈ Finset.range n, S j ω| ≤ (M : ℝ)) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L) := by
  let D : ℕ → Set Ω := fun M ↦ {ω | ∀ n : ℕ, |∑ j ∈ Finset.range n, S j ω| ≤ (M : ℝ)}
  obtain ⟨M, hDM_pos⟩ := exists_pos_measure_of_ae_mem_iUnion (D := D) hae_bdd
  let R : ℝ := 2 * (M : ℝ); let E : ℕ → Set Ω := fun j ↦ {ω | R < |S j ω|}
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hS j))
  have hE_indep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ) := fun i j hij ↦
    (indepFun_iff_indepSet_preimage (hS i) (hS j)).mp (hind.indepFun hij) _ _
      (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hE_summable : Summable (fun j ↦ μ.real (E j)) := by
    by_contra hnot
    have hlim1 := measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep hnot
    have hsub : D M ⊆ (limsup E atTop)ᶜ := fun ω hωD hωE ↦ by
      obtain ⟨j, _, hj⟩ := (Filter.frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hωE)) 0
      have hdiff : S j ω = (∑ i ∈ Finset.range (j + 1), S i ω) - ∑ i ∈ Finset.range j, S i ω := by
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hle : |S j ω| ≤ R := by
        rw [hdiff]; linarith [abs_sub (∑ i ∈ Finset.range (j + 1), S i ω)
          (∑ i ∈ Finset.range j, S i ω), hωD (j + 1), hωD j]
      exact not_lt_of_ge hle hj
    exact hDM_pos.ne' (measure_mono_null hsub (by
      rw [prob_compl_eq_one_sub (measurableSet_limsup_nat hE_meas), hlim1, tsub_self]))
  let T : ℕ → Ω → ℝ := fun j ω ↦ truncClosedBall R (S j ω)
  let Tvec : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun j ω ↦ realToEuclid1 (T j ω)
  have hTvec_meas : ∀ j, Measurable (Tvec j) := fun j ↦
    realToEuclid1.measurable.comp ((measurable_truncClosedBall R).comp (hS j))
  have hTvec_ind : iIndepFun Tvec μ := hind.comp (fun _ x ↦ realToEuclid1 (truncClosedBall R x))
    (fun _ ↦ realToEuclid1.measurable.comp (measurable_truncClosedBall R))
  have hTvec_bdd : ∀ j, ∀ᵐ ω ∂μ, ‖Tvec j ω‖ ≤ R := fun j ↦ Eventually.of_forall fun ω ↦ by
    rw [show ‖Tvec j ω‖ = ‖T j ω‖ by rw [norm_realToEuclid1, Real.norm_eq_abs]]
    exact norm_truncClosedBall_le (by positivity) (S j ω)
  have hTvec_mean : ∀ j, ∫ ω, Tvec j ω ∂μ = 0 := fun j ↦ by
    rw [show (fun ω ↦ Tvec j ω) = fun ω ↦ realToEuclid1 (T j ω) from rfl,
      realToEuclid1.integral_comp_comm (integrable_truncClosedBall_comp (hS j).aemeasurable R),
      integral_trunc_eq_zero_of_symmetric (hS j) (hsym j) R, map_zero]
  have h_bc1 : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, T j ω = S j ω := by
    filter_upwards [compl_mem_ae_iff.mpr
      (by simpa using measure_limsup_eq_zero_of_summable_measureReal hE_summable)] with ω hω
    have hnotfreq : ¬ ∃ᶠ j in atTop, ω ∈ E j := fun hf ↦ hω (mem_limsup_iff_frequently_mem.mpr hf)
    exact (Filter.not_frequently.mp hnotfreq).mono fun j hj ↦ truncClosedBall_of_le (not_lt.mp hj)
  have hT_bdd_ae : ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ n : ℕ, ‖∑ j ∈ Finset.range n, Tvec j ω‖ ≤ (K : ℝ) := by
    filter_upwards [hae_bdd, h_bc1] with ω ⟨M₁, hM₁⟩ h_ev
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp h_ev
    let C₀ := (Finset.range (J + 1)).sup' ⟨0, by simp⟩ (fun n ↦ |∑ j ∈ Finset.range n, T j ω|)
    let c := |(∑ j ∈ Finset.range J, T j ω) - ∑ j ∈ Finset.range J, S j ω|
    obtain ⟨K, hK⟩ := exists_nat_ge (max C₀ ((M₁ : ℝ) + c))
    refine ⟨K, fun n ↦ ?_⟩
    rw [show ‖∑ j ∈ Finset.range n, Tvec j ω‖ = |∑ j ∈ Finset.range n, T j ω| by
      rw [show (∑ j ∈ Finset.range n, Tvec j ω) = realToEuclid1 (∑ j ∈ Finset.range n, T j ω) by
        simp only [Tvec, map_sum], norm_realToEuclid1]]
    by_cases hn : n ≤ J
    · exact (Finset.le_sup' (f := fun k ↦ |∑ j ∈ Finset.range k, T j ω|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans ((le_max_left _ _).trans hK)
    · have hJn : J ≤ n := le_of_not_ge hn
      have hdiff : ∑ j ∈ Finset.range n, T j ω = (∑ j ∈ Finset.range n, S j ω) +
          ((∑ j ∈ Finset.range J, T j ω) - ∑ j ∈ Finset.range J, S j ω) := by
        rw [← Finset.sum_range_add_sum_Ico (fun j ↦ T j ω) hJn,
          ← Finset.sum_range_add_sum_Ico (fun j ↦ S j ω) hJn,
          Finset.sum_congr rfl fun j hj ↦ hJ j (Finset.mem_Ico.mp hj).1]; ring
      rw [hdiff]
      exact ((abs_add_le _ _).trans (add_le_add (hM₁ n) le_rfl)).trans ((le_max_right _ _).trans hK)
  let DT : ℕ → Set Ω := fun K ↦ {ω | ∀ n : ℕ, ‖∑ j ∈ Finset.range n, Tvec j ω‖ ≤ (K : ℝ)}
  obtain ⟨K, hK_pos_enn⟩ := exists_pos_measure_of_ae_mem_iUnion (D := DT) hT_bdd_ae
  have hK_pos : 0 < μ.real (DT K) := ENNReal.toReal_pos hK_pos_enn.ne' (measure_ne_top μ _)
  have hsum_var : Summable (fun j ↦ ∫ ω, ‖Tvec j ω‖ ^ 2 ∂μ) :=
    summable_of_sum_range_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (c := ((K : ℝ) + R) ^ 2 / μ.real (DT K)) fun N ↦ (le_div_iff₀' hK_pos).mpr <| by
        have hsub : DT K ⊆ preExitLe Tvec (K : ℝ) N :=
          fun _ hω ↦ mem_preExitLe_iff.mpr fun j _ ↦ hω j
        exact (mul_le_mul_of_nonneg_right (measureReal_mono hsub)
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).trans
          (measureReal_preExitLe_mul_sum_integral_norm_sq_le
            (fun j ↦ (hTvec_meas j).aemeasurable) hTvec_ind (by positivity) hTvec_bdd hTvec_mean
            (Nat.cast_nonneg K) N)
  have hTvec_conv := ae_exists_tendsto_sum_range_of_summable_norm_sq hTvec_ind
    (fun j ↦ MemLp.of_bound (hTvec_meas j).aestronglyMeasurable R (hTvec_bdd j))
    hTvec_mean hsum_var
  filter_upwards [hTvec_conv, h_bc1] with ω ⟨v, hv⟩ h_ev
  let P₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hcoord : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, T j ω) atTop (𝓝 (P₁ v)) :=
    (P₁.continuous.continuousAt.tendsto.comp hv).congr fun n ↦ by
      simp only [Function.comp_apply, map_sum, Tvec, P₁, proj0_realToEuclid1]
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp h_ev
  let c := (∑ j ∈ Finset.range J, S j ω) - ∑ j ∈ Finset.range J, T j ω
  refine ⟨P₁ v + c, Tendsto.congr' ?_ (hcoord.add_const c)⟩
  filter_upwards [Filter.eventually_ge_atTop J] with n hn
  rw [← Finset.sum_range_add_sum_Ico (fun j ↦ T j ω) hn,
    ← Finset.sum_range_add_sum_Ico (fun j ↦ S j ω) hn,
    Finset.sum_congr rfl fun j hj ↦ hJ j (Finset.mem_Ico.mp hj).1]; simp only [c]; ring

private lemma ae_frequently_lt_sum_range_of_symmetric_divergent_meas {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j))
    (hind : iIndepFun S μ) (hsym : ∀ j, μ.map (S j) = μ.map (fun ω ↦ -S j ω))
    (hdiv : ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, S j ω := by
  let U : Set Ω := {ω | ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, S j ω}
  let Lset : Set Ω := {ω | ∀ M : ℝ, ∃ᶠ n in atTop, ∑ j ∈ Finset.range n, S j ω < -M}
  have hU_tail := measurableSet_forall_frequently_lt_sum_range_tail (S := S)
  have hU_meas : MeasurableSet U :=
    (limsup_le_iSup.trans (iSup_le fun n ↦ (hS n).comap_le)) _ hU_tail
  rcases measure_zero_or_one_of_measurableSet_limsup_atTop
      (s := fun n ↦ MeasurableSpace.comap (S n) inferInstance)
      (fun n ↦ (hS n).comap_le) hind hU_tail with hU0 | hU1
  · exfalso
    have hL0 : μ Lset = 0 := (measure_upper_eq_measure_lower_of_symmetric hS hind hsym) ▸ hU0
    have hae_bdd : ∀ᵐ ω ∂μ, ∃ M : ℕ, ∀ n : ℕ, |∑ j ∈ Finset.range n, S j ω| ≤ (M : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr (by simpa using hU0),
        compl_mem_ae_iff.mpr (by simpa using hL0)] with ω h1 h2
      exact exists_nat_bdd_of_not_osc h1 h2
    obtain ⟨ω, h1, h2⟩ := ((ae_exists_tendsto_of_ae_bdd_symmetric hS hind hsym hae_bdd).and
      hdiv).exists
    exact h2 h1
  · exact mem_ae_iff.mpr (by change μ Uᶜ = 0; rw [prob_compl_eq_one_sub hU_meas, hU1, tsub_self])

/-- **Upper Unbounded Oscillation of Divergent Independent Symmetric Series**: if
$(S_j)_{j \in \mathbb{N}}$ are mutually independent, almost-everywhere measurable, symmetric real
random variables whose partial sums diverge almost surely, then almost surely
$\sum_{j < n} S_j(\omega)$ exceeds every real threshold $M$ infinitely often. -/
theorem ae_frequently_lt_sum_range_of_symmetric_divergent {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (hS : ∀ j, AEMeasurable (S j) μ)
    (hind : iIndepFun S μ) (hsym : ∀ j, μ.map (S j) = μ.map (fun ω ↦ -S j ω))
    (hdiv : ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, S j ω := by
  let S' : ℕ → Ω → ℝ := fun j ↦ (hS j).mk (S j)
  have hS'_eq : ∀ j, S' j =ᵐ[μ] S j := fun j ↦ (hS j).ae_eq_mk.symm
  have hsym' : ∀ j, μ.map (S' j) = μ.map (fun ω ↦ -S' j ω) := fun j ↦ by
    rw [Measure.map_congr (hS'_eq j), hsym j,
      Measure.map_congr ((hS'_eq j).mono fun _ hω ↦ congrArg Neg.neg hω.symm)]
  have hdiv' : ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ,
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S' j ω) atTop (𝓝 L) := by
    filter_upwards [hdiv, ae_all_iff.mpr hS'_eq] with ω hω h_eq ⟨L, hL⟩
    exact hω ⟨L, hL.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ h_eq j⟩
  filter_upwards [ae_frequently_lt_sum_range_of_symmetric_divergent_meas
    (fun j ↦ (hS j).measurable_mk) (hind.congr fun j ↦ (hS j).ae_eq_mk) hsym' hdiv',
    ae_all_iff.mpr hS'_eq] with ω hω h_eq M
  exact (hω M).mono fun n hn ↦ by
    rwa [show ∑ j ∈ Finset.range n, S j ω = ∑ j ∈ Finset.range n, S' j ω from
      Finset.sum_congr rfl fun j _ ↦ (h_eq j).symm]

/-- **Lower Unbounded Oscillation of Divergent Independent Symmetric Series**: under the same
hypotheses as `ProbabilityTheory.ae_frequently_lt_sum_range_of_symmetric_divergent`, almost surely
$\sum_{j < n} S_j(\omega)$ drops below $-M$ infinitely often for every $M \in \mathbb{R}$. -/
theorem ae_frequently_sum_range_lt_neg_of_symmetric_divergent {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (hS : ∀ j, AEMeasurable (S j) μ)
    (hind : iIndepFun S μ) (hsym : ∀ j, μ.map (S j) = μ.map (fun ω ↦ -S j ω))
    (hdiv : ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, ∀ M : ℝ, ∃ᶠ n in atTop, ∑ j ∈ Finset.range n, S j ω < -M := by
  let Sn : ℕ → Ω → ℝ := fun j ω ↦ -S j ω
  have hdiv_neg : ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ,
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, Sn j ω) atTop (𝓝 L) := by
    filter_upwards [hdiv] with ω hω ⟨L, hL⟩
    exact hω ⟨-L, hL.neg.congr fun n ↦ by simp [Sn, Finset.sum_neg_distrib]⟩
  filter_upwards [ae_frequently_lt_sum_range_of_symmetric_divergent (S := Sn)
    (fun j ↦ (hS j).neg) (hind.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg))
    (fun j ↦ by simpa only [Sn, neg_neg] using (hsym j).symm) hdiv_neg] with ω hω M
  exact (hω M).mono fun n hn ↦ by
    rw [show ∑ j ∈ Finset.range n, Sn j ω = -∑ j ∈ Finset.range n, S j ω by
      simp [Sn, Finset.sum_neg_distrib]] at hn; linarith

/-- **`EReal` `limsup = ⊤` Form of Symmetric Oscillation**: for mutually independent,
almost-everywhere measurable, symmetric real random variables whose partial sums diverge almost
surely, $\limsup_{n \to \infty} (\sum_{j < n} S_j(\omega) : \mathrm{EReal}) = \top$ almost
surely. -/
theorem ae_limsup_sum_range_eq_top_of_symmetric_divergent {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (hS : ∀ j, AEMeasurable (S j) μ)
    (hind : iIndepFun S μ) (hsym : ∀ j, μ.map (S j) = μ.map (fun ω ↦ -S j ω))
    (hdiv : ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, limsup (fun n ↦ ((∑ j ∈ Finset.range n, S j ω : ℝ) : EReal)) atTop = ⊤ := by
  filter_upwards [ae_frequently_lt_sum_range_of_symmetric_divergent hS hind hsym hdiv] with ω hω
  rw [eq_top_iff, Filter.le_limsup_iff]; intro y hy
  rcases eq_or_ne y ⊥ with rfl | _
  · exact Frequently.of_forall fun _ ↦ EReal.bot_lt_coe _
  · obtain ⟨r, hr⟩ := EReal.exists_between_coe_real hy
    exact (hω r).mono fun _ hn ↦ hr.1.trans (EReal.coe_lt_coe_iff.mpr hn)

/-- **`EReal` `liminf = ⊥` Form of Symmetric Oscillation**: for mutually independent,
almost-everywhere measurable, symmetric real random variables whose partial sums diverge almost
surely, $\liminf_{n \to \infty} (\sum_{j < n} S_j(\omega) : \mathrm{EReal}) = \bot$ almost
surely. -/
theorem ae_liminf_sum_range_eq_bot_of_symmetric_divergent {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (hS : ∀ j, AEMeasurable (S j) μ)
    (hind : iIndepFun S μ) (hsym : ∀ j, μ.map (S j) = μ.map (fun ω ↦ -S j ω))
    (hdiv : ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, liminf (fun n ↦ ((∑ j ∈ Finset.range n, S j ω : ℝ) : EReal)) atTop = ⊥ := by
  filter_upwards [ae_frequently_sum_range_lt_neg_of_symmetric_divergent hS hind hsym hdiv] with ω hω
  rw [eq_bot_iff, Filter.liminf_le_iff]; intro y hy
  rcases eq_or_ne y ⊤ with rfl | _
  · exact Frequently.of_forall fun _ ↦ EReal.coe_lt_top _
  · obtain ⟨r, hr⟩ := EReal.exists_between_coe_real hy
    exact (hω (-r)).mono fun _ hn ↦ by
      rw [neg_neg] at hn; exact (EReal.coe_lt_coe_iff.mpr hn).trans hr.2

end SymmetricOscillation

section RealThreeSeriesAndNonneg

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Kolmogorov's Three-Series Theorem in $\mathbb{R}$** at closed-interval truncation radius
$r > 0$: partial sums $\sum_{j < n} S_j$ converge almost surely if and only if
$\sum_j \mu_{\mathbb{R}}(\{|S_j| > r\}) < \infty$, the truncated means
$\sum_{j < n} \int_\Omega \tau_{\le r}(S_j)\,\mathrm{d}\mu$ converge in $\mathbb{R}$, and the
truncated variances $\sum_j \int_\Omega (\tau_{\le r}(S_j) - \int_\Omega \tau_{\le r}(S_j)\,
\mathrm{d}\mu)^2\,\mathrm{d}\mu < \infty$. -/
theorem ae_exists_tendsto_sum_range_iff_threeSeries_real {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (hS : ∀ j, AEMeasurable (S j) μ)
    (hind : iIndepFun S μ) {r : ℝ} (hr : 0 < r) :
    (∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)) ↔
      Summable (fun j ↦ μ.real {ω | r < |S j ω|}) ∧
      (∃ m : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
        ∫ ω, truncClosedBall r (S j ω) ∂μ) atTop (𝓝 m)) ∧
      Summable (fun j ↦
        ∫ ω, (truncClosedBall r (S j ω) - ∫ ω', truncClosedBall r (S j ω') ∂μ) ^ 2 ∂μ) := by
  let P₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun j ↦ realToEuclid1 ∘ S j
  have h3 := ae_exists_tendsto_sum_range_iff_threeSeries_closedBall
    (fun j ↦ realToEuclid1.measurable.comp_aemeasurable (hS j))
    (hind.comp (fun _ ↦ realToEuclid1) (fun _ ↦ realToEuclid1.measurable)) hr
  have hLHS : (∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)) ↔
      (∀ᵐ ω ∂μ, ∃ v : EuclideanSpace ℝ (Fin 1),
        Tendsto (fun n ↦ ∑ j ∈ Finset.range n, X j ω) atTop (𝓝 v)) :=
    ⟨fun h ↦ h.mono fun _ ⟨L, hL⟩ ↦ ⟨realToEuclid1 L,
        (realToEuclid1.continuous.continuousAt.tendsto.comp hL).congr fun _ ↦ by
          simp only [Function.comp_apply, map_sum, X]⟩,
     fun h ↦ h.mono fun _ ⟨v, hv⟩ ↦ ⟨P₁ v,
        (P₁.continuous.continuousAt.tendsto.comp hv).congr fun _ ↦ by
          simp only [Function.comp_apply, map_sum, X, P₁, proj0_realToEuclid1]⟩⟩
  have hTail : (fun j ↦ μ.real {ω | r < ‖X j ω‖}) = fun j ↦ μ.real {ω | r < |S j ω|} := by
    ext j; congr 1; ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, X, norm_realToEuclid1]
  have hInt : ∀ j, ∫ ω, truncClosedBall r (X j ω) ∂μ =
      realToEuclid1 (∫ ω, truncClosedBall r (S j ω) ∂μ) := fun j ↦ by
    rw [show (fun ω ↦ truncClosedBall r (X j ω)) =
        fun ω ↦ realToEuclid1 (truncClosedBall r (S j ω)) from
        funext fun ω ↦ truncClosedBall_realToEuclid1 r (S j ω),
      realToEuclid1.integral_comp_comm (integrable_truncClosedBall_comp (hS j) r)]
  have hMean : (∃ m : EuclideanSpace ℝ (Fin 1),
        Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, truncClosedBall r (X j ω) ∂μ) atTop (𝓝 m)) ↔
      (∃ m : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
        ∫ ω, truncClosedBall r (S j ω) ∂μ) atTop (𝓝 m)) :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨P₁ m, (P₁.continuous.continuousAt.tendsto.comp hm).congr fun _ ↦ by
        simp only [Function.comp_apply, map_sum, hInt, P₁, proj0_realToEuclid1]⟩,
     fun ⟨m, hm⟩ ↦ ⟨realToEuclid1 m,
        (realToEuclid1.continuous.continuousAt.tendsto.comp hm).congr fun _ ↦ by
          simp only [Function.comp_apply, map_sum, hInt]⟩⟩
  have hVar : (fun j ↦ ∫ ω, ‖truncClosedBall r (X j ω) -
        ∫ ω', truncClosedBall r (X j ω') ∂μ‖ ^ 2 ∂μ) =
      fun j ↦ ∫ ω, (truncClosedBall r (S j ω) - ∫ ω', truncClosedBall r (S j ω') ∂μ) ^ 2 ∂μ := by
    ext j; congr 1; ext ω
    rw [show truncClosedBall r (X j ω) = realToEuclid1 (truncClosedBall r (S j ω)) from
        truncClosedBall_realToEuclid1 r (S j ω), hInt j, ← map_sub, norm_realToEuclid1, sq_abs]
  rw [hLHS, h3, hTail, hMean, hVar]

private lemma integral_min_one_eq_trunc_add_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : AEMeasurable Y μ) (hnn : ∀ᵐ ω ∂μ, 0 ≤ Y ω) :
    ∫ ω, min (1 : ℝ) (Y ω) ∂μ =
      (∫ ω, truncClosedBall (1 : ℝ) (Y ω) ∂μ) + μ.real {ω | (1 : ℝ) < |Y ω|} := by
  let Y' : Ω → ℝ := hY.mk Y; let A' : Set Ω := {ω | (1 : ℝ) < |Y' ω|}
  have hA'_meas : MeasurableSet A' :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hY.measurable_mk)
  have hpt : (fun ω ↦ min (1 : ℝ) (Y ω)) =ᵐ[μ]
      fun ω ↦ truncClosedBall (1 : ℝ) (Y' ω) + A'.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hnn, hY.ae_eq_mk] with ω hω heq
    change Y ω = Y' ω at heq; rw [heq] at hω ⊢; have habs : |Y' ω| = Y' ω := abs_of_nonneg hω
    by_cases h1 : Y' ω ≤ 1
    · have hnot : ω ∉ A' := by simp [A', habs, h1]
      simp [truncClosedBall_apply, Real.norm_eq_abs, habs, h1, hnot]
    · have hgt : 1 < Y' ω := not_le.mp h1; have hmem : ω ∈ A' := by simp [A', habs, hgt]
      simp [min_eq_left hgt.le, truncClosedBall_apply, Real.norm_eq_abs, habs, h1, hmem]
  rw [integral_congr_ae hpt,
    integral_add (integrable_truncClosedBall_comp hY.measurable_mk.aemeasurable 1)
      ((integrable_const (1 : ℝ)).indicator hA'_meas),
    integral_indicator_const _ hA'_meas, smul_eq_mul, mul_one,
    integral_congr_ae (hY.ae_eq_mk.mono fun _ hω ↦ congrArg (truncClosedBall 1) hω.symm),
    measureReal_congr (s := A') (t := {ω | (1 : ℝ) < |Y ω|})
      (hY.ae_eq_mk.mono fun _ hω ↦ by simp only [A', Y', Set.mem_ofPred_eq, hω])]

/-- **Nonnegative Independent Series Criterion**: for mutually independent, almost-everywhere
measurable nonnegative real random variables $(W_j)_{j \in \mathbb{N}}$, the series
$\sum_{j = 0}^\infty W_j(\omega)$ is summable almost surely if and only if
$\sum_{j = 0}^\infty \int_\Omega \min(1, W_j(\omega))\,\mathrm{d}\mu < \infty$. -/
theorem ae_summable_iff_summable_integral_min_one_of_nonneg {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ} (hW : ∀ j, AEMeasurable (W j) μ)
    (hind : iIndepFun W μ) (hnn : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ W j ω) :
    (∀ᵐ ω ∂μ, Summable (fun j ↦ W j ω)) ↔
      Summable (fun j ↦ ∫ ω, min (1 : ℝ) (W j ω) ∂μ) := by
  have h_summable_iff : (∀ᵐ ω ∂μ, Summable (fun j ↦ W j ω)) ↔
      (∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, W j ω) atTop (𝓝 L)) :=
    ⟨fun h ↦ h.mono fun _ hω ↦ ⟨∑' j, W j _, hω.hasSum.tendsto_sum_nat⟩, fun h ↦ by
      filter_upwards [h, ae_all_iff.mpr hnn] with ω ⟨L, hL⟩ hωnn
      exact ⟨L, (hasSum_iff_tendsto_nat_of_nonneg hωnn L).mpr hL⟩⟩
  rw [h_summable_iff, ae_exists_tendsto_sum_range_iff_threeSeries_real hW hind one_pos]
  have hmin_eq := fun j ↦ integral_min_one_eq_trunc_add_tail (hW j) (hnn j)
  have hT_nonneg : ∀ j, 0 ≤ ∫ ω, truncClosedBall (1 : ℝ) (W j ω) ∂μ := fun j ↦
    integral_nonneg_of_ae ((hnn j).mono fun _ hω ↦ by
      change 0 ≤ truncClosedBall 1 (W j _); rw [truncClosedBall_apply]; split_ifs <;> linarith)
  constructor
  · rintro ⟨htail, ⟨m, hm⟩, _⟩
    have hT_sum : Summable (fun j ↦ ∫ ω, truncClosedBall (1 : ℝ) (W j ω) ∂μ) :=
      ⟨m, (hasSum_iff_tendsto_nat_of_nonneg hT_nonneg m).mpr hm⟩
    exact (hT_sum.add htail).congr fun j ↦ (hmin_eq j).symm
  · intro hsum
    have htail : Summable (fun j ↦ μ.real {ω | (1 : ℝ) < |W j ω|}) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun j ↦ by rw [hmin_eq j]; linarith [hT_nonneg j]) hsum
    have hT_sum : Summable (fun j ↦ ∫ ω, truncClosedBall (1 : ℝ) (W j ω) ∂μ) :=
      Summable.of_nonneg_of_le hT_nonneg (fun j ↦ by
        have hmr : 0 ≤ μ.real {ω | (1 : ℝ) < |W j ω|} := measureReal_nonneg
        rw [hmin_eq j]; linarith) hsum
    refine ⟨htail, ⟨∑' j, ∫ ω, truncClosedBall (1 : ℝ) (W j ω) ∂μ, hT_sum.hasSum.tendsto_sum_nat⟩,
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hT_sum⟩
    have hT_Lp := memLp_truncClosedBall_comp (hW j) 1 2
    have hT_int := hT_Lp.integrable one_le_two
    have hT2_int : Integrable (fun ω ↦ (truncClosedBall (1 : ℝ) (W j ω)) ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using hT_Lp.integrable_norm_pow (by norm_num)
    set μj : ℝ := ∫ ω, truncClosedBall (1 : ℝ) (W j ω) ∂μ
    have hexpand : ∫ ω, (truncClosedBall (1 : ℝ) (W j ω) - μj) ^ 2 ∂μ =
        (∫ ω, (truncClosedBall (1 : ℝ) (W j ω)) ^ 2 ∂μ) - μj ^ 2 := by
      have hf : Integrable (fun ω ↦ (truncClosedBall (1 : ℝ) (W j ω)) ^ 2 -
          2 * μj * truncClosedBall (1 : ℝ) (W j ω)) μ := hT2_int.sub (hT_int.const_mul (2 * μj))
      rw [show (fun ω ↦ (truncClosedBall (1 : ℝ) (W j ω) - μj) ^ 2) =
          fun ω ↦ ((truncClosedBall (1 : ℝ) (W j ω)) ^ 2 -
            2 * μj * truncClosedBall (1 : ℝ) (W j ω)) + μj ^ 2 from funext fun ω ↦ by ring,
        integral_add hf (integrable_const _),
        integral_sub hT2_int (hT_int.const_mul (2 * μj)), integral_const_mul,
        integral_const, probReal_univ, one_smul]; ring
    have hsq_le : ∫ ω, (truncClosedBall (1 : ℝ) (W j ω)) ^ 2 ∂μ ≤ μj := by
      refine integral_mono_ae hT2_int hT_int ((hnn j).mono fun ω hω ↦ ?_)
      dsimp only; rw [truncClosedBall_apply]; split_ifs with h
      · have hle : W j ω ≤ 1 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)
        nlinarith
      · simp
    rw [hexpand]; linarith [sq_nonneg μj]

end RealThreeSeriesAndNonneg

section RademacherOscillationWitnesses

open TauCeti.Probability

private lemma map_eval_symm_infinitePi_rademacher (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure).map (fun ω : ℕ → ℝ ↦ ω j) =
      (Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure).map (fun ω : ℕ → ℝ ↦ -ω j) := by
  have h1 := Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeasure) j
  have h2 : (Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure).map (fun ω : ℕ → ℝ ↦ -ω j) =
      ((Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure).map (fun ω : ℕ → ℝ ↦ ω j)).map
        (fun x : ℝ ↦ -x) := by
    simpa only [Function.comp_def] using
      (Measure.map_map (μ := Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure)
        measurable_neg (measurable_pi_apply j)).symm
  rw [h2, h1, rademacherMeasure_map_neg]

private lemma ae_not_exists_tendsto_sum_range_rademacher :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure),
      ¬ ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ω j) atTop (𝓝 L) := by
  have h_ae_abs : ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure),
      ∀ j : ℕ, |ω j| = 1 := by
    rw [ae_all_iff]; intro j
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeasure) j)] with ω hω
    rcases hω with h | h <;> simp [h]
  filter_upwards [h_ae_abs] with ω hω ⟨L, hL⟩
  have hdiff := (hL.comp (tendsto_add_atTop_nat 1)).sub hL; rw [sub_self] at hdiff
  have habs : Tendsto (fun j ↦ |ω j|) atTop (𝓝 0) := by
    have hc : Tendsto (fun j ↦ abs (ω j)) atTop (𝓝 (abs (0 : ℝ))) :=
      (continuous_abs.continuousAt.tendsto).comp
        (hdiff.congr fun j ↦ by simp [Function.comp_apply, Finset.sum_range_succ])
    rwa [abs_zero] at hc
  exact zero_ne_one (tendsto_nhds_unique habs (tendsto_const_nhds.congr fun j ↦ (hω j).symm))

/-- **Concrete Upper Oscillation Witness**: for the symmetric simple random walk on
$(\mathbb{R}^{\mathbb{N}}, \rho^{\otimes \mathbb{N}})$ with $\rho = \mathrm{rademacherMeasure}$,
almost surely $\sum_{j < n} \omega_j$ exceeds every real threshold $M$ infinitely often. -/
theorem ae_frequently_lt_sum_range_rademacher :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure),
      ∀ M : ℝ, ∃ᶠ n in atTop, M < ∑ j ∈ Finset.range n, ω j :=
  ae_frequently_lt_sum_range_of_symmetric_divergent
    (fun j ↦ (measurable_pi_apply j).aemeasurable)
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ rademacherMeasure) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id))
    map_eval_symm_infinitePi_rademacher ae_not_exists_tendsto_sum_range_rademacher

/-- **Concrete Lower Oscillation Witness**: for the symmetric simple random walk on
$(\mathbb{R}^{\mathbb{N}}, \rho^{\otimes \mathbb{N}})$, almost surely $\sum_{j < n} \omega_j$
drops below $-M$ infinitely often for every $M \in \mathbb{R}$. -/
theorem ae_frequently_sum_range_lt_neg_rademacher :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure),
      ∀ M : ℝ, ∃ᶠ n in atTop, ∑ j ∈ Finset.range n, ω j < -M :=
  ae_frequently_sum_range_lt_neg_of_symmetric_divergent
    (fun j ↦ (measurable_pi_apply j).aemeasurable)
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ rademacherMeasure) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id))
    map_eval_symm_infinitePi_rademacher ae_not_exists_tendsto_sum_range_rademacher

/-- **Concrete Convergent Witness**: on $(\mathbb{R}^{\mathbb{N}}, \rho^{\otimes \mathbb{N}})$,
the harmonic-scaled Rademacher series $\sum_{j < n} (j + 1)^{-1}\,\omega_j$ converges almost
surely in $\mathbb{R}$. -/
theorem ae_exists_tendsto_sum_range_harmonic_rademacher :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure),
      ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ * ω j) atTop (𝓝 L) := by
  have hv := ae_exists_tendsto_harmonic_rademacher_smul (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  filter_upwards [hv] with ω ⟨v, hv⟩
  let P₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  refine ⟨P₁ v, (P₁.continuous.continuousAt.tendsto.comp hv).congr fun n ↦ ?_⟩
  simp only [Function.comp_apply, map_sum, P₁]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

end RademacherOscillationWitnesses

end ProbabilityTheory
