module

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import PaperLib.Statistics.HighDimensional.VapnikChervonenkis.SauerShelahShattering
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Metric-Entropy Covering Calculus, Dudley Sub-Gaussian Chaining, and VC Empirical Bounds

This module develops metric-entropy covering/packing calculus, volumetric covering bounds for
Euclidean unit balls, multiscale dyadic chaining and continuous Dudley metric-entropy integral
bounds (in both expectation and high probability) for separable sub-Gaussian-increment processes,
and the canonical $O(\sqrt{(d \log(e n / d)) / n})$ uniform empirical-process deviation bound for
Vapnik–Chervonenkis classes.

## Main declarations

- `Statistics.DudleyEntropy.covering_packing_sandwich`,
  `Statistics.DudleyEntropy.externalCovering_packing_sandwich`,
  `Statistics.DudleyEntropy.dudleyEntropyIntegral_subset_le_two_mul`:
  covering/packing duality $N(T, 2\varepsilon) \le M(T, 2\varepsilon) \le N(T, \varepsilon)$ and
  subset monotonicity of Dudley's entropy integral up to a factor of $2$.
- `Statistics.DudleyEntropy.euclideanBall_covering_le`,
  `Statistics.DudleyEntropy.closedBall_covering_le_of_normedSpace`,
  `Statistics.DudleyEntropy.metricEntropy_euclideanBall_le`:
  volumetric covering bound $(1 + 2 / \varepsilon)^d$ and metric entropy bound
  $d \log(1 + 2 / \varepsilon)$ for the Euclidean unit ball in $\mathbb{R}^d$.
- `Statistics.DudleyEntropy.IsSeparableOn`, `Statistics.DudleyEntropy.isSeparableOn_of_finite`,
  `Statistics.DudleyEntropy.isSeparableOn_of_countable`,
  `Statistics.DudleyEntropy.isSeparableOn_of_ae_continuousOn`:
  Doob separability of stochastic processes on metric subsets.
- `Statistics.DudleyEntropy.dudley_dyadic_chaining_expectation`,
  `Statistics.DudleyEntropy.dudley_entropy_integral_finset_le`,
  `Statistics.DudleyEntropy.dudley_entropy_integral_le`:
  multiscale dyadic chaining and continuous Dudley entropy integral expectation bounds for finite
  and separable sub-Gaussian-increment processes.
- `Statistics.DudleyEntropy.dudley_highProb_tail_finset_le`,
  `Statistics.DudleyEntropy.dudley_highProb_tail_le`:
  two-term high-probability Dudley chaining tail bounds with explicit $\sigma D u$ deviation term.
- `Statistics.DudleyEntropy.vc_empirical_supremum_bound`,
  `Statistics.DudleyEntropy.vc_empirical_supremum_tail_le`,
  `Statistics.DudleyEntropy.exists_nontrivial_dudley_vc_witnesses`:
  Sauer–Shelah–Perles + Rademacher symmetrization uniform empirical-process deviation bounds for
  VC classes and non-vacuity separation witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Statistics.DudleyEntropy

/-! ### 1. Covering/Packing Duality and Volumetric Euclidean Ball Covering -/

section CoveringCalculus

/-- **Covering–Packing Duality Sandwich**: in any extended pseudometric space, for every subset $T$
and scale $\varepsilon \ge 0$,
$N(T, 2\varepsilon) \le M(T, 2\varepsilon) \le N(T, \varepsilon)$. -/
theorem covering_packing_sandwich {X : Type*} [PseudoEMetricSpace X]
    (T : Set X) (ε : ℝ≥0) :
    Metric.coveringNumber (2 * ε) T ≤ Metric.packingNumber (2 * ε) T ∧
      Metric.packingNumber (2 * ε) T ≤ Metric.coveringNumber ε T :=
  ⟨Metric.coveringNumber_le_packingNumber (2 * ε) T,
    (Metric.packingNumber_two_mul_le_externalCoveringNumber ε T).trans
      (Metric.externalCoveringNumber_le_coveringNumber ε T)⟩

/-- External-covering refinement of the covering–packing duality sandwich:
$N^{\mathrm{ext}}(T, 2\varepsilon) \le N(T, 2\varepsilon) \le M(T, 2\varepsilon) \le
N^{\mathrm{ext}}(T, \varepsilon)$. -/
theorem externalCovering_packing_sandwich {X : Type*} [PseudoEMetricSpace X]
    (T : Set X) (ε : ℝ≥0) :
    Metric.externalCoveringNumber (2 * ε) T ≤ Metric.coveringNumber (2 * ε) T ∧
      Metric.coveringNumber (2 * ε) T ≤ Metric.packingNumber (2 * ε) T ∧
      Metric.packingNumber (2 * ε) T ≤ Metric.externalCoveringNumber ε T :=
  ⟨Metric.externalCoveringNumber_le_coveringNumber (2 * ε) T,
    Metric.coveringNumber_le_packingNumber (2 * ε) T,
    Metric.packingNumber_two_mul_le_externalCoveringNumber ε T⟩

private lemma sqrt_log_nat_mono {m n : ℕ} (h : m ≤ n) :
    √(Real.log (m : ℝ)) ≤ √(Real.log (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.sqrt_nonneg]
  · exact Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h))

/-- Subset comparison for Dudley's metric entropy integral: for any finite subset $A \subseteq B$
of a pseudometric space whose ambient covering numbers $N(\varepsilon, B)$ are finite for all
$\varepsilon > 0$ with integrable Dudley integrand on $(0, D]$,
$\mathcal{J}(D, A) \le 2 \, \mathcal{J}(D, B)$. -/
theorem dudleyEntropyIntegral_subset_le_two_mul {Z : Type*} [PseudoMetricSpace Z]
    {A B : Set Z} (hAB : A ⊆ B) (hA : A.Finite) {D : ℝ} (hD : 0 ≤ D)
    (hcov : ∀ ε : ℝ≥0, 0 < ε → Metric.coveringNumber ε B ≠ ⊤)
    (hint : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) B).toNat : ℝ)))
      (Set.Ioc 0 D)) :
    dudleyEntropyIntegral D A ≤ 2 * dudleyEntropyIntegral D B := by
  let gA : ℝ → ℝ := fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))
  let gB : ℝ → ℝ := fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) B).toNat : ℝ))
  have hintA : IntegrableOn gA (Set.Ioc 0 D) :=
    integrableOn_dudleyEntropyIntegrand_of_finite hA D
  have hhalf_sub : Set.Ioc 0 (D / 2) ⊆ Set.Ioc 0 D :=
    Set.Ioc_subset_Ioc_right (half_le_self hD)
  have hintB_half : IntegrableOn gB (Set.Ioc 0 (D / 2)) := hint.mono_set hhalf_sub
  have hintB_comp : IntegrableOn (fun ε : ℝ ↦ gB (ε / 2)) (Set.Ioc 0 D) := by
    have h1 : IntervalIntegrable gB volume 0 (D / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hintB_half
    have h2 : IntervalIntegrable (fun x : ℝ ↦ gB (x * (2 : ℝ)⁻¹)) volume
        (0 / (2 : ℝ)⁻¹) ((D / 2) / (2 : ℝ)⁻¹) := h1.comp_mul_right
    have h3 : IntervalIntegrable (fun ε : ℝ ↦ gB (ε / 2)) volume 0 D := by
      simpa [div_eq_mul_inv] using h2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hD).mp h3
  have hpt : ∀ ε ∈ Set.Ioc (0 : ℝ) D, gA ε ≤ gB (ε / 2) := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    have hε2_pos : (0 : ℝ≥0) < Real.toNNReal (ε / 2) :=
      Real.toNNReal_pos.mpr (half_pos hε_pos)
    have hnn_eq : Real.toNNReal ε / 2 = Real.toNNReal (ε / 2) := by
      ext
      simp [Real.coe_toNNReal _ hε_pos.le, Real.coe_toNNReal _ (half_pos hε_pos).le]
    have hle_cov : Metric.coveringNumber (Real.toNNReal ε) A ≤
        Metric.coveringNumber (Real.toNNReal (ε / 2)) B := by
      rw [← hnn_eq]
      exact Metric.coveringNumber_subset_le hAB
    have hle_nat : (Metric.coveringNumber (Real.toNNReal ε) A).toNat ≤
        (Metric.coveringNumber (Real.toNNReal (ε / 2)) B).toNat :=
      ENat.toNat_le_toNat hle_cov (hcov _ hε2_pos)
    exact sqrt_log_nat_mono hle_nat
  have hmono : ∫ ε in Set.Ioc 0 D, gA ε ≤ ∫ ε in Set.Ioc 0 D, gB (ε / 2) :=
    setIntegral_mono_on hintA hintB_comp measurableSet_Ioc hpt
  have hchg : ∫ ε in Set.Ioc 0 D, gB (ε / 2) = 2 * ∫ u in Set.Ioc 0 (D / 2), gB u := by
    rw [← intervalIntegral.integral_of_le hD,
      intervalIntegral.integral_comp_div (f := gB) two_ne_zero, zero_div, smul_eq_mul,
      intervalIntegral.integral_of_le (by linarith)]
  have hsub_int : ∫ u in Set.Ioc 0 (D / 2), gB u ≤ ∫ u in Set.Ioc 0 D, gB u :=
    setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hhalf_sub.eventuallySubset
  rw [dudleyEntropyIntegral_def, dudleyEntropyIntegral_def]
  calc
    ∫ ε in Set.Ioc 0 D, gA ε ≤ ∫ ε in Set.Ioc 0 D, gB (ε / 2) := hmono
    _ = 2 * ∫ u in Set.Ioc 0 (D / 2), gB u := hchg
    _ ≤ 2 * ∫ u in Set.Ioc 0 D, gB u := mul_le_mul_of_nonneg_left hsub_int zero_le_two

/-- General volumetric covering bound in a finite-dimensional real normed space:
for $A \subseteq \overline{B}_E(x, r)$ and $\varepsilon > 0$,
$N(A, \varepsilon) \le (1 + 2 r / \varepsilon)^{\dim_{\mathbb{R}} E}$. -/
theorem closedBall_covering_le_of_normedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : E} {r ε : ℝ≥0} (hε : 0 < ε)
    {A : Set E} (hA : A ⊆ Metric.closedBall x r) :
    (Metric.coveringNumber ε A : ℝ≥0∞) ≤
      (1 + 2 * (r : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ Module.finrank ℝ E :=
  TauCeti.coveringNumber_le_of_subset_closedBall hε.ne' hA

/-- **Volumetric Covering Bound for the Euclidean Unit Ball**: for every dimension $d \in
\mathbb{N}$ and radius $\varepsilon > 0$,
$N(\overline{B}_{\mathbb{R}^d}(0, 1), \varepsilon) \le (1 + 2 / \varepsilon)^d$. -/
theorem euclideanBall_covering_le (d : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    (Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ≥0∞) ≤
      (1 + 2 / (ε : ℝ≥0∞)) ^ d := by
  have h := closedBall_covering_le_of_normedSpace (E := EuclideanSpace ℝ (Fin d))
    (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (1 : ℝ≥0)) hε Set.Subset.rfl
  simpa [finrank_euclideanSpace_fin] using h

/-- The Euclidean unit ball has finite $\varepsilon$-covering number for every $\varepsilon > 0$.
-/
theorem euclideanBall_coveringNumber_lt_top (d : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ := by
  have hle := euclideanBall_covering_le d hε
  have hfin : ((1 + 2 / (ε : ℝ≥0∞)) ^ d : ℝ≥0∞) < ⊤ := by
    refine ENNReal.pow_lt_top ?_
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      ENNReal.div_lt_top ENNReal.ofNat_ne_top (by exact_mod_cast hε.ne')⟩
  have hcoe_lt :
      (Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ≥0∞) < ⊤ :=
    lt_of_le_of_lt hle hfin
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop] at hcoe_lt
  simp at hcoe_lt

/-- Metric entropy bound for the Euclidean unit ball: for every $d \in \mathbb{N}$ and
$\varepsilon > 0$,
$\log N(\overline{B}_{\mathbb{R}^d}(0, 1), \varepsilon) \le d \log(1 + 2 / \varepsilon)$. -/
theorem metricEntropy_euclideanBall_le (d : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    Real.log ((Metric.coveringNumber ε
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toNat : ℝ) ≤
      (d : ℝ) * Real.log (1 + 2 / (ε : ℝ)) := by
  have hlt := euclideanBall_coveringNumber_lt_top d hε
  have hle_enn := euclideanBall_covering_le d hε
  set N : ℕ := (Metric.coveringNumber ε
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toNat
  have hN_eq : Metric.coveringNumber ε
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = (N : ℕ∞) :=
    (ENat.natCast_toNat hlt.ne).symm
  have hN_pos : 0 < N := by
    have hcov_pos : 0 < Metric.coveringNumber ε
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      Metric.coveringNumber_pos_iff.mpr ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    rw [hN_eq] at hcov_pos
    exact_mod_cast hcov_pos
  have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hN_le : (N : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ d := by
    rw [hN_eq] at hle_enn
    have h1 : ((N : ℝ≥0∞)) ≤ ENNReal.ofReal ((1 + 2 / (ε : ℝ)) ^ d) := by
      refine hle_enn.trans_eq ?_
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hε_pos, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_coe_nnreal]
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + 2 / (ε : ℝ)) ^ d)] using h2
  have hlog := Real.log_le_log (by exact_mod_cast hN_pos) hN_le
  rwa [Real.log_pow] at hlog

end CoveringCalculus

/-! ### 2. Separability and Multiscale Dudley Chaining Expectation Bounds -/

section SeparabilityAndExpectation

/-- A real-valued stochastic process $X : Z \to \Omega \to \mathbb{R}$ is *separable on* a subset
$T \subseteq Z$ under $\mu$ if there exists a countable subset $C \subseteq T$ such that
$\mu$-almost surely every value $X_t(\omega)$ ($t \in T$) is arbitrarily well approximated by
values $X_s(\omega)$ ($s \in C$). -/
def IsSeparableOn {Z Ω : Type*} [MeasurableSpace Ω]
    (X : Z → Ω → ℝ) (T : Set Z) (μ : Measure Ω) : Prop :=
  ∃ C : Set Z, C ⊆ T ∧ C.Countable ∧
    ∀ᵐ ω ∂μ, ∀ t ∈ T, ∀ ε : ℝ, 0 < ε → ∃ s ∈ C, |X t ω - X s ω| < ε

/-- Definitional unfolding of `IsSeparableOn`. -/
lemma isSeparableOn_def {Z Ω : Type*} [MeasurableSpace Ω]
    (X : Z → Ω → ℝ) (T : Set Z) (μ : Measure Ω) :
    IsSeparableOn X T μ =
      ∃ C : Set Z, C ⊆ T ∧ C.Countable ∧
        ∀ᵐ ω ∂μ, ∀ t ∈ T, ∀ ε : ℝ, 0 < ε → ∃ s ∈ C, |X t ω - X s ω| < ε := by rfl

/-- Logical characterization of `IsSeparableOn`. -/
@[simp, grind =] lemma isSeparableOn_iff {Z Ω : Type*} [MeasurableSpace Ω]
    {X : Z → Ω → ℝ} {T : Set Z} {μ : Measure Ω} :
    IsSeparableOn X T μ ↔
      ∃ C : Set Z, C ⊆ T ∧ C.Countable ∧
        ∀ᵐ ω ∂μ, ∀ t ∈ T, ∀ ε : ℝ, 0 < ε → ∃ s ∈ C, |X t ω - X s ω| < ε := by exact Iff.rfl

/-- Every process is separable on any countable subset $T$. -/
theorem isSeparableOn_of_countable {Z Ω : Type*} [MeasurableSpace Ω]
    (X : Z → Ω → ℝ) {T : Set Z} (hT : T.Countable) (μ : Measure Ω) :
    IsSeparableOn X T μ :=
  ⟨T, Set.Subset.rfl, hT, ae_of_all _ fun _ t ht ε hε ↦ ⟨t, ht, by simpa using hε⟩⟩

/-- Every process is separable on any finite subset $T$. -/
theorem isSeparableOn_of_finite {Z Ω : Type*} [MeasurableSpace Ω]
    (X : Z → Ω → ℝ) {T : Set Z} (hT : T.Finite) (μ : Measure Ω) :
    IsSeparableOn X T μ :=
  isSeparableOn_of_countable X hT.countable μ

/-- Any almost-surely continuous process on a separable topological subspace $T$ is separable on
$T$. -/
theorem isSeparableOn_of_ae_continuousOn {Z Ω : Type*} [TopologicalSpace Z] [MeasurableSpace Ω]
    {X : Z → Ω → ℝ} {T : Set Z} [TopologicalSpace.SeparableSpace T] {μ : Measure Ω}
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) T) :
    IsSeparableOn X T μ := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense T
  refine ⟨Subtype.val '' D, ?_, hD_count.image _, ?_⟩
  · rintro _ ⟨d, _, rfl⟩
    exact d.2
  · filter_upwards [hcont] with ω hω t ht ε hε
    have hcont_at : ContinuousWithinAt (fun z ↦ X z ω) T t := hω t ht
    have hball : Metric.ball (X t ω) ε ∈ 𝓝 (X t ω) := Metric.ball_mem_nhds _ hε
    have hpre : (fun z ↦ X z ω) ⁻¹' Metric.ball (X t ω) ε ∈ 𝓝[T] t :=
      hcont_at.preimage_mem_nhdsWithin hball
    rw [nhdsWithin_eq_map_subtype_coe ht] at hpre
    have hmem_nhds : (fun z : T ↦ X z.1 ω) ⁻¹' Metric.ball (X t ω) ε ∈ 𝓝 (⟨t, ht⟩ : T) := hpre
    obtain ⟨U, hU_sub, hU_open, htU⟩ := mem_nhds_iff.mp hmem_nhds
    obtain ⟨d, hdU, hdD⟩ := hD_dense.inter_open_nonempty U hU_open ⟨⟨t, ht⟩, htU⟩
    refine ⟨d.1, ⟨d, hdD, rfl⟩, ?_⟩
    have hdist : dist (X d.1 ω) (X t ω) < ε := hU_sub hdU
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact hdist

/-- **Dudley's Multiscale Dyadic Chaining Expectation Bound**: for any sub-Gaussian increment
process $(X_t)_{t \in T}$ with parameter $\sigma \ge 0$, nonempty finite subset $S \subseteq T$
of diameter $\le D$ ($D > 0$), basepoint $t_0 \in S$, and dyadic depth $K \in \mathbb{N}$,
$\mathbb{E}[\max_{t \in S} (X_t - X_{t_0})] \le
6 \sigma \sum_{k=1}^K (D / 2^k) \sqrt{\log N(S, D / 2^k)} + \sigma (D / 2^K) \sqrt{2 \log |S|}$.
-/
theorem dudley_dyadic_chaining_expectation {T Ω : Type*} [PseudoMetricSpace T]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {S : Finset T} (hS : S.Nonempty)
    {t₀ : T} (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 < D) (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D)
    (K : ℕ) :
    ∫ ω, S.sup' hS (fun t ↦ X t ω - X t₀ ω) ∂μ ≤
      6 * (σ : ℝ) * (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) *
        √(Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) (S : Set T)).toNat : ℝ))) +
      (σ : ℝ) * (D / 2 ^ K) * √(2 * Real.log S.card) :=
  hX.integral_sup'_sub_le_dyadicSum hS ht₀ hD hdiam K

/-- Finite-index Dudley metric entropy integral expectation bound:
$\mathbb{E}[\max_{t \in S} (X_t - X_{t_0})] \le 12 \sigma \int_0^D \sqrt{\log N(S, \varepsilon)}
\, d\varepsilon$. -/
theorem dudley_entropy_integral_finset_le {T Ω : Type*} [PseudoMetricSpace T]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {S : Finset T} (hS : S.Nonempty)
    {t₀ : T} (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D) :
    ∫ ω, S.sup' hS (fun t ↦ X t ω - X t₀ ω) ∂μ ≤
      12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set T) :=
  hX.integral_sup'_sub_le_dudleyEntropyIntegral hS ht₀ hD hdiam

private lemma exists_exhausting_seq {Z : Type*} {C : Set Z} {t₀ : Z} (ht₀ : t₀ ∈ C)
    (hC : C.Countable) :
    ∃ u : ℕ → Z, u 0 = t₀ ∧ Set.range u = C := by
  obtain ⟨v, hv⟩ := hC.exists_eq_range ⟨t₀, ht₀⟩
  refine ⟨fun n ↦ match n with | 0 => t₀ | k + 1 => v k, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact ht₀
    | succ k => exact hv ▸ Set.mem_range_self k
  · intro hz
    rw [hv] at hz
    rcases hz with ⟨k, rfl⟩
    exact ⟨k + 1, rfl⟩

private lemma measurable_sup'_sub {Z Ω : Type*} [MeasurableSpace Ω] {X : Z → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) (S : Finset Z) (hS : S.Nonempty) (t₀ : Z) :
    Measurable (fun ω ↦ S.sup' hS (fun t ↦ X t ω - X t₀ ω)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hfun : (fun ω ↦ ({a} : Finset Z).sup' (Finset.singleton_nonempty a)
        (fun t ↦ X t ω - X t₀ ω)) = fun ω ↦ X a ω - X t₀ ω :=
      funext fun ω ↦ Finset.sup'_singleton (f := fun t ↦ X t ω - X t₀ ω)
    rw [hfun]
    exact (hmeas a).sub (hmeas t₀)
  | cons a s has hs ih =>
    have hfun : (fun ω ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has)
        (fun t ↦ X t ω - X t₀ ω)) =
        fun ω ↦ (X a ω - X t₀ ω) ⊔ s.sup' hs (fun t ↦ X t ω - X t₀ ω) :=
      funext fun _ ↦ Finset.sup'_cons hs _
    rw [hfun]
    exact ((hmeas a).sub (hmeas t₀)).sup ih

private lemma bddAbove_and_sSup_eq_of_approx {Z : Type*} {f : Z → ℝ} {C T : Set Z}
    (hCT : C ⊆ T) (hC_ne : C.Nonempty)
    (happrox : ∀ t ∈ T, ∀ ε : ℝ, 0 < ε → ∃ s ∈ C, |f t - f s| < ε)
    (hbddC : BddAbove (f '' C)) :
    BddAbove (f '' T) ∧ sSup (f '' T) = sSup (f '' C) := by
  have hle_T : ∀ y ∈ f '' T, y ≤ sSup (f '' C) := by
    rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨s, hsC, hdist⟩ := happrox t ht ε hε
    have hfs : f s ≤ sSup (f '' C) := le_csSup hbddC ⟨s, hsC, rfl⟩
    linarith [(abs_sub_lt_iff.mp hdist).1]
  have hbddT : BddAbove (f '' T) := ⟨sSup (f '' C), hle_T⟩
  refine ⟨hbddT, le_antisymm ?_ ?_⟩
  · exact csSup_le (Set.Nonempty.image f (hC_ne.mono hCT)) hle_T
  · exact csSup_le_csSup hbddT (hC_ne.image f) (Set.image_mono hCT)

private lemma exists_separable_exhaustion {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {T : Set Z}
    (hsep : IsSeparableOn X T μ) {t₀ : Z} (ht₀ : t₀ ∈ T) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ T, ∀ t ∈ T, dist s t ≤ D)
    (hcov : ∀ ε : ℝ≥0, 0 < ε → Metric.coveringNumber ε T ≠ ⊤)
    (hint : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) T).toNat : ℝ)))
      (Set.Ioc 0 D)) :
    ∃ (S : ℕ → Finset Z) (hS_ne : ∀ n, (S n).Nonempty),
      (∀ n, t₀ ∈ S n) ∧
      (∀ n, (S n : Set Z) ⊆ T) ∧
      (∀ ω, Monotone (fun n ↦ (S n).sup' (hS_ne n) (fun t ↦ X t ω - X t₀ ω))) ∧
      (∀ n, Measurable (fun ω ↦ (S n).sup' (hS_ne n) (fun t ↦ X t ω - X t₀ ω))) ∧
      (∫⁻ ω, ⨆ n, ENNReal.ofReal ((S n).sup' (hS_ne n) (fun t ↦ X t ω - X t₀ ω)) ∂μ ≤
        ENNReal.ofReal (24 * (σ : ℝ) * dudleyEntropyIntegral D T)) ∧
      (∀ᵐ ω ∂μ,
        BddAbove (Set.range fun n ↦ (S n).sup' (hS_ne n) (fun t ↦ X t ω - X t₀ ω)) ∧
        0 ≤ sSup ((fun t ↦ X t ω - X t₀ ω) '' T) ∧
        sSup ((fun t ↦ X t ω - X t₀ ω) '' T) =
          sSup (Set.range fun n ↦ (S n).sup' (hS_ne n) (fun t ↦ X t ω - X t₀ ω)) ∧
        ENNReal.ofReal (sSup ((fun t ↦ X t ω - X t₀ ω) '' T)) =
          ⨆ n, ENNReal.ofReal ((S n).sup' (hS_ne n) (fun t ↦ X t ω - X t₀ ω))) := by
  classical
  obtain ⟨C, hCT, hC_count, hC_approx⟩ := hsep
  have hC'T : insert t₀ C ⊆ T := Set.insert_subset ht₀ hCT
  obtain ⟨u, hu0, hu_range⟩ := exists_exhausting_seq (Set.mem_insert t₀ C) (hC_count.insert t₀)
  let S : ℕ → Finset Z := fun n ↦ (Finset.range (n + 1)).image u
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦
    Finset.Nonempty.image Finset.nonempty_range_add_one u
  have ht₀_mem : ∀ n, t₀ ∈ S n := fun n ↦
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), hu0⟩
  have hS_sub : ∀ n, (S n : Set Z) ⊆ T := by
    intro n z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨k, _, rfl⟩
    exact hC'T (hu_range ▸ Set.mem_range_self k)
  let M : ℕ → Ω → ℝ := fun n ω ↦ (S n).sup' (hS_ne n) (fun t ↦ X t ω - X t₀ ω)
  have hM_nonneg : ∀ n ω, 0 ≤ M n ω := fun n ω ↦ by
    have h0 : X t₀ ω - X t₀ ω ≤ M n ω :=
      Finset.le_sup' (f := fun t ↦ X t ω - X t₀ ω) (ht₀_mem n)
    simpa using h0
  have hM_mono : ∀ ω, Monotone (fun n ↦ M n ω) := fun ω m n hmn ↦
    Finset.sup'_mono (fun t ↦ X t ω - X t₀ ω)
      (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))) (hS_ne m)
  have hM_meas : ∀ n, Measurable (M n) := fun n ↦
    measurable_sup'_sub hX.measurable (S n) (hS_ne n) t₀
  have hM_int : ∀ n, Integrable (M n) μ := fun n ↦
    integrable_sup'_of_hasSubgaussianMGF (hS_ne n) (c := (σ * Real.toNNReal D) ^ 2) fun t ht ↦
      (hX.hasSubgaussianMGF_sub t t₀).mono <| by
        have hnd : nndist t t₀ ≤ Real.toNNReal D :=
          (Real.le_toNNReal_iff_coe_le hD).mpr
            (by simpa [coe_nndist] using hdiam t (hS_sub n ht) t₀ ht₀)
        gcongr
  let B : ℝ := 24 * (σ : ℝ) * dudleyEntropyIntegral D T
  have hM_bound : ∀ n, ∫ ω, M n ω ∂μ ≤ B := fun n ↦ by
    have h1 := dudley_entropy_integral_finset_le hX (hS_ne n) (ht₀_mem n) hD
      (fun s hs t ht ↦ hdiam s (hS_sub n hs) t (hS_sub n ht))
    have h2 := dudleyEntropyIntegral_subset_le_two_mul (hS_sub n) (S n).finite_toSet hD hcov hint
    have h3 : 12 * (σ : ℝ) * dudleyEntropyIntegral D (S n : Set Z) ≤
        12 * (σ : ℝ) * (2 * dudleyEntropyIntegral D T) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    exact (h1.trans h3).trans_eq (by dsimp [B]; ring)
  let G : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n, ENNReal.ofReal (M n ω)
  have hG_linteg : ∫⁻ ω, G ω ∂μ ≤ ENNReal.ofReal B := by
    have hmon_enn : Monotone (fun n ω ↦ ENNReal.ofReal (M n ω)) :=
      fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal (hM_mono ω hmn)
    rw [lintegral_iSup (fun n ↦ (hM_meas n).ennreal_ofReal) hmon_enn]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hM_int n) (ae_of_all _ (hM_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hM_bound n)
  have hG_ae_lt : ∀ᵐ ω ∂μ, G ω < ⊤ :=
    ae_lt_top (Measurable.iSup fun n ↦ (hM_meas n).ennreal_ofReal)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG_linteg)
  refine ⟨S, hS_ne, ht₀_mem, hS_sub, hM_mono, hM_meas, hG_linteg, ?_⟩
  filter_upwards [hG_ae_lt, hC_approx] with ω hlt happrox
  have hbdd_M : BddAbove (Set.range fun n ↦ M n ω) := by
    refine ⟨(G ω).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
      (le_iSup (fun k ↦ ENNReal.ofReal (M k ω)) n)
  have hbdd_C' : BddAbove ((fun t ↦ X t ω - X t₀ ω) '' insert t₀ C) := by
    obtain ⟨K, hK⟩ := hbdd_M
    refine ⟨K, ?_⟩
    rintro _ ⟨s, hsC', rfl⟩
    rw [← hu_range] at hsC'
    rcases hsC' with ⟨k, rfl⟩
    have hle : X (u k) ω - X t₀ ω ≤ M k ω :=
      Finset.le_sup' (f := fun t ↦ X t ω - X t₀ ω)
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)
    exact hle.trans (hK ⟨k, rfl⟩)
  have happrox' : ∀ t ∈ T, ∀ ε : ℝ, 0 < ε →
      ∃ s ∈ insert t₀ C, |(X t ω - X t₀ ω) - (X s ω - X t₀ ω)| < ε := by
    intro t ht ε hε
    obtain ⟨s, hsC, hdist⟩ := happrox t ht ε hε
    refine ⟨s, Set.mem_insert_of_mem t₀ hsC, ?_⟩
    simpa [sub_sub_sub_cancel_right] using hdist
  obtain ⟨_, hsSup_eq⟩ := bddAbove_and_sSup_eq_of_approx hC'T ⟨t₀, Set.mem_insert t₀ C⟩
    happrox' hbdd_C'
  have hnonneg_C' : 0 ≤ sSup ((fun t ↦ X t ω - X t₀ ω) '' insert t₀ C) := by
    have h0 := le_csSup hbdd_C' ⟨t₀, Set.mem_insert t₀ C, rfl⟩
    simpa using h0
  have hval_eq : sSup ((fun t ↦ X t ω - X t₀ ω) '' insert t₀ C) =
      sSup (Set.range fun n ↦ M n ω) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ ⟨t₀, Set.mem_insert t₀ C⟩) ?_
      rintro _ ⟨s, hsC', rfl⟩
      rw [← hu_range] at hsC'
      rcases hsC' with ⟨k, rfl⟩
      have hle : X (u k) ω - X t₀ ω ≤ M k ω :=
        Finset.le_sup' (f := fun t ↦ X t ω - X t₀ ω)
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)
      exact hle.trans (le_csSup hbdd_M ⟨k, rfl⟩)
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      refine Finset.sup'_le (hS_ne n) _ fun s hs ↦ ?_
      rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩
      exact le_csSup hbdd_C' ⟨u k, hu_range ▸ Set.mem_range_self k, rfl⟩
  have hoff : ENNReal.ofReal (sSup (Set.range fun n ↦ M n ω)) = G ω := by
    refine le_antisymm ?_ ?_
    · rw [ENNReal.ofReal_le_iff_le_toReal hlt.ne]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
        (le_iSup (fun k ↦ ENNReal.ofReal (M k ω)) n)
    · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd_M ⟨n, rfl⟩)
  refine ⟨hbdd_M, hsSup_eq ▸ hnonneg_C', hsSup_eq.trans hval_eq, ?_⟩
  rw [hsSup_eq, hval_eq]
  exact hoff

/-- **Dudley's Metric Entropy Integral Bound for Separable Sub-Gaussian-Increment Processes**:
let $(X_t)_{t \in T}$ be a sub-Gaussian increment process with parameter $\sigma \ge 0$ on a subset
$T$ of diameter $\le D$ ($D \ge 0$) with basepoint $t_0 \in T$, separable on $T$, with finite
covering numbers and integrable Dudley integrand on $(0, D]$. Then $\sup_{t \in T} (X_t - X_{t_0})$
is almost surely finite, $\mu$-integrable, and satisfies
$\mathbb{E}[\sup_{t \in T} (X_t - X_{t_0})] \le 24 \sigma \int_0^D \sqrt{\log N(T, \varepsilon)}
\, d\varepsilon$. -/
theorem dudley_entropy_integral_le {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {T : Set Z}
    (hsep : IsSeparableOn X T μ) {t₀ : Z} (ht₀ : t₀ ∈ T) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ T, ∀ t ∈ T, dist s t ≤ D)
    (hcov : ∀ ε : ℝ≥0, 0 < ε → Metric.coveringNumber ε T ≠ ⊤)
    (hint : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) T).toNat : ℝ)))
      (Set.Ioc 0 D)) :
    Integrable (fun ω ↦ sSup ((fun t ↦ X t ω - X t₀ ω) '' T)) μ ∧
      ∫ ω, sSup ((fun t ↦ X t ω - X t₀ ω) '' T) ∂μ ≤
        24 * (σ : ℝ) * dudleyEntropyIntegral D T := by
  obtain ⟨S, hS_ne, _, _, _, hM_meas, hG_linteg, hae⟩ :=
    exists_separable_exhaustion hX hsep ht₀ hD hdiam hcov hint
  let G : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n, ENNReal.ofReal ((S n).sup' (hS_ne n) (fun t ↦ X t ω - X t₀ ω))
  have hG_meas : Measurable G := Measurable.iSup fun n ↦ (hM_meas n).ennreal_ofReal
  have hG_ne_top : ∫⁻ ω, G ω ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG_linteg
  have hG_ae_lt : ∀ᵐ ω ∂μ, G ω < ⊤ := ae_lt_top hG_meas hG_ne_top
  have hae_toReal : (fun ω ↦ (G ω).toReal) =ᵐ[μ]
      fun ω ↦ sSup ((fun t ↦ X t ω - X t₀ ω) '' T) := by
    filter_upwards [hae] with ω ⟨_, hnn, _, hoff⟩
    dsimp only [G]
    rw [← hoff, ENNReal.toReal_ofReal hnn]
  have hG_int : Integrable (fun ω ↦ (G ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hG_meas.aemeasurable hG_ne_top
  have hB_nn : 0 ≤ 24 * (σ : ℝ) * dudleyEntropyIntegral D T :=
    mul_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg σ)) (dudleyEntropyIntegral_nonneg D T)
  refine ⟨hG_int.congr hae_toReal, ?_⟩
  rw [← integral_congr_ae hae_toReal, integral_toReal hG_meas.aemeasurable hG_ae_lt]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_linteg).trans_eq
    (ENNReal.toReal_ofReal hB_nn)

end SeparabilityAndExpectation

/-! ### 3. High-Probability Dudley Chaining Tail Bounds -/

section HighProbTail

private lemma sum_nat_succ_div_two_pow_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1) / (2 : ℝ) ^ k ≤ 3 := by
  have hclosed : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2 : ℝ) ^ k = 3 - ((n : ℝ) + 3) / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
      push_cast
      rw [pow_succ]
      ring
  rw [hclosed K]
  have hnonneg : 0 ≤ ((K : ℝ) + 3) / (2 : ℝ) ^ K := by positivity
  linarith

private lemma sqrt_two_mul_nat_le_succ (k : ℕ) : √(2 * (k : ℝ)) ≤ (k : ℝ) + 1 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith

private lemma geometric_sum_Icc_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, r ^ k ≤ 2 * r := by
  have h1 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ 2 * r * (1 - (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hpow : r ^ (m + 1) ≤ r * (1 / 2 : ℝ) ^ m := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr1 m) hr0
      have hstep : 2 * r * (1 - (1 / 2 : ℝ) ^ m) + r * (1 / 2 : ℝ) ^ m =
          2 * r * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
        rw [pow_succ]
        ring
      linarith
  have h2 := h1 K
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  nlinarith

private lemma two_mul_exp_neg_half_sq_ge_one {u : ℝ} (hu : u ≤ 1) (hu0 : 0 ≤ u) :
    1 ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    nlinarith [Real.exp_pos (1 / 2)]
  have hu2 : u ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have hexp_le : Real.exp (u ^ 2 / 2) ≤ 2 :=
    (Real.exp_le_exp.mpr hu2).trans hhalf
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg]
  have hdiv : 1 ≤ 2 / Real.exp (u ^ 2 / 2) := (one_le_div hpos).mpr hexp_le
  simpa [div_eq_mul_inv] using hdiv

private lemma dyadic_sum_le_two_mul_dudleyEntropyIntegral {Z : Type*} [PseudoMetricSpace Z]
    {S : Finset Z} {D : ℝ} (hD : 0 < D) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) *
        √(Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) (S : Set Z)).toNat : ℝ)) ≤
      2 * dudleyEntropyIntegral D (S : Set Z) := by
  let g : ℝ → ℝ := fun ε ↦
    √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (S : Set Z)).toNat : ℝ))
  have hint : IntegrableOn g (Set.Ioc 0 D) :=
    integrableOn_dudleyEntropyIntegrand_of_finite S.finite_toSet D
  have hanti : Antitone g := by
    intro a b hab
    have hnn : Real.toNNReal a ≤ Real.toNNReal b := Real.toNNReal_le_toNNReal hab
    have hcov_le := Metric.coveringNumber_anti hnn (A := (S : Set Z))
    have hne_top : Metric.coveringNumber (Real.toNNReal a) (S : Set Z) ≠ ⊤ :=
      ne_top_of_le_ne_top (Set.Finite.encard_lt_top S.finite_toSet).ne
        (Metric.coveringNumber_le_encard_self _)
    exact sqrt_log_nat_mono (ENat.toNat_le_toNat hcov_le hne_top)
  have hstep : ∀ k ∈ Finset.Icc 1 K,
      (D / 2 ^ (k + 1)) * g (D / 2 ^ k) ≤ ∫ ε in Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k), g ε := by
    intro k _
    have hlt : D / 2 ^ (k + 1) ≤ D / 2 ^ k :=
      div_le_div_of_nonneg_left hD.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
    have hsub : Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k) ⊆ Set.Ioc 0 D := by
      intro x hx
      refine ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ?_⟩
      exact div_le_self hD.le (one_le_pow₀ (by norm_num))
    have hconst : ∫ _ in Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k), g (D / 2 ^ k) ≤
        ∫ ε in Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k), g ε :=
      setIntegral_mono_on (integrableOn_const (by simp))
        (hint.mono_set hsub) measurableSet_Ioc fun x hx ↦ hanti hx.2
    refine le_trans ?_ hconst
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlt), smul_eq_mul]
    have hdiff : D / 2 ^ k - D / 2 ^ (k + 1) = D / 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hdiff]
  have hdisj : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, ∫ ε in Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k), g ε =
        ∫ ε in Set.Ioc (D / 2 ^ (n + 1)) (D / 2), g ε := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_add, pow_one,
        Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
      have h1 : D / 2 ^ (m + 2) ≤ D / 2 ^ (m + 1) :=
        div_le_div_of_nonneg_left hD.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
      have h2 : D / 2 ^ (m + 1) ≤ D / 2 := by
        have hp : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using div_le_div_of_nonneg_left hD.le (by positivity) hp
      have hsub1 : Set.Ioc (D / 2 ^ (m + 2)) (D / 2 ^ (m + 1)) ⊆ Set.Ioc 0 D := fun x hx ↦
        ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans (h2.trans (half_le_self hD.le))⟩
      have hsub2 : Set.Ioc (D / 2 ^ (m + 1)) (D / 2) ⊆ Set.Ioc 0 D := fun x hx ↦
        ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans (half_le_self hD.le)⟩
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set hsub1) (hint.mono_set hsub2), Set.Ioc_union_Ioc_eq_Ioc h1 h2]
  have hsub_K : Set.Ioc (D / 2 ^ (K + 1)) (D / 2) ⊆ Set.Ioc 0 D := fun x hx ↦
    ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans (half_le_self hD.le)⟩
  have hsum_half : ∑ k ∈ Finset.Icc 1 K, (D / 2 ^ (k + 1)) * g (D / 2 ^ k) ≤
      dudleyEntropyIntegral D (S : Set Z) := by
    calc
      ∑ k ∈ Finset.Icc 1 K, (D / 2 ^ (k + 1)) * g (D / 2 ^ k)
        ≤ ∑ k ∈ Finset.Icc 1 K, ∫ ε in Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k), g ε :=
          Finset.sum_le_sum hstep
      _ = ∫ ε in Set.Ioc (D / 2 ^ (K + 1)) (D / 2), g ε := hdisj K
      _ ≤ ∫ ε in Set.Ioc 0 D, g ε :=
          setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hsub_K.eventuallySubset
      _ = dudleyEntropyIntegral D (S : Set Z) := (dudleyEntropyIntegral_def D (S : Set Z)).symm
  have hdouble : ∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k) =
      2 * ∑ k ∈ Finset.Icc 1 K, (D / 2 ^ (k + 1)) * g (D / 2 ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hdouble]
  exact mul_le_mul_of_nonneg_left hsum_half zero_le_two

private lemma exists_dyadic_nets_local {Z : Type*} [PseudoMetricSpace Z]
    {S : Finset Z} (hS : S.Nonempty) {t₀ : Z} (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D) :
    ∃ (P : ℕ → Finset (Z × Z)) (proj : ℕ → Z → Z),
      (∀ t, proj 0 t = t₀) ∧
      (∀ k, ∀ t ∈ S, proj k t ∈ S ∧ dist t (proj k t) ≤ D / 2 ^ k) ∧
      (∀ k, ∀ t ∈ S, (proj k t, proj (k - 1) t) ∈ P k) ∧
      (∀ k, 1 ≤ k → ∀ p ∈ P k, dist p.1 p.2 ≤ 3 * (D / 2 ^ k)) ∧
      (∀ k, (P k).Nonempty) ∧
      (∀ k, 1 ≤ k → (P k).card ≤
        ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) (S : Set Z)).toNat) ^ 2) := by
  classical
  have hcov_ne : ∀ k : ℕ, Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) (S : Set Z) ≠ ⊤ :=
    fun k ↦ ne_top_of_le_ne_top (Set.Finite.encard_lt_top S.finite_toSet).ne
      (Metric.coveringNumber_le_encard_self _)
  let N : ℕ → Finset Z := fun k ↦
    if k = 0 then {t₀}
    else (Metric.finite_minimalCover (ε := Real.toNNReal (D / 2 ^ k)) (A := (S : Set Z))).toFinset
  have hN_sub : ∀ k, (N k : Set Z) ⊆ (S : Set Z) := fun k ↦ by
    dsimp [N]
    split_ifs
    · simpa using ht₀
    · simpa using Metric.minimalCover_subset
  have hN_card : ∀ k, 1 ≤ k →
      (N k).card = (Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) (S : Set Z)).toNat := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    dsimp [N]
    simp only [hk0, ↓reduceIte]
    have henc := Metric.encard_minimalCover (hcov_ne k)
    exact ENat.natCast_inj.mp (by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, henc,
        ENat.natCast_toNat (hcov_ne k)])
  have hN_cover : ∀ k, ∀ t ∈ S, ∃ c ∈ N k, dist t c ≤ D / 2 ^ k := by
    intro k t ht
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨t₀, by simp [N], by simpa using hdiam t ht t₀ ht₀⟩
    · have hcov := Metric.isCover_minimalCover (hcov_ne k)
      obtain ⟨c, hc_mem, hc_edist⟩ := hcov (Finset.mem_coe.mpr ht)
      refine ⟨c, ?_, ?_⟩
      · dsimp [N]
        simp only [hk0, ↓reduceIte, Set.Finite.mem_toFinset]
        exact hc_mem
      · have hc_edist' : edist t c ≤ Real.toNNReal (D / 2 ^ k) := hc_edist
        rw [edist_dist] at hc_edist'
        have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top hc_edist'
        have hdk_nn : 0 ≤ D / 2 ^ k := by positivity
        simpa [ENNReal.toReal_ofReal dist_nonneg, Real.coe_toNNReal _ hdk_nn] using h1
  let proj : ℕ → Z → Z := fun k t ↦
    if ht : t ∈ S then
      if k = 0 then t₀ else Classical.choose (hN_cover k t ht)
    else t₀
  have hproj0 : ∀ t, proj 0 t = t₀ := fun t ↦ by dsimp [proj]; split_ifs <;> rfl
  have hproj_mem_N : ∀ k, ∀ t ∈ S, proj k t ∈ N k := fun k t ht ↦ by
    dsimp [proj]
    simp only [ht, ↓reduceDIte]
    split_ifs with hk0
    · subst hk0; simp [N]
    · exact (Classical.choose_spec (hN_cover k t ht)).1
  have hproj_dist : ∀ k, ∀ t ∈ S, dist t (proj k t) ≤ D / 2 ^ k := fun k t ht ↦ by
    dsimp [proj]
    simp only [ht, ↓reduceDIte]
    split_ifs with hk0
    · subst hk0; simpa using hdiam t ht t₀ ht₀
    · exact (Classical.choose_spec (hN_cover k t ht)).2
  let P : ℕ → Finset (Z × Z) := fun k ↦ S.image fun t ↦ (proj k t, proj (k - 1) t)
  refine ⟨P, proj, hproj0,
    fun k t ht ↦ ⟨Finset.mem_coe.mp (hN_sub k (hproj_mem_N k t ht)), hproj_dist k t ht⟩,
    fun k t ht ↦ Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_, fun k ↦ hS.image _, ?_⟩
  · intro k hk p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    have h1 := hproj_dist k t ht
    have h2 := hproj_dist (k - 1) t ht
    have hpow : D / 2 ^ (k - 1) = 2 * (D / 2 ^ k) := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    calc
      dist (proj k t) (proj (k - 1) t) ≤ dist (proj k t) t + dist t (proj (k - 1) t) :=
        dist_triangle _ _ _
      _ = dist t (proj k t) + dist t (proj (k - 1) t) := by rw [dist_comm (proj k t) t]
      _ ≤ D / 2 ^ k + D / 2 ^ (k - 1) := add_le_add h1 h2
      _ = 3 * (D / 2 ^ k) := by rw [hpow]; ring
  · intro k hk
    have hsub : P k ⊆ N k ×ˢ N (k - 1) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      exact Finset.mem_product.mpr ⟨hproj_mem_N k t ht, hproj_mem_N (k - 1) t ht⟩
    have hprev_le : (N (k - 1)).card ≤ (N k).card := by
      by_cases hk1 : k = 1
      · subst hk1
        have hpos : 0 < Metric.coveringNumber (Real.toNNReal (D / 2 ^ 1)) (S : Set Z) :=
          Metric.coveringNumber_pos_iff.mpr (Finset.coe_nonempty.mpr hS)
        rw [hN_card 1 le_rfl]
        have h1 : 1 ≤ (Metric.coveringNumber (Real.toNNReal (D / 2 ^ 1)) (S : Set Z)).toNat := by
          have := (ENat.natCast_toNat (hcov_ne 1)).symm ▸ hpos
          exact_mod_cast this
        simpa [N] using h1
      · have hk_prev : 1 ≤ k - 1 := by omega
        rw [hN_card (k - 1) hk_prev, hN_card k hk]
        refine ENat.toNat_le_toNat (Metric.coveringNumber_anti ?_) (hcov_ne k)
        refine Real.toNNReal_le_toNNReal ?_
        exact div_le_div_of_nonneg_left hD.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
    calc
      (P k).card ≤ (N k ×ˢ N (k - 1)).card := Finset.card_le_card hsub
      _ = (N k).card * (N (k - 1)).card := Finset.card_product _ _
      _ ≤ (N k).card * (N k).card := Nat.mul_le_mul_left _ hprev_le
      _ = ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) (S : Set Z)).toNat) ^ 2 := by
        rw [hN_card k hk, sq]

private lemma telescope_sum_local {Z Ω : Type*} (X : Z → Ω → ℝ) (proj : ℕ → Z → Z)
    (t : Z) (ω : Ω) :
    ∀ K : ℕ, X t ω - X (proj 0 t) ω =
      (∑ k ∈ Finset.Icc 1 K, (X (proj k t) ω - X (proj (k - 1) t) ω)) +
        (X t ω - X (proj K t) ω) := by
  intro K
  induction K with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.add_sub_cancel]
    linarith

/-- **Finite-Index High-Probability Dudley Chaining Tail Bound**:
for a sub-Gaussian increment process $(X_t)$ with parameter $\sigma \ge 0$ on a nonempty finite
subset $S$ of diameter $\le D$ ($D \ge 0$), basepoint $t_0 \in S$, and every $u \ge 0$,
$\mu^{\mathrm{real}}\{\max_{t \in S} (X_t - X_{t_0}) > 12 \sigma \mathcal{J}(D, S) + 9 \sigma D u\}
\le 2 \exp(-u^2 / 2)$. -/
theorem dudley_highProb_tail_finset_le {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {S : Finset Z} (hS : S.Nonempty)
    {t₀ : Z} (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | 12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set Z) + 9 * (σ : ℝ) * D * u <
        S.sup' hS (fun t ↦ X t ω - X t₀ ω)} ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  classical
  by_cases hu1 : u ≤ 1
  · have hle1 : μ.real {ω | 12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set Z) +
        9 * (σ : ℝ) * D * u < S.sup' hS (fun t ↦ X t ω - X t₀ ω)} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact hle1.trans (two_mul_exp_neg_half_sq_ge_one hu1 hu)
  push Not at hu1
  rcases eq_zero_or_pos σ with rfl | hσ_pos
  · have hae : ∀ᵐ ω ∂μ, S.sup' hS (fun t ↦ X t ω - X t₀ ω) = 0 := by
      have hall : ∀ᵐ ω ∂μ, ∀ t ∈ S, X t ω - X t₀ ω = 0 :=
        (ae_ball_iff S.countable_toSet).mpr fun t _ ↦ by
          have h0 : HasSubgaussianMGF (fun ω ↦ X t ω - X t₀ ω) 0 μ := by
            simpa using hX.hasSubgaussianMGF_sub t t₀
          exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero
      filter_upwards [hall] with ω hω
      obtain ⟨t, ht, heq⟩ := S.exists_mem_eq_sup' hS (fun s ↦ X s ω - X t₀ ω)
      rw [heq, hω t ht]
    have hnull : μ {ω | 12 * ((0 : ℝ≥0) : ℝ) * dudleyEntropyIntegral D (S : Set Z) +
        9 * ((0 : ℝ≥0) : ℝ) * D * u < S.sup' hS (fun t ↦ X t ω - X t₀ ω)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · have hae : ∀ᵐ ω ∂μ, S.sup' hS (fun t ↦ X t ω - X t₀ ω) = 0 := by
      have hall : ∀ᵐ ω ∂μ, ∀ t ∈ S, X t ω - X t₀ ω = 0 :=
        (ae_ball_iff S.countable_toSet).mpr fun t ht ↦ by
          have hd0 : nndist t t₀ = 0 := by
            ext
            exact le_antisymm (hdiam t ht t₀ ht₀) dist_nonneg
          have h0 : HasSubgaussianMGF (fun ω ↦ X t ω - X t₀ ω) 0 μ := by
            simpa [hd0] using hX.hasSubgaussianMGF_sub t t₀
          exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero
      filter_upwards [hall] with ω hω
      obtain ⟨t, ht, heq⟩ := S.exists_mem_eq_sup' hS (fun s ↦ X s ω - X t₀ ω)
      rw [heq, hω t ht]
    have hnull : μ {ω | 12 * (σ : ℝ) * dudleyEntropyIntegral 0 (S : Set Z) +
        9 * (σ : ℝ) * 0 * u < S.sup' hS (fun t ↦ X t ω - X t₀ ω)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  let Dpos : Finset ℝ := ((S ×ˢ S).image fun p ↦ dist p.1 p.2).filter (0 < ·)
  by_cases hDpos : Dpos.Nonempty
  · let δ : ℝ := Dpos.min' hDpos
    have hδ_pos : 0 < δ := (Finset.mem_filter.mp (Finset.min'_mem Dpos hDpos)).2
    have htend : Filter.Tendsto (fun K : ℕ ↦ D * (1 / 2 : ℝ) ^ K) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul D
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    have hDK_lt : D / (2 : ℝ) ^ K < δ := by
      simpa [div_eq_mul_inv, one_div, inv_pow] using hK
    obtain ⟨P, proj, hproj0, hproj_mem_dist, hproj_mem_P, hlink, hP_ne, hP_card⟩ :=
      exists_dyadic_nets_local hS ht₀ hD_pos hdiam
    have hae_rem : ∀ᵐ ω ∂μ, ∀ t ∈ S, X t ω - X (proj K t) ω = 0 := by
      refine (ae_ball_iff S.countable_toSet).mpr fun t ht ↦ ?_
      have hdist_zero : dist t (proj K t) = 0 := by
        by_contra hne
        have hpos : 0 < dist t (proj K t) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
        have hmem_Dpos : dist t (proj K t) ∈ Dpos := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(t, proj K t),
            Finset.mem_product.mpr ⟨ht, (hproj_mem_dist K t ht).1⟩, rfl⟩, hpos⟩
        have hle_δ : δ ≤ dist t (proj K t) := Finset.min'_le Dpos _ hmem_Dpos
        linarith [(hproj_mem_dist K t ht).2]
      have hnn0 : nndist t (proj K t) = 0 := NNReal.coe_injective (by simpa using hdist_zero)
      have hsubg0 : HasSubgaussianMGF (fun ω ↦ X t ω - X (proj K t) ω) 0 μ := by
        simpa [hnn0] using hX.hasSubgaussianMGF_sub t (proj K t)
      exact hsubg0.ae_eq_zero_of_hasSubgaussianMGF_zero
    let c : ℕ → ℝ≥0 := fun k ↦ (σ * Real.toNNReal (3 * (D / 2 ^ k))) ^ 2
    have hc_pos : ∀ k, 0 < c k := fun k ↦ by
      dsimp [c]
      have h1 : (0 : ℝ≥0) < Real.toNNReal (3 * (D / 2 ^ k)) :=
        Real.toNNReal_pos.mpr (by positivity)
      exact pow_pos (mul_pos hσ_pos h1) 2
    let τ : ℕ → ℝ := fun k ↦
      √(2 * (c k : ℝ) * (Real.log ((P k).card : ℝ) + (k : ℝ) * u ^ 2))
    have hτ_sum_le : ∑ k ∈ Finset.Icc 1 K, τ k ≤
        12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set Z) + 9 * (σ : ℝ) * D * u := by
      have hterm : ∀ k ∈ Finset.Icc 1 K,
          τ k ≤ 6 * (σ : ℝ) * (D / 2 ^ k) *
            √(Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
              (S : Set Z)).toNat : ℝ)) +
            3 * (σ : ℝ) * D * u * (((k : ℝ) + 1) / (2 : ℝ) ^ k) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hP_pos : (1 : ℝ) ≤ ((P k).card : ℝ) := by exact_mod_cast (hP_ne k).card_pos
        have hlogP_nn : 0 ≤ Real.log ((P k).card : ℝ) := Real.log_nonneg hP_pos
        have hc_eq : (c k : ℝ) = (3 * (σ : ℝ) * (D / 2 ^ k)) ^ 2 := by
          dsimp [c]
          rw [max_eq_left (by positivity)]
          ring
        have hτ_eq : τ k = 3 * (σ : ℝ) * (D / 2 ^ k) *
            √(2 * Real.log ((P k).card : ℝ) + 2 * (k : ℝ) * u ^ 2) := by
          dsimp [τ]
          rw [hc_eq, show 2 * (3 * (σ : ℝ) * (D / 2 ^ k)) ^ 2 *
              (Real.log ((P k).card : ℝ) + (k : ℝ) * u ^ 2) =
              (3 * (σ : ℝ) * (D / 2 ^ k)) ^ 2 *
                (2 * Real.log ((P k).card : ℝ) + 2 * (k : ℝ) * u ^ 2) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        have hsqrt_add : √(2 * Real.log ((P k).card : ℝ) + 2 * (k : ℝ) * u ^ 2) ≤
            √(2 * Real.log ((P k).card : ℝ)) + √(2 * (k : ℝ) * u ^ 2) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.log ((P k).card : ℝ) by positivity),
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (k : ℝ) * u ^ 2 by positivity),
            Real.sqrt_nonneg (2 * Real.log ((P k).card : ℝ)),
            Real.sqrt_nonneg (2 * (k : ℝ) * u ^ 2)]
        have hpart1 : √(2 * Real.log ((P k).card : ℝ)) ≤
            2 * √(Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
              (S : Set Z)).toNat : ℝ)) := by
          have hcard_r : ((P k).card : ℝ) ≤
              (((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
                (S : Set Z)).toNat : ℝ)) ^ 2 := by
            exact_mod_cast hP_card k hk1
          have hlog_le : Real.log ((P k).card : ℝ) ≤
              2 * Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
                (S : Set Z)).toNat : ℝ) := by
            have := Real.log_le_log (by positivity) hcard_r
            rwa [Real.log_pow] at this
          calc
            √(2 * Real.log ((P k).card : ℝ))
              ≤ √(4 * Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
                  (S : Set Z)).toNat : ℝ)) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 * √(Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
                  (S : Set Z)).toNat : ℝ)) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
                Real.sqrt_sq zero_le_two]
        have hpart2 : √(2 * (k : ℝ) * u ^ 2) ≤ ((k : ℝ) + 1) * u := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu]
          exact mul_le_mul_of_nonneg_right (sqrt_two_mul_nat_le_succ k) hu
        calc
          τ k = 3 * (σ : ℝ) * (D / 2 ^ k) *
              √(2 * Real.log ((P k).card : ℝ) + 2 * (k : ℝ) * u ^ 2) := hτ_eq
          _ ≤ 3 * (σ : ℝ) * (D / 2 ^ k) *
              (2 * √(Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
                (S : Set Z)).toNat : ℝ)) + ((k : ℝ) + 1) * u) :=
            mul_le_mul_of_nonneg_left (hsqrt_add.trans (add_le_add hpart1 hpart2)) (by positivity)
          _ = 6 * (σ : ℝ) * (D / 2 ^ k) *
              √(Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
                (S : Set Z)).toNat : ℝ)) +
              3 * (σ : ℝ) * D * u * (((k : ℝ) + 1) / (2 : ℝ) ^ k) := by ring
      calc
        ∑ k ∈ Finset.Icc 1 K, τ k
          ≤ ∑ k ∈ Finset.Icc 1 K,
              (6 * (σ : ℝ) * (D / 2 ^ k) *
                √(Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
                  (S : Set Z)).toNat : ℝ)) +
                3 * (σ : ℝ) * D * u * (((k : ℝ) + 1) / (2 : ℝ) ^ k)) :=
            Finset.sum_le_sum hterm
        _ = 6 * (σ : ℝ) * (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) *
              √(Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
                (S : Set Z)).toNat : ℝ))) +
            3 * (σ : ℝ) * D * u * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
          rw [Finset.sum_add_distrib]
          simp_rw [mul_assoc, ← Finset.mul_sum]
        _ ≤ 6 * (σ : ℝ) * (2 * dudleyEntropyIntegral D (S : Set Z)) +
            3 * (σ : ℝ) * D * u * 3 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (dyadic_sum_le_two_mul_dudleyEntropyIntegral hD_pos K)
              (by positivity))
            (mul_le_mul_of_nonneg_left (sum_nat_succ_div_two_pow_le K) (by positivity))
        _ = 12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set Z) + 9 * (σ : ℝ) * D * u := by ring
    let E_good : Set Ω := {ω | ∀ t ∈ S, X t ω - X (proj K t) ω = 0}
    have hE_compl : μ E_goodᶜ = 0 := by
      rwa [ae_iff] at hae_rem
    have hsub_ev :
        {ω | 12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set Z) + 9 * (σ : ℝ) * D * u <
          S.sup' hS (fun t ↦ X t ω - X t₀ ω)} ⊆
        E_goodᶜ ∪ ⋃ k ∈ Finset.Icc 1 K,
          {ω | τ k ≤ (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)} := by
      intro ω hω
      by_cases hg : ω ∈ E_good
      · right
        by_contra hall
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and,
          not_le] at hall
        have hsup_le : S.sup' hS (fun t ↦ X t ω - X t₀ ω) ≤ ∑ k ∈ Finset.Icc 1 K, τ k := by
          refine Finset.sup'_le hS _ fun t ht ↦ ?_
          rw [← hproj0 t, telescope_sum_local X proj t ω K, hg t ht, add_zero]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact (Finset.le_sup' (f := fun p : Z × Z ↦ X p.1 ω - X p.2 ω)
            (hproj_mem_P k t ht)).trans (hall k hk).le
        have hω' : 12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set Z) + 9 * (σ : ℝ) * D * u <
            S.sup' hS (fun t ↦ X t ω - X t₀ ω) := hω
        linarith [hω', hτ_sum_le]
      · exact Or.inl hg
    have hstep_tail : ∀ k ∈ Finset.Icc 1 K,
        μ.real {ω | τ k ≤ (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)} ≤
          (Real.exp (-u ^ 2)) ^ k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hP_subg : ∀ p ∈ P k, HasSubgaussianMGF (fun ω ↦ X p.1 ω - X p.2 ω) (c k) μ := by
        intro p hp
        refine (hX.hasSubgaussianMGF_sub p.1 p.2).mono ?_
        dsimp [c]
        have hnd : nndist p.1 p.2 ≤ Real.toNNReal (3 * (D / 2 ^ k)) :=
          (Real.le_toNNReal_iff_coe_le (by positivity)).mpr
            (by simpa [coe_nndist] using hlink k hk1 p hp)
        gcongr
      have hP_pos : (0 : ℝ) < ((P k).card : ℝ) := by exact_mod_cast (hP_ne k).card_pos
      have hP_ge_one : (1 : ℝ) ≤ ((P k).card : ℝ) := by exact_mod_cast (hP_ne k).card_pos
      have hrad_nn : 0 ≤ 2 * (c k : ℝ) * (Real.log ((P k).card : ℝ) + (k : ℝ) * u ^ 2) :=
        mul_nonneg (mul_nonneg zero_le_two (NNReal.coe_nonneg _))
          (add_nonneg (Real.log_nonneg hP_ge_one) (by positivity))
      have hc_pos_r : (0 : ℝ) < (c k : ℝ) := by exact_mod_cast hc_pos k
      have hbound := measure_sup'_ge_le_of_hasSubgaussianMGF (hP_ne k) hP_subg (hc_pos k)
        (ε := τ k) (Real.sqrt_nonneg _)
      refine hbound.trans_eq ?_
      dsimp [τ]
      rw [Real.sq_sqrt hrad_nn]
      have harg : -(2 * (c k : ℝ) * (Real.log ((P k).card : ℝ) + (k : ℝ) * u ^ 2)) /
          (2 * (c k : ℝ)) = -(Real.log ((P k).card : ℝ)) + (k : ℝ) * (-u ^ 2) := by
        field_simp [hc_pos_r.ne']
        ring
      rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hP_pos, Real.exp_nat_mul]
      field_simp [hP_pos.ne']
    have hr_le : Real.exp (-u ^ 2) ≤ 1 / 2 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1 : (2 : ℝ) ≤ Real.exp (u ^ 2) :=
        he2.trans (Real.exp_le_exp.mpr (by nlinarith))
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num) h1
      simpa [one_div] using hinv
    have hfin_u : μ (E_goodᶜ ∪ ⋃ k ∈ Finset.Icc 1 K,
        {ω | τ k ≤ (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)}) ≠ ⊤ :=
      measure_ne_top μ _
    calc
      μ.real {ω | 12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set Z) + 9 * (σ : ℝ) * D * u <
          S.sup' hS (fun t ↦ X t ω - X t₀ ω)}
        ≤ μ.real (E_goodᶜ ∪ ⋃ k ∈ Finset.Icc 1 K,
            {ω | τ k ≤ (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)}) :=
          measureReal_mono hsub_ev hfin_u
      _ ≤ μ.real E_goodᶜ + μ.real (⋃ k ∈ Finset.Icc 1 K,
            {ω | τ k ≤ (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)}) :=
          measureReal_union_le _ _
      _ = μ.real (⋃ k ∈ Finset.Icc 1 K,
            {ω | τ k ≤ (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)}) := by
          simp [Measure.real, hE_compl]
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            μ.real {ω | τ k ≤ (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (Real.exp (-u ^ 2)) ^ k :=
          Finset.sum_le_sum hstep_tail
      _ ≤ 2 * Real.exp (-u ^ 2) :=
          geometric_sum_Icc_le_two_mul (Real.exp_pos _).le hr_le K
      _ ≤ 2 * Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) zero_le_two
  · have hae : ∀ᵐ ω ∂μ, S.sup' hS (fun t ↦ X t ω - X t₀ ω) = 0 := by
      have hall : ∀ᵐ ω ∂μ, ∀ t ∈ S, X t ω - X t₀ ω = 0 :=
        (ae_ball_iff S.countable_toSet).mpr fun t ht ↦ by
          have hd0 : dist t t₀ = 0 := by
            by_contra hne
            have hpos : 0 < dist t t₀ := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
            exact hDpos ⟨dist t t₀, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨(t, t₀), Finset.mem_product.mpr ⟨ht, ht₀⟩, rfl⟩, hpos⟩⟩
          have hnn0 : nndist t t₀ = 0 := NNReal.coe_injective (by simpa using hd0)
          have h0 : HasSubgaussianMGF (fun ω ↦ X t ω - X t₀ ω) 0 μ := by
            simpa [hnn0] using hX.hasSubgaussianMGF_sub t t₀
          exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero
      filter_upwards [hall] with ω hω
      obtain ⟨t, ht, heq⟩ := S.exists_mem_eq_sup' hS (fun s ↦ X s ω - X t₀ ω)
      rw [heq, hω t ht]
    have hthr_nn : 0 ≤ 12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set Z) + 9 * (σ : ℝ) * D * u :=
      add_nonneg (mul_nonneg (by positivity) (dudleyEntropyIntegral_nonneg D _)) (by positivity)
    have hnull : μ {ω | 12 * (σ : ℝ) * dudleyEntropyIntegral D (S : Set Z) +
        9 * (σ : ℝ) * D * u < S.sup' hS (fun t ↦ X t ω - X t₀ ω)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω
      simp only [hω, not_lt]
      exact hthr_nn
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity

/-- **High-Probability Dudley Chaining Tail Bound for Separable Sub-Gaussian-Increment Processes**:
for a separable sub-Gaussian increment process $(X_t)_{t \in T}$ with parameter $\sigma \ge 0$ on
a metric subset $T$ of diameter $\le D$ ($D \ge 0$), basepoint $t_0 \in T$, finite covering
numbers, integrable Dudley integrand on $(0, D]$, and every $u \ge 0$,
$\mu^{\mathrm{real}}\{\sup_{t \in T} (X_t - X_{t_0}) > 24 \sigma \mathcal{J}(D, T) + 9 \sigma D u\}
\le 2 \exp(-u^2 / 2)$. -/
theorem dudley_highProb_tail_le {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {T : Set Z}
    (hsep : IsSeparableOn X T μ) {t₀ : Z} (ht₀ : t₀ ∈ T) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ T, ∀ t ∈ T, dist s t ≤ D)
    (hcov : ∀ ε : ℝ≥0, 0 < ε → Metric.coveringNumber ε T ≠ ⊤)
    (hint : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) T).toNat : ℝ)))
      (Set.Ioc 0 D))
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | 24 * (σ : ℝ) * dudleyEntropyIntegral D T + 9 * (σ : ℝ) * D * u <
        sSup ((fun t ↦ X t ω - X t₀ ω) '' T)} ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  obtain ⟨S, hS_ne, ht₀_mem, hS_sub, hM_mono, _, _, hae⟩ :=
    exists_separable_exhaustion hX hsep ht₀ hD hdiam hcov hint
  let M : ℕ → Ω → ℝ := fun n ω ↦ (S n).sup' (hS_ne n) (fun t ↦ X t ω - X t₀ ω)
  let thr : ℝ := 24 * (σ : ℝ) * dudleyEntropyIntegral D T + 9 * (σ : ℝ) * D * u
  let A : ℕ → Set Ω := fun n ↦ {ω | thr < M n ω}
  have hA_mono : Monotone A := fun m n hmn ω hω ↦ lt_of_lt_of_le hω (hM_mono ω hmn)
  have hae_sub : ∀ᵐ ω ∂μ,
      ω ∈ {ω | thr < sSup ((fun t ↦ X t ω - X t₀ ω) '' T)} → ω ∈ ⋃ n, A n := by
    filter_upwards [hae] with ω ⟨hbdd_M, _, hsSup_eq, _⟩ hω
    have hlt_range : thr < sSup (Set.range fun n ↦ M n ω) := hsSup_eq ▸ hω
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff hbdd_M (Set.range_nonempty _)).mp hlt_range
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hAn_le : ∀ n, μ (A n) ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / 2)) := fun n ↦ by
    have h2 := dudleyEntropyIntegral_subset_le_two_mul (hS_sub n) (S n).finite_toSet hD hcov hint
    have hthr_le : 12 * (σ : ℝ) * dudleyEntropyIntegral D (S n : Set Z) + 9 * (σ : ℝ) * D * u ≤
        thr := by
      dsimp [thr]
      have h3 : 12 * (σ : ℝ) * dudleyEntropyIntegral D (S n : Set Z) ≤
          12 * (σ : ℝ) * (2 * dudleyEntropyIntegral D T) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hsub : A n ⊆ {ω | 12 * (σ : ℝ) * dudleyEntropyIntegral D (S n : Set Z) +
        9 * (σ : ℝ) * D * u < M n ω} := fun ω hω ↦ lt_of_le_of_lt hthr_le hω
    have htail := dudley_highProb_tail_finset_le hX (hS_ne n) (ht₀_mem n) hD
      (fun s hs t ht ↦ hdiam s (hS_sub n hs) t (hS_sub n ht)) hu
    have hreal : μ.real (A n) ≤ 2 * Real.exp (-u ^ 2 / 2) :=
      (measureReal_mono hsub (measure_ne_top μ _)).trans htail
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmeas_le : μ {ω | thr < sSup ((fun t ↦ X t ω - X t₀ ω) '' T)} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / 2)) := by
    calc
      μ {ω | thr < sSup ((fun t ↦ X t ω - X t₀ ω) '' T)}
        ≤ μ (⋃ n, A n) := measure_mono_ae hae_sub
      _ = ⨆ n, μ (A n) := hA_mono.measure_iUnion
      _ ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / 2)) := iSup_le hAn_le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end HighProbTail

/-! ### 4. Uniform Empirical-Process Deviation Bound for VC Classes -/

section VCEmpiricalProcess

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h := Real.log_le_log zero_lt_two h2
  rwa [Real.log_exp] at h

private lemma card_finsetTrace_sample_le {α : Type*} [DecidableEq α] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) {ℱ : Set (Set α)}
    (hvc : Statistics.VapnikChervonenkis.vcDim ℱ ≤ (d : ℕ∞)) (x : Fin n → α) :
    ((Statistics.VapnikChervonenkis.finsetTrace ℱ (Finset.univ.image x)).card : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  set X : Finset α := Finset.univ.image x
  have hX_le : X.card ≤ n := by
    simpa [X] using Finset.card_image_le (f := x) (s := (Finset.univ : Finset (Fin n)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hdX : d ≤ X.card
  · have h1 := Statistics.VapnikChervonenkis.sauer_shelah_rpow_le hvc hd hdX
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ d)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hX_le) (Real.exp_pos 1).le) hd_pos.le
  · push Not at hdX
    have h2pow : (Statistics.VapnikChervonenkis.finsetTrace ℱ X).card ≤ 2 ^ d :=
      (Statistics.VapnikChervonenkis.card_finsetTrace_le_two_pow ℱ X).trans
        (Nat.pow_le_pow_right (by norm_num) hdX.le)
    have hbase : (2 : ℝ) ≤ Real.exp 1 * (n : ℝ) / (d : ℝ) := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hdn_r : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdn)
      calc
        (2 : ℝ) ≤ Real.exp 1 * 1 := by linarith
        _ ≤ Real.exp 1 * ((n : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdn_r (Real.exp_pos 1).le
        _ = Real.exp 1 * (n : ℝ) / (d : ℝ) := by ring
    calc
      ((Statistics.VapnikChervonenkis.finsetTrace ℱ X).card : ℝ)
        ≤ (2 : ℝ) ^ d := by exact_mod_cast h2pow
      _ ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := pow_le_pow_left₀ zero_le_two hbase d

/-- **Vapnik–Chervonenkis Uniform Empirical-Process Deviation Bound**:
combining Sauer–Shelah–Perles with Rademacher symmetrization, for any countable measurable set
family $\mathcal{F}$ with $\mathrm{vc}(\mathcal{F}) \le d$ and $1 \le d \le n$,
$\mathbb{E}_{P^{\otimes n}}\bigl[\sup_{F \in \mathcal{F}} |\hat{P}_X(F) - P(F)|\bigr]
\le 4 \sqrt{(d \log(e n / d)) / n}$. -/
theorem vc_empirical_supremum_bound {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {ℱ : Set (Set α)} (hvc : Statistics.VapnikChervonenkis.vcDim ℱ ≤ (d : ℕ∞))
    (hcount : ℱ.Countable) (hmeas : ∀ F ∈ ℱ, MeasurableSet F) :
    ∫ x : Fin n → α,
        empiricalSupDiscrepancy P ((fun F : Set α ↦ F.indicator (1 : α → ℝ)) '' ℱ) x
      ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      4 * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le hd hdn
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let ℐ : Set (α → ℝ) := (fun F : Set α ↦ F.indicator (1 : α → ℝ)) '' ℱ
  have hℐ_count : ℐ.Countable := hcount.image _
  have hℐ_meas : ∀ f ∈ ℐ, Measurable f := by
    rintro _ ⟨F, hF, rfl⟩
    exact measurable_const.indicator (hmeas F hF)
  have hℐ_bdd : ∀ f ∈ ℐ, ∀ a : α, |f a| ≤ (1 : ℝ) := by
    rintro _ ⟨F, _, rfl⟩ a
    by_cases ha : a ∈ F <;> simp [Set.indicator, ha]
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P
    hℐ_count hℐ_meas zero_le_one hℐ_bdd
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · have hℐ_empty : ℐ = ∅ := Set.image_empty _
    rw [show ((fun F : Set α ↦ F.indicator (1 : α → ℝ)) '' (∅ : Set (Set α))) = ∅ from hℐ_empty]
    simp only [empiricalSupDiscrepancy_empty, integral_zero]
    positivity
  have hrad_pt : ∀ x : Fin n → α,
      absEmpiricalRademacherComplexity ℐ x ≤
        2 * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
    intro x
    let X : Finset α := Finset.univ.image x
    let vecOf : Finset α → (Fin n → ℝ) := fun T i ↦ if x i ∈ T then 1 else 0
    let S : Finset (Fin n → ℝ) := (Statistics.VapnikChervonenkis.finsetTrace ℱ X).image vecOf
    have htrace_ne : (Statistics.VapnikChervonenkis.finsetTrace ℱ X).Nonempty :=
      Statistics.VapnikChervonenkis.finsetTrace_nonempty_iff.mpr hℱ_ne
    have hS_ne : S.Nonempty := htrace_ne.image vecOf
    have hsub : (fun f : α → ℝ ↦ fun i : Fin n ↦ f (x i)) '' ℐ ⊆ (S : Set (Fin n → ℝ)) := by
      rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
      let T : Finset α := X.filter (· ∈ F)
      have hT_mem : T ∈ Statistics.VapnikChervonenkis.finsetTrace ℱ X := by
        refine Statistics.VapnikChervonenkis.mem_finsetTrace_iff.mpr
          ⟨Finset.filter_subset _ _, F, hF, ?_⟩
        ext a
        simp [T, and_comm]
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T, hT_mem, ?_⟩)
      ext i
      have hxi : x i ∈ X := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      by_cases hF' : x i ∈ F <;> simp [vecOf, T, hxi, hF', Set.indicator]
    have hS_bdd : ∀ v ∈ S, ∀ i : Fin n, |v i| ≤ (1 : ℝ) := by
      intro v hv i
      rcases Finset.mem_image.mp hv with ⟨T, _, rfl⟩
      by_cases hi : x i ∈ T <;> simp [vecOf, hi]
    have hmassart := absEmpiricalRademacherComplexity_le_of_eval_finset
      hS_ne hsub zero_le_one hS_bdd
    simp only [one_mul, Fintype.card_fin] at hmassart
    have hScard_le : (S.card : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d :=
      (Nat.cast_le.mpr Finset.card_image_le).trans (card_finsetTrace_sample_le hd hdn hvc x)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdn_ge : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdn)
    have hend_ge : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) / (d : ℝ) := by
      calc
        Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
        _ ≤ Real.exp 1 * ((n : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdn_ge (Real.exp_pos 1).le
        _ = Real.exp 1 * (n : ℝ) / (d : ℝ) := by ring
    have hlog_ge_one : 1 ≤ Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
      have h := Real.log_le_log (Real.exp_pos 1) hend_ge
      rwa [Real.log_exp] at h
    have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog_2S : Real.log (2 * (S.card : ℝ)) ≤
        2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
      have h1 : Real.log (2 * (S.card : ℝ)) ≤
          Real.log (2 * (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hScard_le zero_le_two)
      rw [Real.log_mul two_ne_zero (pow_ne_zero d (by positivity)), Real.log_pow] at h1
      have h2 : (1 : ℝ) ≤ (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by nlinarith
      linarith [log_two_le_one]
    refine hmassart.trans ?_
    calc
      √(2 * Real.log (2 * (S.card : ℝ)) / (n : ℝ))
        ≤ √(2 * (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ))) / (n : ℝ)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_2S zero_le_two) (Nat.cast_nonneg n))
      _ = √(4 * ((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ))) := by
          congr 1; ring
      _ = 2 * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq zero_le_two]
  have hpop : absPopulationRademacherComplexity (Fin n) P ℐ ≤
      2 * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
    rw [absPopulationRademacherComplexity_def]
    refine (integral_mono
      (integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) P
        hℐ_count hℐ_meas zero_le_one hℐ_bdd)
      (integrable_const _) hrad_pt).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  calc
    ∫ x : Fin n → α, empiricalSupDiscrepancy P ℐ x ∂Measure.pi (fun _ : Fin n ↦ P)
      ≤ 2 * absPopulationRademacherComplexity (Fin n) P ℐ := hsym
    _ ≤ 2 * (2 * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hpop zero_le_two
    _ = 4 * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by ring

/-- High-probability Gaussian tail bound companion to `vc_empirical_supremum_bound`:
for any countable measurable VC class $\mathcal{F}$ with $\mathrm{vc}(\mathcal{F}) \le d$,
$1 \le d \le n$, and $t \ge 0$,
$P^{\otimes n}\bigl(\sup_{F \in \mathcal{F}} |\hat{P}_X(F) - P(F)| \ge
4 \sqrt{(d \log(e n / d)) / n} + t\bigr) \le \exp(-2 n t^2)$. -/
theorem vc_empirical_supremum_tail_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {ℱ : Set (Set α)} (hvc : Statistics.VapnikChervonenkis.vcDim ℱ ≤ (d : ℕ∞))
    (hcount : ℱ.Countable) (hmeas : ∀ F ∈ ℱ, MeasurableSet F) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → α |
      4 * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) + t ≤
        empiricalSupDiscrepancy P ((fun F : Set α ↦ F.indicator (1 : α → ℝ)) '' ℱ) x} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hn_pos : 0 < n := lt_of_lt_of_le hd hdn
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let ℐ : Set (α → ℝ) := (fun F : Set α ↦ F.indicator (1 : α → ℝ)) '' ℱ
  have hmean := vc_empirical_supremum_bound P hd hdn hvc hcount hmeas
  have hℐ_meas : ∀ f ∈ ℐ, Measurable f := by
    rintro _ ⟨F, hF, rfl⟩
    exact measurable_const.indicator (hmeas F hF)
  have hℐ_int : ∀ f ∈ ℐ, Integrable f P := by
    rintro f ⟨F, hF, rfl⟩
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_const.indicator (hmeas F hF)).aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
    by_cases ha : a ∈ F <;> simp [Set.indicator, ha]
  have hℐ_osc : ∀ f ∈ ℐ, ∀ a b : α, |f a - f b| ≤ (1 : ℝ) := by
    rintro _ ⟨F, _, rfl⟩ a b
    by_cases ha : a ∈ F <;> by_cases hb : b ∈ F <;> simp [Set.indicator, ha, hb]
  have hsub : {x : Fin n → α |
      4 * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) + t ≤
        empiricalSupDiscrepancy P ℐ x} ⊆
      {x : Fin n → α | t ≤ empiricalSupDiscrepancy P ℐ x -
        ∫ y, empiricalSupDiscrepancy P ℐ y ∂Measure.pi (fun _ : Fin n ↦ P)} :=
    fun _ hx ↦ by dsimp at hx ⊢; linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  simpa using measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc (κ := Fin n) P
    (hcount.image _) hℐ_meas hℐ_int zero_lt_one hℐ_osc ht

/-- Non-vacuity and separation witness suite instantiating covering/packing duality, Euclidean unit
ball volumetric covering, separability of a non-degenerate Rademacher sub-Gaussian increment
process, and VC empirical-process deviation on rational half-rays. -/
theorem exists_nontrivial_dudley_vc_witnesses :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (Metric.coveringNumber (1 / 2 : ℝ≥0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ≥0∞) ≤ 25 ∧
      (∃ X : ℝ → ℝ → ℝ,
        IsSubgaussianIncrementProcess X 1 TauCeti.Probability.rademacherMeasure ∧
        IsSeparableOn X (Set.Icc (0 : ℝ) 1) TauCeti.Probability.rademacherMeasure) ∧
      (∃ ℱ : Set (Set ℝ),
        ℱ.Countable ∧
        (∀ F ∈ ℱ, MeasurableSet F) ∧
        Statistics.VapnikChervonenkis.vcDim ℱ ≤ 1) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · have h := euclideanBall_covering_le 2 (ε := (1 / 2 : ℝ≥0)) (by norm_num)
    refine h.trans_eq ?_
    have hdiv : (2 : ℝ≥0∞) / ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 4 := by
      rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ by simp [one_div], ENNReal.div_eq_inv_mul,
        inv_inv]
      norm_num
    rw [hdiv]
    norm_num
  · refine ⟨fun t ω ↦ t * ω, ?_, ?_⟩
    · refine isSubgaussianIncrementProcess_iff.mpr ⟨fun t ↦ measurable_const.mul measurable_id,
        fun t s ↦ ?_⟩
      have hsub := (hasSubgaussianMGF_id_rademacherMeasure.const_mul (t - s)).mono
        (c₂ := (1 * nndist t s) ^ 2) (by
          rw [← NNReal.coe_le_coe]
          simp only [one_mul, NNReal.coe_pow, coe_nndist, Real.dist_eq, sq_abs]
          change (t - s) ^ 2 * 1 ≤ (t - s) ^ 2
          linarith)
      exact hsub.congr (ae_of_all _ fun ω ↦ by dsimp only [id_eq]; ring)
    · exact isSeparableOn_of_ae_continuousOn
        (ae_of_all _ fun ω ↦ (continuous_id.mul continuous_const).continuousOn)
  · refine ⟨{S | ∃ q : ℚ, S = Set.Iic (q : ℝ)}, ?_, ?_, ?_⟩
    · have hsub : {S : Set ℝ | ∃ q : ℚ, S = Set.Iic (q : ℝ)} =
          Set.range (fun q : ℚ ↦ Set.Iic (q : ℝ)) := by
        ext S; simp [eq_comm]
      rw [hsub]
      exact Set.countable_range _
    · rintro _ ⟨q, rfl⟩
      exact measurableSet_Iic
    · have hsub : {S : Set ℝ | ∃ q : ℚ, S = Set.Iic (q : ℝ)} ⊆
          Statistics.VapnikChervonenkis.leftHalfRays := by
        rintro _ ⟨q, rfl⟩
        exact Statistics.VapnikChervonenkis.mem_leftHalfRays_iff.mpr ⟨(q : ℝ), rfl⟩
      exact (Statistics.VapnikChervonenkis.vcDim_mono hsub).trans
        Statistics.VapnikChervonenkis.vcDim_halfspaces_oneDim.le

end VCEmpiricalProcess

end Statistics.DudleyEntropy
