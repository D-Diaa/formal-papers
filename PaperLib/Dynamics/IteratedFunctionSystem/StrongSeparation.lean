module

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords
public import PaperLib.MeasureTheory.Geometric.CompactDimension
public import PaperLib.MeasureTheory.Geometric.PlanarSlicing
public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Topology.MetricSpace.ProductBoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.MeasureTheory.Geometric.PackingMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Strong Separation, Ahlfors Regularity, Exact Dimensionality, and Product Dimension

Metric-measure theory of contracting-similarity IFS on complete metric spaces under
`Dynamics.SatisfiesSSC` (`OpenSetCondition.StoppingWords` and signed ratios
$r_i \in (-1, 1) \setminus \{0\}$): (1) `Dynamics.ifsCodingMap` and `Dynamics.selfSimilarMeasure`
(uniqueness, support, stopping-word decomposition); (2) SSC cylinder geometry (uniform gap
$\delta > 0$, disjoint stopping cylinders, coding injectivity, ball--cylinder sandwich, exact
cylinder mass); (3) Falconer Theorem 9.3 (Ahlfors $s$-regularity, coincidence of all six fractal
dimensions, $0 < \mathcal{H}^s(K) < \infty$); (4) exact dimensionality via
`ProbabilityTheory.strong_law_ae`; (5) SSC-subsystem approximation, $\dim_{\mathrm{H}} =
\overline{\dim}_{\mathrm{B}}$, and product dimension $\dim_{\mathrm{H}}(K \times L)$; (6) Cantor
witnesses.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Dynamics

/-! ### Section 1: General Coding Map and Self-Similar Measures -/

section CodingMapAndSelfSimilarMeasure

variable {ι X : Type*}

/-- Absolute value of a word product equals the word product of absolute values. -/
theorem abs_wordProd (r : ι → ℝ) (w : Word ι) : |wordProd r w| = wordProd (fun i ↦ |r i|) w := by
  induction w with | nil => simp | cons i u ih => simp [wordProd_cons, abs_mul, ih]

/-- Distance scaling under word compositions with signed ratios $|r_i| \in (0, 1)$. -/
theorem dist_wordMap_of_isContractingSimilarity [MetricSpace X] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity |r i| (S i)) (w : Word ι) (x y : X) :
    dist (wordMap S w x) (wordMap S w y) = wordProd (fun i ↦ |r i|) w * dist x y := by
  induction w with | nil => simp | cons i u ih =>
    simp [wordMap_cons, wordProd_cons, (hsim i).dist_eq, ih, mul_assoc]

/-- Injectivity of finite-word compositions of contracting similarities on a metric space. -/
theorem injective_wordMap_of_isContractingSimilarity [MetricSpace X] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity |r i| (S i)) (w : Word ι) :
    Function.Injective (wordMap S w) := fun x y hxy ↦ dist_eq_zero.mp <|
  (mul_eq_zero.mp (by rw [← dist_wordMap_of_isContractingSimilarity hsim, hxy, dist_self]))
    |>.resolve_left (wordProd_pos (fun i ↦ (hsim i).pos) w).ne'

/-- Exact diameter scaling of bounded subsets under finite-word similarity compositions. -/
theorem diam_wordMap_image_of_isContractingSimilarity [MetricSpace X] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity |r i| (S i)) (w : Word ι) {K : Set X}
    (hK : Bornology.IsBounded K) :
    Metric.diam (wordMap S w '' K) = wordProd (fun i ↦ |r i|) w * Metric.diam K := by
  let ρ := wordProd (fun i ↦ |r i|) w; have hρ : 0 < ρ := wordProd_pos (fun i ↦ (hsim i).pos) w
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩; · simp
  have hL : LipschitzWith ⟨ρ, hρ.le⟩ (wordMap S w) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_wordMap_of_isContractingSimilarity hsim]; rfl
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (mul_nonneg hρ.le Metric.diam_nonneg)
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [dist_wordMap_of_isContractingSimilarity hsim]
        exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hK hx hy) hρ.le)) ?_
  rw [← le_div_iff₀' hρ]; refine Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg
    hρ.le) fun x hx y hy ↦ by
    rw [le_div_iff₀' hρ, ← dist_wordMap_of_isContractingSimilarity hsim]
    exact Metric.dist_le_diam_of_mem (hL.isBounded_image hK) (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy)

private lemma lipschitzWith_wordMap_of_isHyperbolic [PseudoMetricSpace X] {r₀ : ℝ≥0}
    {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S) (w : Word ι) :
    LipschitzWith (r₀ ^ w.length) (wordMap S w) := by
  induction w with | nil => simp [LipschitzWith.id] | cons i u ih =>
    simpa [wordMap_cons, List.length_cons, pow_succ'] using (hIFS.2 i).comp ih

private lemma mem_wordMap_image_of_seqRestrict [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S)
    {π : (ℕ → ι) → X} (hπ : IsCodingMap S (hIFS.attractor : Set X) π)
    (ω : ℕ → ι) {w : Word ι} (hseq : seqRestrict ω w.length = w) :
    π ω ∈ wordMap S w '' (hIFS.attractor : Set X) := by
  have hω := seqAppendWord_seqRestrict_seqShift ω w.length; rw [hseq] at hω
  exact (by rw [← hπ.map_seqAppendWord, hω] : π ω = wordMap S w (π (seqShift^[w.length] ω))) ▸
    mem_image_of_mem _ (hπ.mem_attractor _)

/-- General symbolic coding map $\pi_S(\omega) = \lim_{n \to \infty} S_{[\omega]_n}(x_0)$. -/
@[expose] noncomputable def ifsCodingMap [TopologicalSpace X] [Nonempty X] (S : ι → X → X)
    (ω : ℕ → ι) : X :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦ wordMap S (seqRestrict ω n) (Classical.arbitrary X)

/-- Definitional unfolding of `Dynamics.ifsCodingMap`. -/
lemma ifsCodingMap_def [TopologicalSpace X] [Nonempty X] (S : ι → X → X) (ω : ℕ → ι) :
    ifsCodingMap S ω = Filter.limUnder Filter.atTop
      fun n : ℕ ↦ wordMap S (seqRestrict ω n) (Classical.arbitrary X) := rfl

private lemma ifsCodingMap_eq_choose [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S)
    (x₀ : X) (ω : ℕ → ι) : Tendsto (fun n : ℕ ↦ wordMap S (seqRestrict ω n) x₀) atTop
      (𝓝 ((existsUnique_codingMap hIFS).choose ω)) := by
  let π := (existsUnique_codingMap hIFS).choose
  have hπ : IsCodingMap S (hIFS.attractor : Set X) π :=
    (existsUnique_codingMap hIFS).choose_spec.1
  obtain ⟨R, hR⟩ := hIFS.attractor.isCompact.isBounded.subset_closedBall x₀
  refine tendsto_iff_dist_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r₀.coe_nonneg
      (NNReal.coe_lt_one.mpr hIFS.lt_one)).mul_const R) (fun _ ↦ dist_nonneg) fun n ↦ ?_
  have hπ_eq : π ω = wordMap S (seqRestrict ω n) (π (seqShift^[n] ω)) :=
    (congrArg π (seqAppendWord_seqRestrict_seqShift ω n)).symm.trans
      (hπ.map_seqAppendWord (seqRestrict ω n) (seqShift^[n] ω))
  have hLip := lipschitzWith_wordMap_of_isHyperbolic hIFS (seqRestrict ω n)
  rw [length_seqRestrict] at hLip; change dist (wordMap S (seqRestrict ω n) x₀) (π ω) ≤ _
  rw [hπ_eq]; refine (hLip.dist_le_mul x₀ _).trans ?_
  rw [NNReal.coe_pow]; exact mul_le_mul_of_nonneg_left (dist_comm x₀ _ ▸ mem_closedBall.mp
    (hR (hπ.mem_attractor _))) (pow_nonneg r₀.coe_nonneg n)

/-- For every $x_0 \in X$, $S_{[\omega]_n}(x_0) \to \pi_S(\omega)$ as $n \to \infty$. -/
theorem tendsto_wordMap_ifsCodingMap [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S)
    (x₀ : X) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ wordMap S (seqRestrict ω n) x₀) atTop (𝓝 (ifsCodingMap S ω)) := by
  rw [show ifsCodingMap S ω = (existsUnique_codingMap hIFS).choose ω from ifsCodingMap_def S ω ▸
    (ifsCodingMap_eq_choose hIFS (Classical.arbitrary X) ω).limUnder_eq]
  exact ifsCodingMap_eq_choose hIFS x₀ ω

/-- Agreement between `Dynamics.ifsCodingMap S` and `Dynamics.existsUnique_codingMap`. -/
theorem isCodingMap_ifsCodingMap [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S) :
    IsCodingMap S (hIFS.attractor : Set X) (ifsCodingMap S) :=
  (funext fun ω ↦ ifsCodingMap_def S ω ▸ (ifsCodingMap_eq_choose hIFS (Classical.arbitrary X)
    ω).limUnder_eq : ifsCodingMap S = (existsUnique_codingMap hIFS).choose) ▸
    (existsUnique_codingMap hIFS).choose_spec.1

/-- Symbolic prepend equivariance: $\pi_S(i\omega) = S_i(\pi_S(\omega))$. -/
theorem ifsCodingMap_seqPrepend [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S)
    (i : ι) (ω : ℕ → ι) : ifsCodingMap S (seqPrepend i ω) = S i (ifsCodingMap S ω) :=
  (isCodingMap_ifsCodingMap hIFS).map_seqPrepend i ω

/-- Symbolic word equivariance: $\pi_S(w\omega) = S_w(\pi_S(\omega))$. -/
theorem ifsCodingMap_seqAppendWord [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι]
    [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S) (w : Word ι)
    (ω : ℕ → ι) : ifsCodingMap S (seqAppendWord w ω) = wordMap S w (ifsCodingMap S ω) :=
  (isCodingMap_ifsCodingMap hIFS).map_seqAppendWord w ω

/-- The range of `Dynamics.ifsCodingMap S` equals the Hutchinson--Barnsley attractor. -/
theorem range_ifsCodingMap_eq_attractor [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι]
    [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S) :
    Set.range (ifsCodingMap S) = (hIFS.attractor : Set X) :=
  (isCodingMap_ifsCodingMap hIFS).range_eq

private lemma exists_wordCylinder_dist_lt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S)
    (ω : ℕ → ι) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ τ ∈ PiNat.wordCylinder (seqRestrict ω N),
      dist (ifsCodingMap S τ) (ifsCodingMap S ω) < ε := by
  let D := Metric.diam (hIFS.attractor : Set X) + 1
  have hD : 0 < D := by positivity [Metric.diam_nonneg (s := (hIFS.attractor : Set X))]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hD) (NNReal.coe_lt_one.mpr hIFS.lt_one)
  refine ⟨N, fun τ hτ ↦ ?_⟩; have hπ := isCodingMap_ifsCodingMap hIFS
  have hseq : seqRestrict τ N = seqRestrict ω N := List.ext_getElem (by simp) fun k hk _ ↦ by
    rw [PiNat.mem_wordCylinder_iff] at hτ
    have hk' : k < N := by simpa using hk
    simpa [seqRestrict_getElem hk'] using hτ k (by simpa [length_seqRestrict] using hk')
  have h1 := Metric.dist_le_diam_of_mem
    (isCompact_ifsCell hIFS.continuous hIFS.attractor.isCompact _).isBounded
    (hseq ▸ hπ.mem_ifsCell_seqRestrict τ N) (hπ.mem_ifsCell_seqRestrict ω N)
  have h2 := diam_ifsCell_le hIFS hIFS.attractor.isCompact.isBounded (seqRestrict ω N)
  rw [length_seqRestrict] at h2
  calc dist (ifsCodingMap S τ) (ifsCodingMap S ω) ≤ (r₀ : ℝ) ^ N * Metric.diam _ := h1.trans h2
    _ ≤ (r₀ : ℝ) ^ N * D := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg r₀.coe_nonneg N)
    _ < (ε / D) * D := mul_lt_mul_of_pos_right hN hD
    _ = ε := div_mul_cancel₀ ε hD.ne'

/-- Continuity of `Dynamics.ifsCodingMap S` on $\mathbb{N} \to \iota$. -/
theorem continuous_ifsCodingMap [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S) :
    Continuous (ifsCodingMap S) := by
  rw [continuous_iff_continuousAt]; intro ω
  change Tendsto (ifsCodingMap S) (𝓝 ω) (𝓝 (ifsCodingMap S ω))
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_wordCylinder_dist_lt hIFS ω hε
  have hcyl : PiNat.wordCylinder (seqRestrict ω N) =
      (Finset.range N : Set ℕ).pi fun k ↦ {ω k} := by
    ext η; simp only [PiNat.mem_wordCylinder_iff, length_seqRestrict, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, mem_singleton_iff]
    exact ⟨fun h k hk ↦ (h k hk).trans (seqRestrict_getElem (ω := ω) (by simpa using hk)),
      fun h k hk ↦ (h k hk).trans (seqRestrict_getElem (ω := ω) (by simpa using hk)).symm⟩
  exact Eventually.mono ((hcyl ▸ isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦
    isOpen_discrete _).mem_nhds (by rw [PiNat.mem_wordCylinder_iff]; exact fun k hk ↦
      (seqRestrict_getElem (ω := ω) (by simpa using hk)).symm)) hN

/-- Measurability of `Dynamics.ifsCodingMap S` on the product measurable space. -/
theorem measurable_ifsCodingMap [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S) :
    Measurable (ifsCodingMap S) := by
  let _ : TopologicalSpace ι := ⊥; have _ : DiscreteTopology ι := ⟨rfl⟩
  have _ : OpensMeasurableSpace ι := ⟨fun _ _ ↦ MeasurableSet.of_discrete⟩
  exact (continuous_ifsCodingMap hIFS).measurable

/-- General self-similar Borel measure $\mu_{S, p} := (\pi_S)_* \mathbb{P}_p$. -/
@[expose] noncomputable def selfSimilarMeasure [TopologicalSpace X] [Nonempty X]
    [MeasurableSpace X] [Fintype ι] (S : ι → X → X) (p : ι → ℝ) : Measure X :=
  let _ : MeasurableSpace ι := ⊤; (bernoulliSymMeasure p).map (ifsCodingMap S)

/-- Definitional unfolding of `Dynamics.selfSimilarMeasure`. -/
lemma selfSimilarMeasure_def [TopologicalSpace X] [Nonempty X] [MeasurableSpace X]
    [Fintype ι] (S : ι → X → X) (p : ι → ℝ) : selfSimilarMeasure S p =
      let _ : MeasurableSpace ι := ⊤; (bernoulliSymMeasure p).map (ifsCodingMap S) := rfl

private lemma isProbabilityMeasure_discreteWeights' [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) :=
  ⟨by rw [finset_sum_measure_apply]; simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩

/-- `Dynamics.selfSimilarMeasure S p` is a probability measure ($p_i \ge 0$, $\sum_i p_i = 1$). -/
theorem isProbabilityMeasure_selfSimilarMeasure [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X}
    (hIFS : IsHyperbolicIFSWith r₀ S) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (selfSimilarMeasure S p) := by
  let _ : MeasurableSpace ι := ⊤; have _ := isProbabilityMeasure_discreteWeights' hp0 hp1
  rw [selfSimilarMeasure_def, Measure.isProbabilityMeasure_map_iff
    (measurable_ifsCodingMap hIFS).aemeasurable, bernoulliSymMeasure_def]; infer_instance

/-- `Dynamics.selfSimilarMeasure S p` assigns zero mass to the complement of the attractor. -/
theorem selfSimilarMeasure_attractor_compl [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι]
    {r₀ : ℝ≥0} {S : ι → X → X} (hIFS : IsHyperbolicIFSWith r₀ S) (p : ι → ℝ) :
    selfSimilarMeasure S p (hIFS.attractor : Set X)ᶜ = 0 := by
  let _ : MeasurableSpace ι := ⊤
  rw [selfSimilarMeasure_def, Measure.map_apply (measurable_ifsCodingMap hIFS)
    hIFS.attractor.isCompact.isClosed.measurableSet.compl, ← range_ifsCodingMap_eq_attractor hIFS,
    show ifsCodingMap S ⁻¹' (Set.range (ifsCodingMap S))ᶜ = ∅ by ext ω; simp, measure_empty]

/-- For positive weights $p_i > 0$, $\mathrm{supp}(\mu_{S, p})$ equals the attractor $K$. -/
theorem support_selfSimilarMeasure_eq_attractor [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X}
    (hIFS : IsHyperbolicIFSWith r₀ S) {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    (selfSimilarMeasure S p).support = (hIFS.attractor : Set X) := by
  let _ : MeasurableSpace ι := ⊤; let K : Set X := (hIFS.attractor : Set X)
  refine Subset.antisymm (fun x hx_sup ↦ by_contra fun hxK ↦ (Measure.notMem_support_iff_exists.mpr
    ⟨Kᶜ, hIFS.attractor.isCompact.isClosed.isOpen_compl.mem_nhds hxK,
      selfSimilarMeasure_attractor_compl hIFS p⟩) hx_sup) fun x hx ↦ ?_
  rw [Measure.support_eq_forall_isOpen]; intro U hUx hU
  rw [← range_ifsCodingMap_eq_attractor hIFS] at hx; rcases hx with ⟨ω, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (ifsCodingMap S ω) hUx
  obtain ⟨N, hN⟩ := exists_wordCylinder_dist_lt hIFS ω hε
  have hpos : 0 < bernoulliSymMeasure p (PiNat.wordCylinder (seqRestrict ω N)) := by
    rw [bernoulliSymMeasure_wordCylinder (fun i ↦ (hp0 i).le) hp1 _, ENNReal.ofReal_pos]
    exact wordProd_pos hp0 _
  rw [selfSimilarMeasure_def, Measure.map_apply (measurable_ifsCodingMap hIFS) hU.measurableSet]
  exact hpos.trans_le (measure_mono fun τ hτ ↦ hball (hN τ hτ))

/-- Self-similarity equation $\mu = \sum_{i \in \iota} p_i (S_i)_* \mu$. -/
theorem selfSimilarMeasure_eq_sum_map [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X}
    (hIFS : IsHyperbolicIFSWith r₀ S) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    selfSimilarMeasure S p =
      ∑ i : ι, ENNReal.ofReal (p i) • (selfSimilarMeasure S p).map (S i) := by
  let _ : MeasurableSpace ι := ⊤; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmeas := measurable_ifsCodingMap hIFS
  have h1 := bernoulliSymMeasure_eq_sum_wordsOfLength hp0 hp1 1
  rw [show ∀ f : Word ι → Measure (ℕ → ι), ∑ w ∈ wordsOfLengthFinset ι 1, f w = ∑ i : ι, f [i]
    from fun f ↦ Finset.sum_nbij (fun w : Word ι ↦ w.headD i₀) (fun _ _ ↦ Finset.mem_univ _)
      (fun w₁ hw₁ w₂ hw₂ h ↦ by
        simp only [Finset.mem_coe, mem_wordsOfLengthFinset_iff, List.length_eq_one_iff] at hw₁ hw₂
        rcases hw₁ with ⟨a, rfl⟩; rcases hw₂ with ⟨b, rfl⟩; exact congrArg List.singleton h)
      (fun i _ ↦ ⟨[i], Finset.mem_coe.mpr (mem_wordsOfLengthFinset_iff.mpr rfl), rfl⟩)
      (fun w hw ↦ by
        simp only [mem_wordsOfLengthFinset_iff, List.length_eq_one_iff] at hw
        rcases hw with ⟨a, rfl⟩; rfl)] at h1
  ext A hA; rw [selfSimilarMeasure_def, Measure.map_apply hmeas hA, finset_sum_measure_apply]
  have hev := congrArg (fun m : Measure (ℕ → ι) ↦ m (ifsCodingMap S ⁻¹' A)) h1
  rw [finset_sum_measure_apply] at hev; rw [hev]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf := (hIFS.continuous i).measurable; simp only [smul_apply, smul_eq_mul, wordProd_singleton]
  rw [Measure.map_apply (measurable_seqAppendWord [i]) (hmeas hA), Measure.map_apply hf hA,
    Measure.map_apply hmeas (hf hA), show seqAppendWord [i] ⁻¹' (ifsCodingMap S ⁻¹' A) =
      ifsCodingMap S ⁻¹' (S i ⁻¹' A) by ext ω; simp only [mem_preimage]; rw [show
        seqAppendWord [i] ω = seqPrepend i ω from rfl, ifsCodingMap_seqPrepend hIFS i ω]]

private lemma measure_eq_sum_wordsOfLength' [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] {S : ι → X → X} (hS : ∀ i, Continuous (S i))
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {ν : Measure X} (hν : ν = ∑ i : ι, ENNReal.ofReal (p i) • ν.map (S i)) (n : ℕ) :
    ν = ∑ w ∈ wordsOfLengthFinset ι n, ENNReal.ofReal (wordProd p w) • ν.map (wordMap S w) := by
  induction n with
  | zero =>
    rw [wordsOfLengthFinset_zero, Finset.sum_singleton, wordProd_nil, ENNReal.ofReal_one, one_smul]
    exact (congrArg (ν.map ·) (rfl : wordMap S ([] : Word ι) = id) |>.trans Measure.map_id).symm
  | succ n ih =>
    classical
    have himg : ((Finset.univ : Finset ι) ×ˢ wordsOfLengthFinset ι n).image (fun q ↦ q.1 :: q.2) =
        wordsOfLengthFinset ι (n + 1) := by
      ext w; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        mem_wordsOfLengthFinset_iff]
      exact ⟨by rintro ⟨⟨i, u⟩, hu, rfl⟩; simp [hu], fun hw ↦ by
        cases w with | nil => simp at hw | cons i u => exact ⟨⟨i, u⟩, Nat.succ.inj hw, rfl⟩⟩
    conv_lhs => rw [hν]
    rw [← himg, Finset.sum_image (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
      obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl), Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_lhs => rw [ih]
    ext A hA; have hi := (hS i).measurable
    rw [smul_apply, smul_eq_mul, Measure.map_apply hi hA, finset_sum_measure_apply,
      finset_sum_measure_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply (continuous_wordMap hS
      u).measurable (hi hA), Measure.map_apply (continuous_wordMap hS (i :: u)).measurable hA,
      wordProd_cons, ENNReal.ofReal_mul (hp0 i), mul_assoc,
      show wordMap S u ⁻¹' (S i ⁻¹' A) = wordMap S (i :: u) ⁻¹' A by ext x; simp [wordMap_cons]]

/-- **Uniqueness of the self-similar measure**: any Borel probability measure $\nu$ satisfying
$\nu = \sum_{i \in \iota} p_i (S_i)_* \nu$ coincides with `Dynamics.selfSimilarMeasure S p`. -/
theorem eq_selfSimilarMeasure_of_eq_sum_map [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X}
    (hIFS : IsHyperbolicIFSWith r₀ S) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : ν = ∑ i : ι, ENNReal.ofReal (p i) • ν.map (S i)) : ν = selfSimilarMeasure S p := by
  let μ := selfSimilarMeasure S p; have _ := isProbabilityMeasure_selfSimilarMeasure hIFS hp0 hp1
  have hμ_eq := selfSimilarMeasure_eq_sum_map hIFS hp0 hp1; let x₀ := Classical.arbitrary X
  have hint_eq : ∀ (f : X → ℝ) (L : ℝ≥0), LipschitzWith L f → (∀ x, |f x| ≤ 1) →
      ∫ x, f x ∂ν = ∫ x, f x ∂μ := fun f L hfL hfb ↦ by
    let b : ℕ → X → ℝ := fun n x ↦ min 2 ((L : ℝ) * (r₀ : ℝ) ^ n * dist x x₀)
    have hbm : ∀ n, Measurable (b n) := fun n ↦ (continuous_const.min
      (continuous_const.mul (continuous_id.dist continuous_const))).measurable
    have hb2 : ∀ n x, ‖b n x‖ ≤ 2 := fun n x ↦ (Real.norm_of_nonneg (le_min (by norm_num)
      (by positivity))).trans_le (min_le_left _ _)
    have htend : ∀ (m : Measure X) [IsProbabilityMeasure m],
        Tendsto (fun n ↦ ∫ x, b n x ∂m) atTop (𝓝 0) := fun m _ ↦ by
      rw [show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂m by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2) (fun n ↦
        (hbm n).aestronglyMeasurable) (integrable_const 2) (fun n ↦ Eventually.of_forall (hb2 n))
        (Eventually.of_forall fun x ↦ ?_)
      have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one r₀.coe_nonneg
        (NNReal.coe_lt_one.mpr hIFS.lt_one)).const_mul (L : ℝ)).mul_const (dist x x₀)
      rw [mul_zero, zero_mul] at ht; simpa [b, min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] using
        (tendsto_const_nhds (x := (2 : ℝ))).min ht
    have hpt : ∀ (m : Measure X) [IsProbabilityMeasure m] (n : ℕ) {w : Word ι},
        w ∈ wordsOfLengthFinset ι n →
        |∫ x, f (wordMap S w x) ∂m - f (wordMap S w x₀)| ≤ ∫ x, b n x ∂m := fun m _ n w hw ↦ by
      have hfw : Measurable (fun x ↦ f (wordMap S w x)) :=
        (hfL.continuous.comp (continuous_wordMap hIFS.continuous w)).measurable
      have h2 : ∀ a, |f (wordMap S w a) - f (wordMap S w x₀)| ≤ 2 := fun a ↦
        (abs_sub _ _).trans (by linarith [hfb (wordMap S w a), hfb (wordMap S w x₀)])
      rw [show ∫ x, f (wordMap S w x) ∂m - f (wordMap S w x₀) = ∫ x, (f (wordMap S w x) -
        f (wordMap S w x₀)) ∂m by rw [integral_sub (Integrable.of_bound hfw.aestronglyMeasurable 1
        (ae_of_all m fun x ↦ by simpa [Real.norm_eq_abs] using hfb _)) (integrable_const _),
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]]
      refine abs_integral_le_integral_abs.trans (integral_mono (Integrable.of_bound
        (hfw.sub measurable_const).aestronglyMeasurable 2 (ae_of_all m fun x ↦ by
          simpa [Real.norm_eq_abs] using h2 x)).abs (Integrable.of_bound
        (hbm n).aestronglyMeasurable 2 (ae_of_all m (hb2 n))) fun x ↦ le_min (h2 x) ?_)
      have hl := (lipschitzWith_wordMap_of_isHyperbolic hIFS w).dist_le_mul x x₀
      rw [NNReal.coe_pow, mem_wordsOfLengthFinset_iff.mp hw] at hl
      exact (by simpa [Real.dist_eq] using hfL.dist_le_mul (wordMap S w x) (wordMap S w x₀) :
        |f (wordMap S w x) - f (wordMap S w x₀)| ≤ (L : ℝ) * _).trans
        ((mul_le_mul_of_nonneg_left hl L.coe_nonneg).trans_eq (by ring))
    have hsplit : ∀ (m : Measure X) [IsProbabilityMeasure m] (n : ℕ),
        m = ∑ w ∈ wordsOfLengthFinset ι n, ENNReal.ofReal (wordProd p w) • m.map (wordMap S w) →
        ∫ x, f x ∂m = ∑ w ∈ wordsOfLengthFinset ι n, wordProd p w * ∫ x, f (wordMap S w x) ∂m :=
      fun m _ n hm ↦ by
        conv_lhs => rw [hm]
        rw [integral_finsetSum_measure fun w _ ↦ (Integrable.of_bound
          hfL.continuous.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
            simpa [Real.norm_eq_abs] using hfb x)).smul_measure ENNReal.ofReal_ne_top]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [integral_smul_measure, ENNReal.toReal_ofReal
          (wordProd_nonneg hp0 w), smul_eq_mul, integral_map (continuous_wordMap hIFS.continuous
          w).measurable.aemeasurable hfL.continuous.measurable.aestronglyMeasurable]
    refine sub_eq_zero.mp <| abs_nonpos_iff.mp <| le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [add_zero] using (htend ν).add (htend μ)) fun n ↦ ?_
    rw [hsplit ν n (measure_eq_sum_wordsOfLength' hIFS.continuous hp0 hν n), hsplit μ n
      (measure_eq_sum_wordsOfLength' hIFS.continuous hp0 hμ_eq n), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w hw ↦ ?_).trans_eq <| by
      rw [← Finset.sum_mul, sum_wordsOfLengthFinset_wordProd, hp1, one_pow, one_mul])
    rw [← mul_sub, abs_mul, abs_of_nonneg (wordProd_nonneg hp0 w)]
    exact mul_le_mul_of_nonneg_left ((abs_sub (∫ x, f (wordMap S w x) ∂ν - f (wordMap S w x₀))
      (∫ x, f (wordMap S w x) ∂μ - f (wordMap S w x₀))).trans_eq' (by ring) |>.trans
      (add_le_add (hpt ν n hw) (hpt μ n hw))) (wordProd_nonneg hp0 w)
  refine MeasureTheory.ext_of_generate_finite {F : Set X | IsClosed F}
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    (fun F hF ↦ ?_) (by simp)
  rcases F.eq_empty_or_nonempty with rfl | hF_ne; · simp
  let g : ℕ → X → ℝ := fun k x ↦ max 0 (1 - (k : ℝ) * Metric.infDist x F)
  have hg_lip : ∀ k : ℕ, LipschitzWith k (g k) := fun k ↦ (LipschitzWith.of_dist_le_mul
    (α := X) (β := ℝ) fun x y ↦ by
      rw [Real.dist_eq, show 1 - (k : ℝ) * Metric.infDist x F - (1 - (k : ℝ) * Metric.infDist y F)
        = -(k : ℝ) * (Metric.infDist x F - Metric.infDist y F) by ring, abs_mul, abs_neg,
        Nat.abs_cast, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using
        (Metric.lipschitz_infDist_pt F).dist_le_mul x y) (Nat.cast_nonneg k)).const_max 0
  have hg_bd : ∀ k x, |g k x| ≤ 1 := fun k x ↦ abs_le.mpr
    ⟨by linarith [le_max_left (0 : ℝ) (1 - (k : ℝ) * Metric.infDist x F)], max_le (by norm_num)
      (by linarith [mul_nonneg (Nat.cast_nonneg k) (Metric.infDist_nonneg (x := x) (s := F))])⟩
  have hg_int : ∀ (m : Measure X) [IsProbabilityMeasure m],
      Tendsto (fun k ↦ ∫ x, g k x ∂m) atTop (𝓝 (m.real F)) := fun m _ ↦ by
    rw [show m.real F = ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂m by
      simp [integral_indicator hF.measurableSet, Measure.real_def]]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun k ↦
      (hg_lip k).continuous.measurable.aestronglyMeasurable) (integrable_const 1) (fun k ↦
      Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd k x)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ F
    · rw [indicator_of_mem hx]; exact tendsto_const_nhds.congr fun k ↦ by
        simp [g, Metric.infDist_zero_of_mem hx]
    have hinf : 0 < Metric.infDist x F := lt_of_le_of_ne Metric.infDist_nonneg
      fun h0 ↦ hx ((hF.mem_iff_infDist_zero hF_ne).mpr h0.symm)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
    rw [indicator_of_notMem hx]; exact tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦
      max_eq_left <| by have := (div_lt_iff₀ hinf).mp (hN.trans_le (Nat.cast_le.mpr hk)); linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν F), ← ENNReal.ofReal_toReal (measure_ne_top μ F)]
  exact congrArg ENNReal.ofReal (tendsto_nhds_unique (hg_int ν) ((funext fun k ↦ hint_eq (g k) k
    (hg_lip k) (hg_bd k) : (fun k ↦ ∫ x, g k x ∂ν) = fun k ↦ ∫ x, g k x ∂μ) ▸ hg_int μ))

/-- Iterated stopping-word decomposition $\mu_{S, p} = \sum_{w \in \mathcal{W}(u)} p_w (S_w)_*
\mu_{S, p}$ for any positive contraction-scale profile $q_i \in (0, 1)$ and $u \in (0, 1]$. -/
theorem selfSimilarMeasure_eq_sum_stoppingWords [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {S : ι → X → X}
    (hIFS : IsHyperbolicIFSWith r₀ S) {q p : ι → ℝ} (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    selfSimilarMeasure S p = ∑ w ∈ stoppingWords q u,
      ENNReal.ofReal (wordProd p w) • (selfSimilarMeasure S p).map (wordMap S w) := by
  let μ := selfSimilarMeasure S p; have _ := isProbabilityMeasure_selfSimilarMeasure hIFS hp0 hp1
  have hμ_eq := selfSimilarMeasure_eq_sum_map hIFS hp0 hp1; ext A hA
  let F : Word ι → ℝ := fun w ↦ wordProd p w * (μ.map (wordMap S w)).real A
  have hstep : ∀ v : Word ι, ∑ i : ι, F (v ++ [i]) = F v := fun v ↦ by
    have hv := (continuous_wordMap hIFS.continuous v).measurable
    have hev := congrArg (fun m : Measure X ↦ m (wordMap S v ⁻¹' A)) hμ_eq
    rw [finset_sum_measure_apply, ← Measure.map_apply hv hA] at hev
    have hreal : (μ.map (wordMap S v)).real A =
        ∑ i : ι, p i * (μ.map (S i)).real (wordMap S v ⁻¹' A) := by
      rw [Measure.real_def, hev, ENNReal.toReal_sum fun i _ ↦ (by
        rw [smul_apply, smul_eq_mul]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 i)]; rfl
    dsimp [F]; rw [hreal, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [wordProd_append, wordProd_singleton, mul_assoc, Measure.real_def, Measure.real_def,
      Measure.map_apply (continuous_wordMap hIFS.continuous _).measurable hA,
      Measure.map_apply (hIFS.continuous i).measurable (hv hA), show wordMap S (v ++ [i]) ⁻¹' A =
        S i ⁻¹' (wordMap S v ⁻¹' A) by ext x; simp [wordMap_append]]
  have htel := sum_stoppingPrefixes_telescoping hq0 hq1 hu F
  simp only [hstep, sub_self, Finset.sum_const_zero, sub_eq_zero] at htel
  simp only [F, wordProd_nil, one_mul, show wordMap S ([] : Word ι) = id from rfl,
    Measure.map_id, Measure.real_def] at htel
  rw [finset_sum_measure_apply, show (selfSimilarMeasure S p) A = μ A from rfl,
    ← ENNReal.ofReal_toReal (measure_ne_top μ A), ← htel, ENNReal.ofReal_sum_of_nonneg
      (fun w _ ↦ mul_nonneg (wordProd_nonneg hp0 w) ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [smul_apply, smul_eq_mul,
    ENNReal.ofReal_mul (wordProd_nonneg hp0 w), ENNReal.ofReal_toReal (measure_ne_top _ A)]

end CodingMapAndSelfSimilarMeasure
/-! ### Section 2: Strong Separation Cylinder and Metric Geometry -/
section StrongSeparationGeometry
variable {ι X : Type*}

/-- Under SSC with $|\iota| \ge 2$, distinct branch images $S_i(K)$ and $S_j(K)$ are separated
by a uniform positive gap $\delta > 0$. -/
theorem exists_pos_dist_of_satisfiesSSC [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι) {r₀ : ℝ≥0} {S : ι → X → X}
    (hIFS : IsHyperbolicIFSWith r₀ S) (hssc : SatisfiesSSC S (hIFS.attractor : Set X)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : ι, i ≠ j → ∀ a ∈ S i '' (hIFS.attractor : Set X),
      ∀ b ∈ S j '' (hIFS.attractor : Set X), δ ≤ dist a b := by
  let K : Set X := (hIFS.attractor : Set X); have hK := hIFS.attractor.isCompact
  let _ : TopologicalSpace ι := ⊥; have _ : DiscreteTopology ι := ⟨rfl⟩
  let P : Set ((ι × ι) × (X × X)) :=
    {q | q.1.1 ≠ q.1.2 ∧ q.2.1 ∈ S q.1.1 '' K ∧ q.2.2 ∈ S q.1.2 '' K}
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  obtain ⟨x₀, hx₀⟩ := hIFS.attractor.nonempty; have hP_comp : IsCompact P := by
    rw [show P = ⋃ i : ι, ⋃ j : ι, ⋃ (_ : i ≠ j), ({(i, j)} : Set (ι × ι)) ×ˢ
      ((S i '' K) ×ˢ (S j '' K)) by ext ⟨⟨i, j⟩, a, b⟩; simp [P]; tauto]
    exact isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ isCompact_iUnion fun _ ↦
      isCompact_singleton.prod ((hK.image (hIFS.continuous i)).prod (hK.image (hIFS.continuous j)))
  obtain ⟨q₀, hq₀, hmin⟩ := hP_comp.exists_isMinOn ⟨((i₀, j₀), (S i₀ x₀, S j₀ x₀)), hij₀,
    mem_image_of_mem _ hx₀, mem_image_of_mem _ hx₀⟩
    (continuous_dist.comp continuous_snd).continuousOn
  exact ⟨dist q₀.2.1 q₀.2.2, dist_pos.mpr fun h ↦ Set.disjoint_left.mp
    (hssc.pairwise_disjoint hq₀.1) hq₀.2.1 (h ▸ hq₀.2.2),
    fun i j hij a ha b hb ↦ hmin (show ((i, j), (a, b)) ∈ P from ⟨hij, ha, hb⟩)⟩

private lemma stoppingWords_split {ι : Type*} [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    {w₁ w₂ : Word ι} (hw₁ : w₁ ∈ stoppingWords q u) (hw₂ : w₂ ∈ stoppingWords q u)
    (hne : w₁ ≠ w₂) : ∃ v i₁ i₂ t₁ t₂, i₁ ≠ i₂ ∧ w₁ = v ++ i₁ :: t₁ ∧ w₂ = v ++ i₂ :: t₂ ∧
      u < wordProd q v := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp only [stoppingWords_one, Finset.mem_singleton] at hw₁ hw₂
    exact absurd (hw₁.trans hw₂.symm) hne
  have hsplit : ∀ a b : Word ι, a ≠ b → ¬ a <+: b → ¬ b <+: a →
      ∃ v i₁ i₂ t₁ t₂, i₁ ≠ i₂ ∧ a = v ++ i₁ :: t₁ ∧ b = v ++ i₂ :: t₂ := by
    intro a; induction a with
    | nil => exact fun _ _ h _ ↦ absurd List.nil_prefix h
    | cons a₁ u₁ ih =>
      intro b hne' hp₁ hp₂; cases b with | nil => exact absurd List.nil_prefix hp₂ | cons a₂ u₂ =>
        by_cases ha : a₁ = a₂
        · subst ha; obtain ⟨v, i₁, i₂, t₁, t₂, hi, h1, h2⟩ := ih u₂ (fun h ↦ hne' (by simp [h]))
            (fun h ↦ hp₁ (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            (fun h ↦ hp₂ (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          exact ⟨a₁ :: v, i₁, i₂, t₁, t₂, hi, by simp [h1], by simp [h2]⟩
        · exact ⟨[], a₁, a₂, u₁, u₂, ha, rfl, rfl⟩
  obtain ⟨v, i₁, i₂, t₁, t₂, hi, hw₁_eq, hw₂_eq⟩ := hsplit w₁ w₂ hne
    (fun h ↦ hne (stoppingWords_prefixFree hq0 hq1 hu hw₁ hw₂ h))
    (fun h ↦ hne (stoppingWords_prefixFree hq0 hq1 hu hw₂ hw₁ h).symm)
  obtain ⟨t, ht⟩ : v <+: w₁.dropLast := by
    rw [hw₁_eq, List.dropLast_append_of_ne_nil (by simp)]; exact List.prefix_append v _
  have huv := ((mem_stoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ w₁).mp hw₁).2.2
  rw [← ht, wordProd_append] at huv
  exact ⟨v, i₁, i₂, t₁, t₂, hi, hw₁_eq, hw₂_eq, huv.trans_le <| by
    simpa using wordProd_take_le (fun i ↦ (hq0 i).le) (fun i ↦ (hq1 i).le) (v ++ t) v.length⟩

/-- Distance separation between cylinder images of distinct stopping words under SSC. -/
theorem dist_wordMap_stoppingWords_ge_of_ssc [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) {δ : ℝ} (hδ0 : 0 < δ)
    (hgap : ∀ i j : ι, i ≠ j → ∀ a ∈ S i '' (hIFS.attractor : Set X),
      ∀ b ∈ S j '' (hIFS.attractor : Set X), δ ≤ dist a b)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {w₁ w₂ : Word ι}
    (hw₁ : w₁ ∈ stoppingWords (fun i ↦ |r i|) u) (hw₂ : w₂ ∈ stoppingWords (fun i ↦ |r i|) u)
    (hne : w₁ ≠ w₂) {x y : X} (hx : x ∈ wordMap S w₁ '' (hIFS.attractor : Set X))
    (hy : y ∈ wordMap S w₂ '' (hIFS.attractor : Set X)) : u * δ < dist x y := by
  obtain ⟨v, i₁, i₂, t₁, t₂, hi, hw₁_eq, hw₂_eq, huv⟩ :=
    stoppingWords_split (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu hw₁ hw₂ hne
  have hK_sub := (isCodingMap_ifsCodingMap hIFS).image_subset
  rcases hx with ⟨a₁, ha₁, rfl⟩; rcases hy with ⟨a₂, ha₂, rfl⟩
  rw [hw₁_eq, hw₂_eq, wordMap_append, wordMap_append, Function.comp_apply, Function.comp_apply,
    dist_wordMap_of_isContractingSimilarity hsim]
  exact (mul_lt_mul_of_pos_right huv hδ0).trans_le (mul_le_mul_of_nonneg_left
    (hgap i₁ i₂ hi _ ⟨_, ifsCell_subset_of_mapsTo hK_sub t₁ (mem_image_of_mem _ ha₁), rfl⟩ _
      ⟨_, ifsCell_subset_of_mapsTo hK_sub t₂ (mem_image_of_mem _ ha₂), rfl⟩)
    (wordProd_pos (fun i ↦ (hsim i).pos) v).le)

/-- Under SSC, stopping-word cylinder images $S_w(K)$ for distinct $w \in \mathcal{W}(u)$ are
pairwise disjoint. -/
theorem disjoint_wordMap_image_stoppingWords_of_ssc [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) (hssc : SatisfiesSSC S (hIFS.attractor : Set X))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {w₁ w₂ : Word ι}
    (hw₁ : w₁ ∈ stoppingWords (fun i ↦ |r i|) u) (hw₂ : w₂ ∈ stoppingWords (fun i ↦ |r i|) u)
    (hne : w₁ ≠ w₂) : Disjoint (wordMap S w₁ '' (hIFS.attractor : Set X))
      (wordMap S w₂ '' (hIFS.attractor : Set X)) := by
  obtain ⟨v, i₁, i₂, t₁, t₂, hi, hw₁_eq, hw₂_eq, _⟩ :=
    stoppingWords_split (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu hw₁ hw₂ hne
  have hK_sub := (isCodingMap_ifsCodingMap hIFS).image_subset
  rw [Set.disjoint_left]; rintro _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, hxy⟩
  rw [hw₁_eq, hw₂_eq, wordMap_append, wordMap_append, Function.comp_apply,
    Function.comp_apply] at hxy
  have heq := injective_wordMap_of_isContractingSimilarity hsim v hxy
  rw [wordMap_cons, wordMap_cons, Function.comp_apply, Function.comp_apply] at heq
  exact Set.disjoint_left.mp (hssc.pairwise_disjoint hi)
    ⟨wordMap S t₁ a₁, ifsCell_subset_of_mapsTo hK_sub t₁ (mem_image_of_mem _ ha₁), rfl⟩
    ⟨wordMap S t₂ a₂, ifsCell_subset_of_mapsTo hK_sub t₂ (mem_image_of_mem _ ha₂), heq⟩

/-- Under SSC, `Dynamics.ifsCodingMap S` is injective on $\mathbb{N} \to \iota$. -/
theorem injective_ifsCodingMap_of_ssc [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι]
    [Nonempty ι] {r : ι → ℝ} {S : ι → X → X} (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) (hssc : SatisfiesSSC S (hIFS.attractor : Set X)) :
    Function.Injective (ifsCodingMap S) := by
  classical
  have _ := Fintype.ofFinite ι; intro ω₁ ω₂ heq; by_contra hne
  have hex : ∃ n : ℕ, ω₁ n ≠ ω₂ n := by by_contra! h; exact hne (funext h)
  let n := Nat.find hex
  have hseq : seqRestrict ω₁ n = seqRestrict ω₂ n := List.ext_getElem (by simp) fun k hk _ ↦ by
    have hk' : k < n := by simpa using hk
    simpa [seqRestrict_getElem hk'] using not_not.mp (Nat.find_min hex hk')
  have hπ := isCodingMap_ifsCodingMap hIFS; have h1 : ∀ ω : ℕ → ι, ifsCodingMap S ω =
      wordMap S (seqRestrict ω n) (S (ω n) (ifsCodingMap S (seqShift^[n + 1] ω))) := fun ω ↦ by
    conv_lhs => rw [← seqAppendWord_seqRestrict_seqShift ω (n + 1), hπ.map_seqAppendWord,
      seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton]
  rw [h1 ω₁, h1 ω₂, ← hseq] at heq
  exact Set.disjoint_left.mp (hssc.pairwise_disjoint (Nat.find_spec hex))
    ⟨_, hπ.mem_attractor _, rfl⟩
    ⟨_, hπ.mem_attractor _, (injective_wordMap_of_isContractingSimilarity hsim _ heq).symm⟩

/-- **Ball--cylinder sandwich** under SSC: $K \cap B(\pi_S(\omega), \delta u) \subseteq S_w(K)
\subseteq B(\pi_S(\omega), (\mathrm{diam}(K) + 1) u)$. -/
theorem stoppingWords_ball_sandwich_of_ssc [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) {δ : ℝ} (hδ0 : 0 < δ)
    (hgap : ∀ i j : ι, i ≠ j → ∀ a ∈ S i '' (hIFS.attractor : Set X),
      ∀ b ∈ S j '' (hIFS.attractor : Set X), δ ≤ dist a b)
    (ω : ℕ → ι) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∃ w ∈ stoppingWords (fun i ↦ |r i|) u, seqRestrict ω w.length = w ∧
      (hIFS.attractor : Set X) ∩ Metric.ball (ifsCodingMap S ω) (δ * u) ⊆
        wordMap S w '' (hIFS.attractor : Set X) ∧
      wordMap S w '' (hIFS.attractor : Set X) ⊆
        Metric.ball (ifsCodingMap S ω) ((Metric.diam (hIFS.attractor : Set X) + 1) * u) := by
  let r_abs := fun i ↦ |r i|; have hr0 : ∀ i, 0 < r_abs i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r_abs i < 1 := fun i ↦ (hsim i).lt_one
  obtain ⟨w, ⟨hw_mem, hseq⟩, _⟩ := existsUnique_stoppingWords_prefix hr0 hr1 hu ω
  have hπ := isCodingMap_ifsCodingMap hIFS
  have hx_mem := mem_wordMap_image_of_seqRestrict hIFS hπ ω hseq
  refine ⟨w, hw_mem, hseq, fun y ⟨hyK, hy_ball⟩ ↦ ?_, fun z hz ↦ mem_ball.mpr ?_⟩
  · rw [← hπ.range_eq] at hyK; rcases hyK with ⟨τ, rfl⟩
    obtain ⟨w', ⟨hw'_mem, hseq'⟩, _⟩ := existsUnique_stoppingWords_prefix hr0 hr1 hu τ
    have hy_mem := mem_wordMap_image_of_seqRestrict hIFS hπ τ hseq'
    by_cases hww' : w' = w; · exact hww' ▸ hy_mem
    · have := dist_wordMap_stoppingWords_ge_of_ssc hsim hIFS hδ0 hgap hu hw_mem hw'_mem
        (Ne.symm hww') hx_mem hy_mem; rw [mem_ball, dist_comm] at hy_ball; linarith
  · refine (Metric.dist_le_diam_of_mem (hIFS.attractor.isCompact.image
      (continuous_wordMap hIFS.continuous w)).isBounded hz hx_mem).trans_lt ?_
    rw [diam_wordMap_image_of_isContractingSimilarity hsim w hIFS.attractor.isCompact.isBounded]
    exact (mul_le_mul_of_nonneg_right (wordProd_stoppingWords_bounds hr0 hr1 hu hw_mem).2
      Metric.diam_nonneg).trans_lt (by
        rw [mul_comm (Metric.diam (hIFS.attractor : Set X) + 1)]
        exact mul_lt_mul_of_pos_left (lt_add_one _) hu.1)

/-- Exact measure restriction of `Dynamics.selfSimilarMeasure S p` to any stopping-word cylinder
$S_w(K)$ under SSC. -/
theorem restrict_wordMap_image_selfSimilarMeasure_of_ssc [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → X → X} (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) (hssc : SatisfiesSSC S (hIFS.attractor : Set X))
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {w : Word ι} (hw : w ∈ stoppingWords (fun i ↦ |r i|) u) :
    (selfSimilarMeasure S p).restrict (wordMap S w '' (hIFS.attractor : Set X)) =
      ENNReal.ofReal (wordProd p w) • (selfSimilarMeasure S p).map (wordMap S w) := by
  classical
  let K : Set X := (hIFS.attractor : Set X); have hwK : MeasurableSet (wordMap S w '' K) :=
    (hIFS.attractor.isCompact.image (continuous_wordMap hIFS.continuous w)).isClosed.measurableSet
  ext A hA; rw [Measure.restrict_apply hA]
  conv_lhs => rw [selfSimilarMeasure_eq_sum_stoppingWords hIFS (fun i ↦ (hsim i).pos)
    (fun i ↦ (hsim i).lt_one) hp0 hp1 hu]
  rw [finset_sum_measure_apply, Finset.sum_eq_single w]
  · have hSw := (continuous_wordMap hIFS.continuous w).measurable
    rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, Measure.map_apply hSw (hA.inter hwK),
      Measure.map_apply hSw hA]
    congr 1; exact le_antisymm (measure_mono (preimage_mono inter_subset_left)) ((measure_mono
      (show wordMap S w ⁻¹' A ⊆ wordMap S w ⁻¹' (A ∩ wordMap S w '' K) ∪ Kᶜ from fun x hx ↦
        if hxK : x ∈ K then Or.inl ⟨hx, mem_image_of_mem _ hxK⟩ else Or.inr hxK)).trans
      ((measure_union_le _ _).trans (by rw [selfSimilarMeasure_attractor_compl hIFS p, add_zero])))
  · intro v hv hvw
    rw [smul_apply, smul_eq_mul, Measure.map_apply (continuous_wordMap hIFS.continuous v).measurable
      (hA.inter hwK), measure_mono_null (show wordMap S v ⁻¹' (A ∩ wordMap S w '' K) ⊆ Kᶜ from
        fun x hx hxK ↦ Set.disjoint_left.mp
          (disjoint_wordMap_image_stoppingWords_of_ssc hsim hIFS hssc hu hv hw hvw)
          (mem_image_of_mem _ hxK) hx.2) (selfSimilarMeasure_attractor_compl hIFS p), mul_zero]
  · exact fun hnw ↦ absurd hw hnw

/-- Exact stopping-word cylinder mass $\mu_{S, p}(S_w(K)) = p_w$ under SSC. -/
theorem selfSimilarMeasure_wordMap_image_of_ssc [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → X → X} (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) (hssc : SatisfiesSSC S (hIFS.attractor : Set X))
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    {w : Word ι} (hw : w ∈ stoppingWords (fun i ↦ |r i|) u) :
    selfSimilarMeasure S p (wordMap S w '' (hIFS.attractor : Set X)) =
      ENNReal.ofReal (wordProd p w) := by
  have _ := isProbabilityMeasure_selfSimilarMeasure hIFS hp0 hp1
  have hres := congrArg (fun m : Measure X ↦ m univ)
    (restrict_wordMap_image_selfSimilarMeasure_of_ssc hsim hIFS hssc hp0 hp1 hu hw)
  rwa [Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_wordMap hIFS.continuous w).measurable MeasurableSet.univ,
    preimage_univ, measure_univ, mul_one] at hres

end StrongSeparationGeometry

/-! ### Section 3: Falconer Theorem 9.3 — Ahlfors Regularity & Dimension Coincidence -/

section FalconerTheorem93

variable {ι X : Type*}

private lemma attractor_singleton_of_card_one [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) (hcard : Fintype.card ι = 1) :
    ∃ x₀ : X, (hIFS.attractor : Set X) = {x₀} ∧ similarityDim (fun i ↦ |r i|) = 0 := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
  let r_abs := fun i ↦ |r i|; let s := similarityDim r_abs
  have hr0 : ∀ i, 0 < r_abs i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r_abs i < 1 := fun i ↦ (hsim i).lt_one; have hs_zero : s = 0 := by
    have h1 : r_abs i₀ ^ s = 1 := by
      simpa [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hi₀ i) hi)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)] using sum_rpow_similarityDim_eq_one hr0 hr1
    by_contra hne; linarith [Real.rpow_lt_one (hr0 i₀).le (hr1 i₀)
      (lt_of_le_of_ne (similarityDim_nonneg r_abs) (Ne.symm hne))]
  let K : Set X := (hIFS.attractor : Set X); have hK_bd := hIFS.attractor.isCompact.isBounded
  have hfix : (S i₀) '' K = K := by
    have h_eq := iUnion_image_attractor hIFS.isHyperbolicIFS
    rw [← IsHyperbolicIFSWith.attractor_eq hIFS] at h_eq
    change (⋃ i : ι, S i '' K) = K at h_eq; conv_rhs => rw [← h_eq]
    ext y; simp only [mem_iUnion]; exact ⟨fun h ↦ ⟨i₀, h⟩, fun ⟨i, hi⟩ ↦ (hi₀ i) ▸ hi⟩
  have hdiam0 : Metric.diam K = 0 := le_antisymm (by
    have hle : Metric.diam K ≤ r_abs i₀ * Metric.diam K := by
      conv_lhs => rw [← hfix]
      simpa [K, wordMap_singleton, wordProd_singleton] using
        (diam_wordMap_image_of_isContractingSimilarity hsim [i₀] hK_bd).le
    nlinarith [hr1 i₀, Metric.diam_nonneg (s := K)]) Metric.diam_nonneg
  obtain ⟨x₀, hx₀⟩ := hIFS.attractor.nonempty
  exact ⟨x₀, Set.Subsingleton.eq_singleton_of_mem (fun x hx y hy ↦ dist_le_zero.mp
    ((Metric.dist_le_diam_of_mem hK_bd hx hy).trans_eq hdiam0)) hx₀, hs_zero⟩

/-- **Upper Ahlfors $s$-regularity** of the natural self-similar measure under SSC. -/
theorem isUpperAhlforsRegularWith_selfSimilarMeasure_of_ssc [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → X → X} (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) (hssc : SatisfiesSSC S (hIFS.attractor : Set X))
    (hcard : 2 ≤ Fintype.card ι) :
    let r_abs := fun i ↦ |r i|; let s := similarityDim r_abs
    ∃ C₂ : ℝ≥0, 1 ≤ C₂ ∧
      IsUpperAhlforsRegularWith s C₂ (selfSimilarMeasure S (fun i ↦ r_abs i ^ s)) := by
  let r_abs := fun i ↦ |r i|; let s := similarityDim r_abs; let p := fun i ↦ r_abs i ^ s
  let μ := selfSimilarMeasure S p; let K : Set X := (hIFS.attractor : Set X)
  have hr0 : ∀ i, 0 < r_abs i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r_abs i < 1 := fun i ↦ (hsim i).lt_one
  have hs0 : 0 ≤ s := similarityDim_nonneg r_abs; have hp0 : ∀ i, 0 ≤ p i := fun i ↦
    Real.rpow_nonneg (hr0 i).le s; have hp1 : ∑ i, p i = 1 := sum_rpow_similarityDim_eq_one hr0 hr1
  have _ := isProbabilityMeasure_selfSimilarMeasure hIFS hp0 hp1
  obtain ⟨δ, hδ0, hgap⟩ := exists_pos_dist_of_satisfiesSSC hcard hIFS hssc
  let C₂_real : ℝ := max 1 ((5 / δ) ^ s); have hC₂_ge1 : 1 ≤ C₂_real := le_max_left 1 _
  let C₂ : ℝ≥0 := ⟨C₂_real, by linarith⟩; have hC₂_enn : ENNReal.ofReal C₂_real =
    (C₂ : ℝ≥0∞) := (ENNReal.coe_nnreal_eq C₂).symm
  refine ⟨C₂, hC₂_ge1, by exact_mod_cast (zero_lt_one.trans_le hC₂_ge1), fun x ρ hρ ↦ ?_⟩
  by_cases hge : 1 ≤ 5 * ρ / δ
  · have h1 : (1 : ℝ) ≤ (5 / δ) ^ s * ρ ^ s := by
      rw [← Real.mul_rpow (div_pos (by norm_num) hδ0).le hρ.le]
      exact Real.one_le_rpow (by linarith [show 5 * ρ / δ = (5 / δ) * ρ by ring]) hs0
    calc μ (Metric.closedBall x ρ) ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
      _ ≤ ENNReal.ofReal (C₂_real * ρ ^ s) := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
          (h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hρ.le s)))
      _ = (C₂ : ℝ≥0∞) * ENNReal.ofReal ρ ^ s := by
          rw [ENNReal.ofReal_mul (zero_le_one.trans hC₂_ge1), ENNReal.ofReal_rpow_of_pos hρ,
            hC₂_enn]
  push Not at hge; by_cases hne : (Metric.closedBall x ρ ∩ K).Nonempty
  · obtain ⟨y, hy_ball, _⟩ := hne
    let u := 5 * ρ / δ; have hu : u ∈ Ioc (0 : ℝ) 1 := ⟨div_pos (by positivity) hδ0, hge.le⟩
    have h_hit : ∀ w₁ ∈ stoppingWords r_abs u, ∀ w₂ ∈ stoppingWords r_abs u,
        (wordMap S w₁ '' K ∩ Metric.closedBall y (2 * ρ)).Nonempty →
        (wordMap S w₂ '' K ∩ Metric.closedBall y (2 * ρ)).Nonempty → w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ ⟨z₁, hz₁_i, hz₁_b⟩ ⟨z₂, hz₂_i, hz₂_b⟩; by_contra hneq; have hsep :=
        dist_wordMap_stoppingWords_ge_of_ssc hsim hIFS hδ0 hgap hu hw₁ hw₂ hneq hz₁_i hz₂_i
      rw [mem_closedBall] at hz₁_b hz₂_b
      have htri : dist z₁ z₂ ≤ 4 * ρ := (dist_triangle z₁ y z₂).trans (by
        linarith [dist_comm z₂ y ▸ hz₂_b])
      have huδ : u * δ = 5 * ρ := div_mul_cancel₀ (5 * ρ) hδ0.ne'; linarith
    have hmiss : ∀ w : Word ι, ¬ (wordMap S w '' K ∩ Metric.closedBall y (2 * ρ)).Nonempty →
        (ENNReal.ofReal (wordProd p w) • μ.map (wordMap S w)) (Metric.closedBall y (2 * ρ)) = 0 :=
      fun w hm ↦ by rw [smul_apply, smul_eq_mul,
        Measure.map_apply (continuous_wordMap hIFS.continuous w).measurable
          measurableSet_closedBall, measure_mono_null (show wordMap S w ⁻¹'
        Metric.closedBall y (2 * ρ) ⊆ Kᶜ from fun z hz hzK ↦ hm ⟨wordMap S w z,
        mem_image_of_mem _ hzK, hz⟩) (selfSimilarMeasure_attractor_compl hIFS p), mul_zero]
    have hsum_le : μ (Metric.closedBall y (2 * ρ)) ≤ ENNReal.ofReal (u ^ s) := by
      change (selfSimilarMeasure S p) (Metric.closedBall y (2 * ρ)) ≤ _
      conv_lhs => rw [selfSimilarMeasure_eq_sum_stoppingWords hIFS hr0 hr1 hp0 hp1 hu]
      rw [finset_sum_measure_apply]
      by_cases hex : ∃ w₀ ∈ stoppingWords r_abs u,
          (wordMap S w₀ '' K ∩ Metric.closedBall y (2 * ρ)).Nonempty
      · obtain ⟨w₀, hw₀, hhit₀⟩ := hex
        rw [Finset.sum_eq_single w₀ (fun w hw hneq ↦ hmiss w fun h ↦
            hneq (h_hit w hw w₀ hw₀ h hhit₀)) (fun h ↦ absurd hw₀ h), smul_apply, smul_eq_mul,
          ← wordProd_rpow (fun i ↦ (hr0 i).le) s w₀]
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (wordProd_nonneg
          (fun i ↦ (hr0 i).le) w₀) (wordProd_stoppingWords_bounds hr0 hr1 hu hw₀).2 hs0))
          ((measure_mono (subset_univ _)).trans_eq measure_univ)).trans_eq (mul_one _)
      · push Not at hex; exact (Finset.sum_eq_zero fun w hw ↦ hmiss w fun ⟨z, hz⟩ ↦
          Set.notMem_empty z (hex w hw ▸ hz)).le.trans zero_le
    have hu_eq : u ^ s = (5 / δ) ^ s * ρ ^ s := by
      dsimp [u]; rw [show 5 * ρ / δ = (5 / δ) * ρ by ring,
        Real.mul_rpow (div_pos (by norm_num) hδ0).le hρ.le]
    refine (measure_mono fun z hz ↦ mem_closedBall.mpr <| (dist_triangle z x y).trans <| by
      linarith [mem_closedBall.mp hz, dist_comm y x ▸ mem_closedBall.mp hy_ball]).trans
      (hsum_le.trans ?_)
    rw [hu_eq, show (C₂ : ℝ≥0∞) * ENNReal.ofReal ρ ^ s = ENNReal.ofReal (C₂_real * ρ ^ s) by
      rw [ENNReal.ofReal_mul (zero_le_one.trans hC₂_ge1), ENNReal.ofReal_rpow_of_pos hρ, hC₂_enn]]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 1 _)
      (Real.rpow_nonneg hρ.le s))
  rw [Set.not_nonempty_iff_eq_empty] at hne; rw [measure_mono_null (show Metric.closedBall x ρ ⊆
    Kᶜ from fun z hz hzK ↦ Set.notMem_empty z (hne ▸ ⟨hz, hzK⟩))
    (selfSimilarMeasure_attractor_compl hIFS p)]; exact zero_le

/-- **Ahlfors $s$-regularity** of the natural self-similar measure on $K$ up to scale
$\mathrm{diam}(K)$ under SSC when $|\iota| \ge 2$ (`[Fa03, Theorem 9.3]`). -/
theorem isAhlforsRegularUpTo_selfSimilarMeasure_of_ssc [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → X → X} (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) (hssc : SatisfiesSSC S (hIFS.attractor : Set X))
    (hcard : 2 ≤ Fintype.card ι) :
    let r_abs := fun i ↦ |r i|; let s := similarityDim r_abs
    let μ := selfSimilarMeasure S (fun i ↦ r_abs i ^ s)
    ∃ c₁ c₂ : ℝ, IsAhlforsRegularUpTo μ s c₁ c₂ (Metric.ediam (hIFS.attractor : Set X))
      (hIFS.attractor : Set X) := by
  let r_abs := fun i ↦ |r i|; let s := similarityDim r_abs; let p := fun i ↦ r_abs i ^ s
  let μ := selfSimilarMeasure S p; let K : Set X := (hIFS.attractor : Set X)
  have hr0 : ∀ i, 0 < r_abs i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r_abs i < 1 := fun i ↦ (hsim i).lt_one
  have hs0 : 0 ≤ s := similarityDim_nonneg r_abs; have hp0 : ∀ i, 0 ≤ p i := fun i ↦
    Real.rpow_nonneg (hr0 i).le s; have hp1 : ∑ i, p i = 1 := sum_rpow_similarityDim_eq_one hr0 hr1
  have hK_bd := hIFS.attractor.isCompact.isBounded
  obtain ⟨δ, hδ0, hgap⟩ := exists_pos_dist_of_satisfiesSSC hcard hIFS hssc
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  obtain ⟨z₀, hz₀⟩ := hIFS.attractor.nonempty; have hK_sub : ∀ i, S i '' K ⊆ K :=
    (isCodingMap_ifsCodingMap hIFS).image_subset
  have hdiam_pos : 0 < Metric.diam K := hδ0.trans_le ((hgap i₀ j₀ hij₀ (S i₀ z₀)
    (mem_image_of_mem _ hz₀) (S j₀ z₀) (mem_image_of_mem _ hz₀)).trans
    (Metric.dist_le_diam_of_mem hK_bd (hK_sub i₀ (mem_image_of_mem _ hz₀))
      (hK_sub j₀ (mem_image_of_mem _ hz₀))))
  have hediam_eq : Metric.ediam K = ENNReal.ofReal (Metric.diam K) :=
    (ENNReal.ofReal_toReal hK_bd.ediam_ne_top).symm
  obtain ⟨C₂, hC₂1, hup⟩ := isUpperAhlforsRegularWith_selfSimilarMeasure_of_ssc hsim hIFS hssc hcard
  let rmin := Finset.univ.inf' Finset.univ_nonempty r_abs; have hrmin0 : 0 < rmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  let D := Metric.diam K + 1; have hD_pos : 0 < D := by positivity
  refine ⟨(rmin / D) ^ s, (C₂ : ℝ), isAhlforsRegularUpTo_iff.mpr ⟨hs0, Real.rpow_pos_of_pos
    (div_pos hrmin0 hD_pos) s, zero_lt_one.trans_le (by exact_mod_cast hC₂1),
    by rw [hediam_eq]; exact ENNReal.ofReal_pos.mpr hdiam_pos, fun x hx ρ hρ hρ_diam ↦ ?_⟩⟩
  let u := ρ / D; have hu : u ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hρ hD_pos, (div_le_one hD_pos).mpr (by
    rw [hediam_eq] at hρ_diam; linarith [(ENNReal.ofReal_lt_ofReal_iff hdiam_pos).mp hρ_diam])⟩
  have hπ := isCodingMap_ifsCodingMap hIFS; rw [← hπ.range_eq] at hx; rcases hx with ⟨ω, rfl⟩
  obtain ⟨w, hw_mem, _, _, hw_up⟩ := stoppingWords_ball_sandwich_of_ssc hsim hIFS hδ0 hgap ω hu
  have hlow_real : (rmin / D) ^ s * ρ ^ s ≤ wordProd p w := by
    rw [← wordProd_rpow (fun i ↦ (hr0 i).le) s w, ← Real.mul_rpow (div_pos hrmin0 hD_pos).le hρ.le,
      show rmin / D * ρ = rmin * u by dsimp [u]; ring]
    exact Real.rpow_le_rpow (mul_pos hrmin0 hu.1).le
      (wordProd_stoppingWords_bounds hr0 hr1 hu hw_mem).1.le hs0
  refine ⟨(ENNReal.ofReal_le_ofReal hlow_real).trans ((selfSimilarMeasure_wordMap_image_of_ssc
    hsim hIFS hssc hp0 hp1 hu hw_mem) ▸ measure_mono fun z hz ↦
      ⟨ifsCell_subset_of_mapsTo hK_sub w hz, mem_closedBall.mpr <| (mem_ball.mp (hw_up hz)).le.trans
        (by change D * (ρ / D) ≤ ρ; rw [mul_div_cancel₀ _ hD_pos.ne'])⟩), ?_⟩
  have hup_ball := (measure_mono (inter_subset_right :
    K ∩ Metric.closedBall (ifsCodingMap S ω) ρ ⊆ Metric.closedBall (ifsCodingMap S ω) ρ)).trans
    (hup.measure_closedBall_le (ifsCodingMap S ω) hρ)
  rwa [ENNReal.ofReal_mul (NNReal.coe_nonneg C₂), ← ENNReal.ofReal_rpow_of_pos hρ,
    ENNReal.ofReal_coe_nnreal]

/-- **Falconer Theorem 9.3**: Under SSC, all six fractal dimensions of $K$ coincide with
`s = Dynamics.similarityDim (fun i ↦ |r i|)` and $0 < \mathcal{H}^s(K) < \infty$. -/
theorem dimH_and_boxDim_and_hausdorffMeasure_of_ssc [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i)) {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S)
    (hssc : SatisfiesSSC S (hIFS.attractor : Set X)) :
    let r_abs := fun i ↦ |r i|; let s := similarityDim r_abs; let K := (hIFS.attractor : Set X)
    Metric.lowerDim K = ENNReal.ofReal s ∧ dimH K = ENNReal.ofReal s ∧
      Metric.lowerBoxDim K = ENNReal.ofReal s ∧ Metric.packingDim K = ENNReal.ofReal s ∧
      Metric.upperBoxDim K = ENNReal.ofReal s ∧ Metric.assouadDim K = ENNReal.ofReal s ∧
      0 < μH[s] K ∧ μH[s] K < ⊤ := by
  by_cases hcard : Fintype.card ι = 1
  · obtain ⟨x₀, hK_eq, hs_zero⟩ := attractor_singleton_of_card_one hsim hIFS hcard
    dsimp only; rw [show (hIFS.attractor : Set X) = {x₀} from hK_eq,
      show similarityDim (fun i ↦ |r i|) = 0 from hs_zero, ENNReal.ofReal_zero]
    exact ⟨Metric.lowerDim_singleton x₀, by simp, Metric.lowerBoxDim_singleton x₀,
      Metric.packingDim_singleton x₀, by simp, Metric.assouadDim_singleton x₀, by
      simp [Measure.hausdorffMeasure_zero_singleton]⟩
  have hcard2 : 2 ≤ Fintype.card ι := by have := Fintype.card_pos (α := ι); omega
  obtain ⟨_, _, hreg⟩ := isAhlforsRegularUpTo_selfSimilarMeasure_of_ssc hsim hIFS hssc hcard2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    hreg.six_dimensions_eq_of_isCompact hIFS.attractor.isCompact hIFS.attractor.nonempty
  obtain ⟨hpos, hfin, _⟩ := hreg.hausdorffMeasure_pos_lt_top_and_restrict_one_of_isCompact
    hIFS.attractor.isCompact hIFS.attractor.nonempty
  exact ⟨h1, h2, h3, h4, h5, h6, hpos, hfin⟩

/-- Hausdorff dimension formula $\dim_{\mathrm{H}}(K) = \mathrm{similarityDim}(|r|)$ under SSC. -/
theorem dimH_attractor_eq_similarityDim_of_ssc [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i)) {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S)
    (hssc : SatisfiesSSC S (hIFS.attractor : Set X)) :
    dimH (hIFS.attractor : Set X) = ENNReal.ofReal (similarityDim (fun i ↦ |r i|)) := by
  borelize X; exact (dimH_and_boxDim_and_hausdorffMeasure_of_ssc hsim hIFS hssc).2.1

end FalconerTheorem93

/-! ### Section 4: Exact Dimensionality of General SSC Self-Similar Measures -/
section ExactDimensionality
variable {ι X : Type*}
private lemma slln_bernoulli [Fintype ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (f : ι → ℝ) : let _ : MeasurableSpace ι := ⊤
    ∀ᵐ ω ∂(bernoulliSymMeasure p), Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.range n, f (ω k)) / (n : ℝ)) atTop (𝓝 (∑ i, p i * f i)) := by
  let _ : MeasurableSpace ι := ⊤
  let μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ := isProbabilityMeasure_discreteWeights' hp0 hp1
  let ν : Measure (ℕ → ι) := bernoulliSymMeasure p; have _ : IsProbabilityMeasure ν := by
    rw [show ν = bernoulliSymMeasure p from rfl, bernoulliSymMeasure_def]; infer_instance
  let Z : ℕ → (ℕ → ι) → ℝ := fun k ω ↦ f (ω k)
  have hm : ∀ k, Measurable (Z k) := fun k ↦ Measurable.of_discrete.comp (measurable_pi_apply k)
  have hmap : ∀ k, ν.map (fun ω : ℕ → ι ↦ ω k) = μ₀ := fun k ↦ by
    rw [show ν = bernoulliSymMeasure p from rfl, bernoulliSymMeasure_def,
      Measure.infinitePi_map_eval]
  have hint : Integrable (Z 0) ν := Integrable.of_bound (hm 0).aestronglyMeasurable (∑ i, |f i|)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i))
        (Finset.mem_univ _))
  have hexp : ∫ ω, Z 0 ω ∂ν = ∑ i : ι, p i * f i := by
    change ∫ ω, f (ω 0) ∂ν = _; rw [← integral_map (measurable_pi_apply 0).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable, hmap 0, integral_finsetSum_measure
      fun i _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hp0 i), smul_eq_mul, integral_dirac]
  simpa [Z, hexp, div_eq_inv_mul] using ProbabilityTheory.strong_law_ae Z hint
    (fun k₁ k₂ hne ↦ (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀)
      (X := fun _ i ↦ f i) (fun _ ↦ Measurable.of_discrete)).indepFun hne)
    fun k ↦ ⟨(hm k).aemeasurable, (hm 0).aemeasurable,
      ((Measure.map_map Measurable.of_discrete (measurable_pi_apply k)).symm.trans (by
        rw [hmap k])).trans ((Measure.map_map Measurable.of_discrete
          (measurable_pi_apply 0)).symm.trans (by rw [hmap 0])).symm⟩

/-- **Exact dimensionality of general SSC self-similar measures**: $\mu_{S, p}$ is exact
dimensional with dimension $H(p) / \chi(p, |r|)$. -/
theorem isExactDimensional_selfSimilarMeasure_of_ssc [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i)) {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S)
    (hssc : SatisfiesSSC S (hIFS.attractor : Set X)) {p : ι → ℝ} (hp0 : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) :
    let d : ℝ := (∑ i : ι, -p i * Real.log (p i)) / (∑ i : ι, -p i * Real.log |r i|)
    IsExactDimensional (selfSimilarMeasure S p) ∧
      upperMeasureHausdorffDim (selfSimilarMeasure S p) = ENNReal.ofReal d ∧
      lowerMeasureHausdorffDim (selfSimilarMeasure S p) = ENNReal.ofReal d := by
  let μ := selfSimilarMeasure S p; let r_abs := fun i ↦ |r i|
  have hr0 : ∀ i, 0 < r_abs i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r_abs i < 1 := fun i ↦ (hsim i).lt_one
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have _ := isProbabilityMeasure_selfSimilarMeasure hIFS hp_nonneg hp1
  have hμ_ne : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  let H : ℝ := ∑ i : ι, -p i * Real.log (p i); let χ : ℝ := ∑ i : ι, -p i * Real.log (r_abs i)
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun i _ ↦ mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (hp_nonneg i)) (Real.log_nonpos (hp_nonneg i)
      ((Finset.single_le_sum (fun j _ ↦ hp_nonneg j) (Finset.mem_univ i)).trans_eq hp1))
  have hχ_pos : 0 < χ := Finset.sum_pos
    (fun i _ ↦ by have := Real.log_neg (hr0 i) (hr1 i); nlinarith [hp0 i]) Finset.univ_nonempty
  by_cases hcard : Fintype.card ι = 1
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
    have hsum1 : ∀ f : ι → ℝ, ∑ i, f i = f i₀ := fun f ↦ Finset.sum_eq_single i₀
      (fun i _ hi ↦ absurd (hi₀ i) hi) (fun h ↦ absurd (Finset.mem_univ i₀) h)
    have hHz : H = 0 := by rw [show H = ∑ i, -p i * Real.log (p i) from rfl, hsum1,
      (hsum1 p).symm.trans hp1, Real.log_one, mul_zero]
    let x₀ := ifsCodingMap S (fun _ ↦ i₀); have hμ_dirac : μ = Measure.dirac x₀ := by
      let _ : MeasurableSpace ι := ⊤; have _ := isProbabilityMeasure_discreteWeights' hp_nonneg hp1
      have _ : IsProbabilityMeasure (bernoulliSymMeasure p) := by
        rw [bernoulliSymMeasure_def]; infer_instance
      change Measure.map (ifsCodingMap S) (bernoulliSymMeasure p) = Measure.dirac x₀
      rw [show ifsCodingMap S = fun _ ↦ x₀ from funext fun ω ↦ by
        rw [show ω = fun _ ↦ i₀ from funext fun n ↦ hi₀ (ω n)],
        Measure.map_const, measure_univ, one_smul]
    dsimp only; rw [show (∑ i : ι, -p i * Real.log (p i)) / (∑ i : ι, -p i * Real.log |r i|) = 0
      from by change H / χ = 0; rw [hHz, zero_div], ENNReal.ofReal_zero]
    change IsExactDimensional μ ∧ upperMeasureHausdorffDim μ = 0 ∧ lowerMeasureHausdorffDim μ = 0
    rw [hμ_dirac]; refine ⟨?_, upperMeasureHausdorffDim_dirac x₀, lowerMeasureHausdorffDim_dirac x₀⟩
    rw [isExactDimensional_iff, upperMeasureHausdorffDim_dirac x₀, ae_dirac_eq, eventually_pure]
    exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
      fun ρ hρ ↦ by simp [pointwiseDimRatio_def, hρ.1])
  have hcard2 : 2 ≤ Fintype.card ι := by have := Fintype.card_pos (α := ι); omega
  obtain ⟨δ, hδ0, hgap⟩ := exists_pos_dist_of_satisfiesSSC hcard2 hIFS hssc
  let K : Set X := (hIFS.attractor : Set X); let D : ℝ := Metric.diam K + 1
  let rmin := Finset.univ.inf' Finset.univ_nonempty r_abs
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  have hD_pos : 0 < D := by positivity [Metric.diam_nonneg (s := K)]
  let G₁ : Set (ℕ → ι) := {ω | Tendsto
    (fun n : ℕ ↦ (∑ k ∈ Finset.range n, -Real.log (p (ω k))) / (n : ℝ)) atTop (𝓝 H)}
  let G₂ : Set (ℕ → ι) := {ω | Tendsto
    (fun n : ℕ ↦ (∑ k ∈ Finset.range n, -Real.log (r_abs (ω k))) / (n : ℝ)) atTop (𝓝 χ)}
  have hae : ∀ᵐ x ∂μ, x ∈ ifsCodingMap S '' G₁ ∩ ifsCodingMap S '' G₂ := by
    let _ : MeasurableSpace ι := ⊤; let _ : TopologicalSpace ι := ⊥
    have _ : DiscreteTopology ι := ⟨rfl⟩
    have _ : BorelSpace ι := ⟨(eq_top_iff.mpr fun s _ ↦
      MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)).symm⟩
    have hce := (continuous_ifsCodingMap hIFS).isClosedEmbedding
      (injective_ifsCodingMap_of_ssc hsim hIFS hssc)
    rw [show μ = (bernoulliSymMeasure p).map (ifsCodingMap S) from rfl,
      hce.measurableEmbedding.ae_map_iff]
    filter_upwards [slln_bernoulli hp_nonneg hp1 (fun i ↦ -Real.log (p i)),
      slln_bernoulli hp_nonneg hp1 (fun i ↦ -Real.log (r_abs i))] with ω hω₁ hω₂
    rw [show (∑ i, p i * -Real.log (p i)) = H by simp [H]] at hω₁
    rw [show (∑ i, p i * -Real.log (r_abs i)) = χ by simp [χ]] at hω₂
    exact ⟨mem_image_of_mem _ hω₁, mem_image_of_mem _ hω₂⟩
  refine isExactDimensional_of_exp_nested_sets hμ_ne (div_nonneg hH0 hχ_pos.le)
    zero_lt_one hδ0 hD_pos ?_
  filter_upwards [hae] with x hx; rcases hx with ⟨⟨ω, hω₁, rfl⟩, ⟨ω', hω₂, hω_eq⟩⟩
  rw [injective_ifsCodingMap_of_ssc hsim hIFS hssc hω_eq] at hω₂
  let u : ℕ → ℝ := fun n ↦ Real.exp (-(n : ℝ))
  have hu_mem : ∀ n : ℕ, u n ∈ Ioc (0 : ℝ) 1 := fun n ↦
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))⟩
  choose w hw_mem hw_seq hw_low hw_up using
    fun n : ℕ ↦ stoppingWords_ball_sandwich_of_ssc hsim hIFS hδ0 hgap ω (hu_mem n)
  let C : ℕ → Set X := fun n ↦
    wordMap S (w n) '' K ∪ (Metric.ball (ifsCodingMap S ω) (δ * (1 * Real.exp (-(n : ℝ)))) \ K)
  classical
  have hδD : δ ≤ D := by
    obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    obtain ⟨z₀, hz₀⟩ := hIFS.attractor.nonempty
    have hK_sub := (isCodingMap_ifsCodingMap hIFS).image_subset
    linarith [(hgap i₀ j₀ hij₀ _ (mem_image_of_mem _ hz₀) _ (mem_image_of_mem _ hz₀)).trans
      (Metric.dist_le_diam_of_mem hIFS.attractor.isCompact.isBounded
        (hK_sub i₀ (mem_image_of_mem _ hz₀)) (hK_sub j₀ (mem_image_of_mem _ hz₀)))]
  refine ⟨C, fun n ↦ ⟨fun y hy ↦ if hyK : y ∈ K then Or.inl (hw_low n ⟨hyK, by
      simpa [u] using hy⟩) else Or.inr ⟨hy, hyK⟩, ?_⟩, ?_⟩
  · rintro y (hy | ⟨hy, _⟩); · simpa [D, u, K] using hw_up n hy
    · rw [mem_ball] at hy ⊢; exact hy.trans_le (by gcongr)
  have hμC : ∀ n : ℕ, μ.real (C n) = wordProd p (w n) := fun n ↦ by
    have h1 : μ (C n) = μ (wordMap S (w n) '' K) := le_antisymm ((measure_mono (show C n ⊆
      wordMap S (w n) '' K ∪ Kᶜ from fun y hy ↦ hy.elim Or.inl fun h ↦ Or.inr h.2)).trans
      ((measure_union_le _ _).trans (by rw [selfSimilarMeasure_attractor_compl hIFS p, add_zero])))
      (measure_mono subset_union_left)
    rw [Measure.real_def, h1, selfSimilarMeasure_wordMap_image_of_ssc hsim hIFS hssc hp_nonneg
      hp1 (hu_mem n) (hw_mem n), ENNReal.toReal_ofReal (wordProd_nonneg hp_nonneg _)]
  let m : ℕ → ℕ := fun n ↦ (w n).length; have hwr : ∀ (f : ι → ℝ) (k : ℕ) (τ : ℕ → ι),
      wordProd f (seqRestrict τ k) = ∏ j ∈ Finset.range k, f (τ j) := fun f k τ ↦ by
    induction k generalizing τ with | zero => simp | succ j ih =>
      rw [seqRestrict_succ, wordProd_cons, ih (seqShift τ), Finset.prod_range_succ', mul_comm]; rfl
  have hsum_log : ∀ (f : ι → ℝ), (∀ i, 0 < f i) → ∀ n : ℕ,
      -Real.log (wordProd f (w n)) = ∑ k ∈ Finset.range (m n), -Real.log (f (ω k)) := fun f hf n ↦
    by rw [← hw_seq n, hwr, Real.log_prod (fun k _ ↦ (hf (ω k)).ne'), Finset.sum_neg_distrib]
  have hlog_bd : ∀ n : ℕ, (n : ℝ) ≤ -Real.log (wordProd r_abs (w n)) ∧
      -Real.log (wordProd r_abs (w n)) ≤ (n : ℝ) + -Real.log rmin := fun n ↦ by
    have hb := wordProd_stoppingWords_bounds hr0 hr1 (hu_mem n) (hw_mem n)
    have h_hi := Real.log_le_log (wordProd_pos hr0 _) hb.2
    have h_lo := Real.log_lt_log (mul_pos hrmin0 (Real.exp_pos _)) hb.1
    rw [show u n = Real.exp (-(n : ℝ)) from rfl, Real.log_exp] at h_hi
    rw [Real.log_mul hrmin0.ne' (Real.exp_pos _).ne', Real.log_exp] at h_lo
    exact ⟨by linarith, by linarith⟩
  have hm_atTop : Tendsto m atTop atTop := by
    have hle : ∀ n : ℕ, (n : ℝ) ≤ (m n : ℝ) * (-Real.log rmin) := fun n ↦ (hlog_bd n).1.trans
      (by rw [hsum_log r_abs hr0 n]; exact (Finset.sum_le_sum fun k _ ↦ neg_le_neg (Real.log_le_log
        hrmin0 (Finset.inf'_le r_abs (Finset.mem_univ _)))).trans_eq (by simp))
    rw [tendsto_atTop_atTop]; intro M; obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) * (-Real.log rmin))
    refine ⟨N, fun n hn ↦ ?_⟩; by_contra! hlt
    have hlog_neg : 0 < -Real.log rmin := neg_pos.mpr (Real.log_neg hrmin0
      ((Finset.inf'_le r_abs (Finset.mem_univ (Classical.arbitrary ι))).trans_lt (hr1 _)))
    nlinarith [hle n, show (m n : ℝ) < (M : ℝ) by exact_mod_cast hlt,
      show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hr_ratio : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (m n), -Real.log (r_abs (ω k))) /
      (n : ℝ)) atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := -Real.log rmin)).div_atTop tendsto_natCast_atTop_atTop))
    ((eventually_gt_atTop 0).mono fun n hn ↦ by
      rw [← hsum_log r_abs hr0 n]; exact (one_le_div (Nat.cast_pos.mpr hn)).mpr (hlog_bd n).1)
    ((eventually_gt_atTop 0).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [← hsum_log r_abs hr0 n, div_le_iff₀ hn_pos]
      exact (hlog_bd n).2.trans_eq (by field_simp [hn_pos.ne']))
  refine (((hω₁.comp hm_atTop).div (hω₂.comp hm_atTop) hχ_pos.ne').mul hr_ratio).congr' ?_
    |>.trans (by rw [mul_one])
  filter_upwards [eventually_gt_atTop 0, hm_atTop.eventually_gt_atTop 0] with n hn hmn
  have hχ_ne : ∑ k ∈ Finset.range (m n), -Real.log (r_abs (ω k)) ≠ 0 := (Finset.sum_pos
    (fun k _ ↦ neg_pos.mpr (Real.log_neg (hr0 _) (hr1 _)))
    (Finset.nonempty_range_iff.mpr hmn.ne')).ne'
  rw [hμC n, hsum_log p hp0 n]; dsimp only [Function.comp_def, Pi.div_apply]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', Nat.cast_ne_zero.mpr hmn.ne', hχ_ne]

/-- Upper measure Hausdorff dimension of a general SSC self-similar measure. -/
theorem upperMeasureHausdorffDim_selfSimilarMeasure_of_ssc [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i)) {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S)
    (hssc : SatisfiesSSC S (hIFS.attractor : Set X)) {p : ι → ℝ} (hp0 : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) : upperMeasureHausdorffDim (selfSimilarMeasure S p) =
      ENNReal.ofReal ((∑ i : ι, -p i * Real.log (p i)) / (∑ i : ι, -p i * Real.log |r i|)) :=
  (isExactDimensional_selfSimilarMeasure_of_ssc hsim hIFS hssc hp0 hp1).2.1

end ExactDimensionality

/-! ### Section 5: Maximal Separated SSC-Subsystem Approximation and Product Dimension -/

section SubsystemAndProductDim

variable {ι ι₁ ι₂ X Y : Type*}

/-- Every contracting-similarity IFS attractor has finite upper box-counting dimension bounded
above by the similarity dimension $\mathrm{similarityDim}(|r|)$. -/
theorem upperBoxDim_attractor_le_similarityDim [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i)) {r₀ : ℝ≥0}
    (hIFS : IsHyperbolicIFSWith r₀ S) : Metric.upperBoxDim (hIFS.attractor : Set X) ≤
      ENNReal.ofReal (similarityDim (fun i ↦ |r i|)) := by
  let r_abs := fun i ↦ |r i|; let s := similarityDim r_abs
  let K : Set X := (hIFS.attractor : Set X); have hr0 : ∀ i, 0 < r_abs i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r_abs i < 1 := fun i ↦ (hsim i).lt_one
  have hs0 : 0 ≤ s := similarityDim_nonneg r_abs; have hK_bd := hIFS.attractor.isCompact.isBounded
  by_cases hD0 : Metric.diam K ≤ 0
  · obtain ⟨x₀, hx₀⟩ := hIFS.attractor.nonempty
    have hK_eq : K = {x₀} := Set.Subsingleton.eq_singleton_of_mem (fun x hx y hy ↦ dist_le_zero.mp
      ((Metric.dist_le_diam_of_mem hK_bd hx hy).trans_eq (le_antisymm hD0 Metric.diam_nonneg))) hx₀
    exact (show Metric.upperBoxDim K = 0 by rw [hK_eq, Metric.upperBoxDim_singleton]) ▸ zero_le
  push Not at hD0; let rmin := Finset.univ.inf' Finset.univ_nonempty r_abs
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  let D := Metric.diam K; let s_nn : ℝ≥0 := ⟨s, hs0⟩
  let C_real : ℝ := max 1 (rmin ^ (-s) * D ^ s); let C : ℝ≥0 := ⟨C_real, by positivity⟩
  have hscale : Metric.HasBoxScaling C s_nn K := by
    refine Metric.hasBoxScaling_iff.mpr ⟨hK_bd, fun ε hε0 hε1 ↦ ?_⟩
    have h_enn : ENNReal.ofReal (C_real * (ε : ℝ)⁻¹ ^ s) =
        ((C * ε⁻¹ ^ (s_nn : ℝ) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv]; rfl
    by_cases hεD : D < (ε : ℝ)
    · have hed : Metric.ediam K ≤ (ε : ℝ≥0∞) :=
        (ENNReal.ofReal_toReal hK_bd.ediam_ne_top).symm ▸ (ENNReal.coe_nnreal_eq ε).symm ▸
          ENNReal.ofReal_le_ofReal hεD.le
      exact (by simpa using ENat.toENNReal_mono (Metric.coveringNumber_le_one_of_ediam_le hed) :
        (Metric.coveringNumber ε K : ℝ≥0∞) ≤ 1).trans (h_enn ▸ ENNReal.ofReal_one ▸
        ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (le_max_left 1 _)
          (Real.one_le_rpow ((one_le_inv₀ (NNReal.coe_pos.mpr hε0)).mpr
            (NNReal.coe_le_coe.mpr hε1)) hs0)))
    push Not at hεD; let u := (ε : ℝ) / D
    have hu : u ∈ Ioc (0 : ℝ) 1 := ⟨div_pos (NNReal.coe_pos.mpr hε0) hD0, (div_le_one hD0).mpr hεD⟩
    let W := stoppingWords r_abs u; obtain ⟨x₀, hx₀⟩ := hIFS.attractor.nonempty
    have hF_cov : Metric.IsCover ε K ((fun w : Word ι ↦ wordMap S w x₀) '' (W : Set (Word ι))) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]; rintro x hx
      have hπ := isCodingMap_ifsCodingMap hIFS; dsimp only [K] at hx; rw [← hπ.range_eq] at hx
      obtain ⟨ω, rfl⟩ := hx
      obtain ⟨w, ⟨hw, hseq⟩, _⟩ := existsUnique_stoppingWords_prefix hr0 hr1 hu ω
      refine mem_iUnion₂.mpr ⟨wordMap S w x₀, mem_image_of_mem _ hw, mem_closedBall.mpr <|
        (Metric.dist_le_diam_of_mem (hIFS.attractor.isCompact.image
          (continuous_wordMap hIFS.continuous w)).isBounded (mem_wordMap_image_of_seqRestrict
          hIFS hπ ω hseq) (mem_image_of_mem _ hx₀)).trans ?_⟩
      rw [diam_wordMap_image_of_isContractingSimilarity hsim w hK_bd]
      exact (mul_le_mul_of_nonneg_right (wordProd_stoppingWords_bounds hr0 hr1 hu hw).2
        hD0.le).trans_eq (div_mul_cancel₀ _ hD0.ne')
    have h1 : rmin ^ (-s) * u ^ (-s) = (rmin ^ (-s) * D ^ s) * (ε : ℝ)⁻¹ ^ s := by
      dsimp [u]; rw [div_eq_mul_inv, Real.mul_rpow (NNReal.coe_pos.mpr hε0).le (inv_nonneg.mpr
        hD0.le), Real.inv_rpow hD0.le, Real.rpow_neg (NNReal.coe_pos.mpr hε0).le,
        Real.rpow_neg hD0.le, Real.inv_rpow (NNReal.coe_pos.mpr hε0).le, inv_inv]; ring
    exact ((by simpa using ENat.toENNReal_mono ((hF_cov.coveringNumber_le_encard (by
      rintro _ ⟨w, _, rfl⟩
      exact ifsCell_subset_of_mapsTo (isCodingMap_ifsCodingMap hIFS).image_subset w
        (mem_image_of_mem _ hx₀))).trans ((Set.encard_image_le _ _).trans_eq
      (Set.encard_coe_eq_coe_finsetCard W))) : (Metric.coveringNumber ε K : ℝ≥0∞) ≤
      (W.card : ℝ≥0∞))).trans (h_enn ▸ ENNReal.ofReal_natCast W.card ▸ ENNReal.ofReal_le_ofReal
      ((card_stoppingWords_le hr0 hr1 hs0 (sum_rpow_similarityDim_eq_one hr0 hr1) hu).trans
      (h1 ▸ mul_le_mul_of_nonneg_right (le_max_right 1 _)
        (Real.rpow_nonneg (inv_nonneg.mpr (NNReal.coe_pos.mpr hε0).le) s))))
  exact (ENNReal.ofReal_coe_nnreal (p := s_nn) : ENNReal.ofReal s = s_nn) ▸
    Metric.upperBoxDim_le_of_hasBoxScaling hscale

/-- **Maximal separated SSC-subsystem approximation**: for $\sigma > 0$ with
$\sigma < (\overline{\dim}_{\mathrm{B}}(K)).\mathrm{toReal}$, there is a finite word subsystem
satisfying SSC with $K' \subseteq K$ and $\sigma < \mathrm{similarityDim}(|r_w|)$. -/
theorem exists_ssc_subsystem_of_lt_upperBoxDim [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ_lt : ENNReal.ofReal σ < Metric.upperBoxDim (hIFS.attractor : Set X)) :
    ∃ (W : Finset (Word ι)) (hW : W.Nonempty),
      let _ : Nonempty W := hW.coe_sort
      let T : W → X → X := fun w ↦ wordMap S w.1; let r' : W → ℝ := fun w ↦ wordProd r w.1
      (∀ w : W, IsContractingSimilarity |r' w| (T w)) ∧
      ∃ (r₀' : ℝ≥0) (hIFS' : IsHyperbolicIFSWith r₀' T),
        (hIFS'.attractor : Set X) ⊆ (hIFS.attractor : Set X) ∧
        SatisfiesSSC T (hIFS'.attractor : Set X) ∧ σ < similarityDim (fun w : W ↦ |r' w|) := by
  classical
  have _ := Fintype.ofFinite ι
  let r_abs := fun i ↦ |r i|; let K : Set X := (hIFS.attractor : Set X)
  have hr0 : ∀ i, 0 < r_abs i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r_abs i < 1 := fun i ↦ (hsim i).lt_one
  have hK_comp := hIFS.attractor.isCompact; have hK_bd := hK_comp.isBounded
  have hD0 : 0 < Metric.diam K := by
    by_contra! hle; obtain ⟨x₀, hx₀⟩ := hIFS.attractor.nonempty
    have hK_eq : K = {x₀} := Set.Subsingleton.eq_singleton_of_mem (fun x hx y hy ↦ dist_le_zero.mp
      ((Metric.dist_le_diam_of_mem hK_bd hx hy).trans_eq (le_antisymm hle Metric.diam_nonneg))) hx₀
    rw [show Metric.upperBoxDim K = 0 by rw [hK_eq, Metric.upperBoxDim_singleton]] at hσ_lt
    exact not_lt_zero hσ_lt
  let D := Metric.diam K; let rmin := Finset.univ.inf' Finset.univ_nonempty r_abs
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  let δ₀ : ℝ≥0 := ⟨min (1 / 2) (D / 2), (lt_min (by norm_num) (half_pos hD0)).le⟩
  have hcov_ne : Metric.coveringNumber δ₀ K ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
      (lt_min (by norm_num) (half_pos hD0)) hK_comp.totallyBounded)
  let M₀ : ℕ := (Metric.coveringNumber δ₀ K).toNat
  let C_real : ℝ := max ((3 * D / rmin) ^ σ + 1) (M₀ : ℝ)
  have hC_pos : 0 < C_real := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C : ℝ≥0 := ⟨C_real, hC_pos.le⟩; let σ_nn : ℝ≥0 := ⟨σ, hσ0.le⟩
  have hnot_scale : ¬ Metric.HasBoxScaling C σ_nn K := fun hsc ↦ by
    have hle := Metric.upperBoxDim_le_of_hasBoxScaling hsc
    rw [ENNReal.coe_nnreal_eq] at hle; exact (hle.trans_lt hσ_lt).false
  rw [Metric.hasBoxScaling_iff] at hnot_scale; push Not at hnot_scale
  obtain ⟨ε, hε0, hε1, hε_gt⟩ := hnot_scale hK_bd
  have h_enn : ∀ x : ℝ≥0, ((C * x⁻¹ ^ (σ_nn : ℝ) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (C_real * (x : ℝ)⁻¹ ^ σ) := fun x ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv]; rfl
  have hε_lt_δ₀ : ε < δ₀ := by
    by_contra! hδ_le
    have hcov_le : (Metric.coveringNumber ε K : ℝ≥0∞) ≤ (M₀ : ℝ≥0∞) := by
      simpa [M₀, ENat.natCast_toNat hcov_ne] using
        ENat.toENNReal_mono (Metric.coveringNumber_anti hδ_le)
    exact not_le_of_gt hε_gt (hcov_le.trans (h_enn ε ▸ ENNReal.ofReal_natCast M₀ ▸
      ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_mul_of_one_le_right hC_pos.le
        (Real.one_le_rpow ((one_le_inv₀ (NNReal.coe_pos.mpr hε0)).mpr
          (NNReal.coe_le_coe.mpr hε1)) hσ0.le)))))
  let u : ℝ := (ε : ℝ) / (3 * D); have hu_pos : 0 < u := div_pos (NNReal.coe_pos.mpr hε0)
    (by positivity)
  have hu_lt1 : u < 1 := (div_lt_one (by positivity)).mpr <| by
    linarith [(NNReal.coe_lt_coe.mpr hε_lt_δ₀).trans_le (min_le_right _ _)]
  have hu : u ∈ Ioc (0 : ℝ) 1 := ⟨hu_pos, hu_lt1.le⟩
  have hpack_ne : Metric.packingNumber ε K ≠ ⊤ := ne_top_of_le_ne_top (ne_top_of_le_ne_top
    (ENat.natCast_ne_top _) (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
      (half_pos (NNReal.coe_pos.mpr hε0)) hK_comp.totallyBounded)) (by
    have h1 := Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) K
    rw [show 2 * (ε / 2) = ε by ring] at h1
    exact h1.trans (Metric.externalCoveringNumber_le_coveringNumber (ε / 2) K))
  have hF_fin : (Metric.maximalSeparatedSet ε K).Finite := Set.encard_ne_top_iff.mp
    (by rw [Metric.encard_maximalSeparatedSet hpack_ne]; exact hpack_ne)
  let F : Finset X := hF_fin.toFinset; have hF_real : C_real * (ε : ℝ)⁻¹ ^ σ < (F.card : ℝ) := by
    have h1 := Metric.coveringNumber_le_packingNumber ε K
    rw [← Metric.encard_maximalSeparatedSet hpack_ne, ← hF_fin.coe_toFinset,
      Set.encard_coe_eq_coe_finsetCard] at h1
    by_contra! hle; exact absurd (ENNReal.ofReal_le_ofReal hle) (not_le_of_gt <| by
      simpa using (h_enn ε ▸ hε_gt).trans_le (by simpa using ENat.toENNReal_mono h1))
  have hF_ne : F.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; simp [h0] at hF_real
    linarith [mul_pos hC_pos (Real.rpow_pos_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hε0)) σ)]
  choose w_of hw_of_mem hx_of_mem using fun x : F ↦ show ∃ w ∈ stoppingWords r_abs u,
      x.1 ∈ wordMap S w '' K from by
    have hπ := isCodingMap_ifsCodingMap hIFS
    have hxK : x.1 ∈ K := Metric.maximalSeparatedSet_subset (hF_fin.mem_toFinset.mp x.2)
    dsimp only [K] at hxK; rw [← hπ.range_eq] at hxK; rcases hxK with ⟨ω, hω⟩
    obtain ⟨w, ⟨hw, hseq⟩, _⟩ := existsUnique_stoppingWords_prefix hr0 hr1 hu ω
    exact ⟨w, hw, hω ▸ mem_wordMap_image_of_seqRestrict hIFS hπ ω hseq⟩
  have hsep_F : ∀ x y : F, x.1 ≠ y.1 → (ε : ℝ) < dist x.1 y.1 := fun x y hne ↦ by
    have hed := Metric.isSeparated_maximalSeparatedSet (ε := ε) (A := K)
      (hF_fin.mem_toFinset.mp x.2) (hF_fin.mem_toFinset.mp y.2) hne
    by_contra! hle; exact hed.not_ge (by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal (p := ε)]; exact ENNReal.ofReal_le_ofReal hle)
  have hDu : 3 * D * u = (ε : ℝ) := by dsimp [u]; rw [mul_div_cancel₀ _ (by positivity)]
  have hdiam_le : ∀ w ∈ stoppingWords r_abs u, Metric.diam (wordMap S w '' K) ≤ D * u :=
    fun w hw ↦ by rw [diam_wordMap_image_of_isContractingSimilarity hsim w hK_bd, mul_comm]; exact
      mul_le_mul_of_nonneg_left (wordProd_stoppingWords_bounds hr0 hr1 hu hw).2 hD0.le
  have hw_inj : Function.Injective w_of := fun x y hxy ↦ by
    by_contra hne; have hsep := hsep_F x y (fun h ↦ hne (Subtype.ext h))
    have hdist_le : dist x.1 y.1 ≤ D * u := (Metric.dist_le_diam_of_mem
      (hK_comp.image (continuous_wordMap hIFS.continuous (w_of x))).isBounded
      (hx_of_mem x) (hxy ▸ hx_of_mem y)).trans (hdiam_le _ (hw_of_mem x))
    linarith [mul_pos hD0 hu_pos]
  let W : Finset (Word ι) := F.attach.image w_of
  have hW_ne : W.Nonempty := hF_ne.attach.image w_of
  let T : W → X → X := fun w ↦ wordMap S w.1; let r' : W → ℝ := fun w ↦ wordProd r w.1
  have hW_mem : ∀ w ∈ W, w ∈ stoppingWords r_abs u := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩; exact hw_of_mem x
  have hT_sim : ∀ w : W, IsContractingSimilarity |r' w| (T w) := fun w ↦
    ⟨by dsimp [r']; rw [abs_wordProd]; exact wordProd_pos hr0 w.1,
      by dsimp [r']; rw [abs_wordProd]; exact
        (wordProd_stoppingWords_bounds hr0 hr1 hu (hW_mem w.1 w.2)).2.trans_lt hu_lt1,
      fun a b ↦ by dsimp [T, r']; rw [abs_wordProd, dist_wordMap_of_isContractingSimilarity hsim]⟩
  have _ : Nonempty W := hW_ne.coe_sort
  let hIFS' := isHyperbolicIFSWith_of_isContractingSimilarity hT_sim
  have hK'_sub : (hIFS'.attractor : Set X) ⊆ K :=
    (congrArg SetLike.coe (IsHyperbolicIFSWith.attractor_eq hIFS')).subset.trans
      (attractor_subset_of_mapsTo hIFS'.isHyperbolicIFS hK_comp.isClosed hIFS.attractor.nonempty
        fun w _ hx ↦ ifsCell_subset_of_mapsTo (isCodingMap_ifsCodingMap hIFS).image_subset w.1
          (mem_image_of_mem _ hx))
  have hssc' : SatisfiesSSC T (hIFS'.attractor : Set X) := ⟨hIFS'.attractor.isCompact,
    hIFS'.attractor.nonempty, (by have h := iUnion_image_attractor hIFS'.isHyperbolicIFS
                                  rwa [← IsHyperbolicIFSWith.attractor_eq hIFS'] at h),
    fun w₁ w₂ hne ↦ by
      rcases Finset.mem_image.mp w₁.2 with ⟨x₁, _, hx₁⟩
      rcases Finset.mem_image.mp w₂.2 with ⟨x₂, _, hx₂⟩
      refine (Disjoint.mono (image_mono hK'_sub) (image_mono hK'_sub))
        (Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_)
      have hsep := hsep_F x₁ x₂ fun h ↦ hne (Subtype.ext
        (hx₁.symm.trans ((congrArg w_of (Subtype.ext h)).trans hx₂)))
      have d1 := (Metric.dist_le_diam_of_mem (hK_comp.image
        (continuous_wordMap hIFS.continuous w₁.1)).isBounded (hx₁ ▸ hx_of_mem x₁) ha₁).trans
        (hdiam_le w₁.1 (hW_mem w₁.1 w₁.2))
      have d2 := (Metric.dist_le_diam_of_mem (hK_comp.image
        (continuous_wordMap hIFS.continuous w₂.1)).isBounded ha₂ (hx₂ ▸ hx_of_mem x₂)).trans
        (hdiam_le w₂.1 (hW_mem w₂.1 w₂.2))
      linarith [dist_triangle x₁.1 a x₂.1, hDu, mul_pos hD0 hu_pos]⟩
  have hsum_gt : 1 < ∑ w : W, |r' w| ^ σ := by
    have hlow : ∀ w : W, (rmin * u) ^ σ < |r' w| ^ σ := fun w ↦ Real.rpow_lt_rpow
      (mul_pos hrmin0 hu_pos).le (by dsimp [r']; rw [abs_wordProd]; exact
        (wordProd_stoppingWords_bounds hr0 hr1 hu (hW_mem w.1 w.2)).1) hσ0
    have h2 : (rmin * u) ^ (-σ) < C_real * (ε : ℝ)⁻¹ ^ σ := by
      have hbase : (rmin * u)⁻¹ = (3 * D / rmin) * (ε : ℝ)⁻¹ := by
        rw [← hDu]; field_simp [show D ≠ 0 from hD0.ne', hrmin0.ne', hu_pos.ne']
      rw [Real.rpow_neg (mul_pos hrmin0 hu_pos).le, ← Real.inv_rpow (mul_pos hrmin0 hu_pos).le,
        hbase, Real.mul_rpow (by positivity) (inv_nonneg.mpr (NNReal.coe_pos.mpr hε0).le)]
      exact mul_lt_mul_of_pos_right ((lt_add_one _).trans_le (le_max_left _ _))
        (Real.rpow_pos_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hε0)) σ)
    calc (1 : ℝ) = (rmin * u) ^ (-σ) * (rmin * u) ^ σ := by
          rw [← Real.rpow_add (mul_pos hrmin0 hu_pos), neg_add_cancel, Real.rpow_zero]
      _ < (W.card : ℝ) * (rmin * u) ^ σ := mul_lt_mul_of_pos_right (by
          rw [Finset.card_image_of_injective _ hw_inj, Finset.card_attach]; exact h2.trans hF_real)
          (Real.rpow_pos_of_pos (mul_pos hrmin0 hu_pos) σ)
      _ = ∑ _w : W, (rmin * u) ^ σ := by simp
      _ < ∑ w : W, |r' w| ^ σ := Finset.sum_lt_sum (fun w _ ↦ (hlow w).le)
          ⟨⟨hW_ne.choose, hW_ne.choose_spec⟩, Finset.mem_univ _, hlow _⟩
  refine ⟨W, hW_ne, hT_sim, _, hIFS', hK'_sub, hssc', by
    by_contra! hle; have := Finset.sum_le_sum (s := (Finset.univ : Finset W)) fun w _ ↦
      Real.rpow_le_rpow_of_exponent_ge (hT_sim w).pos (hT_sim w).lt_one.le hle
    rw [sum_rpow_similarityDim_eq_one (fun w ↦ (hT_sim w).pos) (fun w ↦ (hT_sim w).lt_one)] at this
    linarith⟩

/-- **Exact coincidence $\dim_{\mathrm{H}}(K) = \overline{\dim}_{\mathrm{B}}(K)$** for any
contracting-similarity IFS attractor on a complete metric space. -/
theorem dimH_attractor_eq_upperBoxDim_of_isContractingSimilarity [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity |r i| (S i)) {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) :
    dimH (hIFS.attractor : Set X) = Metric.upperBoxDim (hIFS.attractor : Set X) := by
  have _ := Fintype.ofFinite ι; let K : Set X := (hIFS.attractor : Set X)
  refine le_antisymm (Metric.dimH_le_upperBoxDim K) ?_
  have htop : Metric.upperBoxDim K < ⊤ :=
    (upperBoxDim_attractor_le_similarityDim hsim hIFS).trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal htop.ne]; refine ENNReal.ofReal_le_of_le_toReal ?_; by_contra! hlt
  have hpos : 0 < (Metric.upperBoxDim K).toReal := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := exists_between (max_lt hlt hpos)
  have hσ0 : 0 < σ := (le_max_right _ _).trans_lt hσ_gt
  obtain ⟨W, hW_ne, hT_sim, _, hIFS', hK'_sub, hssc', hs_gt⟩ :=
    exists_ssc_subsystem_of_lt_upperBoxDim hsim hIFS hσ0
      (by rw [← ENNReal.ofReal_toReal htop.ne]; exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hσ_lt)
  have _ : Nonempty W := hW_ne.coe_sort
  linarith [(le_max_left (dimH K).toReal 0).trans_lt hσ_gt,
    (ENNReal.ofReal_lt_iff_lt_toReal hσ0.le ((Metric.dimH_le_upperBoxDim K).trans_lt htop).ne).mp
      ((((ENNReal.ofReal_lt_ofReal_iff (hσ0.trans hs_gt)).mpr hs_gt).trans_eq
        (dimH_attractor_eq_similarityDim_of_ssc hT_sim hIFS' hssc').symm).trans_le
        (dimH_mono hK'_sub))]

private lemma exists_frostman_selfSimilar_of_lt_dimH {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] {κ : Type*} [Finite κ] [Nonempty κ]
    {r : κ → ℝ} {S : κ → Z → Z} (hsim : ∀ i, IsContractingSimilarity |r i| (S i))
    {r₀ : ℝ≥0} (hIFS : IsHyperbolicIFSWith r₀ S) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ_lt : ENNReal.ofReal σ < Metric.upperBoxDim (hIFS.attractor : Set Z)) :
    ∃ (μ : Measure Z) (s : ℝ) (C : ℝ≥0), IsProbabilityMeasure μ ∧ σ < s ∧
      IsFrostmanMeasure μ s C 1 ∧ μ (hIFS.attractor : Set Z) = 1 := by
  have _ := Fintype.ofFinite κ; obtain ⟨W, hW_ne, hT_sim, _, hIFS', hK'_sub, hssc', hs_gt⟩ :=
    exists_ssc_subsystem_of_lt_upperBoxDim hsim hIFS hσ0 hσ_lt
  have _ : Nonempty W := hW_ne.coe_sort; let r' := fun w : W ↦ |wordProd r w.1|
  let s := similarityDim r'; have hr'0 : ∀ w, 0 < r' w := fun w ↦ (hT_sim w).pos
  have hr'1 : ∀ w, r' w < 1 := fun w ↦ (hT_sim w).lt_one; have hdim := sum_rpow_similarityDim_eq_one
    hr'0 hr'1; have hcard := two_le_card_of_sum_rpow_eq_one hr'0 hr'1 (hσ0.trans hs_gt) hdim
  let p := fun w : W ↦ r' w ^ s; let μ := selfSimilarMeasure (fun w : W ↦ wordMap S w.1) p
  have _ := isProbabilityMeasure_selfSimilarMeasure hIFS' (fun w ↦ Real.rpow_nonneg (hr'0 w).le s)
    hdim
  obtain ⟨C, _, hup⟩ := isUpperAhlforsRegularWith_selfSimilarMeasure_of_ssc hT_sim hIFS' hssc' hcard
  have hmass' : μ (hIFS'.attractor : Set Z) = 1 := by
    have hp := measure_univ (μ := μ)
    rwa [← measure_add_measure_compl hIFS'.attractor.isCompact.isClosed.measurableSet,
      selfSimilarMeasure_attractor_compl hIFS' p, add_zero] at hp
  exact ⟨μ, s, C, inferInstance, hs_gt, hup.isFrostmanMeasure zero_lt_one, le_antisymm
    ((measure_mono (subset_univ _)).trans_eq measure_univ) (hmass' ▸ measure_mono hK'_sub)⟩

/-- **Product Hausdorff dimension formula (`[Fa03, Corollary 7.4]`)**: for self-similar sets
$K \subseteq X$ and $L \subseteq Y$ on second-countable complete metric spaces,
$\dim_{\mathrm{H}}(K \times L) = \dim_{\mathrm{H}}(K) + \dim_{\mathrm{H}}(L)$. -/
theorem dimH_prod_eq_add_of_selfSimilar [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [SecondCountableTopology Y]
    [Finite ι₁] [Nonempty ι₁] [Finite ι₂] [Nonempty ι₂]
    {r₁ : ι₁ → ℝ} {S₁ : ι₁ → X → X} (hsim₁ : ∀ i, IsContractingSimilarity |r₁ i| (S₁ i))
    {r₀₁ : ℝ≥0} (hIFS₁ : IsHyperbolicIFSWith r₀₁ S₁)
    {r₂ : ι₂ → ℝ} {S₂ : ι₂ → Y → Y} (hsim₂ : ∀ j, IsContractingSimilarity |r₂ j| (S₂ j))
    {r₀₂ : ℝ≥0} (hIFS₂ : IsHyperbolicIFSWith r₀₂ S₂) :
    dimH ((hIFS₁.attractor : Set X) ×ˢ (hIFS₂.attractor : Set Y)) =
      dimH (hIFS₁.attractor : Set X) + dimH (hIFS₂.attractor : Set Y) := by
  have _ := Fintype.ofFinite ι₁; have _ := Fintype.ofFinite ι₂
  let K : Set X := (hIFS₁.attractor : Set X); let L : Set Y := (hIFS₂.attractor : Set Y)
  have hK_eq := dimH_attractor_eq_upperBoxDim_of_isContractingSimilarity hsim₁ hIFS₁
  have hL_eq := dimH_attractor_eq_upperBoxDim_of_isContractingSimilarity hsim₂ hIFS₂
  refine le_antisymm ((Metric.dimH_le_upperBoxDim _).trans ((Metric.upperBoxDim_prod_le K
    L).trans_eq (by rw [hK_eq, hL_eq]))) ?_
  by_cases hK0 : dimH K = 0
  · obtain ⟨x₀, hx₀⟩ := hIFS₁.attractor.nonempty
    rw [hK0, zero_add, ← (Isometry.of_dist_eq (fun _ _ ↦ by simp [Prod.dist_eq]) :
      Isometry (fun y : Y ↦ (x₀, y))).dimH_image L]
    exact dimH_mono (by rintro ⟨a, b⟩ ⟨y, hy, h⟩; cases h; exact ⟨hx₀, hy⟩)
  by_cases hL0 : dimH L = 0
  · obtain ⟨y₀, hy₀⟩ := hIFS₂.attractor.nonempty
    rw [hL0, add_zero, ← (Isometry.of_dist_eq (fun _ _ ↦ by simp [Prod.dist_eq]) :
      Isometry (fun x : X ↦ (x, y₀))).dimH_image K]
    exact dimH_mono (by rintro ⟨a, b⟩ ⟨x, hx, h⟩; cases h; exact ⟨hx, hy₀⟩)
  have hK_top : dimH K < ⊤ := hK_eq ▸
    (upperBoxDim_attractor_le_similarityDim hsim₁ hIFS₁).trans_lt ENNReal.ofReal_lt_top
  have hL_top : dimH L < ⊤ := hL_eq ▸
    (upperBoxDim_attractor_le_similarityDim hsim₂ hIFS₂).trans_lt ENNReal.ofReal_lt_top
  have hK_pos : 0 < (dimH K).toReal := ENNReal.toReal_pos hK0 hK_top.ne
  have hL_pos : 0 < (dimH L).toReal := ENNReal.toReal_pos hL0 hL_top.ne
  borelize X Y; have _ : BorelSpace (X × Y) := inferInstance
  rw [← ENNReal.ofReal_toReal hK_top.ne, ← ENNReal.ofReal_toReal hL_top.ne,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let σ₁ := max ((dimH K).toReal / 2) ((dimH K).toReal - (ε : ℝ) / 2)
  let σ₂ := max ((dimH L).toReal / 2) ((dimH L).toReal - (ε : ℝ) / 2)
  have hσ₁0 : 0 < σ₁ := lt_of_lt_of_le (half_pos hK_pos) (le_max_left _ _); have hσ₂0 : 0 < σ₂ :=
    lt_of_lt_of_le (half_pos hL_pos) (le_max_left _ _)
  obtain ⟨μ₁, s₁, _, _, hs₁_gt, hf₁, hm₁⟩ := exists_frostman_selfSimilar_of_lt_dimH hsim₁ hIFS₁
    hσ₁0 (by rw [← hK_eq, ← ENNReal.ofReal_toReal hK_top.ne]; exact (ENNReal.ofReal_lt_ofReal_iff
      hK_pos).mpr (max_lt (half_lt_self hK_pos) (sub_lt_self _ (half_pos (NNReal.coe_pos.mpr hε)))))
  obtain ⟨μ₂, s₂, _, _, hs₂_gt, hf₂, hm₂⟩ := exists_frostman_selfSimilar_of_lt_dimH hsim₂ hIFS₂
    hσ₂0 (by rw [← hL_eq, ← ENNReal.ofReal_toReal hL_top.ne]; exact (ENNReal.ofReal_lt_ofReal_iff
      hL_pos).mpr (max_lt (half_lt_self hL_pos) (sub_lt_self _ (half_pos (NNReal.coe_pos.mpr hε)))))
  have hprod_le : ENNReal.ofReal (σ₁ + σ₂) ≤ dimH (K ×ˢ L) :=
    (ENNReal.ofReal_le_ofReal (add_le_add hs₁_gt.le hs₂_gt.le)).trans (by simpa using
      (hf₁.prod (hσ₁0.trans hs₁_gt).le (hσ₂0.trans hs₂_gt).le hf₂).ofReal_le_dimH (by
        rw [Measure.prod_prod, hm₁, hm₂, mul_one]; exact one_ne_zero))
  have hle : (dimH K).toReal + (dimH L).toReal ≤ σ₁ + σ₂ + (ε : ℝ) := by
    linarith [le_max_right ((dimH K).toReal / 2) ((dimH K).toReal - (ε : ℝ) / 2),
      le_max_right ((dimH L).toReal / 2) ((dimH L).toReal - (ε : ℝ) / 2)]
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_add (add_pos hσ₁0 hσ₂0).le (NNReal.coe_nonneg ε),
    ENNReal.coe_nnreal_eq]; exact add_le_add_left hprod_le _

/-- **Planar product Hausdorff dimension (`[Fa03, Corollary 7.4]`) in $\mathbb{R}^2$**. -/
theorem dimH_prod_euclideanSpace_eq_add_of_selfSimilar [Finite ι₁] [Nonempty ι₁] [Finite ι₂]
    [Nonempty ι₂] {r₁ : ι₁ → ℝ} {S₁ : ι₁ → ℝ → ℝ}
    (hsim₁ : ∀ i, IsContractingSimilarity |r₁ i| (S₁ i)) {r₀₁ : ℝ≥0}
    (hIFS₁ : IsHyperbolicIFSWith r₀₁ S₁) {r₂ : ι₂ → ℝ} {S₂ : ι₂ → ℝ → ℝ}
    (hsim₂ : ∀ j, IsContractingSimilarity |r₂ j| (S₂ j)) {r₀₂ : ℝ≥0}
    (hIFS₂ : IsHyperbolicIFSWith r₀₂ S₂) : dimH {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ (hIFS₁.attractor : Set ℝ) ∧ p 1 ∈ (hIFS₂.attractor : Set ℝ)} =
      dimH (hIFS₁.attractor : Set ℝ) + dimH (hIFS₂.attractor : Set ℝ) := by
  let e : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![q.1, q.2]
  have he_sq : ∀ p q : ℝ × ℝ, dist (e p) (e q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
    fun p q ↦ by rw [EuclideanSpace.dist_sq_eq]; simp [e, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have he_lip : LipschitzWith (Real.toNNReal (Real.sqrt 2)) e := LipschitzWith.of_dist_le_mul
    fun p q ↦ by
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), ← Real.sqrt_sq dist_nonneg,
        ← Real.sqrt_sq (dist_nonneg (x := p)), ← Real.sqrt_mul (by norm_num), he_sq]
      have h1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have h2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
      exact Real.sqrt_le_sqrt <| by
        nlinarith [sq_abs (p.1 - q.1), sq_abs (p.2 - q.2), mul_self_le_mul_self (abs_nonneg _) h1,
          mul_self_le_mul_self (abs_nonneg _) h2]
  have he_anti : AntilipschitzWith 1 e := AntilipschitzWith.of_le_mul_dist fun p q ↦ by
    have h12 : ∀ a : ℝ, a ^ 2 ≤ dist (e p) (e q) ^ 2 → |a| ≤ dist (e p) (e q) := fun a h ↦ by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq dist_nonneg]; exact Real.sqrt_le_sqrt h
    simpa [Prod.dist_eq, Real.dist_eq] using max_le
      (h12 _ (by linarith [he_sq p q, sq_nonneg (p.2 - q.2)]))
      (h12 _ (by linarith [he_sq p q, sq_nonneg (p.1 - q.1)]))
  rw [← show e '' ((hIFS₁.attractor : Set ℝ) ×ˢ (hIFS₂.attractor : Set ℝ)) =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ (hIFS₁.attractor : Set ℝ) ∧ p 1 ∈ (hIFS₂.attractor : Set ℝ)} by
    ext p; simp only [mem_image, mem_prod, mem_ofPred_eq, Prod.exists, e]
    exact ⟨by rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨ha, hb⟩,
      fun ⟨h0, h1⟩ ↦ ⟨p 0, p 1, ⟨h0, h1⟩, by ext i; fin_cases i <;> simp⟩⟩,
    le_antisymm (he_lip.dimH_image_le _) (he_anti.le_dimH_image _)]
  exact dimH_prod_eq_add_of_selfSimilar hsim₁ hIFS₁ hsim₂ hIFS₂
end SubsystemAndProductDim
/-! ### Section 6: Positive Witnesses -/
section Witnesses
private lemma cantorIFS_sim_and_attractor :
    let r : Fin 2 → ℝ := fun _ ↦ 1 / 3; let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2 / 3
    (∀ i, 0 < r i) ∧ (∀ i, r i < 1) ∧ (∀ i, IsContractingSimilarity |r i| (affineSimIFS r t i)) ∧
      ((isHyperbolicIFSWith_affineSimIFS (r := r) (t := t) (fun _ ↦ by norm_num [r])
        (fun _ ↦ by norm_num [r])).attractor : Set ℝ) = Set.range (affineSimCodingMap r t) := by
  let r : Fin 2 → ℝ := fun _ ↦ 1 / 3; let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2 / 3
  have hr0 : ∀ i : Fin 2, 0 < r i := fun _ ↦ by norm_num
  have hr1 : ∀ i : Fin 2, r i < 1 := fun _ ↦ by norm_num
  exact ⟨hr0, hr1, fun i ↦ by
      simpa [r, abs_of_pos (hr0 i)] using
        isContractingSimilarity_affineSimIFS (t := t) hr0 hr1 i,
    (congrArg SetLike.coe (IsHyperbolicIFSWith.attractor_eq _)).trans (congrArg SetLike.coe
      (eq_attractor_of_iUnion_image_eq (isHyperbolicIFSWith_affineSimIFS hr0 hr1
        (t := t)).isHyperbolicIFS (B := ⟨⟨Set.range (affineSimCodingMap r t),
          isCompact_range_affineSimCodingMap hr0 hr1⟩, range_nonempty _⟩)
        (isCodingMap_affineSimCodingMap (t := t) hr0 hr1).attractor_eq_iUnion.symm)).symm⟩

/-- **Positive witness (middle-third Cantor set)**: `dimH C = upperBoxDim C = log 2 / log 3`. -/
theorem cantorIFS_dimH_and_upperBoxDim :
    let r : Fin 2 → ℝ := fun _ ↦ 1 / 3; let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2 / 3
    let C : Set ℝ := Set.range (affineSimCodingMap r t)
    dimH C = ENNReal.ofReal (Real.log 2 / Real.log 3) ∧
      Metric.upperBoxDim C = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  obtain ⟨hr0, hr1, hsim, hK⟩ := cantorIFS_sim_and_attractor
  obtain ⟨_, h2, _, _, h5, _, _, _⟩ := dimH_and_boxDim_and_hausdorffMeasure_of_ssc hsim
    (isHyperbolicIFSWith_affineSimIFS hr0 hr1) (hK ▸ satisfiesSSC_cantorIFS)
  rw [hK, show similarityDim (fun _ : Fin 2 ↦ |(1 / 3 : ℝ)|) = Real.log 2 / Real.log 3 from by
    simpa [show -Real.log (1 / 3 : ℝ) = Real.log 3 by rw [one_div, Real.log_inv, neg_neg]] using
      similarityDim_const (ι := Fin 2) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)] at h2 h5
  exact ⟨h2, h5⟩

/-- **Positive witness (Cantor product `[Fa03, Corollary 7.4]`)**:
`dimH (C ×ˢ C) = ENNReal.ofReal (2 * Real.log 2 / Real.log 3)`. -/
theorem cantorIFS_prod_dimH_eq :
    let r : Fin 2 → ℝ := fun _ ↦ 1 / 3; let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2 / 3
    let C : Set ℝ := Set.range (affineSimCodingMap r t)
    dimH (C ×ˢ C) = ENNReal.ofReal (2 * Real.log 2 / Real.log 3) := by
  let r : Fin 2 → ℝ := fun _ ↦ 1 / 3; let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2 / 3
  obtain ⟨hr0, hr1, hsim, hK⟩ := cantorIFS_sim_and_attractor
  have hIFS := isHyperbolicIFSWith_affineSimIFS (r := r) (t := t) hr0 hr1
  have hprod := dimH_prod_eq_add_of_selfSimilar hsim hIFS hsim hIFS; dsimp only; rw [hK] at hprod
  rw [hprod, cantorIFS_dimH_and_upperBoxDim.1, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]; congr 1; ring
end Witnesses
end Dynamics
end
