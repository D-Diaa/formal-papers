module

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.MeasureTheory.Constructions.CaratheodoryRoot

import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Carathéodory Measurable Maximum Theorem and Compact Kuratowski–Ryll-Nardzewski Selection

This module develops Aliprantis–Border's Carathéodory measurable maximum theorem (Theorem 18.19)
and the completeness-free compact-valued Kuratowski–Ryll-Nardzewski measurable selection theorem
on separable metrizable Borel spaces, without assuming completeness of the codomain metric space
or completeness of the base measurable space $(S, \Sigma)$.

Specifically:

- **Closed-preimage measurability and Effros measurability**: defines
  `MeasureTheory.IsClosedPreimageMeasurable`, proves that closed-preimage measurability implies
  `MeasureTheory.IsEffrosMeasurable` on any pseudo-metrizable space (writing open sets as
  countable unions of closed sets), and establishes the converse for compact-valued
  correspondences via `Metric.infEDist` neighborhoods and sequential compactness.
- **Compact-valued Kuratowski–Ryll-Nardzewski selection without completeness**: proves
  `MeasureTheory.exists_measurableSelection_of_isCompact_of_isEffrosMeasurable` for nonempty
  compact-valued Effros-measurable correspondences into arbitrary separable metrizable Borel
  spaces $(X, \mathcal{B}(X))$, extracting pointwise limits of measurable dense-point Cauchy
  approximants inside compact fibers rather than invoking metric completeness of $X$.
- **Carathéodory measurable maximum theorem (Aliprantis–Border Theorem 18.19)**: for a nonempty
  compact-valued Effros-measurable correspondence $\varphi : S \to \mathcal{P}(X)$ and a
  Carathéodory objective $f : S \to X \to \mathbb{R}$, proves measurability of the optimal value
  function `MeasureTheory.correspondenceSup`, nonemptiness, compactness, closed-preimage
  measurability, and Effros measurability of `MeasureTheory.argmaxCorrespondence`, and extracts a
  measurable maximizer selector `MeasureTheory.caratheodoryMeasurableArgmaxSelector`.
- **Benchmark witnesses on $[0, 1] \subset \mathbb{R}$**: provides a discontinuous Carathéodory
  correspondence on $[0, 1]$ falling outside Berge's continuous theorem yet admitting a measurable
  maximizer selector, alongside sharp counterexamples demonstrating failure of argmax selection
  without compactness, failure of value/argmax measurability without Effros measurability, and
  failure of closed-preimage measurability for Effros-measurable non-compact fibers.

## Main declarations

- `MeasureTheory.IsClosedPreimageMeasurable`,
  `MeasureTheory.isClosedPreimageMeasurable_def`,
  `MeasureTheory.isClosedPreimageMeasurable_iff`,
  `MeasureTheory.IsClosedPreimageMeasurable.measurableSet_preimage`,
  `MeasureTheory.isClosedPreimageMeasurable_const`,
  `MeasureTheory.IsClosedPreimageMeasurable.isEffrosMeasurable`,
  `MeasureTheory.IsEffrosMeasurable.isClosedPreimageMeasurable_of_isCompact`,
  `MeasureTheory.isClosedPreimageMeasurable_iff_isEffrosMeasurable_of_isCompact`: closed-preimage
  measurability and its equivalence with Effros measurability for compact-valued correspondences
  into pseudo-metrizable spaces.
- `MeasureTheory.exists_measurableSelection_of_isCompact_of_isEffrosMeasurable`: compact-valued
  Kuratowski–Ryll-Nardzewski measurable selection into separable metrizable Borel spaces without
  metric completeness.
- `MeasureTheory.argmaxCorrespondence_nonempty_of_isCompact`,
  `MeasureTheory.isCompact_argmaxCorrespondence_of_isCompact`,
  `MeasureTheory.measurable_correspondenceSup_of_isCaratheodoryMap`,
  `MeasureTheory.isClosedPreimageMeasurable_argmaxCorrespondence_of_isCaratheodoryMap`,
  `MeasureTheory.isEffrosMeasurable_argmaxCorrespondence_of_isCaratheodoryMap`,
  `MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_isCaratheodoryMap`,
  `MeasureTheory.caratheodoryMeasurableArgmaxSelector`,
  `MeasureTheory.caratheodoryMeasurableArgmaxSelector_def`,
  `MeasureTheory.measurable_caratheodoryMeasurableArgmaxSelector`,
  `MeasureTheory.caratheodoryMeasurableArgmaxSelector_mem_argmaxCorrespondence`,
  `MeasureTheory.caratheodoryMeasurableArgmaxSelector_mem`,
  `MeasureTheory.caratheodoryMeasurableArgmaxSelector_apply_eq_correspondenceSup`: Aliprantis–Border
  Theorem 18.19 (Carathéodory measurable maximum theorem).
- `MeasureTheory.unitIntervalStepCorr`, `MeasureTheory.unitIntervalStepObj`,
  `MeasureTheory.isEffrosMeasurable_unitIntervalStepCorr`,
  `MeasureTheory.isCaratheodoryMap_unitIntervalStepObj`,
  `MeasureTheory.not_upperHemicontinuous_unitIntervalStepCorr`,
  `MeasureTheory.correspondenceSup_unitIntervalStep`,
  `MeasureTheory.argmaxCorrespondence_unitIntervalStep`,
  `MeasureTheory.caratheodoryMeasurableArgmaxSelector_unitIntervalStep`,
  `MeasureTheory.argmaxCorrespondence_unitIntervalIco_eq_empty`,
  `MeasureTheory.not_exists_measurable_mem_argmaxCorrespondence_unitIntervalIco`,
  `MeasureTheory.not_isEffrosMeasurable_bot_singleton_unitInterval`,
  `MeasureTheory.not_measurable_correspondenceSup_bot_singleton_unitInterval`,
  `MeasureTheory.not_isEffrosMeasurable_argmaxCorrespondence_bot_singleton_unitInterval`,
  `MeasureTheory.not_exists_measurable_argmax_bot_singleton_unitInterval`,
  `MeasureTheory.isEffrosMeasurable_bot_openClosed_unitInterval`,
  `MeasureTheory.not_isClosedPreimageMeasurable_bot_openClosed_unitInterval`: positive and negative
  benchmark witnesses on $[0, 1] \subset \mathbb{R}$.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped ENNReal Topology

namespace MeasureTheory

section ClosedPreimageMeasurability

variable {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]

/-- Let $(S, \Sigma)$ be a measurable space and let $X$ be a topological space. A set-valued map
$\Phi : S \to \mathcal{P}(X)$ is *closed-preimage measurable* (strongly measurable in the sense of
Aliprantis–Border) if $\Phi^{-1}(K) = \{s \in S \mid \Phi(s) \cap K \neq \emptyset\}$ is
measurable for every closed set $K \subseteq X$. -/
def IsClosedPreimageMeasurable (Φ : S → Set X) : Prop :=
  ∀ K : Set X, IsClosed K → MeasurableSet (SetValuedMap.preimage Φ K)

/-- Definitional formula for `MeasureTheory.IsClosedPreimageMeasurable`. -/
lemma isClosedPreimageMeasurable_def (Φ : S → Set X) :
    IsClosedPreimageMeasurable Φ =
      ∀ K : Set X, IsClosed K → MeasurableSet (SetValuedMap.preimage Φ K) :=
  rfl

/-- A set-valued map $\Phi : S \to \mathcal{P}(X)$ is closed-preimage measurable if and only if
$\Phi^{-1}(K)$ is measurable in $S$ for every closed subset $K \subseteq X$. -/
@[simp, grind =]
lemma isClosedPreimageMeasurable_iff {Φ : S → Set X} :
    IsClosedPreimageMeasurable Φ ↔
      ∀ K : Set X, IsClosed K → MeasurableSet (SetValuedMap.preimage Φ K) :=
  Iff.rfl

/-- Projection lemma: for a closed-preimage measurable map $\Phi$ and a closed set $K \subseteq X$,
$\Phi^{-1}(K)$ is measurable in $S$. -/
lemma IsClosedPreimageMeasurable.measurableSet_preimage {Φ : S → Set X}
    (hΦ : IsClosedPreimageMeasurable Φ) {K : Set X} (hK : IsClosed K) :
    MeasurableSet (SetValuedMap.preimage Φ K) :=
  hΦ K hK

/-- Any constant set-valued map $s \mapsto A$ is closed-preimage measurable. -/
lemma isClosedPreimageMeasurable_const (A : Set X) :
    IsClosedPreimageMeasurable (fun _ : S ↦ A) := by
  intro K _
  by_cases h : (A ∩ K).Nonempty
  · convert MeasurableSet.univ
    exact Set.eq_univ_of_forall fun _ ↦ h
  · convert MeasurableSet.empty
    ext s
    simp [h]

/-- On a pseudo-metrizable space $X$, every closed-preimage measurable correspondence
$\Phi : S \to \mathcal{P}(X)$ is Effros measurable (weakly measurable). -/
theorem IsClosedPreimageMeasurable.isEffrosMeasurable [PseudoMetrizableSpace X]
    {Φ : S → Set X} (hΦ : IsClosedPreimageMeasurable Φ) :
    IsEffrosMeasurable Φ := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  rw [isEffrosMeasurable_iff]
  intro U hU
  obtain ⟨F, hF_closed, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  rw [← hFU, SetValuedMap.preimage_iUnion]
  exact MeasurableSet.iUnion fun n ↦ hΦ (F n) (hF_closed n)

private lemma tendsto_ennreal_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have h : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 (0 : ℝ≥0∞)) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- On a pseudo-metrizable space $X$, every Effros-measurable correspondence $\Phi : S \to
\mathcal{P}(X)$ with compact values is closed-preimage measurable. -/
theorem IsEffrosMeasurable.isClosedPreimageMeasurable_of_isCompact [PseudoMetrizableSpace X]
    {Φ : S → Set X} (hΦ_comp : ∀ s, IsCompact (Φ s)) (hΦ_meas : IsEffrosMeasurable Φ) :
    IsClosedPreimageMeasurable Φ := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  rw [isEffrosMeasurable_iff] at hΦ_meas
  intro K hK
  let U : ℕ → Set X := fun n ↦ {x : X | Metric.infEDist x K < ((n : ℝ≥0∞) + 1)⁻¹}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_Iio.preimage Metric.continuous_infEDist
  have h_eq : SetValuedMap.preimage Φ K = ⋂ n : ℕ, SetValuedMap.preimage Φ (U n) := by
    ext s
    simp only [SetValuedMap.mem_preimage_iff, mem_iInter]
    constructor
    · rintro ⟨x, hxΦ, hxK⟩ n
      refine ⟨x, hxΦ, ?_⟩
      change Metric.infEDist x K < ((n : ℝ≥0∞) + 1)⁻¹
      rw [Metric.infEDist_zero_of_mem hxK]
      exact ENNReal.inv_pos.mpr
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    · intro h
      have hx_ex : ∀ n : ℕ, ∃ x ∈ Φ s, Metric.infEDist x K < ((n : ℝ≥0∞) + 1)⁻¹ :=
        fun n ↦ h n
      choose x hxΦ hxU using hx_ex
      obtain ⟨x₀, hx₀Φ, φ, hφ_mono, hφ_lim⟩ := (hΦ_comp s).isSeqCompact hxΦ
      refine ⟨x₀, hx₀Φ, ?_⟩
      have h_inf_lim : Tendsto (fun j ↦ Metric.infEDist (x (φ j)) K) atTop
          (𝓝 (Metric.infEDist x₀ K)) :=
        (Metric.continuous_infEDist.tendsto x₀).comp hφ_lim
      have h_inv_lim : Tendsto (fun j ↦ ((φ j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (0 : ℝ≥0∞)) :=
        tendsto_ennreal_inv_nat_add_one.comp hφ_mono.tendsto_atTop
      have h_zero : Metric.infEDist x₀ K = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto h_inf_lim h_inv_lim
          (Eventually.of_forall fun j ↦ (hxU (φ j)).le)) bot_le
      exact (Metric.mem_iff_infEDist_zero_of_closed hK).mpr h_zero
  rw [h_eq]
  exact MeasurableSet.iInter fun n ↦ hΦ_meas (U n) (hU_open n)

/-- On a pseudo-metrizable space $X$, a compact-valued correspondence $\Phi : S \to \mathcal{P}(X)$
is closed-preimage measurable if and only if it is Effros measurable. -/
theorem isClosedPreimageMeasurable_iff_isEffrosMeasurable_of_isCompact [PseudoMetrizableSpace X]
    {Φ : S → Set X} (hΦ_comp : ∀ s, IsCompact (Φ s)) :
    IsClosedPreimageMeasurable Φ ↔ IsEffrosMeasurable Φ :=
  ⟨IsClosedPreimageMeasurable.isEffrosMeasurable,
    IsEffrosMeasurable.isClosedPreimageMeasurable_of_isCompact hΦ_comp⟩

end ClosedPreimageMeasurability

section CompactKuratowskiRyllNardzewski

section CompactSelectionHelpers

variable {S X : Type*} [MetricSpace X]

private def compactSelStartPred (Φ : S → Set X) (d : ℕ → X) (s : S) (k : ℕ) : Prop :=
  (Φ s ∩ Metric.ball (d k) 1).Nonempty

private def compactSelStepPred (Φ : S → Set X) (d : ℕ → X) (n j : ℕ) (s : S) (k : ℕ) : Prop :=
  (Φ s ∩ (Metric.ball (d k) ((2⁻¹ : ℝ) ^ (n + 1)) ∩ Metric.ball (d j) ((2⁻¹ : ℝ) ^ n))).Nonempty ∨
    ¬ (Φ s ∩ Metric.ball (d j) ((2⁻¹ : ℝ) ^ n)).Nonempty

private lemma exists_compactSelStartPred {Φ : S → Set X} {d : ℕ → X} (hd : DenseRange d)
    (hne : ∀ s, (Φ s).Nonempty) (s : S) : ∃ k, compactSelStartPred Φ d s k := by
  obtain ⟨y, hy⟩ := hne s
  obtain ⟨k, hk⟩ := hd.exists_dist_lt y one_pos
  exact ⟨k, y, hy, Metric.mem_ball.mpr hk⟩

private lemma exists_compactSelStepPred {Φ : S → Set X} {d : ℕ → X} (hd : DenseRange d)
    (n j : ℕ) (s : S) : ∃ k, compactSelStepPred Φ d n j s k := by
  by_cases h : (Φ s ∩ Metric.ball (d j) ((2⁻¹ : ℝ) ^ n)).Nonempty
  · obtain ⟨y, hyΦ, hyj⟩ := h
    obtain ⟨k, hk⟩ := hd.exists_dist_lt y (pow_pos (inv_pos.mpr two_pos) (n + 1))
    exact ⟨k, Or.inl ⟨y, hyΦ, Metric.mem_ball.mpr hk, hyj⟩⟩
  · exact ⟨0, Or.inr h⟩

private noncomputable def compactSelIndex {Φ : S → Set X} {d : ℕ → X} (hd : DenseRange d)
    (hne : ∀ s, (Φ s).Nonempty) : ℕ → S → ℕ
  | 0, s => @Nat.find _ (Classical.decPred _) (exists_compactSelStartPred hd hne s)
  | n + 1, s => @Nat.find _ (Classical.decPred _)
      (exists_compactSelStepPred (Φ := Φ) hd n (compactSelIndex hd hne n s) s)

private lemma compactSelIndex_nonempty {Φ : S → Set X} {d : ℕ → X} (hd : DenseRange d)
    (hne : ∀ s, (Φ s).Nonempty) (n : ℕ) (s : S) :
    (Φ s ∩ Metric.ball (d (compactSelIndex hd hne n s)) ((2⁻¹ : ℝ) ^ n)).Nonempty := by
  induction n with
  | zero =>
    simpa [compactSelIndex, compactSelStartPred] using
      @Nat.find_spec _ (Classical.decPred _) (exists_compactSelStartPred hd hne s)
  | succ n ih =>
    have h := @Nat.find_spec _ (Classical.decPred _)
      (exists_compactSelStepPred (Φ := Φ) hd n (compactSelIndex hd hne n s) s)
    rcases h with ⟨y, hyΦ, hy, -⟩ | h
    · exact ⟨y, hyΦ, hy⟩
    · exact absurd ih h

private lemma dist_compactSelIndex_succ_le {Φ : S → Set X} {d : ℕ → X} (hd : DenseRange d)
    (hne : ∀ s, (Φ s).Nonempty) (n : ℕ) (s : S) :
    dist (d (compactSelIndex hd hne n s)) (d (compactSelIndex hd hne (n + 1) s)) ≤
      4 / 2 / 2 ^ n := by
  have h := @Nat.find_spec _ (Classical.decPred _)
    (exists_compactSelStepPred (Φ := Φ) hd n (compactSelIndex hd hne n s) s)
  rcases h with ⟨y, -, hy₁, hy₀⟩ | h
  · have hy₁' : dist y (d (compactSelIndex hd hne (n + 1) s)) < (2⁻¹ : ℝ) ^ (n + 1) := hy₁
    have hy₀' : dist y (d (compactSelIndex hd hne n s)) < (2⁻¹ : ℝ) ^ n := hy₀
    have htri := dist_triangle_left (d (compactSelIndex hd hne n s))
      (d (compactSelIndex hd hne (n + 1) s)) y
    have hpow : (2⁻¹ : ℝ) ^ (n + 1) + (2⁻¹ : ℝ) ^ n = 3 / 2 * (2 ^ n)⁻¹ := by
      rw [pow_succ, inv_pow]
      ring
    have hfour : (4 : ℝ) / 2 / 2 ^ n = 2 * (2 ^ n)⁻¹ := by ring
    have hpos : (0 : ℝ) < (2 ^ n)⁻¹ := by positivity
    linarith
  · exact absurd (compactSelIndex_nonempty hd hne n s) h

private lemma measurable_compactSelIndex [MeasurableSpace S] {Φ : S → Set X} {d : ℕ → X}
    (hd : DenseRange d) (hne : ∀ s, (Φ s).Nonempty) (hΦ : IsEffrosMeasurable Φ) (n : ℕ) :
    Measurable (compactSelIndex hd hne n) := by
  classical
  rw [isEffrosMeasurable_iff] at hΦ
  induction n with
  | zero =>
    exact measurable_find (exists_compactSelStartPred hd hne) fun k ↦
      hΦ (Metric.ball (d k) 1) Metric.isOpen_ball
  | succ n ih =>
    have hstep : Measurable fun q : S × ℕ ↦
        @Nat.find _ (Classical.decPred _) (exists_compactSelStepPred (Φ := Φ) hd n q.2 q.1) :=
      measurable_from_prod_countable_left fun j ↦
        measurable_find (exists_compactSelStepPred hd n j) fun k ↦
          (hΦ _ (Metric.isOpen_ball.inter Metric.isOpen_ball)).union
            (hΦ _ Metric.isOpen_ball).compl
    exact hstep.comp (measurable_id.prodMk ih)

end CompactSelectionHelpers

/-- **Compact-Valued Kuratowski–Ryll-Nardzewski Selection Without Completeness**: let $(S, \Sigma)$
be an arbitrary measurable space and let $X$ be a separable metrizable space equipped with its Borel
$\sigma$-algebra (without assuming completeness of $X$ or of $\Sigma$). Every Effros-measurable
correspondence $\Phi : S \to \mathcal{P}(X)$ with nonempty compact values admits a measurable
selector $\sigma : S \to X$ with $\sigma(s) \in \Phi(s)$ for all $s \in S$. -/
theorem exists_measurableSelection_of_isCompact_of_isEffrosMeasurable {S X : Type*}
    [MeasurableSpace S] [TopologicalSpace X] [SeparableSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {Φ : S → Set X}
    (hΦ_ne : ∀ s, (Φ s).Nonempty) (hΦ_comp : ∀ s, IsCompact (Φ s))
    (hΦ_meas : IsEffrosMeasurable Φ) :
    ∃ σ : S → X, Measurable σ ∧ ∀ s, σ s ∈ Φ s := by
  rcases isEmpty_or_nonempty S with _ | ⟨⟨s₀⟩⟩
  · exact ⟨isEmptyElim, measurable_of_empty _, isEmptyElim⟩
  · have : Nonempty X := (hΦ_ne s₀).nonempty
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    let f : ℕ → S → X := fun n s ↦ d (compactSelIndex hd hΦ_ne n s)
    have hcauchy : ∀ s : S, CauchySeq (fun n ↦ f n s) := fun s ↦
      cauchySeq_of_le_geometric_two (dist_compactSelIndex_succ_le hd hΦ_ne · s)
    have h_exists_lim : ∀ s : S, ∃ x ∈ Φ s, Tendsto (fun n ↦ f n s) atTop (𝓝 x) := fun s ↦ by
      have hy_ex : ∀ n : ℕ, ∃ y ∈ Φ s, dist (f n s) y < (2⁻¹ : ℝ) ^ n := fun n ↦ by
        obtain ⟨y, hyΦ, hyB⟩ := compactSelIndex_nonempty hd hΦ_ne n s
        exact ⟨y, hyΦ, by simpa [f, Metric.mem_ball, dist_comm] using hyB⟩
      choose y hyΦ hy_dist using hy_ex
      have hy_cauchy : CauchySeq y := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have h_pow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        obtain ⟨N₁, hN₁⟩ := (h_pow.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity)))
          |> Eventually.exists_forall_of_atTop
        obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp (hcauchy s) (ε / 3) (by positivity)
        refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
        have hm1 : (2⁻¹ : ℝ) ^ m < ε / 3 := hN₁ m ((le_max_left N₁ N₂).trans hm)
        have hn1 : (2⁻¹ : ℝ) ^ n < ε / 3 := hN₁ n ((le_max_left N₁ N₂).trans hn)
        have hmn : dist (f m s) (f n s) < ε / 3 :=
          hN₂ m ((le_max_right N₁ N₂).trans hm) n ((le_max_right N₁ N₂).trans hn)
        have htri : dist (y m) (y n) ≤
            dist (y m) (f m s) + dist (f m s) (f n s) + dist (f n s) (y n) := by
          calc
            dist (y m) (y n) ≤ dist (y m) (f n s) + dist (f n s) (y n) := dist_triangle _ _ _
            _ ≤ dist (y m) (f m s) + dist (f m s) (f n s) + dist (f n s) (y n) := by
              gcongr
              exact dist_triangle _ _ _
        rw [dist_comm (y m) (f m s)] at htri
        linarith [hy_dist m, hy_dist n]
      obtain ⟨x, hxΦ, hy_lim⟩ := (hΦ_comp s).isSeqCompact.exists_tendsto hyΦ hy_cauchy
      refine ⟨x, hxΦ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      have h_pow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      filter_upwards [h_pow.eventually (gt_mem_nhds (half_pos hε)),
        (Metric.tendsto_nhds.mp hy_lim) (ε / 2) (half_pos hε)] with n hn₁ hn₂
      exact (dist_triangle (f n s) (y n) x).trans_lt (by linarith [hy_dist n])
    let σ : S → X := fun s ↦ limUnder atTop (fun n ↦ f n s)
    have hσ_lim : ∀ s : S, Tendsto (fun n ↦ f n s) atTop (𝓝 (σ s)) := fun s ↦
      (h_exists_lim s).elim fun x ⟨_, hx⟩ ↦ tendsto_nhds_limUnder ⟨x, hx⟩
    refine ⟨σ, measurable_of_tendsto_metrizable
      (fun n ↦ measurable_from_nat.comp (measurable_compactSelIndex hd hΦ_ne hΦ_meas n))
      (tendsto_pi_nhds.mpr hσ_lim), fun s ↦ ?_⟩
    obtain ⟨x, hxΦ, hx_lim⟩ := h_exists_lim s
    rwa [tendsto_nhds_unique (hσ_lim s) hx_lim]

end CompactKuratowskiRyllNardzewski

section CaratheodoryMaximumTheorem

section CompactArgmaxFibers

variable {S X : Type*} [TopologicalSpace X]

/-- If $\varphi(s)$ is nonempty and compact and $f(s, \cdot)$ is continuous on $\varphi(s)$, then
the argmax set $\varphi^*(s)$ is nonempty. -/
theorem argmaxCorrespondence_nonempty_of_isCompact {φ : S → Set X} {f : S → X → ℝ} {s : S}
    (hne : (φ s).Nonempty) (hcomp : IsCompact (φ s)) (hfs : ContinuousOn (f s) (φ s)) :
    (argmaxCorrespondence φ f s).Nonempty :=
  (hcomp.exists_isMaxOn hne hfs).imp fun _ ha ↦ ha

/-- If $\varphi(s)$ is compact and $f(s, \cdot)$ is continuous on $\varphi(s)$, then the argmax
set $\varphi^*(s)$ is compact. -/
theorem isCompact_argmaxCorrespondence_of_isCompact {φ : S → Set X} {f : S → X → ℝ} {s : S}
    (hcomp : IsCompact (φ s)) (hfs : ContinuousOn (f s) (φ s)) :
    IsCompact (argmaxCorrespondence φ f s) := by
  have h_closed_sub : IsClosed {x : ↥(φ s) | correspondenceSup φ f s ≤ f s x.1} :=
    isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp hfs)
  have : CompactSpace ↥(φ s) := isCompact_iff_compactSpace.mp hcomp
  have h_eq : Subtype.val '' {x : ↥(φ s) | correspondenceSup φ f s ≤ f s x.1} =
      argmaxCorrespondence φ f s := by
    ext x
    rw [mem_image]
    refine ⟨?_, fun hx ↦ ⟨⟨x, hx.1⟩,
      (eq_correspondenceSup_of_mem_argmaxCorrespondence hcomp hfs hx).symm.le, rfl⟩⟩
    rintro ⟨⟨x, hxφ⟩, hle, rfl⟩
    rw [mem_argmaxCorrespondence_iff_eq_correspondenceSup hcomp hfs]
    exact ⟨hxφ, le_antisymm (le_correspondenceSup_of_mem hcomp hfs hxφ) hle⟩
  rw [← h_eq]
  exact h_closed_sub.isCompact.image continuous_subtype_val

end CompactArgmaxFibers

section CaratheodoryMeasurability

variable {S X : Type*} [MeasurableSpace S] [TopologicalSpace X] [SeparableSpace X]
  [MetrizableSpace X]

private lemma exists_nat_inv_add_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ((n : ℝ) + 1)⁻¹ < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  exact ⟨n, inv_lt_of_inv_lt₀ hε (hn.trans (lt_add_one (n : ℝ)))⟩

/-- **Aliprantis–Border Theorem 18.19 (Value Measurability)**: let $(S, \Sigma)$ be an arbitrary
measurable space, let $X$ be a separable metrizable space, let $\varphi : S \to \mathcal{P}(X)$
be an Effros-measurable correspondence with nonempty compact values, and let
$f : S \to X \to \mathbb{R}$ be a Carathéodory map. Then the optimal value function
$m(s) = \sup_{x \in \varphi(s)} f(s, x)$ is $(\Sigma, \mathcal{B}(\mathbb{R}))$-measurable. -/
theorem measurable_correspondenceSup_of_isCaratheodoryMap {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) :
    Measurable (correspondenceSup φ f) := by
  rcases isEmpty_or_nonempty S with _ | ⟨⟨s₀⟩⟩
  · exact measurable_of_empty _
  · have : Nonempty X := (hφ_ne s₀).nonempty
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    have hφ_closed_meas : IsClosedPreimageMeasurable φ :=
      hφ_meas.isClosedPreimageMeasurable_of_isCompact hφ_comp
    let B : ℕ × ℕ → Set X := fun p ↦ Metric.ball (d p.1) (((p.2 : ℝ) + 1)⁻¹)
    refine measurable_of_Iio fun a ↦ ?_
    have h_eq : correspondenceSup φ f ⁻¹' Iio a =
        ⋃ (n : ℕ) (I : Finset (ℕ × ℕ)),
          ({s : S | φ s ⊆ ⋃ p ∈ I, B p} ∩
            ⋂ p ∈ I, ⋂ j : ℕ, {s : S | d j ∈ B p → f s (d j) ≤ a - ((n : ℝ) + 1)⁻¹}) := by
      ext s
      simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · intro hsup_lt
        obtain ⟨n, hn⟩ := exists_nat_inv_add_one_lt (sub_pos.mpr hsup_lt)
        have h_lt_margin : ∀ x ∈ φ s, f s x < a - ((n : ℝ) + 1)⁻¹ := fun x hx ↦ by
          have hle :=
            le_correspondenceSup_of_mem (hφ_comp s) (hf.continuous_apply s).continuousOn hx
          linarith
        let S_good : Set (ℕ × ℕ) := {p : ℕ × ℕ | ∀ y ∈ B p, f s y ≤ a - ((n : ℝ) + 1)⁻¹}
        have h_cover : φ s ⊆ ⋃ p ∈ S_good, B p := fun x hx ↦ by
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
            (isOpen_Iio.preimage (hf.continuous_apply s)) x (h_lt_margin x hx)
          obtain ⟨r, hr⟩ := exists_nat_inv_add_one_lt (half_pos hδ)
          obtain ⟨k, hk⟩ := hd.exists_dist_lt x (by positivity : (0 : ℝ) < ((r : ℝ) + 1)⁻¹)
          have hkr_good : (k, r) ∈ S_good := fun y hy ↦ by
            have hyx : dist y x < δ := by
              have h1 : dist y (d k) < ((r : ℝ) + 1)⁻¹ := hy
              have h2 : dist (d k) x < ((r : ℝ) + 1)⁻¹ := dist_comm x (d k) ▸ hk
              exact (dist_triangle y (d k) x).trans_lt (by linarith)
            exact le_of_lt (hball hyx)
          exact mem_biUnion hkr_good (by simpa [B, Metric.mem_ball, dist_comm] using hk)
        obtain ⟨I_set, hI_sub, hI_fin, hI_cover⟩ := (hφ_comp s).elim_finite_subcover_image
          (fun _ _ ↦ Metric.isOpen_ball) h_cover
        refine ⟨n, hI_fin.toFinset, fun x hx ↦ ?_, fun p hp j hj ↦ ?_⟩
        · obtain ⟨p, hpI, hxp⟩ := mem_iUnion₂.mp (hI_cover hx)
          exact mem_iUnion₂.mpr ⟨p, hI_fin.mem_toFinset.mpr hpI, hxp⟩
        · exact hI_sub (hI_fin.mem_toFinset.mp hp) (d j) hj
      · rintro ⟨n, I, hI_cover, hI_bound⟩
        have h_le : ∀ x ∈ φ s, f s x ≤ a - ((n : ℝ) + 1)⁻¹ := fun x hx ↦ by
          obtain ⟨p, hpI, hxBp⟩ := mem_iUnion₂.mp (hI_cover hx)
          by_contra! hgt
          have hopen : IsOpen (B p ∩ (f s) ⁻¹' Ioi (a - ((n : ℝ) + 1)⁻¹)) :=
            Metric.isOpen_ball.inter (isOpen_Ioi.preimage (hf.continuous_apply s))
          obtain ⟨j, hj⟩ := hd.exists_mem_open hopen ⟨x, hxBp, hgt⟩
          exact absurd (hI_bound p hpI j hj.1) (not_le.mpr hj.2)
        have hsup_le := correspondenceSup_le_of_forall_le (hφ_ne s) h_le
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    rw [h_eq]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun I ↦ ?_
    have h_open_I : IsOpen (⋃ p ∈ I, B p) := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have h_sub_meas : MeasurableSet {s : S | φ s ⊆ ⋃ p ∈ I, B p} := by
      have h_compl : {s : S | φ s ⊆ ⋃ p ∈ I, B p} =
          (SetValuedMap.preimage φ (⋃ p ∈ I, B p)ᶜ)ᶜ := by
        ext s
        simp only [mem_ofPred_eq, mem_compl_iff, SetValuedMap.mem_preimage_iff,
          not_nonempty_iff_eq_empty]
        constructor
        · intro hsub
          rw [eq_empty_iff_forall_notMem]
          rintro x ⟨hxφ, hx_compl⟩
          exact hx_compl (hsub hxφ)
        · intro hempty x hxφ
          by_contra hx_not
          have hmem : x ∈ φ s ∩ (⋃ p ∈ I, B p)ᶜ := ⟨hxφ, hx_not⟩
          rw [hempty] at hmem
          exact hmem
      rw [h_compl]
      exact (hφ_closed_meas _ h_open_I.isClosed_compl).compl
    refine h_sub_meas.inter (Finset.measurableSet_biInter I fun p _ ↦
      MeasurableSet.iInter fun j ↦ ?_)
    by_cases hj : d j ∈ B p
    · have hset : {s : S | d j ∈ B p → f s (d j) ≤ a - ((n : ℝ) + 1)⁻¹} =
          (fun s ↦ f s (d j)) ⁻¹' Iic (a - ((n : ℝ) + 1)⁻¹) := by
        ext s
        simp [hj]
      rw [hset]
      exact (hf.measurable_apply (d j)) measurableSet_Iic
    · simp [hj]

/-- **Aliprantis–Border Theorem 18.19 (Argmax Closed-Preimage Measurability)**: under the
hypotheses of Theorem 18.19, `argmaxCorrespondence φ f` is closed-preimage measurable. -/
theorem isClosedPreimageMeasurable_argmaxCorrespondence_of_isCaratheodoryMap
    {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) :
    IsClosedPreimageMeasurable (argmaxCorrespondence φ f) := by
  rw [isClosedPreimageMeasurable_iff]
  intro K hK
  rcases isEmpty_or_nonempty S with _ | ⟨⟨s₀⟩⟩
  · exact Subsingleton.measurableSet
  · have : Nonempty X := (hφ_ne s₀).nonempty
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    let m : S → ℝ := correspondenceSup φ f
    have hm : Measurable m :=
      measurable_correspondenceSup_of_isCaratheodoryMap hφ_ne hφ_comp hφ_meas hf
    let U : ℕ → Set X := fun n ↦ {x : X | Metric.infEDist x K < ((n : ℝ≥0∞) + 1)⁻¹}
    have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_Iio.preimage Metric.continuous_infEDist
    let E : ℕ → Set S := fun n ↦ {s : S | ∃ x ∈ φ s ∩ U n, m s - ((n : ℝ) + 1)⁻¹ < f s x}
    have h_outer : SetValuedMap.preimage (argmaxCorrespondence φ f) K = ⋂ n : ℕ, E n := by
      ext s
      simp only [SetValuedMap.mem_preimage_iff, mem_iInter, E, mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨x, hx_arg, hxK⟩ n
        have hx_eq := eq_correspondenceSup_of_mem_argmaxCorrespondence (hφ_comp s)
          (hf.continuous_apply s).continuousOn hx_arg
        refine ⟨x, ⟨hx_arg.1, ?_⟩, ?_⟩
        · change Metric.infEDist x K < ((n : ℝ≥0∞) + 1)⁻¹
          rw [Metric.infEDist_zero_of_mem hxK]
          exact ENNReal.inv_pos.mpr
            (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
        · have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          change m s - ((n : ℝ) + 1)⁻¹ < f s x
          linarith [hx_eq]
      · intro hE
        choose x hx_mem hx_val using hE
        obtain ⟨x₀, hx₀φ, ψ, hψ_mono, hψ_lim⟩ :=
          (hφ_comp s).isSeqCompact (fun n ↦ (hx_mem n).1)
        have h_inf_lim : Tendsto (fun j ↦ Metric.infEDist (x (ψ j)) K) atTop
            (𝓝 (Metric.infEDist x₀ K)) :=
          (Metric.continuous_infEDist.tendsto x₀).comp hψ_lim
        have h_inv_lim : Tendsto (fun j ↦ ((ψ j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (0 : ℝ≥0∞)) :=
          tendsto_ennreal_inv_nat_add_one.comp hψ_mono.tendsto_atTop
        have hx₀K : x₀ ∈ K := by
          have h_zero : Metric.infEDist x₀ K = 0 :=
            le_antisymm (le_of_tendsto_of_tendsto h_inf_lim h_inv_lim
              (Eventually.of_forall fun j ↦ (hx_mem (ψ j)).2.le)) bot_le
          exact (Metric.mem_iff_infEDist_zero_of_closed hK).mpr h_zero
        have hf_lim : Tendsto (fun j ↦ f s (x (ψ j))) atTop (𝓝 (f s x₀)) :=
          ((hf.continuous_apply s).tendsto x₀).comp hψ_lim
        have h_margin_lim : Tendsto (fun j ↦ m s - ((ψ j : ℝ) + 1)⁻¹) atTop (𝓝 (m s)) := by
          have h_r : Tendsto (fun j ↦ ((ψ j : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
            have h_comp :=
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ_mono.tendsto_atTop
            simpa [Function.comp_def, one_div] using h_comp
          simpa using tendsto_const_nhds.sub h_r
        have hx₀_eq : f s x₀ = m s := le_antisymm
          (le_correspondenceSup_of_mem (hφ_comp s) (hf.continuous_apply s).continuousOn hx₀φ)
          (le_of_tendsto_of_tendsto h_margin_lim hf_lim
            (Eventually.of_forall fun j ↦ (hx_val (ψ j)).le))
        exact ⟨x₀, ⟨(mem_argmaxCorrespondence_iff_eq_correspondenceSup (hφ_comp s)
          (hf.continuous_apply s).continuousOn).mpr ⟨hx₀φ, hx₀_eq⟩, hx₀K⟩⟩
    rw [h_outer]
    refine MeasurableSet.iInter fun n ↦ ?_
    let B : ℕ → ℕ → Set X := fun k r ↦ Metric.ball (d k) (((r : ℝ) + 1)⁻¹)
    let g : S → X → ℝ := fun s x ↦ f s x - (m s - ((n : ℝ) + 1)⁻¹)
    have hg : IsCaratheodoryMap g :=
      hf.sub (isCaratheodoryMap_of_measurable (hm.sub measurable_const))
    have hE_eq : E n = ⋃ (k : ℕ) (r : ℕ) (l : ℕ),
        ({s : S | B k r ⊆ U n} ∩ SetValuedMap.preimage φ (B k r) ∩
          ⋂ j : ℕ, {s : S | d j ∈ B k r → ((l : ℝ) + 1)⁻¹ ≤ g s (d j)}) := by
      ext s
      simp only [E, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter,
        SetValuedMap.mem_preimage_iff]
      constructor
      · rintro ⟨x, ⟨hxφ, hxU⟩, hgt⟩
        have hg_pos : 0 < g s x := sub_pos.mpr hgt
        obtain ⟨l, hl⟩ := exists_nat_inv_add_one_lt hg_pos
        let W : Set X := U n ∩ (g s) ⁻¹' Ioi (((l : ℝ) + 1)⁻¹)
        have hW_open : IsOpen W := (hU_open n).inter (isOpen_Ioi.preimage (hg.continuous_apply s))
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open x ⟨hxU, hl⟩
        obtain ⟨r, hr⟩ := exists_nat_inv_add_one_lt (half_pos hδ)
        obtain ⟨k, hk⟩ := hd.exists_dist_lt x (by positivity : (0 : ℝ) < ((r : ℝ) + 1)⁻¹)
        have hB_sub_W : B k r ⊆ W := fun y hy ↦ by
          have hyx : dist y x < δ := by
            have h1 : dist y (d k) < ((r : ℝ) + 1)⁻¹ := hy
            have h2 : dist (d k) x < ((r : ℝ) + 1)⁻¹ := dist_comm x (d k) ▸ hk
            exact (dist_triangle y (d k) x).trans_lt (by linarith)
          exact hball hyx
        refine ⟨k, r, l, ⟨fun y hy ↦ (hB_sub_W hy).1,
          ⟨x, hxφ, by simpa [B, Metric.mem_ball, dist_comm] using hk⟩⟩,
          fun j hj ↦ le_of_lt (hB_sub_W hj).2⟩
      · rintro ⟨k, r, l, ⟨hB_sub_U, ⟨x, hxφ, hxB⟩⟩, hbound⟩
        have hx_le : ((l : ℝ) + 1)⁻¹ ≤ g s x := by
          by_contra! hlt
          have hopen : IsOpen (B k r ∩ (g s) ⁻¹' Iio (((l : ℝ) + 1)⁻¹)) :=
            Metric.isOpen_ball.inter (isOpen_Iio.preimage (hg.continuous_apply s))
          obtain ⟨j, hj⟩ := hd.exists_mem_open hopen ⟨x, hxB, hlt⟩
          exact absurd (hbound j hj.1) (not_le.mpr hj.2)
        have hl_pos : (0 : ℝ) < ((l : ℝ) + 1)⁻¹ := by positivity
        exact ⟨x, ⟨hxφ, hB_sub_U hxB⟩, sub_pos.mp (hl_pos.trans_le hx_le)⟩
    rw [hE_eq]
    rw [isEffrosMeasurable_iff] at hφ_meas
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun r ↦
      MeasurableSet.iUnion fun l ↦ ?_
    have h_sub_meas : MeasurableSet {s : S | B k r ⊆ U n} := by
      by_cases hsub : B k r ⊆ U n <;> simp [hsub]
    refine (h_sub_meas.inter (hφ_meas (B k r) Metric.isOpen_ball)).inter
      (MeasurableSet.iInter fun j ↦ ?_)
    by_cases hj : d j ∈ B k r
    · have hset : {s : S | d j ∈ B k r → ((l : ℝ) + 1)⁻¹ ≤ g s (d j)} =
          (fun s ↦ g s (d j)) ⁻¹' Ici (((l : ℝ) + 1)⁻¹) := by
        ext s
        simp [hj]
      rw [hset]
      exact (hg.measurable_apply (d j)) measurableSet_Ici
    · simp [hj]

/-- **Aliprantis–Border Theorem 18.19 (Argmax Effros Measurability)**: under the hypotheses of
Theorem 18.19, `argmaxCorrespondence φ f` is Effros measurable. -/
theorem isEffrosMeasurable_argmaxCorrespondence_of_isCaratheodoryMap
    {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) :
    IsEffrosMeasurable (argmaxCorrespondence φ f) :=
  (isClosedPreimageMeasurable_argmaxCorrespondence_of_isCaratheodoryMap
    hφ_ne hφ_comp hφ_meas hf).isEffrosMeasurable

end CaratheodoryMeasurability

section CaratheodorySelection

variable {S X : Type*} [MeasurableSpace S] [TopologicalSpace X] [SeparableSpace X]
  [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Aliprantis–Border Theorem 18.19 (Carathéodory Measurable Maximum Theorem)**: let $(S, \Sigma)$
be an arbitrary measurable space, let $X$ be a separable metrizable space equipped with its Borel
$\sigma$-algebra (without assuming completeness of $X$ or of $\Sigma$), let
$\varphi : S \to \mathcal{P}(X)$ be an Effros-measurable correspondence with nonempty compact
values, and let $f : S \to X \to \mathbb{R}$ be a Carathéodory map. Then there exists a measurable
maximizer selector $\sigma : S \to X$ satisfying $\sigma(s) \in \varphi^*(s)$, $\sigma(s) \in
\varphi(s)$, and $f(s, \sigma(s)) = \sup_{x \in \varphi(s)} f(s, x)$ for every $s \in S$. -/
theorem exists_measurable_mem_argmaxCorrespondence_of_isCaratheodoryMap
    {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) :
    ∃ σ : S → X, Measurable σ ∧ (∀ s, σ s ∈ argmaxCorrespondence φ f s) ∧
      (∀ s, σ s ∈ φ s) ∧ ∀ s, f s (σ s) = correspondenceSup φ f s := by
  obtain ⟨σ, hσ_meas, hσ_arg⟩ := exists_measurableSelection_of_isCompact_of_isEffrosMeasurable
    (fun s ↦ argmaxCorrespondence_nonempty_of_isCompact
      (hφ_ne s) (hφ_comp s) (hf.continuous_apply s).continuousOn)
    (fun s ↦ isCompact_argmaxCorrespondence_of_isCompact
      (hφ_comp s) (hf.continuous_apply s).continuousOn)
    (isEffrosMeasurable_argmaxCorrespondence_of_isCaratheodoryMap hφ_ne hφ_comp hφ_meas hf)
  exact ⟨σ, hσ_meas, hσ_arg, fun s ↦ (hσ_arg s).1, fun s ↦
    eq_correspondenceSup_of_mem_argmaxCorrespondence
      (hφ_comp s) (hf.continuous_apply s).continuousOn (hσ_arg s)⟩

/-- Given a nonempty compact-valued Effros-measurable correspondence
$\varphi : S \to \mathcal{P}(X)$ into a separable metrizable Borel space $X$ and a Carathéodory
objective $f : S \to X \to \mathbb{R}$, `MeasureTheory.caratheodoryMeasurableArgmaxSelector`
extracts a measurable maximizer selector $\sigma : S \to X$. -/
noncomputable def caratheodoryMeasurableArgmaxSelector
    {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) : S → X :=
  (exists_measurable_mem_argmaxCorrespondence_of_isCaratheodoryMap
    hφ_ne hφ_comp hφ_meas hf).choose

/-- Definitional formula for `MeasureTheory.caratheodoryMeasurableArgmaxSelector`. -/
lemma caratheodoryMeasurableArgmaxSelector_def
    {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) :
    caratheodoryMeasurableArgmaxSelector hφ_ne hφ_comp hφ_meas hf =
      (exists_measurable_mem_argmaxCorrespondence_of_isCaratheodoryMap
        hφ_ne hφ_comp hφ_meas hf).choose :=
  rfl

/-- The extracted Carathéodory argmax selector
`MeasureTheory.caratheodoryMeasurableArgmaxSelector` is measurable. -/
lemma measurable_caratheodoryMeasurableArgmaxSelector
    {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) :
    Measurable (caratheodoryMeasurableArgmaxSelector hφ_ne hφ_comp hφ_meas hf) :=
  (exists_measurable_mem_argmaxCorrespondence_of_isCaratheodoryMap
    hφ_ne hφ_comp hφ_meas hf).choose_spec.1

/-- For every $s \in S$, `MeasureTheory.caratheodoryMeasurableArgmaxSelector` belongs to
$\varphi^*(s)$. -/
lemma caratheodoryMeasurableArgmaxSelector_mem_argmaxCorrespondence
    {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) (s : S) :
    caratheodoryMeasurableArgmaxSelector hφ_ne hφ_comp hφ_meas hf s ∈
      argmaxCorrespondence φ f s :=
  (exists_measurable_mem_argmaxCorrespondence_of_isCaratheodoryMap
    hφ_ne hφ_comp hφ_meas hf).choose_spec.2.1 s

/-- For every $s \in S$, `MeasureTheory.caratheodoryMeasurableArgmaxSelector` belongs to
$\varphi(s)$. -/
lemma caratheodoryMeasurableArgmaxSelector_mem
    {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) (s : S) :
    caratheodoryMeasurableArgmaxSelector hφ_ne hφ_comp hφ_meas hf s ∈ φ s :=
  (exists_measurable_mem_argmaxCorrespondence_of_isCaratheodoryMap
    hφ_ne hφ_comp hφ_meas hf).choose_spec.2.2.1 s

/-- For every $s \in S$, evaluating $f(s, \cdot)$ at
`MeasureTheory.caratheodoryMeasurableArgmaxSelector` attains `correspondenceSup φ f s`. -/
lemma caratheodoryMeasurableArgmaxSelector_apply_eq_correspondenceSup
    {φ : S → Set X} {f : S → X → ℝ}
    (hφ_ne : ∀ s, (φ s).Nonempty) (hφ_comp : ∀ s, IsCompact (φ s))
    (hφ_meas : IsEffrosMeasurable φ) (hf : IsCaratheodoryMap f) (s : S) :
    f s (caratheodoryMeasurableArgmaxSelector hφ_ne hφ_comp hφ_meas hf s) =
      correspondenceSup φ f s :=
  (exists_measurable_mem_argmaxCorrespondence_of_isCaratheodoryMap
    hφ_ne hφ_comp hφ_meas hf).choose_spec.2.2.2 s

end CaratheodorySelection

end CaratheodoryMaximumTheorem

section CaratheodoryMaximumExamples

open Metric

/-- Benchmark correspondence on $[0, 1] \subset \mathbb{R}$ mapping $s \le 1/2$ to $[0, 1/2]$ and
$s > 1/2$ to $[0, 1]$. -/
noncomputable def unitIntervalStepCorr (s : Set.Icc (0 : ℝ) 1) : Set ℝ :=
  if (s : ℝ) ≤ 1 / 2 then Set.Icc (0 : ℝ) (1 / 2) else Set.Icc (0 : ℝ) 1

/-- Benchmark Carathéodory objective on $[0, 1] \times \mathbb{R}$ taking $f(s, x) = 1/2 - x$ for
$s \le 1/2$ and $f(s, x) = x$ for $s > 1/2$. -/
noncomputable def unitIntervalStepObj (s : Set.Icc (0 : ℝ) 1) (x : ℝ) : ℝ :=
  if (s : ℝ) ≤ 1 / 2 then 1 / 2 - x else x

/-- Every fiber of `unitIntervalStepCorr` is nonempty. -/
lemma unitIntervalStepCorr_nonempty (s : Set.Icc (0 : ℝ) 1) :
    (unitIntervalStepCorr s).Nonempty := by
  dsimp only [unitIntervalStepCorr]
  split_ifs <;> exact nonempty_Icc.mpr (by norm_num)

/-- Every fiber of `unitIntervalStepCorr` is compact. -/
lemma isCompact_unitIntervalStepCorr (s : Set.Icc (0 : ℝ) 1) :
    IsCompact (unitIntervalStepCorr s) := by
  dsimp only [unitIntervalStepCorr]
  split_ifs <;> exact isCompact_Icc

/-- Positive benchmark witness on $[0, 1] \subset \mathbb{R}$: `unitIntervalStepCorr` is Effros
measurable despite jumping upward at $s = 1/2$. -/
theorem isEffrosMeasurable_unitIntervalStepCorr :
    IsEffrosMeasurable unitIntervalStepCorr := by
  rw [isEffrosMeasurable_iff]
  intro U _
  by_cases h1 : (Set.Icc (0 : ℝ) (1 / 2) ∩ U).Nonempty
  · have h2 : (Set.Icc (0 : ℝ) 1 ∩ U).Nonempty :=
      h1.mono (inter_subset_inter_left _ (Icc_subset_Icc_right (by norm_num)))
    have huniv : SetValuedMap.preimage unitIntervalStepCorr U = Set.univ := by
      ext s
      simp only [SetValuedMap.mem_preimage_iff, mem_univ, iff_true, unitIntervalStepCorr]
      split_ifs
      · exact h1
      · exact h2
    rw [huniv]
    exact MeasurableSet.univ
  · by_cases h2 : (Set.Icc (0 : ℝ) 1 ∩ U).Nonempty
    · have hgt : SetValuedMap.preimage unitIntervalStepCorr U =
          {s : Set.Icc (0 : ℝ) 1 | 1 / 2 < (s : ℝ)} := by
        ext s
        rw [SetValuedMap.mem_preimage_iff, mem_ofPred_eq]
        by_cases hs : (s : ℝ) ≤ 1 / 2
        · have hnot : ¬ (1 / 2 < (s : ℝ)) := not_lt.mpr hs
          have hcorr : unitIntervalStepCorr s = Set.Icc (0 : ℝ) (1 / 2) := by
            simp only [unitIntervalStepCorr, hs, ↓reduceIte]
          rw [hcorr]
          exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h hnot⟩
        · have hlt : 1 / 2 < (s : ℝ) := lt_of_not_ge hs
          have hcorr : unitIntervalStepCorr s = Set.Icc (0 : ℝ) 1 := by
            simp only [unitIntervalStepCorr, hs, ↓reduceIte]
          rw [hcorr]
          exact ⟨fun _ ↦ hlt, fun _ ↦ h2⟩
      rw [hgt]
      exact measurableSet_lt measurable_const measurable_subtype_coe
    · have hempty : SetValuedMap.preimage unitIntervalStepCorr U = ∅ := by
        ext s
        rw [SetValuedMap.mem_preimage_iff, mem_empty_iff_false, iff_false]
        dsimp only [unitIntervalStepCorr]
        split_ifs
        · exact h1
        · exact h2
      rw [hempty]
      exact MeasurableSet.empty

/-- Positive benchmark witness on $[0, 1] \subset \mathbb{R}$: `unitIntervalStepObj` is a
Carathéodory map. -/
theorem isCaratheodoryMap_unitIntervalStepObj :
    IsCaratheodoryMap unitIntervalStepObj := by
  rw [isCaratheodoryMap_iff]
  refine ⟨fun s ↦ ?_, fun x ↦ ?_⟩
  · change Continuous (fun x ↦ if (s : ℝ) ≤ 1 / 2 then 1 / 2 - x else x)
    split_ifs
    · exact continuous_const.sub continuous_id
    · exact continuous_id
  · exact measurable_const.ite
      (measurableSet_le measurable_subtype_coe measurable_const) measurable_const

/-- The discontinuous benchmark correspondence `unitIntervalStepCorr` on $[0, 1]$ is not upper
hemicontinuous (so Berge's continuous maximum theorem does not apply). -/
theorem not_upperHemicontinuous_unitIntervalStepCorr :
    ¬ UpperHemicontinuous unitIntervalStepCorr := by
  intro h
  let s₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hsub : unitIntervalStepCorr s₀ ⊆ Set.Ioo (-1 : ℝ) (3 / 4) := by
    have hs₀ : (s₀ : ℝ) ≤ 1 / 2 := by norm_num [s₀]
    simp only [unitIntervalStepCorr, hs₀, ↓reduceIte]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hev := h.forall_isOpen s₀ (Set.Ioo (-1 : ℝ) (3 / 4)) isOpen_Ioo hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  let tVal : ℝ := min 1 (1 / 2 + δ / 2)
  have ht_mem : tVal ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, min_le_left _ _⟩
  let t : Set.Icc (0 : ℝ) 1 := ⟨tVal, ht_mem⟩
  have ht_dist : dist t s₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have ht_ge : 1 / 2 < tVal := lt_min (by norm_num) (by linarith)
    have ht_le : tVal ≤ 1 / 2 + δ / 2 := min_le_right _ _
    change |tVal - (1 / 2 : ℝ)| < δ
    rw [abs_of_pos (sub_pos.mpr ht_ge)]
    linarith
  have ht_gt : ¬ (t : ℝ) ≤ 1 / 2 := not_le.mpr (lt_min (by norm_num) (by linarith))
  have h_one_mem : (1 : ℝ) ∈ unitIntervalStepCorr t := by
    simp only [unitIntervalStepCorr, ht_gt, ↓reduceIte, mem_Icc]
    norm_num
  have h_one_lt : (1 : ℝ) < 3 / 4 := (hball ht_dist h_one_mem).2
  norm_num at h_one_lt

/-- Exact evaluation of `correspondenceSup` for the benchmark pair
`(unitIntervalStepCorr, unitIntervalStepObj)` on $[0, 1]$. -/
theorem correspondenceSup_unitIntervalStep (s : Set.Icc (0 : ℝ) 1) :
    correspondenceSup unitIntervalStepCorr unitIntervalStepObj s =
      if (s : ℝ) ≤ 1 / 2 then 1 / 2 else 1 := by
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · simp only [hs, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine correspondenceSup_le_of_forall_le (unitIntervalStepCorr_nonempty s) fun x hx ↦ ?_
      simp only [unitIntervalStepCorr, unitIntervalStepObj, hs, ↓reduceIte, mem_Icc] at hx ⊢
      linarith [hx.1]
    · have h0 : (0 : ℝ) ∈ unitIntervalStepCorr s := by
        simp only [unitIntervalStepCorr, hs, ↓reduceIte, mem_Icc]
        norm_num
      have hle := le_correspondenceSup_of_mem (isCompact_unitIntervalStepCorr s)
        (isCaratheodoryMap_unitIntervalStepObj.continuous_apply s).continuousOn h0
      simp only [unitIntervalStepObj, hs, ↓reduceIte, sub_zero] at hle
      exact hle
  · simp only [hs, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine correspondenceSup_le_of_forall_le (unitIntervalStepCorr_nonempty s) fun x hx ↦ ?_
      simp only [unitIntervalStepCorr, unitIntervalStepObj, hs, ↓reduceIte, mem_Icc] at hx ⊢
      exact hx.2
    · have h1 : (1 : ℝ) ∈ unitIntervalStepCorr s := by
        simp only [unitIntervalStepCorr, hs, ↓reduceIte, mem_Icc]
        norm_num
      have hle := le_correspondenceSup_of_mem (isCompact_unitIntervalStepCorr s)
        (isCaratheodoryMap_unitIntervalStepObj.continuous_apply s).continuousOn h1
      simp only [unitIntervalStepObj, hs, ↓reduceIte] at hle
      exact hle

/-- Exact characterization of `argmaxCorrespondence` for `(unitIntervalStepCorr,
unitIntervalStepObj)` on $[0, 1]$. -/
theorem argmaxCorrespondence_unitIntervalStep (s : Set.Icc (0 : ℝ) 1) :
    argmaxCorrespondence unitIntervalStepCorr unitIntervalStepObj s =
      if (s : ℝ) ≤ 1 / 2 then {0} else {1} := by
  ext x
  rw [mem_argmaxCorrespondence_iff_eq_correspondenceSup (isCompact_unitIntervalStepCorr s)
    (isCaratheodoryMap_unitIntervalStepObj.continuous_apply s).continuousOn,
    correspondenceSup_unitIntervalStep]
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · simp only [unitIntervalStepCorr, unitIntervalStepObj, hs, ↓reduceIte, mem_Icc,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, _⟩, heq⟩
      linarith
    · rintro rfl
      exact ⟨⟨le_rfl, by norm_num⟩, by norm_num⟩
  · simp only [unitIntervalStepCorr, unitIntervalStepObj, hs, ↓reduceIte, mem_Icc,
      mem_singleton_iff]
    constructor
    · rintro ⟨_, heq⟩
      exact heq
    · rintro rfl
      exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩

/-- The Carathéodory measurable argmax selector for `(unitIntervalStepCorr, unitIntervalStepObj)`
evaluates to $0$ on $[0, 1/2]$ and $1$ on $(1/2, 1]$. -/
theorem caratheodoryMeasurableArgmaxSelector_unitIntervalStep (s : Set.Icc (0 : ℝ) 1) :
    caratheodoryMeasurableArgmaxSelector unitIntervalStepCorr_nonempty
        isCompact_unitIntervalStepCorr isEffrosMeasurable_unitIntervalStepCorr
        isCaratheodoryMap_unitIntervalStepObj s =
      if (s : ℝ) ≤ 1 / 2 then 0 else 1 := by
  have hmem := caratheodoryMeasurableArgmaxSelector_mem_argmaxCorrespondence
    unitIntervalStepCorr_nonempty isCompact_unitIntervalStepCorr
    isEffrosMeasurable_unitIntervalStepCorr isCaratheodoryMap_unitIntervalStepObj s
  rw [argmaxCorrespondence_unitIntervalStep] at hmem
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · simp only [hs, ↓reduceIte, mem_singleton_iff] at hmem ⊢
    exact hmem
  · simp only [hs, ↓reduceIte, mem_singleton_iff] at hmem ⊢
    exact hmem

/-- Negative benchmark witness on $[0, 1] \subset \mathbb{R}$ (failure without compactness): for
the Effros-measurable half-open correspondence $s \mapsto [0, 1)$ and the Carathéodory objective
$f(s, x) = x$, the argmax correspondence is everywhere empty. -/
theorem argmaxCorrespondence_unitIntervalIco_eq_empty (s : Set.Icc (0 : ℝ) 1) :
    argmaxCorrespondence (fun _ : Set.Icc (0 : ℝ) 1 ↦ Set.Ico (0 : ℝ) 1)
      (fun (_ : Set.Icc (0 : ℝ) 1) (x : ℝ) ↦ x) s = ∅ := by
  ext x
  simp only [mem_argmaxCorrespondence_iff, mem_Ico, isMaxOn_iff, mem_empty_iff_false,
    iff_false, not_and, not_forall, not_le]
  rintro ⟨_, hx1⟩
  exact ⟨(x + 1) / 2, ⟨by linarith [hx1], by linarith⟩, by linarith⟩

/-- Consequently, without compact fibers, the half-open correspondence $s \mapsto [0, 1)$ with
$f(s, x) = x$ on $[0, 1]$ admits no measurable (indeed no) argmax selector. -/
theorem not_exists_measurable_mem_argmaxCorrespondence_unitIntervalIco :
    ¬ ∃ σ : Set.Icc (0 : ℝ) 1 → ℝ, Measurable σ ∧
      ∀ s, σ s ∈ argmaxCorrespondence (fun _ : Set.Icc (0 : ℝ) 1 ↦ Set.Ico (0 : ℝ) 1)
        (fun (_ : Set.Icc (0 : ℝ) 1) (x : ℝ) ↦ x) s := by
  rintro ⟨σ, _, hσ⟩
  have h0 := hσ ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  rw [argmaxCorrespondence_unitIntervalIco_eq_empty] at h0
  exact h0

/-- Negative benchmark witness on $[0, 1] \subset \mathbb{R}$ (failure without Effros
measurability): on $[0, 1]$ equipped with the trivial $\sigma$-algebra $\bot$, the singleton
compact-valued correspondence $s \mapsto \{s\}$ is not Effros measurable. -/
theorem not_isEffrosMeasurable_bot_singleton_unitInterval :
    ¬ @IsEffrosMeasurable (Set.Icc (0 : ℝ) 1) ℝ ⊥ _ (fun s ↦ {(s : ℝ)}) := by
  intro h
  have hmeas := h (Set.Iio (1 / 2 : ℝ)) isOpen_Iio
  rcases MeasurableSpace.measurableSet_bot_iff.mp hmeas with hempty | huniv
  · have h0 : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈
        SetValuedMap.preimage (fun s : Set.Icc (0 : ℝ) 1 ↦ {(s : ℝ)}) (Set.Iio (1 / 2)) := by
      simp
    rw [hempty] at h0
    exact h0
  · have h1 : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1) ∈
        SetValuedMap.preimage (fun s : Set.Icc (0 : ℝ) 1 ↦ {(s : ℝ)}) (Set.Iio (1 / 2)) := by
      rw [huniv]
      exact mem_univ _
    simp only [SetValuedMap.mem_preimage_iff, singleton_inter_nonempty, mem_Iio] at h1
    norm_num at h1

/-- Without Effros measurability of $\varphi$, even for compact singleton fibers $s \mapsto \{s\}$
on $([0, 1], \bot)$ and the Carathéodory objective $f(s, x) = x$, the optimal value function fails
to be measurable. -/
theorem not_measurable_correspondenceSup_bot_singleton_unitInterval :
    ¬ @Measurable (Set.Icc (0 : ℝ) 1) ℝ ⊥ _
      (correspondenceSup (fun s : Set.Icc (0 : ℝ) 1 ↦ {(s : ℝ)}) (fun _ x ↦ x)) := by
  intro hm
  have hpre :
      (correspondenceSup (fun s : Set.Icc (0 : ℝ) 1 ↦ {(s : ℝ)}) (fun _ x ↦ x)) ⁻¹'
        ({(0 : ℝ)} : Set ℝ) = {(⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1)} := by
    ext s
    simp only [mem_preimage, mem_singleton_iff, correspondenceSup_apply, image_singleton,
      csSup_singleton, Subtype.ext_iff]
  have hmeas : @MeasurableSet (Set.Icc (0 : ℝ) 1) ⊥
      {(⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1)} := by
    rw [← hpre]
    exact hm (measurableSet_singleton (0 : ℝ))
  rcases MeasurableSpace.measurableSet_bot_iff.mp hmeas with hempty | huniv
  · have h0 : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ (∅ : Set (Set.Icc (0 : ℝ) 1)) :=
      hempty ▸ mem_singleton _
    exact h0
  · have h1 : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1) ∈
        ({⟨0, ⟨le_rfl, zero_le_one⟩⟩} : Set (Set.Icc (0 : ℝ) 1)) :=
      huniv.symm ▸ mem_univ _
    simp only [mem_singleton_iff] at h1
    have h10 : (1 : ℝ) = 0 := congrArg Subtype.val h1
    norm_num at h10

/-- In the same $([0, 1], \bot)$ witness, `argmaxCorrespondence` equals $s \mapsto \{s\}$ and is
not Effros measurable. -/
theorem not_isEffrosMeasurable_argmaxCorrespondence_bot_singleton_unitInterval :
    ¬ @IsEffrosMeasurable (Set.Icc (0 : ℝ) 1) ℝ ⊥ _
      (argmaxCorrespondence (fun s : Set.Icc (0 : ℝ) 1 ↦ {(s : ℝ)}) (fun _ x ↦ x)) := by
  have heq : argmaxCorrespondence (fun s : Set.Icc (0 : ℝ) 1 ↦ {(s : ℝ)}) (fun _ x ↦ x) =
      fun s : Set.Icc (0 : ℝ) 1 ↦ {(s : ℝ)} := by
    ext s x
    simp only [mem_argmaxCorrespondence_iff, mem_singleton_iff, isMaxOn_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun y hy ↦ by rw [hy, h]⟩⟩
  rw [heq]
  exact not_isEffrosMeasurable_bot_singleton_unitInterval

/-- In the same $([0, 1], \bot)$ witness, no measurable argmax selector exists. -/
theorem not_exists_measurable_argmax_bot_singleton_unitInterval :
    ¬ ∃ σ : Set.Icc (0 : ℝ) 1 → ℝ, @Measurable (Set.Icc (0 : ℝ) 1) ℝ ⊥ _ σ ∧
      ∀ s, σ s ∈ argmaxCorrespondence (fun s : Set.Icc (0 : ℝ) 1 ↦ {(s : ℝ)}) (fun _ x ↦ x) s := by
  rintro ⟨σ, hσ_meas, hσ_mem⟩
  have hσ_eq : σ = correspondenceSup (fun s : Set.Icc (0 : ℝ) 1 ↦ {(s : ℝ)}) (fun _ x ↦ x) := by
    ext s
    have hmem := hσ_mem s
    simp only [mem_argmaxCorrespondence_iff, mem_singleton_iff] at hmem
    simp [correspondenceSup_apply, hmem.1]
  rw [hσ_eq] at hσ_meas
  exact not_measurable_correspondenceSup_bot_singleton_unitInterval hσ_meas

/-- Negative benchmark witness on $[0, 1] \subset \mathbb{R}$ (failure of closed-preimage
measurability without compactness): on $([0, 1], \bot)$, the correspondence mapping $0$ to
$(0, 1)$ and $s \neq 0$ to $[0, 1]$ is Effros measurable. -/
theorem isEffrosMeasurable_bot_openClosed_unitInterval :
    @IsEffrosMeasurable (Set.Icc (0 : ℝ) 1) ℝ ⊥ _
      (fun s : Set.Icc (0 : ℝ) 1 ↦
        if (s : ℝ) = 0 then Set.Ioo (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1) := by
  classical
  intro U hU
  let φ : Set.Icc (0 : ℝ) 1 → Set ℝ :=
    fun s ↦ if (s : ℝ) = 0 then Set.Ioo (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1
  change @MeasurableSet (Set.Icc (0 : ℝ) 1) ⊥ (SetValuedMap.preimage φ U)
  by_cases hU_open : (Set.Ioo (0 : ℝ) 1 ∩ U).Nonempty
  · have huniv : SetValuedMap.preimage φ U = Set.univ := by
      ext s
      simp only [SetValuedMap.mem_preimage_iff, φ, mem_univ, iff_true]
      split_ifs
      · exact hU_open
      · exact hU_open.mono (inter_subset_inter_left _ Ioo_subset_Icc_self)
    rw [huniv]
    exact @MeasurableSet.univ (Set.Icc (0 : ℝ) 1) ⊥
  · have h_empty_icc : ¬ (Set.Icc (0 : ℝ) 1 ∩ U).Nonempty := by
      rintro ⟨x, ⟨hx0, hx1⟩, hxU⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · refine hU_open ⟨min (δ / 2) (1 / 2), ⟨⟨by positivity, ?_⟩, ?_⟩⟩
        · exact (min_le_right _ _).trans_lt (by norm_num)
        · apply hball
          rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      · rcases eq_or_lt_of_le hx1 with rfl | hx_lt
        · refine hU_open ⟨1 - min (δ / 2) (1 / 2), ⟨⟨?_, ?_⟩, ?_⟩⟩
          · linarith [min_le_right (δ / 2) (1 / 2)]
          · linarith [lt_min (half_pos hδ) (show (0 : ℝ) < 1 / 2 by norm_num)]
          · apply hball
            rw [mem_ball, Real.dist_eq,
              show (1 - min (δ / 2) (1 / 2) - 1) = -min (δ / 2) (1 / 2) by ring,
              abs_neg, abs_of_pos (by positivity)]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)
        · exact hU_open ⟨x, ⟨hx_pos, hx_lt⟩, hxU⟩
    have hempty : SetValuedMap.preimage φ U = ∅ := by
      ext s
      simp only [SetValuedMap.mem_preimage_iff, φ, mem_empty_iff_false, iff_false]
      split_ifs
      · exact hU_open
      · exact h_empty_icc
    rw [hempty]
    exact @MeasurableSet.empty (Set.Icc (0 : ℝ) 1) ⊥

/-- Yet the same Effros-measurable non-compact correspondence on $([0, 1], \bot)$ fails to be
closed-preimage measurable, witnessed by the closed singleton $\{0\}$. -/
theorem not_isClosedPreimageMeasurable_bot_openClosed_unitInterval :
    ¬ @IsClosedPreimageMeasurable (Set.Icc (0 : ℝ) 1) ℝ ⊥ _
      (fun s : Set.Icc (0 : ℝ) 1 ↦
        if (s : ℝ) = 0 then Set.Ioo (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1) := by
  intro h
  have hmeas := h ({0} : Set ℝ) isClosed_singleton
  rcases MeasurableSpace.measurableSet_bot_iff.mp hmeas with hempty | huniv
  · have h1 : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1) ∈
        SetValuedMap.preimage
          (fun s : Set.Icc (0 : ℝ) 1 ↦
            if (s : ℝ) = 0 then Set.Ioo (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1)
          ({0} : Set ℝ) := by
      refine ⟨0, ?_, mem_singleton 0⟩
      change (0 : ℝ) ∈ if ((1 : ℝ) = 0) then Set.Ioo (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1
      simp only [one_ne_zero, ↓reduceIte, mem_Icc, le_refl, zero_le_one, and_self]
    rw [hempty] at h1
    exact h1
  · have h0 : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈
        SetValuedMap.preimage
          (fun s : Set.Icc (0 : ℝ) 1 ↦
            if (s : ℝ) = 0 then Set.Ioo (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1)
          ({0} : Set ℝ) := by
      rw [huniv]
      exact mem_univ _
    rcases h0 with ⟨x, hx_mem, hx0⟩
    rw [mem_singleton_iff] at hx0
    change x ∈ if ((0 : ℝ) = 0) then Set.Ioo (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1 at hx_mem
    simp only [↓reduceIte, mem_Ioo] at hx_mem
    linarith [hx_mem.1, hx0]

end CaratheodoryMaximumExamples

end MeasureTheory
