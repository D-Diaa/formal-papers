module

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs

/-!
# Dart Measures and the $K$-Step Correlated Rejection Sampler

This module constructs the uniform discrete measure on a finite measurable space, the single-dart
product measure on $Y \times \mathbb{R}$ against $[0, 1]$-restricted Lebesgue measure, the $K$-dart
correlated seed measure on $\mathrm{Fin}\,K \to Y \times \mathbb{R}$, and the $K$-step correlated
rejection sampler, establishing exact single-step marginal recurrences, exponential-in-$K$ output
accuracy bounds, and unconditioned and environment-conditioned coupling disagreement bounds.

## Main declarations

- `InformationTheory.uniformDiscreteMeasure`, `InformationTheory.dartMeasure`,
  `InformationTheory.correlatedSeedMeasure`: uniform discrete measure on $Y$, single-dart measure on
  $Y \times \mathbb{R}$, and $K$-dart correlated seed measure on $\mathrm{Fin}\,K \to Y \times
  \mathbb{R}$.
- `InformationTheory.dartMeasure_real_accept`, `InformationTheory.dartMeasure_real_reject`,
  `InformationTheory.dartMeasure_real_reject_le`, `InformationTheory.dartMeasure_real_split`:
  exact single-dart acceptance, rejection, and split-decision real event probabilities.
- `InformationTheory.correlatedSampler`: $K$-step correlated rejection sampler with fallback $y_0$.
- `InformationTheory.measurePreserving_piFinSuccAbove_correlatedSeedMeasure`,
  `InformationTheory.measurable_correlatedSampler_uncurry`,
  `InformationTheory.measurable_correlatedSampler`: head--tail product measure preservation and
  joint measurability of the correlated sampler.
- `InformationTheory.correlatedSeedMeasure_real_mem_succ`,
  `InformationTheory.correlatedSeedMeasure_real_mem_ge`,
  `InformationTheory.correlatedSeedMeasure_real_mem_le`: exact one-step marginal recurrence and
  $K$-step lower and upper output accuracy bounds.
- `InformationTheory.correlatedSeedMeasure_real_ne_succ_le`,
  `InformationTheory.correlatedSeedMeasure_real_ne_le`,
  `InformationTheory.correlatedSeedMeasure_real_ne_le_two_mul_finTvDist`,
  `InformationTheory.correlatedSeedMeasure_prod_real_ne_le`: unconditioned and
  environment-conditioned seed-disagreement bounds in $\ell_1$ and `ProbabilityTheory.finTvDist`.
-/

public section

open scoped BigOperators ENNReal

namespace InformationTheory

open MeasureTheory ProbabilityTheory

/-! ### Uniform discrete, single-dart, and $K$-dart seed measures -/

section SamplingMeasures

/-- The uniform discrete measure $\sum_{y \in Y} |Y|^{-1} \delta_y$ on a finite measurable space
$Y$ (evaluating to the zero measure when $Y$ is empty). -/
noncomputable def uniformDiscreteMeasure (Y : Type*) [Fintype Y] [MeasurableSpace Y] : Measure Y :=
  ∑ y : Y, (Fintype.card Y : ℝ≥0∞)⁻¹ • Measure.dirac y

/-- Unfolding formula for `InformationTheory.uniformDiscreteMeasure`. -/
lemma uniformDiscreteMeasure_def (Y : Type*) [Fintype Y] [MeasurableSpace Y] :
    uniformDiscreteMeasure Y = ∑ y : Y, (Fintype.card Y : ℝ≥0∞)⁻¹ • Measure.dirac y := by rfl

/-- On any finite measurable space $Y$, `InformationTheory.uniformDiscreteMeasure Y` coincides with
`ProbabilityTheory.uniformOn Set.univ`. -/
theorem uniformDiscreteMeasure_eq_uniformOn_univ (Y : Type*) [Fintype Y] [MeasurableSpace Y] :
    uniformDiscreteMeasure Y = uniformOn (Set.univ : Set Y) := by
  ext B hB
  rw [uniformDiscreteMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hB, tsum_fintype,
    uniformOn_univ, Measure.count, Measure.sum_apply _ hB, tsum_fintype, ENNReal.div_eq_inv_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_apply, smul_eq_mul]

/-- The single-dart measure $\mu_{\mathrm{unif}}(Y) \otimes (\lambda|_{[0, 1]})$ on $Y \times
\mathbb{R}$, pairing the uniform discrete measure on $Y$ with Lebesgue measure restricted to
$[0, 1]$. -/
noncomputable def dartMeasure (Y : Type*) [Fintype Y] [MeasurableSpace Y] : Measure (Y × ℝ) :=
  (uniformDiscreteMeasure Y).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Unfolding formula for `InformationTheory.dartMeasure`. -/
lemma dartMeasure_def (Y : Type*) [Fintype Y] [MeasurableSpace Y] :
    dartMeasure Y = (uniformDiscreteMeasure Y).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by rfl

/-- The $K$-dart correlated seed measure $\mu_{\mathrm{dart}}(Y)^{\otimes K}$ on
$\mathrm{Fin}\,K \to Y \times \mathbb{R}$. -/
noncomputable def correlatedSeedMeasure (Y : Type*) [Fintype Y] [MeasurableSpace Y] (K : ℕ) :
    Measure (Fin K → Y × ℝ) := Measure.pi fun _ ↦ dartMeasure Y

/-- Unfolding formula for `InformationTheory.correlatedSeedMeasure`. -/
lemma correlatedSeedMeasure_def (Y : Type*) [Fintype Y] [MeasurableSpace Y] (K : ℕ) :
    correlatedSeedMeasure Y K = Measure.pi fun _ ↦ dartMeasure Y := by rfl

/-- Bridge identifying `InformationTheory.correlatedSeedMeasure Y K` with
`InformationTheory.sampleMeasure (dartMeasure Y) K`. -/
@[grind =] lemma correlatedSeedMeasure_eq_sampleMeasure (Y : Type*) [Fintype Y]
    [MeasurableSpace Y] (K : ℕ) :
    correlatedSeedMeasure Y K = sampleMeasure (dartMeasure Y) K := by
  rw [correlatedSeedMeasure_def, sampleMeasure_def]

end SamplingMeasures

/-! ### Normalization, singletons, and restricted Lebesgue interval measures -/

section MeasureNormalization

section GeneralFiniteMeasurableSpace

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y]

/-- Set evaluation of `InformationTheory.uniformDiscreteMeasure Y` on any subset $B \subseteq Y$ as
the weighted sum of Dirac evaluations $\sum_{y \in Y} |Y|^{-1} \delta_y(B)$. -/
lemma uniformDiscreteMeasure_apply (B : Set Y) :
    uniformDiscreteMeasure Y B = ∑ y : Y, (Fintype.card Y : ℝ≥0∞)⁻¹ * Measure.dirac y B := by
  rw [uniformDiscreteMeasure_def, ← Measure.sum_fintype, Measure.sum_apply_of_countable,
    tsum_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_apply, smul_eq_mul]

/-- Set evaluation of `InformationTheory.uniformDiscreteMeasure Y` on a measurable set $B \subseteq
Y$ in terms of the set indicator $\mathbf{1}_B$. -/
lemma uniformDiscreteMeasure_apply_indicator {B : Set Y} (hB : MeasurableSet B) :
    uniformDiscreteMeasure Y B = ∑ y : Y, (Fintype.card Y : ℝ≥0∞)⁻¹ * B.indicator 1 y := by
  rw [uniformDiscreteMeasure_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Measure.dirac_apply' y hB]

/-- Lower Lebesgue integral of a measurable function $f : Y \to [0, \infty]$ with respect to
`InformationTheory.uniformDiscreteMeasure Y`. -/
theorem lintegral_uniformDiscreteMeasure {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂uniformDiscreteMeasure Y = ∑ y : Y, (Fintype.card Y : ℝ≥0∞)⁻¹ * f y := by
  rw [uniformDiscreteMeasure_def, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' y hf]

end GeneralFiniteMeasurableSpace

/-- On an empty type $Y$, `InformationTheory.uniformDiscreteMeasure Y` is the zero measure. -/
@[simp] lemma uniformDiscreteMeasure_eq_zero_of_isEmpty (Y : Type*) [Fintype Y]
    [MeasurableSpace Y] [IsEmpty Y] : uniformDiscreteMeasure Y = 0 := by
  rw [uniformDiscreteMeasure_def, Finset.univ_eq_empty, Finset.sum_empty]

section MeasurableSingletons

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- On a finite measurable space $Y$ with measurable singletons, the uniform discrete measure of
$\{y\}$ equals $|Y|^{-1}$ in $[0, \infty]$. -/
@[simp, grind =] lemma uniformDiscreteMeasure_singleton (y : Y) :
    uniformDiscreteMeasure Y {y} = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformDiscreteMeasure_apply_indicator (measurableSet_singleton y)]
  have hsum :
      ∑ y' : Y, (Fintype.card Y : ℝ≥0∞)⁻¹ * ({y} : Set Y).indicator 1 y' =
        ∑ y' : Y, if y' = y then (Fintype.card Y : ℝ≥0∞)⁻¹ else 0 :=
    Finset.sum_congr rfl fun y' _ ↦ by by_cases hy : y' = y <;> simp [hy]
  rw [hsum, Finset.sum_ite_eq' Finset.univ y]; simp

/-- On a finite measurable space $Y$ with measurable singletons, the real uniform discrete measure
of $\{y\}$ equals $|Y|^{-1}$. -/
@[simp, grind =] lemma uniformDiscreteMeasure_real_singleton (y : Y) :
    (uniformDiscreteMeasure Y).real {y} = (Fintype.card Y : ℝ)⁻¹ := by
  rw [measureReal_def, uniformDiscreteMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- On a finite measurable space $Y$ with measurable singletons, the uniform discrete measure of a
finite subset $B$ equals $|B| \cdot |Y|^{-1}$ in $[0, \infty]$. -/
@[simp, grind =] lemma uniformDiscreteMeasure_finset (B : Finset Y) :
    uniformDiscreteMeasure Y (B : Set Y) = (B.card : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [← sum_measure_singleton]; simp [uniformDiscreteMeasure_singleton]

end MeasurableSingletons

/-- Lebesgue measure restricted to $[0, 1] \subseteq \mathbb{R}$ is a probability measure. -/
scoped instance volume_restrict_Icc_zero_one_isProbabilityMeasure :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- On every finite measurable space $Y$ (including empty $Y$), `uniformDiscreteMeasure Y` is a
finite measure. -/
instance uniformDiscreteMeasure_isFiniteMeasure (Y : Type*) [Fintype Y] [MeasurableSpace Y] :
    IsFiniteMeasure (uniformDiscreteMeasure Y) := by
  refine ⟨?_⟩
  by_cases hY : Nonempty Y
  · have hcard : (Fintype.card Y : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [uniformDiscreteMeasure_apply_indicator MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _)]
    exact ENNReal.one_lt_top
  · have : IsEmpty Y := not_nonempty_iff.mp hY
    simp

/-- On every nonempty finite measurable space $Y$, `uniformDiscreteMeasure Y` is a probability
measure. -/
instance uniformDiscreteMeasure_isProbabilityMeasure (Y : Type*) [Fintype Y] [MeasurableSpace Y]
    [Nonempty Y] : IsProbabilityMeasure (uniformDiscreteMeasure Y) := by
  refine ⟨?_⟩
  have hcard : (Fintype.card Y : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [uniformDiscreteMeasure_apply_indicator MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _)]

/-- On a finite measurable space $Y$ with measurable singletons, the real uniform discrete measure
of a finite subset $B$ equals $|B| \cdot |Y|^{-1}$. -/
@[simp, grind =] lemma uniformDiscreteMeasure_real_finset {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (B : Finset Y) :
    (uniformDiscreteMeasure Y).real (B : Set Y) = (B.card : ℝ) * (Fintype.card Y : ℝ)⁻¹ := by
  rw [measureReal_finset_eq_sum_singleton]
  by_cases hB : B.Nonempty
  · obtain ⟨y₀, _⟩ := hB
    have : Nonempty Y := ⟨y₀⟩
    simp [uniformDiscreteMeasure_real_singleton]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]; simp

/-- On a nonempty finite measurable space $Y$ with measurable singletons, the real singleton map
$y \mapsto (\mu_{\mathrm{unif}}(Y)).\mathrm{real}(\{y\})$ is a discrete probability distribution. -/
lemma isProbDist_uniformDiscreteMeasure_singleton (Y : Type*) [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Nonempty Y] :
    IsProbDist (fun y : Y ↦ (uniformDiscreteMeasure Y).real {y}) :=
  isProbDist_measureReal_singleton (uniformDiscreteMeasure Y)

/-- On every finite measurable space $Y$ (including empty $Y$), `dartMeasure Y` is a finite
measure. -/
instance dartMeasure_isFiniteMeasure (Y : Type*) [Fintype Y] [MeasurableSpace Y] :
    IsFiniteMeasure (dartMeasure Y) := by rw [dartMeasure_def]; infer_instance

/-- On every nonempty finite measurable space $Y$, `dartMeasure Y` is a probability measure. -/
instance dartMeasure_isProbabilityMeasure (Y : Type*) [Fintype Y] [MeasurableSpace Y] [Nonempty Y] :
    IsProbabilityMeasure (dartMeasure Y) := by rw [dartMeasure_def]; infer_instance

/-- On every finite measurable space $Y$ (including empty $Y$) and $K \in \mathbb{N}$,
`correlatedSeedMeasure Y K` is a finite measure. -/
instance correlatedSeedMeasure_isFiniteMeasure (Y : Type*) [Fintype Y] [MeasurableSpace Y]
    (K : ℕ) : IsFiniteMeasure (correlatedSeedMeasure Y K) := by
  rw [correlatedSeedMeasure_def]; infer_instance

/-- On every nonempty finite measurable space $Y$ and $K \in \mathbb{N}$,
`correlatedSeedMeasure Y K` is a probability measure. -/
instance correlatedSeedMeasure_isProbabilityMeasure (Y : Type*) [Fintype Y] [MeasurableSpace Y]
    [Nonempty Y] (K : ℕ) : IsProbabilityMeasure (correlatedSeedMeasure Y K) := by
  rw [correlatedSeedMeasure_def]; infer_instance

end MeasureNormalization

section RestrictedLebesgueIntervals

/-- For $p \le 1$, the $[0, 1]$-restricted Lebesgue measure of $(-\infty, p]$ equals
`ENNReal.ofReal (max p 0)`. -/
lemma volume_restrict_Icc_zero_one_Iic {p : ℝ} (hp : p ≤ 1) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Iic p) = ENNReal.ofReal (max p 0) := by
  rw [Measure.restrict_apply measurableSet_Iic]
  by_cases hp0 : 0 ≤ p
  · have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨hxp, h0x, _⟩ ↦ ⟨h0x, hxp⟩, fun ⟨h0x, hxp⟩ ↦ ⟨hxp, h0x, hxp.trans hp⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, max_eq_left hp0]
  · have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false]
      exact fun ⟨hxp, h0x, _⟩ ↦ hp0 (h0x.trans hxp)
    rw [hinter, measure_empty, max_eq_right (le_of_not_ge hp0), ENNReal.ofReal_zero]

/-- For $p \le 1$, the real $[0, 1]$-restricted Lebesgue measure of $(-\infty, p]$ equals
$\max(p, 0)$. -/
lemma volume_restrict_Icc_zero_one_real_Iic {p : ℝ} (hp : p ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic p) = max p 0 := by
  rw [measureReal_def, volume_restrict_Icc_zero_one_Iic hp,
    ENNReal.toReal_ofReal (le_max_right p 0)]

/-- For $p \ge 0$, the $[0, 1]$-restricted Lebesgue measure of $(p, \infty)$ equals
`ENNReal.ofReal (max (1 - p) 0)`. -/
lemma volume_restrict_Icc_zero_one_Ioi {p : ℝ} (hp : 0 ≤ p) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Ioi p) = ENNReal.ofReal (max (1 - p) 0) := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  by_cases hp1 : p ≤ 1
  · have hinter : Set.Ioi p ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc p 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨hpx, _, hx1⟩ ↦ ⟨hpx, hx1⟩, fun ⟨hpx, hx1⟩ ↦ ⟨hpx, hp.trans hpx.le, hx1⟩⟩
    rw [hinter, Real.volume_Ioc, max_eq_left (sub_nonneg.mpr hp1)]
  · have hinter : Set.Ioi p ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false]
      exact fun ⟨hpx, _, hx1⟩ ↦ hp1 (hpx.le.trans hx1)
    rw [hinter, measure_empty, max_eq_right (sub_nonpos.mpr (le_of_not_ge hp1)),
      ENNReal.ofReal_zero]

/-- For $p \ge 0$, the real $[0, 1]$-restricted Lebesgue measure of $(p, \infty)$ equals
$\max(1 - p, 0)$. -/
lemma volume_restrict_Icc_zero_one_real_Ioi {p : ℝ} (hp : 0 ≤ p) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ioi p) = max (1 - p) 0 := by
  rw [measureReal_def, volume_restrict_Icc_zero_one_Ioi hp,
    ENNReal.toReal_ofReal (le_max_right (1 - p) 0)]

/-- For $p \ge 0$ and $q \le 1$, the $[0, 1]$-restricted Lebesgue measure of $(p, q]$ equals
`ENNReal.ofReal (max (q - p) 0)`. -/
lemma volume_restrict_Icc_zero_one_Ioc {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Ioc p q) = ENNReal.ofReal (max (q - p) 0) := by
  rw [Measure.restrict_apply measurableSet_Ioc]
  have hinter : Set.Ioc p q ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc p q :=
    Set.inter_eq_left.mpr fun x ⟨hpx, hxq⟩ ↦ ⟨hp.trans hpx.le, hxq.trans hq⟩
  rw [hinter, Real.volume_Ioc]
  by_cases hpq : 0 ≤ q - p
  · rw [max_eq_left hpq]
  · rw [max_eq_right (le_of_not_ge hpq), ENNReal.ofReal_of_nonpos (le_of_not_ge hpq),
      ENNReal.ofReal_zero]

/-- For $p \ge 0$ and $q \le 1$, the real $[0, 1]$-restricted Lebesgue measure of $(p, q]$ equals
$\max(q - p, 0)$. -/
lemma volume_restrict_Icc_zero_one_real_Ioc {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ioc p q) = max (q - p) 0 := by
  rw [measureReal_def, volume_restrict_Icc_zero_one_Ioc hp hq,
    ENNReal.toReal_ofReal (le_max_right (q - p) 0)]

end RestrictedLebesgueIntervals

/-! ### Single-dart acceptance, rejection, and split-decision probabilities -/

section SingleDartEvents

private lemma measurableSet_of_fiber {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {E : Set (Y × ℝ)}
    (hE : ∀ y : Y, MeasurableSet {t : ℝ | (y, t) ∈ E}) : MeasurableSet E := by
  cases nonempty_fintype Y
  have hdecomp : E = ⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y) ×ˢ {t : ℝ | (y, t) ∈ E} := by
    ext ⟨y, t⟩; simp
  rw [hdecomp]
  exact Finset.measurableSet_biUnion Finset.univ fun y _ ↦ (measurableSet_singleton y).prod (hE y)

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Fiber decomposition of the real single-dart measure: for any subset $E \subseteq Y \times
\mathbb{R}$ with Borel-measurable vertical fibers $E_y = \{t \in \mathbb{R} \mid (y, t) \in E\}$,
`(dartMeasure Y).real E` equals $|Y|^{-1} \sum_{y \in Y} (\lambda|_{[0, 1]}).\mathrm{real}(E_y)$. -/
lemma dartMeasure_real_eq_sum_fiber {E : Set (Y × ℝ)}
    (hE : ∀ y : Y, MeasurableSet {t : ℝ | (y, t) ∈ E}) :
    (dartMeasure Y).real E =
      (Fintype.card Y : ℝ)⁻¹ *
        ∑ y : Y, (volume.restrict (Set.Icc (0 : ℝ) 1)).real {t : ℝ | (y, t) ∈ E} := by
  have hdecomp : E = ⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y) ×ˢ {t : ℝ | (y, t) ∈ E} := by
    ext ⟨y, t⟩; simp
  have hdisj :
      (((Finset.univ : Finset Y) : Set Y)).PairwiseDisjoint
        fun y ↦ ({y} : Set Y) ×ˢ {t : ℝ | (y, t) ∈ E} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨hy₁, _⟩ ⟨hy₂, _⟩ ↦ hne (hy₁.symm.trans hy₂)
  conv_lhs => rw [hdecomp]
  rw [measureReal_biUnion_finset hdisj fun y _ ↦ (measurableSet_singleton y).prod (hE y),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [dartMeasure_def, measureReal_prod_prod, uniformDiscreteMeasure_real_singleton]

/-- Single-dart acceptance probability in $B \subseteq Y$: for $P : Y \to \mathbb{R}$ with
$0 \le P(y) \le 1$, `(dartMeasure Y).real {d | d.1 ∈ B ∧ d.2 ≤ P d.1}` equals
$|Y|^{-1} \sum_{y \in Y} \mathbf{1}_B(y) P(y)$. -/
theorem dartMeasure_real_accept {P : Y → ℝ} (hP : ∀ y, 0 ≤ P y ∧ P y ≤ 1) (B : Set Y) :
    (dartMeasure Y).real {d : Y × ℝ | d.1 ∈ B ∧ d.2 ≤ P d.1} =
      (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, B.indicator P y := by
  have hfib (y : Y) : MeasurableSet {t : ℝ | y ∈ B ∧ t ≤ P y} := by
    by_cases hy : y ∈ B
    · have hset : {t : ℝ | y ∈ B ∧ t ≤ P y} = Set.Iic (P y) := by ext t; simp [hy]
      rw [hset]; exact measurableSet_Iic
    · have hset : {t : ℝ | y ∈ B ∧ t ≤ P y} = ∅ := by ext t; simp [hy]
      rw [hset]; exact MeasurableSet.empty
  rw [dartMeasure_real_eq_sum_fiber hfib]; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change (volume.restrict (Set.Icc (0 : ℝ) 1)).real {t : ℝ | y ∈ B ∧ t ≤ P y} = B.indicator P y
  by_cases hy : y ∈ B
  · have hset : {t : ℝ | y ∈ B ∧ t ≤ P y} = Set.Iic (P y) := by ext t; simp [hy]
    rw [hset, volume_restrict_Icc_zero_one_real_Iic (hP y).2, max_eq_left (hP y).1,
      Set.indicator_of_mem hy]
  · have hset : {t : ℝ | y ∈ B ∧ t ≤ P y} = ∅ := by ext t; simp [hy]
    rw [hset, measureReal_empty, Set.indicator_of_notMem hy]

/-- Finite-set specialization of `InformationTheory.dartMeasure_real_accept` for
$B : \mathrm{Finset}\,Y$. -/
lemma dartMeasure_real_accept_finset {P : Y → ℝ} (hP : ∀ y, 0 ≤ P y ∧ P y ≤ 1) (B : Finset Y) :
    (dartMeasure Y).real {d : Y × ℝ | d.1 ∈ B ∧ d.2 ≤ P d.1} =
      (Fintype.card Y : ℝ)⁻¹ * ∑ y ∈ B, P y := by
  have hcoe :
      {d : Y × ℝ | d.1 ∈ B ∧ d.2 ≤ P d.1} = {d : Y × ℝ | d.1 ∈ (B : Set Y) ∧ d.2 ≤ P d.1} := by
    ext d; simp
  rw [hcoe, dartMeasure_real_accept hP (B : Set Y),
    Finset.sum_indicator_subset P (Finset.subset_univ B)]

/-- Single-dart rejection probability on a nonempty finite space $Y$: for $P : Y \to \mathbb{R}$
with $0 \le P(y) \le 1$, `(dartMeasure Y).real {d | P d.1 < d.2}` equals
$1 - |Y|^{-1} \sum_{y \in Y} P(y)$. -/
theorem dartMeasure_real_reject [Nonempty Y] {P : Y → ℝ} (hP : ∀ y, 0 ≤ P y ∧ P y ≤ 1) :
    (dartMeasure Y).real {d : Y × ℝ | P d.1 < d.2} =
      1 - (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, P y := by
  have hfib (y : Y) : MeasurableSet {t : ℝ | P y < t} := measurableSet_Ioi
  rw [dartMeasure_real_eq_sum_fiber hfib]
  have hsum :
      ∑ y : Y, (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ioi (P y)) =
        (Fintype.card Y : ℝ) - ∑ y : Y, P y := by
    calc
      ∑ y : Y, (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ioi (P y))
        = ∑ y : Y, (1 - P y) := Finset.sum_congr rfl fun y _ ↦ by
            rw [volume_restrict_Icc_zero_one_real_Ioi (hP y).1,
              max_eq_left (sub_nonneg.mpr (hP y).2)]
      _ = (Fintype.card Y : ℝ) - ∑ y : Y, P y := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card Y : ℝ)⁻¹ *
      ∑ y : Y, (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ioi (P y)) = _
  rw [hsum, mul_sub, inv_mul_cancel₀ hcard]

/-- Single-dart rejection probability upper bound on an arbitrary finite space $Y$: if
$0 \le P(y) \le 1$ for all $y$ and $\sum_{y \in Y} P(y) \ge 1$, then
`(dartMeasure Y).real {d | P d.1 < d.2} ≤ 1 - |Y|⁻¹`. -/
lemma dartMeasure_real_reject_le {P : Y → ℝ} (hP : ∀ y, 0 ≤ P y ∧ P y ≤ 1)
    (hsum : 1 ≤ ∑ y : Y, P y) :
    (dartMeasure Y).real {d : Y × ℝ | P d.1 < d.2} ≤ 1 - (Fintype.card Y : ℝ)⁻¹ := by
  have hne : (Finset.univ : Finset Y).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum; linarith
  obtain ⟨y₀, _⟩ := hne
  have : Nonempty Y := ⟨y₀⟩
  rw [dartMeasure_real_reject hP]
  have hmul : (Fintype.card Y : ℝ)⁻¹ * 1 ≤ (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, P y :=
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
  linarith

/-- Single-dart split-decision probability: for $P, Q : Y \to \mathbb{R}$ with $0 \le P(y) \le 1$
and $0 \le Q(y) \le 1$, the real measure of $\{d \mid \min(P(d_1), Q(d_1)) < d_2 \le \max(P(d_1),
Q(d_1))\}$ equals $|Y|^{-1} \sum_{y \in Y} |P(y) - Q(y)|$. -/
theorem dartMeasure_real_split {P Q : Y → ℝ} (hP : ∀ y, 0 ≤ P y ∧ P y ≤ 1)
    (hQ : ∀ y, 0 ≤ Q y ∧ Q y ≤ 1) :
    (dartMeasure Y).real {d : Y × ℝ | min (P d.1) (Q d.1) < d.2 ∧ d.2 ≤ max (P d.1) (Q d.1)} =
      (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, |P y - Q y| := by
  have hfib (y : Y) : MeasurableSet {t : ℝ | min (P y) (Q y) < t ∧ t ≤ max (P y) (Q y)} :=
    measurableSet_Ioc
  rw [dartMeasure_real_eq_sum_fiber hfib]; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ioc (min (P y) (Q y)) (max (P y) (Q y))) =
    |P y - Q y|
  rw [volume_restrict_Icc_zero_one_real_Ioc (le_min (hP y).1 (hQ y).1) (max_le (hP y).2 (hQ y).2),
    max_sub_min_eq_abs, abs_sub_comm, max_eq_left (abs_nonneg (P y - Q y))]

end SingleDartEvents

/-! ### The $K$-step correlated rejection sampler -/

section CorrelatedSamplerDef

variable {Y : Type*}

/-- The $K$-step correlated rejection sampler $\mathcal{C}_K(P, y_0, r)$ on outcome space $Y$ with
weight function $P : Y \to \mathbb{R}$ and fallback $y_0 \in Y$: returns $y_0$ at $K = 0$, and at
$K + 1$ accepts `(r 0).1` if `(r 0).2 ≤ P (r 0).1`, recursing on `Fin.tail r` otherwise. -/
@[expose] noncomputable def correlatedSampler (P : Y → ℝ) (y₀ : Y) :
    ∀ {K : ℕ}, (Fin K → Y × ℝ) → Y
  | 0, _ => y₀
  | _ + 1, r => if (r 0).2 ≤ P (r 0).1 then (r 0).1 else correlatedSampler P y₀ (Fin.tail r)

/-- Base evaluation of `InformationTheory.correlatedSampler` at horizon $K = 0$. -/
@[simp, grind =] lemma correlatedSampler_zero (P : Y → ℝ) (y₀ : Y) (r : Fin 0 → Y × ℝ) :
    correlatedSampler P y₀ r = y₀ := rfl

/-- One-step unfolding of `InformationTheory.correlatedSampler` at horizon $K + 1$. -/
@[simp, grind =] lemma correlatedSampler_succ (P : Y → ℝ) (y₀ : Y) {K : ℕ}
    (r : Fin (K + 1) → Y × ℝ) :
    correlatedSampler P y₀ r =
      if (r 0).2 ≤ P (r 0).1 then (r 0).1 else correlatedSampler P y₀ (Fin.tail r) := rfl

/-- Acceptance step of `InformationTheory.correlatedSampler` when `(r 0).2 ≤ P (r 0).1`. -/
lemma correlatedSampler_succ_of_le {P : Y → ℝ} (y₀ : Y) {K : ℕ} {r : Fin (K + 1) → Y × ℝ}
    (h : (r 0).2 ≤ P (r 0).1) : correlatedSampler P y₀ r = (r 0).1 := by
  simp only [correlatedSampler_succ, h, ↓reduceIte]

/-- Rejection step of `InformationTheory.correlatedSampler` when `P (r 0).1 < (r 0).2`. -/
lemma correlatedSampler_succ_of_lt {P : Y → ℝ} (y₀ : Y) {K : ℕ} {r : Fin (K + 1) → Y × ℝ}
    (h : P (r 0).1 < (r 0).2) :
    correlatedSampler P y₀ r = correlatedSampler P y₀ (Fin.tail r) := by
  simp only [correlatedSampler_succ, not_le_of_gt h, ↓reduceIte]

end CorrelatedSamplerDef

/-! ### Head--tail product equivalence and joint measurability -/

section HeadTailAndMeasurability

/-- Without requiring measurable singletons in $Y$, splitting coordinate $0$ via
`MeasurableEquiv.piFinSuccAbove` is measure-preserving from `correlatedSeedMeasure Y (K + 1)` to
`(dartMeasure Y).prod (correlatedSeedMeasure Y K)`. -/
theorem measurePreserving_piFinSuccAbove_correlatedSeedMeasure (Y : Type*) [Fintype Y]
    [MeasurableSpace Y] (K : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Y × ℝ) 0)
      (correlatedSeedMeasure Y (K + 1)) ((dartMeasure Y).prod (correlatedSeedMeasure Y K)) := by
  rw [correlatedSeedMeasure_def, correlatedSeedMeasure_def]
  exact measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ dartMeasure Y) 0

/-- Preimage measure identity under `MeasurableEquiv.piFinSuccAbove` at index $0$ for
`InformationTheory.correlatedSeedMeasure` (holding for every set $E$, without measurability). -/
lemma correlatedSeedMeasure_piFinSuccAbove_preimage (Y : Type*) [Fintype Y] [MeasurableSpace Y]
    (K : ℕ) (E : Set ((Y × ℝ) × (Fin K → Y × ℝ))) :
    correlatedSeedMeasure Y (K + 1)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Y × ℝ) 0) ⁻¹' E) =
      ((dartMeasure Y).prod (correlatedSeedMeasure Y K)) E := by
  rw [← (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Y × ℝ) 0).map_apply,
    (measurePreserving_piFinSuccAbove_correlatedSeedMeasure Y K).map_eq]

/-- Real preimage measure identity under `MeasurableEquiv.piFinSuccAbove` at index $0$ for
`InformationTheory.correlatedSeedMeasure` (holding for every set $E$, without measurability). -/
lemma correlatedSeedMeasure_real_piFinSuccAbove_preimage (Y : Type*) [Fintype Y]
    [MeasurableSpace Y] (K : ℕ) (E : Set ((Y × ℝ) × (Fin K → Y × ℝ))) :
    (correlatedSeedMeasure Y (K + 1)).real
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Y × ℝ) 0) ⁻¹' E) =
      ((dartMeasure Y).prod (correlatedSeedMeasure Y K)).real E := by
  simp only [measureReal_def, correlatedSeedMeasure_piFinSuccAbove_preimage]

/-- At horizon $K = 0$, the disagreement event between any two weight functions $P$ and $Q$ with
common fallback $y_0$ is empty and therefore has real seed measure $0$. -/
lemma correlatedSeedMeasure_real_ne_zero {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    (P Q : Y → ℝ) (y₀ : Y) :
    (correlatedSeedMeasure Y 0).real
      {r : Fin 0 → Y × ℝ | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r} = 0 := by simp

/-- Joint measurability of $(\omega, r) \mapsto \mathcal{C}_K(P(\omega), y_0, r)$ on
$\Omega \times (\mathrm{Fin}\,K \to Y \times \mathbb{R})$ whenever $Y$ is finite with measurable
singletons and every coordinate $\omega \mapsto P(\omega, y)$ is measurable. -/
theorem measurable_correlatedSampler_uncurry {Y Ω : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Ω] {P : Ω → Y → ℝ}
    (hP : ∀ y, Measurable (fun ω ↦ P ω y)) (y₀ : Y) {K : ℕ} :
    Measurable (fun p : Ω × (Fin K → Y × ℝ) ↦ correlatedSampler (P p.1) y₀ p.2) := by
  cases nonempty_fintype Y
  induction K with
  | zero => simp only [correlatedSampler_zero]; exact measurable_const
  | succ K ih =>
    simp only [correlatedSampler_succ]
    let fy0 : Ω × (Fin (K + 1) → Y × ℝ) → Y := fun p ↦ (p.2 0).1
    have hy0 : Measurable fy0 := ((measurable_pi_apply (0 : Fin (K + 1))).comp measurable_snd).fst
    have ht0 : Measurable (fun p : Ω × (Fin (K + 1) → Y × ℝ) ↦ (p.2 0).2) :=
      ((measurable_pi_apply (0 : Fin (K + 1))).comp measurable_snd).snd
    have hP0 : Measurable (fun p : Ω × (Fin (K + 1) → Y × ℝ) ↦ P p.1 (p.2 0).1) := by
      have heq :
          (fun p : Ω × (Fin (K + 1) → Y × ℝ) ↦ P p.1 (p.2 0).1) =
            fun p ↦ ∑ y : Y, (fy0 ⁻¹' ({y} : Set Y)).indicator (fun q ↦ P q.1 y) p := by
        ext p; classical
        have hterm (y : Y) :
            (fy0 ⁻¹' ({y} : Set Y)).indicator (fun q ↦ P q.1 y) p =
              if (p.2 0).1 = y then P p.1 y else 0 := by
          by_cases hy : (p.2 0).1 = y <;> simp [fy0, hy]
        simp_rw [hterm]; rw [Finset.sum_ite_eq Finset.univ (p.2 0).1]; simp
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun y _ ↦
        ((hP y).comp measurable_fst).indicator (hy0 (measurableSet_singleton y))
    have htail : Measurable (fun p : Ω × (Fin (K + 1) → Y × ℝ) ↦ Fin.tail p.2) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd
    exact Measurable.ite (measurableSet_le ht0 hP0) hy0 (ih.comp (measurable_fst.prodMk htail))

/-- For any weight function $P_0 : Y \to \mathbb{R}$ and fallback $y_0 \in Y$ on a finite
measurable space $Y$ with measurable singletons, $r \mapsto \mathcal{C}_K(P_0, y_0, r)$ is
measurable. -/
theorem measurable_correlatedSampler {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P₀ : Y → ℝ) (y₀ : Y) {K : ℕ} :
    Measurable (correlatedSampler P₀ y₀ (K := K)) :=
  (measurable_correlatedSampler_uncurry (Ω := Unit) (P := fun _ ↦ P₀) (fun _ ↦ measurable_const)
    y₀).comp (measurable_const.prodMk measurable_id : Measurable fun r : Fin K → Y × ℝ ↦ ((), r))

end HeadTailAndMeasurability

/-! ### Marginal recurrence, $K$-step accuracy, and coupling disagreement bounds -/

section GoodEnvironmentMeasurability

/-- For any finite type $Y$ and measurable coordinate maps $\omega \mapsto P(\omega, y)$ and
$\omega \mapsto Q(\omega, y)$ on a measurable space $\Omega$, the good-environment event where
$P(\omega)$ is a probability distribution, $0 \le Q(\omega, \cdot) \le 1$, and
$\sum_{y \in Y} |P(\omega, y) - Q(\omega, y)| \le \rho_0$ is measurable. -/
lemma measurableSet_correlatedSampler_goodEnv {Y Ω : Type*} [Fintype Y] [MeasurableSpace Ω]
    {P Q : Ω → Y → ℝ} (hP : ∀ y, Measurable (fun ω ↦ P ω y))
    (hQ : ∀ y, Measurable (fun ω ↦ Q ω y)) (ρ₀ : ℝ) :
    MeasurableSet {ω : Ω | IsProbDist (P ω) ∧ (∀ y, 0 ≤ Q ω y ∧ Q ω y ≤ 1) ∧
      ∑ y : Y, |P ω y - Q ω y| ≤ ρ₀} := by
  simp_rw [isProbDist_iff]
  have hP_nonneg : MeasurableSet {ω : Ω | ∀ y : Y, 0 ≤ P ω y} := by
    have hset : {ω : Ω | ∀ y : Y, 0 ≤ P ω y} = ⋂ y : Y, {ω : Ω | 0 ≤ P ω y} := by ext ω; simp
    rw [hset]; exact MeasurableSet.iInter fun y ↦ measurableSet_le measurable_const (hP y)
  have hP_sum : MeasurableSet {ω : Ω | ∑ y : Y, P ω y = 1} :=
    measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun y _ ↦ hP y) measurable_const
  have hQ_bdd : MeasurableSet {ω : Ω | ∀ y : Y, 0 ≤ Q ω y ∧ Q ω y ≤ 1} := by
    have hset :
        {ω : Ω | ∀ y : Y, 0 ≤ Q ω y ∧ Q ω y ≤ 1} =
          ⋂ y : Y, ({ω : Ω | 0 ≤ Q ω y} ∩ {ω : Ω | Q ω y ≤ 1}) := by ext ω; simp
    rw [hset]
    exact MeasurableSet.iInter fun y ↦
      (measurableSet_le measurable_const (hQ y)).inter (measurableSet_le (hQ y) measurable_const)
  have hL1 : MeasurableSet {ω : Ω | ∑ y : Y, |P ω y - Q ω y| ≤ ρ₀} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun y _ ↦ ((hP y).sub (hQ y)).norm)
      measurable_const
  exact (hP_nonneg.inter hP_sum).inter (hQ_bdd.inter hL1)

end GoodEnvironmentMeasurability

section MarginalAndCouplingBounds

private lemma card_inv_sub_nonneg {Y : Type*} [Fintype Y] (y₀ : Y) :
    0 ≤ 1 - (Fintype.card Y : ℝ)⁻¹ :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨y₀⟩)))

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Exact one-step marginal recurrence for the $K$-step correlated rejection sampler: for any
discrete probability distribution $P$ on $Y$, fallback $y_0 \in Y$, horizon $K \in \mathbb{N}$, and
subset $B \subseteq Y$,
`u_{K+1}(B) = |Y|⁻¹ * (∑ y, B.indicator P y) + (1 - |Y|⁻¹) * u_K(B)`. -/
theorem correlatedSeedMeasure_real_mem_succ {P : Y → ℝ} (hP : IsProbDist P) (y₀ : Y) (K : ℕ)
    (B : Set Y) :
    (correlatedSeedMeasure Y (K + 1)).real {r | correlatedSampler P y₀ r ∈ B} =
      (Fintype.card Y : ℝ)⁻¹ * (∑ y : Y, B.indicator P y) +
        (1 - (Fintype.card Y : ℝ)⁻¹) *
          (correlatedSeedMeasure Y K).real {r | correlatedSampler P y₀ r ∈ B} := by
  have : Nonempty Y := ⟨y₀⟩
  have hPbdd : ∀ y, 0 ≤ P y ∧ P y ≤ 1 := fun y ↦ ⟨hP.nonneg y, hP.le_one y⟩
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Y × ℝ) 0
  let AB : Set (Y × ℝ) := {d | d.1 ∈ B ∧ d.2 ≤ P d.1}
  let RP : Set (Y × ℝ) := {d | P d.1 < d.2}
  let TK : Set (Fin K → Y × ℝ) := {r' | correlatedSampler P y₀ r' ∈ B}
  have hset :
      {r : Fin (K + 1) → Y × ℝ | correlatedSampler P y₀ r ∈ B} =
        e₀ ⁻¹' ((AB ×ˢ Set.univ) ∪ (RP ×ˢ TK)) := by
    ext r
    have he1 : (e₀ r).1 = r 0 := rfl
    have he2 : (e₀ r).2 = Fin.tail r := rfl
    simp only [Set.mem_ofPred_eq, correlatedSampler_succ, Set.mem_preimage, Set.mem_union,
      Set.mem_prod, Set.mem_univ, and_true, he1, he2, AB, RP, TK]
    by_cases hle : (r 0).2 ≤ P (r 0).1
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  have hdisj : Disjoint (AB ×ˢ (Set.univ : Set (Fin K → Y × ℝ))) (RP ×ˢ TK) :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨⟨_, hdle⟩, _⟩ ⟨hdlt, _⟩ ↦ not_lt_of_ge hdle hdlt
  have hmRP : MeasurableSet RP :=
    measurableSet_of_fiber fun y ↦ (measurableSet_Ioi : MeasurableSet (Set.Ioi (P y)))
  have hmTK : MeasurableSet TK := measurable_correlatedSampler P y₀ B.toFinite.measurableSet
  rw [hset, correlatedSeedMeasure_real_piFinSuccAbove_preimage,
    measureReal_union hdisj (hmRP.prod hmTK), measureReal_prod_prod, measureReal_prod_prod,
    probReal_univ, mul_one, dartMeasure_real_accept hPbdd B, dartMeasure_real_reject hPbdd,
    hP.sum_eq_one, mul_one]

/-- Finite-set specialization of `InformationTheory.correlatedSeedMeasure_real_mem_succ` for
$B : \mathrm{Finset}\,Y$. -/
lemma correlatedSeedMeasure_real_mem_succ_finset {P : Y → ℝ} (hP : IsProbDist P) (y₀ : Y) (K : ℕ)
    (B : Finset Y) :
    (correlatedSeedMeasure Y (K + 1)).real {r | correlatedSampler P y₀ r ∈ B} =
      (Fintype.card Y : ℝ)⁻¹ * (∑ y ∈ B, P y) +
        (1 - (Fintype.card Y : ℝ)⁻¹) *
          (correlatedSeedMeasure Y K).real {r | correlatedSampler P y₀ r ∈ B} := by
  have hcoe (m : ℕ) :
      {r : Fin m → Y × ℝ | correlatedSampler P y₀ r ∈ B} =
        {r : Fin m → Y × ℝ | correlatedSampler P y₀ r ∈ (B : Set Y)} := by ext r; simp
  rw [hcoe (K + 1), hcoe K, correlatedSeedMeasure_real_mem_succ hP y₀ K (B : Set Y),
    Finset.sum_indicator_subset P (Finset.subset_univ B)]

/-- Lower $K$-step marginal accuracy bound: for any discrete probability distribution $P$ on $Y$,
fallback $y_0 \in Y$, horizon $K \in \mathbb{N}$, and subset $B \subseteq Y$,
$(1 - (1 - |Y|^{-1})^K) \sum_{y \in Y} \mathbf{1}_B(y) P(y) \le u_K(B)$. -/
theorem correlatedSeedMeasure_real_mem_ge {P : Y → ℝ} (hP : IsProbDist P) (y₀ : Y) (K : ℕ)
    (B : Set Y) :
    (1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ K) * (∑ y : Y, B.indicator P y) ≤
      (correlatedSeedMeasure Y K).real {r | correlatedSampler P y₀ r ∈ B} := by
  have hc : 0 ≤ 1 - (Fintype.card Y : ℝ)⁻¹ := card_inv_sub_nonneg y₀
  induction K with
  | zero => simp only [pow_zero, sub_self, zero_mul]; exact measureReal_nonneg
  | succ K ih =>
    rw [correlatedSeedMeasure_real_mem_succ hP y₀ K B]
    have hstep := mul_le_mul_of_nonneg_left ih hc
    have hid :
        (Fintype.card Y : ℝ)⁻¹ * (∑ y : Y, B.indicator P y) +
          (1 - (Fintype.card Y : ℝ)⁻¹) *
            ((1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ K) * (∑ y : Y, B.indicator P y)) =
          (1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ (K + 1)) * (∑ y : Y, B.indicator P y) := by ring
    linarith

/-- Finite-set specialization of `InformationTheory.correlatedSeedMeasure_real_mem_ge` for
$B : \mathrm{Finset}\,Y$. -/
lemma correlatedSeedMeasure_real_mem_ge_finset {P : Y → ℝ} (hP : IsProbDist P) (y₀ : Y) (K : ℕ)
    (B : Finset Y) :
    (1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ K) * (∑ y ∈ B, P y) ≤
      (correlatedSeedMeasure Y K).real {r | correlatedSampler P y₀ r ∈ B} := by
  rw [← Finset.sum_indicator_subset P (Finset.subset_univ B)]
  exact correlatedSeedMeasure_real_mem_ge hP y₀ K (B : Set Y)

/-- Upper $K$-step marginal accuracy bound: for any discrete probability distribution $P$ on $Y$,
fallback $y_0 \in Y$, horizon $K \in \mathbb{N}$, and subset $B \subseteq Y$,
$u_K(B) \le \sum_{y \in Y} \mathbf{1}_B(y) P(y) + (1 - |Y|^{-1})^K$. -/
theorem correlatedSeedMeasure_real_mem_le {P : Y → ℝ} (hP : IsProbDist P) (y₀ : Y) (K : ℕ)
    (B : Set Y) :
    (correlatedSeedMeasure Y K).real {r | correlatedSampler P y₀ r ∈ B} ≤
      (∑ y : Y, B.indicator P y) + (1 - (Fintype.card Y : ℝ)⁻¹) ^ K := by
  have : Nonempty Y := ⟨y₀⟩
  have hc : 0 ≤ 1 - (Fintype.card Y : ℝ)⁻¹ := card_inv_sub_nonneg y₀
  have hB_nonneg : 0 ≤ ∑ y : Y, B.indicator P y :=
    Finset.sum_nonneg fun y _ ↦ Set.indicator_nonneg (fun y' _ ↦ hP.nonneg y') y
  induction K with
  | zero =>
    simp only [pow_zero]
    have hle1 : (correlatedSeedMeasure Y 0).real {r | correlatedSampler P y₀ r ∈ B} ≤ 1 :=
      measureReal_le_one
    linarith
  | succ K ih =>
    rw [correlatedSeedMeasure_real_mem_succ hP y₀ K B]
    have hstep := mul_le_mul_of_nonneg_left ih hc
    have hid :
        (Fintype.card Y : ℝ)⁻¹ * (∑ y : Y, B.indicator P y) +
          (1 - (Fintype.card Y : ℝ)⁻¹) *
            ((∑ y : Y, B.indicator P y) + (1 - (Fintype.card Y : ℝ)⁻¹) ^ K) =
          (∑ y : Y, B.indicator P y) + (1 - (Fintype.card Y : ℝ)⁻¹) ^ (K + 1) := by ring
    linarith

/-- Finite-set specialization of `InformationTheory.correlatedSeedMeasure_real_mem_le` for
$B : \mathrm{Finset}\,Y$. -/
lemma correlatedSeedMeasure_real_mem_le_finset {P : Y → ℝ} (hP : IsProbDist P) (y₀ : Y) (K : ℕ)
    (B : Finset Y) :
    (correlatedSeedMeasure Y K).real {r | correlatedSampler P y₀ r ∈ B} ≤
      (∑ y ∈ B, P y) + (1 - (Fintype.card Y : ℝ)⁻¹) ^ K := by
  rw [← Finset.sum_indicator_subset P (Finset.subset_univ B)]
  exact correlatedSeedMeasure_real_mem_le hP y₀ K (B : Set Y)

/-- One-step coupling disagreement recurrence inequality: for a discrete probability distribution
$P$ on $Y$, a weight function $Q : Y \to \mathbb{R}$ with $0 \le Q(y) \le 1$, and fallback $y_0$,
`v_{K+1} ≤ |Y|⁻¹ * ∑ y, |P y - Q y| + (1 - |Y|⁻¹) * v_K`. -/
theorem correlatedSeedMeasure_real_ne_succ_le {P Q : Y → ℝ} (hP : IsProbDist P)
    (hQ : ∀ y, 0 ≤ Q y ∧ Q y ≤ 1) (y₀ : Y) (K : ℕ) :
    (correlatedSeedMeasure Y (K + 1)).real
        {r | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r} ≤
      (Fintype.card Y : ℝ)⁻¹ * (∑ y : Y, |P y - Q y|) +
        (1 - (Fintype.card Y : ℝ)⁻¹) *
          (correlatedSeedMeasure Y K).real
            {r | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r} := by
  have : Nonempty Y := ⟨y₀⟩
  have hPbdd : ∀ y, 0 ≤ P y ∧ P y ≤ 1 := fun y ↦ ⟨hP.nonneg y, hP.le_one y⟩
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Y × ℝ) 0
  let SPQ : Set (Y × ℝ) := {d | min (P d.1) (Q d.1) < d.2 ∧ d.2 ≤ max (P d.1) (Q d.1)}
  let RP : Set (Y × ℝ) := {d | P d.1 < d.2}
  let DK : Set (Fin K → Y × ℝ) := {r' | correlatedSampler P y₀ r' ≠ correlatedSampler Q y₀ r'}
  have hsub :
      {r : Fin (K + 1) → Y × ℝ | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r} ⊆
        e₀ ⁻¹' ((SPQ ×ˢ Set.univ) ∪ (RP ×ˢ DK)) := by
    intro r hr
    have he1 : (e₀ r).1 = r 0 := rfl
    have he2 : (e₀ r).2 = Fin.tail r := rfl
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, he1, he2,
      SPQ, RP, DK, Set.mem_ofPred_eq]
    by_cases hmin : (r 0).2 ≤ min (P (r 0).1) (Q (r 0).1)
    · exfalso; apply hr
      rw [correlatedSampler_succ_of_le y₀ (hmin.trans (min_le_left _ _)),
        correlatedSampler_succ_of_le y₀ (hmin.trans (min_le_right _ _))]
    · by_cases hmax : (r 0).2 ≤ max (P (r 0).1) (Q (r 0).1)
      · exact Or.inl ⟨lt_of_not_ge hmin, hmax⟩
      · have hgt : max (P (r 0).1) (Q (r 0).1) < (r 0).2 := lt_of_not_ge hmax
        have hgtP : P (r 0).1 < (r 0).2 := (le_max_left _ _).trans_lt hgt
        have hgtQ : Q (r 0).1 < (r 0).2 := (le_max_right _ _).trans_lt hgt
        refine Or.inr ⟨hgtP, fun heq ↦ hr ?_⟩
        rw [correlatedSampler_succ_of_lt y₀ hgtP, correlatedSampler_succ_of_lt y₀ hgtQ, heq]
  calc
    (correlatedSeedMeasure Y (K + 1)).real
        {r | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r}
      ≤ (correlatedSeedMeasure Y (K + 1)).real (e₀ ⁻¹' ((SPQ ×ˢ Set.univ) ∪ (RP ×ˢ DK))) :=
          measureReal_mono hsub
    _ = ((dartMeasure Y).prod (correlatedSeedMeasure Y K)).real
          ((SPQ ×ˢ Set.univ) ∪ (RP ×ˢ DK)) :=
          correlatedSeedMeasure_real_piFinSuccAbove_preimage Y K _
    _ ≤ ((dartMeasure Y).prod (correlatedSeedMeasure Y K)).real (SPQ ×ˢ Set.univ) +
          ((dartMeasure Y).prod (correlatedSeedMeasure Y K)).real (RP ×ˢ DK) :=
          measureReal_union_le _ _
    _ = (Fintype.card Y : ℝ)⁻¹ * (∑ y : Y, |P y - Q y|) +
          (1 - (Fintype.card Y : ℝ)⁻¹) * (correlatedSeedMeasure Y K).real DK := by
          rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one,
            dartMeasure_real_split hPbdd hQ, dartMeasure_real_reject hPbdd, hP.sum_eq_one, mul_one]

/-- Single-step ($K = 1$) coupling disagreement bound: for `IsProbDist P` and
`∀ y, 0 ≤ Q y ∧ Q y ≤ 1`, `v_1 ≤ |Y|⁻¹ * ∑ y, |P y - Q y|`. -/
lemma correlatedSeedMeasure_real_ne_one_le {P Q : Y → ℝ} (hP : IsProbDist P)
    (hQ : ∀ y, 0 ≤ Q y ∧ Q y ≤ 1) (y₀ : Y) :
    (correlatedSeedMeasure Y 1).real
        {r | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r} ≤
      (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, |P y - Q y| := by
  have h := correlatedSeedMeasure_real_ne_succ_le hP hQ y₀ 0
  rwa [correlatedSeedMeasure_real_ne_zero, mul_zero, add_zero] at h

/-- Horizon-uniform $K$-step coupling disagreement bound: for any discrete probability distribution
$P$ on $Y$, weight function $Q : Y \to \mathbb{R}$ with $0 \le Q(y) \le 1$, fallback $y_0 \in Y$,
and $K \in \mathbb{N}$, `v_K ≤ ∑ y, |P y - Q y|`. -/
theorem correlatedSeedMeasure_real_ne_le {P Q : Y → ℝ} (hP : IsProbDist P)
    (hQ : ∀ y, 0 ≤ Q y ∧ Q y ≤ 1) (y₀ : Y) (K : ℕ) :
    (correlatedSeedMeasure Y K).real
        {r | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r} ≤
      ∑ y : Y, |P y - Q y| := by
  have hc : 0 ≤ 1 - (Fintype.card Y : ℝ)⁻¹ := card_inv_sub_nonneg y₀
  induction K with
  | zero =>
    rw [correlatedSeedMeasure_real_ne_zero]
    exact Finset.sum_nonneg fun y _ ↦ abs_nonneg (P y - Q y)
  | succ K ih =>
    calc
      (correlatedSeedMeasure Y (K + 1)).real
          {r | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r}
        ≤ (Fintype.card Y : ℝ)⁻¹ * (∑ y : Y, |P y - Q y|) +
            (1 - (Fintype.card Y : ℝ)⁻¹) *
              (correlatedSeedMeasure Y K).real
                {r | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r} :=
            correlatedSeedMeasure_real_ne_succ_le hP hQ y₀ K
      _ ≤ (Fintype.card Y : ℝ)⁻¹ * (∑ y : Y, |P y - Q y|) +
            (1 - (Fintype.card Y : ℝ)⁻¹) * (∑ y : Y, |P y - Q y|) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hc)
      _ = ∑ y : Y, |P y - Q y| := by ring

/-- Total-variation form of `InformationTheory.correlatedSeedMeasure_real_ne_le` when both $P$ and
$Q$ are discrete probability distributions on $Y$: `v_K ≤ 2 * finTvDist P Q`. -/
lemma correlatedSeedMeasure_real_ne_le_two_mul_finTvDist {P Q : Y → ℝ} (hP : IsProbDist P)
    (hQ : IsProbDist Q) (y₀ : Y) (K : ℕ) :
    (correlatedSeedMeasure Y K).real
        {r | correlatedSampler P y₀ r ≠ correlatedSampler Q y₀ r} ≤
      2 * finTvDist P Q := by
  have hQbdd : ∀ y, 0 ≤ Q y ∧ Q y ≤ 1 := fun y ↦ ⟨hQ.nonneg y, hQ.le_one y⟩
  refine (correlatedSeedMeasure_real_ne_le hP hQbdd y₀ K).trans_eq ?_
  rw [finTvDist_apply]; ring

/-- Environment-conditioned coupling disagreement bound: on a probability space
$(\Omega, \mu_\Omega)$ with coordinatewise measurable families $P, Q : \Omega \to Y \to \mathbb{R}$,
for any $\rho_0 \ge 0$ and any (not necessarily measurable) subset $G \subseteq G_{\mathrm{good}}$,
the joint real disagreement probability under $\mu_\Omega \otimes \mu_{\mathrm{seed}}(Y, K)$ is at
most $\mu_\Omega.\mathrm{real}(G^c) + \rho_0$. -/
theorem correlatedSeedMeasure_prod_real_ne_le {Ω : Type*} [MeasurableSpace Ω] (μΩ : Measure Ω)
    [IsProbabilityMeasure μΩ] {P Q : Ω → Y → ℝ} (hP : ∀ y, Measurable (fun ω ↦ P ω y))
    (hQ : ∀ y, Measurable (fun ω ↦ Q ω y)) (y₀ : Y) (K : ℕ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {G : Set Ω}
    (hG : G ⊆ {ω : Ω | IsProbDist (P ω) ∧ (∀ y, 0 ≤ Q ω y ∧ Q ω y ≤ 1) ∧
      ∑ y : Y, |P ω y - Q ω y| ≤ ρ₀}) :
    (μΩ.prod (correlatedSeedMeasure Y K)).real
        {p : Ω × (Fin K → Y × ℝ) |
          correlatedSampler (P p.1) y₀ p.2 ≠ correlatedSampler (Q p.1) y₀ p.2} ≤
      μΩ.real Gᶜ + ρ₀ := by
  have : Nonempty Y := ⟨y₀⟩
  let ν := correlatedSeedMeasure Y K
  let Ggood : Set Ω := {ω : Ω | IsProbDist (P ω) ∧ (∀ y, 0 ≤ Q ω y ∧ Q ω y ≤ 1) ∧
    ∑ y : Y, |P ω y - Q ω y| ≤ ρ₀}
  let D : Set (Ω × (Fin K → Y × ℝ)) :=
    {p | correlatedSampler (P p.1) y₀ p.2 ≠ correlatedSampler (Q p.1) y₀ p.2}
  have hmG : MeasurableSet Ggood := measurableSet_correlatedSampler_goodEnv hP hQ ρ₀
  have hmD : MeasurableSet D := ((measurable_correlatedSampler_uncurry hP y₀).prodMk
    (measurable_correlatedSampler_uncurry hQ y₀)) {q : Y × Y | q.1 ≠ q.2}.toFinite.measurableSet
  have hpoint (ω : Ω) :
      ν (Prod.mk ω ⁻¹' D) ≤ Ggoodᶜ.indicator 1 ω + ENNReal.ofReal ρ₀ := by
    by_cases hω : ω ∈ Ggood
    · have ⟨hPω, hQω, hL1ω⟩ := hω
      have hv_real : ν.real (Prod.mk ω ⁻¹' D) ≤ ρ₀ :=
        (correlatedSeedMeasure_real_ne_le hPω hQω y₀ K).trans hL1ω
      have hv_enn : ν (Prod.mk ω ⁻¹' D) ≤ ENNReal.ofReal ρ₀ := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]; exact ENNReal.ofReal_le_ofReal hv_real
      have hnotc : ω ∉ Ggoodᶜ := fun hc ↦ hc hω
      rw [Set.indicator_of_notMem hnotc, zero_add]; exact hv_enn
    · have hmemc : ω ∈ Ggoodᶜ := hω
      calc
        ν (Prod.mk ω ⁻¹' D) ≤ 1 := prob_le_one
        _ ≤ 1 + ENNReal.ofReal ρ₀ := le_self_add
        _ = Ggoodᶜ.indicator 1 ω + ENNReal.ofReal ρ₀ := by simp [hmemc]
  have hprod_le : (μΩ.prod ν) D ≤ μΩ Gᶜ + ENNReal.ofReal ρ₀ := by
    rw [Measure.prod_apply hmD]
    calc
      ∫⁻ ω, ν (Prod.mk ω ⁻¹' D) ∂μΩ
        ≤ ∫⁻ ω, (Ggoodᶜ.indicator 1 ω + ENNReal.ofReal ρ₀) ∂μΩ := lintegral_mono hpoint
      _ = (∫⁻ ω, Ggoodᶜ.indicator 1 ω ∂μΩ) + ∫⁻ _, ENNReal.ofReal ρ₀ ∂μΩ :=
          lintegral_add_right _ measurable_const
      _ = μΩ Ggoodᶜ + ENNReal.ofReal ρ₀ := by
          rw [lintegral_indicator_one hmG.compl, lintegral_const, measure_univ, mul_one]
      _ ≤ μΩ Gᶜ + ENNReal.ofReal ρ₀ :=
          add_le_add (measure_mono (Set.compl_subset_compl.mpr hG)) le_rfl
  have htop : μΩ Gᶜ + ENNReal.ofReal ρ₀ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μΩ Gᶜ, ENNReal.ofReal_ne_top⟩
  calc
    (μΩ.prod ν).real D = ((μΩ.prod ν) D).toReal := rfl
    _ ≤ (μΩ Gᶜ + ENNReal.ofReal ρ₀).toReal := ENNReal.toReal_mono htop hprod_le
    _ = μΩ.real Gᶜ + ρ₀ := by
        rw [ENNReal.toReal_add (measure_ne_top μΩ Gᶜ) ENNReal.ofReal_ne_top, measureReal_def,
          ENNReal.toReal_ofReal hρ₀]

/-- Active nontrivial evaluation witness: on any finite nontrivial measurable space $Y$ with
measurable singletons and distinct $y_0 \ne y_1$, the $1$-step correlated rejection sampler for the
point mass $\mathbf{1}_{\{y_1\}}$ with fallback $y_0$ outputs $y_1$ with real probability
$|Y|^{-1} \in (0, 1)$. -/
lemma correlatedSeedMeasure_real_eq_card_inv_of_ne [Nontrivial Y] {y₀ y₁ : Y} (hne : y₀ ≠ y₁) :
    (correlatedSeedMeasure Y 1).real
        {r | correlatedSampler (({y₁} : Set Y).indicator (1 : Y → ℝ)) y₀ r = y₁} =
      (Fintype.card Y : ℝ)⁻¹ ∧
      0 < (Fintype.card Y : ℝ)⁻¹ ∧ (Fintype.card Y : ℝ)⁻¹ < 1 := by
  classical
  let P₁ : Y → ℝ := ({y₁} : Set Y).indicator (1 : Y → ℝ)
  have hPeq : P₁ = Pi.single y₁ 1 := by ext y; by_cases hy : y = y₁ <;> simp [P₁, hy]
  have hP : IsProbDist P₁ := hPeq ▸ isProbDist_pi_single y₁
  have hset :
      {r : Fin 1 → Y × ℝ | correlatedSampler P₁ y₀ r = y₁} =
        {r : Fin 1 → Y × ℝ | correlatedSampler P₁ y₀ r ∈ ({y₁} : Set Y)} := rfl
  have h0 :
      (correlatedSeedMeasure Y 0).real {r | correlatedSampler P₁ y₀ r ∈ ({y₁} : Set Y)} = 0 := by
    simp [hne]
  have hsum : ∑ y : Y, ({y₁} : Set Y).indicator P₁ y = 1 := by
    have hterm (y : Y) : ({y₁} : Set Y).indicator P₁ y = if y = y₁ then 1 else 0 := by
      by_cases hy : y = y₁ <;> simp [P₁, hy]
    simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ y₁]; simp
  have hcard : (1 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.one_lt_card
  refine ⟨?_, inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hcard⟩
  rw [hset, correlatedSeedMeasure_real_mem_succ hP y₀ 0 {y₁}, h0, hsum, mul_one, mul_zero,
    add_zero]

end MarginalAndCouplingBounds

end InformationTheory
