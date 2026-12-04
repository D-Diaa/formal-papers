/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import PaperLib.MeasureTheory.Geometric.PointwiseDimension

import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Quantitative Metric Recurrence: Poincaré, Boshernitzan, and Barreira–Saussol Theorems

This module develops quantitative metric recurrence theory for conservative and
finite-measure-preserving dynamical systems on separable pseudometric and metric Borel spaces,
covering:

1. **Quantitative Metric Recurrence Set (`Dynamics.metricRecurrenceSet`)**: the set
   $R_T(\psi) = \{x \in X : d(T^n x, x) \le \psi(n) \text{ infinitely often in } \mathbb{N}\}$,
   its positive-time infinite-set characterization, monotonicity, and Borel measurability.
2. **Poincaré Metric Recurrence**: almost-everywhere recurrence $\forall r > 0,\; \exists^\infty n,
   \; d(T^n x, x) < r$ and vanishing of `ℝ≥0∞` and `ℝ` lower limits $\liminf_{n \to \infty}
   d(T^n x, x) = 0$ for conservative and finite-measure-preserving maps.
3. **Boshernitzan's Quantitative Recurrence Theorem**: quantitative Hausdorff tail bounds
   $\mu(A \cap \{x : \forall n \ge N,\; n^{1/\alpha} d(T^n x, x) > M\}) \le
   \mu(X) M^{-\alpha} \mathcal{H}^\alpha(A)$ and asymptotic `liminf` tail bounds, implying
   $\liminf_{n \to \infty} n^{1/\alpha} d(T^n x, x) = 0$ on $\mathcal{H}^\alpha$-null sets and
   $< \infty$ whenever $\mathcal{H}^\alpha|_A$ is $\sigma$-finite.
4. **Pointwise-Dimension Thresholds and Barreira–Saussol's Theorem**: power-law and logarithmic
   characterizations of `MeasureTheory.lowerPointwiseDim`, bridge to real `Filter.liminf`, and
   Barreira–Saussol's theorem $\underline{d}_\mu(x) < \alpha \implies
   \liminf_{n \to \infty} n^{1/\alpha} d(T^n x, x) = 0$ on separable metric Borel spaces and
   subsets of `EuclideanSpace ℝ (Fin d)`.
5. **Examples and Counterexamples**: concrete recurrence examples on $\mathbb{R}$, together with
   the unit shift on $(\mathbb{Z}, \mu_{\mathrm{cnt}})$ showing that `[IsFiniteMeasure μ]` cannot
   be omitted.

## Main definitions

* `Dynamics.metricRecurrenceSet`: quantitative metric recurrence set $R_T(\psi)$.

## Main results

* `Dynamics.metricRecurrenceSet_def`, `Dynamics.mem_metricRecurrenceSet_iff`,
  `Dynamics.mem_metricRecurrenceSet_iff_infinite`, `Dynamics.metricRecurrenceSet_eq_setOf_infinite`,
  `Dynamics.metricRecurrenceSet_subset_of_eventually_le`, `Dynamics.metricRecurrenceSet_mono`,
  `Dynamics.metricRecurrenceSet_congr`, `Dynamics.measurableSet_metricRecurrenceSet`: basic
  characterizations, monotonicity, congruence, and Borel measurability of $R_T(\psi)$.
* `MeasureTheory.Conservative.ae_frequently_dist_lt`,
  `MeasureTheory.Conservative.ae_liminf_ofReal_dist_eq_zero`,
  `MeasureTheory.Conservative.ae_liminf_dist_eq_zero`,
  `MeasureTheory.MeasurePreserving.ae_frequently_dist_lt`,
  `MeasureTheory.MeasurePreserving.ae_liminf_ofReal_dist_eq_zero`,
  `MeasureTheory.MeasurePreserving.ae_liminf_dist_eq_zero`: Poincaré metric recurrence for
  conservative and finite-measure-preserving maps.
* `MeasureTheory.MeasurePreserving.measure_inter_forall_rpow_mul_dist_gt_le`,
  `MeasureTheory.MeasurePreserving.measure_inter_liminf_rpow_mul_dist_gt_le`,
  `MeasureTheory.MeasurePreserving.ae_liminf_ofReal_eq_zero_of_hausdorffMeasure_eq_zero`,
  `MeasureTheory.MeasurePreserving.ae_liminf_eq_zero_of_hausdorffMeasure_eq_zero`,
  `MeasureTheory.MeasurePreserving.ae_liminf_ofReal_lt_top_of_hausdorffMeasure_lt_top`,
  `MeasureTheory.MeasurePreserving.ae_liminf_ofReal_lt_top_of_sigmaFinite_restrict`,
  `MeasureTheory.MeasurePreserving.ae_liminf_ofReal_rpow_mul_dist_lt_top`,
  `MeasureTheory.MeasurePreserving.ae_liminf_ofReal_rpow_mul_dist_eq_zero`,
  `MeasureTheory.MeasurePreserving.ae_liminf_rpow_mul_dist_eq_zero`: Boshernitzan's quantitative
  Hausdorff tail bounds and almost-everywhere recurrence estimates.
* `MeasureTheory.lowerPointwiseDim_eq_of_isFiniteMeasure`,
  `MeasureTheory.lowerPointwiseDim_lt_ofReal_iff`, `MeasureTheory.lowerPointwiseDim_lt_iff`,
  `MeasureTheory.lowerPointwiseDim_eq_ofReal_liminf`,
  `MeasureTheory.MeasurePreserving.ae_forall_lowerPointwiseDim_lt_imp_liminf_ofReal_eq_zero`,
  `MeasureTheory.MeasurePreserving.ae_forall_lowerPointwiseDim_lt_imp_liminf_eq_zero`,
  `MeasureTheory.MeasurePreserving.ae_euclideanSubtype_liminf_rpow_mul_dist_eq_zero`,
  `MeasureTheory.MeasurePreserving.ae_euclidean_mem_and_liminf_rpow_mul_dist_eq_zero`:
  pointwise-dimension threshold characterizations and Barreira–Saussol's theorem.
* `Dynamics.exists_mem_and_notMem_metricRecurrenceSet`,
  `MeasureTheory.exists_nontrivial_measurePreserving_liminf_rpow_mul_dist_eq_zero`,
  `MeasureTheory.not_ae_liminf_dist_lt_top_add_one_count`,
  `MeasureTheory.liminf_ofReal_rpow_mul_dist_add_one_eq_top`: concrete recurrence examples and an
  infinite-measure counterexample.

## References

* M. D. Boshernitzan, *Quantitative recurrence results*, Invent. Math. **113** (1993), 617–631,
  `doi:10.1007/bf01244320`.
* L. Barreira and B. Saussol, *Hausdorff dimension of measures via Poincaré recurrence*, Comm.
  Math. Phys. **219** (2001), 443–463, `doi:10.1007/s002200100427`.
* L. Barreira and Y. Pesin, *Nonuniform Hyperbolicity: Dynamics of Systems with Nonzero Lyapunov
  Exponents*, Encyclopedia of Mathematics and Its Applications **115**, Cambridge University Press,
  Cambridge, 2007, `doi:10.1017/cbo9781107326026`.
* M. Einsiedler and T. Ward, *Ergodic Theory*, Graduate Texts in Mathematics **259**, Springer,
  London, 2011, `doi:10.1007/978-0-85729-021-2`.

## Tags

ergodic theory, quantitative recurrence, Poincaré recurrence, Boshernitzan, Barreira-Saussol,
Hausdorff measure, pointwise dimension
-/

public section

open Filter Function Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

section PrivateLimHelpers

private lemma ennreal_liminf_eq_zero_of_frequently_le {u : ℕ → ℝ}
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, u n ≤ ε) :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  exact Filter.liminf_le_of_frequently_le <|
    (hfreq ε (NNReal.coe_pos.mpr hε)).mono fun _ hn ↦
      (ENNReal.ofReal_le_ofReal hn).trans_eq ENNReal.ofReal_coe_nnreal

private lemma frequently_le_of_ennreal_liminf_eq_zero {u : ℕ → ℝ}
    (hlim : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n : ℕ in atTop, u n ≤ ε := by
  have hlt : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop < ENNReal.ofReal ε :=
    hlim ▸ ENNReal.ofReal_pos.mpr hε
  refine (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).mono fun n hn ↦ ?_
  by_cases hu : 0 < u n
  · exact ((ENNReal.ofReal_lt_ofReal_iff hε).mp hn).le
  · linarith

private lemma real_liminf_eq_zero_of_nonneg_of_frequently_le {u : ℕ → ℝ}
    (h0 : ∀ n : ℕ, 0 ≤ u n) (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, u n ≤ ε) :
    Filter.liminf u atTop = 0 := by
  have hev0 : ∀ᶠ n : ℕ in atTop, u n ≥ 0 := Eventually.of_forall fun n ↦ h0 n
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, Filter.eventually_map.mpr hev0⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop u :=
    IsCoboundedUnder.of_frequently_le (a := 1) (hfreq 1 one_pos)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (Filter.le_liminf_of_le hcobdd hev0)
  rw [zero_add]
  exact Filter.liminf_le_of_frequently_le (hfreq ε hε) hbdd

private lemma real_liminf_eq_zero_of_ennreal_liminf_eq_zero {u : ℕ → ℝ} (h0 : ∀ n : ℕ, 0 ≤ u n)
    (hlim : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop = 0) :
    Filter.liminf u atTop = 0 :=
  real_liminf_eq_zero_of_nonneg_of_frequently_le h0 fun _ hε ↦
    frequently_le_of_ennreal_liminf_eq_zero hlim hε

private lemma measurable_dist_iterate {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {T : X → X} (hT : Measurable T) (n : ℕ) : Measurable (fun x : X ↦ dist (T^[n] x) x) :=
  continuous_dist.measurable.comp ((hT.iterate n).prodMk measurable_id)

end PrivateLimHelpers

/-! ### 1. Quantitative Metric Recurrence Set -/

namespace Dynamics

section MetricRecurrenceSet

variable {X : Type*} [PseudoMetricSpace X]

/-- Quantitative metric recurrence set $R_T(\psi) = \{x \in X : d(T^n x, x) \le \psi(n)
\text{ for infinitely many } n \in \mathbb{N}\}$ of $T : X \to X$ with rate $\psi : \mathbb{N} \to
\mathbb{R}$. -/
@[expose]
def metricRecurrenceSet (T : X → X) (ψ : ℕ → ℝ) : Set X :=
  {x | ∃ᶠ n : ℕ in Filter.atTop, dist (T^[n] x) x ≤ ψ n}

/-- Definitional unfolding of `Dynamics.metricRecurrenceSet`. -/
theorem metricRecurrenceSet_def (T : X → X) (ψ : ℕ → ℝ) :
    metricRecurrenceSet T ψ = {x | ∃ᶠ n : ℕ in Filter.atTop, dist (T^[n] x) x ≤ ψ n} := rfl

/-- Membership characterization for `Dynamics.metricRecurrenceSet`. -/
@[simp, grind =]
theorem mem_metricRecurrenceSet_iff {T : X → X} {ψ : ℕ → ℝ} {x : X} :
    x ∈ metricRecurrenceSet T ψ ↔ ∃ᶠ n : ℕ in Filter.atTop, dist (T^[n] x) x ≤ ψ n := Iff.rfl

/-- Characterization of `Dynamics.metricRecurrenceSet` via infinitude of positive return times
$n \ge 1$ satisfying $d(T^n x, x) \le \psi(n)$. -/
theorem mem_metricRecurrenceSet_iff_infinite {T : X → X} {ψ : ℕ → ℝ} {x : X} :
    x ∈ metricRecurrenceSet T ψ ↔ {n : ℕ | 1 ≤ n ∧ dist (T^[n] x) x ≤ ψ n}.Infinite := by
  rw [mem_metricRecurrenceSet_iff, ← Nat.frequently_atTop_iff_infinite]
  exact ⟨fun h ↦ (h.and_eventually (eventually_ge_atTop 1)).mono fun _ hn ↦ ⟨hn.2, hn.1⟩,
    fun h ↦ h.mono fun _ hn ↦ hn.2⟩

/-- Equality between `Dynamics.metricRecurrenceSet` and the locus of points with infinitely many
positive return times $n \ge 1$ satisfying $d(T^n x, x) \le \psi(n)$. -/
theorem metricRecurrenceSet_eq_setOf_infinite (T : X → X) (ψ : ℕ → ℝ) :
    metricRecurrenceSet T ψ = {x | {n : ℕ | 1 ≤ n ∧ dist (T^[n] x) x ≤ ψ n}.Infinite} := by
  ext x; exact mem_metricRecurrenceSet_iff_infinite

/-- Eventual-inequality monotonicity of `Dynamics.metricRecurrenceSet`. -/
theorem metricRecurrenceSet_subset_of_eventually_le {T : X → X} {ψ₁ ψ₂ : ℕ → ℝ}
    (h : ψ₁ ≤ᶠ[Filter.atTop] ψ₂) : metricRecurrenceSet T ψ₁ ⊆ metricRecurrenceSet T ψ₂ :=
  fun _ hx ↦ (hx.and_eventually h).mono fun _ hn ↦ hn.1.trans hn.2

/-- Pointwise monotonicity of `Dynamics.metricRecurrenceSet` in the target rate $\psi$. -/
@[gcongr, mono]
theorem metricRecurrenceSet_mono {T : X → X} {ψ₁ ψ₂ : ℕ → ℝ} (h : ψ₁ ≤ ψ₂) :
    metricRecurrenceSet T ψ₁ ⊆ metricRecurrenceSet T ψ₂ :=
  metricRecurrenceSet_subset_of_eventually_le (Eventually.of_forall h)

/-- Eventual congruence invariance of `Dynamics.metricRecurrenceSet`. -/
theorem metricRecurrenceSet_congr {T : X → X} {ψ₁ ψ₂ : ℕ → ℝ} (h : ψ₁ =ᶠ[Filter.atTop] ψ₂) :
    metricRecurrenceSet T ψ₁ = metricRecurrenceSet T ψ₂ :=
  Subset.antisymm (metricRecurrenceSet_subset_of_eventually_le h.le)
    (metricRecurrenceSet_subset_of_eventually_le h.symm.le)

/-- Borel measurability of `Dynamics.metricRecurrenceSet T ψ` on any second-countable pseudometric
space with measurable open sets whenever $T$ is measurable. -/
theorem measurableSet_metricRecurrenceSet [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} (hT : Measurable T) (ψ : ℕ → ℝ) :
    MeasurableSet (metricRecurrenceSet T ψ) := by
  have heq : metricRecurrenceSet T ψ =
      ⋂ N : ℕ, ⋃ n : {n : ℕ // N ≤ n}, {x : X | dist (T^[n.1] x) x ≤ ψ n.1} := by
    ext x; simp only [mem_metricRecurrenceSet_iff, Filter.frequently_atTop, mem_iInter, mem_iUnion,
      Subtype.exists, exists_prop, mem_ofPred_eq]
  rw [heq]
  exact .iInter fun _ ↦ .iUnion fun n ↦ (measurable_dist_iterate hT n.1) measurableSet_Iic

end MetricRecurrenceSet

end Dynamics

/-! ### 2. Poincaré Metric Recurrence -/

namespace MeasureTheory

section PoincareMetricRecurrence

variable {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {T : X → X}

/-- **Poincaré metric recurrence (conservative form)**: on a separable pseudometric space with
measurable open sets, almost every point under a conservative map returns within every radius
$r > 0$ infinitely often. -/
theorem Conservative.ae_frequently_dist_lt (hT : Conservative T μ) :
    ∀ᵐ x ∂μ, ∀ r > 0, ∃ᶠ n : ℕ in Filter.atTop, dist (T^[n] x) x < r := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  filter_upwards [hT.ae_frequently_mem_of_mem_nhds] with x hx r hr
  exact hx (Metric.ball x r) (Metric.ball_mem_nhds x hr)

/-- **Poincaré metric recurrence (`ℝ≥0∞` lower limit, conservative form)**:
$\liminf_{n \to \infty} \mathrm{ofReal}(d(T^n x, x)) = 0$ almost everywhere. -/
theorem Conservative.ae_liminf_ofReal_dist_eq_zero (hT : Conservative T μ) :
    ∀ᵐ x ∂μ, Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (dist (T^[n] x) x)) Filter.atTop = 0 := by
  filter_upwards [hT.ae_frequently_dist_lt] with x hx
  exact ennreal_liminf_eq_zero_of_frequently_le fun ε hε ↦ (hx ε hε).mono fun _ hn ↦ hn.le

/-- **Poincaré metric recurrence (`ℝ` lower limit, conservative form)**:
$\liminf_{n \to \infty} d(T^n x, x) = 0$ almost everywhere. -/
theorem Conservative.ae_liminf_dist_eq_zero (hT : Conservative T μ) :
    ∀ᵐ x ∂μ, Filter.liminf (fun n : ℕ ↦ dist (T^[n] x) x) Filter.atTop = 0 := by
  filter_upwards [hT.ae_frequently_dist_lt] with x hx
  exact real_liminf_eq_zero_of_nonneg_of_frequently_le (fun _ ↦ dist_nonneg)
    fun ε hε ↦ (hx ε hε).mono fun _ hn ↦ hn.le

/-- **Poincaré metric recurrence**: for a finite-measure-preserving map $T$ on a separable
pseudometric space with measurable open sets, $\mu$-almost every $x$ satisfies
$d(T^n x, x) < r$ infinitely often simultaneously for all $r > 0$. -/
theorem MeasurePreserving.ae_frequently_dist_lt [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, ∀ r > 0, ∃ᶠ n : ℕ in Filter.atTop, dist (T^[n] x) x < r :=
  hT.conservative.ae_frequently_dist_lt

/-- **Poincaré metric recurrence (`ℝ≥0∞` lower limit)**: for a finite-measure-preserving map $T$ on
a separable pseudometric space with measurable open sets,
$\liminf_{n \to \infty} \mathrm{ofReal}(d(T^n x, x)) = 0$ almost everywhere. -/
theorem MeasurePreserving.ae_liminf_ofReal_dist_eq_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (dist (T^[n] x) x)) Filter.atTop = 0 :=
  hT.conservative.ae_liminf_ofReal_dist_eq_zero

/-- **Poincaré metric recurrence (`ℝ` lower limit)**: for a finite-measure-preserving map $T$ on a
separable pseudometric space with measurable open sets,
$\liminf_{n \to \infty} d(T^n x, x) = 0$ almost everywhere. -/
theorem MeasurePreserving.ae_liminf_dist_eq_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, Filter.liminf (fun n : ℕ ↦ dist (T^[n] x) x) Filter.atTop = 0 :=
  hT.conservative.ae_liminf_dist_eq_zero

end PoincareMetricRecurrence

/-! ### 3. Boshernitzan's Quantitative Recurrence Theorem -/

section Boshernitzan

private def boshernitzanTailSet {X : Type*} [MetricSpace X] (T : X → X)
    (α M : ℝ) (N : ℕ) : Set X :=
  {x : X | ∀ n : ℕ, N ≤ n → M < (n : ℝ) ^ (1 / α) * dist (T^[n] x) x}

private def boshernitzanSepSet {X : Type*} [MetricSpace X] (T : X → X)
    (α M r : ℝ) (N : ℕ) : Set X :=
  {x ∈ boshernitzanTailSet T α M N | ∀ p : ℕ, 1 ≤ p → p < N → r < dist (T^[p] x) x}

private lemma measurableSet_boshernitzanSepSet {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {T : X → X} (hT : Measurable T) (α M r : ℝ) (N : ℕ) :
    MeasurableSet (boshernitzanSepSet T α M r N) := by
  have heq : boshernitzanSepSet T α M r N =
      (⋂ n : {n : ℕ // N ≤ n}, {x : X | M < (n.1 : ℝ) ^ (1 / α) * dist (T^[n.1] x) x}) ∩
      ⋂ p : {p : ℕ // 1 ≤ p ∧ p < N}, {x : X | r < dist (T^[p.1] x) x} := by
    ext x; simp only [boshernitzanSepSet, boshernitzanTailSet, mem_ofPred_eq, mem_inter_iff,
      mem_iInter, Subtype.forall, and_imp]
  rw [heq]
  refine MeasurableSet.inter
    (.iInter fun n : {n : ℕ // N ≤ n} ↦
      ((measurable_dist_iterate hT n.1).const_mul _) measurableSet_Ioi)
    (.iInter fun p : {p : ℕ // 1 ≤ p ∧ p < N} ↦
      (measurable_dist_iterate hT p.1) measurableSet_Ioi)

private lemma measure_boshernitzanSep_piece_le {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {α M r : ℝ} (hα : 0 < α) (hM : 0 < M)
    (hr : 0 < r) (N : ℕ) {U : Set X} (hU_diam : ediam U ≤ ENNReal.ofReal r) :
    μ (closure U ∩ boshernitzanSepSet T α M r N) ≤
      (μ Set.univ * (ENNReal.ofReal M) ^ (-α)) * ⨆ _ : U.Nonempty, ediam U ^ α := by
  rcases U.eq_empty_or_nonempty with rfl | hUne; · simp
  simp only [hUne, iSup_pos]
  -- Step 1: Set `F = closure U` and `E = F ∩ boshernitzanSepSet`, and prove the return-gap bound.
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  set F : Set X := closure U
  set E : Set X := F ∩ boshernitzanSepSet T α M r N
  have hE_meas : MeasurableSet E :=
    isClosed_closure.measurableSet.inter (measurableSet_boshernitzanSepSet hT.measurable α M r N)
  have hdiam_eq : ediam F = ediam U := ediam_closure U
  have hdiam_le : ediam F ≤ ENNReal.ofReal r := hdiam_eq.trans_le hU_diam
  have hdiam_top : ediam F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiam_le
  have hgap : ∀ {j k : ℕ} {z : X}, j < k → z ∈ T^[j] ⁻¹' E → z ∈ T^[k] ⁻¹' E →
      N ≤ k - j ∧ dist (T^[k - j] (T^[j] z)) (T^[j] z) ≤ (ediam F).toReal := by
    intro j k z hjk hzj hzk
    have hstep : T^[k - j] (T^[j] z) = T^[k] z := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjk.le]
    have hdist_le : dist (T^[k - j] (T^[j] z)) (T^[j] z) ≤ (ediam F).toReal := by
      rw [hstep, dist_edist]
      exact ENNReal.toReal_mono hdiam_top (edist_le_ediam_of_mem hzk.1 hzj.1)
    refine ⟨?_, hdist_le⟩
    by_contra hlt; push Not at hlt
    have hr_lt := hzj.2.2 (k - j) (Nat.sub_pos_of_lt hjk) hlt
    have hdr_le : (ediam F).toReal ≤ r := by
      simpa [ENNReal.toReal_ofReal hr.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiam_le
    linarith
  -- Step 2: Handle the degenerate case `ediam F = 0` via infinite pairwise-disjoint preimages.
  rcases eq_or_lt_of_le (zero_le : 0 ≤ ediam F) with hd0 | hd_pos
  · have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ T^[j] ⁻¹' E) := by
      intro j k hjk
      wlog hlt : j < k generalizing j k
      · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
      refine Set.disjoint_left.mpr fun z hzj hzk ↦ ?_
      obtain ⟨hgeN, hdist_le⟩ := hgap hlt hzj hzk
      rw [hd0.symm, ENNReal.toReal_zero] at hdist_le
      have hM_lt := hzj.2.1 _ hgeN
      rw [le_antisymm hdist_le dist_nonneg, mul_zero] at hM_lt; linarith
    have hμ0 : μ E = 0 := by
      by_contra hne0
      have htop : (∑' j : ℕ, μ (T^[j] ⁻¹' E)) = ⊤ := by
        simp_rw [(hT.iterate _).measure_preimage hE_meas.nullMeasurableSet]
        exact ENNReal.tsum_const_eq_top_of_ne_zero hne0
      have hle_univ : (∑' j : ℕ, μ (T^[j] ⁻¹' E)) ≤ μ Set.univ := by
        rw [← measure_iUnion hdisj fun _ ↦ (hT.measurable.iterate _) hE_meas]
        exact measure_mono (subset_univ _)
      exact (measure_lt_top μ Set.univ).ne (top_unique (htop ▸ hle_univ))
    rw [hμ0]; exact zero_le
  -- Step 3: For `δ = (ediam F).toReal > 0`, show `T^[j] ⁻¹' E` are disjoint for `j ≤ ⌊(M / δ)^α⌋`.
  · set δ : ℝ := (ediam F).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hd_pos.ne' hdiam_top
    have hδ_ofReal : ENNReal.ofReal δ = ediam U := by
      rw [← hdiam_eq, ENNReal.ofReal_toReal hdiam_top]
    set K : ℕ := Nat.floor ((M / δ) ^ α)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) (fun j ↦ T^[j] ⁻¹' E) := by
      intro j hj k hk hjk
      wlog hlt : j < k generalizing j k
      · exact (this hk hj hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
      refine Set.disjoint_left.mpr fun z hzj hzk ↦ ?_
      obtain ⟨hgeN, hdist_le⟩ := hgap hlt hzj hzk
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hk))
      have hnK : ((k - j : ℕ) : ℝ) ≤ (M / δ) ^ α :=
        (Nat.cast_le.mpr ((Nat.sub_le k j).trans hkK)).trans (Nat.floor_le (by positivity))
      have hrpow : ((k - j : ℕ) : ℝ) ^ (1 / α) ≤ M / δ := by
        calc ((k - j : ℕ) : ℝ) ^ (1 / α) ≤ ((M / δ) ^ α) ^ (1 / α) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hnK (by positivity)
          _ = M / δ := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one]
      have hprod : ((k - j : ℕ) : ℝ) ^ (1 / α) * dist (T^[k - j] (T^[j] z)) (T^[j] z) ≤ M :=
        (mul_le_mul hrpow hdist_le dist_nonneg (by positivity)).trans_eq
          (div_mul_cancel₀ M hδ_pos.ne')
      exact (hzj.2.1 (k - j) hgeN).not_ge hprod
    -- Step 4: Bound `(K + 1) * μ E ≤ μ Set.univ` and rearrange to `(μ Set.univ * M^(-α)) * δ^α`.
    have hsum_le : ((K : ℝ≥0∞) + 1) * μ E ≤ μ Set.univ := by
      have hcard : ((Finset.range (K + 1)).card : ℝ≥0∞) = (K : ℝ≥0∞) + 1 := by simp
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl fun j _ ↦
        ((hT.iterate j).measure_preimage hE_meas.nullMeasurableSet).symm,
        ← measure_biUnion_finset hdisj fun j _ ↦ (hT.measurable.iterate j) hE_meas]
      exact measure_mono (subset_univ _)
    have hratio_lt : ENNReal.ofReal ((M / δ) ^ α) ≤ (K : ℝ≥0∞) + 1 := by
      calc ENNReal.ofReal ((M / δ) ^ α) ≤ ENNReal.ofReal ((K : ℝ) + 1) :=
            ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one _).le
        _ = (K : ℝ≥0∞) + 1 := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg K) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]
    have hM0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
    have hMtop : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdU0 : ediam U ≠ 0 := hdiam_eq ▸ hd_pos.ne'
    have hdUtop : ediam U ≠ ⊤ := hdiam_eq ▸ hdiam_top
    have hratio_eq : ENNReal.ofReal ((M / δ) ^ α) = (ENNReal.ofReal M) ^ α * (ediam U) ^ (-α) := by
      rw [div_eq_mul_inv, Real.mul_rpow hM.le (inv_nonneg.mpr hδ_pos.le), Real.inv_rpow hδ_pos.le,
        ← Real.rpow_neg hδ_pos.le, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_pos hM, ← ENNReal.ofReal_rpow_of_pos hδ_pos, hδ_ofReal]
    have hmul_le : ((ENNReal.ofReal M) ^ α * (ediam U) ^ (-α)) * μ E ≤ μ Set.univ :=
      hratio_eq ▸ (mul_le_mul_of_nonneg_right hratio_lt zero_le).trans hsum_le
    have hinv : ((ENNReal.ofReal M) ^ (-α) * (ediam U) ^ α) *
        ((ENNReal.ofReal M) ^ α * (ediam U) ^ (-α)) = 1 := by
      calc ((ENNReal.ofReal M) ^ (-α) * (ediam U) ^ α) *
            ((ENNReal.ofReal M) ^ α * (ediam U) ^ (-α))
          = ((ENNReal.ofReal M) ^ (-α) * (ENNReal.ofReal M) ^ α) *
            ((ediam U) ^ α * (ediam U) ^ (-α)) := by ring
        _ = 1 := by
            rw [← ENNReal.rpow_add (-α) α hM0 hMtop, neg_add_cancel, ENNReal.rpow_zero,
              ← ENNReal.rpow_add α (-α) hdU0 hdUtop, add_neg_cancel, ENNReal.rpow_zero, one_mul]
    calc μ E = ((ENNReal.ofReal M) ^ (-α) * (ediam U) ^ α) *
            (((ENNReal.ofReal M) ^ α * (ediam U) ^ (-α)) * μ E) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ ((ENNReal.ofReal M) ^ (-α) * (ediam U) ^ α) * μ Set.univ :=
          mul_le_mul_of_nonneg_left hmul_le zero_le
      _ = (μ Set.univ * (ENNReal.ofReal M) ^ (-α)) * (ediam U) ^ α := by ring

private lemma measure_inter_boshernitzanSepSet_le {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {α M r : ℝ} (hα : 0 < α) (hM : 0 < M)
    (hr : 0 < r) (N : ℕ) (A : Set X) :
    μ (A ∩ boshernitzanSepSet T α M r N) ≤
      μ Set.univ * (ENNReal.ofReal M) ^ (-α) * μH[α] A := by
  set c : ℝ≥0∞ := μ Set.univ * (ENNReal.ofReal M) ^ (-α)
  have hcover : ∀ (U : ℕ → Set X), A ⊆ ⋃ i, U i → (∀ i, ediam (U i) ≤ ENNReal.ofReal r) →
      μ (A ∩ boshernitzanSepSet T α M r N) ≤
        c * ∑' i, ⨆ _ : (U i).Nonempty, ediam (U i) ^ α := fun U hAU hdiam ↦ by
    have hsub : A ∩ boshernitzanSepSet T α M r N ⊆
        ⋃ i, closure (U i) ∩ boshernitzanSepSet T α M r N := fun x ⟨hxA, hxB⟩ ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hAU hxA)
      exact mem_iUnion.mpr ⟨i, subset_closure hxi, hxB⟩
    calc μ (A ∩ boshernitzanSepSet T α M r N)
        ≤ ∑' i, μ (closure (U i) ∩ boshernitzanSepSet T α M r N) :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' i, c * ⨆ _ : (U i).Nonempty, ediam (U i) ^ α :=
          tsum_le_tsum fun i ↦ measure_boshernitzanSep_piece_le hT hα hM hr N (hdiam i)
      _ = c * ∑' i, ⨆ _ : (U i).Nonempty, ediam (U i) ^ α := ENNReal.tsum_mul_left
  rcases eq_or_ne c 0 with hc0 | hc0
  · have hMp : 0 < (ENNReal.ofReal M) ^ (-α) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hM) ENNReal.ofReal_ne_top
    have hμ0 : μ Set.univ = 0 := (mul_eq_zero.mp hc0).resolve_right hMp.ne'
    exact (measure_mono (subset_univ _)).trans_eq (by rw [hμ0, hc0, zero_mul])
  · have hctop : c ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top μ Set.univ) <|
      ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top
    rw [mul_comm c, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop),
      Measure.hausdorffMeasure_apply]
    refine le_trans ?_ (le_iSup₂ (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr))
    refine le_iInf₂ fun U hAU ↦ le_iInf fun hdiam ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm _ c]
    exact hcover U hAU hdiam

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}

/-- **Boshernitzan's quantitative tail estimate**: for any finite-measure-preserving map $T$ on a
separable metric Borel space, subset $A \subseteq X$, $\alpha > 0$, $M > 0$, and $N \in \mathbb{N}$,
$\mu(A \cap \{x : \forall n \ge N,\; M < n^{1/\alpha} d(T^n x, x)\}) \le
\mu(X) M^{-\alpha} \mathcal{H}^\alpha(A)$. -/
theorem MeasurePreserving.measure_inter_forall_rpow_mul_dist_gt_le
    (hT : MeasurePreserving T μ μ) {α M : ℝ} (hα : 0 < α) (hM : 0 < M) (N : ℕ) (A : Set X) :
    μ (A ∩ {x : X | ∀ n : ℕ, N ≤ n → M < (n : ℝ) ^ (1 / α) * dist (T^[n] x) x}) ≤
      μ Set.univ * (ENNReal.ofReal M) ^ (-α) * μH[α] A := by
  let S : ℕ → Set X := fun m ↦ A ∩ boshernitzanSepSet T α M (1 / ((m : ℝ) + 1)) N
  have hmono : Monotone S := fun i j hij x ⟨hxA, hxT, hsep⟩ ↦
    ⟨hxA, hxT, fun p hp1 hpN ↦ lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
      (hsep p hp1 hpN)⟩
  have hunion : ⋃ m : ℕ, S m = A ∩ boshernitzanTailSet T α M N := by
    ext x; simp only [S, mem_iUnion, mem_inter_iff, boshernitzanSepSet, mem_ofPred_eq]
    refine ⟨fun ⟨_, hxA, hxT, _⟩ ↦ ⟨hxA, hxT⟩, fun ⟨hxA, hxT⟩ ↦ ?_⟩
    have hpos_all : ∀ p ∈ Finset.Ico 1 N, 0 < dist (T^[p] x) x := fun p hp ↦ by
      rcases Finset.mem_Ico.mp hp with ⟨hp1, _⟩
      refine dist_nonneg.lt_of_ne' fun h0 ↦ ?_
      have hfix : Function.IsFixedPt (T^[p]) x := dist_eq_zero.mp h0
      have hfixN : T^[p * N] x = x := by rw [Function.iterate_mul]; exact (hfix.iterate N).eq
      have hM_lt := hxT (p * N) (Nat.le_mul_of_pos_left N hp1)
      rw [hfixN, dist_self, mul_zero] at hM_lt; linarith
    rcases (Finset.Ico 1 N).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, hxA, hxT, fun p hp1 hpN ↦
        (Finset.notMem_empty p (hemp ▸ Finset.mem_Ico.mpr ⟨hp1, hpN⟩)).elim⟩
    · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
        Finset.exists_min_image (Finset.Ico 1 N) (fun p ↦ dist (T^[p] x) x) hne
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hpos_all p₀ hp₀_mem)
      exact ⟨m, hxA, hxT, fun p hp1 hpN ↦
        hm.trans_le (hp₀_min p (Finset.mem_Ico.mpr ⟨hp1, hpN⟩))⟩
  change μ (A ∩ boshernitzanTailSet T α M N) ≤ _
  rw [← hunion, hmono.measure_iUnion]
  exact iSup_le fun m ↦ measure_inter_boshernitzanSepSet_le hT hα hM (by positivity) N A

/-- **Boshernitzan's asymptotic `liminf` tail estimate**: for any finite-measure-preserving map $T$
on a separable metric Borel space, subset $A \subseteq X$, $\alpha > 0$, and $M > 0$,
$\mu(A \cap \{x : \mathrm{ofReal}(M) < \liminf_{n \to \infty}
\mathrm{ofReal}(n^{1/\alpha} d(T^n x, x))\}) \le \mu(X) M^{-\alpha} \mathcal{H}^\alpha(A)$. -/
theorem MeasurePreserving.measure_inter_liminf_rpow_mul_dist_gt_le
    (hT : MeasurePreserving T μ μ) {α M : ℝ} (hα : 0 < α) (hM : 0 < M) (A : Set X) :
    μ (A ∩ {x : X | ENNReal.ofReal M < Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x)) Filter.atTop}) ≤
      μ Set.univ * (ENNReal.ofReal M) ^ (-α) * μH[α] A := by
  let B : ℕ → Set X := fun k ↦ A ∩ boshernitzanTailSet T α M (k + 1)
  have hmono : Monotone B := fun i j hij x ⟨hxA, hx⟩ ↦
    ⟨hxA, fun n hn ↦ hx n ((Nat.add_le_add_right hij 1).trans hn)⟩
  have hsub : A ∩ {x : X | ENNReal.ofReal M < Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x)) Filter.atTop} ⊆
      ⋃ k : ℕ, B k := by
    rintro x ⟨hxA, hlt⟩
    change ENNReal.ofReal M < _ at hlt
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault))
    exact mem_iUnion.mpr ⟨k, hxA, fun n hn ↦
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM.le).mp (hk n (Nat.le_of_succ_le hn))⟩
  exact (measure_mono hsub).trans <|
    (hmono.measure_iUnion).trans_le (iSup_le fun k ↦
      hT.measure_inter_forall_rpow_mul_dist_gt_le hα hM (k + 1) A)

/-- **Boshernitzan's theorem on $\mathcal{H}^\alpha$-null sets (`ℝ≥0∞` form)**: if
$\mathcal{H}^\alpha(A) = 0$ ($\alpha > 0$), then $\liminf_{n \to \infty}
\mathrm{ofReal}(n^{1/\alpha} d(T^n x, x)) = 0$ for $\mu$-almost every $x \in A$. -/
theorem MeasurePreserving.ae_liminf_ofReal_eq_zero_of_hausdorffMeasure_eq_zero
    (hT : MeasurePreserving T μ μ) {α : ℝ} (hα : 0 < α) {A : Set X} (hA : μH[α] A = 0) :
    ∀ᵐ x ∂μ, x ∈ A → Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x)) Filter.atTop = 0 := by
  have hnull : ∀ k : ℕ, μ (A ∩ {x : X | ENNReal.ofReal (1 / ((k : ℝ) + 1)) < Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x)) Filter.atTop}) = 0 :=
    fun k ↦ nonpos_iff_eq_zero.mp <|
      (hT.measure_inter_liminf_rpow_mul_dist_gt_le hα (by positivity) A).trans_eq
        (by rw [hA, mul_zero])
  filter_upwards [ae_all_iff.mpr fun k ↦ measure_eq_zero_iff_ae_notMem.mp (hnull k)] with x hx hxA
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun k ↦
    not_lt.mp fun hlt ↦ hx k ⟨hxA, hlt⟩)) zero_le

/-- **Boshernitzan's theorem on $\mathcal{H}^\alpha$-null sets (`ℝ` form)**: if
$\mathcal{H}^\alpha(A) = 0$ ($\alpha > 0$), then $\liminf_{n \to \infty} n^{1/\alpha} d(T^n x, x)
= 0$ and $\forall \varepsilon > 0,\; \exists^\infty n,\; n^{1/\alpha} d(T^n x, x) \le \varepsilon$
for $\mu$-almost every $x \in A$. -/
theorem MeasurePreserving.ae_liminf_eq_zero_of_hausdorffMeasure_eq_zero
    (hT : MeasurePreserving T μ μ) {α : ℝ} (hα : 0 < α) {A : Set X} (hA : μH[α] A = 0) :
    ∀ᵐ x ∂μ, x ∈ A →
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (1 / α) * dist (T^[n] x) x) Filter.atTop = 0 ∧
        ∀ ε > 0, ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 / α) * dist (T^[n] x) x ≤ ε := by
  filter_upwards [hT.ae_liminf_ofReal_eq_zero_of_hausdorffMeasure_eq_zero hα hA] with x hx hxA
  have h0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (1 / α) * dist (T^[n] x) x := fun _ ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) dist_nonneg
  exact ⟨real_liminf_eq_zero_of_ennreal_liminf_eq_zero h0 (hx hxA),
    fun _ hε ↦ frequently_le_of_ennreal_liminf_eq_zero (hx hxA) hε⟩

/-- **Boshernitzan's theorem on sets of finite $\mathcal{H}^\alpha$-measure**: if
$\mathcal{H}^\alpha(A) < \infty$ ($\alpha > 0$), then for $\mu$-almost every $x \in A$,
$\liminf_{n \to \infty} \mathrm{ofReal}(n^{1/\alpha} d(T^n x, x)) < \infty$ and there exists
$C \ge 0$ with $n^{1/\alpha} d(T^n x, x) \le C$ infinitely often. -/
theorem MeasurePreserving.ae_liminf_ofReal_lt_top_of_hausdorffMeasure_lt_top
    (hT : MeasurePreserving T μ μ) {α : ℝ} (hα : 0 < α) {A : Set X} (hA : μH[α] A < ⊤) :
    ∀ᵐ x ∂μ, x ∈ A →
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x))
        Filter.atTop < ⊤ ∧
      ∃ C ≥ 0, ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 / α) * dist (T^[n] x) x ≤ C := by
  set S : Set X := A ∩ {x : X | Filter.liminf
    (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x)) Filter.atTop = ⊤}
  have hle_k : ∀ k : ℕ, μ S ≤
      (μ Set.univ * μH[α] A) * (ENNReal.ofReal ((k : ℝ) + 1)) ^ (-α) := fun k ↦ by
    have hsub : S ⊆ A ∩ {x : X | ENNReal.ofReal ((k : ℝ) + 1) < Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x)) Filter.atTop} := by
      rintro y ⟨hyA, htop⟩; refine ⟨hyA, ?_⟩
      change ENNReal.ofReal ((k : ℝ) + 1) < _
      rw [show Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] y) y)) Filter.atTop = ⊤
        from htop]
      exact ENNReal.ofReal_lt_top
    exact (measure_mono hsub).trans <|
      (hT.measure_inter_liminf_rpow_mul_dist_gt_le hα (by positivity) A).trans_eq (by ring)
  have htend0 : Tendsto (fun k : ℕ ↦
      (μ Set.univ * μH[α] A) * (ENNReal.ofReal ((k : ℝ) + 1)) ^ (-α)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hof0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1) ^ (-α))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hrpow
    have hof : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal ((k : ℝ) + 1)) ^ (-α)) atTop (𝓝 0) :=
      hof0.congr' <| Eventually.of_forall fun k ↦
        (ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)).symm
    simpa using ENNReal.Tendsto.const_mul hof
      (Or.inr (ENNReal.mul_ne_top (measure_ne_top μ Set.univ) hA.ne))
  have hS0 : μ S = 0 := nonpos_iff_eq_zero.mp (ge_of_tendsto htend0 (Eventually.of_forall hle_k))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS0] with x hx hxA
  have hlt_top : Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x)) Filter.atTop < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hx ⟨hxA, htop⟩
  set L := Filter.liminf
    (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x)) Filter.atTop
  have hL_lt : L < ENNReal.ofReal (L.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hlt_top.ne,
      ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hlt_top.ne one_ne_zero
  exact ⟨hlt_top, L.toReal + 1, by positivity,
    (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hL_lt).mono fun _ hn ↦
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hn).le⟩

/-- **Boshernitzan's theorem under $\sigma$-finiteness on a subset**: if
`μH[α].restrict A` is $\sigma$-finite ($\alpha > 0$), then for $\mu$-almost every $x \in A$,
$\liminf_{n \to \infty} \mathrm{ofReal}(n^{1/\alpha} d(T^n x, x)) < \infty$ and $\exists C \ge 0$
with $n^{1/\alpha} d(T^n x, x) \le C$ infinitely often. -/
theorem MeasurePreserving.ae_liminf_ofReal_lt_top_of_sigmaFinite_restrict
    (hT : MeasurePreserving T μ μ) {α : ℝ} (hα : 0 < α) (A : Set X)
    [SigmaFinite (μH[α].restrict A)] :
    ∀ᵐ x ∂μ, x ∈ A →
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x))
        Filter.atTop < ⊤ ∧
      ∃ C ≥ 0, ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 / α) * dist (T^[n] x) x ≤ C := by
  let ν : Measure X := μH[α].restrict A
  have hfin : ∀ m : ℕ, μH[α] (spanningSets ν m ∩ A) < ⊤ := fun m ↦ by
    rw [← Measure.restrict_apply (measurableSet_spanningSets ν m)]
    exact measure_spanningSets_lt_top ν m
  filter_upwards [ae_all_iff.mpr fun m ↦
    hT.ae_liminf_ofReal_lt_top_of_hausdorffMeasure_lt_top hα (hfin m)] with x hx hxA
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets ν]; exact mem_univ x)
  exact hx m ⟨hxm, hxA⟩

/-- **Boshernitzan's quantitative recurrence theorem (whole-space $\sigma$-finite form)**: when
$\mathcal{H}^\alpha$ ($\alpha > 0$) is $\sigma$-finite on $X$, $\mu$-almost every $x \in X$ has
$\liminf_{n \to \infty} \mathrm{ofReal}(n^{1/\alpha} d(T^n x, x)) < \infty$ and $\exists C \ge 0$
with $n^{1/\alpha} d(T^n x, x) \le C$ infinitely often. -/
theorem MeasurePreserving.ae_liminf_ofReal_rpow_mul_dist_lt_top
    (hT : MeasurePreserving T μ μ) {α : ℝ} (hα : 0 < α) [SigmaFinite (μH[α] : Measure X)] :
    ∀ᵐ x ∂μ,
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x))
        Filter.atTop < ⊤ ∧
      ∃ C ≥ 0, ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 / α) * dist (T^[n] x) x ≤ C := by
  have : SigmaFinite ((μH[α] : Measure X).restrict Set.univ) := by rwa [Measure.restrict_univ]
  filter_upwards [hT.ae_liminf_ofReal_lt_top_of_sigmaFinite_restrict hα Set.univ] with x hx
  exact hx trivial

/-- **Boshernitzan's quantitative recurrence theorem (whole-space null form, `ℝ≥0∞`)**: if
$\mathcal{H}^\alpha(X) = 0$ ($\alpha > 0$), then $\liminf_{n \to \infty}
\mathrm{ofReal}(n^{1/\alpha} d(T^n x, x)) = 0$ almost everywhere. -/
theorem MeasurePreserving.ae_liminf_ofReal_rpow_mul_dist_eq_zero
    (hT : MeasurePreserving T μ μ) {α : ℝ} (hα : 0 < α) (hX : μH[α] (Set.univ : Set X) = 0) :
    ∀ᵐ x ∂μ, Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x)) Filter.atTop = 0 := by
  filter_upwards [hT.ae_liminf_ofReal_eq_zero_of_hausdorffMeasure_eq_zero hα hX] with x hx
  exact hx trivial

/-- **Boshernitzan's quantitative recurrence theorem (whole-space null form, `ℝ`)**: if
$\mathcal{H}^\alpha(X) = 0$ ($\alpha > 0$), then $\liminf_{n \to \infty} n^{1/\alpha} d(T^n x, x)
= 0$ almost everywhere. -/
theorem MeasurePreserving.ae_liminf_rpow_mul_dist_eq_zero
    (hT : MeasurePreserving T μ μ) {α : ℝ} (hα : 0 < α) (hX : μH[α] (Set.univ : Set X) = 0) :
    ∀ᵐ x ∂μ, Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (1 / α) * dist (T^[n] x) x)
      Filter.atTop = 0 := by
  filter_upwards [hT.ae_liminf_eq_zero_of_hausdorffMeasure_eq_zero hα hX] with x hx
  exact (hx trivial).1

end Boshernitzan

/-! ### 4. Lower Pointwise Dimension & Barreira–Saussol's Theorem -/

section PointwiseDimAndBarreiraSaussol

section PointwiseDimCharacterizations

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- For a finite measure $\mu$, `MeasureTheory.lowerPointwiseDim μ x` unfolds without an infinity
branch to the guarded logarithmic lower limit at $r \to 0^+$. -/
theorem lowerPointwiseDim_eq_of_isFiniteMeasure (μ : Measure X) [IsFiniteMeasure μ] (x : X) :
    lowerPointwiseDim μ x =
      Filter.liminf (fun r : ℝ ↦
        if μ (Metric.ball x r) = 0 then ⊤
        else ENNReal.ofReal (Real.log (μ.real (Metric.ball x r)) / Real.log r))
        (𝓝[>] 0) := by
  rw [lowerPointwiseDim_def]; congr 1 with r; rw [pointwiseDimRatio_def]
  split_ifs with _ htop
  · rfl
  · exact absurd htop (measure_ne_top μ (Metric.ball x r))
  · rfl

/-- Power-law strict upper-threshold characterization of `MeasureTheory.lowerPointwiseDim` for any
finite measure $\mu$: $\underline{d}_\mu(x) < \mathrm{ofReal}(\alpha)$ iff $\exists s \in
(0, \alpha)$ with $r^s \le \mu(B(x, r))$ for arbitrarily small $r > 0$. -/
theorem lowerPointwiseDim_lt_ofReal_iff {μ : Measure X} [IsFiniteMeasure μ] {x : X} {α : ℝ} :
    lowerPointwiseDim μ x < ENNReal.ofReal α ↔
      ∃ s : ℝ, 0 < s ∧ s < α ∧ ∃ᶠ r : ℝ in 𝓝[>] 0, r ^ s ≤ μ.real (Metric.ball x r) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨s, hs0, hsα, hfreq⟩ ↦ ?_⟩
  · have hα : 0 < α := by
      by_contra hle; push Not at hle
      exact (not_lt_of_ge zero_le) (ENNReal.ofReal_eq_zero.mpr hle ▸ hlt)
    have htop : lowerPointwiseDim μ x ≠ ⊤ := ne_top_of_lt hlt
    set d : ℝ := (lowerPointwiseDim μ x).toReal
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hdα : d < α := by
      simpa [ENNReal.toReal_ofReal hα.le] using
        (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).mpr hlt
    obtain ⟨s, hds, hsα⟩ := exists_between hdα
    have hle_d : lowerPointwiseDim μ x ≤ ENNReal.ofReal d := by rw [ENNReal.ofReal_toReal htop]
    have hfreq := (lowerPointwiseDim_le_ofReal_iff hd0).mp hle_d s hds
    refine ⟨s, hd0.trans_lt hds, hsα,
      (hfreq.and_eventually (Ioo_mem_nhdsGT one_pos)).mono fun r ⟨hmr, hr⟩ ↦ ?_⟩
    simpa [Measure.real, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr.1 s).le] using
      ENNReal.toReal_mono (measure_ne_top μ _) hmr
  · have hle_s : lowerPointwiseDim μ x ≤ ENNReal.ofReal s := by
      rw [lowerPointwiseDim_le_ofReal_iff hs0.le]; intro t hst
      refine (hfreq.and_eventually (Ioo_mem_nhdsGT one_pos)).mono fun r ⟨hmr, hr⟩ ↦ ?_
      calc ENNReal.ofReal (r ^ t)
          ≤ ENNReal.ofReal (r ^ s) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hst.le)
        _ ≤ ENNReal.ofReal (μ.real (Metric.ball x r)) := ENNReal.ofReal_le_ofReal hmr
        _ = μ (Metric.ball x r) := ENNReal.ofReal_toReal (measure_ne_top μ _)
    exact hle_s.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsα)).mpr hsα)

/-- Logarithmic strict upper-threshold characterization of `MeasureTheory.lowerPointwiseDim` for
any probability measure $\mu$. -/
theorem lowerPointwiseDim_lt_iff {μ : Measure X} [IsProbabilityMeasure μ] {x : X} {α : ℝ} :
    lowerPointwiseDim μ x < ENNReal.ofReal α ↔
      (∀ r > 0, 0 < μ (Metric.ball x r)) ∧
        ∃ β < α, ∃ᶠ r : ℝ in 𝓝[>] 0,
          Real.log (μ.real (Metric.ball x r)) / Real.log r ≤ β := by
  rw [lowerPointwiseDim_lt_ofReal_iff]
  refine ⟨fun ⟨s, _hs0, hsα, hfreq⟩ ↦ ?_, fun ⟨hpos, β, hβα, hfreq⟩ ↦ ?_⟩
  · have hpos : ∀ R > 0, 0 < μ (Metric.ball x R) := fun R hR ↦ by
      obtain ⟨r, hmr, hr⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hR)).exists
      have hm_pos : 0 < μ.real (Metric.ball x r) := (Real.rpow_pos_of_pos hr.1 s).trans_le hmr
      have h0 : μ (Metric.ball x r) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hm_pos
      exact (pos_iff_ne_zero.mpr h0).trans_le (measure_mono (Metric.ball_subset_ball hr.2.le))
    refine ⟨hpos, s, hsα, (hfreq.and_eventually (Ioo_mem_nhdsGT one_pos)).mono fun r ⟨hmr, hr⟩ ↦ ?_⟩
    exact (div_le_iff_of_neg (Real.log_neg hr.1 hr.2)).mpr <|
      (Real.log_rpow hr.1 s).symm.trans_le (Real.log_le_log (Real.rpow_pos_of_pos hr.1 s) hmr)
  · obtain ⟨r₀, hβ₀, hr₀⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT one_pos)).exists
    have hm₀_pos : 0 < μ.real (Metric.ball x r₀) :=
      ENNReal.toReal_pos (hpos r₀ hr₀.1).ne' (measure_ne_top μ _)
    have hm₀_le : μ.real (Metric.ball x r₀) ≤ 1 := by
      simpa [Measure.real] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := Metric.ball x r₀))
    have hβ_nonneg : 0 ≤ β :=
      (div_nonneg_of_nonpos (Real.log_nonpos hm₀_pos.le hm₀_le)
        (Real.log_neg hr₀.1 hr₀.2).le).trans hβ₀
    obtain ⟨s, hβs, hsα⟩ := exists_between hβα
    refine ⟨s, hβ_nonneg.trans_lt hβs, hsα,
      (hfreq.and_eventually (Ioo_mem_nhdsGT one_pos)).mono fun r ⟨hβr, hr⟩ ↦ ?_⟩
    have hm_pos : 0 < μ.real (Metric.ball x r) :=
      ENNReal.toReal_pos (hpos r hr.1).ne' (measure_ne_top μ _)
    have hlog : Real.log (r ^ s) ≤ Real.log (μ.real (Metric.ball x r)) := by
      rw [Real.log_rpow hr.1 s]
      exact (mul_le_mul_of_nonpos_right hβs.le (Real.log_neg hr.1 hr.2).le).trans
        ((div_le_iff_of_neg (Real.log_neg hr.1 hr.2)).mp hβr)
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hr.1 s) hm_pos).mp hlog

/-- Bridge between `MeasureTheory.lowerPointwiseDim` and the real `Filter.liminf` of
$\log \mu(B(x, r)) / \log r$ when positive balls have positive measure and the ratio is frequently
bounded above. -/
theorem lowerPointwiseDim_eq_ofReal_liminf {μ : Measure X} [IsFiniteMeasure μ] {x : X}
    (hpos : ∀ r > 0, 0 < μ (Metric.ball x r))
    (hbdd_up : ∃ M : ℝ, ∃ᶠ r : ℝ in 𝓝[>] 0,
      Real.log (μ.real (Metric.ball x r)) / Real.log r ≤ M) :
    lowerPointwiseDim μ x =
      ENNReal.ofReal (Filter.liminf
        (fun r : ℝ ↦ Real.log (μ.real (Metric.ball x r)) / Real.log r) (𝓝[>] 0)) := by
  -- Step 1: Establish an eventual `-ε` lower bound and coboundedness of the logarithmic ratio.
  set f : ℝ → ℝ := fun r ↦ Real.log (μ.real (Metric.ball x r)) / Real.log r
  set C : ℝ := max 1 (μ.real Set.univ)
  have htend_lo : Tendsto (fun r : ℝ ↦ Real.log C / Real.log r) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log C)).div_atBot Real.tendsto_log_nhdsGT_zero
  have hev_ge : ∀ ε > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, -ε ≤ f r := fun ε hε ↦ by
    filter_upwards [Ioo_mem_nhdsGT one_pos, htend_lo.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε))]
      with r hr hCr
    have hm_pos : 0 < μ.real (Metric.ball x r) :=
      ENNReal.toReal_pos (hpos r hr.1).ne' (measure_ne_top μ _)
    have hm_le : μ.real (Metric.ball x r) ≤ C :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))).trans
        (le_max_right _ _)
    exact hCr.le.trans <|
      div_le_div_of_nonpos_of_le (Real.log_neg hr.1 hr.2).le (Real.log_le_log hm_pos hm_le)
  have hbdd_lo : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) f :=
    ⟨-1, (hev_ge 1 one_pos).mono fun _ hr ↦ hr⟩
  obtain ⟨M, hM⟩ := hbdd_up
  have hcobdd : IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) f :=
    IsCoboundedUnder.of_frequently_le (a := M) hM
  -- Step 2: Show `0 ≤ L` and identify `pointwiseDimRatio μ x r` with `ENNReal.ofReal (f r)`.
  set L : ℝ := Filter.liminf f (𝓝[>] 0)
  have hL_nonneg : 0 ≤ L := le_of_forall_pos_le_add fun ε hε ↦ by
    have h := Filter.le_liminf_of_le hcobdd ((hev_ge ε hε).mono fun _ hr ↦ hr); linarith
  have hratio : ∀ᶠ r : ℝ in 𝓝[>] 0, pointwiseDimRatio μ x r = ENNReal.ofReal (f r) := by
    filter_upwards [eventually_mem_nhdsWithin] with r (hr : 0 < r)
    exact pointwiseDimRatio_of_ne_zero_of_ne_top (hpos r hr).ne' (measure_ne_top μ _)
  -- Step 3: Prove both inequalities between `lowerPointwiseDim μ x` and `ENNReal.ofReal L`.
  rw [lowerPointwiseDim_def]
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hfreq := Filter.frequently_lt_of_liminf_lt hcobdd
      (by linarith [NNReal.coe_pos.mpr hε] : L < L + ε)
    exact (Filter.liminf_le_of_frequently_le
      ((hfreq.and_eventually hratio).mono fun _ ⟨hfr, hrr⟩ ↦
        hrr.trans_le (ENNReal.ofReal_le_ofReal hfr.le))).trans_eq
      (by rw [ENNReal.ofReal_add hL_nonneg (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal])
  · by_cases hL0 : L = 0; · simp [hL0]
    have hL_pos : 0 < L := hL_nonneg.lt_of_ne' hL0
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    by_cases ha0 : a = 0; · simp [ha0]
    have hatop : a ≠ ⊤ := ne_top_of_lt ha
    have ha_lt : a.toReal < L := by
      simpa [ENNReal.toReal_ofReal hL_pos.le] using
        (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr ha
    rw [← ENNReal.ofReal_toReal hatop]
    exact Filter.le_liminf_of_le (by isBoundedDefault) <|
      ((Filter.eventually_lt_of_lt_liminf ha_lt hbdd_lo).and hratio).mono fun _ ⟨hfr, hrr⟩ ↦
        (ENNReal.ofReal_le_ofReal hfr.le).trans_eq hrr.symm

end PointwiseDimCharacterizations

section BarreiraSaussol

private lemma hausdorffMeasure_eq_zero_of_frequently_rpow_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {q s α : ℝ} (hq : 0 < q) (hqs : q < s) (hsα : s < α) :
    μH[α] {x : X | ∃ᶠ r : ℝ in 𝓝[>] 0, r ^ q ≤ μ.real (Metric.ball x r)} = 0 := by
  set A : Set X := {x : X | ∃ᶠ r : ℝ in 𝓝[>] 0, r ^ q ≤ μ.real (Metric.ball x r)}
  have hs_pos : 0 < s := hq.trans hqs
  have hsub_pos : 0 < s - q := sub_pos.mpr hqs
  have htend0 : Tendsto (fun r : ℝ ↦ (2 : ℝ) ^ s * r ^ (s - q)) (𝓝[>] 0) (𝓝 0) := by
    have hr0 : Tendsto (fun r : ℝ ↦ r ^ (s - q)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hsub_pos.ne'] using
        ((Real.continuous_rpow_const hsub_pos.le).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hr0.const_mul ((2 : ℝ) ^ s)
  have hev_rpow : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ (2 * r) ^ s ≤ r ^ q := by
    filter_upwards [eventually_mem_nhdsWithin, htend0.eventually (gt_mem_nhds one_pos)] with r
      (hr : 0 < r) hlt
    refine ⟨hr, ?_⟩
    calc (2 * r) ^ s = ((2 : ℝ) ^ s * r ^ (s - q)) * r ^ q := by
          rw [Real.mul_rpow zero_le_two hr.le, mul_assoc, ← Real.rpow_add hr, sub_add_cancel]
      _ ≤ 1 * r ^ q := mul_le_mul_of_nonneg_right hlt.le (Real.rpow_pos_of_pos hr q).le
      _ = r ^ q := one_mul _
  have hdens : ∀ x ∈ A, ∃ᶠ r : ℝ in 𝓝[>] 0,
      1 * ENNReal.ofReal (2 * r) ^ s ≤ μ (Metric.closedBall x r) := fun x hx ↦
    (hx.and_eventually hev_rpow).mono fun r ⟨hmr, hr, h2r⟩ ↦ by
      rw [one_mul, ENNReal.ofReal_rpow_of_pos (mul_pos two_pos hr)]
      exact (ENNReal.ofReal_le_ofReal (h2r.trans hmr)).trans
        ((ENNReal.ofReal_toReal (measure_ne_top μ _)).trans_le
          (measure_mono Metric.ball_subset_closedBall))
  have hH_le :=
    Measure.mul_hausdorffMeasure_le_measure_of_isOpen μ hs_pos.le isOpen_univ (subset_univ A) hdens
  rw [one_mul] at hH_le
  exact (Measure.hausdorffMeasure_zero_or_top hsα A).resolve_right
    (ne_top_of_le_ne_top (measure_ne_top μ Set.univ) hH_le)

/-- **Barreira–Saussol quantitative recurrence theorem (`ℝ≥0∞` form)**: on any separable metric
Borel space $(X, d)$ with a finite $T$-invariant measure $\mu$, for $\mu$-almost every $x \in X$
and every $\alpha \in \mathbb{R}$ satisfying $\underline{d}_\mu(x) < \mathrm{ofReal}(\alpha)$,
$\liminf_{n \to \infty} \mathrm{ofReal}(n^{1/\alpha} d(T^n x, x)) = 0$. -/
theorem MeasurePreserving.ae_forall_lowerPointwiseDim_lt_imp_liminf_ofReal_eq_zero
    {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, ∀ α : ℝ, lowerPointwiseDim μ x < ENNReal.ofReal α →
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x))
        Filter.atTop = 0 := by
  -- Step 1: Apply Boshernitzan's null-set theorem over all rational triples `0 < q < s < α'`.
  let P : ℚ × ℚ × ℚ → X → Prop := fun p x ↦
    (0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2) →
      (∃ᶠ r : ℝ in 𝓝[>] 0, r ^ (p.1 : ℝ) ≤ μ.real (Metric.ball x r)) →
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / (p.2.2 : ℝ)) * dist (T^[n] x) x))
        Filter.atTop = 0
  have hae_rat : ∀ p : ℚ × ℚ × ℚ, ∀ᵐ x ∂μ, P p x := fun ⟨q, s, α'⟩ ↦ by
    by_cases hord : 0 < q ∧ q < s ∧ s < α'
    · obtain ⟨hq, hqs, hsα'⟩ := hord
      have hqR : (0 : ℝ) < q := Rat.cast_pos.mpr hq
      have hqsR : (q : ℝ) < s := Rat.cast_lt.mpr hqs
      have hsα'R : (s : ℝ) < α' := Rat.cast_lt.mpr hsα'
      have hH0 := hausdorffMeasure_eq_zero_of_frequently_rpow_le (μ := μ) hqR hqsR hsα'R
      filter_upwards [hT.ae_liminf_ofReal_eq_zero_of_hausdorffMeasure_eq_zero
        (hqR.trans (hqsR.trans hsα'R)) hH0] with x hx _ hfreq
      exact hx hfreq
    · exact Eventually.of_forall fun _ h ↦ (hord h).elim
  -- Step 2: Given `lowerPointwiseDim μ x < ofReal α`, interpolate `0 < t < q < s < α' < α`.
  filter_upwards [ae_all_iff.mpr hae_rat] with x hx α hlt
  obtain ⟨t, ht0, htα, hfreq_t⟩ := lowerPointwiseDim_lt_ofReal_iff.mp hlt
  obtain ⟨q, htq, hqα⟩ := exists_rat_btwn htα
  obtain ⟨s, hqs, hsα⟩ := exists_rat_btwn hqα
  obtain ⟨α', hsα', hα'α⟩ := exists_rat_btwn hsα
  have hq0 : (0 : ℚ) < q := Rat.cast_pos.mp (ht0.trans htq)
  have hqs_q : q < s := Rat.cast_lt.mp hqs
  have hsα'_q : s < α' := Rat.cast_lt.mp hsα'
  have hfreq_q : ∃ᶠ r : ℝ in 𝓝[>] 0, r ^ (q : ℝ) ≤ μ.real (Metric.ball x r) :=
    (hfreq_t.and_eventually (Ioo_mem_nhdsGT one_pos)).mono fun r ⟨hmr, hr⟩ ↦
      (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le htq.le).trans hmr
  have hlim_α' := hx (q, s, α') ⟨hq0, hqs_q, hsα'_q⟩ hfreq_q
  have hα'0 : (0 : ℝ) < α' := Rat.cast_pos.mpr (hq0.trans (hqs_q.trans hsα'_q))
  refine le_antisymm ?_ zero_le
  rw [← hlim_α']
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      (one_div_le_one_div_of_le hα'0 hα'α.le)) dist_nonneg

/-- **Barreira–Saussol quantitative recurrence theorem (`ℝ` form)**: on any separable metric Borel
space $(X, d)$ with a finite $T$-invariant measure $\mu$, for $\mu$-almost every $x \in X$ and
every $\alpha \in \mathbb{R}$ satisfying $\underline{d}_\mu(x) < \mathrm{ofReal}(\alpha)$,
$\liminf_{n \to \infty} n^{1/\alpha} d(T^n x, x) = 0$. -/
theorem MeasurePreserving.ae_forall_lowerPointwiseDim_lt_imp_liminf_eq_zero
    {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, ∀ α : ℝ, lowerPointwiseDim μ x < ENNReal.ofReal α →
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (1 / α) * dist (T^[n] x) x) Filter.atTop = 0 := by
  filter_upwards [hT.ae_forall_lowerPointwiseDim_lt_imp_liminf_ofReal_eq_zero] with x hx α hlt
  exact real_liminf_eq_zero_of_ennreal_liminf_eq_zero
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) dist_nonneg) (hx α hlt)

/-- **Barreira–Saussol theorem on Euclidean subsets (`Subtype s` form)**: for any subset
$s \subseteq \mathbb{R}^d$, Borel map $T : s \to s$, and finite $T$-invariant Borel measure $\mu$
on $s$, $\mu$-a.e. $x \in s$ has vanishing `ℝ≥0∞` and `ℝ` lower limits of
$n^{1/\alpha} d(T^n x, x)$ whenever $\underline{d}_\mu(x) < \mathrm{ofReal}(\alpha)$. -/
theorem MeasurePreserving.ae_euclideanSubtype_liminf_rpow_mul_dist_eq_zero
    {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure s} [IsFiniteMeasure μ]
    {T : s → s} (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, ∀ α : ℝ, lowerPointwiseDim μ x < ENNReal.ofReal α →
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x))
        Filter.atTop = 0 ∧
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (1 / α) * dist (T^[n] x) x) Filter.atTop = 0 := by
  have : SeparableSpace s := TopologicalSpace.SecondCountableTopology.to_separableSpace
  filter_upwards [hT.ae_forall_lowerPointwiseDim_lt_imp_liminf_ofReal_eq_zero,
    hT.ae_forall_lowerPointwiseDim_lt_imp_liminf_eq_zero] with x hx1 hx2 α hlt
  exact ⟨hx1 α hlt, hx2 α hlt⟩

/-- **Barreira–Saussol theorem on Euclidean subsets (ambient conull support form)**: for any subset
$s \subseteq \mathbb{R}^d$, finite $T$-invariant Borel measure $\mu$ on $\mathbb{R}^d$ with
$\mu(s^c) = 0$, and Borel map $T : \mathbb{R}^d \to \mathbb{R}^d$, $\mu$-almost every $x$ lies in
$s$ and has vanishing `ℝ≥0∞` and `ℝ` lower limits of $n^{1/\alpha} d(T^n x, x)$ for all $\alpha$
with $\underline{d}_\mu(x) < \mathrm{ofReal}(\alpha)$. -/
theorem MeasurePreserving.ae_euclidean_mem_and_liminf_rpow_mul_dist_eq_zero
    {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : MeasurePreserving T μ μ) (hs : μ sᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ s ∧ ∀ α : ℝ, lowerPointwiseDim μ x < ENNReal.ofReal α →
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (T^[n] x) x))
        Filter.atTop = 0 ∧
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (1 / α) * dist (T^[n] x) x) Filter.atTop = 0 := by
  have hae_s : ∀ᵐ x ∂μ, x ∈ s := compl_compl s ▸ measure_eq_zero_iff_ae_notMem.mp hs
  filter_upwards [hae_s, hT.ae_forall_lowerPointwiseDim_lt_imp_liminf_ofReal_eq_zero,
    hT.ae_forall_lowerPointwiseDim_lt_imp_liminf_eq_zero] with x hxs hx1 hx2
  exact ⟨hxs, fun α hlt ↦ ⟨hx1 α hlt, hx2 α hlt⟩⟩

end BarreiraSaussol

end PointwiseDimAndBarreiraSaussol

end MeasureTheory

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete separation witness on `[Nontrivial]` $\mathbb{R}$: under $T(x) = 2x$ and $\psi \equiv
0$, $0 \in R_T(\psi)$ while $1 \notin R_T(\psi)$. -/
theorem Dynamics.exists_mem_and_notMem_metricRecurrenceSet :
    (0 : ℝ) ∈ Dynamics.metricRecurrenceSet (fun x : ℝ ↦ 2 * x) (fun _ ↦ 0) ∧
      (1 : ℝ) ∉ Dynamics.metricRecurrenceSet (fun x : ℝ ↦ 2 * x) (fun _ ↦ 0) := by
  have hiter : ∀ n : ℕ, ∀ x : ℝ, ((fun y : ℝ ↦ 2 * y)^[n]) x = (2 : ℝ) ^ n * x := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [Function.iterate_succ_apply', ih, pow_succ']; ring
  refine ⟨Eventually.frequently (Eventually.of_forall fun n ↦ by simp [hiter n 0]), ?_⟩
  rw [Dynamics.mem_metricRecurrenceSet_iff, Filter.not_frequently]
  filter_upwards [eventually_ge_atTop 1] with n hn
  push Not
  rw [hiter n 1, mul_one, Real.dist_eq]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  exact (by linarith : (0 : ℝ) < (2 : ℝ) ^ n - 1).trans_le (le_abs_self _)

/-- Active non-vacuity witness on `[Nontrivial]` $\mathbb{R}$: the involution $T(x) = 1 - x$
($T(0) \ne 0$) preserves $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, has
$\underline{d}_\mu = 0$ $\mu$-a.e., and satisfies $\liminf_{n \to \infty} n^{1/\alpha} d(T^n x, x)
= 0$ for every $\alpha > 0$. -/
theorem MeasureTheory.exists_nontrivial_measurePreserving_liminf_rpow_mul_dist_eq_zero :
    ∃ (μ : Measure ℝ) (T : ℝ → ℝ), IsProbabilityMeasure μ ∧ T 0 ≠ 0 ∧
      MeasurePreserving T μ μ ∧ (∀ᵐ x ∂μ, lowerPointwiseDim μ x = 0) ∧
      ∀ α : ℝ, 0 < α → ∀ᵐ x ∂μ,
        Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (1 / α) * dist (T^[n] x) x) Filter.atTop = 0 := by
  let μ : Measure ℝ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let T : ℝ → ℝ := fun x ↦ 1 - x
  have hprob : IsProbabilityMeasure μ := ⟨by
    change ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      Set.univ = 1
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem trivial,
      Measure.dirac_apply_of_mem trivial, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hT_meas : Measurable T := measurable_const.sub measurable_id
  have hmp : MeasurePreserving T μ μ := by
    refine ⟨hT_meas, ?_⟩; ext s hs; rw [Measure.map_apply hT_meas hs]
    change ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))
        (T ⁻¹' s) =
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) s
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hT_meas hs), Measure.dirac_apply' _ (hT_meas hs)]
    have h01 : (0 : ℝ) ∈ T ⁻¹' s ↔ (1 : ℝ) ∈ s := by simp [T]
    have h10 : (1 : ℝ) ∈ T ⁻¹' s ↔ (0 : ℝ) ∈ s := by simp [T]
    by_cases h0s : (0 : ℝ) ∈ s <;> by_cases h1s : (1 : ℝ) ∈ s <;>
      simp [h01, h10, h0s, h1s, add_comm]
  have hdim_atom : ∀ a : ℝ, (2⁻¹ : ℝ≥0∞) • Measure.dirac a ≤ μ → lowerPointwiseDim μ a = 0 :=
    fun a hle ↦ le_antisymm ((lowerPointwiseDim_anti_measure hle a).trans_eq
      ((lowerPointwiseDim_smul _ a (by simp) (by simp)).trans (lowerPointwiseDim_dirac_self a)))
      zero_le
  have hae_dim : ∀ᵐ x ∂μ, lowerPointwiseDim μ x = 0 := by
    rw [ae_iff]
    have hm : MeasurableSet {x : ℝ | ¬lowerPointwiseDim μ x = 0} :=
      (measurable_lowerPointwiseDim μ (measurableSet_singleton 0)).compl
    change ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      {x : ℝ | ¬lowerPointwiseDim μ x = 0} = 0
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' 0 hm, Measure.dirac_apply' 1 hm]
    simp [hdim_atom 0 (Measure.le_add_right le_rfl), hdim_atom 1 (Measure.le_add_left le_rfl)]
  refine ⟨μ, T, hprob, by norm_num [T], hmp, hae_dim, fun α hα ↦ ?_⟩
  filter_upwards [hmp.ae_forall_lowerPointwiseDim_lt_imp_liminf_eq_zero, hae_dim] with x hx hdx
  exact hx α (by rw [hdx]; exact ENNReal.ofReal_pos.mpr hα)

private lemma dist_iterate_add_one_int (n : ℕ) (x : ℤ) :
    dist (((· + 1 : ℤ → ℤ)^[n]) x) x = (n : ℝ) := by
  have hiter : ∀ k : ℕ, ∀ y : ℤ, ((· + 1 : ℤ → ℤ)^[k]) y = y + (k : ℤ) := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [Function.iterate_succ_apply', ih]; push_cast; ring
  rw [hiter n x, Int.dist_eq]; push_cast
  rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg n)]

/-- **Infinite-measure sharpness witness (Poincaré recurrence failure)**: on $(\mathbb{Z},
\mu_{\mathrm{cnt}})$, $T(x) = x + 1$ preserves `Measure.count`, yet $d(T^n x, x) = n \to \infty$,
refuting almost-everywhere finiteness of $\liminf_{n \to \infty} d(T^n x, x)$. -/
theorem MeasureTheory.not_ae_liminf_dist_lt_top_add_one_count :
    MeasurePreserving (· + 1 : ℤ → ℤ) Measure.count Measure.count ∧
      ¬ (∀ᵐ x ∂(Measure.count : Measure ℤ),
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (dist (((· + 1 : ℤ → ℤ)^[n]) x) x))
          Filter.atTop < ⊤) := by
  refine ⟨measurePreserving_add_right Measure.count 1, fun hae ↦ ?_⟩
  have h0 : (Measure.count : Measure ℤ) {0} = 0 := by
    refine measure_mono_null (fun x _ ↦ ?_) (ae_iff.mp hae)
    change ¬Filter.liminf _ Filter.atTop < ⊤
    simp_rw [dist_iterate_add_one_int, ENNReal.ofReal_natCast,
      ENNReal.tendsto_nat_nhds_top.liminf_eq]
    exact lt_irrefl ⊤
  simp at h0

/-- **Infinite-measure sharpness witness (Boshernitzan and Barreira–Saussol failure)**: on
$(\mathbb{Z}, \mu_{\mathrm{cnt}})$ with $T(x) = x + 1$, every $\alpha > 0$ and $x \in \mathbb{Z}$
satisfy $\mathcal{H}^\alpha(\mathbb{Z}) = 0$ and $\underline{d}_{\mu_{\mathrm{cnt}}}(x) = 0$, yet
$\liminf_{n \to \infty} \mathrm{ofReal}(n^{1/\alpha} d(T^n x, x)) = \infty$. -/
theorem MeasureTheory.liminf_ofReal_rpow_mul_dist_add_one_eq_top {α : ℝ} (hα : 0 < α) (x : ℤ) :
    μH[α] (Set.univ : Set ℤ) = 0 ∧
      lowerPointwiseDim (Measure.count : Measure ℤ) x = 0 ∧
      Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / α) * dist (((· + 1 : ℤ → ℤ)^[n]) x) x))
        Filter.atTop = ⊤ := by
  have : NullSingletonClass (μH[α] : Measure ℤ) := Measure.nullSingletonClass_hausdorff ℤ hα
  have hH0 : μH[α] (Set.univ : Set ℤ) = 0 := Set.Countable.measure_zero Set.countable_univ _
  have hdirac_le : Measure.dirac x ≤ (Measure.count : Measure ℤ) :=
    Measure.le_iff.mpr fun s hs ↦ by
      by_cases hxs : x ∈ s
      · rw [Measure.dirac_apply_of_mem hxs, ← Measure.count_singleton x]
        exact measure_mono (singleton_subset_iff.mpr hxs)
      · rw [Measure.dirac_apply' x hs, indicator_of_notMem hxs]; exact zero_le
  have hdim0 : lowerPointwiseDim (Measure.count : Measure ℤ) x = 0 :=
    le_antisymm
      ((lowerPointwiseDim_anti_measure hdirac_le x).trans_eq (lowerPointwiseDim_dirac_self x))
      zero_le
  refine ⟨hH0, hdim0, ?_⟩
  simp_rw [dist_iterate_add_one_int]
  refine eq_top_iff.mpr (le_trans (ENNReal.tendsto_nat_nhds_top.liminf_eq.symm.le) ?_)
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / α) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity)
  exact (one_mul (n : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n))

end Witnesses
