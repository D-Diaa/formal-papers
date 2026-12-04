module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.Stieltjes

/-!
# Countable-State Semi-Markov Kernels, Stieltjes Measures, and Ionescu--Tulcea Trajectory Laws

This module develops the foundational measure-theoretic and path-space theory of countable-state
time-homogeneous semi-Markov kernels on `[0, ∞)`, including Stieltjes sojourn measures, one-step
Markov transition kernels, Laplace--Stieltjes survival identities, Kitaev trajectory spaces with
their Ionescu--Tulcea probability laws, regularity and Laplace contraction, almost-sure
non-explosion, and concrete exponential and explosive benchmarks.

## Main declarations

* `PaperLib.ProbabilityTheory.IsSemiMarkovKernel`,
  `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.limitProb`:
  semi-Markov kernel predicate on `Q : ℝ≥0 → S → S → ℝ` and embedded transition probabilities
  `P(j | i) = lim_{t → ∞} Q(t, j | i)`.
* `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.stieltjes`,
  `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.sojournMeasure`,
  `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.stepKernel`: real-line Stieltjes extension,
  pullback sojourn measure on `ℝ≥0`, and one-step Markov kernel `S ↝ ℝ≥0 × S`.
* `PaperLib.ProbabilityTheory.semiMarkovLaplace`,
  `PaperLib.ProbabilityTheory.semiMarkovSurvivalIntegral`,
  `PaperLib.ProbabilityTheory.integral_stepKernel_one_sub_exp_div_eq_semiMarkovSurvivalIntegral`,
  `PaperLib.ProbabilityTheory.semiMarkovSurvivalIntegral_eq_one_sub_tsum_div`: Laplace--Stieltjes
  transition weights and Tonelli/Fubini survival identities.
* `PaperLib.ProbabilityTheory.SemiMarkovCoord`, `PaperLib.ProbabilityTheory.SemiMarkovPath`,
  `PaperLib.ProbabilityTheory.SemiMarkovHist`, `PaperLib.ProbabilityTheory.semiMarkovState`,
  `PaperLib.ProbabilityTheory.semiMarkovSojourn`, `PaperLib.ProbabilityTheory.semiMarkovJumpEpoch`,
  `PaperLib.ProbabilityTheory.semiMarkovHistLastState`,
  `PaperLib.ProbabilityTheory.semiMarkovHistory`,
  `PaperLib.ProbabilityTheory.semiMarkovFiltration`,
  `PaperLib.ProbabilityTheory.semiMarkovContinuousState`:
  Kitaev trajectory space, canonical filtration, adapted coordinate processes, and continuous-time
  state process.
* `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.trajKernelFamily`,
  `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.trajLaw`: Ionescu--Tulcea trajectory law with
  initial, prefix-next-step, cylinder, and elementary conditional transition laws.
* `PaperLib.ProbabilityTheory.IsRegularSemiMarkovKernel`,
  `PaperLib.ProbabilityTheory.semiMarkov_laplace_contraction`,
  `PaperLib.ProbabilityTheory.tsum_semiMarkovLaplace_le_contraction`,
  `PaperLib.ProbabilityTheory.integral_trajLaw_exp_neg_jumpEpoch_le_pow`,
  `PaperLib.ProbabilityTheory.trajLaw_tendsto_jumpEpoch_atTop`: uniform positive-sojourn
  regularity, geometric Laplace contraction, and almost-sure non-explosion.
* `PaperLib.ProbabilityTheory.expSemiMarkovKernel`,
  `PaperLib.ProbabilityTheory.explosiveDyadicKernel`:
  exponential semi-Markov kernels and an explosive dyadic separating witness on `ℕ`.

## References

* R. Pyke, *Markov Renewal Processes: Definitions and Preliminary Properties*, The Annals of
  Mathematical Statistics (1961), DOI `10.1214/aoms/1177704863`.
* N. Limnios and G. Oprişan, *Semi-Markov Processes and Reliability*, Birkhäuser Boston (2001),
  DOI `10.1007/978-1-4612-0161-8`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Preorder Set _root_.ProbabilityTheory
open scoped ENNReal NNReal _root_.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Countable-state semi-Markov kernels and embedded transition probabilities -/

section SemiMarkovKernel

variable {S : Type*}

/-- A semi-Markov kernel `Q : ℝ≥0 → S → S → ℝ`, where `Q t j i` is the cumulative probability of
transitioning from state `i` to state `j` within sojourn time `t`, vanishing at `0`, monotone and
right-continuous in `t`, and converging as `t → ∞` to a normalized transition probability mass
function on `S`. -/
def IsSemiMarkovKernel (Q : ℝ≥0 → S → S → ℝ) : Prop :=
  (∀ t j i, 0 ≤ Q t j i) ∧ (∀ t i, ∑' j, Q t j i ≤ 1) ∧
    (∀ j i, Monotone (fun t ↦ Q t j i)) ∧
    (∀ j i t, ContinuousWithinAt (fun s : ℝ≥0 ↦ Q s j i) (Set.Ici t) t) ∧
    (∀ j i, Q 0 j i = 0) ∧
    (∀ i, ∃ P : S → ℝ,
      (∀ j, Tendsto (fun t : ℝ≥0 ↦ Q t j i) atTop (𝓝 (P j))) ∧ Summable P ∧ ∑' j, P j = 1)

theorem isSemiMarkovKernel_def (Q : ℝ≥0 → S → S → ℝ) :
    IsSemiMarkovKernel Q =
      ((∀ t j i, 0 ≤ Q t j i) ∧ (∀ t i, ∑' j, Q t j i ≤ 1) ∧
        (∀ j i, Monotone (fun t ↦ Q t j i)) ∧
        (∀ j i t, ContinuousWithinAt (fun s : ℝ≥0 ↦ Q s j i) (Set.Ici t) t) ∧
        (∀ j i, Q 0 j i = 0) ∧
        (∀ i, ∃ P : S → ℝ,
          (∀ j, Tendsto (fun t : ℝ≥0 ↦ Q t j i) atTop (𝓝 (P j))) ∧
            Summable P ∧ ∑' j, P j = 1)) := by
  rfl

theorem isSemiMarkovKernel_iff (Q : ℝ≥0 → S → S → ℝ) :
    IsSemiMarkovKernel Q ↔
      (∀ t j i, 0 ≤ Q t j i) ∧ (∀ t i, ∑' j, Q t j i ≤ 1) ∧
        (∀ j i, Monotone (fun t ↦ Q t j i)) ∧
        (∀ j i t, ContinuousWithinAt (fun s : ℝ≥0 ↦ Q s j i) (Set.Ici t) t) ∧
        (∀ j i, Q 0 j i = 0) ∧
        (∀ i, ∃ P : S → ℝ,
          (∀ j, Tendsto (fun t : ℝ≥0 ↦ Q t j i) atTop (𝓝 (P j))) ∧ Summable P ∧ ∑' j, P j = 1) := by
  exact Iff.rfl

/-- Survival Laplace integral `∫_0^∞ e^{-β t} (1 - ∑_j Q(t, j | i)) dt`. -/
def semiMarkovSurvivalIntegral (Q : ℝ≥0 → S → S → ℝ) (β : ℝ) (i : S) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-β * t) * (1 - ∑' j : S, Q t.toNNReal j i)

theorem semiMarkovSurvivalIntegral_def (Q : ℝ≥0 → S → S → ℝ) (β : ℝ) (i : S) :
    semiMarkovSurvivalIntegral Q β i =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-β * t) * (1 - ∑' j : S, Q t.toNNReal j i) := by rfl

/-- Because `{0}` has Lebesgue measure zero, the survival integral over `(0, ∞)` equals the
integral over `[0, ∞)`. -/
theorem semiMarkovSurvivalIntegral_eq_integral_Ici (Q : ℝ≥0 → S → S → ℝ) (β : ℝ) (i : S) :
    semiMarkovSurvivalIntegral Q β i =
      ∫ t in Set.Ici (0 : ℝ), Real.exp (-β * t) * (1 - ∑' j : S, Q t.toNNReal j i) := by
  rw [semiMarkovSurvivalIntegral_def, restrict_Ioi_eq_restrict_Ici]

namespace IsSemiMarkovKernel

variable {Q : ℝ≥0 → S → S → ℝ}

/-- Every entry `Q t j i` of a semi-Markov kernel is nonnegative. -/
theorem nonneg (hQ : IsSemiMarkovKernel Q) (t : ℝ≥0) (j i : S) : 0 ≤ Q t j i := hQ.1 t j i
theorem tsum_le_one (hQ : IsSemiMarkovKernel Q) (t : ℝ≥0) (i : S) : ∑' j, Q t j i ≤ 1 := hQ.2.1 t i
theorem mono (hQ : IsSemiMarkovKernel Q) (j i : S) : Monotone (fun t ↦ Q t j i) := hQ.2.2.1 j i
theorem right_continuous (hQ : IsSemiMarkovKernel Q) (j i : S) (t : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 ↦ Q s j i) (Set.Ici t) t := hQ.2.2.2.1 j i t
theorem zero (hQ : IsSemiMarkovKernel Q) (j i : S) : Q 0 j i = 0 := hQ.2.2.2.2.1 j i
theorem exists_tendsto (hQ : IsSemiMarkovKernel Q) (i : S) :
    ∃ P : S → ℝ,
      (∀ j, Tendsto (fun t : ℝ≥0 ↦ Q t j i) atTop (𝓝 (P j))) ∧ Summable P ∧ ∑' j, P j = 1 :=
  hQ.2.2.2.2.2 i

/-- Embedded transition probability `P(j | i) = lim_{t → ∞} Q(t, j | i)` of a semi-Markov kernel. -/
def limitProb (hQ : IsSemiMarkovKernel Q) (j i : S) : ℝ := (hQ.exists_tendsto i).choose j
theorem limitProb_def (hQ : IsSemiMarkovKernel Q) (j i : S) :
    hQ.limitProb j i = (hQ.exists_tendsto i).choose j := by rfl
theorem tendsto_limitProb (hQ : IsSemiMarkovKernel Q) (j i : S) :
    Tendsto (fun t : ℝ≥0 ↦ Q t j i) atTop (𝓝 (hQ.limitProb j i)) :=
  (hQ.exists_tendsto i).choose_spec.1 j
theorem summable_limitProb (hQ : IsSemiMarkovKernel Q) (i : S) :
    Summable (fun j ↦ hQ.limitProb j i) := (hQ.exists_tendsto i).choose_spec.2.1
@[simp] theorem tsum_limitProb (hQ : IsSemiMarkovKernel Q) (i : S) : ∑' j, hQ.limitProb j i = 1 :=
  (hQ.exists_tendsto i).choose_spec.2.2
theorem le_limitProb (hQ : IsSemiMarkovKernel Q) (t : ℝ≥0) (j i : S) :
    Q t j i ≤ hQ.limitProb j i :=
  ge_of_tendsto (hQ.tendsto_limitProb j i) ((eventually_ge_atTop t).mono fun _ hs ↦ hQ.mono j i hs)
theorem limitProb_nonneg (hQ : IsSemiMarkovKernel Q) (j i : S) : 0 ≤ hQ.limitProb j i :=
  (hQ.nonneg 0 j i).trans (hQ.le_limitProb 0 j i)
theorem limitProb_le_one (hQ : IsSemiMarkovKernel Q) (j i : S) : hQ.limitProb j i ≤ 1 :=
  ((hQ.summable_limitProb i).le_tsum j fun k _ ↦ hQ.limitProb_nonneg k i).trans_eq
    (hQ.tsum_limitProb i)
theorem summable (hQ : IsSemiMarkovKernel Q) (t : ℝ≥0) (i : S) : Summable (fun j ↦ Q t j i) :=
  Summable.of_nonneg_of_le (fun j ↦ hQ.nonneg t j i) (fun j ↦ hQ.le_limitProb t j i)
    (hQ.summable_limitProb i)
theorem le_one (hQ : IsSemiMarkovKernel Q) (t : ℝ≥0) (j i : S) : Q t j i ≤ 1 :=
  (hQ.le_limitProb t j i).trans (hQ.limitProb_le_one j i)
theorem monotone_tsum (hQ : IsSemiMarkovKernel Q) (i : S) :
    Monotone (fun t : ℝ≥0 ↦ ∑' j, Q t j i) :=
  fun t₁ t₂ ht ↦ (hQ.summable t₁ i).tsum_le_tsum (fun j ↦ hQ.mono j i ht) (hQ.summable t₂ i)

/-- Dominated convergence gives `lim_{t → ∞} ∑' j, Q t j i = 1` for every starting state `i`. -/
theorem tendsto_tsum_atTop (hQ : IsSemiMarkovKernel Q) (i : S) :
    Tendsto (fun t : ℝ≥0 ↦ ∑' j, Q t j i) atTop (𝓝 1) := by
  rw [← hQ.tsum_limitProb i]
  refine tendsto_tsum_of_dominated_convergence (hQ.summable_limitProb i)
    (fun j ↦ hQ.tendsto_limitProb j i) (Eventually.of_forall fun t j ↦ ?_)
  rw [Real.norm_of_nonneg (hQ.nonneg t j i)]; exact hQ.le_limitProb t j i

/-! ### 2. Stieltjes transition measures and pullback sojourn measures -/

/-- Real-line Stieltjes function extending `t ↦ Q t j i` by `0` on `(-∞, 0)`. -/
def stieltjes (hQ : IsSemiMarkovKernel Q) (j i : S) : StieltjesFunction ℝ where
  toFun t := if 0 ≤ t then Q t.toNNReal j i else 0
  mono' := by
    have heq : (fun t : ℝ ↦ if 0 ≤ t then Q t.toNNReal j i else 0) =
        fun t : ℝ ↦ Q t.toNNReal j i := by
      ext t; split_ifs with ht
      · rfl
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge ht), hQ.zero]
    rw [heq]; exact fun _ _ hab ↦ hQ.mono j i (Real.toNNReal_mono hab)
  right_continuous' t := by
    have heq : (fun s : ℝ ↦ if 0 ≤ s then Q s.toNNReal j i else 0) =
        fun s : ℝ ↦ Q s.toNNReal j i := by
      ext s; split_ifs with hs
      · rfl
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hs), hQ.zero]
    rw [heq]
    rcases lt_or_ge t 0 with ht | _ht
    · rw [ContinuousWithinAt, Real.toNNReal_of_nonpos ht.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
      rw [Real.toNNReal_of_nonpos (Set.mem_Iio.mp hs).le]
    · exact (hQ.right_continuous j i t.toNNReal).comp continuous_real_toNNReal.continuousWithinAt
        fun _ hs ↦ Real.toNNReal_mono hs

theorem stieltjes_def (hQ : IsSemiMarkovKernel Q) (j i : S) (t : ℝ) :
    hQ.stieltjes j i t = if 0 ≤ t then Q t.toNNReal j i else 0 := by rfl
@[simp] theorem stieltjes_of_nonneg (hQ : IsSemiMarkovKernel Q) (j i : S) {t : ℝ} (ht : 0 ≤ t) :
    hQ.stieltjes j i t = Q t.toNNReal j i := ite_eq_left ht
@[simp] theorem stieltjes_of_nonpos (hQ : IsSemiMarkovKernel Q) (j i : S) {t : ℝ} (ht : t ≤ 0) :
    hQ.stieltjes j i t = 0 := by
  rw [stieltjes_def]; split_ifs with h
  · rw [le_antisymm ht h, Real.toNNReal_zero, hQ.zero]
  · rfl
theorem stieltjes_coe (hQ : IsSemiMarkovKernel Q) (j i : S) (t : ℝ≥0) :
    hQ.stieltjes j i (t : ℝ) = Q t j i := by simp
theorem tendsto_stieltjes_atBot (hQ : IsSemiMarkovKernel Q) (j i : S) :
    Tendsto (hQ.stieltjes j i) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Iic_mem_atBot (0 : ℝ)] with t ht; exact (hQ.stieltjes_of_nonpos j i ht).symm
theorem tendsto_stieltjes_atTop (hQ : IsSemiMarkovKernel Q) (j i : S) :
    Tendsto (hQ.stieltjes j i) atTop (𝓝 (hQ.limitProb j i)) := by
  refine ((hQ.tendsto_limitProb j i).comp <| tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
    ⟨(b : ℝ), fun _ hx ↦ by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hx⟩).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (hQ.stieltjes_of_nonneg j i ht).symm
theorem measure_stieltjes_Iic (hQ : IsSemiMarkovKernel Q) (j i : S) (t : ℝ) :
    (hQ.stieltjes j i).measure (Set.Iic t) = ENNReal.ofReal (hQ.stieltjes j i t) := by
  simpa using (hQ.stieltjes j i).measure_Iic (hQ.tendsto_stieltjes_atBot j i) t
@[simp, grind =] theorem measure_stieltjes_Iic_zero (hQ : IsSemiMarkovKernel Q) (j i : S) :
    (hQ.stieltjes j i).measure (Set.Iic 0) = 0 := by
  rw [hQ.measure_stieltjes_Iic j i 0, hQ.stieltjes_of_nonpos j i le_rfl, ENNReal.ofReal_zero]
@[simp, grind =] theorem measure_stieltjes_Iic_coe (hQ : IsSemiMarkovKernel Q) (j i : S)
    (t : ℝ≥0) : (hQ.stieltjes j i).measure (Set.Iic (t : ℝ)) = ENNReal.ofReal (Q t j i) := by
  rw [hQ.measure_stieltjes_Iic j i (t : ℝ), hQ.stieltjes_coe]
@[simp, grind =] theorem measure_stieltjes_univ (hQ : IsSemiMarkovKernel Q) (j i : S) :
    (hQ.stieltjes j i).measure Set.univ = ENNReal.ofReal (hQ.limitProb j i) := by
  simpa using (hQ.stieltjes j i).measure_univ (hQ.tendsto_stieltjes_atBot j i)
    (hQ.tendsto_stieltjes_atTop j i)

/-- The Stieltjes transition measure on `ℝ` has finite total mass `hQ.limitProb j i ≤ 1`. -/
instance instIsFiniteMeasureStieltjes (hQ : IsSemiMarkovKernel Q) (j i : S) :
    IsFiniteMeasure (hQ.stieltjes j i).measure :=
  (hQ.stieltjes j i).isFiniteMeasure (hQ.tendsto_stieltjes_atBot j i)
    (hQ.tendsto_stieltjes_atTop j i)

/-- Pullback sojourn measure on `ℝ≥0` associated to the `(j, i)` transition of `Q`. -/
def sojournMeasure (hQ : IsSemiMarkovKernel Q) (j i : S) : Measure ℝ≥0 :=
  (hQ.stieltjes j i).measure.comap ((↑) : ℝ≥0 → ℝ)
theorem sojournMeasure_def (hQ : IsSemiMarkovKernel Q) (j i : S) :
    hQ.sojournMeasure j i = (hQ.stieltjes j i).measure.comap ((↑) : ℝ≥0 → ℝ) := by rfl
theorem sojournMeasure_apply (hQ : IsSemiMarkovKernel Q) (j i : S) (s : Set ℝ≥0) :
    hQ.sojournMeasure j i s = (hQ.stieltjes j i).measure (((↑) : ℝ≥0 → ℝ) '' s) :=
  NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply _ s

@[simp, grind =] theorem sojournMeasure_Iic (hQ : IsSemiMarkovKernel Q) (j i : S) (t : ℝ≥0) :
    hQ.sojournMeasure j i (Set.Iic t) = ENNReal.ofReal (Q t j i) := by
  rw [hQ.sojournMeasure_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Iic t = Set.Icc 0 (t : ℝ) := by
    ext x; exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ ⟨u.coe_nonneg, NNReal.coe_le_coe.mpr hu⟩,
      fun ⟨hx0, hxt⟩ ↦ ⟨x.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hxt, Real.coe_toNNReal x hx0⟩⟩
  have hunion : Set.Iic (t : ℝ) = Set.Iio 0 ∪ Set.Icc 0 (t : ℝ) := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    exact ⟨fun hxt ↦ (lt_or_ge x 0).imp id fun hx0 ↦ ⟨hx0, hxt⟩,
      fun h ↦ h.elim (fun hx0 ↦ hx0.le.trans t.coe_nonneg) And.right⟩
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 (t : ℝ)) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ (not_le_of_gt hx1) hx2.1
  have hio : (hQ.stieltjes j i).measure (Set.Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (hQ.measure_stieltjes_Iic_zero j i)
  have hmeas := hQ.measure_stieltjes_Iic_coe j i t
  rw [hunion, measure_union hdisj measurableSet_Icc, hio, zero_add] at hmeas; rw [himg, hmeas]

@[simp, grind =] theorem sojournMeasure_singleton_zero (hQ : IsSemiMarkovKernel Q) (j i : S) :
    hQ.sojournMeasure j i {0} = 0 := by
  have h0 : ({0} : Set ℝ≥0) = Set.Iic 0 := by ext; simp
  rw [h0, hQ.sojournMeasure_Iic, hQ.zero, ENNReal.ofReal_zero]

@[simp, grind =] theorem sojournMeasure_univ (hQ : IsSemiMarkovKernel Q) (j i : S) :
    hQ.sojournMeasure j i Set.univ = ENNReal.ofReal (hQ.limitProb j i) := by
  rw [hQ.sojournMeasure_apply, image_univ, NNReal.range_coe]
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ (not_le_of_gt hx1) hx2
  have hio : (hQ.stieltjes j i).measure (Set.Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (hQ.measure_stieltjes_Iic_zero j i)
  have hm := hQ.measure_stieltjes_univ j i
  rw [← Iio_union_Ici (a := (0 : ℝ)), measure_union hdisj measurableSet_Ici, hio, zero_add] at hm
  exact hm

/-- Each transition sojourn measure `hQ.sojournMeasure j i` is finite. -/
instance instIsFiniteMeasureSojournMeasure (hQ : IsSemiMarkovKernel Q) (j i : S) :
    IsFiniteMeasure (hQ.sojournMeasure j i) where measure_univ_lt_top := by simp
@[simp, grind =] theorem sojournMeasure_real_univ (hQ : IsSemiMarkovKernel Q) (j i : S) :
    (hQ.sojournMeasure j i).real Set.univ = hQ.limitProb j i := by
  rw [measureReal_def, hQ.sojournMeasure_univ, ENNReal.toReal_ofReal (hQ.limitProb_nonneg j i)]
theorem sojournMeasure_Ioi (hQ : IsSemiMarkovKernel Q) (j i : S) (t : ℝ≥0) :
    hQ.sojournMeasure j i (Set.Ioi t) = ENNReal.ofReal (hQ.limitProb j i - Q t j i) := by
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), hQ.sojournMeasure_univ,
    hQ.sojournMeasure_Iic, ENNReal.ofReal_sub _ (hQ.nonneg t j i)]

end IsSemiMarkovKernel

end SemiMarkovKernel

/-! ### 3. One-step Markov kernel and Laplace--Stieltjes survival identities -/

section StepKernelAndLaplace

private lemma integrable_exp_neg_mul_coe {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) : Integrable (fun t : ℝ≥0 ↦ Real.exp (-β * (t : ℝ))) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) t.coe_nonneg

private lemma integral_Ioo_exp_neg_mul {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), Real.exp (-β * s) =
      (1 - Real.exp (-β * (t : ℝ))) / β := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun s ↦ -Real.exp (-β * s) / β) (Real.exp (-β * x)) x := by
    intro x
    have h1 : HasDerivAt (fun s ↦ -β * s) (-β) x := by simpa using (hasDerivAt_id x).const_mul (-β)
    convert h1.exp.neg.div_const β using 1; field_simp [hβ.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ))
  rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]; simp only [mul_zero, Real.exp_zero]; ring

private lemma lintegral_one_sub_exp_div_eq_lintegral_Ioi (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal (∫ t : ℝ≥0, (1 - Real.exp (-β * (t : ℝ))) / β ∂μ) =
      ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-β * s)) * μ (Set.Ioi s.toNNReal) := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  let g : ℝ≥0 × ℝ → ℝ≥0∞ :=
    Set.indicator {p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}
      (fun p ↦ ENNReal.ofReal (Real.exp (-β * p.2)))
  have hg_meas : Measurable g :=
    (by fun_prop : Measurable fun p : ℝ≥0 × ℝ ↦ ENNReal.ofReal (Real.exp (-β * p.2))).indicator
      (measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp measurable_fst))
  have hlhs_inner : ∀ t : ℝ≥0,
      ∫⁻ s, g (t, s) ∂ν = ENNReal.ofReal ((1 - Real.exp (-β * (t : ℝ))) / β) := fun t ↦ by
    rw [← lintegral_indicator measurableSet_Ioi]
    have hind : (Set.Ioi (0 : ℝ)).indicator (fun s ↦ g (t, s)) =
        (Set.Ioo (0 : ℝ) (t : ℝ)).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-β * u))) := by
      ext s; by_cases hs1 : 0 < s <;> by_cases hs2 : s < (t : ℝ) <;> simp [g, hs1, hs2]
    have hint_ioo : IntegrableOn (fun u : ℝ ↦ Real.exp (-β * u)) (Set.Ioo 0 (t : ℝ)) volume :=
      (Continuous.integrableOn_Ioc (by fun_prop)).mono_set Ioo_subset_Ioc_self
    rw [hind, lintegral_indicator measurableSet_Ioo, ← integral_Ioo_exp_neg_mul hβ t,
      ofReal_integral_eq_lintegral_ofReal hint_ioo
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hint_t : Integrable (fun t : ℝ≥0 ↦ (1 - Real.exp (-β * (t : ℝ))) / β) μ :=
    ((integrable_const (1 : ℝ)).sub (integrable_exp_neg_mul_coe hβ.le)).div_const β
  have hnonneg_t : ∀ t : ℝ≥0, 0 ≤ (1 - Real.exp (-β * (t : ℝ))) / β := fun t ↦
    div_nonneg (sub_nonneg.mpr <| Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) t.coe_nonneg) hβ.le
  calc
    ENNReal.ofReal (∫ t : ℝ≥0, (1 - Real.exp (-β * (t : ℝ))) / β ∂μ)
        = ∫⁻ t, ENNReal.ofReal ((1 - Real.exp (-β * (t : ℝ))) / β) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall hnonneg_t)
    _ = ∫⁻ t, ∫⁻ s, g (t, s) ∂ν ∂μ := by simp_rw [← hlhs_inner]
    _ = ∫⁻ s, ∫⁻ t, g (t, s) ∂μ ∂ν :=
          (lintegral_prod g hg_meas.aemeasurable).symm.trans
            (lintegral_prod_symm g hg_meas.aemeasurable)
    _ = ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-β * s)) * μ (Set.Ioi s.toNNReal) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hs0 : 0 < s := hs
          have hind : (fun t : ℝ≥0 ↦ g (t, s)) =
              (Set.Ioi s.toNNReal).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-β * s))) := by
            ext t
            have hlt : s < (t : ℝ) ↔ s.toNNReal < t := by
              rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs0.le]
            by_cases ht : s.toNNReal < t <;> simp [g, hlt, ht]
          rw [hind, lintegral_indicator measurableSet_Ioi, lintegral_const,
            Measure.restrict_apply_univ]

section LaplaceSingle

variable {S : Type*}

/-- Laplace--Stieltjes transform weight
`q̂_β(j | i) = ∫_{[0, ∞)} e^{-β t} dQ(t, j | i)` of a semi-Markov kernel. -/
def semiMarkovLaplace {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q) (β : ℝ) (j i : S) : ℝ :=
  ∫ t : ℝ≥0, Real.exp (-β * (t : ℝ)) ∂(hQ.sojournMeasure j i)

theorem semiMarkovLaplace_def {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    (β : ℝ) (j i : S) :
    semiMarkovLaplace hQ β j i =
      ∫ t : ℝ≥0, Real.exp (-β * (t : ℝ)) ∂(hQ.sojournMeasure j i) := by rfl

/-- `semiMarkovLaplace` is always nonnegative. -/
theorem semiMarkovLaplace_nonneg {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    (β : ℝ) (j i : S) : 0 ≤ semiMarkovLaplace hQ β j i :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- At `β = 0`, `semiMarkovLaplace` recovers the asymptotic transition probability `limitProb`. -/
@[simp, grind =] theorem semiMarkovLaplace_zero {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    (j i : S) : semiMarkovLaplace hQ 0 j i = hQ.limitProb j i := by simp [semiMarkovLaplace_def]

/-- For `0 ≤ β`, `semiMarkovLaplace hQ β j i ≤ hQ.limitProb j i`. -/
theorem semiMarkovLaplace_le_limitProb {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    {β : ℝ} (hβ : 0 ≤ β) (j i : S) : semiMarkovLaplace hQ β j i ≤ hQ.limitProb j i :=
  (integral_mono_ae (integrable_exp_neg_mul_coe hβ) (integrable_const (1 : ℝ))
    (Eventually.of_forall fun t ↦ Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) t.coe_nonneg)).trans_eq (by simp)

/-- For `0 ≤ β`, `j ↦ semiMarkovLaplace hQ β j i` is summable. -/
theorem summable_semiMarkovLaplace {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    {β : ℝ} (hβ : 0 ≤ β) (i : S) : Summable (fun j ↦ semiMarkovLaplace hQ β j i) :=
  Summable.of_nonneg_of_le (fun j ↦ semiMarkovLaplace_nonneg hQ β j i)
    (fun j ↦ semiMarkovLaplace_le_limitProb hQ hβ j i) (hQ.summable_limitProb i)

/-- For `0 ≤ β`, `∑' j, semiMarkovLaplace hQ β j i ≤ 1`. -/
theorem tsum_semiMarkovLaplace_le_one {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    {β : ℝ} (hβ : 0 ≤ β) (i : S) : ∑' j, semiMarkovLaplace hQ β j i ≤ 1 :=
  ((summable_semiMarkovLaplace hQ hβ i).tsum_le_tsum
    (fun j ↦ semiMarkovLaplace_le_limitProb hQ hβ j i)
    (hQ.summable_limitProb i)).trans_eq (hQ.tsum_limitProb i)

/-- Single-transition Laplace--Stieltjes integration-by-parts identity relating
`semiMarkovLaplace` to the tail integral of `limitProb - Q`. -/
theorem integral_Ioi_exp_mul_limitProb_sub_eq
    {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q) {β : ℝ} (hβ : 0 < β) (j i : S) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-β * s) * (hQ.limitProb j i - Q s.toNNReal j i) =
      (hQ.limitProb j i - semiMarkovLaplace hQ β j i) / β := by
  have hton := lintegral_one_sub_exp_div_eq_lintegral_Ioi (hQ.sojournMeasure j i) hβ
  have hlhs_eq : ∫ t : ℝ≥0, (1 - Real.exp (-β * (t : ℝ))) / β ∂(hQ.sojournMeasure j i) =
      (hQ.limitProb j i - semiMarkovLaplace hQ β j i) / β := by
    rw [integral_div, integral_sub (integrable_const _) (integrable_exp_neg_mul_coe hβ.le),
      integral_const, smul_eq_mul, mul_one, hQ.sojournMeasure_real_univ, semiMarkovLaplace_def]
  rw [hlhs_eq] at hton
  have hint_s : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-β * s) * (hQ.limitProb j i - Q s.toNNReal j i))
      (Set.Ioi 0) volume := by
    have hmeas_s : Measurable
        (fun s : ℝ ↦ Real.exp (-β * s) * (hQ.limitProb j i - Q s.toNNReal j i)) :=
      (by fun_prop : Measurable fun s : ℝ ↦ Real.exp (-β * s)).mul
        (measurable_const.sub ((hQ.mono j i).comp fun _ _ h ↦ Real.toNNReal_mono h).measurable)
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).mono' hmeas_s.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have hsub0 : 0 ≤ hQ.limitProb j i - Q s.toNNReal j i :=
      sub_nonneg.mpr (hQ.le_limitProb s.toNNReal j i)
    have hsub1 : hQ.limitProb j i - Q s.toNNReal j i ≤ 1 := by
      linarith [hQ.nonneg s.toNNReal j i, hQ.limitProb_le_one j i]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hsub0)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hsub1
  have hrhs_eq : ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-β * s)) * hQ.sojournMeasure j i (Set.Ioi s.toNNReal) =
      ENNReal.ofReal
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-β * s) * (hQ.limitProb j i - Q s.toNNReal j i)) := by
    simp_rw [hQ.sojournMeasure_Ioi, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (ofReal_integral_eq_lintegral_ofReal hint_s <| Eventually.of_forall fun s ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hQ.le_limitProb s.toNNReal j i))).symm
  rw [hrhs_eq] at hton
  refine ((ENNReal.ofReal_eq_ofReal_iff ?_ ?_).mp hton).symm
  · exact div_nonneg (sub_nonneg.mpr (semiMarkovLaplace_le_limitProb hQ hβ.le j i)) hβ.le
  · exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hQ.le_limitProb s.toNNReal j i))

/-- Integrability of the survival integrand `t ↦ e^{-β t} (1 - ∑_j Q(t, j | i))` on `(0, ∞)`
for `0 < β`. -/
theorem integrableOn_semiMarkovSurvival {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    {β : ℝ} (hβ : 0 < β) (i : S) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-β * s) * (1 - ∑' j : S, Q s.toNNReal j i))
      (Set.Ioi 0) volume := by
  have hmeas : Measurable (fun s : ℝ ↦ Real.exp (-β * s) * (1 - ∑' j : S, Q s.toNNReal j i)) :=
    (by fun_prop : Measurable fun s : ℝ ↦ Real.exp (-β * s)).mul
      (measurable_const.sub ((hQ.monotone_tsum i).comp fun _ _ h ↦ Real.toNNReal_mono h).measurable)
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  have hsub0 : 0 ≤ 1 - ∑' j : S, Q s.toNNReal j i := sub_nonneg.mpr (hQ.tsum_le_one s.toNNReal i)
  have hsub1 : 1 - ∑' j : S, Q s.toNNReal j i ≤ 1 :=
    sub_le_self 1 (tsum_nonneg fun j ↦ hQ.nonneg s.toNNReal j i)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hsub0)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hsub1

end LaplaceSingle

section DiscreteStepKernel

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]

namespace IsSemiMarkovKernel

variable {Q : ℝ≥0 → S → S → ℝ}

/-- One-step Markov transition kernel `S ↝ ℝ≥0 × S` of a discrete-state semi-Markov kernel,
sending `i` to `∑_j μ_{j,i} ⊗ δ_j`. -/
def stepKernel (hQ : IsSemiMarkovKernel Q) : Kernel S (ℝ≥0 × S) where
  toFun i := Measure.sum fun j : S ↦ (hQ.sojournMeasure j i).prod (Measure.dirac j)
  measurable' := Measurable.of_discrete

theorem stepKernel_def (hQ : IsSemiMarkovKernel Q) (i : S) :
    hQ.stepKernel i =
      Measure.sum fun j : S ↦ (hQ.sojournMeasure j i).prod (Measure.dirac j) := by rfl

/-- `hQ.stepKernel` is a Markov kernel: from every state `i`, total transition mass is `1`. -/
instance instIsMarkovKernelStepKernel (hQ : IsSemiMarkovKernel Q) :
    IsMarkovKernel hQ.stepKernel where
  isProbabilityMeasure i :=
    { measure_univ := by
        rw [hQ.stepKernel_def, Measure.sum_apply _ MeasurableSet.univ]
        have hprod : ∀ j : S,
            ((hQ.sojournMeasure j i).prod (Measure.dirac j)) Set.univ =
              ENNReal.ofReal (hQ.limitProb j i) := fun j ↦ by
          rw [← univ_prod_univ, Measure.prod_prod, hQ.sojournMeasure_univ,
            Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
        simp_rw [hprod]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hQ.limitProb_nonneg j i)
          (hQ.summable_limitProb i), hQ.tsum_limitProb, ENNReal.ofReal_one] }

theorem stepKernel_prod_singleton (hQ : IsSemiMarkovKernel Q) (i j : S)
    {A : Set ℝ≥0} (hA : MeasurableSet A) :
    hQ.stepKernel i (A ×ˢ {j}) = hQ.sojournMeasure j i A := by
  classical
  rw [hQ.stepKernel_def, Measure.sum_apply _ (hA.prod (measurableSet_singleton j))]
  have hterm : ∀ k : S, ((hQ.sojournMeasure k i).prod (Measure.dirac k)) (A ×ˢ {j}) =
      if k = j then hQ.sojournMeasure j i A else 0 := fun k ↦ by
    rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton j)]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  simp_rw [hterm, tsum_ite_eq]

@[simp, grind =] theorem stepKernel_Iic_prod_singleton (hQ : IsSemiMarkovKernel Q) (i j : S)
    (t : ℝ≥0) : hQ.stepKernel i (Set.Iic t ×ˢ {j}) = ENNReal.ofReal (Q t j i) := by
  rw [hQ.stepKernel_prod_singleton i j measurableSet_Iic, hQ.sojournMeasure_Iic]

@[simp, grind =] theorem stepKernel_singleton_zero_fst (hQ : IsSemiMarkovKernel Q) (i : S) :
    hQ.stepKernel i ({0} ×ˢ Set.univ) = 0 := by
  rw [hQ.stepKernel_def,
    Measure.sum_apply _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
  simp [Measure.prod_prod]

theorem stepKernel_Ioi_prod_univ (hQ : IsSemiMarkovKernel Q) (i : S) (t : ℝ≥0) :
    hQ.stepKernel i (Set.Ioi t ×ˢ Set.univ) = ENNReal.ofReal (1 - ∑' j : S, Q t j i) := by
  have hIic : hQ.stepKernel i (Set.Iic t ×ˢ Set.univ) = ENNReal.ofReal (∑' j : S, Q t j i) := by
    rw [hQ.stepKernel_def, Measure.sum_apply _ (measurableSet_Iic.prod MeasurableSet.univ)]
    have hterm : ∀ j : S,
        ((hQ.sojournMeasure j i).prod (Measure.dirac j)) (Set.Iic t ×ˢ Set.univ) =
          ENNReal.ofReal (Q t j i) := fun j ↦ by
      rw [Measure.prod_prod, hQ.sojournMeasure_Iic, Measure.dirac_apply' _ MeasurableSet.univ,
        indicator_univ, Pi.one_apply, mul_one]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hQ.nonneg t j i) (hQ.summable t i)).symm
  have hcompl : (Set.Ioi t ×ˢ (Set.univ : Set S)) = (Set.Iic t ×ˢ Set.univ)ᶜ := by ext ⟨u, k⟩; simp
  rw [hcompl, measure_compl (measurableSet_Iic.prod MeasurableSet.univ) (measure_ne_top _ _),
    measure_univ, hIic, ENNReal.ofReal_sub _ (tsum_nonneg fun j ↦ hQ.nonneg t j i),
    ENNReal.ofReal_one]

end IsSemiMarkovKernel

private lemma integrable_stepKernel_exp_neg_mul {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    {β : ℝ} (hβ : 0 ≤ β) (i : S) :
    Integrable (fun tj : ℝ≥0 × S ↦ Real.exp (-β * (tj.1 : ℝ))) (hQ.stepKernel i) := by
  refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun tj ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) tj.1.coe_nonneg

/-- Integrating `e^{-β T}` against `hQ.stepKernel i` yields `∑' j, semiMarkovLaplace hQ β j i`. -/
theorem integral_stepKernel_exp_eq_tsum_semiMarkovLaplace
    {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q) {β : ℝ} (hβ : 0 ≤ β) (i : S) :
    ∫ tj, Real.exp (-β * (tj.1 : ℝ)) ∂(hQ.stepKernel i) = ∑' j, semiMarkovLaplace hQ β j i := by
  have hmeas : Measurable (fun tj : ℝ≥0 × S ↦ ENNReal.ofReal (Real.exp (-β * (tj.1 : ℝ)))) := by
    fun_prop
  have hlhs : ENNReal.ofReal (∫ tj, Real.exp (-β * (tj.1 : ℝ)) ∂(hQ.stepKernel i)) =
      ∫⁻ tj, ENNReal.ofReal (Real.exp (-β * (tj.1 : ℝ))) ∂(hQ.stepKernel i) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_stepKernel_exp_neg_mul hQ hβ i)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [hQ.stepKernel_def, lintegral_sum_measure] at hlhs
  have hterm : ∀ j : S, ∫⁻ tj, ENNReal.ofReal (Real.exp (-β * (tj.1 : ℝ)))
        ∂((hQ.sojournMeasure j i).prod (Measure.dirac j)) =
      ENNReal.ofReal (semiMarkovLaplace hQ β j i) := fun j ↦ by
    rw [lintegral_prod _ hmeas.aemeasurable]; simp only [lintegral_dirac]
    rw [semiMarkovLaplace_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_mul_coe hβ) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  simp_rw [hterm] at hlhs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ semiMarkovLaplace_nonneg hQ β j i)
    (summable_semiMarkovLaplace hQ hβ i)] at hlhs
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (tsum_nonneg fun j ↦ semiMarkovLaplace_nonneg hQ β j i)).mp hlhs

/-- **Fubini survival identity**: integrating `(1 - e^{-β T}) / β` against `hQ.stepKernel i`
equals `semiMarkovSurvivalIntegral Q β i`. -/
theorem integral_stepKernel_one_sub_exp_div_eq_semiMarkovSurvivalIntegral
    {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q) {β : ℝ} (hβ : 0 < β) (i : S) :
    ∫ tj, (1 - Real.exp (-β * (tj.1 : ℝ))) / β ∂(hQ.stepKernel i) =
      semiMarkovSurvivalIntegral Q β i := by
  let μ₁ : Measure ℝ≥0 := (hQ.stepKernel i).map Prod.fst
  have hton := lintegral_one_sub_exp_div_eq_lintegral_Ioi μ₁ hβ
  have hint_t : Integrable (fun t : ℝ≥0 ↦ (1 - Real.exp (-β * (t : ℝ))) / β) μ₁ :=
    ((integrable_const (1 : ℝ)).sub (integrable_exp_neg_mul_coe hβ.le)).div_const β
  rw [integral_map measurable_fst.aemeasurable hint_t.aestronglyMeasurable] at hton
  have hioi : ∀ t : ℝ≥0, μ₁ (Set.Ioi t) = ENNReal.ofReal (1 - ∑' j : S, Q t j i) := fun t ↦ by
    rw [Measure.map_apply measurable_fst measurableSet_Ioi]
    have hpre : Prod.fst ⁻¹' Set.Ioi t = Set.Ioi t ×ˢ (Set.univ : Set S) := by ext; simp
    rw [hpre, hQ.stepKernel_Ioi_prod_univ]
  have hrhs : ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-β * s)) * μ₁ (Set.Ioi s.toNNReal) =
      ENNReal.ofReal (semiMarkovSurvivalIntegral Q β i) := by
    simp_rw [hioi, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; rw [semiMarkovSurvivalIntegral_def]
    exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_semiMarkovSurvival hQ hβ i) <|
      Eventually.of_forall fun s ↦
        mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hQ.tsum_le_one s.toNNReal i))).symm
  rw [hrhs] at hton
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun tj ↦ ?_) ?_).mp hton
  · exact div_nonneg (sub_nonneg.mpr <| Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) tj.1.coe_nonneg) hβ.le
  · exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hQ.tsum_le_one s.toNNReal i))

/-- **Laplace--survival identity**: `semiMarkovSurvivalIntegral Q β i` equals
`(1 - ∑' j, semiMarkovLaplace hQ β j i) / β` for every `0 < β`. -/
theorem semiMarkovSurvivalIntegral_eq_one_sub_tsum_div
    {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q) {β : ℝ} (hβ : 0 < β) (i : S) :
    semiMarkovSurvivalIntegral Q β i = (1 - ∑' j, semiMarkovLaplace hQ β j i) / β := by
  rw [← integral_stepKernel_one_sub_exp_div_eq_semiMarkovSurvivalIntegral hQ hβ i, integral_div,
    integral_sub (integrable_const _) (integrable_stepKernel_exp_neg_mul hQ hβ.le i),
    integral_const, smul_eq_mul, mul_one, probReal_univ,
    integral_stepKernel_exp_eq_tsum_semiMarkovLaplace hQ hβ.le i]

end DiscreteStepKernel

end StepKernelAndLaplace

/-! ### 4. Kitaev trajectory space, canonical filtration, and continuous-time state process -/

section TrajectorySpace

/-- Coordinate spaces for the Kitaev semi-Markov trajectory construction: the initial state `S` at
index `0`, and sojourn-state pairs `ℝ≥0 × S` at positive indices `n + 1`. -/
@[expose, reducible] def SemiMarkovCoord (S : Type*) : ℕ → Type _
  | 0 => S
  | _ + 1 => ℝ≥0 × S

/-- Canonical measurable-space structure on `SemiMarkovCoord S n`. -/
@[reducible] instance instMeasurableSpaceSemiMarkovCoord {S : Type*}
    [MeasurableSpace S] : ∀ n : ℕ, MeasurableSpace (SemiMarkovCoord S n)
  | 0 => ‹MeasurableSpace S›
  | _ + 1 => inferInstanceAs (MeasurableSpace (ℝ≥0 × S))

/-- Measurable singletons on `SemiMarkovCoord S n` whenever `S` has measurable singletons. -/
instance instMeasurableSingletonClassSemiMarkovCoord {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] : ∀ n : ℕ, MeasurableSingletonClass (SemiMarkovCoord S n)
  | 0 => ‹MeasurableSingletonClass S›
  | _ + 1 => inferInstanceAs (MeasurableSingletonClass (ℝ≥0 × S))

/-- Infinite semi-Markov sample path `(X_0, (T_1, X_1), (T_2, X_2), ...)`. -/
abbrev SemiMarkovPath (S : Type*) : Type _ := ∀ n : ℕ, SemiMarkovCoord S n

/-- Finite semi-Markov history `(X_0, (T_1, X_1), ..., (T_n, X_n))` through step `n`. -/
abbrev SemiMarkovHist (S : Type*) (n : ℕ) : Type _ := ∀ k : Finset.Iic n, SemiMarkovCoord S k

section Observables

variable {S : Type*}

/-- Embedded state `X_n(ω)` at the `n`-th jump epoch of a semi-Markov path. -/
@[expose] def semiMarkovState : ℕ → SemiMarkovPath S → S
  | 0, ω => ω 0
  | n + 1, ω => (ω (n + 1)).2
@[simp, grind =] theorem semiMarkovState_zero (ω : SemiMarkovPath S) :
    semiMarkovState 0 ω = ω 0 := by rfl
@[simp, grind =] theorem semiMarkovState_succ (n : ℕ) (ω : SemiMarkovPath S) :
    semiMarkovState (n + 1) ω = (ω (n + 1)).2 := by rfl

/-- The `n`-th sojourn time `T_n(ω)` (`0` at index `0`, and `(ω (n + 1)).1` at `n + 1`). -/
@[expose] def semiMarkovSojourn : ℕ → SemiMarkovPath S → ℝ≥0
  | 0, _ => 0
  | n + 1, ω => (ω (n + 1)).1
@[simp, grind =] theorem semiMarkovSojourn_zero (ω : SemiMarkovPath S) :
    semiMarkovSojourn 0 ω = 0 := by rfl
@[simp, grind =] theorem semiMarkovSojourn_succ (n : ℕ) (ω : SemiMarkovPath S) :
    semiMarkovSojourn (n + 1) ω = (ω (n + 1)).1 := by rfl

/-- Cumulative jump epoch `S_n(ω) = ∑_{k=0}^n T_k(ω)` on a semi-Markov trajectory. -/
def semiMarkovJumpEpoch (n : ℕ) (ω : SemiMarkovPath S) : ℝ≥0 :=
  ∑ k ∈ Finset.range (n + 1), semiMarkovSojourn k ω
theorem semiMarkovJumpEpoch_def (n : ℕ) (ω : SemiMarkovPath S) :
    semiMarkovJumpEpoch n ω = ∑ k ∈ Finset.range (n + 1), semiMarkovSojourn k ω := by rfl
@[simp, grind =] theorem semiMarkovJumpEpoch_zero (ω : SemiMarkovPath S) :
    semiMarkovJumpEpoch 0 ω = 0 := by simp [semiMarkovJumpEpoch_def]
theorem semiMarkovJumpEpoch_succ (n : ℕ) (ω : SemiMarkovPath S) :
    semiMarkovJumpEpoch (n + 1) ω = semiMarkovJumpEpoch n ω + semiMarkovSojourn (n + 1) ω := by
  rw [semiMarkovJumpEpoch_def, Finset.sum_range_succ, ← semiMarkovJumpEpoch_def]
theorem monotone_semiMarkovJumpEpoch (ω : SemiMarkovPath S) :
    Monotone (fun n : ℕ ↦ semiMarkovJumpEpoch n ω) :=
  monotone_nat_of_le_succ fun n ↦ by rw [semiMarkovJumpEpoch_succ]; exact le_self_add

/-- Terminal embedded state `X_n` recorded by a finite semi-Markov history of length `n`. -/
@[expose] def semiMarkovHistLastState : {n : ℕ} → SemiMarkovHist S n → S
  | 0, h => h ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  | n + 1, h => (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).2
@[simp, grind =] theorem semiMarkovHistLastState_zero (h : SemiMarkovHist S 0) :
    semiMarkovHistLastState h = h ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := by rfl
@[simp, grind =] theorem semiMarkovHistLastState_succ (n : ℕ) (h : SemiMarkovHist S (n + 1)) :
    semiMarkovHistLastState h = (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).2 := by rfl

/-- Restriction of a semi-Markov trajectory `ω` to its prefix history through index `n`. -/
@[expose] def semiMarkovHistory (n : ℕ) (ω : SemiMarkovPath S) : SemiMarkovHist S n :=
  Preorder.frestrictLe n ω
theorem semiMarkovHistory_def (n : ℕ) (ω : SemiMarkovPath S) :
    semiMarkovHistory n ω = Preorder.frestrictLe n ω := by rfl
@[simp, grind =] theorem semiMarkovHistory_apply (n : ℕ) (ω : SemiMarkovPath S) (k : Finset.Iic n) :
    semiMarkovHistory n ω k = ω k := by rfl
@[simp, grind =] theorem semiMarkovHistLastState_history (n : ℕ) (ω : SemiMarkovPath S) :
    semiMarkovHistLastState (semiMarkovHistory n ω) = semiMarkovState n ω := by cases n <;> rfl

/-- Every finite history `h : SemiMarkovHist S n` extends to an infinite trajectory
`ω : SemiMarkovPath S` by repeating `(0, X_0)` after step `n`. -/
theorem surjective_semiMarkovHistory (n : ℕ) :
    Function.Surjective (semiMarkovHistory (S := S) n) := fun h ↦
  ⟨_root_.iterateInduction h (fun _ _ ↦ (0, h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩)),
    _root_.frestrictLe_iterateInduction h _⟩

/-- At most one jump interval `[S_n(ω), S_{n+1}(ω))` contains a given time `t`. -/
theorem eq_of_mem_Ico_semiMarkovJumpEpoch {ω : SemiMarkovPath S} {t : ℝ≥0} {m n : ℕ}
    (hm : t ∈ Set.Ico (semiMarkovJumpEpoch m ω) (semiMarkovJumpEpoch (m + 1) ω))
    (hn : t ∈ Set.Ico (semiMarkovJumpEpoch n ω) (semiMarkovJumpEpoch (n + 1) ω)) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact ((lt_of_lt_of_le hm.2
      ((monotone_semiMarkovJumpEpoch ω (Nat.succ_le_of_lt hlt)).trans hn.1)).false).elim
  · rfl
  · exact ((lt_of_lt_of_le hn.2
      ((monotone_semiMarkovJumpEpoch ω (Nat.succ_le_of_lt hgt)).trans hm.1)).false).elim

/-- Continuous-time semi-Markov state `X(t)(ω)`, equal to `X_n(ω)` when `t` lies in the `n`-th
sojourn interval `[S_n(ω), S_{n+1}(ω))` and defaulting to `X_0(ω)` otherwise. -/
def semiMarkovContinuousState (ω : SemiMarkovPath S) (t : ℝ≥0) : S :=
  have := Classical.propDecidable
    (∃ n : ℕ, semiMarkovJumpEpoch n ω ≤ t ∧ t < semiMarkovJumpEpoch (n + 1) ω)
  if h : ∃ n : ℕ, semiMarkovJumpEpoch n ω ≤ t ∧ t < semiMarkovJumpEpoch (n + 1) ω then
    semiMarkovState h.choose ω
  else
    semiMarkovState 0 ω

theorem semiMarkovContinuousState_def (ω : SemiMarkovPath S) (t : ℝ≥0) :
    semiMarkovContinuousState ω t =
      (have := Classical.propDecidable
        (∃ n : ℕ, semiMarkovJumpEpoch n ω ≤ t ∧ t < semiMarkovJumpEpoch (n + 1) ω)
      if h : ∃ n : ℕ, semiMarkovJumpEpoch n ω ≤ t ∧ t < semiMarkovJumpEpoch (n + 1) ω then
        semiMarkovState h.choose ω
      else
        semiMarkovState 0 ω) := by rfl

/-- When `t ∈ [S_n(ω), S_{n+1}(ω))`, `semiMarkovContinuousState ω t = semiMarkovState n ω`. -/
theorem semiMarkovContinuousState_eq_of_mem_Ico (ω : SemiMarkovPath S) {n : ℕ} {t : ℝ≥0}
    (ht : t ∈ Set.Ico (semiMarkovJumpEpoch n ω) (semiMarkovJumpEpoch (n + 1) ω)) :
    semiMarkovContinuousState ω t = semiMarkovState n ω := by
  classical
  have hex : ∃ k : ℕ, semiMarkovJumpEpoch k ω ≤ t ∧ t < semiMarkovJumpEpoch (k + 1) ω :=
    ⟨n, ht.1, ht.2⟩
  rw [semiMarkovContinuousState_def, dite_eq_left hex,
    eq_of_mem_Ico_semiMarkovJumpEpoch ⟨hex.choose_spec.1, hex.choose_spec.2⟩ ht]

theorem semiMarkovContinuousState_eq_of_not_exists (ω : SemiMarkovPath S) {t : ℝ≥0}
    (ht : ¬ ∃ n : ℕ, semiMarkovJumpEpoch n ω ≤ t ∧ t < semiMarkovJumpEpoch (n + 1) ω) :
    semiMarkovContinuousState ω t = semiMarkovState 0 ω := by
  classical
  rw [semiMarkovContinuousState_def, dite_eq_right ht]

private def histSojourn {n : ℕ} (h : SemiMarkovHist S n) (k : ℕ) : ℝ≥0 :=
  if hk : k ≤ n then
    match k, hk with
    | 0, _ => 0
    | m + 1, hm => (h ⟨m + 1, Finset.mem_Iic.mpr hm⟩).1
  else 0

private def histJumpEpoch {n : ℕ} (h : SemiMarkovHist S n) : ℝ≥0 :=
  ∑ k ∈ Finset.range (n + 1), histSojourn h k

private lemma histJumpEpoch_history (n : ℕ) (ω : SemiMarkovPath S) :
    histJumpEpoch (semiMarkovHistory n ω) = semiMarkovJumpEpoch n ω := by
  unfold histJumpEpoch semiMarkovJumpEpoch
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  unfold histSojourn
  rw [dite_eq_left hkn]; cases k <;> rfl

end Observables

section MeasurabilityAndFiltration

/-- Canonical natural filtration on `SemiMarkovPath S` generated by finite coordinate prefixes. -/
def semiMarkovFiltration (S : Type*) [MeasurableSpace S] :
    Filtration ℕ (inferInstance : MeasurableSpace (SemiMarkovPath S)) :=
  Filtration.piLE

variable {S : Type*} [MeasurableSpace S]

theorem semiMarkovFiltration_def : semiMarkovFiltration S = Filtration.piLE := by rfl

@[fun_prop] theorem measurable_semiMarkovState (n : ℕ) :
    Measurable (semiMarkovState (S := S) n) := by
  cases n with
  | zero => exact measurable_pi_apply 0
  | succ m => exact measurable_snd.comp (measurable_pi_apply (m + 1))
@[fun_prop] theorem measurable_semiMarkovSojourn (n : ℕ) :
    Measurable (semiMarkovSojourn (S := S) n) := by
  cases n with
  | zero => exact measurable_const
  | succ m => exact measurable_fst.comp (measurable_pi_apply (m + 1))
@[fun_prop] theorem measurable_semiMarkovJumpEpoch (n : ℕ) :
    Measurable (semiMarkovJumpEpoch (S := S) n) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_semiMarkovSojourn k
@[fun_prop] theorem measurable_semiMarkovHistLastState {n : ℕ} :
    Measurable (semiMarkovHistLastState (S := S) (n := n)) := by
  cases n with
  | zero => exact measurable_pi_apply _
  | succ _ => exact measurable_snd.comp (measurable_pi_apply _)
@[fun_prop] theorem measurable_semiMarkovHistory (n : ℕ) :
    Measurable (semiMarkovHistory (S := S) n) := measurable_frestrictLe n

private lemma measurable_histJumpEpoch (n : ℕ) :
    Measurable (histJumpEpoch (S := S) (n := n)) := by
  unfold histJumpEpoch
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  unfold histSojourn
  split_ifs with hkn
  · cases k with
    | zero => exact measurable_const
    | succ _ => exact measurable_fst.comp (measurable_pi_apply _)
  · exact measurable_const

private lemma integrable_exp_neg_jumpEpoch {μ : Measure (SemiMarkovPath S)} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    Integrable (fun ω : SemiMarkovPath S ↦ Real.exp (-β * (semiMarkovJumpEpoch n ω : ℝ))) μ := by
  refine Integrable.of_bound (Real.continuous_exp.measurable.comp (measurable_const.mul
    (measurable_coe_nnreal_real.comp (measurable_semiMarkovJumpEpoch n)))).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (semiMarkovJumpEpoch n ω).coe_nonneg

private lemma measurableSet_tendsto_jumpEpoch_atTop : MeasurableSet
    {ω : SemiMarkovPath S | Tendsto (fun n : ℕ ↦ (semiMarkovJumpEpoch n ω : ℝ)) atTop atTop} := by
  have heq : {ω : SemiMarkovPath S |
        Tendsto (fun n : ℕ ↦ (semiMarkovJumpEpoch n ω : ℝ)) atTop atTop} =
      ⋂ M : ℕ, ⋃ n : ℕ, {ω | (M : ℝ) ≤ (semiMarkovJumpEpoch n ω : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun ht M ↦ ((tendsto_atTop.mp ht) (M : ℝ)).exists, fun hall ↦ tendsto_atTop.mpr ?_⟩
    intro b; obtain ⟨M, hM⟩ := exists_nat_ge b; obtain ⟨n, hn⟩ := hall M
    exact eventually_atTop.mpr ⟨n, fun m hm ↦
      (hM.trans hn).trans (NNReal.coe_le_coe.mpr (monotone_semiMarkovJumpEpoch ω hm))⟩
  rw [heq]; exact MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun n ↦
    measurableSet_le measurable_const
      (measurable_coe_nnreal_real.comp (measurable_semiMarkovJumpEpoch n))

/-- The prefix history process `n ↦ semiMarkovHistory n` is adapted to `semiMarkovFiltration S`. -/
theorem adapted_semiMarkovHistory :
    Adapted (semiMarkovFiltration S) (semiMarkovHistory (S := S)) := fun n ↦ by
  rw [semiMarkovFiltration_def, Filtration.piLE_eq_comap_frestrictLe]; exact comap_measurable _

/-- The embedded state process `n ↦ semiMarkovState n` is adapted to `semiMarkovFiltration S`. -/
theorem adapted_semiMarkovState :
    Adapted (semiMarkovFiltration S) (semiMarkovState (S := S)) := fun n ↦ by
  have heq : semiMarkovState (S := S) n = semiMarkovHistLastState ∘ semiMarkovHistory n := by
    ext ω; exact (semiMarkovHistLastState_history n ω).symm
  rw [heq]; exact measurable_semiMarkovHistLastState.comp (adapted_semiMarkovHistory n)

/-- The sojourn process `n ↦ semiMarkovSojourn n` is adapted to `semiMarkovFiltration S`. -/
theorem adapted_semiMarkovSojourn :
    Adapted (semiMarkovFiltration S) (semiMarkovSojourn (S := S)) := fun n ↦ by
  cases n with
  | zero => exact measurable_const
  | succ m =>
    have hm_last : Measurable (fun h : SemiMarkovHist S (m + 1) ↦
        (h ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩).1) := measurable_fst.comp (measurable_pi_apply _)
    exact hm_last.comp (adapted_semiMarkovHistory (m + 1))

/-- The jump-epoch process `n ↦ semiMarkovJumpEpoch n` is adapted to `semiMarkovFiltration S`. -/
theorem adapted_semiMarkovJumpEpoch :
    Adapted (semiMarkovFiltration S) (semiMarkovJumpEpoch (S := S)) := fun n ↦
  Finset.measurable_sum (Finset.range (n + 1)) fun _ hk ↦
    adapted_semiMarkovSojourn.measurable_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Joint measurability of `(ω, t) ↦ semiMarkovContinuousState ω t` on `SemiMarkovPath S × ℝ≥0`. -/
@[fun_prop] theorem measurable_semiMarkovContinuousState :
    Measurable (fun p : SemiMarkovPath S × ℝ≥0 ↦ semiMarkovContinuousState p.1 p.2) := by
  let E : ℕ → Set (SemiMarkovPath S × ℝ≥0) := fun n ↦
    {p | semiMarkovJumpEpoch n p.1 ≤ p.2 ∧ p.2 < semiMarkovJumpEpoch (n + 1) p.1}
  have hE : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
    (measurableSet_le ((measurable_semiMarkovJumpEpoch n).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd
        ((measurable_semiMarkovJumpEpoch (n + 1)).comp measurable_fst))
  intro B hB
  have hpre : (fun p : SemiMarkovPath S × ℝ≥0 ↦ semiMarkovContinuousState p.1 p.2) ⁻¹' B =
      (⋃ n : ℕ, E n ∩ {p | semiMarkovState n p.1 ∈ B}) ∪
        ((⋃ n : ℕ, E n)ᶜ ∩ {p | semiMarkovState 0 p.1 ∈ B}) := by
    ext ⟨ω, t⟩; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
    by_cases hex : ∃ n : ℕ, (ω, t) ∈ E n
    · rcases hex with ⟨n, hn⟩; rw [semiMarkovContinuousState_eq_of_mem_Ico ω ⟨hn.1, hn.2⟩]
      refine ⟨fun hst ↦ Or.inl ⟨n, hn, hst⟩, fun h ↦ h.elim ?_ fun ⟨hno, _⟩ ↦ (hno n hn).elim⟩
      rintro ⟨m, hm, hst⟩; rwa [← eq_of_mem_Ico_semiMarkovJumpEpoch ⟨hm.1, hm.2⟩ ⟨hn.1, hn.2⟩]
    · rw [semiMarkovContinuousState_eq_of_not_exists ω hex]
      exact ⟨fun hst ↦ Or.inr ⟨fun n hn ↦ hex ⟨n, hn⟩, hst⟩,
        fun h ↦ h.elim (fun ⟨m, hm, _⟩ ↦ (hex ⟨m, hm⟩).elim) And.right⟩
  rw [hpre]
  exact (MeasurableSet.iUnion fun n ↦ (hE n).inter (((measurable_semiMarkovState n).comp
    measurable_fst) hB)).union ((MeasurableSet.iUnion hE).compl.inter
      (((measurable_semiMarkovState 0).comp measurable_fst) hB))

end MeasurabilityAndFiltration

end TrajectorySpace

/-! ### 5. Ionescu--Tulcea trajectory law, conditional step laws, and non-explosion -/

section TrajectoryLawAndNonExplosion

section RegularPredicate

variable {S : Type*}

/-- Uniform positive-sojourn regularity of a semi-Markov kernel: there exist `δ > 0` and `ε > 0`
such that `∑' j, Q δ j i ≤ 1 - ε` uniformly in the starting state `i`. -/
def IsRegularSemiMarkovKernel (Q : ℝ≥0 → S → S → ℝ) : Prop :=
  ∃ δ : ℝ≥0, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i : S, ∑' j : S, Q δ j i ≤ 1 - ε
theorem isRegularSemiMarkovKernel_def (Q : ℝ≥0 → S → S → ℝ) :
    IsRegularSemiMarkovKernel Q =
      (∃ δ : ℝ≥0, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i : S, ∑' j : S, Q δ j i ≤ 1 - ε) := by rfl
@[grind =] theorem isRegularSemiMarkovKernel_iff (Q : ℝ≥0 → S → S → ℝ) :
    IsRegularSemiMarkovKernel Q ↔
      ∃ δ : ℝ≥0, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i : S, ∑' j : S, Q δ j i ≤ 1 - ε := by exact Iff.rfl

/-- Characterization of `IsRegularSemiMarkovKernel` with a positive real threshold `δ : ℝ`. -/
theorem isRegularSemiMarkovKernel_iff_exists_real (Q : ℝ≥0 → S → S → ℝ) :
    IsRegularSemiMarkovKernel Q ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i : S, ∑' j : S, Q δ.toNNReal j i ≤ 1 - ε :=
  ⟨fun ⟨δ, hδ, ε, hε, hle⟩ ↦ ⟨(δ : ℝ), NNReal.coe_pos.mpr hδ, ε, hε, by simpa using hle⟩,
    fun ⟨δ, hδ, ε, hε, hle⟩ ↦ ⟨δ.toNNReal, Real.toNNReal_pos.mpr hδ, ε, hε, hle⟩⟩

/-- Strict contraction `< 1` of `1 - ε + ε * e^{-β δ}` for `0 < δ`, `0 < ε`, and `0 < β`. -/
theorem semiMarkovContraction_lt_one {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    {β : ℝ} (hβ : 0 < β) : 1 - ε + ε * Real.exp (-β * (δ : ℝ)) < 1 := by
  have hexp : Real.exp (-β * (δ : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (NNReal.coe_pos.mpr hδ))
  nlinarith

/-- Positivity of `1 - ε + ε * e^{-β δ}` when `0 < ε ≤ 1`. -/
theorem semiMarkovContraction_pos_of_le_one (δ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (β : ℝ) : 0 < 1 - ε + ε * Real.exp (-β * (δ : ℝ)) := by
  have hexp : 0 < Real.exp (-β * (δ : ℝ)) := Real.exp_pos _; nlinarith

/-- Positivity of `1 - ε + ε * e^{-β δ}` on any nonempty state space satisfying
`∀ i, ∑' j, Q δ j i ≤ 1 - ε`. -/
theorem semiMarkovContraction_pos [Nonempty S] {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    {δ : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hreg : ∀ i : S, ∑' j : S, Q δ j i ≤ 1 - ε) (β : ℝ) :
    0 < 1 - ε + ε * Real.exp (-β * (δ : ℝ)) := by
  obtain ⟨i₀⟩ := ‹Nonempty S›
  have h0 : 0 ≤ ∑' j : S, Q δ j i₀ := tsum_nonneg fun j ↦ hQ.nonneg δ j i₀
  exact semiMarkovContraction_pos_of_le_one δ hε (by linarith [hreg i₀]) β

end RegularPredicate

section TulceaAndContraction

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]

namespace IsSemiMarkovKernel

variable {Q : ℝ≥0 → S → S → ℝ}

/-- History-indexed transition kernel family feeding `Kernel.trajMeasure`, depending on the finite
history only through `semiMarkovHistLastState`. -/
def trajKernelFamily (hQ : IsSemiMarkovKernel Q) (n : ℕ) :
    Kernel (SemiMarkovHist S n) (SemiMarkovCoord S (n + 1)) :=
  hQ.stepKernel.comap semiMarkovHistLastState measurable_semiMarkovHistLastState
theorem trajKernelFamily_def (hQ : IsSemiMarkovKernel Q) (n : ℕ) :
    hQ.trajKernelFamily n =
      hQ.stepKernel.comap semiMarkovHistLastState measurable_semiMarkovHistLastState := by rfl
@[grind =] theorem trajKernelFamily_apply (hQ : IsSemiMarkovKernel Q) (n : ℕ)
    (h : SemiMarkovHist S n) :
    hQ.trajKernelFamily n h = hQ.stepKernel (semiMarkovHistLastState h) := by rfl
/-- Each `hQ.trajKernelFamily n` is a Markov kernel. -/
instance instIsMarkovKernelTrajKernelFamily (hQ : IsSemiMarkovKernel Q) (n : ℕ) :
    IsMarkovKernel (hQ.trajKernelFamily n) := by rw [trajKernelFamily_def]; infer_instance

/-- Ionescu--Tulcea probability law `ℙ_i` on `SemiMarkovPath S` started at state `i`. -/
def trajLaw (hQ : IsSemiMarkovKernel Q) (i : S) : Measure (SemiMarkovPath S) :=
  Kernel.trajMeasure (Measure.dirac i) hQ.trajKernelFamily
theorem trajLaw_def (hQ : IsSemiMarkovKernel Q) (i : S) :
    hQ.trajLaw i = Kernel.trajMeasure (Measure.dirac i) hQ.trajKernelFamily := by rfl
/-- `hQ.trajLaw i` is a probability measure on `SemiMarkovPath S`. -/
instance instIsProbabilityMeasureTrajLaw (hQ : IsSemiMarkovKernel Q) (i : S) :
    IsProbabilityMeasure (hQ.trajLaw i) := by rw [trajLaw_def]; infer_instance

/-- Under `hQ.trajLaw i`, the initial state `semiMarkovState 0` has law `Measure.dirac i`. -/
@[simp, grind =] theorem map_semiMarkovState_zero_trajLaw (hQ : IsSemiMarkovKernel Q) (i : S) :
    (hQ.trajLaw i).map (semiMarkovState 0) = Measure.dirac i := by
  have hhist : (hQ.trajLaw i).map (Preorder.frestrictLe 0) =
      (Measure.dirac i).map
        (MeasurableEquiv.piUnique fun k : Finset.Iic 0 ↦ SemiMarkovCoord S k).symm := by
    rw [trajLaw_def, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hcomp : semiMarkovState (S := S) 0 =
      semiMarkovHistLastState ∘ Preorder.frestrictLe 0 := by rfl
  rw [hcomp, ← Measure.map_map measurable_semiMarkovHistLastState (measurable_frestrictLe 0),
    hhist, Measure.map_map measurable_semiMarkovHistLastState
      (MeasurableEquiv.piUnique _).symm.measurable,
    Measure.map_dirac' (measurable_semiMarkovHistLastState.comp
      (MeasurableEquiv.piUnique _).symm.measurable)]
  rfl

/-- Initial condition of `hQ.trajLaw i`: `T_0 = 0` and `X_0 = i` with probability `1`. -/
theorem trajLaw_sojourn_zero_and_state_zero (hQ : IsSemiMarkovKernel Q) (i : S) :
    hQ.trajLaw i {ω | semiMarkovSojourn 0 ω = 0 ∧ semiMarkovState 0 ω = i} = 1 := by
  have hset : {ω : SemiMarkovPath S | semiMarkovSojourn 0 ω = 0 ∧ semiMarkovState 0 ω = i} =
      semiMarkovState 0 ⁻¹' {i} := by ext; simp
  rw [hset, ← Measure.map_apply (measurable_semiMarkovState 0) (measurableSet_singleton i),
    hQ.map_semiMarkovState_zero_trajLaw, Measure.dirac_apply' _ (measurableSet_singleton i),
    indicator_of_mem (mem_singleton i), Pi.one_apply]

/-- Joint law of `(H_n, (T_{n+1}, X_{n+1}))` under `hQ.trajLaw i` as a composition-product. -/
theorem map_history_succ_trajLaw (hQ : IsSemiMarkovKernel Q) (i : S) (n : ℕ) :
    (hQ.trajLaw i).map (fun ω ↦ (semiMarkovHistory n ω, ω (n + 1))) =
      (hQ.trajLaw i).map (semiMarkovHistory n) ⊗ₘ hQ.trajKernelFamily n := by
  rw [trajLaw_def]
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm

/-- Cylinder transition law for `(T_{n+1} ≤ t, X_{n+1} = j)` over a measurable prefix event `A`. -/
theorem trajLaw_history_inter_sojourn_le_state_eq (hQ : IsSemiMarkovKernel Q) (i : S) (n : ℕ)
    {A : Set (SemiMarkovHist S n)} (hA : MeasurableSet A) (t : ℝ≥0) (j : S) :
    hQ.trajLaw i
        {ω | semiMarkovHistory n ω ∈ A ∧
          semiMarkovSojourn (n + 1) ω ≤ t ∧ semiMarkovState (n + 1) ω = j} =
      ∫⁻ h in A, ENNReal.ofReal (Q t j (semiMarkovHistLastState h))
        ∂((hQ.trajLaw i).map (semiMarkovHistory n)) := by
  have hproj : Measurable (fun ω : SemiMarkovPath S ↦ (semiMarkovHistory n ω, ω (n + 1))) :=
    (measurable_semiMarkovHistory n).prodMk (measurable_pi_apply (n + 1))
  have hset : {ω : SemiMarkovPath S | semiMarkovHistory n ω ∈ A ∧
        semiMarkovSojourn (n + 1) ω ≤ t ∧ semiMarkovState (n + 1) ω = j} =
      (fun ω ↦ (semiMarkovHistory n ω, ω (n + 1))) ⁻¹' (A ×ˢ (Set.Iic t ×ˢ {j})) := by ext; simp
  rw [hset,
    ← Measure.map_apply hproj (hA.prod (measurableSet_Iic.prod (measurableSet_singleton j))),
    hQ.map_history_succ_trajLaw,
    Measure.compProd_apply_prod hA (measurableSet_Iic.prod (measurableSet_singleton j))]
  refine setLIntegral_congr_fun hA fun h _ ↦ ?_
  rw [hQ.trajKernelFamily_apply, hQ.stepKernel_Iic_prod_singleton]

/-- Elementary conditional semi-Markov transition law given a positive-probability finite history
`H_n = h_n`. -/
theorem cond_trajLaw_sojourn_le_state_eq_given_history (hQ : IsSemiMarkovKernel Q) (i : S) (n : ℕ)
    (h_n : SemiMarkovHist S n) (t : ℝ≥0) (j : S)
    (hc : hQ.trajLaw i {ω | semiMarkovHistory n ω = h_n} ≠ 0) :
    (hQ.trajLaw i)[{ω | semiMarkovSojourn (n + 1) ω ≤ t ∧ semiMarkovState (n + 1) ω = j} |
        {ω | semiMarkovHistory n ω = h_n}] =
      ENNReal.ofReal (Q t j (semiMarkovHistLastState h_n)) := by
  have hm_hist : MeasurableSet {ω : SemiMarkovPath S | semiMarkovHistory n ω = h_n} :=
    (measurable_semiMarkovHistory n) (measurableSet_singleton h_n)
  rw [cond_apply hm_hist]
  have hinter : ({ω : SemiMarkovPath S | semiMarkovHistory n ω = h_n} ∩
        {ω | semiMarkovSojourn (n + 1) ω ≤ t ∧ semiMarkovState (n + 1) ω = j}) =
      {ω | semiMarkovHistory n ω ∈ ({h_n} : Set (SemiMarkovHist S n)) ∧
        semiMarkovSojourn (n + 1) ω ≤ t ∧ semiMarkovState (n + 1) ω = j} := by ext; simp
  rw [hinter, hQ.trajLaw_history_inter_sojourn_le_state_eq i n (measurableSet_singleton h_n) t j,
    lintegral_singleton,
    Measure.map_apply (measurable_semiMarkovHistory n) (measurableSet_singleton h_n)]
  have hfin : hQ.trajLaw i {ω | semiMarkovHistory n ω = h_n} ≠ ∞ := measure_ne_top _ _
  change (hQ.trajLaw i {ω | semiMarkovHistory n ω = h_n})⁻¹ *
      (ENNReal.ofReal (Q t j (semiMarkovHistLastState h_n)) *
        hQ.trajLaw i {ω | semiMarkovHistory n ω = h_n}) = _
  rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hc hfin, one_mul]

end IsSemiMarkovKernel

/-- Uniform Laplace contraction under `∀ i, ∑' j, Q δ j i ≤ 1 - ε`: for every `0 < β`,
`∑' j, semiMarkovLaplace hQ β j i ≤ 1 - ε + ε * e^{-β δ}`. -/
theorem tsum_semiMarkovLaplace_le_contraction {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    {δ : ℝ≥0} {ε : ℝ} (hreg : ∀ i : S, ∑' j : S, Q δ j i ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) (i : S) :
    ∑' j, semiMarkovLaplace hQ β j i ≤ 1 - ε + ε * Real.exp (-β * (δ : ℝ)) := by
  have hsurv := semiMarkovSurvivalIntegral_eq_one_sub_tsum_div hQ hβ i
  rw [semiMarkovSurvivalIntegral_def] at hsurv
  have hint_ioi := integrableOn_semiMarkovSurvival hQ hβ i
  have hsub_mono : ∫ s in Set.Ioo (0 : ℝ) (δ : ℝ),
        Real.exp (-β * s) * (1 - ∑' j : S, Q s.toNNReal j i) ≤
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-β * s) * (1 - ∑' j : S, Q s.toNNReal j i) := by
    refine setIntegral_mono_set hint_ioi ?_ (Eventually.of_forall fun _ hx ↦ hx.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hQ.tsum_le_one s.toNNReal i))
  have hint_exp : IntegrableOn (fun s : ℝ ↦ Real.exp (-β * s)) (Set.Ioo 0 (δ : ℝ)) volume :=
    (Continuous.integrableOn_Ioc (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-β * s))).mono_set
      Ioo_subset_Ioc_self
  have hpt : ∫ s in Set.Ioo (0 : ℝ) (δ : ℝ), ε * Real.exp (-β * s) ≤
      ∫ s in Set.Ioo (0 : ℝ) (δ : ℝ),
        Real.exp (-β * s) * (1 - ∑' j : S, Q s.toNNReal j i) := by
    refine setIntegral_mono_on (Integrable.const_mul hint_exp ε)
      (hint_ioi.mono_set fun _ hx ↦ hx.1) measurableSet_Ioo fun s hs ↦ ?_
    have hsδ : s.toNNReal ≤ δ := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
    have htsum : ∑' j : S, Q s.toNNReal j i ≤ 1 - ε := (hQ.monotone_tsum i hsδ).trans (hreg i)
    have hexp0 : 0 ≤ Real.exp (-β * s) := (Real.exp_pos _).le
    nlinarith
  rw [integral_const_mul, integral_Ioo_exp_neg_mul hβ δ] at hpt
  have hineq : ε * ((1 - Real.exp (-β * (δ : ℝ))) / β) ≤
      (1 - ∑' j, semiMarkovLaplace hQ β j i) / β := (hpt.trans hsub_mono).trans_eq hsurv
  have hmul := mul_le_mul_of_nonneg_right hineq hβ.le
  rw [mul_assoc, div_mul_cancel₀ _ hβ.ne', div_mul_cancel₀ _ hβ.ne'] at hmul
  linarith

/-- One-step tower identity for the jump-epoch Laplace transform under `hQ.trajLaw i`. -/
theorem integral_trajLaw_exp_neg_jumpEpoch_succ {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    {β : ℝ} (hβ : 0 ≤ β) (i : S) (n : ℕ) :
    ∫ ω, Real.exp (-β * (semiMarkovJumpEpoch (n + 1) ω : ℝ)) ∂(hQ.trajLaw i) =
      ∫ ω, Real.exp (-β * (semiMarkovJumpEpoch n ω : ℝ)) *
        (∑' j, semiMarkovLaplace hQ β j (semiMarkovState n ω)) ∂(hQ.trajLaw i) := by
  let f : SemiMarkovHist S n × (ℝ≥0 × S) → ℝ := fun p ↦
    Real.exp (-β * (histJumpEpoch p.1 : ℝ)) * Real.exp (-β * (p.2.1 : ℝ))
  have hf_meas : Measurable f :=
    (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp (measurable_histJumpEpoch n))).comp
        measurable_fst)).mul (by fun_prop)
  have hf_int : Integrable f
      ((hQ.trajLaw i).map (semiMarkovHistory n) ⊗ₘ hQ.trajKernelFamily n) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    have he1 : Real.exp (-β * (histJumpEpoch p.1 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
        (histJumpEpoch p.1).coe_nonneg)
    have he2 : Real.exp (-β * (p.2.1 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) p.2.1.coe_nonneg)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le).trans (by linarith)
  have hproj : Measurable (fun ω : SemiMarkovPath S ↦ (semiMarkovHistory n ω, ω (n + 1))) :=
    (measurable_semiMarkovHistory n).prodMk (measurable_pi_apply (n + 1))
  have hlhs : ∫ ω, Real.exp (-β * (semiMarkovJumpEpoch (n + 1) ω : ℝ)) ∂(hQ.trajLaw i) =
      ∫ p, f p ∂((hQ.trajLaw i).map (semiMarkovHistory n) ⊗ₘ hQ.trajKernelFamily n) := by
    rw [← hQ.map_history_succ_trajLaw i n,
      integral_map hproj.aemeasurable
        (by rwa [hQ.map_history_succ_trajLaw i n] : Integrable f _).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp [f]
    rw [histJumpEpoch_history, semiMarkovJumpEpoch_succ, NNReal.coe_add, mul_add, Real.exp_add]
    rfl
  rw [hlhs, Measure.integral_compProd hf_int]
  have hinner : ∀ h : SemiMarkovHist S n,
      ∫ x, f (h, x) ∂(hQ.trajKernelFamily n h) =
        Real.exp (-β * (histJumpEpoch h : ℝ)) *
          (∑' j, semiMarkovLaplace hQ β j (semiMarkovHistLastState h)) := fun h ↦ by
    dsimp [f]
    rw [integral_const_mul, hQ.trajKernelFamily_apply,
      integral_stepKernel_exp_eq_tsum_semiMarkovLaplace hQ hβ]
  simp_rw [hinner]
  have hg_meas : Measurable (fun h : SemiMarkovHist S n ↦
      Real.exp (-β * (histJumpEpoch h : ℝ)) *
        (∑' j, semiMarkovLaplace hQ β j (semiMarkovHistLastState h))) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_coe_nnreal_real.comp (measurable_histJumpEpoch n)))).mul
      ((Measurable.of_discrete (f := fun k : S ↦ ∑' j, semiMarkovLaplace hQ β j k)).comp
        measurable_semiMarkovHistLastState)
  rw [integral_map (measurable_semiMarkovHistory n).aemeasurable hg_meas.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [histJumpEpoch_history, semiMarkovHistLastState_history]

/-- Inductive geometric decay of `𝔼_i[e^{-β S_n}] ≤ γ^n` under uniform positive-sojourn
regularity. -/
theorem integral_trajLaw_exp_neg_jumpEpoch_le_pow {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    {δ : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ k : S, ∑' j : S, Q δ j k ≤ 1 - ε) {β : ℝ} (hβ : 0 < β) (i : S) (n : ℕ) :
    ∫ ω, Real.exp (-β * (semiMarkovJumpEpoch n ω : ℝ)) ∂(hQ.trajLaw i) ≤
      (1 - ε + ε * Real.exp (-β * (δ : ℝ))) ^ n := by
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  have hne : Nonempty S := ⟨i⟩
  have hγ0 : 0 ≤ γ := (semiMarkovContraction_pos hQ hε hreg β).le
  induction n with
  | zero => simp
  | succ m ih =>
    rw [integral_trajLaw_exp_neg_jumpEpoch_succ hQ hβ.le i m]
    have hint_m := integrable_exp_neg_jumpEpoch (μ := hQ.trajLaw i) hβ.le m
    have hdisc : Measurable (fun ω : SemiMarkovPath S ↦
        ∑' j, semiMarkovLaplace hQ β j (semiMarkovState m ω)) :=
      (Measurable.of_discrete (f := fun k : S ↦ ∑' j, semiMarkovLaplace hQ β j k)).comp
        (measurable_semiMarkovState m)
    have hint_prod : Integrable (fun ω : SemiMarkovPath S ↦
        Real.exp (-β * (semiMarkovJumpEpoch m ω : ℝ)) *
          (∑' j, semiMarkovLaplace hQ β j (semiMarkovState m ω))) (hQ.trajLaw i) := by
      have hm : Measurable (fun ω : SemiMarkovPath S ↦
          Real.exp (-β * (semiMarkovJumpEpoch m ω : ℝ)) *
            (∑' j, semiMarkovLaplace hQ β j (semiMarkovState m ω))) :=
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul
            (measurable_coe_nnreal_real.comp (measurable_semiMarkovJumpEpoch m)))).mul hdisc
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
      have h0 : 0 ≤ ∑' j, semiMarkovLaplace hQ β j (semiMarkovState m ω) :=
        tsum_nonneg fun j ↦ semiMarkovLaplace_nonneg hQ β j _
      have h1 : ∑' j, semiMarkovLaplace hQ β j (semiMarkovState m ω) ≤ 1 :=
        tsum_semiMarkovLaplace_le_one hQ hβ.le _
      have he1 : Real.exp (-β * (semiMarkovJumpEpoch m ω : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le)
          (semiMarkovJumpEpoch m ω).coe_nonneg)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (by linarith)
    have hstep : ∫ ω, Real.exp (-β * (semiMarkovJumpEpoch m ω : ℝ)) *
          (∑' j, semiMarkovLaplace hQ β j (semiMarkovState m ω)) ∂(hQ.trajLaw i) ≤
        ∫ ω, Real.exp (-β * (semiMarkovJumpEpoch m ω : ℝ)) * γ ∂(hQ.trajLaw i) :=
      integral_mono_ae hint_prod (hint_m.mul_const γ) <| Eventually.of_forall fun ω ↦
        mul_le_mul_of_nonneg_left
          (tsum_semiMarkovLaplace_le_contraction hQ hreg hβ (semiMarkovState m ω))
          (Real.exp_pos _).le
    rw [integral_mul_const] at hstep
    exact hstep.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih hγ0)

/-- Combined Laplace contraction package on a nonempty discrete state space: for `0 < δ`,
`0 < ε`, `∀ i, ∑' j, Q δ j i ≤ 1 - ε`, and `0 < β`, the contraction factor
`γ = 1 - ε + ε * e^{-β δ}` lies strictly in `(0, 1)`, uniformly bounds row Laplace sums, and yields
geometric decay `𝔼_i[e^{-β S_n}] ≤ γ^n`. -/
theorem semiMarkov_laplace_contraction [Nonempty S] {Q : ℝ≥0 → S → S → ℝ}
    (hQ : IsSemiMarkovKernel Q) {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ i : S, ∑' j : S, Q δ j i ≤ 1 - ε) {β : ℝ} (hβ : 0 < β) :
    let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
    0 < γ ∧ γ < 1 ∧ (∀ i : S, ∑' j, semiMarkovLaplace hQ β j i ≤ γ) ∧
      ∀ (i : S) (n : ℕ),
        ∫ ω, Real.exp (-β * (semiMarkovJumpEpoch n ω : ℝ)) ∂(hQ.trajLaw i) ≤ γ ^ n :=
  ⟨semiMarkovContraction_pos hQ hε hreg β, semiMarkovContraction_lt_one hδ hε hβ,
    fun i ↦ tsum_semiMarkovLaplace_le_contraction hQ hreg hβ i,
    fun i n ↦ integral_trajLaw_exp_neg_jumpEpoch_le_pow hQ hε hreg hβ i n⟩

/-- **Almost-sure non-explosion** (filter form): for a regular semi-Markov kernel `Q`, the jump
epochs `S_n(ω)` diverge to `+∞` `hQ.trajLaw i`-almost everywhere. -/
theorem ae_trajLaw_tendsto_jumpEpoch_atTop {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    (hreg : IsRegularSemiMarkovKernel Q) (i : S) :
    ∀ᵐ ω ∂(hQ.trajLaw i), Tendsto (fun n : ℕ ↦ (semiMarkovJumpEpoch n ω : ℝ)) atTop atTop := by
  obtain ⟨δ, hδ, ε, hε, hle⟩ := hreg
  let γ := 1 - ε + ε * Real.exp (-1 * (δ : ℝ))
  have hne : Nonempty S := ⟨i⟩
  have hγ0 : 0 ≤ γ := (semiMarkovContraction_pos hQ hε hle 1).le
  have hγ1 : γ < 1 := semiMarkovContraction_lt_one hδ hε zero_lt_one
  let A : ℕ → Set (SemiMarkovPath S) := fun M ↦
    ⋂ n : ℕ, {ω | (semiMarkovJumpEpoch n ω : ℝ) ≤ (M : ℝ)}
  have hA_meas : ∀ M : ℕ, MeasurableSet (A M) := fun M ↦
    MeasurableSet.iInter fun n ↦
      measurableSet_le (measurable_coe_nnreal_real.comp (measurable_semiMarkovJumpEpoch n))
        measurable_const
  have hA_null : ∀ M : ℕ, hQ.trajLaw i (A M) = 0 := fun M ↦ by
    have hreal_le : ∀ n : ℕ,
        Real.exp (-(M : ℝ)) * (hQ.trajLaw i).real (A M) ≤ γ ^ n := fun n ↦ by
      have hint_n := integrable_exp_neg_jumpEpoch (μ := hQ.trajLaw i) zero_le_one n
      have hset_le : ∫ _ in A M, Real.exp (-(M : ℝ)) ∂(hQ.trajLaw i) ≤
          ∫ ω in A M, Real.exp (-1 * (semiMarkovJumpEpoch n ω : ℝ)) ∂(hQ.trajLaw i) := by
        refine setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top _ _).ne))
          hint_n.integrableOn (hA_meas M) fun ω hω ↦ ?_
        have hωn : (semiMarkovJumpEpoch n ω : ℝ) ≤ (M : ℝ) := (Set.mem_iInter.mp hω) n
        exact Real.exp_le_exp.mpr (by linarith)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hset_le
      exact (hset_le.trans (setIntegral_le_integral hint_n
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))).trans
        (integral_trajLaw_exp_neg_jumpEpoch_le_pow hQ hε hle zero_lt_one i n)
    have hlim : Real.exp (-(M : ℝ)) * (hQ.trajLaw i).real (A M) ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1)
        (Eventually.of_forall hreal_le)
    have hreal_zero : (hQ.trajLaw i).real (A M) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hlim (Real.exp_pos _)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (h := (measure_lt_top _ _).ne)).mp hreal_zero
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hA_null)
  have hbdd : ¬ ∀ b : ℝ, ∃ n : ℕ, b ≤ (semiMarkovJumpEpoch n ω : ℝ) := fun hall ↦
    hω <| tendsto_atTop.mpr fun b ↦
      let ⟨n, hn⟩ := hall b
      eventually_atTop.mpr ⟨n, fun m hm ↦
        hn.trans (NNReal.coe_le_coe.mpr (monotone_semiMarkovJumpEpoch ω hm))⟩
  push Not at hbdd
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨M, hM⟩ := exists_nat_ge b
  exact Set.mem_iUnion.mpr ⟨M, Set.mem_iInter.mpr fun n ↦ (hb n).le.trans hM⟩

/-- **Almost-sure non-explosion** (probability-one form): for a regular semi-Markov kernel `Q`,
`ℙ_i(lim_{n → ∞} S_n = +∞) = 1`. -/
theorem trajLaw_tendsto_jumpEpoch_atTop {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q)
    (hreg : IsRegularSemiMarkovKernel Q) (i : S) :
    hQ.trajLaw i {ω | Tendsto (fun n : ℕ ↦ (semiMarkovJumpEpoch n ω : ℝ)) atTop atTop} = 1 := by
  rw [← prob_compl_eq_zero_iff measurableSet_tendsto_jumpEpoch_atTop]
  exact ae_iff.mp (ae_trajLaw_tendsto_jumpEpoch_atTop hQ hreg i)

end TulceaAndContraction

end TrajectoryLawAndNonExplosion

/-! ### 6. Concrete exponential semi-Markov kernels and explosive separating benchmark -/

section ConcreteBenchmarks

section ExponentialGeneral

variable {S : Type*}

/-- Exponential semi-Markov kernel `Q(t, j | i) = p(i, j) (1 - e^{-u(i) t})` associated to a
transition probability matrix `p` and positive exit rates `u`. -/
def expSemiMarkovKernel (p : S → S → ℝ) (u : S → ℝ) (t : ℝ≥0) (j i : S) : ℝ :=
  p i j * (1 - Real.exp (-u i * (t : ℝ)))

theorem expSemiMarkovKernel_def (p : S → S → ℝ) (u : S → ℝ) (t : ℝ≥0) (j i : S) :
    expSemiMarkovKernel p u t j i = p i j * (1 - Real.exp (-u i * (t : ℝ))) := by rfl

@[grind =] theorem expSemiMarkovKernel_apply (p : S → S → ℝ) (u : S → ℝ) (t : ℝ≥0)
    (j i : S) : expSemiMarkovKernel p u t j i = p i j * (1 - Real.exp (-u i * (t : ℝ))) := by rfl

private lemma tendsto_expSemiMarkovKernel_atTop (p : S → S → ℝ) {u : S → ℝ}
    (hu : ∀ i, 0 < u i) (j i : S) :
    Tendsto (fun t : ℝ≥0 ↦ expSemiMarkovKernel p u t j i) atTop (𝓝 (p i j)) := by
  have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b.toNNReal, fun t ht ↦
      (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr ht)⟩
  have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-u i * (t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr (hu i)) hcoe)
  simpa [expSemiMarkovKernel_apply] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (p i j))

/-- Whenever `p` is a row-stochastic transition kernel and `u` is strictly positive,
`expSemiMarkovKernel p u` satisfies `IsSemiMarkovKernel`. -/
theorem isSemiMarkovKernel_expSemiMarkovKernel {p : S → S → ℝ} {u : S → ℝ}
    (hp_nonneg : ∀ i j, 0 ≤ p i j) (hp_sum : ∀ i, Summable (p i))
    (hp_tsum : ∀ i, ∑' j, p i j = 1) (hu : ∀ i, 0 < u i) :
    IsSemiMarkovKernel (expSemiMarkovKernel p u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t j i ↦ mul_nonneg (hp_nonneg i j) (sub_nonneg.mpr <| Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu i).le) t.coe_nonneg)
  · intro t i
    simp only [expSemiMarkovKernel_apply, tsum_mul_right, hp_tsum i, one_mul]
    linarith [Real.exp_pos (-u i * (t : ℝ))]
  · exact fun j i t₁ t₂ ht ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonpos_left (NNReal.coe_le_coe.mpr ht) (neg_nonpos.mpr (hu i).le)) 1)
      (hp_nonneg i j)
  · intro j i t
    simp only [expSemiMarkovKernel_apply]; exact Continuous.continuousWithinAt (by fun_prop)
  · intro j i; simp [expSemiMarkovKernel_apply]
  · exact fun i ↦ ⟨p i, fun j ↦ tendsto_expSemiMarkovKernel_atTop p hu j i, hp_sum i, hp_tsum i⟩

/-- The embedded transition probability `limitProb` of `expSemiMarkovKernel p u` is `p i j`. -/
theorem limitProb_expSemiMarkovKernel {p : S → S → ℝ} {u : S → ℝ}
    (hp_nonneg : ∀ i j, 0 ≤ p i j) (hp_sum : ∀ i, Summable (p i))
    (hp_tsum : ∀ i, ∑' j, p i j = 1) (hu : ∀ i, 0 < u i) (j i : S) :
    (isSemiMarkovKernel_expSemiMarkovKernel hp_nonneg hp_sum hp_tsum hu).limitProb j i = p i j :=
  tendsto_nhds_unique
    ((isSemiMarkovKernel_expSemiMarkovKernel hp_nonneg hp_sum hp_tsum hu).tendsto_limitProb j i)
    (tendsto_expSemiMarkovKernel_atTop p hu j i)

/-- Exact survival integral `1 / (β + u i)` of `expSemiMarkovKernel p u` for `0 < β`. -/
theorem semiMarkovSurvivalIntegral_expSemiMarkovKernel {p : S → S → ℝ} {u : S → ℝ}
    (hp_tsum : ∀ i, ∑' j, p i j = 1) (hu : ∀ i, 0 < u i) {β : ℝ} (hβ : 0 < β) (i : S) :
    semiMarkovSurvivalIntegral (expSemiMarkovKernel p u) β i = 1 / (β + u i) := by
  rw [semiMarkovSurvivalIntegral_def]
  have hcongr : EqOn
      (fun t : ℝ ↦ Real.exp (-β * t) * (1 - ∑' j : S, expSemiMarkovKernel p u t.toNNReal j i))
      (fun t : ℝ ↦ Real.exp (-(β + u i) * t)) (Set.Ioi 0) := fun t ht ↦ by
    simp only [expSemiMarkovKernel_apply, tsum_mul_right, hp_tsum i, one_mul,
      Real.coe_toNNReal t (Set.mem_Ioi.mp ht).le, sub_sub_cancel, ← Real.exp_add]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_exp_mul_Ioi (a := -(β + u i)) (by linarith [hu i]) 0]
  have hpos : β + u i ≠ 0 := (add_pos hβ (hu i)).ne'
  simp only [mul_zero, Real.exp_zero]; field_simp [hpos]

/-- Exact Laplace--Stieltjes weight `p i j * u i / (β + u i)` of `expSemiMarkovKernel p u` for
`0 < β`. -/
theorem semiMarkovLaplace_expSemiMarkovKernel {p : S → S → ℝ} {u : S → ℝ}
    (hp_nonneg : ∀ i j, 0 ≤ p i j) (hp_sum : ∀ i, Summable (p i))
    (hp_tsum : ∀ i, ∑' j, p i j = 1) (hu : ∀ i, 0 < u i)
    {β : ℝ} (hβ : 0 < β) (j i : S) :
    semiMarkovLaplace (isSemiMarkovKernel_expSemiMarkovKernel hp_nonneg hp_sum hp_tsum hu) β j i =
      p i j * u i / (β + u i) := by
  let hExp := isSemiMarkovKernel_expSemiMarkovKernel hp_nonneg hp_sum hp_tsum hu
  have hibp := integral_Ioi_exp_mul_limitProb_sub_eq hExp hβ j i
  rw [limitProb_expSemiMarkovKernel hp_nonneg hp_sum hp_tsum hu j i] at hibp
  have hcongr : EqOn
      (fun s : ℝ ↦ Real.exp (-β * s) * (p i j - expSemiMarkovKernel p u s.toNNReal j i))
      (fun s : ℝ ↦ p i j * Real.exp (-(β + u i) * s)) (Set.Ioi 0) := fun s hs ↦ by
    simp only [expSemiMarkovKernel_apply, Real.coe_toNNReal s (Set.mem_Ioi.mp hs).le]
    calc
      Real.exp (-β * s) * (p i j - p i j * (1 - Real.exp (-u i * s)))
          = p i j * (Real.exp (-β * s) * Real.exp (-u i * s)) := by ring
      _ = p i j * Real.exp (-(β + u i) * s) := by rw [← Real.exp_add]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi (a := -(β + u i)) (by linarith [hu i]) 0] at hibp
  simp only [mul_zero, Real.exp_zero] at hibp
  have hpos : β + u i ≠ 0 := (add_pos hβ (hu i)).ne'
  have hmul : p i j - semiMarkovLaplace hExp β j i = p i j * (-1 / -(β + u i)) * β :=
    (div_eq_iff hβ.ne').mp hibp.symm
  have hsolve : semiMarkovLaplace hExp β j i = p i j - p i j * (-1 / -(β + u i)) * β := by
    linarith
  rw [hsolve]; field_simp [hpos]; ring

/-- When exit rates `u` are uniformly bounded above, `expSemiMarkovKernel p u` is regular. -/
theorem isRegularSemiMarkovKernel_expSemiMarkovKernel {p : S → S → ℝ} {u : S → ℝ}
    (hp_tsum : ∀ i, ∑' j, p i j = 1) (hU : ∃ U : ℝ, ∀ i, u i ≤ U) :
    IsRegularSemiMarkovKernel (expSemiMarkovKernel p u) := by
  obtain ⟨U, hU⟩ := hU; let M := max U 1
  refine ⟨1, zero_lt_one, Real.exp (-M), Real.exp_pos _, fun i ↦ ?_⟩
  simp only [expSemiMarkovKernel_apply, NNReal.coe_one, mul_one, tsum_mul_right, hp_tsum i,
    one_mul]
  have hexp : Real.exp (-M) ≤ Real.exp (-u i) :=
    Real.exp_le_exp.mpr (by linarith [(hU i).trans (le_max_left U 1)])
  linarith

end ExponentialGeneral

section ExplosiveDyadicBenchmark

/-- Explosive semi-Markov kernel on `ℕ` jumping deterministically from `i` to `i + 1` after
sojourn time `2^{-(i + 1)}`, whose total explosion time `∑_{i=0}^∞ 2^{-(i + 1)} = 1` is finite. -/
def explosiveDyadicKernel (t : ℝ≥0) (j i : ℕ) : ℝ :=
  if j = i + 1 ∧ (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ t then 1 else 0
theorem explosiveDyadicKernel_def (t : ℝ≥0) (j i : ℕ) :
    explosiveDyadicKernel t j i = if j = i + 1 ∧ (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ t then 1 else 0 := by rfl
@[grind =] theorem explosiveDyadicKernel_apply (t : ℝ≥0) (j i : ℕ) :
    explosiveDyadicKernel t j i = if j = i + 1 ∧ (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ t then 1 else 0 := by rfl

/-- `explosiveDyadicKernel` satisfies every axiom of `IsSemiMarkovKernel`. -/
theorem isSemiMarkovKernel_explosiveDyadicKernel :
    IsSemiMarkovKernel explosiveDyadicKernel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t j i; rw [explosiveDyadicKernel_def]; split_ifs <;> norm_num
  · intro t i
    have hrew : (fun j : ℕ ↦ explosiveDyadicKernel t j i) = fun j : ℕ ↦
        if j = i + 1 then (if (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ t then (1 : ℝ) else 0) else 0 := by
      ext j; rw [explosiveDyadicKernel_def]; split_ifs <;> tauto
    rw [hrew, tsum_ite_eq]; split_ifs <;> norm_num
  · intro j i t₁ t₂ ht; dsimp only; rw [explosiveDyadicKernel_def, explosiveDyadicKernel_def]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 ⟨h1.1, h1.2.trans ht⟩).elim
    · norm_num
    · exact le_rfl
  · intro j i t; rw [ContinuousWithinAt]
    by_cases ht : (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [explosiveDyadicKernel_def, explosiveDyadicKernel_def]
      have hst : (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ s := ht.trans hs
      split_ifs <;> tauto
    · push Not at ht; refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
      rw [explosiveDyadicKernel_def, explosiveDyadicKernel_def]
      have hnt : ¬ (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ t := ht.not_ge
      have hns : ¬ (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ s := not_le_of_gt hs
      split_ifs <;> tauto
  · intro j i; rw [explosiveDyadicKernel_def]
    have hpos : ¬ (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ 0 := (pow_pos (by norm_num) (i + 1)).not_ge
    split_ifs with h
    · exact (hpos h.2).elim
    · rfl
  · intro i
    refine ⟨fun j ↦ if j = i + 1 then 1 else 0, fun j ↦ ?_,
      (hasSum_ite_eq (i + 1) (1 : ℝ)).summable, tsum_ite_eq (i + 1) 1⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ((2⁻¹ : ℝ≥0) ^ (i + 1))] with t ht
    rw [explosiveDyadicKernel_def]; split_ifs <;> tauto

/-- `explosiveDyadicKernel` is **not** regular: no uniform positive sojourn threshold `(δ, ε)`
exists across all states `i : ℕ`. -/
theorem not_isRegularSemiMarkovKernel_explosiveDyadicKernel :
    ¬ IsRegularSemiMarkovKernel explosiveDyadicKernel := by
  rintro ⟨δ, hδ, ε, hε, hle⟩
  have hpow : Tendsto (fun i : ℕ ↦ ((1 / 2 : ℝ)) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨i, hi⟩ := ((tendsto_order.mp hpow).2 (δ : ℝ) (NNReal.coe_pos.mpr hδ)).exists
  have hle_δ : (2⁻¹ : ℝ≥0) ^ (i + 1) ≤ δ := by
    rw [← NNReal.coe_le_coe]; push_cast
    have hstep : (2⁻¹ : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ i := by
      rw [one_div, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) i) (by norm_num)
    exact hstep.trans hi.le
  have htsum : ∑' j : ℕ, explosiveDyadicKernel δ j i = 1 := by
    have hrew : (fun j : ℕ ↦ explosiveDyadicKernel δ j i) =
        fun j : ℕ ↦ if j = i + 1 then (1 : ℝ) else 0 := by
      ext j; rw [explosiveDyadicKernel_def]; split_ifs <;> tauto
    rw [hrew, tsum_ite_eq]
  linarith [hle i]

end ExplosiveDyadicBenchmark

end ConcreteBenchmarks

end PaperLib.ProbabilityTheory
