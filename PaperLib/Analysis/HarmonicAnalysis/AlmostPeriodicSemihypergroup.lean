module

public import PaperLib.Analysis.HarmonicAnalysis.Semihypergroup
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import PaperLib.GroupTheory.Amenable.FixedPoint
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Uniformly Continuous and Almost Periodic Functions on Semihypergroups

Let $K$ be a locally compact Hausdorff Borel space equipped with a semitopological semihypergroup
convolution on `MeasureTheory.ConeMeasure K` whose Dirac convolutions are probability measures.
This module develops bounded continuous translation operators, measure disaggregation, the Banach
subspaces $\mathrm{UC}(K)$ and $\mathrm{AP}(K)$ of uniformly continuous and almost periodic
functions, means on subspaces of $C_b(K, \mathbb{C})$, and the existence of left-invariant means
on commutative semitopological semihypergroups via the Markov–Kakutani fixed point theorem.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `MeasureTheory.ConeMeasure.continuous_integral_boundedContinuous`: continuity of
  $\mu \mapsto \int_K f \, d\mu$ in Jewett's cone topology for every $f \in C_b(K, \mathbb{C})$.
- `HarmonicAnalysis.DiracProb`, `HarmonicAnalysis.leftTranslate`,
  `HarmonicAnalysis.rightTranslate`, `HarmonicAnalysis.integral_conv`,
  `HarmonicAnalysis.leftTranslate_rightTranslate_comm`,
  `HarmonicAnalysis.integral_leftTranslate_conv_dirac`,
  `HarmonicAnalysis.integral_rightTranslate_conv_dirac`: left and right translation operators on
  $C_b(K, \mathbb{C})$ and Fubini-type measure disaggregation.
- `HarmonicAnalysis.UC`, `HarmonicAnalysis.AP`, `HarmonicAnalysis.AP_le_UC`,
  `HarmonicAnalysis.leftTranslate_mem_AP`, `HarmonicAnalysis.rightTranslate_mem_AP`: closed
  subspaces of uniformly continuous and almost periodic functions and their translation invariance.
- `HarmonicAnalysis.SubspaceMean`, `HarmonicAnalysis.subspaceMeanSet`,
  `HarmonicAnalysis.isCompact_subspaceMean`, `HarmonicAnalysis.convex_subspaceMean`,
  `HarmonicAnalysis.pointEvalMean`, `HarmonicAnalysis.IsLeftInvariantMean`,
  `HarmonicAnalysis.IsLeftInvariantMeanAll`,
  `HarmonicAnalysis.exists_isLeftInvariantMeanAll_of_commutative`,
  `HarmonicAnalysis.exists_isLeftInvariantMean_AP_of_commutative`: means on subspaces of
  $C_b(K, \mathbb{C})$ and left amenability of commutative semitopological semihypergroups.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

namespace MeasureTheory.ConeMeasure

section BoundedIntegral

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [LocallyCompactSpace K] [T2Space K] [BorelSpace K]

omit [LocallyCompactSpace K] in
private theorem exists_compact_compl_lt (ρ : ConeMeasure K) {η : ℝ} (hη : 0 < η) :
    ∃ C : Set K, IsCompact C ∧ (ρ : Measure K).real Cᶜ < η := by
  by_cases huniv : (ρ : Measure K) Set.univ = 0
  · exact ⟨∅, isCompact_empty, by simpa [Measure.real, huniv] using hη⟩
  · obtain ⟨C, -, hC_comp, hC_gt⟩ := isOpen_univ.exists_lt_isCompact
      (ENNReal.sub_lt_self (measure_ne_top _ _) huniv (ENNReal.ofReal_pos.2 (half_pos hη)).ne')
    refine ⟨C, hC_comp, (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_lt
      ((ENNReal.toReal_ofReal (half_pos hη).le).trans_lt (half_lt_self hη))⟩
    rw [measure_compl hC_comp.measurableSet (measure_ne_top _ _)]
    exact tsub_le_iff_tsub_le.mp hC_gt.le

omit [LocallyCompactSpace K] in
private theorem tail_integral_lt_of_nhds {ρ ρ₀ : ConeMeasure K} {C : Set K}
    (hC_comp : IsCompact C) (χ : C_c(K, ℝ)) (hχ_one : ∀ x ∈ C, χ x = 1)
    (hχ_range : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) {η δ₀ : ℝ}
    (hC_lt : (ρ₀ : Measure K).real Cᶜ < η / 2) (hδ₀ : δ₀ ≤ η / 2)
    (hmass : |ρ.mass - ρ₀.mass| < δ₀)
    (hint_χ : |∫ x, χ x ∂(ρ : Measure K) - ∫ x, χ x ∂(ρ₀ : Measure K)| < δ₀) :
    ∫ x, (1 - χ x) ∂(ρ : Measure K) < 2 * η := by
  have hη_pos : 0 < η := by have := measureReal_nonneg (μ := (ρ₀ : Measure K)) (s := Cᶜ); linarith
  have hρ₀_tail : ∫ x, (1 - χ x) ∂(ρ₀ : Measure K) ≤ (ρ₀ : Measure K).real Cᶜ := by
    rw [← integral_indicator_one hC_comp.measurableSet.compl]
    refine integral_mono ((integrable_const 1).sub χ.integrable)
      ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
        hC_comp.measurableSet.compl) fun x ↦ ?_
    by_cases hxC : x ∈ C <;> simp [hxC, hχ_one, (hχ_range x).1]
  have hsub : ∀ ω : ConeMeasure K,
      ∫ x, (1 - χ x) ∂(ω : Measure K) = ω.mass - ∫ x, χ x ∂(ω : Measure K) := fun ω ↦ by
    rw [integral_sub (integrable_const 1) χ.integrable]; simp [ConeMeasure.mass_def]
  have hdiff :
      |(∫ x, (1 - χ x) ∂(ρ : Measure K)) - (∫ x, (1 - χ x) ∂(ρ₀ : Measure K))| < η := by
    rw [hsub ρ, hsub ρ₀, show (ρ.mass - ∫ x, χ x ∂(ρ : Measure K)) -
      (ρ₀.mass - ∫ x, χ x ∂(ρ₀ : Measure K)) =
      (ρ.mass - ρ₀.mass) - (∫ x, χ x ∂(ρ : Measure K) - ∫ x, χ x ∂(ρ₀ : Measure K)) by ring]
    linarith [abs_sub (ρ.mass - ρ₀.mass) (∫ x, χ x ∂(ρ : Measure K) - ∫ x, χ x ∂(ρ₀ : Measure K))]
  linarith [(abs_lt.mp hdiff).2]

/-- Integration against any real bounded continuous function $g \in C_b(K, \mathbb{R})$ is
continuous in Jewett's cone topology on a locally compact Hausdorff Borel space. -/
@[fun_prop]
theorem continuous_integral_boundedContinuous_real (g : K →ᵇ ℝ) :
    Continuous (fun μ : ConeMeasure K ↦ ∫ x, g x ∂(μ : Measure K)) := by
  rw [continuous_iff_continuousAt]; intro μ₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  rw [Filter.eventually_iff_exists_mem]
  let B : ℝ := ‖g‖ + 1; have hB_pos : 0 < B := by positivity
  let η : ℝ := ε / (8 * B + 1); have hη_pos : 0 < η := div_pos hε (by positivity)
  let δ₀ : ℝ := η / 2; have hδ₀_pos : 0 < δ₀ := half_pos hη_pos
  obtain ⟨C, hC_comp, hC_compl⟩ := exists_compact_compl_lt μ₀ (half_pos hη_pos)
  obtain ⟨χ, hχ_one, hχ_comp, _, hχ_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC_comp isOpen_univ (Set.subset_univ _)
  let χc : C_c(K, ℝ) := ⟨χ, hχ_comp⟩
  let ψc : C_c(K, ℝ) :=
    ⟨⟨fun x ↦ χ x * g x, χ.continuous.mul g.continuous⟩, HasCompactSupport.mul_right hχ_comp⟩
  have hball : ∀ {h : ConeMeasure K → ℝ}, Continuous h → ∀ {r : ℝ}, 0 < r →
      {μ | |h μ - h μ₀| < r} ∈ 𝓝 μ₀ := fun {h} hh {r} hr ↦ by
    have hset : h ⁻¹' Metric.ball (h μ₀) r = {μ | |h μ - h μ₀| < r} := by
      ext μ; simp [Real.dist_eq]
    exact hset ▸ (Metric.isOpen_ball.preimage hh).mem_nhds (Metric.mem_ball_self hr)
  refine ⟨{μ | |μ.mass - μ₀.mass| < δ₀ ∧
      |∫ x, χc x ∂(μ : Measure K) - ∫ x, χc x ∂(μ₀ : Measure K)| < δ₀ ∧
      |∫ x, ψc x ∂(μ : Measure K) - ∫ x, ψc x ∂(μ₀ : Measure K)| < ε / 2},
    Filter.inter_mem (hball continuous_mass hδ₀_pos)
      (Filter.inter_mem (hball (continuous_integral_compactlySupported χc) hδ₀_pos)
        (hball (continuous_integral_compactlySupported ψc) (half_pos hε))),
    fun μ ⟨hμm, hμχ, hμψ⟩ ↦ ?_⟩
  rw [Real.dist_eq]; have h0_lt : |(0 : ℝ)| < δ₀ := by rwa [abs_zero]
  have htail_bound : ∀ ρ : ConeMeasure K, ∫ x, (1 - χc x) ∂(ρ : Measure K) ≤ 2 * η →
      |(∫ x, g x ∂(ρ : Measure K)) - (∫ x, ψc x ∂(ρ : Measure K))| ≤ 2 * B * η := fun ρ htail ↦ by
    rw [← integral_sub (Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Eventually.of_forall g.norm_coe_le_norm)) ψc.integrable]
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (((integrable_const (1 : ℝ)).sub χc.integrable).const_mul B)
      (Eventually.of_forall fun x ↦ ?_)).trans ?_)
    · dsimp only [ψc, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
      rw [show g x - χ x * g x = (1 - χ x) * g x by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (hχ_range x).2), mul_comm B]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _ ▸ g.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one))
        (sub_nonneg.mpr (hχ_range x).2)
    · rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left htail hB_pos.le).trans_eq (by ring)
  have hb1 := htail_bound μ (tail_integral_lt_of_nhds hC_comp χc hχ_one hχ_range hC_compl
    le_rfl hμm hμχ).le
  have hb0 := htail_bound μ₀ (tail_integral_lt_of_nhds (ρ := μ₀) hC_comp χc hχ_one hχ_range
    hC_compl le_rfl (by rwa [sub_self]) (by rwa [sub_self])).le
  have hηB : 4 * B * η < ε / 2 := by
    dsimp [η]; rw [show 4 * B * (ε / (8 * B + 1)) = (4 * B / (8 * B + 1)) * ε by ring]
    have hfrac : 4 * B / (8 * B + 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
    nlinarith
  linarith [abs_sub_le (∫ x, g x ∂(μ : Measure K)) (∫ x, ψc x ∂(μ : Measure K))
      (∫ x, g x ∂(μ₀ : Measure K)),
    abs_sub_le (∫ x, ψc x ∂(μ : Measure K)) (∫ x, ψc x ∂(μ₀ : Measure K))
      (∫ x, g x ∂(μ₀ : Measure K)),
    abs_sub_comm (∫ x, g x ∂(μ₀ : Measure K)) (∫ x, ψc x ∂(μ₀ : Measure K))]

/-- Integration against any complex bounded continuous function $f \in C_b(K, \mathbb{C})$ is
continuous in Jewett's cone topology on a locally compact Hausdorff Borel space. -/
@[fun_prop]
theorem continuous_integral_boundedContinuous (f : K →ᵇ ℂ) :
    Continuous (fun μ : ConeMeasure K ↦ ∫ x, f x ∂(μ : Measure K)) := by
  let fre : K →ᵇ ℝ := f.comp Complex.reCLM Complex.reCLM.lipschitzWith
  let fim : K →ᵇ ℝ := f.comp Complex.imCLM Complex.imCLM.lipschitzWith
  have heq : (fun μ : ConeMeasure K ↦ ∫ x, f x ∂(μ : Measure K)) = fun μ : ConeMeasure K ↦
      ((∫ x, fre x ∂(μ : Measure K) : ℝ) : ℂ) +
        Complex.I * ((∫ x, fim x ∂(μ : Measure K) : ℝ) : ℂ) := by
    funext μ; have hfint : Integrable f (μ : Measure K) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Eventually.of_forall f.norm_coe_le_norm)
    apply Complex.ext
    · simpa [fre, Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hfint).symm
    · simpa [fim, Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm hfint).symm
  rw [heq]; exact (Complex.continuous_ofReal.comp
    (continuous_integral_boundedContinuous_real fre)).add (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_integral_boundedContinuous_real fim)))

end BoundedIntegral

end MeasureTheory.ConeMeasure

namespace HarmonicAnalysis

/-- Standing condition that Dirac convolutions $\delta_x * \delta_y$ are probability measures. -/
abbrev DiracProb (K : Type*) [TopologicalSpace K] [MeasurableSpace K] [T2Space K] [BorelSpace K]
    [ConeConv K] : Prop :=
  ∀ x y : K, ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) ∈ ConeMeasure.probSet

/-! ### Part 1: Left and Right Translates and Measure Disaggregation -/

section Translates

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [LocallyCompactSpace K] [T2Space K] [BorelSpace K]

omit [LocallyCompactSpace K] [T2Space K] in
private lemma integrable_bc (f : K →ᵇ ℂ) (ρ : Measure K) [IsFiniteMeasure ρ] :
    Integrable f ρ :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)

/-- Left translation $(L_x f)(y) = \int_K f(z) \, d(\delta_x * \delta_y)(z)$ on $C_b(K, \mathbb{C})$
for a left topological semihypergroup whose Dirac convolutions are probability measures. -/
def leftTranslate [LeftTopologicalSemihypergroup K] (hprob : DiracProb K)
    (x : K) (f : K →ᵇ ℂ) : K →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ ∫ z, f z ∂(ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K))
    ((ConeMeasure.continuous_integral_boundedContinuous f).comp
      ((LeftTopologicalSemihypergroup.continuous_conv_left (ConeMeasure.dirac x)).comp
        ConeMeasure.continuous_dirac))
    ‖f‖ (fun y ↦ (norm_integral_le_of_norm_le_const
      (Eventually.of_forall f.norm_coe_le_norm)).trans_eq
        (by have hm := ConeMeasure.mem_probSet.mp (hprob x y)
            rw [ConeMeasure.mass_def] at hm; rw [hm, mul_one]))

@[simp] theorem leftTranslate_apply [LeftTopologicalSemihypergroup K] (hprob : DiracProb K)
    (x : K) (f : K →ᵇ ℂ) (y : K) : leftTranslate hprob x f y =
      ∫ z, f z ∂(ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K) := rfl

theorem norm_leftTranslate_le [LeftTopologicalSemihypergroup K] (hprob : DiracProb K)
    (x : K) (f : K →ᵇ ℂ) : ‖leftTranslate hprob x f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f) _

@[simp] theorem leftTranslate_add [LeftTopologicalSemihypergroup K] (hprob : DiracProb K)
    (x : K) (f g : K →ᵇ ℂ) :
    leftTranslate hprob x (f + g) = leftTranslate hprob x f + leftTranslate hprob x g := by
  ext; exact integral_add (integrable_bc f _) (integrable_bc g _)

@[simp] theorem leftTranslate_smul [LeftTopologicalSemihypergroup K] (hprob : DiracProb K)
    (x : K) (c : ℂ) (f : K →ᵇ ℂ) :
    leftTranslate hprob x (c • f) = c • leftTranslate hprob x f := by
  ext; exact integral_smul c (f : K → ℂ)

/-- Right translation $(R_y f)(x) = \int_K f(z) \, d(\delta_x * \delta_y)(z)$ on
$C_b(K, \mathbb{C})$ for a right topological semihypergroup whose Dirac convolutions are
probability measures. -/
def rightTranslate [RightTopologicalSemihypergroup K] (hprob : DiracProb K)
    (y : K) (f : K →ᵇ ℂ) : K →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ ∫ z, f z ∂(ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K))
    ((ConeMeasure.continuous_integral_boundedContinuous f).comp
      ((RightTopologicalSemihypergroup.continuous_conv_right (ConeMeasure.dirac y)).comp
        ConeMeasure.continuous_dirac))
    ‖f‖ (fun x ↦ (norm_integral_le_of_norm_le_const
      (Eventually.of_forall f.norm_coe_le_norm)).trans_eq
        (by have hm := ConeMeasure.mem_probSet.mp (hprob x y)
            rw [ConeMeasure.mass_def] at hm; rw [hm, mul_one]))

@[simp] theorem rightTranslate_apply [RightTopologicalSemihypergroup K] (hprob : DiracProb K)
    (y : K) (f : K →ᵇ ℂ) (x : K) : rightTranslate hprob y f x =
      ∫ z, f z ∂(ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K) := rfl

theorem norm_rightTranslate_le [RightTopologicalSemihypergroup K] (hprob : DiracProb K)
    (y : K) (f : K →ᵇ ℂ) : ‖rightTranslate hprob y f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f) _

@[simp] theorem rightTranslate_add [RightTopologicalSemihypergroup K] (hprob : DiracProb K)
    (y : K) (f g : K →ᵇ ℂ) :
    rightTranslate hprob y (f + g) = rightTranslate hprob y f + rightTranslate hprob y g := by
  ext; exact integral_add (integrable_bc f _) (integrable_bc g _)

@[simp] theorem rightTranslate_smul [RightTopologicalSemihypergroup K] (hprob : DiracProb K)
    (y : K) (c : ℂ) (f : K →ᵇ ℂ) :
    rightTranslate hprob y (c • f) = c • rightTranslate hprob y f := by
  ext; exact integral_smul c (f : K → ℂ)

/-- Pointwise duality between left and right translations: $(L_x f)(y) = (R_y f)(x)$. -/
theorem leftTranslate_apply_eq_rightTranslate_apply [SemitopologicalSemihypergroup K]
    (hprob : DiracProb K) (x y : K) (f : K →ᵇ ℂ) :
    leftTranslate hprob x f y = rightTranslate hprob y f x := rfl

omit [LocallyCompactSpace K] [T2Space K] [BorelSpace K] in
private lemma integral_finsetSum_coneMeasure_fn {ι : Type*} (s : Finset ι)
    (ρ : ι → ConeMeasure K) (φ : K → ℂ) (hφ : ∀ i ∈ s, Integrable φ (ρ i : Measure K)) :
    ∫ z, φ z ∂((∑ i ∈ s, ρ i : ConeMeasure K) : Measure K) =
      ∑ i ∈ s, ∫ z, φ z ∂(ρ i : Measure K) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ConeMeasure.coe_add,
      integral_add_measure (hφ i (Finset.mem_insert_self i s))
        (by have : ((∑ j ∈ s, ρ j : ConeMeasure K) : Measure K) = ∑ j ∈ s, (ρ j : Measure K) :=
              by simp
            rw [this]; exact integrable_finsetSum_measure.mpr fun j hj ↦
              hφ j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)]

omit [MeasurableSpace K] [LocallyCompactSpace K] [T2Space K] [BorelSpace K] in
private lemma continuous_finsetSum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℂ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- **Measure disaggregation formula:** in a semitopological semihypergroup whose Dirac
convolutions are probability measures, integrating $f \in C_b(K, \mathbb{C})$ against $\mu * \nu$
equals the iterated integral $\int_K \int_K (L_x f)(y) \, d\nu(y) \, d\mu(x)$. -/
theorem integral_conv [SemitopologicalSemihypergroup K] (hprob : DiracProb K)
    (f : K →ᵇ ℂ) (μ ν : ConeMeasure K) :
    ∫ z, f z ∂(ConeConv.conv μ ν : Measure K) =
      ∫ x, ∫ y, leftTranslate hprob x f y ∂(ν : Measure K) ∂(μ : Measure K) := by
  have hint_f : ∀ ρ : ConeMeasure K, Integrable f (ρ : Measure K) := fun ρ ↦ integrable_bc f _
  have hstep1 : ∀ (m n : ℕ) (a : Fin m → ℝ≥0) (x : Fin m → K) (b : Fin n → ℝ≥0) (y : Fin n → K),
      ∫ z, f z ∂(ConeConv.conv (∑ i, a i • ConeMeasure.dirac (x i))
          (∑ j, b j • ConeMeasure.dirac (y j)) : Measure K) =
        ∫ u, ∫ v, leftTranslate hprob u f v
          ∂((∑ j, b j • ConeMeasure.dirac (y j) : ConeMeasure K) : Measure K)
          ∂((∑ i, a i • ConeMeasure.dirac (x i) : ConeMeasure K) : Measure K) := by
    intro m n a x b y
    simp only [conv_finsetSum_left, conv_finsetSum_right, ConeConv.conv_smul_left,
      ConeConv.conv_smul_right]
    simp_rw [integral_finsetSum_coneMeasure_fn _ _ _ (fun _ _ ↦ hint_f _)]
    rw [integral_finsetSum_coneMeasure_fn Finset.univ _ _ fun i _ ↦ by
      simp only [ConeMeasure.coe_smul, ConeMeasure.coe_dirac]
      exact (integrable_dirac (eNorm_lt_top (x := _))).smul_measure ENNReal.coe_ne_top]
    simp only [ConeMeasure.coe_smul, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul, ConeMeasure.coe_dirac, integral_dirac]
    simp_rw [integral_finsetSum_coneMeasure_fn _ _ _ (fun _ _ ↦ hint_f _), Finset.mul_sum]
    simp only [ConeMeasure.coe_smul, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum_coneMeasure_fn Finset.univ _ _ fun j _ ↦ by
      simp only [ConeMeasure.coe_smul, ConeMeasure.coe_dirac]
      exact (integrable_dirac (eNorm_lt_top (x := _))).smul_measure ENNReal.coe_ne_top]
    simp only [ConeMeasure.coe_smul, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul, ConeMeasure.coe_dirac, integral_dirac, leftTranslate_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hstep2 : ∀ (m : ℕ) (a : Fin m → ℝ≥0) (x : Fin m → K) (ω : ConeMeasure K),
      ∫ z, f z ∂(ConeConv.conv (∑ i, a i • ConeMeasure.dirac (x i)) ω : Measure K) =
        ∫ u, ∫ v, leftTranslate hprob u f v ∂(ω : Measure K)
          ∂((∑ i, a i • ConeMeasure.dirac (x i) : ConeMeasure K) : Measure K) := by
    intro m a x ω; let μ₀ : ConeMeasure K := ∑ i, a i • ConeMeasure.dirac (x i)
    have hR_eq : ∀ ρ : ConeMeasure K,
        (∫ u, ∫ v, leftTranslate hprob u f v ∂(ρ : Measure K) ∂(μ₀ : Measure K)) =
          ∑ i : Fin m, (a i : ℂ) * ∫ v, leftTranslate hprob (x i) f v ∂(ρ : Measure K) := fun ρ ↦ by
      dsimp only [μ₀]; rw [integral_finsetSum_coneMeasure_fn Finset.univ _ _ fun i _ ↦ by
        simp only [ConeMeasure.coe_smul, ConeMeasure.coe_dirac]
        exact (integrable_dirac (eNorm_lt_top (x := _))).smul_measure ENNReal.coe_ne_top]
      simp only [ConeMeasure.coe_smul, integral_smul_nnreal_measure, NNReal.smul_def,
        Complex.real_smul, ConeMeasure.coe_dirac, integral_dirac]
    have hR_cont : Continuous (fun ρ : ConeMeasure K ↦
        ∫ u, ∫ v, leftTranslate hprob u f v ∂(ρ : Measure K) ∂(μ₀ : Measure K)) := by
      simp_rw [hR_eq]; exact continuous_finsetSum Finset.univ _ fun _ _ ↦
        continuous_const.mul (ConeMeasure.continuous_integral_boundedContinuous _)
    exact ((isClosed_eq ((ConeMeasure.continuous_integral_boundedContinuous f).comp
      (LeftTopologicalSemihypergroup.continuous_conv_left μ₀)) hR_cont).closure_subset_iff.mpr
      (by rintro _ ⟨n, b, y, rfl⟩; exact hstep1 m n a x b y)) (ConeMeasure.dense_finiteSupportSet ω)
  let g : K →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u ↦ ∫ z, f z ∂(ConeConv.conv (ConeMeasure.dirac u) ν : Measure K))
    ((ConeMeasure.continuous_integral_boundedContinuous f).comp
      ((RightTopologicalSemihypergroup.continuous_conv_right ν).comp ConeMeasure.continuous_dirac))
    (‖f‖ * ν.mass) (fun u ↦ by
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
      have hd : Set.EqOn (fun ρ : ConeMeasure K ↦ (ConeConv.conv (ConeMeasure.dirac u) ρ).mass)
          ConeMeasure.mass ConeMeasure.finiteSupportSet := by
        rintro _ ⟨n, b, y, rfl⟩; simp only [conv_finsetSum_right, ConeConv.conv_smul_right,
          ConeMeasure.mass_finsetSum, ConeMeasure.mass_smul, ConeMeasure.mass_dirac, mul_one]
        exact Finset.sum_congr rfl fun j _ ↦ by have hm := hprob u (y j); rw [hm, mul_one]
      exact (((isClosed_eq (ConeMeasure.continuous_mass.comp
        (LeftTopologicalSemihypergroup.continuous_conv_left (ConeMeasure.dirac u)))
        ConeMeasure.continuous_mass).closure_subset_iff.mpr hd)
        (ConeMeasure.dense_finiteSupportSet ν)).le)
  have hR_cont : Continuous (fun ω : ConeMeasure K ↦
      ∫ u, ∫ v, leftTranslate hprob u f v ∂(ν : Measure K) ∂(ω : Measure K)) := by
    have : (fun ω : ConeMeasure K ↦
        ∫ u, ∫ v, leftTranslate hprob u f v ∂(ν : Measure K) ∂(ω : Measure K)) =
        fun ω : ConeMeasure K ↦ ∫ u, g u ∂(ω : Measure K) := by
      funext ω; congr 1; funext u
      exact (by simpa [g] using (hstep2 1 (fun _ ↦ 1) (fun _ ↦ u) ν).symm :
        ∫ v, leftTranslate hprob u f v ∂(ν : Measure K) = g u)
    rw [this]; exact ConeMeasure.continuous_integral_boundedContinuous g
  exact ((isClosed_eq ((ConeMeasure.continuous_integral_boundedContinuous f).comp
    (RightTopologicalSemihypergroup.continuous_conv_right ν)) hR_cont).closure_subset_iff.mpr
    (by rintro _ ⟨m, a, x, rfl⟩; exact hstep2 m a x ν)) (ConeMeasure.dense_finiteSupportSet μ)

/-- Left and right translation operators commute on $C_b(K, \mathbb{C})$:
$L_x (R_y f) = R_y (L_x f)$. -/
theorem leftTranslate_rightTranslate_comm [SemitopologicalSemihypergroup K] (hprob : DiracProb K)
    (x y : K) (f : K →ᵇ ℂ) :
    leftTranslate hprob x (rightTranslate hprob y f) =
      rightTranslate hprob y (leftTranslate hprob x f) := by
  ext z
  have hL := integral_conv hprob f
    (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac z)) (ConeMeasure.dirac y)
  have hR := integral_conv hprob f
    (ConeMeasure.dirac x) (ConeConv.conv (ConeMeasure.dirac z) (ConeMeasure.dirac y))
  simp only [ConeMeasure.coe_dirac, integral_dirac, leftTranslate_apply] at hL hR
  simp only [leftTranslate_apply, rightTranslate_apply]
  rw [← hL, ← hR]
  exact congrArg (fun ρ : ConeMeasure K ↦ ∫ w, f w ∂(ρ : Measure K))
    (ConeConv.conv_assoc (ConeMeasure.dirac x) (ConeMeasure.dirac z) (ConeMeasure.dirac y))

/-- Integrating left translates against a Dirac convolution gives iterated left translation:
$\int_K (L_\zeta f)(y) \, d(\delta_s * \delta_t)(\zeta) = L_t(L_s f)(y)$. -/
theorem integral_leftTranslate_conv_dirac [SemitopologicalSemihypergroup K] (hprob : DiracProb K)
    (s t y : K) (f : K →ᵇ ℂ) :
    ∫ ζ, leftTranslate hprob ζ f y
        ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K) =
      leftTranslate hprob t (leftTranslate hprob s f) y := by
  have hL := integral_conv hprob f
    (ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t)) (ConeMeasure.dirac y)
  have hR := integral_conv hprob f
    (ConeMeasure.dirac s) (ConeConv.conv (ConeMeasure.dirac t) (ConeMeasure.dirac y))
  simp only [ConeMeasure.coe_dirac, integral_dirac, leftTranslate_apply] at hL hR
  simp only [leftTranslate_apply]
  rw [← hL, ← hR]
  exact congrArg (fun ρ : ConeMeasure K ↦ ∫ w, f w ∂(ρ : Measure K))
    (ConeConv.conv_assoc (ConeMeasure.dirac s) (ConeMeasure.dirac t) (ConeMeasure.dirac y))

/-- Integrating right translates against a Dirac convolution gives iterated right translation:
$\int_K (R_\zeta f)(x) \, d(\delta_s * \delta_t)(\zeta) = R_s(R_t f)(x)$. -/
theorem integral_rightTranslate_conv_dirac [SemitopologicalSemihypergroup K]
    (hprob : DiracProb K) (s t x : K) (f : K →ᵇ ℂ) :
    ∫ ζ, rightTranslate hprob ζ f x
        ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K) =
      rightTranslate hprob s (rightTranslate hprob t f) x := by
  have hL := integral_conv hprob f
    (ConeMeasure.dirac x) (ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t))
  have hR := integral_conv hprob f
    (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac s)) (ConeMeasure.dirac t)
  simp only [ConeMeasure.coe_dirac, integral_dirac, leftTranslate_apply] at hL hR
  simp only [rightTranslate_apply]
  rw [← hL, ← hR]
  exact congrArg (fun ρ : ConeMeasure K ↦ ∫ w, f w ∂(ρ : Measure K))
    (ConeConv.conv_assoc (ConeMeasure.dirac x) (ConeMeasure.dirac s) (ConeMeasure.dirac t)).symm

end Translates

/-! ### Part 2: Uniformly Continuous and Almost Periodic Functions -/

private lemma continuous_of_uniform_approx {K E : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] {T : K → E → E} (hT_sub : ∀ x f g, ‖T x f - T x g‖ ≤ ‖f - g‖)
    {f : E} (happrox : ∀ ε > 0, ∃ g : E, Continuous (fun x ↦ T x g) ∧ dist f g < ε) :
    Continuous (fun x : K ↦ T x f) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  obtain ⟨g, hg_cont, hfg⟩ := happrox (ε / 3) (by positivity)
  have hbound : ∀ z : K, dist (T z f) (T z g) < ε / 3 := fun z ↦
    (dist_eq_norm (T z f) (T z g) ▸ hT_sub z f g).trans_lt (dist_eq_norm f g ▸ hfg)
  filter_upwards [Metric.continuousAt_iff'.mp hg_cont.continuousAt (ε / 3) (by positivity)]
    with x hx
  have h1 := hbound x; have h2 := hbound x₀; rw [dist_comm] at h2
  linarith [dist_triangle4 (T x f) (T x g) (T x₀ g) (T x₀ f)]

private lemma isCompact_closure_range_of_approx {K E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    {T : K → E → E} (hT_sub : ∀ x f g, ‖T x f - T x g‖ ≤ ‖f - g‖)
    {f : E} (happrox : ∀ ε > 0, ∃ g : E,
      IsCompact (closure (Set.range fun x ↦ T x g)) ∧ dist f g < ε) :
    IsCompact (closure (Set.range fun x : K ↦ T x f)) := by
  refine (TotallyBounded.closure
    (Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_)).isCompact_of_isClosed isClosed_closure
  obtain ⟨g, hg_comp, hfg⟩ := happrox (ε / 3) (by positivity)
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hg_comp.totallyBounded (ε / 3)
    (by positivity)
  refine ⟨t, ht_fin, ?_⟩; rintro _ ⟨x, rfl⟩
  obtain ⟨h, hht, hxh⟩ := Set.mem_iUnion₂.mp (ht_cov (subset_closure ⟨x, rfl⟩))
  refine Set.mem_iUnion₂.mpr ⟨h, hht, ?_⟩; rw [Metric.mem_ball] at hxh ⊢
  have h1 : dist (T x f) (T x g) < ε / 3 :=
    (dist_eq_norm (T x f) (T x g) ▸ hT_sub x f g).trans_lt (dist_eq_norm f g ▸ hfg)
  linarith [dist_triangle (T x f) (T x g) h]

lemma isCompact_closure_range_of_image {α β γ : Type*} [TopologicalSpace β]
    [TopologicalSpace γ] [T2Space γ] {φ : α → β} {ψ : α → γ} {Φ : β → γ}
    (hφ : IsCompact (closure (Set.range φ))) (hΦ : Continuous Φ)
    (hcomm : ∀ x : α, ψ x = Φ (φ x)) : IsCompact (closure (Set.range ψ)) :=
  (hφ.image hΦ).of_isClosed_subset isClosed_closure ((hφ.image hΦ).isClosed.closure_subset_iff.mpr
    (by rintro _ ⟨x, rfl⟩; exact ⟨φ x, subset_closure ⟨x, rfl⟩, (hcomm x).symm⟩))

section UCAP

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [LocallyCompactSpace K] [T2Space K] [BorelSpace K] [SemitopologicalSemihypergroup K]
  (hprob : DiracProb K)

private lemma leftTranslate_sub_norm_le (x : K) (f g : K →ᵇ ℂ) :
    ‖leftTranslate hprob x f - leftTranslate hprob x g‖ ≤ ‖f - g‖ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (leftTranslate hprob x g), ← leftTranslate_smul,
    ← leftTranslate_add, neg_one_smul, ← sub_eq_add_neg]
  exact norm_leftTranslate_le hprob x _

private lemma rightTranslate_sub_norm_le (y : K) (f g : K →ᵇ ℂ) :
    ‖rightTranslate hprob y f - rightTranslate hprob y g‖ ≤ ‖f - g‖ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (rightTranslate hprob y g), ← rightTranslate_smul,
    ← rightTranslate_add, neg_one_smul, ← sub_eq_add_neg]
  exact norm_rightTranslate_le hprob y _

/-- The subspace $\mathrm{UC}(K) \subseteq C_b(K, \mathbb{C})$ of uniformly continuous functions,
consisting of those $f \in C_b(K, \mathbb{C})$ for which both $x \mapsto L_x f$ and
$y \mapsto R_y f$ are norm-continuous maps $K \to C_b(K, \mathbb{C})$. -/
def UC : Submodule ℂ (K →ᵇ ℂ) where
  carrier := {f : K →ᵇ ℂ |
    Continuous (fun x : K ↦ leftTranslate hprob x f) ∧
    Continuous (fun y : K ↦ rightTranslate hprob y f)}
  zero_mem' :=
    ⟨by have h0 : (fun x : K ↦ leftTranslate hprob x 0) = fun _ ↦ 0 :=
          funext fun _ ↦ BoundedContinuousFunction.ext fun _ ↦ by simp
        rw [h0]; exact continuous_const,
     by have h0 : (fun y : K ↦ rightTranslate hprob y 0) = fun _ ↦ 0 :=
          funext fun _ ↦ BoundedContinuousFunction.ext fun _ ↦ by simp
        rw [h0]; exact continuous_const⟩
  add_mem' {f g} hf hg :=
    ⟨by simp only [leftTranslate_add]; exact hf.1.add hg.1,
     by simp only [rightTranslate_add]; exact hf.2.add hg.2⟩
  smul_mem' c {f} hf :=
    ⟨by simp only [leftTranslate_smul]; exact hf.1.const_smul c,
     by simp only [rightTranslate_smul]; exact hf.2.const_smul c⟩

theorem mem_UC_iff {f : K →ᵇ ℂ} :
    f ∈ UC hprob ↔
      Continuous (fun x : K ↦ leftTranslate hprob x f) ∧
      Continuous (fun y : K ↦ rightTranslate hprob y f) := Iff.rfl

/-- $\mathrm{UC}(K)$ is norm-closed in $C_b(K, \mathbb{C})$. -/
theorem isClosed_UC : IsClosed (UC hprob : Set (K →ᵇ ℂ)) := by
  rw [isClosed_iff_nhds]; intro f hf
  have happrox : ∀ ε > 0, ∃ g ∈ UC hprob, dist f g < ε := fun ε hε ↦ by
    obtain ⟨g, hg_ball, hg_uc⟩ := hf (Metric.ball f ε) (Metric.ball_mem_nhds f hε)
    exact ⟨g, hg_uc, by simpa [dist_comm] using Metric.mem_ball.mp hg_ball⟩
  exact ⟨continuous_of_uniform_approx (leftTranslate_sub_norm_le hprob)
      fun ε hε ↦ let ⟨g, hg, hfg⟩ := happrox ε hε; ⟨g, hg.1, hfg⟩,
    continuous_of_uniform_approx (rightTranslate_sub_norm_le hprob)
      fun ε hε ↦ let ⟨g, hg, hfg⟩ := happrox ε hε; ⟨g, hg.2, hfg⟩⟩

/-- The constant function $1$ belongs to $\mathrm{UC}(K)$. -/
theorem one_mem_UC : (1 : K →ᵇ ℂ) ∈ UC hprob := by
  have hl : (fun x : K ↦ leftTranslate hprob x 1) = fun _ ↦ 1 :=
    funext fun x ↦ BoundedContinuousFunction.ext fun y ↦ by
      have hm : (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y)).mass = 1 :=
        ConeMeasure.mem_probSet.mp (hprob x y)
      rw [ConeMeasure.mass_def] at hm
      simp only [leftTranslate_apply, FunLike.coe_one, Pi.one_apply,
        integral_const, Complex.real_smul, mul_one, Complex.ofReal_eq_one]
      exact hm
  have hr : (fun y : K ↦ rightTranslate hprob y 1) = fun _ ↦ 1 :=
    funext fun y ↦ BoundedContinuousFunction.ext fun x ↦ by
      have hm : (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y)).mass = 1 :=
        ConeMeasure.mem_probSet.mp (hprob x y)
      rw [ConeMeasure.mass_def] at hm
      simp only [rightTranslate_apply, FunLike.coe_one, Pi.one_apply,
        integral_const, Complex.real_smul, mul_one, Complex.ofReal_eq_one]
      exact hm
  rw [mem_UC_iff, hl, hr]; exact ⟨continuous_const, continuous_const⟩

/-- The subspace $\mathrm{AP}(K) \subseteq C_b(K, \mathbb{C})$ of almost periodic functions,
consisting of those $f \in C_b(K, \mathbb{C})$ whose left and right translate orbits have
norm-compact closures in $C_b(K, \mathbb{C})$. -/
def AP : Submodule ℂ (K →ᵇ ℂ) where
  carrier := {f : K →ᵇ ℂ |
    IsCompact (closure (Set.range fun x : K ↦ leftTranslate hprob x f)) ∧
    IsCompact (closure (Set.range fun y : K ↦ rightTranslate hprob y f))}
  zero_mem' :=
    ⟨isCompact_closure_range_of_image (φ := fun _ : K ↦ (0 : K →ᵇ ℂ))
        ((isCompact_singleton (x := (0 : K →ᵇ ℂ))).of_isClosed_subset isClosed_closure
          (isClosed_singleton.closure_subset_iff.mpr (by rintro _ ⟨_, rfl⟩; rfl)))
        continuous_id (fun _ ↦ BoundedContinuousFunction.ext fun _ ↦ by simp),
     isCompact_closure_range_of_image (φ := fun _ : K ↦ (0 : K →ᵇ ℂ))
        ((isCompact_singleton (x := (0 : K →ᵇ ℂ))).of_isClosed_subset isClosed_closure
          (isClosed_singleton.closure_subset_iff.mpr (by rintro _ ⟨_, rfl⟩; rfl)))
        continuous_id (fun _ ↦ BoundedContinuousFunction.ext fun _ ↦ by simp)⟩
  add_mem' {f g} hf hg :=
    ⟨(hf.1.add hg.1).of_isClosed_subset isClosed_closure
        ((hf.1.add hg.1).isClosed.closure_subset_iff.mpr (by
          rintro _ ⟨x, rfl⟩; exact ⟨_, subset_closure ⟨x, rfl⟩, _, subset_closure ⟨x, rfl⟩,
            (leftTranslate_add hprob x f g).symm⟩)),
     (hf.2.add hg.2).of_isClosed_subset isClosed_closure
        ((hf.2.add hg.2).isClosed.closure_subset_iff.mpr (by
          rintro _ ⟨y, rfl⟩; exact ⟨_, subset_closure ⟨y, rfl⟩, _, subset_closure ⟨y, rfl⟩,
            (rightTranslate_add hprob y f g).symm⟩))⟩
  smul_mem' c {f} hf :=
    ⟨isCompact_closure_range_of_image hf.1 (continuous_const_smul c)
        (fun x ↦ leftTranslate_smul hprob x c f),
     isCompact_closure_range_of_image hf.2 (continuous_const_smul c)
        (fun y ↦ rightTranslate_smul hprob y c f)⟩

theorem mem_AP_iff {f : K →ᵇ ℂ} :
    f ∈ AP hprob ↔
      IsCompact (closure (Set.range fun x : K ↦ leftTranslate hprob x f)) ∧
      IsCompact (closure (Set.range fun y : K ↦ rightTranslate hprob y f)) := Iff.rfl

/-- $\mathrm{AP}(K)$ is norm-closed in $C_b(K, \mathbb{C})$. -/
theorem isClosed_AP : IsClosed (AP hprob : Set (K →ᵇ ℂ)) := by
  rw [isClosed_iff_nhds]; intro f hf
  have happrox : ∀ ε > 0, ∃ g ∈ AP hprob, dist f g < ε := fun ε hε ↦ by
    obtain ⟨g, hg_ball, hg_ap⟩ := hf (Metric.ball f ε) (Metric.ball_mem_nhds f hε)
    exact ⟨g, hg_ap, by simpa [dist_comm] using Metric.mem_ball.mp hg_ball⟩
  rw [SetLike.mem_coe, mem_AP_iff]
  exact ⟨isCompact_closure_range_of_approx (leftTranslate_sub_norm_le hprob)
      fun ε hε ↦ let ⟨g, hg, hfg⟩ := happrox ε hε; ⟨g, (mem_AP_iff hprob).mp hg |>.1, hfg⟩,
    isCompact_closure_range_of_approx (rightTranslate_sub_norm_le hprob)
      fun ε hε ↦ let ⟨g, hg, hfg⟩ := happrox ε hε; ⟨g, (mem_AP_iff hprob).mp hg |>.2, hfg⟩⟩

/-- The constant function $1$ belongs to $\mathrm{AP}(K)$. -/
theorem one_mem_AP : (1 : K →ᵇ ℂ) ∈ AP hprob := by
  rw [mem_AP_iff]
  exact ⟨isCompact_closure_range_of_image (φ := fun _ : K ↦ (1 : K →ᵇ ℂ))
      ((isCompact_singleton (x := (1 : K →ᵇ ℂ))).of_isClosed_subset isClosed_closure
        (isClosed_singleton.closure_subset_iff.mpr (by rintro _ ⟨_, rfl⟩; rfl)))
      continuous_id (fun x ↦ BoundedContinuousFunction.ext fun y ↦ by
        have hm : (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y)).mass = 1 :=
          ConeMeasure.mem_probSet.mp (hprob x y)
        rw [ConeMeasure.mass_def] at hm
        simp only [leftTranslate_apply, id_eq, FunLike.coe_one, Pi.one_apply,
          integral_const, Complex.real_smul, mul_one, Complex.ofReal_eq_one]
        exact hm),
   isCompact_closure_range_of_image (φ := fun _ : K ↦ (1 : K →ᵇ ℂ))
      ((isCompact_singleton (x := (1 : K →ᵇ ℂ))).of_isClosed_subset isClosed_closure
        (isClosed_singleton.closure_subset_iff.mpr (by rintro _ ⟨_, rfl⟩; rfl)))
      continuous_id (fun y ↦ BoundedContinuousFunction.ext fun x ↦ by
        have hm : (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y)).mass = 1 :=
          ConeMeasure.mem_probSet.mp (hprob x y)
        rw [ConeMeasure.mass_def] at hm
        simp only [rightTranslate_apply, id_eq, FunLike.coe_one, Pi.one_apply,
          integral_const, Complex.real_smul, mul_one, Complex.ofReal_eq_one]
        exact hm)⟩

/-- $\mathrm{AP}(K)$ is closed under pointwise complex conjugation (`star`). -/
theorem conj_mem_AP {f : K →ᵇ ℂ} (hf : f ∈ AP hprob) : star f ∈ AP hprob := by
  rw [mem_AP_iff] at hf ⊢
  exact ⟨isCompact_closure_range_of_image hf.1 continuous_star
      (fun _ ↦ BoundedContinuousFunction.ext fun _ ↦ integral_conj),
   isCompact_closure_range_of_image hf.2 continuous_star
      (fun _ ↦ BoundedContinuousFunction.ext fun _ ↦ integral_conj)⟩

omit [LocallyCompactSpace K] [T2Space K] [SemitopologicalSemihypergroup K] in
private lemma continuous_of_isCompact_closure_range_pi {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {φ : α → β →ᵇ ℂ} {ψ : β → α → ℂ}
    (hφ_comp : IsCompact (closure (Set.range φ))) (hψ_cont : ∀ y : β, Continuous (ψ y))
    (hswap : ∀ x y, φ x y = ψ y x) : Continuous φ := by
  let S := closure (Set.range φ); have : CompactSpace S := isCompact_iff_compactSpace.mp hφ_comp
  have hemb : IsClosedEmbedding (fun g : S ↦ fun y ↦ g.1 y) :=
    ((continuous_pi fun y ↦ (BoundedContinuousFunction.evalCLM ℂ y).continuous).comp
      continuous_subtype_val).isClosedEmbedding
      (fun _ _ h ↦ Subtype.ext (BoundedContinuousFunction.ext fun y ↦ congrFun h y))
  exact continuous_subtype_val.comp (hemb.isInducing.continuous_iff.mpr (continuous_pi fun y ↦ by
    have hfn : (fun x : α ↦ (⟨φ x, subset_closure ⟨x, rfl⟩⟩ : S).1 y) = ψ y :=
      funext fun x ↦ hswap x y
    dsimp only [Function.comp_apply]; rw [hfn]; exact hψ_cont y))

/-- Every almost periodic function is uniformly continuous: $\mathrm{AP}(K) \le \mathrm{UC}(K)$. -/
theorem AP_le_UC : AP hprob ≤ UC hprob := fun f hf ↦ by
  rw [mem_AP_iff] at hf; rw [mem_UC_iff]
  exact ⟨continuous_of_isCompact_closure_range_pi hf.1
      (fun y ↦ (rightTranslate hprob y f).continuous)
      (fun x y ↦ leftTranslate_apply_eq_rightTranslate_apply hprob x y f),
   continuous_of_isCompact_closure_range_pi hf.2
      (fun x ↦ (leftTranslate hprob x f).continuous)
      (fun y x ↦ (leftTranslate_apply_eq_rightTranslate_apply hprob x y f).symm)⟩

omit [LocallyCompactSpace K] [T2Space K] [SemitopologicalSemihypergroup K] in
/-- A continuous bounded map `K → E` whose range has compact closure in `E` is integrable with
respect to any finite Borel measure on `K`. -/
lemma integrable_of_compact_closure_range {E : Type*} [NormedAddCommGroup E]
    {φ : K → E} (hφ_cont : Continuous φ)
    (hφ_comp : IsCompact (closure (Set.range φ)))
    {B : ℝ} (hφ_bound : ∀ ζ : K, ‖φ ζ‖ ≤ B)
    (ρ : Measure K) [IsFiniteMeasure ρ] : Integrable φ ρ := by
  let S := closure (Set.range φ)
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hφ_comp
  have _ : SecondCountableTopology S := inferInstance
  let φS : K → S := fun x ↦ ⟨φ x, subset_closure ⟨x, rfl⟩⟩
  have hφS : Continuous φS := hφ_cont.subtype_mk _
  exact Integrable.of_bound
    (continuous_subtype_val.comp_aestronglyMeasurable hφS.aestronglyMeasurable)
    B (Eventually.of_forall hφ_bound)

omit [LocallyCompactSpace K] [T2Space K] [SemitopologicalSemihypergroup K] in
private lemma isCompact_closure_integral_orbit {φ : K → K →ᵇ ℂ} (hφ_cont : Continuous φ)
    {B : ℝ} (hφ_bound : ∀ ζ : K, ‖φ ζ‖ ≤ B) (hφ_comp : IsCompact (closure (Set.range φ)))
    {ψ : K → K →ᵇ ℂ} (hψ_eq : ∀ t : K, ∃ ρ : ConeMeasure K,
      ρ ∈ ConeMeasure.probSet ∧ ψ t = ∫ ζ, φ ζ ∂(ρ : Measure K)) :
    IsCompact (closure (Set.range ψ)) := by
  let S := closure (Set.range φ); let H := closure (convexHull ℝ S)
  have hH_comp : IsCompact H :=
    hφ_comp.totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure
  have hsub : Set.range ψ ⊆ H := by
    rintro _ ⟨t, rfl⟩; obtain ⟨ρ, hρ_prob, hψt⟩ := hψ_eq t
    have : IsProbabilityMeasure (ρ : Measure K) :=
      ConeMeasure.isProbabilityMeasure_of_mem_probSet hρ_prob
    rw [hψt]; exact (convex_convexHull ℝ S).closure.integral_mem isClosed_closure
      (Eventually.of_forall fun ζ ↦
        subset_closure (subset_convexHull ℝ S (subset_closure ⟨ζ, rfl⟩)))
      (integrable_of_compact_closure_range hφ_cont hφ_comp hφ_bound (ρ : Measure K))
  exact hH_comp.of_isClosed_subset isClosed_closure (isClosed_closure.closure_subset_iff.mpr hsub)

private lemma continuous_leftTranslate (s : K) : Continuous (leftTranslate hprob s) :=
  continuous_iff_continuousAt.mpr fun f₀ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun {f} hf ↦
      (dist_eq_norm (leftTranslate hprob s f) (leftTranslate hprob s f₀) ▸
        leftTranslate_sub_norm_le hprob s f f₀).trans_lt (dist_eq_norm f f₀ ▸ hf)⟩

private lemma continuous_rightTranslate (t : K) : Continuous (rightTranslate hprob t) :=
  continuous_iff_continuousAt.mpr fun f₀ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun {f} hf ↦
      (dist_eq_norm (rightTranslate hprob t f) (rightTranslate hprob t f₀) ▸
        rightTranslate_sub_norm_le hprob t f f₀).trans_lt (dist_eq_norm f f₀ ▸ hf)⟩

/-- $\mathrm{AP}(K)$ is invariant under left translations: $f \in \mathrm{AP}(K) \implies
L_s f \in \mathrm{AP}(K)$. -/
theorem leftTranslate_mem_AP {f : K →ᵇ ℂ} (hf : f ∈ AP hprob) (s : K) :
    leftTranslate hprob s f ∈ AP hprob := by
  have huc := (mem_UC_iff hprob).mp (AP_le_UC hprob hf)
  have hap := (mem_AP_iff hprob).mp hf
  rw [mem_AP_iff]
  exact ⟨isCompact_closure_integral_orbit huc.1
      (fun ζ ↦ norm_leftTranslate_le hprob ζ f) hap.1 fun t ↦
      ⟨ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t), hprob s t, by
        ext y
        change (leftTranslate hprob t (leftTranslate hprob s f)) y =
          (BoundedContinuousFunction.evalCLM ℂ y)
            (∫ ζ, leftTranslate hprob ζ f
              ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K))
        rw [← (BoundedContinuousFunction.evalCLM ℂ y).integral_comp_comm
          (integrable_of_compact_closure_range huc.1 hap.1
            (fun ζ ↦ norm_leftTranslate_le hprob ζ f) _)]
        exact (integral_leftTranslate_conv_dirac hprob s t y f).symm⟩,
   isCompact_closure_range_of_image hap.2 (continuous_leftTranslate hprob s)
      (fun y ↦ (leftTranslate_rightTranslate_comm hprob s y f).symm)⟩

/-- $\mathrm{AP}(K)$ is invariant under right translations: $f \in \mathrm{AP}(K) \implies
R_t f \in \mathrm{AP}(K)$. -/
theorem rightTranslate_mem_AP {f : K →ᵇ ℂ} (hf : f ∈ AP hprob) (t : K) :
    rightTranslate hprob t f ∈ AP hprob := by
  have huc := (mem_UC_iff hprob).mp (AP_le_UC hprob hf)
  have hap := (mem_AP_iff hprob).mp hf
  rw [mem_AP_iff]
  exact ⟨isCompact_closure_range_of_image hap.1 (continuous_rightTranslate hprob t)
      (fun x ↦ leftTranslate_rightTranslate_comm hprob x t f),
   isCompact_closure_integral_orbit huc.2
      (fun ζ ↦ norm_rightTranslate_le hprob ζ f) hap.2 fun s ↦
      ⟨ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t), hprob s t, by
        ext x
        change (rightTranslate hprob s (rightTranslate hprob t f)) x =
          (BoundedContinuousFunction.evalCLM ℂ x)
            (∫ ζ, rightTranslate hprob ζ f
              ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K))
        rw [← (BoundedContinuousFunction.evalCLM ℂ x).integral_comp_comm
          (integrable_of_compact_closure_range huc.2 hap.2
            (fun ζ ↦ norm_rightTranslate_le hprob ζ f) _)]
        exact (integral_rightTranslate_conv_dirac hprob s t x f).symm⟩⟩

end UCAP

/-! ### Part 3: Subspace Means and Left Amenability of Commutative Semihypergroups -/

section MeansAndAmenability

variable {K : Type*} [TopologicalSpace K]

/-- A mean on a subspace $F \subseteq C_b(K, \mathbb{C})$ containing the constant function $1$: a
bounded linear functional $m \in F^*$ of norm $1$ satisfying $m(1) = 1$. -/
def SubspaceMean (F : Submodule ℂ (K →ᵇ ℂ)) : Type _ :=
  {m : StrongDual ℂ F // ‖m‖ = 1 ∧ ∀ h1 : (1 : K →ᵇ ℂ) ∈ F, m ⟨(1 : K →ᵇ ℂ), h1⟩ = 1}

/-- The set of means on $F$ embedded into `WeakDual ℂ F`. -/
def subspaceMeanSet (F : Submodule ℂ (K →ᵇ ℂ)) : Set (WeakDual ℂ F) :=
  {m : WeakDual ℂ F |
    ‖WeakDual.toStrongDual m‖ = 1 ∧ ∀ h1 : (1 : K →ᵇ ℂ) ∈ F, m ⟨(1 : K →ᵇ ℂ), h1⟩ = 1}

lemma norm_eq_one_of_apply_one [Nonempty K] {F : Submodule ℂ (K →ᵇ ℂ)}
    (h1 : (1 : K →ᵇ ℂ) ∈ F) {m : StrongDual ℂ F} (hle : ‖m‖ ≤ 1)
    (hm1 : m ⟨(1 : K →ᵇ ℂ), h1⟩ = 1) : ‖m‖ = 1 :=
  le_antisymm hle (by
    have hnorm1 : ‖(⟨(1 : K →ᵇ ℂ), h1⟩ : F)‖ = 1 := by
      change ‖(1 : K →ᵇ ℂ)‖ = 1; exact norm_one
    calc 1 = ‖m ⟨(1 : K →ᵇ ℂ), h1⟩‖ := by rw [hm1, norm_one]
      _ ≤ ‖m‖ * ‖(⟨(1 : K →ᵇ ℂ), h1⟩ : F)‖ := m.le_opNorm _
      _ = ‖m‖ := by rw [hnorm1, mul_one])

/-- The set of means on a subspace $F$ containing $1$ is weak*-compact in `WeakDual ℂ F`. -/
theorem isCompact_subspaceMean [Nonempty K] {F : Submodule ℂ (K →ᵇ ℂ)}
    (h1 : (1 : K →ᵇ ℂ) ∈ F) : IsCompact (subspaceMeanSet F) := by
  have heq : subspaceMeanSet F =
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ F) 1) ∩
        {m : WeakDual ℂ F | m ⟨(1 : K →ᵇ ℂ), h1⟩ = 1} := by
    ext m; simp only [subspaceMeanSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      mem_closedBall_zero_iff]
    exact ⟨fun ⟨hn, hm1⟩ ↦ ⟨hn.le, hm1 h1⟩,
      fun ⟨hle, hm1⟩ ↦ ⟨norm_eq_one_of_apply_one h1 hle hm1, fun _ ↦ hm1⟩⟩
  rw [heq]; exact (WeakDual.isCompact_closedBall 0 1).inter_right
    (isClosed_eq (WeakDual.eval_continuous _) continuous_const)

/-- The set of means on a subspace $F$ containing $1$ is convex over $\mathbb{R}$. -/
theorem convex_subspaceMean [Nonempty K] {F : Submodule ℂ (K →ᵇ ℂ)}
    (h1 : (1 : K →ᵇ ℂ) ∈ F) : Convex ℝ (subspaceMeanSet F) := fun m₁ hm₁ m₂ hm₂ a b ha hb hab ↦ by
  have hm1_val : ∀ h1' : (1 : K →ᵇ ℂ) ∈ F, (a • m₁ + b • m₂) ⟨(1 : K →ᵇ ℂ), h1'⟩ = 1 :=
    fun h1' ↦ by
      change (a : ℂ) * m₁ ⟨(1 : K →ᵇ ℂ), h1'⟩ + (b : ℂ) * m₂ ⟨(1 : K →ᵇ ℂ), h1'⟩ = 1
      rw [hm₁.2 h1', hm₂.2 h1']; norm_cast; linarith
  refine ⟨norm_eq_one_of_apply_one h1 ?_ (hm1_val h1), hm1_val⟩
  refine ((a • WeakDual.toStrongDual m₁ + b • WeakDual.toStrongDual m₂).opNorm_le_bound
    zero_le_one fun f ↦ ?_)
  calc ‖(a • WeakDual.toStrongDual m₁ + b • WeakDual.toStrongDual m₂) f‖
      ≤ ‖(a : ℂ) * m₁ f‖ + ‖(b : ℂ) * m₂ f‖ := norm_add_le _ _
    _ = a * ‖m₁ f‖ + b * ‖m₂ f‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (‖WeakDual.toStrongDual m₁‖ * ‖f‖) + b * (‖WeakDual.toStrongDual m₂‖ * ‖f‖) :=
        add_le_add (mul_le_mul_of_nonneg_left ((WeakDual.toStrongDual m₁).le_opNorm f) ha)
          (mul_le_mul_of_nonneg_left ((WeakDual.toStrongDual m₂).le_opNorm f) hb)
    _ = 1 * ‖f‖ := by rw [hm₁.1, hm₂.1]; linear_combination ‖f‖ * hab

/-- Point evaluation at $x \in K$ defines a mean on any subspace $F \subseteq C_b(K, \mathbb{C})$
containing $1$. -/
def pointEvalMean (F : Submodule ℂ (K →ᵇ ℂ)) (h1 : (1 : K →ᵇ ℂ) ∈ F) (x : K) :
    SubspaceMean F :=
  have _ : Nonempty K := ⟨x⟩
  ⟨(BoundedContinuousFunction.evalCLM ℂ x).comp F.subtypeL,
    ⟨norm_eq_one_of_apply_one h1 (LinearMap.mkContinuous_norm_le _ zero_le_one
        (fun f ↦ by simpa using (f : K →ᵇ ℂ).norm_coe_le_norm x)) (by simp),
      fun _ ↦ by simp⟩⟩

@[simp] theorem pointEvalMean_apply (F : Submodule ℂ (K →ᵇ ℂ)) (h1 : (1 : K →ᵇ ℂ) ∈ F) (x : K)
    (f : F) : (pointEvalMean F h1 x).1 f = (f : K →ᵇ ℂ) x := rfl

section SemitopologicalAmenability

variable [MeasurableSpace K] [LocallyCompactSpace K] [T2Space K] [BorelSpace K]
  [SemitopologicalSemihypergroup K] (hprob : DiracProb K)

/-- A mean $m$ on $\mathrm{AP}(K)$ is *left-invariant* if $m(L_x f) = m(f)$ for all $x \in K$
and $f \in \mathrm{AP}(K)$. -/
def IsLeftInvariantMean (m : SubspaceMean (AP hprob)) : Prop :=
  ∀ (x : K) (f : AP hprob),
    m.1 ⟨leftTranslate hprob x f.1, leftTranslate_mem_AP hprob f.2 x⟩ = m.1 f

/-- A mean $m$ on $C_b(K, \mathbb{C})$ (`⊤ : Submodule ℂ (K →ᵇ ℂ)`) is *left-invariant* if
$m(L_x f) = m(f)$ for all $x \in K$ and $f \in C_b(K, \mathbb{C})$. -/
def IsLeftInvariantMeanAll (m : SubspaceMean (⊤ : Submodule ℂ (K →ᵇ ℂ))) : Prop :=
  ∀ (x : K) (f : K →ᵇ ℂ),
    m.1 ⟨leftTranslate hprob x f, Submodule.mem_top⟩ = m.1 ⟨f, Submodule.mem_top⟩

private def leftTranslateTopCLM (x : K) :
    (⊤ : Submodule ℂ (K →ᵇ ℂ)) →L[ℂ] (⊤ : Submodule ℂ (K →ᵇ ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨leftTranslate hprob x f.1, Submodule.mem_top⟩
      map_add' := fun f g ↦ Subtype.ext (leftTranslate_add hprob x f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (leftTranslate_smul hprob x c f.1) }
    1 (fun f ↦ (norm_leftTranslate_le hprob x f.1).trans_eq (one_mul _).symm)

private def leftTranslateDualCLM (x : K) :
    WeakDual ℂ (⊤ : Submodule ℂ (K →ᵇ ℂ)) →L[ℝ] WeakDual ℂ (⊤ : Submodule ℂ (K →ᵇ ℂ)) :=
  { toFun := fun m ↦
      StrongDual.toWeakDual ((WeakDual.toStrongDual m).comp (leftTranslateTopCLM hprob x))
    map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
    map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
    cont := WeakDual.continuous_of_continuous_eval fun f ↦
      WeakDual.eval_continuous (leftTranslateTopCLM hprob x f) }

/-- **Left amenability of commutative semitopological semihypergroups on $C_b(K, \mathbb{C})$:**
every nonempty commutative semitopological semihypergroup whose Dirac convolutions are probability
measures admits a left-invariant mean on $C_b(K, \mathbb{C})$. -/
theorem exists_isLeftInvariantMeanAll_of_commutative [Nonempty K] [IsCommutative K] :
    ∃ m : SubspaceMean (⊤ : Submodule ℂ (K →ᵇ ℂ)), IsLeftInvariantMeanAll hprob m := by
  obtain ⟨x₀⟩ := ‹Nonempty K›
  let T (x : K) :
      WeakDual ℂ (⊤ : Submodule ℂ (K →ᵇ ℂ)) →ᴬ[ℝ] WeakDual ℂ (⊤ : Submodule ℂ (K →ᵇ ℂ)) :=
    (leftTranslateDualCLM hprob x).toContinuousAffineMap
  have hLtop_comm : ∀ (x y : K) (f : (⊤ : Submodule ℂ (K →ᵇ ℂ))),
      leftTranslateTopCLM hprob x (leftTranslateTopCLM hprob y f) =
        leftTranslateTopCLM hprob y (leftTranslateTopCLM hprob x f) := fun x y f ↦ by
    apply Subtype.ext
    have hcomm_lr : ∀ (z : K) (g : K →ᵇ ℂ), leftTranslate hprob z g = rightTranslate hprob z g :=
      fun z g ↦ by
        ext w; simp only [leftTranslate_apply, rightTranslate_apply]
        rw [IsCommutative.conv_comm (ConeMeasure.dirac z) (ConeMeasure.dirac w)]
    change leftTranslate hprob x (leftTranslate hprob y f.1) =
      leftTranslate hprob y (leftTranslate hprob x f.1)
    rw [hcomm_lr y f.1, hcomm_lr y (leftTranslate hprob x f.1),
      leftTranslate_rightTranslate_comm hprob x y f.1]
  have hT_maps : ∀ x : K,
      Set.MapsTo (T x) (subspaceMeanSet (⊤ : Submodule ℂ (K →ᵇ ℂ)))
        (subspaceMeanSet (⊤ : Submodule ℂ (K →ᵇ ℂ))) := by
    intro x m hm
    have hv1 : ∀ h1' : (1 : K →ᵇ ℂ) ∈ (⊤ : Submodule ℂ (K →ᵇ ℂ)),
        T x m ⟨(1 : K →ᵇ ℂ), h1'⟩ = 1 := fun _ ↦ by
      have h1_eq : leftTranslate hprob x 1 = 1 := BoundedContinuousFunction.ext fun y ↦ by
        have hxy : (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y)).mass = 1 :=
          ConeMeasure.mem_probSet.mp (hprob x y)
        rw [ConeMeasure.mass_def] at hxy
        simp only [leftTranslate_apply, FunLike.coe_one, Pi.one_apply,
          integral_const, Complex.real_smul, mul_one, Complex.ofReal_eq_one]
        exact hxy
      change m ⟨leftTranslate hprob x 1, Submodule.mem_top⟩ = 1
      simp only [h1_eq]; exact hm.2 Submodule.mem_top
    refine ⟨norm_eq_one_of_apply_one Submodule.mem_top ?_ (hv1 Submodule.mem_top), hv1⟩
    exact ((WeakDual.toStrongDual m).opNorm_comp_le _).trans
      ((mul_le_mul hm.1.le (LinearMap.mkContinuous_norm_le _ zero_le_one _)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  obtain ⟨z, hzX, hz_fix⟩ := exists_common_fixedPoint_commuting_continuousAffineMap
    (K := subspaceMeanSet (⊤ : Submodule ℂ (K →ᵇ ℂ)))
    ⟨StrongDual.toWeakDual (pointEvalMean _ Submodule.mem_top x₀).1,
      (pointEvalMean _ Submodule.mem_top x₀).2⟩
    (isCompact_subspaceMean Submodule.mem_top) (convex_subspaceMean Submodule.mem_top)
    T hT_maps (fun x y ↦ ContinuousAffineMap.ext fun m ↦ DFunLike.ext _ _ fun f ↦ by
      change m (leftTranslateTopCLM hprob y (leftTranslateTopCLM hprob x f)) =
        m (leftTranslateTopCLM hprob x (leftTranslateTopCLM hprob y f)); rw [hLtop_comm x y f])
  exact ⟨⟨WeakDual.toStrongDual z, hzX⟩, fun x f ↦
    congrArg (fun w : WeakDual ℂ (⊤ : Submodule ℂ (K →ᵇ ℂ)) ↦ w ⟨f, Submodule.mem_top⟩)
      (hz_fix x)⟩

/-- **Left amenability of commutative semitopological semihypergroups on $\mathrm{AP}(K)$:**
restricting the left-invariant mean on $C_b(K, \mathbb{C})$ yields a left-invariant mean on
$\mathrm{AP}(K)$. -/
theorem exists_isLeftInvariantMean_AP_of_commutative [Nonempty K] [IsCommutative K] :
    ∃ m : SubspaceMean (AP hprob), IsLeftInvariantMean hprob m := by
  obtain ⟨mAll, hmAll⟩ := exists_isLeftInvariantMeanAll_of_commutative hprob
  let incl : (AP hprob) →L[ℂ] (⊤ : Submodule ℂ (K →ᵇ ℂ)) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨f.1, Submodule.mem_top⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl } 1 (fun f ↦ by simp)
  let mAP : StrongDual ℂ (AP hprob) := mAll.1.comp incl
  refine ⟨⟨mAP, norm_eq_one_of_apply_one (one_mem_AP hprob)
    ((mAll.1.opNorm_comp_le incl).trans ((mul_le_mul mAll.2.1.le
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg incl) zero_le_one).trans_eq
        (mul_one 1)))
    (mAll.2.2 Submodule.mem_top), fun _ ↦ mAll.2.2 Submodule.mem_top⟩,
    fun x (f : AP hprob) ↦ hmAll x f.1⟩

end SemitopologicalAmenability

end MeansAndAmenability

end HarmonicAnalysis
