module

public import PaperLib.InformationTheory.Divergence.Contraction.ChannelContraction
public import PaperLib.InformationTheory.DifferentialPrivacy.LocalContraction

import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Total-Variation Contraction and Local Differential Privacy of Symmetric Channels

This module computes the exact total-variation contraction rate, Dobrushin ergodic coefficient,
and $\varepsilon$-local differential privacy threshold for the $q$-ary symmetric channel
`InformationTheory.symChannel` on any finite alphabet $\alpha$ with $q = |\alpha| \ge 2$.

## Main declarations

* `PaperLib.InformationTheory.measureReal_comp_symChannel_singleton`: exact output singleton
  probability of pushing forward a probability measure along `symChannel`.
* `PaperLib.InformationTheory.tvDist_comp_symChannel_eq`,
  `PaperLib.InformationTheory.etvDist_comp_symChannel_eq`,
  `PaperLib.InformationTheory.tvDist_comp_symChannel_pmf_eq`,
  `PaperLib.InformationTheory.etvDist_comp_symChannel_pmf_eq`: exact total-variation scaling
  identity $\mathrm{TV}(W \circ \mu, W \circ \nu) = |1 - p - p/(q-1)| \cdot \mathrm{TV}(\mu, \nu)$
  for probability measures and `PMF`s.
* `PaperLib.InformationTheory.tvDist_comp_symChannel_div_tvDist_eq`: uniform ratio attainment by
  every distinct pair of input probability measures $\mu \ne \nu$.
* `PaperLib.InformationTheory.dobrushinCoeff_symChannel`,
  `PaperLib.InformationTheory.ennrealDobrushinCoeff_symChannel`: closed-form Dobrushin ergodic
  coefficient $|1 - p - p/(q-1)|$ in $\mathbb{R}$ and $\mathbb{R}_{\ge 0}^\infty$.
* `PaperLib.InformationTheory.tvContractionCoeff_symChannel_of_exists_ne`,
  `PaperLib.InformationTheory.tvContractionCoeff_symChannel_univ`: exact total-variation
  contraction coefficient over any family containing two distinct probability measures and over
  all input probability measures.
* `PaperLib.InformationTheory.isLocalDPKernel_symChannel_iff`,
  `PaperLib.InformationTheory.isLocalDPKernel_symChannel`,
  `PaperLib.InformationTheory.dobrushinCoeff_symChannel_randomizedResponse`,
  `PaperLib.InformationTheory.tvContractionCoeff_symChannel_univ_randomizedResponse`: exact
  $\varepsilon$-local differential privacy characterization for `symChannel`, specialization to
  $q$-ary randomized response $p = (q-1)/(e^\varepsilon + q - 1)$, and its exact contraction
  rate $(e^\varepsilon - 1)/(e^\varepsilon + q - 1)$.
* `PaperLib.InformationTheory.exists_fin3_symChannel_contraction_and_ldp`: non-vacuity witness on
  `Fin 3` exhibiting strict total-variation contraction and $\varepsilon$-local differential
  privacy.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace PaperLib.InformationTheory

section Helpers

private lemma card_sub_one_pos {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    (0 : ℝ) < ((Fintype.card α - 1 : ℕ) : ℝ) := by
  exact_mod_cast (by omega : 0 < Fintype.card α - 1)

private lemma exists_pair_ne_of_two_le_card {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) :
    ∃ x₁ x₂ : α, x₁ ≠ x₂ := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_pair_ne α

private lemma sum_measureReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}), sum_measure_singleton]
  simp [measure_univ]

private lemma isProbabilityMeasure_comp_discreteChannel {α β : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (W : α → PMF β) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (discreteChannelToKernel W ∘ₘ μ) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ (discreteChannelToKernel W).aemeasurable]
  simp

private lemma tvDist_dirac_ne {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {x x' : α} (hxx' : x ≠ x') :
    tvDist (Measure.dirac x) (Measure.dirac x') = 2 := by
  rw [tvDist_dirac_left, Measure.real, Measure.dirac_apply' _ (MeasurableSet.singleton x),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hxx'.symm)]
  norm_num

end Helpers

/-! ### Output marginals and exact total-variation contraction -/

section TotalVariationScaling

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- Exact singleton mass of pushing a probability measure `μ` forward through the $q$-ary
symmetric channel `symChannel`. -/
theorem measureReal_comp_symChannel_singleton (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : Measure α) [IsProbabilityMeasure μ] (y : α) :
    (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ μ).real {y} =
      p / ((Fintype.card α - 1 : ℕ) : ℝ) +
        (1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)) * μ.real {y} := by
  let W := symChannel α hcard p hp0 hp1
  let κ := discreteChannelToKernel W
  let r : ℝ := p / ((Fintype.card α - 1 : ℕ) : ℝ)
  have hcomp : (κ ∘ₘ μ) {y} = ∑ x : α, W x y * μ {x} := by
    rw [Measure.bind_apply (MeasurableSet.singleton y) κ.aemeasurable, lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [discreteChannelToKernel_apply_singleton]
  have hreal : (κ ∘ₘ μ).real {y} = ∑ x : α, (W x y).toReal * μ.real {x} := by
    rw [Measure.real, hcomp, ENNReal.toReal_sum (fun x _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top μ {x}))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul, ← Measure.real]
  have hentry : ∀ x : α, (W x y).toReal = r + if x = y then 1 - p - r else 0 := by
    intro x
    by_cases hxy : x = y
    · subst x
      rw [toReal_symChannel_apply_self, ite_eq_left rfl]
      ring
    · rw [toReal_symChannel_apply_ne hcard p hp0 hp1 (Ne.symm hxy), ite_eq_right hxy, add_zero]
  rw [hreal]
  have hsplit : ∑ x : α, (W x y).toReal * μ.real {x} =
      ∑ x : α, (r * μ.real {x} + if x = y then (1 - p - r) * μ.real {x} else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hentry x, add_mul]
    split_ifs <;> ring
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_measureReal_singleton_eq_one,
    mul_one, Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y)]

/-- **Exact total-variation scaling for symmetric channels (`ℝ`)**: pushing two probability
measures `μ` and `ν` through `symChannel` scales their total variation distance by
`|1 - p - p / (Fintype.card α - 1)|`. -/
theorem tvDist_comp_symChannel_eq (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ μ)
        (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ ν) =
      |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| * tvDist μ ν := by
  let W := symChannel α hcard p hp0 hp1
  let κ := discreteChannelToKernel W
  have : IsProbabilityMeasure (κ ∘ₘ μ) := isProbabilityMeasure_comp_discreteChannel W μ
  have : IsProbabilityMeasure (κ ∘ₘ ν) := isProbabilityMeasure_comp_discreteChannel W ν
  rw [tvDist_eq_tsum_abs_singleton, tvDist_eq_tsum_abs_singleton, tsum_fintype, tsum_fintype]
  have hterm : ∀ y : α,
      |(κ ∘ₘ μ).real {y} - (κ ∘ₘ ν).real {y}| =
        |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| * |μ.real {y} - ν.real {y}| := by
    intro y
    rw [measureReal_comp_symChannel_singleton, measureReal_comp_symChannel_singleton]
    have hdiff :
        (p / ((Fintype.card α - 1 : ℕ) : ℝ) +
            (1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)) * μ.real {y}) -
          (p / ((Fintype.card α - 1 : ℕ) : ℝ) +
            (1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)) * ν.real {y}) =
          (1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)) * (μ.real {y} - ν.real {y}) := by
      ring
    rw [hdiff, abs_mul]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.mul_sum]

/-- **Exact total-variation scaling for symmetric channels (`ℝ≥0∞`)**: extended total variation
distance scales by `ENNReal.ofReal |1 - p - p / (Fintype.card α - 1)|`. -/
theorem etvDist_comp_symChannel_eq (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ μ)
        (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ ν) =
      ENNReal.ofReal |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| * etvDist μ ν := by
  let W := symChannel α hcard p hp0 hp1
  let κ := discreteChannelToKernel W
  have : IsProbabilityMeasure (κ ∘ₘ μ) := isProbabilityMeasure_comp_discreteChannel W μ
  have : IsProbabilityMeasure (κ ∘ₘ ν) := isProbabilityMeasure_comp_discreteChannel W ν
  rw [← ofReal_tvDist (κ ∘ₘ μ) (κ ∘ₘ ν), ← ofReal_tvDist μ ν, tvDist_comp_symChannel_eq,
    ENNReal.ofReal_mul (abs_nonneg _)]

/-- **Exact total-variation scaling for `PMF` inputs (`ℝ`)**: specialization of
`tvDist_comp_symChannel_eq` to `P.toMeasure` and `Q.toMeasure`. -/
theorem tvDist_comp_symChannel_pmf_eq (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P Q : PMF α) :
    tvDist (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ P.toMeasure)
        (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ Q.toMeasure) =
      |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| * tvDist P.toMeasure Q.toMeasure :=
  tvDist_comp_symChannel_eq hcard p hp0 hp1 P.toMeasure Q.toMeasure

/-- **Exact total-variation scaling for `PMF` inputs (`ℝ≥0∞`)**: specialization of
`etvDist_comp_symChannel_eq` to `P.toMeasure` and `Q.toMeasure`. -/
theorem etvDist_comp_symChannel_pmf_eq (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P Q : PMF α) :
    etvDist (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ P.toMeasure)
        (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ Q.toMeasure) =
      ENNReal.ofReal |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| *
        etvDist P.toMeasure Q.toMeasure :=
  etvDist_comp_symChannel_eq hcard p hp0 hp1 P.toMeasure Q.toMeasure

end TotalVariationScaling

/-! ### Dobrushin ergodic coefficient and contraction coefficient -/

section DobrushinAndContraction

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- **Uniform ratio attainment**: every pair of distinct input probability measures `μ ≠ ν`
attains the exact total-variation contraction ratio `|1 - p - p / (Fintype.card α - 1)|`. -/
theorem tvDist_comp_symChannel_div_tvDist_eq (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≠ ν) :
    tvDist (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ μ)
        (discreteChannelToKernel (symChannel α hcard p hp0 hp1) ∘ₘ ν) / tvDist μ ν =
      |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| := by
  have hne : tvDist μ ν ≠ 0 := mt tvDist_eq_zero_iff.mp hμν
  rw [tvDist_comp_symChannel_eq, mul_div_cancel_right₀ _ hne]

/-- **Closed-form Dobrushin ergodic coefficient of `symChannel` (`ℝ`)**:
`ProbabilityTheory.dobrushinCoeff (discreteChannelToKernel (symChannel α hcard p hp0 hp1))`
equals `|1 - p - p / (Fintype.card α - 1)|`. -/
theorem dobrushinCoeff_symChannel (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.dobrushinCoeff
        (discreteChannelToKernel (symChannel α hcard p hp0 hp1)) =
      |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| := by
  let W := symChannel α hcard p hp0 hp1
  let κ := discreteChannelToKernel W
  let c : ℝ := |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)|
  obtain ⟨x₁, x₂, hxne⟩ := exists_pair_ne_of_two_le_card hcard
  have hnonempty : Nonempty (α × α) := ⟨(x₁, x₂)⟩
  have hrow : ∀ x x' : α, tvDist (κ x) (κ x') = c * tvDist (Measure.dirac x) (Measure.dirac x') :=
    fun x x' ↦ by
      rw [← Measure.dirac_bind κ.measurable x, ← Measure.dirac_bind κ.measurable x']
      exact tvDist_comp_symChannel_eq hcard p hp0 hp1 (Measure.dirac x) (Measure.dirac x')
  have hsup : ⨆ q : α × α, tvDist (κ q.1) (κ q.2) = 2 * c := by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun q ↦ ?_
      rw [hrow q.1 q.2]
      by_cases hq : q.1 = q.2
      · rw [hq, tvDist_self, mul_zero]
        exact mul_nonneg zero_le_two (abs_nonneg _)
      · rw [tvDist_dirac_ne hq, mul_comm]
    · have hpair : tvDist (κ x₁) (κ x₂) = 2 * c := by
        rw [hrow x₁ x₂, tvDist_dirac_ne hxne, mul_comm]
      rw [← hpair]
      exact le_ciSup (f := fun q : α × α ↦ tvDist (κ q.1) (κ q.2))
        (Finite.bddAbove_range _) (x₁, x₂)
  have htwo := ProbabilityTheory.two_mul_dobrushinCoeff κ
  rw [hsup] at htwo
  linarith

/-- **Closed-form extended Dobrushin ergodic coefficient of `symChannel` (`ℝ≥0∞`)**:
`ProbabilityTheory.ennrealDobrushinCoeff (discreteChannelToKernel (symChannel α hcard p hp0 hp1))`
equals `ENNReal.ofReal |1 - p - p / (Fintype.card α - 1)|`. -/
theorem ennrealDobrushinCoeff_symChannel (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.ennrealDobrushinCoeff
        (discreteChannelToKernel (symChannel α hcard p hp0 hp1)) =
      ENNReal.ofReal |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| := by
  rw [← ProbabilityTheory.ofReal_dobrushinCoeff, dobrushinCoeff_symChannel]

/-- **Total-variation contraction coefficient on any nontrivial family of probability measures**:
if `Pset` consists of probability measures and contains at least two distinct measures `μ ≠ ν`,
then `tvContractionCoeff (discreteChannelToKernel (symChannel α hcard p hp0 hp1)) Pset` equals
`|1 - p - p / (Fintype.card α - 1)|`. -/
theorem tvContractionCoeff_symChannel_of_exists_ne (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {Pset : Set (Measure α)}
    (hPset : ∀ μ ∈ Pset, IsProbabilityMeasure μ)
    (hne : ∃ μ ∈ Pset, ∃ ν ∈ Pset, μ ≠ ν) :
    tvContractionCoeff (discreteChannelToKernel (symChannel α hcard p hp0 hp1)) Pset =
      |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| := by
  let W := symChannel α hcard p hp0 hp1
  let κ := discreteChannelToKernel W
  refine le_antisymm ?_ ?_
  · exact (tvContractionCoeff_le_dobrushinCoeff κ hPset).trans_eq
      (dobrushinCoeff_symChannel hcard p hp0 hp1)
  · obtain ⟨μ, hμ, ν, hν, hμν⟩ := hne
    have hμ_prob : IsProbabilityMeasure μ := hPset μ hμ
    have hν_prob : IsProbabilityMeasure ν := hPset ν hν
    have htv_pos : 0 < tvDist μ ν :=
      lt_of_le_of_ne tvDist_nonneg (Ne.symm (mt tvDist_eq_zero_iff.mp hμν))
    have hle := tvDist_comp_le_tvContractionCoeff_mul κ hPset hμ hν
    rw [tvDist_comp_symChannel_eq] at hle
    exact le_of_mul_le_mul_right hle htv_pos

/-- **Universal total-variation contraction coefficient of `symChannel`**: over all input
probability measures, `tvContractionCoeff` equals `|1 - p - p / (Fintype.card α - 1)|`. -/
theorem tvContractionCoeff_symChannel_univ (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tvContractionCoeff (discreteChannelToKernel (symChannel α hcard p hp0 hp1))
        {μ : Measure α | IsProbabilityMeasure μ} =
      |1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ)| := by
  obtain ⟨x₁, x₂, hxne⟩ := exists_pair_ne_of_two_le_card hcard
  refine tvContractionCoeff_symChannel_of_exists_ne hcard p hp0 hp1 (fun _ hμ ↦ hμ)
    ⟨Measure.dirac x₁, inferInstance, Measure.dirac x₂, inferInstance, ?_⟩
  intro h
  have hval := congrArg (fun ν : Measure α ↦ ν {x₁}) h
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton x₁), hxne] at hval

end DobrushinAndContraction

/-! ### Local differential privacy and $q$-ary randomized response -/

section LocalDifferentialPrivacy

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- **Characterization of $\varepsilon$-local differential privacy for `symChannel`**:
`discreteChannelToKernel (symChannel α hcard p hp0 hp1)` is $\varepsilon$-locally differentially
private if and only if $\varepsilon \ge 0$, $1 - p \le e^\varepsilon \frac{p}{q - 1}$, and
$\frac{p}{q - 1} \le e^\varepsilon (1 - p)$. -/
theorem isLocalDPKernel_symChannel_iff (hcard : 2 ≤ Fintype.card α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ) :
    IsLocalDPKernel ε (discreteChannelToKernel (symChannel α hcard p hp0 hp1)) ↔
      0 ≤ ε ∧
        1 - p ≤ Real.exp ε * (p / ((Fintype.card α - 1 : ℕ) : ℝ)) ∧
        p / ((Fintype.card α - 1 : ℕ) : ℝ) ≤ Real.exp ε * (1 - p) := by
  let W := symChannel α hcard p hp0 hp1
  let κ := discreteChannelToKernel W
  let r : ℝ := p / ((Fintype.card α - 1 : ℕ) : ℝ)
  have hsing_self : ∀ x : α, (κ x).real {x} = 1 - p := fun x ↦ by
    rw [Measure.real, discreteChannelToKernel_apply_singleton,
      toReal_symChannel_apply_self hcard p hp0 hp1 x]
  have hsing_ne : ∀ {x y : α}, y ≠ x → (κ x).real {y} = r := fun {x y} hyx ↦ by
    rw [Measure.real, discreteChannelToKernel_apply_singleton,
      toReal_symChannel_apply_ne hcard p hp0 hp1 hyx]
  constructor
  · intro hW
    obtain ⟨x, x', hxne⟩ := exists_pair_ne_of_two_le_card hcard
    have : Nonempty α := ⟨x⟩
    refine ⟨hW.nonneg, ?_, ?_⟩
    · have hle := hW.measureReal_le x x' (MeasurableSet.singleton x)
      change (κ x).real {x} ≤ Real.exp ε * (κ x').real {x} at hle
      rwa [hsing_self x, hsing_ne hxne] at hle
    · have hle := hW.measureReal_le x' x (MeasurableSet.singleton x)
      change (κ x').real {x} ≤ Real.exp ε * (κ x).real {x} at hle
      rwa [hsing_ne hxne, hsing_self x] at hle
  · rintro ⟨hε, h1, h2⟩
    rw [isLocalDPKernel_iff_measureReal]
    have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have hr0 : 0 ≤ r := div_nonneg hp0 (Nat.cast_nonneg _)
    have hpt : ∀ x x' y : α, (κ x).real {y} ≤ Real.exp ε * (κ x').real {y} := by
      intro x x' y
      by_cases hyx : y = x <;> by_cases hyx' : y = x'
      · subst hyx hyx'
        rw [hsing_self]
        exact le_mul_of_one_le_left (sub_nonneg.mpr hp1) hexp1
      · subst hyx
        rw [hsing_self, hsing_ne hyx']
        exact h1
      · subst hyx'
        rw [hsing_ne hyx, hsing_self]
        exact h2
      · rw [hsing_ne hyx, hsing_ne hyx']
        exact le_mul_of_one_le_left hr0 hexp1
    intro x x' C _
    classical
    let S : Finset α := C.toFinset
    have hS : (S : Set α) = C := Set.coe_toFinset C
    have hsum : ∀ z : α, (κ z).real C = ∑ y ∈ S, (κ z).real {y} := fun z ↦ by
      rw [Measure.real, ← hS, ← sum_measure_singleton,
        ENNReal.toReal_sum (fun y _ ↦ measure_ne_top _ _)]
      rfl
    change (κ x).real C ≤ Real.exp ε * (κ x').real C
    rw [hsum x, hsum x', Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ hpt x x' y

/-- **$\varepsilon$-Local differential privacy of $q$-ary randomized response**: for
$\varepsilon \ge 0$, setting $p = \frac{q - 1}{e^\varepsilon + q - 1}$ gives an
$\varepsilon$-locally differentially private kernel. -/
theorem isLocalDPKernel_symChannel (hcard : 2 ≤ Fintype.card α) {ε : ℝ} (hε : 0 ≤ ε)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p = ((Fintype.card α - 1 : ℕ) : ℝ) /
      (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ))) :
    IsLocalDPKernel ε (discreteChannelToKernel (symChannel α hcard p hp0 hp1)) := by
  have hq1_pos : (0 : ℝ) < ((Fintype.card α - 1 : ℕ) : ℝ) := card_sub_one_pos hcard
  have hden_pos : 0 < Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ) := by positivity
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h1sub : 1 - p = Real.exp ε / (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ)) := by
    rw [hp]
    field_simp [hden_pos.ne']
    ring
  have hdiv : p / ((Fintype.card α - 1 : ℕ) : ℝ) =
      1 / (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ)) := by
    rw [hp]
    field_simp [hq1_pos.ne', hden_pos.ne']
  rw [isLocalDPKernel_symChannel_iff]
  refine ⟨hε, ?_, ?_⟩
  · rw [h1sub, hdiv]
    exact le_of_eq (by ring)
  · rw [h1sub, hdiv]
    have hmul1 : (1 : ℝ) ≤ Real.exp ε * Real.exp ε := by nlinarith
    calc
      1 / (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ))
          ≤ (Real.exp ε * Real.exp ε) / (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hmul1 hden_pos.le
      _ = Real.exp ε * (Real.exp ε / (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ))) := by ring

/-- **Dobrushin ergodic coefficient of $q$-ary randomized response**: for $\varepsilon \ge 0$ and
$p = \frac{q - 1}{e^\varepsilon + q - 1}$, the Dobrushin coefficient equals
$\frac{e^\varepsilon - 1}{e^\varepsilon + q - 1}$. -/
theorem dobrushinCoeff_symChannel_randomizedResponse (hcard : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p = ((Fintype.card α - 1 : ℕ) : ℝ) /
      (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ))) :
    ProbabilityTheory.dobrushinCoeff
        (discreteChannelToKernel (symChannel α hcard p hp0 hp1)) =
      (Real.exp ε - 1) / (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ)) := by
  have hq1_pos : (0 : ℝ) < ((Fintype.card α - 1 : ℕ) : ℝ) := card_sub_one_pos hcard
  have hden_pos : 0 < Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ) := by positivity
  have hexp_sub : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  rw [dobrushinCoeff_symChannel]
  have heq : 1 - p - p / ((Fintype.card α - 1 : ℕ) : ℝ) =
      (Real.exp ε - 1) / (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ)) := by
    rw [hp]
    field_simp [hq1_pos.ne', hden_pos.ne']
    ring
  rw [heq, abs_of_nonneg (div_nonneg hexp_sub hden_pos.le)]

/-- **Total-variation contraction coefficient of $q$-ary randomized response**: for
$\varepsilon \ge 0$ and $p = \frac{q - 1}{e^\varepsilon + q - 1}$, the universal total-variation
contraction coefficient equals $\frac{e^\varepsilon - 1}{e^\varepsilon + q - 1}$. -/
theorem tvContractionCoeff_symChannel_univ_randomizedResponse (hcard : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p = ((Fintype.card α - 1 : ℕ) : ℝ) /
      (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ))) :
    tvContractionCoeff (discreteChannelToKernel (symChannel α hcard p hp0 hp1))
        {μ : Measure α | IsProbabilityMeasure μ} =
      (Real.exp ε - 1) / (Real.exp ε + ((Fintype.card α - 1 : ℕ) : ℝ)) := by
  rw [tvContractionCoeff_symChannel_univ, ← dobrushinCoeff_symChannel hcard p hp0 hp1]
  exact dobrushinCoeff_symChannel_randomizedResponse hcard hε p hp0 hp1 hp

end LocalDifferentialPrivacy

/-! ### Ternary randomized response witness on `Fin 3` -/

section Witnesses

/-- **Non-vacuity witness on `Fin 3`**: ternary randomized response at privacy level
$\varepsilon = \ln 3$ (crossover probability $p = 2 / 5$) is $(\ln 3)$-locally differentially
private and attains strict total-variation contraction with Dobrushin and TV contraction
coefficients equal to $2 / 5 \in (0, 1)$. -/
theorem exists_fin3_symChannel_contraction_and_ldp :
    ∃ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ),
      0 < ε ∧
      let κ := discreteChannelToKernel (symChannel (Fin 3) (by decide) p hp0 hp1)
      IsLocalDPKernel ε κ ∧
      ProbabilityTheory.dobrushinCoeff κ = 2 / 5 ∧
      tvContractionCoeff κ {μ : Measure (Fin 3) | IsProbabilityMeasure μ} = 2 / 5 ∧
      0 < tvContractionCoeff κ {μ : Measure (Fin 3) | IsProbabilityMeasure μ} ∧
      tvContractionCoeff κ {μ : Measure (Fin 3) | IsProbabilityMeasure μ} < 1 := by
  have hp0 : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have hp1 : (2 / 5 : ℝ) ≤ 1 := by norm_num
  have hε_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hexp : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hp_eq : (2 / 5 : ℝ) = ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) /
      (Real.exp (Real.log 3) + ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ)) := by
    rw [hexp, Fintype.card_fin]
    norm_num
  have hldp := isLocalDPKernel_symChannel hcard hε_pos.le (2 / 5) hp0 hp1 hp_eq
  have hdob : ProbabilityTheory.dobrushinCoeff
      (discreteChannelToKernel (symChannel (Fin 3) hcard (2 / 5) hp0 hp1)) = 2 / 5 := by
    rw [dobrushinCoeff_symChannel_randomizedResponse hcard hε_pos.le (2 / 5) hp0 hp1 hp_eq,
      hexp, Fintype.card_fin]
    norm_num
  have htv : tvContractionCoeff
      (discreteChannelToKernel (symChannel (Fin 3) hcard (2 / 5) hp0 hp1))
      {μ : Measure (Fin 3) | IsProbabilityMeasure μ} = 2 / 5 := by
    rw [tvContractionCoeff_symChannel_univ_randomizedResponse hcard hε_pos.le (2 / 5) hp0 hp1
      hp_eq, hexp, Fintype.card_fin]
    norm_num
  refine ⟨2 / 5, hp0, hp1, Real.log 3, hε_pos, hldp, hdob, htv, ?_, ?_⟩ <;> linarith

end Witnesses

end PaperLib.InformationTheory
