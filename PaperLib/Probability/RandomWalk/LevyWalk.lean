module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.LazyKernel
public import PaperLib.Probability.RandomWalk.TorusWalk
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.MarkovChain.RandomWalk

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Continuous and Discrete Truncated Lévy Walks

This module develops continuous truncated and untruncated Lévy step-length distributions, isotropic
continuous Lévy step-vector laws on finite-dimensional real inner product spaces, and discrete
truncated Lévy walk Markov chains and lazy chains on the $d$-dimensional discrete torus
`Fin d → ZMod L`.

## Main declarations

* `ProbabilityTheory.levyStepRawDensity`, `ProbabilityTheory.levyTotalMass`,
  `ProbabilityTheory.levyNormConst`, `ProbabilityTheory.levyStepDensity`,
  `ProbabilityTheory.levyStepLenMeasure`: raw and normalized power-law step-length densities on
  $(0, \infty)$ with cutoff `lmax : ℝ≥0∞`, closed-form total-mass and normalization formulas for
  `1 < μ`, probability-measure normalization, support a.e. positivity and truncation, and
  antitonicity on `(0, ∞)`.
* `ProbabilityTheory.levyStepVectorMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_levyStepVectorMeasure`,
  `ProbabilityTheory.map_levyStepVectorMeasure_linearIsometryEquiv`,
  `ProbabilityTheory.map_neg_levyStepVectorMeasure`,
  `ProbabilityTheory.map_norm_levyStepVectorMeasure`: isotropic step-vector law obtained as the
  radial-spherical product pushforward `(u, ℓ) ↦ ℓ • u`, orthogonal invariance, symmetry, radial
  marginal recovery, and additive random-walk Markov chain coupling.
* `ProbabilityTheory.torusLeeSphere`, `ProbabilityTheory.discreteLevyLenWeight`,
  `ProbabilityTheory.discreteLevyLenTotalWeight`, `ProbabilityTheory.discreteLevyLenProb`,
  `ProbabilityTheory.discreteLevyProb`, `ProbabilityTheory.discreteLevyMatrix`,
  `ProbabilityTheory.discreteLevyKernel`, `ProbabilityTheory.lazyDiscreteLevyKernel`,
  `ProbabilityTheory.lazyDiscreteLevyMatrix`: Lee-metric spheres on `Fin d → ZMod L`, truncated
  discrete Lévy step probabilities avoiding zero-cardinal division, stochasticity, symmetry,
  translation invariance, uniform reversibility, irreducibility, and lazy primitivity/aperiodicity.
* `ProbabilityTheory.levyNormConst_two_ofReal_four`, `ProbabilityTheory.levyNormConst_two_top`:
  concrete closed-form normalization witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Continuous Truncated and Untruncated Lévy Step-Length Law -/

section ContinuousStepLength

/-- Unnormalized Lévy step-length density on `ℝ` with tail exponent `μ` and extended cutoff
`lmax : ℝ≥0∞`: constant `1` on `(0, 1]` and `ℓ ^ (-μ)` on `(1, lmax)`, vanishing elsewhere. -/
def levyStepRawDensity (μ : ℝ) (lmax : ℝ≥0∞) (ℓ : ℝ) : ℝ≥0∞ :=
  if ℓ ≤ 0 then 0
  else if ℓ ≤ 1 then 1
  else if ENNReal.ofReal ℓ < lmax then ENNReal.ofReal (ℓ ^ (-μ))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.levyStepRawDensity`. -/
theorem levyStepRawDensity_def (μ : ℝ) (lmax : ℝ≥0∞) :
    levyStepRawDensity μ lmax = fun ℓ ↦
      if ℓ ≤ 0 then 0
      else if ℓ ≤ 1 then 1
      else if ENNReal.ofReal ℓ < lmax then ENNReal.ofReal (ℓ ^ (-μ))
      else 0 := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.levyStepRawDensity`. -/
@[simp]
theorem levyStepRawDensity_apply (μ : ℝ) (lmax : ℝ≥0∞) (ℓ : ℝ) :
    levyStepRawDensity μ lmax ℓ =
      if ℓ ≤ 0 then 0
      else if ℓ ≤ 1 then 1
      else if ENNReal.ofReal ℓ < lmax then ENNReal.ofReal (ℓ ^ (-μ))
      else 0 := (rfl)

/-- `levyStepRawDensity μ lmax` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_levyStepRawDensity (μ : ℝ) (lmax : ℝ≥0∞) :
    Measurable (levyStepRawDensity μ lmax) := by
  simp only [levyStepRawDensity_def]
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const) ?_
    measurable_const
  exact ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-μ))

/-- `levyStepRawDensity μ lmax ℓ` never takes the value `∞`. -/
theorem levyStepRawDensity_ne_top (μ : ℝ) (lmax : ℝ≥0∞) (ℓ : ℝ) :
    levyStepRawDensity μ lmax ℓ ≠ ∞ := by
  rw [levyStepRawDensity_apply]
  split_ifs <;> simp

/-- Total unnormalized mass of `levyStepRawDensity μ lmax` over `(0, ∞)`. -/
def levyTotalMass (μ : ℝ) (lmax : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ℓ in Set.Ioi (0 : ℝ), levyStepRawDensity μ lmax ℓ

/-- Definitional unfolding of `ProbabilityTheory.levyTotalMass`. -/
theorem levyTotalMass_def (μ : ℝ) (lmax : ℝ≥0∞) :
    levyTotalMass μ lmax = ∫⁻ ℓ in Set.Ioi (0 : ℝ), levyStepRawDensity μ lmax ℓ := (rfl)

/-- Normalization constant `(levyTotalMass μ lmax).toReal⁻¹` for the Lévy step-length law. -/
def levyNormConst (μ : ℝ) (lmax : ℝ≥0∞) : ℝ :=
  (levyTotalMass μ lmax).toReal⁻¹

/-- Definitional unfolding of `ProbabilityTheory.levyNormConst`. -/
theorem levyNormConst_def (μ : ℝ) (lmax : ℝ≥0∞) :
    levyNormConst μ lmax = (levyTotalMass μ lmax).toReal⁻¹ := (rfl)

/-- The normalization constant `levyNormConst μ lmax` is always nonnegative. -/
theorem levyNormConst_nonneg (μ : ℝ) (lmax : ℝ≥0∞) : 0 ≤ levyNormConst μ lmax :=
  inv_nonneg.mpr ENNReal.toReal_nonneg

/-- Normalized real-valued Lévy step-length density on `ℝ`. -/
def levyStepDensity (μ : ℝ) (lmax : ℝ≥0∞) (ℓ : ℝ) : ℝ :=
  levyNormConst μ lmax * (levyStepRawDensity μ lmax ℓ).toReal

/-- Definitional unfolding of `ProbabilityTheory.levyStepDensity`. -/
theorem levyStepDensity_def (μ : ℝ) (lmax : ℝ≥0∞) :
    levyStepDensity μ lmax =
      fun ℓ ↦ levyNormConst μ lmax * (levyStepRawDensity μ lmax ℓ).toReal := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.levyStepDensity`. -/
@[simp]
theorem levyStepDensity_apply (μ : ℝ) (lmax : ℝ≥0∞) (ℓ : ℝ) :
    levyStepDensity μ lmax ℓ = levyNormConst μ lmax * (levyStepRawDensity μ lmax ℓ).toReal := (rfl)

/-- `levyStepDensity μ lmax ℓ` is always nonnegative. -/
theorem levyStepDensity_nonneg (μ : ℝ) (lmax : ℝ≥0∞) (ℓ : ℝ) :
    0 ≤ levyStepDensity μ lmax ℓ :=
  mul_nonneg (levyNormConst_nonneg μ lmax) ENNReal.toReal_nonneg

/-- Normalized Lévy step-length measure on `ℝ`. -/
def levyStepLenMeasure (μ : ℝ) (lmax : ℝ≥0∞) : Measure ℝ :=
  volume.withDensity (fun ℓ ↦ ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ)

/-- Definitional unfolding of `ProbabilityTheory.levyStepLenMeasure`. -/
theorem levyStepLenMeasure_def (μ : ℝ) (lmax : ℝ≥0∞) :
    levyStepLenMeasure μ lmax =
      volume.withDensity
        (fun ℓ ↦ ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ) := (rfl)

/-- Evaluation of `levyStepLenMeasure μ lmax` on any set `s : Set ℝ`. -/
@[simp]
theorem levyStepLenMeasure_apply (μ : ℝ) (lmax : ℝ≥0∞) (s : Set ℝ) :
    levyStepLenMeasure μ lmax s =
      ∫⁻ ℓ in s, ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ :=
  withDensity_apply' _ s

/-- `levyStepLenMeasure` coincides with the Lebesgue density `ENNReal.ofReal ∘ levyStepDensity`. -/
theorem levyStepLenMeasure_eq_withDensity_levyStepDensity (μ : ℝ) (lmax : ℝ≥0∞) :
    levyStepLenMeasure μ lmax =
      volume.withDensity (fun ℓ ↦ ENNReal.ofReal (levyStepDensity μ lmax ℓ)) := by
  rw [levyStepLenMeasure_def]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_)
  dsimp only
  rw [levyStepDensity_apply, ENNReal.ofReal_mul (levyNormConst_nonneg μ lmax),
    ENNReal.ofReal_toReal (levyStepRawDensity_ne_top μ lmax ℓ)]

/-- `levyStepLenMeasure μ lmax` is always `σ`-finite. -/
theorem sigmaFinite_levyStepLenMeasure (μ : ℝ) (lmax : ℝ≥0∞) :
    SigmaFinite (levyStepLenMeasure μ lmax) := by
  rw [levyStepLenMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun ℓ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (levyStepRawDensity_ne_top μ lmax ℓ)

private lemma setLIntegral_Ioc_zero_one_levyStepRawDensity (μ : ℝ) (lmax : ℝ≥0∞) :
    ∫⁻ ℓ in Set.Ioc (0 : ℝ) 1, levyStepRawDensity μ lmax ℓ = 1 := by
  have hcongr : Set.EqOn (levyStepRawDensity μ lmax) (fun _ ↦ 1) (Set.Ioc (0 : ℝ) 1) := by
    intro ℓ hℓ
    rw [levyStepRawDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hℓ.1 h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hℓ.2)]
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_one, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one]

private lemma setLIntegral_Ioo_rpow_neg {μ L : ℝ} (hL : 1 < L) (hμ : 1 < μ) :
    ∫⁻ ℓ in Set.Ioo (1 : ℝ) L, ENNReal.ofReal (ℓ ^ (-μ)) =
      ENNReal.ofReal ((1 - L ^ (1 - μ)) / (μ - 1)) := by
  have hcont : ContinuousOn (fun ℓ : ℝ ↦ ℓ ^ (-μ)) (Set.Icc 1 L) :=
    ContinuousOn.rpow_const continuousOn_id fun ℓ hℓ ↦ Or.inl (by linarith [hℓ.1])
  have hint : IntegrableOn (fun ℓ : ℝ ↦ ℓ ^ (-μ)) (Set.Ioo 1 L) :=
    hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (1 : ℝ) L)] fun ℓ : ℝ ↦ ℓ ^ (-μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ℓ hℓ
    exact Real.rpow_nonneg (by linarith [hℓ.1]) (-μ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ L),
    integral_rpow (Or.inr ⟨by linarith, fun hmem ↦ by
      rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ L)] at hmem
      linarith [hmem.1]⟩),
    Real.one_rpow]
  congr 1
  have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ.ne'
  rw [show -μ + 1 = -(μ - 1) by ring, show (1 - μ : ℝ) = -(μ - 1) by ring]
  field_simp [hμ1]
  ring

/-- Closed-form total unnormalized mass for a finite cutoff `L > 1` when `1 < μ`. -/
theorem levyTotalMass_ofReal_eq {μ L : ℝ} (hL : 1 < L) (hμ : 1 < μ) :
    levyTotalMass μ (ENNReal.ofReal L) =
      ENNReal.ofReal (1 + (1 - L ^ (1 - μ)) / (μ - 1)) := by
  have hdisj01 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  rw [levyTotalMass_def, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    lintegral_union measurableSet_Ioi hdisj01, setLIntegral_Ioc_zero_one_levyStepRawDensity]
  have hsplit : Set.Ioi (1 : ℝ) = Set.Ioo 1 L ∪ Set.Ici L := by
    ext ℓ
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun h ↦ (lt_or_ge ℓ L).imp (fun hlt ↦ ⟨h, hlt⟩) id,
      fun h ↦ h.elim And.left (lt_of_lt_of_le hL)⟩
  have hdisj : Disjoint (Set.Ioo (1 : ℝ) L) (Set.Ici L) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2
  have hIoo : ∫⁻ ℓ in Set.Ioo (1 : ℝ) L, levyStepRawDensity μ (ENNReal.ofReal L) ℓ =
      ENNReal.ofReal ((1 - L ^ (1 - μ)) / (μ - 1)) := by
    have hcongr : Set.EqOn (levyStepRawDensity μ (ENNReal.ofReal L))
        (fun ℓ ↦ ENNReal.ofReal (ℓ ^ (-μ))) (Set.Ioo 1 L) := by
      intro ℓ hℓ
      have hof : ENNReal.ofReal ℓ < ENNReal.ofReal L :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hℓ.2
      rw [levyStepRawDensity_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [hℓ.1]),
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hℓ.1 h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hof)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_Ioo_rpow_neg hL hμ]
  have hIci : ∫⁻ ℓ in Set.Ici L, levyStepRawDensity μ (ENNReal.ofReal L) ℓ = 0 := by
    have hcongr : Set.EqOn (levyStepRawDensity μ (ENNReal.ofReal L)) (fun _ ↦ 0) (Set.Ici L) := by
      intro ℓ hℓ
      have hle : ENNReal.ofReal L ≤ ENNReal.ofReal ℓ := ENNReal.ofReal_le_ofReal hℓ
      rw [levyStepRawDensity_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [hℓ.out]),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [hℓ.out]),
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hle h)]
    rw [setLIntegral_congr_fun measurableSet_Ici hcongr, lintegral_zero]
  rw [hsplit, lintegral_union measurableSet_Ici hdisj, hIoo, hIci, add_zero]
  have hpow : L ^ (1 - μ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (sub_neg.mpr hμ)
  have hpos : 0 ≤ (1 - L ^ (1 - μ)) / (μ - 1) := div_nonneg (by linarith) (by linarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hpos]

/-- Closed-form total unnormalized mass for the untruncated Lévy law (`lmax = ⊤`) when `1 < μ`. -/
theorem levyTotalMass_top_eq {μ : ℝ} (hμ : 1 < μ) :
    levyTotalMass μ ⊤ = ENNReal.ofReal (1 + 1 / (μ - 1)) := by
  have hdisj01 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  rw [levyTotalMass_def, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    lintegral_union measurableSet_Ioi hdisj01, setLIntegral_Ioc_zero_one_levyStepRawDensity]
  have hcongr : Set.EqOn (levyStepRawDensity μ ⊤)
      (fun ℓ ↦ ENNReal.ofReal (ℓ ^ (-μ))) (Set.Ioi 1) := by
    intro ℓ hℓ
    rw [levyStepRawDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [hℓ.out]),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hℓ.out h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ENNReal.ofReal_lt_top)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith : -μ < -1) zero_lt_one, Real.one_rpow]
  have hpos : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (by linarith)
  rw [show -1 / (-μ + 1) = 1 / (μ - 1) by
      have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ.ne'
      rw [show -μ + 1 = -(μ - 1) by ring]; field_simp [hμ1],
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hpos]

/-- When `lmax ≤ 1`, the step-length raw density reduces to the indicator of `(0, 1]`, giving total
mass `1`. -/
theorem levyTotalMass_of_le_one (μ : ℝ) {lmax : ℝ≥0∞} (hlmax : lmax ≤ 1) :
    levyTotalMass μ lmax = 1 := by
  have hdisj01 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  rw [levyTotalMass_def, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    lintegral_union measurableSet_Ioi hdisj01, setLIntegral_Ioc_zero_one_levyStepRawDensity]
  have hcongr : Set.EqOn (levyStepRawDensity μ lmax) (fun _ ↦ 0) (Set.Ioi 1) := by
    intro ℓ hℓ
    have h1 : 1 ≤ ENNReal.ofReal ℓ := ENNReal.one_le_ofReal.mpr (le_of_lt hℓ)
    rw [levyStepRawDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [hℓ.out]),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hℓ.out h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr (hlmax.trans h1) h)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_zero, add_zero]

/-- The unnormalized total mass is always at least `1`. -/
theorem one_le_levyTotalMass (μ : ℝ) (lmax : ℝ≥0∞) : 1 ≤ levyTotalMass μ lmax := by
  rw [levyTotalMass_def, ← setLIntegral_Ioc_zero_one_levyStepRawDensity μ lmax]
  exact lintegral_mono_set Set.Ioc_subset_Ioi_self

/-- The unnormalized total mass for any cutoff `lmax` is bounded by the untruncated mass. -/
theorem levyTotalMass_le_top (μ : ℝ) (lmax : ℝ≥0∞) :
    levyTotalMass μ lmax ≤ levyTotalMass μ ⊤ := by
  refine setLIntegral_mono' measurableSet_Ioi fun ℓ _ ↦ ?_
  rw [levyStepRawDensity_apply, levyStepRawDensity_apply]
  split_ifs with h0 h1 hlt htop
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact False.elim (htop ENNReal.ofReal_lt_top)
  · exact bot_le
  · exact bot_le

/-- For `1 < μ` and any cutoff `lmax : ℝ≥0∞`, the unnormalized total mass is finite. -/
theorem levyTotalMass_lt_top {μ : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞) :
    levyTotalMass μ lmax < ⊤ := by
  refine (levyTotalMass_le_top μ lmax).trans_lt ?_
  rw [levyTotalMass_top_eq hμ]
  exact ENNReal.ofReal_lt_top

/-- When `1 < μ` and `1 < lmax`, the unnormalized total mass is strictly greater than `1`. -/
theorem one_lt_levyTotalMass {μ : ℝ} (hμ : 1 < μ) {lmax : ℝ≥0∞} (hlmax : 1 < lmax) :
    1 < levyTotalMass μ lmax := by
  rcases eq_or_ne lmax ⊤ with rfl | htop
  · rw [levyTotalMass_top_eq hμ, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      have : 0 < 1 / (μ - 1) := div_pos zero_lt_one (by linarith)
      linarith)
  · have hL : 1 < lmax.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hlmax
    rw [← ENNReal.ofReal_toReal htop, levyTotalMass_ofReal_eq hL hμ, ← ENNReal.ofReal_one]
    have hpow : lmax.toReal ^ (1 - μ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hL (sub_neg.mpr hμ)
    have hpos : 0 < (1 - lmax.toReal ^ (1 - μ)) / (μ - 1) :=
      div_pos (by linarith) (by linarith)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

/-- Closed-form normalization constant for a finite cutoff `L > 1` when `1 < μ`. -/
theorem levyNormConst_ofReal_eq {μ L : ℝ} (hL : 1 < L) (hμ : 1 < μ) :
    levyNormConst μ (ENNReal.ofReal L) = (1 + (1 - L ^ (1 - μ)) / (μ - 1))⁻¹ := by
  have hpow : L ^ (1 - μ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (sub_neg.mpr hμ)
  have hpos : 0 ≤ 1 + (1 - L ^ (1 - μ)) / (μ - 1) := by
    have : 0 ≤ (1 - L ^ (1 - μ)) / (μ - 1) := div_nonneg (by linarith) (by linarith)
    linarith
  rw [levyNormConst_def, levyTotalMass_ofReal_eq hL hμ, ENNReal.toReal_ofReal hpos]

/-- Closed-form normalization constant for the untruncated Lévy law (`lmax = ⊤`) when `1 < μ`. -/
theorem levyNormConst_top_eq {μ : ℝ} (hμ : 1 < μ) :
    levyNormConst μ ⊤ = (1 + 1 / (μ - 1))⁻¹ := by
  have hpos : 0 ≤ 1 + 1 / (μ - 1) := by
    have : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  rw [levyNormConst_def, levyTotalMass_top_eq hμ, ENNReal.toReal_ofReal hpos]

/-- Whenever `1 < μ`, the normalization constant `levyNormConst μ lmax` is strictly positive. -/
theorem levyNormConst_pos {μ : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞) :
    0 < levyNormConst μ lmax := by
  rw [levyNormConst_def, inv_pos]
  exact ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_levyTotalMass μ lmax)).ne'
    (levyTotalMass_lt_top hμ lmax).ne

/-- Whenever `1 < μ`, the normalization constant `levyNormConst μ lmax` is at most `1`. -/
theorem levyNormConst_le_one {μ : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞) :
    levyNormConst μ lmax ≤ 1 := by
  rw [levyNormConst_def, inv_le_one_iff₀]
  right
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top (levyTotalMass_lt_top hμ lmax).ne).mpr
    (one_le_levyTotalMass μ lmax)

/-- When `1 < μ` and `1 < lmax`, the normalization constant is strictly less than `1`. -/
theorem levyNormConst_lt_one {μ : ℝ} (hμ : 1 < μ) {lmax : ℝ≥0∞} (hlmax : 1 < lmax) :
    levyNormConst μ lmax < 1 := by
  rw [levyNormConst_def, inv_lt_one_iff₀]
  right
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (levyTotalMass_lt_top hμ lmax).ne).mpr
    (one_lt_levyTotalMass hμ hlmax)

/-- Whenever `1 < μ`, `levyStepLenMeasure μ lmax` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_levyStepLenMeasure {μ : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞) :
    IsProbabilityMeasure (levyStepLenMeasure μ lmax) := by
  refine ⟨?_⟩
  rw [levyStepLenMeasure_apply, setLIntegral_univ,
    lintegral_const_mul _ (measurable_levyStepRawDensity μ lmax), ← setLIntegral_univ,
    ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl)]
  have hIic : ∫⁻ ℓ in Set.Iic (0 : ℝ), levyStepRawDensity μ lmax ℓ = 0 := by
    have hcongr : Set.EqOn (levyStepRawDensity μ lmax) (fun _ ↦ 0) (Set.Iic 0) := fun ℓ hℓ ↦ by
      dsimp only
      rw [levyStepRawDensity_apply, ite_eq_left_iff.mpr fun (h : ¬ℓ ≤ 0) ↦ False.elim (h hℓ)]
    rw [setLIntegral_congr_fun measurableSet_Iic hcongr, lintegral_zero]
  rw [hIic, zero_add, ← levyTotalMass_def, levyNormConst_def]
  have hpos : 0 < (levyTotalMass μ lmax).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_levyTotalMass μ lmax)).ne'
      (levyTotalMass_lt_top hμ lmax).ne
  nth_rw 2 [← ENNReal.ofReal_toReal (levyTotalMass_lt_top hμ lmax).ne]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- Samples from `levyStepLenMeasure μ lmax` are almost surely strictly positive. -/
theorem ae_pos_levyStepLenMeasure (μ : ℝ) (lmax : ℝ≥0∞) :
    ∀ᵐ ℓ ∂(levyStepLenMeasure μ lmax), 0 < ℓ := by
  rw [ae_iff]
  have hset : {ℓ : ℝ | ¬ 0 < ℓ} = Set.Iic 0 := by ext ℓ; simp [not_lt]
  rw [hset, levyStepLenMeasure_apply]
  have hcongr : Set.EqOn
      (fun ℓ ↦ ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ)
      (fun _ ↦ 0) (Set.Iic 0) := fun ℓ hℓ ↦ by
    dsimp only
    rw [levyStepRawDensity_apply,
      ite_eq_left_iff.mpr fun (h : ¬ℓ ≤ 0) ↦ False.elim (h hℓ), mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Iic hcongr, lintegral_zero]

/-- When `1 < lmax`, samples from `levyStepLenMeasure μ lmax` almost surely satisfy
`ENNReal.ofReal ℓ < lmax`. -/
theorem ae_ofReal_lt_levyStepLenMeasure (μ : ℝ) {lmax : ℝ≥0∞} (hlmax : 1 < lmax) :
    ∀ᵐ ℓ ∂(levyStepLenMeasure μ lmax), ENNReal.ofReal ℓ < lmax := by
  rw [ae_iff, levyStepLenMeasure_apply]
  have hmeas : MeasurableSet {ℓ : ℝ | ¬ ENNReal.ofReal ℓ < lmax} :=
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const).compl
  have hcongr : Set.EqOn
      (fun ℓ ↦ ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ)
      (fun _ ↦ 0) {ℓ : ℝ | ¬ ENNReal.ofReal ℓ < lmax} := by
    intro ℓ hℓ
    have hnot : ¬ ENNReal.ofReal ℓ < lmax := hℓ
    have hgt1 : 1 < ℓ := by
      by_contra! hle
      exact hnot (lt_of_le_of_lt (ENNReal.ofReal_le_one.mpr hle) hlmax)
    dsimp only
    rw [levyStepRawDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hgt1 h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), mul_zero]
  rw [setLIntegral_congr_fun hmeas hcongr, lintegral_zero]

/-- When `0 ≤ μ`, the normalized density `levyStepDensity μ lmax` is antitone on `(0, ∞)`. -/
theorem levyStepDensity_antitoneOn_Ioi {μ : ℝ} (hμ : 0 ≤ μ) (lmax : ℝ≥0∞) :
    AntitoneOn (levyStepDensity μ lmax) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [levyStepDensity_apply, levyStepDensity_apply]
  refine mul_le_mul_of_nonneg_left ?_ (levyNormConst_nonneg μ lmax)
  refine (ENNReal.toReal_le_toReal (levyStepRawDensity_ne_top μ lmax y)
    (levyStepRawDensity_ne_top μ lmax x)).mpr ?_
  rw [levyStepRawDensity_apply, levyStepRawDensity_apply,
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hx h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hy h)]
  by_cases hy1 : y ≤ 1
  · have hx1 : x ≤ 1 := hxy.trans hy1
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy1),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hx1)]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy1 h)]
    by_cases hx1 : x ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx1)]
      split_ifs
      · exact ENNReal.ofReal_le_one.mpr
          (Real.rpow_le_one_of_one_le_of_nonpos (not_le.mp hy1).le (neg_nonpos.mpr hμ))
      · exact bot_le
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx1 h)]
      split_ifs with hyl hxl
      · exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hμ))
      · exfalso
        exact hxl (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hxy) hyl)
      · exact bot_le
      · exact bot_le

end ContinuousStepLength

/-! ### 2. Continuous Isotropic Step-Vector Measure -/

section ContinuousStepVector

/-- Isotropic Lévy step-vector distribution on a finite-dimensional real inner product space `E`,
pushing forward the product of the uniform sphere law and `levyStepLenMeasure μ lmax` along
`(u, ℓ) ↦ ℓ • u`. -/
def levyStepVectorMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : ℝ) (lmax : ℝ≥0∞) :
    Measure E :=
  ((TauCeti.Probability.uniformSphereMeasure E).prod (levyStepLenMeasure μ lmax)).map
    (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E))

/-- Definitional unfolding of `ProbabilityTheory.levyStepVectorMeasure`. -/
theorem levyStepVectorMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : ℝ) (lmax : ℝ≥0∞) :
    levyStepVectorMeasure E μ lmax =
      ((TauCeti.Probability.uniformSphereMeasure E).prod (levyStepLenMeasure μ lmax)).map
        (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) := (rfl)

private lemma measurable_scaleSphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) :=
  (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable

/-- Set evaluation of `ProbabilityTheory.levyStepVectorMeasure`. -/
@[simp]
theorem levyStepVectorMeasure_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : ℝ) (lmax : ℝ≥0∞)
    {s : Set E} (hs : MeasurableSet s) :
    levyStepVectorMeasure E μ lmax s =
      ((TauCeti.Probability.uniformSphereMeasure E).prod (levyStepLenMeasure μ lmax))
        ((fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) ⁻¹' s) := by
  rw [levyStepVectorMeasure_def, Measure.map_apply (measurable_scaleSphere E) hs]

/-- When `[Nontrivial E]` and `1 < μ`, `levyStepVectorMeasure E μ lmax` is a probability measure. -/
theorem isProbabilityMeasure_levyStepVectorMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {μ : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞) :
    IsProbabilityMeasure (levyStepVectorMeasure E μ lmax) := by
  have hlen : IsProbabilityMeasure (levyStepLenMeasure μ lmax) :=
    isProbabilityMeasure_levyStepLenMeasure hμ lmax
  rw [levyStepVectorMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_scaleSphere E).aemeasurable).mpr
    inferInstance

/-- Linear isometry invariance of `levyStepVectorMeasure` under any `f : E ≃ₗᵢ[ℝ] F`. -/
theorem map_levyStepVectorMeasure_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : E ≃ₗᵢ[ℝ] F) (μ : ℝ) (lmax : ℝ≥0∞) :
    (levyStepVectorMeasure E μ lmax).map f = levyStepVectorMeasure F μ lmax := by
  have hsf : SigmaFinite (levyStepLenMeasure μ lmax) := sigmaFinite_levyStepLenMeasure μ lmax
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : F) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  rw [levyStepVectorMeasure_def, levyStepVectorMeasure_def,
    Measure.map_map f.continuous.measurable (measurable_scaleSphere E)]
  have hcomp : f ∘ (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) =
      (fun q : Metric.sphere (0 : F) 1 × ℝ ↦ q.2 • (q.1 : F)) ∘ Prod.map g id := by
    ext p
    simp [g]
  rw [hcomp, ← Measure.map_map (measurable_scaleSphere F) (hg.prodMap measurable_id),
    ← Measure.map_prod_map (TauCeti.Probability.uniformSphereMeasure E)
      (levyStepLenMeasure μ lmax) hg measurable_id,
    f.map_uniformSphereMeasure, Measure.map_id]

/-- Symmetry of `levyStepVectorMeasure` under negation. -/
theorem map_neg_levyStepVectorMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℝ) (lmax : ℝ≥0∞) :
    (levyStepVectorMeasure E μ lmax).map Neg.neg = levyStepVectorMeasure E μ lmax :=
  map_levyStepVectorMeasure_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ) μ lmax

/-- In positive dimension `[Nontrivial E]`, the norm pushforward of `levyStepVectorMeasure E μ lmax`
recovers `levyStepLenMeasure μ lmax`. -/
theorem map_norm_levyStepVectorMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : ℝ) (lmax : ℝ≥0∞) :
    (levyStepVectorMeasure E μ lmax).map (fun x : E ↦ ‖x‖) = levyStepLenMeasure μ lmax := by
  have hsf : SigmaFinite (levyStepLenMeasure μ lmax) := sigmaFinite_levyStepLenMeasure μ lmax
  rw [levyStepVectorMeasure_def,
    Measure.map_map continuous_norm.measurable (measurable_scaleSphere E)]
  have hmp : MeasurePreserving Prod.snd
      ((TauCeti.Probability.uniformSphereMeasure E).prod (levyStepLenMeasure μ lmax))
      (levyStepLenMeasure μ lmax) :=
    MeasureTheory.measurePreserving_snd
  have hae : ((fun x : E ↦ ‖x‖) ∘ fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) =ᵐ[
      (TauCeti.Probability.uniformSphereMeasure E).prod (levyStepLenMeasure μ lmax)]
      Prod.snd := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (ae_pos_levyStepLenMeasure μ lmax)] with p hp
    have hp1 : ‖(p.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2
    dsimp only [Function.comp_def]
    rw [norm_smul, Real.norm_of_nonneg hp.le, hp1, mul_one]
  rw [Measure.map_congr hae, hmp.map_eq]

/-- The additive random walk with increment law `levyStepVectorMeasure E μ lmax` is a Markov
kernel when `[Nontrivial E]` and `1 < μ`. -/
theorem isMarkovKernel_additiveWalk_levyStepVectorMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {μ : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞) :
    IsMarkovKernel (Measure.additiveWalk (levyStepVectorMeasure E μ lmax)) := by
  have hprob : IsProbabilityMeasure (levyStepVectorMeasure E μ lmax) :=
    isProbabilityMeasure_levyStepVectorMeasure hμ lmax
  exact ⟨fun a ↦ by
    rw [Measure.additiveWalk_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_const.add measurable_id).aemeasurable).mpr hprob⟩

/-- Partial sums of i.i.d. increments distributed as `levyStepVectorMeasure E μ lmax` have the
additive-walk Markov chain path law started at `Measure.dirac a`. -/
theorem hasLaw_markovChainLaw_levyStepVectorMeasure {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → E} {μ : ℝ} (hμ : 1 < μ)
    (lmax : ℝ≥0∞) (hU : ∀ n, Measurable (U n)) (hindep : iIndepFun U P)
    (hlaw : ∀ n, HasLaw (U n) (levyStepVectorMeasure E μ lmax) P) (a : E) :
    HasLaw (fun ω n ↦ a + ∑ j ∈ Finset.range n, U j ω)
      (@TauCeti.Probability.markovChainLaw E _ (Measure.dirac a)
        (Measure.additiveWalk (levyStepVectorMeasure E μ lmax))
        (isMarkovKernel_additiveWalk_levyStepVectorMeasure hμ lmax)) P := by
  have hprob : IsProbabilityMeasure (levyStepVectorMeasure E μ lmax) :=
    isProbabilityMeasure_levyStepVectorMeasure hμ lmax
  exact TauCeti.Probability.hasLaw_markovChainLaw_partialSums hU hindep hlaw a

end ContinuousStepVector

/-! ### 3. Discrete Truncated Lévy Walk on the Torus `Fin d → ZMod L` -/

section DiscreteTorusLevy

/-- Lee-metric sphere of radius `ℓ` centered at `x` on the discrete torus `Fin d → ZMod L`. -/
def torusLeeSphere {d L : ℕ} [NeZero L] (x : Fin d → ZMod L) (ℓ : ℕ) :
    Finset (Fin d → ZMod L) :=
  Finset.univ.filter (fun y ↦ torusLeeDist x y = ℓ)

/-- Definitional unfolding of `ProbabilityTheory.torusLeeSphere`. -/
theorem torusLeeSphere_def {d L : ℕ} [NeZero L] (x : Fin d → ZMod L) (ℓ : ℕ) :
    torusLeeSphere x ℓ = Finset.univ.filter (fun y ↦ torusLeeDist x y = ℓ) := (rfl)

/-- Membership characterization for `ProbabilityTheory.torusLeeSphere`. -/
@[simp, grind =]
theorem mem_torusLeeSphere {d L : ℕ} [NeZero L] {x y : Fin d → ZMod L} {ℓ : ℕ} :
    y ∈ torusLeeSphere x ℓ ↔ torusLeeDist x y = ℓ := by
  simp [torusLeeSphere_def]

/-- Translating a Lee sphere at the origin by `x` yields the Lee sphere centered at `x`. -/
theorem torusLeeSphere_eq_image_add {d L : ℕ} [NeZero L] (x : Fin d → ZMod L) (ℓ : ℕ) :
    torusLeeSphere x ℓ = (torusLeeSphere 0 ℓ).image (x + ·) := by
  ext y
  simp only [mem_torusLeeSphere, Finset.mem_image]
  constructor
  · intro hy
    refine ⟨y - x, ?_, add_sub_cancel x y⟩
    simpa [torusDist_eq_zero_sub] using hy
  · rintro ⟨z, hz, rfl⟩
    have hz' : torusLeeDist (x + 0) (x + z) = ℓ := by
      rw [torusDist_add_left]
      exact hz
    simpa [add_zero] using hz'

/-- All Lee spheres of radius `ℓ` on `Fin d → ZMod L` have the same cardinality. -/
theorem card_torusLeeSphere {d L : ℕ} [NeZero L] (x : Fin d → ZMod L) (ℓ : ℕ) :
    (torusLeeSphere x ℓ).card = (torusLeeSphere (0 : Fin d → ZMod L) ℓ).card := by
  rw [torusLeeSphere_eq_image_add x ℓ, Finset.card_image_of_injective _ (add_right_injective x)]

private lemma torusCoordDist_le_half (L : ℕ) [NeZero L] (a b : ZMod L) :
    torusCoordDist L a b ≤ L / 2 := by
  rw [torusCoordDist_def]
  by_cases h : a - b = 0
  · simp [h]
  · have hsum : (a - b).val + (b - a).val = L := by
      have hpos : 0 < (a - b).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp h)
      have hlt : (a - b).val < L := ZMod.val_lt _
      rw [show b - a = -(a - b) by ring, ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
      omega
    omega

/-- Every Lee distance on `Fin d → ZMod L` is bounded above by `d * (L / 2)`. -/
theorem torusLeeDist_le {d L : ℕ} [NeZero L] (x y : Fin d → ZMod L) :
    torusLeeDist x y ≤ d * (L / 2) := by
  rw [torusLeeDist_def]
  calc ∑ i : Fin d, torusCoordDist L (x i) (y i)
      ≤ ∑ _i : Fin d, L / 2 := Finset.sum_le_sum fun i _ ↦ torusCoordDist_le_half L (x i) (y i)
    _ = d * (L / 2) := by simp

/-- For `d * (L / 2) < ℓ`, the Lee sphere `torusLeeSphere x ℓ` is empty. -/
theorem torusLeeSphere_eq_empty_of_lt {d L : ℕ} [NeZero L] (x : Fin d → ZMod L) {ℓ : ℕ}
    (hℓ : d * (L / 2) < ℓ) : torusLeeSphere x ℓ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_torusLeeSphere] at hy
  exact absurd (hy ▸ torusLeeDist_le x y) (not_le.mpr hℓ)

/-- For `d * (L / 2) < ℓ`, `(torusLeeSphere x ℓ).card = 0`. -/
theorem card_torusLeeSphere_eq_zero {d L : ℕ} [NeZero L] (x : Fin d → ZMod L) {ℓ : ℕ}
    (hℓ : d * (L / 2) < ℓ) : (torusLeeSphere x ℓ).card = 0 := by
  rw [torusLeeSphere_eq_empty_of_lt x hℓ, Finset.card_empty]

private lemma torusCoordDist_zero_natCast_of_le {L ℓ : ℕ} [NeZero L] (hℓ : ℓ ≤ L / 2) :
    torusCoordDist L 0 (ℓ : ZMod L) = ℓ := by
  have h2ℓ : 2 * ℓ ≤ L := by omega
  have hlt : ℓ < L := lt_of_le_of_lt hℓ (Nat.div_lt_self (NeZero.pos L) one_lt_two)
  rw [torusCoordDist_def, zero_sub, sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp
  · rw [ZMod.neg_val', ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    exact min_eq_right (by omega)

/-- For `1 ≤ d` and `ℓ ≤ L / 2`, the Lee sphere `torusLeeSphere x ℓ` is nonempty. -/
theorem nonempty_torusLeeSphere_of_le {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    (x : Fin d → ZMod L) {ℓ : ℕ} (hℓ : ℓ ≤ L / 2) :
    (torusLeeSphere x ℓ).Nonempty := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨x + Pi.single i₀ (ℓ : ZMod L), mem_torusLeeSphere.mpr ?_⟩
  rw [torusDist_eq_zero_sub, add_sub_cancel_left, torusLeeDist_def,
    Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp [Pi.single_eq_same, torusCoordDist_zero_natCast_of_le hℓ]

/-- Unnormalized step-length weight for the discrete truncated Lévy walk on `Fin d → ZMod L`,
guarded by nonemptiness of the corresponding sphere. -/
def discreteLevyLenWeight (d L : ℕ) [NeZero L] (μ : ℝ) (lmax ℓ : ℕ) : ℝ :=
  if 1 ≤ ℓ ∧ ℓ ≤ lmax ∧ (torusLeeSphere (0 : Fin d → ZMod L) ℓ).Nonempty then
    (ℓ : ℝ) ^ (-μ)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.discreteLevyLenWeight`. -/
theorem discreteLevyLenWeight_def (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    discreteLevyLenWeight d L μ lmax = fun ℓ ↦
      if 1 ≤ ℓ ∧ ℓ ≤ lmax ∧ (torusLeeSphere (0 : Fin d → ZMod L) ℓ).Nonempty then
        (ℓ : ℝ) ^ (-μ)
      else 0 := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.discreteLevyLenWeight`. -/
@[simp]
theorem discreteLevyLenWeight_apply (d L : ℕ) [NeZero L] (μ : ℝ) (lmax ℓ : ℕ) :
    discreteLevyLenWeight d L μ lmax ℓ =
      if 1 ≤ ℓ ∧ ℓ ≤ lmax ∧ (torusLeeSphere (0 : Fin d → ZMod L) ℓ).Nonempty then
        (ℓ : ℝ) ^ (-μ)
      else 0 := (rfl)

/-- `discreteLevyLenWeight d L μ lmax ℓ` is always nonnegative. -/
theorem discreteLevyLenWeight_nonneg (d L : ℕ) [NeZero L] (μ : ℝ) (lmax ℓ : ℕ) :
    0 ≤ discreteLevyLenWeight d L μ lmax ℓ := by
  rw [discreteLevyLenWeight_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Total step-length weight for the discrete truncated Lévy walk on `Fin d → ZMod L`. -/
def discreteLevyLenTotalWeight (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 lmax, discreteLevyLenWeight d L μ lmax ℓ

/-- Definitional unfolding of `ProbabilityTheory.discreteLevyLenTotalWeight`. -/
theorem discreteLevyLenTotalWeight_def (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    discreteLevyLenTotalWeight d L μ lmax =
      ∑ ℓ ∈ Finset.Icc 1 lmax, discreteLevyLenWeight d L μ lmax ℓ := (rfl)

/-- `discreteLevyLenTotalWeight d L μ lmax` is always nonnegative. -/
theorem discreteLevyLenTotalWeight_nonneg (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    0 ≤ discreteLevyLenTotalWeight d L μ lmax :=
  Finset.sum_nonneg fun _ _ ↦ discreteLevyLenWeight_nonneg d L μ lmax _

/-- When `1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`, `discreteLevyLenTotalWeight d L μ lmax` is positive. -/
theorem discreteLevyLenTotalWeight_pos {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    0 < discreteLevyLenTotalWeight d L μ lmax := by
  have hne : (torusLeeSphere (0 : Fin d → ZMod L) 1).Nonempty :=
    nonempty_torusLeeSphere_of_le hd 0 (by omega)
  have h1 : 0 < discreteLevyLenWeight d L μ lmax 1 := by
    rw [discreteLevyLenWeight_apply,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨le_rfl, hlmax, hne⟩)]
    positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum
    (fun ℓ _ ↦ discreteLevyLenWeight_nonneg d L μ lmax ℓ)
    (Finset.mem_Icc.mpr ⟨le_rfl, hlmax⟩))

/-- Normalized step-length probability for radius `ℓ` on `Fin d → ZMod L`. -/
def discreteLevyLenProb (d L : ℕ) [NeZero L] (μ : ℝ) (lmax ℓ : ℕ) : ℝ :=
  discreteLevyLenWeight d L μ lmax ℓ / discreteLevyLenTotalWeight d L μ lmax

/-- Definitional unfolding of `ProbabilityTheory.discreteLevyLenProb`. -/
theorem discreteLevyLenProb_def (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    discreteLevyLenProb d L μ lmax =
      fun ℓ ↦ discreteLevyLenWeight d L μ lmax ℓ / discreteLevyLenTotalWeight d L μ lmax := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.discreteLevyLenProb`. -/
@[simp]
theorem discreteLevyLenProb_apply (d L : ℕ) [NeZero L] (μ : ℝ) (lmax ℓ : ℕ) :
    discreteLevyLenProb d L μ lmax ℓ =
      discreteLevyLenWeight d L μ lmax ℓ / discreteLevyLenTotalWeight d L μ lmax := (rfl)

/-- `discreteLevyLenProb d L μ lmax ℓ` is always nonnegative. -/
theorem discreteLevyLenProb_nonneg (d L : ℕ) [NeZero L] (μ : ℝ) (lmax ℓ : ℕ) :
    0 ≤ discreteLevyLenProb d L μ lmax ℓ :=
  div_nonneg (discreteLevyLenWeight_nonneg d L μ lmax ℓ)
    (discreteLevyLenTotalWeight_nonneg d L μ lmax)

/-- When `1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`, the step-length probabilities sum to `1`. -/
theorem sum_discreteLevyLenProb {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    ∑ ℓ ∈ Finset.Icc 1 lmax, discreteLevyLenProb d L μ lmax ℓ = 1 := by
  simp_rw [discreteLevyLenProb_apply]
  rw [← Finset.sum_div, ← discreteLevyLenTotalWeight_def,
    div_self (discreteLevyLenTotalWeight_pos hd hL μ hlmax).ne']

/-- One-step transition probability from `x` to `y` for the discrete truncated Lévy walk on
`Fin d → ZMod L`. -/
def discreteLevyProb (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x y : Fin d → ZMod L) : ℝ :=
  if 1 ≤ torusLeeDist x y ∧ torusLeeDist x y ≤ lmax then
    discreteLevyLenProb d L μ lmax (torusLeeDist x y) /
      ((torusLeeSphere x (torusLeeDist x y)).card : ℝ)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.discreteLevyProb`. -/
theorem discreteLevyProb_def (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    discreteLevyProb d L μ lmax = fun x y ↦
      if 1 ≤ torusLeeDist x y ∧ torusLeeDist x y ≤ lmax then
        discreteLevyLenProb d L μ lmax (torusLeeDist x y) /
          ((torusLeeSphere x (torusLeeDist x y)).card : ℝ)
      else 0 := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.discreteLevyProb`. -/
@[simp]
theorem discreteLevyProb_apply (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x y : Fin d → ZMod L) :
    discreteLevyProb d L μ lmax x y =
      if 1 ≤ torusLeeDist x y ∧ torusLeeDist x y ≤ lmax then
        discreteLevyLenProb d L μ lmax (torusLeeDist x y) /
          ((torusLeeSphere x (torusLeeDist x y)).card : ℝ)
      else 0 := (rfl)

/-- Every transition probability `discreteLevyProb d L μ lmax x y` is nonnegative. -/
theorem discreteLevyProb_nonneg (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x y : Fin d → ZMod L) : 0 ≤ discreteLevyProb d L μ lmax x y := by
  rw [discreteLevyProb_apply]
  split_ifs
  · exact div_nonneg (discreteLevyLenProb_nonneg d L μ lmax _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- `discreteLevyProb` is symmetric in `(x, y)`. -/
theorem discreteLevyProb_symm (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x y : Fin d → ZMod L) :
    discreteLevyProb d L μ lmax x y = discreteLevyProb d L μ lmax y x := by
  simp only [discreteLevyProb_apply, torusDist_comm x y, card_torusLeeSphere x,
    card_torusLeeSphere y]

/-- `discreteLevyProb` is invariant under right translation. -/
theorem discreteLevyProb_add_right (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x y z : Fin d → ZMod L) :
    discreteLevyProb d L μ lmax (x + z) (y + z) = discreteLevyProb d L μ lmax x y := by
  simp only [discreteLevyProb_apply, torusDist_add_right x y z, card_torusLeeSphere (x + z),
    card_torusLeeSphere x]

/-- When `1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`, each row of `discreteLevyProb` sums to `1`. -/
theorem discreteLevyProb_sum_eq_one {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) (x : Fin d → ZMod L) :
    ∑ y : Fin d → ZMod L, discreteLevyProb d L μ lmax x y = 1 := by
  let B : Finset (Fin d → ZMod L) := (Finset.Icc 1 lmax).biUnion (torusLeeSphere x)
  have hcompl : ∑ y ∈ Bᶜ, discreteLevyProb d L μ lmax x y = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hnot : ¬ (1 ≤ torusLeeDist x y ∧ torusLeeDist x y ≤ lmax) := by
      intro hmem
      apply Finset.mem_compl.mp hy
      exact Finset.mem_biUnion.mpr ⟨torusLeeDist x y, Finset.mem_Icc.mpr hmem,
        mem_torusLeeSphere.mpr rfl⟩
    rw [discreteLevyProb_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
  rw [← Finset.sum_add_sum_compl B (discreteLevyProb d L μ lmax x), hcompl, add_zero]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 lmax : Set ℕ) (torusLeeSphere x) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hya hyb
    exact hab ((mem_torusLeeSphere.mp hya).symm.trans (mem_torusLeeSphere.mp hyb))
  rw [Finset.sum_biUnion hdisj]
  have hterm : ∀ ℓ ∈ Finset.Icc 1 lmax,
      ∑ y ∈ torusLeeSphere x ℓ, discreteLevyProb d L μ lmax x y =
        discreteLevyLenProb d L μ lmax ℓ := by
    intro ℓ hℓ
    have hℓ_bd : 1 ≤ ℓ ∧ ℓ ≤ lmax := Finset.mem_Icc.mp hℓ
    by_cases hne : (torusLeeSphere x ℓ).Nonempty
    · have hcard_pos : (0 : ℝ) < ((torusLeeSphere x ℓ).card : ℝ) :=
        Nat.cast_pos.mpr hne.card_pos
      have hcongr : ∑ y ∈ torusLeeSphere x ℓ, discreteLevyProb d L μ lmax x y =
          ∑ _y ∈ torusLeeSphere x ℓ,
            discreteLevyLenProb d L μ lmax ℓ / ((torusLeeSphere x ℓ).card : ℝ) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hdist : torusLeeDist x y = ℓ := mem_torusLeeSphere.mp hy
        rw [discreteLevyProb_apply, hdist, ite_eq_left_iff.mpr fun h ↦ False.elim (h hℓ_bd)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard0 : (torusLeeSphere (0 : Fin d → ZMod L) ℓ).card = 0 := by
        rw [← card_torusLeeSphere x ℓ, hne, Finset.card_empty]
      have h0empty : ¬ (torusLeeSphere (0 : Fin d → ZMod L) ℓ).Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero]
        exact hcard0
      rw [hne, Finset.sum_empty, discreteLevyLenProb_apply, discreteLevyLenWeight_apply,
        ite_eq_right_iff.mpr (by tauto), zero_div]
  rw [Finset.sum_congr rfl hterm]
  exact sum_discreteLevyLenProb hd hL μ hlmax

/-- Nearest-neighbor (Lee distance `1`) edges have strictly positive transition probability when
`1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`. -/
theorem discreteLevyProb_one_step_pos {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) {x y : Fin d → ZMod L} (hxy : torusLeeDist x y = 1) :
    0 < discreteLevyProb d L μ lmax x y := by
  have hne : (torusLeeSphere (0 : Fin d → ZMod L) 1).Nonempty :=
    nonempty_torusLeeSphere_of_le hd 0 (by omega)
  have hcard : 0 < (torusLeeSphere x 1).card := by
    rw [card_torusLeeSphere]
    exact hne.card_pos
  have hw : 0 < discreteLevyLenWeight d L μ lmax 1 := by
    rw [discreteLevyLenWeight_apply,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨le_rfl, hlmax, hne⟩)]
    positivity
  have htot : 0 < discreteLevyLenTotalWeight d L μ lmax :=
    discreteLevyLenTotalWeight_pos hd hL μ hlmax
  rw [discreteLevyProb_apply, hxy, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨le_rfl, hlmax⟩),
    discreteLevyLenProb_apply]
  exact div_pos (div_pos hw htot) (Nat.cast_pos.mpr hcard)

/-- Transition matrix of the discrete truncated Lévy walk on `Fin d → ZMod L`. -/
def discreteLevyMatrix (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℝ :=
  Matrix.of (discreteLevyProb d L μ lmax)

/-- Definitional unfolding of `ProbabilityTheory.discreteLevyMatrix`. -/
theorem discreteLevyMatrix_def (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    discreteLevyMatrix d L μ lmax = Matrix.of (discreteLevyProb d L μ lmax) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.discreteLevyMatrix`. -/
@[simp, grind =]
theorem discreteLevyMatrix_apply (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x y : Fin d → ZMod L) :
    discreteLevyMatrix d L μ lmax x y = discreteLevyProb d L μ lmax x y := (rfl)

/-- `discreteLevyMatrix d L μ lmax` is row-stochastic when `1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`. -/
theorem isStochasticMatrix_discreteLevyMatrix {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    IsStochasticMatrix (discreteLevyMatrix d L μ lmax) :=
  ⟨fun x y ↦ discreteLevyProb_nonneg d L μ lmax x y,
    fun x ↦ discreteLevyProb_sum_eq_one hd hL μ hlmax x⟩

/-- `discreteLevyMatrix d L μ lmax` is reversible with respect to the uniform distribution
`fun _ ↦ ((L ^ d : ℕ) : ℝ)⁻¹`. -/
theorem isReversibleMeasure_discreteLevyMatrix_uniform (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    IsReversibleMeasure (discreteLevyMatrix d L μ lmax)
      (fun _ : Fin d → ZMod L ↦ ((L ^ d : ℕ) : ℝ)⁻¹) := by
  intro x y
  simp only [discreteLevyMatrix_apply, discreteLevyProb_symm d L μ lmax x y]

/-- The uniform distribution is stationary for `discreteLevyMatrix` when `1 ≤ d`, `2 ≤ L`, and
`1 ≤ lmax`. -/
theorem isStationaryMeasure_discreteLevyMatrix_uniform {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    (hL : 2 ≤ L) (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    IsStationaryMeasure (discreteLevyMatrix d L μ lmax)
      (fun _ : Fin d → ZMod L ↦ ((L ^ d : ℕ) : ℝ)⁻¹) :=
  (isReversibleMeasure_discreteLevyMatrix_uniform d L μ lmax).isStationaryMeasure
    (isStochasticMatrix_discreteLevyMatrix hd hL μ hlmax)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Transition kernel of the discrete truncated Lévy walk on `Fin d → ZMod L`. -/
def discreteLevyKernel (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    Kernel (Fin d → ZMod L) (Fin d → ZMod L) :=
  Kernel.ofFunOfCountable fun x ↦
    ∑ y : Fin d → ZMod L, ENNReal.ofReal (discreteLevyProb d L μ lmax x y) • Measure.dirac y

/-- Definitional unfolding of `ProbabilityTheory.discreteLevyKernel`. -/
theorem discreteLevyKernel_def (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    discreteLevyKernel d L μ lmax = Kernel.ofFunOfCountable fun x ↦
      ∑ y : Fin d → ZMod L, ENNReal.ofReal (discreteLevyProb d L μ lmax x y) • Measure.dirac y :=
  (rfl)

/-- Row measure evaluation of `ProbabilityTheory.discreteLevyKernel`. -/
theorem discreteLevyKernel_apply (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x : Fin d → ZMod L) :
    discreteLevyKernel d L μ lmax x =
      ∑ y : Fin d → ZMod L, ENNReal.ofReal (discreteLevyProb d L μ lmax x y) • Measure.dirac y :=
  (rfl)

/-- Singleton evaluation of `ProbabilityTheory.discreteLevyKernel`. -/
@[simp]
theorem discreteLevyKernel_apply_singleton (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x y : Fin d → ZMod L) :
    discreteLevyKernel d L μ lmax x {y} = ENNReal.ofReal (discreteLevyProb d L μ lmax x y) := by
  classical
  rw [discreteLevyKernel_apply, finset_sum_measure_apply]
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `discreteLevyKernel d L μ lmax` is a Markov kernel when `1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`. -/
theorem isMarkovKernel_discreteLevyKernel {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    IsMarkovKernel (discreteLevyKernel d L μ lmax) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [discreteLevyKernel_apply, finset_sum_measure_apply]
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ discreteLevyProb_nonneg d L μ lmax x y),
    discreteLevyProb_sum_eq_one hd hL μ hlmax x, ENNReal.ofReal_one]

/-- The standard `1 / 2`-lazy discrete truncated Lévy walk kernel on `Fin d → ZMod L`. -/
def lazyDiscreteLevyKernel (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    Kernel (Fin d → ZMod L) (Fin d → ZMod L) :=
  ProbabilityTheory.Kernel.stdLazyKernel (discreteLevyKernel d L μ lmax)

/-- Definitional unfolding of `ProbabilityTheory.lazyDiscreteLevyKernel`. -/
theorem lazyDiscreteLevyKernel_def (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    lazyDiscreteLevyKernel d L μ lmax =
      ProbabilityTheory.Kernel.stdLazyKernel (discreteLevyKernel d L μ lmax) := (rfl)

/-- Row measure evaluation of `ProbabilityTheory.lazyDiscreteLevyKernel`. -/
@[simp]
theorem lazyDiscreteLevyKernel_apply (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x : Fin d → ZMod L) :
    lazyDiscreteLevyKernel d L μ lmax x =
      (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • discreteLevyKernel d L μ lmax x := by
  rw [lazyDiscreteLevyKernel_def, ProbabilityTheory.Kernel.stdLazyKernel_apply]

/-- The standard `1 / 2`-lazy discrete truncated Lévy walk matrix on `Fin d → ZMod L`. -/
def lazyDiscreteLevyMatrix (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℝ :=
  Matrix.lazyChain (discreteLevyMatrix d L μ lmax)

/-- Definitional unfolding of `ProbabilityTheory.lazyDiscreteLevyMatrix`. -/
theorem lazyDiscreteLevyMatrix_def (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    lazyDiscreteLevyMatrix d L μ lmax = Matrix.lazyChain (discreteLevyMatrix d L μ lmax) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.lazyDiscreteLevyMatrix`. -/
@[simp, grind =]
theorem lazyDiscreteLevyMatrix_apply (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x y : Fin d → ZMod L) :
    lazyDiscreteLevyMatrix d L μ lmax x y =
      (1 / 2 : ℝ) * ((if x = y then 1 else 0) + discreteLevyProb d L μ lmax x y) := by
  rw [lazyDiscreteLevyMatrix_def, Matrix.lazyChain_apply, discreteLevyMatrix_apply]

/-- `lazyDiscreteLevyKernel d L μ lmax` is a Markov kernel when `1 ≤ d`, `2 ≤ L`, and
`1 ≤ lmax`. -/
theorem isMarkovKernel_lazyDiscreteLevyKernel {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    IsMarkovKernel (lazyDiscreteLevyKernel d L μ lmax) := by
  have hk : IsMarkovKernel (discreteLevyKernel d L μ lmax) :=
    isMarkovKernel_discreteLevyKernel hd hL μ hlmax
  rw [lazyDiscreteLevyKernel_def]
  exact ProbabilityTheory.Kernel.instIsMarkovKernelStdLazyKernel _

/-- `lazyDiscreteLevyMatrix d L μ lmax` is row-stochastic when `1 ≤ d`, `2 ≤ L`, and
`1 ≤ lmax`. -/
theorem isStochasticMatrix_lazyDiscreteLevyMatrix {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    IsStochasticMatrix (lazyDiscreteLevyMatrix d L μ lmax) := by
  rw [lazyDiscreteLevyMatrix_def]
  exact Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_discreteLevyMatrix hd hL μ hlmax)

/-- `lazyDiscreteLevyMatrix d L μ lmax` is reversible with respect to the uniform distribution. -/
theorem isReversibleMeasure_lazyDiscreteLevyMatrix_uniform (d L : ℕ) [NeZero L]
    (μ : ℝ) (lmax : ℕ) :
    IsReversibleMeasure (lazyDiscreteLevyMatrix d L μ lmax)
      (fun _ : Fin d → ZMod L ↦ ((L ^ d : ℕ) : ℝ)⁻¹) := by
  rw [lazyDiscreteLevyMatrix_def]
  exact Matrix.isReversibleMeasure_lazyChain
    (isReversibleMeasure_discreteLevyMatrix_uniform d L μ lmax)

/-- `discreteLevyKernel d L μ lmax` is reversible with respect to `uniformOn Set.univ`. -/
theorem isReversible_discreteLevyKernel_uniformOn (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    (discreteLevyKernel d L μ lmax).IsReversible
      (uniformOn (Set.univ : Set (Fin d → ZMod L))) := by
  rw [ProbabilityTheory.Kernel.isReversible_iff_singleton]
  intro x y
  simp only [discreteLevyKernel_apply_singleton, discreteLevyProb_symm d L μ lmax x y,
    uniformOn_univ, Measure.count_singleton]

/-- `lazyDiscreteLevyKernel d L μ lmax` is reversible with respect to `uniformOn Set.univ`. -/
theorem isReversible_lazyDiscreteLevyKernel_uniformOn (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    (lazyDiscreteLevyKernel d L μ lmax).IsReversible
      (uniformOn (Set.univ : Set (Fin d → ZMod L))) := by
  rw [lazyDiscreteLevyKernel_def]
  exact (isReversible_discreteLevyKernel_uniformOn d L μ lmax).stdLazyKernel

private lemma exists_step_closer {d L : ℕ} [NeZero L] {x y : Fin d → ZMod L}
    (hxy : 1 ≤ torusLeeDist x y) :
    ∃ z : Fin d → ZMod L, torusLeeDist x z = 1 ∧ torusLeeDist z y = torusLeeDist x y - 1 := by
  have hex : ∃ i : Fin d, 0 < torusCoordDist L (x i) (y i) := by
    by_contra! hzero
    have h0 : torusLeeDist x y = 0 := by
      rw [torusLeeDist_def]
      exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hzero i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hne : x i₀ ≠ y i₀ := fun heq ↦ by
    have : torusCoordDist L (x i₀) (y i₀) = 0 := (torusCoordDist_eq_zero_iff L).mpr heq
    omega
  have hLsum : (x i₀ - y i₀).val + (y i₀ - x i₀).val = L := by
    have h1 : x i₀ - y i₀ ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (x i₀ - y i₀).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp h1)
    have hlt : (x i₀ - y i₀).val < L := ZMod.val_lt _
    rw [show y i₀ - x i₀ = -(x i₀ - y i₀) by ring, ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
    omega
  have hL2 : 2 ≤ L := by
    have h1 : 0 < (x i₀ - y i₀).val :=
      Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp (sub_ne_zero.mpr hne))
    have h2 : 0 < (y i₀ - x i₀).val :=
      Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp (sub_ne_zero.mpr hne.symm))
    omega
  have hstep1 : torusCoordDist L 0 (1 : ZMod L) = 1 := by
    simpa using torusCoordDist_zero_natCast_of_le (L := L) (ℓ := 1) (by omega)
  have hstep_neg1 : torusCoordDist L 0 (-1 : ZMod L) = 1 := by
    have h := torusCoordDist_add_right L 0 1 (-1)
    rw [zero_add, add_neg_cancel, torusCoordDist_comm, hstep1] at h
    exact h
  rcases le_or_gt (y i₀ - x i₀).val (x i₀ - y i₀).val with hle | hlt
  · let z : Fin d → ZMod L := x + Pi.single i₀ 1
    refine ⟨z, ?_, ?_⟩
    · rw [torusDist_eq_zero_sub, add_sub_cancel_left, torusLeeDist_def,
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp [Pi.single_eq_same, hstep1]
    · have hcoord_z : torusCoordDist L (z i₀) (y i₀) = torusCoordDist L (x i₀) (y i₀) - 1 := by
        have hpos_yx : 1 ≤ (y i₀ - x i₀).val :=
          Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp (sub_ne_zero.mpr hne.symm))
        have hd_xy : torusCoordDist L (x i₀) (y i₀) = (y i₀ - x i₀).val := by
          rw [torusCoordDist_def]; exact min_eq_right hle
        rw [hd_xy]
        have hzy : y i₀ - z i₀ = (y i₀ - x i₀) - 1 := by simp [z, Pi.single_eq_same]; ring
        have hval1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega : L ≠ 1)
        have hval_zy : (y i₀ - z i₀).val = (y i₀ - x i₀).val - 1 := by
          rw [hzy, ZMod.val_sub (hval1 ▸ hpos_yx), hval1]
        by_cases hy1 : (y i₀ - x i₀).val = 1
        · have hzero : y i₀ - z i₀ = 0 := by rw [← ZMod.val_eq_zero, hval_zy, hy1]
          rw [sub_eq_zero] at hzero
          simp [← hzero, hy1]
        · have hne_zy : y i₀ - z i₀ ≠ 0 := by
            intro h0; rw [← ZMod.val_eq_zero, hval_zy] at h0; omega
          have hval_yz : (z i₀ - y i₀).val = L - ((y i₀ - x i₀).val - 1) := by
            rw [show z i₀ - y i₀ = -(y i₀ - z i₀) by ring, ZMod.neg_val', hval_zy,
              Nat.mod_eq_of_lt (by omega)]
          rw [torusCoordDist_def, hval_yz, hval_zy]
          exact min_eq_right (by omega)
      rw [torusLeeDist_def, torusLeeDist_def,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ torusCoordDist L (x i) (y i))
          (Finset.mem_univ i₀),
        hcoord_z]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, torusCoordDist L (z i) (y i) =
          ∑ i ∈ Finset.univ.erase i₀, torusCoordDist L (x i) (y i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [z, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      have hge : 1 ≤ torusCoordDist L (x i₀) (y i₀) := hi₀
      omega
  · let z : Fin d → ZMod L := x + Pi.single i₀ (-1)
    refine ⟨z, ?_, ?_⟩
    · rw [torusDist_eq_zero_sub, add_sub_cancel_left, torusLeeDist_def,
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp [Pi.single_eq_same, hstep_neg1]
    · have hcoord_z : torusCoordDist L (z i₀) (y i₀) = torusCoordDist L (x i₀) (y i₀) - 1 := by
        have hpos_xy : 1 ≤ (x i₀ - y i₀).val :=
          Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp (sub_ne_zero.mpr hne))
        have hd_xy : torusCoordDist L (x i₀) (y i₀) = (x i₀ - y i₀).val := by
          rw [torusCoordDist_def]; exact min_eq_left hlt.le
        rw [hd_xy]
        have hzy : z i₀ - y i₀ = (x i₀ - y i₀) - 1 := by simp [z, Pi.single_eq_same]; ring
        have hval1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega : L ≠ 1)
        have hval_zy : (z i₀ - y i₀).val = (x i₀ - y i₀).val - 1 := by
          rw [hzy, ZMod.val_sub (hval1 ▸ hpos_xy), hval1]
        by_cases hx1 : (x i₀ - y i₀).val = 1
        · have hzero : z i₀ - y i₀ = 0 := by rw [← ZMod.val_eq_zero, hval_zy, hx1]
          rw [sub_eq_zero] at hzero
          simp [hzero, hx1]
        · have hne_zy : z i₀ - y i₀ ≠ 0 := by
            intro h0; rw [← ZMod.val_eq_zero, hval_zy] at h0; omega
          have hval_yz : (y i₀ - z i₀).val = L - ((x i₀ - y i₀).val - 1) := by
            rw [show y i₀ - z i₀ = -(z i₀ - y i₀) by ring, ZMod.neg_val', hval_zy,
              Nat.mod_eq_of_lt (by omega)]
          rw [torusCoordDist_def, hval_zy, hval_yz]
          exact min_eq_left (by omega)
      rw [torusLeeDist_def, torusLeeDist_def,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ torusCoordDist L (x i) (y i))
          (Finset.mem_univ i₀),
        hcoord_z]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, torusCoordDist L (z i) (y i) =
          ∑ i ∈ Finset.univ.erase i₀, torusCoordDist L (x i) (y i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [z, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      have hge : 1 ≤ torusCoordDist L (x i₀) (y i₀) := hi₀
      omega

private lemma discreteLevyMatrix_nonneg (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ)
    (x y : Fin d → ZMod L) : 0 ≤ discreteLevyMatrix d L μ lmax x y := by
  rw [discreteLevyMatrix_apply]
  exact discreteLevyProb_nonneg d L μ lmax x y

private lemma discreteLevyMatrix_pow_pos_of_dist {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    ∀ m : ℕ, 1 ≤ m → ∀ x y : Fin d → ZMod L, torusLeeDist x y = m →
      0 < (discreteLevyMatrix d L μ lmax ^ m) x y := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ n ih =>
    intro _ x y hxy
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [zero_add, pow_one, discreteLevyMatrix_apply]
      exact discreteLevyProb_one_step_pos hd hL μ hlmax hxy
    · obtain ⟨z, hxz, hzy⟩ := exists_step_closer (by omega : 1 ≤ torusLeeDist x y)
      rw [hxy, Nat.add_sub_cancel] at hzy
      have h1 : 0 < (discreteLevyMatrix d L μ lmax ^ 1) x z := by
        rw [pow_one, discreteLevyMatrix_apply]
        exact discreteLevyProb_one_step_pos hd hL μ hlmax hxz
      have h2 : 0 < (discreteLevyMatrix d L μ lmax ^ n) z y :=
        ih (Nat.pos_of_ne_zero hn0) z y hzy
      rw [show n + 1 = 1 + n by omega]
      exact Matrix.pow_apply_add_pos_of_pos (discreteLevyMatrix_nonneg d L μ lmax) h1 h2

/-- When `1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`, `discreteLevyMatrix d L μ lmax` is irreducible. -/
theorem isIrreducible_discreteLevyMatrix {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    (discreteLevyMatrix d L μ lmax).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (discreteLevyMatrix_nonneg d L μ lmax)]
  intro x y
  by_cases hxy : torusLeeDist x y = 0
  · obtain ⟨z, hz⟩ := nonempty_torusLeeSphere_of_le hd x (by omega : 1 ≤ L / 2)
    have hxz : torusLeeDist x z = 1 := mem_torusLeeSphere.mp hz
    have hzx : torusLeeDist z x = 1 := by rw [torusDist_comm]; exact hxz
    have hy : x = y := (torusDist_eq_zero_iff).mp hxy
    subst hy
    refine ⟨2, by omega, ?_⟩
    have h1 : 0 < (discreteLevyMatrix d L μ lmax ^ 1) x z := by
      rw [pow_one, discreteLevyMatrix_apply]
      exact discreteLevyProb_one_step_pos hd hL μ hlmax hxz
    have h2 : 0 < (discreteLevyMatrix d L μ lmax ^ 1) z x := by
      rw [pow_one, discreteLevyMatrix_apply]
      exact discreteLevyProb_one_step_pos hd hL μ hlmax hzx
    exact Matrix.pow_apply_add_pos_of_pos (discreteLevyMatrix_nonneg d L μ lmax) h1 h2
  · exact ⟨torusLeeDist x y, Nat.pos_of_ne_zero hxy,
      discreteLevyMatrix_pow_pos_of_dist hd hL μ hlmax (torusLeeDist x y)
        (Nat.pos_of_ne_zero hxy) x y rfl⟩

/-- When `1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`, the lazy chain `lazyDiscreteLevyMatrix d L μ lmax` is
primitive. -/
theorem isPrimitive_lazyDiscreteLevyMatrix {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    (lazyDiscreteLevyMatrix d L μ lmax).IsPrimitive := by
  rw [lazyDiscreteLevyMatrix_def]
  exact Matrix.isPrimitive_lazyChain_of_isIrreducible
    (isIrreducible_discreteLevyMatrix hd hL μ hlmax)

private lemma discreteLevyKernel_pow_apply_singleton {d L : ℕ} [NeZero L] (μ : ℝ) (lmax : ℕ) :
    ∀ k : ℕ, ∀ x y : Fin d → ZMod L,
      (discreteLevyKernel d L μ lmax ^ k) x {y} =
        ENNReal.ofReal ((discreteLevyMatrix d L μ lmax ^ k) x y) := by
  intro k
  induction k with
  | zero =>
    intro x y
    rw [pow_zero, ProbabilityTheory.Kernel.one_def, ProbabilityTheory.Kernel.id_apply, pow_zero,
      Matrix.one_apply, Measure.dirac_apply' x (measurableSet_singleton y)]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  | succ k ih =>
    intro x y
    rw [ProbabilityTheory.Kernel.pow_add_apply_singleton, pow_one, pow_succ,
      Matrix.mul_apply, tsum_fintype]
    have hnn : ∀ z ∈ (Finset.univ : Finset (Fin d → ZMod L)),
        0 ≤ (discreteLevyMatrix d L μ lmax ^ k) x z * discreteLevyMatrix d L μ lmax z y :=
      fun z _ ↦ mul_nonneg
        (Matrix.pow_apply_nonneg (discreteLevyMatrix_nonneg d L μ lmax) k x z)
        (discreteLevyMatrix_nonneg d L μ lmax z y)
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ih x z, discreteLevyKernel_apply_singleton, ← discreteLevyMatrix_apply d L μ lmax z y,
      ENNReal.ofReal_mul (Matrix.pow_apply_nonneg (discreteLevyMatrix_nonneg d L μ lmax) k x z)]

/-- When `1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`, `discreteLevyKernel d L μ lmax` is irreducible with
respect to `Measure.count`. -/
theorem isIrreducible_count_discreteLevyKernel {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    ProbabilityTheory.Kernel.IsIrreducible Measure.count (discreteLevyKernel d L μ lmax) := by
  have hk : IsMarkovKernel (discreteLevyKernel d L μ lmax) :=
    isMarkovKernel_discreteLevyKernel hd hL μ hlmax
  rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  rw [ProbabilityTheory.Kernel.reaches_def]
  have hirr := (Matrix.isIrreducible_iff_exists_pow_pos
    (discreteLevyMatrix_nonneg d L μ lmax)).mp (isIrreducible_discreteLevyMatrix hd hL μ hlmax)
  obtain ⟨k, hk0, hpos⟩ := hirr x y
  refine ⟨k, ?_⟩
  rw [discreteLevyKernel_pow_apply_singleton, ENNReal.ofReal_pos]
  exact hpos

/-- When `1 ≤ d`, `2 ≤ L`, and `1 ≤ lmax`, `lazyDiscreteLevyKernel d L μ lmax` is irreducible with
respect to `Measure.count`. -/
theorem isIrreducible_count_lazyDiscreteLevyKernel {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (μ : ℝ) {lmax : ℕ} (hlmax : 1 ≤ lmax) :
    ProbabilityTheory.Kernel.IsIrreducible Measure.count (lazyDiscreteLevyKernel d L μ lmax) := by
  have hk : IsMarkovKernel (discreteLevyKernel d L μ lmax) :=
    isMarkovKernel_discreteLevyKernel hd hL μ hlmax
  have hirr :
      ProbabilityTheory.Kernel.IsIrreducible Measure.count (discreteLevyKernel d L μ lmax) :=
    isIrreducible_count_discreteLevyKernel hd hL μ hlmax
  rw [lazyDiscreteLevyKernel_def]
  exact ProbabilityTheory.Kernel.instIsIrreducibleCountStdLazyKernel _

/-- For every `d, L, μ, lmax`, `lazyDiscreteLevyKernel d L μ lmax` is aperiodic. -/
theorem isAperiodic_lazyDiscreteLevyKernel (d L : ℕ) [NeZero L] (μ : ℝ) (lmax : ℕ) :
    (lazyDiscreteLevyKernel d L μ lmax).IsAperiodic := by
  rw [lazyDiscreteLevyKernel_def]
  exact ProbabilityTheory.Kernel.isAperiodic_stdLazyKernel _

end DiscreteTorusLevy

/-! ### 4. Concrete Normalization Witnesses -/

section Witnesses

/-- Concrete normalization witness for finite cutoff: `levyNormConst 2 (ENNReal.ofReal 4) = 4 / 7`.
-/
theorem levyNormConst_two_ofReal_four : levyNormConst 2 (ENNReal.ofReal 4) = 4 / 7 := by
  rw [levyNormConst_ofReal_eq (by norm_num) (by norm_num)]
  have h4 : (4 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 4 := by
    rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]; norm_num
  rw [h4]
  norm_num

/-- Concrete normalization witness for the untruncated law: `levyNormConst 2 ⊤ = 1 / 2`. -/
theorem levyNormConst_two_top : levyNormConst 2 ⊤ = 1 / 2 := by
  rw [levyNormConst_top_eq (by norm_num)]
  norm_num

end Witnesses

end ProbabilityTheory
