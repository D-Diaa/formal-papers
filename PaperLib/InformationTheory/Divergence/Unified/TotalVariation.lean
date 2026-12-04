module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.InformationTheory.FDivergence.Finite
import PaperLib.InformationTheory.Renyi.Hellinger
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Normalized Total Variation Distance for Measures and Finite Distributions

Normalized total variation distance in the $[0, 1]$ probability convention for general measures
and finite distributions, bridging Mathlib's unnormalized total variation distance
`MeasureTheory.tvDist`, Csiszár's general $f$-divergence, Scheffé's identities, bounded-test
Kantorovich duality, data-processing inequalities, tensorization subadditivity on finite
products, and exact evaluation on Bernoulli measures.

## Main declarations

* `InformationTheory.UnifiedDiv.tvDistMeasure`, `InformationTheory.UnifiedDiv.tvDistFinite`:
  normalized half-$L^1$ total variation distance on measurable spaces and finite index types.
* `InformationTheory.UnifiedDiv.tvDistMeasure_eq_half_tvDist`,
  `InformationTheory.UnifiedDiv.ofReal_tvDistMeasure_eq_half_etvDist`,
  `InformationTheory.UnifiedDiv.ofReal_tvDistMeasure_eq_csiszarFDiv`,
  `InformationTheory.UnifiedDiv.ofReal_tvDistMeasure_eq_fDiv_of_ac`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_half_integral_of_ac`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_half_integral_rnDeriv_sub_one`:
  bridges to Mathlib total variation, Csiszár $f$-divergence, and dominating-measure invariance.
* `InformationTheory.UnifiedDiv.tvDistMeasure_self`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_comm`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_nonneg`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_le_one`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_zero_iff`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_triangle`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_of_mutuallySingular`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_dirac_left`:
  metric axioms, $[0, 1]$ range, mutual singularity, and Dirac evaluation.
* `InformationTheory.UnifiedDiv.abs_measureReal_sub_le_tvDistMeasure`,
  `InformationTheory.UnifiedDiv.exists_measurableSet_measureReal_sub_eq_tvDistMeasure`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_sSup_abs_measureReal_sub`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_sSup_measureReal_sub`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_one_sub_integral_min_of_ac`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_one_sub_integral_min`:
  Scheffé's variational and overlap identities.
* `InformationTheory.UnifiedDiv.abs_integral_sub_le_two_mul_tvDistMeasure`,
  `InformationTheory.UnifiedDiv.abs_integral_sub_le_tvDistMeasure_of_mem_Icc`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_half_sSup_integral_abs_le_one`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_sSup_integral_Icc_zero_one`:
  Kantorovich bounded-test dual representations over $[-1, 1]$ and $[0, 1]$.
* `InformationTheory.UnifiedDiv.tvDistMeasure_map_le`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_map_measurableEquiv`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_comp_right_le`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_compProd_left`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_prod_right`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_prod_left`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_prod_le_add`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_pi_le_sum`:
  data-processing inequalities, product invariances, and finite product subadditivity.
* `InformationTheory.UnifiedDiv.tvDistFinite_self`,
  `InformationTheory.UnifiedDiv.tvDistFinite_comm`,
  `InformationTheory.UnifiedDiv.tvDistFinite_nonneg`,
  `InformationTheory.UnifiedDiv.tvDistFinite_triangle`,
  `InformationTheory.UnifiedDiv.tvDistFinite_eq_zero_iff`,
  `InformationTheory.UnifiedDiv.tvDistFinite_le_one`,
  `InformationTheory.UnifiedDiv.tvDistFinite_eq_one_sub_sum_min`,
  `InformationTheory.UnifiedDiv.tvDistFinite_eq_sum_max_sub`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_eq_tvDistFinite`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_pmf_eq_tvDistFinite`,
  `InformationTheory.UnifiedDiv.ofReal_tvDistFinite_pmf_eq_pmfFDiv`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_bernoulliMeasure`,
  `InformationTheory.UnifiedDiv.exists_bool_tvDistMeasure_strict_bounds`:
  finite distribution API, PMF and Bernoulli formulas, and a strict non-vacuity witness.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace InformationTheory.UnifiedDiv

/-! ### Primary definitions -/

/-- Normalized total variation distance between two measures, defined as half the $L^1$
distance between their Radon–Nikodym densities with respect to `μ + ν`. For probability
measures this takes values in `[0, 1]`. -/
noncomputable def tvDistMeasure {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν)

/-- Normalized total variation distance between two real-valued weight functions on a finite
type, defined as half the $\ell^1$ distance between them. -/
noncomputable def tvDistFinite {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p x - q x|

/-- Unfolding identity for `tvDistMeasure`. -/
theorem tvDistMeasure_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    tvDistMeasure μ ν =
      (1 / 2 : ℝ) * ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) :=
  by rfl

/-- Unfolding identity for `tvDistFinite`. -/
theorem tvDistFinite_def {α : Type*} [Fintype α] (p q : α → ℝ) :
    tvDistFinite p q = (1 / 2 : ℝ) * ∑ x : α, |p x - q x| := by
  rfl

/-- Norm formulation of `tvDistMeasure`. -/
theorem tvDistMeasure_eq_half_integral_norm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    tvDistMeasure μ ν =
      (1 / 2 : ℝ) *
        ∫ x, ‖(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal‖ ∂(μ + ν) := by
  simp only [tvDistMeasure_def, Real.norm_eq_abs]

/-! ### Private helper lemmas -/

private lemma convexOn_abs_sub_one_div_two :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x _ y _ a b ha hb hab
  have h1 : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by nlinarith
  have htri : |a * (x - 1) + b * (y - 1)| ≤ a * |x - 1| + b * |y - 1| := by
    calc |a * (x - 1) + b * (y - 1)|
        ≤ |a * (x - 1)| + |b * (y - 1)| := abs_add_le _ _
      _ = |a| * |x - 1| + |b| * |y - 1| := by rw [abs_mul, abs_mul]
      _ = a * |x - 1| + b * |y - 1| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  simp only [smul_eq_mul]
  rw [h1]
  linarith

private lemma integrable_abs_sub_rnDeriv {X : Type*} [MeasurableSpace X]
    (μ ν lam : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x ↦ |(μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal|) lam :=
  (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs

private lemma setIntegral_toReal_rnDeriv {X : Type*} [MeasurableSpace X]
    {μ lam : Measure X} [SigmaFinite lam] [IsFiniteMeasure μ] (hμ : μ ≪ lam)
    {A : Set X} (hA : MeasurableSet A) :
    ∫ x in A, (μ.rnDeriv lam x).toReal ∂lam = μ.real A := by
  have h := MeasureTheory.setIntegral_rnDeriv_smul (f := fun _ : X ↦ (1 : ℝ)) hμ hA
  simpa only [smul_eq_mul, mul_one, setIntegral_const, smul_eq_mul] using h

private lemma integral_toReal_rnDeriv {X : Type*} [MeasurableSpace X]
    {μ lam : Measure X} [SigmaFinite lam] [IsFiniteMeasure μ] (hμ : μ ≪ lam) :
    ∫ x, (μ.rnDeriv lam x).toReal ∂lam = μ.real Set.univ := by
  have h := setIntegral_toReal_rnDeriv hμ MeasurableSet.univ
  simpa only [Measure.restrict_univ] using h

/-! ### Bridges to Mathlib, `FDivergence`, and dominating-measure invariance -/

/-- `tvDistMeasure` is half of Mathlib's unnormalized `MeasureTheory.tvDist` for finite
measures. -/
theorem tvDistMeasure_eq_half_tvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDistMeasure μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  rw [tvDistMeasure_def]
  congr 1
  have hint := integrable_abs_sub_rnDeriv μ ν (μ + ν)
  have hlint :
      ∫⁻ x, ENNReal.ofReal |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal|
        ∂(μ + ν) =
      MeasureTheory.etvDist μ ν :=
    (InformationTheory.etvDist_eq_lintegral_rnDeriv (μ := μ) (ν := ν)).symm
  have h1 :
      ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) =
      (∫⁻ x, ENNReal.ofReal |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal|
        ∂(μ + ν)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hint.aestronglyMeasurable
  rw [h1, hlint, ← MeasureTheory.ofReal_tvDist μ ν,
    ENNReal.toReal_ofReal MeasureTheory.tvDist_nonneg]

/-- Extended-nonnegative bridge between `tvDistMeasure` and `MeasureTheory.etvDist`. -/
theorem ofReal_tvDistMeasure_eq_half_etvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (tvDistMeasure μ ν) = MeasureTheory.etvDist μ ν / 2 := by
  rw [tvDistMeasure_eq_half_tvDist, one_div, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, MeasureTheory.ofReal_tvDist,
    div_eq_mul_inv, mul_comm]

/-- Bridge between `tvDistMeasure` and Csiszár's general $f$-divergence for the generator
$f(t) = |t - 1| / 2$. -/
theorem ofReal_tvDistMeasure_eq_csiszarFDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (tvDistMeasure μ ν) =
      InformationTheory.csiszarFDiv (fun t : ℝ ↦ |t - 1| / 2) μ ν := by
  rw [ofReal_tvDistMeasure_eq_half_etvDist, InformationTheory.csiszarFDiv_abs_sub_one_div_two]

/-- Bridge between `tvDistMeasure` and `InformationTheory.fDiv` under absolute continuity
`μ ≪ ν`. -/
theorem ofReal_tvDistMeasure_eq_fDiv_of_ac {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    ENNReal.ofReal (tvDistMeasure μ ν) =
      InformationTheory.fDiv (fun t : ℝ ↦ |t - 1| / 2) μ ν := by
  rw [ofReal_tvDistMeasure_eq_csiszarFDiv, InformationTheory.csiszarFDiv_of_ac _ hμν]

/-- Dominating-measure invariance: `tvDistMeasure μ ν` equals half the $L^1(\lambda)$-distance
between the Radon–Nikodym densities of `μ` and `ν` with respect to any common $\sigma$-finite
dominating measure `lam`. -/
theorem tvDistMeasure_eq_half_integral_of_ac {X : Type*} [MeasurableSpace X]
    {μ ν lam : Measure X} [SigmaFinite lam] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ ≪ lam) (hν : ν ≪ lam) :
    tvDistMeasure μ ν =
      (1 / 2 : ℝ) * ∫ x, |(μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal| ∂lam := by
  rw [tvDistMeasure_def]
  congr 1
  have hsum : μ + ν ≪ lam := hμ.add_left hν
  have h1 :
      ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) =
      ∫ x, ((μ + ν).rnDeriv lam x).toReal *
        |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂lam := by
    simpa only [smul_eq_mul] using
      (MeasureTheory.integral_rnDeriv_smul
        (f := fun x ↦ |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal|) hsum).symm
  rw [h1]
  have hμρ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hchainμ : μ.rnDeriv (μ + ν) * (μ + ν).rnDeriv lam =ᵐ[lam] μ.rnDeriv lam :=
    Measure.rnDeriv_mul_rnDeriv hμρ
  have hchainν : ν.rnDeriv (μ + ν) * (μ + ν).rnDeriv lam =ᵐ[lam] ν.rnDeriv lam :=
    Measure.rnDeriv_mul_rnDeriv hνρ
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hchainμ, hchainν] with x hxμ hxν
  have hrnn : 0 ≤ ((μ + ν).rnDeriv lam x).toReal := ENNReal.toReal_nonneg
  rw [← abs_of_nonneg hrnn, ← abs_mul, mul_sub]
  have hmulμ :
      ((μ + ν).rnDeriv lam x).toReal * (μ.rnDeriv (μ + ν) x).toReal =
      (μ.rnDeriv lam x).toReal := by
    rw [mul_comm, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hxμ
  have hmulν :
      ((μ + ν).rnDeriv lam x).toReal * (ν.rnDeriv (μ + ν) x).toReal =
      (ν.rnDeriv lam x).toReal := by
    rw [mul_comm, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hxν
  rw [hmulμ, hmulν]

/-- Specialization of dominating-measure invariance when `μ ≪ ν`. -/
theorem tvDistMeasure_eq_half_integral_rnDeriv_sub_one {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    tvDistMeasure μ ν = (1 / 2 : ℝ) * ∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
  rw [tvDistMeasure_eq_half_tvDist, MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac hμν]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact abs_sub_comm _ _

/-! ### Metric axioms and range `[0, 1]` -/

/-- Total variation distance from a measure to itself is zero. -/
@[simp, grind =]
theorem tvDistMeasure_self {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    tvDistMeasure μ μ = 0 := by
  simp [tvDistMeasure_def]

/-- Total variation distance is symmetric. -/
theorem tvDistMeasure_comm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    tvDistMeasure μ ν = tvDistMeasure ν μ := by
  simp only [tvDistMeasure_def, add_comm μ ν]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact abs_sub_comm _ _

/-- Total variation distance is nonnegative. -/
theorem tvDistMeasure_nonneg {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    0 ≤ tvDistMeasure μ ν :=
  mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)

/-- Total variation distance between probability measures is at most `1`. -/
theorem tvDistMeasure_le_one {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistMeasure μ ν ≤ 1 := by
  rw [tvDistMeasure_eq_half_tvDist]
  have h := MeasureTheory.tvDist_le_add (μ := μ) (ν := ν)
  simp only [probReal_univ] at h
  linarith

/-- For finite measures, total variation distance vanishes if and only if the measures are
equal. -/
theorem tvDistMeasure_eq_zero_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDistMeasure μ ν = 0 ↔ μ = ν := by
  rw [tvDistMeasure_eq_half_tvDist, mul_eq_zero]
  simp [MeasureTheory.tvDist_eq_zero_iff]

/-- Triangle inequality for `tvDistMeasure` on finite measures. -/
theorem tvDistMeasure_triangle {X : Type*} [MeasurableSpace X]
    (μ ν ξ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    tvDistMeasure μ ξ ≤ tvDistMeasure μ ν + tvDistMeasure ν ξ := by
  rw [tvDistMeasure_eq_half_tvDist, tvDistMeasure_eq_half_tvDist, tvDistMeasure_eq_half_tvDist]
  have h := MeasureTheory.tvDist_triangle μ ν ξ
  linarith

/-- Mutually singular probability measures have total variation distance `1`. -/
theorem tvDistMeasure_of_mutuallySingular {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ⟂ₘ ν) :
    tvDistMeasure μ ν = 1 := by
  rw [tvDistMeasure_eq_half_tvDist, MeasureTheory.tvDist_of_mutuallySingular h,
    probReal_univ, probReal_univ]
  ring

/-- Total variation distance between a Dirac measure and a probability measure. -/
theorem tvDistMeasure_dirac_left {X : Type*} [MeasurableSpace X]
    (x : X) (ν : Measure X) [IsProbabilityMeasure ν] :
    tvDistMeasure (Measure.dirac x) ν = 1 - ν.real {x} := by
  rw [tvDistMeasure_eq_half_tvDist, MeasureTheory.tvDist_dirac_left x]
  ring

/-! ### Scheffé's identities -/

/-- For probability measures, the absolute probability difference on any measurable event is
bounded above by `tvDistMeasure`. -/
theorem abs_measureReal_sub_le_tvDistMeasure {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set X} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ tvDistMeasure μ ν := by
  have hμρ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hint : Integrable
      (fun x ↦ (μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) (μ + ν) :=
    Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv
  have hA_eq :
      μ.real A - ν.real A =
      ∫ x in A, ((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν) := by
    rw [MeasureTheory.integral_sub Measure.integrable_toReal_rnDeriv.integrableOn
      Measure.integrable_toReal_rnDeriv.integrableOn,
      setIntegral_toReal_rnDeriv hμρ hA, setIntegral_toReal_rnDeriv hνρ hA]
  have hAc_eq :
      ν.real Aᶜ - μ.real Aᶜ =
      ∫ x in Aᶜ, ((ν.rnDeriv (μ + ν) x).toReal - (μ.rnDeriv (μ + ν) x).toReal) ∂(μ + ν) := by
    rw [MeasureTheory.integral_sub Measure.integrable_toReal_rnDeriv.integrableOn
      Measure.integrable_toReal_rnDeriv.integrableOn,
      setIntegral_toReal_rnDeriv hνρ hA.compl, setIntegral_toReal_rnDeriv hμρ hA.compl]
  have hcompl : μ.real A - ν.real A = ν.real Aᶜ - μ.real Aᶜ := by
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA]
    ring
  have h1 :
      |μ.real A - ν.real A| ≤
      ∫ x in A, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) := by
    rw [hA_eq]
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm
        (fun x ↦ (μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal)
  have h2 :
      |μ.real A - ν.real A| ≤
      ∫ x in Aᶜ, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) := by
    rw [hcompl, hAc_eq]
    calc |∫ x in Aᶜ, ((ν.rnDeriv (μ + ν) x).toReal - (μ.rnDeriv (μ + ν) x).toReal) ∂(μ + ν)|
        ≤ ∫ x in Aᶜ, |(ν.rnDeriv (μ + ν) x).toReal - (μ.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (fun x ↦ (ν.rnDeriv (μ + ν) x).toReal - (μ.rnDeriv (μ + ν) x).toReal)
      _ = ∫ x in Aᶜ, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) := by
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          exact abs_sub_comm _ _
  have hadd :
      (∫ x in A, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν)) +
      (∫ x in Aᶜ, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν)) =
      ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) :=
    MeasureTheory.integral_add_compl hA hint.abs
  rw [tvDistMeasure_def]
  linarith

/-- Attainment of `tvDistMeasure` on a measurable Scheffé set for probability measures. -/
theorem exists_measurableSet_measureReal_sub_eq_tvDistMeasure {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ A : Set X, MeasurableSet A ∧ μ.real A - ν.real A = tvDistMeasure μ ν := by
  let f : X → ℝ := fun x ↦ (μ.rnDeriv (μ + ν) x).toReal
  let g : X → ℝ := fun x ↦ (ν.rnDeriv (μ + ν) x).toReal
  let A : Set X := {x | g x ≤ f x}
  have hf : Measurable f := (Measure.measurable_rnDeriv μ (μ + ν)).ennreal_toReal
  have hg : Measurable g := (Measure.measurable_rnDeriv ν (μ + ν)).ennreal_toReal
  have hA : MeasurableSet A := measurableSet_le hg hf
  refine ⟨A, hA, ?_⟩
  have hμρ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hfi : Integrable f (μ + ν) := Measure.integrable_toReal_rnDeriv
  have hgi : Integrable g (μ + ν) := Measure.integrable_toReal_rnDeriv
  have hA_eq : μ.real A - ν.real A = ∫ x in A, (f x - g x) ∂(μ + ν) := by
    rw [MeasureTheory.integral_sub hfi.integrableOn hgi.integrableOn,
      setIntegral_toReal_rnDeriv hμρ hA, setIntegral_toReal_rnDeriv hνρ hA]
  have hAc_eq : ν.real Aᶜ - μ.real Aᶜ = ∫ x in Aᶜ, (g x - f x) ∂(μ + ν) := by
    rw [MeasureTheory.integral_sub hgi.integrableOn hfi.integrableOn,
      setIntegral_toReal_rnDeriv hνρ hA.compl, setIntegral_toReal_rnDeriv hμρ hA.compl]
  have hcompl : μ.real A - ν.real A = ν.real Aᶜ - μ.real Aᶜ := by
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA]
    ring
  have hpos : ∫ x in A, |f x - g x| ∂(μ + ν) = ∫ x in A, (f x - g x) ∂(μ + ν) := by
    refine MeasureTheory.setIntegral_congr_fun hA fun x hx ↦ ?_
    exact abs_of_nonneg (sub_nonneg.mpr hx)
  have hneg : ∫ x in Aᶜ, |f x - g x| ∂(μ + ν) = ∫ x in Aᶜ, (g x - f x) ∂(μ + ν) := by
    refine MeasureTheory.setIntegral_congr_fun hA.compl fun x hx ↦ ?_
    have hlt : f x < g x := not_le.mp hx
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have hsum :
      (∫ x in A, |f x - g x| ∂(μ + ν)) + (∫ x in Aᶜ, |f x - g x| ∂(μ + ν)) =
      ∫ x, |f x - g x| ∂(μ + ν) :=
    MeasureTheory.integral_add_compl hA (hfi.sub hgi).abs
  rw [tvDistMeasure_def]
  change μ.real A - ν.real A = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂(μ + ν)
  linarith

/-- Scheffé's variational characterization of `tvDistMeasure` as the supremum of
`|μ.real A - ν.real A|` over measurable sets `A`. -/
theorem tvDistMeasure_eq_sSup_abs_measureReal_sub {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistMeasure μ ν =
      sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} := by
  let S : Set ℝ := {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|}
  have hbdd : BddAbove S := by
    refine ⟨tvDistMeasure μ ν, ?_⟩
    rintro r ⟨A, hA, rfl⟩
    exact abs_measureReal_sub_le_tvDistMeasure hA
  have hne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hEq⟩ := exists_measurableSet_measureReal_sub_eq_tvDistMeasure μ ν
    have hmem : tvDistMeasure μ ν ∈ S := by
      refine ⟨A, hA, ?_⟩
      rw [hEq, abs_of_nonneg (tvDistMeasure_nonneg μ ν)]
    exact le_csSup hbdd hmem
  · refine csSup_le hne ?_
    rintro r ⟨A, hA, rfl⟩
    exact abs_measureReal_sub_le_tvDistMeasure hA

/-- Scheffé's signed variational characterization of `tvDistMeasure` as the supremum of
`μ.real A - ν.real A` over measurable sets `A`. -/
theorem tvDistMeasure_eq_sSup_measureReal_sub {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistMeasure μ ν =
      sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = μ.real A - ν.real A} := by
  let S : Set ℝ := {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = μ.real A - ν.real A}
  have hbdd : BddAbove S := by
    refine ⟨tvDistMeasure μ ν, ?_⟩
    rintro r ⟨A, hA, rfl⟩
    exact (le_abs_self _).trans (abs_measureReal_sub_le_tvDistMeasure hA)
  have hne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hEq⟩ := exists_measurableSet_measureReal_sub_eq_tvDistMeasure μ ν
    exact le_csSup hbdd ⟨A, hA, hEq.symm⟩
  · refine csSup_le hne ?_
    rintro r ⟨A, hA, rfl⟩
    exact (le_abs_self _).trans (abs_measureReal_sub_le_tvDistMeasure hA)

/-- Overlap-integral form of Scheffé's identity relative to any common $\sigma$-finite
dominating measure `lam`. -/
theorem tvDistMeasure_eq_one_sub_integral_min_of_ac {X : Type*} [MeasurableSpace X]
    {μ ν lam : Measure X} [SigmaFinite lam] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ lam) (hν : ν ≪ lam) :
    tvDistMeasure μ ν =
      1 - ∫ x, min (μ.rnDeriv lam x).toReal (ν.rnDeriv lam x).toReal ∂lam := by
  rw [tvDistMeasure_eq_half_integral_of_ac hμ hν]
  have hfi : Integrable (fun x ↦ (μ.rnDeriv lam x).toReal) lam := Measure.integrable_toReal_rnDeriv
  have hgi : Integrable (fun x ↦ (ν.rnDeriv lam x).toReal) lam := Measure.integrable_toReal_rnDeriv
  have hmin_eq :
      (fun x ↦ min (μ.rnDeriv lam x).toReal (ν.rnDeriv lam x).toReal) =
      fun x ↦ (1 / 2 : ℝ) * (((μ.rnDeriv lam x).toReal + (ν.rnDeriv lam x).toReal) -
        |(μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal|) := by
    funext x
    rw [min_def]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]
      ring
  have hadd_i :
      Integrable (fun x ↦ (μ.rnDeriv lam x).toReal + (ν.rnDeriv lam x).toReal) lam :=
    hfi.add hgi
  have habs_i :
      Integrable (fun x ↦ |(μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal|) lam :=
    (hfi.sub hgi).abs
  rw [hmin_eq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub hadd_i habs_i,
    MeasureTheory.integral_add hfi hgi,
    integral_toReal_rnDeriv hμ, integral_toReal_rnDeriv hν,
    probReal_univ, probReal_univ]
  ring

/-- Overlap-integral form of Scheffé's identity with dominating measure `μ + ν`. -/
theorem tvDistMeasure_eq_one_sub_integral_min {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistMeasure μ ν =
      1 - ∫ x, min (μ.rnDeriv (μ + ν) x).toReal (ν.rnDeriv (μ + ν) x).toReal ∂(μ + ν) :=
  tvDistMeasure_eq_one_sub_integral_min_of_ac
    (Measure.AbsolutelyContinuous.rfl.add_right ν)
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))

/-! ### Kantorovich `[-1, 1]` and `[0, 1]` bounded-test duality -/

/-- Kantorovich bound for measurable test functions bounded by `1` in absolute value. -/
theorem abs_integral_sub_le_two_mul_tvDistMeasure {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 * tvDistMeasure μ ν := by
  have hμρ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hfμ : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  have hfν : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  have h1 : Integrable (fun x ↦ (μ.rnDeriv (μ + ν) x).toReal * f x) (μ + ν) :=
    (MeasureTheory.integrable_toReal_rnDeriv_mul_iff hμρ).mpr hfμ
  have h2 : Integrable (fun x ↦ (ν.rnDeriv (μ + ν) x).toReal * f x) (μ + ν) :=
    (MeasureTheory.integrable_toReal_rnDeriv_mul_iff hνρ).mpr hfν
  have heq :
      ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      ∫ x, ((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) * f x ∂(μ + ν) := by
    rw [← MeasureTheory.integral_rnDeriv_smul hμρ, ← MeasureTheory.integral_rnDeriv_smul hνρ]
    simp only [smul_eq_mul]
    rw [← MeasureTheory.integral_sub h1 h2]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  rw [heq, tvDistMeasure_def]
  have hnorm :
      |∫ x, ((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) * f x ∂(μ + ν)| ≤
      ∫ x, |((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) * f x| ∂(μ + ν) := by
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm
        (fun x ↦ ((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) * f x)
  have hmono :
      ∫ x, |((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) * f x| ∂(μ + ν) ≤
      ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) := by
    refine MeasureTheory.integral_mono ?_ (integrable_abs_sub_rnDeriv μ ν (μ + ν)) fun x ↦ ?_
    · have : (fun x ↦ |((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) * f x|) =
          fun x ↦ |(μ.rnDeriv (μ + ν) x).toReal * f x - (ν.rnDeriv (μ + ν) x).toReal * f x| := by
        funext x; rw [sub_mul]
      rw [this]
      exact (h1.sub h2).abs
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb x)
  linarith

/-- Kantorovich bound for measurable `[0, 1]`-valued test functions under probability measures. -/
theorem abs_integral_sub_le_tvDistMeasure_of_mem_Icc {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ tvDistMeasure μ ν := by
  let g : X → ℝ := fun x ↦ 2 * f x - 1
  have hg : Measurable g := (hf.const_mul 2).sub measurable_const
  have hgb : ∀ x, |g x| ≤ 1 := fun x ↦ by
    have ⟨h0, h1⟩ := hb x
    rw [abs_le]
    constructor <;> dsimp only [g] <;> linarith
  have hfμ : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      have ⟨h0, h1⟩ := hb x
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)
  have hfν : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      have ⟨h0, h1⟩ := hb x
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)
  have hdiff : ∫ x, g x ∂μ - ∫ x, g x ∂ν = 2 * (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
    have hμ : ∫ x, g x ∂μ = 2 * ∫ x, f x ∂μ - 1 := by
      dsimp only [g]
      rw [MeasureTheory.integral_sub (hfμ.const_mul 2) (integrable_const 1),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
        probReal_univ, smul_eq_mul, mul_one]
    have hν : ∫ x, g x ∂ν = 2 * ∫ x, f x ∂ν - 1 := by
      dsimp only [g]
      rw [MeasureTheory.integral_sub (hfν.const_mul 2) (integrable_const 1),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
        probReal_univ, smul_eq_mul, mul_one]
    linarith
  have hbound := abs_integral_sub_le_two_mul_tvDistMeasure (μ := μ) (ν := ν) hg hgb
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] at hbound
  linarith

/-- Kantorovich dual representation of `tvDistMeasure` over measurable `[-1, 1]`-valued test
functions for arbitrary finite measures. -/
theorem tvDistMeasure_eq_half_sSup_integral_abs_le_one {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDistMeasure μ ν =
      (1 / 2 : ℝ) * sSup {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
        r = ∫ x, f x ∂μ - ∫ x, f x ∂ν} := by
  let S : Set ℝ := {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
    r = ∫ x, f x ∂μ - ∫ x, f x ∂ν}
  have hbdd : BddAbove S := by
    refine ⟨2 * tvDistMeasure μ ν, ?_⟩
    rintro r ⟨f, hf, hb, rfl⟩
    exact (le_abs_self _).trans (abs_integral_sub_le_two_mul_tvDistMeasure hf hb)
  have hne : S.Nonempty := ⟨0, fun _ ↦ 0, measurable_const, fun _ ↦ by simp, by simp⟩
  have hsSup_eq : sSup S = 2 * tvDistMeasure μ ν := by
    refine le_antisymm ?_ ?_
    · refine csSup_le hne ?_
      rintro r ⟨f, hf, hb, rfl⟩
      exact (le_abs_self _).trans (abs_integral_sub_le_two_mul_tvDistMeasure hf hb)
    · classical
      let A : Set X := {x | (ν.rnDeriv (μ + ν) x).toReal ≤ (μ.rnDeriv (μ + ν) x).toReal}
      have hA : MeasurableSet A := measurableSet_le
        (Measure.measurable_rnDeriv ν (μ + ν)).ennreal_toReal
        (Measure.measurable_rnDeriv μ (μ + ν)).ennreal_toReal
      let f : X → ℝ := fun x ↦ if x ∈ A then 1 else -1
      have hf : Measurable f := Measurable.ite hA measurable_const measurable_const
      have hb : ∀ x, |f x| ≤ 1 := fun x ↦ by
        dsimp only [f]
        split_ifs <;> norm_num
      have hμρ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
      have hνρ : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
      have hfμ : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
      have hfν : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
      have h1 : Integrable (fun x ↦ (μ.rnDeriv (μ + ν) x).toReal * f x) (μ + ν) :=
        (MeasureTheory.integrable_toReal_rnDeriv_mul_iff hμρ).mpr hfμ
      have h2 : Integrable (fun x ↦ (ν.rnDeriv (μ + ν) x).toReal * f x) (μ + ν) :=
        (MeasureTheory.integrable_toReal_rnDeriv_mul_iff hνρ).mpr hfν
      have hval : ∫ x, f x ∂μ - ∫ x, f x ∂ν = 2 * tvDistMeasure μ ν := by
        rw [← MeasureTheory.integral_rnDeriv_smul hμρ, ← MeasureTheory.integral_rnDeriv_smul hνρ]
        simp only [smul_eq_mul]
        rw [← MeasureTheory.integral_sub h1 h2, tvDistMeasure_def]
        have hpt :
            ∫ x, ((μ.rnDeriv (μ + ν) x).toReal * f x - (ν.rnDeriv (μ + ν) x).toReal * f x)
              ∂(μ + ν) =
            ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) := by
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [f]
          split_ifs with hx
          · rw [mul_one, mul_one, abs_of_nonneg (sub_nonneg.mpr hx)]
          · have hlt : (μ.rnDeriv (μ + ν) x).toReal < (ν.rnDeriv (μ + ν) x).toReal :=
              not_le.mp hx
            rw [abs_of_neg (sub_neg.mpr hlt)]
            ring
        rw [hpt]
        ring
      exact le_csSup hbdd ⟨f, hf, hb, hval.symm⟩
  rw [hsSup_eq]
  ring

/-- Kantorovich dual representation of `tvDistMeasure` over measurable `[0, 1]`-valued test
functions for probability measures. -/
theorem tvDistMeasure_eq_sSup_integral_Icc_zero_one {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistMeasure μ ν =
      sSup {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} := by
  let S : Set ℝ := {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|}
  have hbdd : BddAbove S := by
    refine ⟨tvDistMeasure μ ν, ?_⟩
    rintro r ⟨f, hf, hb, rfl⟩
    exact abs_integral_sub_le_tvDistMeasure_of_mem_Icc hf hb
  have hne : S.Nonempty := ⟨0, fun _ ↦ 0, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hEq⟩ := exists_measurableSet_measureReal_sub_eq_tvDistMeasure μ ν
    let f : X → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hf : Measurable f := measurable_const.indicator hA
    have hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
      classical
      dsimp only [f]
      by_cases hx : x ∈ A <;> simp [hx]
    have hval : |∫ x, f x ∂μ - ∫ x, f x ∂ν| = tvDistMeasure μ ν := by
      dsimp only [f]
      rw [MeasureTheory.integral_indicator_const _ hA, MeasureTheory.integral_indicator_const _ hA,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, hEq, abs_of_nonneg (tvDistMeasure_nonneg μ ν)]
    exact le_csSup hbdd ⟨f, hf, hb, hval.symm⟩
  · refine csSup_le hne ?_
    rintro r ⟨f, hf, hb, rfl⟩
    exact abs_integral_sub_le_tvDistMeasure_of_mem_Icc hf hb

/-! ### Data processing and product subadditivity -/

/-- Data-processing inequality for measurable pushforwards. -/
theorem tvDistMeasure_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : X → Y} (hg : Measurable g) :
    tvDistMeasure (μ.map g) (ν.map g) ≤ tvDistMeasure μ ν := by
  have : IsProbabilityMeasure (μ.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (tvDistMeasure_nonneg μ ν),
    ofReal_tvDistMeasure_eq_csiszarFDiv, ofReal_tvDistMeasure_eq_csiszarFDiv]
  exact InformationTheory.csiszarFDiv_map_le convexOn_abs_sub_one_div_two (by norm_num) μ ν hg

/-- Invariance of `tvDistMeasure` under measurable equivalences. -/
theorem tvDistMeasure_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : X ≃ᵐ Y) :
    tvDistMeasure (μ.map e) (ν.map e) = tvDistMeasure μ ν := by
  have : IsProbabilityMeasure (μ.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine le_antisymm (tvDistMeasure_map_le μ ν e.measurable) ?_
  have h := tvDistMeasure_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h
  exact h

/-- Data-processing inequality for composition with a Markov kernel. -/
theorem tvDistMeasure_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    tvDistMeasure (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tvDistMeasure μ ν := by
  rw [← ENNReal.ofReal_le_ofReal_iff (tvDistMeasure_nonneg μ ν),
    ofReal_tvDistMeasure_eq_csiszarFDiv, ofReal_tvDistMeasure_eq_csiszarFDiv]
  exact InformationTheory.csiszarFDiv_comp_right_le convexOn_abs_sub_one_div_two (by norm_num)
    μ ν κ

/-- Invariance of `tvDistMeasure` under composition-product with a common Markov kernel. -/
theorem tvDistMeasure_compProd_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    tvDistMeasure (μ ⊗ₘ κ) (ν ⊗ₘ κ) = tvDistMeasure μ ν := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (tvDistMeasure_nonneg _ _) (tvDistMeasure_nonneg _ _),
    ofReal_tvDistMeasure_eq_csiszarFDiv, ofReal_tvDistMeasure_eq_csiszarFDiv]
  exact InformationTheory.csiszarFDiv_compProd_left convexOn_abs_sub_one_div_two μ ν κ

/-- Invariance of `tvDistMeasure` under right product with a common probability measure. -/
theorem tvDistMeasure_prod_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    tvDistMeasure (μ.prod ρ) (ν.prod ρ) = tvDistMeasure μ ν := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (tvDistMeasure_nonneg _ _) (tvDistMeasure_nonneg _ _),
    ofReal_tvDistMeasure_eq_csiszarFDiv, ofReal_tvDistMeasure_eq_csiszarFDiv]
  exact InformationTheory.csiszarFDiv_prod_right convexOn_abs_sub_one_div_two μ ν ρ

/-- Invariance of `tvDistMeasure` under left product with a common probability measure. -/
theorem tvDistMeasure_prod_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistMeasure (ρ.prod μ) (ρ.prod ν) = tvDistMeasure μ ν := by
  have h := tvDistMeasure_map_measurableEquiv (ρ.prod μ) (ρ.prod ν) MeasurableEquiv.prodComm
  have h1 : (ρ.prod μ).map MeasurableEquiv.prodComm = μ.prod ρ :=
    Measure.measurePreserving_swap.map_eq
  have h2 : (ρ.prod ν).map MeasurableEquiv.prodComm = ν.prod ρ :=
    Measure.measurePreserving_swap.map_eq
  rw [h1, h2, tvDistMeasure_prod_right] at h
  exact h.symm

/-- Subadditivity of `tvDistMeasure` on binary product probability measures. -/
theorem tvDistMeasure_prod_le_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    (μ₂ ν₂ : Measure Y) [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    tvDistMeasure (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ tvDistMeasure μ₁ ν₁ + tvDistMeasure μ₂ ν₂ := by
  calc tvDistMeasure (μ₁.prod μ₂) (ν₁.prod ν₂)
      ≤ tvDistMeasure (μ₁.prod μ₂) (ν₁.prod μ₂) + tvDistMeasure (ν₁.prod μ₂) (ν₁.prod ν₂) :=
        tvDistMeasure_triangle (μ₁.prod μ₂) (ν₁.prod μ₂) (ν₁.prod ν₂)
    _ = tvDistMeasure μ₁ ν₁ + tvDistMeasure μ₂ ν₂ := by
        rw [tvDistMeasure_prod_right, tvDistMeasure_prod_left]

/-- Subadditivity of `tvDistMeasure` on finite product probability measures. -/
theorem tvDistMeasure_pi_le_sum.{u, v} {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    tvDistMeasure (Measure.pi μ) (Measure.pi ν) ≤ ∑ i : ι, tvDistMeasure (μ i) (ν i) := by
  suffices h : ∀ (n : ℕ) {ι : Type u} [Fintype ι] (_ : Fintype.card ι = n)
      {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
      (μ ν : ∀ i, Measure (X i))
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
      tvDistMeasure (Measure.pi μ) (Measure.pi ν) ≤ ∑ i : ι, tvDistMeasure (μ i) (ν i) by
    exact h (Fintype.card ι) rfl μ ν
  intro n
  induction n with
  | zero =>
    intro ι _ hcard X _ μ ν _ _
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν, tvDistMeasure_self, Finset.sum_eq_zero]
    intro i _
    exact isEmptyElim i
  | succ n ih =>
    intro ι _ hcard X _ μ ν _ _
    classical
    have hpos : 0 < Fintype.card ι := by omega
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
    let p : ι → Prop := fun i ↦ i = i₀
    let e := MeasurableEquiv.piEquivPiSubtypeProd X p
    have hμe : (Measure.pi μ).map e =
        (Measure.pi fun i : Subtype p ↦ μ i).prod
          (Measure.pi fun i : {i // ¬ p i} ↦ μ i) := by
      convert (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (μ := μ) p).map_eq
    have hνe : (Measure.pi ν).map e =
        (Measure.pi fun i : Subtype p ↦ ν i).prod
          (Measure.pi fun i : {i // ¬ p i} ↦ ν i) := by
      convert (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (μ := ν) p).map_eq
    have hsplit :
        tvDistMeasure (Measure.pi μ) (Measure.pi ν) ≤
          tvDistMeasure (Measure.pi fun i : Subtype p ↦ μ i)
            (Measure.pi fun i : Subtype p ↦ ν i) +
          tvDistMeasure (Measure.pi fun i : {i // ¬ p i} ↦ μ i)
            (Measure.pi fun i : {i // ¬ p i} ↦ ν i) := by
      rw [← tvDistMeasure_map_measurableEquiv (Measure.pi μ) (Measure.pi ν) e, hμe, hνe]
      exact tvDistMeasure_prod_le_add _ _ _ _
    let _ : Unique (Subtype p) := ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext hi⟩
    have hsingle :
        tvDistMeasure (Measure.pi fun i : Subtype p ↦ μ i)
          (Measure.pi fun i : Subtype p ↦ ν i) =
        tvDistMeasure (μ i₀) (ν i₀) := by
      let eu := MeasurableEquiv.piUnique (fun i : Subtype p ↦ X i)
      have hμu : (Measure.pi fun i : Subtype p ↦ μ i).map eu = μ i₀ :=
        (MeasureTheory.measurePreserving_eval (μ := fun i : Subtype p ↦ μ i) default).map_eq
      have hνu : (Measure.pi fun i : Subtype p ↦ ν i).map eu = ν i₀ :=
        (MeasureTheory.measurePreserving_eval (μ := fun i : Subtype p ↦ ν i) default).map_eq
      rw [← tvDistMeasure_map_measurableEquiv _ _ eu, hμu, hνu]
    have hcard_rest : Fintype.card {i // ¬ p i} = n := by
      rw [Fintype.card_subtype_compl p, hcard, Fintype.card_unique]
      omega
    have hrest := ih hcard_rest (fun i : {i // ¬ p i} ↦ μ i) (fun i : {i // ¬ p i} ↦ ν i)
    have hsum :
        tvDistMeasure (μ i₀) (ν i₀) + ∑ i : {i // ¬ p i}, tvDistMeasure (μ i) (ν i) =
        ∑ i : ι, tvDistMeasure (μ i) (ν i) := by
      rw [← Fintype.sum_subtype_add_sum_subtype p (fun i ↦ tvDistMeasure (μ i) (ν i))]
      congr 1
      convert (Fintype.sum_unique (fun i : {i // p i} ↦ tvDistMeasure (μ i) (ν i))).symm
    linarith

/-! ### Finite distribution API, bridges, Bernoulli evaluation, and non-vacuity -/

/-- Finite total variation distance from a distribution to itself is zero. -/
@[simp, grind =]
theorem tvDistFinite_self {α : Type*} [Fintype α] (p : α → ℝ) :
    tvDistFinite p p = 0 := by
  simp [tvDistFinite_def]

/-- Finite total variation distance is symmetric. -/
theorem tvDistFinite_comm {α : Type*} [Fintype α] (p q : α → ℝ) :
    tvDistFinite p q = tvDistFinite q p := by
  simp only [tvDistFinite_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ abs_sub_comm _ _

/-- Finite total variation distance is nonnegative. -/
theorem tvDistFinite_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) :
    0 ≤ tvDistFinite p q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Triangle inequality for finite total variation distance. -/
theorem tvDistFinite_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tvDistFinite p r ≤ tvDistFinite p q + tvDistFinite q r := by
  simp only [tvDistFinite_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by positivity)
  exact abs_sub_le (p x) (q x) (r x)

/-- Finite total variation distance vanishes if and only if the weight functions agree. -/
theorem tvDistFinite_eq_zero_iff {α : Type*} [Fintype α] (p q : α → ℝ) :
    tvDistFinite p q = 0 ↔ p = q := by
  rw [tvDistFinite_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ abs_nonneg _)]
  constructor
  · intro h
    funext x
    exact sub_eq_zero.mp (abs_eq_zero.mp (h x (Finset.mem_univ x)))
  · rintro rfl x _
    simp

/-- Finite total variation distance between probability vectors is at most `1`. -/
theorem tvDistFinite_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : α, q x = 1) :
    tvDistFinite p q ≤ 1 := by
  rw [tvDistFinite_def]
  have hsum : ∑ x : α, |p x - q x| ≤ ∑ x : α, (p x + q x) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    calc |p x - q x| ≤ |p x| + |q x| := abs_sub _ _
      _ = p x + q x := by rw [abs_of_nonneg (hp0 x), abs_of_nonneg (hq0 x)]
  rw [Finset.sum_add_distrib, hp1, hq1] at hsum
  linarith

/-- Overlap-sum form of finite total variation distance for probability vectors. -/
theorem tvDistFinite_eq_one_sub_sum_min {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp1 : ∑ x : α, p x = 1) (hq1 : ∑ x : α, q x = 1) :
    tvDistFinite p q = 1 - ∑ x : α, min (p x) (q x) := by
  have hpt :
      ∑ x : α, min (p x) (q x) =
      (1 / 2 : ℝ) * ((∑ x : α, p x) + (∑ x : α, q x) - ∑ x : α, |p x - q x|) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [min_def]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]; ring
  rw [tvDistFinite_def, hpt, hp1, hq1]
  ring

/-- Positive-part sum form of finite total variation distance for equal-mass weight vectors. -/
theorem tvDistFinite_eq_sum_max_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (hsum : ∑ x : α, p x = ∑ x : α, q x) :
    tvDistFinite p q = ∑ x : α, max (p x - q x) 0 := by
  have hpt :
      ∑ x : α, max (p x - q x) 0 =
      (1 / 2 : ℝ) * ((∑ x : α, |p x - q x|) + ((∑ x : α, p x) - ∑ x : α, q x)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [max_def]
    split_ifs with h
    · rw [abs_of_nonpos h]; ring
    · rw [abs_of_pos (not_le.mp h)]; ring
  rw [tvDistFinite_def, hpt, hsum]
  ring

/-- On a finite measurable space with measurable singletons, `tvDistMeasure` agrees with
`tvDistFinite` applied to singleton real masses. -/
theorem tvDistMeasure_eq_tvDistFinite {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDistMeasure μ ν = tvDistFinite (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by
  rw [tvDistMeasure_def, tvDistFinite_def]
  congr 1
  rw [MeasureTheory.integral_fintype (integrable_abs_sub_rnDeriv μ ν (μ + ν))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul]
  have hρnn : 0 ≤ (μ + ν).real {x} := measureReal_nonneg
  rw [← abs_of_nonneg hρnn, ← abs_mul, mul_sub]
  have hμρ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμx : (μ + ν).real {x} * (μ.rnDeriv (μ + ν) x).toReal = μ.real {x} := by
    have h := setIntegral_toReal_rnDeriv hμρ (measurableSet_singleton x)
    rw [MeasureTheory.integral_singleton, smul_eq_mul] at h
    exact h
  have hνx : (μ + ν).real {x} * (ν.rnDeriv (μ + ν) x).toReal = ν.real {x} := by
    have h := setIntegral_toReal_rnDeriv hνρ (measurableSet_singleton x)
    rw [MeasureTheory.integral_singleton, smul_eq_mul] at h
    exact h
  rw [hμx, hνx]

/-- Bridge between `tvDistMeasure` of `PMF.toMeasure` and `tvDistFinite` on a finite space. -/
theorem tvDistMeasure_pmf_eq_tvDistFinite {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    tvDistMeasure p.toMeasure q.toMeasure =
      tvDistFinite (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  rw [tvDistMeasure_eq_tvDistFinite]
  congr 1 <;> funext x <;>
    simp [Measure.real, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]

/-- Bridge between `tvDistFinite` for PMFs and `InformationTheory.pmfFDiv` when
`p.support ⊆ q.support`. -/
theorem ofReal_tvDistFinite_pmf_eq_pmfFDiv {X : Type*} [Fintype X]
    {p q : PMF X} (hsub : p.support ⊆ q.support) :
    ENNReal.ofReal (tvDistFinite (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) =
      InformationTheory.pmfFDiv (fun t : ℝ ↦ |t - 1| / 2) p q := by
  let _ : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  rw [← tvDistMeasure_pmf_eq_tvDistFinite p q,
    InformationTheory.pmfFDiv_eq_fDiv]
  refine ofReal_tvDistMeasure_eq_fDiv_of_ac ?_
  intro s hs
  rw [PMF.toMeasure_apply_eq_zero_iff _ .of_discrete] at hs ⊢
  exact hs.mono_left hsub

/-- Exact total variation distance between two Bernoulli probability measures on `Bool`. -/
theorem tvDistMeasure_bernoulliMeasure (p q : unitInterval) :
    tvDistMeasure (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      |(p : ℝ) - q| := by
  rw [tvDistMeasure_eq_tvDistFinite, tvDistFinite_def, Fintype.sum_bool]
  have htrue_p : (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl
      (by decide)
  have htrue_q : (bernoulliMeasure true false q).real {true} = (q : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl
      (by decide)
  have hfalse_p : (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by decide) rfl
  have hfalse_q : (bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
      (by decide) rfl
  rw [htrue_p, htrue_q, hfalse_p, hfalse_q]
  have hsub : |(1 - (p : ℝ)) - (1 - (q : ℝ))| = |(p : ℝ) - q| := by
    have : (1 - (p : ℝ)) - (1 - (q : ℝ)) = -((p : ℝ) - q) := by ring
    rw [this, abs_neg]
  rw [hsub]
  ring

/-- Non-vacuity witness: there exist Bernoulli probability measures on `Bool` whose normalized
total variation distance lies strictly between `0` and `1`. -/
theorem exists_bool_tvDistMeasure_strict_bounds :
    ∃ μ ν : Measure Bool,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < tvDistMeasure μ ν ∧ tvDistMeasure μ ν < 1 := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  refine ⟨bernoulliMeasure true false p, bernoulliMeasure true false q,
    inferInstance, inferInstance, ?_, ?_⟩
  · rw [tvDistMeasure_bernoulliMeasure]
    change (0 : ℝ) < |(1 / 4 : ℝ) - 3 / 4|
    norm_num
  · rw [tvDistMeasure_bernoulliMeasure]
    change |(1 / 4 : ℝ) - 3 / 4| < (1 : ℝ)
    norm_num

end InformationTheory.UnifiedDiv

end
