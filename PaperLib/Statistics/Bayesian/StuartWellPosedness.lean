module

public import PaperLib.Statistics.Bayesian.GibbsStability
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Stuart's Well-Posedness Theory for Infinite-Dimensional Bayesian Inverse Problems

Infinite-dimensional Bayesian inverse problem well-posedness under Stuart's potential regularity
assumptions (Stuart 2010; Dashti–Stuart 2017), combining `ProbabilityTheory.gibbsPosterior` and
`InformationTheory.hellingerDist` with Fernique-type quadratic exponential prior integrability
(`IsGaussian.exists_integrable_exp_sq`).

## Main declarations

* `ProbabilityTheory.IsStuartPotential`, `ProbabilityTheory.isStuartPotential_def`,
  `ProbabilityTheory.isStuartPotential_iff`, `ProbabilityTheory.isStuartPotential_of_nonneg`:
  Stuart's four potential assumptions (sub-quadratic lower bound, local upper bound, local state
  Lipschitz continuity, and sub-exponential-quadratic local data Lipschitz continuity), together
  with field accessors (`lower_bound`, `upper_bound`, `lipschitz_state`, `lipschitz_data`),
  state continuity (`continuous_state`), and Borel state measurability (`measurable_state`).
* `ProbabilityTheory.exists_ball_measure_pos_of_isProbabilityMeasure`: every Borel probability
  measure on a seminormed additive commutative group assigns positive mass to some open ball
  centered at `0`.
* `ProbabilityTheory.gibbsPosterior_absolutelyContinuous`,
  `ProbabilityTheory.IsStuartPotential.integrable_exp_neg`,
  `ProbabilityTheory.IsStuartPotential.gibbsPartition_pos`,
  `ProbabilityTheory.IsStuartPotential.exists_gibbsPartition_lower_bound`,
  `ProbabilityTheory.IsStuartPotential.isProbabilityMeasure_gibbsPosterior`,
  `ProbabilityTheory.IsStuartPotential.gibbsPosterior_absolutelyContinuous`,
  `ProbabilityTheory.IsStuartPotential.rnDeriv_gibbsPosterior`,
  `ProbabilityTheory.IsStuartPotential.exists_hellingerDist_gibbsPosterior_le`:
  Stuart's well-posedness theorem under any probability prior satisfying Fernique integrability
  `∃ c > 0, Integrable (fun z ↦ Real.exp (c * ‖z‖ ^ 2)) μ₀` (existence, normalization,
  absolute continuity, Radon–Nikodym formula, uniform local partition lower bound, and local
  Lipschitz Hellinger stability in the data without assuming nonnegativity of the potential).
* `ProbabilityTheory.IsStuartPotential.wellPosed_of_isGaussian`,
  `ProbabilityTheory.IsStuartPotential.wellPosed_of_isGaussian_prod`:
  Gaussian and product-Gaussian prior specializations discharging Fernique integrability
  automatically via `IsGaussian.exists_integrable_exp_sq`.
* `ProbabilityTheory.isStuartPotential_quadratic_witness`,
  `ProbabilityTheory.not_isStuartPotential_indicator_zero`,
  `ProbabilityTheory.exists_isStuartPotential_not_integrable_exp_neg_laplaceMeasure`:
  positive nontrivial witness on `(ℝ, gaussianReal 0 1)`, negative non-tautology witness, and
  sharpness counterexample showing that Stuart's potential hypotheses fail posterior normalizability
  under a standard Laplace prior without super-exponential Fernique tail decay.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Auxiliary scalar inequalities -/

section PrivateScalarHelpers

private lemma abs_exp_sub_exp_le_max_mul_abs (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ max (Real.exp a) (Real.exp b) * |a - b| := by
  have hle : ∀ {u v : ℝ}, u ≤ v → Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by
    intro u v huv
    have h1 : (u - v + 1) * Real.exp v ≤ Real.exp u :=
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u - v)) (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      max_eq_right (Real.exp_le_exp.mpr hab), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      max_eq_left (Real.exp_le_exp.mpr hba), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle hba

private lemma abs_inv_sqrt_sub_inv_sqrt_le {z₁ z₂ m : ℝ} (hm : 0 < m)
    (hz₁ : m ≤ z₁) (hz₂ : m ≤ z₂) :
    |(√z₁)⁻¹ - (√z₂)⁻¹| ≤ |z₁ - z₂| / (2 * m * √m) := by
  have h1 : 0 < z₁ := lt_of_lt_of_le hm hz₁
  have h2 : 0 < z₂ := lt_of_lt_of_le hm hz₂
  have hs1 : 0 < √z₁ := Real.sqrt_pos.mpr h1
  have hs2 : 0 < √z₂ := Real.sqrt_pos.mpr h2
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  have hs1m : √m ≤ √z₁ := Real.sqrt_le_sqrt hz₁
  have hs2m : √m ≤ √z₂ := Real.sqrt_le_sqrt hz₂
  have hdiff : (√z₁)⁻¹ - (√z₂)⁻¹ = (z₂ - z₁) / (√z₁ * √z₂ * (√z₁ + √z₂)) := by
    have h12 : √z₁ * √z₂ * (√z₁ + √z₂) ≠ 0 := by positivity
    have hs1ne : √z₁ ≠ 0 := hs1.ne'
    have hs2ne : √z₂ ≠ 0 := hs2.ne'
    field_simp [hs1ne, hs2ne, h12]
    nlinarith [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  rw [hdiff, abs_div, abs_sub_comm z₂ z₁, abs_of_pos (by positivity : 0 < √z₁ * √z₂ * (√z₁ + √z₂))]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  have hprod : m ≤ √z₁ * √z₂ := by
    calc m = √m * √m := (Real.mul_self_sqrt hm.le).symm
      _ ≤ √z₁ * √z₂ := mul_le_mul hs1m hs2m hsm.le hs1.le
  have hsum : 2 * √m ≤ √z₁ + √z₂ := by linarith
  calc 2 * m * √m = m * (2 * √m) := by ring
    _ ≤ (√z₁ * √z₂) * (√z₁ + √z₂) := mul_le_mul hprod hsum (by positivity) (by positivity)

private lemma exp_le_exp_of_mul_le {c d : ℝ} (hcd : c ≤ d) (x : ℝ) :
    Real.exp (c * x ^ 2) ≤ Real.exp (d * x ^ 2) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcd (sq_nonneg x))

end PrivateScalarHelpers

/-! ### Stuart potential regularity predicate -/

section StuartPotentialDef

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup Y]

/-- Stuart's potential regularity conditions on a likelihood potential `Φ : Z → Y → ℝ` between
normed state space `Z` and normed data space `Y` (Stuart 2010; Dashti–Stuart 2017):
1. sub-quadratic lower bound in `z`, locally uniform on bounded data balls;
2. local upper bound on bounded balls in `(z, y)`;
3. local Lipschitz continuity in the state `z`, locally uniform on bounded balls;
4. local Lipschitz continuity in the data `y` with arbitrarily small exponential-quadratic growth
   in `z`. -/
def IsStuartPotential (Φ : Z → Y → ℝ) : Prop :=
  (∀ α > 0, ∀ R > 0, ∃ M : ℝ, ∀ z : Z, ∀ y : Y, ‖y‖ < R → M - α * ‖z‖ ^ 2 ≤ Φ z y) ∧
  (∀ R > 0, ∃ K > 0, ∀ z : Z, ∀ y : Y, ‖z‖ < R → ‖y‖ < R → Φ z y ≤ K) ∧
  (∀ R > 0, ∃ L > 0, ∀ z₁ z₂ : Z, ∀ y : Y,
    ‖z₁‖ < R → ‖z₂‖ < R → ‖y‖ < R → |Φ z₁ y - Φ z₂ y| ≤ L * ‖z₁ - z₂‖) ∧
  (∀ β > 0, ∀ R > 0, ∃ C > 0, ∀ z : Z, ∀ y₁ y₂ : Y,
    ‖y₁‖ < R → ‖y₂‖ < R → |Φ z y₁ - Φ z y₂| ≤ Real.exp (β * ‖z‖ ^ 2 + C) * ‖y₁ - y₂‖)

/-- Unfolding equality for `ProbabilityTheory.IsStuartPotential`. -/
theorem isStuartPotential_def (Φ : Z → Y → ℝ) :
    IsStuartPotential Φ =
      ((∀ α > 0, ∀ R > 0, ∃ M : ℝ, ∀ z : Z, ∀ y : Y, ‖y‖ < R → M - α * ‖z‖ ^ 2 ≤ Φ z y) ∧
      (∀ R > 0, ∃ K > 0, ∀ z : Z, ∀ y : Y, ‖z‖ < R → ‖y‖ < R → Φ z y ≤ K) ∧
      (∀ R > 0, ∃ L > 0, ∀ z₁ z₂ : Z, ∀ y : Y,
        ‖z₁‖ < R → ‖z₂‖ < R → ‖y‖ < R → |Φ z₁ y - Φ z₂ y| ≤ L * ‖z₁ - z₂‖) ∧
      (∀ β > 0, ∀ R > 0, ∃ C > 0, ∀ z : Z, ∀ y₁ y₂ : Y,
        ‖y₁‖ < R → ‖y₂‖ < R →
          |Φ z y₁ - Φ z y₂| ≤ Real.exp (β * ‖z‖ ^ 2 + C) * ‖y₁ - y₂‖)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsStuartPotential` by its four regularity conditions. -/
@[simp, grind =]
theorem isStuartPotential_iff {Φ : Z → Y → ℝ} :
    IsStuartPotential Φ ↔
      (∀ α > 0, ∀ R > 0, ∃ M : ℝ, ∀ z : Z, ∀ y : Y, ‖y‖ < R → M - α * ‖z‖ ^ 2 ≤ Φ z y) ∧
      (∀ R > 0, ∃ K > 0, ∀ z : Z, ∀ y : Y, ‖z‖ < R → ‖y‖ < R → Φ z y ≤ K) ∧
      (∀ R > 0, ∃ L > 0, ∀ z₁ z₂ : Z, ∀ y : Y,
        ‖z₁‖ < R → ‖z₂‖ < R → ‖y‖ < R → |Φ z₁ y - Φ z₂ y| ≤ L * ‖z₁ - z₂‖) ∧
      (∀ β > 0, ∀ R > 0, ∃ C > 0, ∀ z : Z, ∀ y₁ y₂ : Y,
        ‖y₁‖ < R → ‖y₂‖ < R →
          |Φ z y₁ - Φ z y₂| ≤ Real.exp (β * ‖z‖ ^ 2 + C) * ‖y₁ - y₂‖) := by
  rfl

/-- Sub-quadratic lower bound field accessor for `ProbabilityTheory.IsStuartPotential`. -/
theorem IsStuartPotential.lower_bound {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ)
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    ∃ M : ℝ, ∀ z : Z, ∀ y : Y, ‖y‖ < R → M - α * ‖z‖ ^ 2 ≤ Φ z y :=
  hΦ.1 α hα R hR

/-- Local upper bound field accessor for `ProbabilityTheory.IsStuartPotential`. -/
theorem IsStuartPotential.upper_bound {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ)
    {R : ℝ} (hR : 0 < R) :
    ∃ K > 0, ∀ z : Z, ∀ y : Y, ‖z‖ < R → ‖y‖ < R → Φ z y ≤ K :=
  hΦ.2.1 R hR

/-- Local state Lipschitz continuity field accessor for `ProbabilityTheory.IsStuartPotential`. -/
theorem IsStuartPotential.lipschitz_state {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ)
    {R : ℝ} (hR : 0 < R) :
    ∃ L > 0, ∀ z₁ z₂ : Z, ∀ y : Y,
      ‖z₁‖ < R → ‖z₂‖ < R → ‖y‖ < R → |Φ z₁ y - Φ z₂ y| ≤ L * ‖z₁ - z₂‖ :=
  hΦ.2.2.1 R hR

/-- Local data Lipschitz continuity field accessor for `ProbabilityTheory.IsStuartPotential`. -/
theorem IsStuartPotential.lipschitz_data {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ)
    {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    ∃ C > 0, ∀ z : Z, ∀ y₁ y₂ : Y,
      ‖y₁‖ < R → ‖y₂‖ < R → |Φ z y₁ - Φ z y₂| ≤ Real.exp (β * ‖z‖ ^ 2 + C) * ‖y₁ - y₂‖ :=
  hΦ.2.2.2 β hβ R hR

/-- Constructor for `ProbabilityTheory.IsStuartPotential` when the potential is globally
nonnegative, automatically discharging the sub-quadratic lower bound with `M = 0`. -/
theorem isStuartPotential_of_nonneg {Φ : Z → Y → ℝ}
    (h_nonneg : ∀ z : Z, ∀ y : Y, 0 ≤ Φ z y)
    (h_upper : ∀ R > 0, ∃ K > 0, ∀ z : Z, ∀ y : Y, ‖z‖ < R → ‖y‖ < R → Φ z y ≤ K)
    (h_lip_z : ∀ R > 0, ∃ L > 0, ∀ z₁ z₂ : Z, ∀ y : Y,
      ‖z₁‖ < R → ‖z₂‖ < R → ‖y‖ < R → |Φ z₁ y - Φ z₂ y| ≤ L * ‖z₁ - z₂‖)
    (h_lip_y : ∀ β > 0, ∀ R > 0, ∃ C > 0, ∀ z : Z, ∀ y₁ y₂ : Y,
      ‖y₁‖ < R → ‖y₂‖ < R → |Φ z y₁ - Φ z y₂| ≤ Real.exp (β * ‖z‖ ^ 2 + C) * ‖y₁ - y₂‖) :
    IsStuartPotential Φ := by
  refine ⟨fun α hα _ _ ↦ ⟨0, fun z y _ ↦ ?_⟩, h_upper, h_lip_z, h_lip_y⟩
  have h1 : 0 ≤ α * ‖z‖ ^ 2 := by positivity
  linarith [h_nonneg z y]

/-- For fixed data `y`, a Stuart potential `z ↦ Φ z y` is continuous on `Z`. -/
theorem IsStuartPotential.continuous_state {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ) (y : Y) :
    Continuous (fun z ↦ Φ z y) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  set R := max (‖z₀‖ + 1) (‖y‖ + 1)
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨L, hL, hlip⟩ := hΦ.lipschitz_state hR
  refine ⟨min 1 (ε / (2 * L)), lt_min zero_lt_one (by positivity), fun z hz ↦ ?_⟩
  have hz1 : dist z z₀ < 1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : dist z z₀ < ε / (2 * L) := lt_of_lt_of_le hz (min_le_right _ _)
  have hz₀_lt : ‖z₀‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy_lt : ‖y‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hz_lt : ‖z‖ < R := by
    rw [dist_eq_norm] at hz1
    have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  rw [Real.dist_eq]
  calc |Φ z y - Φ z₀ y| ≤ L * ‖z - z₀‖ := hlip z z₀ y hz_lt hz₀_lt hy_lt
    _ = L * dist z z₀ := by rw [dist_eq_norm]
    _ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hz2 hL
    _ = ε / 2 := by field_simp [hL.ne']
    _ < ε := half_lt_self hε

/-- For fixed data `y`, a Stuart potential `z ↦ Φ z y` is measurable on any
`OpensMeasurableSpace Z`. -/
theorem IsStuartPotential.measurable_state [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ) (y : Y) :
    Measurable (fun z ↦ Φ z y) :=
  (hΦ.continuous_state y).measurable

end StuartPotentialDef

/-! ### Positive ball mass and Stuart well-posedness under Fernique integrability -/

section BallMass

/-- Every probability measure on a seminormed additive commutative group assigns strictly positive
measure to some open ball centered at `0`. -/
theorem exists_ball_measure_pos_of_isProbabilityMeasure {Z : Type*} [SeminormedAddCommGroup Z]
    [MeasurableSpace Z] (μ₀ : Measure Z) [IsProbabilityMeasure μ₀] :
    ∃ R₀ > 0, 0 < μ₀ (Metric.ball (0 : Z) R₀) := by
  by_contra h
  push Not at h
  have huniv : (⋃ n : ℕ, Metric.ball (0 : Z) ((n : ℝ) + 1)) = Set.univ := by
    ext z
    simp only [mem_iUnion, Metric.mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, by linarith⟩
  have hzero : μ₀ Set.univ = 0 := by
    rw [← huniv]
    exact measure_iUnion_null fun n ↦
      le_antisymm (h ((n : ℝ) + 1) (by positivity)) zero_le
  rw [measure_univ] at hzero
  exact one_ne_zero hzero

end BallMass

section StuartWellPosedness

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup Y]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Under `IsStuartPotential Φ` and a Fernique-type quadratic exponential integrability bound on
`μ₀`, the unnormalized likelihood `z ↦ exp (-Φ z y)` is `μ₀`-integrable for every data point `y`.
-/
theorem IsStuartPotential.integrable_exp_neg {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ)
    {μ₀ : Measure Z} (hF : ∃ c > 0, Integrable (fun z : Z ↦ Real.exp (c * ‖z‖ ^ 2)) μ₀) (y : Y) :
    Integrable (fun z ↦ Real.exp (-Φ z y)) μ₀ := by
  obtain ⟨c, hc, hFc⟩ := hF
  obtain ⟨M, hM⟩ := hΦ.lower_bound hc (show 0 < ‖y‖ + 1 by positivity)
  have hmeas : AEStronglyMeasurable (fun z ↦ Real.exp (-Φ z y)) μ₀ :=
    (Real.continuous_exp.comp (hΦ.continuous_state y).neg).aestronglyMeasurable
  refine (hFc.const_mul (Real.exp (-M))).mono' hmeas (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hM z y (lt_add_one ‖y‖)])

/-- Under `IsStuartPotential Φ`, a probability prior `μ₀`, and Fernique integrability, the Gibbs
partition function `gibbsPartition μ₀ (fun z ↦ Φ z y)` is strictly positive for every `y`. -/
theorem IsStuartPotential.gibbsPartition_pos {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ)
    {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    (hF : ∃ c > 0, Integrable (fun z : Z ↦ Real.exp (c * ‖z‖ ^ 2)) μ₀) (y : Y) :
    0 < gibbsPartition μ₀ (fun z ↦ Φ z y) :=
  ProbabilityTheory.gibbsPartition_pos (hΦ.integrable_exp_neg hF y)

/-- Under `IsStuartPotential Φ`, a probability prior `μ₀`, and Fernique integrability, the Gibbs
partition function is uniformly bounded below by a strictly positive constant on every bounded data
ball `‖y‖ < R` of radius `R > 0`. -/
theorem IsStuartPotential.exists_gibbsPartition_lower_bound {Φ : Z → Y → ℝ}
    (hΦ : IsStuartPotential Φ) {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    (hF : ∃ c > 0, Integrable (fun z : Z ↦ Real.exp (c * ‖z‖ ^ 2)) μ₀)
    {R : ℝ} (hR : 0 < R) :
    ∃ Zmin > 0, ∀ y : Y, ‖y‖ < R → Zmin ≤ gibbsPartition μ₀ (fun z ↦ Φ z y) := by
  obtain ⟨R₀, _, hball_pos⟩ := exists_ball_measure_pos_of_isProbabilityMeasure μ₀
  set R₁ := max R₀ R
  have hR₁ : 0 < R₁ := lt_of_lt_of_le hR (le_max_right _ _)
  obtain ⟨K, _, hK⟩ := hΦ.upper_bound hR₁
  have hball_real_pos : 0 < μ₀.real (Metric.ball (0 : Z) R₀) :=
    ENNReal.toReal_pos hball_pos.ne' (measure_ne_top μ₀ _)
  refine ⟨μ₀.real (Metric.ball (0 : Z) R₀) * Real.exp (-K),
    mul_pos hball_real_pos (Real.exp_pos _), fun y hy ↦ ?_⟩
  refine measureReal_mul_exp_neg_le_gibbsPartition (hΦ.integrable_exp_neg hF y)
    Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact hK z y (lt_of_lt_of_le hz (le_max_left _ _)) (lt_of_lt_of_le hy (le_max_right _ _))

/-- Under `IsStuartPotential Φ`, a probability prior `μ₀`, and Fernique integrability, the Gibbs
posterior `gibbsPosterior μ₀ (fun z ↦ Φ z y)` is a probability measure for every `y`. -/
theorem IsStuartPotential.isProbabilityMeasure_gibbsPosterior {Φ : Z → Y → ℝ}
    (hΦ : IsStuartPotential Φ) {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    (hF : ∃ c > 0, Integrable (fun z : Z ↦ Real.exp (c * ‖z‖ ^ 2)) μ₀) (y : Y) :
    IsProbabilityMeasure (gibbsPosterior μ₀ (fun z ↦ Φ z y)) :=
  ProbabilityTheory.isProbabilityMeasure_gibbsPosterior (hΦ.integrable_exp_neg hF y)

/-- Under `IsStuartPotential Φ` and a probability prior `μ₀`, the Radon–Nikodym derivative of
`gibbsPosterior μ₀ (fun z ↦ Φ z y)` with respect to `μ₀` equals
`ENNReal.ofReal ((gibbsPartition μ₀ (fun z ↦ Φ z y))⁻¹ * Real.exp (-Φ z y))` `μ₀`-almost
everywhere. -/
theorem IsStuartPotential.rnDeriv_gibbsPosterior {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ)
    (μ₀ : Measure Z) [IsProbabilityMeasure μ₀] (y : Y) :
    (gibbsPosterior μ₀ (fun z ↦ Φ z y)).rnDeriv μ₀ =ᵐ[μ₀]
      fun z ↦ ENNReal.ofReal ((gibbsPartition μ₀ (fun z ↦ Φ z y))⁻¹ * Real.exp (-Φ z y)) := by
  have hmeas : Measurable (fun z ↦
      ENNReal.ofReal ((gibbsPartition μ₀ (fun z ↦ Φ z y))⁻¹ * Real.exp (-Φ z y))) :=
    (measurable_const.mul (Real.measurable_exp.comp (hΦ.measurable_state y).neg)).ennreal_ofReal
  have hpost : gibbsPosterior μ₀ (fun z ↦ Φ z y) =
      μ₀.withDensity (fun z ↦
        ENNReal.ofReal ((gibbsPartition μ₀ (fun z ↦ Φ z y))⁻¹ * Real.exp (-Φ z y))) := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    congr 1; ext z
    simp only [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      gibbsPartition_def]
  rw [hpost]
  exact Measure.rnDeriv_withDensity μ₀ hmeas

end StuartWellPosedness

section PosteriorAbsolutelyContinuous

/-- For any measurable space `Θ`, reference measure `μ₀`, and potential `Φ : Θ → ℝ`, the Gibbs
posterior `gibbsPosterior μ₀ Φ` is absolutely continuous with respect to `μ₀`. -/
theorem gibbsPosterior_absolutelyContinuous {Θ : Type*} [MeasurableSpace Θ]
    (μ₀ : Measure Θ) (Φ : Θ → ℝ) :
    gibbsPosterior μ₀ Φ ≪ μ₀ := by
  rw [gibbsPosterior_def, weightedGibbsPosterior_def]
  exact withDensity_absolutelyContinuous _ _

/-- Under `IsStuartPotential Φ` and a `σ`-finite prior `μ₀` on a `BorelSpace Z`, the Gibbs
posterior `gibbsPosterior μ₀ (fun z ↦ Φ z y)` is absolutely continuous with respect to `μ₀` and
reconstructs from its measurable Radon–Nikodym derivative `rnDeriv`. -/
theorem IsStuartPotential.gibbsPosterior_absolutelyContinuous {Z Y : Type*}
    [NormedAddCommGroup Z] [NormedAddCommGroup Y] [MeasurableSpace Z] [BorelSpace Z]
    {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ) (μ₀ : Measure Z) [SigmaFinite μ₀] (y : Y) :
    gibbsPosterior μ₀ (fun z ↦ Φ z y) ≪ μ₀ := by
  have hd : Measurable (fun z ↦
      ENNReal.ofReal (weightedGibbsDensity μ₀ (fun _ ↦ 1) (fun z ↦ Φ z y) z)) :=
    (measurable_weightedGibbsDensity μ₀ measurable_const (hΦ.measurable_state y)).ennreal_ofReal
  have : SigmaFinite (gibbsPosterior μ₀ (fun z ↦ Φ z y)) := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  refine Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq.mpr ?_
  have hrn : (gibbsPosterior μ₀ (fun z ↦ Φ z y)).rnDeriv μ₀ =ᵐ[μ₀]
      fun z ↦ ENNReal.ofReal (weightedGibbsDensity μ₀ (fun _ ↦ 1) (fun z ↦ Φ z y) z) := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    exact Measure.rnDeriv_withDensity μ₀ hd
  rw [withDensity_congr_ae hrn, ← weightedGibbsPosterior_def, ← gibbsPosterior_def]

end PosteriorAbsolutelyContinuous

section StuartStability

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup Y]
  [MeasurableSpace Z] [BorelSpace Z]

/-- **Stuart's local Lipschitz Hellinger stability theorem**: under `IsStuartPotential Φ`, a
probability prior `μ₀`, and Fernique integrability `∃ c > 0, Integrable (fun z ↦ exp (c * ‖z‖ ^ 2))
μ₀`, for every radius `r > 0` there exists `C > 0` such that for all `y₁, y₂` with `‖y₁‖ < r` and
`‖y₂‖ < r`,
`hellingerDist (gibbsPosterior μ₀ (fun z ↦ Φ z y₁)) (gibbsPosterior μ₀ (fun z ↦ Φ z y₂))
  ≤ C * ‖y₁ - y₂‖`. -/
theorem IsStuartPotential.exists_hellingerDist_gibbsPosterior_le {Φ : Z → Y → ℝ}
    (hΦ : IsStuartPotential Φ) {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    (hF : ∃ c > 0, Integrable (fun z : Z ↦ Real.exp (c * ‖z‖ ^ 2)) μ₀)
    {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ y₁ y₂ : Y, ‖y₁‖ < r → ‖y₂‖ < r →
      hellingerDist (gibbsPosterior μ₀ (fun z ↦ Φ z y₁))
        (gibbsPosterior μ₀ (fun z ↦ Φ z y₂)) ≤ C * ‖y₁ - y₂‖ := by
  obtain ⟨c, hc, hFc⟩ := hF
  have hα : 0 < c / 4 := by positivity
  have hβ : 0 < c / 4 := by positivity
  obtain ⟨M, hM⟩ := hΦ.lower_bound hα hr
  obtain ⟨Cβ, _, hCβ⟩ := hΦ.lipschitz_data hβ hr
  obtain ⟨Zmin, hZmin_pos, hZmin⟩ := hΦ.exists_gibbsPartition_lower_bound ⟨c, hc, hFc⟩ hr
  set I := ∫ z, Real.exp (c * ‖z‖ ^ 2) ∂μ₀
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.exp_nonneg _
  set K₁ : ℝ := Real.exp (Cβ - M) * I
  set A₁ : ℝ := 2 * Zmin⁻¹ * ((1 / 4) * Real.exp (2 * Cβ - M) * I)
  set A₂ : ℝ := 2 * (K₁ / (2 * Zmin * √Zmin)) ^ 2 * (Real.exp (-M) * I)
  set C : ℝ := √(A₁ + A₂) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  set Z₁ := gibbsPartition μ₀ (fun z ↦ Φ z y₁)
  set Z₂ := gibbsPartition μ₀ (fun z ↦ Φ z y₂)
  have hZ₁_lb : Zmin ≤ Z₁ := hZmin y₁ hy₁
  have hZ₂_lb : Zmin ≤ Z₂ := hZmin y₂ hy₂
  have hZ₁_pos : 0 < Z₁ := lt_of_lt_of_le hZmin_pos hZ₁_lb
  have hZ₂_pos : 0 < Z₂ := lt_of_lt_of_le hZmin_pos hZ₂_lb
  have hL₁ : Integrable (fun z ↦ Real.exp (-Φ z y₁)) μ₀ := hΦ.integrable_exp_neg ⟨c, hc, hFc⟩ y₁
  have hL₂ : Integrable (fun z ↦ Real.exp (-Φ z y₂)) μ₀ := hΦ.integrable_exp_neg ⟨c, hc, hFc⟩ y₂
  have hΦ_exp_bound : ∀ y : Y, ‖y‖ < r → ∀ z : Z,
      Real.exp (-Φ z y) ≤ Real.exp (-M) * Real.exp ((c / 4) * ‖z‖ ^ 2) := fun y hy z ↦ by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hM z y hy])
  have hZ₂_ub : Z₂ ≤ Real.exp (-M) * I := by
    dsimp only [Z₂]
    rw [gibbsPartition_eq_integral]
    calc ∫ z, Real.exp (-Φ z y₂) ∂μ₀
        ≤ ∫ z, Real.exp (-M) * Real.exp (c * ‖z‖ ^ 2) ∂μ₀ :=
          integral_mono hL₂ (hFc.const_mul _) fun z ↦
            (hΦ_exp_bound y₂ hy₂ z).trans
              (mul_le_mul_of_nonneg_left (exp_le_exp_of_mul_le (by linarith) ‖z‖)
                (Real.exp_nonneg _))
      _ = Real.exp (-M) * I := integral_const_mul _ _
  have hZdiff : |Z₁ - Z₂| ≤ K₁ * ‖y₁ - y₂‖ := by
    dsimp only [Z₁, Z₂]
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral, ← integral_sub hL₁ hL₂]
    calc |∫ z, (Real.exp (-Φ z y₁) - Real.exp (-Φ z y₂)) ∂μ₀|
        ≤ ∫ z, |Real.exp (-Φ z y₁) - Real.exp (-Φ z y₂)| ∂μ₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, (Real.exp (Cβ - M) * ‖y₁ - y₂‖) * Real.exp (c * ‖z‖ ^ 2) ∂μ₀ := by
          refine integral_mono (hL₁.sub hL₂).abs (hFc.const_mul _) fun z ↦ ?_
          have hmax : max (Real.exp (-Φ z y₁)) (Real.exp (-Φ z y₂)) ≤
              Real.exp (-M) * Real.exp ((c / 4) * ‖z‖ ^ 2) :=
            max_le (hΦ_exp_bound y₁ hy₁ z) (hΦ_exp_bound y₂ hy₂ z)
          have hlip : |-Φ z y₁ - -Φ z y₂| ≤ Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ) * ‖y₁ - y₂‖ := by
            rw [show -Φ z y₁ - -Φ z y₂ = -(Φ z y₁ - Φ z y₂) by ring, abs_neg]
            exact hCβ z y₁ y₂ hy₁ hy₂
          calc |Real.exp (-Φ z y₁) - Real.exp (-Φ z y₂)|
              ≤ max (Real.exp (-Φ z y₁)) (Real.exp (-Φ z y₂)) * |-Φ z y₁ - -Φ z y₂| :=
                abs_exp_sub_exp_le_max_mul_abs _ _
            _ ≤ (Real.exp (-M) * Real.exp ((c / 4) * ‖z‖ ^ 2)) *
                  (Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ) * ‖y₁ - y₂‖) :=
                mul_le_mul hmax hlip (abs_nonneg _) (by positivity)
            _ = (Real.exp (Cβ - M) * ‖y₁ - y₂‖) * Real.exp ((c / 2) * ‖z‖ ^ 2) := by
                have hcomb : Real.exp (-M) * Real.exp ((c / 4) * ‖z‖ ^ 2) *
                    Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ) =
                    Real.exp (Cβ - M) * Real.exp ((c / 2) * ‖z‖ ^ 2) := by
                  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
                calc (Real.exp (-M) * Real.exp ((c / 4) * ‖z‖ ^ 2)) *
                      (Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ) * ‖y₁ - y₂‖)
                    = (Real.exp (-M) * Real.exp ((c / 4) * ‖z‖ ^ 2) *
                        Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ)) * ‖y₁ - y₂‖ := by ring
                  _ = (Real.exp (Cβ - M) * ‖y₁ - y₂‖) * Real.exp ((c / 2) * ‖z‖ ^ 2) := by
                      rw [hcomb]; ring
            _ ≤ (Real.exp (Cβ - M) * ‖y₁ - y₂‖) * Real.exp (c * ‖z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (exp_le_exp_of_mul_le (by linarith) ‖z‖) (by positivity)
      _ = K₁ * ‖y₁ - y₂‖ := by
          rw [integral_const_mul]; dsimp [K₁]; ring
  have hinv_sqrt : |(√Z₁)⁻¹ - (√Z₂)⁻¹| ≤ (K₁ / (2 * Zmin * √Zmin)) * ‖y₁ - y₂‖ := by
    calc |(√Z₁)⁻¹ - (√Z₂)⁻¹| ≤ |Z₁ - Z₂| / (2 * Zmin * √Zmin) :=
          abs_inv_sqrt_sub_inv_sqrt_le hZmin_pos hZ₁_lb hZ₂_lb
      _ ≤ (K₁ * ‖y₁ - y₂‖) / (2 * Zmin * √Zmin) :=
          div_le_div_of_nonneg_right hZdiff (by positivity)
      _ = (K₁ / (2 * Zmin * √Zmin)) * ‖y₁ - y₂‖ := by ring
  have hhalf_sq : ∀ z : Z, (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2 ≤
      ((1 / 4) * Real.exp (2 * Cβ - M) * ‖y₁ - y₂‖ ^ 2) * Real.exp (c * ‖z‖ ^ 2) := fun z ↦ by
    have hΦ_half : ∀ y : Y, ‖y‖ < r →
        Real.exp (-Φ z y / 2) ≤ Real.exp (-M / 2) * Real.exp ((c / 8) * ‖z‖ ^ 2) := fun y hy ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hM z y hy])
    have hmax : max (Real.exp (-Φ z y₁ / 2)) (Real.exp (-Φ z y₂ / 2)) ≤
        Real.exp (-M / 2) * Real.exp ((c / 8) * ‖z‖ ^ 2) :=
      max_le (hΦ_half y₁ hy₁) (hΦ_half y₂ hy₂)
    have hlip : |-Φ z y₁ / 2 - -Φ z y₂ / 2| ≤
        (1 / 2) * Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ) * ‖y₁ - y₂‖ := by
      have h1 : |-Φ z y₁ / 2 - -Φ z y₂ / 2| = (1 / 2) * |Φ z y₁ - Φ z y₂| := by
        rw [show -Φ z y₁ / 2 - -Φ z y₂ / 2 = -(1 / 2) * (Φ z y₁ - Φ z y₂) by ring, abs_mul,
          abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      rw [h1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCβ z y₁ y₂ hy₁ hy₂) (by positivity)
    have habs : |Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)| ≤
        ((1 / 2) * Real.exp (Cβ - M / 2) * ‖y₁ - y₂‖) * Real.exp ((3 * c / 8) * ‖z‖ ^ 2) := by
      calc |Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)|
          ≤ max (Real.exp (-Φ z y₁ / 2)) (Real.exp (-Φ z y₂ / 2)) *
              |-Φ z y₁ / 2 - -Φ z y₂ / 2| := abs_exp_sub_exp_le_max_mul_abs _ _
        _ ≤ (Real.exp (-M / 2) * Real.exp ((c / 8) * ‖z‖ ^ 2)) *
              ((1 / 2) * Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ) * ‖y₁ - y₂‖) :=
            mul_le_mul hmax hlip (abs_nonneg _) (by positivity)
        _ = ((1 / 2) * Real.exp (Cβ - M / 2) * ‖y₁ - y₂‖) * Real.exp ((3 * c / 8) * ‖z‖ ^ 2) := by
            have hcomb : Real.exp (-M / 2) * Real.exp ((c / 8) * ‖z‖ ^ 2) *
                Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ) =
                Real.exp (Cβ - M / 2) * Real.exp ((3 * c / 8) * ‖z‖ ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (Real.exp (-M / 2) * Real.exp ((c / 8) * ‖z‖ ^ 2)) *
                  ((1 / 2) * Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ) * ‖y₁ - y₂‖)
                = (1 / 2) * (Real.exp (-M / 2) * Real.exp ((c / 8) * ‖z‖ ^ 2) *
                    Real.exp ((c / 4) * ‖z‖ ^ 2 + Cβ)) * ‖y₁ - y₂‖ := by ring
              _ = ((1 / 2) * Real.exp (Cβ - M / 2) * ‖y₁ - y₂‖) *
                    Real.exp ((3 * c / 8) * ‖z‖ ^ 2) := by rw [hcomb]; ring
    calc (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2
        = |Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)| ^ 2 := (sq_abs _).symm
      _ ≤ (((1 / 2) * Real.exp (Cβ - M / 2) * ‖y₁ - y₂‖) *
            Real.exp ((3 * c / 8) * ‖z‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ((1 / 4) * Real.exp (2 * Cβ - M) * ‖y₁ - y₂‖ ^ 2) *
            Real.exp ((3 * c / 4) * ‖z‖ ^ 2) := by
          have hexp1 : Real.exp (Cβ - M / 2) ^ 2 = Real.exp (2 * Cβ - M) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have hexp2 : Real.exp ((3 * c / 8) * ‖z‖ ^ 2) ^ 2 = Real.exp ((3 * c / 4) * ‖z‖ ^ 2) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc (((1 / 2) * Real.exp (Cβ - M / 2) * ‖y₁ - y₂‖) *
                Real.exp ((3 * c / 8) * ‖z‖ ^ 2)) ^ 2
              = ((1 / 4) * Real.exp (Cβ - M / 2) ^ 2 * ‖y₁ - y₂‖ ^ 2) *
                  Real.exp ((3 * c / 8) * ‖z‖ ^ 2) ^ 2 := by ring
            _ = ((1 / 4) * Real.exp (2 * Cβ - M) * ‖y₁ - y₂‖ ^ 2) *
                  Real.exp ((3 * c / 4) * ‖z‖ ^ 2) := by rw [hexp1, hexp2]
      _ ≤ ((1 / 4) * Real.exp (2 * Cβ - M) * ‖y₁ - y₂‖ ^ 2) * Real.exp (c * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (exp_le_exp_of_mul_le (by linarith) ‖z‖) (by positivity)
  set p₁ : Z → ℝ := weightedGibbsDensity μ₀ (fun _ ↦ 1) (fun z ↦ Φ z y₁)
  set p₂ : Z → ℝ := weightedGibbsDensity μ₀ (fun _ ↦ 1) (fun z ↦ Φ z y₂)
  have hp₁_meas : AEMeasurable p₁ μ₀ := by
    change AEMeasurable (weightedGibbsDensity μ₀ (fun _ ↦ 1) (fun z ↦ Φ z y₁)) μ₀
    exact (measurable_weightedGibbsDensity μ₀ measurable_const
      (hΦ.measurable_state y₁)).aemeasurable
  have hp₂_meas : AEMeasurable p₂ μ₀ := by
    change AEMeasurable (weightedGibbsDensity μ₀ (fun _ ↦ 1) (fun z ↦ Φ z y₂)) μ₀
    exact (measurable_weightedGibbsDensity μ₀ measurable_const
      (hΦ.measurable_state y₂)).aemeasurable
  have hp₁_nn : 0 ≤ᵐ[μ₀] p₁ := ae_of_all _ fun z ↦ by
    dsimp [p₁]
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def]
    exact mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (Real.exp_nonneg _)
  have hp₂_nn : 0 ≤ᵐ[μ₀] p₂ := ae_of_all _ fun z ↦ by
    dsimp [p₂]
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def]
    exact mul_nonneg (inv_nonneg.mpr hZ₂_pos.le) (Real.exp_nonneg _)
  have hsqrt_p : ∀ (y : Y), 0 < gibbsPartition μ₀ (fun z ↦ Φ z y) → ∀ z : Z,
      √(weightedGibbsDensity μ₀ (fun _ ↦ 1) (fun z ↦ Φ z y) z) =
        (√(gibbsPartition μ₀ (fun z ↦ Φ z y)))⁻¹ * Real.exp (-Φ z y / 2) := fun y hZy z ↦ by
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def,
      Real.sqrt_mul (inv_nonneg.mpr hZy.le), Real.sqrt_inv,
      show Real.exp (-Φ z y) = Real.exp (-Φ z y / 2) * Real.exp (-Φ z y / 2) by
        rw [← Real.exp_add]; congr 1; ring,
      Real.sqrt_mul_self (Real.exp_nonneg _)]
  have hpointwise : ∀ z : Z, (√(p₁ z) - √(p₂ z)) ^ 2 ≤
      2 * Z₁⁻¹ * (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2 +
        2 * ((√Z₁)⁻¹ - (√Z₂)⁻¹) ^ 2 * Real.exp (-Φ z y₂) := fun z ↦ by
    rw [hsqrt_p y₁ hZ₁_pos z, hsqrt_p y₂ hZ₂_pos z]
    have hsplit : (√Z₁)⁻¹ * Real.exp (-Φ z y₁ / 2) - (√Z₂)⁻¹ * Real.exp (-Φ z y₂ / 2) =
        (√Z₁)⁻¹ * (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) +
          ((√Z₁)⁻¹ - (√Z₂)⁻¹) * Real.exp (-Φ z y₂ / 2) := by ring
    rw [hsplit]
    have hab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
      nlinarith [sq_nonneg (a - b)]
    calc ((√Z₁)⁻¹ * (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) +
            ((√Z₁)⁻¹ - (√Z₂)⁻¹) * Real.exp (-Φ z y₂ / 2)) ^ 2
        ≤ 2 * ((√Z₁)⁻¹ * (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2))) ^ 2 +
            2 * (((√Z₁)⁻¹ - (√Z₂)⁻¹) * Real.exp (-Φ z y₂ / 2)) ^ 2 := hab _ _
      _ = 2 * Z₁⁻¹ * (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2 +
            2 * ((√Z₁)⁻¹ - (√Z₂)⁻¹) ^ 2 * Real.exp (-Φ z y₂) := by
          have hz1sq : ((√Z₁)⁻¹) ^ 2 = Z₁⁻¹ := by rw [inv_pow, Real.sq_sqrt hZ₁_pos.le]
          have hexp2 : Real.exp (-Φ z y₂ / 2) ^ 2 = Real.exp (-Φ z y₂) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc 2 * ((√Z₁)⁻¹ * (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2))) ^ 2 +
                2 * (((√Z₁)⁻¹ - (√Z₂)⁻¹) * Real.exp (-Φ z y₂ / 2)) ^ 2
              = 2 * ((√Z₁)⁻¹) ^ 2 * (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2 +
                  2 * ((√Z₁)⁻¹ - (√Z₂)⁻¹) ^ 2 * Real.exp (-Φ z y₂ / 2) ^ 2 := by ring
            _ = 2 * Z₁⁻¹ * (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2 +
                  2 * ((√Z₁)⁻¹ - (√Z₂)⁻¹) ^ 2 * Real.exp (-Φ z y₂) := by rw [hz1sq, hexp2]
  have hterm1_int : Integrable (fun z ↦
      (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2) μ₀ := by
    have hcont : Continuous (fun z ↦ (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2) := by
      have h1 := hΦ.continuous_state y₁
      have h2 := hΦ.continuous_state y₂
      fun_prop
    refine (hFc.const_mul ((1 / 4) * Real.exp (2 * Cβ - M) * ‖y₁ - y₂‖ ^ 2)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hhalf_sq z
  have hterm1_le : ∫ z, (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2 ∂μ₀ ≤
      ((1 / 4) * Real.exp (2 * Cβ - M) * I) * ‖y₁ - y₂‖ ^ 2 := by
    calc ∫ z, (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2 ∂μ₀
        ≤ ∫ z, ((1 / 4) * Real.exp (2 * Cβ - M) * ‖y₁ - y₂‖ ^ 2) * Real.exp (c * ‖z‖ ^ 2) ∂μ₀ :=
          integral_mono hterm1_int (hFc.const_mul _) hhalf_sq
      _ = ((1 / 4) * Real.exp (2 * Cβ - M) * I) * ‖y₁ - y₂‖ ^ 2 := by
          rw [integral_const_mul]; ring
  have hlhs_int : Integrable (fun z ↦ (√(p₁ z) - √(p₂ z)) ^ 2) μ₀ := by
    have hcont : Continuous (fun z ↦ (√(p₁ z) - √(p₂ z)) ^ 2) := by
      have h1 : Continuous p₁ :=
        continuous_weightedGibbsDensity μ₀ continuous_const (hΦ.continuous_state y₁)
      have h2 : Continuous p₂ :=
        continuous_weightedGibbsDensity μ₀ continuous_const (hΦ.continuous_state y₂)
      fun_prop
    refine ((hterm1_int.const_mul (2 * Z₁⁻¹)).add
      (hL₂.const_mul (2 * ((√Z₁)⁻¹ - (√Z₂)⁻¹) ^ 2))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpointwise z
  have hsq_bound : ∫ z, (√(p₁ z) - √(p₂ z)) ^ 2 ∂μ₀ ≤ (A₁ + A₂) * ‖y₁ - y₂‖ ^ 2 := by
    have hZ₁_inv : Z₁⁻¹ ≤ Zmin⁻¹ := inv_anti₀ hZmin_pos hZ₁_lb
    have hinv_sq : ((√Z₁)⁻¹ - (√Z₂)⁻¹) ^ 2 ≤ (K₁ / (2 * Zmin * √Zmin)) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
      calc ((√Z₁)⁻¹ - (√Z₂)⁻¹) ^ 2 = |(√Z₁)⁻¹ - (√Z₂)⁻¹| ^ 2 := (sq_abs _).symm
        _ ≤ ((K₁ / (2 * Zmin * √Zmin)) * ‖y₁ - y₂‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hinv_sqrt 2
        _ = (K₁ / (2 * Zmin * √Zmin)) ^ 2 * ‖y₁ - y₂‖ ^ 2 := mul_pow _ _ _
    calc ∫ z, (√(p₁ z) - √(p₂ z)) ^ 2 ∂μ₀
        ≤ ∫ z, (2 * Z₁⁻¹ * (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2 +
            2 * ((√Z₁)⁻¹ - (√Z₂)⁻¹) ^ 2 * Real.exp (-Φ z y₂)) ∂μ₀ :=
          integral_mono hlhs_int
            ((hterm1_int.const_mul _).add (hL₂.const_mul _)) hpointwise
      _ = 2 * Z₁⁻¹ * ∫ z, (Real.exp (-Φ z y₁ / 2) - Real.exp (-Φ z y₂ / 2)) ^ 2 ∂μ₀ +
            2 * ((√Z₁)⁻¹ - (√Z₂)⁻¹) ^ 2 * Z₂ := by
          rw [integral_add (hterm1_int.const_mul _) (hL₂.const_mul _),
            integral_const_mul, integral_const_mul, ← gibbsPartition_eq_integral]
      _ ≤ 2 * Zmin⁻¹ * (((1 / 4) * Real.exp (2 * Cβ - M) * I) * ‖y₁ - y₂‖ ^ 2) +
            2 * ((K₁ / (2 * Zmin * √Zmin)) ^ 2 * ‖y₁ - y₂‖ ^ 2) * (Real.exp (-M) * I) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hZ₁_inv zero_le_two) hterm1_le
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_sq zero_le_two) hZ₂_ub
              hZ₂_pos.le (by positivity)
      _ = (A₁ + A₂) * ‖y₁ - y₂‖ ^ 2 := by dsimp [A₁, A₂]; ring
  rw [gibbsPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def,
    weightedGibbsPosterior_def, hellingerDist_withDensity_ofReal hp₁_meas hp₂_meas hp₁_nn hp₂_nn,
    densityHellingerSq_def]
  have h2half : 2 * ((1 / 2) * ∫ z, (√(p₁ z) - √(p₂ z)) ^ 2 ∂μ₀) =
      ∫ z, (√(p₁ z) - √(p₂ z)) ^ 2 ∂μ₀ := by ring
  rw [h2half]
  have hA_nn : 0 ≤ A₁ + A₂ := by positivity
  calc √(∫ z, (√(p₁ z) - √(p₂ z)) ^ 2 ∂μ₀)
      ≤ √((A₁ + A₂) * ‖y₁ - y₂‖ ^ 2) := Real.sqrt_le_sqrt hsq_bound
    _ = √(A₁ + A₂) * ‖y₁ - y₂‖ := by
        rw [Real.sqrt_mul hA_nn, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ C * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)

end StuartStability

/-! ### Gaussian and product-Gaussian prior specializations -/

section GaussianWellPosedness

/-- **Stuart's well-posedness theorem for Gaussian priors**: on a second-countable real Banach space
`Z` with a Gaussian prior `μ₀`, every Stuart potential `Φ : Z → Y → ℝ` induces a well-defined
probability posterior `gibbsPosterior μ₀ (fun z ↦ Φ z y)` that is absolutely continuous with
respect to `μ₀` with explicit Radon–Nikodym density and locally Lipschitz in `y` with respect to
the Hellinger metric. -/
theorem IsStuartPotential.wellPosed_of_isGaussian {Z Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [SecondCountableTopology Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup Y]
    {Φ : Z → Y → ℝ} (hΦ : IsStuartPotential Φ) (μ₀ : Measure Z) [IsGaussian μ₀] :
    (∀ y : Y, IsProbabilityMeasure (gibbsPosterior μ₀ (fun z ↦ Φ z y))) ∧
    (∀ y : Y, gibbsPosterior μ₀ (fun z ↦ Φ z y) ≪ μ₀) ∧
    (∀ y : Y, (gibbsPosterior μ₀ (fun z ↦ Φ z y)).rnDeriv μ₀ =ᵐ[μ₀]
      fun z ↦ ENNReal.ofReal ((gibbsPartition μ₀ (fun z ↦ Φ z y))⁻¹ * Real.exp (-Φ z y))) ∧
    (∀ r > 0, ∃ C > 0, ∀ y₁ y₂ : Y, ‖y₁‖ < r → ‖y₂‖ < r →
      hellingerDist (gibbsPosterior μ₀ (fun z ↦ Φ z y₁))
        (gibbsPosterior μ₀ (fun z ↦ Φ z y₂)) ≤ C * ‖y₁ - y₂‖) := by
  have hF : ∃ c > 0, Integrable (fun z : Z ↦ Real.exp (c * ‖z‖ ^ 2)) μ₀ :=
    IsGaussian.exists_integrable_exp_sq μ₀
  exact ⟨fun y ↦ hΦ.isProbabilityMeasure_gibbsPosterior hF y,
    fun y ↦ hΦ.gibbsPosterior_absolutelyContinuous μ₀ y,
    fun y ↦ hΦ.rnDeriv_gibbsPosterior μ₀ y,
    fun _ hr ↦ hΦ.exists_hellingerDist_gibbsPosterior_le hF hr⟩

/-- **Stuart's well-posedness theorem for product-Gaussian priors**: on the product `X × U` of two
second-countable real Banach spaces equipped with independent Gaussian priors `μX` and `μU`,
every Stuart potential `Φ : X × U → Y → ℝ` yields a well-posed Gibbs posterior relative to
`μX.prod μU`. -/
theorem IsStuartPotential.wellPosed_of_isGaussian_prod {X U Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [SecondCountableTopology U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup Y]
    {Φ : X × U → Y → ℝ} (hΦ : IsStuartPotential Φ)
    (μX : Measure X) [IsGaussian μX] (μU : Measure U) [IsGaussian μU] :
    (∀ y : Y, IsProbabilityMeasure (gibbsPosterior (μX.prod μU) (fun z ↦ Φ z y))) ∧
    (∀ y : Y, gibbsPosterior (μX.prod μU) (fun z ↦ Φ z y) ≪ μX.prod μU) ∧
    (∀ y : Y, (gibbsPosterior (μX.prod μU) (fun z ↦ Φ z y)).rnDeriv (μX.prod μU) =ᵐ[μX.prod μU]
      fun z ↦ ENNReal.ofReal
        ((gibbsPartition (μX.prod μU) (fun z ↦ Φ z y))⁻¹ * Real.exp (-Φ z y))) ∧
    (∀ r > 0, ∃ C > 0, ∀ y₁ y₂ : Y, ‖y₁‖ < r → ‖y₂‖ < r →
      hellingerDist (gibbsPosterior (μX.prod μU) (fun z ↦ Φ z y₁))
        (gibbsPosterior (μX.prod μU) (fun z ↦ Φ z y₂)) ≤ C * ‖y₁ - y₂‖) :=
  hΦ.wellPosed_of_isGaussian (μX.prod μU)

end GaussianWellPosedness

/-! ### Non-vacuity, non-tautology, and Fernique sharpness witnesses -/

section Witnesses

/-- Positive nontrivial witness: the standard Gaussian quadratic misfit potential
`Φ(z, y) = (y - z) ^ 2 / 2` on `ℝ × ℝ` satisfies `IsStuartPotential` and all conclusions of
Stuart's well-posedness theorem under the standard normal prior `gaussianReal 0 1`. -/
theorem isStuartPotential_quadratic_witness :
    let Φ : ℝ → ℝ → ℝ := fun z y ↦ (y - z) ^ 2 / 2
    IsStuartPotential Φ ∧
    (∀ y : ℝ, IsProbabilityMeasure (gibbsPosterior (gaussianReal 0 1) (fun z ↦ Φ z y))) ∧
    (∀ y : ℝ, gibbsPosterior (gaussianReal 0 1) (fun z ↦ Φ z y) ≪ gaussianReal 0 1) ∧
    (∀ r > 0, ∃ C > 0, ∀ y₁ y₂ : ℝ, ‖y₁‖ < r → ‖y₂‖ < r →
      hellingerDist (gibbsPosterior (gaussianReal 0 1) (fun z ↦ Φ z y₁))
        (gibbsPosterior (gaussianReal 0 1) (fun z ↦ Φ z y₂)) ≤ C * ‖y₁ - y₂‖) := by
  intro Φ
  have hΦ : IsStuartPotential Φ := by
    refine isStuartPotential_of_nonneg (fun z y ↦ by dsimp [Φ]; positivity)
      (fun R hR ↦ ⟨2 * R ^ 2, by positivity, fun z y hz hy ↦ ?_⟩)
      (fun R hR ↦ ⟨2 * R, by positivity, fun z₁ z₂ y hz₁ hz₂ hy ↦ ?_⟩)
      (fun β hβ R hR ↦ ?_)
    · rw [Real.norm_eq_abs] at hz hy
      dsimp [Φ]
      have h1 : |y - z| ≤ 2 * R := by
        calc |y - z| ≤ |y| + |z| := abs_sub y z
          _ ≤ 2 * R := by linarith
      have h2 : (y - z) ^ 2 ≤ (2 * R) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith
    · rw [Real.norm_eq_abs] at hz₁ hz₂ hy ⊢
      dsimp [Φ]
      have hfac : (y - z₁) ^ 2 / 2 - (y - z₂) ^ 2 / 2 = ((z₁ + z₂ - 2 * y) / 2) * (z₁ - z₂) := by
        ring
      rw [hfac, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have htri : |z₁ + z₂ - 2 * y| ≤ |z₁| + |z₂| + 2 * |y| := by
        calc |z₁ + z₂ - 2 * y| ≤ |z₁ + z₂| + |2 * y| := abs_sub _ _
          _ ≤ (|z₁| + |z₂|) + 2 * |y| := by
              rw [abs_mul, abs_two]; linarith [abs_add_le z₁ z₂]
          _ = |z₁| + |z₂| + 2 * |y| := by ring
      rw [abs_div, abs_two]
      linarith
    · set C : ℝ := max 1 (R + 1 / (2 * β))
      refine ⟨C, by positivity, fun z y₁ y₂ hy₁ hy₂ ↦ ?_⟩
      rw [Real.norm_eq_abs] at hy₁ hy₂ ⊢
      dsimp [Φ]
      have hfac : (y₁ - z) ^ 2 / 2 - (y₂ - z) ^ 2 / 2 = ((y₁ + y₂ - 2 * z) / 2) * (y₁ - y₂) := by
        ring
      rw [hfac, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have htri : |(y₁ + y₂ - 2 * z) / 2| ≤ R + |z| := by
        rw [abs_div, abs_two]
        have h1 : |y₁ + y₂ - 2 * z| ≤ |y₁| + |y₂| + 2 * |z| := by
          calc |y₁ + y₂ - 2 * z| ≤ |y₁ + y₂| + |2 * z| := abs_sub _ _
            _ ≤ (|y₁| + |y₂|) + 2 * |z| := by
                rw [abs_mul, abs_two]; linarith [abs_add_le y₁ y₂]
            _ = |y₁| + |y₂| + 2 * |z| := by ring
        linarith
      have hquad : |z| ≤ β * ‖z‖ ^ 2 + 1 / (2 * β) := by
        rw [Real.norm_eq_abs, sq_abs]
        have hsq : 0 ≤ (β * |z| - 1 / 2) ^ 2 := sq_nonneg _
        have h1 : β * |z| ≤ β ^ 2 * z ^ 2 + 1 / 4 := by
          have : |z| ^ 2 = z ^ 2 := sq_abs z
          nlinarith
        have h2 : |z| ≤ β * z ^ 2 + 1 / (4 * β) := by
          have hmul : β * |z| ≤ β * (β * z ^ 2 + 1 / (4 * β)) := by
            have : β * (β * z ^ 2 + 1 / (4 * β)) = β ^ 2 * z ^ 2 + 1 / 4 := by
              field_simp [hβ.ne']
            linarith
          exact le_of_mul_le_mul_left hmul hβ
        have h3 : 1 / (4 * β) ≤ 1 / (2 * β) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have hlin : R + |z| ≤ β * |z| ^ 2 + C := by
        have hC_ge : R + 1 / (2 * β) ≤ C := le_max_right _ _
        rw [Real.norm_eq_abs] at hquad
        linarith
      exact htri.trans (hlin.trans (by linarith [Real.add_one_le_exp (β * |z| ^ 2 + C)]))
  have hwp := hΦ.wellPosed_of_isGaussian (gaussianReal 0 1)
  exact ⟨hΦ, hwp.1, hwp.2.1, hwp.2.2.2⟩

/-- Negative non-tautology witness: the discontinuous potential `z ↦ if z = 0 then 0 else 1` on
`ℝ × ℝ` fails `IsStuartPotential`. -/
theorem not_isStuartPotential_indicator_zero :
    ¬ IsStuartPotential (fun (z : ℝ) (_ : ℝ) ↦ if z = 0 then (0 : ℝ) else 1) := by
  intro hΦ
  have hcont : Continuous (fun z : ℝ ↦ if z = 0 then (0 : ℝ) else 1) := hΦ.continuous_state 0
  rw [Metric.continuous_iff] at hcont
  obtain ⟨δ, hδ, h⟩ := hcont 0 (1 / 2) (by positivity)
  have hne : δ / 2 ≠ 0 := by positivity
  have hlt : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hbad := h (δ / 2) hlt
  simp only [hne, ↓reduceIte, Real.dist_eq, sub_zero, abs_one] at hbad
  linarith

/-- **Sharpness counterexample for Fernique integrability**: the potential `Φ(z, y) = -2 * |z|`
on `ℝ × ℝ` satisfies all four Stuart regularity conditions (`IsStuartPotential`), yet under the
standard Laplace probability prior `TauCeti.Probability.laplaceMeasure 0 1` (which has exponential
rather than super-exponential tails), `z ↦ exp (-Φ z 0)` is not integrable. -/
theorem exists_isStuartPotential_not_integrable_exp_neg_laplaceMeasure :
    ∃ Φ : ℝ → ℝ → ℝ, IsStuartPotential Φ ∧
      IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) ∧
      ¬ Integrable (fun z : ℝ ↦ Real.exp (-Φ z 0)) (TauCeti.Probability.laplaceMeasure 0 1) := by
  refine ⟨fun z _ ↦ -2 * |z|, ?_,
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0, ?_⟩
  · refine ⟨fun α hα _ _ ↦ ⟨-(1 / α), fun z _ _ ↦ ?_⟩,
      fun _ _ ↦ ⟨1, zero_lt_one, fun z _ _ _ ↦ by linarith [abs_nonneg z]⟩,
      fun _ _ ↦ ⟨2, zero_lt_two, fun z₁ z₂ _ _ _ _ ↦ ?_⟩,
      fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by
        rw [sub_self, abs_zero]
        exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)⟩⟩
    · rw [Real.norm_eq_abs, sq_abs]
      have hsq : 0 ≤ (α * |z| - 1) ^ 2 := sq_nonneg _
      have h1 : 2 * α * |z| ≤ α ^ 2 * z ^ 2 + 1 := by
        have : |z| ^ 2 = z ^ 2 := sq_abs z
        nlinarith
      have h2 : 2 * |z| ≤ α * z ^ 2 + 1 / α := by
        have hmul : α * (2 * |z|) ≤ α * (α * z ^ 2 + 1 / α) := by
          have : α * (α * z ^ 2 + 1 / α) = α ^ 2 * z ^ 2 + 1 := by field_simp [hα.ne']
          linarith
        exact le_of_mul_le_mul_left hmul hα
      linarith
    · rw [Real.norm_eq_abs, show -2 * |z₁| - -2 * |z₂| = -2 * (|z₁| - |z₂|) by ring,
        abs_mul, abs_neg, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub z₁ z₂) zero_le_two
  · intro hint
    have hle : Integrable (fun z : ℝ ↦ Real.exp (2 * z))
        (TauCeti.Probability.laplaceMeasure 0 1) := by
      refine hint.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      dsimp only
      rw [neg_mul, neg_neg]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self z) zero_le_two)
    have hmem := (TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff
      (b := 1) zero_lt_one 0 2).mp hle
    norm_num at hmem

end Witnesses

end ProbabilityTheory
