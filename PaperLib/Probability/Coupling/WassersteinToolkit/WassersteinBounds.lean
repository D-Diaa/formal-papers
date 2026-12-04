module

public import PaperLib.MeasureTheory.OptimalTransport.BobkovGotze
public import PaperLib.Probability.Coupling.WassersteinToolkit.Couplings
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.GeometricMean
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import TauCeti.Probability.Moments.Covariance

/-!
# Discrete Wasserstein Metrics, Kantorovich–Rubinstein, Bures–Wasserstein, and Talagrand `T₁`

This module develops an ergonomic toolkit of finite and continuous Wasserstein distance identities,
duality theorems, and transportation-cost inequalities bridging `TauCeti`'s optimal-transport
library and `PaperLib`'s Bobkov–Götze theory.

## Main declarations

* `ProbabilityTheory.CouplingToolkit.discreteWassersteinP`: the finite-space `p`-Wasserstein
  metric (`1 ≤ p`) defined over `TauCeti.TransportMatrix`, with optimal transport-matrix
  attainment, bridge to `TauCeti.wassersteinEDist`, metric axioms via gluing, exponent monotonicity
  `W_p ≤ W_q` (`p ≤ q`), and bounded-diameter total-variation control `W_p ≤ D · TV^(1/p)` and
  `W_1 ≤ D · TV`.
* `ProbabilityTheory.CouplingToolkit.wasserstein1LipDual`,
  `ProbabilityTheory.CouplingToolkit.kantorovich_rubinstein_finite`: finite-space
  Kantorovich–Rubinstein duality `W_1(μ, ν) = sup_{Lip(f) ≤ 1} (𝔼_μ f - 𝔼_ν f)` proved via finite
  LP duality (`TauCeti.exists_cost_eq_finiteDualValue`) and the discrete `c`-transform, with exact
  attainment by an optimal `1`-Lipschitz potential.
* `ProbabilityTheory.CouplingToolkit.quantile_w1_real_identity`: the one-dimensional Vallender and
  quantile identity `W_1(μ, ν) = ∫ |F_μ(t) - F_ν(t)| dt = ∫_0^1 |Q_μ(u) - Q_ν(u)| du` in Bochner
  real-integral form for integrable real probability laws.
* `ProbabilityTheory.CouplingToolkit.buresWasserstein2Sq`,
  `ProbabilityTheory.CouplingToolkit.buresWasserstein2Sq_le_integral_norm_sub_sq`,
  `ProbabilityTheory.CouplingToolkit.buresWasserstein2Sq_isLeast_matching_moments`: exact
  closed-form Bures–Wasserstein formula
  `‖m₁ - m₂‖² + tr(S₁ + S₂ - 2 (S₁^{1/2} S₂ S₁^{1/2})^{1/2})`, proved globally minimal over all
  probability couplings with matching means and covariances (Gelbrich's bound for arbitrary
  positive-semidefinite covariances) and attained by multivariate Gaussian laws.
* `ProbabilityTheory.CouplingToolkit.SatisfiesTalagrandT1`,
  `ProbabilityTheory.CouplingToolkit.HasLipschitzSubgaussianMGF`,
  `ProbabilityTheory.CouplingToolkit.bobkov_gotze_t1_iff_subgaussian`: Bobkov–Götze equivalence
  between Marton/Talagrand's `T₁(σ²)` inequality `W₁(ν, μ) ≤ √(2 σ² KL(ν ‖ μ))` and Lipschitz
  sub-Gaussian moment-generating bounds, bridged to Mathlib's `ProbabilityTheory.HasSubgaussianMGF`
  and complemented by the bounded-diameter `T₁` corollary.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter TauCeti
open scoped ENNReal NNReal BigOperators MatrixOrder RealInnerProductSpace Topology

namespace ProbabilityTheory.CouplingToolkit

/-! ### 1. Finite/Discrete `p`-Wasserstein Metric -/

section DiscreteWasserstein

variable {X : Type*} [Fintype X] [PseudoMetricSpace X]

/-- The **finite/discrete `p`-Wasserstein distance** between probability mass functions `μ` and
`ν` on a finite pseudometric space `X`:
`W_p(μ, ν) = inf_{A ∈ Π(μ, ν)} (∑_{(x, y)} d(x, y)^p A(x, y))^(1/p)`. -/
def discreteWassersteinP (p : ℝ) (μ ν : PMF X) : ℝ :=
  sInf {r : ℝ | ∃ A : TauCeti.TransportMatrix μ ν,
    (∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p) = r}

/-- Definitional unfolding of `discreteWassersteinP`. -/
theorem discreteWassersteinP_def (p : ℝ) (μ ν : PMF X) :
    discreteWassersteinP p μ ν =
      sInf {r : ℝ | ∃ A : TauCeti.TransportMatrix μ ν,
        (∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p) = r} := by
  rfl

/-- Helper: every transport-matrix `p`-cost is nonnegative. -/
private lemma transport_cost_rpow_nonneg {p : ℝ} {μ ν : PMF X}
    (A : TauCeti.TransportMatrix μ ν) :
    0 ≤ (∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p) := by
  refine Real.rpow_nonneg ?_ _
  exact Finset.sum_nonneg fun z _ ↦
    mul_nonneg (Real.rpow_nonneg dist_nonneg p) (A.toRealFun_nonneg z)

/-- The finite `p`-Wasserstein infimum is bounded by the `L^p` cost of every transport matrix. -/
theorem discreteWassersteinP_le_of_transportMatrix {p : ℝ} {μ ν : PMF X}
    (A : TauCeti.TransportMatrix μ ν) :
    discreteWassersteinP p μ ν ≤
      (∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p) := by
  refine csInf_le ⟨0, ?_⟩ ⟨A, rfl⟩
  rintro r ⟨B, rfl⟩
  exact transport_cost_rpow_nonneg B

/-- Lower-bound characterization for `discreteWassersteinP`. -/
theorem le_discreteWassersteinP {p : ℝ} {μ ν : PMF X} {c : ℝ}
    (h : ∀ A : TauCeti.TransportMatrix μ ν,
      c ≤ (∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p)) :
    c ≤ discreteWassersteinP p μ ν := by
  refine le_csInf ⟨_, ⟨TauCeti.TransportMatrix.independent μ ν, rfl⟩⟩ ?_
  rintro r ⟨A, rfl⟩
  exact h A

/-- On a finite pseudometric space, `discreteWassersteinP p μ ν` is attained by an optimal
transport matrix for every `p > 0`. -/
theorem exists_optimal_transportMatrix_discreteWassersteinP {p : ℝ} (hp : 0 < p) (μ ν : PMF X) :
    ∃ A : TauCeti.TransportMatrix μ ν,
      (∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p) =
        discreteWassersteinP p μ ν := by
  obtain ⟨A, hA⟩ := TauCeti.TransportMatrix.exists_forall_cost_le
    (fun z : X × X ↦ dist z.1 z.2 ^ p) μ ν
  refine ⟨A, le_antisymm ?_ (discreteWassersteinP_le_of_transportMatrix A)⟩
  refine le_discreteWassersteinP fun B ↦ ?_
  have hsum : ∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z ≤
      ∑ z : X × X, dist z.1 z.2 ^ p * B.toRealFun z := by
    simpa only [TauCeti.TransportMatrix.cost_def] using hA B
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg p) (A.toRealFun_nonneg z))
    hsum (by positivity)

/-- `discreteWassersteinP` is always nonnegative. -/
theorem discreteWassersteinP_nonneg (p : ℝ) (μ ν : PMF X) :
    0 ≤ discreteWassersteinP p μ ν :=
  le_discreteWassersteinP fun A ↦ transport_cost_rpow_nonneg A

/-- Helper: `eLpNorm` of `edist` under a finite transport matrix equals its real `p`-cost. -/
private lemma eLpNorm_edist_transportMatrix [MeasurableSpace X] [MeasurableSingletonClass X]
    {p : ℝ} (hp : 0 < p) {μ ν : PMF X} (A : TauCeti.TransportMatrix μ ν) :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) (ENNReal.ofReal p) A.toPMF.toMeasure =
      ENNReal.ofReal ((∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hp0 hptop, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  · have hlint : ∫⁻ z, ‖edist z.1 z.2‖ₑ ^ p ∂A.toPMF.toMeasure =
        ENNReal.ofReal (∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) := by
      rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg
        (fun z _ ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg p) (A.toRealFun_nonneg z))]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z), A.toPMF_apply,
        A.toRealFun_apply, eNorm_eq_self, edist_dist,
        ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg p),
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le,
        ENNReal.ofReal_toReal (A.apply_ne_top z.1 z.2)]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun z _ ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg p)
        (A.toRealFun_nonneg z)) (by positivity)]
  · exact (measurable_of_countable _).aestronglyMeasurable

/-- Exact bridge between `discreteWassersteinP p μ ν` and `TauCeti.wassersteinEDist` on any
finite discrete measurable pseudometric space (`0 < p`). -/
theorem discreteWassersteinP_eq_toReal_wassersteinEDist
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {p : ℝ} (hp : 0 < p) (μ ν : PMF X) :
    discreteWassersteinP p μ ν =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ.toMeasure ν.toMeasure).toReal := by
  have hed : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ.toMeasure ν.toMeasure =
      ENNReal.ofReal (discreteWassersteinP p μ ν) := by
    obtain ⟨A, hA⟩ := exists_optimal_transportMatrix_discreteWassersteinP hp μ ν
    refine le_antisymm ?_ ?_
    · calc
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ.toMeasure ν.toMeasure
            ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) (ENNReal.ofReal p) A.toPMF.toMeasure :=
              TauCeti.wassersteinEDist_le A.isCoupling_toPMF_toMeasure _
        _ = ENNReal.ofReal ((∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p)) :=
              eLpNorm_edist_transportMatrix hp A
        _ = ENNReal.ofReal (discreteWassersteinP p μ ν) := by rw [hA]
    · refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
      obtain ⟨B, rfl⟩ := hπ.exists_transportMatrix
      rw [eLpNorm_edist_transportMatrix hp B]
      exact ENNReal.ofReal_le_ofReal (discreteWassersteinP_le_of_transportMatrix B)
  rw [hed, ENNReal.toReal_ofReal (discreteWassersteinP_nonneg p μ ν)]

omit [Fintype X] in
/-- Helper: `edist` is measurable under the discrete measurable space `⊤` on a finite space. -/
private lemma measurable_edist_top [Finite X] :
    @Measurable (X × X) ℝ≥0∞ (@Prod.instMeasurableSpace X X ⊤ ⊤) _ (fun z ↦ edist z.1 z.2) := by
  intro s _
  have htop : (@Prod.instMeasurableSpace X X ⊤ ⊤) = ⊤ := by
    refine top_unique fun t _ ↦ ?_
    have hun : t = ⋃ p ∈ t, ({p} : Set (X × X)) := by ext p; simp
    rw [hun]
    exact MeasurableSet.biUnion (Set.toFinite t).countable fun ⟨a, b⟩ _ ↦ by
      rw [← Set.singleton_prod_singleton]
      exact @MeasurableSet.prod X X ⊤ ⊤ {a} {b} trivial trivial
  rw [htop]
  trivial

/-- `discreteWassersteinP p μ μ = 0` for `0 < p`. -/
@[simp, grind =]
theorem discreteWassersteinP_self {p : ℝ} (hp : 0 < p) (μ : PMF X) :
    discreteWassersteinP p μ μ = 0 := by
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [discreteWassersteinP_eq_toReal_wassersteinEDist hp,
    TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist_top, ENNReal.toReal_zero]

/-- Symmetry of `discreteWassersteinP` for `0 < p`. -/
theorem discreteWassersteinP_comm {p : ℝ} (hp : 0 < p) (μ ν : PMF X) :
    discreteWassersteinP p μ ν = discreteWassersteinP p ν μ := by
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [discreteWassersteinP_eq_toReal_wassersteinEDist hp,
    discreteWassersteinP_eq_toReal_wassersteinEDist hp,
    TauCeti.wassersteinEDist_comm measurable_edist_top]

/-- Triangle inequality for `discreteWassersteinP` (`1 ≤ p`), proved via the gluing lemma. -/
theorem discreteWassersteinP_triangle {p : ℝ} (hp : 1 ≤ p) (μ ν ρ : PMF X) :
    discreteWassersteinP p μ ρ ≤ discreteWassersteinP p μ ν + discreteWassersteinP p ν ρ := by
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist_top hp1
    μ.toMeasure ν.toMeasure ρ.toMeasure
  have hne₁ : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ.toMeasure ν.toMeasure ≠ ⊤ := by
    have hle := TauCeti.wassersteinEDist_le
      (TauCeti.TransportMatrix.independent μ ν).isCoupling_toPMF_toMeasure (ENNReal.ofReal p)
    rw [eLpNorm_edist_transportMatrix hp0] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hne₂ : TauCeti.wassersteinEDist (ENNReal.ofReal p) ν.toMeasure ρ.toMeasure ≠ ⊤ := by
    have hle := TauCeti.wassersteinEDist_le
      (TauCeti.TransportMatrix.independent ν ρ).isCoupling_toPMF_toMeasure (ENNReal.ofReal p)
    rw [eLpNorm_edist_transportMatrix hp0] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [discreteWassersteinP_eq_toReal_wassersteinEDist hp0,
    discreteWassersteinP_eq_toReal_wassersteinEDist hp0,
    discreteWassersteinP_eq_toReal_wassersteinEDist hp0, ← ENNReal.toReal_add hne₁ hne₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne₁, hne₂⟩) htri

/-- Monotonicity of `discreteWassersteinP` in the exponent: `W_p(μ, ν) ≤ W_q(μ, ν)` for
`0 < p ≤ q`. -/
theorem discreteWassersteinP_mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (μ ν : PMF X) :
    discreteWassersteinP p μ ν ≤ discreteWassersteinP q μ ν := by
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hmono := TauCeti.wassersteinEDist_mono_exponent (ENNReal.ofReal_le_ofReal hpq)
    μ.toMeasure ν.toMeasure
  have hne : TauCeti.wassersteinEDist (ENNReal.ofReal q) μ.toMeasure ν.toMeasure ≠ ⊤ := by
    have hle := TauCeti.wassersteinEDist_le
      (TauCeti.TransportMatrix.independent μ ν).isCoupling_toPMF_toMeasure (ENNReal.ofReal q)
    rw [eLpNorm_edist_transportMatrix hq] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [discreteWassersteinP_eq_toReal_wassersteinEDist hp,
    discreteWassersteinP_eq_toReal_wassersteinEDist hq]
  exact ENNReal.toReal_mono hne hmono

/-- Bounded-diameter total-variation control for `discreteWassersteinP`: if `dist x y ≤ D` for all
`x, y : X` (`0 ≤ D`), then `W_p(μ, ν) ≤ D · TV(μ, ν)^(1/p)` for every `p > 0`. -/
theorem discreteWassersteinP_le_diam_mul_tvDist_rpow {p D : ℝ} (hp : 0 < p) (hD : 0 ≤ D)
    (hdiam : ∀ x y : X, dist x y ≤ D) (μ ν : PMF X) :
    discreteWassersteinP p μ ν ≤ D * (discreteTVDist μ ν) ^ (1 / p) := by
  classical
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  obtain ⟨γ, hγ, htv, _⟩ := maximalTVCoupling_finite μ ν
  obtain ⟨A, hA⟩ := hγ.isCoupling.exists_transportMatrix
  have hne_sum : ∑ z ∈ Finset.univ.filter (fun z : X × X ↦ z.1 ≠ z.2), A.toRealFun z =
      discreteTVDist μ ν := by
    rw [← htv, ← hA, Measure.real]
    have hset : ({z : X × X | z.1 ≠ z.2} : Set (X × X)) =
        ((Finset.univ.filter (fun z : X × X ↦ z.1 ≠ z.2)) : Set (X × X)) := by
      ext z; simp
    rw [hset, PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun z _ ↦ PMF.apply_ne_top _ z)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [A.toPMF_apply, A.toRealFun_apply]
  have hsum_le : ∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z ≤
      D ^ p * discreteTVDist μ ν := by
    rw [← hne_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases h : z.1 = z.2
    · rw [h, dist_self, Real.zero_rpow hp.ne', zero_mul]; simp
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow dist_nonneg (hdiam z.1 z.2) hp.le) (A.toRealFun_nonneg z)
  calc
    discreteWassersteinP p μ ν
        ≤ (∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p) :=
          discreteWassersteinP_le_of_transportMatrix A
    _ ≤ (D ^ p * discreteTVDist μ ν) ^ (1 / p) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun z _ ↦
              mul_nonneg (Real.rpow_nonneg dist_nonneg p) (A.toRealFun_nonneg z))
            hsum_le (by positivity)
    _ = (D ^ p) ^ (1 / p) * (discreteTVDist μ ν) ^ (1 / p) :=
          Real.mul_rpow (Real.rpow_nonneg hD p) (discreteTVDist_nonneg μ ν)
    _ = D * (discreteTVDist μ ν) ^ (1 / p) := by
          rw [← Real.rpow_mul hD, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Bounded-diameter total-variation control for `W_1`: `W_1(μ, ν) ≤ D · TV(μ, ν)`. -/
theorem discreteWassersteinP_one_le_diam_mul_tvDist {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x y : X, dist x y ≤ D) (μ ν : PMF X) :
    discreteWassersteinP 1 μ ν ≤ D * discreteTVDist μ ν := by
  simpa only [div_one, Real.rpow_one] using
    discreteWassersteinP_le_diam_mul_tvDist_rpow zero_lt_one hD hdiam μ ν

end DiscreteWasserstein

/-- Definiteness of `discreteWassersteinP` on a finite metric space (`0 < p`):
`discreteWassersteinP p μ ν = 0 ↔ μ = ν`. -/
theorem discreteWassersteinP_eq_zero_iff {X : Type*} [Fintype X] [MetricSpace X]
    {p : ℝ} (hp : 0 < p) (μ ν : PMF X) :
    discreteWassersteinP p μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h0
    obtain ⟨A, hA⟩ := exists_optimal_transportMatrix_discreteWassersteinP hp μ ν
    rw [h0] at hA
    have hsum_nn : 0 ≤ ∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z :=
      Finset.sum_nonneg fun z _ ↦
        mul_nonneg (Real.rpow_nonneg dist_nonneg p) (A.toRealFun_nonneg z)
    have hsum0 : ∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z = 0 := by
      by_contra hne
      have hpos : 0 < ∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z :=
        lt_of_le_of_ne hsum_nn (Ne.symm hne)
      have hrpos : 0 < (∑ z : X × X, dist z.1 z.2 ^ p * A.toRealFun z) ^ (1 / p) :=
        Real.rpow_pos_of_pos hpos (1 / p)
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg p) (A.toRealFun_nonneg z)).mp hsum0
    have hoff : ∀ x y : X, x ≠ y → A x y = 0 := by
      intro x y hxy
      have hz := hterm (x, y) (Finset.mem_univ _)
      have hdpos : 0 < dist x y ^ p := Real.rpow_pos_of_pos (dist_pos.mpr hxy) p
      have hA0 : A.toRealFun (x, y) = 0 := (mul_eq_zero.mp hz).resolve_left hdpos.ne'
      rw [A.toRealFun_apply] at hA0
      exact (ENNReal.toReal_eq_zero_iff (A x y)).mp hA0 |>.resolve_right (A.apply_ne_top x y)
    ext x
    have hrow : A x x = μ x := by
      rw [← A.row_sum x, Finset.sum_eq_single x]
      · intro y _ hyx; exact hoff x y hyx.symm
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hcol : A x x = ν x := by
      rw [← A.col_sum x, Finset.sum_eq_single x]
      · intro y _ hyx; exact hoff y x hyx
      · intro hx; exact absurd (Finset.mem_univ x) hx
    exact hrow.symm.trans hcol
  · rintro rfl
    exact discreteWassersteinP_self hp μ

/-! ### 2. Finite-Space Kantorovich–Rubinstein Duality -/

section KantorovichRubinsteinFinite

variable {X : Type*} [Fintype X] [PseudoMetricSpace X]

/-- The **Lipschitz dual functional** for finite-space `1`-Wasserstein distance:
`sup { ∑ μ(x) f(x) - ∑ ν(x) f(x) | LipschitzWith 1 f }`. -/
def wasserstein1LipDual (μ ν : PMF X) : ℝ :=
  sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
    (∑ x : X, (μ x).toReal * f x - ∑ x : X, (ν x).toReal * f x) = r}

/-- Definitional unfolding of `wasserstein1LipDual`. -/
theorem wasserstein1LipDual_def (μ ν : PMF X) :
    wasserstein1LipDual μ ν =
      sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
        (∑ x : X, (μ x).toReal * f x - ∑ x : X, (ν x).toReal * f x) = r} := by
  rfl

/-- Weak duality helper: every `1`-Lipschitz difference is bounded by every transport matrix's
`W_1` cost. -/
private lemma lip_sub_le_transport_cost {μ ν : PMF X} {f : X → ℝ} (hf : LipschitzWith 1 f)
    (A : TauCeti.TransportMatrix μ ν) :
    ∑ x : X, (μ x).toReal * f x - ∑ x : X, (ν x).toReal * f x ≤
      ∑ z : X × X, dist z.1 z.2 * A.toRealFun z := by
  have hμ : ∑ x : X, (μ x).toReal * f x = ∑ z : X × X, f z.1 * A.toRealFun z := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, A.sum_toRealFun_row x, mul_comm]
  have hν : ∑ y : X, (ν y).toReal * f y = ∑ z : X × X, f z.2 * A.toRealFun z := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, A.sum_toRealFun_col y, mul_comm]
  rw [hμ, hν, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (A.toRealFun_nonneg z)
  have hlip := hf.dist_le_mul z.1 z.2
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  exact (le_abs_self _).trans hlip

/-- Weak duality: the set of `1`-Lipschitz expectation differences is bounded above. -/
private lemma bddAbove_lipDualSet (μ ν : PMF X) :
    BddAbove {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
      (∑ x : X, (μ x).toReal * f x - ∑ x : X, (ν x).toReal * f x) = r} := by
  refine ⟨∑ z : X × X, dist z.1 z.2 * (TauCeti.TransportMatrix.independent μ ν).toRealFun z, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact lip_sub_le_transport_cost hf (TauCeti.TransportMatrix.independent μ ν)

/-- `wasserstein1LipDual μ ν` is nonnegative. -/
theorem wasserstein1LipDual_nonneg (μ ν : PMF X) : 0 ≤ wasserstein1LipDual μ ν := by
  refine le_csSup (bddAbove_lipDualSet μ ν)
    ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩

/-- Symmetry of `wasserstein1LipDual`. -/
theorem wasserstein1LipDual_comm (μ ν : PMF X) :
    wasserstein1LipDual μ ν = wasserstein1LipDual ν μ := by
  have hset :
      {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
        (∑ x : X, (μ x).toReal * f x - ∑ x : X, (ν x).toReal * f x) = r} =
      {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
        (∑ x : X, (ν x).toReal * f x - ∑ x : X, (μ x).toReal * f x) = r} := by
    ext r
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun x ↦ -f x, hf.neg, ?_⟩
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun x ↦ -f x, hf.neg, ?_⟩
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
  simp only [wasserstein1LipDual, hset]

/-- Attainment of the optimal `1`-Lipschitz Kantorovich potential on a finite pseudometric space
via finite LP duality (`TauCeti.exists_cost_eq_finiteDualValue`) and the discrete `c`-transform. -/
theorem exists_lipschitzWith_one_eq_discreteWassersteinP_one (μ ν : PMF X) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧
      ∑ x : X, (μ x).toReal * f x - ∑ x : X, (ν x).toReal * f x =
        discreteWassersteinP 1 μ ν := by
  have hne : (Finset.univ : Finset X).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : ∑' x : X, μ x = 1 := μ.tsum_coe
    rw [tsum_fintype, hemp, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨A, φ, ψ, hAopt, hfeas, heq⟩ :=
    TauCeti.exists_cost_eq_finiteDualValue (fun z : X × X ↦ dist z.1 z.2) μ ν
  let f : X → ℝ := fun x ↦ Finset.univ.inf' hne fun y ↦ dist x y - ψ y
  have hf_lip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have hsub : ∀ u v : X, f u - f v ≤ dist u v := fun u v ↦ by
      have hle : f u - dist u v ≤ f v := by
        refine Finset.le_inf' hne _ fun y _ ↦ ?_
        have hfu : f u ≤ dist u y - ψ y :=
          Finset.inf'_le (fun z ↦ dist u z - ψ z) (Finset.mem_univ y)
        have htri := dist_triangle u v y
        linarith
      linarith
    exact ⟨by linarith [hsub x₂ x₁, dist_comm x₂ x₁], hsub x₁ x₂⟩
  have hφ_le : ∀ x : X, φ x ≤ f x := fun x ↦
    Finset.le_inf' hne _ fun y _ ↦ by linarith [hfeas x y]
  have hψ_le : ∀ y : X, ψ y ≤ -f y := fun y ↦ by
    have hle : f y ≤ dist y y - ψ y := Finset.inf'_le (fun z ↦ dist y z - ψ z) (Finset.mem_univ y)
    rw [dist_self, zero_sub] at hle
    linarith
  have hdual_le : TauCeti.finiteDualValue μ ν φ ψ ≤
      ∑ x : X, (μ x).toReal * f x - ∑ y : X, (ν y).toReal * f y := by
    rw [TauCeti.finiteDualValue_def]
    have h1 : ∑ x : X, (μ x).toReal * φ x ≤ ∑ x : X, (μ x).toReal * f x :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hφ_le x) ENNReal.toReal_nonneg
    have h2 : ∑ y : X, (ν y).toReal * ψ y ≤ -(∑ y : X, (ν y).toReal * f y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (hψ_le y) ENNReal.toReal_nonneg
    linarith
  have hw1_eq : A.cost (fun z : X × X ↦ dist z.1 z.2) = discreteWassersteinP 1 μ ν := by
    refine le_antisymm ?_ ?_
    · refine le_discreteWassersteinP fun B ↦ ?_
      simpa only [div_one, Real.rpow_one, TauCeti.TransportMatrix.cost_def] using hAopt B
    · simpa only [div_one, Real.rpow_one, TauCeti.TransportMatrix.cost_def] using
        discreteWassersteinP_le_of_transportMatrix (p := 1) A
  have hupper : ∑ x : X, (μ x).toReal * f x - ∑ y : X, (ν y).toReal * f y ≤
      A.cost (fun z : X × X ↦ dist z.1 z.2) := by
    rw [TauCeti.TransportMatrix.cost_def]
    exact lip_sub_le_transport_cost hf_lip A
  refine ⟨f, hf_lip, ?_⟩
  linarith

/-- **Finite-space Kantorovich–Rubinstein duality:**
`W_1(μ, ν) = sup_{Lip(f) ≤ 1} (𝔼_μ[f] - 𝔼_ν[f])`. -/
theorem kantorovich_rubinstein_finite (μ ν : PMF X) :
    discreteWassersteinP 1 μ ν = wasserstein1LipDual μ ν := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, heq⟩ := exists_lipschitzWith_one_eq_discreteWassersteinP_one μ ν
    rw [← heq]
    exact le_csSup (bddAbove_lipDualSet μ ν) ⟨f, hf, rfl⟩
  · refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩ ?_
    rintro r ⟨f, hf, rfl⟩
    refine le_discreteWassersteinP fun A ↦ ?_
    simpa only [div_one, Real.rpow_one] using lip_sub_le_transport_cost hf A

end KantorovichRubinsteinFinite

/-! ### 3. One-Dimensional Vallender and Quantile Identity for `W₁` -/

section VallenderQuantile

/-- Helper: `Integrable id μ` implies finite first Wasserstein moment on `ℝ`. -/
private lemma hasFiniteMoment_one_of_integrable_id {μ : Measure ℝ} (hμ : Integrable id μ) :
    TauCeti.HasFiniteMoment 1 μ := by
  rw [MeasureTheory.hasFiniteMoment_one_iff_exists_integrable_dist]
  refine ⟨0, ?_⟩
  simpa only [dist_zero_right, Real.norm_eq_abs, id_eq] using hμ.norm

/-- For integrable real probability laws `μ` and `ν`, `t ↦ |F_μ(t) - F_ν(t)|` is Bochner
integrable on `ℝ`. -/
theorem integrable_abs_cdf_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun t : ℝ ↦ |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|) := by
  have hW_ne : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_one_of_integrable_id hμ)).mp (hasFiniteMoment_one_of_integrable_id hν)
  have hmeas : Measurable (fun t : ℝ ↦ |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|) :=
    continuous_abs.measurable.comp
      ((ProbabilityTheory.monotone_cdf μ).measurable.sub
        (ProbabilityTheory.monotone_cdf ν).measurable)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show ∫⁻ t : ℝ, ‖|ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|‖ₑ =
      TauCeti.wassersteinEDist 1 μ ν by
    rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
    exact lintegral_congr fun t ↦ by simp [Real.eNorm_eq_ofReal_abs]]
  exact hW_ne.lt_top

/-- For integrable real probability laws `μ` and `ν`, `u ↦ |Q_μ(u) - Q_ν(u)|` is Bochner
integrable on `(0, 1)`. -/
theorem integrable_abs_quantile_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun u : ℝ ↦ |μ.quantile u - ν.quantile u|)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hW_ne : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_one_of_integrable_id hμ)).mp (hasFiniteMoment_one_of_integrable_id hν)
  have hmeas : Measurable (fun u : ℝ ↦ |μ.quantile u - ν.quantile u|) :=
    continuous_abs.measurable.comp
      ((Measure.measurable_quantile μ).sub (Measure.measurable_quantile ν))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show ∫⁻ u, ‖|μ.quantile u - ν.quantile u|‖ₑ ∂volume.restrict
      (Set.Ioo (0 : ℝ) 1) = TauCeti.wassersteinEDist 1 μ ν by
    rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
      ← TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub]
    exact lintegral_congr fun u ↦ by simp [Real.eNorm_eq_ofReal_abs]]
  exact hW_ne.lt_top

/-- **One-dimensional Vallender and quantile identity for `W₁`.**
For any integrable probability measures `μ` and `ν` on `ℝ`,
`W_1(μ, ν) = ∫ |F_μ(t) - F_ν(t)| dt = ∫_0^1 |Q_μ(u) - Q_ν(u)| du`. -/
theorem quantile_w1_real_identity (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
        ∫ t : ℝ, |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t| ∧
      ∫ t : ℝ, |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t| =
        ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| := by
  have hcdf_eq : (TauCeti.wassersteinEDist 1 μ ν).toReal =
      ∫ t : ℝ, |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t| := by
    rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
      show ∫⁻ t : ℝ, ‖ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t‖ₑ =
        ENNReal.ofReal (∫ t : ℝ, |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|) by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_cdf_sub μ ν hμ hν)
          (ae_of_all _ fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun t ↦ Real.eNorm_eq_ofReal_abs _,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hq_eq : (TauCeti.wassersteinEDist 1 μ ν).toReal =
      ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| := by
    rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
      ← TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub,
      show ∫⁻ u, ‖μ.quantile u - ν.quantile u‖ₑ ∂volume.restrict (Set.Ioo (0 : ℝ) 1) =
        ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u|) by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_quantile_sub μ ν hμ hν)
          (ae_of_all _ fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun u ↦ Real.eNorm_eq_ofReal_abs _,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact ⟨hcdf_eq, hcdf_eq.symm.trans hq_eq⟩

end VallenderQuantile

/-! ### 4. Bures–Wasserstein Formula and Gelbrich Global Optimality -/

section BuresHelpers

variable {ι : Type*}

/-- Helper: `S + ε • 1` is positive definite for `S.PosSemidef` and `ε > 0`. -/
private lemma posDef_add_smul_one [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    (S + ε • (1 : Matrix ι ι ℝ)).PosDef := by
  have hE : (ε • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hε
  refine ⟨hS.isHermitian.add hE.isHermitian, fun x hx ↦ ?_⟩
  have h1 := hS.2 x
  have h2 := hE.2 hx
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (S + ε • (1 : Matrix ι ι ℝ)) i j * xj) =
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * S i j * xj) +
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (ε • (1 : Matrix ι ι ℝ)) i j * xj) := by
    simp only [Finsupp.sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  linarith

/-- Helper: trace of `CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)` is symmetric for positive-definite
matrices `S₁, S₂`. -/
private lemma trace_bures_sqrt_comm_posDef [Fintype ι] {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    let _ := Classical.decEq ι
    Matrix.trace (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) =
      Matrix.trace (CFC.sqrt (CFC.sqrt S₂ * S₁ * CFC.sqrt S₂)) := by
  classical
  set A : Matrix ι ι ℝ := TauCeti.geometricMean (Ring.inverse S₁) S₂
  have hA_def : A.PosDef := h₁.posDef_geometricMean_ringInverse h₂
  have hA_herm : A.IsHermitian := Matrix.isHermitian_geometricMean
  have hconj : A * S₁ * A = S₂ := by
    have h := h₁.mul_mul_conjTranspose_geometricMean h₂.posSemidef
    rwa [hA_herm.eq] at h
  have hinv_eq : A⁻¹ * S₂ = S₁ * A := by
    calc A⁻¹ * S₂ = A⁻¹ * (A * S₁ * A) := by rw [hconj]
      _ = (A⁻¹ * A) * (S₁ * A) := by simp only [Matrix.mul_assoc]
      _ = S₁ * A := by
            rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_def.det_pos.ne'), one_mul]
  calc Matrix.trace (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁))
        = Matrix.trace (A * S₁) := (h₁.trace_geometricMean_ringInverse_mul (T := S₂)).symm
    _ = Matrix.trace (S₁ * A) := Matrix.trace_mul_comm A S₁
    _ = Matrix.trace (A⁻¹ * S₂) := by rw [hinv_eq]
    _ = Matrix.trace (TauCeti.geometricMean (Ring.inverse S₂) S₁ * S₂) := by
          rw [h₁.inv_geometricMean_ringInverse h₂]
    _ = Matrix.trace (CFC.sqrt (CFC.sqrt S₂ * S₁ * CFC.sqrt S₂)) :=
          h₂.trace_geometricMean_ringInverse_mul (T := S₁)

/-- Helper: `CFC.sqrt S₁ * S₂ * CFC.sqrt S₁` is positive semidefinite whenever `S₂` is. -/
private lemma posSemidef_sqrt_mul_mul_sqrt [Fintype ι] (S₁ : Matrix ι ι ℝ) {S₂ : Matrix ι ι ℝ}
    (h₂ : S₂.PosSemidef) :
    let _ := Classical.decEq ι
    (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).PosSemidef := by
  classical
  have hsq : (CFC.sqrt S₁).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)).isHermitian
  simpa only [hsq.eq] using h₂.mul_mul_conjTranspose_same (CFC.sqrt S₁)

end BuresHelpers

section BuresWasserstein

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Bures–Wasserstein squared distance** between mean–covariance pairs `(m₁, S₁)` and
`(m₂, S₂)`:
`‖m₁ - m₂‖² + tr(S₁ + S₂ - 2 (S₁^{1/2} S₂ S₁^{1/2})^{1/2})`. -/
def buresWasserstein2Sq (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  ‖m₁ - m₂‖ ^ 2 + Matrix.trace (S₁ + S₂ - 2 • CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁))

/-- Definitional unfolding of `buresWasserstein2Sq`. -/
theorem buresWasserstein2Sq_def (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    buresWasserstein2Sq m₁ m₂ S₁ S₂ =
      ‖m₁ - m₂‖ ^ 2 + Matrix.trace (S₁ + S₂ - 2 • CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) := by
  rfl

/-- `buresWasserstein2Sq` coincides with `TauCeti.gaussianWassersteinSq`. -/
theorem buresWasserstein2Sq_eq_gaussianWassersteinSq
    (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    buresWasserstein2Sq m₁ m₂ S₁ S₂ = TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  rw [buresWasserstein2Sq_def, TauCeti.gaussianWassersteinSq_def,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, two_smul]
  ring

/-- Helper: continuity along `ε → 0⁺` of the perturbed Bures square-root trace. -/
private lemma tendsto_trace_bures_sqrt_add_eps {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    Tendsto
      (fun ε : ℝ ↦ Matrix.trace (CFC.sqrt
        (CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)) * (S₂ + ε • (1 : Matrix ι ι ℝ)) *
          CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Matrix.trace (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)))) := by
  have h1_lim : Tendsto (fun ε : ℝ ↦ S₁ + ε • (1 : Matrix ι ι ℝ)) (𝓝[>] 0) (𝓝 S₁) := by
    have hcont : Continuous (fun ε : ℝ ↦ S₁ + ε • (1 : Matrix ι ι ℝ)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2_lim : Tendsto (fun ε : ℝ ↦ S₂ + ε • (1 : Matrix ι ι ℝ)) (𝓝[>] 0) (𝓝 S₂) := by
    have hcont : Continuous (fun ε : ℝ ↦ S₂ + ε • (1 : Matrix ι ι ℝ)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₁ + ε • (1 : Matrix ι ι ℝ)) ∈ {M : Matrix ι ι ℝ | M.PosSemidef} :=
    eventually_nhdsWithin_of_forall fun ε hε ↦ (posDef_add_smul_one h₁ hε).posSemidef
  have hsq1_lim : Tendsto (fun ε : ℝ ↦ CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)))
      (𝓝[>] 0) (𝓝 (CFC.sqrt S₁)) :=
    (Matrix.continuousOn_cfc_sqrt S₁ h₁).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_lim h1_mem)
  have hprod_lim : Tendsto
      (fun ε : ℝ ↦ CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)) * (S₂ + ε • (1 : Matrix ι ι ℝ)) *
        CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)))
      (𝓝[>] 0) (𝓝 (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) :=
    (hsq1_lim.mul h2_lim).mul hsq1_lim
  have hprod_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)) * (S₂ + ε • (1 : Matrix ι ι ℝ)) *
        CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)) ∈ {M : Matrix ι ι ℝ | M.PosSemidef} :=
    eventually_nhdsWithin_of_forall fun ε hε ↦
      posSemidef_sqrt_mul_mul_sqrt (S₁ + ε • (1 : Matrix ι ι ℝ))
        (posDef_add_smul_one h₂ hε).posSemidef
  have houter_lim : Tendsto
      (fun ε : ℝ ↦ CFC.sqrt (CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)) *
        (S₂ + ε • (1 : Matrix ι ι ℝ)) * CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ))))
      (𝓝[>] 0) (𝓝 (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁))) :=
    (Matrix.continuousOn_cfc_sqrt _ (posSemidef_sqrt_mul_mul_sqrt S₁ h₂)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprod_lim hprod_mem)
  have htr_cont : Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) := by
    unfold Matrix.trace Matrix.diag
    fun_prop
  exact (htr_cont.tendsto _).comp houter_lim

/-- `buresWasserstein2Sq m m S S = 0` for every positive-semidefinite matrix `S`. -/
@[simp]
theorem buresWasserstein2Sq_self (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    buresWasserstein2Sq m m S S = 0 := by
  have hsq_nonneg : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS
  have hmul : CFC.sqrt S * S * CFC.sqrt S = S * S := by
    have h1 : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hsq_nonneg
    calc
      CFC.sqrt S * S * CFC.sqrt S = CFC.sqrt S * (CFC.sqrt S * CFC.sqrt S) * CFC.sqrt S := by
        rw [h1]
      _ = (CFC.sqrt S * CFC.sqrt S) * (CFC.sqrt S * CFC.sqrt S) := by simp only [Matrix.mul_assoc]
      _ = S * S := by rw [h1]
  have hsqrt_sq : CFC.sqrt (S * S) = S := CFC.sqrt_mul_self S hsq_nonneg
  rw [buresWasserstein2Sq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, hmul, hsqrt_sq]
  have : S + S - 2 • S = 0 := by module
  rw [this, Matrix.trace_zero]

/-- Symmetry of `buresWasserstein2Sq` for all positive-semidefinite matrices `S₁, S₂`. -/
theorem buresWasserstein2Sq_comm (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    buresWasserstein2Sq m₁ m₂ S₁ S₂ = buresWasserstein2Sq m₂ m₁ S₂ S₁ := by
  have htr : Matrix.trace (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) =
      Matrix.trace (CFC.sqrt (CFC.sqrt S₂ * S₁ * CFC.sqrt S₂)) := by
    have hl₁ := tendsto_trace_bures_sqrt_add_eps h₁ h₂
    have hl₂ := tendsto_trace_bures_sqrt_add_eps h₂ h₁
    have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Matrix.trace (CFC.sqrt (CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)) *
          (S₂ + ε • (1 : Matrix ι ι ℝ)) * CFC.sqrt (S₁ + ε • (1 : Matrix ι ι ℝ)))) =
        Matrix.trace (CFC.sqrt (CFC.sqrt (S₂ + ε • (1 : Matrix ι ι ℝ)) *
          (S₁ + ε • (1 : Matrix ι ι ℝ)) * CFC.sqrt (S₂ + ε • (1 : Matrix ι ι ℝ)))) :=
      eventually_nhdsWithin_of_forall fun ε hε ↦
        trace_bures_sqrt_comm_posDef (posDef_add_smul_one h₁ hε) (posDef_add_smul_one h₂ hε)
    exact tendsto_nhds_unique (hl₁.congr' heq) hl₂
  rw [buresWasserstein2Sq_eq_gaussianWassersteinSq, buresWasserstein2Sq_eq_gaussianWassersteinSq,
    TauCeti.gaussianWassersteinSq_def, TauCeti.gaussianWassersteinSq_def, norm_sub_rev, htr]
  ring

/-- Helper: positive-definite quadratic-form inequality
`2 ⟪u, v⟫ ≤ ⟪A u, u⟫ + ⟪A⁻¹ v, v⟫` for any positive-definite real matrix `A`. -/
private lemma two_mul_inner_le_quad_add_inv {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ ι) :
    2 * ⟪u, v⟫ ≤ ⟪A.toEuclideanLin u, u⟫ + ⟪A⁻¹.toEuclideanLin v, v⟫ := by
  set S : Matrix ι ι ℝ := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
  have hS_unit : IsUnit S.det := by
    have hdet : S.det * S.det = A.det := by rw [← Matrix.det_mul, hSS]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      hA.det_pos.ne' (by rw [← hdet, h0, zero_mul])
  have hSinv_herm : S⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
  have hSinv_psd : S⁻¹.PosSemidef := by
    have heq : S⁻¹ = S⁻¹ * S * S⁻¹.conjTranspose := by
      rw [hSinv_herm.eq, Matrix.nonsing_inv_mul S hS_unit, one_mul]
    rw [heq]
    exact hS_psd.mul_mul_conjTranspose_same S⁻¹
  have hSinv_mul : S⁻¹ * S⁻¹ = A⁻¹ := by
    rw [← Matrix.mul_inv_rev, hSS]
  have hS_sym : S.toEuclideanLin.IsSymmetric :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS_psd).isSymmetric
  have hSinv_sym : S⁻¹.toEuclideanLin.IsSymmetric :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hSinv_psd).isSymmetric
  have h0 : 0 ≤ ‖S.toEuclideanLin u - S⁻¹.toEuclideanLin v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h0
  have h1 : ‖S.toEuclideanLin u‖ ^ 2 = ⟪A.toEuclideanLin u, u⟫ := by
    rw [← real_inner_self_eq_norm_sq, hS_sym u (S.toEuclideanLin u)]
    have hcomp : S.toEuclideanLin (S.toEuclideanLin u) = A.toEuclideanLin u := by
      rw [← hSS, Matrix.toLpLin_mul]
      rfl
    rw [hcomp, real_inner_comm]
  have h2 : ‖S⁻¹.toEuclideanLin v‖ ^ 2 = ⟪A⁻¹.toEuclideanLin v, v⟫ := by
    rw [← real_inner_self_eq_norm_sq, hSinv_sym v (S⁻¹.toEuclideanLin v)]
    have hcomp : S⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin v) = A⁻¹.toEuclideanLin v := by
      rw [← hSinv_mul, Matrix.toLpLin_mul]
      rfl
    rw [hcomp, real_inner_comm]
  have h3 : ⟪S.toEuclideanLin u, S⁻¹.toEuclideanLin v⟫ = ⟪u, v⟫ := by
    rw [hS_sym u (S⁻¹.toEuclideanLin v)]
    have hcomp : S.toEuclideanLin (S⁻¹.toEuclideanLin v) = v := by
      have hm : (S * S⁻¹).toEuclideanLin v = S.toEuclideanLin (S⁻¹.toEuclideanLin v) := by
        rw [Matrix.toLpLin_mul]
        rfl
      rw [← hm, Matrix.mul_nonsing_inv S hS_unit, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hcomp]
  linarith

/-- Helper: integrability of `⟪B (x - m), x - m⟫` under a finite-second-moment measure. -/
private lemma integrable_inner_toEuclideanLin_sub {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (B : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ ⟪B.toEuclideanLin (x - m), x - m⟫) μ :=
  (hμ.sub (memLp_const m)).integrable_inner_toEuclideanLin B

/-- **Gelbrich's global lower bound (1990) over all probability couplings with matching means and
covariances:** for any probability measures `μ, ν` on `ℝ^ι` with finite second moments and ANY
probability coupling `γ` of `(μ, ν)`,
`buresWasserstein2Sq (𝔼 μ) (𝔼 ν) (Cov μ) (Cov ν) ≤ ∫ ‖x - y‖² dγ(x, y)`. -/
theorem buresWasserstein2Sq_le_integral_norm_sub_sq
    {μ ν : Measure (EuclideanSpace ℝ ι)} (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : IsProbCoupling γ μ ν) :
    buresWasserstein2Sq (∫ x, x ∂μ) (∫ y, y ∂ν) (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) ≤
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
  have : IsProbabilityMeasure μ := hγ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  set m₁ : EuclideanSpace ℝ ι := ∫ x, x ∂μ
  set m₂ : EuclideanSpace ℝ ι := ∫ y, y ∂ν
  set C₁ : Matrix ι ι ℝ := TauCeti.covMatrix μ
  set C₂ : Matrix ι ι ℝ := TauCeti.covMatrix ν
  have hC₁ : C₁.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ
  have hC₂ : C₂.PosSemidef := TauCeti.posSemidef_covMatrix ν hν
  have hμ1 : Integrable id μ := hμ.integrable one_le_two
  have hν1 : Integrable id ν := hν.integrable one_le_two
  have hfst_L2 : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - m₁) 2 γ := by
    have h1 : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1) 2 γ :=
      hμ.comp_measurePreserving hγ.isCoupling.measurePreserving_fst
    exact h1.sub (memLp_const m₁)
  have hsnd_L2 : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2 - m₂) 2 γ := by
    have h2 : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2) 2 γ :=
      hν.comp_measurePreserving hγ.isCoupling.measurePreserving_snd
    exact h2.sub (memLp_const m₂)
  have hcross_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ⟪z.1 - m₁, z.2 - m₂⟫) γ :=
    hfst_L2.integrable_inner hsnd_L2
  have hsq1_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖z.1 - m₁‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hfst_L2.aestronglyMeasurable).mp hfst_L2
  have hsq2_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖z.2 - m₂‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hsnd_L2.aestronglyMeasurable).mp hsnd_L2
  -- Step 1: exact moment expansion of `∫ ‖z.1 - z.2‖² ∂γ`.
  have hexpand : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
      ‖m₁ - m₂‖ ^ 2 + Matrix.trace C₁ + Matrix.trace C₂ -
        2 * ∫ z, ⟪z.1 - m₁, z.2 - m₂⟫ ∂γ := by
    have hpt : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖z.1 - z.2‖ ^ 2 =
          ‖m₁ - m₂‖ ^ 2 + 2 * ⟪m₁ - m₂, z.1 - m₁⟫ - 2 * ⟪m₁ - m₂, z.2 - m₂⟫ +
            ‖z.1 - m₁‖ ^ 2 + ‖z.2 - m₂‖ ^ 2 - 2 * ⟪z.1 - m₁, z.2 - m₂⟫ := fun z ↦ by
      have hdecomp : z.1 - z.2 = (m₁ - m₂) + ((z.1 - m₁) - (z.2 - m₂)) := by abel
      rw [hdecomp, norm_add_sq_real, norm_sub_sq_real (z.1 - m₁) (z.2 - m₂), inner_sub_right]
      ring
    have hint_lin1 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        2 * ⟪m₁ - m₂, z.1 - m₁⟫) γ :=
      ((memLp_const (m₁ - m₂)).integrable_inner hfst_L2).const_mul 2
    have hint_lin2 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        2 * ⟪m₁ - m₂, z.2 - m₂⟫) γ :=
      ((memLp_const (m₁ - m₂)).integrable_inner hsnd_L2).const_mul 2
    have hzero1 : ∫ z, ⟪m₁ - m₂, z.1 - m₁⟫ ∂γ = 0 := by
      have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ ⟪m₁ - m₂, x - m₁⟫) μ :=
        (continuous_const.inner (continuous_id.sub continuous_const)).aestronglyMeasurable
      have hμ1' : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) μ := hμ1
      have hsub1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ x - m₁) μ :=
        hμ1'.sub (integrable_const m₁)
      rw [hγ.integral_comp_fst hm, integral_inner hsub1,
        integral_sub hμ1' (integrable_const m₁), integral_const, probReal_univ, one_smul]
      change ⟪m₁ - m₂, m₁ - m₁⟫ = 0
      simp
    have hzero2 : ∫ z, ⟪m₁ - m₂, z.2 - m₂⟫ ∂γ = 0 := by
      have hm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ ι ↦ ⟪m₁ - m₂, y - m₂⟫) ν :=
        (continuous_const.inner (continuous_id.sub continuous_const)).aestronglyMeasurable
      have hν1' : Integrable (fun y : EuclideanSpace ℝ ι ↦ y) ν := hν1
      have hsub2 : Integrable (fun y : EuclideanSpace ℝ ι ↦ y - m₂) ν :=
        hν1'.sub (integrable_const m₂)
      rw [hγ.integral_comp_snd hm, integral_inner hsub2,
        integral_sub hν1' (integrable_const m₂), integral_const, probReal_univ, one_smul]
      change ⟪m₁ - m₂, m₂ - m₂⟫ = 0
      simp
    have htr1 : ∫ z, ‖z.1 - m₁‖ ^ 2 ∂γ = Matrix.trace C₁ := by
      have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ ‖x - m₁‖ ^ 2) μ :=
        ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
      rw [hγ.integral_comp_fst hm,
        TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix μ hμ m₁]
      simp [m₁, C₁]
    have htr2 : ∫ z, ‖z.2 - m₂‖ ^ 2 ∂γ = Matrix.trace C₂ := by
      have hm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ ι ↦ ‖y - m₂‖ ^ 2) ν :=
        ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
      rw [hγ.integral_comp_snd hm,
        TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix ν hν m₂]
      simp [m₂, C₂]
    simp_rw [hpt]
    have hi1 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖m₁ - m₂‖ ^ 2 + 2 * ⟪m₁ - m₂, z.1 - m₁⟫) γ :=
      (integrable_const _).add hint_lin1
    have hi2 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖m₁ - m₂‖ ^ 2 + 2 * ⟪m₁ - m₂, z.1 - m₁⟫ - 2 * ⟪m₁ - m₂, z.2 - m₂⟫) γ :=
      hi1.sub hint_lin2
    have hi3 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖m₁ - m₂‖ ^ 2 + 2 * ⟪m₁ - m₂, z.1 - m₁⟫ - 2 * ⟪m₁ - m₂, z.2 - m₂⟫ + ‖z.1 - m₁‖ ^ 2) γ :=
      hi2.add hsq1_int
    have hi4 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖m₁ - m₂‖ ^ 2 + 2 * ⟪m₁ - m₂, z.1 - m₁⟫ - 2 * ⟪m₁ - m₂, z.2 - m₂⟫ + ‖z.1 - m₁‖ ^ 2 +
          ‖z.2 - m₂‖ ^ 2) γ :=
      hi3.add hsq2_int
    rw [integral_sub hi4 (hcross_int.const_mul 2), integral_add hi3 hsq2_int,
      integral_add hi2 hsq1_int, integral_sub hi1 hint_lin2,
      integral_add (integrable_const _) hint_lin1, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hzero1, hzero2, htr1, htr2]
    ring
  -- Step 2: upper-bound `∫ ⟪z.1 - m₁, z.2 - m₂⟫ ∂γ` via `A_ε = geometricMean (C₁+εI)⁻¹ (C₂+εI)`.
  have hcross_le : ∫ z, ⟪z.1 - m₁, z.2 - m₂⟫ ∂γ ≤
      Matrix.trace (CFC.sqrt (CFC.sqrt C₁ * C₂ * CFC.sqrt C₁)) := by
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        ∫ z, ⟪z.1 - m₁, z.2 - m₂⟫ ∂γ ≤
          Matrix.trace (CFC.sqrt
            (CFC.sqrt (C₁ + ε • (1 : Matrix ι ι ℝ)) * (C₂ + ε • (1 : Matrix ι ι ℝ)) *
              CFC.sqrt (C₁ + ε • (1 : Matrix ι ι ℝ)))) := by
      intro ε hε
      set S₁ : Matrix ι ι ℝ := C₁ + ε • (1 : Matrix ι ι ℝ)
      set S₂ : Matrix ι ι ℝ := C₂ + ε • (1 : Matrix ι ι ℝ)
      have hS₁ : S₁.PosDef := posDef_add_smul_one hC₁ hε
      have hS₂ : S₂.PosDef := posDef_add_smul_one hC₂ hε
      set A : Matrix ι ι ℝ := TauCeti.geometricMean (Ring.inverse S₁) S₂
      have hA : A.PosDef := hS₁.posDef_geometricMean_ringInverse hS₂
      have hAinv : A⁻¹.PosDef := hA.inv
      have hq1_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ⟪A.toEuclideanLin (z.1 - m₁), z.1 - m₁⟫) γ :=
        hγ.isCoupling.integrable_comp_fst (integrable_inner_toEuclideanLin_sub hμ A m₁)
      have hq2_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ⟪A⁻¹.toEuclideanLin (z.2 - m₂), z.2 - m₂⟫) γ :=
        hγ.isCoupling.integrable_comp_snd (integrable_inner_toEuclideanLin_sub hν A⁻¹ m₂)
      have hint_le : ∫ z, 2 * ⟪z.1 - m₁, z.2 - m₂⟫ ∂γ ≤
          ∫ z, (⟪A.toEuclideanLin (z.1 - m₁), z.1 - m₁⟫ +
            ⟪A⁻¹.toEuclideanLin (z.2 - m₂), z.2 - m₂⟫) ∂γ :=
        integral_mono (hcross_int.const_mul 2) (hq1_int.add hq2_int) fun z ↦
          two_mul_inner_le_quad_add_inv hA (z.1 - m₁) (z.2 - m₂)
      rw [integral_const_mul, integral_add hq1_int hq2_int] at hint_le
      have htrA : ∫ z, ⟪A.toEuclideanLin (z.1 - m₁), z.1 - m₁⟫ ∂γ = Matrix.trace (A * C₁) := by
        rw [hγ.integral_comp_fst
          (integrable_inner_toEuclideanLin_sub hμ A m₁).aestronglyMeasurable]
        exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ hμ A
      have htrAinv : ∫ z, ⟪A⁻¹.toEuclideanLin (z.2 - m₂), z.2 - m₂⟫ ∂γ =
          Matrix.trace (A⁻¹ * C₂) := by
        rw [hγ.integral_comp_snd
          (integrable_inner_toEuclideanLin_sub hν A⁻¹ m₂).aestronglyMeasurable]
        exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix ν hν A⁻¹
      have hle1 : Matrix.trace (A * C₁) ≤ Matrix.trace (A * S₁) := by
        have : A * S₁ = A * C₁ + ε • A := by simp [S₁, mul_add]
        rw [this, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        linarith [mul_nonneg hε.le hA.posSemidef.trace_nonneg]
      have hle2 : Matrix.trace (A⁻¹ * C₂) ≤ Matrix.trace (A⁻¹ * S₂) := by
        have : A⁻¹ * S₂ = A⁻¹ * C₂ + ε • A⁻¹ := by simp [S₂, mul_add]
        rw [this, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        linarith [mul_nonneg hε.le hAinv.posSemidef.trace_nonneg]
      have heq1 : Matrix.trace (A * S₁) =
          Matrix.trace (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) :=
        hS₁.trace_geometricMean_ringInverse_mul (T := S₂)
      have heq2 : Matrix.trace (A⁻¹ * S₂) =
          Matrix.trace (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) := by
        rw [hS₁.inv_geometricMean_ringInverse hS₂,
          hS₂.trace_geometricMean_ringInverse_mul (T := S₁),
          trace_bures_sqrt_comm_posDef hS₂ hS₁]
      linarith
    exact ge_of_tendsto (tendsto_trace_bures_sqrt_add_eps hC₁ hC₂)
      (eventually_nhdsWithin_of_forall hfor_eps)
  rw [buresWasserstein2Sq_eq_gaussianWassersteinSq, TauCeti.gaussianWassersteinSq_def, hexpand]
  linarith

/-- Nonnegativity of `buresWasserstein2Sq` for arbitrary positive-semidefinite covariances
`S₁, S₂`. -/
theorem buresWasserstein2Sq_nonneg (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    0 ≤ buresWasserstein2Sq m₁ m₂ S₁ S₂ := by
  have htr_lim := tendsto_trace_bures_sqrt_add_eps h₁ h₂
  have htr1 : Tendsto (fun ε : ℝ ↦ Matrix.trace (S₁ + ε • (1 : Matrix ι ι ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.trace S₁)) := by
    have hcont : Continuous (fun ε : ℝ ↦ Matrix.trace (S₁ + ε • (1 : Matrix ι ι ℝ))) := by
      unfold Matrix.trace Matrix.diag
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htr2 : Tendsto (fun ε : ℝ ↦ Matrix.trace (S₂ + ε • (1 : Matrix ι ι ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.trace S₂)) := by
    have hcont : Continuous (fun ε : ℝ ↦ Matrix.trace (S₂ + ε • (1 : Matrix ι ι ℝ))) := by
      unfold Matrix.trace Matrix.diag
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hbw_lim : Tendsto
      (fun ε : ℝ ↦ buresWasserstein2Sq m₁ m₂
        (S₁ + ε • (1 : Matrix ι ι ℝ)) (S₂ + ε • (1 : Matrix ι ι ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (buresWasserstein2Sq m₁ m₂ S₁ S₂)) := by
    simp_rw [buresWasserstein2Sq_eq_gaussianWassersteinSq, TauCeti.gaussianWassersteinSq_def]
    exact ((tendsto_const_nhds.add htr1).add htr2).sub (htr_lim.const_mul 2)
  refine ge_of_tendsto hbw_lim (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  rw [buresWasserstein2Sq_eq_gaussianWassersteinSq]
  exact TauCeti.gaussianWassersteinSq_nonneg (posDef_add_smul_one h₁ hε)
    (posDef_add_smul_one h₂ hε).posSemidef m₁ m₂

/-- Gelbrich's lower bound in terms of `TauCeti.wassersteinEDist 2`: for any probability measures
`μ, ν` on `ℝ^ι` with finite second moments, `buresWasserstein2Sq ≤ W_2(μ, ν)²`. -/
theorem buresWasserstein2Sq_le_wassersteinEDist_two_sq
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ENNReal.ofReal
      (buresWasserstein2Sq (∫ x, x ∂μ) (∫ y, y ∂ν) (TauCeti.covMatrix μ) (TauCeti.covMatrix ν)) ≤
      TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
  rw [← ENNReal.toReal_ofNat 2,
    TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top]
  refine TauCeti.le_transportCost fun γ hγ ↦ ?_
  have hprob : IsProbCoupling γ μ ν := isProbCoupling_of_isCoupling hγ
  have hsub : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2) 2 γ :=
    (hμ.comp_measurePreserving hγ.measurePreserving_fst).sub
      (hν.comp_measurePreserving hγ.measurePreserving_snd)
  have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂γ =
      ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.toReal_ofNat, edist_dist, dist_eq_norm, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hlint]
  exact ENNReal.ofReal_le_ofReal (buresWasserstein2Sq_le_integral_norm_sub_sq hμ hν hprob)

/-- Exact closed-form Gaussian `W_2²` identity in real-valued form:
`W_2(𝒩(m₁, S₁), 𝒩(m₂, S₂))² = buresWasserstein2Sq m₁ m₂ S₁ S₂`. -/
theorem wassersteinEDist_two_multivariateGaussian_sq_eq_buresWasserstein2Sq
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    (TauCeti.wassersteinEDist 2
      (ProbabilityTheory.multivariateGaussian m₁ S₁)
      (ProbabilityTheory.multivariateGaussian m₂ S₂)).toReal ^ 2 =
      buresWasserstein2Sq m₁ m₂ S₁ S₂ := by
  rw [TauCeti.wassersteinEDist_two_multivariateGaussian hS₁ hS₂ m₁ m₂,
    buresWasserstein2Sq_eq_gaussianWassersteinSq,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (TauCeti.gaussianWassersteinSq_nonneg hS₁ hS₂ m₁ m₂)]

/-- **Global optimality of the Bures–Wasserstein formula over all couplings with matching first
and second moments.** When `S₁` is positive definite and `S₂` is positive semidefinite,
`buresWasserstein2Sq m₁ m₂ S₁ S₂` is the exact minimum of `∫ ‖x - y‖² dγ` over all pairs of
finite-second-moment probability measures `(μ, ν)` with means `(m₁, m₂)` and covariances
`(S₁, S₂)` and all probability couplings `γ` of `(μ, ν)`, achieved by the optimal affine
Gaussian coupling. -/
theorem buresWasserstein2Sq_isLeast_matching_moments
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    IsLeast
      {r : ℝ | ∃ (μ ν : Measure (EuclideanSpace ℝ ι))
        (γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)),
          IsProbCoupling γ μ ν ∧ MemLp id 2 μ ∧ MemLp id 2 ν ∧
          ∫ x, x ∂μ = m₁ ∧ ∫ y, y ∂ν = m₂ ∧
          TauCeti.covMatrix μ = S₁ ∧ TauCeti.covMatrix ν = S₂ ∧
          ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ = r}
      (buresWasserstein2Sq m₁ m₂ S₁ S₂) := by
  refine ⟨?_, ?_⟩
  · let μ := ProbabilityTheory.multivariateGaussian m₁ S₁
    let ν := ProbabilityTheory.multivariateGaussian m₂ S₂
    let T := TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂
    have hT : Measurable T := TauCeti.Probability.measurable_affineGeometricMean S₁ S₂ m₁ m₂
    have hmap : μ.map T = ν :=
      TauCeti.Probability.map_affineGeometricMean_multivariateGaussian m₁ m₂ hS₁ hS₂
    have hγ : IsProbCoupling (pushforwardCoupling μ T) μ ν :=
      isProbCoupling_pushforwardCoupling hT.aemeasurable hmap
    have hf : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)
        (pushforwardCoupling μ T) :=
      ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
    refine ⟨μ, ν, pushforwardCoupling μ T, hγ, IsGaussian.memLp_two_id, IsGaussian.memLp_two_id,
      ProbabilityTheory.integral_id_multivariateGaussian,
      ProbabilityTheory.integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian m₁ hS₁.posSemidef,
      TauCeti.Probability.covMatrix_multivariateGaussian m₂ hS₂, ?_⟩
    rw [integral_pushforwardCoupling hT.aemeasurable hf,
      TauCeti.Probability.integral_norm_sub_affineGeometricMean_sq hS₁ hS₂ m₁ m₂,
      buresWasserstein2Sq_eq_gaussianWassersteinSq]
  · rintro r ⟨μ, ν, γ, hγ, hμ, hν, hm₁, hm₂, hC₁, hC₂, rfl⟩
    have hle := buresWasserstein2Sq_le_integral_norm_sub_sq hμ hν hγ
    rwa [hm₁, hm₂, hC₁, hC₂] at hle

end BuresWasserstein

/-! ### 5. Bobkov–Götze Equivalence for Talagrand `T₁(σ²)` -/

section BobkovGotzeT1

/-- A probability measure `μ` on a metric measurable space `E` satisfies the **Marton–Talagrand
`T₁(σ²)` transportation-cost inequality** if for every probability measure `ν` with finite
relative entropy `klDiv ν μ ≠ ⊤`, `W_1(ν, μ) < ⊤` and
`W_1(ν, μ) ≤ √(2 σ² KL(ν ‖ μ))`. -/
def SatisfiesTalagrandT1 {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (σSq : ℝ) : Prop :=
  ∀ (ν : Measure E) [IsProbabilityMeasure ν], klDiv ν μ ≠ ⊤ →
    TauCeti.wassersteinEDist 1 ν μ ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 1 ν μ).toReal ≤ Real.sqrt (2 * σSq * (klDiv ν μ).toReal)

/-- Definitional unfolding of `SatisfiesTalagrandT1`. -/
theorem satisfiesTalagrandT1_def {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (σSq : ℝ) :
    SatisfiesTalagrandT1 μ σSq =
      (∀ (ν : Measure E) [IsProbabilityMeasure ν], klDiv ν μ ≠ ⊤ →
        TauCeti.wassersteinEDist 1 ν μ ≠ ⊤ ∧
          (TauCeti.wassersteinEDist 1 ν μ).toReal ≤
            Real.sqrt (2 * σSq * (klDiv ν μ).toReal)) := by
  rfl

/-- Characterization of `SatisfiesTalagrandT1`. -/
@[simp, grind =]
theorem satisfiesTalagrandT1_iff {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {μ : Measure E} {σSq : ℝ} :
    SatisfiesTalagrandT1 μ σSq ↔
      ∀ (ν : Measure E) [IsProbabilityMeasure ν], klDiv ν μ ≠ ⊤ →
        TauCeti.wassersteinEDist 1 ν μ ≠ ⊤ ∧
          (TauCeti.wassersteinEDist 1 ν μ).toReal ≤
            Real.sqrt (2 * σSq * (klDiv ν μ).toReal) := by
  rfl

/-- Extended-real quadratic characterization of `SatisfiesTalagrandT1` for `σSq > 0`:
`W_1(ν, μ)^2 ≤ 2 σ² KL(ν ‖ μ)` for every probability measure `ν`. -/
theorem satisfiesTalagrandT1_iff_ennreal {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {μ : Measure E} {σSq : ℝ} (hσSq : 0 < σSq) :
    SatisfiesTalagrandT1 μ σSq ↔
      ∀ (ν : Measure E) [IsProbabilityMeasure ν],
        TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ ENNReal.ofReal (2 * σSq) * klDiv ν μ := by
  constructor
  · intro hT1 ν _
    by_cases hkl : klDiv ν μ = ⊤
    · rw [hkl, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact le_top
    · obtain ⟨hW_ne, hle⟩ := hT1 ν hkl
      have hsq : (TauCeti.wassersteinEDist 1 ν μ).toReal ^ 2 ≤
          2 * σSq * (klDiv ν μ).toReal := by
        calc
          (TauCeti.wassersteinEDist 1 ν μ).toReal ^ 2
              ≤ Real.sqrt (2 * σSq * (klDiv ν μ).toReal) ^ 2 :=
                sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * σSq * (klDiv ν μ).toReal),
                  ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 ν μ)]) hle
          _ = 2 * σSq * (klDiv ν μ).toReal :=
                Real.sq_sqrt (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      rw [← ENNReal.ofReal_toReal hW_ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_toReal hkl, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsq
  · intro h ν _ hkl
    have hineq := h ν
    have hrhs_ne : ENNReal.ofReal (2 * σSq) * klDiv ν μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl
    have hW_sq_ne : TauCeti.wassersteinEDist 1 ν μ ^ 2 ≠ ⊤ := ne_top_of_le_ne_top hrhs_ne hineq
    have hW_ne : TauCeti.wassersteinEDist 1 ν μ ≠ ⊤ := fun htop ↦ hW_sq_ne (by simp [htop])
    refine ⟨hW_ne, Real.le_sqrt_of_sq_le ?_⟩
    have htr := ENNReal.toReal_mono hrhs_ne hineq
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * σSq)] using htr

/-- A probability measure `μ` on a pseudometric measurable space `E` satisfies the **Lipschitz
sub-Gaussian MGF bound** with variance parameter `σSq` if every `1`-Lipschitz function `f : E → ℝ`
has centered moment-generating function bounded by `exp(σSq * t^2 / 2)` for all `t : ℝ`. -/
def HasLipschitzSubgaussianMGF {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (σSq : ℝ) : Prop :=
  ∀ (f : E → ℝ), LipschitzWith 1 f → ∀ t : ℝ,
    Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂μ))) μ ∧
      ∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ ≤ Real.exp (σSq * t ^ 2 / 2)

/-- Definitional unfolding of `HasLipschitzSubgaussianMGF`. -/
theorem hasLipschitzSubgaussianMGF_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (σSq : ℝ) :
    HasLipschitzSubgaussianMGF μ σSq =
      (∀ (f : E → ℝ), LipschitzWith 1 f → ∀ t : ℝ,
        Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂μ))) μ ∧
          ∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ ≤ Real.exp (σSq * t ^ 2 / 2)) := by
  rfl

/-- Characterization of `HasLipschitzSubgaussianMGF`. -/
@[simp, grind =]
theorem hasLipschitzSubgaussianMGF_iff {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {μ : Measure E} {σSq : ℝ} :
    HasLipschitzSubgaussianMGF μ σSq ↔
      ∀ (f : E → ℝ), LipschitzWith 1 f → ∀ t : ℝ,
        Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂μ))) μ ∧
          ∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ ≤ Real.exp (σSq * t ^ 2 / 2) := by
  rfl

/-- Bridge between `HasLipschitzSubgaussianMGF μ c` and Mathlib's
`ProbabilityTheory.HasSubgaussianMGF` for nonnegative variance proxy `c : ℝ≥0`. -/
theorem hasLipschitzSubgaussianMGF_iff_hasSubgaussianMGF {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {μ : Measure E} (c : ℝ≥0) :
    HasLipschitzSubgaussianMGF μ (c : ℝ) ↔
      ∀ (f : E → ℝ), LipschitzWith 1 f →
        ProbabilityTheory.HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) c μ := by
  constructor
  · intro h f hf
    refine ⟨fun t ↦ (h f hf t).1, fun t ↦ ?_⟩
    simpa only [ProbabilityTheory.mgf] using (h f hf t).2
  · intro h f hf t
    exact ⟨(h f hf).integrable_exp_mul t, by
      simpa only [ProbabilityTheory.mgf] using (h f hf).mgf_le t⟩

/-- Helper: integral of a strictly positive integrable exponential against a probability measure
is strictly positive. -/
private lemma integral_exp_pos_prob {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {g : E → ℝ} (hg : Integrable (fun x ↦ Real.exp (g x)) μ) :
    0 < ∫ x, Real.exp (g x) ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Ne.symm fun hzero ↦ ?_)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hg).mp hzero
  have hfalse : ∀ᵐ x ∂μ, False := hae.mono fun x hx ↦ (Real.exp_pos _).ne' hx
  rw [ae_iff] at hfalse
  simp at hfalse

/-- **Bobkov–Götze Theorem:** On a second-countable Borel metric space `E`, a probability measure
`μ` with finite first moment satisfies the Marton–Talagrand `T₁(σ²)` inequality (`σ² > 0`) if and
only if every `1`-Lipschitz function on `E` has sub-Gaussian MGF with variance proxy `σ²`. -/
theorem bobkov_gotze_t1_iff_subgaussian
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    {σSq : ℝ} (hσSq : 0 < σSq) :
    SatisfiesTalagrandT1 μ σSq ↔ HasLipschitzSubgaussianMGF μ σSq := by
  rw [satisfiesTalagrandT1_iff, ← MeasureTheory.bobkov_gotze_sqrt_equiv hμ hσSq]
  constructor
  · intro h f hf t
    have hlip_le1 : MeasureTheory.metricLipSeminorm f ≤ 1 := by
      simpa using MeasureTheory.metricLipSeminorm_le_of_lipschitzWith hf
    have hlip_fin : MeasureTheory.metricLipSeminorm f < ⊤ := hlip_le1.trans_lt ENNReal.one_lt_top
    have hlip_real : (MeasureTheory.metricLipSeminorm f).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hlip_le1
    have hlip_sq : (MeasureTheory.metricLipSeminorm f).toReal ^ 2 ≤ 1 := by
      nlinarith [ENNReal.toReal_nonneg (a := MeasureTheory.metricLipSeminorm f), hlip_real]
    obtain ⟨hint, hlog⟩ := h f hlip_fin t
    refine ⟨hint, ?_⟩
    have hpos : 0 < ∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ := integral_exp_pos_prob hint
    have hle_exp : ∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ ≤
        Real.exp ((σSq * t ^ 2 / 2) * (MeasureTheory.metricLipSeminorm f).toReal ^ 2) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr hlog
    refine hle_exp.trans (Real.exp_le_exp.mpr ?_)
    have hσt : 0 ≤ σSq * t ^ 2 / 2 := by positivity
    nlinarith [hlip_sq, hσt]
  · intro h f hf β
    set L : ℝ := (MeasureTheory.metricLipSeminorm f).toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hL_nn with hL0 | hLpos
    · have hconst : ∀ u v : E, f u = f v := by
        intro u v
        have hle := MeasureTheory.abs_sub_le_toReal_metricLipSeminorm_mul_dist hf u v
        dsimp only [L] at hL0
        rw [← hL0, zero_mul] at hle
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
      have hsub0 : ∀ x : E, f x - ∫ y, f y ∂μ = 0 := fun x ↦ by
        have hfeq : f = fun _ ↦ f x := funext fun y ↦ hconst y x
        conv_rhs => rw [← sub_self (f x)]
        congr 1
        rw [hfeq, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hexp1 : (fun x : E ↦ Real.exp (β * (f x - ∫ y, f y ∂μ))) = fun _ ↦ (1 : ℝ) := by
        funext x; simp [hsub0 x]
      rw [hexp1]
      refine ⟨integrable_const 1, ?_⟩
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.log_one]
      positivity
    · let g : E → ℝ := fun x ↦ L⁻¹ * f x
      have hg_lip : LipschitzWith 1 g := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro u v
        simp only [g, NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hLpos)]
        have hle := MeasureTheory.abs_sub_le_toReal_metricLipSeminorm_mul_dist hf u v
        exact (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hLpos).le).trans_eq (by
          rw [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul])
      have harg : ∀ x : E, (β * L) * (g x - ∫ y, g y ∂μ) = β * (f x - ∫ y, f y ∂μ) := fun x ↦ by
        simp only [g, integral_const_mul]
        field_simp [hLpos.ne']
      obtain ⟨hint_g, hmgf_g⟩ := h g hg_lip (β * L)
      have hint_f : Integrable (fun x ↦ Real.exp (β * (f x - ∫ y, f y ∂μ))) μ := by
        simpa only [harg] using hint_g
      have hmgf_f : ∫ x, Real.exp (β * (f x - ∫ y, f y ∂μ)) ∂μ ≤
          Real.exp ((σSq * β ^ 2 / 2) * L ^ 2) := by
        have heq : σSq * (β * L) ^ 2 / 2 = (σSq * β ^ 2 / 2) * L ^ 2 := by ring
        simpa only [harg, heq] using hmgf_g
      have hpos : 0 < ∫ x, Real.exp (β * (f x - ∫ y, f y ∂μ)) ∂μ := integral_exp_pos_prob hint_f
      exact ⟨hint_f, (Real.log_le_log hpos hmgf_f).trans_eq (Real.log_exp _)⟩

/-- **Bounded-diameter `T₁` inequality (Marton / Bobkov–Götze):** if a Borel probability measure
`μ` on a second-countable metric space is almost surely supported on a set `s` of diameter at most
`D > 0`, then `μ` satisfies `SatisfiesTalagrandT1 μ (D ^ 2 / 4)`. -/
theorem satisfiesTalagrandT1_of_bounded_diameter
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {s : Set E} {D : ℝ} (hD : 0 < D)
    (hs_ae : ∀ᵐ x ∂μ, x ∈ s) (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    SatisfiesTalagrandT1 μ (D ^ 2 / 4) := by
  rw [satisfiesTalagrandT1_iff_ennreal (by positivity)]
  intro ν _
  have hle := MeasureTheory.wassersteinEDist_one_sq_le_of_ae_dist_le hD hs_ae hdiam ν
  have hconst : (2 : ℝ) * (D ^ 2 / 4) = D ^ 2 / 2 := by ring
  simpa only [hconst] using hle

end BobkovGotzeT1

/-! ### 6. Non-Degenerate Witnesses -/

section Witnesses

/-- Concrete non-degenerate `W_1` and Kantorovich–Rubinstein witness on the two-point metric
subspace `{0, 1} ⊂ ℝ`: between `(3/4, 1/4)` and `(1/4, 3/4)`, both `discreteWassersteinP 1` and
`wasserstein1LipDual` equal `1/2`. -/
theorem exists_discreteWasserstein1_twoPoint_witness :
    let S : Finset ℝ := {0, 1}
    ∃ (μ ν : PMF S),
      μ ≠ ν ∧
      discreteWassersteinP 1 μ ν = (1 / 2 : ℝ) ∧
      wasserstein1LipDual μ ν = (1 / 2 : ℝ) := by
  intro S
  have hp1 : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 3]
    rw [← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hq1 : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by rw [add_comm]; exact hp1
  let e0 : S := ⟨0, by simp [S]⟩
  let e1 : S := ⟨1, by simp [S]⟩
  have he01 : e0 ≠ e1 := by
    intro h
    have hval : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at hval
  have huniv : (Finset.univ : Finset S) = {e0, e1} := by
    ext ⟨x, hx⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [e0, e1]
  let μ : PMF S := PMF.ofFintype (fun x : S ↦ if x = e0 then (3 / 4 : ℝ≥0∞) else 1 / 4) (by
    rw [huniv, Finset.sum_pair he01]; simp only [↓reduceIte, he01.symm]; exact hq1)
  let ν : PMF S := PMF.ofFintype (fun x : S ↦ if x = e0 then (1 / 4 : ℝ≥0∞) else 3 / 4) (by
    rw [huniv, Finset.sum_pair he01]; simp only [↓reduceIte, he01.symm]; exact hp1)
  have h14 : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by norm_num
  have h34 : ((3 / 4 : ℝ≥0∞)).toReal = (3 / 4 : ℝ) := by norm_num
  have htv : discreteTVDist μ ν = (1 / 2 : ℝ) := by
    rw [discreteTVDist_def, huniv, Finset.sum_pair he01]
    simp only [μ, ν, PMF.ofFintype_apply, ↓reduceIte, he01.symm, h14, h34]
    norm_num
  have hupper : discreteWassersteinP 1 μ ν ≤ (1 / 2 : ℝ) := by
    have hdiam : ∀ x y : S, dist x y ≤ (1 : ℝ) := fun x y ↦ by
      have hx : x = e0 ∨ x = e1 := by
        have := x.2; simp only [S, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h <;> [left; right] <;> exact Subtype.ext h
      have hy : y = e0 ∨ y = e1 := by
        have := y.2; simp only [S, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h <;> [left; right] <;> exact Subtype.ext h
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [Subtype.dist_eq, e0, e1]
    have hle := discreteWassersteinP_one_le_diam_mul_tvDist zero_le_one hdiam μ ν
    linarith
  have hlower : (1 / 2 : ℝ) ≤ wasserstein1LipDual μ ν := by
    let f : S → ℝ := fun x ↦ 1 - (x : ℝ)
    have hf : LipschitzWith 1 f := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [f, NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq]
      rw [show (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - (y : ℝ)) by ring, abs_neg]
    have hval : ∑ x : S, (μ x).toReal * f x - ∑ x : S, (ν x).toReal * f x = (1 / 2 : ℝ) := by
      rw [huniv, Finset.sum_pair he01, Finset.sum_pair he01]
      simp only [μ, ν, PMF.ofFintype_apply, f, e0, e1, ↓reduceIte, he01.symm, h14, h34]
      norm_num
    rw [← hval]
    exact le_csSup (bddAbove_lipDualSet μ ν) ⟨f, hf, rfl⟩
  have hkr : discreteWassersteinP 1 μ ν = wasserstein1LipDual μ ν :=
    kantorovich_rubinstein_finite μ ν
  have hw1 : discreteWassersteinP 1 μ ν = (1 / 2 : ℝ) := le_antisymm hupper (hkr ▸ hlower)
  have hne : μ ≠ ν := by
    intro h
    have h0 : discreteWassersteinP 1 μ ν = 0 :=
      (discreteWassersteinP_eq_zero_iff zero_lt_one μ ν).mpr h
    linarith
  exact ⟨μ, ν, hne, hw1, hkr.symm.trans hw1⟩

/-- Concrete 2-dimensional non-scalar Bures–Wasserstein witness on `Fin 2`: for means
`m₁ = (1, 0)`, `m₂ = (3, 4)` and diagonal covariances `S₁ = diag(4, 1)`, `S₂ = diag(9, 16)`,
`buresWasserstein2Sq m₁ m₂ S₁ S₂ = ((1 - 3)^2 + (0 - 4)^2) + ((2 - 3)^2 + (1 - 4)^2) = 30`. -/
theorem buresWasserstein2Sq_fin2_witness :
    let m₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let m₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 4]
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(9 : ℝ), 16]
    S₁.PosDef ∧ S₂.PosDef ∧ buresWasserstein2Sq m₁ m₂ S₁ S₂ = 30 := by
  intro m₁ m₂ S₁ S₂
  have h1 : S₁.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h2 : S₂.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  refine ⟨h1, h2, ?_⟩
  have hsqrt : ∀ (d : Fin 2 → ℝ), (∀ i, 0 < d i) →
      CFC.sqrt (Matrix.diagonal d * Matrix.diagonal d) = Matrix.diagonal d := fun d hd ↦
    CFC.sqrt_mul_self _
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posDef_diagonal_iff.mpr hd).posSemidef)
  have hsq1 : CFC.sqrt S₁ = Matrix.diagonal ![(2 : ℝ), 1] := by
    rw [← show Matrix.diagonal ![(2 : ℝ), 1] * Matrix.diagonal ![(2 : ℝ), 1] = S₁ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₁]; norm_num]
    exact hsqrt _ fun i ↦ by fin_cases i <;> norm_num
  have hsq_in : CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) = Matrix.diagonal ![(6 : ℝ), 4] := by
    rw [show CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ =
        Matrix.diagonal ![(6 : ℝ), 4] * Matrix.diagonal ![(6 : ℝ), 4] by
      rw [hsq1]; ext i j; fin_cases i <;> fin_cases j <;> simp [S₂] <;> norm_num]
    exact hsqrt _ fun i ↦ by fin_cases i <;> norm_num
  have hnorm : ‖m₁ - m₂‖ ^ 2 = 20 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [m₁, m₂, Fin.sum_univ_two]; norm_num
  rw [buresWasserstein2Sq_eq_gaussianWassersteinSq, TauCeti.gaussianWassersteinSq_def,
    hnorm, hsq_in]
  simp only [S₁, S₂, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

end Witnesses

end ProbabilityTheory.CouplingToolkit

end
