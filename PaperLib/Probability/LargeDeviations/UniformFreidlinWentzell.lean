module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Probability.LargeDeviations.Contraction

import PaperLib.Probability.LargeDeviations.InverseContraction
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Data.EReal.Operations

/-!
# Uniform Freidlin–Wentzell Large Deviations, Quasipotentials, and Stationary Measures

Domain-agnostic Freidlin–Wentzell uniform large deviation principles (`HasUniformFWLDP`), abstract
infinite-horizon quasipotentials (`reachableSet`, `quasipotential`), and stationary
invariant-measure large deviation criteria on metric and pseudometric spaces on top of
`TauCeti.Probability.LargeDeviations.Basic` and `TauCeti.Probability.LargeDeviations.Contraction`:
guarded `rateSublevel` and `Metric.infDist` bridges, quantitative small-noise bounds and Lipschitz
pushforward contraction, countable closure-intersection and fixed-horizon precompactness criteria
for goodness of the quasipotential, multi-step affine/geometric contraction logarithmic bounds,
full `HasLDP` derivation from ball lower bounds plus sublevel-distance upper bounds, and positive
and negative Dirac witnesses on `ℝ`.

## Main declarations

- `rateSublevel`, `rateSublevel_def`, `mem_rateSublevel_iff`, `rateSublevel_mono`,
  `rateSublevel_of_nonpos`, `rateSublevel_nonempty_of_exists_eq_zero`,
  `LowerSemicontinuous.isClosed_rateSublevel`, `IsGoodRateFunction.isCompact_rateSublevel`,
  `IsGoodRateFunction.contractedRate_rateSublevel`, `infDist_eq_csInf_image`,
  `infDist_lt_of_exists_dist_lt`, `exists_dist_lt_of_infDist_lt`, `lipschitzWith_infDist`,
  `lipschitzWith_infDist_rateSublevel`, `isClosed_le_infDist_rateSublevel`,
  `infDist_rateSublevel_lt_iff`, `le_infDist_rateSublevel_iff`,
  `exists_infDist_gt_of_isCompact_isClosed_disjoint`
- `HasUniformFWLDP`, `hasUniformFWLDP_iff`, `HasUniformFWLDP.rateSublevel_nonempty`,
  `HasUniformFWLDP.eventually_upper_bound`, `HasUniformFWLDP.eventually_lower_bound`,
  `HasUniformFWLDP.eventually_lower_bound_of_le`, `HasUniformFWLDP.map_of_dist_le`,
  `HasUniformFWLDP.map_lipschitz`, `HasUniformFWLDP.hasLDP`
- `reachableSet`, `reachableSet_def`, `mem_reachableSet_iff`, `subset_reachableSet`,
  `reachableSet_mono`, `quasipotential`, `quasipotential_def`, `quasipotential_apply`,
  `tendsto_nhdsWithin_quasipotential`, `quasipotential_eq_iSup_action`,
  `lowerSemicontinuous_quasipotential`, `subset_quasipotential_sublevel`,
  `quasipotential_sublevel_eq_iInter`, `totallyBounded_reachableSet`,
  `isCompact_closure_reachableSet`, `isGoodRateFunction_quasipotential`,
  `quasipotential_eq_zero_iff`
- `affine_rec_le`, `affine_iter_bound`, `limsup_mul_log_le_of_contraction_steps`,
  `limsup_mul_log_le_neg_of_forall_contraction_steps`, `hasLDP_of_ball_lower_and_sublevel_upper`
- `constZeroEndpointSet`, `isGoodRateFunction_quasipotential_constZeroEndpointSet`,
  `quasipotential_constZeroEndpointSet_eq_zero_iff`,
  `quasipotential_constZeroEndpointSet_eq_top_of_ne`, `quasipotential_constZeroEndpointSet_apply`,
  `hasUniformFWLDP_dirac_id_real`, `hasUniformFWLDP_dirac_zero_real`,
  `hasLDP_dirac_zero_quasipotential_real`, `not_hasUniformFWLDP_dirac_id_const_rate`,
  `not_hasUniformFWLDP_dirac_id_quasipotential_real`
-/

public section

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### Rate Sublevel Sets and Guarded Set-Distance Helpers -/

section SublevelAndDistance

variable {Y : Type*}

/-- The sublevel set `{y | I y ≤ ENNReal.ofReal s}` of a rate function `I : Y → ℝ≥0∞` at `s : ℝ`. -/
def rateSublevel (I : Y → ℝ≥0∞) (s : ℝ) : Set Y := {y | I y ≤ ENNReal.ofReal s}

/-- Definitional expansion of `rateSublevel`. -/
theorem rateSublevel_def (I : Y → ℝ≥0∞) (s : ℝ) :
    rateSublevel I s = {y | I y ≤ ENNReal.ofReal s} := by rfl

@[simp, grind =]
theorem mem_rateSublevel_iff {I : Y → ℝ≥0∞} {s : ℝ} {y : Y} :
    y ∈ rateSublevel I s ↔ I y ≤ ENNReal.ofReal s := by rfl

/-- Monotonicity of `rateSublevel I s` with respect to the threshold `s`. -/
theorem rateSublevel_mono {I : Y → ℝ≥0∞} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    rateSublevel I s₁ ⊆ rateSublevel I s₂ := fun _ hy ↦ hy.trans (ENNReal.ofReal_le_ofReal h)

/-- For `s ≤ 0`, `rateSublevel I s` coincides with the zero locus `{y | I y = 0}`. -/
theorem rateSublevel_of_nonpos (I : Y → ℝ≥0∞) {s : ℝ} (hs : s ≤ 0) :
    rateSublevel I s = {y | I y = 0} := by ext y; simp [ENNReal.ofReal_of_nonpos hs]

/-- Whenever `I` attains `0`, `rateSublevel I s` is nonempty at every `s : ℝ` (preventing the
`Metric.infDist y ∅ = 0` totalization). -/
theorem rateSublevel_nonempty_of_exists_eq_zero {I : Y → ℝ≥0∞} (h0 : ∃ y₀ : Y, I y₀ = 0) (s : ℝ) :
    (rateSublevel I s).Nonempty := by obtain ⟨y₀, hy₀⟩ := h0; exact ⟨y₀, by simp [hy₀]⟩

/-- Every real sublevel set of a lower semicontinuous rate function is closed. -/
theorem _root_.LowerSemicontinuous.isClosed_rateSublevel [TopologicalSpace Y] {I : Y → ℝ≥0∞}
    (hI : LowerSemicontinuous I) (s : ℝ) : IsClosed (rateSublevel I s) :=
  hI.isClosed_preimage (ENNReal.ofReal s)

/-- Every real sublevel set of a good rate function is compact. -/
theorem IsGoodRateFunction.isCompact_rateSublevel [TopologicalSpace Y] {I : Y → ℝ≥0∞}
    (hI : IsGoodRateFunction I) (s : ℝ) : IsCompact (rateSublevel I s) :=
  hI.isCompact_sublevel (ENNReal.ofReal s) ENNReal.ofReal_ne_top

/-- Under a continuous map into a `T₁` space, every real sublevel set of `contractedRate f I` is
the image of the corresponding sublevel set of `I`. -/
theorem IsGoodRateFunction.contractedRate_rateSublevel {Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T1Space Z] {I : Y → ℝ≥0∞} (hI : IsGoodRateFunction I) {f : Y → Z}
    (hf : Continuous f) (s : ℝ) :
    rateSublevel (contractedRate f I) s = f '' rateSublevel I s :=
  hI.contractedRate_sublevel hf (ENNReal.ofReal s) ENNReal.ofReal_ne_top

section PseudoMetric

variable [PseudoMetricSpace Y]

/-- For a nonempty subset `S`, `Metric.infDist y S` is the genuine `sInf ((dist y ·) '' S)`. -/
theorem infDist_eq_csInf_image {S : Set Y} (hS : S.Nonempty) (y : Y) :
    Metric.infDist y S = sInf ((dist y ·) '' S) :=
  ((Metric.isGLB_infDist hS).csInf_eq (hS.image _)).symm

/-- If some `z ∈ S` lies within distance `< d` of `y`, then `Metric.infDist y S < d`. -/
theorem infDist_lt_of_exists_dist_lt {S : Set Y} {y : Y} {d : ℝ} (h : ∃ z ∈ S, dist y z < d) :
    Metric.infDist y S < d := by
  obtain ⟨z, hz, hlt⟩ := h; exact (Metric.infDist_lt_iff ⟨z, hz⟩).2 ⟨z, hz, hlt⟩

/-- Conversely, when `S` is nonempty, `Metric.infDist y S < d` yields `z ∈ S` with
`dist y z < d`. -/
theorem exists_dist_lt_of_infDist_lt {S : Set Y} (hS : S.Nonempty) {y : Y} {d : ℝ}
    (h : Metric.infDist y S < d) : ∃ z ∈ S, dist y z < d := (Metric.infDist_lt_iff hS).1 h

/-- Point-to-set distance `y ↦ Metric.infDist y S` is `1`-Lipschitz on any pseudometric space. -/
theorem lipschitzWith_infDist (S : Set Y) : LipschitzWith 1 (fun y ↦ Metric.infDist y S) :=
  Metric.lipschitz_infDist_pt S

/-- Distance to a rate sublevel set `y ↦ Metric.infDist y (rateSublevel I s)` is `1`-Lipschitz. -/
theorem lipschitzWith_infDist_rateSublevel (I : Y → ℝ≥0∞) (s : ℝ) :
    LipschitzWith 1 (fun y ↦ Metric.infDist y (rateSublevel I s)) :=
  lipschitzWith_infDist (rateSublevel I s)

/-- The superlevel set `{y | d ≤ Metric.infDist y (rateSublevel I s)}` is closed in `Y`. -/
theorem isClosed_le_infDist_rateSublevel (I : Y → ℝ≥0∞) (s d : ℝ) :
    IsClosed {y : Y | d ≤ Metric.infDist y (rateSublevel I s)} :=
  isClosed_Ici.preimage (Metric.continuous_infDist_pt (rateSublevel I s))

/-- When `I` attains `0`, `Metric.infDist y (rateSublevel I s) < d ↔ ∃ z ∈ rateSublevel I s,
dist y z < d`. -/
theorem infDist_rateSublevel_lt_iff {I : Y → ℝ≥0∞} (h0 : ∃ y₀ : Y, I y₀ = 0) {s d : ℝ} {y : Y} :
    Metric.infDist y (rateSublevel I s) < d ↔ ∃ z ∈ rateSublevel I s, dist y z < d :=
  Metric.infDist_lt_iff (rateSublevel_nonempty_of_exists_eq_zero h0 s)

/-- When `I` attains `0`, `d ≤ Metric.infDist y (rateSublevel I s) ↔ ∀ z ∈ rateSublevel I s,
d ≤ dist y z`. -/
theorem le_infDist_rateSublevel_iff {I : Y → ℝ≥0∞} (h0 : ∃ y₀ : Y, I y₀ = 0) {s d : ℝ} {y : Y} :
    d ≤ Metric.infDist y (rateSublevel I s) ↔ ∀ z ∈ rateSublevel I s, d ≤ dist y z :=
  Metric.le_infDist (rateSublevel_nonempty_of_exists_eq_zero h0 s)

/-- If a nonempty compact set `K` is disjoint from a closed set `C` in a pseudometric space, there
exists `δ > 0` such that `δ ≤ Metric.infDist u K` for every `u ∈ C`. -/
theorem exists_infDist_gt_of_isCompact_isClosed_disjoint {K C : Set Y} (hK : IsCompact K)
    (hKne : K.Nonempty) (hC : IsClosed C) (hdisj : Disjoint K C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ C, δ ≤ Metric.infDist u K := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨1, zero_lt_one, by simp⟩
  · obtain ⟨z₀, hz₀K, hmin⟩ :=
      hK.exists_isMinOn hKne (Metric.continuous_infDist_pt C).continuousOn
    refine ⟨Metric.infDist z₀ C, (hC.notMem_iff_infDist_pos hCne).1 (disjoint_left.1 hdisj hz₀K),
      fun u huC ↦ (Metric.le_infDist hKne).2 fun z hzK ↦ ?_⟩
    exact (hmin hzK).trans ((Metric.infDist_le_dist_of_mem huC).trans_eq (dist_comm z u))

end PseudoMetric
end SublevelAndDistance

/-! ### Uniform Freidlin–Wentzell Large Deviation Principle and Lipschitz Contraction -/

section UniformFWLDP

private lemma ereal_add_coe_cancel (x : EReal) (s : ℝ) :
    x + (s : EReal) + ((-s : ℝ) : EReal) = x := by
  cases x with
  | bot | top => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma measure_le_exp_of_mul_log_add_le {ε s γ : ℝ} (hε : 0 < ε) {p : ℝ≥0∞}
    (h : ((ε : ℝ) : EReal) * ENNReal.log p + (s : EReal) ≤ (γ : EReal)) :
    p ≤ ENNReal.ofReal (Real.exp (-(s - γ) / ε)) := by
  have hle : ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log p ≤ ((-(s - γ) : ℝ) : EReal) := by
    rw [Real.coe_toNNReal ε hε.le, ← ereal_add_coe_cancel (_ * _) s]
    exact (add_le_add_left h ((-s : ℝ) : EReal)).trans_eq (by rw [← EReal.coe_add]; congr 1; ring)
  simpa [Real.coe_toNNReal ε hε.le] using (mul_ennrealLog_le_coe_iff (Real.toNNReal_pos.2 hε)).1 hle

private lemma exp_le_measure_of_lt_mul_log_add {ε γ : ℝ} (hε : 0 < ε) {a p : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ((-γ : ℝ) : EReal) < ((ε : ℝ) : EReal) * ENNReal.log p + (a : EReal)) :
    ENNReal.ofReal (Real.exp (-(a.toReal + γ) / ε)) ≤ p := by
  have ha_eq : (a : EReal) = (a.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal ha]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  have hge : ((-(a.toReal + γ) : ℝ) : EReal) ≤
      ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log p := by
    rw [Real.coe_toNNReal ε hε.le, ← ereal_add_coe_cancel (_ * _) a.toReal]
    rw [ha_eq] at h
    exact (by rw [← EReal.coe_add]; congr 1; ring :
      ((-(a.toReal + γ) : ℝ) : EReal) = ((-γ : ℝ) : EReal) + ((-a.toReal : ℝ) : EReal)).trans_le
      (add_le_add_left h.le _)
  simpa [Real.coe_toNNReal ε hε.le] using (coe_le_mul_ennrealLog_iff (Real.toNNReal_pos.2 hε)).1 hge

/-- A family of measures `μ : ℝ → X → Measure Y` satisfies the **uniform Freidlin–Wentzell large
deviation principle** as `ε → 0⁺` (`𝓝[>] (0 : ℝ)`) uniformly over `X` with rate family
`I : X → Y → ℝ≥0∞` if each `I x` is a good rate function attaining `0` and balls / sublevel
`η`-complements satisfy the uniform Freidlin–Wentzell lower and upper asymptotic bounds. -/
structure HasUniformFWLDP {X Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (μ : ℝ → X → Measure Y) (I : X → Y → ℝ≥0∞) : Prop where
  /-- Goodness of the rate function `I x` for every initial state `x : X`. -/
  isGoodRateFunction : ∀ x : X, IsGoodRateFunction (I x)
  /-- Attainment of zero rate for every `x : X`, ensuring `rateSublevel (I x) s` is nonempty. -/
  nonempty_sublevel_zero : ∀ x : X, ∃ φ : Y, I x φ = 0
  /-- Uniform small-noise ball lower bound across `x : X` and `φ ∈ rateSublevel (I x) s`. -/
  lower_bound : ∀ s η : ℝ, 0 < s → 0 < η → (0 : EReal) ≤
    liminf (fun ε : ℝ ↦ ⨅ (x : X) (φ ∈ rateSublevel (I x) s),
      ((ε : ℝ) : EReal) * ENNReal.log (μ ε x (Metric.ball φ η)) + (I x φ : EReal)) (𝓝[>] (0 : ℝ))
  /-- Uniform small-noise sublevel-distance upper bound across `x : X` and `s ∈ Set.Icc 0 s₀`. -/
  upper_bound : ∀ s₀ η : ℝ, 0 < s₀ → 0 < η →
    limsup (fun ε : ℝ ↦ ⨆ (x : X) (s ∈ Set.Icc (0 : ℝ) s₀),
      ((ε : ℝ) : EReal) *
        ENNReal.log (μ ε x {y | η ≤ Metric.infDist y (rateSublevel (I x) s)}) + (s : EReal))
      (𝓝[>] (0 : ℝ)) ≤ (0 : EReal)

/-- Unbundled logical characterization of `HasUniformFWLDP`. -/
theorem hasUniformFWLDP_iff {X Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    {μ : ℝ → X → Measure Y} {I : X → Y → ℝ≥0∞} :
    HasUniformFWLDP μ I ↔
      (∀ x : X, IsGoodRateFunction (I x)) ∧ (∀ x : X, ∃ φ : Y, I x φ = 0) ∧
      (∀ s η : ℝ, 0 < s → 0 < η → (0 : EReal) ≤
        liminf (fun ε : ℝ ↦ ⨅ (x : X) (φ ∈ rateSublevel (I x) s),
          ((ε : ℝ) : EReal) * ENNReal.log (μ ε x (Metric.ball φ η)) + (I x φ : EReal))
          (𝓝[>] (0 : ℝ))) ∧
      (∀ s₀ η : ℝ, 0 < s₀ → 0 < η →
        limsup (fun ε : ℝ ↦ ⨆ (x : X) (s ∈ Set.Icc (0 : ℝ) s₀),
          ((ε : ℝ) : EReal) *
            ENNReal.log (μ ε x {y | η ≤ Metric.infDist y (rateSublevel (I x) s)}) + (s : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (0 : EReal)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Under `HasUniformFWLDP μ I`, every `rateSublevel (I x) s` (`s : ℝ`) is nonempty. -/
theorem HasUniformFWLDP.rateSublevel_nonempty {X Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] {μ : ℝ → X → Measure Y} {I : X → Y → ℝ≥0∞} (h : HasUniformFWLDP μ I)
    (x : X) (s : ℝ) : (rateSublevel (I x) s).Nonempty :=
  rateSublevel_nonempty_of_exists_eq_zero (h.nonempty_sublevel_zero x) s

/-- **Quantitative uniform Freidlin–Wentzell upper bound.** For all `s > 0`, `d > 0`, and `γ > 0`,
eventually for `ε ∈ 𝓝[>] (0 : ℝ)` and uniformly over `x : X`,
`μ ε x {y | d ≤ Metric.infDist y (rateSublevel (I x) s)} ≤ exp (-(s - γ) / ε)`. -/
theorem HasUniformFWLDP.eventually_upper_bound {X Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] {μ : ℝ → X → Measure Y} {I : X → Y → ℝ≥0∞} (h : HasUniformFWLDP μ I)
    {s d γ : ℝ} (hs : 0 < s) (hd : 0 < d) (hγ : 0 < γ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : X,
      μ ε x {y | d ≤ Metric.infDist y (rateSublevel (I x) s)} ≤
        ENNReal.ofReal (Real.exp (-(s - γ) / ε)) := by
  have hlt := (h.upper_bound s d hs hd).trans_lt (EReal.coe_pos.2 hγ)
  filter_upwards [self_mem_nhdsWithin, eventually_lt_of_limsup_lt hlt] with ε hε hε_sup x
  exact measure_le_exp_of_mul_log_add_le hε ((le_iSup₂_of_le x s (le_iSup
    (fun _ : s ∈ Set.Icc (0 : ℝ) s ↦ ((ε : ℝ) : EReal) *
      ENNReal.log (μ ε x {y | d ≤ Metric.infDist y (rateSublevel (I x) s)}) + (s : EReal))
    ⟨hs.le, le_rfl⟩)).trans hε_sup.le)

/-- **Quantitative uniform Freidlin–Wentzell lower bound.** For all `s > 0`, `d > 0`, and `γ > 0`,
eventually for `ε ∈ 𝓝[>] (0 : ℝ)`, for all `x : X` and `φ ∈ rateSublevel (I x) s`,
`exp (-((I x φ).toReal + γ) / ε) ≤ μ ε x (Metric.ball φ d)`. -/
theorem HasUniformFWLDP.eventually_lower_bound {X Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] {μ : ℝ → X → Measure Y} {I : X → Y → ℝ≥0∞} (h : HasUniformFWLDP μ I)
    {s d γ : ℝ} (hs : 0 < s) (hd : 0 < d) (hγ : 0 < γ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : X, ∀ φ ∈ rateSublevel (I x) s,
      ENNReal.ofReal (Real.exp (-((I x φ).toReal + γ) / ε)) ≤ μ ε x (Metric.ball φ d) := by
  have hgt := (EReal.coe_lt_coe_iff.2 (neg_lt_zero.2 hγ)).trans_le (h.lower_bound s d hs hd)
  filter_upwards [self_mem_nhdsWithin, eventually_lt_of_lt_liminf hgt] with ε hε hε_inf x φ hφ
  exact exp_le_measure_of_lt_mul_log_add hε (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hφ)
    (hε_inf.trans_le (iInf₂_le_of_le x φ (iInf_le _ hφ)))

/-- Quantitative uniform Freidlin–Wentzell lower bound for trajectories with `I x φ ≤ ofReal c`
(`0 ≤ c ≤ s`). -/
theorem HasUniformFWLDP.eventually_lower_bound_of_le {X Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] {μ : ℝ → X → Measure Y} {I : X → Y → ℝ≥0∞} (h : HasUniformFWLDP μ I)
    {s d γ : ℝ} (hs : 0 < s) (hd : 0 < d) (hγ : 0 < γ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : X, ∀ ⦃c : ℝ⦄, 0 ≤ c → c ≤ s → ∀ ⦃φ : Y⦄,
      I x φ ≤ ENNReal.ofReal c →
        ENNReal.ofReal (Real.exp (-(c + γ) / ε)) ≤ μ ε x (Metric.ball φ d) := by
  filter_upwards [self_mem_nhdsWithin, h.eventually_lower_bound hs hd hγ] with ε hε hlow x c hc hcs
    φ hφc
  have htoReal : (I x φ).toReal ≤ c := ENNReal.toReal_le_of_le_ofReal hc hφc
  have hexp : Real.exp (-(c + γ) / ε) ≤ Real.exp (-((I x φ).toReal + γ) / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hε.le)
  exact (ENNReal.ofReal_le_ofReal hexp).trans (hlow x φ (hφc.trans (ENNReal.ofReal_le_ofReal hcs)))

/-- **Lipschitz pushforward contraction for `HasUniformFWLDP` (explicit positive constant).** If
`f : Y → Z` into a metric Borel space `Z` satisfies `dist (f y₁) (f y₂) ≤ L * dist y₁ y₂` (`L > 0`),
then `(μ ε x).map f` satisfies `HasUniformFWLDP` with `fun x ↦ contractedRate f (I x)`. -/
theorem HasUniformFWLDP.map_of_dist_le {X Y Z : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : ℝ → X → Measure Y} {I : X → Y → ℝ≥0∞} (h : HasUniformFWLDP μ I) {f : Y → Z} {L : ℝ}
    (hL : 0 < L) (hf_lip : ∀ y₁ y₂ : Y, dist (f y₁) (f y₂) ≤ L * dist y₁ y₂) :
    HasUniformFWLDP (fun ε x ↦ (μ ε x).map f) (fun x ↦ contractedRate f (I x)) := by
  have hf : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun y₁ y₂ ↦ by
      simpa [Real.coe_toNNReal L hL.le] using hf_lip y₁ y₂).continuous
  refine ⟨fun x ↦ (h.isGoodRateFunction x).contractedRate hf, fun x ↦ ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := h.nonempty_sublevel_zero x
    exact ⟨f φ, le_antisymm (contractedRate_le.trans hφ.le) bot_le⟩
  · intro s η hs hη
    refine (h.lower_bound s (η / L) hs (div_pos hη hL)).trans (liminf_le_liminf ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine le_iInf₂ fun x ψ ↦ le_iInf fun hψ ↦ ?_
    obtain ⟨φ, rfl, hIφ⟩ := (h.isGoodRateFunction x).exists_eq_contractedRate hf
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hψ)
    have hball : Metric.ball φ (η / L) ⊆ f ⁻¹' Metric.ball (f φ) η := fun y hy ↦ by
      simp only [mem_preimage, Metric.mem_ball] at hy ⊢
      exact (hf_lip y φ).trans_lt
        ((mul_lt_mul_of_pos_left hy hL).trans_eq (mul_div_cancel₀ η hL.ne'))
    have hmeas : μ ε x (Metric.ball φ (η / L)) ≤ ((μ ε x).map f) (Metric.ball (f φ) η) := by
      rw [Measure.map_apply hf.measurable Metric.isOpen_ball.measurableSet]
      exact measure_mono hball
    refine (iInf₂_le_of_le x φ (iInf_le _ (by simpa [hIφ] using hψ))).trans ?_
    rw [hIφ]
    exact add_le_add_left
      (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmeas) (EReal.coe_nonneg.2 hε.le)) _
  · intro s₀ η hs₀ hη
    refine (limsup_le_limsup ?_).trans (h.upper_bound s₀ (η / L) hs₀ (div_pos hη hL))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine iSup₂_le fun x s ↦ iSup_le fun hs ↦ ?_
    set A : Set Z := {z : Z | η ≤ Metric.infDist z (rateSublevel (contractedRate f (I x)) s)}
    have hsub_eq := (h.isGoodRateFunction x).contractedRate_rateSublevel hf s
    have hpre : f ⁻¹' A ⊆ {y : Y | η / L ≤ Metric.infDist y (rateSublevel (I x) s)} := fun y hy ↦ by
      rw [mem_ofPred_eq, Metric.le_infDist (h.rateSublevel_nonempty x s)]
      intro φ hφ
      have hfφ : f φ ∈ rateSublevel (contractedRate f (I x)) s := by
        rw [hsub_eq]; exact mem_image_of_mem f hφ
      exact (div_le_iff₀' hL).2 (hy.trans ((Metric.infDist_le_dist_of_mem hfφ).trans (hf_lip y φ)))
    have hmeas : ((μ ε x).map f) A ≤
        μ ε x {y : Y | η / L ≤ Metric.infDist y (rateSublevel (I x) s)} := by
      rw [Measure.map_apply hf.measurable
        (isClosed_le_infDist_rateSublevel (contractedRate f (I x)) s η).measurableSet]
      exact measure_mono hpre
    exact (add_le_add_left
      (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmeas) (EReal.coe_nonneg.2 hε.le)) _).trans
      (le_iSup₂_of_le x s (le_iSup (fun _ : s ∈ Set.Icc (0 : ℝ) s₀ ↦ ((ε : ℝ) : EReal) *
        ENNReal.log (μ ε x {y : Y | η / L ≤ Metric.infDist y (rateSublevel (I x) s)}) +
        (s : EReal)) hs))

/-- **Lipschitz pushforward contraction for `HasUniformFWLDP`.** For any `K : ℝ≥0` and `K`-Lipschitz
`f : Y → Z` into a metric Borel space `Z`, `(μ ε x).map f` satisfies `HasUniformFWLDP` with
`fun x ↦ contractedRate f (I x)`. -/
theorem HasUniformFWLDP.map_lipschitz {X Y Z : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : ℝ → X → Measure Y} {I : X → Y → ℝ≥0∞} (h : HasUniformFWLDP μ I) {K : ℝ≥0} {f : Y → Z}
    (hf : LipschitzWith K f) :
    HasUniformFWLDP (fun ε x ↦ (μ ε x).map f) (fun x ↦ contractedRate f (I x)) :=
  h.map_of_dist_le (L := (K : ℝ) + 1) (by positivity) fun y₁ y₂ ↦ (hf.dist_le_mul y₁ y₂).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

end UniformFWLDP

/-! ### Infinite-Horizon Reachable Sets and Abstract Quasipotentials -/

section Quasipotential

/-- Infinite-horizon reachable set `⋃ T > 0, K T s` at energy threshold `s : ℝ`. -/
def reachableSet {H : Type*} (K : ℝ → ℝ → Set H) (s : ℝ) : Set H := ⋃ (T : ℝ) (_ : 0 < T), K T s

/-- Definitional expansion of `reachableSet`. -/
theorem reachableSet_def {H : Type*} (K : ℝ → ℝ → Set H) (s : ℝ) :
    reachableSet K s = ⋃ (T : ℝ) (_ : 0 < T), K T s := by rfl

@[simp, grind =]
theorem mem_reachableSet_iff {H : Type*} {K : ℝ → ℝ → Set H} {s : ℝ} {u : H} :
    u ∈ reachableSet K s ↔ ∃ T : ℝ, 0 < T ∧ u ∈ K T s := by simp [reachableSet]

/-- Every positive-horizon slice `K T s` (`0 < T`) is contained in `reachableSet K s`. -/
theorem subset_reachableSet {H : Type*} (K : ℝ → ℝ → Set H) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    K T s ⊆ reachableSet K s := fun _ hu ↦ mem_reachableSet_iff.2 ⟨T, hT, hu⟩

/-- Energy-level monotonicity transfers from `K T` (`T > 0`) to `reachableSet K`. -/
theorem reachableSet_mono {H : Type*} {K : ℝ → ℝ → Set H}
    (hmono : ∀ ⦃T : ℝ⦄, 0 < T → ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → K T s₁ ⊆ K T s₂)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    reachableSet K s₁ ⊆ reachableSet K s₂ := fun _ hu ↦ by
  obtain ⟨T, hT, huT⟩ := mem_reachableSet_iff.1 hu
  exact mem_reachableSet_iff.2 ⟨T, hT, hmono hT hs₁ hs huT⟩

section PseudoMetricQuasipotential

variable {H : Type*} [PseudoMetricSpace H]

/-- The **abstract quasipotential** associated with `K : ℝ → ℝ → Set H`, defined as the supremum
over `ρ > 0` of the minimal `s ≥ 0` whose reachable set `reachableSet K s` meets `ball u ρ`. -/
noncomputable def quasipotential (K : ℝ → ℝ → Set H) (u : H) : ℝ≥0∞ :=
  ⨆ (ρ : ℝ) (_ : 0 < ρ),
    ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : (Metric.ball u ρ ∩ reachableSet K s).Nonempty), ENNReal.ofReal s

/-- Definitional expansion of `quasipotential`. -/
theorem quasipotential_def (K : ℝ → ℝ → Set H) :
    quasipotential K = fun u : H ↦ ⨆ (ρ : ℝ) (_ : 0 < ρ),
      ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : (Metric.ball u ρ ∩ reachableSet K s).Nonempty),
        ENNReal.ofReal s := by rfl

/-- Pointwise evaluation formula for `quasipotential K u`. -/
theorem quasipotential_apply (K : ℝ → ℝ → Set H) (u : H) :
    quasipotential K u = ⨆ (ρ : ℝ) (_ : 0 < ρ),
      ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : (Metric.ball u ρ ∩ reachableSet K s).Nonempty),
        ENNReal.ofReal s := by rfl

/-- As `ρ → 0⁺` (`𝓝[>] (0 : ℝ)`), the `ρ`-approximate minimal energy converges to
`quasipotential K u`. -/
theorem tendsto_nhdsWithin_quasipotential (K : ℝ → ℝ → Set H) (u : H) :
    Tendsto
      (fun ρ : ℝ ↦ ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : (Metric.ball u ρ ∩ reachableSet K s).Nonempty),
        ENNReal.ofReal s)
      (𝓝[>] (0 : ℝ)) (𝓝 (quasipotential K u)) := by
  set g : ℝ → ℝ≥0∞ := fun ρ ↦
    ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : (Metric.ball u ρ ∩ reachableSet K s).Nonempty), ENNReal.ofReal s
  have hanti : AntitoneOn g (Set.Ioi 0) := fun ρ₁ _ ρ₂ _ hle ↦
    le_iInf₂ fun s hs ↦ le_iInf fun hne ↦ iInf₂_le_of_le s hs (iInf_le _
      (hne.mono (inter_subset_inter_left _ (Metric.ball_subset_ball hle))))
  have hsup : (⨆ ρ : Set.Ioi (0 : ℝ), g ρ) = quasipotential K u := by
    rw [quasipotential_apply]
    exact le_antisymm (iSup_le fun ⟨ρ, hρ⟩ ↦ le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ g r) ρ hρ)
      (iSup₂_le fun ρ hρ ↦ le_iSup (fun x : Set.Ioi (0 : ℝ) ↦ g x) ⟨ρ, hρ⟩)
  rw [← hsup]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨⟨ρ₀, hρ₀⟩, haρ₀⟩ := lt_iSup_iff.1 ha
    filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ using haρ₀.trans_le (hanti hρ.1 hρ₀ hρ.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (le_iSup (fun x : Set.Ioi (0 : ℝ) ↦ g x) ⟨ρ, hρ⟩).trans_lt ha

/-- **Action-functional representation of `quasipotential`.** When `K T s` (`T > 0`, `s ≥ 0`) is
`endpoint T '' rateSublevel (cost T) s`, `quasipotential K u` equals
`⨆ ρ > 0, ⨅ (T > 0) (v : α T) (_ : dist (endpoint T v) u < ρ), cost T v`. -/
theorem quasipotential_eq_iSup_action {α : ℝ → Type*} (endpoint : ∀ T : ℝ, α T → H)
    (cost : ∀ T : ℝ, α T → ℝ≥0∞) {K : ℝ → ℝ → Set H}
    (hK : ∀ ⦃T s : ℝ⦄, 0 < T → 0 ≤ s → K T s = endpoint T '' rateSublevel (cost T) s) (u : H) :
    quasipotential K u = ⨆ (ρ : ℝ) (_ : 0 < ρ),
      ⨅ (T : ℝ) (_ : 0 < T) (v : α T) (_ : dist (endpoint T v) u < ρ), cost T v := by
  rw [quasipotential_apply]
  refine iSup_congr fun ρ ↦ iSup_congr fun _ ↦ le_antisymm ?_ ?_
  · refine le_iInf₂ fun T hT ↦ le_iInf₂ fun v hdist ↦ ?_
    rcases eq_or_ne (cost T v) ∞ with htop | hfin
    · simp [htop]
    · set s := (cost T v).toReal
      have hs : 0 ≤ s := ENNReal.toReal_nonneg
      have hcost_eq : ENNReal.ofReal s = cost T v := ENNReal.ofReal_toReal hfin
      have hv_mem : endpoint T v ∈ reachableSet K s :=
        mem_reachableSet_iff.2 ⟨T, hT, by rw [hK hT hs]; exact ⟨v, hcost_eq.symm.le, rfl⟩⟩
      exact (iInf₂_le_of_le s hs (iInf_le _ ⟨endpoint T v, hdist, hv_mem⟩)).trans_eq hcost_eq
  · refine le_iInf₂ fun s hs ↦ le_iInf fun ⟨z, hz_ball, hz_reach⟩ ↦ ?_
    obtain ⟨T, hT, hzK⟩ := mem_reachableSet_iff.1 hz_reach
    rw [hK hT hs] at hzK; obtain ⟨v, hv_cost, rfl⟩ := hzK
    exact iInf₂_le_of_le T hT (iInf₂_le_of_le v hz_ball hv_cost)

/-- For any family `K : ℝ → ℝ → Set H` on a pseudometric space, `quasipotential K` is lower
semicontinuous. -/
theorem lowerSemicontinuous_quasipotential (K : ℝ → ℝ → Set H) :
    LowerSemicontinuous (quasipotential K) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro a; rw [Metric.isOpen_iff]; intro u hu
  rw [mem_preimage, mem_Ioi, quasipotential_apply] at hu; simp only [lt_iSup_iff] at hu
  obtain ⟨ρ, hρ, haρ⟩ := hu; refine ⟨ρ / 2, half_pos hρ, fun u' hu' ↦ ?_⟩
  rw [mem_preimage, mem_Ioi, quasipotential_apply]
  refine haρ.trans_le (le_trans ?_ (le_iSup₂ (ρ / 2) (half_pos hρ)))
  refine le_iInf₂ fun s hs ↦ le_iInf fun hne ↦ ?_
  have hsub : Metric.ball u' (ρ / 2) ⊆ Metric.ball u ρ := fun z hz ↦ by
    rw [Metric.mem_ball] at hu' hz ⊢; linarith [dist_triangle z u' u]
  exact iInf₂_le_of_le s hs (iInf_le _ (hne.mono (inter_subset_inter_left _ hsub)))

/-- Every `reachableSet K s` (`0 ≤ s`) is contained in `rateSublevel (quasipotential K) s`. -/
theorem subset_quasipotential_sublevel (K : ℝ → ℝ → Set H) {s : ℝ} (hs : 0 ≤ s) :
    reachableSet K s ⊆ rateSublevel (quasipotential K) s := fun u hu ↦ by
  rw [mem_rateSublevel_iff, quasipotential_apply]
  exact iSup₂_le fun ρ hρ ↦ iInf₂_le_of_le s hs (iInf_le _ ⟨u, Metric.mem_ball_self hρ, hu⟩)

/-- **Countable closure-intersection formula for quasipotential sublevel sets.** Under energy
monotonicity, `rateSublevel (quasipotential K) s = ⋂ m : ℕ, closure (reachableSet K (s + 1/(m+1)))`
for every `0 ≤ s`. -/
theorem quasipotential_sublevel_eq_iInter {K : ℝ → ℝ → Set H}
    (hmono : ∀ ⦃T : ℝ⦄, 0 < T → ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → K T s₁ ⊆ K T s₂)
    {s : ℝ} (hs : 0 ≤ s) :
    rateSublevel (quasipotential K) s =
      ⋂ m : ℕ, closure (reachableSet K (s + 1 / ((m : ℝ) + 1))) := by
  ext u; simp only [mem_rateSublevel_iff, mem_iInter]
  refine ⟨fun hu m ↦ Metric.mem_closure_iff.2 fun ρ hρ ↦ ?_, fun hu ↦ ?_⟩
  · have hpos_m : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hρ_lt :
        (⨅ (t : ℝ) (_ : 0 ≤ t) (_ : (Metric.ball u ρ ∩ reachableSet K t).Nonempty),
          ENNReal.ofReal t) < ENNReal.ofReal (s + 1 / ((m : ℝ) + 1)) :=
      (le_iSup₂ (f := fun (ρ : ℝ) (_ : 0 < ρ) ↦
        ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : (Metric.ball u ρ ∩ reachableSet K t).Nonempty),
          ENNReal.ofReal t) ρ hρ).trans_lt
        (hu.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))
    simp only [iInf_lt_iff] at hρ_lt
    obtain ⟨t, ht0, ⟨z, hz_ball, hz_reach⟩, ht_lt⟩ := hρ_lt
    exact ⟨z, reachableSet_mono hmono ht0
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 ht_lt).le hz_reach,
      by simpa [Metric.mem_ball, dist_comm] using hz_ball⟩
  · have hle_m : ∀ m : ℕ, quasipotential K u ≤ ENNReal.ofReal (s + 1 / ((m : ℝ) + 1)) := fun m ↦ by
      rw [quasipotential_apply]; refine iSup₂_le fun ρ hρ ↦ ?_
      obtain ⟨z, hz_reach, hz_dist⟩ := Metric.mem_closure_iff.1 (hu m) ρ hρ
      exact iInf₂_le_of_le (s + 1 / ((m : ℝ) + 1)) (by positivity)
        (iInf_le _ ⟨z, by simpa [Metric.mem_ball, dist_comm] using hz_dist, hz_reach⟩)
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (s + 1 / ((m : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal s)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa using (tendsto_const_nhds (x := s)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_m

/-- **Total boundedness of `reachableSet K s` from fixed-horizon compact approximation.** -/
theorem totallyBounded_reachableSet {K : ℝ → ℝ → Set H} {s : ℝ}
    (hK : ∀ ⦃T : ℝ⦄, 0 < T → IsCompact (K T s))
    (happrox : ∀ ⦃r : ℝ⦄, 0 < r → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ u ∈ reachableSet K s, ∃ z ∈ K T₀ s, dist u z < r) :
    TotallyBounded (reachableSet K s) := by
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨T₀, hT₀, hT₀_approx⟩ := happrox (half_pos hε)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.1 (hK hT₀).totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, fun u hu ↦ ?_⟩
  obtain ⟨z, hzK, huz⟩ := hT₀_approx u hu
  obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (ht_cov hzK)
  refine mem_iUnion₂.2 ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hzy ⊢; linarith [dist_triangle u z y]

/-- **Precompactness of `reachableSet K s` in a complete space.** -/
theorem isCompact_closure_reachableSet [CompleteSpace H] {K : ℝ → ℝ → Set H} {s : ℝ}
    (hK : ∀ ⦃T : ℝ⦄, 0 < T → IsCompact (K T s))
    (happrox : ∀ ⦃r : ℝ⦄, 0 < r → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ u ∈ reachableSet K s, ∃ z ∈ K T₀ s, dist u z < r) :
    IsCompact (closure (reachableSet K s)) :=
  isCompact_iff_totallyBounded_isComplete.2
    ⟨(totallyBounded_reachableSet hK happrox).closure, isClosed_closure.isComplete⟩

/-- **Goodness of the quasipotential.** When `K` is monotone in `s ≥ 0` and
`closure (reachableSet K s)` is compact for every `s ≥ 0`, `quasipotential K` is good. -/
theorem isGoodRateFunction_quasipotential {K : ℝ → ℝ → Set H}
    (hmono : ∀ ⦃T : ℝ⦄, 0 < T → ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → K T s₁ ⊆ K T s₂)
    (hcpt : ∀ ⦃s : ℝ⦄, 0 ≤ s → IsCompact (closure (reachableSet K s))) :
    IsGoodRateFunction (quasipotential K) where
  lowerSemicontinuous := lowerSemicontinuous_quasipotential K
  isCompact_sublevel α hα := by
    have hsub_eq : {u : H | quasipotential K u ≤ α} =
        rateSublevel (quasipotential K) α.toReal := by ext u; simp [ENNReal.ofReal_toReal hα]
    rw [hsub_eq, quasipotential_sublevel_eq_iInter hmono ENNReal.toReal_nonneg]
    exact (hcpt (s := α.toReal + 1) (by positivity)).of_isClosed_subset
      (isClosed_iInter fun _ ↦ isClosed_closure) fun u hu ↦ by simpa using mem_iInter.1 hu 0

end PseudoMetricQuasipotential

/-- **Unique zero of the quasipotential at an equilibrium.** On a metric space `H`, if `K` is
monotone in `s ≥ 0`, `x₀ ∈ reachableSet K 0`, and small-energy reachable sets shrink toward `x₀`,
then `quasipotential K u = 0 ↔ u = x₀`. -/
theorem quasipotential_eq_zero_iff {H : Type*} [MetricSpace H] {K : ℝ → ℝ → Set H} {x₀ : H}
    (hmono : ∀ ⦃T : ℝ⦄, 0 < T → ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → K T s₁ ⊆ K T s₂)
    (hx₀ : x₀ ∈ reachableSet K 0)
    (hsmall : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ z ∈ reachableSet K s, dist z x₀ < ε)
    {u : H} : quasipotential K u = 0 ↔ u = x₀ := by
  refine ⟨fun hu0 ↦ ?_, ?_⟩
  · by_contra hne
    have hε : 0 < dist u x₀ / 2 := half_pos (dist_pos.2 hne)
    obtain ⟨s, hs_pos, hs_small⟩ := hsmall hε
    have hlt := (le_iSup₂ (f := fun (ρ : ℝ) (_ : 0 < ρ) ↦
      ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : (Metric.ball u ρ ∩ reachableSet K t).Nonempty),
        ENNReal.ofReal t) (dist u x₀ / 2) hε).trans_lt
      (by rw [← quasipotential_apply, hu0]; exact ENNReal.ofReal_pos.2 hs_pos)
    simp only [iInf_lt_iff] at hlt
    obtain ⟨t, ht0, ⟨z, hz_ball, hz_reach⟩, ht_lt⟩ := hlt
    have hzx₀ := hs_small z (reachableSet_mono hmono ht0
      ((ENNReal.ofReal_lt_ofReal_iff hs_pos).1 ht_lt).le hz_reach)
    have hzu : dist u z < dist u x₀ / 2 := by simpa [Metric.mem_ball, dist_comm] using hz_ball
    linarith [dist_triangle u z x₀]
  · rintro rfl; simpa [rateSublevel] using subset_quasipotential_sublevel K le_rfl hx₀

end Quasipotential

/-! ### Stationary Contraction Iteration and Full Invariant-Measure LDP Criterion -/

section StationaryCriterion

/-- Exact `m`-step affine contraction inequality: if `0 ≤ θ < 1` and `r k ≤ θ * r (k - 1) + B` for
`1 ≤ k ≤ m`, then `r m ≤ θ ^ m * r 0 + B * (1 - θ ^ m) / (1 - θ)`. -/
theorem affine_rec_le {θ B : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) {r : ℕ → ℝ} {m : ℕ}
    (hrec : ∀ k : ℕ, 1 ≤ k → k ≤ m → r k ≤ θ * r (k - 1) + B) :
    r m ≤ θ ^ m * r 0 + B * (1 - θ ^ m) / (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  induction m with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun k hk1 hkn ↦ hrec k hk1 (hkn.trans (Nat.le_succ n))
    have hstep : r (n + 1) ≤ θ * r n + B := hrec (n + 1) (Nat.succ_pos n) le_rfl
    have hmul := mul_le_mul_of_nonneg_left hprev hθ₀
    calc
      r (n + 1) ≤ θ * (θ ^ n * r 0 + B * (1 - θ ^ n) / (1 - θ)) + B := by linarith
      _ = θ ^ (n + 1) * r 0 + B * (1 - θ ^ (n + 1)) / (1 - θ) := by
        have hne : 1 - θ ≠ 0 := h1θ.ne'; field_simp [hne]; ring

/-- **Multi-step affine contraction bound.** If `0 ≤ θ < 1`, `0 ≤ B`, `1 ≤ N`,
`r k ≤ θ * r (k - 1) + B` for `1 ≤ k ≤ N - 1`, and `D ≤ θ * r (N - 1) + d`, then
`D ≤ θ ^ N * r 0 + θ * B / (1 - θ) + d`. -/
theorem affine_iter_bound {θ B D d : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hB : 0 ≤ B) {r : ℕ → ℝ}
    {N : ℕ} (hN : 1 ≤ N) (hrec : ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 → r k ≤ θ * r (k - 1) + B)
    (hD : D ≤ θ * r (N - 1) + d) : D ≤ θ ^ N * r 0 + θ * B / (1 - θ) + d := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  have hr := affine_rec_le hθ₀ hθ₁ hrec
  have hgeom : B * (1 - θ ^ (N - 1)) / (1 - θ) ≤ B / (1 - θ) :=
    div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hθ₀ (N - 1)]) h1θ.le
  have hmul : θ * r (N - 1) ≤ θ * (θ ^ (N - 1) * r 0 + B / (1 - θ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hθ₀
  have hpow : θ * θ ^ (N - 1) = θ ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
  calc
    D ≤ θ * (θ ^ (N - 1) * r 0 + B / (1 - θ)) + d := by linarith
    _ = θ ^ N * r 0 + θ * B / (1 - θ) + d := by rw [mul_add, ← mul_assoc, hpow, mul_div_assoc']

/-- **Asymptotic logarithmic bound from `N_ε`-step geometric contraction.** If `0 < θ < 1`,
`0 < s`, `0 < η`, `0 ≤ K`, `0 < ε₀`, and `q ε ≤ N * exp (-(s - η) / ε) + K * ε * θ ^ (2 * N)` for
all `N ≥ 1` and `ε ∈ (0, ε₀)`, choosing `N_ε = ⌈(s + 1) / (2 * |log θ| * ε)⌉` yields
`limsup_{ε → 0⁺} (ε * log (q ε)) ≤ -(s - η)`. -/
theorem limsup_mul_log_le_of_contraction_steps {θ s η K ε₀ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hs : 0 < s) (hη₀ : 0 < η) (hK : 0 ≤ K) (hε₀ : 0 < ε₀) {q : ℝ → ℝ≥0∞}
    (hq : ∀ ⦃N : ℕ⦄, 1 ≤ N → ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo 0 ε₀ →
      q ε ≤ ENNReal.ofReal ((N : ℝ) * Real.exp (-(s - η) / ε) + K * ε * θ ^ (2 * N))) :
    limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (q ε)) (𝓝[>] (0 : ℝ)) ≤
      -((s - η : ℝ) : EReal) := by
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ₀ hθ₁
  have habs_pos : 0 < -Real.log θ := neg_pos.2 hlogθ_neg
  set c₀ : ℝ := (s + 1) / (2 * (-Real.log θ))
  have hc₀_pos : 0 < c₀ := by positivity
  set g : ℝ → ℝ := fun ε ↦ ε * Real.log (c₀ + 1) - ε * Real.log ε + ε * Real.log (1 + K * ε)
  have hg_zero : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt g 0 := ((continuousAt_id.mul continuousAt_const).sub
      Real.continuous_mul_log.continuousAt).add (continuousAt_id.mul
      ((Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))))
    simpa [g] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (q ε) ≤
      (g ε : EReal) + (-((s - η : ℝ) : EReal)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ zero_lt_one)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt₀ : ε < ε₀ := hε.2.trans_le (min_le_left _ _)
    have hε_le1 : ε ≤ 1 := (hε.2.trans_le (min_le_right _ _)).le
    set N : ℕ := Nat.ceil (c₀ / ε)
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hc₀_pos hε_pos)).ne'
    have hN_le : (N : ℝ) ≤ (c₀ + 1) / ε := by
      have hlt1 := Nat.ceil_lt_add_one (div_nonneg hc₀_pos.le hε_pos.le)
      have h1div : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).2 hε_le1
      rw [add_div]; linarith
    have hθ_pow : θ ^ (2 * N) ≤ Real.exp (-(s - η) / ε) := by
      have hpow_eq : θ ^ (2 * N) = Real.exp (-(2 * (-Real.log θ) * (N : ℝ))) := by
        conv_lhs => rw [← Real.exp_log hθ₀]
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hexp_ge : (s + 1) / ε ≤ 2 * (-Real.log θ) * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil (c₀ / ε))
          (by positivity : 0 ≤ 2 * (-Real.log θ))
        have hcancel : 2 * (-Real.log θ) * (c₀ / ε) = (s + 1) / ε := by
          have hlog_ne : Real.log θ ≠ 0 := hlogθ_neg.ne; dsimp [c₀]; field_simp [hlog_ne]
        linarith
      rw [hpow_eq]
      refine Real.exp_le_exp.2 ((?_ : -(2 * (-Real.log θ) * (N : ℝ)) ≤ -(s + 1) / ε).trans
        (div_le_div_of_nonneg_right (by linarith) hε_pos.le))
      rw [neg_div]; exact neg_le_neg hexp_ge
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hKε_nonneg : 0 ≤ K * ε := mul_nonneg hK hε_pos.le
    have hrhs_le : (N : ℝ) * Real.exp (-(s - η) / ε) + K * ε * θ ^ (2 * N) ≤
        Real.exp ((g ε - (s - η)) / ε) := by
      have hterm2 : K * ε * θ ^ (2 * N) ≤ (N : ℝ) * (K * ε) * Real.exp (-(s - η) / ε) :=
        (by simpa using mul_le_mul_of_nonneg_left hθ_pow hKε_nonneg :
          K * ε * θ ^ (2 * N) ≤ 1 * (K * ε) * Real.exp (-(s - η) / ε)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN_real hKε_nonneg) (Real.exp_nonneg _))
      have hstep1 : (N : ℝ) * Real.exp (-(s - η) / ε) + K * ε * θ ^ (2 * N) ≤
          (((c₀ + 1) / ε) * (1 + K * ε)) * Real.exp (-(s - η) / ε) :=
        (by linarith : (N : ℝ) * Real.exp (-(s - η) / ε) + K * ε * θ ^ (2 * N) ≤
          (N : ℝ) * (1 + K * ε) * Real.exp (-(s - η) / ε)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN_le (by linarith)) (Real.exp_nonneg _))
      have hfactor_pos : 0 < ((c₀ + 1) / ε) * (1 + K * ε) :=
        mul_pos (div_pos (by linarith) hε_pos) (by linarith)
      have hlog_eq : Real.log (((c₀ + 1) / ε) * (1 + K * ε)) + (-(s - η) / ε) =
          (g ε - (s - η)) / ε := by
        rw [Real.log_mul (div_pos (by linarith) hε_pos).ne' (by linarith),
          Real.log_div (by linarith) hε_pos.ne']
        dsimp [g]; field_simp [hε_pos.ne']; ring
      refine hstep1.trans_eq ?_; rw [← Real.exp_log hfactor_pos, ← Real.exp_add, hlog_eq]
    have hq_exp : q ε ≤ ENNReal.ofReal (Real.exp ((g ε - (s - η)) / (Real.toNNReal ε : ℝ))) := by
      rw [Real.coe_toNNReal ε hε_pos.le]
      exact (hq hN1 ⟨hε_pos, hε_lt₀⟩).trans (ENNReal.ofReal_le_ofReal hrhs_le)
    refine ((mul_ennrealLog_le_coe_iff (Real.toNNReal_pos.2 hε_pos)).2 hq_exp).trans_eq ?_
    rw [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg]
  refine (limsup_le_limsup hev).trans_eq ?_
  rw [limsup_coe_add_of_tendsto_zero hg_zero, limsup_const]

/-- **Sharp `-s` upper limit from `N_ε`-step contraction across all `η ∈ (0, s)`.** -/
theorem limsup_mul_log_le_neg_of_forall_contraction_steps {θ s : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hs : 0 < s) {q : ℝ → ℝ≥0∞}
    (hq : ∀ η ∈ Set.Ioo 0 s, ∃ K : ℝ, 0 ≤ K ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ⦃N : ℕ⦄, 1 ≤ N → ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo 0 ε₀ →
        q ε ≤ ENNReal.ofReal ((N : ℝ) * Real.exp (-(s - η) / ε) + K * ε * θ ^ (2 * N))) :
    limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (q ε)) (𝓝[>] (0 : ℝ)) ≤
      -((s : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff] at hz
  set η : ℝ := min (s / 2) ((z + s) / 2)
  have hη₀ : 0 < η := lt_min (half_pos hs) (by linarith)
  obtain ⟨K, hK, ε₀, hε₀, hqη⟩ := hq η ⟨hη₀, (min_le_left _ _).trans_lt (half_lt_self hs)⟩
  refine (limsup_mul_log_le_of_contraction_steps hθ₀ hθ₁ hs hη₀ hK hε₀ hqη).trans ?_
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
  have hηz : η ≤ (z + s) / 2 := min_le_right _ _; linarith

/-- **Full stationary `HasLDP` from ball lower bounds and sublevel-distance upper bounds.** On a
pseudometric measurable space `H`, if `ν ε` is eventually a probability measure as `ε → 0⁺`, `J`
is a good rate function attaining `0`, finite-rate points satisfy eventual ball lower bounds, and
`δ`-complements of `rateSublevel J s` satisfy `limsup ≤ -s`, then
`HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal ν J`. -/
theorem hasLDP_of_ball_lower_and_sublevel_upper {H : Type*} [PseudoMetricSpace H]
    [MeasurableSpace H] {ν : ℝ → Measure H}
    (hprob : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsProbabilityMeasure (ν ε)) {J : H → ℝ≥0∞}
    (hJ : IsGoodRateFunction J) (hJ0 : ∃ x₀ : H, J x₀ = 0)
    (hlow : ∀ u : H, ∀ ⦃δ γ : ℝ⦄, 0 < δ → 0 < γ → J u ≠ ∞ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (Real.exp (-((J u).toReal + γ) / ε)) ≤ ν ε (Metric.ball u δ))
    (hub : ∀ ⦃s δ : ℝ⦄, 0 < s → 0 < δ →
      limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
        ENNReal.log (ν ε {u | δ ≤ Metric.infDist u (rateSublevel J s)}))
        (𝓝[>] (0 : ℝ)) ≤ -((s : ℝ) : EReal)) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal ν J where
  lowerSemicontinuous := hJ.lowerSemicontinuous
  lower_bound G hG := by
    rw [EReal.neg_le, EReal.coe_ennreal_iInf]
    simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]; intro u huG
    rcases eq_or_ne (J u) ∞ with hutop | hufin
    · simp [hutop]
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hG u huG
      have hJu_eq : -(J u : EReal) = ((-(J u).toReal : ℝ) : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hufin]
        rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.coe_neg]
      rw [hJu_eq]; refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hz; set γ : ℝ := -(J u).toReal - z
      refine coe_le_liminf_mul_ennrealLog_of_eventually_exp_le
        (Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ Real.toNNReal_pos.2 hε) ?_
      filter_upwards [self_mem_nhdsWithin, hlow u hδ_pos (by linarith : 0 < γ) hufin]
        with ε hε hε_ball
      have hz_eq : z = -((J u).toReal + γ) := by dsimp [γ]; ring
      rw [Real.coe_toNNReal ε hε.le, hz_eq]; exact hε_ball.trans (measure_mono hball)
  upper_bound C hC := by
    rcases C.eq_empty_or_nonempty with rfl | _
    · have hEq : (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (ν ε ∅)) =ᶠ[𝓝[>] 0]
          fun _ ↦ (⊥ : EReal) := Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ by
        dsimp only
        rw [measure_empty, ENNReal.log_zero, Real.coe_toNNReal ε hε.le,
          EReal.mul_bot_of_pos (EReal.coe_pos.2 hε)]
      rw [limsup_congr hEq, limsup_const_bot]; exact bot_le
    · have hle_zero : limsup (fun ε : ℝ ↦
          ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (ν ε C)) (𝓝[>] (0 : ℝ)) ≤ 0 := by
        refine (limsup_le_limsup (hprob.mono fun ε hprobε ↦ ?_)).trans_eq (limsup_const 0)
        have hC_le1 : ν ε C ≤ 1 := (measure_mono (subset_univ C)).trans_eq hprobε.measure_univ
        exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (Real.toNNReal ε).2)
          (by simpa using ENNReal.log_monotone hC_le1)
      refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
      rcases le_or_gt 0 z with hz0 | hzn
      · exact hle_zero.trans (EReal.coe_nonneg.2 hz0)
      · set s : ℝ := -z; have hs_pos : 0 < s := neg_pos.2 hzn
        have hlt_inf : ENNReal.ofReal s < ⨅ u ∈ C, J u := by
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
            max_eq_left hs_pos.le]
          have hz_eq : (z : EReal) = -((s : ℝ) : EReal) := (neg_neg (z : EReal)).symm
          rw [hz_eq] at hz; exact EReal.neg_lt_neg_iff.1 hz
        have hdisj : Disjoint (rateSublevel J s) C :=
          disjoint_left.2 fun u hu_sub huC ↦ not_lt_of_ge ((biInf_le _ huC).trans hu_sub) hlt_inf
        obtain ⟨δ, hδ_pos, hδ_sep⟩ :=
          exists_infDist_gt_of_isCompact_isClosed_disjoint (hJ.isCompact_rateSublevel s)
            (rateSublevel_nonempty_of_exists_eq_zero hJ0 s) hC hdisj
        have hsub : C ⊆ {u : H | δ ≤ Metric.infDist u (rateSublevel J s)} :=
          fun u huC ↦ hδ_sep u huC
        refine (limsup_le_limsup (Eventually.of_forall fun ε ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
            (EReal.coe_nonneg.2 (Real.toNNReal ε).2))).trans ?_
        exact (hub hs_pos hδ_pos).trans_eq (neg_neg (z : EReal))

/-- **Pointwise full `HasLDP` from `HasUniformFWLDP`.** For each fixed `x : X`, if `μ ε x` is
eventually a probability measure as `ε → 0⁺`, `HasUniformFWLDP μ I` implies
`HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal (fun ε ↦ μ ε x) (I x)`. -/
theorem HasUniformFWLDP.hasLDP {X Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    {μ : ℝ → X → Measure Y} {I : X → Y → ℝ≥0∞} (h : HasUniformFWLDP μ I) (x : X)
    (hprob : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsProbabilityMeasure (μ ε x)) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal (fun ε ↦ μ ε x) (I x) := by
  refine hasLDP_of_ball_lower_and_sublevel_upper hprob (h.isGoodRateFunction x)
    (h.nonempty_sublevel_zero x) (fun y δ γ hδ hγ hy_fin ↦ ?_) (fun s δ hs hδ ↦ ?_)
  · have hy_mem : y ∈ rateSublevel (I x) ((I x y).toReal + 1) := by
      rw [mem_rateSublevel_iff]; conv_lhs => rw [← ENNReal.ofReal_toReal hy_fin]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (h.eventually_lower_bound (by positivity) hδ hγ).mono fun ε hε ↦ hε x y hy_mem
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff] at hz; set γ : ℝ := z + s
    refine limsup_mul_ennrealLog_le_of_eventually_le_exp
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ Real.toNNReal_pos.2 hε) ?_
    filter_upwards [self_mem_nhdsWithin, h.eventually_upper_bound hs hδ (by linarith : 0 < γ)]
      with ε hε hε_ub
    have hz_eq : z = -(s - γ) := by dsimp [γ]; ring
    rw [Real.coe_toNNReal ε hε.le, hz_eq]; exact hε_ub x

end StationaryCriterion

/-! ### Concrete Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Degenerate singleton controlled-endpoint family `K T s = {(0 : ℝ)}` on `ℝ`. -/
def constZeroEndpointSet : ℝ → ℝ → Set ℝ := fun _ _ ↦ {(0 : ℝ)}

/-- Definitional expansion of `constZeroEndpointSet`. -/
theorem constZeroEndpointSet_def : constZeroEndpointSet = fun (_ _ : ℝ) ↦ {(0 : ℝ)} := by rfl

@[simp, grind =]
theorem constZeroEndpointSet_apply (T s : ℝ) : constZeroEndpointSet T s = {(0 : ℝ)} := by rfl

private lemma reachableSet_constZeroEndpointSet (s : ℝ) :
    reachableSet constZeroEndpointSet s = {(0 : ℝ)} := by
  ext u; simp only [mem_reachableSet_iff, constZeroEndpointSet_apply, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hu⟩ ↦ hu, fun hu ↦ ⟨1, zero_lt_one, hu⟩⟩

/-- The quasipotential of `constZeroEndpointSet` on `ℝ` is a good rate function. -/
theorem isGoodRateFunction_quasipotential_constZeroEndpointSet :
    IsGoodRateFunction (quasipotential constZeroEndpointSet) := by
  refine isGoodRateFunction_quasipotential (fun _ _ _ _ _ _ ↦ Subset.rfl) fun s _ ↦ ?_
  rw [reachableSet_constZeroEndpointSet, isClosed_singleton.closure_eq]; exact isCompact_singleton

/-- The quasipotential of `constZeroEndpointSet` vanishes uniquely at `0 : ℝ`. -/
theorem quasipotential_constZeroEndpointSet_eq_zero_iff {u : ℝ} :
    quasipotential constZeroEndpointSet u = 0 ↔ u = 0 := by
  refine quasipotential_eq_zero_iff (fun _ _ _ _ _ _ ↦ Subset.rfl) ?_
    fun ε hε ↦ ⟨1, zero_lt_one, ?_⟩
  · rw [reachableSet_constZeroEndpointSet]; exact mem_singleton 0
  · intro z hz; rw [reachableSet_constZeroEndpointSet, mem_singleton_iff] at hz; simpa [hz] using hε

/-- For every nonzero `u : ℝ`, `quasipotential constZeroEndpointSet u = ∞`. -/
theorem quasipotential_constZeroEndpointSet_eq_top_of_ne {u : ℝ} (hu : u ≠ 0) :
    quasipotential constZeroEndpointSet u = ∞ := by
  rw [quasipotential_apply, eq_top_iff]
  refine le_iSup₂_of_le (dist u 0) (dist_pos.2 hu)
    (le_iInf₂ fun s _ ↦ le_iInf fun ⟨z, hzb, hzr⟩ ↦ ?_)
  rw [reachableSet_constZeroEndpointSet, mem_singleton_iff] at hzr; subst hzr
  exact absurd (Metric.mem_ball.1 hzb) (by simp [dist_comm])

@[simp, grind =]
theorem quasipotential_constZeroEndpointSet_apply (u : ℝ) :
    quasipotential constZeroEndpointSet u = if u = 0 then 0 else ∞ := by
  by_cases hu : u = 0
  · subst hu; simp [quasipotential_constZeroEndpointSet_eq_zero_iff.2 rfl]
  · simp [hu, quasipotential_constZeroEndpointSet_eq_top_of_ne hu]

private lemma isGoodRateFunction_ite_singleton_real (x : ℝ) :
    IsGoodRateFunction (fun y : ℝ ↦ if y = x then (0 : ℝ≥0∞) else ∞) where
  lowerSemicontinuous := by
    convert isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator
      (s := ({x}ᶜ : Set ℝ)) (y := (∞ : ℝ≥0∞)) bot_le using 1
    ext y; simp [Set.indicator_apply, eq_comm]
  isCompact_sublevel α hα := by
    have hset : {y : ℝ | (if y = x then (0 : ℝ≥0∞) else ∞) ≤ α} = {x} := by
      ext y; by_cases hy : y = x <;> simp [hy, hα]
    rw [hset]; exact isCompact_singleton

/-- **Positive witness (state-dependent Dirac family over `ℝ`).** `μ ε x = Measure.dirac x`
satisfies `HasUniformFWLDP` uniformly over `ℝ` with `I x y = if y = x then 0 else ∞`. -/
theorem hasUniformFWLDP_dirac_id_real :
    HasUniformFWLDP (fun (_ : ℝ) (x : ℝ) ↦ Measure.dirac x)
      (fun (x y : ℝ) ↦ if y = x then (0 : ℝ≥0∞) else ∞) where
  isGoodRateFunction := isGoodRateFunction_ite_singleton_real
  nonempty_sublevel_zero x := ⟨x, by simp⟩
  lower_bound s η _ hη := by
    refine le_of_eq_of_le (liminf_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)).symm (liminf_le_liminf ?_)
    filter_upwards [self_mem_nhdsWithin] with ε _
    refine le_iInf₂ fun x φ ↦ le_iInf fun hφ ↦ ?_
    have hφx : φ = x := by by_contra hne; simp [rateSublevel, hne] at hφ
    rw [hφx]
    have hmeas : Measure.dirac x (Metric.ball x η) = 1 := by
      rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]; simp [Metric.mem_ball_self hη]
    simp [hmeas]
  upper_bound s₀ η _ hη := by
    refine (limsup_le_limsup ?_).trans (limsup_const_bot.le.trans bot_le)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine iSup₂_le fun x s ↦ iSup_le fun _ ↦ ?_
    have hsub : rateSublevel (fun y : ℝ ↦ if y = x then (0 : ℝ≥0∞) else ∞) s = {x} := by
      ext y; by_cases hy : y = x <;> simp [hy]
    have hnotMem : x ∉ {y : ℝ | η ≤ Metric.infDist y {x}} := by simp [hη.not_ge]
    have hclosed : IsClosed {y : ℝ | η ≤ Metric.infDist y {x}} :=
      isClosed_Ici.preimage (Metric.continuous_infDist_pt {x})
    have hmeas : Measure.dirac x {y : ℝ | η ≤ Metric.infDist y {x}} = 0 := by
      rw [Measure.dirac_apply' _ hclosed.measurableSet, Set.indicator_of_notMem hnotMem]
    rw [hsub, hmeas, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.2 hε)]; simp

/-- **Positive witness (constant Dirac family and quasipotential on `ℝ`).** The family
`μ ε x = Measure.dirac 0` satisfies `HasUniformFWLDP` with `quasipotential constZeroEndpointSet`. -/
theorem hasUniformFWLDP_dirac_zero_real :
    HasUniformFWLDP (fun (_ : ℝ) (_ : ℝ) ↦ Measure.dirac (0 : ℝ))
      (fun _ ↦ quasipotential constZeroEndpointSet) := by
  have hmap := hasUniformFWLDP_dirac_id_real.map_lipschitz (K := 0) (f := fun _ : ℝ ↦ (0 : ℝ))
    (LipschitzWith.const 0)
  have hmeas_eq : (fun (ε : ℝ) (x : ℝ) ↦ (Measure.dirac x).map (fun _ : ℝ ↦ (0 : ℝ))) =
      fun _ _ ↦ Measure.dirac (0 : ℝ) := by ext ε x s hs; simp [Measure.dirac_apply' _ hs]
  have hrate_eq : (fun x : ℝ ↦
        contractedRate (fun _ : ℝ ↦ (0 : ℝ)) (fun y : ℝ ↦ if y = x then (0 : ℝ≥0∞) else ∞)) =
      fun _ ↦ quasipotential constZeroEndpointSet := by
    ext x z
    by_cases hz : z = 0
    · subst hz
      exact (nonpos_iff_eq_zero.1 ((contractedRate_le (x := x)).trans (by simp))).trans (by simp)
    · rw [quasipotential_constZeroEndpointSet_apply, contractedRate_apply]; simp [hz, Ne.symm hz]
  rwa [hmeas_eq, hrate_eq] at hmap

/-- **Positive stationary LDP witness on `ℝ`.** `Measure.dirac (0 : ℝ)` satisfies `HasLDP` as
`ε → 0⁺` with good rate function `quasipotential constZeroEndpointSet`. -/
theorem hasLDP_dirac_zero_quasipotential_real :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal (fun _ ↦ Measure.dirac (0 : ℝ))
      (quasipotential constZeroEndpointSet) :=
  hasUniformFWLDP_dirac_zero_real.hasLDP 0 (Eventually.of_forall fun _ ↦ inferInstance)

/-- **Negative witness (failure of state-independent uniformity on `ℝ`).** `μ ε x = Measure.dirac x`
does not satisfy `HasUniformFWLDP` for any state-independent rate function `J : ℝ → ℝ≥0∞`. -/
theorem not_hasUniformFWLDP_dirac_id_const_rate (J : ℝ → ℝ≥0∞) :
    ¬ HasUniformFWLDP (fun (_ : ℝ) (x : ℝ) ↦ Measure.dirac x) (fun _ ↦ J) := by
  intro h
  obtain ⟨φ₀, hφ₀⟩ := h.nonempty_sublevel_zero 0
  have hmem : φ₀ ∈ rateSublevel J 1 := by simp [hφ₀]
  obtain ⟨ε, hlow⟩ := (h.eventually_lower_bound (s := 1) (d := 1 / 2) (γ := 1 / 2)
    zero_lt_one (by norm_num) (by norm_num)).exists
  have hbound := hlow (φ₀ + 1) φ₀ hmem
  have hnotBall : φ₀ + 1 ∉ Metric.ball φ₀ (1 / 2) := by rw [Metric.mem_ball, Real.dist_eq]; norm_num
  have hzero : Measure.dirac (φ₀ + 1) (Metric.ball φ₀ (1 / 2)) = 0 := by
    rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, Set.indicator_of_notMem hnotBall]
  rw [hzero] at hbound
  exact not_lt_of_ge hbound (ENNReal.ofReal_pos.2 (Real.exp_pos _))

/-- In particular, `μ ε x = Measure.dirac x` does not satisfy `HasUniformFWLDP` with
`quasipotential constZeroEndpointSet`. -/
theorem not_hasUniformFWLDP_dirac_id_quasipotential_real :
    ¬ HasUniformFWLDP (fun (_ : ℝ) (x : ℝ) ↦ Measure.dirac x)
        (fun _ ↦ quasipotential constZeroEndpointSet) :=
  not_hasUniformFWLDP_dirac_id_const_rate (quasipotential constZeroEndpointSet)

end Witnesses

end TauCeti.Probability
