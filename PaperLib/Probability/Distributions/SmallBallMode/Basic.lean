module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Small-Ball Mass Ratios and Null-Sequence Preliminaries

Foundational measure-theoretic and metric-space API for small-ball probability ratios on separable
metric probability spaces.

## Main declarations

- `ProbabilityTheory.IsNullSeq`: positive sequences of radii converging to `0`.
- `ProbabilityTheory.IsApproxSeq`: sequences in a topological space converging to a target point.
- `ProbabilityTheory.supBallMass`: supremal open-ball mass `⨆ x, μ (Metric.ball x r)`.
- `ProbabilityTheory.ballMassRatio`: extended-real ball-mass ratio `μ (B_r(u)) / μ (B_r(v))`
  with the tie convention `0 / 0 = 1` and `c / 0 = ⊤` for `c > 0`.
- `ProbabilityTheory.supBallMassRatio`: ratio of `μ (B_r(u))` to `supBallMass μ r`.
- `ProbabilityTheory.one_le_liminf_mul_of_one_le`: supermultiplicativity at threshold `1` for
  `Filter.liminf` in `ℝ≥0∞`.
- `ProbabilityTheory.one_le_liminf_nhdsWithin_Ioi_iff_forall_isNullSeq`: equivalence between
  continuous right-hand `liminf` as `r → 0⁺` and sequential `liminf` over all positive null
  sequences.
-/

open Filter MeasureTheory Metric Topology
open scoped ENNReal

namespace ProbabilityTheory

public section

section Sequences

/-- A positive null sequence of radii `(rₙ)` in `ℝ`: `rₙ > 0` for all `n` and `rₙ → 0`. -/
def IsNullSeq (r : ℕ → ℝ) : Prop :=
  (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 (0 : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.IsNullSeq`. -/
theorem isNullSeq_def (r : ℕ → ℝ) :
    IsNullSeq r ↔ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 (0 : ℝ)) :=
  Iff.rfl

theorem IsNullSeq.pos {r : ℕ → ℝ} (hr : IsNullSeq r) (n : ℕ) : 0 < r n :=
  hr.1 n

theorem IsNullSeq.tendsto {r : ℕ → ℝ} (hr : IsNullSeq r) : Tendsto r atTop (𝓝 (0 : ℝ)) :=
  hr.2

/-- A positive null sequence converges to `0` within `Set.Ioi 0`. -/
theorem IsNullSeq.tendsto_nhdsWithin_Ioi {r : ℕ → ℝ} (hr : IsNullSeq r) :
    Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr.2 (Eventually.of_forall hr.1)

/-- Any subsequence of a positive null sequence is a positive null sequence. -/
theorem IsNullSeq.comp_strictMono {r : ℕ → ℝ} (hr : IsNullSeq r) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsNullSeq (r ∘ φ) :=
  ⟨fun n ↦ hr.1 (φ n), hr.2.comp hφ.tendsto_atTop⟩

/-- A positive null sequence is eventually below any positive threshold. -/
theorem IsNullSeq.eventually_lt {r : ℕ → ℝ} (hr : IsNullSeq r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, r n < ε :=
  hr.2.eventually (gt_mem_nhds hε)

/-- Canonical witness of a positive null sequence: `n ↦ 1 / (n + 1)`. -/
theorem isNullSeq_inv_add_one : IsNullSeq (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  refine ⟨fun n ↦ by positivity, ?_⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- An approximating sequence `(uₙ)` converging to `u` in a topological space `X`. -/
def IsApproxSeq {X : Type*} [TopologicalSpace X] (u : X) (uSeq : ℕ → X) : Prop :=
  Tendsto uSeq atTop (𝓝 u)

/-- Definitional unfolding of `ProbabilityTheory.IsApproxSeq`. -/
theorem isApproxSeq_def {X : Type*} [TopologicalSpace X] (u : X) (uSeq : ℕ → X) :
    IsApproxSeq u uSeq ↔ Tendsto uSeq atTop (𝓝 u) :=
  Iff.rfl

theorem IsApproxSeq.tendsto {X : Type*} [TopologicalSpace X] {u : X} {uSeq : ℕ → X}
    (hu : IsApproxSeq u uSeq) : Tendsto uSeq atTop (𝓝 u) :=
  hu

/-- The constant sequence `n ↦ u` is an approximating sequence of `u`. -/
@[simp]
theorem isApproxSeq_const {X : Type*} [TopologicalSpace X] (u : X) :
    IsApproxSeq u (fun _ ↦ u) :=
  tendsto_const_nhds

/-- Any subsequence of an approximating sequence of `u` is an approximating sequence of `u`. -/
theorem IsApproxSeq.comp_strictMono {X : Type*} [TopologicalSpace X] {u : X} {uSeq : ℕ → X}
    (hu : IsApproxSeq u uSeq) {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsApproxSeq u (uSeq ∘ φ) :=
  hu.comp hφ.tendsto_atTop

/-- An approximating sequence of `u` in a metric space eventually enters every open ball around
`u`. -/
theorem IsApproxSeq.eventually_mem_ball {X : Type*} [MetricSpace X] {u : X} {uSeq : ℕ → X}
    (hu : IsApproxSeq u uSeq) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, uSeq n ∈ Metric.ball u ε :=
  hu.eventually (Metric.ball_mem_nhds u hε)

end Sequences

section Support

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- In a metric space, `x` belongs to the topological support of `μ` if and only if every open
ball centred at `x` has strictly positive `μ`-measure. -/
theorem mem_measureSupport_iff_ball_pos (μ : Measure X) (x : X) :
    x ∈ μ.support ↔ ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball x r) :=
  Metric.nhds_basis_ball.mem_measureSupport

/-- If `x ∉ μ.support`, then for any approximating sequence `uSeq → x` and positive null sequence
`r`, the open balls `B_{rₙ}(uₙ)` eventually have `μ`-measure `0`. -/
theorem eventually_measure_ball_eq_zero_of_notMem_support {μ : Measure X} {x : X}
    (hx : x ∉ μ.support) {uSeq : ℕ → X} (hu : IsApproxSeq x uSeq) {r : ℕ → ℝ}
    (hr : IsNullSeq r) : ∀ᶠ n in atTop, μ (Metric.ball (uSeq n) (r n)) = 0 := by
  obtain ⟨R, hRpos, hRzero⟩ := Metric.nhds_basis_ball.notMem_measureSupport.mp hx
  have h1 : ∀ᶠ n in atTop, uSeq n ∈ Metric.ball x (R / 2) := hu.eventually_mem_ball (half_pos hRpos)
  have h2 : ∀ᶠ n in atTop, r n < R / 2 := hr.eventually_lt (half_pos hRpos)
  filter_upwards [h1, h2] with n h1n h2n
  have hsub : Metric.ball (uSeq n) (r n) ⊆ Metric.ball x R := by
    intro y hy
    rw [Metric.mem_ball] at hy h1n ⊢
    have htri := dist_triangle y (uSeq n) x
    linarith
  exact measure_mono_null hsub hRzero

/-- Every probability measure on a separable metric space has nonempty topological support. -/
theorem measureSupport_nonempty [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : μ.support.Nonempty := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)

end Support

section SupBallMass

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The supremal radius-`r` open-ball mass `M_r^μ := ⨆ x ∈ X, μ (B_r(x))`. -/
noncomputable def supBallMass (μ : Measure X) (r : ℝ) : ℝ≥0∞ :=
  ⨆ x : X, μ (Metric.ball x r)

/-- Definitional unfolding of `ProbabilityTheory.supBallMass`. -/
theorem supBallMass_def (μ : Measure X) (r : ℝ) :
    supBallMass μ r = ⨆ x : X, μ (Metric.ball x r) := by
  rw [supBallMass]

/-- Every open ball mass is bounded above by `supBallMass`. -/
theorem measure_ball_le_supBallMass (μ : Measure X) (x : X) (r : ℝ) :
    μ (Metric.ball x r) ≤ supBallMass μ r :=
  le_iSup (fun y : X ↦ μ (Metric.ball y r)) x

/-- Upper-bound characterization of `supBallMass`. -/
theorem supBallMass_le_iff {μ : Measure X} {r : ℝ} {c : ℝ≥0∞} :
    supBallMass μ r ≤ c ↔ ∀ x : X, μ (Metric.ball x r) ≤ c :=
  iSup_le_iff

/-- `supBallMass μ r` is bounded above by the total mass `μ Set.univ`. -/
theorem supBallMass_le_measure_univ (μ : Measure X) (r : ℝ) :
    supBallMass μ r ≤ μ Set.univ :=
  supBallMass_le_iff.mpr fun _ ↦ measure_mono (Set.subset_univ _)

/-- For a probability measure, `supBallMass μ r ≤ 1`. -/
theorem supBallMass_le_one (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ) :
    supBallMass μ r ≤ 1 := by
  calc
    supBallMass μ r ≤ μ Set.univ := supBallMass_le_measure_univ μ r
    _ = 1 := measure_univ

/-- For a finite measure, `supBallMass μ r ≠ ⊤`. -/
theorem supBallMass_ne_top (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) :
    supBallMass μ r ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_ne_top μ Set.univ) (supBallMass_le_measure_univ μ r)

/-- `supBallMass μ r` is monotone in the radius `r`. -/
theorem supBallMass_mono (μ : Measure X) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    supBallMass μ r₁ ≤ supBallMass μ r₂ :=
  supBallMass_le_iff.mpr fun x ↦
    (measure_mono (Metric.ball_subset_ball h)).trans (measure_ball_le_supBallMass μ x r₂)

/-- For nonpositive radius `r ≤ 0`, every open ball is empty and `supBallMass μ r = 0`. -/
@[simp]
theorem supBallMass_eq_zero_of_nonpos (μ : Measure X) {r : ℝ} (hr : r ≤ 0) :
    supBallMass μ r = 0 := by
  refine nonpos_iff_eq_zero.mp (supBallMass_le_iff.mpr fun x ↦ ?_)
  rw [Metric.ball_eq_empty.mpr hr, measure_empty]

/-- On a separable metric probability space, `supBallMass μ r > 0` for every `r > 0`. -/
theorem supBallMass_pos [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    0 < supBallMass μ r := by
  obtain ⟨x, hx⟩ := measureSupport_nonempty μ
  exact lt_of_lt_of_le ((mem_measureSupport_iff_ball_pos μ x).mp hx r hr)
    (measure_ball_le_supBallMass μ x r)

/-- On a separable metric probability space, `supBallMass μ r ≠ 0` for every `r > 0`. -/
theorem supBallMass_ne_zero [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    supBallMass μ r ≠ 0 :=
  (supBallMass_pos μ hr).ne'

/-- Scaling a measure by a constant `c` scales `supBallMass` by `c`. -/
theorem supBallMass_smul (c : ℝ≥0∞) (μ : Measure X) (r : ℝ) :
    supBallMass (c • μ) r = c * supBallMass μ r := by
  simp only [supBallMass_def, smul_apply, smul_eq_mul, ENNReal.mul_iSup]

/-- Pushforward by a surjective isometry preserves `supBallMass`. -/
theorem supBallMass_map_isometryEquiv {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (μ : Measure X) (e : X ≃ᵢ Y) (r : ℝ) :
    supBallMass (μ.map e) r = supBallMass μ r := by
  have he : Measurable e := e.continuous.measurable
  simp only [supBallMass_def]
  apply le_antisymm
  · refine iSup_le fun y ↦ ?_
    rw [Measure.map_apply he Metric.isOpen_ball.measurableSet, e.preimage_ball]
    exact le_iSup (fun x : X ↦ μ (Metric.ball x r)) (e.symm y)
  · refine iSup_le fun x ↦ ?_
    have hball : e ⁻¹' Metric.ball (e x) r = Metric.ball x r := by
      ext z
      simp [Metric.mem_ball]
    calc
      μ (Metric.ball x r) = μ (e ⁻¹' Metric.ball (e x) r) := by rw [hball]
      _ = (μ.map e) (Metric.ball (e x) r) :=
        (Measure.map_apply he Metric.isOpen_ball.measurableSet).symm
      _ ≤ ⨆ y : Y, (μ.map e) (Metric.ball y r) :=
        le_iSup (fun y : Y ↦ (μ.map e) (Metric.ball y r)) (e x)

end SupBallMass

section BallMassRatio

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The small-ball mass ratio `R_r^μ(u, v) = μ(B_r(u)) / μ(B_r(v))` in `ℝ≥0∞`, with the convention
`c / 0 = ⊤` for `c > 0` and `0 / 0 = 1`. -/
noncomputable def ballMassRatio (μ : Measure X) (u v : X) (r : ℝ) : ℝ≥0∞ :=
  if μ (Metric.ball v r) = 0 then
    if μ (Metric.ball u r) = 0 then 1 else ⊤
  else
    μ (Metric.ball u r) / μ (Metric.ball v r)

/-- Definitional unfolding of `ProbabilityTheory.ballMassRatio`. -/
theorem ballMassRatio_def (μ : Measure X) (u v : X) (r : ℝ) :
    ballMassRatio μ u v r =
      if μ (Metric.ball v r) = 0 then
        if μ (Metric.ball u r) = 0 then 1 else ⊤
      else
        μ (Metric.ball u r) / μ (Metric.ball v r) := by
  rw [ballMassRatio]

/-- When the denominator ball has positive measure, `ballMassRatio` is the usual quotient. -/
theorem ballMassRatio_eq_div {μ : Measure X} {u v : X} {r : ℝ}
    (hv : μ (Metric.ball v r) ≠ 0) :
    ballMassRatio μ u v r = μ (Metric.ball u r) / μ (Metric.ball v r) := by
  simp [ballMassRatio_def, hv]

/-- The `0 / 0 = 1` convention for `ballMassRatio`. -/
theorem ballMassRatio_eq_one_of_zero_zero {μ : Measure X} {u v : X} {r : ℝ}
    (hu : μ (Metric.ball u r) = 0) (hv : μ (Metric.ball v r) = 0) :
    ballMassRatio μ u v r = 1 := by
  simp [ballMassRatio_def, hu, hv]

/-- The `c / 0 = ⊤` (`c > 0`) convention for `ballMassRatio`. -/
theorem ballMassRatio_eq_top_of_pos_zero {μ : Measure X} {u v : X} {r : ℝ}
    (hu : μ (Metric.ball u r) ≠ 0) (hv : μ (Metric.ball v r) = 0) :
    ballMassRatio μ u v r = ⊤ := by
  simp [ballMassRatio_def, hu, hv]

/-- If the numerator ball has zero measure and the denominator ball has positive measure, then
`ballMassRatio = 0`. -/
theorem ballMassRatio_eq_zero_of_zero_pos {μ : Measure X} {u v : X} {r : ℝ}
    (hu : μ (Metric.ball u r) = 0) (hv : μ (Metric.ball v r) ≠ 0) :
    ballMassRatio μ u v r = 0 := by
  simp [ballMassRatio_def, hu, hv]

/-- Self-ratio of a point is always `1` for any finite measure. -/
@[simp]
theorem ballMassRatio_self (μ : Measure X) [IsFiniteMeasure μ] (u : X) (r : ℝ) :
    ballMassRatio μ u u r = 1 := by
  rw [ballMassRatio_def]
  split_ifs with h
  · rfl
  · exact ENNReal.div_self h (measure_ne_top μ _)

/-- Monotonicity of `ballMassRatio` in the numerator ball mass. -/
theorem ballMassRatio_mono_left {μ : Measure X} {u₁ u₂ v : X} {r : ℝ}
    (h : μ (Metric.ball u₁ r) ≤ μ (Metric.ball u₂ r)) :
    ballMassRatio μ u₁ v r ≤ ballMassRatio μ u₂ v r := by
  by_cases hv : μ (Metric.ball v r) = 0
  · by_cases hu₁ : μ (Metric.ball u₁ r) = 0
    · by_cases hu₂ : μ (Metric.ball u₂ r) = 0
      · simp [ballMassRatio_def, hv, hu₁, hu₂]
      · simp [ballMassRatio_def, hv, hu₁, hu₂]
    · have hu₂ : μ (Metric.ball u₂ r) ≠ 0 := fun h0 ↦
        hu₁ (nonpos_iff_eq_zero.mp (h.trans_eq h0))
      simp [ballMassRatio_def, hv, hu₁, hu₂]
  · rw [ballMassRatio_eq_div hv, ballMassRatio_eq_div hv]
    exact ENNReal.div_le_div_right h _

/-- Antitonicity of `ballMassRatio` in the denominator ball mass. -/
theorem ballMassRatio_anti_right {μ : Measure X} {u v₁ v₂ : X} {r : ℝ}
    (h : μ (Metric.ball v₁ r) ≤ μ (Metric.ball v₂ r)) :
    ballMassRatio μ u v₂ r ≤ ballMassRatio μ u v₁ r := by
  by_cases hv₂ : μ (Metric.ball v₂ r) = 0
  · have hv₁ : μ (Metric.ball v₁ r) = 0 := nonpos_iff_eq_zero.mp (h.trans_eq hv₂)
    simp [ballMassRatio_def, hv₁, hv₂]
  · by_cases hv₁ : μ (Metric.ball v₁ r) = 0
    · by_cases hu : μ (Metric.ball u r) = 0
      · rw [ballMassRatio_eq_zero_of_zero_pos hu hv₂, ballMassRatio_eq_one_of_zero_zero hu hv₁]
        exact zero_le_one
      · rw [ballMassRatio_eq_top_of_pos_zero hu hv₁]
        exact le_top
    · rw [ballMassRatio_eq_div hv₂, ballMassRatio_eq_div hv₁]
      exact ENNReal.div_le_div_left h _

/-- Characterization of `1 ≤ ballMassRatio μ u v r` for finite measures: it holds if and only if
`μ (B_r(v)) ≤ μ (B_r(u))`. -/
theorem one_le_ballMassRatio_iff (μ : Measure X) [IsFiniteMeasure μ] (u v : X) (r : ℝ) :
    1 ≤ ballMassRatio μ u v r ↔ μ (Metric.ball v r) ≤ μ (Metric.ball u r) := by
  rw [ballMassRatio_def]
  split_ifs with hv hu
  · simp [hv, hu]
  · simp [hv]
  · rw [ENNReal.le_div_iff_mul_le (Or.inl hv) (Or.inl (measure_ne_top μ _)), one_mul]

/-- Unconditional sub-chaining inequality for `ballMassRatio` in `ℝ≥0∞`:
`R_r^μ(u, v) * R_r^μ(v, w) ≤ R_r^μ(u, w)` holds in all zero/nonzero cases. -/
theorem ballMassRatio_mul_le (μ : Measure X) [IsFiniteMeasure μ] (u v w : X) (r : ℝ) :
    ballMassRatio μ u v r * ballMassRatio μ v w r ≤ ballMassRatio μ u w r := by
  set a := μ (Metric.ball u r)
  set b := μ (Metric.ball v r)
  set c := μ (Metric.ball w r)
  have hb_top : b ≠ ⊤ := measure_ne_top μ _
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · by_cases ha : a = 0
      · simp [ballMassRatio_def, a, b, c, ha, hb, hc]
      · simp [ballMassRatio_def, a, b, c, ha, hb, hc]
    · by_cases ha : a = 0
      · simp [ballMassRatio_def, a, b, c, ha, hb, hc]
      · rw [ballMassRatio_eq_div hb, ballMassRatio_eq_top_of_pos_zero hb hc,
          ballMassRatio_eq_top_of_pos_zero ha hc]
        exact le_top
  · by_cases hb : b = 0
    · rw [ballMassRatio_eq_zero_of_zero_pos hb hc, mul_zero]
      exact bot_le
    · rw [ballMassRatio_eq_div hb, ballMassRatio_eq_div hc, ballMassRatio_eq_div hc]
      have hmul : a / b * (b / c) = a / c := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc b⁻¹ b c⁻¹, ENNReal.inv_mul_cancel hb hb_top, one_mul]
      exact hmul.le

/-- Exact chaining identity when the intermediate and denominator balls have positive measure. -/
theorem ballMassRatio_mul_eq {μ : Measure X} [IsFiniteMeasure μ] {u v w : X} {r : ℝ}
    (hv : μ (Metric.ball v r) ≠ 0) (hw : μ (Metric.ball w r) ≠ 0) :
    ballMassRatio μ u v r * ballMassRatio μ v w r = ballMassRatio μ u w r := by
  rw [ballMassRatio_eq_div hv, ballMassRatio_eq_div hw, ballMassRatio_eq_div hw,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← mul_assoc (μ (Metric.ball v r))⁻¹ (μ (Metric.ball v r)) (μ (Metric.ball w r))⁻¹,
    ENNReal.inv_mul_cancel hv (measure_ne_top μ _), one_mul]

/-- Scaling a measure by a positive finite constant preserves `ballMassRatio`. -/
theorem ballMassRatio_smul {μ : Measure X} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (u v : X) (r : ℝ) :
    ballMassRatio (c • μ) u v r = ballMassRatio μ u v r := by
  by_cases hv : μ (Metric.ball v r) = 0
  · have hcv : (c • μ) (Metric.ball v r) = 0 := by simp [smul_apply, hv]
    by_cases hu : μ (Metric.ball u r) = 0
    · have hcu : (c • μ) (Metric.ball u r) = 0 := by simp [smul_apply, hu]
      rw [ballMassRatio_eq_one_of_zero_zero hcu hcv, ballMassRatio_eq_one_of_zero_zero hu hv]
    · have hcu : (c • μ) (Metric.ball u r) ≠ 0 := by simp [smul_apply, hc0, hu]
      rw [ballMassRatio_eq_top_of_pos_zero hcu hcv, ballMassRatio_eq_top_of_pos_zero hu hv]
  · have hcv : (c • μ) (Metric.ball v r) ≠ 0 := by simp [smul_apply, hc0, hv]
    rw [ballMassRatio_eq_div hcv, ballMassRatio_eq_div hv, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact ENNReal.mul_div_mul_left _ _ hc0 hctop

/-- Pushforward by a surjective isometry preserves `ballMassRatio`. -/
theorem ballMassRatio_map_isometryEquiv {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (μ : Measure X) (e : X ≃ᵢ Y) (u v : X) (r : ℝ) :
    ballMassRatio (μ.map e) (e u) (e v) r = ballMassRatio μ u v r := by
  have he : Measurable e := e.continuous.measurable
  have hball : ∀ x : X, (μ.map e) (Metric.ball (e x) r) = μ (Metric.ball x r) := fun x ↦ by
    rw [Measure.map_apply he Metric.isOpen_ball.measurableSet]
    congr 1
    ext z
    simp [Metric.mem_ball]
  simp only [ballMassRatio_def, hball]

/-- The ratio `R_r^μ(u, sup) = μ(B_r(u)) / M_r^μ` in `ℝ≥0∞`, with the same `0/0 = 1` convention. -/
noncomputable def supBallMassRatio (μ : Measure X) (u : X) (r : ℝ) : ℝ≥0∞ :=
  if supBallMass μ r = 0 then
    if μ (Metric.ball u r) = 0 then 1 else ⊤
  else
    μ (Metric.ball u r) / supBallMass μ r

/-- Definitional unfolding of `ProbabilityTheory.supBallMassRatio`. -/
theorem supBallMassRatio_def (μ : Measure X) (u : X) (r : ℝ) :
    supBallMassRatio μ u r =
      if supBallMass μ r = 0 then
        if μ (Metric.ball u r) = 0 then 1 else ⊤
      else
        μ (Metric.ball u r) / supBallMass μ r := by
  rw [supBallMassRatio]

/-- When `supBallMass μ r ≠ 0`, `supBallMassRatio` is the direct quotient `μ(B_r(u)) / M_r^μ`. -/
theorem supBallMassRatio_eq_div {μ : Measure X} {u : X} {r : ℝ}
    (hM : supBallMass μ r ≠ 0) :
    supBallMassRatio μ u r = μ (Metric.ball u r) / supBallMass μ r := by
  simp [supBallMassRatio_def, hM]

/-- On a separable metric probability space with `r > 0`, `supBallMassRatio` is the direct
quotient `μ(B_r(u)) / M_r^μ`. -/
theorem supBallMassRatio_eq_div_of_pos [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (u : X) {r : ℝ} (hr : 0 < r) :
    supBallMassRatio μ u r = μ (Metric.ball u r) / supBallMass μ r :=
  supBallMassRatio_eq_div (supBallMass_ne_zero μ hr)

/-- `supBallMassRatio μ u r ≤ 1` always holds. -/
theorem supBallMassRatio_le_one (μ : Measure X) (u : X) (r : ℝ) :
    supBallMassRatio μ u r ≤ 1 := by
  rw [supBallMassRatio_def]
  split_ifs with hM hu
  · exact le_rfl
  · exact absurd (nonpos_iff_eq_zero.mp ((measure_ball_le_supBallMass μ u r).trans_eq hM)) hu
  · exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_ball_le_supBallMass μ u r)

/-- `supBallMassRatio μ u r ≤ ballMassRatio μ u v r` for every comparison point `v`. -/
theorem supBallMassRatio_le_ballMassRatio (μ : Measure X) (u v : X) (r : ℝ) :
    supBallMassRatio μ u r ≤ ballMassRatio μ u v r := by
  by_cases hM : supBallMass μ r = 0
  · have hu : μ (Metric.ball u r) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_ball_le_supBallMass μ u r).trans_eq hM)
    have hv : μ (Metric.ball v r) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_ball_le_supBallMass μ v r).trans_eq hM)
    simp [supBallMassRatio_def, ballMassRatio_def, hM, hu, hv]
  · by_cases hv : μ (Metric.ball v r) = 0
    · by_cases hu : μ (Metric.ball u r) = 0
      · rw [supBallMassRatio_eq_div hM, hu, ENNReal.zero_div,
          ballMassRatio_eq_one_of_zero_zero hu hv]
        exact zero_le_one
      · rw [ballMassRatio_eq_top_of_pos_zero hu hv]
        exact le_top
    · rw [supBallMassRatio_eq_div hM, ballMassRatio_eq_div hv]
      exact ENNReal.div_le_div_left (measure_ball_le_supBallMass μ v r) _

/-- Unconditional chaining inequality `R_r^μ(u, v) * R_r^μ(v, sup) ≤ R_r^μ(u, sup)`. -/
theorem ballMassRatio_mul_supBallMassRatio_le (μ : Measure X) [IsFiniteMeasure μ]
    (u v : X) (r : ℝ) :
    ballMassRatio μ u v r * supBallMassRatio μ v r ≤ supBallMassRatio μ u r := by
  by_cases hM : supBallMass μ r = 0
  · have hu : μ (Metric.ball u r) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_ball_le_supBallMass μ u r).trans_eq hM)
    have hv : μ (Metric.ball v r) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_ball_le_supBallMass μ v r).trans_eq hM)
    simp [ballMassRatio_def, supBallMassRatio_def, hM, hu, hv]
  · by_cases hv : μ (Metric.ball v r) = 0
    · rw [supBallMassRatio_eq_div hM, hv, ENNReal.zero_div, mul_zero]
      exact bot_le
    · rw [ballMassRatio_eq_div hv, supBallMassRatio_eq_div hM, supBallMassRatio_eq_div hM]
      have hmul : μ (Metric.ball u r) / μ (Metric.ball v r) *
          (μ (Metric.ball v r) / supBallMass μ r) = μ (Metric.ball u r) / supBallMass μ r := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc (μ (Metric.ball v r))⁻¹ (μ (Metric.ball v r)) (supBallMass μ r)⁻¹,
          ENNReal.inv_mul_cancel hv (measure_ne_top μ _), one_mul]
      exact hmul.le

/-- Scaling a measure by a positive finite constant preserves `supBallMassRatio`. -/
theorem supBallMassRatio_smul {μ : Measure X} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (u : X) (r : ℝ) :
    supBallMassRatio (c • μ) u r = supBallMassRatio μ u r := by
  by_cases hM : supBallMass μ r = 0
  · have hcM : supBallMass (c • μ) r = 0 := by rw [supBallMass_smul, hM, mul_zero]
    have hu : μ (Metric.ball u r) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_ball_le_supBallMass μ u r).trans_eq hM)
    have hcu : (c • μ) (Metric.ball u r) = 0 := by simp [smul_apply, hu]
    simp [supBallMassRatio_def, hM, hcM, hu, hcu]
  · have hcM : supBallMass (c • μ) r ≠ 0 := by rw [supBallMass_smul]; exact mul_ne_zero hc0 hM
    rw [supBallMassRatio_eq_div hcM, supBallMassRatio_eq_div hM, supBallMass_smul, smul_apply,
      smul_eq_mul]
    exact ENNReal.mul_div_mul_left _ _ hc0 hctop

/-- Pushforward by a surjective isometry preserves `supBallMassRatio`. -/
theorem supBallMassRatio_map_isometryEquiv {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (μ : Measure X) (e : X ≃ᵢ Y) (u : X) (r : ℝ) :
    supBallMassRatio (μ.map e) (e u) r = supBallMassRatio μ u r := by
  have he : Measurable e := e.continuous.measurable
  have hball : (μ.map e) (Metric.ball (e u) r) = μ (Metric.ball u r) := by
    rw [Measure.map_apply he Metric.isOpen_ball.measurableSet]
    congr 1
    ext z
    simp [Metric.mem_ball]
  simp only [supBallMassRatio_def, supBallMass_map_isometryEquiv, hball]

/-- Conditioning `μ` on a measurable set `A` containing `B_r(u)` and `B_r(v)` with `0 < μ A < ∞`
preserves `ballMassRatio`. -/
theorem ballMassRatio_cond_of_ball_subset {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) {u v : X} {r : ℝ}
    (hu : Metric.ball u r ⊆ A) (hv : Metric.ball v r ⊆ A) :
    ballMassRatio (ProbabilityTheory.cond μ A) u v r = ballMassRatio μ u v r := by
  have hμA_top : μ A ≠ ⊤ := measure_ne_top μ A
  have hcond_u : ProbabilityTheory.cond μ A (Metric.ball u r) = (μ A)⁻¹ * μ (Metric.ball u r) := by
    rw [cond_apply hA, Set.inter_eq_right.mpr hu]
  have hcond_v : ProbabilityTheory.cond μ A (Metric.ball v r) = (μ A)⁻¹ * μ (Metric.ball v r) := by
    rw [cond_apply hA, Set.inter_eq_right.mpr hv]
  have hinv0 : (μ A)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hμA_top
  have hinv_top : (μ A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμA
  by_cases hv0 : μ (Metric.ball v r) = 0
  · have hcv0 : ProbabilityTheory.cond μ A (Metric.ball v r) = 0 := by rw [hcond_v, hv0, mul_zero]
    by_cases hu0 : μ (Metric.ball u r) = 0
    · have hcu0 : ProbabilityTheory.cond μ A (Metric.ball u r) = 0 := by
        rw [hcond_u, hu0, mul_zero]
      rw [ballMassRatio_eq_one_of_zero_zero hcu0 hcv0, ballMassRatio_eq_one_of_zero_zero hu0 hv0]
    · have hcu0 : ProbabilityTheory.cond μ A (Metric.ball u r) ≠ 0 := by
        rw [hcond_u]; exact mul_ne_zero hinv0 hu0
      rw [ballMassRatio_eq_top_of_pos_zero hcu0 hcv0, ballMassRatio_eq_top_of_pos_zero hu0 hv0]
  · have hcv0 : ProbabilityTheory.cond μ A (Metric.ball v r) ≠ 0 := by
      rw [hcond_v]; exact mul_ne_zero hinv0 hv0
    rw [ballMassRatio_eq_div hcv0, ballMassRatio_eq_div hv0, hcond_u, hcond_v]
    exact ENNReal.mul_div_mul_left _ _ hinv0 hinv_top

end BallMassRatio

section LiminfHelpers

private lemma exists_lt_mul_lt_of_lt_mul {x y c : ℝ≥0∞} (hc : c < x * y) :
    ∃ a < x, ∃ b < y, c < a * b := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hc
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hc
  have hctop : c ≠ ⊤ := ne_top_of_lt hc
  by_cases hx : x = ⊤
  · subst hx
    obtain ⟨b, hb0, hby⟩ : ∃ b : ℝ≥0∞, 0 < b ∧ b < y := by
      obtain ⟨b, hb1, hb2⟩ := exists_between (pos_iff_ne_zero.mpr hy0)
      exact ⟨b, hb1, hb2⟩
    have hb_top : b ≠ ⊤ := ne_top_of_lt hby
    refine ⟨c / b + 1,
      ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top hctop hb0.ne', ENNReal.one_lt_top⟩,
      b, hby, ?_⟩
    rw [add_mul, one_mul, ENNReal.div_mul_cancel hb0.ne' hb_top]
    exact ENNReal.lt_add_right hctop hb0.ne'
  · by_cases hy : y = ⊤
    · subst hy
      obtain ⟨a, ha0, hax⟩ : ∃ a : ℝ≥0∞, 0 < a ∧ a < x := by
        obtain ⟨a, ha1, ha2⟩ := exists_between (pos_iff_ne_zero.mpr hx0)
        exact ⟨a, ha1, ha2⟩
      have ha_top : a ≠ ⊤ := ne_top_of_lt hax
      refine ⟨a, hax, c / a + 1,
        ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top hctop ha0.ne', ENNReal.one_lt_top⟩, ?_⟩
      rw [mul_add, mul_one, mul_comm a (c / a), ENNReal.div_mul_cancel ha0.ne' ha_top]
      exact ENNReal.lt_add_right hctop ha0.ne'
    · have hcx : c / y < x := (ENNReal.div_lt_iff (Or.inl hy0) (Or.inl hy)).mpr hc
      obtain ⟨a, hca, hax⟩ := exists_between hcx
      have ha_pos : 0 < a := lt_of_le_of_lt bot_le hca
      have ha_top : a ≠ ⊤ := ne_top_of_lt hax
      have hcy : c / a < y := by
        rw [ENNReal.div_lt_iff (Or.inl ha_pos.ne') (Or.inl ha_top)]
        rw [mul_comm]
        exact (ENNReal.div_lt_iff (Or.inl hy0) (Or.inl hy)).mp hca
      obtain ⟨b, hcb, hby⟩ := exists_between hcy
      refine ⟨a, hax, b, hby, ?_⟩
      rw [mul_comm]
      exact (ENNReal.div_lt_iff (Or.inl ha_pos.ne') (Or.inl ha_top)).mp hcb

/-- Characterization of `c ≤ Filter.liminf f l` in `ℝ≥0∞`: it holds if and only if for every
`a < c`, `a ≤ f x` eventually along `l`. -/
theorem le_liminf_iff_forall_lt {α : Type*} {l : Filter α} {f : α → ℝ≥0∞} {c : ℝ≥0∞} :
    c ≤ Filter.liminf f l ↔ ∀ a : ℝ≥0∞, a < c → ∀ᶠ x in l, a ≤ f x := by
  constructor
  · intro hc a ha
    exact (eventually_lt_of_lt_liminf (lt_of_lt_of_le ha hc)).mono fun _ hx ↦ le_of_lt hx
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    have hle : a ≤ Filter.liminf f l := le_liminf_of_le (by isBoundedDefault) (h a ha2)
    exact not_lt_of_ge hle ha1

/-- Supermultiplicativity of `Filter.liminf` in `ℝ≥0∞`:
`liminf f * liminf g ≤ liminf (f * g)` along any filter `l`. -/
theorem liminf_mul_le_liminf_mul {α : Type*} {l : Filter α} (f g : α → ℝ≥0∞) :
    Filter.liminf f l * Filter.liminf g l ≤ Filter.liminf (fun x ↦ f x * g x) l := by
  rw [le_liminf_iff_forall_lt]
  intro c hc
  obtain ⟨a, ha, b, hb, hcab⟩ := exists_lt_mul_lt_of_lt_mul hc
  have hfa := eventually_lt_of_lt_liminf ha
  have hgb := eventually_lt_of_lt_liminf hb
  filter_upwards [hfa, hgb] with x hfx hgx
  exact (le_of_lt hcab).trans (mul_le_mul' (le_of_lt hfx) (le_of_lt hgx))

/-- If `1 ≤ liminf f` and `1 ≤ liminf g` in `ℝ≥0∞`, then `1 ≤ liminf (f * g)`. -/
theorem one_le_liminf_mul_of_one_le {α : Type*} {l : Filter α} {f g : α → ℝ≥0∞}
    (hf : 1 ≤ Filter.liminf f l) (hg : 1 ≤ Filter.liminf g l) :
    1 ≤ Filter.liminf (fun x ↦ f x * g x) l := by
  calc
    (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
    _ ≤ Filter.liminf f l * Filter.liminf g l := mul_le_mul' hf hg
    _ ≤ Filter.liminf (fun x ↦ f x * g x) l := liminf_mul_le_liminf_mul f g

/-- For any function `f : ℝ → ℝ≥0∞` and threshold `c : ℝ≥0∞`, `c ≤ liminf_{r → 0⁺} f(r)` holds
if and only if `c ≤ liminf_{n → ∞} f(rₙ)` for every positive null sequence `r`. -/
theorem le_liminf_nhdsWithin_Ioi_iff_forall_isNullSeq (f : ℝ → ℝ≥0∞) (c : ℝ≥0∞) :
    c ≤ Filter.liminf f (𝓝[>] (0 : ℝ)) ↔
      ∀ r : ℕ → ℝ, IsNullSeq r → c ≤ Filter.liminf (fun n ↦ f (r n)) atTop := by
  constructor
  · intro h r hr
    rw [le_liminf_iff_forall_lt] at h ⊢
    intro a ha
    exact hr.tendsto_nhdsWithin_Ioi.eventually (h a ha)
  · intro h
    rw [le_liminf_iff_forall_lt]
    intro a ha
    by_contra hnot
    have hfreq : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((n : ℝ) + 1) ∧ f t < a := by
      intro n
      have hmem : Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by positivity)
      by_contra hnone
      push Not at hnone
      apply hnot
      filter_upwards [hmem] with t ht
      exact hnone t ht.1 ht.2
    choose r hr_pos hr_lt hr_f using hfreq
    have hr_null : IsNullSeq r := by
      refine ⟨hr_pos, squeeze_zero (fun n ↦ (hr_pos n).le) (fun n ↦ (hr_lt n).le) ?_⟩
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := (le_liminf_iff_forall_lt.mp (h r hr_null)) a ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
    exact not_lt_of_ge (hN N le_rfl) (hr_f N)

/-- Specialization of `le_liminf_nhdsWithin_Ioi_iff_forall_isNullSeq` to threshold `1`. -/
theorem one_le_liminf_nhdsWithin_Ioi_iff_forall_isNullSeq (f : ℝ → ℝ≥0∞) :
    1 ≤ Filter.liminf f (𝓝[>] (0 : ℝ)) ↔
      ∀ r : ℕ → ℝ, IsNullSeq r → 1 ≤ Filter.liminf (fun n ↦ f (r n)) atTop :=
  le_liminf_nhdsWithin_Ioi_iff_forall_isNullSeq f 1

end LiminfHelpers

section Witnesses

/-- Concrete witness of `supBallMass`, `ballMassRatio`, and `supBallMassRatio` for `Measure.dirac`
on `ℝ`. -/
theorem dirac_zero_ballMassRatio_witness :
    supBallMass (Measure.dirac (0 : ℝ)) 1 = 1 ∧
      ballMassRatio (Measure.dirac (0 : ℝ)) 0 2 1 = ⊤ ∧
      ballMassRatio (Measure.dirac (0 : ℝ)) 2 3 1 = 1 ∧
      supBallMassRatio (Measure.dirac (0 : ℝ)) 0 1 = 1 := by
  have h0 : Measure.dirac (0 : ℝ) (Metric.ball 0 1) = 1 := by
    simp [Metric.mem_ball]
  have h2 : Measure.dirac (0 : ℝ) (Metric.ball 2 1) = 0 := by
    have hnot : (0 : ℝ) ∉ Metric.ball (2 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq]
      norm_num
    simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, hnot]
  have h3 : Measure.dirac (0 : ℝ) (Metric.ball 3 1) = 0 := by
    have hnot : (0 : ℝ) ∉ Metric.ball (3 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq]
      norm_num
    simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, hnot]
  have hsup : supBallMass (Measure.dirac (0 : ℝ)) 1 = 1 := by
    apply le_antisymm (supBallMass_le_one _ 1)
    rw [← h0]
    exact measure_ball_le_supBallMass _ 0 1
  refine ⟨hsup, ?_, ?_, ?_⟩
  · rw [ballMassRatio_eq_top_of_pos_zero (by simp [h0]) h2]
  · rw [ballMassRatio_eq_one_of_zero_zero h2 h3]
  · rw [supBallMassRatio_eq_div (by simp [hsup]), h0, hsup, div_one]

end Witnesses

end

end ProbabilityTheory
