module

public import PaperLib.Topology.MetricSpace.Doubling
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Borel-Regular and Globally Doubling Metric Measure Spaces

This module develops two canonical Layer 3 measure-theoretic interfaces on pseudometric spaces:
Borel-regular metric measure spaces (`MeasureTheory.IsBorelRegularMetricMeasure`), where every
subset has a Borel superset of equal measure and every open ball of positive radius has strictly
positive finite measure; and globally closed-ball doubling metric measure spaces
(`MeasureTheory.IsDoublingMetricMeasureWith` and `MeasureTheory.IsDoublingMetricMeasure`), where
every closed ball of positive radius has strictly positive finite measure and satisfies the uniform
global doubling inequality $\mu(\overline{B}(x, 2r)) \le \gamma\,\mu(\overline{B}(x, r))$ for a
constant $\gamma \ge 1$.

We establish multi-scale dyadic and center-shift measure bounds (in both
$\mathbb{R}_{\ge 0}\cup\{\infty\}$ and real-valued $\mu.\mathrm{real}$ forms), uniform positive
lower bounds on closed-ball measures over arbitrary bounded subsets, and the geometric and
measure-theoretic bridge theorems: every globally doubling metric measure space (with open sets
measurable) is metric doubling (`Metric.IsDoubling`), separable, second countable, and proper when
complete, while unconditionally being $\sigma$-finite, uniformly locally doubling
(`IsUnifLocDoublingMeasure`), positive on nonempty open sets, and locally finite. Concrete positive
witnesses on finite-dimensional real normed spaces (including $\mathbb{R}$ and Euclidean spaces
$\mathbb{R}^n$) and negative witnesses (zero measures and the finite factorial atomic measure
$\sum_{n=0}^\infty (n!)^{-1}\delta_{2^{-n}}$ on $\mathbb{R}$) confirm non-vacuity and
non-tautology.

## Main declarations

- `IsBorelRegularMetricMeasure`, `isBorelRegularMetricMeasure_iff`,
  `IsBorelRegularMetricMeasure.toIsOpenPosMeasure`,
  `IsBorelRegularMetricMeasure.toIsLocallyFiniteMeasure`,
  `IsBorelRegularMetricMeasure.measure_ball_pos`,
  `IsBorelRegularMetricMeasure.measure_ball_lt_top`,
  `IsBorelRegularMetricMeasure.measure_closedBall_pos`,
  `IsBorelRegularMetricMeasure.measure_closedBall_lt_top`,
  `isBorelRegularMetricMeasure_of_borelSpace`,
  `IsBorelRegularMetricMeasure.exists_borel_ae_eq_of_measure_ne_top`,
  `IsBorelRegularMetricMeasure.exists_borel_superset_ae_eq`,
  `IsBorelRegularMetricMeasure.exists_borel_ae_eq`.
- `IsDoublingMetricMeasureWith`, `isDoublingMetricMeasureWith_def`,
  `isDoublingMetricMeasureWith_iff`, `IsDoublingMetricMeasure`, `isDoublingMetricMeasure_iff`,
  `IsDoublingMetricMeasureWith.isDoublingMetricMeasure`, `IsDoublingMetricMeasureWith.mono`,
  `IsDoublingMetricMeasureWith.measure_closedBall_two_pow_mul_le`,
  `IsDoublingMetricMeasureWith.measureReal_closedBall_two_pow_mul_le`,
  `IsDoublingMetricMeasureWith.measure_closedBall_le_of_dist_le`,
  `IsDoublingMetricMeasureWith.measureReal_closedBall_le_of_dist_le`,
  `IsDoublingMetricMeasureWith.exists_pos_le_measureReal_closedBall_of_isBounded`,
  `IsDoublingMetricMeasureWith.sInf_measureReal_closedBall_pos_of_isBounded`.
- `IsDoublingMetricMeasureWith.metric_isDoublingWith`,
  `IsDoublingMetricMeasure.toMetricIsDoubling`, `IsDoublingMetricMeasure.toSeparableSpace`,
  `IsDoublingMetricMeasure.toSecondCountableTopology`, `IsDoublingMetricMeasure.toProperSpace`,
  `IsDoublingMetricMeasure.toSigmaFinite`, `IsDoublingMetricMeasure.toIsUnifLocDoublingMeasure`,
  `IsDoublingMetricMeasure.toIsOpenPosMeasure`, `IsDoublingMetricMeasure.toIsLocallyFiniteMeasure`,
  `IsDoublingMetricMeasure.toIsBorelRegularMetricMeasure`.
- `isBorelRegularMetricMeasure_of_isAddHaarMeasure`,
  `isDoublingMetricMeasureWith_of_isAddHaarMeasure`, `isDoublingMetricMeasure_of_isAddHaarMeasure`,
  `isBorelRegularMetricMeasure_real_volume`, `isDoublingMetricMeasureWith_real_volume`,
  `isDoublingMetricMeasure_real_volume`, `isBorelRegularMetricMeasure_euclidean_volume`,
  `isDoublingMetricMeasureWith_euclidean_volume`, `isDoublingMetricMeasure_euclidean_volume`,
  `not_isBorelRegularMetricMeasure_zero`, `not_isDoublingMetricMeasure_zero`,
  `isFiniteMeasure_factorial_atomic_real`, `not_isDoublingMetricMeasure_factorial_atomic_real`.
-/

@[expose] public section

open Bornology Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private lemma measureReal_le_mul_of_measure_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} {c : ℝ} (hc : 0 ≤ c) (ht : μ t ≠ ∞) (hle : μ s ≤ ENNReal.ofReal c * μ t) :
    μ.real s ≤ c * μ.real t := by
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at htoReal

private lemma iUnion_closedBall_nat_add_one {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    (⋃ n : ℕ, Metric.closedBall x₀ (n + 1 : ℝ)) = Set.univ := by
  ext y
  simp only [mem_iUnion, Metric.mem_closedBall, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
  exact ⟨n, by linarith⟩

/-! ### Borel-Regular Metric Measure Spaces -/

section BorelRegular

/-- A measure `μ` on a pseudometric space `X` with `[OpensMeasurableSpace X]` is a
*Borel-regular metric measure* if every subset `s ⊆ X` admits a Borel superset `B ⊇ s` of equal
measure and every open ball `Metric.ball x r` (`0 < r`) has strictly positive finite measure. -/
class IsBorelRegularMetricMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) : Prop where
  /-- Every subset `s ⊆ X` admits a Borel-measurable superset `B ⊇ s` with `μ B = μ s`. -/
  exists_borel_superset :
    ∀ s : Set X, ∃ B : Set X, MeasurableSet[borel X] B ∧ s ⊆ B ∧ μ B = μ s
  /-- Every open ball of positive radius has strictly positive finite measure. -/
  ball_pos_and_lt_top :
    ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ∞

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Defining characterization of `MeasureTheory.IsBorelRegularMetricMeasure`. -/
@[simp, grind =]
lemma isBorelRegularMetricMeasure_iff {μ : Measure X} :
    IsBorelRegularMetricMeasure μ ↔
      (∀ s : Set X, ∃ B : Set X, MeasurableSet[borel X] B ∧ s ⊆ B ∧ μ B = μ s) ∧
      (∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ∞) :=
  ⟨fun h ↦ ⟨h.exists_borel_superset, h.ball_pos_and_lt_top⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsBorelRegularMetricMeasure

/-- Every open ball of positive radius has strictly positive measure under a Borel-regular metric
measure. -/
lemma measure_ball_pos (μ : Measure X) [IsBorelRegularMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ (Metric.ball x r) :=
  (ball_pos_and_lt_top (μ := μ) x hr).1

/-- Every open ball of positive radius has finite measure under a Borel-regular metric measure. -/
lemma measure_ball_lt_top (μ : Measure X) [IsBorelRegularMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.ball x r) < ∞ :=
  (ball_pos_and_lt_top (μ := μ) x hr).2

/-- Every open ball of positive radius has non-infinite measure under a Borel-regular metric
measure. -/
lemma measure_ball_ne_top (μ : Measure X) [IsBorelRegularMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.ball x r) ≠ ∞ :=
  (measure_ball_lt_top μ x hr).ne

/-- Every open ball of positive radius has nonzero measure under a Borel-regular metric
measure. -/
lemma measure_ball_ne_zero (μ : Measure X) [IsBorelRegularMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.ball x r) ≠ 0 :=
  (measure_ball_pos μ x hr).ne'

/-- Every closed ball of positive radius has strictly positive measure under a Borel-regular metric
measure. -/
lemma measure_closedBall_pos (μ : Measure X) [IsBorelRegularMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ (Metric.closedBall x r) :=
  (measure_ball_pos μ x hr).trans_le (measure_mono Metric.ball_subset_closedBall)

/-- Every closed ball of positive radius has finite measure under a Borel-regular metric
measure. -/
lemma measure_closedBall_lt_top (μ : Measure X) [IsBorelRegularMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) < ∞ :=
  lt_of_le_of_lt (measure_mono (Metric.closedBall_subset_ball (by linarith)))
    (measure_ball_lt_top μ x (by linarith : 0 < r + 1))

/-- Every closed ball of positive radius has non-infinite measure under a Borel-regular metric
measure. -/
lemma measure_closedBall_ne_top (μ : Measure X) [IsBorelRegularMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≠ ∞ :=
  (measure_closedBall_lt_top μ x hr).ne

/-- Every closed ball of positive radius has nonzero measure under a Borel-regular metric
measure. -/
lemma measure_closedBall_ne_zero (μ : Measure X) [IsBorelRegularMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≠ 0 :=
  (measure_closedBall_pos μ x hr).ne'

/-- Every Borel-regular metric measure assigns positive measure to every nonempty open set. -/
instance toIsOpenPosMeasure (μ : Measure X) [IsBorelRegularMetricMeasure μ] :
    Measure.IsOpenPosMeasure μ where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    exact ((measure_ball_pos μ x hr).trans_le (measure_mono hball)).ne'

/-- Every Borel-regular metric measure is locally finite. -/
instance toIsLocallyFiniteMeasure (μ : Measure X) [IsBorelRegularMetricMeasure μ] :
    IsLocallyFiniteMeasure μ where
  finiteAtNhds x :=
    ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, measure_ball_lt_top μ x zero_lt_one⟩

/-- Under a Borel-regular metric measure, every measurable set `s` of finite measure is contained
in a Borel set `B` with `μ (B \ s) = 0` and `B =ᵐ[μ] s`. -/
theorem exists_borel_ae_eq_of_measure_ne_top (μ : Measure X) [IsBorelRegularMetricMeasure μ]
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ∃ B : Set X, MeasurableSet[borel X] B ∧ s ⊆ B ∧ μ (B \ s) = 0 ∧ B =ᵐ[μ] s := by
  obtain ⟨B, hB, hsB, hμB⟩ := exists_borel_superset (μ := μ) s
  have hdiff : μ (B \ s) = 0 := by
    rw [measure_sdiff hsB hs.nullMeasurableSet hμs, hμB, tsub_self]
  have hae : B =ᵐ[μ] s := by
    rw [ae_eq_set]
    exact ⟨hdiff, by rw [sdiff_eq_empty.mpr hsB, measure_empty]⟩
  exact ⟨B, hB, hsB, hdiff, hae⟩

/-- Under a $\sigma$-finite Borel-regular metric measure, every measurable set `s` is contained in
a Borel set `B` with `μ (B \ s) = 0` and `s =ᵐ[μ] B`. -/
theorem exists_borel_superset_ae_eq (μ : Measure X) [IsBorelRegularMetricMeasure μ] [SigmaFinite μ]
    {s : Set X} (hs : MeasurableSet s) :
    ∃ B : Set X, MeasurableSet[borel X] B ∧ s ⊆ B ∧ μ (B \ s) = 0 ∧ s =ᵐ[μ] B := by
  have hstep : ∀ n : ℕ, ∃ Bn : Set X, MeasurableSet[borel X] Bn ∧
      s ∩ spanningSets μ n ⊆ Bn ∧ μ (Bn \ (s ∩ spanningSets μ n)) = 0 := fun n ↦ by
    have hmeas : MeasurableSet (s ∩ spanningSets μ n) := hs.inter (measurableSet_spanningSets μ n)
    have hfin : μ (s ∩ spanningSets μ n) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
    obtain ⟨Bn, hBn, hsub, hdiff, -⟩ := exists_borel_ae_eq_of_measure_ne_top μ hmeas hfin
    exact ⟨Bn, hBn, hsub, hdiff⟩
  choose B hB_meas hB_sub hB_diff using hstep
  have hs_sub : s ⊆ ⋃ n : ℕ, B n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨n, hB_sub n ⟨hx, hn⟩⟩
  have hdiff : μ ((⋃ n : ℕ, B n) \ s) = 0 := by
    have hsub : (⋃ n : ℕ, B n) \ s ⊆ ⋃ n : ℕ, B n \ (s ∩ spanningSets μ n) := by
      rintro x ⟨hxn, hxns⟩
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hxn
      exact mem_iUnion.mpr ⟨n, hxn, fun hxs ↦ hxns hxs.1⟩
    exact measure_mono_null hsub (measure_iUnion_null hB_diff)
  refine ⟨⋃ n : ℕ, B n, @MeasurableSet.iUnion _ _ (borel X) _ _ hB_meas, hs_sub, hdiff, ?_⟩
  rw [ae_eq_set]
  exact ⟨by rw [sdiff_eq_empty.mpr hs_sub, measure_empty], hdiff⟩

/-- Under a $\sigma$-finite Borel-regular metric measure, every measurable set `s` agrees
`μ`-almost everywhere with a Borel set `B`. -/
theorem exists_borel_ae_eq (μ : Measure X) [IsBorelRegularMetricMeasure μ] [SigmaFinite μ]
    {s : Set X} (hs : MeasurableSet s) :
    ∃ B : Set X, MeasurableSet[borel X] B ∧ s =ᵐ[μ] B := by
  obtain ⟨B, hB, -, -, hae⟩ := exists_borel_superset_ae_eq μ hs
  exact ⟨B, hB, hae⟩

end IsBorelRegularMetricMeasure

/-- On a Borel pseudometric space, any measure that is positive on nonempty open sets and assigns
finite measure to all open balls of positive radius is a Borel-regular metric measure. -/
theorem isBorelRegularMetricMeasure_of_borelSpace {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [Measure.IsOpenPosMeasure μ]
    (hball : ∀ (x : Y) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ∞) :
    IsBorelRegularMetricMeasure μ where
  exists_borel_superset s := by
    refine ⟨toMeasurable μ s, ?_, subset_toMeasurable μ s, measure_toMeasurable s⟩
    rw [← BorelSpace.measurable_eq]
    exact measurableSet_toMeasurable μ s
  ball_pos_and_lt_top x {r} hr :=
    ⟨Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr), hball x hr⟩

end BorelRegular

/-! ### Globally Closed-Ball Doubling Metric Measure Spaces -/

section Doubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` on a pseudometric space `X` is *globally closed-ball doubling with constant `γ`*
if `1 ≤ γ` and for every center `x : X` and radius `0 < r`,
`0 < μ (Metric.closedBall x (2 * r))`,
`μ (Metric.closedBall x (2 * r)) ≤ ENNReal.ofReal γ * μ (Metric.closedBall x r)`, and
`μ (Metric.closedBall x r) < ∞`. -/
def IsDoublingMetricMeasureWith (γ : ℝ) (μ : Measure X) : Prop :=
  1 ≤ γ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
    0 < μ (Metric.closedBall x (2 * r)) ∧
    μ (Metric.closedBall x (2 * r)) ≤ ENNReal.ofReal γ * μ (Metric.closedBall x r) ∧
    μ (Metric.closedBall x r) < ∞

/-- Definitional unfolding of `MeasureTheory.IsDoublingMetricMeasureWith`. -/
lemma isDoublingMetricMeasureWith_def (γ : ℝ) (μ : Measure X) :
    IsDoublingMetricMeasureWith γ μ =
      (1 ≤ γ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        0 < μ (Metric.closedBall x (2 * r)) ∧
        μ (Metric.closedBall x (2 * r)) ≤ ENNReal.ofReal γ * μ (Metric.closedBall x r) ∧
        μ (Metric.closedBall x r) < ∞) :=
  rfl

/-- Defining characterization of `MeasureTheory.IsDoublingMetricMeasureWith`. -/
@[simp, grind =]
lemma isDoublingMetricMeasureWith_iff {γ : ℝ} {μ : Measure X} :
    IsDoublingMetricMeasureWith γ μ ↔
      1 ≤ γ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        0 < μ (Metric.closedBall x (2 * r)) ∧
        μ (Metric.closedBall x (2 * r)) ≤ ENNReal.ofReal γ * μ (Metric.closedBall x r) ∧
        μ (Metric.closedBall x r) < ∞ :=
  Iff.rfl

/-- A measure `μ` on a pseudometric space `X` is a *globally doubling metric measure* if there
exists `γ : ℝ` such that `IsDoublingMetricMeasureWith γ μ`. -/
class IsDoublingMetricMeasure (μ : Measure X) : Prop where
  /-- Existence of a global closed-ball doubling constant `γ : ℝ` for `μ`. -/
  exists_isDoublingMetricMeasureWith : ∃ γ : ℝ, IsDoublingMetricMeasureWith γ μ

/-- A measure `μ` satisfies `MeasureTheory.IsDoublingMetricMeasure` if and only if it satisfies
`MeasureTheory.IsDoublingMetricMeasureWith γ μ` for some `γ : ℝ`. -/
lemma isDoublingMetricMeasure_iff {μ : Measure X} :
    IsDoublingMetricMeasure μ ↔ ∃ γ : ℝ, IsDoublingMetricMeasureWith γ μ :=
  ⟨fun h ↦ h.exists_isDoublingMetricMeasureWith, fun h ↦ ⟨h⟩⟩

namespace IsDoublingMetricMeasureWith

variable {γ γ₁ γ₂ : ℝ} {μ : Measure X}

/-- Any measure satisfying `IsDoublingMetricMeasureWith γ μ` is a globally doubling metric
measure. -/
lemma isDoublingMetricMeasure (h : IsDoublingMetricMeasureWith γ μ) :
    IsDoublingMetricMeasure μ :=
  ⟨⟨γ, h⟩⟩

/-- Monotonicity of `IsDoublingMetricMeasureWith` in the doubling constant `γ`. -/
theorem mono (hγ : γ₁ ≤ γ₂) (h : IsDoublingMetricMeasureWith γ₁ μ) :
    IsDoublingMetricMeasureWith γ₂ μ :=
  ⟨h.1.trans hγ, fun x {_} hr ↦
    let ⟨hpos, hle, hfin⟩ := h.2 x hr
    ⟨hpos, hle.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hγ) _), hfin⟩⟩

/-- The doubling constant satisfies `1 ≤ γ`. -/
lemma one_le (h : IsDoublingMetricMeasureWith γ μ) : 1 ≤ γ :=
  h.1

/-- The doubling constant is strictly positive. -/
lemma pos (h : IsDoublingMetricMeasureWith γ μ) : 0 < γ :=
  zero_lt_one.trans_le h.1

/-- Every closed ball of positive radius has strictly positive measure. -/
lemma measure_closedBall_pos (h : IsDoublingMetricMeasureWith γ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.closedBall x r) := by
  have hpos := (h.2 x (half_pos hr)).1
  rwa [mul_div_cancel₀ r two_ne_zero] at hpos

/-- Every closed ball of positive radius has finite measure. -/
lemma measure_closedBall_lt_top (h : IsDoublingMetricMeasureWith γ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) < ∞ :=
  (h.2 x hr).2.2

/-- Every closed ball of positive radius has non-infinite measure. -/
lemma measure_closedBall_ne_top (h : IsDoublingMetricMeasureWith γ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≠ ∞ :=
  (h.measure_closedBall_lt_top x hr).ne

/-- Every closed ball of positive radius has nonzero measure. -/
lemma measure_closedBall_ne_zero (h : IsDoublingMetricMeasureWith γ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≠ 0 :=
  (h.measure_closedBall_pos x hr).ne'

/-- Global closed-ball doubling inequality in `ℝ≥0∞`. -/
lemma measure_closedBall_two_mul_le (h : IsDoublingMetricMeasureWith γ μ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    μ (Metric.closedBall x (2 * r)) ≤ ENNReal.ofReal γ * μ (Metric.closedBall x r) :=
  (h.2 x hr).2.1

/-- Every closed ball of positive radius has strictly positive real-valued measure `μ.real`. -/
lemma measureReal_closedBall_pos (h : IsDoublingMetricMeasureWith γ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ.real (Metric.closedBall x r) :=
  ENNReal.toReal_pos (h.measure_closedBall_ne_zero x hr) (h.measure_closedBall_ne_top x hr)

/-- Global closed-ball doubling inequality in real-valued measure `μ.real`. -/
lemma measureReal_closedBall_two_mul_le (h : IsDoublingMetricMeasureWith γ μ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    μ.real (Metric.closedBall x (2 * r)) ≤ γ * μ.real (Metric.closedBall x r) :=
  measureReal_le_mul_of_measure_le h.pos.le (h.measure_closedBall_ne_top x hr)
    (h.measure_closedBall_two_mul_le x hr)

/-- Iterated `k`-fold dyadic closed-ball doubling bound in `ℝ≥0∞`:
`μ (closedBall x (2 ^ k * r)) ≤ ENNReal.ofReal (γ ^ k) * μ (closedBall x r)`. -/
theorem measure_closedBall_two_pow_mul_le (h : IsDoublingMetricMeasureWith γ μ) (k : ℕ) (x : X)
    {r : ℝ} (hr : 0 < r) :
    μ (Metric.closedBall x (2 ^ k * r)) ≤ ENNReal.ofReal (γ ^ k) * μ (Metric.closedBall x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrad : (2 : ℝ) ^ (k + 1) * r = 2 * ((2 : ℝ) ^ k * r) := by ring
    have hrk : 0 < (2 : ℝ) ^ k * r := by positivity
    calc μ (Metric.closedBall x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (Metric.closedBall x (2 * ((2 : ℝ) ^ k * r))) := by rw [hrad]
      _ ≤ ENNReal.ofReal γ * μ (Metric.closedBall x ((2 : ℝ) ^ k * r)) :=
          h.measure_closedBall_two_mul_le x hrk
      _ ≤ ENNReal.ofReal γ * (ENNReal.ofReal (γ ^ k) * μ (Metric.closedBall x r)) :=
          mul_le_mul_right ih _
      _ = (ENNReal.ofReal γ * ENNReal.ofReal (γ ^ k)) * μ (Metric.closedBall x r) := by ring
      _ = ENNReal.ofReal (γ ^ (k + 1)) * μ (Metric.closedBall x r) := by
          rw [← ENNReal.ofReal_mul h.pos.le, ← pow_succ']

/-- Iterated `k`-fold dyadic closed-ball doubling bound in real-valued measure `μ.real`:
`μ.real (closedBall x (2 ^ k * r)) ≤ γ ^ k * μ.real (closedBall x r)`. -/
theorem measureReal_closedBall_two_pow_mul_le (h : IsDoublingMetricMeasureWith γ μ) (k : ℕ)
    (x : X) {r : ℝ} (hr : 0 < r) :
    μ.real (Metric.closedBall x (2 ^ k * r)) ≤ γ ^ k * μ.real (Metric.closedBall x r) :=
  measureReal_le_mul_of_measure_le (pow_nonneg h.pos.le k) (h.measure_closedBall_ne_top x hr)
    (h.measure_closedBall_two_pow_mul_le k x hr)

/-- Multiscale center-shift bound: if `dist y x + s ≤ 2 ^ k * r` with `0 < r`, then
`μ (closedBall y s) ≤ ENNReal.ofReal (γ ^ k) * μ (closedBall x r)`. -/
theorem measure_closedBall_le_of_dist_add_le (h : IsDoublingMetricMeasureWith γ μ) (k : ℕ)
    {x y : X} {r s : ℝ} (hr : 0 < r) (hd : dist y x + s ≤ 2 ^ k * r) :
    μ (Metric.closedBall y s) ≤ ENNReal.ofReal (γ ^ k) * μ (Metric.closedBall x r) := by
  have hsub : Metric.closedBall y s ⊆ Metric.closedBall x (2 ^ k * r) := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle z y x).trans (by linarith)
  exact (measure_mono hsub).trans (h.measure_closedBall_two_pow_mul_le k x hr)

/-- Center-shift bound in `ℝ≥0∞`: if `dist x y ≤ r` with `0 < r`, then
`μ (closedBall y r) ≤ ENNReal.ofReal γ * μ (closedBall x r)`. -/
theorem measure_closedBall_le_of_dist_le (h : IsDoublingMetricMeasureWith γ μ) {x y : X} {r : ℝ}
    (hr : 0 < r) (hd : dist x y ≤ r) :
    μ (Metric.closedBall y r) ≤ ENNReal.ofReal γ * μ (Metric.closedBall x r) := by
  have hd' : dist y x + r ≤ (2 : ℝ) ^ 1 * r := by
    rw [dist_comm, pow_one]
    linarith
  simpa using h.measure_closedBall_le_of_dist_add_le 1 hr hd'

/-- Center-shift bound in real-valued measure `μ.real`: if `dist x y ≤ r` with `0 < r`, then
`μ.real (closedBall y r) ≤ γ * μ.real (closedBall x r)`. -/
theorem measureReal_closedBall_le_of_dist_le (h : IsDoublingMetricMeasureWith γ μ) {x y : X}
    {r : ℝ} (hr : 0 < r) (hd : dist x y ≤ r) :
    μ.real (Metric.closedBall y r) ≤ γ * μ.real (Metric.closedBall x r) :=
  measureReal_le_mul_of_measure_le h.pos.le (h.measure_closedBall_ne_top x hr)
    (h.measure_closedBall_le_of_dist_le hr hd)

/-- Uniform positive lower bound on closed-ball measure over any bounded set `E`: for every
bounded `E : Set X` and `0 < r`, there exists `c > 0` such that `c ≤ μ.real (closedBall x r)` for
all `x ∈ E`. -/
theorem exists_pos_le_measureReal_closedBall_of_isBounded (h : IsDoublingMetricMeasureWith γ μ)
    {E : Set X} (hE : Bornology.IsBounded E) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ E, c ≤ μ.real (Metric.closedBall x r) := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨R, hR⟩ := hE.subset_closedBall x₀
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max R 0 / r + 1) (by norm_num : (1 : ℝ) < 2)
    have hγk_pos : (0 : ℝ) < γ ^ k := pow_pos h.pos k
    have hc_pos : 0 < μ.real (Metric.closedBall x₀ r) / γ ^ k :=
      div_pos (h.measureReal_closedBall_pos x₀ hr) hγk_pos
    refine ⟨μ.real (Metric.closedBall x₀ r) / γ ^ k, hc_pos, fun x hx ↦ ?_⟩
    have hdist : dist x₀ x ≤ max R 0 := by
      rw [dist_comm]
      exact (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
    have hadd : dist x₀ x + r ≤ (2 : ℝ) ^ k * r := by
      have hmul : (max R 0 / r + 1) * r ≤ (2 : ℝ) ^ k * r :=
        mul_le_mul_of_nonneg_right hk.le hr.le
      rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hmul
      linarith
    have hle_real : μ.real (Metric.closedBall x₀ r) ≤ γ ^ k * μ.real (Metric.closedBall x r) :=
      measureReal_le_mul_of_measure_le hγk_pos.le (h.measure_closedBall_ne_top x hr)
        (h.measure_closedBall_le_of_dist_add_le k hr hadd)
    exact (div_le_iff₀' hγk_pos).mpr hle_real

/-- On any nonempty bounded set `E`, the infimum of `μ.real (closedBall x r)` over `x ∈ E` is
strictly positive for every `0 < r`. -/
theorem sInf_measureReal_closedBall_pos_of_isBounded (h : IsDoublingMetricMeasureWith γ μ)
    {E : Set X} (hE : Bornology.IsBounded E) (hEne : E.Nonempty) {r : ℝ} (hr : 0 < r) :
    0 < sInf ((fun x ↦ μ.real (Metric.closedBall x r)) '' E) := by
  obtain ⟨c, hc_pos, hc⟩ := h.exists_pos_le_measureReal_closedBall_of_isBounded hE hr
  refine hc_pos.trans_le (le_csInf (hEne.image _) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

end IsDoublingMetricMeasureWith

namespace IsDoublingMetricMeasure

/-- Every closed ball of positive radius has strictly positive measure under a globally doubling
metric measure. -/
lemma measure_closedBall_pos (μ : Measure X) [IsDoublingMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ (Metric.closedBall x r) := by
  obtain ⟨_, h⟩ := exists_isDoublingMetricMeasureWith (μ := μ)
  exact h.measure_closedBall_pos x hr

/-- Every closed ball of positive radius has finite measure under a globally doubling metric
measure. -/
lemma measure_closedBall_lt_top (μ : Measure X) [IsDoublingMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) < ∞ := by
  obtain ⟨_, h⟩ := exists_isDoublingMetricMeasureWith (μ := μ)
  exact h.measure_closedBall_lt_top x hr

/-- Every closed ball of positive radius has non-infinite measure under a globally doubling metric
measure. -/
lemma measure_closedBall_ne_top (μ : Measure X) [IsDoublingMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≠ ∞ :=
  (measure_closedBall_lt_top μ x hr).ne

/-- Every closed ball of positive radius has nonzero measure under a globally doubling metric
measure. -/
lemma measure_closedBall_ne_zero (μ : Measure X) [IsDoublingMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≠ 0 :=
  (measure_closedBall_pos μ x hr).ne'

/-- Every closed ball of positive radius has strictly positive real-valued measure under a globally
doubling metric measure. -/
lemma measureReal_closedBall_pos (μ : Measure X) [IsDoublingMetricMeasure μ] (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ.real (Metric.closedBall x r) := by
  obtain ⟨_, h⟩ := exists_isDoublingMetricMeasureWith (μ := μ)
  exact h.measureReal_closedBall_pos x hr

/-- Uniform positive lower bound on `μ.real (closedBall x r)` over any bounded set `E`. -/
theorem exists_pos_le_measureReal_closedBall_of_isBounded (μ : Measure X)
    [IsDoublingMetricMeasure μ] {E : Set X} (hE : Bornology.IsBounded E) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ E, c ≤ μ.real (Metric.closedBall x r) := by
  obtain ⟨_, h⟩ := exists_isDoublingMetricMeasureWith (μ := μ)
  exact h.exists_pos_le_measureReal_closedBall_of_isBounded hE hr

/-- On any nonempty bounded set `E`, the infimum of `μ.real (closedBall x r)` over `x ∈ E` is
strictly positive. -/
theorem sInf_measureReal_closedBall_pos_of_isBounded (μ : Measure X) [IsDoublingMetricMeasure μ]
    {E : Set X} (hE : Bornology.IsBounded E) (hEne : E.Nonempty) {r : ℝ} (hr : 0 < r) :
    0 < sInf ((fun x ↦ μ.real (Metric.closedBall x r)) '' E) := by
  obtain ⟨_, h⟩ := exists_isDoublingMetricMeasureWith (μ := μ)
  exact h.sInf_measureReal_closedBall_pos_of_isBounded hE hEne hr

end IsDoublingMetricMeasure

end Doubling

/-! ### Geometric and Measure-Theoretic Bridges -/

section Bridges

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Helper bounding the cardinality of any finite `(r / 2)`-separated subset of `closedBall x r`
by `⌊γ ^ 4⌋₊` when `μ` is globally doubling with constant `γ` and open sets are measurable. -/
private lemma card_le_floor_pow_four_of_isSeparated [OpensMeasurableSpace X] {γ : ℝ}
    {μ : Measure X} (h : IsDoublingMetricMeasureWith γ μ) {x : X} {r : ℝ≥0} (hr : 0 < r)
    {s : Finset X} (hs_sub : (s : Set X) ⊆ Metric.closedBall x r)
    (hs_sep : Metric.IsSeparated ((r / 2 : ℝ≥0) : ℝ≥0∞) (s : Set X)) :
    s.card ≤ ⌊γ ^ 4⌋₊ := by
  have hr_pos : (0 : ℝ) < r := hr
  have hr4_pos : (0 : ℝ) < (r : ℝ) / 4 := by positivity
  have hdisj : Set.PairwiseDisjoint (s : Set X) fun y ↦ Metric.closedBall y ((r : ℝ) / 4) := by
    intro y hy z hz hyz
    simp only [Function.onFun, Set.disjoint_left]
    intro w hwy hwz
    have hgt : ((r / 2 : ℝ≥0) : ℝ) < dist y z := by
      have hsep : ((r / 2 : ℝ≥0) : ℝ≥0∞) < edist y z := hs_sep hy hz hyz
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).mp hsep
    have hle : dist y z ≤ (r : ℝ) / 4 + (r : ℝ) / 4 :=
      (dist_triangle_left y z w).trans
        (add_le_add (Metric.mem_closedBall.mp hwy) (Metric.mem_closedBall.mp hwz))
    have hhalf : ((r / 2 : ℝ≥0) : ℝ) = (r : ℝ) / 2 := by push_cast; rfl
    linarith
  have hunion_sub : (⋃ y ∈ s, Metric.closedBall y ((r : ℝ) / 4)) ⊆
      Metric.closedBall x (2 * (r : ℝ)) := by
    intro w hw
    rcases mem_iUnion₂.mp hw with ⟨y, hy, hwy⟩
    rw [Metric.mem_closedBall] at hwy ⊢
    have hyx : dist y x ≤ r := Metric.mem_closedBall.mp (hs_sub hy)
    exact (dist_triangle w y x).trans (by linarith)
  have hterm : ∀ y ∈ s,
      μ (Metric.closedBall x (2 * (r : ℝ))) ≤
        ENNReal.ofReal (γ ^ 4) * μ (Metric.closedBall y ((r : ℝ) / 4)) := fun y hy ↦ by
    have hxy : dist x y ≤ r := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp (hs_sub hy)
    have hadd : dist x y + 2 * (r : ℝ) ≤ (2 : ℝ) ^ 4 * ((r : ℝ) / 4) := by linarith
    exact h.measure_closedBall_le_of_dist_add_le 4 hr4_pos hadd
  have hmeas : ∀ y ∈ s, MeasurableSet (Metric.closedBall y ((r : ℝ) / 4)) := fun _ _ ↦
    Metric.isClosed_closedBall.measurableSet
  have hsum_enn : (s.card : ℝ≥0∞) * μ (Metric.closedBall x (2 * (r : ℝ))) ≤
      ENNReal.ofReal (γ ^ 4) * μ (Metric.closedBall x (2 * (r : ℝ))) := by
    calc (s.card : ℝ≥0∞) * μ (Metric.closedBall x (2 * (r : ℝ)))
      _ = ∑ _y ∈ s, μ (Metric.closedBall x (2 * (r : ℝ))) := by simp
      _ ≤ ∑ y ∈ s, ENNReal.ofReal (γ ^ 4) * μ (Metric.closedBall y ((r : ℝ) / 4)) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (γ ^ 4) * ∑ y ∈ s, μ (Metric.closedBall y ((r : ℝ) / 4)) :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (γ ^ 4) * μ (⋃ y ∈ s, Metric.closedBall y ((r : ℝ) / 4)) := by
          rw [measure_biUnion_finset hdisj hmeas]
      _ ≤ ENNReal.ofReal (γ ^ 4) * μ (Metric.closedBall x (2 * (r : ℝ))) :=
          mul_le_mul_right (measure_mono hunion_sub) _
  have h2r_pos : 0 < 2 * (r : ℝ) := by positivity
  have hcard_enn : (s.card : ℝ≥0∞) ≤ ENNReal.ofReal (γ ^ 4) :=
    (ENNReal.mul_le_mul_iff_left (h.measure_closedBall_ne_zero x h2r_pos)
      (h.measure_closedBall_ne_top x h2r_pos)).mp hsum_enn
  have hcard_real : (s.card : ℝ) ≤ γ ^ 4 := by
    have hof : ENNReal.ofReal (s.card : ℝ) ≤ ENNReal.ofReal (γ ^ 4) := by
      simpa [ENNReal.ofReal_natCast] using hcard_enn
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg h.pos.le 4)).mp hof
  exact Nat.le_floor hcard_real

/-- Every pseudometric space carrying a globally closed-ball doubling measure `μ` with constant
`γ` (and measurable open sets) is metric doubling with constant `⌊γ ^ 4⌋₊`. -/
theorem IsDoublingMetricMeasureWith.metric_isDoublingWith [OpensMeasurableSpace X] {γ : ℝ}
    {μ : Measure X} (h : IsDoublingMetricMeasureWith γ μ) :
    Metric.IsDoublingWith ⌊γ ^ 4⌋₊ X := by
  refine Metric.isDoublingWith_iff_externalCoveringNumber.mpr fun x {r} hr ↦ ?_
  calc Metric.externalCoveringNumber (r / 2) (Metric.closedBall x r)
    _ ≤ Metric.coveringNumber (r / 2) (Metric.closedBall x r) :=
        Metric.externalCoveringNumber_le_coveringNumber _ _
    _ ≤ Metric.packingNumber (r / 2) (Metric.closedBall x r) :=
        Metric.coveringNumber_le_packingNumber _ _
    _ ≤ ⌊γ ^ 4⌋₊ := by
        rw [Metric.packingNumber]
        refine iSup₂_le fun C hC_sub ↦ iSup_le fun hC_sep ↦ ?_
        by_contra hlt
        push Not at hlt
        have hsucc : ((⌊γ ^ 4⌋₊ + 1 : ℕ) : ℕ∞) ≤ C.encard := by
          exact_mod_cast Order.add_one_le_of_lt hlt
        obtain ⟨t, ht_sub, ht_encard⟩ := Set.exists_subset_encard_eq hsucc
        have ht_fin : t.Finite :=
          Set.encard_lt_top_iff.mp (ht_encard.trans_lt (ENat.natCast_lt_top _))
        have ht_card : ht_fin.toFinset.card = ⌊γ ^ 4⌋₊ + 1 := by
          rw [ht_fin.encard_eq_coe_toFinset_card] at ht_encard
          exact_mod_cast ht_encard
        have ht_toFinset_sub : (ht_fin.toFinset : Set X) ⊆ C := by
          simpa [ht_fin.coe_toFinset] using ht_sub
        have ht_le : ht_fin.toFinset.card ≤ ⌊γ ^ 4⌋₊ :=
          card_le_floor_pow_four_of_isSeparated h hr (ht_toFinset_sub.trans hC_sub)
            (hC_sep.mono ht_toFinset_sub)
        omega

/-- Every pseudometric space carrying a globally doubling metric measure (with open sets
measurable) is a metric doubling space (`Metric.IsDoubling X`). Registered as a theorem rather
than a global instance because the conclusion does not mention `μ`. -/
theorem IsDoublingMetricMeasure.toMetricIsDoubling [OpensMeasurableSpace X] (μ : Measure X)
    [IsDoublingMetricMeasure μ] : Metric.IsDoubling X := by
  obtain ⟨_, h⟩ := exists_isDoublingMetricMeasureWith (μ := μ)
  exact h.metric_isDoublingWith.isDoubling

/-- Every pseudometric space carrying a globally doubling metric measure (with open sets
measurable) is separable. Registered as a theorem rather than a global instance because the
conclusion does not mention `μ`. -/
theorem IsDoublingMetricMeasure.toSeparableSpace [OpensMeasurableSpace X] (μ : Measure X)
    [IsDoublingMetricMeasure μ] : SeparableSpace X := by
  have : Metric.IsDoubling X := IsDoublingMetricMeasure.toMetricIsDoubling μ
  rcases isEmpty_or_nonempty X with _ | hne
  · infer_instance
  · obtain ⟨x₀⟩ := hne
    refine TopologicalSpace.isSeparable_univ_iff.mp ?_
    rw [← iUnion_closedBall_nat_add_one x₀]
    exact TopologicalSpace.IsSeparable.iUnion fun n ↦
      (Metric.IsBounded.totallyBounded_of_isDoubling
        (Metric.isBounded_closedBall (x := x₀) (r := (n + 1 : ℝ)))).isSeparable

/-- Every pseudometric space carrying a globally doubling metric measure (with open sets
measurable) is second countable. Registered as a theorem rather than a global instance because
the conclusion does not mention `μ`. -/
theorem IsDoublingMetricMeasure.toSecondCountableTopology [OpensMeasurableSpace X] (μ : Measure X)
    [IsDoublingMetricMeasure μ] : SecondCountableTopology X := by
  have : SeparableSpace X := IsDoublingMetricMeasure.toSeparableSpace μ
  exact UniformSpace.secondCountable_of_separable X

/-- Every complete pseudometric space carrying a globally doubling metric measure (with open sets
measurable) is a proper metric space. Registered as a theorem rather than a global instance because
the conclusion does not mention `μ`. -/
theorem IsDoublingMetricMeasure.toProperSpace [CompleteSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsDoublingMetricMeasure μ] : ProperSpace X := by
  have : Metric.IsDoubling X := IsDoublingMetricMeasure.toMetricIsDoubling μ
  exact Metric.properSpace_of_completeSpace_of_isDoubling

/-- Every globally doubling metric measure is $\sigma$-finite. -/
instance IsDoublingMetricMeasure.toSigmaFinite (μ : Measure X) [IsDoublingMetricMeasure μ] :
    SigmaFinite μ := by
  rcases isEmpty_or_nonempty X with _ | hne
  · infer_instance
  · obtain ⟨x₀⟩ := hne
    refine ⟨⟨{
      set := fun n ↦ Metric.closedBall x₀ (n + 1 : ℝ)
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ IsDoublingMetricMeasure.measure_closedBall_lt_top μ x₀ (by positivity)
      spanning := iUnion_closedBall_nat_add_one x₀
    }⟩⟩

/-- Every globally doubling metric measure is uniformly locally doubling in the sense of Mathlib's
`MeasureTheory.IsUnifLocDoublingMeasure`. -/
instance IsDoublingMetricMeasure.toIsUnifLocDoublingMeasure (μ : Measure X)
    [IsDoublingMetricMeasure μ] : IsUnifLocDoublingMeasure μ := by
  obtain ⟨γ, h⟩ := IsDoublingMetricMeasure.exists_isDoublingMetricMeasureWith (μ := μ)
  refine ⟨⟨Real.toNNReal γ, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with r hr x
  exact h.measure_closedBall_two_mul_le x hr

/-- Every globally doubling metric measure assigns positive measure to every nonempty open set. -/
instance IsDoublingMetricMeasure.toIsOpenPosMeasure (μ : Measure X)
    [IsDoublingMetricMeasure μ] : Measure.IsOpenPosMeasure μ where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hsub : Metric.closedBall x (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    exact ((IsDoublingMetricMeasure.measure_closedBall_pos μ x (half_pos hr)).trans_le
      (measure_mono hsub)).ne'

/-- Every globally doubling metric measure is locally finite. -/
instance IsDoublingMetricMeasure.toIsLocallyFiniteMeasure (μ : Measure X)
    [IsDoublingMetricMeasure μ] : IsLocallyFiniteMeasure μ where
  finiteAtNhds x :=
    ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
      IsDoublingMetricMeasure.measure_closedBall_lt_top μ x zero_lt_one⟩

/-- On a Borel pseudometric space, every globally doubling metric measure is a Borel-regular metric
measure. Registered as a theorem rather than a global instance to avoid diamond searches with
`IsOpenPosMeasure` and `IsLocallyFiniteMeasure`. -/
theorem IsDoublingMetricMeasure.toIsBorelRegularMetricMeasure [BorelSpace X] (μ : Measure X)
    [IsDoublingMetricMeasure μ] : IsBorelRegularMetricMeasure μ :=
  isBorelRegularMetricMeasure_of_borelSpace μ fun x {_} hr ↦
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (IsDoublingMetricMeasure.measure_closedBall_lt_top μ x hr)

end Bridges

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

section AddHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every additive Haar measure on a finite-dimensional real normed space is a Borel-regular metric
measure. -/
theorem isBorelRegularMetricMeasure_of_isAddHaarMeasure (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] : IsBorelRegularMetricMeasure μ :=
  isBorelRegularMetricMeasure_of_borelSpace μ fun x {r} _ ↦
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall x r).measure_lt_top

/-- Every additive Haar measure on a finite-dimensional real normed space `E` is globally
closed-ball doubling with constant `2 ^ Module.finrank ℝ E`. -/
theorem isDoublingMetricMeasureWith_of_isAddHaarMeasure (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] :
    IsDoublingMetricMeasureWith ((2 : ℝ) ^ Module.finrank ℝ E) μ := by
  refine ⟨one_le_pow₀ (by norm_num), fun x {r} hr ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr (by positivity))).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  · rw [Measure.addHaar_closedBall_mul μ x zero_le_two hr.le,
      Measure.addHaar_closedBall_center μ x]
  · exact (isCompact_closedBall x r).measure_lt_top

/-- Every additive Haar measure on a finite-dimensional real normed space is a globally doubling
metric measure. -/
theorem isDoublingMetricMeasure_of_isAddHaarMeasure (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] : IsDoublingMetricMeasure μ :=
  (isDoublingMetricMeasureWith_of_isAddHaarMeasure μ).isDoublingMetricMeasure

end AddHaar

/-- One-dimensional Lebesgue measure on `ℝ` is a Borel-regular metric measure. -/
theorem isBorelRegularMetricMeasure_real_volume :
    IsBorelRegularMetricMeasure (volume : Measure ℝ) :=
  isBorelRegularMetricMeasure_of_isAddHaarMeasure volume

/-- One-dimensional Lebesgue measure on `ℝ` is globally closed-ball doubling with constant `2`. -/
theorem isDoublingMetricMeasureWith_real_volume :
    IsDoublingMetricMeasureWith 2 (volume : Measure ℝ) := by
  simpa [Module.finrank_self] using
    isDoublingMetricMeasureWith_of_isAddHaarMeasure (volume : Measure ℝ)

/-- One-dimensional Lebesgue measure on `ℝ` is a globally doubling metric measure. -/
theorem isDoublingMetricMeasure_real_volume :
    IsDoublingMetricMeasure (volume : Measure ℝ) :=
  isDoublingMetricMeasureWith_real_volume.isDoublingMetricMeasure

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` is a Borel-regular metric measure. -/
theorem isBorelRegularMetricMeasure_euclidean_volume (n : ℕ) :
    IsBorelRegularMetricMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  isBorelRegularMetricMeasure_of_isAddHaarMeasure volume

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` is globally closed-ball doubling with constant
`2 ^ n`. -/
theorem isDoublingMetricMeasureWith_euclidean_volume (n : ℕ) :
    IsDoublingMetricMeasureWith ((2 : ℝ) ^ n) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  simpa [finrank_euclideanSpace_fin] using
    isDoublingMetricMeasureWith_of_isAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` is a globally doubling metric measure. -/
theorem isDoublingMetricMeasure_euclidean_volume (n : ℕ) :
    IsDoublingMetricMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (isDoublingMetricMeasureWith_euclidean_volume n).isDoublingMetricMeasure

/-- On any nonempty pseudometric space, the zero measure is not a Borel-regular metric measure. -/
theorem not_isBorelRegularMetricMeasure_zero {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    ¬ IsBorelRegularMetricMeasure (0 : Measure X) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hpos := IsBorelRegularMetricMeasure.measure_ball_pos (0 : Measure X) x zero_lt_one
  simp at hpos

/-- On any nonempty pseudometric space, the zero measure is not a globally doubling metric
measure. -/
theorem not_isDoublingMetricMeasure_zero {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    [MeasurableSpace X] :
    ¬ IsDoublingMetricMeasure (0 : Measure X) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hpos := IsDoublingMetricMeasure.measure_closedBall_pos (0 : Measure X) x zero_lt_one
  simp at hpos

private lemma factorial_mul_two_pow_le (n k : ℕ) :
    (n + 1).factorial * 2 ^ k ≤ (n + 1 + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (n + 1).factorial * 2 ^ (k + 1)
      _ = 2 * ((n + 1).factorial * 2 ^ k) := by ring
      _ ≤ (n + 1 + k + 1) * (n + 1 + k).factorial := Nat.mul_le_mul (by omega) ih
      _ = (n + 1 + (k + 1)).factorial := by
          rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, Nat.factorial_succ]

/-- The purely atomic factorial measure `∑_{n ≥ 0} (n!)⁻¹ • δ_{2⁻ⁿ}` on `ℝ` is a finite Borel
measure. -/
theorem isFiniteMeasure_factorial_atomic_real :
    IsFiniteMeasure
      (Measure.sum fun n : ℕ ↦ (n.factorial : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ)⁻¹ ^ n)) := by
  refine ⟨?_⟩
  have hw_sum : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹) := by
    simpa using Real.summable_pow_div_factorial (1 : ℝ)
  have heq : (Measure.sum fun n : ℕ ↦ (n.factorial : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ)⁻¹ ^ n))
      Set.univ = ∑' n : ℕ, ENNReal.ofReal (n.factorial : ℝ)⁻¹ := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    refine tsum_congr fun n ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
      ENNReal.ofReal_natCast]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hw_sum]
  exact ENNReal.ofReal_lt_top

/-- The finite atomic Borel measure `∑_{n ≥ 0} (n!)⁻¹ • δ_{2⁻ⁿ}` on `ℝ` is not globally doubling:
around `0`, the closed-ball ratio at radius `r = (3 / 4) * 2⁻ⁿ` grows at least linearly in `n`. -/
theorem not_isDoublingMetricMeasure_factorial_atomic_real :
    ¬ IsDoublingMetricMeasure
      (Measure.sum fun n : ℕ ↦ (n.factorial : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ)⁻¹ ^ n)) := by
  let w : ℕ → ℝ := fun n ↦ (n.factorial : ℝ)⁻¹
  let μ : Measure ℝ :=
    Measure.sum fun n : ℕ ↦ (n.factorial : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ)⁻¹ ^ n)
  have hweight : ∀ n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ = ENNReal.ofReal (w n) := fun n ↦ by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
      ENNReal.ofReal_natCast]
  rintro ⟨⟨γ, hγ⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * γ)
  let r : ℝ := (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n
  have hr_pos : 0 < r := by positivity
  have hlow : ENNReal.ofReal (w n) ≤ μ (Metric.closedBall (0 : ℝ) (2 * r)) := by
    rw [Measure.sum_apply _ Metric.isClosed_closedBall.measurableSet]
    have hmem : (2 : ℝ)⁻¹ ^ n ∈ Metric.closedBall (0 : ℝ) (2 * r) := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
      have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
      dsimp only [r]
      linarith
    have hterm : ENNReal.ofReal (w n) =
        ((n.factorial : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ)⁻¹ ^ n))
          (Metric.closedBall (0 : ℝ) (2 * r)) := by
      simp only [smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet,
        Set.indicator_of_mem hmem, Pi.one_apply, mul_one, hweight]
    exact hterm.trans_le (le_tsum (f := fun k : ℕ ↦
      ((k.factorial : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ)⁻¹ ^ k))
        (Metric.closedBall (0 : ℝ) (2 * r))) n)
  have hup : μ (Metric.closedBall (0 : ℝ) r) ≤ ENNReal.ofReal (2 * w (n + 1)) := by
    let g : ℕ → ℝ := fun k ↦ if k < n + 1 then 0 else w (n + 1) * (2 : ℝ)⁻¹ ^ (k - (n + 1))
    have hg_shift : (fun k ↦ g (k + (n + 1))) = fun k ↦ w (n + 1) * (2 : ℝ)⁻¹ ^ k := by
      ext k
      dsimp only [g]
      split_ifs with hlt
      · omega
      · simp
    have hg_hasSum : HasSum g (2 * w (n + 1)) := by
      have h0 : HasSum (fun k ↦ g (k + (n + 1))) (w (n + 1) * 2) := by
        rw [hg_shift]
        simpa only [one_div] using hasSum_geometric_two.mul_left (w (n + 1))
      have hhead : ∑ i ∈ Finset.range (n + 1), g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hlt : i < n + 1 := Finset.mem_range.mp hi
        dsimp only [g]
        split_ifs
        rfl
      simpa [hhead, mul_comm] using h0.sum_range_add
    have hle : ∀ k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ)⁻¹ ^ k))
        (Metric.closedBall (0 : ℝ) r) ≤ ENNReal.ofReal (g k) := fun k ↦ by
      by_cases hk : k < n + 1
      · have hnotmem : (2 : ℝ)⁻¹ ^ k ∉ Metric.closedBall (0 : ℝ) r := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity), not_le]
          have hmono := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
            (Nat.lt_succ_iff.mp hk)
          have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
          dsimp only [r]
          linarith
        simp only [smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet,
          Set.indicator_of_notMem hnotmem, mul_zero, zero_le]
      · have hfact : w k ≤ g k := by
          have hnat : (n + 1).factorial * 2 ^ (k - (n + 1)) ≤ k.factorial := by
            have hk_eq : n + 1 + (k - (n + 1)) = k := by omega
            simpa only [hk_eq] using factorial_mul_two_pow_le n (k - (n + 1))
          have hcast : ((n + 1).factorial : ℝ) * (2 : ℝ) ^ (k - (n + 1)) ≤ (k.factorial : ℝ) := by
            exact_mod_cast hnat
          simp only [g, hk, ↓reduceIte]
          simpa [w, inv_pow, mul_inv, mul_comm] using inv_anti₀ (by positivity) hcast
        simp only [smul_apply, smul_eq_mul, hweight]
        have hdir : Measure.dirac ((2 : ℝ)⁻¹ ^ k) (Metric.closedBall (0 : ℝ) r) ≤ 1 :=
          (measure_mono (subset_univ _)).trans (by simp)
        exact (mul_le_mul_of_nonneg_left hdir zero_le).trans
          (by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hfact)
    calc μ (Metric.closedBall (0 : ℝ) r)
      _ = ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ)⁻¹ ^ k))
            (Metric.closedBall (0 : ℝ) r) :=
          Measure.sum_apply _ Metric.isClosed_closedBall.measurableSet
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (g k) := tsum_le_tsum hle
      _ = ENNReal.ofReal (2 * w (n + 1)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp only [g]; split_ifs <;> positivity)
            hg_hasSum.summable, hg_hasSum.tsum_eq]
  have hreal : w n ≤ γ * (2 * w (n + 1)) := by
    have henn : ENNReal.ofReal (w n) ≤ ENNReal.ofReal (γ * (2 * w (n + 1))) :=
      hlow.trans <| (hγ.measure_closedBall_two_mul_le 0 hr_pos).trans <| by
        rw [ENNReal.ofReal_mul hγ.pos.le]
        exact mul_le_mul_right hup _
    exact (ENNReal.ofReal_le_ofReal_iff (by dsimp only [w]; have := hγ.pos; positivity)).mp henn
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsucc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h1 : (n.factorial : ℝ)⁻¹ ≤ γ * (2 * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))⁻¹) := by
    simpa [w, Nat.factorial_succ, Nat.cast_mul] using hreal
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hsucc_pos.le) hfact_pos.le
  field_simp [hfact_pos.ne', hsucc_pos.ne'] at h2
  push_cast at h2
  linarith

end Witnesses

end MeasureTheory
