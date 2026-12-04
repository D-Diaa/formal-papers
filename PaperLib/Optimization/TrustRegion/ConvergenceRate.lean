module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Q-Linear and Q-Superlinear Convergence Rates and Ostrowski's Theorem

Reusable Layer 3 infrastructure for sequence convergence rates and isolated-cluster-point
convergence on pseudometric, metric, and normed additive groups:

- **Q-linear convergence** (`ConvergesQLinearlyTo`): ratio-free contraction
  `dist (x (l + 1)) xStar ≤ r * dist (x l) xStar` (`0 < r < 1`), avoiding Lean's totalized
  `a / 0 = 0` pitfall, with geometric tail bounds, error summability, and guarded quotients.
- **Q-superlinear convergence** (`ConvergesQSuperlinearlyTo`): contraction for every `r > 0`,
  vanishing-factor equivalence, unconditional/guarded quotients, and Q-quadratic criterion.
- **Ostrowski's isolated cluster-point theorem**: local convergence to a cluster point `xStar`
  isolated in a compact `closedBall xStar r` (`r > 0`) under vanishing steps
  `dist (x (l + 1)) (x l) → 0` (no global boundedness), plus `ProperSpace` and
  `NormedAddCommGroup` corollaries.
- **Sharpness witnesses** on `ℝ`: geometric `q ^ n` (`(1 / 2) ^ n`), superlinear
  `(1 / 2) ^ (n ^ 2)`, sublinear harmonic `1 / (n + 1)`, alternating `0`/`1` division trap, and
  alternating `(-1) ^ n` Ostrowski step-shrinking counterexample.

## Main declarations

- `ConvergesQLinearlyTo`, `convergesQLinearlyTo_def`, `convergesQLinearlyTo_iff`,
  `ConvergesQLinearlyTo.mono_rate`, `ConvergesQLinearlyTo.eventually_dist_zero_imp`,
  `convergesQLinearlyTo_congr`, `dist_le_pow_mul_of_forall_ge`,
  `ConvergesQLinearlyTo.exists_geometric_tail_bound`, `ConvergesQLinearlyTo.tendsto_dist_zero`,
  `ConvergesQLinearlyTo.tendsto`, `ConvergesQLinearlyTo.summable_dist`,
  `ConvergesQLinearlyTo.unique_limit`, `convergesQLinearlyTo_iff_dist_div_le`,
  `convergesQLinearlyTo_iff_exists_div_le`, `convergesQLinearlyTo_iff_div_le_of_eventually_ne`.
- `ConvergesQSuperlinearlyTo`, `convergesQSuperlinearlyTo_def`, `convergesQSuperlinearlyTo_iff`,
  `ConvergesQSuperlinearlyTo.convergesQLinearlyTo`, `ConvergesQSuperlinearlyTo.tendsto`,
  `ConvergesQSuperlinearlyTo.unique_limit`, `convergesQSuperlinearlyTo_congr`,
  `ConvergesQSuperlinearlyTo.tendsto_dist_div_zero`,
  `convergesQSuperlinearlyTo_of_eventually_le_mul`,
  `convergesQSuperlinearlyTo_iff_tendsto_dist_div_of_guard`,
  `convergesQSuperlinearlyTo_iff_exists_tendsto_zero`,
  `convergesQSuperlinearlyTo_iff_tendsto_dist_div`, `convergesQSuperlinearlyTo_iff_tendsto_div`,
  `convergesQSuperlinearlyTo_iff_tendsto_norm_div`,
  `convergesQSuperlinearlyTo_of_eventually_le_mul_sq`.
- `eventually_mem_ball_of_isolated_mapClusterPt`,
  `tendsto_of_isolated_mapClusterPt_of_tendsto_dist_succ`,
  `tendsto_of_isolated_mapClusterPt_properSpace`,
  `tendsto_of_isolated_mapClusterPt_of_tendsto_norm_sub_succ`,
  `tendsto_of_isolated_mapClusterPt_normed_properSpace`.
- `convergesQLinearlyTo_pow_iff`, `not_convergesQSuperlinearlyTo_pow`,
  `convergesQLinearlyTo_half_pow`, `not_convergesQSuperlinearlyTo_half_pow`,
  `convergesQSuperlinearlyTo_half_pow_sq`, `tendsto_harmonic_zero`,
  `not_convergesQLinearlyTo_harmonic`, `alternating_zero_one_div_eq_zero`,
  `not_convergesQLinearlyTo_alternating_zero_one`, `mapClusterPt_one_neg_one_pow`,
  `isolated_mapClusterPt_neg_one_pow`, `not_tendsto_neg_one_pow_one`,
  `exists_ostrowski_step_sharpness_witness`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Optimization

private lemma eventually_step_dist_le_congr {H : Type*} [PseudoMetricSpace H]
    {x y : ℕ → H} {xStar : H} {r : ℝ} (hxy : x =ᶠ[atTop] y) :
    (∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ r * dist (x l) xStar) ↔
      ∀ᶠ l in atTop, dist (y (l + 1)) xStar ≤ r * dist (y l) xStar := by
  have h1 : (fun l ↦ x (l + 1)) =ᶠ[atTop] (fun l ↦ y (l + 1)) :=
    (tendsto_add_atTop_nat 1).eventually hxy
  constructor <;> intro h <;>
    exact (h.and (hxy.and h1)).mono fun _ hl ↦ by simpa [hl.2.1, hl.2.2] using hl.1

private lemma mul_le_iff_zero_imp_and_div_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) : a ≤ r * b ↔ (b = 0 → a = 0) ∧ a / b ≤ r := by
  constructor
  · intro h
    refine ⟨fun hb0 ↦ le_antisymm (by simpa [hb0] using h) ha, ?_⟩
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · rw [← hb0, div_zero]; exact hr
    · exact (div_le_iff₀ hbpos).mpr h
  · rintro ⟨h0, hdiv⟩
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · rw [h0 hb0.symm, ← hb0, mul_zero]
    · exact (div_le_iff₀ hbpos).mp hdiv

/-! ### Q-linear convergence -/

section QLinear

variable {H : Type*} [PseudoMetricSpace H]

/-- A sequence `x : ℕ → H` in a pseudometric space converges Q-linearly to `xStar` with factor
`r ∈ (0, 1)` if `dist (x (l + 1)) xStar ≤ r * dist (x l) xStar` holds eventually. -/
def ConvergesQLinearlyTo (x : ℕ → H) (xStar : H) (r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ r * dist (x l) xStar

/-- Definitional equality unfolding `Optimization.ConvergesQLinearlyTo`. -/
lemma convergesQLinearlyTo_def (x : ℕ → H) (xStar : H) (r : ℝ) :
    ConvergesQLinearlyTo x xStar r =
      (0 < r ∧ r < 1 ∧ ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ r * dist (x l) xStar) :=
  rfl

/-- Simplification characterization of `Optimization.ConvergesQLinearlyTo`. -/
@[simp, grind =]
lemma convergesQLinearlyTo_iff {x : ℕ → H} {xStar : H} {r : ℝ} :
    ConvergesQLinearlyTo x xStar r ↔
      0 < r ∧ r < 1 ∧ ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ r * dist (x l) xStar :=
  Iff.rfl

/-- Monotonicity of Q-linear convergence in the contraction factor (`r₁ ≤ r₂ < 1`). -/
theorem ConvergesQLinearlyTo.mono_rate {x : ℕ → H} {xStar : H} {r₁ r₂ : ℝ}
    (hx : ConvergesQLinearlyTo x xStar r₁) (hle : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    ConvergesQLinearlyTo x xStar r₂ :=
  ⟨lt_of_lt_of_le hx.1 hle, hr₂,
    hx.2.2.mono fun _ hl ↦ hl.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩

/-- Eventually, hitting zero distance to `xStar` forces the next iterate to stay at distance `0`.
-/
lemma ConvergesQLinearlyTo.eventually_dist_zero_imp {x : ℕ → H} {xStar : H} {r : ℝ}
    (hx : ConvergesQLinearlyTo x xStar r) :
    ∀ᶠ l in atTop, dist (x l) xStar = 0 → dist (x (l + 1)) xStar = 0 :=
  hx.2.2.mono fun _ hl h0 ↦ le_antisymm (by simpa [h0] using hl) dist_nonneg

/-- Q-linear convergence is invariant under eventual equality of sequences. -/
theorem convergesQLinearlyTo_congr {x y : ℕ → H} {xStar : H} {r : ℝ} (hxy : x =ᶠ[atTop] y) :
    ConvergesQLinearlyTo x xStar r ↔ ConvergesQLinearlyTo y xStar r := by
  simp only [convergesQLinearlyTo_iff, eventually_step_dist_le_congr hxy]

/-- Explicit geometric tail bound by induction from a one-step contraction beyond `N`. -/
theorem dist_le_pow_mul_of_forall_ge {x : ℕ → H} {xStar : H} {r : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (hrec : ∀ l ≥ N, dist (x (l + 1)) xStar ≤ r * dist (x l) xStar) (k : ℕ) :
    dist (x (N + k)) xStar ≤ r ^ k * dist (x N) xStar := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      dist (x (N + (k + 1))) xStar = dist (x (N + k + 1)) xStar := by rw [Nat.add_assoc]
      _ ≤ r * dist (x (N + k)) xStar := hrec (N + k) (Nat.le_add_right N k)
      _ ≤ r * (r ^ k * dist (x N) xStar) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (k + 1) * dist (x N) xStar := by rw [pow_succ', mul_assoc]

/-- Any Q-linearly convergent sequence admits an eventual geometric tail bound. -/
theorem ConvergesQLinearlyTo.exists_geometric_tail_bound {x : ℕ → H} {xStar : H} {r : ℝ}
    (hx : ConvergesQLinearlyTo x xStar r) :
    ∃ N : ℕ, ∀ k : ℕ, dist (x (N + k)) xStar ≤ r ^ k * dist (x N) xStar := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx.2.2
  exact ⟨N, dist_le_pow_mul_of_forall_ge hx.1.le hN⟩

/-- Any Q-linearly convergent sequence has errors tending to `0`. -/
theorem ConvergesQLinearlyTo.tendsto_dist_zero {x : ℕ → H} {xStar : H} {r : ℝ}
    (hx : ConvergesQLinearlyTo x xStar r) :
    Tendsto (fun l ↦ dist (x l) xStar) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := hx.exists_geometric_tail_bound
  have hpow : Tendsto (fun k ↦ r ^ k * dist (x N) xStar) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2.1).mul_const (dist (x N) xStar)
  have hshift := squeeze_zero (fun _ ↦ dist_nonneg) hN hpow
  exact (tendsto_add_atTop_iff_nat N).mp (by simpa [Nat.add_comm] using hshift)

/-- Any Q-linearly convergent sequence converges to `xStar`. -/
theorem ConvergesQLinearlyTo.tendsto {x : ℕ → H} {xStar : H} {r : ℝ}
    (hx : ConvergesQLinearlyTo x xStar r) : Tendsto x atTop (𝓝 xStar) :=
  tendsto_iff_dist_tendsto_zero.mpr hx.tendsto_dist_zero

/-- The errors `dist (x l) xStar` of a Q-linearly convergent sequence are summable. -/
theorem ConvergesQLinearlyTo.summable_dist {x : ℕ → H} {xStar : H} {r : ℝ}
    (hx : ConvergesQLinearlyTo x xStar r) : Summable (fun l ↦ dist (x l) xStar) := by
  obtain ⟨N, hN⟩ := hx.exists_geometric_tail_bound
  have hgeom := (summable_geometric_of_lt_one hx.1.le hx.2.1).mul_right (dist (x N) xStar)
  have htail : Summable (fun k ↦ dist (x (k + N)) xStar) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun k ↦ by simpa [Nat.add_comm] using hN k) hgeom
  exact (summable_nat_add_iff N).mp htail

/-- Exact guarded quotient characterization of Q-linear convergence on any pseudometric space.
The guard `dist (x l) xStar = 0 → dist (x (l + 1)) xStar = 0` rules out Lean's totalized
`a / 0 = 0 ≤ r` default. -/
theorem convergesQLinearlyTo_iff_dist_div_le {x : ℕ → H} {xStar : H} {r : ℝ} :
    ConvergesQLinearlyTo x xStar r ↔
      0 < r ∧ r < 1 ∧ ∀ᶠ l in atTop,
        (dist (x l) xStar = 0 → dist (x (l + 1)) xStar = 0) ∧
        dist (x (l + 1)) xStar / dist (x l) xStar ≤ r := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.mono fun _ hl ↦
      (mul_le_iff_zero_imp_and_div_le dist_nonneg dist_nonneg h.1.le).mp hl⟩
  · rintro ⟨hr0, hr1, hdiv⟩
    exact ⟨hr0, hr1, hdiv.mono fun _ hl ↦
      (mul_le_iff_zero_imp_and_div_le dist_nonneg dist_nonneg hr0.le).mpr hl⟩

end QLinear

section QLinearMetric

/-- Uniqueness of Q-linear limits in a metric space. -/
theorem ConvergesQLinearlyTo.unique_limit {H : Type*} [MetricSpace H]
    {x : ℕ → H} {x₁ x₂ : H} {r₁ r₂ : ℝ} (h₁ : ConvergesQLinearlyTo x x₁ r₁)
    (h₂ : ConvergesQLinearlyTo x x₂ r₂) : x₁ = x₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Tail-index and guarded quotient characterization of Q-linear convergence in a normed additive
group, handling the `0 / 0 = 0` totalized default when `x l = xStar`. -/
theorem convergesQLinearlyTo_iff_exists_div_le {H : Type*} [NormedAddCommGroup H]
    {x : ℕ → H} {xStar : H} {r : ℝ} :
    ConvergesQLinearlyTo x xStar r ↔
      0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ l ≥ N,
        (x l = xStar → x (l + 1) = xStar) ∧
        ‖x (l + 1) - xStar‖ / ‖x l - xStar‖ ≤ r := by
  rw [convergesQLinearlyTo_iff_dist_div_le, eventually_atTop]
  simp only [dist_eq_norm, norm_eq_zero, sub_eq_zero]

/-- Quotient characterization of Q-linear convergence when `x l ≠ xStar` eventually. -/
theorem convergesQLinearlyTo_iff_div_le_of_eventually_ne {H : Type*} [NormedAddCommGroup H]
    {x : ℕ → H} {xStar : H} {r : ℝ} (hne : ∀ᶠ l in atTop, x l ≠ xStar) :
    ConvergesQLinearlyTo x xStar r ↔
      0 < r ∧ r < 1 ∧ ∀ᶠ l in atTop, ‖x (l + 1) - xStar‖ / ‖x l - xStar‖ ≤ r := by
  rw [convergesQLinearlyTo_iff_dist_div_le]
  simp only [dist_eq_norm, norm_eq_zero, sub_eq_zero]
  exact ⟨fun ⟨hr0, hr1, h⟩ ↦ ⟨hr0, hr1, h.mono fun _ hl ↦ hl.2⟩,
    fun ⟨hr0, hr1, h⟩ ↦ ⟨hr0, hr1,
      (h.and hne).mono fun _ hl ↦ ⟨fun h0 ↦ absurd h0 hl.2, hl.1⟩⟩⟩

end QLinearMetric

/-! ### Q-superlinear convergence -/

section QSuperlinear

variable {H : Type*} [PseudoMetricSpace H]

/-- A sequence `x : ℕ → H` in a pseudometric space converges Q-superlinearly to `xStar` if for
every `r > 0`, `dist (x (l + 1)) xStar ≤ r * dist (x l) xStar` holds eventually. -/
def ConvergesQSuperlinearlyTo (x : ℕ → H) (xStar : H) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ r * dist (x l) xStar

/-- Definitional equality unfolding `Optimization.ConvergesQSuperlinearlyTo`. -/
lemma convergesQSuperlinearlyTo_def (x : ℕ → H) (xStar : H) :
    ConvergesQSuperlinearlyTo x xStar =
      (∀ r : ℝ, 0 < r → ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ r * dist (x l) xStar) :=
  rfl

/-- Simplification characterization of `Optimization.ConvergesQSuperlinearlyTo`. -/
@[simp, grind =]
lemma convergesQSuperlinearlyTo_iff {x : ℕ → H} {xStar : H} :
    ConvergesQSuperlinearlyTo x xStar ↔
      ∀ r : ℝ, 0 < r → ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ r * dist (x l) xStar :=
  Iff.rfl

/-- Q-superlinear convergence implies Q-linear convergence with every factor `r ∈ (0, 1)`. -/
theorem ConvergesQSuperlinearlyTo.convergesQLinearlyTo {x : ℕ → H} {xStar : H}
    (hx : ConvergesQSuperlinearlyTo x xStar) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ConvergesQLinearlyTo x xStar r :=
  ⟨hr0, hr1, hx r hr0⟩

/-- Any Q-superlinearly convergent sequence converges to `xStar`. -/
theorem ConvergesQSuperlinearlyTo.tendsto {x : ℕ → H} {xStar : H}
    (hx : ConvergesQSuperlinearlyTo x xStar) : Tendsto x atTop (𝓝 xStar) :=
  (hx.convergesQLinearlyTo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).tendsto

/-- Q-superlinear convergence is invariant under eventual equality of sequences. -/
theorem convergesQSuperlinearlyTo_congr {x y : ℕ → H} {xStar : H} (hxy : x =ᶠ[atTop] y) :
    ConvergesQSuperlinearlyTo x xStar ↔ ConvergesQSuperlinearlyTo y xStar := by
  simp only [convergesQSuperlinearlyTo_iff, eventually_step_dist_le_congr hxy]

/-- Unconditional quotient limit: under Q-superlinear convergence, the error ratio tends to `0`
(even at indices where `dist (x l) xStar = 0`, using `0 / 0 = 0`). -/
theorem ConvergesQSuperlinearlyTo.tendsto_dist_div_zero {x : ℕ → H} {xStar : H}
    (hx : ConvergesQSuperlinearlyTo x xStar) :
    Tendsto (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx (ε / 2) (half_pos hε))
  refine ⟨N, fun l hl ↦ ?_⟩
  have hnn : 0 ≤ dist (x (l + 1)) xStar / dist (x l) xStar := div_nonneg dist_nonneg dist_nonneg
  have hle : dist (x (l + 1)) xStar / dist (x l) xStar ≤ ε / 2 := by
    rcases eq_or_lt_of_le (dist_nonneg (x := x l) (y := xStar)) with h0 | hpos
    · rw [← h0, div_zero]; exact (half_pos hε).le
    · exact (div_le_iff₀ hpos).mpr (hN l hl)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Sufficient criterion via a vanishing factor sequence `ε → 0`. -/
theorem convergesQSuperlinearlyTo_of_eventually_le_mul {x : ℕ → H} {xStar : H}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ ε l * dist (x l) xStar) :
    ConvergesQSuperlinearlyTo x xStar := fun _ hr ↦
  (hle.and (hε (Iio_mem_nhds hr))).mono fun _ hl ↦
    hl.1.trans (mul_le_mul_of_nonneg_right hl.2.le dist_nonneg)

private lemma eventually_dist_le_div_mul {x : ℕ → H} {xStar : H}
    (hg : ∀ᶠ l in atTop, dist (x l) xStar = 0 → dist (x (l + 1)) xStar = 0) :
    ∀ᶠ l in atTop,
      dist (x (l + 1)) xStar ≤ (dist (x (l + 1)) xStar / dist (x l) xStar) * dist (x l) xStar :=
  hg.mono fun l hl ↦ by
    by_cases h0 : dist (x l) xStar = 0
    · rw [hl h0, h0, mul_zero]
    · rw [div_mul_cancel₀ _ h0]

/-- Unconditional guarded quotient characterization of Q-superlinear convergence. -/
theorem convergesQSuperlinearlyTo_iff_tendsto_dist_div_of_guard {x : ℕ → H} {xStar : H} :
    ConvergesQSuperlinearlyTo x xStar ↔
      (∀ᶠ l in atTop, dist (x l) xStar = 0 → dist (x (l + 1)) xStar = 0) ∧
      Tendsto (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar) atTop (𝓝 0) :=
  ⟨fun hx ↦ ⟨(hx.convergesQLinearlyTo (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)).eventually_dist_zero_imp, hx.tendsto_dist_div_zero⟩,
    fun ⟨hg, hlim⟩ ↦
      convergesQSuperlinearlyTo_of_eventually_le_mul hlim (eventually_dist_le_div_mul hg)⟩

/-- Unconditional vanishing-factor characterization of Q-superlinear convergence. -/
theorem convergesQSuperlinearlyTo_iff_exists_tendsto_zero {x : ℕ → H} {xStar : H} :
    ConvergesQSuperlinearlyTo x xStar ↔
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ ε l * dist (x l) xStar :=
  ⟨fun hx ↦ let ⟨hg, hlim⟩ := convergesQSuperlinearlyTo_iff_tendsto_dist_div_of_guard.mp hx
      ⟨_, hlim, eventually_dist_le_div_mul hg⟩,
    fun ⟨_, hε, hle⟩ ↦ convergesQSuperlinearlyTo_of_eventually_le_mul hε hle⟩

/-- Quotient characterization of Q-superlinear convergence when `dist (x l) xStar ≠ 0`
eventually. -/
theorem convergesQSuperlinearlyTo_iff_tendsto_dist_div {x : ℕ → H} {xStar : H}
    (hne : ∀ᶠ l in atTop, dist (x l) xStar ≠ 0) :
    ConvergesQSuperlinearlyTo x xStar ↔
      Tendsto (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar) atTop (𝓝 0) := by
  rw [convergesQSuperlinearlyTo_iff_tendsto_dist_div_of_guard]
  exact and_iff_right (hne.mono fun _ h h0 ↦ absurd h0 h)

/-- Q-quadratic convergence together with `Tendsto x atTop (𝓝 xStar)` implies Q-superlinear
convergence. -/
theorem convergesQSuperlinearlyTo_of_eventually_le_mul_sq {x : ℕ → H} {xStar : H} {C : ℝ}
    (hlim : Tendsto x atTop (𝓝 xStar))
    (hle : ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ C * dist (x l) xStar ^ 2) :
    ConvergesQSuperlinearlyTo x xStar := by
  have hε : Tendsto (fun l ↦ C * dist (x l) xStar) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hlim).const_mul C
  exact convergesQSuperlinearlyTo_of_eventually_le_mul hε
    (hle.mono fun _ hl ↦ by simpa [sq, mul_assoc] using hl)

end QSuperlinear

section QSuperlinearMetric

/-- Uniqueness of Q-superlinear limits in a metric space. -/
theorem ConvergesQSuperlinearlyTo.unique_limit {H : Type*} [MetricSpace H]
    {x : ℕ → H} {x₁ x₂ : H} (h₁ : ConvergesQSuperlinearlyTo x x₁)
    (h₂ : ConvergesQSuperlinearlyTo x x₂) : x₁ = x₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Quotient characterization of Q-superlinear convergence in a metric space when
`x l ≠ xStar` eventually. -/
theorem convergesQSuperlinearlyTo_iff_tendsto_div {H : Type*} [MetricSpace H]
    {x : ℕ → H} {xStar : H} (hne : ∀ᶠ l in atTop, x l ≠ xStar) :
    ConvergesQSuperlinearlyTo x xStar ↔
      Tendsto (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar) atTop (𝓝 0) :=
  convergesQSuperlinearlyTo_iff_tendsto_dist_div (hne.mono fun _ hl ↦ dist_ne_zero.mpr hl)

/-- Quotient characterization of Q-superlinear convergence in a normed additive group when
`x l ≠ xStar` eventually. -/
theorem convergesQSuperlinearlyTo_iff_tendsto_norm_div {H : Type*} [NormedAddCommGroup H]
    {x : ℕ → H} {xStar : H} (hne : ∀ᶠ l in atTop, x l ≠ xStar) :
    ConvergesQSuperlinearlyTo x xStar ↔
      Tendsto (fun l ↦ ‖x (l + 1) - xStar‖ / ‖x l - xStar‖) atTop (𝓝 0) := by
  simpa only [dist_eq_norm] using convergesQSuperlinearlyTo_iff_tendsto_div hne

end QSuperlinearMetric

/-! ### Ostrowski's isolated cluster-point convergence theorem -/

section Ostrowski

variable {X : Type*} [MetricSpace X]

private lemma eventually_not_mem_annulus {x : ℕ → X} {xStar : X} {r : ℝ}
    (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall xStar r))
    (hisol : ∀ y ∈ Metric.closedBall xStar r, MapClusterPt y atTop x → y = xStar) :
    ∀ᶠ l in atTop, x l ∉ {y : X | r / 2 ≤ dist y xStar ∧ dist y xStar ≤ r} := by
  let A : Set X := {y : X | r / 2 ≤ dist y xStar ∧ dist y xStar ≤ r}
  have hA_sub : A ⊆ Metric.closedBall xStar r := fun _ hy ↦ hy.2
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hA_compact : IsCompact A := hcompact.of_isClosed_subset hA_closed hA_sub
  by_contra hnot
  have hfreq : ∃ᶠ l in atTop, x l ∈ A :=
    (Filter.not_eventually.mp hnot).mono fun _ hl ↦ not_not.mp hl
  obtain ⟨y, hyA, hyC⟩ := hA_compact.exists_mapClusterPt_of_frequently hfreq
  have hge : r / 2 ≤ dist y xStar := hyA.1
  rw [hisol y (hA_sub hyA) hyC, dist_self] at hge
  linarith

/-- Local trapping lemma for Ostrowski's theorem: under vanishing steps and local compactness and
isolation on `closedBall xStar r`, the sequence eventually stays inside `ball xStar (r / 2)`. -/
theorem eventually_mem_ball_of_isolated_mapClusterPt {x : ℕ → X} {xStar : X} {r : ℝ}
    (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall xStar r))
    (hcluster : MapClusterPt xStar atTop x)
    (hstep : Tendsto (fun l ↦ dist (x (l + 1)) (x l)) atTop (𝓝 0))
    (hisol : ∀ y ∈ Metric.closedBall xStar r, MapClusterPt y atTop x → y = xStar) :
    ∀ᶠ l in atTop, x l ∈ Metric.ball xStar (r / 2) := by
  let A : Set X := {y : X | r / 2 ≤ dist y xStar ∧ dist y xStar ≤ r}
  have hnotA := eventually_not_mem_annulus hr hcompact hisol
  have hhalf : 0 < r / 2 := half_pos hr
  have hsmall : ∀ᶠ l in atTop, dist (x (l + 1)) (x l) < r / 2 := hstep (Iio_mem_nhds hhalf)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnotA.and hsmall)
  have hfreq := hcluster.frequently (Metric.ball_mem_nhds xStar hhalf)
  obtain ⟨l₀, hl₀N, hl₀_ball⟩ := (Filter.frequently_atTop.mp hfreq) N
  refine eventually_atTop.mpr ⟨l₀, fun l hl ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction k with
  | zero => simpa using hl₀_ball
  | succ k ih =>
    have hstepk : dist (x (l₀ + k + 1)) (x (l₀ + k)) < r / 2 := (hN (l₀ + k) (by omega)).2
    have hnotAk : x (l₀ + k + 1) ∉ A := (hN (l₀ + k + 1) (by omega)).1
    have hprev : dist (x (l₀ + k)) xStar < r / 2 := Metric.mem_ball.mp ih
    have htri : dist (x (l₀ + k + 1)) xStar < r := by
      have h := dist_triangle (x (l₀ + k + 1)) (x (l₀ + k)) xStar
      linarith
    have hlt : dist (x (l₀ + k + 1)) xStar < r / 2 := by
      by_contra hge; push Not at hge; exact hnotAk ⟨hge, htri.le⟩
    simpa [Metric.mem_ball, Nat.add_assoc] using hlt

/-- **Ostrowski's isolated cluster-point theorem**: if `x : ℕ → X` has vanishing steps
`dist (x (l + 1)) (x l) → 0` and `xStar` is a cluster point isolated inside a compact closed ball
`Metric.closedBall xStar r` (`r > 0`), then `x` converges to `xStar`. No global boundedness is
assumed. -/
theorem tendsto_of_isolated_mapClusterPt_of_tendsto_dist_succ {x : ℕ → X} {xStar : X} {r : ℝ}
    (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall xStar r))
    (hcluster : MapClusterPt xStar atTop x)
    (hstep : Tendsto (fun l ↦ dist (x (l + 1)) (x l)) atTop (𝓝 0))
    (hisol : ∀ y ∈ Metric.closedBall xStar r, MapClusterPt y atTop x → y = xStar) :
    Tendsto x atTop (𝓝 xStar) := by
  have hball := eventually_mem_ball_of_isolated_mapClusterPt hr hcompact hcluster hstep hisol
  have hclosed : ∀ᶠ l in atTop, x l ∈ Metric.closedBall xStar r :=
    hball.mono fun _ hl ↦ Metric.mem_closedBall.mpr (by linarith [Metric.mem_ball.mp hl])
  exact hcompact.tendsto_nhds_of_unique_mapClusterPt hclosed hisol

/-- **Ostrowski's theorem on a proper metric space**: discharges `isCompact_closedBall`
automatically. -/
theorem tendsto_of_isolated_mapClusterPt_properSpace [ProperSpace X]
    {x : ℕ → X} {xStar : X} {r : ℝ} (hr : 0 < r)
    (hcluster : MapClusterPt xStar atTop x)
    (hstep : Tendsto (fun l ↦ dist (x (l + 1)) (x l)) atTop (𝓝 0))
    (hisol : ∀ y ∈ Metric.closedBall xStar r, MapClusterPt y atTop x → y = xStar) :
    Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_isolated_mapClusterPt_of_tendsto_dist_succ hr
    (isCompact_closedBall xStar r) hcluster hstep hisol

end Ostrowski

section OstrowskiNormed

variable {H : Type*} [NormedAddCommGroup H]

/-- **Ostrowski's theorem in a normed additive group**, with step condition
`‖x (l + 1) - x l‖ → 0`. -/
theorem tendsto_of_isolated_mapClusterPt_of_tendsto_norm_sub_succ
    {x : ℕ → H} {xStar : H} {r : ℝ} (hr : 0 < r)
    (hcompact : IsCompact (Metric.closedBall xStar r))
    (hcluster : MapClusterPt xStar atTop x)
    (hstep : Tendsto (fun l ↦ ‖x (l + 1) - x l‖) atTop (𝓝 0))
    (hisol : ∀ y ∈ Metric.closedBall xStar r, MapClusterPt y atTop x → y = xStar) :
    Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_isolated_mapClusterPt_of_tendsto_dist_succ hr hcompact hcluster
    (by simpa only [← dist_eq_norm] using hstep) hisol

/-- **Ostrowski's theorem in a proper normed additive group** (e.g., finite-dimensional real
normed spaces), with step condition `‖x (l + 1) - x l‖ → 0`. -/
theorem tendsto_of_isolated_mapClusterPt_normed_properSpace [ProperSpace H]
    {x : ℕ → H} {xStar : H} {r : ℝ} (hr : 0 < r)
    (hcluster : MapClusterPt xStar atTop x)
    (hstep : Tendsto (fun l ↦ ‖x (l + 1) - x l‖) atTop (𝓝 0))
    (hisol : ∀ y ∈ Metric.closedBall xStar r, MapClusterPt y atTop x → y = xStar) :
    Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_isolated_mapClusterPt_of_tendsto_norm_sub_succ hr
    (isCompact_closedBall xStar r) hcluster hstep hisol

end OstrowskiNormed

/-! ### Positive and negative sharpness witnesses -/

section Witnesses

/-- Exact Q-linear rate characterization for geometric decay `q ^ n` (`0 < q`):
`fun n ↦ q ^ n` converges Q-linearly to `0` with factor `r` iff `q ≤ r < 1`. -/
theorem convergesQLinearlyTo_pow_iff {q r : ℝ} (hq0 : 0 < q) :
    ConvergesQLinearlyTo (fun n : ℕ ↦ q ^ n) 0 r ↔ q ≤ r ∧ r < 1 := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h.2.2
    have hstep := hN N le_rfl
    have hpos : 0 < q ^ N := pow_pos hq0 N
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq0 (N + 1)),
      Real.dist_eq, sub_zero, abs_of_pos hpos, pow_succ'] at hstep
    exact ⟨le_of_mul_le_mul_right hstep hpos, h.2.1⟩
  · rintro ⟨hqr, hr1⟩
    refine ⟨lt_of_lt_of_le hq0 hqr, hr1, Eventually.of_forall fun l ↦ ?_⟩
    have hpos : 0 < q ^ l := pow_pos hq0 l
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq0 (l + 1)),
      Real.dist_eq, sub_zero, abs_of_pos hpos, pow_succ']
    exact mul_le_mul_of_nonneg_right hqr hpos.le

/-- Geometric decay `q ^ n` (`0 < q < 1`) does **not** converge Q-superlinearly to `0`. -/
theorem not_convergesQSuperlinearlyTo_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ConvergesQSuperlinearlyTo (fun n : ℕ ↦ q ^ n) 0 := by
  intro hsup
  have hle := ((convergesQLinearlyTo_pow_iff hq0).mp
    (hsup.convergesQLinearlyTo (half_pos hq0) (by linarith))).1
  linarith

/-- Positive Q-linear witness: `(1 / 2 : ℝ) ^ n` converges Q-linearly to `0` with rate `1 / 2`. -/
theorem convergesQLinearlyTo_half_pow :
    ConvergesQLinearlyTo (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 0 (1 / 2) :=
  (convergesQLinearlyTo_pow_iff (by norm_num)).mpr ⟨le_rfl, by norm_num⟩

/-- Negative Q-superlinear witness: `(1 / 2 : ℝ) ^ n` does **not** converge Q-superlinearly. -/
theorem not_convergesQSuperlinearlyTo_half_pow :
    ¬ ConvergesQSuperlinearlyTo (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 0 :=
  not_convergesQSuperlinearlyTo_pow (by norm_num) (by norm_num)

/-- Positive Q-superlinear witness: `(1 / 2 : ℝ) ^ (n ^ 2)` converges Q-superlinearly to `0`. -/
theorem convergesQSuperlinearlyTo_half_pow_sq :
    ConvergesQSuperlinearlyTo (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n ^ 2)) 0 := by
  have hmono : Tendsto (fun l : ℕ ↦ 2 * l + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun l : ℕ ↦ (by dsimp; omega : id l ≤ 2 * l + 1)) tendsto_id
  have hpow : Tendsto (fun l : ℕ ↦ (1 / 2 : ℝ) ^ (2 * l + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hmono
  refine convergesQSuperlinearlyTo_of_eventually_le_mul hpow (Eventually.of_forall fun l ↦ ?_)
  have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ ((l + 1) ^ 2) := by positivity
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (l ^ 2) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos h1, Real.dist_eq, sub_zero, abs_of_pos h2, ← pow_add]
  exact le_of_eq (congrArg _ (by ring))

/-- The harmonic sequence `fun n ↦ 1 / (n + 1)` converges to `0`. -/
theorem tendsto_harmonic_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Negative Q-linear witness: `1 / (n + 1)` tends to `0` yet does **not** converge Q-linearly
to `0` for any `r : ℝ`. -/
theorem not_convergesQLinearlyTo_harmonic (r : ℝ) :
    ¬ ConvergesQLinearlyTo (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) 0 r := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.2.2
  have h1r : 0 < 1 - r := sub_pos.mpr h.2.1
  obtain ⟨M, hM⟩ := exists_nat_gt (r / (1 - r))
  let l : ℕ := max N M
  have hlM : r / (1 - r) < (l : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr (le_max_right N M))
  have hstep := hN l (le_max_left N M)
  dsimp only at hstep
  have hpos1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (l : ℝ) + 2 := by positivity
  have hcast : ((l + 1 : ℕ) : ℝ) + 1 = (l : ℝ) + 2 := by push_cast; ring
  rw [hcast, Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hpos2),
    Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hpos1)] at hstep
  field_simp [hpos1.ne', hpos2.ne'] at hstep
  have hgt : r < (1 - r) * (l : ℝ) := by rwa [div_lt_iff₀ h1r, mul_comm] at hlM
  linarith

/-- Totalized-division sharpness witness: for `x n = if Even n then 0 else 1`, Lean's totalized
ratio `dist (x (l + 1)) 0 / dist (x l) 0` vanishes identically for every `l : ℕ`. -/
theorem alternating_zero_one_div_eq_zero (l : ℕ) :
    dist (if Even (l + 1) then (0 : ℝ) else 1) 0 /
      dist (if Even l then (0 : ℝ) else 1) 0 = 0 := by
  by_cases hl : Even l <;> simp [hl, Nat.even_add_one]

/-- Despite `dist (x (l + 1)) 0 / dist (x l) 0 = 0` for all `l`, the alternating `0`/`1` sequence
does **not** converge Q-linearly to `0` for any `r : ℝ`. -/
theorem not_convergesQLinearlyTo_alternating_zero_one (r : ℝ) :
    ¬ ConvergesQLinearlyTo (fun n : ℕ ↦ if Even n then (0 : ℝ) else 1) 0 r := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.2.2
  have hstep := hN (2 * N) (by omega)
  simp [even_two_mul N] at hstep

/-- `1` is a cluster point of `fun n ↦ (-1 : ℝ) ^ n`. -/
theorem mapClusterPt_one_neg_one_pow :
    MapClusterPt (1 : ℝ) atTop (fun n : ℕ ↦ (-1 : ℝ) ^ n) := by
  have hsub : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) atTop (𝓝 (1 : ℝ)) := by
    simp only [pow_mul, neg_one_sq, one_pow]; exact tendsto_const_nhds
  exact hsub.mapClusterPt.of_comp
    (Filter.tendsto_atTop_mono (fun k : ℕ ↦ (by dsimp; omega : id k ≤ 2 * k)) tendsto_id)

/-- `1` is an isolated cluster point of `fun n ↦ (-1 : ℝ) ^ n` inside `closedBall 1 (1 / 2)`. -/
theorem isolated_mapClusterPt_neg_one_pow :
    ∀ y ∈ Metric.closedBall (1 : ℝ) (1 / 2),
      MapClusterPt y atTop (fun n : ℕ ↦ (-1 : ℝ) ^ n) → y = 1 := by
  intro y hy hyC
  have hclosed : IsClosed ({1, -1} : Set ℝ) :=
    (isClosed_singleton (x := (1 : ℝ))).union isClosed_singleton
  have hmem : y ∈ ({1, -1} : Set ℝ) := hclosed.mem_of_mapClusterPt hyC
    (Eventually.of_forall fun n ↦ by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [← two_mul, pow_mul]; norm_num
      · right; rw [pow_succ, pow_mul]; norm_num)
  rcases hmem with rfl | rfl
  · rfl
  · exfalso; have hle := Metric.mem_closedBall.mp hy; rw [Real.dist_eq] at hle; norm_num at hle

/-- The alternating sequence `fun n ↦ (-1 : ℝ) ^ n` does **not** converge to `1`. -/
theorem not_tendsto_neg_one_pow_one :
    ¬ Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n) atTop (𝓝 (1 : ℝ)) := by
  intro hlim
  have hsub : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) atTop (𝓝 (1 : ℝ)) :=
    hlim.comp (Filter.tendsto_atTop_mono
      (fun k : ℕ ↦ (by dsimp; omega : id k ≤ 2 * k + 1)) tendsto_id)
  have h1 : (-1 : ℝ) = 1 := by simpa [pow_add, pow_mul] using hsub
  norm_num at h1

/-- Sharpness witness for Ostrowski's theorem: `(-1 : ℝ) ^ n` has compact `closedBall 1 (1 / 2)`
and isolated cluster point `1` inside it, yet fails to converge because every step has length `2`.
-/
theorem exists_ostrowski_step_sharpness_witness :
    ∃ x : ℕ → ℝ,
      IsCompact (Metric.closedBall (1 : ℝ) (1 / 2)) ∧
      MapClusterPt (1 : ℝ) atTop x ∧
      (∀ y ∈ Metric.closedBall (1 : ℝ) (1 / 2), MapClusterPt y atTop x → y = 1) ∧
      (∀ l : ℕ, dist (x (l + 1)) (x l) = 2) ∧
      ¬ Tendsto x atTop (𝓝 (1 : ℝ)) := by
  refine ⟨fun n ↦ (-1 : ℝ) ^ n, isCompact_closedBall (1 : ℝ) (1 / 2),
    mapClusterPt_one_neg_one_pow, isolated_mapClusterPt_neg_one_pow, fun l ↦ ?_,
    not_tendsto_neg_one_pow_one⟩
  dsimp only; rw [Real.dist_eq, pow_succ]
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul]; norm_num
  · rw [pow_succ, pow_mul]; norm_num

end Witnesses

end Optimization
