module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Diminishing Step-Size Schedules, Best-Iterate Optimality, and Shor's Trapping Theorem

Deterministic step-size schedules with vanishing step lengths and divergent cumulative time, linear
and clipped-orthant decay recurrences, subgradient Lyapunov best-iterate (`limsup`) optimality, and
Shor's trapping theorem for full iterate-distance and objective-value convergence:

1. **Diminishing non-summable step sizes** (`PaperLib.Optimization.IsDiminishingStepSize`,
   `PaperLib.Optimization.sqrtStepSize`): nonnegative sequences $\kappa : \mathbb{N} \to \mathbb{R}$
   satisfying $\kappa_t \to 0$ and $\sum_{t=0}^\infty \kappa_t = +\infty$; closure under index
   shifts and positive scalar multiplication; divergence of partial sums; the canonical square-root
   schedule $\kappa_t = a / \sqrt{t + 1}$ ($a > 0$), which is diminishing and non-summable without
   being square-summable; multiplicative linear damping decay
   $u_{t+1} \le (1 - c \kappa_t) u_t \implies u_t \to 0$; and finite-time extinction
   $u_{t+1} = \max(0, u_t - \kappa_t b) \implies u_t = 0$ eventually.
2. **Best-iterate (`limsup`) optimality**: under the one-step subgradient Lyapunov inequality
   $d_{t+1} \le d_t - 2 \kappa_t (\mathrm{target} - \mathrm{val}_t) + \kappa_t^2 B$ with
   diminishing non-summable $\kappa_t$, every $\varepsilon > 0$ satisfies
   $\mathrm{target} - \varepsilon < \mathrm{val}_t$ infinitely often, yielding
   $\mathrm{target} \le M$ whenever $\mathrm{val}_t \le M$ eventually.
3. **Shor's trapping theorem**: combining the squared-distance subgradient Lyapunov inequality with
   uniform sublevel error-bound control, uniform upper continuity near the optimal set, and locally
   bounded step growth yields full convergence $d_t \to 0$ and $\mathrm{val}_t \to f^\star$, both in
   scalar form and for `Metric.infDist` to a target set $\Omega$ in a `PseudoMetricSpace`.
4. **Nonsmooth concave maximization witness and sharpness counterexamples**
   (`PaperLib.Optimization.absSubgradIter`): unit-supergradient iteration
   $x_{t+1} = x_t - \kappa_t \,\mathrm{sign}(x_t)$ on $f(x) = -|x|$ converges to $0$ from every
   initial point under any diminishing non-summable schedule (in particular `sqrtStepSize 1`),
   stalls at $3/2$ from $x_0 = 2$ under summable geometric steps $\kappa_t = 2^{-(t+2)}$, and
   oscillates at $\pm 1/2$ from $x_0 = 1/2$ under constant unit steps $\kappa_t = 1$.

## Main definitions

- `PaperLib.Optimization.IsDiminishingStepSize`: diminishing non-summable step-size predicate.
- `PaperLib.Optimization.sqrtStepSize`: canonical inverse-square-root schedule `a / √(t + 1)`.
- `PaperLib.Optimization.absSubgradIter`: unit-supergradient ascent recurrence on `f(x) = -|x|`.

## Main results

- **Diminishing step-size API and canonical schedule**:
  `PaperLib.Optimization.isDiminishingStepSize_def`,
  `PaperLib.Optimization.isDiminishingStepSize_iff`,
  `PaperLib.Optimization.IsDiminishingStepSize.nonneg`,
  `PaperLib.Optimization.IsDiminishingStepSize.tendsto_zero`,
  `PaperLib.Optimization.IsDiminishingStepSize.not_summable`,
  `PaperLib.Optimization.IsDiminishingStepSize.shift`,
  `PaperLib.Optimization.IsDiminishingStepSize.const_mul`,
  `PaperLib.Optimization.IsDiminishingStepSize.tendsto_sum_range_atTop`,
  `PaperLib.Optimization.IsDiminishingStepSize.tendsto_sum_Ico_atTop`,
  `PaperLib.Optimization.sqrtStepSize_def`,
  `PaperLib.Optimization.sqrtStepSize_apply`,
  `PaperLib.Optimization.sqrtStepSize_pos`,
  `PaperLib.Optimization.sqrtStepSize_nonneg`,
  `PaperLib.Optimization.sqrtStepSize_antitone`,
  `PaperLib.Optimization.isDiminishingStepSize_sqrtStepSize`,
  `PaperLib.Optimization.not_summable_sq_sqrtStepSize`,
  `PaperLib.Optimization.tendsto_zero_of_one_sub_mul_le`,
  `PaperLib.Optimization.eventually_eq_zero_of_max_zero_sub`.
- **Best-iterate / `limsup` optimality**:
  `PaperLib.Optimization.frequently_gt_of_subgradient_lyapunov`,
  `PaperLib.Optimization.le_of_subgradient_lyapunov_of_eventually_le`.
- **Shor's trapping theorem**:
  `PaperLib.Optimization.tendsto_zero_and_tendsto_of_subgradient_lyapunov`,
  `PaperLib.Optimization.tendsto_infDist_and_val_of_subgradient_lyapunov`.
- **Witnesses and sharpness counterexamples**:
  `PaperLib.Optimization.absSubgradIter_zero`,
  `PaperLib.Optimization.absSubgradIter_succ`,
  `PaperLib.Optimization.absSubgradIter_sq_succ_le`,
  `PaperLib.Optimization.tendsto_absSubgradIter_of_isDiminishingStepSize`,
  `PaperLib.Optimization.tendsto_absSubgradIter_sqrtStepSize_one`,
  `PaperLib.Optimization.absSubgradIter_pow_half_eq`,
  `PaperLib.Optimization.summable_step_counterexample`,
  `PaperLib.Optimization.absSubgradIter_const_one_eq`,
  `PaperLib.Optimization.const_step_counterexample`.

## References

- A. Nedić and D. P. Bertsekas, *Incremental Subgradient Methods for Nondifferentiable
  Optimization*, SIAM J. Optim. 12 (2001), 109–138. DOI: `10.1137/s1052623499362111`.
- N. Z. Shor, *Minimization Methods for Non-Differentiable Functions*, Springer-Verlag, Berlin,
  1985. DOI: `10.1007/978-3-642-82118-9`.
- A. Beck, *First-Order Methods in Optimization*, SIAM, Philadelphia, 2017.
  DOI: `10.1137/1.9781611974997`.
-/

public section

namespace PaperLib.Optimization

open Filter Finset

/-! ### Diminishing non-summable step sizes and decay recurrences -/

/-- Diminishing non-summable step-size condition on a real sequence `κ : ℕ → ℝ`: pointwise
nonnegativity `0 ≤ κ t`, convergence to zero `Filter.Tendsto κ Filter.atTop (nhds 0)`, and
non-summability `¬ Summable κ`. -/
def IsDiminishingStepSize (κ : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ κ t) ∧ Filter.Tendsto κ Filter.atTop (nhds 0) ∧ ¬ Summable κ

/-- Definitional expansion of `PaperLib.Optimization.IsDiminishingStepSize`. -/
theorem isDiminishingStepSize_def (κ : ℕ → ℝ) :
    IsDiminishingStepSize κ =
      ((∀ t, 0 ≤ κ t) ∧ Filter.Tendsto κ Filter.atTop (nhds 0) ∧ ¬ Summable κ) := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsDiminishingStepSize` as pointwise nonnegativity,
convergence to `0`, and non-summability in `ℝ`. -/
@[grind =]
theorem isDiminishingStepSize_iff {κ : ℕ → ℝ} :
    IsDiminishingStepSize κ ↔
      (∀ t, 0 ≤ κ t) ∧ Filter.Tendsto κ Filter.atTop (nhds 0) ∧ ¬ Summable κ :=
  Iff.rfl

/-- Every diminishing step-size sequence is pointwise nonnegative. -/
theorem IsDiminishingStepSize.nonneg {κ : ℕ → ℝ} (hκ : IsDiminishingStepSize κ) (t : ℕ) :
    0 ≤ κ t :=
  hκ.1 t

/-- Every diminishing step-size sequence converges to `0` along `Filter.atTop`. -/
theorem IsDiminishingStepSize.tendsto_zero {κ : ℕ → ℝ} (hκ : IsDiminishingStepSize κ) :
    Filter.Tendsto κ Filter.atTop (nhds 0) :=
  hκ.2.1

/-- Every diminishing step-size sequence is non-summable in `ℝ`. -/
theorem IsDiminishingStepSize.not_summable {κ : ℕ → ℝ} (hκ : IsDiminishingStepSize κ) :
    ¬ Summable κ :=
  hκ.2.2

/-- Shifting a diminishing step-size sequence forward by `k : ℕ` indices preserves
`PaperLib.Optimization.IsDiminishingStepSize`. -/
theorem IsDiminishingStepSize.shift {κ : ℕ → ℝ} (hκ : IsDiminishingStepSize κ) (k : ℕ) :
    IsDiminishingStepSize (fun t ↦ κ (t + k)) :=
  ⟨fun t ↦ hκ.nonneg (t + k),
    (tendsto_add_atTop_iff_nat k).mpr hκ.tendsto_zero,
    mt (summable_nat_add_iff k).mp hκ.not_summable⟩

/-- Scaling a diminishing step-size sequence by a positive constant `c > 0` preserves
`PaperLib.Optimization.IsDiminishingStepSize`. -/
theorem IsDiminishingStepSize.const_mul {κ : ℕ → ℝ} (hκ : IsDiminishingStepSize κ) {c : ℝ}
    (hc : 0 < c) :
    IsDiminishingStepSize (fun t ↦ c * κ t) := by
  refine ⟨fun t ↦ mul_nonneg hc.le (hκ.nonneg t), ?_, ?_⟩
  · simpa only [mul_zero] using hκ.tendsto_zero.const_mul c
  · intro hs
    exact hκ.not_summable ((hs.mul_left c⁻¹).congr fun t ↦ inv_mul_cancel_left₀ hc.ne' (κ t))

/-- For any diminishing step-size sequence `κ`, the cumulative partial sums
`∑ t ∈ Finset.range N, κ t` diverge to `+∞` as `N → ∞`. -/
theorem IsDiminishingStepSize.tendsto_sum_range_atTop {κ : ℕ → ℝ}
    (hκ : IsDiminishingStepSize κ) :
    Filter.Tendsto (fun N ↦ ∑ t ∈ Finset.range N, κ t) Filter.atTop Filter.atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg hκ.nonneg).mp hκ.not_summable

/-- For any diminishing step-size sequence `κ` and starting index `T₀ : ℕ`, the tail partial sums
`∑ t ∈ Finset.Ico T₀ N, κ t` diverge to `+∞` as `N → ∞`. -/
theorem IsDiminishingStepSize.tendsto_sum_Ico_atTop {κ : ℕ → ℝ}
    (hκ : IsDiminishingStepSize κ) (T₀ : ℕ) :
    Filter.Tendsto (fun N ↦ ∑ t ∈ Finset.Ico T₀ N, κ t) Filter.atTop Filter.atTop := by
  have hsub : Filter.Tendsto
      (fun N ↦ (∑ t ∈ Finset.range N, κ t) - ∑ t ∈ Finset.range T₀, κ t)
      Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_right Filter.atTop (-∑ t ∈ Finset.range T₀, κ t)
      hκ.tendsto_sum_range_atTop
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop T₀] with N hN
  exact (Finset.sum_Ico_eq_sub κ hN).symm

/-- Canonical square-root diminishing step-size schedule `κ t = a / √(t + 1)`. -/
noncomputable def sqrtStepSize (a : ℝ) (t : ℕ) : ℝ :=
  a / Real.sqrt ((t : ℝ) + 1)

/-- Definitional expansion of `PaperLib.Optimization.sqrtStepSize`. -/
theorem sqrtStepSize_def (a : ℝ) (t : ℕ) :
    sqrtStepSize a t = a / Real.sqrt ((t : ℝ) + 1) := by
  rfl

/-- Evaluation formula for `PaperLib.Optimization.sqrtStepSize`. -/
@[simp, grind =]
theorem sqrtStepSize_apply (a : ℝ) (t : ℕ) :
    sqrtStepSize a t = a / Real.sqrt ((t : ℝ) + 1) := by
  rfl

/-- For `a > 0`, every term of `PaperLib.Optimization.sqrtStepSize a` is strictly positive. -/
theorem sqrtStepSize_pos {a : ℝ} (ha : 0 < a) (t : ℕ) : 0 < sqrtStepSize a t := by
  rw [sqrtStepSize_apply]
  exact div_pos ha (Real.sqrt_pos.mpr (by positivity))

/-- For `a ≥ 0`, every term of `PaperLib.Optimization.sqrtStepSize a` is nonnegative. -/
theorem sqrtStepSize_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℕ) : 0 ≤ sqrtStepSize a t := by
  rw [sqrtStepSize_apply]
  exact div_nonneg ha (Real.sqrt_nonneg _)

/-- For `a ≥ 0`, `PaperLib.Optimization.sqrtStepSize a` is antitone (nonincreasing). -/
theorem sqrtStepSize_antitone {a : ℝ} (ha : 0 ≤ a) : Antitone (sqrtStepSize a) := by
  intro m n hmn
  rw [sqrtStepSize_apply, sqrtStepSize_apply]
  gcongr

private lemma sqrtStepSize_eq_polyStepSize (a : ℝ) :
    sqrtStepSize a = ProbabilityTheory.polyStepSize a 1 (1 / 2) := by
  ext t
  rw [sqrtStepSize_apply, ProbabilityTheory.polyStepSize_apply, Real.sqrt_eq_rpow]

/-- For `a > 0`, the canonical square-root schedule `sqrtStepSize a` is a diminishing
non-summable step-size sequence. -/
theorem isDiminishingStepSize_sqrtStepSize {a : ℝ} (ha : 0 < a) :
    IsDiminishingStepSize (sqrtStepSize a) := by
  refine ⟨sqrtStepSize_nonneg ha.le, ?_, ?_⟩
  · have hsqrt_top : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt ((t : ℝ) + 1))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      have hb_nn : 0 ≤ max 0 b := le_max_left 0 b
      obtain ⟨N, hN⟩ := exists_nat_ge ((max 0 b) ^ 2)
      refine ⟨N, fun t ht ↦ ?_⟩
      have hle : (max 0 b) ^ 2 ≤ (t : ℝ) + 1 := by
        have hNt : (N : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
        linarith
      calc
        b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt ((max 0 b) ^ 2) := (Real.sqrt_sq hb_nn).symm
        _ ≤ Real.sqrt ((t : ℝ) + 1) := Real.sqrt_le_sqrt hle
    have hinv : Filter.Tendsto (fun t : ℕ ↦ (Real.sqrt ((t : ℝ) + 1))⁻¹)
        Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_top
    have hmul : Filter.Tendsto (fun t : ℕ ↦ a * (Real.sqrt ((t : ℝ) + 1))⁻¹)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hinv.const_mul a
    exact hmul.congr fun t ↦ (div_eq_mul_inv a _).symm
  · rw [sqrtStepSize_eq_polyStepSize, ProbabilityTheory.summable_polyStepSize_iff ha one_pos]
    norm_num

/-- For `a ≠ 0`, the squares `(sqrtStepSize a t) ^ 2 = a ^ 2 / (t + 1)` are not summable in `ℝ`,
showing that `sqrtStepSize a` is diminishing and non-summable without satisfying the
Robbins–Monro square-summability condition. -/
theorem not_summable_sq_sqrtStepSize {a : ℝ} (ha : a ≠ 0) :
    ¬ Summable (fun t ↦ (sqrtStepSize a t) ^ 2) := by
  have heq : (fun t ↦ (sqrtStepSize a t) ^ 2) = ProbabilityTheory.polyStepSize (a ^ 2) 1 1 := by
    ext t
    have ht : 0 ≤ (t : ℝ) + 1 := by positivity
    rw [sqrtStepSize_apply, ProbabilityTheory.polyStepSize_apply, div_pow, Real.sq_sqrt ht,
      Real.rpow_one]
  rw [heq, ProbabilityTheory.summable_polyStepSize_iff (sq_pos_of_ne_zero ha) one_pos]
  norm_num

/-- Linear damping decay under diminishing non-summable step sizes: if `0 ≤ u t` for all `t`,
`c > 0`, and eventually `u (t + 1) ≤ (1 - c * κ t) * u t`, then `u t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_one_sub_mul_le {κ u : ℕ → ℝ} (hκ : IsDiminishingStepSize κ)
    {c : ℝ} (hc : 0 < c) (hu_nonneg : ∀ t, 0 ≤ u t)
    (hrec : ∃ T₀ : ℕ, ∀ t ≥ T₀, u (t + 1) ≤ (1 - c * κ t) * u t) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  obtain ⟨T₀, hT₀⟩ := hrec
  have hck_zero : Filter.Tendsto (fun t ↦ c * κ t) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hκ.tendsto_zero.const_mul c
  have hev_le : ∀ᶠ t in Filter.atTop, c * κ t ≤ 1 := by
    filter_upwards [hck_zero.eventually (gt_mem_nhds zero_lt_one)] with t ht using ht.le
  obtain ⟨T₁, hT₁⟩ := (eventually_ge_atTop T₀ |>.and hev_le).exists_forall_of_atTop
  have hca : ∀ k ≥ T₁, c * κ k ≤ 1 := fun k hk ↦ (hT₁ k hk).2
  have hu_prod : ∀ t ≥ T₁, u t ≤ u T₁ * ∏ k ∈ Finset.Ico T₁ t, (1 - c * κ k) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk0 : T₀ ≤ k := (hT₁ k hk).1
      have h1ck : 0 ≤ 1 - c * κ k := sub_nonneg.mpr (hca k hk)
      calc
        u (k + 1) ≤ (1 - c * κ k) * u k := hT₀ k hk0
        _ ≤ (1 - c * κ k) * (u T₁ * ∏ j ∈ Finset.Ico T₁ k, (1 - c * κ j)) :=
            mul_le_mul_of_nonneg_left ih h1ck
        _ = u T₁ * ((∏ j ∈ Finset.Ico T₁ k, (1 - c * κ j)) * (1 - c * κ k)) := by ring
        _ = u T₁ * ∏ j ∈ Finset.Ico T₁ (k + 1), (1 - c * κ j) := by
            rw [Finset.prod_Ico_succ_top hk]
  have hprod_zero : Filter.Tendsto
      (fun t ↦ u T₁ * ∏ k ∈ Finset.Ico T₁ t, (1 - c * κ k)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (ProbabilityTheory.tendsto_prod_one_sub_mul_zero hκ.nonneg hκ.not_summable hc hca).const_mul
        (u T₁)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_zero
    (Eventually.of_forall hu_nonneg) ?_
  filter_upwards [eventually_ge_atTop T₁] with t ht using hu_prod t ht

private lemma max_zero_max_zero_sub (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    max 0 (max 0 x - y) = max 0 (x - y) := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx, zero_sub, max_eq_left (neg_nonpos.mpr hy),
      max_eq_left (sub_nonpos.mpr (hx.trans hy))]
  · rw [max_eq_right hx]

/-- Clipped-orthant linear decay: if `κ` is a diminishing non-summable step-size sequence,
`b > 0`, `0 ≤ u T₀`, and `u (t + 1) = max 0 (u t - κ t * b)` for all `t ≥ T₀`, then `u t = 0` for
all sufficiently large `t ≥ T₀`. -/
theorem eventually_eq_zero_of_max_zero_sub {κ u : ℕ → ℝ} (hκ : IsDiminishingStepSize κ)
    {b : ℝ} (hb : 0 < b) {T₀ : ℕ} (hu₀ : 0 ≤ u T₀)
    (hrec : ∀ t ≥ T₀, u (t + 1) = max 0 (u t - κ t * b)) :
    ∃ T₁ ≥ T₀, ∀ t ≥ T₁, u t = 0 := by
  have hu_eq : ∀ t ≥ T₀, u t = max 0 (u T₀ - (∑ k ∈ Finset.Ico T₀ t, κ k) * b) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_self, Finset.sum_empty, zero_mul, sub_zero]
      exact (max_eq_right hu₀).symm
    | succ k hk ih =>
      rw [hrec k hk, ih, max_zero_max_zero_sub _ (mul_nonneg (hκ.nonneg k) hb.le),
        Finset.sum_Ico_succ_top hk]
      ring_nf
  have hsum_top := hκ.tendsto_sum_Ico_atTop T₀
  have hev_ge : ∀ᶠ t in Filter.atTop, u T₀ / b ≤ ∑ k ∈ Finset.Ico T₀ t, κ k :=
    hsum_top.eventually (eventually_ge_atTop (u T₀ / b))
  obtain ⟨T₁, hT₁⟩ := (eventually_ge_atTop T₀ |>.and hev_ge).exists_forall_of_atTop
  refine ⟨T₁, (hT₁ T₁ le_rfl).1, fun t ht ↦ ?_⟩
  have ht0 : T₀ ≤ t := (hT₁ t ht).1
  have hdiv : u T₀ / b ≤ ∑ k ∈ Finset.Ico T₀ t, κ k := (hT₁ t ht).2
  have hle : u T₀ ≤ (∑ k ∈ Finset.Ico T₀ t, κ k) * b := (div_le_iff₀ hb).mp hdiv
  rw [hu_eq t ht0]
  exact max_eq_left (sub_nonpos.mpr hle)

/-! ### Best-iterate / `limsup` optimality -/

/-- Best-iterate (`limsup`) optimality from a subgradient Lyapunov inequality: if `κ` is a
diminishing non-summable step-size sequence, `0 ≤ d t` for all `t`, `0 ≤ B`, and
`d (t + 1) ≤ d t - 2 * κ t * (target - val t) + (κ t) ^ 2 * B` for all `t ≥ T₀`, then for every
`ε > 0` we have `target - ε < val t` for infinitely many `t : ℕ`. -/
theorem frequently_gt_of_subgradient_lyapunov {κ d val : ℕ → ℝ} {target B : ℝ} {T₀ : ℕ}
    (hκ : IsDiminishingStepSize κ) (hd : ∀ t, 0 ≤ d t) (hB : 0 ≤ B)
    (hlyap : ∀ t ≥ T₀, d (t + 1) ≤ d t - 2 * κ t * (target - val t) + (κ t) ^ 2 * B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in Filter.atTop, target - ε < val t := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hev_gap : ∀ᶠ t in Filter.atTop, ε ≤ target - val t := by
    filter_upwards [hnot] with t ht
    linarith
  have hev_kB : ∀ᶠ t in Filter.atTop, κ t * B ≤ ε := by
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · exact Eventually.of_forall fun t ↦ by simp [hε.le]
    · filter_upwards [hκ.tendsto_zero.eventually (gt_mem_nhds (div_pos hε hB_pos))] with t ht
      exact (le_div_iff₀ hB_pos).mp ht.le
  obtain ⟨T₁, hT₁⟩ :=
    (eventually_ge_atTop T₀ |>.and (hev_gap.and hev_kB)).exists_forall_of_atTop
  have hstep_dec : ∀ t ≥ T₁, d (t + 1) ≤ d t - κ t * ε := by
    intro t ht
    obtain ⟨ht0, hgap, hkB⟩ := hT₁ t ht
    have h1 : 2 * κ t * ε ≤ 2 * κ t * (target - val t) :=
      mul_le_mul_of_nonneg_left hgap (mul_nonneg zero_le_two (hκ.nonneg t))
    have h2 : (κ t) ^ 2 * B ≤ κ t * ε := by
      calc
        (κ t) ^ 2 * B = κ t * (κ t * B) := by ring
        _ ≤ κ t * ε := mul_le_mul_of_nonneg_left hkB (hκ.nonneg t)
    linarith [hlyap t ht0]
  have hd_tele : ∀ N ≥ T₁, d N ≤ d T₁ - ε * ∑ t ∈ Finset.Ico T₁ N, κ t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      linarith [hstep_dec k hk]
  have hsum_top := hκ.tendsto_sum_Ico_atTop T₁
  have hev_gt : ∀ᶠ N in Filter.atTop, d T₁ / ε < ∑ t ∈ Finset.Ico T₁ N, κ t :=
    hsum_top.eventually (eventually_gt_atTop (d T₁ / ε))
  obtain ⟨N, hN₁, hN_gt⟩ := (eventually_ge_atTop T₁ |>.and hev_gt).exists
  have hmul_gt : d T₁ < ε * ∑ t ∈ Finset.Ico T₁ N, κ t := by
    have h := (div_lt_iff₀ hε).mp hN_gt
    linarith
  linarith [hd N, hd_tele N hN₁]

/-- Upper-bound corollary of best-iterate optimality: under the hypotheses of
`PaperLib.Optimization.frequently_gt_of_subgradient_lyapunov`, if `val t ≤ M` for all sufficiently
large `t`, then `target ≤ M`. -/
theorem le_of_subgradient_lyapunov_of_eventually_le {κ d val : ℕ → ℝ} {target B M : ℝ}
    {T₀ : ℕ} (hκ : IsDiminishingStepSize κ) (hd : ∀ t, 0 ≤ d t) (hB : 0 ≤ B)
    (hlyap : ∀ t ≥ T₀, d (t + 1) ≤ d t - 2 * κ t * (target - val t) + (κ t) ^ 2 * B)
    (hval_le : ∃ T₁ : ℕ, ∀ t ≥ T₁, val t ≤ M) :
    target ≤ M := by
  by_contra hlt
  have hε : 0 < target - M := by linarith
  have hfreq := frequently_gt_of_subgradient_lyapunov hκ hd hB hlyap hε
  obtain ⟨T₁, hT₁⟩ := hval_le
  have hev : ∀ᶠ t in Filter.atTop, val t ≤ M := eventually_atTop.mpr ⟨T₁, hT₁⟩
  obtain ⟨t, ht_gt, ht_le⟩ := (hfreq.and_eventually hev).exists
  linarith

/-! ### Shor's trapping theorem for full iterate-value convergence -/

/-- Shor's trapping theorem (scalar distance and objective-value form): suppose `κ` is a
diminishing non-summable step-size sequence, `0 ≤ d t` for all `t`, `val t ≤ fStar` for `t ≥ T₀`,
`0 ≤ B`, and `(d (t + 1)) ^ 2 ≤ (d t) ^ 2 - 2 * κ t * (fStar - val t) + (κ t) ^ 2 * B` for
`t ≥ T₀`. If suboptimality controls distance (`herr`), distance controls suboptimality (`hcont`),
and one-step distance growth is locally linear in `κ t` (`hstep`), then `d t → 0` and
`val t → fStar` as `t → ∞`. -/
theorem tendsto_zero_and_tendsto_of_subgradient_lyapunov {κ d val : ℕ → ℝ} {fStar B : ℝ}
    {T₀ : ℕ} (hκ : IsDiminishingStepSize κ) (hd : ∀ t, 0 ≤ d t)
    (hval_le : ∀ t ≥ T₀, val t ≤ fStar) (hB : 0 ≤ B)
    (hlyap : ∀ t ≥ T₀,
      (d (t + 1)) ^ 2 ≤ (d t) ^ 2 - 2 * κ t * (fStar - val t) + (κ t) ^ 2 * B)
    (herr : ∀ η > 0, ∃ ε > 0, ∀ t ≥ T₀, fStar - val t < ε → d t < η)
    (hcont : ∀ ε > 0, ∃ η > 0, ∀ t ≥ T₀, d t ≤ η → fStar - ε ≤ val t)
    (hstep : ∀ η > 0, ∃ G ≥ 0, ∀ t ≥ T₀, d t ≤ η → d (t + 1) ≤ d t + κ t * G) :
    Filter.Tendsto d Filter.atTop (nhds 0) ∧ Filter.Tendsto val Filter.atTop (nhds fStar) := by
  have hd_tendsto : Filter.Tendsto d Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let η : ℝ := δ / 2
    have hη : 0 < η := half_pos hδ
    obtain ⟨ε, hε, herr_η⟩ := herr η hη
    obtain ⟨G, hG, hstep_η⟩ := hstep η hη
    have hkG_zero : Filter.Tendsto (fun t ↦ κ t * G) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hκ.tendsto_zero.mul_const G
    have hkB_zero : Filter.Tendsto (fun t ↦ κ t * B) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hκ.tendsto_zero.mul_const B
    have hev_G : ∀ᶠ t in Filter.atTop, κ t * G ≤ δ / 4 := by
      filter_upwards [hkG_zero.eventually (gt_mem_nhds (by linarith : 0 < δ / 4))] with t ht
        using ht.le
    have hev_B : ∀ᶠ t in Filter.atTop, κ t * B ≤ ε := by
      filter_upwards [hkB_zero.eventually (gt_mem_nhds hε)] with t ht using ht.le
    obtain ⟨T₁, hT₁⟩ :=
      (eventually_ge_atTop T₀ |>.and (hev_G.and hev_B)).exists_forall_of_atTop
    have hfreq := frequently_gt_of_subgradient_lyapunov hκ (fun t ↦ sq_nonneg (d t)) hB hlyap hε
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨T₂, hT₂_ge, hval_T₂⟩ := hfreq T₁
    have hT₂_0 : T₀ ≤ T₂ := (hT₁ T₂ hT₂_ge).1
    have hd_T₂ : d T₂ < η := herr_η T₂ hT₂_0 (by linarith)
    let R : ℝ := 3 * δ / 4
    have hR_pos : 0 < R := by dsimp [R]; linarith
    have htrap : ∀ t ≥ T₂, d t ≤ R := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        dsimp [η, R] at hd_T₂ ⊢
        linarith
      | succ k hk ih =>
        have hk1 : T₁ ≤ k := hT₂_ge.trans hk
        obtain ⟨hk0, hkG, hkB⟩ := hT₁ k hk1
        by_cases hk_η : d k ≤ η
        · have hst := hstep_η k hk0 hk_η
          dsimp [η, R] at hk_η hst ⊢
          linarith [hG]
        · have hη_lt : η < d k := not_le.mp hk_η
          have hgap : ε ≤ fStar - val k := by
            by_contra hlt
            exact not_lt.mpr hη_lt.le (herr_η k hk0 (not_le.mp hlt))
          have h1 : 2 * κ k * ε ≤ 2 * κ k * (fStar - val k) :=
            mul_le_mul_of_nonneg_left hgap (mul_nonneg zero_le_two (hκ.nonneg k))
          have h2 : (κ k) ^ 2 * B ≤ κ k * ε := by
            calc
              (κ k) ^ 2 * B = κ k * (κ k * B) := by ring
              _ ≤ κ k * ε := mul_le_mul_of_nonneg_left hkB (hκ.nonneg k)
          have hsq_le : (d (k + 1)) ^ 2 ≤ R ^ 2 := by
            have hdk_sq : (d k) ^ 2 ≤ R ^ 2 :=
              pow_le_pow_left₀ (hd k) ih 2
            have hke_nn : 0 ≤ κ k * ε := mul_nonneg (hκ.nonneg k) hε.le
            linarith [hlyap k hk0]
          nlinarith [hd (k + 1), hR_pos]
    refine ⟨T₂, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd t)]
    have hle := htrap t ht
    dsimp [R] at hle
    linarith
  refine ⟨hd_tendsto, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hcont_η⟩ := hcont (ε / 2) (half_pos hε)
  have hev_d : ∀ᶠ t in Filter.atTop, d t ≤ η := by
    filter_upwards [hd_tendsto.eventually (gt_mem_nhds hη)] with t ht using ht.le
  obtain ⟨T₁, hT₁⟩ := (eventually_ge_atTop T₀ |>.and hev_d).exists_forall_of_atTop
  refine ⟨T₁, fun t ht ↦ ?_⟩
  obtain ⟨ht0, hd_le⟩ := hT₁ t ht
  have hlo := hcont_η t ht0 hd_le
  have hhi := hval_le t ht0
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Metric-space wrapper for Shor's trapping theorem: for iterates `u : ℕ → X` in a
`PseudoMetricSpace` and a target subset `Ω : Set X`, if `d t = Metric.infDist (u t) Ω` and
`val t = f (u t)` satisfy the squared-distance subgradient Lyapunov inequality, uniform error
bound, uniform upper continuity, and local step-length bound `dist (u (t + 1)) (u t) ≤ κ t * G`
whenever `Metric.infDist (u t) Ω ≤ η`, then `Metric.infDist (u t) Ω → 0` and `f (u t) → fStar`. -/
theorem tendsto_infDist_and_val_of_subgradient_lyapunov {X : Type*} [PseudoMetricSpace X]
    {u : ℕ → X} {Ω : Set X} {f : X → ℝ} {fStar B : ℝ} {κ : ℕ → ℝ} {T₀ : ℕ}
    (hκ : IsDiminishingStepSize κ) (hval_le : ∀ t ≥ T₀, f (u t) ≤ fStar) (hB : 0 ≤ B)
    (hlyap : ∀ t ≥ T₀,
      (Metric.infDist (u (t + 1)) Ω) ^ 2 ≤
        (Metric.infDist (u t) Ω) ^ 2 - 2 * κ t * (fStar - f (u t)) + (κ t) ^ 2 * B)
    (herr : ∀ η > 0, ∃ ε > 0, ∀ t ≥ T₀, fStar - f (u t) < ε → Metric.infDist (u t) Ω < η)
    (hcont : ∀ ε > 0, ∃ η > 0, ∀ t ≥ T₀, Metric.infDist (u t) Ω ≤ η → fStar - ε ≤ f (u t))
    (hstep : ∀ η > 0, ∃ G ≥ 0, ∀ t ≥ T₀,
      Metric.infDist (u t) Ω ≤ η → dist (u (t + 1)) (u t) ≤ κ t * G) :
    Filter.Tendsto (fun t ↦ Metric.infDist (u t) Ω) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t ↦ f (u t)) Filter.atTop (nhds fStar) := by
  refine tendsto_zero_and_tendsto_of_subgradient_lyapunov hκ
    (fun _ ↦ Metric.infDist_nonneg) hval_le hB hlyap herr hcont fun η hη ↦ ?_
  obtain ⟨G, hG, hdist⟩ := hstep η hη
  refine ⟨G, hG, fun t ht hle ↦ ?_⟩
  calc
    Metric.infDist (u (t + 1)) Ω
      ≤ Metric.infDist (u t) Ω + dist (u (t + 1)) (u t) :=
        Metric.infDist_le_infDist_add_dist
    _ ≤ Metric.infDist (u t) Ω + κ t * G := add_le_add_right (hdist t ht hle) _

/-! ### Nonsmooth concave maximization witness and sharpness counterexamples -/

/-- Canonical unit-supergradient ascent sequence for the nonsmooth concave objective
`f(x) = -|x|` on `ℝ`: starting from `x₀`, updates via `x_{t+1} = x_t - κ_t * Real.sign(x_t)`. -/
noncomputable def absSubgradIter (κ : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => absSubgradIter κ x₀ t - κ t * Real.sign (absSubgradIter κ x₀ t)

/-- Initial iterate of `PaperLib.Optimization.absSubgradIter`. -/
@[simp, grind =]
theorem absSubgradIter_zero (κ : ℕ → ℝ) (x₀ : ℝ) :
    absSubgradIter κ x₀ 0 = x₀ := by
  rfl

/-- One-step recurrence for `PaperLib.Optimization.absSubgradIter`. -/
@[simp, grind =]
theorem absSubgradIter_succ (κ : ℕ → ℝ) (x₀ : ℝ) (t : ℕ) :
    absSubgradIter κ x₀ (t + 1) =
      absSubgradIter κ x₀ t - κ t * Real.sign (absSubgradIter κ x₀ t) := by
  rfl

private lemma mul_sign_self_eq_abs (x : ℝ) : x * Real.sign x = |x| := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  obtain hn | hz | hp := Real.sign_apply_eq x
  · rw [hn]; norm_num
  · rw [hz]; norm_num
  · rw [hp]; norm_num

private lemma sign_sq_le_one (x : ℝ) : (Real.sign x) ^ 2 ≤ 1 := by
  obtain hn | hz | hp := Real.sign_apply_eq x
  · rw [hn]; norm_num
  · rw [hz]; norm_num
  · rw [hp]; norm_num

/-- One-step squared-distance subgradient Lyapunov inequality for
`PaperLib.Optimization.absSubgradIter` on `f(x) = -|x|` with optimal value `fStar = 0` and squared
subgradient norm bound `B = 1`. -/
theorem absSubgradIter_sq_succ_le (κ : ℕ → ℝ) (x₀ : ℝ) (t : ℕ) :
    (|absSubgradIter κ x₀ (t + 1)|) ^ 2 ≤
      (|absSubgradIter κ x₀ t|) ^ 2 - 2 * κ t * (0 - (-|absSubgradIter κ x₀ t|)) +
        (κ t) ^ 2 * 1 := by
  rw [sq_abs, sq_abs, absSubgradIter_succ]
  have expand :
      (absSubgradIter κ x₀ t - κ t * Real.sign (absSubgradIter κ x₀ t)) ^ 2 =
        (absSubgradIter κ x₀ t) ^ 2 -
          2 * κ t * (absSubgradIter κ x₀ t * Real.sign (absSubgradIter κ x₀ t)) +
          (κ t) ^ 2 * (Real.sign (absSubgradIter κ x₀ t)) ^ 2 := by
    ring
  rw [expand, mul_sign_self_eq_abs]
  have hsq : (κ t) ^ 2 * (Real.sign (absSubgradIter κ x₀ t)) ^ 2 ≤ (κ t) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left (sign_sq_le_one _) (sq_nonneg (κ t))
  linarith

/-- Under any diminishing non-summable step-size schedule `κ`, the nonsmooth supergradient
sequence `absSubgradIter κ x₀` on `f(x) = -|x|` converges to the unique maximizer `0` and its
objective values `-|x_t|` converge to `0` from every starting point `x₀ : ℝ`. -/
theorem tendsto_absSubgradIter_of_isDiminishingStepSize {κ : ℕ → ℝ}
    (hκ : IsDiminishingStepSize κ) (x₀ : ℝ) :
    Filter.Tendsto (absSubgradIter κ x₀) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t ↦ -|absSubgradIter κ x₀ t|) Filter.atTop (nhds 0) := by
  have hmain := tendsto_infDist_and_val_of_subgradient_lyapunov
    (X := ℝ) (u := absSubgradIter κ x₀) (Ω := {0}) (f := fun x ↦ -|x|)
    (fStar := 0) (B := 1) (T₀ := 0) hκ
    (fun t _ ↦ neg_nonpos.mpr (abs_nonneg _)) zero_le_one
    (fun t _ ↦ by
      simp only [Metric.infDist_singleton, Real.dist_eq, sub_zero]
      exact absSubgradIter_sq_succ_le κ x₀ t)
    (fun η hη ↦ ⟨η, hη, fun t _ hlt ↦ by
      simp only [Metric.infDist_singleton, Real.dist_eq, sub_zero]
      linarith⟩)
    (fun ε hε ↦ ⟨ε, hε, fun t _ hle ↦ by
      simp only [Metric.infDist_singleton, Real.dist_eq, sub_zero] at hle
      linarith⟩)
    (fun _ _ ↦ ⟨1, zero_le_one, fun t _ _ ↦ by
      rw [Real.dist_eq, absSubgradIter_succ, sub_sub_cancel_left, abs_neg, abs_mul,
        abs_of_nonneg (hκ.nonneg t)]
      exact mul_le_mul_of_nonneg_left (abs_sign_le_one _) (hκ.nonneg t)⟩)
  refine ⟨?_, hmain.2⟩
  have habs : Filter.Tendsto (fun t ↦ |absSubgradIter κ x₀ t|) Filter.atTop (nhds 0) := by
    simpa only [Metric.infDist_singleton, Real.dist_eq, sub_zero] using hmain.1
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

/-- Concrete nonsmooth concave maximization witness: `sqrtStepSize 1` (`κ t = 1 / √(t + 1)`) is a
diminishing non-summable step-size schedule, and `absSubgradIter (sqrtStepSize 1) x₀` converges to
`0` with objective values `-|x_t| → 0` for every initial point `x₀ : ℝ`. -/
theorem tendsto_absSubgradIter_sqrtStepSize_one (x₀ : ℝ) :
    IsDiminishingStepSize (sqrtStepSize 1) ∧
      Filter.Tendsto (absSubgradIter (sqrtStepSize 1) x₀) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t ↦ -|absSubgradIter (sqrtStepSize 1) x₀ t|) Filter.atTop (nhds 0) :=
  ⟨isDiminishingStepSize_sqrtStepSize one_pos,
    tendsto_absSubgradIter_of_isDiminishingStepSize
      (isDiminishingStepSize_sqrtStepSize one_pos) x₀⟩

/-- Closed-form trajectory for summable geometric step sizes `κ t = (1 / 2) ^ (t + 2)` starting at
`x₀ = 2` on `f(x) = -|x|`: for all `t : ℕ`, `x_t = 3 / 2 + (1 / 2) ^ (t + 1)`. -/
theorem absSubgradIter_pow_half_eq (t : ℕ) :
    absSubgradIter (fun s ↦ (1 / 2 : ℝ) ^ (s + 2)) 2 t = 3 / 2 + (1 / 2 : ℝ) ^ (t + 1) := by
  induction t with
  | zero => norm_num
  | succ k ih =>
    rw [absSubgradIter_succ, ih]
    have hpos : 0 < (3 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) := by positivity
    rw [Real.sign_of_pos hpos]
    ring

/-- Sharpness of non-summability (`¬ Summable κ`): the geometric schedule
`κ t = (1 / 2) ^ (t + 2)` is strictly positive and converges to `0`, yet is summable, and the
unit-supergradient trajectory on `f(x) = -|x|` from `x₀ = 2` converges to `3 / 2` rather than `0`
(with objective values converging to `-3 / 2` rather than `0`). -/
theorem summable_step_counterexample :
    (∀ t : ℕ, 0 < (1 / 2 : ℝ) ^ (t + 2)) ∧
      Filter.Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2)) Filter.atTop (nhds 0) ∧
      Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2)) ∧
      Filter.Tendsto (absSubgradIter (fun s ↦ (1 / 2 : ℝ) ^ (s + 2)) 2)
        Filter.atTop (nhds (3 / 2)) ∧
      ¬ Filter.Tendsto (absSubgradIter (fun s ↦ (1 / 2 : ℝ) ^ (s + 2)) 2)
        Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun t ↦ -|absSubgradIter (fun s ↦ (1 / 2 : ℝ) ^ (s + 2)) 2 t|)
        Filter.atTop (nhds 0) := by
  have hp0 : Filter.Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hκ_zero : Filter.Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2)) Filter.atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 2).mpr hp0
  have hκ_sum : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2)) :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hx_lim : Filter.Tendsto (absSubgradIter (fun s ↦ (1 / 2 : ℝ) ^ (s + 2)) 2)
      Filter.atTop (nhds (3 / 2)) := by
    have hp1 : Filter.Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 1)) Filter.atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hp0
    have hadd : Filter.Tendsto (fun t : ℕ ↦ (3 / 2 : ℝ) + (1 / 2 : ℝ) ^ (t + 1))
        Filter.atTop (nhds (3 / 2)) := by
      simpa only [add_zero] using hp1.const_add (3 / 2)
    exact hadd.congr fun t ↦ (absSubgradIter_pow_half_eq t).symm
  have hval_lim : Filter.Tendsto
      (fun t ↦ -|absSubgradIter (fun s ↦ (1 / 2 : ℝ) ^ (s + 2)) 2 t|)
      Filter.atTop (nhds (-(3 / 2))) := by
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using hx_lim.abs.neg
  refine ⟨fun t ↦ by positivity, hκ_zero, hκ_sum, hx_lim, ?_, ?_⟩
  · intro hx0
    have heq := tendsto_nhds_unique hx_lim hx0
    norm_num at heq
  · intro hv0
    have heq := tendsto_nhds_unique hval_lim hv0
    norm_num at heq

/-- Closed-form oscillatory trajectory for constant step size `κ t = 1` starting at `x₀ = 1 / 2`
on `f(x) = -|x|`: for all `t : ℕ`, `x_t = (-1) ^ t / 2`. -/
theorem absSubgradIter_const_one_eq (t : ℕ) :
    absSubgradIter (fun _ ↦ 1) (1 / 2) t = (-1 : ℝ) ^ t / 2 := by
  induction t with
  | zero => norm_num
  | succ k ih =>
    rw [absSubgradIter_succ, ih]
    rcases k.even_or_odd with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp : (-1 : ℝ) ^ (m + m) = 1 := by
        rw [← two_mul]
        exact Even.neg_one_pow ⟨m, two_mul m⟩
      rw [hp, Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ, hp]
      norm_num
    · have hp : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      rw [hp, Real.sign_of_neg (by norm_num : (-1 : ℝ) / 2 < 0), pow_succ, hp]
      norm_num

/-- Sharpness of vanishing step sizes (`κ t → 0`): the constant schedule `κ t = 1` is strictly
positive and non-summable, yet fails `κ t → 0`, and the unit-supergradient trajectory on
`f(x) = -|x|` from `x₀ = 1 / 2` oscillates as `(-1) ^ t / 2` with constant distance `|x_t| = 1 / 2`
and fails to converge to `0` in either iterates or objective values. -/
theorem const_step_counterexample :
    (∀ _ : ℕ, (0 : ℝ) < 1) ∧
      ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ¬ Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) ∧
      (∀ t : ℕ, |absSubgradIter (fun _ ↦ 1) (1 / 2) t| = 1 / 2) ∧
      ¬ Filter.Tendsto (absSubgradIter (fun _ ↦ 1) (1 / 2)) Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun t ↦ -|absSubgradIter (fun _ ↦ 1) (1 / 2) t|)
        Filter.atTop (nhds 0) := by
  have hns : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    intro hs
    have h0 := hs.tendsto_atTop_zero
    have heq := tendsto_nhds_unique h0 tendsto_const_nhds
    norm_num at heq
  have hnot0 : ¬ Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
    intro h0
    have heq := tendsto_nhds_unique h0 tendsto_const_nhds
    norm_num at heq
  have habs : ∀ t : ℕ, |absSubgradIter (fun _ ↦ 1) (1 / 2) t| = 1 / 2 := by
    intro t
    rw [absSubgradIter_const_one_eq, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    norm_num
  refine ⟨fun _ ↦ one_pos, hns, hnot0, habs, ?_, ?_⟩
  · intro hx0
    have habs0 : Filter.Tendsto (fun t ↦ |absSubgradIter (fun _ ↦ 1) (1 / 2) t|)
        Filter.atTop (nhds 0) := by
      simpa only [abs_zero] using hx0.abs
    have hconst : Filter.Tendsto (fun t ↦ |absSubgradIter (fun _ ↦ 1) (1 / 2) t|)
        Filter.atTop (nhds (1 / 2)) :=
      tendsto_const_nhds.congr fun t ↦ (habs t).symm
    have heq := tendsto_nhds_unique habs0 hconst
    norm_num at heq
  · intro hv0
    have hconst : Filter.Tendsto (fun t ↦ -|absSubgradIter (fun _ ↦ 1) (1 / 2) t|)
        Filter.atTop (nhds (-(1 / 2))) :=
      tendsto_const_nhds.congr fun t ↦ by rw [habs t]
    have heq := tendsto_nhds_unique hv0 hconst
    norm_num at heq

end PaperLib.Optimization
