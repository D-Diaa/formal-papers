module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous-State Branching Mechanisms and Secant Slopes

This module develops Lévy–Khintchine continuous-state branching mechanisms on $[0, \infty)$:
$$\psi(u) = -\beta u + \alpha u^2 + \int_{(0, \infty)} (e^{-u y} - 1 + u y)\,n(\mathrm{d}y),
\qquad u \ge 0,$$
extended by $0$ on $(-\infty, 0)$, together with their secant slope
$k(u) = \psi(u)/u$ for $u > 0$ and $k(0) = -\beta$ (extended by $-\beta$ for $u \le 0$).

1. **Branching Lévy measures** (`ProbabilityTheory.IsBranchingLevyMeasure`): $\sigma$-finite
   measures $n$ on $\mathbb{R}$ with $\int_{(0, \infty)} \min(y^2, y)\,n(\mathrm{d}y) < \infty$,
   small-jump square integrability on $(0, 1]$, large-jump first-moment integrability on
   $(1, \infty)$, and equivalence between $(0, \infty)$ and $[0, \infty)$ domains.
2. **Compensated jump kernel, branching mechanism, and secant**
   (`ProbabilityTheory.branchingJumpIntegrand`, `ProbabilityTheory.branchingMechanism`,
   `ProbabilityTheory.branchingMechanismSecant`): defining identities, zero-measure quadratic/linear
   evaluations, and pointwise bounds by $u y$, $\frac{1}{2} u^2 y^2$, and $\min(y^2, y)$.
3. **Regularity, bounds, and convexity**: explicit local Lipschitz bounds on $[0, M]$, global
   continuity and measurability of $\psi$ on $\mathbb{R}$, convexity of $\psi$ on $[0, \infty)$ for
   $\alpha \ge 0$, quadratic and uniform lower bounds, secant bounds, measurability, and right
   continuity $\lim_{u \to 0^+} k(u) = -\beta$.
4. **Log-moment helpers and witnesses**: equivalence of $y (\log y)^{2 + \gamma}$ integrability on
   $[1, \infty)$ and $(1, \infty)$ for $\gamma > 0$, non-zero bounded Lebesgue restriction
   witnesses $\mathrm{Leb}|_{(0, b)}$ ($b > 0$), and failure of `IsBranchingLevyMeasure` for full
   Lebesgue measure on $\mathbb{R}$.

## Main declarations

* `ProbabilityTheory.IsBranchingLevyMeasure`,
  `ProbabilityTheory.IsBranchingLevyMeasure.integrableOn_sq_Ioc`,
  `ProbabilityTheory.IsBranchingLevyMeasure.integrableOn_id_Ioi_one`,
  `ProbabilityTheory.integrableOn_min_sq_id_Ici_iff_Ioi`.
* `ProbabilityTheory.branchingJumpIntegrand`, `ProbabilityTheory.branchingMechanism`,
  `ProbabilityTheory.branchingMechanismSecant`,
  `ProbabilityTheory.mul_branchingMechanismSecant_of_nonneg`.
* `ProbabilityTheory.branchingJumpIntegrand_le_min`,
  `ProbabilityTheory.abs_branchingJumpIntegrand_sub_le`,
  `ProbabilityTheory.integrableOn_branchingJumpIntegrand`.
* `ProbabilityTheory.quadratic_le_branchingMechanism`,
  `ProbabilityTheory.neg_mul_le_branchingMechanism`,
  `ProbabilityTheory.neg_sq_div_four_mul_le_branchingMechanism`,
  `ProbabilityTheory.abs_branchingMechanism_sub_le_of_mem_Icc`,
  `ProbabilityTheory.continuous_branchingMechanism`,
  `ProbabilityTheory.convexOn_branchingMechanism_Ici`.
* `ProbabilityTheory.neg_le_branchingMechanismSecant`,
  `ProbabilityTheory.abs_branchingMechanismSecant_le_of_mem_Icc`,
  `ProbabilityTheory.measurable_branchingMechanismSecant`,
  `ProbabilityTheory.tendsto_branchingMechanismSecant_nhdsWithin_zero`.
* `ProbabilityTheory.integrableOn_mul_log_rpow_Ici_iff_Ioi`,
  `ProbabilityTheory.isBranchingLevyMeasure_restrict_Ioo`,
  `ProbabilityTheory.integrableOn_mul_log_rpow_restrict_Ioo`,
  `ProbabilityTheory.restrict_Ioo_zero_two_ne_zero`,
  `ProbabilityTheory.not_isBranchingLevyMeasure_volume`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Endpoint-zero indicator helpers -/

section EndpointHelpers

private lemma indicator_Ici_eq_indicator_Ioi_of_apply_eq_zero {a : ℝ} {f : ℝ → ℝ} (hfa : f a = 0) :
    (Set.Ici a).indicator f = (Set.Ioi a).indicator f := by
  funext y
  rcases lt_trichotomy y a with hlt | rfl | hgt
  · simp [Set.indicator_of_notMem, not_le.mpr hlt, hlt.not_gt]
  · simp [hfa]
  · simp [Set.indicator_of_mem, hgt.le, hgt]

private lemma integrableOn_Ici_iff_Ioi_of_apply_eq_zero {a : ℝ} {f : ℝ → ℝ} {n : Measure ℝ}
    (hfa : f a = 0) :
    IntegrableOn f (Set.Ici a) n ↔ IntegrableOn f (Set.Ioi a) n := by
  rw [← integrable_indicator_iff measurableSet_Ici, ← integrable_indicator_iff measurableSet_Ioi,
    indicator_Ici_eq_indicator_Ioi_of_apply_eq_zero hfa]

private lemma setIntegral_Ici_eq_Ioi_of_apply_eq_zero {a : ℝ} {f : ℝ → ℝ} (n : Measure ℝ)
    (hfa : f a = 0) :
    ∫ y in Set.Ici a, f y ∂n = ∫ y in Set.Ioi a, f y ∂n := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi,
    indicator_Ici_eq_indicator_Ioi_of_apply_eq_zero hfa]

end EndpointHelpers

/-! ### Branching Lévy measures -/

section LevyMeasure

/-- A measure $n$ on $\mathbb{R}$ is a **branching Lévy measure** if $n$ is $\sigma$-finite and
integrates $\min(y^2, y)$ over $(0, \infty)$. -/
def IsBranchingLevyMeasure (n : Measure ℝ) : Prop :=
  SigmaFinite n ∧ IntegrableOn (fun y : ℝ ↦ min (y ^ 2) y) (Set.Ioi 0) n

@[simp, grind =]
theorem isBranchingLevyMeasure_iff {n : Measure ℝ} :
    IsBranchingLevyMeasure n ↔
      SigmaFinite n ∧ IntegrableOn (fun y : ℝ ↦ min (y ^ 2) y) (Set.Ioi 0) n :=
  Iff.rfl

/-- Constructor for `ProbabilityTheory.IsBranchingLevyMeasure` from $\sigma$-finiteness and
integrability of $y \mapsto \min(y^2, y)$ on $(0, \infty)$. -/
theorem IsBranchingLevyMeasure.mk {n : Measure ℝ} (hσ : SigmaFinite n)
    (hint : IntegrableOn (fun y : ℝ ↦ min (y ^ 2) y) (Set.Ioi 0) n) :
    IsBranchingLevyMeasure n :=
  ⟨hσ, hint⟩

/-- Every branching Lévy measure is $\sigma$-finite. -/
theorem IsBranchingLevyMeasure.sigmaFinite {n : Measure ℝ} (hn : IsBranchingLevyMeasure n) :
    SigmaFinite n :=
  hn.1

/-- Every branching Lévy measure integrates $y \mapsto \min(y^2, y)$ on $(0, \infty)$. -/
theorem IsBranchingLevyMeasure.integrableOn_min_sq_id {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) :
    IntegrableOn (fun y : ℝ ↦ min (y ^ 2) y) (Set.Ioi 0) n :=
  hn.2

/-- Small-jump square integrability: every branching Lévy measure integrates $y \mapsto y^2$ on
$(0, 1]$. -/
theorem IsBranchingLevyMeasure.integrableOn_sq_Ioc {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) :
    IntegrableOn (fun y : ℝ ↦ y ^ 2) (Set.Ioc 0 1) n := by
  refine (hn.integrableOn_min_sq_id.mono_set Set.Ioc_subset_Ioi_self).congr_fun ?_
    measurableSet_Ioc
  intro y hy
  have hle : y ^ 2 ≤ y := by nlinarith [hy.1, hy.2]
  exact min_eq_left hle

/-- Large-jump first-moment integrability: every branching Lévy measure integrates $y \mapsto y$
on $(1, \infty)$, where $\min(y^2, y) = y$. -/
theorem IsBranchingLevyMeasure.integrableOn_id_Ioi_one {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) :
    IntegrableOn (fun y : ℝ ↦ y) (Set.Ioi 1) n := by
  refine (hn.integrableOn_min_sq_id.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun ?_
    measurableSet_Ioi
  intro y (hy : 1 < y)
  have hle : y ≤ y ^ 2 := by nlinarith
  exact min_eq_right hle

/-- Integrability of $y \mapsto \min(y^2, y)$ on $[0, \infty)$ is equivalent to integrability on
$(0, \infty)$, since $\min(0^2, 0) = 0$. -/
theorem integrableOn_min_sq_id_Ici_iff_Ioi {n : Measure ℝ} :
    IntegrableOn (fun y : ℝ ↦ min (y ^ 2) y) (Set.Ici 0) n ↔
      IntegrableOn (fun y : ℝ ↦ min (y ^ 2) y) (Set.Ioi 0) n :=
  integrableOn_Ici_iff_Ioi_of_apply_eq_zero (by simp)

/-- Every branching Lévy measure integrates $y \mapsto \min(y^2, y)$ on $[0, \infty)$. -/
theorem IsBranchingLevyMeasure.integrableOn_min_sq_id_Ici {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) :
    IntegrableOn (fun y : ℝ ↦ min (y ^ 2) y) (Set.Ici 0) n :=
  integrableOn_min_sq_id_Ici_iff_Ioi.mpr hn.integrableOn_min_sq_id

end LevyMeasure

/-! ### Compensated jump kernel, branching mechanism, and secant slope -/

section Definitions

/-- The compensated Laplace jump kernel $K(u, y) = e^{-u y} - 1 + u y$ appearing in the
Lévy–Khintchine representation of a continuous-state branching mechanism. -/
noncomputable def branchingJumpIntegrand (u y : ℝ) : ℝ :=
  Real.exp (-u * y) - 1 + u * y

/-- Function-level unfolding identity for `ProbabilityTheory.branchingJumpIntegrand`. -/
theorem branchingJumpIntegrand_def :
    branchingJumpIntegrand = fun u y : ℝ ↦ Real.exp (-u * y) - 1 + u * y := rfl

/-- Pointwise evaluation identity for `ProbabilityTheory.branchingJumpIntegrand`. -/
theorem branchingJumpIntegrand_apply (u y : ℝ) :
    branchingJumpIntegrand u y = Real.exp (-u * y) - 1 + u * y := rfl

@[simp, grind =]
theorem branchingJumpIntegrand_zero_left (y : ℝ) : branchingJumpIntegrand 0 y = 0 := by
  simp [branchingJumpIntegrand_def]

@[simp, grind =]
theorem branchingJumpIntegrand_zero_right (u : ℝ) : branchingJumpIntegrand u 0 = 0 := by
  simp [branchingJumpIntegrand_def]

/-- The **continuous-state branching mechanism** with drift parameter $\beta \in \mathbb{R}$,
Feller diffusion coefficient $\alpha \in \mathbb{R}$, and jump measure $n$ on $\mathbb{R}$:
$$\psi(u) = -\beta u + \alpha u^2 + \int_{(0, \infty)} (e^{-u y} - 1 + u y)\,n(\mathrm{d}y)$$
for $u \ge 0$, extended by $0$ for $u < 0$. -/
noncomputable def branchingMechanism (β α : ℝ) (n : Measure ℝ) (u : ℝ) : ℝ :=
  if 0 ≤ u then -β * u + α * u ^ 2 + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y ∂n else 0

/-- Defining equation for `ProbabilityTheory.branchingMechanism`. -/
theorem branchingMechanism_def (β α : ℝ) (n : Measure ℝ) (u : ℝ) :
    branchingMechanism β α n u =
      if 0 ≤ u then
        -β * u + α * u ^ 2 + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y ∂n
      else 0 := rfl

/-- Evaluation of `ProbabilityTheory.branchingMechanism` on $[0, \infty)$. -/
theorem branchingMechanism_of_nonneg (β α : ℝ) (n : Measure ℝ) {u : ℝ} (hu : 0 ≤ u) :
    branchingMechanism β α n u =
      -β * u + α * u ^ 2 + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y ∂n := by
  simp only [branchingMechanism_def, hu, ↓reduceIte]

/-- Evaluation of `ProbabilityTheory.branchingMechanism` on $(-\infty, 0)$. -/
theorem branchingMechanism_of_neg (β α : ℝ) (n : Measure ℝ) {u : ℝ} (hu : u < 0) :
    branchingMechanism β α n u = 0 := by
  have h : ¬ 0 ≤ u := not_le.mpr hu
  simp only [branchingMechanism_def, h, ↓reduceIte]

@[simp, grind =]
theorem branchingMechanism_zero (β α : ℝ) (n : Measure ℝ) : branchingMechanism β α n 0 = 0 := by
  simp [branchingMechanism_def]

@[simp]
theorem branchingMechanism_zero_measure_of_nonneg (β α : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    branchingMechanism β α 0 u = -β * u + α * u ^ 2 := by
  simp [branchingMechanism_of_nonneg β α 0 hu]

/-- Integrating the jump kernel over $[0, \infty)$ agrees with integrating over $(0, \infty)$,
since $K(u, 0) = 0$. -/
theorem setIntegral_branchingJumpIntegrand_Ici_eq_Ioi (u : ℝ) (n : Measure ℝ) :
    ∫ y in Set.Ici (0 : ℝ), branchingJumpIntegrand u y ∂n =
      ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y ∂n :=
  setIntegral_Ici_eq_Ioi_of_apply_eq_zero n (by simp [branchingJumpIntegrand_def])

/-- Representation of `ProbabilityTheory.branchingMechanism` on $[0, \infty)$ with jump integral
taken over $[0, \infty)$. -/
theorem branchingMechanism_eq_setIntegral_Ici (β α : ℝ) (n : Measure ℝ) {u : ℝ} (hu : 0 ≤ u) :
    branchingMechanism β α n u =
      -β * u + α * u ^ 2 + ∫ y in Set.Ici (0 : ℝ), branchingJumpIntegrand u y ∂n := by
  rw [branchingMechanism_of_nonneg β α n hu, setIntegral_branchingJumpIntegrand_Ici_eq_Ioi]

/-- The **secant slope** $k(u) = \psi(u)/u$ ($u > 0$) of a branching mechanism, extended by its
right limit $-\beta$ on $(-\infty, 0]$. -/
noncomputable def branchingMechanismSecant (β α : ℝ) (n : Measure ℝ) (u : ℝ) : ℝ :=
  if 0 < u then branchingMechanism β α n u / u else -β

/-- Defining equation for `ProbabilityTheory.branchingMechanismSecant`. -/
theorem branchingMechanismSecant_def (β α : ℝ) (n : Measure ℝ) (u : ℝ) :
    branchingMechanismSecant β α n u =
      if 0 < u then branchingMechanism β α n u / u else -β := rfl

/-- Evaluation of `ProbabilityTheory.branchingMechanismSecant` on $(0, \infty)$. -/
theorem branchingMechanismSecant_of_pos (β α : ℝ) (n : Measure ℝ) {u : ℝ} (hu : 0 < u) :
    branchingMechanismSecant β α n u = branchingMechanism β α n u / u := by
  simp only [branchingMechanismSecant_def, hu, ↓reduceIte]

/-- Evaluation of `ProbabilityTheory.branchingMechanismSecant` on $(-\infty, 0]$. -/
theorem branchingMechanismSecant_of_nonpos (β α : ℝ) (n : Measure ℝ) {u : ℝ} (hu : u ≤ 0) :
    branchingMechanismSecant β α n u = -β := by
  have h : ¬ 0 < u := not_lt.mpr hu
  simp only [branchingMechanismSecant_def, h, ↓reduceIte]

@[simp, grind =]
theorem branchingMechanismSecant_zero (β α : ℝ) (n : Measure ℝ) :
    branchingMechanismSecant β α n 0 = -β := by
  simp [branchingMechanismSecant_def]

/-- Factorization $\psi(u) = u\,k(u)$ for $u \ge 0$. -/
theorem mul_branchingMechanismSecant_of_nonneg (β α : ℝ) (n : Measure ℝ) {u : ℝ} (hu : 0 ≤ u) :
    u * branchingMechanismSecant β α n u = branchingMechanism β α n u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · rw [branchingMechanismSecant_of_pos β α n hpos, mul_div_cancel₀ _ hpos.ne']

/-- Right-multiplied factorization $\psi(u) = k(u)\,u$ for $u \ge 0$. -/
theorem branchingMechanismSecant_mul_of_nonneg (β α : ℝ) (n : Measure ℝ) {u : ℝ} (hu : 0 ≤ u) :
    branchingMechanismSecant β α n u * u = branchingMechanism β α n u := by
  rw [mul_comm, mul_branchingMechanismSecant_of_nonneg β α n hu]

/-- Closed form of the secant slope when the jump measure is zero: $k(u) = -\beta + \alpha u$
for $u \ge 0$. -/
theorem branchingMechanismSecant_zero_measure_of_nonneg (β α : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    branchingMechanismSecant β α 0 u = -β + α * u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · rw [branchingMechanismSecant_of_pos β α 0 hpos,
      branchingMechanism_zero_measure_of_nonneg β α hpos.le]
    have hne : u ≠ 0 := hpos.ne'
    field_simp [hne]

end Definitions

/-! ### Jump kernel estimates and Lipschitz bounds -/

section JumpKernelEstimates

/-- Pointwise nonnegativity of the compensated jump kernel: $0 \le e^{-u y} - 1 + u y$ for all
$u, y \in \mathbb{R}$. -/
theorem branchingJumpIntegrand_nonneg (u y : ℝ) : 0 ≤ branchingJumpIntegrand u y := by
  rw [branchingJumpIntegrand_apply]
  linarith [Real.add_one_le_exp (-u * y)]

/-- Linear upper bound on the compensated jump kernel: $e^{-u y} - 1 + u y \le u y$ for
$u \ge 0$ and $y \ge 0$. -/
theorem branchingJumpIntegrand_le_mul_y {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    branchingJumpIntegrand u y ≤ u * y := by
  rw [branchingJumpIntegrand_apply]
  have hexp : Real.exp (-u * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith

private lemma exp_neg_sub_one_add_le_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) - 1 + t ≤ (1 / 2) * t ^ 2 := by
  let f : ℝ → ℝ := (fun x ↦ Real.exp (-x) - 1) + id
  let f' : ℝ → ℝ := fun x ↦ 1 - Real.exp (-x)
  let B : ℝ → ℝ := fun x ↦ (1 / 2) * (x * x)
  have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
    (((Real.continuous_exp.comp continuous_neg).sub continuous_const).add
      continuous_id).continuousOn
  have hf_deriv : ∀ x ∈ Set.Ico 0 t, HasDerivWithinAt f (f' x) (Set.Ici x) x := by
    intro x _
    have hd : HasDerivAt f (f' x) x :=
      (((hasDerivAt_neg x).exp.sub_const (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
    exact hd.hasDerivWithinAt
  have hB_deriv : ∀ x : ℝ, HasDerivAt B x x := fun x ↦
    (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)).congr_deriv
      (by simp only [id_eq]; ring)
  have h0 : ‖f 0‖ ≤ B 0 := by simp [f, B]
  have hbound : ∀ x ∈ Set.Ico 0 t, ‖f' x‖ ≤ x := by
    intro x hx
    have hnn : 0 ≤ f' x := by
      have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      linarith
    rw [Real.norm_of_nonneg hnn]
    linarith [Real.add_one_le_exp (-x)]
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf_deriv h0 hB_deriv
    hbound ⟨ht, le_rfl⟩
  have hft : f t ≤ (1 / 2) * (t * t) :=
    (le_abs_self (f t)).trans (by simpa only [Real.norm_eq_abs, B] using hres)
  calc
    Real.exp (-t) - 1 + t = f t := rfl
    _ ≤ (1 / 2) * (t * t) := hft
    _ = (1 / 2) * t ^ 2 := by ring

/-- Quadratic small-jump upper bound: $e^{-u y} - 1 + u y \le \frac{1}{2} u^2 y^2$ for $u \ge 0$
and $y \ge 0$. -/
theorem branchingJumpIntegrand_le_half_sq {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    branchingJumpIntegrand u y ≤ (1 / 2) * u ^ 2 * y ^ 2 := by
  have ht : 0 ≤ u * y := mul_nonneg hu hy
  calc
    branchingJumpIntegrand u y = Real.exp (-(u * y)) - 1 + u * y := by
      rw [branchingJumpIntegrand_apply]; ring_nf
    _ ≤ (1 / 2) * (u * y) ^ 2 := exp_neg_sub_one_add_le_half_sq ht
    _ = (1 / 2) * u ^ 2 * y ^ 2 := by ring

/-- Combined small- and large-jump upper bound:
$e^{-u y} - 1 + u y \le \max(\frac{1}{2} u^2, u)\,\min(y^2, y)$ for $u \ge 0$ and $y \ge 0$. -/
theorem branchingJumpIntegrand_le_min {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    branchingJumpIntegrand u y ≤ max ((1 / 2) * u ^ 2) u * min (y ^ 2) y := by
  by_cases hy1 : y ≤ 1
  · rw [min_eq_left (by nlinarith)]
    calc
      branchingJumpIntegrand u y ≤ (1 / 2) * u ^ 2 * y ^ 2 :=
        branchingJumpIntegrand_le_half_sq hu hy
      _ ≤ max ((1 / 2) * u ^ 2) u * y ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg y)
  · have hy_gt : 1 < y := not_le.mp hy1
    rw [min_eq_right (by nlinarith)]
    calc
      branchingJumpIntegrand u y ≤ u * y := branchingJumpIntegrand_le_mul_y hu hy
      _ ≤ max ((1 / 2) * u ^ 2) u * y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hy

/-- Secant-scaled jump bound:
$\frac{e^{-u y} - 1 + u y}{u} \le \max(\frac{1}{2} u, 1)\,\min(y^2, y)$ for $u > 0$ and
$y \ge 0$. -/
theorem branchingJumpIntegrand_div_le_min {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) :
    branchingJumpIntegrand u y / u ≤ max ((1 / 2) * u) 1 * min (y ^ 2) y := by
  rw [div_le_iff₀ hu]
  have hmax : max ((1 / 2) * u ^ 2) u = max ((1 / 2) * u) 1 * u := by
    calc
      max ((1 / 2) * u ^ 2) u = max (((1 / 2) * u) * u) (1 * u) := by ring_nf
      _ = max ((1 / 2) * u) 1 * u := (max_mul_of_nonneg _ _ hu.le).symm
  calc
    branchingJumpIntegrand u y ≤ max ((1 / 2) * u ^ 2) u * min (y ^ 2) y :=
      branchingJumpIntegrand_le_min hu.le hy
    _ = max ((1 / 2) * u) 1 * min (y ^ 2) y * u := by rw [hmax]; ring

/-- Local Lipschitz bound for $u \mapsto e^{-u y} - 1 + u y$ on $[0, M]$ for $y \ge 0$:
$|K(u_1, y) - K(u_2, y)| \le \max(M, 1)\,\min(y^2, y)\,|u_1 - u_2|$. -/
theorem abs_branchingJumpIntegrand_sub_le {u₁ u₂ M y : ℝ} (hu₁ : 0 ≤ u₁) (hu₁M : u₁ ≤ M)
    (hu₂ : 0 ≤ u₂) (hu₂M : u₂ ≤ M) (hy : 0 ≤ y) :
    |branchingJumpIntegrand u₁ y - branchingJumpIntegrand u₂ y| ≤
      max M 1 * min (y ^ 2) y * |u₁ - u₂| := by
  let g : ℝ → ℝ := (fun u ↦ Real.exp (-u * y) - 1) + (fun u ↦ u * y)
  let g' : ℝ → ℝ := fun u ↦ y * (1 - Real.exp (-u * y))
  have hg_deriv : ∀ u ∈ Set.Icc 0 M, HasDerivWithinAt g (g' u) (Set.Icc 0 M) u := by
    intro u _
    have htot : HasDerivAt g (g' u) u :=
      ((((hasDerivAt_id u).neg.mul_const y).exp.sub_const (1 : ℝ)).add
        ((hasDerivAt_id u).mul_const y)).congr_deriv (by simp only [Pi.neg_apply, id_eq, g']; ring)
    exact htot.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Icc 0 M, ‖g' u‖ ≤ max M 1 * min (y ^ 2) y := by
    intro u ⟨hu0, huM⟩
    have h1_nonneg : 0 ≤ 1 - Real.exp (-u * y) := by
      have hexp : Real.exp (-u * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy h1_nonneg)]
    by_cases hy1 : y ≤ 1
    · rw [min_eq_left (by nlinarith)]
      have h1_le : 1 - Real.exp (-u * y) ≤ u * y := by linarith [Real.add_one_le_exp (-u * y)]
      calc
        y * (1 - Real.exp (-u * y)) ≤ y * (u * y) := mul_le_mul_of_nonneg_left h1_le hy
        _ = u * y ^ 2 := by ring
        _ ≤ M * y ^ 2 := mul_le_mul_of_nonneg_right huM (sq_nonneg y)
        _ ≤ max M 1 * y ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg y)
    · have hy_gt : 1 < y := not_le.mp hy1
      rw [min_eq_right (by nlinarith)]
      have h1_le_one : 1 - Real.exp (-u * y) ≤ 1 := by linarith [Real.exp_pos (-u * y)]
      calc
        y * (1 - Real.exp (-u * y)) ≤ y * 1 := mul_le_mul_of_nonneg_left h1_le_one hy
        _ = 1 * y := by ring
        _ ≤ max M 1 * y := mul_le_mul_of_nonneg_right (le_max_right _ _) hy
  have hmvt := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hbound
    ⟨hu₂, hu₂M⟩ ⟨hu₁, hu₁M⟩
  have hg_eq (u : ℝ) : g u = branchingJumpIntegrand u y := by
    simp only [g, Pi.add_apply, branchingJumpIntegrand_apply]
  rw [← hg_eq u₁, ← hg_eq u₂]
  simpa only [Real.norm_eq_abs] using hmvt

end JumpKernelEstimates

/-! ### Integrability, lower bounds, continuity, and convexity of `branchingMechanism` -/

section BranchingMechanismProperties

private lemma continuous_branchingJumpIntegrand_right (u : ℝ) :
    Continuous (branchingJumpIntegrand u) := by
  rw [branchingJumpIntegrand_def]
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).add
    (continuous_const.mul continuous_id)

/-- For every branching Lévy measure $n$ and $u \ge 0$, the compensated jump kernel
$y \mapsto e^{-u y} - 1 + u y$ is $n$-integrable on $(0, \infty)$. -/
theorem integrableOn_branchingJumpIntegrand {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (branchingJumpIntegrand u) (Set.Ioi 0) n := by
  refine (hn.integrableOn_min_sq_id.const_mul (max ((1 / 2) * u ^ 2) u)).mono'
    (continuous_branchingJumpIntegrand_right u).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [Real.norm_of_nonneg (branchingJumpIntegrand_nonneg u y)]
  exact branchingJumpIntegrand_le_min hu hy.le

/-- Quadratic lower bound: $-\beta u + \alpha u^2 \le \psi(u)$ for every branching Lévy measure
$n$ and $u \ge 0$. -/
theorem quadratic_le_branchingMechanism (β α : ℝ) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {u : ℝ} (hu : 0 ≤ u) :
    -β * u + α * u ^ 2 ≤ branchingMechanism β α n u := by
  rw [branchingMechanism_of_nonneg β α n hu]
  have hint := integrableOn_branchingJumpIntegrand hn hu
  have hint_nonneg : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y ∂n := by
    simpa using setIntegral_mono_on (integrableOn_zero (s := Set.Ioi (0 : ℝ)) (μ := n)) hint
      measurableSet_Ioi fun y _ ↦ branchingJumpIntegrand_nonneg u y
  linarith

/-- Linear drift lower bound: when $\alpha \ge 0$, $-\beta u \le \psi(u)$ for every branching Lévy
measure $n$ and $u \ge 0$. -/
theorem neg_mul_le_branchingMechanism (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) {u : ℝ} (hu : 0 ≤ u) :
    -β * u ≤ branchingMechanism β α n u :=
  (le_add_of_nonneg_right (mul_nonneg hα (sq_nonneg u))).trans
    (quadratic_le_branchingMechanism β α hn hu)

/-- Uniform lower bound when $\alpha > 0$: $-\frac{\beta^2}{4\alpha} \le \psi(u)$ for every
branching Lévy measure $n$ and $u \ge 0$. -/
theorem neg_sq_div_four_mul_le_branchingMechanism (β : ℝ) {α : ℝ} (hα : 0 < α) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) {u : ℝ} (hu : 0 ≤ u) :
    -(β ^ 2 / (4 * α)) ≤ branchingMechanism β α n u := by
  have h4α : 0 < 4 * α := by linarith
  have hquad : -(β ^ 2 / (4 * α)) ≤ -β * u + α * u ^ 2 := by
    have hid : (-β * u + α * u ^ 2) - -(β ^ 2 / (4 * α)) = (2 * α * u - β) ^ 2 / (4 * α) := by
      field_simp [h4α.ne']; ring
    linarith [div_nonneg (sq_nonneg (2 * α * u - β)) h4α.le]
  exact hquad.trans (quadratic_le_branchingMechanism β α hn hu)

/-- Explicit local Lipschitz bound for `ProbabilityTheory.branchingMechanism` on $[0, M]$:
for $u_1, u_2 \in [0, M]$,
$|\psi(u_1) - \psi(u_2)| \le (|\beta| + 2|\alpha| M +
\max(M, 1) \int_{(0, \infty)} \min(y^2, y)\,n(\mathrm{d}y))\,|u_1 - u_2|$. -/
theorem abs_branchingMechanism_sub_le_of_mem_Icc (β α : ℝ) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) {M u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc 0 M)
    (hu₂ : u₂ ∈ Set.Icc 0 M) :
    |branchingMechanism β α n u₁ - branchingMechanism β α n u₂| ≤
      (|β| + 2 * |α| * M + max M 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n) * |u₁ - u₂| := by
  rw [branchingMechanism_of_nonneg β α n hu₁.1, branchingMechanism_of_nonneg β α n hu₂.1]
  have hint1 := integrableOn_branchingJumpIntegrand hn hu₁.1
  have hint2 := integrableOn_branchingJumpIntegrand hn hu₂.1
  have hsplit :
      (-β * u₁ + α * u₁ ^ 2 + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u₁ y ∂n) -
          (-β * u₂ + α * u₂ ^ 2 + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u₂ y ∂n) =
        (-β * (u₁ - u₂) + α * (u₁ + u₂) * (u₁ - u₂)) +
          ∫ y in Set.Ioi (0 : ℝ),
            (branchingJumpIntegrand u₁ y - branchingJumpIntegrand u₂ y) ∂n := by
    rw [integral_sub hint1 hint2]; ring
  rw [hsplit]
  have hdrift : |-β * (u₁ - u₂) + α * (u₁ + u₂) * (u₁ - u₂)| ≤
      (|β| + 2 * |α| * M) * |u₁ - u₂| := by
    have hsum : |u₁ + u₂| ≤ 2 * M := by
      rw [abs_of_nonneg (add_nonneg hu₁.1 hu₂.1)]; linarith [hu₁.2, hu₂.2]
    calc
      |-β * (u₁ - u₂) + α * (u₁ + u₂) * (u₁ - u₂)|
          ≤ |-β * (u₁ - u₂)| + |α * (u₁ + u₂) * (u₁ - u₂)| := abs_add_le _ _
      _ = |β| * |u₁ - u₂| + |α| * |u₁ + u₂| * |u₁ - u₂| := by
        rw [abs_mul, abs_neg, abs_mul, abs_mul]
      _ ≤ |β| * |u₁ - u₂| + |α| * (2 * M) * |u₁ - u₂| := by gcongr
      _ = (|β| + 2 * |α| * M) * |u₁ - u₂| := by ring
  have hjump :
      |∫ y in Set.Ioi (0 : ℝ), (branchingJumpIntegrand u₁ y - branchingJumpIntegrand u₂ y) ∂n| ≤
        (max M 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n) * |u₁ - u₂| := by
    have hdom_int : IntegrableOn
        (fun y : ℝ ↦ max M 1 * min (y ^ 2) y * |u₁ - u₂|) (Set.Ioi 0) n :=
      (hn.integrableOn_min_sq_id.const_mul (max M 1)).mul_const |u₁ - u₂|
    calc
      |∫ y in Set.Ioi (0 : ℝ), (branchingJumpIntegrand u₁ y - branchingJumpIntegrand u₂ y) ∂n|
          ≤ ∫ y in Set.Ioi (0 : ℝ),
              |branchingJumpIntegrand u₁ y - branchingJumpIntegrand u₂ y| ∂n := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := n.restrict (Set.Ioi 0))
          (fun y : ℝ ↦ branchingJumpIntegrand u₁ y - branchingJumpIntegrand u₂ y)
      _ ≤ ∫ y in Set.Ioi (0 : ℝ), (max M 1 * min (y ^ 2) y * |u₁ - u₂|) ∂n := by
        refine setIntegral_mono_on (hint1.sub hint2).abs hdom_int measurableSet_Ioi ?_
        intro y (hy : 0 < y)
        exact abs_branchingJumpIntegrand_sub_le hu₁.1 hu₁.2 hu₂.1 hu₂.2 hy.le
      _ = (max M 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n) * |u₁ - u₂| := by
        rw [integral_mul_const, integral_const_mul]
  calc
    _ ≤ |-β * (u₁ - u₂) + α * (u₁ + u₂) * (u₁ - u₂)| +
          |∫ y in Set.Ioi (0 : ℝ),
            (branchingJumpIntegrand u₁ y - branchingJumpIntegrand u₂ y) ∂n| := abs_add_le _ _
    _ ≤ (|β| + 2 * |α| * M) * |u₁ - u₂| +
          (max M 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n) * |u₁ - u₂| :=
      add_le_add hdrift hjump
    _ = (|β| + 2 * |α| * M + max M 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n) * |u₁ - u₂| := by
      ring

private lemma branchingMechanism_eq_max_zero (β α : ℝ) (n : Measure ℝ) (u : ℝ) :
    branchingMechanism β α n u = branchingMechanism β α n (max u 0) := by
  by_cases hu : 0 ≤ u
  · rw [max_eq_left hu]
  · rw [max_eq_right (le_of_not_ge hu), branchingMechanism_of_neg β α n (not_le.mp hu),
      branchingMechanism_zero]

/-- Global continuity of `ProbabilityTheory.branchingMechanism` on all of $\mathbb{R}$ (extended
by $0$ on $(-\infty, 0)$) for any branching Lévy measure $n$. -/
theorem continuous_branchingMechanism (β α : ℝ) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n) :
    Continuous (branchingMechanism β α n) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  let M : ℝ := max u₀ 0 + 1
  have hM0 : 0 ≤ M := by positivity
  let L : ℝ := |β| + 2 * |α| * M + max M 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n
  have hmin_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n :=
    setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ le_min (sq_nonneg y) hy.le
  have hL_nn : 0 ≤ L := add_nonneg (add_nonneg (abs_nonneg β) (by positivity))
    (mul_nonneg (le_trans zero_le_one (le_max_right M 1)) hmin_nn)
  have hL1_pos : 0 < L + 1 := by linarith
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε hL1_pos), fun u hu ↦ ?_⟩
  rw [Real.dist_eq] at hu ⊢
  have hu1 : |u - u₀| < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu_eps : |u - u₀| < ε / (L + 1) := lt_of_lt_of_le hu (min_le_right _ _)
  have hmax_u : max u 0 ∈ Set.Icc 0 M :=
    ⟨le_max_right _ _, max_le (by linarith [abs_lt.mp hu1, le_max_left u₀ 0]) hM0⟩
  have hmax_u₀ : max u₀ 0 ∈ Set.Icc 0 M :=
    ⟨le_max_right _ _, by linarith [le_max_left u₀ 0]⟩
  have hmax_sub : |max u 0 - max u₀ 0| ≤ |u - u₀| := by
    rcases le_total u 0 with hu_le | hu_ge <;> rcases le_total u₀ 0 with hu₀_le | hu₀_ge
    · rw [max_eq_right hu_le, max_eq_right hu₀_le, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right hu_le, max_eq_left hu₀_ge, zero_sub, abs_neg, abs_of_nonneg hu₀_ge,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hu_ge, max_eq_right hu₀_le, sub_zero, abs_of_nonneg hu_ge,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hu_ge, max_eq_left hu₀_ge]
  calc
    |branchingMechanism β α n u - branchingMechanism β α n u₀|
        = |branchingMechanism β α n (max u 0) - branchingMechanism β α n (max u₀ 0)| := by
      rw [← branchingMechanism_eq_max_zero β α n u, ← branchingMechanism_eq_max_zero β α n u₀]
    _ ≤ L * |max u 0 - max u₀ 0| :=
      abs_branchingMechanism_sub_le_of_mem_Icc β α hn hmax_u hmax_u₀
    _ ≤ L * |u - u₀| := mul_le_mul_of_nonneg_left hmax_sub hL_nn
    _ ≤ (L + 1) * |u - u₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hu_eps hL1_pos
    _ = ε := mul_div_cancel₀ ε hL1_pos.ne'

/-- Global Borel measurability of `ProbabilityTheory.branchingMechanism` for any branching Lévy
measure $n$. -/
theorem measurable_branchingMechanism (β α : ℝ) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n) :
    Measurable (branchingMechanism β α n) :=
  (continuous_branchingMechanism β α hn).measurable

/-- Convexity of `ProbabilityTheory.branchingMechanism` on $[0, \infty)$ whenever $\alpha \ge 0$
and $n$ is a branching Lévy measure. -/
theorem convexOn_branchingMechanism_Ici (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) :
    ConvexOn ℝ (Set.Ici 0) (branchingMechanism β α n) := by
  refine ⟨convex_Ici 0, fun u₁ (hu₁ : 0 ≤ u₁) u₂ (hu₂ : 0 ≤ u₂) a b ha hb hab ↦ ?_⟩
  have hu12 : 0 ≤ a * u₁ + b * u₂ := add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hu₂)
  simp only [smul_eq_mul]
  rw [branchingMechanism_of_nonneg β α n hu12, branchingMechanism_of_nonneg β α n hu₁,
    branchingMechanism_of_nonneg β α n hu₂]
  have hsq : α * (a * u₁ + b * u₂) ^ 2 ≤ a * (α * u₁ ^ 2) + b * (α * u₂ ^ 2) := by
    have hdiff : (a * (α * u₁ ^ 2) + b * (α * u₂ ^ 2)) - α * (a * u₁ + b * u₂) ^ 2 =
        α * a * b * (u₁ - u₂) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; ring
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hα ha) hb) (sq_nonneg (u₁ - u₂))]
  have hint12 := integrableOn_branchingJumpIntegrand hn hu12
  have hint1 := integrableOn_branchingJumpIntegrand hn hu₁
  have hint2 := integrableOn_branchingJumpIntegrand hn hu₂
  have hjump :
      ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand (a * u₁ + b * u₂) y ∂n ≤
        a * (∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u₁ y ∂n) +
          b * (∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u₂ y ∂n) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint1.const_mul a) (hint2.const_mul b)]
    refine setIntegral_mono_on hint12 ((hint1.const_mul a).add (hint2.const_mul b))
      measurableSet_Ioi fun y _ ↦ ?_
    simp only [branchingJumpIntegrand_apply]
    have hexp : Real.exp (-(a * u₁ + b * u₂) * y) ≤
        a * Real.exp (-u₁ * y) + b * Real.exp (-u₂ * y) := by
      have harg : -(a * u₁ + b * u₂) * y = a • (-u₁ * y) + b • (-u₂ * y) := by
        simp only [smul_eq_mul]; ring
      rw [harg]
      simpa only [smul_eq_mul] using convexOn_exp.2 trivial trivial ha hb hab
    linarith [hab]
  linarith

end BranchingMechanismProperties

/-! ### Secant slope bounds, measurability, and right continuity at zero -/

section SecantProperties

/-- Global lower bound on the secant slope: when $\alpha \ge 0$ and $n$ is a branching Lévy
measure, $-\beta \le k(u)$ for all $u \in \mathbb{R}$. -/
theorem neg_le_branchingMechanismSecant (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) (u : ℝ) :
    -β ≤ branchingMechanismSecant β α n u := by
  by_cases hu : 0 < u
  · rw [branchingMechanismSecant_of_pos β α n hu, le_div_iff₀ hu]
    exact neg_mul_le_branchingMechanism β hα hn hu.le
  · rw [branchingMechanismSecant_of_nonpos β α n (not_lt.mp hu)]

/-- Explicit uniform bound on `ProbabilityTheory.branchingMechanismSecant` over $[0, M]$ when
$\alpha \ge 0$:
$|k(u)| \le |\beta| + \alpha M + \max(M / 2, 1) \int_{(0, \infty)} \min(y^2, y)\,n(\mathrm{d}y)$
for $u \in [0, M]$. -/
theorem abs_branchingMechanismSecant_le_of_mem_Icc (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) {M u : ℝ} (hu : u ∈ Set.Icc 0 M) :
    |branchingMechanismSecant β α n u| ≤
      |β| + α * M + max (M / 2) 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n := by
  have hmin_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n :=
    setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ le_min (sq_nonneg y) hy.le
  rcases eq_or_lt_of_le hu.1 with rfl | hpos
  · rw [branchingMechanismSecant_zero, abs_neg]
    linarith [mul_nonneg hα hu.2,
      mul_nonneg (le_trans zero_le_one (le_max_right (M / 2) 1)) hmin_nn]
  · rw [branchingMechanismSecant_of_pos β α n hpos, branchingMechanism_of_nonneg β α n hpos.le]
    have hsplit :
        (-β * u + α * u ^ 2 + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y ∂n) / u =
          -β + α * u + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y / u ∂n := by
      rw [integral_div]
      have hne : u ≠ 0 := hpos.ne'
      field_simp [hne]
    rw [hsplit]
    have hint_div : IntegrableOn (fun y : ℝ ↦ branchingJumpIntegrand u y / u) (Set.Ioi 0) n :=
      (integrableOn_branchingJumpIntegrand hn hpos.le).div_const u
    have hint_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y / u ∂n :=
      setIntegral_nonneg measurableSet_Ioi fun y _ ↦
        div_nonneg (branchingJumpIntegrand_nonneg u y) hpos.le
    have hint_le :
        ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y / u ∂n ≤
          max (M / 2) 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_div (hn.integrableOn_min_sq_id.const_mul (max (M / 2) 1))
        measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have hmax_le : max ((1 / 2) * u) 1 ≤ max (M / 2) 1 := max_le_max (by linarith [hu.2]) le_rfl
      exact (branchingJumpIntegrand_div_le_min hpos hy.le).trans
        (mul_le_mul_of_nonneg_right hmax_le (le_min (sq_nonneg y) hy.le))
    have hαuM : α * u ≤ α * M := mul_le_mul_of_nonneg_left hu.2 hα
    calc
      |-β + α * u + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y / u ∂n|
          ≤ |-β + α * u| + |∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y / u ∂n| :=
        abs_add_le _ _
      _ ≤ (|-β| + |α * u|) + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y / u ∂n := by
        rw [abs_of_nonneg hint_nn]
        exact add_le_add (abs_add_le _ _) le_rfl
      _ = |β| + α * u + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y / u ∂n := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg hα hpos.le)]
      _ ≤ |β| + α * M + max (M / 2) 1 * ∫ y in Set.Ioi (0 : ℝ), min (y ^ 2) y ∂n := by
        linarith

/-- Borel measurability of `ProbabilityTheory.branchingMechanismSecant` for any branching Lévy
measure $n$. -/
theorem measurable_branchingMechanismSecant (β α : ℝ) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) :
    Measurable (branchingMechanismSecant β α n) := by
  have hfun : branchingMechanismSecant β α n =
      fun u : ℝ ↦ if u ∈ Set.Ioi (0 : ℝ) then branchingMechanism β α n u / u else -β :=
    funext fun _ ↦ rfl
  rw [hfun]
  exact Measurable.ite measurableSet_Ioi
    ((measurable_branchingMechanism β α hn).div measurable_id) measurable_const

/-- Right-hand limit of the secant slope along $(0, \infty)$:
$\lim_{u \to 0^+} \psi(u)/u = -\beta$ for any $\beta, \alpha \in \mathbb{R}$ and any branching
Lévy measure $n$. -/
theorem tendsto_branchingMechanismSecant_nhdsGT_zero (β α : ℝ) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) :
    Tendsto (branchingMechanismSecant β α n) (𝓝[>] 0) (𝓝 (-β)) := by
  have hjump_lim :
      Tendsto (fun u : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y / u ∂n)
        (𝓝[>] 0) (𝓝 0) := by
    have hmeas : ∀ᶠ u : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable (fun y : ℝ ↦ branchingJumpIntegrand u y / u)
          (n.restrict (Set.Ioi 0)) :=
      Filter.Eventually.of_forall fun u ↦
        ((continuous_branchingJumpIntegrand_right u).div_const u).aestronglyMeasurable
    have hbound : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᵐ y ∂(n.restrict (Set.Ioi 0)),
        ‖branchingJumpIntegrand u y / u‖ ≤ min (y ^ 2) y := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u ⟨hu0, hu1⟩
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [Real.norm_of_nonneg (div_nonneg (branchingJumpIntegrand_nonneg u y) hu0.le)]
      calc
        branchingJumpIntegrand u y / u ≤ max ((1 / 2) * u) 1 * min (y ^ 2) y :=
          branchingJumpIntegrand_div_le_min hu0 hy.le
        _ = 1 * min (y ^ 2) y := by rw [max_eq_right (by linarith)]
        _ = min (y ^ 2) y := one_mul _
    have hpt : ∀ᵐ y ∂(n.restrict (Set.Ioi 0)),
        Tendsto (fun u : ℝ ↦ branchingJumpIntegrand u y / u) (𝓝[>] 0) (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have hupper : Tendsto (fun u : ℝ ↦ (1 / 2) * u * y ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun u : ℝ ↦ (1 / 2) * u * y ^ 2) := by fun_prop
        simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        exact div_nonneg (branchingJumpIntegrand_nonneg u y) hu.le
      · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        rw [div_le_iff₀ hu]
        calc
          branchingJumpIntegrand u y ≤ (1 / 2) * u ^ 2 * y ^ 2 :=
            branchingJumpIntegrand_le_half_sq hu.le hy.le
          _ = (1 / 2) * u * y ^ 2 * u := by ring
    simpa using tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ min (y ^ 2) y) hmeas hbound hn.integrableOn_min_sq_id hpt
  have hlin : Tendsto (fun u : ℝ ↦ -β + α * u) (𝓝[>] 0) (𝓝 (-β)) := by
    have hcont : Continuous (fun u : ℝ ↦ -β + α * u) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto
      (fun u : ℝ ↦ (-β + α * u) + ∫ y in Set.Ioi (0 : ℝ), branchingJumpIntegrand u y / u ∂n)
      (𝓝[>] 0) (𝓝 (-β)) := by
    simpa using hlin.add hjump_lim
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [branchingMechanismSecant_of_pos β α n hu, branchingMechanism_of_nonneg β α n hu.le,
    integral_div]
  have hne : u ≠ 0 := hu.ne'
  field_simp [hne]

/-- Right continuity of `ProbabilityTheory.branchingMechanismSecant` at $0$ within $[0, \infty)$:
for every $\beta, \alpha \in \mathbb{R}$ and branching Lévy measure $n$,
$\lim_{u \to 0,\, u \ge 0} k(u) = -\beta$. -/
theorem tendsto_branchingMechanismSecant_nhdsWithin_zero (β α : ℝ) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) :
    Tendsto (branchingMechanismSecant β α n) (𝓝[≥] 0) (𝓝 (-β)) := by
  have hIci : Set.Ici (0 : ℝ) = insert (0 : ℝ) (Set.Ioi 0) := by
    ext u; simp [le_iff_eq_or_lt, eq_comm]
  rw [hIci, nhdsWithin_insert, tendsto_sup]
  refine ⟨?_, tendsto_branchingMechanismSecant_nhdsGT_zero β α hn⟩
  simpa only [branchingMechanismSecant_zero] using
    tendsto_pure_nhds (branchingMechanismSecant β α n) 0

/-- `ProbabilityTheory.branchingMechanismSecant` is continuous within $[0, \infty)$ at $0$. -/
theorem continuousWithinAt_branchingMechanismSecant_Ici_zero (β α : ℝ) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) :
    ContinuousWithinAt (branchingMechanismSecant β α n) (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, branchingMechanismSecant_zero]
  exact tendsto_branchingMechanismSecant_nhdsWithin_zero β α hn

end SecantProperties

/-! ### Log-moment integrability helpers and witnesses under standard Lean axioms -/

section Witnesses

/-- For $\gamma > 0$, integrability of $y \mapsto y\,(\log y)^{2 + \gamma}$ on $[1, \infty)$ is
equivalent to integrability on $(1, \infty)$, since $\log 1 = 0$ and $2 + \gamma \ne 0$. -/
theorem integrableOn_mul_log_rpow_Ici_iff_Ioi {n : Measure ℝ} {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun y : ℝ ↦ y * (Real.log y) ^ (2 + γ)) (Set.Ici 1) n ↔
      IntegrableOn (fun y : ℝ ↦ y * (Real.log y) ^ (2 + γ)) (Set.Ioi 1) n := by
  refine integrableOn_Ici_iff_Ioi_of_apply_eq_zero ?_
  have hne : (2 + γ : ℝ) ≠ 0 := ne_of_gt (by linarith [hγ])
  simp [Real.zero_rpow hne]

/-- The zero measure on $\mathbb{R}$ is a branching Lévy measure. -/
theorem isBranchingLevyMeasure_zero : IsBranchingLevyMeasure 0 :=
  ⟨inferInstance, by rw [IntegrableOn, Measure.restrict_zero]; exact integrable_zero_measure⟩

/-- For every $b > 0$, Lebesgue measure restricted to $(0, b)$ is a branching Lévy measure. -/
theorem isBranchingLevyMeasure_restrict_Ioo (b : ℝ) (hb : 0 < b) :
    IsBranchingLevyMeasure (volume.restrict (Set.Ioo 0 b)) := by
  refine ⟨inferInstance, ?_⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 b)) := ⟨by simp⟩
  have hmeas : Continuous (fun y : ℝ ↦ min (y ^ 2) y) := (continuous_pow 2).min continuous_id
  refine (integrable_const b).mono hmeas.aestronglyMeasurable ?_
  rw [Measure.restrict_restrict measurableSet_Ioi]
  refine ae_restrict_of_forall_mem (measurableSet_Ioi.inter measurableSet_Ioo) ?_
  intro y ⟨hy0, _, hyb⟩
  rw [Real.norm_of_nonneg (le_min (sq_nonneg y) hy0.le), Real.norm_of_nonneg hb.le]
  exact (min_le_right _ _).trans hyb.le

/-- For every $b > 0$ and $\gamma > 0$, the restricted Lebesgue measure $\mathrm{Leb}|_{(0, b)}$
integrates $y \mapsto y\,(\log y)^{2 + \gamma}$ on $[1, \infty)$. -/
theorem integrableOn_mul_log_rpow_restrict_Ioo {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    IntegrableOn (fun y : ℝ ↦ y * (Real.log y) ^ (2 + γ)) (Set.Ici 1)
      (volume.restrict (Set.Ioo 0 b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 b)) := ⟨by simp⟩
  let C : ℝ := (b + 1) * (Real.log (b + 1)) ^ (2 + γ)
  have hlog_nn : 0 ≤ Real.log (b + 1) := Real.log_nonneg (by linarith [hb])
  have h2γ_nn : 0 ≤ 2 + γ := by linarith [hγ]
  have hC_nn : 0 ≤ C := mul_nonneg (by linarith [hb]) (Real.rpow_nonneg hlog_nn _)
  have hcont : ContinuousOn (fun y : ℝ ↦ y * (Real.log y) ^ (2 + γ)) (Set.Ici 1) := by
    refine continuousOn_id.mul ((Real.continuousOn_log.mono ?_).rpow_const fun _ _ ↦ Or.inr h2γ_nn)
    intro y (hy : 1 ≤ y)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  refine (integrable_const C).mono (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  rw [Measure.restrict_restrict measurableSet_Ici]
  refine ae_restrict_of_forall_mem (measurableSet_Ici.inter measurableSet_Ioo) ?_
  intro y ⟨(hy1 : 1 ≤ y), _, (hyb : y < b)⟩
  have hy_nn : 0 ≤ y * (Real.log y) ^ (2 + γ) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg hy1) _)
  rw [Real.norm_of_nonneg hy_nn, Real.norm_of_nonneg hC_nn]
  have hrpow_le : (Real.log y) ^ (2 + γ) ≤ (Real.log (b + 1)) ^ (2 + γ) :=
    Real.rpow_le_rpow (Real.log_nonneg hy1) (Real.log_le_log (by linarith) (by linarith)) h2γ_nn
  exact mul_le_mul (by linarith) hrpow_le (Real.rpow_nonneg (Real.log_nonneg hy1) _)
    (by linarith [hb])

/-- For every $b > 0$, Lebesgue measure restricted to $(0, b)$ is non-zero. -/
theorem restrict_Ioo_ne_zero {b : ℝ} (hb : 0 < b) :
    (volume.restrict (Set.Ioo 0 b)) ≠ 0 := by
  intro hzero
  have hval : (volume.restrict (Set.Ioo 0 b)) Set.univ = 0 := by simp [hzero]
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at hval
  exact (ENNReal.ofReal_pos.mpr hb).ne' hval

/-- Concrete non-zero witness: $\mathrm{Leb}|_{(0, 2)} \ne 0$. -/
theorem restrict_Ioo_zero_two_ne_zero :
    (volume.restrict (Set.Ioo (0 : ℝ) 2)) ≠ 0 :=
  restrict_Ioo_ne_zero zero_lt_two

/-- Sharpness witness: full Lebesgue measure on $\mathbb{R}$ is not a branching Lévy measure,
since $\int_{(1, \infty)} y\,\mathrm{d}y = \infty$. -/
theorem not_isBranchingLevyMeasure_volume : ¬ IsBranchingLevyMeasure volume := by
  intro h
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 1) volume := by
    refine h.integrableOn_id_Ioi_one.mono' aestronglyMeasurable_const ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
    simpa using hy.le
  rw [integrableOn_const_iff] at hconst
  rcases hconst with hzero | hlt
  · norm_num at hzero
  · rw [Real.volume_Ioi] at hlt
    exact lt_irrefl ⊤ hlt

end Witnesses

end ProbabilityTheory
