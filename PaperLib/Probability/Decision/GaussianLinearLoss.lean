module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Convex.Deriv
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Shifted Gaussian Linear-Loss Envelope and Optimal Threshold

This module develops the one-dimensional shifted Gaussian linear-loss optimization problem
$$L(a) = \sup_{u \in \mathbb{R}} u\,Q(u - a) = \sup_{u \ge 0} u\,Q(u - a)$$
for $a \in \mathbb{R}$, where $Q(x) = (2\pi)^{-1/2} \int_x^\infty e^{-t^2 / 2}\,\mathrm{d}t$ is
`ProbabilityTheory.gaussianQ`.

For every shift $a \in \mathbb{R}$, the objective $u \mapsto u\,Q(u - a)$ admits a unique global
maximizer $t^*(a) = \mathrm{gaussianLinearLossArgmax}(a) > 0$ on both $\mathbb{R}$ and
$[0, \infty)$, characterized by the Mills-ratio fixed-point equation $R(t^*(a) - a) = t^*(a)$
where $R(x) = Q(x) / \phi(x)$ is `ProbabilityTheory.millsRatio`. The threshold $t^*$ is $C^1$
and strictly increasing with $0 < (t^*)'(a) < 1$, while the standardized offset $t^*(a) - a$ is
strictly decreasing. By the envelope theorem, $L(a)$ is $C^1$, strictly increasing, and strictly
convex on $\mathbb{R}$ with $L'(a) = Q(t^*(a) - a) \in (0, 1)$, satisfies the two-sided linear and
radical envelopes $a/2 \le L(a) \le L(0) + a$ and $L(0)\sqrt{1 + a^2} \le L(a) \le \sqrt{1 + a^2}$
for $a \ge 0$, and has asymptotic unit slope $L(a) / a \to 1$ as $a \to +\infty$. We also define
the relative excess-loss ratio $\rho(a) = a / L(a) \in [0, 2]$ on $[0, \infty)$ (attaining $2$ at
$a = \sqrt{\pi / 2}$ and tending to $1$ as $a \to +\infty$) and establish certified rational
enclosures for $t^*(0)$, $L(0)$, $L(1)$, and $L(-1)$.

## Main declarations

- `ProbabilityTheory.existsUnique_millsRatio_sub_eq`,
  `ProbabilityTheory.existsUnique_millsRatio_sub_eq_self`,
  `ProbabilityTheory.gaussianLinearLossArgmax`,
  `ProbabilityTheory.millsRatio_gaussianLinearLossArgmax_sub`,
  `ProbabilityTheory.eq_gaussianLinearLossArgmax_of_millsRatio_sub_eq`,
  `ProbabilityTheory.millsRatio_sub_eq_iff_eq_gaussianLinearLossArgmax`: unique Mills-ratio
  root characterization of the optimal threshold $t^*(a)$.
- `ProbabilityTheory.gaussianLinearLossArgmax_pos`,
  `ProbabilityTheory.gaussianLinearLossArgmax_nonneg`,
  `ProbabilityTheory.gaussianLinearLossArgmax_zero_lt_one`,
  `ProbabilityTheory.strictAnti_gaussianLinearLossArgmax_sub`,
  `ProbabilityTheory.strictMono_neg_gaussianLinearLossArgmax_add`,
  `ProbabilityTheory.hasDerivAt_gaussianLinearLossArgmax`,
  `ProbabilityTheory.deriv_gaussianLinearLossArgmax`,
  `ProbabilityTheory.differentiable_gaussianLinearLossArgmax`,
  `ProbabilityTheory.continuous_gaussianLinearLossArgmax`,
  `ProbabilityTheory.strictMono_gaussianLinearLossArgmax`,
  `ProbabilityTheory.monotone_gaussianLinearLossArgmax`: positivity, derivative bounds in $(0, 1)$,
  continuity, and strict monotonicity of $t^*(a)$ and $-t^*(a) + a$.
- `ProbabilityTheory.gaussianLinearLoss`, `ProbabilityTheory.gaussianLinearLoss_def`,
  `ProbabilityTheory.gaussianLinearLoss_eq_sq_mul_gaussianPDFReal`,
  `ProbabilityTheory.gaussianLinearLoss_pos`,
  `ProbabilityTheory.mul_gaussianQ_le_gaussianLinearLoss`,
  `ProbabilityTheory.mul_gaussianQ_lt_gaussianLinearLoss`,
  `ProbabilityTheory.isGreatest_gaussianLinearLoss`,
  `ProbabilityTheory.isGreatest_gaussianLinearLoss_Ici`,
  `ProbabilityTheory.gaussianLinearLoss_eq_sSup`,
  `ProbabilityTheory.gaussianLinearLoss_eq_sSup_Ici`: value function $L(a)$ and unique global
  maximality on $\mathbb{R}$ and $[0, \infty)$.
- `ProbabilityTheory.hasDerivAt_gaussianLinearLoss`, `ProbabilityTheory.deriv_gaussianLinearLoss`,
  `ProbabilityTheory.differentiable_gaussianLinearLoss`,
  `ProbabilityTheory.continuous_gaussianLinearLoss`,
  `ProbabilityTheory.strictMono_gaussianLinearLoss`,
  `ProbabilityTheory.monotone_gaussianLinearLoss`,
  `ProbabilityTheory.strictConvexOn_gaussianLinearLoss`,
  `ProbabilityTheory.convexOn_gaussianLinearLoss`: envelope derivative, strict monotonicity, and
  strict convexity of $L(a)$.
- `ProbabilityTheory.linear_le_gaussianLinearLoss`,
  `ProbabilityTheory.half_mul_le_gaussianLinearLoss`,
  `ProbabilityTheory.gaussianLinearLoss_le_zero_add`,
  `ProbabilityTheory.gaussianLinearLoss_zero_mul_sqrt_le`,
  `ProbabilityTheory.gaussianLinearLoss_le_sqrt`,
  `ProbabilityTheory.tendsto_gaussianLinearLoss_div_atTop`: two-sided linear and radical envelopes
  for $a \ge 0$ and asymptotic unit slope $L(a) / a \to 1$.
- `ProbabilityTheory.gaussianRelExcessLoss`, `ProbabilityTheory.gaussianRelExcessLoss_def`,
  `ProbabilityTheory.gaussianRelExcessLoss_zero`, `ProbabilityTheory.gaussianRelExcessLoss_nonneg`,
  `ProbabilityTheory.gaussianRelExcessLoss_le_two`,
  `ProbabilityTheory.gaussianRelExcessLoss_sqrt_pi_div_two`,
  `ProbabilityTheory.tendsto_gaussianRelExcessLoss_atTop`: relative excess-loss ratio $\rho(a) =
  a / L(a)$, sharp upper bound $2$, and limit $1$.
- `ProbabilityTheory.gaussianLinearLossArgmax_zero_gt`,
  `ProbabilityTheory.gaussianLinearLossArgmax_zero_lt`,
  `ProbabilityTheory.gaussianLinearLoss_zero_gt`,
  `ProbabilityTheory.four_mul_gaussianLinearLoss_zero_lt`,
  `ProbabilityTheory.gaussianLinearLoss_one_lt_one`,
  `ProbabilityTheory.not_gaussianLinearLoss_le_zero_add_neg_one`: certified rational enclosures
  and negative-axis sharpness witness.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Optimal Threshold and Mills-Ratio Root Equation -/

private def millsSubId (x : ℝ) : ℝ :=
  millsRatio x - x

private lemma hasDerivAt_millsSubId (x : ℝ) :
    HasDerivAt millsSubId (x * millsRatio x - 2) x := by
  refine ((hasDerivAt_millsRatio x).sub (hasDerivAt_id' x)).congr_deriv ?_
  ring

private lemma deriv_millsSubId_lt_neg_one (x : ℝ) :
    x * millsRatio x - 2 < -1 := by
  linarith [mul_millsRatio_lt_one x]

private lemma strictAnti_millsSubId : StrictAnti millsSubId := by
  have hmono : StrictMono (fun x ↦ -millsSubId x) :=
    strictMono_of_hasDerivAt_pos (fun x ↦ (hasDerivAt_millsSubId x).fun_neg) fun x ↦ by
      linarith [deriv_millsSubId_lt_neg_one x]
  intro x y hxy
  exact neg_lt_neg_iff.mp (hmono hxy)

private lemma continuous_millsSubId : Continuous millsSubId :=
  continuous_millsRatio.sub continuous_id

/-- For every real shift $a \in \mathbb{R}$, the equation $R(x) - x = a$ admits a unique real
solution $x \in \mathbb{R}$, where $R$ is `ProbabilityTheory.millsRatio`. -/
theorem existsUnique_millsRatio_sub_eq (a : ℝ) :
    ∃! x : ℝ, millsRatio x - x = a := by
  have habs_nn : 0 ≤ |a| := abs_nonneg a
  have hLU : -|a| - 1 ≤ |a| + 1 := by linarith
  have hU_ge_one : (1 : ℝ) ≤ |a| + 1 := by linarith
  have hRU_lt_one : millsRatio (|a| + 1) < 1 := by
    have hmul : 1 * millsRatio (|a| + 1) ≤ (|a| + 1) * millsRatio (|a| + 1) :=
      mul_le_mul_of_nonneg_right hU_ge_one (millsRatio_nonneg (|a| + 1))
    linarith [mul_millsRatio_lt_one (|a| + 1)]
  have hU_lt : millsSubId (|a| + 1) < a := by
    dsimp only [millsSubId]
    linarith [neg_abs_le a]
  have hL_gt : a < millsSubId (-|a| - 1) := by
    dsimp only [millsSubId]
    linarith [millsRatio_pos (-|a| - 1), le_abs_self a]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hLU continuous_millsSubId.continuousOn
    ⟨hU_lt.le, hL_gt.le⟩
  exact ⟨x, hx, fun y hy ↦ strictAnti_millsSubId.injective (hy.trans hx.symm)⟩

/-- For every real shift $a \in \mathbb{R}$, there exists a unique threshold $t \in \mathbb{R}$
solving the Mills-ratio fixed-point equation $R(t - a) = t$. -/
theorem existsUnique_millsRatio_sub_eq_self (a : ℝ) :
    ∃! t : ℝ, millsRatio (t - a) = t := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_millsRatio_sub_eq a
  refine ⟨x + a, ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [add_sub_cancel_right]
    linarith
  · have htx : t - a = x := huniq (t - a) (by linarith)
    linarith

/-- The optimal threshold $t^*(a)$ maximizing $u \mapsto u\,Q(u - a)$, defined as the unique
solution to the Mills-ratio fixed-point equation $R(t - a) = t$. -/
def gaussianLinearLossArgmax (a : ℝ) : ℝ :=
  Classical.choose (existsUnique_millsRatio_sub_eq a).exists + a

private lemma millsSubId_argmax_sub (a : ℝ) :
    millsSubId (gaussianLinearLossArgmax a - a) = a := by
  have heq : gaussianLinearLossArgmax a - a =
      Classical.choose (existsUnique_millsRatio_sub_eq a).exists :=
    add_sub_cancel_right _ a
  rw [heq]
  exact Classical.choose_spec (existsUnique_millsRatio_sub_eq a).exists

/-- The optimal threshold $t^*(a) = \mathrm{gaussianLinearLossArgmax}(a)$ satisfies
$R(t^*(a) - a) = t^*(a)$. -/
theorem millsRatio_gaussianLinearLossArgmax_sub (a : ℝ) :
    millsRatio (gaussianLinearLossArgmax a - a) = gaussianLinearLossArgmax a := by
  have h := millsSubId_argmax_sub a
  dsimp only [millsSubId] at h
  linarith

/-- Any root $t \in \mathbb{R}$ of $R(t - a) = t$ equals `gaussianLinearLossArgmax a`. -/
theorem eq_gaussianLinearLossArgmax_of_millsRatio_sub_eq {a t : ℝ}
    (ht : millsRatio (t - a) = t) :
    t = gaussianLinearLossArgmax a :=
  (existsUnique_millsRatio_sub_eq_self a).unique ht (millsRatio_gaussianLinearLossArgmax_sub a)

/-- Equivalence characterizing `gaussianLinearLossArgmax a` as the unique root of
$R(t - a) = t$. -/
theorem millsRatio_sub_eq_iff_eq_gaussianLinearLossArgmax (a t : ℝ) :
    millsRatio (t - a) = t ↔ t = gaussianLinearLossArgmax a :=
  ⟨eq_gaussianLinearLossArgmax_of_millsRatio_sub_eq,
    fun h ↦ h ▸ millsRatio_gaussianLinearLossArgmax_sub a⟩

/-- The optimal threshold `gaussianLinearLossArgmax a` is strictly positive for every
$a \in \mathbb{R}$. -/
theorem gaussianLinearLossArgmax_pos (a : ℝ) :
    0 < gaussianLinearLossArgmax a := by
  rw [← millsRatio_gaussianLinearLossArgmax_sub a]
  exact millsRatio_pos (gaussianLinearLossArgmax a - a)

/-- The optimal threshold `gaussianLinearLossArgmax a` is nonnegative for every
$a \in \mathbb{R}$. -/
theorem gaussianLinearLossArgmax_nonneg (a : ℝ) :
    0 ≤ gaussianLinearLossArgmax a :=
  (gaussianLinearLossArgmax_pos a).le

/-- At $a = 0$, the optimal threshold satisfies $t^*(0) < 1$. -/
theorem gaussianLinearLossArgmax_zero_lt_one :
    gaussianLinearLossArgmax 0 < 1 := by
  by_contra! hle
  have h1 : millsSubId 1 < 0 := by
    dsimp only [millsSubId]
    have hm := mul_millsRatio_lt_one 1
    linarith
  have h0 : millsSubId (gaussianLinearLossArgmax 0) = 0 := by
    simpa only [sub_zero] using millsSubId_argmax_sub 0
  have hant : millsSubId (gaussianLinearLossArgmax 0) ≤ millsSubId 1 :=
    strictAnti_millsSubId.antitone hle
  linarith

/-- The standardized threshold offset $a \mapsto t^*(a) - a$ is strictly decreasing on
$\mathbb{R}$. -/
theorem strictAnti_gaussianLinearLossArgmax_sub :
    StrictAnti (fun a : ℝ ↦ gaussianLinearLossArgmax a - a) := by
  intro a b hab
  by_contra! hle
  have hant : millsSubId (gaussianLinearLossArgmax b - b) ≤
      millsSubId (gaussianLinearLossArgmax a - a) :=
    strictAnti_millsSubId.antitone hle
  rw [millsSubId_argmax_sub b, millsSubId_argmax_sub a] at hant
  linarith

/-- The negated standardized offset $a \mapsto -t^*(a) + a$ is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_neg_gaussianLinearLossArgmax_add :
    StrictMono (fun a : ℝ ↦ -gaussianLinearLossArgmax a + a) := by
  intro a b hab
  have h := strictAnti_gaussianLinearLossArgmax_sub hab
  linarith

/-- Continuity of the standardized threshold offset $a \mapsto t^*(a) - a$ on $\mathbb{R}$. -/
theorem continuous_gaussianLinearLossArgmax_sub :
    Continuous (fun a : ℝ ↦ gaussianLinearLossArgmax a - a) := by
  have hsurj : Function.Surjective (fun a : ℝ ↦ -gaussianLinearLossArgmax a + a) := by
    intro y
    refine ⟨millsSubId (-y), ?_⟩
    have hroot : millsSubId (gaussianLinearLossArgmax (millsSubId (-y)) - millsSubId (-y)) =
        millsSubId (-y) :=
      millsSubId_argmax_sub (millsSubId (-y))
    have heq := strictAnti_millsSubId.injective hroot
    linarith
  have hcont : Continuous (fun a : ℝ ↦ -gaussianLinearLossArgmax a + a) :=
    strictMono_neg_gaussianLinearLossArgmax_add.monotone.continuous_of_surjective hsurj
  exact hcont.neg.congr fun a ↦ by simp only [Pi.neg_apply]; ring

/-- Continuity of `gaussianLinearLossArgmax` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_gaussianLinearLossArgmax :
    Continuous gaussianLinearLossArgmax :=
  (continuous_gaussianLinearLossArgmax_sub.add continuous_id).congr fun a ↦ sub_add_cancel _ a

/-- Derivative of the standardized offset $a \mapsto t^*(a) - a$ on $\mathbb{R}$. -/
theorem hasDerivAt_gaussianLinearLossArgmax_sub (a : ℝ) :
    HasDerivAt (fun b : ℝ ↦ gaussianLinearLossArgmax b - b)
      (((gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2)⁻¹) a := by
  set x : ℝ → ℝ := fun b ↦ gaussianLinearLossArgmax b - b
  have hcont : ContinuousAt x a := continuous_gaussianLinearLossArgmax_sub.continuousAt
  have hfd : HasDerivAt millsSubId (x a * millsRatio (x a) - 2) (x a) :=
    hasDerivAt_millsSubId (x a)
  have hne : x a * millsRatio (x a) - 2 ≠ 0 := by
    linarith [deriv_millsSubId_lt_neg_one (x a)]
  have hfg : ∀ᶠ b in 𝓝 a, millsSubId (x b) = b :=
    Filter.Eventually.of_forall millsSubId_argmax_sub
  have hinv := HasDerivAt.of_local_left_inverse hcont hfd hne hfg
  have hmr : millsRatio (x a) = gaussianLinearLossArgmax a :=
    millsRatio_gaussianLinearLossArgmax_sub a
  simpa only [x, hmr] using hinv

/-- Derivative formula for `gaussianLinearLossArgmax` at any $a \in \mathbb{R}$. -/
theorem hasDerivAt_gaussianLinearLossArgmax (a : ℝ) :
    HasDerivAt gaussianLinearLossArgmax
      (((gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2)⁻¹ + 1) a := by
  refine ((hasDerivAt_gaussianLinearLossArgmax_sub a).add (hasDerivAt_id' a)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun b ↦ (sub_add_cancel (gaussianLinearLossArgmax b) b).symm)

/-- Pointwise `deriv` formula for `gaussianLinearLossArgmax`. -/
@[simp]
theorem deriv_gaussianLinearLossArgmax (a : ℝ) :
    deriv gaussianLinearLossArgmax a =
      ((gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2)⁻¹ + 1 :=
  (hasDerivAt_gaussianLinearLossArgmax a).deriv

private lemma argmax_sub_mul_argmax_sub_two_lt_neg_one (a : ℝ) :
    (gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2 < -1 := by
  have hmr : (gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2 =
      (gaussianLinearLossArgmax a - a) * millsRatio (gaussianLinearLossArgmax a - a) - 2 := by
    rw [millsRatio_gaussianLinearLossArgmax_sub a]
  rw [hmr]
  exact deriv_millsSubId_lt_neg_one (gaussianLinearLossArgmax a - a)

/-- Strict positivity of `deriv gaussianLinearLossArgmax` at every $a \in \mathbb{R}$. -/
theorem deriv_gaussianLinearLossArgmax_pos (a : ℝ) :
    0 < ((gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2)⁻¹ + 1 := by
  set z : ℝ := (gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2
  have hz_lt : z < -1 := argmax_sub_mul_argmax_sub_two_lt_neg_one a
  have hz_neg : z < 0 := by linarith
  have h1z_neg : 1 + z < 0 := by linarith
  have heq : z⁻¹ + 1 = (1 + z) / z := by
    field_simp [hz_neg.ne]
  rw [heq]
  exact div_pos_of_neg_of_neg h1z_neg hz_neg

/-- Strict upper bound $(t^*)'(a) < 1$ on the derivative of `gaussianLinearLossArgmax`. -/
theorem deriv_gaussianLinearLossArgmax_lt_one (a : ℝ) :
    ((gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2)⁻¹ + 1 < 1 := by
  set z : ℝ := (gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2
  have hz_lt : z < -1 := argmax_sub_mul_argmax_sub_two_lt_neg_one a
  have hinv_neg : z⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  linarith

/-- Differentiability of `gaussianLinearLossArgmax` on $\mathbb{R}$. -/
theorem differentiable_gaussianLinearLossArgmax :
    Differentiable ℝ gaussianLinearLossArgmax :=
  fun a ↦ (hasDerivAt_gaussianLinearLossArgmax a).differentiableAt

/-- Strict monotonicity of `gaussianLinearLossArgmax` on $\mathbb{R}$. -/
theorem strictMono_gaussianLinearLossArgmax :
    StrictMono gaussianLinearLossArgmax :=
  strictMono_of_hasDerivAt_pos hasDerivAt_gaussianLinearLossArgmax
    deriv_gaussianLinearLossArgmax_pos

/-- Monotonicity of `gaussianLinearLossArgmax` on $\mathbb{R}$. -/
theorem monotone_gaussianLinearLossArgmax :
    Monotone gaussianLinearLossArgmax :=
  strictMono_gaussianLinearLossArgmax.monotone

/-! ### Shifted Gaussian Linear-Loss Value Function and Global Optimality -/

/-- The shifted Gaussian linear-loss envelope $L(a) = \sup_{u \in \mathbb{R}} u\,Q(u - a)$,
evaluated at the optimal threshold $t^*(a) = \mathrm{gaussianLinearLossArgmax}(a)$. -/
def gaussianLinearLoss (a : ℝ) : ℝ :=
  gaussianLinearLossArgmax a * gaussianQ (gaussianLinearLossArgmax a - a)

/-- Defining formula for `ProbabilityTheory.gaussianLinearLoss`. -/
theorem gaussianLinearLoss_def (a : ℝ) :
    gaussianLinearLoss a =
      gaussianLinearLossArgmax a * gaussianQ (gaussianLinearLossArgmax a - a) := by
  rfl

/-- Density-squared representation $L(a) = t^*(a)^2 \phi(t^*(a) - a)$ of the shifted Gaussian
linear-loss envelope. -/
theorem gaussianLinearLoss_eq_sq_mul_gaussianPDFReal (a : ℝ) :
    gaussianLinearLoss a =
      gaussianLinearLossArgmax a ^ 2 * gaussianPDFReal 0 1 (gaussianLinearLossArgmax a - a) := by
  rw [gaussianLinearLoss_def, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    millsRatio_gaussianLinearLossArgmax_sub]
  ring

/-- The shifted Gaussian linear-loss envelope $L(a)$ is strictly positive for every
$a \in \mathbb{R}$. -/
theorem gaussianLinearLoss_pos (a : ℝ) :
    0 < gaussianLinearLoss a :=
  mul_pos (gaussianLinearLossArgmax_pos a) (gaussianQ_pos _)

/-- The shifted Gaussian linear-loss envelope $L(a)$ is nonnegative for every
$a \in \mathbb{R}$. -/
theorem gaussianLinearLoss_nonneg (a : ℝ) :
    0 ≤ gaussianLinearLoss a :=
  (gaussianLinearLoss_pos a).le

/-- The shifted Gaussian linear-loss envelope $L(a)$ is nonzero for every $a \in \mathbb{R}$. -/
theorem gaussianLinearLoss_ne_zero (a : ℝ) :
    gaussianLinearLoss a ≠ 0 :=
  (gaussianLinearLoss_pos a).ne'

private lemma hasDerivAt_shiftedLinearLoss (a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * gaussianQ (t - a))
      (gaussianPDFReal 0 1 (u - a) * (millsRatio (u - a) - u)) u := by
  have hQ : HasDerivAt (fun t : ℝ ↦ gaussianQ (t - a)) (-gaussianPDFReal 0 1 (u - a)) u := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_gaussianQ (u - a)).comp u ((hasDerivAt_id' u).sub_const a)
  refine ((hasDerivAt_id' u).mul hQ).congr_deriv ?_
  rw [one_mul, gaussianQ_eq_millsRatio_mul_gaussianPDFReal (u - a)]
  ring

private lemma strictMonoOn_shiftedLinearLoss_Iic (a : ℝ) :
    StrictMonoOn (fun t : ℝ ↦ t * gaussianQ (t - a)) (Set.Iic (gaussianLinearLossArgmax a)) := by
  have hcont : Continuous (fun t : ℝ ↦ t * gaussianQ (t - a)) :=
    continuous_id.mul (continuous_gaussianQ.comp (continuous_id.sub continuous_const))
  refine strictMonoOn_of_deriv_pos (convex_Iic _) hcont.continuousOn fun u hu ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at hu
  rw [(hasDerivAt_shiftedLinearLoss a u).deriv]
  have hφ : 0 < gaussianPDFReal 0 1 (u - a) := gaussianPDFReal_pos 0 1 (u - a) one_ne_zero
  have hlt := strictAnti_millsSubId (sub_lt_sub_right hu a)
  rw [millsSubId_argmax_sub a] at hlt
  dsimp only [millsSubId] at hlt
  exact mul_pos hφ (by linarith)

private lemma strictAntiOn_shiftedLinearLoss_Ici (a : ℝ) :
    StrictAntiOn (fun t : ℝ ↦ t * gaussianQ (t - a)) (Set.Ici (gaussianLinearLossArgmax a)) := by
  have hcont : Continuous (fun t : ℝ ↦ -(t * gaussianQ (t - a))) :=
    (continuous_id.mul (continuous_gaussianQ.comp (continuous_id.sub continuous_const))).neg
  have hmono : StrictMonoOn (fun t : ℝ ↦ -(t * gaussianQ (t - a)))
      (Set.Ici (gaussianLinearLossArgmax a)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    rw [((hasDerivAt_shiftedLinearLoss a u).fun_neg).deriv]
    have hφ : 0 < gaussianPDFReal 0 1 (u - a) := gaussianPDFReal_pos 0 1 (u - a) one_ne_zero
    have hlt := strictAnti_millsSubId (sub_lt_sub_right hu a)
    rw [millsSubId_argmax_sub a] at hlt
    dsimp only [millsSubId] at hlt
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hφ (by linarith))
  intro u hu v hv huv
  exact neg_lt_neg_iff.mp (hmono hu hv huv)

/-- Strict global optimality of `gaussianLinearLossArgmax a`: for every $u \ne t^*(a)$,
$u\,Q(u - a) < L(a)$. -/
theorem mul_gaussianQ_lt_gaussianLinearLoss {a u : ℝ} (hu : u ≠ gaussianLinearLossArgmax a) :
    u * gaussianQ (u - a) < gaussianLinearLoss a := by
  rw [gaussianLinearLoss_def]
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact strictMonoOn_shiftedLinearLoss_Iic a hlt.le le_rfl hlt
  · exact strictAntiOn_shiftedLinearLoss_Ici a le_rfl hgt.le hgt

/-- Global optimality upper bound: $u\,Q(u - a) \le L(a)$ for every $a, u \in \mathbb{R}$. -/
theorem mul_gaussianQ_le_gaussianLinearLoss (a u : ℝ) :
    u * gaussianQ (u - a) ≤ gaussianLinearLoss a := by
  rcases eq_or_ne u (gaussianLinearLossArgmax a) with rfl | hne
  · exact (gaussianLinearLoss_def a).ge
  · exact (mul_gaussianQ_lt_gaussianLinearLoss hne).le

/-- Uniqueness of the global maximizer: if $u\,Q(u - a) = L(a)$, then
$u = \mathrm{gaussianLinearLossArgmax}(a)$. -/
theorem eq_gaussianLinearLossArgmax_of_mul_gaussianQ_eq {a u : ℝ}
    (hu : u * gaussianQ (u - a) = gaussianLinearLoss a) :
    u = gaussianLinearLossArgmax a := by
  by_contra hne
  exact (mul_gaussianQ_lt_gaussianLinearLoss hne).ne hu

/-- `gaussianLinearLoss a` is the greatest element of `{u * gaussianQ (u - a) | u : ℝ}`. -/
theorem isGreatest_gaussianLinearLoss (a : ℝ) :
    IsGreatest (Set.range fun u : ℝ ↦ u * gaussianQ (u - a)) (gaussianLinearLoss a) :=
  ⟨⟨gaussianLinearLossArgmax a, (gaussianLinearLoss_def a).symm⟩,
    Set.forall_mem_range.mpr (mul_gaussianQ_le_gaussianLinearLoss a)⟩

/-- `gaussianLinearLoss a` is the greatest element of `{u * gaussianQ (u - a) | u ≥ 0}`. -/
theorem isGreatest_gaussianLinearLoss_Ici (a : ℝ) :
    IsGreatest ((fun u : ℝ ↦ u * gaussianQ (u - a)) '' Set.Ici 0) (gaussianLinearLoss a) :=
  ⟨⟨gaussianLinearLossArgmax a, gaussianLinearLossArgmax_nonneg a, (gaussianLinearLoss_def a).symm⟩,
    by rintro _ ⟨u, -, rfl⟩; exact mul_gaussianQ_le_gaussianLinearLoss a u⟩

/-- Supremum representation $L(a) = \sup_{u \in \mathbb{R}} u\,Q(u - a)$. -/
theorem gaussianLinearLoss_eq_sSup (a : ℝ) :
    gaussianLinearLoss a = sSup (Set.range fun u : ℝ ↦ u * gaussianQ (u - a)) :=
  (isGreatest_gaussianLinearLoss a).csSup_eq.symm

/-- Nonnegative-threshold supremum representation $L(a) = \sup_{u \ge 0} u\,Q(u - a)$. -/
theorem gaussianLinearLoss_eq_sSup_Ici (a : ℝ) :
    gaussianLinearLoss a = sSup ((fun u : ℝ ↦ u * gaussianQ (u - a)) '' Set.Ici 0) :=
  (isGreatest_gaussianLinearLoss_Ici a).csSup_eq.symm

/-! ### Derivative, Monotonicity, and Strict Convexity of the Linear-Loss Envelope -/

/-- Envelope derivative formula: $L'(a) = Q(t^*(a) - a)$ for every $a \in \mathbb{R}$. -/
theorem hasDerivAt_gaussianLinearLoss (a : ℝ) :
    HasDerivAt gaussianLinearLoss (gaussianQ (gaussianLinearLossArgmax a - a)) a := by
  have ht := hasDerivAt_gaussianLinearLossArgmax a
  have hx : HasDerivAt (fun b : ℝ ↦ gaussianLinearLossArgmax b - b)
      ((((gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2)⁻¹ + 1) - 1) a :=
    ht.sub (hasDerivAt_id' a)
  have hQ : HasDerivAt (fun b : ℝ ↦ gaussianQ (gaussianLinearLossArgmax b - b))
      (-gaussianPDFReal 0 1 (gaussianLinearLossArgmax a - a) *
        ((((gaussianLinearLossArgmax a - a) * gaussianLinearLossArgmax a - 2)⁻¹ + 1) - 1)) a :=
    HasDerivAt.comp (h := fun b : ℝ ↦ gaussianLinearLossArgmax b - b) a
      (hasDerivAt_gaussianQ (gaussianLinearLossArgmax a - a)) hx
  have hfun : (fun b : ℝ ↦
      gaussianLinearLossArgmax b * gaussianQ (gaussianLinearLossArgmax b - b)) =
      gaussianLinearLoss := by
    ext b
    exact (gaussianLinearLoss_def b).symm
  rw [← hfun]
  refine (ht.mul hQ).congr_deriv ?_
  have hQ_eq : gaussianQ (gaussianLinearLossArgmax a - a) =
      gaussianLinearLossArgmax a * gaussianPDFReal 0 1 (gaussianLinearLossArgmax a - a) := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, millsRatio_gaussianLinearLossArgmax_sub]
  rw [hQ_eq]
  ring

/-- Pointwise `deriv` formula for `ProbabilityTheory.gaussianLinearLoss`. -/
@[simp]
theorem deriv_gaussianLinearLoss (a : ℝ) :
    deriv gaussianLinearLoss a = gaussianQ (gaussianLinearLossArgmax a - a) :=
  (hasDerivAt_gaussianLinearLoss a).deriv

/-- Differentiability of `ProbabilityTheory.gaussianLinearLoss` on $\mathbb{R}$. -/
theorem differentiable_gaussianLinearLoss :
    Differentiable ℝ gaussianLinearLoss :=
  fun a ↦ (hasDerivAt_gaussianLinearLoss a).differentiableAt

/-- Continuity of `ProbabilityTheory.gaussianLinearLoss` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_gaussianLinearLoss :
    Continuous gaussianLinearLoss :=
  differentiable_gaussianLinearLoss.continuous

/-- Strict monotonicity of `ProbabilityTheory.gaussianLinearLoss` on $\mathbb{R}$. -/
theorem strictMono_gaussianLinearLoss :
    StrictMono gaussianLinearLoss :=
  strictMono_of_hasDerivAt_pos hasDerivAt_gaussianLinearLoss fun _ ↦ gaussianQ_pos _

/-- Monotonicity of `ProbabilityTheory.gaussianLinearLoss` on $\mathbb{R}$. -/
theorem monotone_gaussianLinearLoss :
    Monotone gaussianLinearLoss :=
  strictMono_gaussianLinearLoss.monotone

/-- Strict convexity of `ProbabilityTheory.gaussianLinearLoss` on $\mathbb{R}$. -/
theorem strictConvexOn_gaussianLinearLoss :
    StrictConvexOn ℝ Set.univ gaussianLinearLoss := by
  have hd_mono : StrictMono (deriv gaussianLinearLoss) := by
    intro a b hab
    simpa only [deriv_gaussianLinearLoss] using
      strictAnti_gaussianQ (strictAnti_gaussianLinearLossArgmax_sub hab)
  exact StrictMono.strictConvexOn_univ_of_deriv continuous_gaussianLinearLoss hd_mono

/-- Convexity of `ProbabilityTheory.gaussianLinearLoss` on $\mathbb{R}$. -/
theorem convexOn_gaussianLinearLoss :
    ConvexOn ℝ Set.univ gaussianLinearLoss :=
  strictConvexOn_gaussianLinearLoss.convexOn

/-- The excess-over-identity function $a \mapsto L(a) - a$ is strictly decreasing on
$\mathbb{R}$. -/
theorem strictAnti_gaussianLinearLoss_sub_id :
    StrictAnti (fun a : ℝ ↦ gaussianLinearLoss a - a) := by
  have hmono : StrictMono (fun a : ℝ ↦ -(gaussianLinearLoss a - a)) :=
    strictMono_of_hasDerivAt_pos
      (fun a ↦ ((hasDerivAt_gaussianLinearLoss a).sub (hasDerivAt_id' a)).fun_neg)
      fun _ ↦ neg_pos.mpr (sub_neg.mpr (gaussianQ_lt_one _))
  intro a b hab
  exact neg_lt_neg_iff.mp (hmono hab)

/-! ### Two-Sided Envelopes and Asymptotic Linear Slope -/

/-- Supporting affine lower bound $v\,Q(v) + Q(v)\,a \le L(a)$ for all $a, v \in \mathbb{R}$. -/
theorem linear_le_gaussianLinearLoss (a v : ℝ) :
    v * gaussianQ v + gaussianQ v * a ≤ gaussianLinearLoss a := by
  have h := mul_gaussianQ_le_gaussianLinearLoss a (v + a)
  rw [add_sub_cancel_right] at h
  linarith

/-- Linear lower bound $a / 2 \le L(a)$ for all $a \ge 0$. -/
theorem half_mul_le_gaussianLinearLoss {a : ℝ} (ha : 0 ≤ a) :
    a / 2 ≤ gaussianLinearLoss a := by
  have h := (isGreatest_gaussianLinearLoss_Ici a).2 ⟨a, ha, rfl⟩
  dsimp only at h
  rw [sub_self, gaussianQ_zero] at h
  linarith

/-- Linear upper bound $L(a) \le L(0) + a$ for all $a \ge 0$. -/
theorem gaussianLinearLoss_le_zero_add {a : ℝ} (ha : 0 ≤ a) :
    gaussianLinearLoss a ≤ gaussianLinearLoss 0 + a := by
  have h := strictAnti_gaussianLinearLoss_sub_id.antitone ha
  linarith

/-- Strict linear upper bound $L(a) < L(0) + a$ for all $a > 0$. -/
theorem gaussianLinearLoss_lt_zero_add {a : ℝ} (ha : 0 < a) :
    gaussianLinearLoss a < gaussianLinearLoss 0 + a := by
  have h := strictAnti_gaussianLinearLoss_sub_id ha
  linarith

/-- Radical lower bound $L(0)\sqrt{1 + a^2} \le L(a)$ for all $a \ge 0$. -/
theorem gaussianLinearLoss_zero_mul_sqrt_le {a : ℝ} (ha : 0 ≤ a) :
    gaussianLinearLoss 0 * Real.sqrt (1 + a ^ 2) ≤ gaussianLinearLoss a := by
  set t₀ : ℝ := gaussianLinearLossArgmax 0
  have ht₀_pos : 0 < t₀ := gaussianLinearLossArgmax_pos 0
  have ht₀_lt_one : t₀ < 1 := gaussianLinearLossArgmax_zero_lt_one
  have hsq : Real.sqrt (1 + a ^ 2) ≤ 1 + a / t₀ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have ht₀_sq : t₀ ^ 2 ≤ 1 := by nlinarith
    have ha_sq : a ^ 2 ≤ a ^ 2 / t₀ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos ht₀_pos)]
      nlinarith [sq_nonneg a]
    have h2a : 0 ≤ 2 * a / t₀ := by positivity
    calc
      1 + a ^ 2 ≤ 1 + 2 * a / t₀ + a ^ 2 / t₀ ^ 2 := by linarith
      _ = (1 + a / t₀) ^ 2 := by ring
  have hL0 : gaussianLinearLoss 0 = t₀ * gaussianQ t₀ := by
    rw [gaussianLinearLoss_def, sub_zero]
  have hlin : t₀ * gaussianQ t₀ + gaussianQ t₀ * a ≤ gaussianLinearLoss a :=
    linear_le_gaussianLinearLoss a t₀
  have hfac : gaussianLinearLoss 0 * (1 + a / t₀) = t₀ * gaussianQ t₀ + gaussianQ t₀ * a := by
    rw [hL0]
    field_simp [ht₀_pos.ne']
  calc
    gaussianLinearLoss 0 * Real.sqrt (1 + a ^ 2)
        ≤ gaussianLinearLoss 0 * (1 + a / t₀) :=
          mul_le_mul_of_nonneg_left hsq (gaussianLinearLoss_nonneg 0)
    _ = t₀ * gaussianQ t₀ + gaussianQ t₀ * a := hfac
    _ ≤ gaussianLinearLoss a := hlin

private lemma gaussianPDFReal_zero_one_eq (u : ℝ) :
    gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]

private lemma inv_sqrt_two_pi_lt_half :
    (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
  linarith [Real.inv_sqrt_two_pi_lt]

private lemma mul_gaussianQ_lt_half (u : ℝ) :
    u * gaussianQ u < 1 / 2 := by
  have hg := mul_gaussianQ_lt_gaussianPDFReal u
  have hexp : Real.exp (-u ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have hφ : gaussianPDFReal 0 1 u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [gaussianPDFReal_zero_one_eq]
    have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    nlinarith
  linarith [inv_sqrt_two_pi_lt_half]

/-- Radical upper bound $L(a) \le \sqrt{1 + a^2}$ for all $a \ge 0$. -/
theorem gaussianLinearLoss_le_sqrt {a : ℝ} (ha : 0 ≤ a) :
    gaussianLinearLoss a ≤ Real.sqrt (1 + a ^ 2) := by
  set t : ℝ := gaussianLinearLossArgmax a
  set u : ℝ := t - a
  have ht_pos : 0 < t := gaussianLinearLossArgmax_pos a
  rcases le_or_gt u 0 with hu | hu
  · have hta : t ≤ a := sub_nonpos.mp hu
    have hL : gaussianLinearLoss a ≤ t := by
      rw [gaussianLinearLoss_def]
      calc
        t * gaussianQ (t - a) ≤ t * 1 :=
          mul_le_mul_of_nonneg_left (gaussianQ_lt_one (t - a)).le ht_pos.le
        _ = t := mul_one t
    have ha_sqrt : a ≤ Real.sqrt (1 + a ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    exact hL.trans (hta.trans ha_sqrt)
  · have huQ : u * gaussianQ u < 1 / 2 := mul_gaussianQ_lt_half u
    have hQu : gaussianQ u < 1 / 2 := by
      rw [← gaussianQ_zero]
      exact strictAnti_gaussianQ hu
    have hL : gaussianLinearLoss a ≤ (1 + a) / 2 := by
      rw [gaussianLinearLoss_def]
      have ht_eq : t = u + a := by dsimp only [u]; ring
      change t * gaussianQ u ≤ (1 + a) / 2
      rw [ht_eq]
      have haQ : a * gaussianQ u ≤ a * (1 / 2) :=
        mul_le_mul_of_nonneg_left hQu.le ha
      linarith
    have hsqrt : (1 + a) / 2 ≤ Real.sqrt (1 + a ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (a - 1)]
    exact hL.trans hsqrt

private lemma tendsto_const_div_add_const (c d : ℝ) :
    Tendsto (fun a : ℝ ↦ c / a + d) atTop (𝓝 d) := by
  simpa only [zero_add, id_eq] using
    (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds (x := d))

/-- Asymptotic unit slope: $L(a) / a \to 1$ as $a \to +\infty$. -/
theorem tendsto_gaussianLinearLoss_div_atTop :
    Filter.Tendsto (fun a : ℝ ↦ gaussianLinearLoss a / a) Filter.atTop (nhds 1) := by
  rw [tendsto_order]
  refine ⟨fun l' hl' ↦ ?_, fun u' hu' ↦ ?_⟩
  · set m : ℝ := (l' + 1) / 2
    have hlm : l' < m := by dsimp only [m]; linarith
    have hm1 : m < 1 := by dsimp only [m]; linarith
    obtain ⟨v₀, hv₀⟩ := (tendsto_gaussianQ_atBot.eventually (Ioi_mem_nhds hm1)).exists
    have hlim_lb := tendsto_const_div_add_const (v₀ * gaussianQ v₀) (gaussianQ v₀)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim_lb.eventually (Ioi_mem_nhds (hlm.trans hv₀))] with a ha hlt
    have hdiv : (v₀ * gaussianQ v₀ + gaussianQ v₀ * a) / a ≤ gaussianLinearLoss a / a :=
      div_le_div_of_nonneg_right (linear_le_gaussianLinearLoss a v₀) ha.le
    have hsimp : (v₀ * gaussianQ v₀ + gaussianQ v₀ * a) / a =
        v₀ * gaussianQ v₀ / a + gaussianQ v₀ := by
      field_simp [ha.ne']
    linarith
  · have hlim_ub := tendsto_const_div_add_const (gaussianLinearLoss 0) 1
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim_ub.eventually (Iio_mem_nhds hu')] with a ha hlt
    have hdiv : gaussianLinearLoss a / a ≤ (gaussianLinearLoss 0 + a) / a :=
      div_le_div_of_nonneg_right (gaussianLinearLoss_le_zero_add ha.le) ha.le
    have hsimp : (gaussianLinearLoss 0 + a) / a = gaussianLinearLoss 0 / a + 1 := by
      field_simp [ha.ne']
    linarith

/-! ### Relative Excess-Loss Ratio -/

/-- The relative excess-loss ratio $\rho(a) = a / L(a)$. -/
def gaussianRelExcessLoss (a : ℝ) : ℝ :=
  a / gaussianLinearLoss a

/-- Defining quotient formula for `ProbabilityTheory.gaussianRelExcessLoss`. -/
theorem gaussianRelExcessLoss_def (a : ℝ) :
    gaussianRelExcessLoss a = a / gaussianLinearLoss a := by
  rfl

/-- At the origin $a = 0$, the relative excess-loss ratio vanishes. -/
@[simp, grind =]
theorem gaussianRelExcessLoss_zero :
    gaussianRelExcessLoss 0 = 0 := by
  rw [gaussianRelExcessLoss_def, zero_div]

/-- Nonnegativity of `gaussianRelExcessLoss a` for $a \ge 0$. -/
theorem gaussianRelExcessLoss_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ gaussianRelExcessLoss a :=
  div_nonneg ha (gaussianLinearLoss_nonneg a)

/-- Strict positivity of `gaussianRelExcessLoss a` for $a > 0$. -/
theorem gaussianRelExcessLoss_pos {a : ℝ} (ha : 0 < a) :
    0 < gaussianRelExcessLoss a :=
  div_pos ha (gaussianLinearLoss_pos a)

/-- Sharp global upper bound $\rho(a) \le 2$ for all $a \ge 0$. -/
theorem gaussianRelExcessLoss_le_two {a : ℝ} (ha : 0 ≤ a) :
    gaussianRelExcessLoss a ≤ 2 := by
  rw [gaussianRelExcessLoss_def, div_le_iff₀ (gaussianLinearLoss_pos a)]
  linarith [half_mul_le_gaussianLinearLoss ha]

/-- Exact evaluation $t^*(\sqrt{\pi / 2}) = \sqrt{\pi / 2}$ at the origin-Mills-ratio shift. -/
theorem gaussianLinearLossArgmax_sqrt_pi_div_two :
    gaussianLinearLossArgmax (Real.sqrt (Real.pi / 2)) = Real.sqrt (Real.pi / 2) := by
  symm
  refine eq_gaussianLinearLossArgmax_of_millsRatio_sub_eq ?_
  rw [sub_self, millsRatio_zero]

/-- Sharpness witness: $\rho(\sqrt{\pi / 2}) = 2$. -/
theorem gaussianRelExcessLoss_sqrt_pi_div_two :
    gaussianRelExcessLoss (Real.sqrt (Real.pi / 2)) = 2 := by
  have hs_pos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussianRelExcessLoss_def, gaussianLinearLoss_def,
    gaussianLinearLossArgmax_sqrt_pi_div_two, sub_self, gaussianQ_zero]
  field_simp [hs_pos.ne']

/-- Asymptotic unit limit $\rho(a) \to 1$ as $a \to +\infty$. -/
theorem tendsto_gaussianRelExcessLoss_atTop :
    Filter.Tendsto gaussianRelExcessLoss Filter.atTop (nhds 1) := by
  have hinv : Tendsto (fun a : ℝ ↦ (gaussianLinearLoss a / a)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
    tendsto_gaussianLinearLoss_div_atTop.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [gaussianRelExcessLoss_def, inv_div]

/-! ### Certified Numerical Enclosures and Sharpness Witnesses -/

private lemma sqrt_two_pi_mul_gaussianQ_sub_mul_gaussianPDFReal (x : ℝ) :
    Real.sqrt (2 * Real.pi) * (gaussianQ x - x * gaussianPDFReal 0 1 x) =
      Real.sqrt (2 * Real.pi) / 2 -
        ((∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) + x * Real.exp (-x ^ 2 / 2)) := by
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [mul_sub, gaussianQ_eq_half_sub_intervalIntegral x, gaussianPDFReal_zero_one_eq]
  field_simp [hsp.ne']
  ring

private lemma mul_gaussianPDFReal_lt_of_lt_sqrt_two_pi_div_two {x : ℝ}
    (hx : (∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) + x * Real.exp (-x ^ 2 / 2) <
      Real.sqrt (2 * Real.pi) / 2) :
    x * gaussianPDFReal 0 1 x < gaussianQ x := by
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpos : 0 < Real.sqrt (2 * Real.pi) * (gaussianQ x - x * gaussianPDFReal 0 1 x) := by
    rw [sqrt_two_pi_mul_gaussianQ_sub_mul_gaussianPDFReal x]
    linarith
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hsp).mp hpos)

private lemma gaussianQ_lt_of_sqrt_two_pi_div_two_lt {x : ℝ}
    (hx : Real.sqrt (2 * Real.pi) / 2 <
      (∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) + x * Real.exp (-x ^ 2 / 2)) :
    gaussianQ x < x * gaussianPDFReal 0 1 x := by
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpos : 0 < Real.sqrt (2 * Real.pi) * (x * gaussianPDFReal 0 1 x - gaussianQ x) := by
    have h := sqrt_two_pi_mul_gaussianQ_sub_mul_gaussianPDFReal x
    linarith
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hsp).mp hpos)

private lemma gaussianLinearLossArgmax_zero_gt_of_lt {x : ℝ}
    (hx : x * gaussianPDFReal 0 1 x < gaussianQ x) :
    x < gaussianLinearLossArgmax 0 := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hR : x < millsRatio x := by
    rw [millsRatio_def, lt_div_iff₀ hφ]
    exact hx
  have hf_pos : 0 < millsSubId x := sub_pos.mpr hR
  have hf_zero : millsSubId (gaussianLinearLossArgmax 0) = 0 := by
    simpa only [sub_zero] using millsSubId_argmax_sub 0
  by_contra! hle
  linarith [strictAnti_millsSubId.antitone hle]

private lemma gaussianLinearLossArgmax_zero_lt_of_gt {x : ℝ}
    (hx : gaussianQ x < x * gaussianPDFReal 0 1 x) :
    gaussianLinearLossArgmax 0 < x := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hR : millsRatio x < x := by
    rw [millsRatio_def, div_lt_iff₀ hφ]
    exact hx
  have hf_neg : millsSubId x < 0 := sub_neg.mpr hR
  have hf_zero : millsSubId (gaussianLinearLossArgmax 0) = 0 := by
    simpa only [sub_zero] using millsSubId_argmax_sub 0
  by_contra! hle
  linarith [strictAnti_millsSubId.antitone hle]

/-- Certified rational lower bound $3 / 4 < t^*(0)$. -/
theorem gaussianLinearLossArgmax_zero_gt :
    (3 / 4 : ℝ) < gaussianLinearLossArgmax 0 := by
  refine gaussianLinearLossArgmax_zero_gt_of_lt
    (mul_gaussianPDFReal_lt_of_lt_sqrt_two_pi_div_two ?_)
  have hint := Real.integral_lt_gaussianTailTaylorPoly_odd 2 (by norm_num : (0 : ℝ) < 3 / 4)
  have hexp := Real.exp_neg_lt_expNegTaylorPoly_odd 2
    (by norm_num : (0 : ℝ) < (3 / 4) ^ 2 / 2)
  have hsq : Real.exp (-(3 / 4 : ℝ) ^ 2 / 2) = Real.exp (-((3 / 4 : ℝ) ^ 2 / 2)) := by
    ring_nf
  have hpi := Real.sqrt_two_pi_gt
  simp only [Nat.reduceMul, Nat.reduceAdd, Real.gaussianTailTaylorPoly_succ,
    Real.gaussianTailTaylorPoly_zero, Real.expNegTaylorPoly_succ,
    Real.expNegTaylorPoly_zero] at hint hexp
  rw [hsq]
  linarith

/-- Certified rational upper bound $t^*(0) < 7519 / 10000$. -/
theorem gaussianLinearLossArgmax_zero_lt :
    gaussianLinearLossArgmax 0 < (7519 / 10000 : ℝ) := by
  refine gaussianLinearLossArgmax_zero_lt_of_gt (gaussianQ_lt_of_sqrt_two_pi_div_two_lt ?_)
  have hint := Real.gaussianTailTaylorPoly_even_lt_integral 3
    (by norm_num : (0 : ℝ) < 7519 / 10000)
  have hexp := Real.expNegTaylorPoly_even_lt_exp_neg 3
    (by norm_num : (0 : ℝ) < (7519 / 10000) ^ 2 / 2)
  have hsq : Real.exp (-(7519 / 10000 : ℝ) ^ 2 / 2) =
      Real.exp (-((7519 / 10000 : ℝ) ^ 2 / 2)) := by
    ring_nf
  have hpi := Real.sqrt_two_pi_lt
  simp only [Nat.reduceMul, Real.gaussianTailTaylorPoly_succ,
    Real.gaussianTailTaylorPoly_zero, Real.expNegTaylorPoly_succ,
    Real.expNegTaylorPoly_zero] at hint hexp
  rw [hsq]
  linarith

/-- Certified rational lower bound $3 / 20 < L(0)$. -/
theorem gaussianLinearLoss_zero_gt :
    (3 / 20 : ℝ) < gaussianLinearLoss 0 := by
  have hle : (3 / 4 : ℝ) * gaussianQ (3 / 4 - 0) ≤ gaussianLinearLoss 0 :=
    mul_gaussianQ_le_gaussianLinearLoss 0 (3 / 4)
  rw [sub_zero] at hle
  have hint := Real.integral_lt_gaussianTailTaylorPoly_odd 1 (by norm_num : (0 : ℝ) < 3 / 4)
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(3 / 4), Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ (Real.exp_pos _).le
  have hsp_lt := Real.inv_sqrt_two_pi_lt
  have hsp_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  simp only [Nat.reduceMul, Nat.reduceAdd, Real.gaussianTailTaylorPoly_succ,
    Real.gaussianTailTaylorPoly_zero] at hint
  have hQ_gt : (3 / 20 : ℝ) < (3 / 4) * gaussianQ (3 / 4) := by
    rw [gaussianQ_eq_half_sub_intervalIntegral (3 / 4)]
    nlinarith
  exact hQ_gt.trans_le hle

private lemma expNegTaylorPoly_four (t : ℝ) :
    Real.expNegTaylorPoly (2 * 2) t = 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
  simp only [Nat.reduceMul, Real.expNegTaylorPoly_succ,
    Real.expNegTaylorPoly_zero, Nat.factorial]
  norm_num
  ring

private lemma gaussianTailTaylorPoly_four (x : ℝ) :
    Real.gaussianTailTaylorPoly (2 * 2) x = x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 := by
  simp only [Nat.reduceMul, Real.gaussianTailTaylorPoly_succ,
    Real.gaussianTailTaylorPoly_zero, Nat.factorial]
  norm_num
  ring

/-- Certified rational upper bound $4\,L(0) < 17 / 25$ (i.e., $L(0) < 17 / 100$). -/
theorem four_mul_gaussianLinearLoss_zero_lt :
    4 * gaussianLinearLoss 0 < (17 / 25 : ℝ) := by
  set t₀ : ℝ := gaussianLinearLossArgmax 0
  have ht₀_gt : (3 / 4 : ℝ) < t₀ := gaussianLinearLossArgmax_zero_gt
  have ht₀_lt : t₀ < (7519 / 10000 : ℝ) := gaussianLinearLossArgmax_zero_lt
  set g : ℝ → ℝ := fun u ↦ u * gaussianQ u
  set g' : ℝ → ℝ := fun u ↦ gaussianQ u - u * gaussianPDFReal 0 1 u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦
    ((hasDerivAt_id' u).mul (hasDerivAt_gaussianQ u)).congr_deriv (by dsimp only [g']; ring)
  have hg_cont : ContinuousOn g (Set.Icc (3 / 4) t₀) :=
    (continuous_id.mul continuous_gaussianQ).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht₀_gt hg_cont
    (fun u _ ↦ hg_deriv u)
  have hg'_eq : ∀ u : ℝ, g' u = gaussianPDFReal 0 1 u * (millsRatio u - u) := fun u ↦ by
    dsimp only [g']
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal u]
    ring
  have hR_pos : 0 < millsRatio c - c := by
    have h0 : millsSubId t₀ = 0 := by simpa only [sub_zero] using millsSubId_argmax_sub 0
    have hlt := strictAnti_millsSubId hc.2
    dsimp only [millsSubId] at hlt h0
    linarith
  have hR_le : millsRatio c - c ≤ millsRatio (3 / 4) - 3 / 4 := by
    have hlt := strictAnti_millsSubId hc.1
    dsimp only [millsSubId] at hlt
    exact hlt.le
  have hφ_le : gaussianPDFReal 0 1 c ≤ gaussianPDFReal 0 1 (3 / 4) := by
    rw [gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_eq]
    have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hc.1])) hsp
  have hg'_c_le : g' c ≤ g' (3 / 4) := by
    rw [hg'_eq c, hg'_eq (3 / 4)]
    exact mul_le_mul hφ_le hR_le hR_pos.le (gaussianPDFReal_pos 0 1 (3 / 4) one_ne_zero).le
  have hg'_34_pos : 0 < g' (3 / 4) := by
    rw [hg'_eq (3 / 4)]
    exact mul_pos (gaussianPDFReal_pos 0 1 (3 / 4) one_ne_zero) (hR_pos.trans_le hR_le)
  have hsub_pos : 0 < t₀ - 3 / 4 := sub_pos.mpr ht₀_gt
  have hgt₀_le : g t₀ ≤ g (3 / 4) + (19 / 10000) * g' (3 / 4) := by
    have hdiff : g t₀ - g (3 / 4) = g' c * (t₀ - 3 / 4) := by
      rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
    nlinarith
  have hint := Real.gaussianTailTaylorPoly_even_lt_integral 2 (by norm_num : (0 : ℝ) < 3 / 4)
  have hexp := Real.expNegTaylorPoly_even_lt_exp_neg 2
    (by norm_num : (0 : ℝ) < (3 / 4) ^ 2 / 2)
  rw [gaussianTailTaylorPoly_four] at hint
  rw [expNegTaylorPoly_four] at hexp
  have hsp_gt := Real.inv_sqrt_two_pi_gt
  have hsp_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hQ_ub : gaussianQ (3 / 4) <
      1 / 2 - (0.3989422804 : ℝ) *
        ((3 / 4) - (3 / 4) ^ 3 / 6 + (3 / 4) ^ 5 / 40 - (3 / 4) ^ 7 / 336) := by
    rw [gaussianQ_eq_half_sub_intervalIntegral (3 / 4)]
    have hpoly_pos : 0 <
        ((3 / 4 : ℝ) - (3 / 4) ^ 3 / 6 + (3 / 4) ^ 5 / 40 - (3 / 4) ^ 7 / 336) := by
      norm_num
    nlinarith
  have hφ_lb :
      (0.3989422804 : ℝ) *
        (1 - ((3 / 4) ^ 2 / 2) + ((3 / 4) ^ 2 / 2) ^ 2 / 2 -
          ((3 / 4) ^ 2 / 2) ^ 3 / 6) <
      gaussianPDFReal 0 1 (3 / 4) := by
    rw [gaussianPDFReal_zero_one_eq,
      show -(3 / 4 : ℝ) ^ 2 / 2 = -((3 / 4 : ℝ) ^ 2 / 2) by ring_nf]
    have hpoly_pos : 0 <
        (1 - ((3 / 4 : ℝ) ^ 2 / 2) + ((3 / 4) ^ 2 / 2) ^ 2 / 2 -
          ((3 / 4) ^ 2 / 2) ^ 3 / 6) := by
      norm_num
    nlinarith
  have hL0_eq : gaussianLinearLoss 0 = g t₀ := by
    rw [gaussianLinearLoss_def, sub_zero]
  dsimp only [g, g'] at hgt₀_le
  rw [hL0_eq]
  nlinarith

/-- Certified bound $L(1) < 1$ at unit shift $a = 1$. -/
theorem gaussianLinearLoss_one_lt_one :
    gaussianLinearLoss 1 < 1 := by
  rw [gaussianLinearLoss_def]
  set v : ℝ := gaussianLinearLossArgmax 1 - 1
  have ht_eq : gaussianLinearLossArgmax 1 = v + 1 := by dsimp only [v]; ring
  rw [ht_eq]
  rcases le_or_gt v 0 with hv | hv
  · have hv1 : v + 1 ≤ 1 := by linarith
    calc
      (v + 1) * gaussianQ v ≤ 1 * gaussianQ v :=
        mul_le_mul_of_nonneg_right hv1 (gaussianQ_nonneg v)
      _ = gaussianQ v := one_mul _
      _ < 1 := gaussianQ_lt_one v
  · have hvQ : v * gaussianQ v < 1 / 2 := mul_gaussianQ_lt_half v
    have hQv : gaussianQ v < 1 / 2 := by
      rw [← gaussianQ_zero]
      exact strictAnti_gaussianQ hv
    linarith

/-- Negative-axis sharpness witness: the linear upper bound $L(a) \le L(0) + a$ fails at
$a = -1 < 0$. -/
theorem not_gaussianLinearLoss_le_zero_add_neg_one :
    ¬ gaussianLinearLoss (-1) ≤ gaussianLinearLoss 0 + (-1) := by
  rw [not_le]
  have h := strictAnti_gaussianLinearLoss_sub_id (by norm_num : (-1 : ℝ) < 0)
  linarith

end ProbabilityTheory

end
