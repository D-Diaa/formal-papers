module

public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Symmetric Power Lorenz Maps, Scale Conjugacy, and Power-Law Schwarzian Derivatives

This module develops the one-dimensional theory of odd-symmetric power-law Lorenz maps on
$\mathbb{R}$, both in the canonical splitting parameterization
$f_{\mu, \nu}(x) = (-\mu + |x|^\nu) \, \mathrm{sgn}(x)$ and in the boundary-normalized
parameterization $g_{\gamma, \nu}(x) = (1 - \gamma + \gamma |x|^\nu) \, \mathrm{sgn}(x)$ fixing
$\pm 1$. We establish odd symmetry under negation and iteration, the linear topological scale
conjugacy relating $g_{\gamma, \nu}$ to $f_{\mu, \nu}$ for $\gamma > 0$ and $\nu \ne 1$, unilateral
limits at the discontinuity $x = 0$, the exact continuity characterization $\gamma = 1$ (or
$\mu = 0$) for $\nu > 0$, the sharp forward-invariance criterion $0 \le \gamma \le 2$ on $[-1, 1]$,
branchwise smoothness and strict monotonicity on $(0, \infty)$ and $(-\infty, 0)$, and the closed
power-branch Schwarzian derivative formula
$$S(y \mapsto a + b y^\nu)(x) = -\frac{\nu^2 - 1}{2 x^2}$$
governing the dichotomy between negative Schwarzian in the contracting-saddle regime $\nu > 1$,
vanishing Schwarzian at the neutral exponent $\nu = 1$, and positive Schwarzian in the
expanding-saddle regime $0 < \nu < 1$.

## Main declarations

- `PaperLib.Dynamics.canonicalLorenzMap`, `PaperLib.Dynamics.scaledLorenzMap`,
  `PaperLib.Dynamics.lorenzScaleFactor`: canonical and boundary-normalized symmetric power Lorenz
  maps on $\mathbb{R}$ and the positive linear conjugacy scale factor $\gamma^{1 / (\nu - 1)}$.
- `PaperLib.Dynamics.semiconj_scaledLorenzMap_canonicalLorenzMap`: linear semiconjugacy from
  `scaledLorenzMap γ ν` to `canonicalLorenzMap ((γ - 1) * lorenzScaleFactor γ ν) ν` via
  multiplication by `lorenzScaleFactor γ ν` for $0 < \gamma$ and $\nu \ne 1$.
- `PaperLib.Dynamics.tendsto_canonicalLorenzMap_nhdsGT_zero`,
  `PaperLib.Dynamics.tendsto_canonicalLorenzMap_nhdsLT_zero`,
  `PaperLib.Dynamics.tendsto_scaledLorenzMap_nhdsGT_zero`,
  `PaperLib.Dynamics.tendsto_scaledLorenzMap_nhdsLT_zero`,
  `PaperLib.Dynamics.continuous_scaledLorenzMap_one`,
  `PaperLib.Dynamics.continuous_scaledLorenzMap_iff`,
  `PaperLib.Dynamics.mapsTo_scaledLorenzMap_Icc`,
  `PaperLib.Dynamics.mapsTo_scaledLorenzMap_Icc_iff`: unilateral zero limits, branch and global
  continuity, and sharp invariance of $[-1, 1]$.
- `PaperLib.Dynamics.hasDerivAt_scaledLorenzMap_of_pos`,
  `PaperLib.Dynamics.hasDerivAt_scaledLorenzMap_of_neg`,
  `PaperLib.Dynamics.contDiffOn_scaledLorenzMap_Ioi`,
  `PaperLib.Dynamics.contDiffOn_scaledLorenzMap_Iio`,
  `PaperLib.Dynamics.strictMonoOn_scaledLorenzMap_Ioi`,
  `PaperLib.Dynamics.strictMonoOn_scaledLorenzMap_Iio`: branch derivatives, arbitrary-order
  smoothness, and strict monotonicity on $(0, \infty)$ and $(-\infty, 0)$.
- `PaperLib.Dynamics.schwarzian_add_mul_rpow`,
  `PaperLib.Dynamics.hasNegSchwarzianOn_add_mul_rpow`,
  `PaperLib.Dynamics.schwarzian_scaledLorenzMap_of_pos`,
  `PaperLib.Dynamics.schwarzian_scaledLorenzMap_of_neg`,
  `PaperLib.Dynamics.schwarzian_scaledLorenzMap_of_ne_zero`,
  `PaperLib.Dynamics.hasNegSchwarzianOn_scaledLorenzMap_Ioi`,
  `PaperLib.Dynamics.hasNegSchwarzianOn_scaledLorenzMap_Iio`,
  `PaperLib.Dynamics.schwarzian_scaledLorenzMap_pos_of_pos`: power-branch Schwarzian formula and
  sign regimes across $\nu > 1$, $\nu = 1$, and $0 < \nu < 1$.
- `PaperLib.Dynamics.schwarzian_scaledLorenzMap_two`,
  `PaperLib.Dynamics.schwarzian_scaledLorenzMap_five_fourths`,
  `PaperLib.Dynamics.schwarzian_scaledLorenzMap_one_of_ne_zero`,
  `PaperLib.Dynamics.schwarzian_scaledLorenzMap_half`,
  `PaperLib.Dynamics.not_continuousAt_scaledLorenzMap_zero`: explicit evaluations and sharpness
  results at $\nu \in \{2, 5/4, 1, 1/2\}$ and $\gamma \ne 1$.
-/

public section

open Filter Topology Set

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Canonical and Scaled Symmetric Power Lorenz Maps -/

section MapsAndSymmetry

/-- The canonical one-dimensional symmetric power Lorenz map
$f_{\mu, \nu}(x) = (-\mu + |x|^\nu) \, \mathrm{sgn}(x)$ with splitting parameter $\mu \in
\mathbb{R}$ and saddle index $\nu \in \mathbb{R}$, mapping $0$ to $0$. -/
noncomputable def canonicalLorenzMap (μ ν x : ℝ) : ℝ :=
  (-μ + |x| ^ ν) * Real.sign x

/-- Defining formula for `PaperLib.Dynamics.canonicalLorenzMap`. -/
theorem canonicalLorenzMap_def (μ ν x : ℝ) :
    canonicalLorenzMap μ ν x = (-μ + |x| ^ ν) * Real.sign x := by
  rfl

/-- `PaperLib.Dynamics.canonicalLorenzMap` fixes the origin $0$. -/
@[simp, grind =]
theorem canonicalLorenzMap_zero (μ ν : ℝ) : canonicalLorenzMap μ ν 0 = 0 := by
  simp [canonicalLorenzMap_def]

/-- Positive-branch formula $f_{\mu, \nu}(x) = -\mu + x^\nu$ for $x > 0$. -/
theorem canonicalLorenzMap_of_pos {μ ν x : ℝ} (hx : 0 < x) :
    canonicalLorenzMap μ ν x = -μ + x ^ ν := by
  rw [canonicalLorenzMap_def, abs_of_pos hx, Real.sign_of_pos hx, mul_one]

/-- Negative-branch formula $f_{\mu, \nu}(x) = \mu - (-x)^\nu$ for $x < 0$. -/
theorem canonicalLorenzMap_of_neg {μ ν x : ℝ} (hx : x < 0) :
    canonicalLorenzMap μ ν x = μ - (-x) ^ ν := by
  rw [canonicalLorenzMap_def, abs_of_neg hx, Real.sign_of_neg hx]
  ring

/-- Odd symmetry $f_{\mu, \nu}(-x) = -f_{\mu, \nu}(x)$ of `PaperLib.Dynamics.canonicalLorenzMap`. -/
@[simp, grind =]
theorem canonicalLorenzMap_neg (μ ν x : ℝ) :
    canonicalLorenzMap μ ν (-x) = -canonicalLorenzMap μ ν x := by
  rw [canonicalLorenzMap_def, canonicalLorenzMap_def, abs_neg, Real.sign_neg, mul_neg]

/-- Every iterate of `PaperLib.Dynamics.canonicalLorenzMap` is odd: $f_{\mu, \nu}^{[n]}(-x) =
-f_{\mu, \nu}^{[n]}(x)$. -/
theorem canonicalLorenzMap_iterate_neg (μ ν : ℝ) (n : ℕ) (x : ℝ) :
    (canonicalLorenzMap μ ν)^[n] (-x) = -(canonicalLorenzMap μ ν)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, canonicalLorenzMap_neg]
    rfl

/-- The boundary-normalized symmetric power Lorenz map
$g_{\gamma, \nu}(x) = (1 - \gamma + \gamma |x|^\nu) \, \mathrm{sgn}(x)$ with parameter $\gamma \in
\mathbb{R}$ and saddle index $\nu \in \mathbb{R}$, fixing $0$, $1$, and $-1$. -/
noncomputable def scaledLorenzMap (γ ν x : ℝ) : ℝ :=
  (1 - γ + γ * |x| ^ ν) * Real.sign x

/-- Defining formula for `PaperLib.Dynamics.scaledLorenzMap`. -/
theorem scaledLorenzMap_def (γ ν x : ℝ) :
    scaledLorenzMap γ ν x = (1 - γ + γ * |x| ^ ν) * Real.sign x := by
  rfl

/-- `PaperLib.Dynamics.scaledLorenzMap` fixes the origin $0$. -/
@[simp, grind =]
theorem scaledLorenzMap_zero (γ ν : ℝ) : scaledLorenzMap γ ν 0 = 0 := by
  simp [scaledLorenzMap_def]

/-- Positive-branch formula $g_{\gamma, \nu}(x) = 1 - \gamma + \gamma x^\nu$ for $x > 0$. -/
theorem scaledLorenzMap_of_pos {γ ν x : ℝ} (hx : 0 < x) :
    scaledLorenzMap γ ν x = 1 - γ + γ * x ^ ν := by
  rw [scaledLorenzMap_def, abs_of_pos hx, Real.sign_of_pos hx, mul_one]

/-- Negative-branch formula $g_{\gamma, \nu}(x) = \gamma - 1 - \gamma (-x)^\nu$ for $x < 0$. -/
theorem scaledLorenzMap_of_neg {γ ν x : ℝ} (hx : x < 0) :
    scaledLorenzMap γ ν x = γ - 1 - γ * (-x) ^ ν := by
  rw [scaledLorenzMap_def, abs_of_neg hx, Real.sign_of_neg hx]
  ring

/-- Odd symmetry $g_{\gamma, \nu}(-x) = -g_{\gamma, \nu}(x)$ of
`PaperLib.Dynamics.scaledLorenzMap`. -/
@[simp, grind =]
theorem scaledLorenzMap_neg (γ ν x : ℝ) :
    scaledLorenzMap γ ν (-x) = -scaledLorenzMap γ ν x := by
  rw [scaledLorenzMap_def, scaledLorenzMap_def, abs_neg, Real.sign_neg, mul_neg]

/-- Every iterate of `PaperLib.Dynamics.scaledLorenzMap` is odd: $g_{\gamma, \nu}^{[n]}(-x) =
-g_{\gamma, \nu}^{[n]}(x)$. -/
theorem scaledLorenzMap_iterate_neg (γ ν : ℝ) (n : ℕ) (x : ℝ) :
    (scaledLorenzMap γ ν)^[n] (-x) = -(scaledLorenzMap γ ν)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, scaledLorenzMap_neg]
    rfl

/-- The right boundary point $1$ is a fixed point of `PaperLib.Dynamics.scaledLorenzMap` for all
$\gamma, \nu \in \mathbb{R}$. -/
@[simp]
theorem scaledLorenzMap_one (γ ν : ℝ) : scaledLorenzMap γ ν 1 = 1 := by
  rw [scaledLorenzMap_def, abs_one, Real.one_rpow, Real.sign_one]
  ring

/-- The left boundary point $-1$ is a fixed point of `PaperLib.Dynamics.scaledLorenzMap` for all
$\gamma, \nu \in \mathbb{R}$. -/
@[grind =]
theorem scaledLorenzMap_neg_one (γ ν : ℝ) : scaledLorenzMap γ ν (-1) = -1 := by
  rw [scaledLorenzMap_neg, scaledLorenzMap_one]

/-- At $\gamma = 0$, `PaperLib.Dynamics.scaledLorenzMap` collapses to `Real.sign`. -/
theorem scaledLorenzMap_zero_gamma (ν x : ℝ) : scaledLorenzMap 0 ν x = Real.sign x := by
  simp [scaledLorenzMap_def]

/-- At $\gamma = 0$, `PaperLib.Dynamics.scaledLorenzMap` maps $(0, \infty)$ to the constant $1$. -/
theorem scaledLorenzMap_zero_gamma_of_pos {ν x : ℝ} (hx : 0 < x) :
    scaledLorenzMap 0 ν x = 1 := by
  rw [scaledLorenzMap_zero_gamma, Real.sign_of_pos hx]

/-- At $\gamma = 0$, `PaperLib.Dynamics.scaledLorenzMap` maps $(-\infty, 0)$ to the constant $-1$.
-/
theorem scaledLorenzMap_zero_gamma_of_neg {ν x : ℝ} (hx : x < 0) :
    scaledLorenzMap 0 ν x = -1 := by
  rw [scaledLorenzMap_zero_gamma, Real.sign_of_neg hx]

/-- At the homoclinic parameter $\gamma = 1$, `PaperLib.Dynamics.scaledLorenzMap` reduces to the
pure signed power $|x|^\nu \, \mathrm{sgn}(x) = f_{0, \nu}(x)$. -/
theorem scaledLorenzMap_one_gamma (ν x : ℝ) :
    scaledLorenzMap 1 ν x = |x| ^ ν * Real.sign x := by
  simp [scaledLorenzMap_def]

end MapsAndSymmetry

/-! ### Linear Scale Conjugacy -/

section ScaleConjugacy

/-- The positive linear rescaling factor $s_{\gamma, \nu} = \gamma^{1 / (\nu - 1)}$ conjugating
`PaperLib.Dynamics.scaledLorenzMap` to `PaperLib.Dynamics.canonicalLorenzMap` when $\gamma > 0$ and
$\nu \ne 1$. -/
noncomputable def lorenzScaleFactor (γ ν : ℝ) : ℝ :=
  γ ^ (1 / (ν - 1))

/-- Defining formula for `PaperLib.Dynamics.lorenzScaleFactor`. -/
theorem lorenzScaleFactor_def (γ ν : ℝ) :
    lorenzScaleFactor γ ν = γ ^ (1 / (ν - 1)) := by
  rfl

/-- For $\gamma > 0$, `PaperLib.Dynamics.lorenzScaleFactor` is strictly positive for every $\nu \in
\mathbb{R}$. -/
theorem lorenzScaleFactor_pos {γ : ℝ} (hγ : 0 < γ) (ν : ℝ) :
    0 < lorenzScaleFactor γ ν :=
  Real.rpow_pos_of_pos hγ (1 / (ν - 1))

/-- For $\gamma > 0$, `PaperLib.Dynamics.lorenzScaleFactor` is nonzero for every $\nu \in
\mathbb{R}$. -/
theorem lorenzScaleFactor_ne_zero {γ : ℝ} (hγ : 0 < γ) (ν : ℝ) :
    lorenzScaleFactor γ ν ≠ 0 :=
  (lorenzScaleFactor_pos hγ ν).ne'

/-- **Linear scale conjugacy**: for $0 < \gamma$ and $\nu \ne 1$, linear rescaling
$x \mapsto s_{\gamma, \nu} x$ by $s_{\gamma, \nu} = \gamma^{1 / (\nu - 1)}$ semiconjugates
`scaledLorenzMap γ ν` to `canonicalLorenzMap ((γ - 1) * s_{γ, ν}) ν`. -/
theorem semiconj_scaledLorenzMap_canonicalLorenzMap {γ ν : ℝ} (hγ : 0 < γ) (hν : ν ≠ 1) :
    Function.Semiconj (fun x ↦ lorenzScaleFactor γ ν * x) (scaledLorenzMap γ ν)
      (canonicalLorenzMap ((γ - 1) * lorenzScaleFactor γ ν) ν) := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hs : 0 < lorenzScaleFactor γ ν := lorenzScaleFactor_pos hγ ν
    have hsign : Real.sign (lorenzScaleFactor γ ν * x) = Real.sign x := by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hs hneg), Real.sign_of_neg hneg]
      · rw [Real.sign_of_pos (mul_pos hs hpos), Real.sign_of_pos hpos]
    have hexp : 1 / (ν - 1) + 1 = 1 / (ν - 1) * ν := by
      have hsub : ν - 1 ≠ 0 := sub_ne_zero.mpr hν
      field_simp
      ring
    have hs_pow : lorenzScaleFactor γ ν ^ ν = lorenzScaleFactor γ ν * γ := by
      rw [lorenzScaleFactor_def, ← Real.rpow_mul hγ.le, ← hexp, Real.rpow_add hγ, Real.rpow_one]
    rw [canonicalLorenzMap_def, scaledLorenzMap_def, abs_mul, abs_of_pos hs,
      Real.mul_rpow hs.le (abs_nonneg x), hs_pow, hsign]
    ring

end ScaleConjugacy

/-! ### Unilateral Zero Limits, Continuity, and Interval Invariance -/

section LimitsAndContinuity

/-- Right-hand limit $\lim_{x \to 0^+} f_{\mu, \nu}(x) = -\mu$ for $0 < \nu$. -/
theorem tendsto_canonicalLorenzMap_nhdsGT_zero {μ ν : ℝ} (hν : 0 < ν) :
    Tendsto (canonicalLorenzMap μ ν) (𝓝[>] 0) (𝓝 (-μ)) := by
  have hpow : Tendsto (fun x : ℝ ↦ -μ + x ^ ν) (𝓝[>] 0) (𝓝 (-μ)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ -μ + x ^ ν) 0 :=
      continuousAt_const.add (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le))
    simpa [Real.zero_rpow hν.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hpow.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦
    (canonicalLorenzMap_of_pos hx).symm)

/-- Left-hand limit $\lim_{x \to 0^-} f_{\mu, \nu}(x) = \mu$ for $0 < \nu$. -/
theorem tendsto_canonicalLorenzMap_nhdsLT_zero {μ ν : ℝ} (hν : 0 < ν) :
    Tendsto (canonicalLorenzMap μ ν) (𝓝[<] 0) (𝓝 μ) := by
  have h0 : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h0, eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦ neg_pos.mpr hx⟩
  have hcomp : Tendsto (fun x : ℝ ↦ -canonicalLorenzMap μ ν (-x)) (𝓝[<] 0) (𝓝 (- -μ)) :=
    ((tendsto_canonicalLorenzMap_nhdsGT_zero (μ := μ) hν).comp hneg).neg
  simpa [canonicalLorenzMap_neg] using hcomp

/-- Right-hand limit $\lim_{x \to 0^+} g_{\gamma, \nu}(x) = 1 - \gamma$ for $0 < \nu$. -/
theorem tendsto_scaledLorenzMap_nhdsGT_zero {γ ν : ℝ} (hν : 0 < ν) :
    Tendsto (scaledLorenzMap γ ν) (𝓝[>] 0) (𝓝 (1 - γ)) := by
  have hpow : Tendsto (fun x : ℝ ↦ 1 - γ + γ * x ^ ν) (𝓝[>] 0) (𝓝 (1 - γ)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 1 - γ + γ * x ^ ν) 0 :=
      continuousAt_const.add
        (continuousAt_const.mul (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)))
    simpa [Real.zero_rpow hν.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hpow.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦
    (scaledLorenzMap_of_pos hx).symm)

/-- Left-hand limit $\lim_{x \to 0^-} g_{\gamma, \nu}(x) = \gamma - 1$ for $0 < \nu$. -/
theorem tendsto_scaledLorenzMap_nhdsLT_zero {γ ν : ℝ} (hν : 0 < ν) :
    Tendsto (scaledLorenzMap γ ν) (𝓝[<] 0) (𝓝 (γ - 1)) := by
  have h0 : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h0, eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦ neg_pos.mpr hx⟩
  have hcomp : Tendsto (fun x : ℝ ↦ -scaledLorenzMap γ ν (-x)) (𝓝[<] 0) (𝓝 (-(1 - γ))) :=
    ((tendsto_scaledLorenzMap_nhdsGT_zero (γ := γ) hν).comp hneg).neg
  have heq : -(1 - γ) = γ - 1 := by ring
  rw [← heq]
  simpa [scaledLorenzMap_neg] using hcomp

/-- `PaperLib.Dynamics.canonicalLorenzMap` is continuous on $(0, \infty)$ for all $\mu, \nu \in
\mathbb{R}$. -/
theorem continuousOn_canonicalLorenzMap_Ioi (μ ν : ℝ) :
    ContinuousOn (canonicalLorenzMap μ ν) (Set.Ioi 0) := by
  refine ContinuousOn.congr (f := fun x : ℝ ↦ -μ + x ^ ν) ?_ fun x hx ↦ canonicalLorenzMap_of_pos hx
  exact continuousOn_const.add fun x (hx : 0 < x) ↦
    (Real.continuousAt_rpow_const x ν (Or.inl hx.ne')).continuousWithinAt

/-- `PaperLib.Dynamics.canonicalLorenzMap` is continuous on $(-\infty, 0)$ for all $\mu, \nu \in
\mathbb{R}$. -/
theorem continuousOn_canonicalLorenzMap_Iio (μ ν : ℝ) :
    ContinuousOn (canonicalLorenzMap μ ν) (Set.Iio 0) := by
  have hmaps : Set.MapsTo (fun x : ℝ ↦ -x) (Set.Iio 0) (Set.Ioi 0) :=
    fun _ hx ↦ neg_pos.mpr hx
  have hcomp : ContinuousOn (fun x : ℝ ↦ -canonicalLorenzMap μ ν (-x)) (Set.Iio 0) :=
    ((continuousOn_canonicalLorenzMap_Ioi μ ν).comp continuous_neg.continuousOn hmaps).neg
  exact hcomp.congr fun x _ ↦ by simp

/-- `PaperLib.Dynamics.scaledLorenzMap` is continuous on $(0, \infty)$ for all $\gamma, \nu \in
\mathbb{R}$. -/
theorem continuousOn_scaledLorenzMap_Ioi (γ ν : ℝ) :
    ContinuousOn (scaledLorenzMap γ ν) (Set.Ioi 0) := by
  refine ContinuousOn.congr (f := fun x : ℝ ↦ 1 - γ + γ * x ^ ν) ?_
    fun x hx ↦ scaledLorenzMap_of_pos hx
  exact continuousOn_const.add <| continuousOn_const.mul fun x (hx : 0 < x) ↦
    (Real.continuousAt_rpow_const x ν (Or.inl hx.ne')).continuousWithinAt

/-- `PaperLib.Dynamics.scaledLorenzMap` is continuous on $(-\infty, 0)$ for all $\gamma, \nu \in
\mathbb{R}$. -/
theorem continuousOn_scaledLorenzMap_Iio (γ ν : ℝ) :
    ContinuousOn (scaledLorenzMap γ ν) (Set.Iio 0) := by
  have hmaps : Set.MapsTo (fun x : ℝ ↦ -x) (Set.Iio 0) (Set.Ioi 0) :=
    fun _ hx ↦ neg_pos.mpr hx
  have hcomp : ContinuousOn (fun x : ℝ ↦ -scaledLorenzMap γ ν (-x)) (Set.Iio 0) :=
    ((continuousOn_scaledLorenzMap_Ioi γ ν).comp continuous_neg.continuousOn hmaps).neg
  exact hcomp.congr fun x _ ↦ by simp

/-- At $\gamma = 1$ and $0 < \nu$, `PaperLib.Dynamics.scaledLorenzMap` is globally continuous on
$\mathbb{R}$. -/
theorem continuous_scaledLorenzMap_one {ν : ℝ} (hν : 0 < ν) :
    Continuous (scaledLorenzMap 1 ν) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (continuousOn_scaledLorenzMap_Iio 1 ν).continuousAt (Iio_mem_nhds hx)
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, scaledLorenzMap_zero]
      simpa using tendsto_scaledLorenzMap_nhdsLT_zero (γ := 1) hν
    · rw [ContinuousWithinAt, scaledLorenzMap_zero]
      simpa using tendsto_scaledLorenzMap_nhdsGT_zero (γ := 1) hν
  · exact (continuousOn_scaledLorenzMap_Ioi 1 ν).continuousAt (Ioi_mem_nhds hx)

/-- For $0 < \nu$, `PaperLib.Dynamics.scaledLorenzMap` is continuous at $0$ if and only if $\gamma
= 1$. -/
theorem continuousAt_scaledLorenzMap_zero_iff {γ ν : ℝ} (hν : 0 < ν) :
    ContinuousAt (scaledLorenzMap γ ν) 0 ↔ γ = 1 := by
  refine ⟨fun hc ↦ ?_, fun hγ ↦ hγ ▸ (continuous_scaledLorenzMap_one hν).continuousAt⟩
  have hlim1 : Tendsto (scaledLorenzMap γ ν) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have heq : 1 - γ = 0 := tendsto_nhds_unique (tendsto_scaledLorenzMap_nhdsGT_zero hν) hlim1
  linarith

/-- For $0 < \nu$, `PaperLib.Dynamics.scaledLorenzMap` is continuous on $\mathbb{R}$ if and only if
$\gamma = 1$. -/
theorem continuous_scaledLorenzMap_iff {γ ν : ℝ} (hν : 0 < ν) :
    Continuous (scaledLorenzMap γ ν) ↔ γ = 1 :=
  ⟨fun hc ↦ (continuousAt_scaledLorenzMap_zero_iff hν).mp hc.continuousAt,
    fun hγ ↦ hγ ▸ continuous_scaledLorenzMap_one hν⟩

/-- For $0 < \nu$, `PaperLib.Dynamics.canonicalLorenzMap` is continuous at $0$ if and only if $\mu
= 0$. -/
theorem continuousAt_canonicalLorenzMap_zero_iff {μ ν : ℝ} (hν : 0 < ν) :
    ContinuousAt (canonicalLorenzMap μ ν) 0 ↔ μ = 0 := by
  refine ⟨fun hc ↦ ?_, fun hμ ↦ ?_⟩
  · have hlim1 : Tendsto (canonicalLorenzMap μ ν) (𝓝[<] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (tendsto_canonicalLorenzMap_nhdsLT_zero hν) hlim1
  · subst hμ
    have heq : canonicalLorenzMap 0 ν = scaledLorenzMap 1 ν := by
      ext x; simp [canonicalLorenzMap_def, scaledLorenzMap_def]
    rw [heq]
    exact (continuous_scaledLorenzMap_one hν).continuousAt

/-- For $0 < \nu$, `PaperLib.Dynamics.canonicalLorenzMap` is continuous on $\mathbb{R}$ if and only
if $\mu = 0$. -/
theorem continuous_canonicalLorenzMap_iff {μ ν : ℝ} (hν : 0 < ν) :
    Continuous (canonicalLorenzMap μ ν) ↔ μ = 0 := by
  refine ⟨fun hc ↦ (continuousAt_canonicalLorenzMap_zero_iff hν).mp hc.continuousAt, fun hμ ↦ ?_⟩
  subst hμ
  have heq : canonicalLorenzMap 0 ν = scaledLorenzMap 1 ν := by
    ext x; simp [canonicalLorenzMap_def, scaledLorenzMap_def]
  rw [heq]
  exact continuous_scaledLorenzMap_one hν

/-- Forward invariance of $[-1, 1]$ under `PaperLib.Dynamics.scaledLorenzMap`: for $0 \le \gamma
\le 2$ and $0 < \nu$, $g_{\gamma, \nu}([-1, 1]) \subseteq [-1, 1]$. -/
theorem mapsTo_scaledLorenzMap_Icc {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ2 : γ ≤ 2) (hν : 0 < ν) :
    Set.MapsTo (scaledLorenzMap γ ν) (Set.Icc (-1) 1) (Set.Icc (-1) 1) := by
  intro x hx
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hpos' : 0 < -x := neg_pos.mpr hneg
    have hle1 : -x ≤ 1 := by linarith [hx.1]
    have hpow0 : 0 ≤ (-x) ^ ν := Real.rpow_nonneg hpos'.le ν
    have hpow1 : (-x) ^ ν ≤ 1 := Real.rpow_le_one hpos'.le hle1 hν.le
    rw [scaledLorenzMap_of_neg hneg]
    exact ⟨by nlinarith, by nlinarith⟩
  · simp
  · have hpow0 : 0 ≤ x ^ ν := Real.rpow_nonneg hpos.le ν
    have hpow1 : x ^ ν ≤ 1 := Real.rpow_le_one hpos.le hx.2 hν.le
    rw [scaledLorenzMap_of_pos hpos]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Sharp characterization of $[-1, 1]$-invariance: for $0 < \nu$,
$g_{\gamma, \nu}([-1, 1]) \subseteq [-1, 1]$ holds if and only if $0 \le \gamma \le 2$. -/
theorem mapsTo_scaledLorenzMap_Icc_iff {γ ν : ℝ} (hν : 0 < ν) :
    Set.MapsTo (scaledLorenzMap γ ν) (Set.Icc (-1) 1) (Set.Icc (-1) 1) ↔ 0 ≤ γ ∧ γ ≤ 2 := by
  refine ⟨fun hmaps ↦ ?_, fun ⟨h0, h2⟩ ↦ mapsTo_scaledLorenzMap_Icc h0 h2 hν⟩
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), scaledLorenzMap γ ν x ∈ Set.Icc (-1) 1 := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact hmaps ⟨by linarith [hx.1], hx.2⟩
  have hmem : 1 - γ ∈ Set.Icc (-1 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (tendsto_scaledLorenzMap_nhdsGT_zero hν) hev
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

end LimitsAndContinuity

/-! ### Branch Derivatives, Smoothness, Monotonicity, and Power-Law Schwarzian -/

section BranchCalculusAndSchwarzian

/-- Positive-branch `HasDerivAt` formula for `PaperLib.Dynamics.canonicalLorenzMap`: for $0 < x$,
$f'_{\mu, \nu}(x) = \nu x^{\nu - 1}$. -/
theorem hasDerivAt_canonicalLorenzMap_of_pos {μ ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (canonicalLorenzMap μ ν) (ν * x ^ (ν - 1)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ -μ + y ^ ν) (ν * x ^ (ν - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hx.ne')).const_add (-μ)
  refine hpow.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact canonicalLorenzMap_of_pos hy

/-- Negative-branch `HasDerivAt` formula for `PaperLib.Dynamics.canonicalLorenzMap`: for $x < 0$,
$f'_{\mu, \nu}(x) = \nu (-x)^{\nu - 1}$. -/
theorem hasDerivAt_canonicalLorenzMap_of_neg {μ ν x : ℝ} (hx : x < 0) :
    HasDerivAt (canonicalLorenzMap μ ν) (ν * (-x) ^ (ν - 1)) x := by
  have hcomp : HasDerivAt (fun y : ℝ ↦ -canonicalLorenzMap μ ν (-y))
      (-((ν * (-x) ^ (ν - 1)) * (-1))) x :=
    ((hasDerivAt_canonicalLorenzMap_of_pos (μ := μ) (ν := ν) (neg_pos.mpr hx)).comp x
      (hasDerivAt_id x).neg).neg
  simpa [canonicalLorenzMap_neg] using hcomp

/-- Positive-branch `deriv` formula for `PaperLib.Dynamics.canonicalLorenzMap`. -/
theorem deriv_canonicalLorenzMap_of_pos {μ ν x : ℝ} (hx : 0 < x) :
    deriv (canonicalLorenzMap μ ν) x = ν * x ^ (ν - 1) :=
  (hasDerivAt_canonicalLorenzMap_of_pos hx).deriv

/-- Negative-branch `deriv` formula for `PaperLib.Dynamics.canonicalLorenzMap`. -/
theorem deriv_canonicalLorenzMap_of_neg {μ ν x : ℝ} (hx : x < 0) :
    deriv (canonicalLorenzMap μ ν) x = ν * (-x) ^ (ν - 1) :=
  (hasDerivAt_canonicalLorenzMap_of_neg hx).deriv

/-- Positive-branch `HasDerivAt` formula for `PaperLib.Dynamics.scaledLorenzMap`: for $0 < x$,
$g'_{\gamma, \nu}(x) = \gamma \nu x^{\nu - 1}$. -/
theorem hasDerivAt_scaledLorenzMap_of_pos {γ ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (scaledLorenzMap γ ν) (γ * ν * x ^ (ν - 1)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ 1 - γ + γ * y ^ ν) (γ * (ν * x ^ (ν - 1))) x := by
    simpa using ((Real.hasDerivAt_rpow_const (p := ν) (Or.inl hx.ne')).const_mul γ).const_add
      (1 - γ)
  refine (hpow.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact scaledLorenzMap_of_pos hy

/-- Negative-branch `HasDerivAt` formula for `PaperLib.Dynamics.scaledLorenzMap`: for $x < 0$,
$g'_{\gamma, \nu}(x) = \gamma \nu (-x)^{\nu - 1}$. -/
theorem hasDerivAt_scaledLorenzMap_of_neg {γ ν x : ℝ} (hx : x < 0) :
    HasDerivAt (scaledLorenzMap γ ν) (γ * ν * (-x) ^ (ν - 1)) x := by
  have hcomp : HasDerivAt (fun y : ℝ ↦ -scaledLorenzMap γ ν (-y))
      (-((γ * ν * (-x) ^ (ν - 1)) * (-1))) x :=
    ((hasDerivAt_scaledLorenzMap_of_pos (γ := γ) (ν := ν) (neg_pos.mpr hx)).comp x
      (hasDerivAt_id x).neg).neg
  simpa [scaledLorenzMap_neg] using hcomp

/-- Positive-branch `deriv` formula for `PaperLib.Dynamics.scaledLorenzMap`. -/
theorem deriv_scaledLorenzMap_of_pos {γ ν x : ℝ} (hx : 0 < x) :
    deriv (scaledLorenzMap γ ν) x = γ * ν * x ^ (ν - 1) :=
  (hasDerivAt_scaledLorenzMap_of_pos hx).deriv

/-- Negative-branch `deriv` formula for `PaperLib.Dynamics.scaledLorenzMap`. -/
theorem deriv_scaledLorenzMap_of_neg {γ ν x : ℝ} (hx : x < 0) :
    deriv (scaledLorenzMap γ ν) x = γ * ν * (-x) ^ (ν - 1) :=
  (hasDerivAt_scaledLorenzMap_of_neg hx).deriv

/-- `PaperLib.Dynamics.scaledLorenzMap` is $C^n$ (including $C^\infty$ and real-analytic) at every
$x > 0$. -/
theorem contDiffAt_scaledLorenzMap_of_pos {γ ν x : ℝ} {n : WithTop ℕ∞} (hx : 0 < x) :
    ContDiffAt ℝ n (scaledLorenzMap γ ν) x := by
  have hpow : ContDiffAt ℝ n (fun y : ℝ ↦ 1 - γ + γ * y ^ ν) x :=
    contDiffAt_const.add (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne'))
  refine hpow.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact scaledLorenzMap_of_pos hy

/-- `PaperLib.Dynamics.scaledLorenzMap` is $C^n$ (including $C^\infty$ and real-analytic) at every
$x < 0$. -/
theorem contDiffAt_scaledLorenzMap_of_neg {γ ν x : ℝ} {n : WithTop ℕ∞} (hx : x < 0) :
    ContDiffAt ℝ n (scaledLorenzMap γ ν) x := by
  have hcomp : ContDiffAt ℝ n (fun y : ℝ ↦ -scaledLorenzMap γ ν (-y)) x :=
    ((contDiffAt_scaledLorenzMap_of_pos (γ := γ) (ν := ν) (n := n) (neg_pos.mpr hx)).comp x
      contDiffAt_id.neg).neg
  simpa [scaledLorenzMap_neg] using hcomp

/-- `PaperLib.Dynamics.scaledLorenzMap` is $C^n$ on $(0, \infty)$ for every $n \in
\mathbb{N}_\infty^\omega$ and all $\gamma, \nu \in \mathbb{R}$. -/
theorem contDiffOn_scaledLorenzMap_Ioi (γ ν : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (scaledLorenzMap γ ν) (Set.Ioi 0) :=
  fun _ hx ↦ (contDiffAt_scaledLorenzMap_of_pos hx).contDiffWithinAt

/-- `PaperLib.Dynamics.scaledLorenzMap` is $C^n$ on $(-\infty, 0)$ for every $n \in
\mathbb{N}_\infty^\omega$ and all $\gamma, \nu \in \mathbb{R}$. -/
theorem contDiffOn_scaledLorenzMap_Iio (γ ν : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (scaledLorenzMap γ ν) (Set.Iio 0) :=
  fun _ hx ↦ (contDiffAt_scaledLorenzMap_of_neg hx).contDiffWithinAt

/-- For $0 < \nu$, `PaperLib.Dynamics.canonicalLorenzMap` is strictly increasing on $(0, \infty)$.
-/
theorem strictMonoOn_canonicalLorenzMap_Ioi (μ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (canonicalLorenzMap μ ν) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_canonicalLorenzMap_Ioi μ ν)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_canonicalLorenzMap_of_pos hx]
  exact mul_pos hν (Real.rpow_pos_of_pos hx (ν - 1))

/-- For $0 < \nu$, `PaperLib.Dynamics.canonicalLorenzMap` is strictly increasing on $(-\infty, 0)$.
-/
theorem strictMonoOn_canonicalLorenzMap_Iio (μ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (canonicalLorenzMap μ ν) (Set.Iio 0) := by
  intro x hx y hy hxy
  have hlt := strictMonoOn_canonicalLorenzMap_Ioi μ hν (neg_pos.mpr hy) (neg_pos.mpr hx)
    (neg_lt_neg hxy)
  rw [canonicalLorenzMap_neg, canonicalLorenzMap_neg] at hlt
  linarith

/-- For $0 < \gamma$ and $0 < \nu$, `PaperLib.Dynamics.scaledLorenzMap` is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_scaledLorenzMap_Ioi {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) :
    StrictMonoOn (scaledLorenzMap γ ν) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_scaledLorenzMap_Ioi γ ν)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_scaledLorenzMap_of_pos hx]
  exact mul_pos (mul_pos hγ hν) (Real.rpow_pos_of_pos hx (ν - 1))

/-- For $0 < \gamma$ and $0 < \nu$, `PaperLib.Dynamics.scaledLorenzMap` is strictly increasing on
$(-\infty, 0)$. -/
theorem strictMonoOn_scaledLorenzMap_Iio {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) :
    StrictMonoOn (scaledLorenzMap γ ν) (Set.Iio 0) := by
  intro x hx y hy hxy
  have hlt := strictMonoOn_scaledLorenzMap_Ioi hγ hν (neg_pos.mpr hy) (neg_pos.mpr hx)
    (neg_lt_neg hxy)
  rw [scaledLorenzMap_neg, scaledLorenzMap_neg] at hlt
  linarith

/-- **Power-branch Schwarzian formula**: for $a, b, \nu, x \in \mathbb{R}$ with $b \ne 0$,
$\nu \ne 0$, and $0 < x$, the Schwarzian derivative of $y \mapsto a + b y^\nu$ at $x$ equals
$-(\nu^2 - 1) / (2 x^2)$. -/
theorem schwarzian_add_mul_rpow {a b ν x : ℝ} (hb : b ≠ 0) (hν : ν ≠ 0) (hx : 0 < x) :
    schwarzian (fun y : ℝ ↦ a + b * y ^ ν) x = -(ν ^ 2 - 1) / (2 * x ^ 2) := by
  let ψ := fun y : ℝ ↦ a + b * y ^ ν
  have hd1_ev : deriv ψ =ᶠ[𝓝 x] fun y ↦ b * ν * y ^ (ν - 1) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    have h1 : HasDerivAt ψ (b * (ν * y ^ (ν - 1))) y := by
      simpa [ψ] using ((Real.hasDerivAt_rpow_const (p := ν) (Or.inl hy.ne')).const_mul b).const_add
        a
    exact (h1.congr_deriv (by ring)).deriv
  have hd2_ev : deriv (deriv ψ) =ᶠ[𝓝 x] fun y ↦ b * ν * (ν - 1) * y ^ (ν - 2) := by
    refine hd1_ev.deriv.trans ?_
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    have h2 : HasDerivAt (fun z : ℝ ↦ b * ν * z ^ (ν - 1))
        (b * ν * ((ν - 1) * y ^ (ν - 1 - 1))) y :=
      (Real.hasDerivAt_rpow_const (p := ν - 1) (Or.inl hy.ne')).const_mul (b * ν)
    exact (h2.congr_deriv (by ring_nf)).deriv
  have hd3 : deriv (deriv (deriv ψ)) x = b * ν * (ν - 1) * (ν - 2) * x ^ (ν - 3) := by
    rw [hd2_ev.deriv_eq]
    have h3 : HasDerivAt (fun z : ℝ ↦ b * ν * (ν - 1) * z ^ (ν - 2))
        (b * ν * (ν - 1) * ((ν - 2) * x ^ (ν - 2 - 1))) x :=
      (Real.hasDerivAt_rpow_const (p := ν - 2) (Or.inl hx.ne')).const_mul (b * ν * (ν - 1))
    exact (h3.congr_deriv (by ring_nf)).deriv
  have h2_eq : iteratedDeriv 2 ψ x = b * ν * (ν - 1) * x ^ (ν - 2) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hd2_ev.eq_of_nhds
  have h3_eq : iteratedDeriv 3 ψ x = b * ν * (ν - 1) * (ν - 2) * x ^ (ν - 3) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hd3
  have hu_ne : x ^ (ν - 3) ≠ 0 := (Real.rpow_pos_of_pos hx (ν - 3)).ne'
  have hx1 : x ^ (ν - 1) = x ^ (ν - 3) * x ^ 2 := by
    have he : ν - 1 = (ν - 3) + 2 := by ring
    rw [he, Real.rpow_add hx, Real.rpow_two]
  have hx2 : x ^ (ν - 2) = x ^ (ν - 3) * x := by
    have he : ν - 2 = (ν - 3) + 1 := by ring
    rw [he, Real.rpow_add hx, Real.rpow_one]
  have hx_ne : x ≠ 0 := hx.ne'
  change schwarzian ψ x = -(ν ^ 2 - 1) / (2 * x ^ 2)
  rw [schwarzian_def, hd1_ev.eq_of_nhds, h2_eq, h3_eq, hx1, hx2]
  field_simp
  ring

/-- For $b \ne 0$ and $1 < |\nu|$, the power branch $y \mapsto a + b y^\nu$ has negative Schwarzian
on $(0, \infty)$. -/
theorem hasNegSchwarzianOn_add_mul_rpow {a b ν : ℝ} (hb : b ≠ 0) (hν : 1 < |ν|) :
    HasNegSchwarzianOn (fun y : ℝ ↦ a + b * y ^ ν) (Set.Ioi 0) := by
  refine ⟨fun x (hx : 0 < x) ↦
    contDiffAt_const.add (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')),
    fun x (hx : 0 < x) _ ↦ ?_⟩
  have hν0 : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν; linarith
  rw [schwarzian_add_mul_rpow hb hν0 hx]
  have hsq : 1 < ν ^ 2 := by
    have hlt : (1 : ℝ) ^ 2 < |ν| ^ 2 := sq_lt_sq.mpr (by simpa using hν)
    simpa [sq_abs] using hlt
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos two_pos (sq_pos_of_pos hx))

/-- Schwarzian derivative of `PaperLib.Dynamics.scaledLorenzMap` on the positive branch $x > 0$ for
$\gamma \ne 0$ and $\nu \ne 0$. -/
theorem schwarzian_scaledLorenzMap_of_pos {γ ν x : ℝ} (hγ : γ ≠ 0) (hν : ν ≠ 0) (hx : 0 < x) :
    schwarzian (scaledLorenzMap γ ν) x = -(ν ^ 2 - 1) / (2 * x ^ 2) := by
  have hcongr : scaledLorenzMap γ ν =ᶠ[𝓝 x] fun y : ℝ ↦ (1 - γ) + γ * y ^ ν := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact scaledLorenzMap_of_pos hy
  rw [schwarzian_congr_nhds hcongr, schwarzian_add_mul_rpow hγ hν hx]

/-- Schwarzian derivative of `PaperLib.Dynamics.scaledLorenzMap` on the negative branch $x < 0$ for
$\gamma \ne 0$ and $\nu \ne 0$. -/
theorem schwarzian_scaledLorenzMap_of_neg {γ ν x : ℝ} (hγ : γ ≠ 0) (hν : ν ≠ 0) (hx : x < 0) :
    schwarzian (scaledLorenzMap γ ν) x = -(ν ^ 2 - 1) / (2 * x ^ 2) := by
  have hx_pos : 0 < -x := neg_pos.mpr hx
  have hodd : scaledLorenzMap γ ν = fun y : ℝ ↦
      ((-1 : ℝ) * scaledLorenzMap γ ν (-y) + 0) / (0 * scaledLorenzMap γ ν (-y) + 1) := by
    ext y; simp [scaledLorenzMap_neg]
  have hg_c3 : ContDiffAt ℝ 3 (fun y : ℝ ↦ scaledLorenzMap γ ν (-y)) x :=
    (contDiffAt_scaledLorenzMap_of_pos hx_pos).comp x contDiff_neg.contDiffAt
  have hmoeb : schwarzian (scaledLorenzMap γ ν) x =
      schwarzian ((scaledLorenzMap γ ν) ∘ (fun y : ℝ ↦ -y)) x := by
    conv_lhs => rw [hodd]
    exact schwarzian_moebius_comp (by norm_num) hg_c3 (by norm_num)
  have hf'_ne : deriv (scaledLorenzMap γ ν) (-x) ≠ 0 := by
    rw [deriv_scaledLorenzMap_of_pos hx_pos]
    exact mul_ne_zero (mul_ne_zero hγ hν) (Real.rpow_pos_of_pos hx_pos (ν - 1)).ne'
  have hneg_s : schwarzian (fun y : ℝ ↦ -y) x = 0 := by
    have heq : (fun y : ℝ ↦ -y) = fun y : ℝ ↦ ((-1 : ℝ) * y + 0) / (0 * y + 1) := by ext y; ring
    rw [heq]
    exact schwarzian_moebius (by norm_num)
  have hneg_d : deriv (fun y : ℝ ↦ -y) x = -1 := by simp
  rw [hmoeb,
    schwarzian_comp contDiff_neg.contDiffAt (contDiffAt_scaledLorenzMap_of_pos hx_pos) hf'_ne,
    hneg_d, hneg_s, schwarzian_scaledLorenzMap_of_pos hγ hν hx_pos]
  ring

/-- Schwarzian derivative of `PaperLib.Dynamics.scaledLorenzMap` at any nonzero point $x \ne 0$ for
$\gamma \ne 0$ and $\nu \ne 0$. -/
theorem schwarzian_scaledLorenzMap_of_ne_zero {γ ν x : ℝ} (hγ : γ ≠ 0) (hν : ν ≠ 0) (hx : x ≠ 0) :
    schwarzian (scaledLorenzMap γ ν) x = -(ν ^ 2 - 1) / (2 * x ^ 2) :=
  hx.lt_or_gt.elim (schwarzian_scaledLorenzMap_of_neg hγ hν)
    (schwarzian_scaledLorenzMap_of_pos hγ hν)

/-- In the contracting-saddle regime $1 < \nu$ with $\gamma \ne 0$,
`PaperLib.Dynamics.scaledLorenzMap` has negative Schwarzian on $(0, \infty)$. -/
theorem hasNegSchwarzianOn_scaledLorenzMap_Ioi {γ ν : ℝ} (hγ : γ ≠ 0) (hν : 1 < ν) :
    HasNegSchwarzianOn (scaledLorenzMap γ ν) (Set.Ioi 0) := by
  refine ⟨fun _ hx ↦ contDiffAt_scaledLorenzMap_of_pos hx, fun x (hx : 0 < x) _ ↦ ?_⟩
  rw [schwarzian_scaledLorenzMap_of_pos hγ (by linarith) hx]
  exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos two_pos (sq_pos_of_pos hx))

/-- In the contracting-saddle regime $1 < \nu$ with $\gamma \ne 0$,
`PaperLib.Dynamics.scaledLorenzMap` has negative Schwarzian on $(-\infty, 0)$. -/
theorem hasNegSchwarzianOn_scaledLorenzMap_Iio {γ ν : ℝ} (hγ : γ ≠ 0) (hν : 1 < ν) :
    HasNegSchwarzianOn (scaledLorenzMap γ ν) (Set.Iio 0) := by
  refine ⟨fun _ hx ↦ contDiffAt_scaledLorenzMap_of_neg hx, fun x (hx : x < 0) _ ↦ ?_⟩
  rw [schwarzian_scaledLorenzMap_of_neg hγ (by linarith) hx]
  exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos two_pos (sq_pos_of_ne_zero hx.ne))

/-- For $1 \le \nu$, `PaperLib.Dynamics.scaledLorenzMap` has nonpositive Schwarzian on $(0,
\infty)$ for all $\gamma \in \mathbb{R}$. -/
theorem hasNonposSchwarzianOn_scaledLorenzMap_Ioi (γ : ℝ) {ν : ℝ} (hν : 1 ≤ ν) :
    HasNonposSchwarzianOn (scaledLorenzMap γ ν) (Set.Ioi 0) := by
  refine ⟨fun _ hx ↦ contDiffAt_scaledLorenzMap_of_pos hx, fun x (hx : 0 < x) hderiv ↦ ?_⟩
  have hγ : γ ≠ 0 := fun h0 ↦ hderiv (by rw [deriv_scaledLorenzMap_of_pos hx, h0]; ring)
  rw [schwarzian_scaledLorenzMap_of_pos hγ (by linarith) hx]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

/-- For $1 \le \nu$, `PaperLib.Dynamics.scaledLorenzMap` has nonpositive Schwarzian on $(-\infty,
0)$ for all $\gamma \in \mathbb{R}$. -/
theorem hasNonposSchwarzianOn_scaledLorenzMap_Iio (γ : ℝ) {ν : ℝ} (hν : 1 ≤ ν) :
    HasNonposSchwarzianOn (scaledLorenzMap γ ν) (Set.Iio 0) := by
  refine ⟨fun _ hx ↦ contDiffAt_scaledLorenzMap_of_neg hx, fun x (hx : x < 0) hderiv ↦ ?_⟩
  have hγ : γ ≠ 0 := fun h0 ↦ hderiv (by rw [deriv_scaledLorenzMap_of_neg hx, h0]; ring)
  rw [schwarzian_scaledLorenzMap_of_neg hγ (by linarith) hx]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

/-- In the expanding-saddle regime $0 < \nu < 1$ with $\gamma \ne 0$,
`PaperLib.Dynamics.scaledLorenzMap` has strictly positive Schwarzian derivative at every $x > 0$.
-/
theorem schwarzian_scaledLorenzMap_pos_of_pos {γ ν x : ℝ} (hγ : γ ≠ 0) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hx : 0 < x) :
    0 < schwarzian (scaledLorenzMap γ ν) x := by
  rw [schwarzian_scaledLorenzMap_of_pos hγ hν0.ne' hx]
  exact div_pos (by nlinarith) (mul_pos two_pos (sq_pos_of_pos hx))

/-- In the expanding-saddle regime $0 < \nu < 1$ with $\gamma \ne 0$,
`PaperLib.Dynamics.scaledLorenzMap` has strictly positive Schwarzian derivative at every $x < 0$.
-/
theorem schwarzian_scaledLorenzMap_pos_of_neg {γ ν x : ℝ} (hγ : γ ≠ 0) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hx : x < 0) :
    0 < schwarzian (scaledLorenzMap γ ν) x := by
  rw [schwarzian_scaledLorenzMap_of_neg hγ hν0.ne' hx]
  exact div_pos (by nlinarith) (mul_pos two_pos (sq_pos_of_ne_zero hx.ne))

/-- In the expanding-saddle regime $0 < \nu < 1$ with $\gamma \ne 0$,
`PaperLib.Dynamics.scaledLorenzMap` has strictly positive Schwarzian derivative at every nonzero
point $x \ne 0$. -/
theorem schwarzian_scaledLorenzMap_pos_of_ne_zero {γ ν x : ℝ} (hγ : γ ≠ 0) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hx : x ≠ 0) :
    0 < schwarzian (scaledLorenzMap γ ν) x :=
  hx.lt_or_gt.elim (schwarzian_scaledLorenzMap_pos_of_neg hγ hν0 hν1)
    (schwarzian_scaledLorenzMap_pos_of_pos hγ hν0 hν1)

end BranchCalculusAndSchwarzian

/-! ### Explicit Parameter Specializations and Sharpness -/

section Specializations

/-- Explicit Schwarzian value at $\nu = 2$: for $\gamma \ne 0$ and $x \ne 0$,
$S(g_{\gamma, 2})(x) = -3 / (2 x^2) < 0$. -/
theorem schwarzian_scaledLorenzMap_two {γ x : ℝ} (hγ : γ ≠ 0) (hx : x ≠ 0) :
    schwarzian (scaledLorenzMap γ 2) x = -3 / (2 * x ^ 2) := by
  rw [schwarzian_scaledLorenzMap_of_ne_zero hγ two_ne_zero hx]
  ring

/-- At $\nu = 2$ with $\gamma \ne 0$, `scaledLorenzMap γ 2` has negative Schwarzian on
$(0, \infty)$. -/
theorem hasNegSchwarzianOn_scaledLorenzMap_two_Ioi {γ : ℝ} (hγ : γ ≠ 0) :
    HasNegSchwarzianOn (scaledLorenzMap γ 2) (Set.Ioi 0) :=
  hasNegSchwarzianOn_scaledLorenzMap_Ioi hγ one_lt_two

/-- Explicit Schwarzian value at the non-polynomial exponent $\nu = 5/4$: for $\gamma \ne 0$ and
$x \ne 0$, $S(g_{\gamma, 5/4})(x) = -9 / (32 x^2) < 0$. -/
theorem schwarzian_scaledLorenzMap_five_fourths {γ x : ℝ} (hγ : γ ≠ 0) (hx : x ≠ 0) :
    schwarzian (scaledLorenzMap γ (5 / 4)) x = -9 / (32 * x ^ 2) := by
  rw [schwarzian_scaledLorenzMap_of_ne_zero hγ (by norm_num) hx]
  ring

/-- At $\nu = 5/4$ with $\gamma \ne 0$, `scaledLorenzMap γ (5 / 4)` has negative Schwarzian on
$(0, \infty)$. -/
theorem hasNegSchwarzianOn_scaledLorenzMap_five_fourths_Ioi {γ : ℝ} (hγ : γ ≠ 0) :
    HasNegSchwarzianOn (scaledLorenzMap γ (5 / 4)) (Set.Ioi 0) :=
  hasNegSchwarzianOn_scaledLorenzMap_Ioi hγ (by norm_num)

/-- At the neutral exponent $\nu = 1$, the piecewise-affine Lorenz map `scaledLorenzMap γ 1` has
identically zero Schwarzian derivative on $\mathbb{R} \setminus \{0\}$. -/
theorem schwarzian_scaledLorenzMap_one_of_ne_zero {γ x : ℝ} (hx : x ≠ 0) :
    schwarzian (scaledLorenzMap γ 1) x = 0 := by
  by_cases hγ : γ = 0
  · subst hγ
    refine schwarzian_of_deriv_eq_zero ?_
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [deriv_scaledLorenzMap_of_neg hneg]; ring
    · rw [deriv_scaledLorenzMap_of_pos hpos]; ring
  · rw [schwarzian_scaledLorenzMap_of_ne_zero hγ one_ne_zero hx]
    ring

/-- At $\nu = 1$, `scaledLorenzMap γ 1` has nonpositive Schwarzian on $(0, \infty)$ for all
$\gamma \in \mathbb{R}$. -/
theorem hasNonposSchwarzianOn_scaledLorenzMap_one_Ioi (γ : ℝ) :
    HasNonposSchwarzianOn (scaledLorenzMap γ 1) (Set.Ioi 0) :=
  hasNonposSchwarzianOn_scaledLorenzMap_Ioi γ le_rfl

/-- Sharpness at $\nu = 1$: for $\gamma \ne 0$, `scaledLorenzMap γ 1` does not have strictly
negative Schwarzian on $(0, \infty)$. -/
theorem not_hasNegSchwarzianOn_scaledLorenzMap_one_Ioi {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ HasNegSchwarzianOn (scaledLorenzMap γ 1) (Set.Ioi 0) := by
  intro hneg
  have hd : deriv (scaledLorenzMap γ 1) 1 ≠ 0 := by
    rw [deriv_scaledLorenzMap_of_pos zero_lt_one]
    simpa using hγ
  have hlt := hneg.schwarzian_lt_zero (zero_lt_one' ℝ) hd
  rw [schwarzian_scaledLorenzMap_one_of_ne_zero one_ne_zero] at hlt
  exact lt_irrefl 0 hlt

/-- Explicit Schwarzian value at $\nu = 1/2$ (expanding-saddle regime): for $\gamma \ne 0$ and
$x \ne 0$, $S(g_{\gamma, 1/2})(x) = 3 / (8 x^2) > 0$. -/
theorem schwarzian_scaledLorenzMap_half {γ x : ℝ} (hγ : γ ≠ 0) (hx : x ≠ 0) :
    schwarzian (scaledLorenzMap γ (1 / 2)) x = 3 / (8 * x ^ 2) := by
  rw [schwarzian_scaledLorenzMap_of_ne_zero hγ (by norm_num) hx]
  ring

/-- Sharpness at $\nu = 1/2$: for $\gamma \ne 0$, `scaledLorenzMap γ (1 / 2)` fails even
nonpositive Schwarzian on $(0, \infty)$. -/
theorem not_hasNonposSchwarzianOn_scaledLorenzMap_half_Ioi {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ HasNonposSchwarzianOn (scaledLorenzMap γ (1 / 2)) (Set.Ioi 0) := by
  intro hnonpos
  have hd : deriv (scaledLorenzMap γ (1 / 2)) 1 ≠ 0 := by
    rw [deriv_scaledLorenzMap_of_pos zero_lt_one]
    simp [hγ]
  have hle : schwarzian (scaledLorenzMap γ (1 / 2)) 1 ≤ 0 := hnonpos.2 1 (zero_lt_one' ℝ) hd
  rw [schwarzian_scaledLorenzMap_half hγ one_ne_zero] at hle
  norm_num at hle

/-- Discontinuity at $0$: for $0 < \nu$ and $\gamma \ne 1$,
`PaperLib.Dynamics.scaledLorenzMap` is not continuous at $0$. -/
theorem not_continuousAt_scaledLorenzMap_zero {γ ν : ℝ} (hν : 0 < ν) (hγ : γ ≠ 1) :
    ¬ ContinuousAt (scaledLorenzMap γ ν) 0 :=
  mt (continuousAt_scaledLorenzMap_zero_iff hν).mp hγ

end Specializations

end PaperLib.Dynamics
