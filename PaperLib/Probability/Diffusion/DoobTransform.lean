module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Time-Inhomogeneous Additive-Noise SDEs, Doob $h$-Transform Operators, and KL Optimality

This module supplies reusable analytic and probabilistic infrastructure for time-inhomogeneous
additive-noise diffusions, Doob $h$-transforms on Kolmogorov equations, and relative-entropy
optimality under prescribed pushforward laws:

1. **Non-autonomous time-inhomogeneous additive-noise pathwise SDEs on $[0, T]$**
   (`ProbabilityTheory.SolvesTimeInhomogAdditiveSDE`, `ProbabilityTheory.picardTimeInhomogSDE`,
   `ProbabilityTheory.timeInhomogSDESolution`): pathwise integral solutions
   $Y_t = y_0 + \int_0^t b(s, Y_s)\,\mathrm{d}s + (w_t - w_0)$ on $[0, T]$, quantitative
   integrating-factor / maximum-principle uniqueness via $e^{-(K + 1) t} |Y_1(t) - Y_2(t)|$,
   Picard–Bielecki existence and uniqueness under joint continuity and uniform spatial
   $K$-Lipschitzness of $b$, strong filtration adaptedness for continuous adapted drivers, and
   non-vacuity witnesses.
2. **Space-time Kolmogorov backward and forward operators and Doob $h$-transform intertwining**
   (`ProbabilityTheory.backwardDiffusionOp`, `ProbabilityTheory.kolmogorovForwardUnitOp`,
   `ProbabilityTheory.kolmogorovForwardUnitOp_mul_eq_zero`): second-order space-time backward and
   unit-diffusion Fokker–Planck operators together with the exact pointwise identity showing that if
   $p$ solves the forward equation with drift $b_0$ and $h \ne 0$ solves the backward equation
   with drift $b_0$ and unit diffusivity, then $p h$ solves the forward equation with
   $h$-transformed drift $b_0 + \partial_x \log h$.
3. **Measure-theoretic Kullback–Leibler variational optimality**
   (`ProbabilityTheory.klDiv_withDensity_le_of_map_eq`): exact entropy formula, variational
   minimality, and uniqueness for a density tilt $\mathrm{d}Q = \varphi(X)\,\mathrm{d}P$ among
   all probability measures $Q'$ sharing the pushforward law
   $Q'.\mathrm{map}\,X = Q.\mathrm{map}\,X$ via Csiszár's $I$-projection
   `MeasureTheory.Measure.fitLaw`.

## Main declarations

- `ProbabilityTheory.SolvesTimeInhomogAdditiveSDE`,
  `ProbabilityTheory.solvesTimeInhomogAdditiveSDE_def`,
  `ProbabilityTheory.solvesTimeInhomogAdditiveSDE_iff`,
  `ProbabilityTheory.SolvesTimeInhomogAdditiveSDE.continuousOn`,
  `ProbabilityTheory.SolvesTimeInhomogAdditiveSDE.eq_at`,
  `ProbabilityTheory.SolvesTimeInhomogAdditiveSDE.apply_zero`,
  `ProbabilityTheory.SolvesTimeInhomogAdditiveSDE.unique`,
  `ProbabilityTheory.eqOn_of_solvesTimeInhomogAdditiveSDE`.
- `ProbabilityTheory.picardTimeInhomogSDE`, `ProbabilityTheory.timeInhomogSDESolution`,
  `ProbabilityTheory.solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution`,
  `ProbabilityTheory.existsUnique_solvesTimeInhomogAdditiveSDE`,
  `ProbabilityTheory.stronglyAdapted_timeInhomogSDESolution`.
- `ProbabilityTheory.backwardDiffusionOp`, `ProbabilityTheory.backwardDiffusionOp_def`,
  `ProbabilityTheory.backwardDiffusionOp_apply`,
  `ProbabilityTheory.kolmogorovForwardUnitOp`, `ProbabilityTheory.kolmogorovForwardUnitOp_def`,
  `ProbabilityTheory.kolmogorovForwardUnitOp_apply`,
  `ProbabilityTheory.kolmogorovForwardUnitOp_mul_eq_zero`.
- `ProbabilityTheory.klDiv_withDensity_le_of_map_eq`,
  `ProbabilityTheory.klDiv_withDensity_le_of_map_eq_ae`.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Non-autonomous time-inhomogeneous additive-noise SDEs on `[0, T]` -/

section TimeInhomogSDE

/-- A trajectory $Y : \mathbb{R} \to \mathbb{R}$ solves the non-autonomous time-inhomogeneous
additive-noise integral SDE with drift $b : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, horizon $T$,
initial value $y_0$, and driving path $w : \mathbb{R} \to \mathbb{R}$ on $[0, T]$ if $Y$ is
continuous on $[0, T]$ and satisfies
$Y(t) = y_0 + \int_0^t b(s, Y(s))\,\mathrm{d}s + (w(t) - w(0))$ for all $t \in [0, T]$. -/
def SolvesTimeInhomogAdditiveSDE (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w Y : ℝ → ℝ) : Prop :=
  ContinuousOn Y (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, Y t = y₀ + (∫ s in (0 : ℝ)..t, b s (Y s)) + (w t - w 0)

/-- Definitional unfolding of `ProbabilityTheory.SolvesTimeInhomogAdditiveSDE`. -/
theorem solvesTimeInhomogAdditiveSDE_def (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w Y : ℝ → ℝ) :
    SolvesTimeInhomogAdditiveSDE b T y₀ w Y =
      (ContinuousOn Y (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, Y t = y₀ + (∫ s in (0 : ℝ)..t, b s (Y s)) + (w t - w 0)) :=
  rfl

/-- Logical characterization of `ProbabilityTheory.SolvesTimeInhomogAdditiveSDE`. -/
@[simp, grind =]
theorem solvesTimeInhomogAdditiveSDE_iff {b : ℝ → ℝ → ℝ} {T y₀ : ℝ} {w Y : ℝ → ℝ} :
    SolvesTimeInhomogAdditiveSDE b T y₀ w Y ↔
      ContinuousOn Y (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, Y t = y₀ + (∫ s in (0 : ℝ)..t, b s (Y s)) + (w t - w 0) :=
  Iff.rfl

namespace SolvesTimeInhomogAdditiveSDE

variable {b : ℝ → ℝ → ℝ} {T y₀ : ℝ} {w Y : ℝ → ℝ}

/-- Continuity on $[0, T]$ of a solution to `ProbabilityTheory.SolvesTimeInhomogAdditiveSDE`. -/
protected theorem continuousOn (hY : SolvesTimeInhomogAdditiveSDE b T y₀ w Y) :
    ContinuousOn Y (Icc 0 T) :=
  hY.1

/-- Pointwise integral identity of a solution to
`ProbabilityTheory.SolvesTimeInhomogAdditiveSDE` on $[0, T]$. -/
protected theorem eq_at (hY : SolvesTimeInhomogAdditiveSDE b T y₀ w Y) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    Y t = y₀ + (∫ s in (0 : ℝ)..t, b s (Y s)) + (w t - w 0) :=
  hY.2 t ht

/-- Initial condition $Y(0) = y_0$ for any solution on $[0, T]$ with $0 \le T$. -/
protected theorem apply_zero (hT : 0 ≤ T) (hY : SolvesTimeInhomogAdditiveSDE b T y₀ w Y) :
    Y 0 = y₀ := by
  simpa using hY.eq_at ⟨le_rfl, hT⟩

end SolvesTimeInhomogAdditiveSDE

private lemma continuousOn_drift_comp {b : ℝ → ℝ → ℝ} {T : ℝ}
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    {Y : ℝ → ℝ} (hY : ContinuousOn Y (Icc 0 T)) :
    ContinuousOn (fun s : ℝ ↦ b s (Y s)) (Icc 0 T) :=
  hb.comp (continuousOn_id.prodMk hY) fun _ hs ↦ ⟨hs, mem_univ _⟩

private lemma intervalIntegrable_drift_comp {b : ℝ → ℝ → ℝ} {T : ℝ}
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    {Y : ℝ → ℝ} (hY : ContinuousOn Y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s : ℝ ↦ b s (Y s)) volume 0 t :=
  ((continuousOn_drift_comp hb hY).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

/-- **Quantitative Grönwall uniqueness on $[0, T]$**: if $0 \le T$, $b$ is jointly continuous on
$[0, T] \times \mathbb{R}$, and $b(s, \cdot)$ is uniformly $K$-Lipschitz for all $s \in [0, T]$,
then any two solutions of `SolvesTimeInhomogAdditiveSDE` with the same $(y_0, w)$ agree on
$[0, T]$. -/
theorem eqOn_of_solvesTimeInhomogAdditiveSDE {b : ℝ → ℝ → ℝ} {T y₀ : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    (hb_lip : ∀ s ∈ Icc 0 T, LipschitzWith K (b s))
    {w Y₁ Y₂ : ℝ → ℝ}
    (hY₁ : SolvesTimeInhomogAdditiveSDE b T y₀ w Y₁)
    (hY₂ : SolvesTimeInhomogAdditiveSDE b T y₀ w Y₂) :
    EqOn Y₁ Y₂ (Icc 0 T) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-((K : ℝ) + 1) * t) * |Y₁ t - Y₂ t|
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hY₁.continuousOn.sub hY₂.continuousOn).abs
  have hIcc_ne : (Icc (0 : ℝ) T).Nonempty := nonempty_Icc.mpr hT
  rcases isCompact_Icc.exists_isMaxOn hIcc_ne hg_cont with ⟨t₀, ht₀, hmax⟩
  have hM_nonneg : 0 ≤ g t₀ := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have h_le_zero : g t₀ ≤ 0 := by
    have hlam_pos : 0 < (K : ℝ) + 1 := by positivity
    have h_diff : Y₁ t₀ - Y₂ t₀ =
        ∫ s in (0 : ℝ)..t₀, (b s (Y₁ s) - b s (Y₂ s)) := by
      have h1 := hY₁.eq_at ht₀
      have h2 := hY₂.eq_at ht₀
      have hi1 := intervalIntegrable_drift_comp hb_cont hY₁.continuousOn ht₀
      have hi2 := intervalIntegrable_drift_comp hb_cont hY₂.continuousOn ht₀
      have halg : Y₁ t₀ - Y₂ t₀ =
          (∫ s in (0 : ℝ)..t₀, b s (Y₁ s)) - ∫ s in (0 : ℝ)..t₀, b s (Y₂ s) := by
        rw [h1, h2]
        ring
      rw [halg, ← intervalIntegral.integral_sub hi1 hi2]
    have habs_int : |Y₁ t₀ - Y₂ t₀| ≤
        (K : ℝ) * g t₀ * ∫ s in (0 : ℝ)..t₀, Real.exp (((K : ℝ) + 1) * s) := by
      have hi_diff : IntervalIntegrable (fun s : ℝ ↦ |b s (Y₁ s) - b s (Y₂ s)|) volume 0 t₀ :=
        (((continuousOn_drift_comp hb_cont hY₁.continuousOn).sub
          (continuousOn_drift_comp hb_cont hY₂.continuousOn)).abs.mono
            (Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht₀.1
      have hi_rhs : IntervalIntegrable
          (fun s : ℝ ↦ (K : ℝ) * g t₀ * Real.exp (((K : ℝ) + 1) * s)) volume 0 t₀ :=
        (by fun_prop : Continuous fun s : ℝ ↦
          (K : ℝ) * g t₀ * Real.exp (((K : ℝ) + 1) * s)).intervalIntegrable 0 t₀
      rw [h_diff]
      calc |∫ s in (0 : ℝ)..t₀, (b s (Y₁ s) - b s (Y₂ s))|
          ≤ ∫ s in (0 : ℝ)..t₀, |b s (Y₁ s) - b s (Y₂ s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht₀.1
        _ ≤ ∫ s in (0 : ℝ)..t₀, (K : ℝ) * g t₀ * Real.exp (((K : ℝ) + 1) * s) := by
            refine intervalIntegral.integral_mono_on ht₀.1 hi_diff hi_rhs fun s hs ↦ ?_
            have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2⟩
            have hlip := (hb_lip s hsT).dist_le_mul (Y₁ s) (Y₂ s)
            rw [Real.dist_eq, Real.dist_eq] at hlip
            have hs_max : g s ≤ g t₀ := hmax hsT
            have hexp_pos : 0 < Real.exp (((K : ℝ) + 1) * s) := Real.exp_pos _
            have hmul := mul_le_mul_of_nonneg_right hs_max hexp_pos.le
            have hexp_cancel :
                Real.exp (-((K : ℝ) + 1) * s) * Real.exp (((K : ℝ) + 1) * s) = 1 := by
              rw [← Real.exp_add]
              have hzero : -((K : ℝ) + 1) * s + ((K : ℝ) + 1) * s = 0 := by ring
              rw [hzero, Real.exp_zero]
            have hs_abs : |Y₁ s - Y₂ s| ≤ g t₀ * Real.exp (((K : ℝ) + 1) * s) := by
              have hlhs : g s * Real.exp (((K : ℝ) + 1) * s) = |Y₁ s - Y₂ s| := by
                dsimp [g]
                calc Real.exp (-((K : ℝ) + 1) * s) * |Y₁ s - Y₂ s| *
                      Real.exp (((K : ℝ) + 1) * s)
                    = (Real.exp (-((K : ℝ) + 1) * s) * Real.exp (((K : ℝ) + 1) * s)) *
                        |Y₁ s - Y₂ s| := by ring
                  _ = |Y₁ s - Y₂ s| := by rw [hexp_cancel, one_mul]
              linarith [hmul, hlhs]
            exact hlip.trans (by
              calc (K : ℝ) * |Y₁ s - Y₂ s|
                  ≤ (K : ℝ) * (g t₀ * Real.exp (((K : ℝ) + 1) * s)) :=
                    mul_le_mul_of_nonneg_left hs_abs K.coe_nonneg
                _ = (K : ℝ) * g t₀ * Real.exp (((K : ℝ) + 1) * s) := by ring)
        _ = (K : ℝ) * g t₀ * ∫ s in (0 : ℝ)..t₀, Real.exp (((K : ℝ) + 1) * s) :=
            intervalIntegral.integral_const_mul _ _
    have hexp_int : ∫ s in (0 : ℝ)..t₀, Real.exp (((K : ℝ) + 1) * s) =
        (Real.exp (((K : ℝ) + 1) * t₀) - 1) / ((K : ℝ) + 1) := by
      rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hlam_pos.ne',
        integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hlam_pos.ne']
    have hmul_w := mul_le_mul_of_nonneg_left habs_int
      (Real.exp_nonneg (-((K : ℝ) + 1) * t₀))
    rw [hexp_int] at hmul_w
    have hexp_prod : Real.exp (-((K : ℝ) + 1) * t₀) * Real.exp (((K : ℝ) + 1) * t₀) = 1 := by
      rw [← Real.exp_add]
      have hzero : -((K : ℝ) + 1) * t₀ + ((K : ℝ) + 1) * t₀ = 0 := by ring
      rw [hzero, Real.exp_zero]
    have h_one_sub :
        Real.exp (-((K : ℝ) + 1) * t₀) * (Real.exp (((K : ℝ) + 1) * t₀) - 1) ≤ 1 := by
      have hexp_nn : 0 ≤ Real.exp (-((K : ℝ) + 1) * t₀) := Real.exp_nonneg _
      nlinarith [hexp_prod, hexp_nn]
    have hg_le : g t₀ ≤ ((K : ℝ) / ((K : ℝ) + 1)) * g t₀ := by
      calc g t₀
          ≤ Real.exp (-((K : ℝ) + 1) * t₀) *
              ((K : ℝ) * g t₀ * ((Real.exp (((K : ℝ) + 1) * t₀) - 1) / ((K : ℝ) + 1))) :=
            hmul_w
        _ = ((K : ℝ) / ((K : ℝ) + 1) * g t₀) *
              (Real.exp (-((K : ℝ) + 1) * t₀) * (Real.exp (((K : ℝ) + 1) * t₀) - 1)) := by
            field_simp [hlam_pos.ne']
        _ ≤ ((K : ℝ) / ((K : ℝ) + 1) * g t₀) * 1 :=
            mul_le_mul_of_nonneg_left h_one_sub (by positivity)
        _ = ((K : ℝ) / ((K : ℝ) + 1)) * g t₀ := mul_one _
    have hcoeff : ((K : ℝ) / ((K : ℝ) + 1)) < 1 :=
      (div_lt_one hlam_pos).mpr (by linarith)
    nlinarith
  have hg_zero : g t₀ = 0 := le_antisymm h_le_zero hM_nonneg
  intro t ht
  have hgt_le : g t ≤ 0 := (hmax ht).trans_eq hg_zero
  have hgt_nn : 0 ≤ g t := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have hgt_zero : g t = 0 := le_antisymm hgt_le hgt_nn
  have habs_zero : |Y₁ t - Y₂ t| = 0 :=
    (mul_eq_zero.mp hgt_zero).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)

/-- Dot-notation alias for `ProbabilityTheory.eqOn_of_solvesTimeInhomogAdditiveSDE`. -/
theorem SolvesTimeInhomogAdditiveSDE.unique {b : ℝ → ℝ → ℝ} {T y₀ : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    (hb_lip : ∀ s ∈ Icc 0 T, LipschitzWith K (b s))
    {w Y₁ Y₂ : ℝ → ℝ}
    (hY₁ : SolvesTimeInhomogAdditiveSDE b T y₀ w Y₁)
    (hY₂ : SolvesTimeInhomogAdditiveSDE b T y₀ w Y₂) :
    EqOn Y₁ Y₂ (Icc 0 T) :=
  eqOn_of_solvesTimeInhomogAdditiveSDE hT hb_cont hb_lip hY₁ hY₂

private lemma clampInterval_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    max 0 (min T t) ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private lemma clampInterval_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) :
    max 0 (min T t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_clampInterval (T : ℝ) : Continuous (fun t : ℝ ↦ max 0 (min T t)) := by
  fun_prop

private lemma clampInterval_le_self {T t : ℝ} (ht : 0 ≤ t) :
    max 0 (min T t) ≤ t :=
  max_le ht (min_le_right _ _)

/-- Picard iteration sequence for the non-autonomous time-inhomogeneous additive-noise SDE on
$[0, T]$: $Y^{[0]}(t) = y_0$ and
$Y^{[n+1]}(t) = y_0 + \int_0^{\max(0, \min(T, t))} b(s, Y^{[n]}(s))\,\mathrm{d}s +
(w(\max(0, \min(T, t))) - w(0))$. -/
def picardTimeInhomogSDE (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ y₀
  | n + 1 => fun t ↦
      y₀ + (∫ s in (0 : ℝ)..(max 0 (min T t)), b s (picardTimeInhomogSDE b T y₀ w n s)) +
        (w (max 0 (min T t)) - w 0)

/-- Definitional recursion equality for `ProbabilityTheory.picardTimeInhomogSDE`. -/
theorem picardTimeInhomogSDE_def (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w : ℝ → ℝ) :
    picardTimeInhomogSDE b T y₀ w = Nat.rec (fun _ ↦ y₀) (fun _ Yn t ↦
      y₀ + (∫ s in (0 : ℝ)..(max 0 (min T t)), b s (Yn s)) +
        (w (max 0 (min T t)) - w 0)) := by
  ext n t
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have hfun : picardTimeInhomogSDE b T y₀ w n =
        Nat.rec (fun _ ↦ y₀) (fun _ Yn u ↦
          y₀ + (∫ s in (0 : ℝ)..(max 0 (min T u)), b s (Yn s)) +
            (w (max 0 (min T u)) - w 0)) n := funext ih
    simp [picardTimeInhomogSDE, hfun]

/-- Zeroth Picard iterate of `ProbabilityTheory.picardTimeInhomogSDE` is constantly $y_0$. -/
@[simp, grind =]
theorem picardTimeInhomogSDE_zero (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    picardTimeInhomogSDE b T y₀ w 0 t = y₀ :=
  rfl

/-- Successor step of `ProbabilityTheory.picardTimeInhomogSDE`. -/
@[simp, grind =]
theorem picardTimeInhomogSDE_succ (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    picardTimeInhomogSDE b T y₀ w (n + 1) t =
      y₀ + (∫ s in (0 : ℝ)..(max 0 (min T t)),
        b s (picardTimeInhomogSDE b T y₀ w n s)) + (w (max 0 (min T t)) - w 0) :=
  rfl

/-- On $t \in [0, T]$ with $0 \le T$, the Picard successor step matches the unclamped integral
operator. -/
theorem picardTimeInhomogSDE_succ_of_mem {T : ℝ} (b : ℝ → ℝ → ℝ) (y₀ : ℝ) (w : ℝ → ℝ)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    picardTimeInhomogSDE b T y₀ w (n + 1) t =
      y₀ + (∫ s in (0 : ℝ)..t, b s (picardTimeInhomogSDE b T y₀ w n s)) + (w t - w 0) := by
  rw [picardTimeInhomogSDE_succ, clampInterval_of_mem ht]

/-- Every Picard iterate of `ProbabilityTheory.picardTimeInhomogSDE` starts at $y_0$. -/
@[simp, grind =]
theorem picardTimeInhomogSDE_apply_zero (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w : ℝ → ℝ) (n : ℕ) :
    picardTimeInhomogSDE b T y₀ w n 0 = y₀ := by
  cases n with
  | zero => rfl
  | succ n => simp [picardTimeInhomogSDE_succ]

/-- Canonical solution trajectory for the non-autonomous time-inhomogeneous additive-noise SDE on
$[0, T]$, defined pointwise as the limit of `ProbabilityTheory.picardTimeInhomogSDE`. -/
def timeInhomogSDESolution (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ picardTimeInhomogSDE b T y₀ w n t)

/-- Definitional function equality for `ProbabilityTheory.timeInhomogSDESolution`. -/
theorem timeInhomogSDESolution_def (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w : ℝ → ℝ) :
    timeInhomogSDESolution b T y₀ w =
      fun t ↦ limUnder atTop (fun n ↦ picardTimeInhomogSDE b T y₀ w n t) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.timeInhomogSDESolution`. -/
theorem timeInhomogSDESolution_apply (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    timeInhomogSDESolution b T y₀ w t =
      limUnder atTop (fun n ↦ picardTimeInhomogSDE b T y₀ w n t) :=
  rfl

/-- Initial condition `timeInhomogSDESolution b T y₀ w 0 = y₀`. -/
@[simp, grind =]
theorem timeInhomogSDESolution_apply_zero (b : ℝ → ℝ → ℝ) (T y₀ : ℝ) (w : ℝ → ℝ) :
    timeInhomogSDESolution b T y₀ w 0 = y₀ := by
  simp only [timeInhomogSDESolution_apply, picardTimeInhomogSDE_apply_zero]
  exact (tendsto_const_nhds (x := y₀) (f := atTop (α := ℕ))).limUnder_eq

private lemma continuous_picardTimeInhomogSDE {b : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ)) (y₀ : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) :
    ∀ n : ℕ, Continuous (picardTimeInhomogSDE b T y₀ w n)
  | 0 => continuous_const
  | n + 1 => by
    have ih := continuous_picardTimeInhomogSDE hT hb y₀ hw n
    let g : ℝ → ℝ := fun s ↦ b (max 0 (min T s)) (picardTimeInhomogSDE b T y₀ w n s)
    have hg_cont : Continuous g :=
      hb.comp_continuous ((continuous_clampInterval T).prodMk ih) fun s ↦
        ⟨clampInterval_mem hT s, mem_univ _⟩
    have hprim : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g s) :=
      intervalIntegral.continuous_primitive (fun a c ↦ hg_cont.intervalIntegrable a c) 0
    have hw_clamp : Continuous (fun t : ℝ ↦ w (max 0 (min T t))) :=
      hw.comp_continuous (continuous_clampInterval T) fun t ↦ clampInterval_mem hT t
    have hfun : picardTimeInhomogSDE b T y₀ w (n + 1) =
        fun t ↦ y₀ + (∫ s in (0 : ℝ)..(max 0 (min T t)), g s) +
          (w (max 0 (min T t)) - w 0) := by
      ext t
      rw [picardTimeInhomogSDE_succ]
      have hcongr : ∫ s in (0 : ℝ)..(max 0 (min T t)),
          b s (picardTimeInhomogSDE b T y₀ w n s) =
          ∫ s in (0 : ℝ)..(max 0 (min T t)), g s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hmem := clampInterval_mem hT t
        rw [uIcc_of_le hmem.1] at hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hmem.2⟩
        dsimp only [g]
        rw [clampInterval_of_mem hsT]
      rw [hcongr]
    rw [hfun]
    exact (continuous_const.add (hprim.comp (continuous_clampInterval T))).add
      (hw_clamp.sub continuous_const)

private lemma bielecki_timeInhomog_step_bound {b : ℝ → ℝ → ℝ} {T : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    (hb_lip : ∀ s ∈ Icc 0 T, LipschitzWith K (b s)) (y₀ : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      Real.exp (-((K : ℝ) + 1) * t) *
          |picardTimeInhomogSDE b T y₀ w (n + 1) t - picardTimeInhomogSDE b T y₀ w n t| ≤
        M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n := by
  let g₀ : ℝ → ℝ := fun t ↦
    Real.exp (-((K : ℝ) + 1) * t) *
      |picardTimeInhomogSDE b T y₀ w 1 t - picardTimeInhomogSDE b T y₀ w 0 t|
  have hg₀_cont : Continuous g₀ := by
    have h1 := continuous_picardTimeInhomogSDE hT hb_cont y₀ hw 1
    have h0 := continuous_picardTimeInhomogSDE hT hb_cont y₀ hw 0
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_abs.comp (h1.sub h0))
  have hIcc_ne : (Icc (0 : ℝ) T).Nonempty := nonempty_Icc.mpr hT
  rcases isCompact_Icc.exists_isMaxOn hIcc_ne hg₀_cont.continuousOn with ⟨s₀, -, hmax⟩
  let M : ℝ := g₀ s₀
  have hM_nonneg : 0 ≤ M := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  refine ⟨M, hM_nonneg, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro t ht
    simpa [M, g₀] using hmax ht
  | succ n ih =>
    intro t ht
    have hlam_pos : 0 < (K : ℝ) + 1 := by positivity
    have hc1 := continuous_picardTimeInhomogSDE hT hb_cont y₀ hw (n + 1)
    have hc0 := continuous_picardTimeInhomogSDE hT hb_cont y₀ hw n
    have hi1 : IntervalIntegrable
        (fun s : ℝ ↦ b s (picardTimeInhomogSDE b T y₀ w (n + 1) s)) volume 0 t :=
      intervalIntegrable_drift_comp hb_cont hc1.continuousOn ht
    have hi0 : IntervalIntegrable
        (fun s : ℝ ↦ b s (picardTimeInhomogSDE b T y₀ w n s)) volume 0 t :=
      intervalIntegrable_drift_comp hb_cont hc0.continuousOn ht
    have h_sub :
        picardTimeInhomogSDE b T y₀ w (n + 2) t - picardTimeInhomogSDE b T y₀ w (n + 1) t =
          ∫ s in (0 : ℝ)..t,
            (b s (picardTimeInhomogSDE b T y₀ w (n + 1) s) -
              b s (picardTimeInhomogSDE b T y₀ w n s)) := by
      have halg :
          picardTimeInhomogSDE b T y₀ w (n + 2) t - picardTimeInhomogSDE b T y₀ w (n + 1) t =
            (∫ s in (0 : ℝ)..t, b s (picardTimeInhomogSDE b T y₀ w (n + 1) s)) -
              ∫ s in (0 : ℝ)..t, b s (picardTimeInhomogSDE b T y₀ w n s) := by
        rw [picardTimeInhomogSDE_succ_of_mem b y₀ w (n + 1) ht,
          picardTimeInhomogSDE_succ_of_mem b y₀ w n ht]
        ring
      rw [halg, ← intervalIntegral.integral_sub hi1 hi0]
    have habs_int :
        |picardTimeInhomogSDE b T y₀ w (n + 2) t - picardTimeInhomogSDE b T y₀ w (n + 1) t| ≤
          (K : ℝ) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
            ∫ s in (0 : ℝ)..t, Real.exp (((K : ℝ) + 1) * s) := by
      have hi_diff : IntervalIntegrable
          (fun s : ℝ ↦ |b s (picardTimeInhomogSDE b T y₀ w (n + 1) s) -
            b s (picardTimeInhomogSDE b T y₀ w n s)|) volume 0 t :=
        (((continuousOn_drift_comp hb_cont hc1.continuousOn).sub
          (continuousOn_drift_comp hb_cont hc0.continuousOn)).abs.mono
            (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hi_rhs : IntervalIntegrable (fun s : ℝ ↦
          (K : ℝ) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
            Real.exp (((K : ℝ) + 1) * s)) volume 0 t :=
        (by fun_prop : Continuous fun s : ℝ ↦
          (K : ℝ) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
            Real.exp (((K : ℝ) + 1) * s)).intervalIntegrable 0 t
      rw [h_sub]
      calc |∫ s in (0 : ℝ)..t,
            (b s (picardTimeInhomogSDE b T y₀ w (n + 1) s) -
              b s (picardTimeInhomogSDE b T y₀ w n s))|
          ≤ ∫ s in (0 : ℝ)..t,
              |b s (picardTimeInhomogSDE b T y₀ w (n + 1) s) -
                b s (picardTimeInhomogSDE b T y₀ w n s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0 : ℝ)..t,
              (K : ℝ) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
                Real.exp (((K : ℝ) + 1) * s) := by
            refine intervalIntegral.integral_mono_on ht.1 hi_diff hi_rhs fun s hs ↦ ?_
            have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
            have hlip := (hb_lip s hsT).dist_le_mul
              (picardTimeInhomogSDE b T y₀ w (n + 1) s)
              (picardTimeInhomogSDE b T y₀ w n s)
            rw [Real.dist_eq, Real.dist_eq] at hlip
            have hstep := ih s hsT
            have hexp_pos : 0 < Real.exp (((K : ℝ) + 1) * s) := Real.exp_pos _
            have hmul := mul_le_mul_of_nonneg_right hstep hexp_pos.le
            have hexp_cancel :
                Real.exp (-((K : ℝ) + 1) * s) * Real.exp (((K : ℝ) + 1) * s) = 1 := by
              rw [← Real.exp_add]
              have hzero : -((K : ℝ) + 1) * s + ((K : ℝ) + 1) * s = 0 := by ring
              rw [hzero, Real.exp_zero]
            have hlhs_cancel :
                Real.exp (-((K : ℝ) + 1) * s) *
                  |picardTimeInhomogSDE b T y₀ w (n + 1) s -
                    picardTimeInhomogSDE b T y₀ w n s| *
                  Real.exp (((K : ℝ) + 1) * s) =
                |picardTimeInhomogSDE b T y₀ w (n + 1) s -
                  picardTimeInhomogSDE b T y₀ w n s| := by
              calc Real.exp (-((K : ℝ) + 1) * s) *
                    |picardTimeInhomogSDE b T y₀ w (n + 1) s -
                      picardTimeInhomogSDE b T y₀ w n s| *
                    Real.exp (((K : ℝ) + 1) * s)
                  = (Real.exp (-((K : ℝ) + 1) * s) * Real.exp (((K : ℝ) + 1) * s)) *
                      |picardTimeInhomogSDE b T y₀ w (n + 1) s -
                        picardTimeInhomogSDE b T y₀ w n s| := by ring
                _ = |picardTimeInhomogSDE b T y₀ w (n + 1) s -
                      picardTimeInhomogSDE b T y₀ w n s| := by rw [hexp_cancel, one_mul]
            have hdiff_le :
                |picardTimeInhomogSDE b T y₀ w (n + 1) s -
                    picardTimeInhomogSDE b T y₀ w n s| ≤
                  (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) * Real.exp (((K : ℝ) + 1) * s) := by
              linarith [hmul, hlhs_cancel]
            exact hlip.trans (by
              calc (K : ℝ) * |picardTimeInhomogSDE b T y₀ w (n + 1) s -
                    picardTimeInhomogSDE b T y₀ w n s|
                  ≤ (K : ℝ) * ((M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
                      Real.exp (((K : ℝ) + 1) * s)) :=
                    mul_le_mul_of_nonneg_left hdiff_le K.coe_nonneg
                _ = (K : ℝ) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
                      Real.exp (((K : ℝ) + 1) * s) := by ring)
        _ = (K : ℝ) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
              ∫ s in (0 : ℝ)..t, Real.exp (((K : ℝ) + 1) * s) :=
            intervalIntegral.integral_const_mul _ _
    have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (((K : ℝ) + 1) * s) =
        (Real.exp (((K : ℝ) + 1) * t) - 1) / ((K : ℝ) + 1) := by
      rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hlam_pos.ne',
        integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hlam_pos.ne']
    have hmul_w := mul_le_mul_of_nonneg_left habs_int (Real.exp_nonneg (-((K : ℝ) + 1) * t))
    rw [hexp_int] at hmul_w
    have hexp_prod : Real.exp (-((K : ℝ) + 1) * t) * Real.exp (((K : ℝ) + 1) * t) = 1 := by
      rw [← Real.exp_add]
      have hzero : -((K : ℝ) + 1) * t + ((K : ℝ) + 1) * t = 0 := by ring
      rw [hzero, Real.exp_zero]
    have h_one_sub : Real.exp (-((K : ℝ) + 1) * t) * (Real.exp (((K : ℝ) + 1) * t) - 1) ≤ 1 := by
      have hexp_nn : 0 ≤ Real.exp (-((K : ℝ) + 1) * t) := Real.exp_nonneg _
      nlinarith [hexp_prod, hexp_nn]
    have hcoeff_nn : 0 ≤ (K : ℝ) / ((K : ℝ) + 1) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) := by
      positivity
    calc Real.exp (-((K : ℝ) + 1) * t) *
          |picardTimeInhomogSDE b T y₀ w (n + 2) t - picardTimeInhomogSDE b T y₀ w (n + 1) t|
        ≤ Real.exp (-((K : ℝ) + 1) * t) *
            ((K : ℝ) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n) *
              ((Real.exp (((K : ℝ) + 1) * t) - 1) / ((K : ℝ) + 1))) :=
          hmul_w
      _ = ((K : ℝ) / ((K : ℝ) + 1) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n)) *
            (Real.exp (-((K : ℝ) + 1) * t) * (Real.exp (((K : ℝ) + 1) * t) - 1)) := by
          field_simp [hlam_pos.ne']
      _ ≤ ((K : ℝ) / ((K : ℝ) + 1) * (M * ((K : ℝ) / ((K : ℝ) + 1)) ^ n)) * 1 :=
          mul_le_mul_of_nonneg_left h_one_sub hcoeff_nn
      _ = M * ((K : ℝ) / ((K : ℝ) + 1)) ^ (n + 1) := by rw [pow_succ]; ring

private lemma tendstoUniformlyOn_picardTimeInhomogSDE {b : ℝ → ℝ → ℝ} {T : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    (hb_lip : ∀ s ∈ Icc 0 T, LipschitzWith K (b s)) (y₀ : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) :
    TendstoUniformlyOn (picardTimeInhomogSDE b T y₀ w)
      (timeInhomogSDESolution b T y₀ w) atTop (Icc 0 T) := by
  rcases bielecki_timeInhomog_step_bound hT hb_cont hb_lip y₀ hw with ⟨M, hM, hstep⟩
  let r : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by positivity : 0 < (K : ℝ) + 1)).mpr (by linarith)
  let C : ℝ := Real.exp (((K : ℝ) + 1) * T) * M
  have hdist_step : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      dist (picardTimeInhomogSDE b T y₀ w n t) (picardTimeInhomogSDE b T y₀ w (n + 1) t) ≤
        C * r ^ n := by
    intro n t ht
    have h1 := mul_le_mul_of_nonneg_left (hstep n t ht)
      (Real.exp_nonneg (((K : ℝ) + 1) * T))
    have hexp_ge :
        1 ≤ Real.exp (((K : ℝ) + 1) * T) * Real.exp (-((K : ℝ) + 1) * t) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hlam_nn : 0 ≤ (K : ℝ) + 1 := by positivity
      nlinarith [ht.2]
    rw [Real.dist_eq, abs_sub_comm]
    have habs_nn :
        0 ≤ |picardTimeInhomogSDE b T y₀ w (n + 1) t - picardTimeInhomogSDE b T y₀ w n t| :=
      abs_nonneg _
    calc |picardTimeInhomogSDE b T y₀ w (n + 1) t - picardTimeInhomogSDE b T y₀ w n t|
        ≤ (Real.exp (((K : ℝ) + 1) * T) * Real.exp (-((K : ℝ) + 1) * t)) *
            |picardTimeInhomogSDE b T y₀ w (n + 1) t - picardTimeInhomogSDE b T y₀ w n t| :=
          le_mul_of_one_le_left habs_nn hexp_ge
      _ = Real.exp (((K : ℝ) + 1) * T) *
            (Real.exp (-((K : ℝ) + 1) * t) *
              |picardTimeInhomogSDE b T y₀ w (n + 1) t -
                picardTimeInhomogSDE b T y₀ w n t|) := by ring
      _ ≤ Real.exp (((K : ℝ) + 1) * T) * (M * r ^ n) := h1
      _ = C * r ^ n := by ring
  have hpt : ∀ t ∈ Icc 0 T,
      Tendsto (fun n ↦ picardTimeInhomogSDE b T y₀ w n t) atTop
        (𝓝 (timeInhomogSDESolution b T y₀ w t)) := fun t ht ↦
    (cauchySeq_of_le_geometric r C hr_lt (fun n ↦ hdist_step n t ht)).tendsto_limUnder
  have htail : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      dist (picardTimeInhomogSDE b T y₀ w n t) (timeInhomogSDESolution b T y₀ w t) ≤
        C * r ^ n / (1 - r) := fun n t ht ↦
    dist_le_of_le_geometric_of_tendsto r C hr_lt (fun k ↦ hdist_step k t ht) (hpt t ht) n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim0 : Tendsto (fun n : ℕ ↦ C * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C).div_const (1 - r)
  filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm]
  exact (htail n t ht).trans_lt hn

/-- **Picard–Bielecki existence on $[0, T]$**: under $0 \le T$, joint continuity of $b$ on
$[0, T] \times \mathbb{R}$, uniform spatial $K$-Lipschitzness of $b(s, \cdot)$ for $s \in [0, T]$,
and continuity of $w$ on $[0, T]$, `ProbabilityTheory.timeInhomogSDESolution b T y₀ w` solves
`SolvesTimeInhomogAdditiveSDE b T y₀ w`. -/
theorem solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution {b : ℝ → ℝ → ℝ} {T y₀ : ℝ}
    {K : ℝ≥0} (hT : 0 ≤ T) (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    (hb_lip : ∀ s ∈ Icc 0 T, LipschitzWith K (b s)) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 T)) :
    SolvesTimeInhomogAdditiveSDE b T y₀ w (timeInhomogSDESolution b T y₀ w) := by
  have hunif := tendstoUniformlyOn_picardTimeInhomogSDE hT hb_cont hb_lip y₀ hw
  have hY_contOn : ContinuousOn (timeInhomogSDESolution b T y₀ w) (Icc 0 T) :=
    hunif.continuousOn
      (Frequently.of_forall fun n ↦
        (continuous_picardTimeInhomogSDE hT hb_cont y₀ hw n).continuousOn)
  refine ⟨hY_contOn, fun t ht ↦ ?_⟩
  have hpt_t : Tendsto (fun n ↦ picardTimeInhomogSDE b T y₀ w n t) atTop
      (𝓝 (timeInhomogSDESolution b T y₀ w t)) :=
    hunif.tendsto_at ht
  have hint_conv : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..t, b s (picardTimeInhomogSDE b T y₀ w n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, b s (timeInhomogSDESolution b T y₀ w s))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < ((K : ℝ) + 1) * (t + 1) := by
      have ht0 : 0 ≤ t := ht.1
      positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (ε / (((K : ℝ) + 1) * (t + 1))) (div_pos hε hpos)] with n hn
    have hcn := continuous_picardTimeInhomogSDE hT hb_cont y₀ hw n
    have hi_n := intervalIntegrable_drift_comp hb_cont hcn.continuousOn ht
    have hi_Y := intervalIntegrable_drift_comp hb_cont hY_contOn ht
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_n hi_Y]
    have hnorm_le :
        ‖∫ s in (0 : ℝ)..t,
          (b s (picardTimeInhomogSDE b T y₀ w n s) -
            b s (timeInhomogSDESolution b T y₀ w s))‖ ≤
          (K : ℝ) * (ε / (((K : ℝ) + 1) * (t + 1))) * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hdist_s :
          |picardTimeInhomogSDE b T y₀ w n s - timeInhomogSDESolution b T y₀ w s| ≤
            ε / (((K : ℝ) + 1) * (t + 1)) := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (hn s hsT).le
      have hlip := (hb_lip s hsT).dist_le_mul
        (picardTimeInhomogSDE b T y₀ w n s) (timeInhomogSDESolution b T y₀ w s)
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist_s K.coe_nonneg)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm_le
    have hstrict : (K : ℝ) * (ε / (((K : ℝ) + 1) * (t + 1))) * t < ε := by
      have hnum : (K : ℝ) * t < ((K : ℝ) + 1) * (t + 1) := by
        nlinarith [ht.1, K.coe_nonneg]
      calc (K : ℝ) * (ε / (((K : ℝ) + 1) * (t + 1))) * t
          = ε * (((K : ℝ) * t) / (((K : ℝ) + 1) * (t + 1))) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr hnum) hε
        _ = ε := mul_one ε
    exact hnorm_le.trans_lt hstrict
  have hrhs_conv : Tendsto
      (fun n ↦ y₀ + (∫ s in (0 : ℝ)..t, b s (picardTimeInhomogSDE b T y₀ w n s)) + (w t - w 0))
      atTop
      (𝓝 (y₀ + (∫ s in (0 : ℝ)..t, b s (timeInhomogSDESolution b T y₀ w s)) + (w t - w 0))) :=
    (tendsto_const_nhds.add hint_conv).add tendsto_const_nhds
  have hlhs_conv : Tendsto (fun n ↦ picardTimeInhomogSDE b T y₀ w (n + 1) t) atTop
      (𝓝 (timeInhomogSDESolution b T y₀ w t)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpt_t
  have hcongr_rhs :
      (fun n ↦ picardTimeInhomogSDE b T y₀ w (n + 1) t) =
        fun n ↦ y₀ + (∫ s in (0 : ℝ)..t, b s (picardTimeInhomogSDE b T y₀ w n s)) +
          (w t - w 0) :=
    funext fun n ↦ picardTimeInhomogSDE_succ_of_mem b y₀ w n ht
  rw [← hcongr_rhs] at hrhs_conv
  exact tendsto_nhds_unique hlhs_conv hrhs_conv

/-- **Pathwise existence and uniqueness on $[0, T]$** for the non-autonomous time-inhomogeneous
additive-noise integral SDE: there exists a trajectory solving
`SolvesTimeInhomogAdditiveSDE b T y₀ w`, and every solution agrees with it on `Set.Icc 0 T`. -/
theorem existsUnique_solvesTimeInhomogAdditiveSDE {b : ℝ → ℝ → ℝ} {T y₀ : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    (hb_lip : ∀ s ∈ Icc 0 T, LipschitzWith K (b s)) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 T)) :
    ∃ Y : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE b T y₀ w Y ∧
      ∀ Y' : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE b T y₀ w Y' → EqOn Y' Y (Icc 0 T) :=
  ⟨timeInhomogSDESolution b T y₀ w,
    solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution hT hb_cont hb_lip hw,
    fun _ hY' ↦ eqOn_of_solvesTimeInhomogAdditiveSDE hT hb_cont hb_lip hY'
      (solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution hT hb_cont hb_lip hw)⟩

private lemma stronglyAdapted_picardTimeInhomogSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {b : ℝ → ℝ → ℝ} {T : ℝ≥0} (y₀ : ℝ)
    (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 (T : ℝ) ×ˢ univ))
    {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w)
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ w s.toNNReal ω) (Icc 0 (T : ℝ))) :
    ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
      StronglyMeasurable[ℱ t.toNNReal]
        (fun ω ↦ picardTimeInhomogSDE b (T : ℝ) y₀ (fun s ↦ w s.toNNReal ω) n t)
  | 0, _, _ => stronglyMeasurable_const
  | n + 1, t, ht => by
    let Yn : ℝ≥0 → Ω → ℝ := fun r ω ↦
      picardTimeInhomogSDE b (T : ℝ) y₀ (fun s ↦ w s.toNNReal ω) n (max 0 (min (T : ℝ) r))
    have hYn_adap : StronglyAdapted ℱ Yn := by
      intro r
      have hr_mem : max 0 (min (T : ℝ) (r : ℝ)) ∈ Icc (0 : ℝ) (T : ℝ) :=
        clampInterval_mem T.coe_nonneg (r : ℝ)
      have hr_le : (max 0 (min (T : ℝ) (r : ℝ))).toNNReal ≤ r := by
        rw [Real.toNNReal_le_iff_le_coe]
        exact clampInterval_le_self r.coe_nonneg
      exact (stronglyAdapted_picardTimeInhomogSDE y₀ hb_cont hw_adap hw_cont n
        (max 0 (min (T : ℝ) (r : ℝ))) hr_mem).mono (ℱ.mono hr_le)
    have hYn_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ Yn r ω) := by
      intro ω
      have hp := continuous_picardTimeInhomogSDE T.coe_nonneg hb_cont y₀ (hw_cont ω) n
      exact hp.comp ((continuous_clampInterval (T : ℝ)).comp NNReal.continuous_coe)
    let H : ℝ≥0 → Ω → ℝ := fun r ω ↦ b (max 0 (min (T : ℝ) (r : ℝ))) (Yn r ω)
    have hH_adap : StronglyAdapted ℱ H := by
      intro r
      have hb_slice : Continuous (fun y : ℝ ↦ b (max 0 (min (T : ℝ) (r : ℝ))) y) :=
        hb_cont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦
          ⟨clampInterval_mem T.coe_nonneg (r : ℝ), mem_univ y⟩
      exact hb_slice.comp_stronglyMeasurable (hYn_adap r)
    have hH_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ H r ω) := by
      intro ω
      exact hb_cont.comp_continuous
        (((continuous_clampInterval (T : ℝ)).comp NNReal.continuous_coe).prodMk (hYn_cont ω))
        fun r ↦ ⟨clampInterval_mem T.coe_nonneg (r : ℝ), mem_univ _⟩
    have hH_prog : IsStronglyProgressive ℱ H :=
      hH_adap.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hH_cont ω).isRightContinuous
    have hint : StronglyMeasurable[ℱ t.toNNReal]
        (fun ω ↦ ∫ s in (0 : ℝ)..(t.toNNReal : ℝ), H s.toNNReal ω) :=
      hH_prog.stronglyAdapted_timeIntegral t.toNNReal
    have hint_eq :
        (fun ω ↦ ∫ s in (0 : ℝ)..(t.toNNReal : ℝ), H s.toNNReal ω) =
          fun ω ↦ ∫ s in (0 : ℝ)..t,
            b s (picardTimeInhomogSDE b (T : ℝ) y₀ (fun r ↦ w r.toNNReal ω) n s) := by
      ext ω
      rw [Real.coe_toNNReal t ht.1]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans ht.2⟩
      have hcoe : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
      dsimp only [H, Yn]
      rw [hcoe, clampInterval_of_mem hsT]
    have hw_t : StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ w t.toNNReal ω) :=
      (hw_adap t.toNNReal).stronglyMeasurable
    have hw_0 : StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ w (0 : ℝ).toNNReal ω) := by
      simpa using (hw_adap.stronglyAdapted 0).mono (ℱ.mono (by positivity))
    have hres : StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦
        y₀ + (∫ s in (0 : ℝ)..t,
          b s (picardTimeInhomogSDE b (T : ℝ) y₀ (fun r ↦ w r.toNNReal ω) n s)) +
          (w t.toNNReal ω - w (0 : ℝ).toNNReal ω)) :=
      (stronglyMeasurable_const.add (hint_eq ▸ hint)).add (hw_t.sub hw_0)
    have hfun_eq :
        (fun ω ↦ picardTimeInhomogSDE b (T : ℝ) y₀ (fun s ↦ w s.toNNReal ω) (n + 1) t) =
          fun ω ↦ y₀ + (∫ s in (0 : ℝ)..t,
            b s (picardTimeInhomogSDE b (T : ℝ) y₀ (fun r ↦ w r.toNNReal ω) n s)) +
            (w t.toNNReal ω - w (0 : ℝ).toNNReal ω) := by
      ext ω
      exact picardTimeInhomogSDE_succ_of_mem b y₀ (fun s ↦ w s.toNNReal ω) n ht
    exact hfun_eq ▸ hres

/-- **Strong filtration adaptedness on $[0, T]$**: if $w : \mathbb{R}_{\ge 0} \to \Omega \to
\mathbb{R}$ is $\mathcal{F}$-adapted with continuous sample paths on $[0, T]$, and $b$ is
jointly continuous and uniformly $K$-Lipschitz on $[0, T] \times \mathbb{R}$, then
$\omega \mapsto \mathrm{timeInhomogSDESolution}(b, T, y_0, s \mapsto w_{s_+}(\omega), t)$ is
$\mathcal{F}_{t_+}$-measurable for every $t \in [0, T]$. -/
theorem stronglyAdapted_timeInhomogSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {b : ℝ → ℝ → ℝ} {T : ℝ≥0} {y₀ : ℝ} {K : ℝ≥0}
    (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 (T : ℝ) ×ˢ univ))
    (hb_lip : ∀ s ∈ Icc 0 (T : ℝ), LipschitzWith K (b s))
    {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w)
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ w s.toNNReal ω) (Icc 0 (T : ℝ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) :
    Measurable[ℱ t.toNNReal]
      (fun ω ↦ timeInhomogSDESolution b (T : ℝ) y₀ (fun s ↦ w s.toNNReal ω) t) := by
  let : MeasurableSpace Ω := ℱ t.toNNReal
  refine (stronglyMeasurable_of_tendsto atTop
    (fun n ↦ stronglyAdapted_picardTimeInhomogSDE y₀ hb_cont hw_adap hw_cont n t ht)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)).measurable
  exact (tendstoUniformlyOn_picardTimeInhomogSDE T.coe_nonneg hb_cont hb_lip y₀
    (hw_cont ω)).tendsto_at ht

/-- Non-vacuity and sharpness witnesses for `ProbabilityTheory.SolvesTimeInhomogAdditiveSDE`:
on $[0, 1]$ with linear drift $b(s, y) = y$, initial state $y_0 = 2$, and driver $w(t) = t$, the
trajectory $Y(t) = 3 e^t - 1$ solves the equation while the constant trajectory $2$ does not. -/
theorem exists_solvesTimeInhomogAdditiveSDE_and_not :
    SolvesTimeInhomogAdditiveSDE (fun _ y ↦ y) 1 2 id (fun t ↦ 3 * Real.exp t - 1) ∧
      ¬ SolvesTimeInhomogAdditiveSDE (fun _ y ↦ y) 1 2 id (fun _ ↦ 2) := by
  refine ⟨⟨(by fun_prop : Continuous fun t : ℝ ↦ 3 * Real.exp t - 1).continuousOn,
      fun t _ ↦ ?_⟩, fun h ↦ ?_⟩
  · have hint : ∫ s in (0 : ℝ)..t, (3 * Real.exp s - 1) = 3 * Real.exp t - t - 3 := by
      let P : ℝ → ℝ := fun s ↦ 3 * Real.exp s - s
      have hP : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt P (3 * Real.exp s - 1) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 3 * Real.exp x) (3 * Real.exp s) s := by
          simpa using (Real.hasDerivAt_exp s).const_mul 3
        exact h1.sub (hasDerivAt_id s)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP
        ((by fun_prop : Continuous fun s : ℝ ↦ 3 * Real.exp s - 1).intervalIntegrable 0 t)
      have hP0 : P 0 = 3 := by simp [P]
      dsimp [P] at hftc
      linarith
    simp only [id_eq, hint, sub_zero]
    ring
  · have h1 := h.eq_at ⟨zero_le_one, le_rfl⟩
    simp only [id_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    norm_num at h1

end TimeInhomogSDE

/-! ### Space-time Kolmogorov backward and forward operators and Doob $h$-transform -/

section KolmogorovOperators

/-- Space-time Kolmogorov backward diffusion operator
$(\partial_t + L_{b,a}) h(t, x) = \partial_t h(t, x) + b(t, x)\,\partial_x h(t, x) +
\frac{1}{2} a(t, x)\,\partial_{xx} h(t, x)$. -/
def backwardDiffusionOp (b a h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ h s x) t + b t x * deriv (h t) x + (1 / 2 : ℝ) * a t x * deriv (deriv (h t)) x

/-- Definitional formula for `ProbabilityTheory.backwardDiffusionOp`. -/
theorem backwardDiffusionOp_def (b a h : ℝ → ℝ → ℝ) :
    backwardDiffusionOp b a h = fun t x ↦
      deriv (fun s ↦ h s x) t + b t x * deriv (h t) x +
        (1 / 2 : ℝ) * a t x * deriv (deriv (h t)) x :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.backwardDiffusionOp`. -/
@[simp, grind =]
theorem backwardDiffusionOp_apply (b a h : ℝ → ℝ → ℝ) (t x : ℝ) :
    backwardDiffusionOp b a h t x =
      deriv (fun s ↦ h s x) t + b t x * deriv (h t) x +
        (1 / 2 : ℝ) * a t x * deriv (deriv (h t)) x :=
  rfl

/-- Space-time Kolmogorov forward (Fokker–Planck) operator with unit diffusivity
$(\partial_t - \mathcal{L}^*_\mu) q(t, x) = \partial_t q(t, x) + \partial_x(\mu(t, x) q(t, x)) -
\frac{1}{2} \partial_{xx} q(t, x)$. -/
def kolmogorovForwardUnitOp (μ q : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ q s x) t + deriv (fun y ↦ μ t y * q t y) x - (1 / 2 : ℝ) * deriv (deriv (q t)) x

/-- Definitional formula for `ProbabilityTheory.kolmogorovForwardUnitOp`. -/
theorem kolmogorovForwardUnitOp_def (μ q : ℝ → ℝ → ℝ) :
    kolmogorovForwardUnitOp μ q = fun t x ↦
      deriv (fun s ↦ q s x) t + deriv (fun y ↦ μ t y * q t y) x -
        (1 / 2 : ℝ) * deriv (deriv (q t)) x :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.kolmogorovForwardUnitOp`. -/
@[simp, grind =]
theorem kolmogorovForwardUnitOp_apply (μ q : ℝ → ℝ → ℝ) (t x : ℝ) :
    kolmogorovForwardUnitOp μ q t x =
      deriv (fun s ↦ q s x) t + deriv (fun y ↦ μ t y * q t y) x -
        (1 / 2 : ℝ) * deriv (deriv (q t)) x :=
  rfl

/-- **Doob $h$-transform Fokker–Planck intertwining identity**: at any point $(t, x)$ where
$p(\cdot, x), h(\cdot, x)$ are $t$-differentiable, $p(t, \cdot), h(t, \cdot)$ are
differentiable in a neighborhood of $x$ with second derivatives and $b_0$ differentiable at $x$,
$h(t, x) \ne 0$, $p$ solves the forward equation with drift $b_0$, and $h$ solves the backward
equation with drift $b_0$ and unit diffusivity, the tilted density $q(s, y) = p(s, y)\,h(s, y)$
solves the forward equation with $h$-transformed drift $b_0(y) + \partial_y \log h(s, y)$. -/
theorem kolmogorovForwardUnitOp_mul_eq_zero {b₀ : ℝ → ℝ} {p h : ℝ → ℝ → ℝ} {t x : ℝ}
    {pt px pxx ht hx hxx b₀x : ℝ}
    (hpt : HasDerivAt (fun s ↦ p s x) pt t)
    (hht : HasDerivAt (fun s ↦ h s x) ht t)
    (hpx : HasDerivAt (p t) px x)
    (hhx : HasDerivAt (h t) hx x)
    (hpxx : HasDerivAt (deriv (p t)) pxx x)
    (hhxx : HasDerivAt (deriv (h t)) hxx x)
    (hp_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (p t) y)
    (hh_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h t) y)
    (hb₀x : HasDerivAt b₀ b₀x x)
    (hh_ne : h t x ≠ 0)
    (hp_kfe : kolmogorovForwardUnitOp (fun _ y ↦ b₀ y) p t x = 0)
    (hh_bke : backwardDiffusionOp (fun _ y ↦ b₀ y) (fun _ _ ↦ 1) h t x = 0) :
    kolmogorovForwardUnitOp (fun s y ↦ b₀ y + deriv (fun z ↦ Real.log (h s z)) y)
      (fun s y ↦ p s y * h s y) t x = 0 := by
  have hpx_eq : deriv (p t) x = px := hpx.deriv
  have hhx_eq : deriv (h t) x = hx := hhx.deriv
  have hpxx_eq : deriv (deriv (p t)) x = pxx := hpxx.deriv
  have hhxx_eq : deriv (deriv (h t)) x = hxx := hhxx.deriv
  have hpt_eq : deriv (fun s ↦ p s x) t = pt := hpt.deriv
  have hht_eq : deriv (fun s ↦ h s x) t = ht := hht.deriv
  have h_b₀p : HasDerivAt (fun y ↦ b₀ y * p t y) (b₀x * p t x + b₀ x * px) x :=
    hb₀x.mul hpx
  have hp_eq : pt + (b₀x * p t x + b₀ x * px) - (1 / 2 : ℝ) * pxx = 0 := by
    have h0 := hp_kfe
    rw [kolmogorovForwardUnitOp_apply, hpt_eq, h_b₀p.deriv, hpxx_eq] at h0
    exact h0
  have hh_eq : ht + b₀ x * hx + (1 / 2 : ℝ) * hxx = 0 := by
    have h0 := hh_bke
    rw [backwardDiffusionOp_apply, hht_eq, hhx_eq, hhxx_eq, mul_one] at h0
    exact h0
  have hqt : HasDerivAt (fun s ↦ p s x * h s x) (pt * h t x + p t x * ht) t :=
    hpt.mul hht
  have h_prod_d1 :
      (fun y ↦ deriv (fun z ↦ p t z * h t z) y) =ᶠ[𝓝 x]
        fun y ↦ deriv (p t) y * h t y + p t y * deriv (h t) y := by
    filter_upwards [hp_nhds, hh_nhds] with y hyp hyh
    exact deriv_fun_mul hyp hyh
  have h_sum_d2 :
      HasDerivAt (fun y ↦ deriv (p t) y * h t y + p t y * deriv (h t) y)
        ((pxx * h t x + deriv (p t) x * hx) + (px * deriv (h t) x + p t x * hxx)) x :=
    (hpxx.mul hhx).add (hpx.mul hhxx)
  have h_qxx :
      HasDerivAt (deriv (fun y ↦ p t y * h t y))
        (pxx * h t x + 2 * px * hx + p t x * hxx) x := by
    refine (h_sum_d2.congr_of_eventuallyEq h_prod_d1).congr_deriv ?_
    rw [hpx_eq, hhx_eq]
    ring
  have hh_ne_nhds : ∀ᶠ y in 𝓝 x, h t y ≠ 0 :=
    hhx.continuousAt.eventually_ne hh_ne
  have h_drift_eq :
      (fun y ↦ (b₀ y + deriv (fun z ↦ Real.log (h t z)) y) * (p t y * h t y)) =ᶠ[𝓝 x]
        fun y ↦ b₀ y * (p t y * h t y) + p t y * deriv (h t) y := by
    filter_upwards [hh_nhds, hh_ne_nhds] with y hyh hy_ne
    have hlog_deriv : deriv (fun z ↦ Real.log (h t z)) y = deriv (h t) y / h t y :=
      (hyh.hasDerivAt.log hy_ne).deriv
    rw [hlog_deriv]
    field_simp [hy_ne]
  have h_rhs_deriv :
      HasDerivAt (fun y ↦ b₀ y * (p t y * h t y) + p t y * deriv (h t) y)
        ((b₀x * (p t x * h t x) + b₀ x * (px * h t x + p t x * hx)) +
          (px * deriv (h t) x + p t x * hxx)) x :=
    (hb₀x.mul (hpx.mul hhx)).add (hpx.mul hhxx)
  have h_flux_deriv :
      HasDerivAt (fun y ↦ (b₀ y + deriv (fun z ↦ Real.log (h t z)) y) * (p t y * h t y))
        ((b₀x * (p t x * h t x) + b₀ x * (px * h t x + p t x * hx)) +
          (px * hx + p t x * hxx)) x := by
    refine (h_rhs_deriv.congr_of_eventuallyEq h_drift_eq).congr_deriv ?_
    rw [hhx_eq]
  rw [kolmogorovForwardUnitOp_apply, hqt.deriv, h_flux_deriv.deriv, h_qxx.deriv]
  calc (pt * h t x + p t x * ht) +
        ((b₀x * (p t x * h t x) + b₀ x * (px * h t x + p t x * hx)) +
          (px * hx + p t x * hxx)) -
        (1 / 2 : ℝ) * (pxx * h t x + 2 * px * hx + p t x * hxx)
      = h t x * (pt + (b₀x * p t x + b₀ x * px) - (1 / 2 : ℝ) * pxx) +
          p t x * (ht + b₀ x * hx + (1 / 2 : ℝ) * hxx) := by ring
    _ = h t x * 0 + p t x * 0 := by rw [hp_eq, hh_eq]
    _ = 0 := by ring

end KolmogorovOperators

/-! ### Measure-theoretic Kullback–Leibler variational optimality -/

section KLVariational

private lemma isProbabilityMeasure_withDensity_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {φ : ℝ → ℝ}
    (hφ_pos : ∀ x, 0 < φ x) (hφ_int : Integrable (fun ω ↦ φ (X ω)) P)
    (hφ_mass : ∫ ω, φ (X ω) ∂P = 1) :
    IsProbabilityMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun ω ↦ (hφ_pos (X ω)).le),
      hφ_mass, ENNReal.ofReal_one]

/-- Exact Kullback–Leibler formula for a density tilt $\mathrm{d}Q = \varphi(X)\,\mathrm{d}P$
along a measurable real observable $X$: $D_{\mathrm{KL}}(Q \parallel P) =
\int \log(\varphi(X))\,\mathrm{d}Q$. -/
theorem klDiv_withDensity_eq_ofReal_integral_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_int : Integrable (fun ω ↦ φ (X ω)) P) (hφ_mass : ∫ ω, φ (X ω) ∂P = 1)
    (hφlog_int : Integrable (fun ω ↦ Real.log (φ (X ω)) * φ (X ω)) P) :
    klDiv (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) P =
      ENNReal.ofReal (∫ ω, Real.log (φ (X ω))
        ∂(P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω)))) := by
  let f : Ω → ℝ := fun ω ↦ φ (X ω)
  let Q : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (f ω)
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_withDensity_comp hφ_pos hφ_int hφ_mass
  have hQP : Q ≪ P := withDensity_absolutelyContinuous P _
  have hf_meas : Measurable f := hφ.comp hX
  have hrn : (fun ω ↦ (Q.rnDeriv P ω).toReal) =ᵐ[P] f := by
    filter_upwards [Measure.rnDeriv_withDensity₀ P hf_meas.ennreal_ofReal.aemeasurable] with ω hω
    rw [hω, ENNReal.toReal_ofReal (hφ_pos (X ω)).le]
  have hkl_rn : (fun ω ↦ klFun (Q.rnDeriv P ω).toReal) =ᵐ[P] fun ω ↦ klFun (f ω) :=
    hrn.mono fun _ hω ↦ congrArg klFun hω
  have hklf_int : Integrable (fun ω ↦ klFun (f ω)) P := by
    have heq : (fun ω ↦ klFun (f ω)) = fun ω ↦ Real.log (f ω) * f ω + 1 - f ω := by
      ext ω
      rw [klFun_apply]
      ring
    rw [heq]
    exact (hφlog_int.add (integrable_const 1)).sub hφ_int
  have hllr_int : Integrable (llr Q P) Q :=
    (integrable_klFun_rnDeriv_iff hQP).mp (hklf_int.congr hkl_rn.symm)
  have hint_Q : ∫ ω, Real.log (f ω) ∂Q = ∫ ω, Real.log (f ω) * f ω ∂P := by
    dsimp only [Q]
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hφ_pos (X ω)).le, f]
    ring
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hQP, hllr_int⟩, integral_congr_ae hkl_rn, hint_Q]
  congr 1
  have heq : (fun ω ↦ klFun (f ω)) = fun ω ↦ Real.log (f ω) * f ω + 1 - f ω := by
    ext ω
    rw [klFun_apply]
    ring
  rw [heq]
  have hsub := integral_sub (hφlog_int.add (integrable_const (1 : ℝ))) hφ_int
  have hadd := integral_add hφlog_int (integrable_const (1 : ℝ))
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  rw [hsub, hadd, integral_const, probReal_univ, smul_eq_mul, one_mul, hφ_mass,
    add_sub_cancel_right]

/-- **Kullback–Leibler variational optimality for Doob $h$-transforms**: for a probability measure
$P$, measurable observable $X : \Omega \to \mathbb{R}$, and strictly positive measurable tilt
$\varphi$ with $\int \varphi(X)\,\mathrm{d}P = 1$ and $\varphi(X)\log\varphi(X) \in L^1(P)$, the
tilted probability measure $\mathrm{d}Q = \varphi(X)\,\mathrm{d}P$ satisfies:
(a) $D_{\mathrm{KL}}(Q \parallel P) = \int \log(\varphi(X))\,\mathrm{d}Q$,
(b) $D_{\mathrm{KL}}(Q \parallel P) \le D_{\mathrm{KL}}(Q' \parallel P)$ for every probability
measure $Q'$ with $Q'.\mathrm{map}\,X = Q.\mathrm{map}\,X$, and
(c) $D_{\mathrm{KL}}(Q \parallel P) = D_{\mathrm{KL}}(Q' \parallel P) \iff Q' = Q$ whenever
$D_{\mathrm{KL}}(Q' \parallel P) \ne \infty$. -/
theorem klDiv_withDensity_le_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {P Q' : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q']
    {X : Ω → ℝ} (hX : Measurable X) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_pos : ∀ x, 0 < φ x) (hφ_int : Integrable (fun ω ↦ φ (X ω)) P)
    (hφ_mass : ∫ ω, φ (X ω) ∂P = 1)
    (hφlog_int : Integrable (fun ω ↦ Real.log (φ (X ω)) * φ (X ω)) P)
    (hmap : Q'.map X = (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))).map X)
    (hkl : klDiv Q' P ≠ ⊤) :
    klDiv (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) P =
        ENNReal.ofReal (∫ ω, Real.log (φ (X ω))
          ∂(P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω)))) ∧
      klDiv (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) P ≤ klDiv Q' P ∧
      (klDiv (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) P = klDiv Q' P ↔
        Q' = P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) := by
  let Q : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_withDensity_comp hφ_pos hφ_int hφ_mass
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hQ_map : Q.map X = (P.map X).withDensity fun x ↦ ENNReal.ofReal (φ x) :=
    Measure.map_withDensity_comp hX hφ.ennreal_ofReal
  have hQ_fit : P.fitLaw X (Q.map X) = Q := by
    rw [hQ_map]
    exact Measure.fitLaw_withDensity hX hφ.ennreal_ofReal.aemeasurable
  refine ⟨klDiv_withDensity_eq_ofReal_integral_log hX hφ hφ_pos hφ_int hφ_mass hφlog_int, ?_, ?_⟩
  · change klDiv Q P ≤ klDiv Q' P
    rw [← hQ_fit]
    exact TauCeti.klDiv_fitLaw_le hX hmap
  · constructor
    · intro heq
      change Q' = Q
      rw [← hQ_fit]
      exact TauCeti.eq_fitLaw_of_klDiv_le hX hmap
        (by rw [hQ_fit]; exact heq.ge) hkl
    · intro heq
      rw [heq]

/-- Almost-everywhere measurable variant of `klDiv_withDensity_le_of_map_eq`: replaces
`Measurable X` by `AEMeasurable X P`, using $Q' \ll P$ from $D_{\mathrm{KL}}(Q' \parallel P) \ne
\infty$. -/
theorem klDiv_withDensity_le_of_map_eq_ae {Ω : Type*} [MeasurableSpace Ω]
    {P Q' : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q']
    {X : Ω → ℝ} (hX : AEMeasurable X P) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_pos : ∀ x, 0 < φ x) (hφ_int : Integrable (fun ω ↦ φ (X ω)) P)
    (hφ_mass : ∫ ω, φ (X ω) ∂P = 1)
    (hφlog_int : Integrable (fun ω ↦ Real.log (φ (X ω)) * φ (X ω)) P)
    (hmap : Q'.map X = (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))).map X)
    (hkl : klDiv Q' P ≠ ⊤) :
    klDiv (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) P =
        ENNReal.ofReal (∫ ω, Real.log (φ (X ω))
          ∂(P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω)))) ∧
      klDiv (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) P ≤ klDiv Q' P ∧
      (klDiv (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) P = klDiv Q' P ↔
        Q' = P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) := by
  let X' : Ω → ℝ := hX.mk X
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hXX' : X =ᵐ[P] X' := hX.ae_eq_mk
  have hQ'P : Q' ≪ P := by
    by_contra hnot
    exact hkl (klDiv_of_not_ac hnot)
  have hQ_eq : P.withDensity (fun ω ↦ ENNReal.ofReal (φ (X ω))) =
      P.withDensity (fun ω ↦ ENNReal.ofReal (φ (X' ω))) :=
    withDensity_congr_ae (hXX'.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hQ_ac : P.withDensity (fun ω ↦ ENNReal.ofReal (φ (X' ω))) ≪ P :=
    withDensity_absolutelyContinuous P _
  have hφ_int' : Integrable (fun ω ↦ φ (X' ω)) P :=
    hφ_int.congr (hXX'.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hφ_mass' : ∫ ω, φ (X' ω) ∂P = 1 := by
    rw [← hφ_mass]; exact integral_congr_ae (hXX'.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hφlog_int' : Integrable (fun ω ↦ Real.log (φ (X' ω)) * φ (X' ω)) P :=
    hφlog_int.congr (hXX'.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hmap' : Q'.map X' = (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X' ω))).map X' := by
    rw [← Measure.map_congr (hQ'P.ae_eq hXX'), hmap, hQ_eq,
      Measure.map_congr (hQ_ac.ae_eq hXX')]
  have hres := klDiv_withDensity_le_of_map_eq hX'_meas hφ hφ_pos hφ_int' hφ_mass' hφlog_int'
    hmap' hkl
  rw [hQ_eq]
  refine ⟨?_, hres.2.1, hres.2.2⟩
  rw [hres.1]
  congr 1
  exact integral_congr_ae (hQ_ac.ae_eq (hXX'.symm.mono fun ω hω ↦ by dsimp only; rw [hω]))

end KLVariational

end ProbabilityTheory

end
