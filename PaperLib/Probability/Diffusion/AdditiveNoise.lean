module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Pathwise Additive-Noise Integral Equations and Quantitative Grönwall Stability

This module formalizes pathwise one-dimensional additive-noise integral equations
$Y_t = y_0 + \int_0^t b(Y_s)\,\mathrm{d}s + (w_t - w_0)$ driven by continuous trajectories on
$\mathbb{R}_{\ge 0}$, establishing quantitative Grönwall stability, global Banach–Bielecki Picard
well-posedness, the time-shift cocycle law, strong filtration adaptedness, and the Osgood/Riccati
finite-time blowup obstruction:

1. **Pathwise additive-noise integral equation** (`ProbabilityTheory.SolvesPathwiseAdditiveSDE`):
   pathwise formulation requiring sample-path continuity and the integral identity on
   $\mathbb{R}_{\ge 0}$, together with initial-value evaluation and the zero-drift closed form.
2. **Quantitative Grönwall stability and pathwise uniqueness**
   (`ProbabilityTheory.abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound`,
   `ProbabilityTheory.abs_sub_le_of_solvesPathwiseAdditiveSDE`,
   `LipschitzWith.abs_sub_le_of_solvesPathwiseAdditiveSDE`,
   `ProbabilityTheory.SolvesPathwiseAdditiveSDE.unique`): elementary integrating-factor Grönwall
   estimates in both uniform-bound and compact-interval `sSup` forms, plus pathwise uniqueness.
3. **Global Picard–Bielecki well-posedness, cocycle law, and strong adaptedness**
   (`ProbabilityTheory.picardAdditiveSDE`, `ProbabilityTheory.pathwiseAdditiveSDESolution`,
   `ProbabilityTheory.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution`,
   `ProbabilityTheory.eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE`,
   `ProbabilityTheory.existsUnique_solvesPathwiseAdditiveSDE`,
   `ProbabilityTheory.pathwiseAdditiveSDESolution_add`,
   `ProbabilityTheory.stronglyAdapted_pathwiseAdditiveSDESolution`): Bielecki-weighted contraction
   estimates on $[0, T]$, uniform convergence of Picard iterates, global existence and uniqueness,
   time-shift cocycle identity, and strong $(\mathcal{F}_t)$-adaptedness for continuous adapted
   drivers.
4. **Osgood/Riccati blowup obstruction and non-vacuity witnesses**
   (`ProbabilityTheory.not_exists_solvesPathwiseAdditiveSDE_sq`,
   `ProbabilityTheory.solvesPathwiseAdditiveSDE_exp_id`,
   `ProbabilityTheory.not_solvesPathwiseAdditiveSDE_const_id`): non-existence of global continuous
   solutions for $b(y) = y^2$, $y_0 = 1$, $w \equiv 0$, and explicit separating witnesses.

## Main declarations

* `ProbabilityTheory.SolvesPathwiseAdditiveSDE`,
  `ProbabilityTheory.solvesPathwiseAdditiveSDE_zero_drift`: pathwise additive-noise integral SDE
  predicate and zero-drift characterization.
* `ProbabilityTheory.abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound`,
  `ProbabilityTheory.abs_sub_le_of_solvesPathwiseAdditiveSDE`,
  `LipschitzWith.abs_sub_le_of_solvesPathwiseAdditiveSDE`,
  `ProbabilityTheory.SolvesPathwiseAdditiveSDE.unique`: quantitative Grönwall stability and
  pathwise uniqueness under global Lipschitz drift.
* `ProbabilityTheory.picardAdditiveSDE`, `ProbabilityTheory.pathwiseAdditiveSDESolution`,
  `ProbabilityTheory.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution`,
  `ProbabilityTheory.eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE`,
  `ProbabilityTheory.existsUnique_solvesPathwiseAdditiveSDE`,
  `ProbabilityTheory.pathwiseAdditiveSDESolution_add`,
  `ProbabilityTheory.stronglyAdapted_pathwiseAdditiveSDESolution`: Picard iteration, canonical
  pathwise solution map, global existence/uniqueness, cocycle law, and strong filtration
  adaptedness.
* `ProbabilityTheory.not_exists_solvesPathwiseAdditiveSDE_sq`,
  `ProbabilityTheory.solvesPathwiseAdditiveSDE_exp_id`,
  `ProbabilityTheory.not_solvesPathwiseAdditiveSDE_const_id`: Osgood/Riccati quadratic blowup
  obstruction and nontrivial positive/negative witnesses.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology

section Definition

/-- A trajectory $Y : \mathbb{R}_{\ge 0} \to \mathbb{R}$ solves the pathwise additive-noise
integral SDE with drift $b : \mathbb{R} \to \mathbb{R}$, initial state $y_0 \in \mathbb{R}$, and
driving path $w : \mathbb{R}_{\ge 0} \to \mathbb{R}$ if $Y$ is continuous and satisfies
$Y_t = y_0 + \int_0^t b(Y_s)\,\mathrm{d}s + (w_t - w_0)$ for every $t \ge 0$. -/
def SolvesPathwiseAdditiveSDE (b : ℝ → ℝ) (y₀ : ℝ) (w Y : ℝ≥0 → ℝ) : Prop :=
  Continuous Y ∧
    ∀ t : ℝ≥0, Y t = y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + (w t - w 0)

/-- Definitional equation unfolding `ProbabilityTheory.SolvesPathwiseAdditiveSDE`. -/
lemma solvesPathwiseAdditiveSDE_def (b : ℝ → ℝ) (y₀ : ℝ) (w Y : ℝ≥0 → ℝ) :
    SolvesPathwiseAdditiveSDE b y₀ w Y = (Continuous Y ∧
      ∀ t : ℝ≥0, Y t = y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + (w t - w 0)) := rfl

/-- Logical characterization of `ProbabilityTheory.SolvesPathwiseAdditiveSDE` as path continuity
together with the pathwise additive-noise integral identity at every nonnegative time. -/
@[simp, grind =] lemma solvesPathwiseAdditiveSDE_iff {b : ℝ → ℝ} {y₀ : ℝ} {w Y : ℝ≥0 → ℝ} :
    SolvesPathwiseAdditiveSDE b y₀ w Y ↔ Continuous Y ∧
      ∀ t : ℝ≥0, Y t = y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + (w t - w 0) := Iff.rfl

namespace SolvesPathwiseAdditiveSDE

variable {b : ℝ → ℝ} {y₀ : ℝ} {w Y : ℝ≥0 → ℝ}

/-- Sample-path continuity of a solution to the pathwise additive-noise integral SDE. -/
protected lemma continuous (hY : SolvesPathwiseAdditiveSDE b y₀ w Y) : Continuous Y := hY.1

/-- Pointwise integral identity of a solution to the pathwise additive-noise integral SDE. -/
protected lemma eq_at (hY : SolvesPathwiseAdditiveSDE b y₀ w Y) (t : ℝ≥0) :
    Y t = y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + (w t - w 0) := hY.2 t

/-- Every pathwise additive-noise SDE solution starts at $Y_0 = y_0$. -/
protected lemma apply_zero (hY : SolvesPathwiseAdditiveSDE b y₀ w Y) : Y 0 = y₀ := by
  simpa using hY.eq_at 0

/-- Congruence of `ProbabilityTheory.SolvesPathwiseAdditiveSDE` under pointwise equality of the
drift, driving trajectory, and solution trajectory. -/
lemma congr {b' : ℝ → ℝ} {w' Y' : ℝ≥0 → ℝ} (hY : SolvesPathwiseAdditiveSDE b y₀ w Y)
    (hb : ∀ y, b y = b' y) (hw : ∀ t, w t = w' t) (hYY' : ∀ t, Y t = Y' t) :
    SolvesPathwiseAdditiveSDE b' y₀ w' Y' := by
  have hYeq : Y = Y' := funext hYY'
  subst hYeq
  refine ⟨hY.continuous, fun t ↦ ?_⟩
  simpa [hb, hw] using hY.eq_at t

end SolvesPathwiseAdditiveSDE

/-- For zero drift $b \equiv 0$ and a continuous driving trajectory $w$, the unique pathwise
additive-noise SDE solution starting at $y_0$ is the shifted trajectory
$t \mapsto y_0 + (w_t - w_0)$. -/
theorem solvesPathwiseAdditiveSDE_zero_drift {y₀ : ℝ} {w Y : ℝ≥0 → ℝ} (hw : Continuous w) :
    SolvesPathwiseAdditiveSDE 0 y₀ w Y ↔ ∀ t : ℝ≥0, Y t = y₀ + (w t - w 0) := by
  constructor
  · intro hY t
    simpa using hY.eq_at t
  · intro hY
    have hYeq : Y = fun t ↦ y₀ + (w t - w 0) := funext hY
    rw [hYeq, solvesPathwiseAdditiveSDE_iff]
    exact ⟨continuous_const.add (hw.sub continuous_const), fun t ↦ by simp⟩

end Definition

section Stability

private lemma continuous_of_lipschitz_bound {b : ℝ → ℝ} {K : ℝ}
    (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|) : Continuous b := by
  have hlip : LipschitzWith (Real.toNNReal (max K 0)) b := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.coe_toNNReal (max K 0) (le_max_right K 0), Real.dist_eq, Real.dist_eq]
    exact (hb y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (abs_nonneg _))
  exact hlip.continuous

private lemma gronwall_integrating_factor {u : ℝ → ℝ} {K C T : ℝ}
    (hu_cont : Continuous u) (hK : 0 ≤ K)
    (hu_le : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ C + K * ∫ s in (0 : ℝ)..t, u s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u t ≤ Real.exp (K * t) * C := by
  rcases hK.eq_or_lt with rfl | hK_pos
  · simpa using hu_le t ht
  · let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, u s
    let F : ℝ → ℝ := fun r ↦ Real.exp (-K * r) * I r
    have hI_cont : Continuous I :=
      intervalIntegral.continuous_primitive (fun a b ↦ hu_cont.intervalIntegrable a b) 0
    have hF_deriv : ∀ r : ℝ,
        HasDerivAt F (Real.exp (-K * r) * (u r - K * I r)) r := fun r ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-K * x)) (Real.exp (-K * r) * (-K)) r := by
        simpa using ((hasDerivAt_id r).const_mul (-K)).exp
      have h2 : HasDerivAt I (u r) r := (hu_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
      convert h1.mul h2 using 1
      ring
    have hF'_cont : Continuous (fun r ↦ Real.exp (-K * r) * (u r - K * I r)) := by fun_prop
    have hftc : ∫ r in (0 : ℝ)..t, Real.exp (-K * r) * (u r - K * I r) = F t - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hF_deriv r) (hF'_cont.intervalIntegrable 0 t)
    have hF0 : F 0 = 0 := by simp [F, I]
    have hmono : ∫ r in (0 : ℝ)..t, Real.exp (-K * r) * (u r - K * I r) ≤
        ∫ r in (0 : ℝ)..t, C * Real.exp (-K * r) := by
      refine intervalIntegral.integral_mono_on ht.1
        (hF'_cont.intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun r ↦ C * Real.exp (-K * r)).intervalIntegrable 0 t)
        fun r hr ↦ ?_
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
      have hur : u r - K * I r ≤ C := by linarith [hu_le r hrT]
      nlinarith [Real.exp_pos (-K * r)]
    have hexp_int : ∫ r in (0 : ℝ)..t, C * Real.exp (-K * r) =
        C / K * (1 - Real.exp (-K * t)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) (neg_ne_zero.mpr hK_pos.ne'),
        integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hK_pos.ne']
      ring
    have hFt_le : Real.exp (-K * t) * I t ≤ C / K * (1 - Real.exp (-K * t)) := by
      linarith [hftc, hF0, hmono, hexp_int]
    have hKIt_le : K * I t ≤ C * (Real.exp (K * t) - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hFt_le (mul_nonneg hK (Real.exp_nonneg (K * t)))
      have hprod : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
        rw [← Real.exp_add]; simp
      have lhs_eq : K * Real.exp (K * t) * (Real.exp (-K * t) * I t) = K * I t := by
        calc K * Real.exp (K * t) * (Real.exp (-K * t) * I t)
            = K * (Real.exp (K * t) * Real.exp (-K * t)) * I t := by ring
          _ = K * I t := by rw [hprod]; ring
      have rhs_eq : K * Real.exp (K * t) * (C / K * (1 - Real.exp (-K * t))) =
          C * (Real.exp (K * t) - 1) := by
        calc K * Real.exp (K * t) * (C / K * (1 - Real.exp (-K * t)))
            = (K * (C / K)) * (Real.exp (K * t) - Real.exp (K * t) * Real.exp (-K * t)) := by ring
          _ = C * (Real.exp (K * t) - 1) := by
              rw [hprod, mul_div_cancel₀ C hK_pos.ne']
      linarith
    have hut := hu_le t ht
    dsimp [I] at hKIt_le
    linarith

/-- Quantitative Grönwall stability for pathwise additive-noise integral SDEs under a uniform
horizon bound $\Delta$ on the driving increment discrepancy: if $b$ is $K$-Lipschitz ($K \ge 0$),
$Y_1, Y_2$ solve the pathwise SDEs driven by $w_1, w_2$ from $y_1, y_2$, and
$|(w_1(s) - w_1(0)) - (w_2(s) - w_2(0))| \le \Delta$ for all $s \le T$, then
$|Y_1(t) - Y_2(t)| \le e^{K t}(|y_1 - y_2| + \Delta)$ for all $t \le T$. -/
theorem abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    {y₁ y₂ : ℝ} {w₁ w₂ Y₁ Y₂ : ℝ≥0 → ℝ}
    (hY₁ : SolvesPathwiseAdditiveSDE b y₁ w₁ Y₁)
    (hY₂ : SolvesPathwiseAdditiveSDE b y₂ w₂ Y₂)
    {T : ℝ≥0} {Δ : ℝ}
    (hΔ : ∀ s ≤ T, |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)| ≤ Δ)
    {t : ℝ≥0} (ht : t ≤ T) :
    |Y₁ t - Y₂ t| ≤ Real.exp (K * (t : ℝ)) * (|y₁ - y₂| + Δ) := by
  have hb_cont : Continuous b := continuous_of_lipschitz_bound hb
  let u : ℝ → ℝ := fun r ↦ |Y₁ r.toNNReal - Y₂ r.toNNReal|
  have hu_cont : Continuous u :=
    continuous_abs.comp ((hY₁.continuous.comp continuous_real_toNNReal).sub
      (hY₂.continuous.comp continuous_real_toNNReal))
  have hu_bound : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      u r ≤ (|y₁ - y₂| + Δ) + K * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    let r₀ : ℝ≥0 := r.toNNReal
    have hr₀_coe : (r₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hr₀_le : r₀ ≤ T := by exact_mod_cast hr₀_coe.le.trans hr.2
    have hdiff : Y₁ r₀ - Y₂ r₀ = (y₁ - y₂) +
        ((∫ s in (0 : ℝ)..r, b (Y₁ s.toNNReal)) - ∫ s in (0 : ℝ)..r, b (Y₂ s.toNNReal)) +
        ((w₁ r₀ - w₁ 0) - (w₂ r₀ - w₂ 0)) := by
      have h1 := hY₁.eq_at r₀
      have h2 := hY₂.eq_at r₀
      rw [hr₀_coe] at h1 h2
      linarith
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ b (Y₁ s.toNNReal)) volume 0 r :=
      (hb_cont.comp (hY₁.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 r
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ b (Y₂ s.toNNReal)) volume 0 r :=
      (hb_cont.comp (hY₂.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 r
    rw [← intervalIntegral.integral_sub hint1 hint2] at hdiff
    have habs1 : |Y₁ r₀ - Y₂ r₀| ≤ |y₁ - y₂| +
        |∫ s in (0 : ℝ)..r, (b (Y₁ s.toNNReal) - b (Y₂ s.toNNReal))| +
        |(w₁ r₀ - w₁ 0) - (w₂ r₀ - w₂ 0)| := by
      rw [hdiff]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have habs_int : |∫ s in (0 : ℝ)..r, (b (Y₁ s.toNNReal) - b (Y₂ s.toNNReal))| ≤
        K * ∫ s in (0 : ℝ)..r, u s := by
      calc |∫ s in (0 : ℝ)..r, (b (Y₁ s.toNNReal) - b (Y₂ s.toNNReal))|
          ≤ ∫ s in (0 : ℝ)..r, |b (Y₁ s.toNNReal) - b (Y₂ s.toNNReal)| :=
            intervalIntegral.abs_integral_le_integral_abs hr.1
        _ ≤ ∫ s in (0 : ℝ)..r, K * u s := by
            refine intervalIntegral.integral_mono_on hr.1
              ((continuous_abs.comp ((hb_cont.comp
                (hY₁.continuous.comp continuous_real_toNNReal)).sub
                (hb_cont.comp (hY₂.continuous.comp continuous_real_toNNReal)))).intervalIntegrable
                0 r)
              ((hu_cont.const_mul K).intervalIntegrable 0 r)
              fun s _ ↦ hb _ _
        _ = K * ∫ s in (0 : ℝ)..r, u s := intervalIntegral.integral_const_mul K _
    have hw_le : |(w₁ r₀ - w₁ 0) - (w₂ r₀ - w₂ 0)| ≤ Δ := hΔ r₀ hr₀_le
    dsimp [u, r₀] at habs1 ⊢
    linarith
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa [u] using gronwall_integrating_factor hu_cont hK hu_bound ht_mem

/-- Quantitative Grönwall stability for pathwise additive-noise integral SDEs with continuous
driving paths $w_1, w_2$: on $[0, T]$,
$|Y_1(t) - Y_2(t)| \le e^{K t}\bigl(|y_1 - y_2| + \sup_{s \in [0, T]}
|(w_1(s) - w_1(0)) - (w_2(s) - w_2(0))|\bigr)$. -/
theorem abs_sub_le_of_solvesPathwiseAdditiveSDE {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    {y₁ y₂ : ℝ} {w₁ w₂ Y₁ Y₂ : ℝ≥0 → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hY₁ : SolvesPathwiseAdditiveSDE b y₁ w₁ Y₁)
    (hY₂ : SolvesPathwiseAdditiveSDE b y₂ w₂ Y₂)
    {T t : ℝ≥0} (ht : t ≤ T) :
    |Y₁ t - Y₂ t| ≤ Real.exp (K * (t : ℝ)) * (|y₁ - y₂| +
      sSup ((fun s : ℝ≥0 ↦ |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)|) '' Icc 0 T)) := by
  let g : ℝ≥0 → ℝ := fun s ↦ |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)|
  have hg_cont : Continuous g :=
    continuous_abs.comp ((hw₁.sub continuous_const).sub (hw₂.sub continuous_const))
  have hIcc_nonempty : (Icc (0 : ℝ≥0) T).Nonempty := nonempty_Icc.mpr (by positivity)
  have h_bdd : BddAbove (g '' Icc (0 : ℝ≥0) T) := (isCompact_Icc.image hg_cont).bddAbove
  rcases isCompact_Icc.exists_isMaxOn hIcc_nonempty hg_cont.continuousOn with ⟨s₀, hs₀, hmax⟩
  have hmax_eq : g s₀ = sSup (g '' Icc (0 : ℝ≥0) T) :=
    le_antisymm (le_csSup h_bdd (mem_image_of_mem g hs₀))
      (csSup_le (hIcc_nonempty.image g) (forall_mem_image.mpr hmax))
  rw [← hmax_eq]
  exact abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound hK hb hY₁ hY₂
    (fun s hs ↦ hmax ⟨by positivity, hs⟩) ht

/-- `LipschitzWith` specialization of quantitative Grönwall stability
`ProbabilityTheory.abs_sub_le_of_solvesPathwiseAdditiveSDE`. -/
theorem _root_.LipschitzWith.abs_sub_le_of_solvesPathwiseAdditiveSDE {b : ℝ → ℝ} {K : ℝ≥0}
    (hb : LipschitzWith K b) {y₁ y₂ : ℝ} {w₁ w₂ Y₁ Y₂ : ℝ≥0 → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hY₁ : SolvesPathwiseAdditiveSDE b y₁ w₁ Y₁)
    (hY₂ : SolvesPathwiseAdditiveSDE b y₂ w₂ Y₂)
    {T t : ℝ≥0} (ht : t ≤ T) :
    |Y₁ t - Y₂ t| ≤ Real.exp ((K : ℝ) * (t : ℝ)) * (|y₁ - y₂| +
      sSup ((fun s : ℝ≥0 ↦ |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)|) '' Icc 0 T)) :=
  ProbabilityTheory.abs_sub_le_of_solvesPathwiseAdditiveSDE K.coe_nonneg
    (fun z₁ z₂ ↦ by simpa [Real.dist_eq] using hb.dist_le_mul z₁ z₂) hw₁ hw₂ hY₁ hY₂ ht

/-- Pathwise uniqueness for the additive-noise integral SDE under a $K$-Lipschitz drift ($K \ge 0$):
any two solutions starting at $y_0$ driven by the same path $w$ coincide everywhere on
$\mathbb{R}_{\ge 0}$. -/
theorem SolvesPathwiseAdditiveSDE.unique {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    {y₀ : ℝ} {w Y₁ Y₂ : ℝ≥0 → ℝ}
    (hY₁ : SolvesPathwiseAdditiveSDE b y₀ w Y₁)
    (hY₂ : SolvesPathwiseAdditiveSDE b y₀ w Y₂) : Y₁ = Y₂ := by
  ext t
  have hle := abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound hK hb hY₁ hY₂
    (T := t) (Δ := 0) (fun _ _ ↦ by simp) le_rfl
  rw [sub_self, abs_zero, add_zero, mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- `LipschitzWith` specialization of `ProbabilityTheory.SolvesPathwiseAdditiveSDE.unique`. -/
theorem _root_.LipschitzWith.unique_solvesPathwiseAdditiveSDE {b : ℝ → ℝ} {K : ℝ≥0}
    (hb : LipschitzWith K b) {y₀ : ℝ} {w Y₁ Y₂ : ℝ≥0 → ℝ}
    (hY₁ : SolvesPathwiseAdditiveSDE b y₀ w Y₁)
    (hY₂ : SolvesPathwiseAdditiveSDE b y₀ w Y₂) : Y₁ = Y₂ :=
  hY₁.unique K.coe_nonneg (fun z₁ z₂ ↦ by simpa [Real.dist_eq] using hb.dist_le_mul z₁ z₂) hY₂

end Stability

section WellPosedness

/-- Picard iteration sequence for the pathwise additive-noise integral SDE:
$Y_t^{[0]} = y_0$ and
$Y_t^{[n+1]} = y_0 + \int_0^t b(Y_s^{[n]})\,\mathrm{d}s + (w_t - w_0)$. -/
noncomputable def picardAdditiveSDE (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) : ℕ → ℝ≥0 → ℝ
  | 0 => fun _ ↦ y₀
  | n + 1 => fun t ↦
      y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (picardAdditiveSDE b y₀ w n s.toNNReal)) + (w t - w 0)

/-- Definitional recursion equality for `ProbabilityTheory.picardAdditiveSDE`. -/
lemma picardAdditiveSDE_def (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) :
    picardAdditiveSDE b y₀ w = Nat.rec (fun _ ↦ y₀) (fun _ Yn t ↦
      y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (Yn s.toNNReal)) + (w t - w 0)) := by
  ext n t
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have hfun : picardAdditiveSDE b y₀ w n =
        Nat.rec (fun _ ↦ y₀) (fun _ Yn u ↦
          y₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Yn s.toNNReal)) + (w u - w 0)) n := funext ih
    simp [picardAdditiveSDE, hfun]

/-- Zeroth Picard iterate of `ProbabilityTheory.picardAdditiveSDE` is constantly $y_0$. -/
@[simp, grind =] lemma picardAdditiveSDE_zero (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    picardAdditiveSDE b y₀ w 0 t = y₀ := rfl

/-- Successor step of `ProbabilityTheory.picardAdditiveSDE` updating via the drift integral and
driving path increment. -/
@[simp, grind =]
lemma picardAdditiveSDE_succ (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) :
    picardAdditiveSDE b y₀ w (n + 1) t =
      y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (picardAdditiveSDE b y₀ w n s.toNNReal)) + (w t - w 0) :=
  rfl

/-- Every Picard iterate of `ProbabilityTheory.picardAdditiveSDE` takes value $y_0$ at $t = 0$. -/
@[simp, grind =] lemma picardAdditiveSDE_apply_zero (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) (n : ℕ) :
    picardAdditiveSDE b y₀ w n 0 = y₀ := by cases n <;> simp

/-- Canonical pathwise solution trajectory $\Phi(y_0, w)$ of the additive-noise integral SDE,
defined pointwise as the limit of the Picard iterates `ProbabilityTheory.picardAdditiveSDE`. -/
noncomputable def pathwiseAdditiveSDESolution (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun n ↦ picardAdditiveSDE b y₀ w n t)

/-- Definitional function equality for `ProbabilityTheory.pathwiseAdditiveSDESolution`. -/
lemma pathwiseAdditiveSDESolution_def (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) :
    pathwiseAdditiveSDESolution b y₀ w =
      fun t ↦ limUnder atTop (fun n ↦ picardAdditiveSDE b y₀ w n t) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pathwiseAdditiveSDESolution` as a limit of Picard
iterates. -/
lemma pathwiseAdditiveSDESolution_apply (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    pathwiseAdditiveSDESolution b y₀ w t =
      limUnder atTop (fun n ↦ picardAdditiveSDE b y₀ w n t) := rfl

/-- The canonical pathwise solution `ProbabilityTheory.pathwiseAdditiveSDESolution` starts at
$y_0$ when $t = 0$. -/
@[simp, grind =] lemma pathwiseAdditiveSDESolution_apply_zero (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) :
    pathwiseAdditiveSDESolution b y₀ w 0 = y₀ := by
  simpa [pathwiseAdditiveSDESolution_apply] using
    (tendsto_const_nhds (x := y₀) (f := atTop (α := ℕ))).limUnder_eq

private lemma continuous_picardAdditiveSDE {b : ℝ → ℝ} (hb : Continuous b) (y₀ : ℝ)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) : ∀ n : ℕ, Continuous (picardAdditiveSDE b y₀ w n)
  | 0 => continuous_const
  | n + 1 => by
    have ih := continuous_picardAdditiveSDE hb y₀ hw n
    have hprim : Continuous (fun r : ℝ ↦
        ∫ s in (0 : ℝ)..r, b (picardAdditiveSDE b y₀ w n s.toNNReal)) :=
      intervalIntegral.continuous_primitive
        (fun a c ↦ (hb.comp (ih.comp continuous_real_toNNReal)).intervalIntegrable a c) 0
    have hcomp : Continuous (fun t : ℝ≥0 ↦
        ∫ s in (0 : ℝ)..(t : ℝ), b (picardAdditiveSDE b y₀ w n s.toNNReal)) :=
      hprim.comp NNReal.continuous_coe
    exact (continuous_const.add hcomp).add (hw.sub continuous_const)

private lemma bielecki_picard_step_bound {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      Real.exp (-(K + 1) * (t : ℝ)) *
          |picardAdditiveSDE b y₀ w (n + 1) t - picardAdditiveSDE b y₀ w n t| ≤
        M * (K / (K + 1)) ^ n := by
  have hb_cont : Continuous b := continuous_of_lipschitz_bound hb
  let g₀ : ℝ≥0 → ℝ := fun t ↦
    Real.exp (-(K + 1) * (t : ℝ)) *
      |picardAdditiveSDE b y₀ w 1 t - picardAdditiveSDE b y₀ w 0 t|
  have hg₀_cont : Continuous g₀ := by
    have h1 := continuous_picardAdditiveSDE hb_cont y₀ hw 1
    have h0 := continuous_picardAdditiveSDE hb_cont y₀ hw 0
    exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (continuous_abs.comp (h1.sub h0))
  have hIcc_ne : (Icc (0 : ℝ≥0) T).Nonempty := nonempty_Icc.mpr (by positivity)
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
    have hlam_pos : 0 < K + 1 := by linarith
    have h_sub : picardAdditiveSDE b y₀ w (n + 2) t - picardAdditiveSDE b y₀ w (n + 1) t =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (b (picardAdditiveSDE b y₀ w (n + 1) s.toNNReal) -
            b (picardAdditiveSDE b y₀ w n s.toNNReal)) := by
      have hc1 := continuous_picardAdditiveSDE hb_cont y₀ hw (n + 1)
      have hc0 := continuous_picardAdditiveSDE hb_cont y₀ hw n
      have hi1 : IntervalIntegrable
          (fun s : ℝ ↦ b (picardAdditiveSDE b y₀ w (n + 1) s.toNNReal)) volume 0 (t : ℝ) :=
        (hb_cont.comp (hc1.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
      have hi0 : IntervalIntegrable
          (fun s : ℝ ↦ b (picardAdditiveSDE b y₀ w n s.toNNReal)) volume 0 (t : ℝ) :=
        (hb_cont.comp (hc0.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
      have halg : picardAdditiveSDE b y₀ w (n + 2) t - picardAdditiveSDE b y₀ w (n + 1) t =
          (∫ s in (0 : ℝ)..(t : ℝ), b (picardAdditiveSDE b y₀ w (n + 1) s.toNNReal)) -
            ∫ s in (0 : ℝ)..(t : ℝ), b (picardAdditiveSDE b y₀ w n s.toNNReal) := by
        rw [picardAdditiveSDE_succ, picardAdditiveSDE_succ]
        ring
      rw [halg, ← intervalIntegral.integral_sub hi1 hi0]
    have habs_int : |picardAdditiveSDE b y₀ w (n + 2) t - picardAdditiveSDE b y₀ w (n + 1) t| ≤
        K * (M * (K / (K + 1)) ^ n) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((K + 1) * s) := by
      have hc1 := continuous_picardAdditiveSDE hb_cont y₀ hw (n + 1)
      have hc0 := continuous_picardAdditiveSDE hb_cont y₀ hw n
      rw [h_sub]
      calc |∫ s in (0 : ℝ)..(t : ℝ),
            (b (picardAdditiveSDE b y₀ w (n + 1) s.toNNReal) -
              b (picardAdditiveSDE b y₀ w n s.toNNReal))|
          ≤ ∫ s in (0 : ℝ)..(t : ℝ),
              |b (picardAdditiveSDE b y₀ w (n + 1) s.toNNReal) -
                b (picardAdditiveSDE b y₀ w n s.toNNReal)| :=
            intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ),
              K * (M * (K / (K + 1)) ^ n) * Real.exp ((K + 1) * s) := by
            refine intervalIntegral.integral_mono_on t.coe_nonneg
              ((continuous_abs.comp ((hb_cont.comp (hc1.comp continuous_real_toNNReal)).sub
                (hb_cont.comp (hc0.comp continuous_real_toNNReal)))).intervalIntegrable 0 (t : ℝ))
              ((by fun_prop : Continuous fun s : ℝ ↦
                K * (M * (K / (K + 1)) ^ n) * Real.exp ((K + 1) * s)).intervalIntegrable 0 (t : ℝ))
              fun s hs ↦ ?_
            have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
            have hs_le_T : (s.toNNReal : ℝ) ≤ (T : ℝ) :=
              hs_coe.le.trans (hs.2.trans (NNReal.coe_le_coe.mpr ht.2))
            have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) T :=
              ⟨by positivity, NNReal.coe_le_coe.mp hs_le_T⟩
            have hstep := ih s.toNNReal hs_mem
            rw [hs_coe] at hstep
            have hmul_exp := mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg ((K + 1) * s))
            have hexp_cancel : Real.exp (-(K + 1) * s) * Real.exp ((K + 1) * s) = 1 := by
              rw [← Real.exp_add]
              have hzero : -(K + 1) * s + (K + 1) * s = 0 := by ring
              rw [hzero, Real.exp_zero]
            have hlhs_cancel :
                Real.exp (-(K + 1) * s) *
                  |picardAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                    picardAdditiveSDE b y₀ w n s.toNNReal| *
                  Real.exp ((K + 1) * s) =
                |picardAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                  picardAdditiveSDE b y₀ w n s.toNNReal| := by
              calc Real.exp (-(K + 1) * s) *
                    |picardAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                      picardAdditiveSDE b y₀ w n s.toNNReal| *
                    Real.exp ((K + 1) * s)
                  = (Real.exp (-(K + 1) * s) * Real.exp ((K + 1) * s)) *
                      |picardAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                        picardAdditiveSDE b y₀ w n s.toNNReal| := by ring
                _ = |picardAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                      picardAdditiveSDE b y₀ w n s.toNNReal| := by rw [hexp_cancel, one_mul]
            have hdiff_le :
                |picardAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                    picardAdditiveSDE b y₀ w n s.toNNReal| ≤
                  (M * (K / (K + 1)) ^ n) * Real.exp ((K + 1) * s) := by
              linarith [hmul_exp, hlhs_cancel]
            exact (hb _ _).trans (by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hdiff_le hK)
        _ = K * (M * (K / (K + 1)) ^ n) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((K + 1) * s) :=
            intervalIntegral.integral_const_mul _ _
    have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((K + 1) * s) =
        (Real.exp ((K + 1) * (t : ℝ)) - 1) / (K + 1) := by
      rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hlam_pos.ne',
        integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hlam_pos.ne']
    have hmul_w := mul_le_mul_of_nonneg_left habs_int (Real.exp_nonneg (-(K + 1) * (t : ℝ)))
    rw [hexp_int] at hmul_w
    have hexp_prod : Real.exp (-(K + 1) * (t : ℝ)) * Real.exp ((K + 1) * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have hzero : -(K + 1) * (t : ℝ) + (K + 1) * (t : ℝ) = 0 := by ring
      rw [hzero, Real.exp_zero]
    have h_one_sub : Real.exp (-(K + 1) * (t : ℝ)) * (Real.exp ((K + 1) * (t : ℝ)) - 1) ≤ 1 := by
      have hexp_nn : 0 ≤ Real.exp (-(K + 1) * (t : ℝ)) := Real.exp_nonneg _
      nlinarith [hexp_prod, hexp_nn]
    have hcoeff_nn : 0 ≤ K / (K + 1) * (M * (K / (K + 1)) ^ n) := by positivity
    calc Real.exp (-(K + 1) * (t : ℝ)) *
          |picardAdditiveSDE b y₀ w (n + 2) t - picardAdditiveSDE b y₀ w (n + 1) t|
        ≤ Real.exp (-(K + 1) * (t : ℝ)) *
            (K * (M * (K / (K + 1)) ^ n) * ((Real.exp ((K + 1) * (t : ℝ)) - 1) / (K + 1))) :=
          hmul_w
      _ = (K / (K + 1) * (M * (K / (K + 1)) ^ n)) *
            (Real.exp (-(K + 1) * (t : ℝ)) * (Real.exp ((K + 1) * (t : ℝ)) - 1)) := by
          field_simp [hlam_pos.ne']
      _ ≤ (K / (K + 1) * (M * (K / (K + 1)) ^ n)) * 1 :=
          mul_le_mul_of_nonneg_left h_one_sub hcoeff_nn
      _ = M * (K / (K + 1)) ^ (n + 1) := by rw [pow_succ]; ring

private lemma tendstoUniformlyOn_picardAdditiveSDE {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    TendstoUniformlyOn (picardAdditiveSDE b y₀ w)
      (pathwiseAdditiveSDESolution b y₀ w) atTop (Icc (0 : ℝ≥0) T) := by
  rcases bielecki_picard_step_bound hK hb y₀ hw T with ⟨M, hM, hstep⟩
  let r : ℝ := K / (K + 1)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by linarith : 0 < K + 1)).mpr (by linarith)
  let C : ℝ := Real.exp ((K + 1) * (T : ℝ)) * M
  have hdist_step : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (picardAdditiveSDE b y₀ w n t) (picardAdditiveSDE b y₀ w (n + 1) t) ≤ C * r ^ n := by
    intro n t ht
    have h1 := mul_le_mul_of_nonneg_left (hstep n t ht) (Real.exp_nonneg ((K + 1) * (T : ℝ)))
    have hexp_ge : 1 ≤ Real.exp ((K + 1) * (T : ℝ)) * Real.exp (-(K + 1) * (t : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
      nlinarith
    rw [Real.dist_eq, abs_sub_comm]
    have habs_nn : 0 ≤ |picardAdditiveSDE b y₀ w (n + 1) t - picardAdditiveSDE b y₀ w n t| :=
      abs_nonneg _
    calc |picardAdditiveSDE b y₀ w (n + 1) t - picardAdditiveSDE b y₀ w n t|
        ≤ (Real.exp ((K + 1) * (T : ℝ)) * Real.exp (-(K + 1) * (t : ℝ))) *
            |picardAdditiveSDE b y₀ w (n + 1) t - picardAdditiveSDE b y₀ w n t| :=
          le_mul_of_one_le_left habs_nn hexp_ge
      _ = Real.exp ((K + 1) * (T : ℝ)) *
            (Real.exp (-(K + 1) * (t : ℝ)) *
              |picardAdditiveSDE b y₀ w (n + 1) t - picardAdditiveSDE b y₀ w n t|) := by ring
      _ ≤ Real.exp ((K + 1) * (T : ℝ)) * (M * r ^ n) := h1
      _ = C * r ^ n := by ring
  have hpt : ∀ t ∈ Icc (0 : ℝ≥0) T,
      Tendsto (fun n ↦ picardAdditiveSDE b y₀ w n t) atTop
        (𝓝 (pathwiseAdditiveSDESolution b y₀ w t)) := by
    intro t ht
    have hcauchy : CauchySeq (fun n ↦ picardAdditiveSDE b y₀ w n t) :=
      cauchySeq_of_le_geometric r C hr_lt (fun n ↦ hdist_step n t ht)
    exact hcauchy.tendsto_limUnder
  have htail : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (picardAdditiveSDE b y₀ w n t) (pathwiseAdditiveSDESolution b y₀ w t) ≤
        C * r ^ n / (1 - r) := fun n t ht ↦
    dist_le_of_le_geometric_of_tendsto r C hr_lt (fun k ↦ hdist_step k t ht) (hpt t ht) n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim0 : Tendsto (fun n : ℕ ↦ C * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C).div_const (1 - r)
  filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm]
  exact (htail n t ht).trans_lt hn

/-- Global pathwise existence: for a $K$-Lipschitz drift $b$ ($K \ge 0$), initial state $y_0$, and
continuous driving path $w$, `ProbabilityTheory.pathwiseAdditiveSDESolution` solves the pathwise
additive-noise integral SDE on $\mathbb{R}_{\ge 0}$. -/
theorem solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    SolvesPathwiseAdditiveSDE b y₀ w (pathwiseAdditiveSDESolution b y₀ w) := by
  have hb_cont : Continuous b := continuous_of_lipschitz_bound hb
  have hY_contOn : ∀ T : ℝ≥0,
      ContinuousOn (pathwiseAdditiveSDESolution b y₀ w) (Icc (0 : ℝ≥0) T) := fun T ↦
    (tendstoUniformlyOn_picardAdditiveSDE hK hb y₀ hw T).continuousOn
      (Frequently.of_forall fun n ↦ (continuous_picardAdditiveSDE hb_cont y₀ hw n).continuousOn)
  have hY_cont : Continuous (pathwiseAdditiveSDESolution b y₀ w) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hnhds : Icc (0 : ℝ≥0) (t + 1) ∈ 𝓝 t :=
      mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨by positivity, le_of_lt hs⟩
    exact (hY_contOn (t + 1)).continuousAt hnhds
  refine ⟨hY_cont, fun t ↦ ?_⟩
  have hunif := tendstoUniformlyOn_picardAdditiveSDE hK hb y₀ hw t
  have hpt_t : Tendsto (fun n ↦ picardAdditiveSDE b y₀ w n t) atTop
      (𝓝 (pathwiseAdditiveSDESolution b y₀ w t)) :=
    hunif.tendsto_at ⟨by positivity, le_rfl⟩
  have hint_conv : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ), b (picardAdditiveSDE b y₀ w n s.toNNReal)) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), b (pathwiseAdditiveSDESolution b y₀ w s.toNNReal))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < (K + 1) * ((t : ℝ) + 1) := by positivity
    have hε' : 0 < ε / ((K + 1) * ((t : ℝ) + 1)) := div_pos hε hpos
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (ε / ((K + 1) * ((t : ℝ) + 1))) hε'] with n hn
    have hcn := continuous_picardAdditiveSDE hb_cont y₀ hw n
    have hi_n : IntervalIntegrable
        (fun s : ℝ ↦ b (picardAdditiveSDE b y₀ w n s.toNNReal)) volume 0 (t : ℝ) :=
      (hb_cont.comp (hcn.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
    have hi_Y : IntervalIntegrable
        (fun s : ℝ ↦ b (pathwiseAdditiveSDESolution b y₀ w s.toNNReal)) volume 0 (t : ℝ) :=
      (hb_cont.comp (hY_cont.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_n hi_Y]
    have hnorm_le :
        ‖∫ s in (0 : ℝ)..(t : ℝ),
          (b (picardAdditiveSDE b y₀ w n s.toNNReal) -
            b (pathwiseAdditiveSDESolution b y₀ w s.toNNReal))‖ ≤
          K * (ε / ((K + 1) * ((t : ℝ) + 1))) * |(t : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le t.coe_nonneg] at hs
      have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) t :=
        ⟨by positivity, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      have hdist_s : |picardAdditiveSDE b y₀ w n s.toNNReal -
          pathwiseAdditiveSDESolution b y₀ w s.toNNReal| ≤
            ε / ((K + 1) * ((t : ℝ) + 1)) := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (hn s.toNNReal hs_mem).le
      rw [Real.norm_eq_abs]
      exact (hb _ _).trans (mul_le_mul_of_nonneg_left hdist_s hK)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hnorm_le
    have hstrict : K * (ε / ((K + 1) * ((t : ℝ) + 1))) * (t : ℝ) < ε := by
      have hnum : K * (t : ℝ) < (K + 1) * ((t : ℝ) + 1) := by nlinarith [t.coe_nonneg, hK]
      calc K * (ε / ((K + 1) * ((t : ℝ) + 1))) * (t : ℝ)
          = ε * ((K * (t : ℝ)) / ((K + 1) * ((t : ℝ) + 1))) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr hnum) hε
        _ = ε := mul_one ε
    exact hnorm_le.trans_lt hstrict
  have hrhs_conv : Tendsto
      (fun n ↦ y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (picardAdditiveSDE b y₀ w n s.toNNReal)) +
        (w t - w 0))
      atTop
      (𝓝 (y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (pathwiseAdditiveSDESolution b y₀ w s.toNNReal)) +
        (w t - w 0))) :=
    (tendsto_const_nhds.add hint_conv).add tendsto_const_nhds
  have hlhs_conv : Tendsto (fun n ↦ picardAdditiveSDE b y₀ w (n + 1) t) atTop
      (𝓝 (pathwiseAdditiveSDESolution b y₀ w t)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpt_t
  exact tendsto_nhds_unique hlhs_conv hrhs_conv

/-- `LipschitzWith` specialization of
`ProbabilityTheory.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution`. -/
theorem _root_.LipschitzWith.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
    {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (y₀ : ℝ)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    SolvesPathwiseAdditiveSDE b y₀ w (pathwiseAdditiveSDESolution b y₀ w) :=
  ProbabilityTheory.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution K.coe_nonneg
    (fun z₁ z₂ ↦ by simpa [Real.dist_eq] using hb.dist_le_mul z₁ z₂) y₀ hw

/-- Any solution of the pathwise additive-noise integral SDE with $K$-Lipschitz drift ($K \ge 0$)
and continuous driver $w$ equals `ProbabilityTheory.pathwiseAdditiveSDESolution`. -/
theorem eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    {y₀ : ℝ} {w Y : ℝ≥0 → ℝ} (hw : Continuous w)
    (hY : SolvesPathwiseAdditiveSDE b y₀ w Y) :
    Y = pathwiseAdditiveSDESolution b y₀ w :=
  hY.unique hK hb (solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution hK hb y₀ hw)

/-- `LipschitzWith` specialization of
`ProbabilityTheory.eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE`. -/
theorem _root_.LipschitzWith.eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE
    {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) {y₀ : ℝ} {w Y : ℝ≥0 → ℝ}
    (hw : Continuous w) (hY : SolvesPathwiseAdditiveSDE b y₀ w Y) :
    Y = pathwiseAdditiveSDESolution b y₀ w :=
  ProbabilityTheory.eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE K.coe_nonneg
    (fun z₁ z₂ ↦ by simpa [Real.dist_eq] using hb.dist_le_mul z₁ z₂) hw hY

/-- Global pathwise existence and uniqueness for the additive-noise integral SDE driven by a
continuous trajectory $w$ under a $K$-Lipschitz drift ($K \ge 0$). -/
theorem existsUnique_solvesPathwiseAdditiveSDE {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∃! Y : ℝ≥0 → ℝ, SolvesPathwiseAdditiveSDE b y₀ w Y :=
  ⟨pathwiseAdditiveSDESolution b y₀ w,
    solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution hK hb y₀ hw,
    fun _ hY ↦ eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE hK hb hw hY⟩

/-- `LipschitzWith` specialization of `ProbabilityTheory.existsUnique_solvesPathwiseAdditiveSDE`. -/
theorem _root_.LipschitzWith.existsUnique_solvesPathwiseAdditiveSDE {b : ℝ → ℝ} {K : ℝ≥0}
    (hb : LipschitzWith K b) (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∃! Y : ℝ≥0 → ℝ, SolvesPathwiseAdditiveSDE b y₀ w Y :=
  ProbabilityTheory.existsUnique_solvesPathwiseAdditiveSDE K.coe_nonneg
    (fun z₁ z₂ ↦ by simpa [Real.dist_eq] using hb.dist_le_mul z₁ z₂) y₀ hw

/-- Time-shift cocycle identity for `ProbabilityTheory.pathwiseAdditiveSDESolution`:
$\Phi(y_0, w)_{s + t} = \Phi(\Phi(y_0, w)_s, u \mapsto w_{s + u})_t$ for all $s, t \ge 0$. -/
theorem pathwiseAdditiveSDESolution_add {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (s t : ℝ≥0) :
    pathwiseAdditiveSDESolution b y₀ w (s + t) =
      pathwiseAdditiveSDESolution b (pathwiseAdditiveSDESolution b y₀ w s)
        (fun u ↦ w (s + u)) t := by
  have hb_cont : Continuous b := continuous_of_lipschitz_bound hb
  let Y := pathwiseAdditiveSDESolution b y₀ w
  have hY : SolvesPathwiseAdditiveSDE b y₀ w Y :=
    solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution hK hb y₀ hw
  have hw_shift : Continuous (fun u : ℝ≥0 ↦ w (s + u)) :=
    hw.comp (continuous_const.add continuous_id)
  have hZ : SolvesPathwiseAdditiveSDE b (Y s) (fun u ↦ w (s + u)) (fun u ↦ Y (s + u)) := by
    refine ⟨hY.continuous.comp (continuous_const.add continuous_id), fun u ↦ ?_⟩
    have h_st := hY.eq_at (s + u)
    have h_s := hY.eq_at s
    have hf_cont : Continuous (fun r : ℝ ↦ b (Y r.toNNReal)) :=
      hb_cont.comp (hY.continuous.comp continuous_real_toNNReal)
    have hadj : ∫ r in (0 : ℝ)..((s + u : ℝ≥0) : ℝ), b (Y r.toNNReal) =
        (∫ r in (0 : ℝ)..(s : ℝ), b (Y r.toNNReal)) +
          ∫ r in (s : ℝ)..((s + u : ℝ≥0) : ℝ), b (Y r.toNNReal) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 (s : ℝ))
        (hf_cont.intervalIntegrable (s : ℝ) ((s + u : ℝ≥0) : ℝ))).symm
    have hshift_int : ∫ r in (0 : ℝ)..(u : ℝ), b (Y (s + r.toNNReal)) =
        ∫ r in (s : ℝ)..((s + u : ℝ≥0) : ℝ), b (Y r.toNNReal) := by
      have hcongr : ∫ r in (0 : ℝ)..(u : ℝ), b (Y (s + r.toNNReal)) =
          ∫ r in (0 : ℝ)..(u : ℝ), b (Y (r + (s : ℝ)).toNNReal) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le u.coe_nonneg] at hr
        have h_eq : (r + (s : ℝ)).toNNReal = s + r.toNNReal := by
          rw [Real.toNNReal_add hr.1 s.coe_nonneg, Real.toNNReal_coe, add_comm]
        rw [h_eq]
      rw [hcongr, intervalIntegral.integral_comp_add_right (fun r : ℝ ↦ b (Y r.toNNReal)) (s : ℝ)]
      simp [NNReal.coe_add, add_comm]
    rw [hadj, ← hshift_int] at h_st
    have hw0 : w (s + 0) = w s := by simp
    linarith
  exact congrFun (eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE hK hb hw_shift hZ) t

/-- `LipschitzWith` specialization of `ProbabilityTheory.pathwiseAdditiveSDESolution_add`. -/
theorem _root_.LipschitzWith.pathwiseAdditiveSDESolution_add {b : ℝ → ℝ} {K : ℝ≥0}
    (hb : LipschitzWith K b) (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (s t : ℝ≥0) :
    pathwiseAdditiveSDESolution b y₀ w (s + t) =
      pathwiseAdditiveSDESolution b (pathwiseAdditiveSDESolution b y₀ w s)
        (fun u ↦ w (s + u)) t :=
  ProbabilityTheory.pathwiseAdditiveSDESolution_add K.coe_nonneg
    (fun z₁ z₂ ↦ by simpa [Real.dist_eq] using hb.dist_le_mul z₁ z₂) y₀ hw s t

private lemma stronglyAdapted_picardAdditiveSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {b : ℝ → ℝ} (hb : Continuous b) (y₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    ∀ n : ℕ, StronglyAdapted ℱ (fun t ω ↦ picardAdditiveSDE b y₀ (fun s ↦ W s ω) n t)
  | 0 => fun _ ↦ stronglyMeasurable_const
  | n + 1 => by
    have ih := stronglyAdapted_picardAdditiveSDE hb y₀ hW_adap hW_cont n
    have hprog_n : IsStronglyProgressive ℱ
        (fun s ω ↦ b (picardAdditiveSDE b y₀ (fun r ↦ W r ω) n s)) := by
      have hadap_b : StronglyAdapted ℱ
          (fun s ω ↦ b (picardAdditiveSDE b y₀ (fun r ↦ W r ω) n s)) :=
        fun s ↦ hb.comp_stronglyMeasurable (ih s)
      exact hadap_b.isStronglyProgressive_of_isRightContinuous fun ω ↦
        (hb.comp (continuous_picardAdditiveSDE hb y₀ (hW_cont ω) n)).isRightContinuous
    intro t
    have hint : StronglyMeasurable[ℱ t]
        (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          b (picardAdditiveSDE b y₀ (fun r ↦ W r ω) n s.toNNReal)) :=
      hprog_n.stronglyAdapted_timeIntegral t
    have hW0 : StronglyMeasurable[ℱ t] (W 0) := (hW_adap 0).mono (ℱ.mono (by positivity))
    exact (stronglyMeasurable_const.add hint).add ((hW_adap t).sub hW0)

/-- Strong $(\mathcal{F}_t)$-adaptedness of the pathwise additive-noise SDE solution map: if $W$ is
strongly $(\mathcal{F}_t)$-adapted with everywhere continuous sample paths and $b$ is $K$-Lipschitz
($K \ge 0$), then $(t, \omega) \mapsto \Phi(y_0, W(\cdot, \omega))_t$ is strongly
$(\mathcal{F}_t)$-adapted. -/
theorem stronglyAdapted_pathwiseAdditiveSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {b : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|) (y₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    StronglyAdapted ℱ (fun t ω ↦ pathwiseAdditiveSDESolution b y₀ (fun s ↦ W s ω) t) := by
  have hb_cont : Continuous b := continuous_of_lipschitz_bound hb
  have hadap_pic := stronglyAdapted_picardAdditiveSDE hb_cont y₀ hW_adap hW_cont
  intro t
  let : MeasurableSpace Ω := ℱ t
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ hadap_pic n t)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  exact (tendstoUniformlyOn_picardAdditiveSDE hK hb y₀ (hW_cont ω) t).tendsto_at
    ⟨by positivity, le_rfl⟩

/-- `LipschitzWith` specialization of
`ProbabilityTheory.stronglyAdapted_pathwiseAdditiveSDESolution`. -/
theorem _root_.LipschitzWith.stronglyAdapted_pathwiseAdditiveSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b) (y₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    StronglyAdapted ℱ (fun t ω ↦ pathwiseAdditiveSDESolution b y₀ (fun s ↦ W s ω) t) :=
  ProbabilityTheory.stronglyAdapted_pathwiseAdditiveSDESolution K.coe_nonneg
    (fun z₁ z₂ ↦ by simpa [Real.dist_eq] using hb.dist_le_mul z₁ z₂) y₀ hW_adap hW_cont

end WellPosedness

section BlowupAndWitnesses

/-- Osgood/Riccati finite-time blowup obstruction: for the smooth non-Lipschitz quadratic drift
$b(y) = y^2$, initial state $y_0 = 1$, and zero driving path $w \equiv 0$, no global continuous
solution $Y : \mathbb{R}_{\ge 0} \to \mathbb{R}$ of $Y_t = 1 + \int_0^t Y_s^2\,\mathrm{d}s$ exists
on $\mathbb{R}_{\ge 0}$. -/
theorem not_exists_solvesPathwiseAdditiveSDE_sq :
    ¬ ∃ Y : ℝ≥0 → ℝ, SolvesPathwiseAdditiveSDE (fun y ↦ y ^ 2) 1 0 Y := by
  rintro ⟨Y, hY⟩
  let Z : ℝ → ℝ := fun t ↦ 1 + ∫ s in (0 : ℝ)..t, Y s.toNNReal ^ 2
  have hYq_cont : Continuous (fun s : ℝ ↦ Y s.toNNReal ^ 2) :=
    (hY.continuous.comp continuous_real_toNNReal).pow 2
  have hZ_eq : ∀ t : ℝ≥0, Z (t : ℝ) = Y t := fun t ↦ by
    simpa [Z] using (hY.eq_at t).symm
  have hZ_ge_one : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ Z t := by
    intro t ht
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, Y s.toNNReal ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _
    dsimp [Z]
    linarith
  have hZ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Z (Z t ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt Z (Y t.toNNReal ^ 2) t := by
      simpa [Z] using ((hYq_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add 1
    have hZY : Z t = Y t.toNNReal := by
      have h := hZ_eq t.toNNReal
      rwa [Real.coe_toNNReal t ht.1] at h
    rwa [← hZY] at h1
  let G : ℝ → ℝ := fun t ↦ -(Z t)⁻¹
  have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G 1 t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hZt_pos : 0 < Z t := lt_of_lt_of_le zero_lt_one (hZ_ge_one t ht)
    have hinv : HasDerivAt (fun r ↦ (Z r)⁻¹) (-(Z t ^ 2) / Z t ^ 2) t :=
      (hZ_deriv t ht).inv hZt_pos.ne'
    have hneg : HasDerivAt G (-(-(Z t ^ 2) / Z t ^ 2)) t := hinv.neg
    have hval : -(-(Z t ^ 2) / Z t ^ 2) = 1 := by field_simp [hZt_pos.ne']
    rwa [hval] at hneg
  have hftc : ∫ t in (0 : ℝ)..1, (1 : ℝ) = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (intervalIntegrable_const (μ := volume))
  have hint1 : ∫ t in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have hZ0 : Z 0 = 1 := by simp [Z]
  have hG0 : G 0 = -1 := by simp [G, hZ0]
  have hG1_zero : G 1 = 0 := by linarith [hftc, hint1, hG0]
  have hZ1_pos : 0 < Z 1 := lt_of_lt_of_le zero_lt_one (hZ_ge_one 1 ⟨zero_le_one, le_rfl⟩)
  have hG1_ne : G 1 ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hZ1_pos.ne')
  exact hG1_ne hG1_zero

/-- Non-vacuity positive witness: for linear drift $b(y) = y$, initial state $y_0 = 2$, and
driver $w(t) = t$, the trajectory $Y(t) = 3 e^t - 1$ solves the pathwise additive-noise SDE. -/
theorem solvesPathwiseAdditiveSDE_exp_id :
    SolvesPathwiseAdditiveSDE id 2 (fun t : ℝ≥0 ↦ (t : ℝ))
      (fun t : ℝ≥0 ↦ 3 * Real.exp (t : ℝ) - 1) := by
  have hcont : Continuous (fun t : ℝ≥0 ↦ 3 * Real.exp (t : ℝ) - 1) := by fun_prop
  refine ⟨hcont, fun t ↦ ?_⟩
  have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), id (3 * Real.exp (s.toNNReal : ℝ) - 1) =
      ∫ s in (0 : ℝ)..(t : ℝ), (3 * Real.exp s - 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp [Real.coe_toNNReal s hs.1]
  have hint : ∫ s in (0 : ℝ)..(t : ℝ), (3 * Real.exp s - 1) =
      3 * Real.exp (t : ℝ) - (t : ℝ) - 3 := by
    let P : ℝ → ℝ := fun s ↦ 3 * Real.exp s - s
    have hP : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ), HasDerivAt P (3 * Real.exp s - 1) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 3 * Real.exp x) (3 * Real.exp s) s := by
        simpa using (Real.hasDerivAt_exp s).const_mul 3
      exact h1.sub (hasDerivAt_id s)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP
      ((by fun_prop : Continuous fun s : ℝ ↦ 3 * Real.exp s - 1).intervalIntegrable 0 (t : ℝ))
    have hP0 : P 0 = 3 := by simp [P]
    dsimp [P] at hftc
    linarith
  rw [hcongr, hint]
  simp only [NNReal.coe_zero]
  ring

/-- Non-tautology negative witness: the constant trajectory $Y(t) \equiv 2$ does not solve the
pathwise additive-noise integral SDE for drift $b(y) = y$, initial state $y_0 = 2$, and driving
path $w(t) = t$. -/
theorem not_solvesPathwiseAdditiveSDE_const_id :
    ¬ SolvesPathwiseAdditiveSDE id 2 (fun t : ℝ≥0 ↦ (t : ℝ)) (fun _ : ℝ≥0 ↦ 2) := by
  intro h; have h1 := h.eq_at 1
  simp only [NNReal.coe_one, NNReal.coe_zero, id_eq, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at h1
  norm_num at h1

end BlowupAndWitnesses

end ProbabilityTheory
