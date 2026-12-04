module

public import PaperLib.Probability.LevyProcess.DeterministicIntegral
public import PaperLib.Probability.Moments.HilbertRosenthal
public import TauCeti.Probability.Process.TimeMeasure

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.Symmetrization

/-!
# `L^p` Moment Inequalities for Deterministic Lévy Stochastic Integrals

This module develops explicit `L^p` (`p ≥ 2`) moment inequalities for scalar deterministic
Lévy stochastic integrals `IsLevyProcess.centeredDetIntegralL2` and
`IsLevyProcess.detIntegralL2` via dyadic increment symmetrization, the Hilbert-space Rosenthal
inequality, and uniform-grid piecewise-constant approximation in `L^2(timeMeasure T)`.

## Main declarations

- `ProbabilityTheory.levySubdivConst`, `ProbabilityTheory.levyTimeScaleConst`:
  explicit `p`-dependent and horizon-scaling constants for deterministic Lévy `L^p` integrals.
- `ProbabilityTheory.IsLevyProcess.dyadic_subdiv_abs_rpow_le`:
  dyadic subdivision moment inequality for centered real càdlàg Lévy processes.
- `ProbabilityTheory.IsLevyProcess.memLp_centeredDetIntegralL2`,
  `ProbabilityTheory.IsLevyProcess.integral_rpow_centeredDetIntegralL2_le`,
  `ProbabilityTheory.IsLevyProcess.memLp_detIntegralL2`,
  `ProbabilityTheory.IsLevyProcess.integral_rpow_detIntegralL2_le`:
  `L^p` integrability and moment inequalities for centered and uncentered deterministic Lévy
  stochastic integrals.
- `ProbabilityTheory.unitPoissonProcess_memLp_rpow`,
  `ProbabilityTheory.integral_rpow_detIntegralL2_unitPoissonProcess_Ioc_one_le`:
  non-degenerate `L^p` witness on `unitPoissonProcess`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Explicit constants -/

section

/-- Explicit constant `2 ^ (p + 1) * (p * (p - 1) * 2 ^ (p - 2)) ^ (p / 2)` governing dyadic
increment subdivision and the Rosenthal bound for scalar deterministic Lévy `L^p` integrals. -/
def levySubdivConst (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (p + 1) * (p * (p - 1) * (2 : ℝ) ^ (p - 2)) ^ (p / 2)

/-- Definitional unfolding of `levySubdivConst`. -/
theorem levySubdivConst_def (p : ℝ) :
    levySubdivConst p = (2 : ℝ) ^ (p + 1) * (p * (p - 1) * (2 : ℝ) ^ (p - 2)) ^ (p / 2) := by
  rfl

/-- At `p = 2`, `levySubdivConst 2 = 16`. -/
@[simp, grind =]
theorem levySubdivConst_two : levySubdivConst 2 = 16 := by
  rw [levySubdivConst_def]
  norm_num

/-- `levySubdivConst p` is strictly positive for every `p ≥ 2`. -/
theorem levySubdivConst_pos {p : ℝ} (hp : 2 ≤ p) : 0 < levySubdivConst p := by
  rw [levySubdivConst_def, ← hilbertRosenthalConst_rpow hp]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos (hilbertRosenthalConst_pos hp) _)

/-- `levySubdivConst p` is nonnegative for every `p ≥ 2`. -/
theorem levySubdivConst_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ levySubdivConst p :=
  (levySubdivConst_pos hp).le

/-- Explicit time-horizon scaling factor `max 1 (T ^ (p / 2 - 1))` for deterministic Lévy `L^p`
integrals (`p ≥ 2`). -/
def levyTimeScaleConst (p T : ℝ) : ℝ :=
  max 1 (T ^ (p / 2 - 1))

/-- Definitional unfolding of `levyTimeScaleConst`. -/
theorem levyTimeScaleConst_def (p T : ℝ) :
    levyTimeScaleConst p T = max 1 (T ^ (p / 2 - 1)) := by
  rfl

/-- At `p = 2`, `levyTimeScaleConst 2 T = 1` for all `T : ℝ`. -/
@[simp, grind =]
theorem levyTimeScaleConst_two (T : ℝ) : levyTimeScaleConst 2 T = 1 := by
  simp [levyTimeScaleConst_def]

/-- At horizon `T = 0`, `levyTimeScaleConst p 0 = 1` for all `p : ℝ`. -/
@[simp, grind =]
theorem levyTimeScaleConst_zero (p : ℝ) : levyTimeScaleConst p 0 = 1 := by
  rw [levyTimeScaleConst_def]
  by_cases h : p / 2 - 1 = 0 <;> simp [h]

/-- `levyTimeScaleConst p T` is strictly positive for all `p, T : ℝ`. -/
theorem levyTimeScaleConst_pos (p T : ℝ) : 0 < levyTimeScaleConst p T :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- `levyTimeScaleConst p T` is nonnegative for all `p, T : ℝ`. -/
theorem levyTimeScaleConst_nonneg (p T : ℝ) : 0 ≤ levyTimeScaleConst p T :=
  (levyTimeScaleConst_pos p T).le

end

/-! ### Elementary real power and convexity inequalities -/

section

private lemma rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp

private lemma norm_add_rpow_le {E : Type*} [SeminormedAddCommGroup E] (x y : E)
    {p : ℝ} (hp : 1 ≤ p) :
    ‖x + y‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) (by linarith)).trans ?_
  exact rpow_add_le_two_rpow_mul (norm_nonneg x) (norm_nonneg y) hp

private lemma abs_add_rpow_le (x y : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |x + y| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|x| ^ p + |y| ^ p) := by
  simpa [Real.norm_eq_abs] using norm_add_rpow_le x y hp

private lemma eLpNorm_rpow_eq_ofReal_integral_norm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ) ^ p = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private lemma memLp_and_integral_rpow_le_of_tendsto_L2 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {u : ℕ → α → E} {g : Lp E 2 μ} {p C : ℝ}
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hu : ∀ n, MemLp (u n) (ENNReal.ofReal p) μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - ⇑g) 2 μ) atTop (𝓝 0))
    (hbd : ∀ n, ∫ x, ‖u n x‖ ^ p ∂μ ≤ C) :
    MemLp g (ENNReal.ofReal p) μ ∧ ∫ x, ‖g x‖ ^ p ∂μ ≤ C := by
  have hp_pos : 0 < p := by linarith
  have h_im : TendstoInMeasure μ u atTop ⇑g :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim
  have heLp_each (n : ℕ) : eLpNorm (u n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C ^ (1 / p)) := by
    have hrp : (eLpNorm (u n) (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal C := by
      rw [eLpNorm_rpow_eq_ofReal_integral_norm hp_pos (hu n)]
      exact ENNReal.ofReal_le_ofReal (hbd n)
    have h1 := ENNReal.rpow_le_rpow hrp (one_div_nonneg.mpr hp_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hC (one_div_nonneg.mpr hp_pos.le)] at h1
  have hg_eLp : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C ^ (1 / p)) :=
    eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall heLp_each) h_im
      (fun n ↦ (hu n).aestronglyMeasurable)
  have hg_mem : MemLp g (ENNReal.ofReal p) μ :=
    memLp_iff.mpr (hg_eLp.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hg_mem, ?_⟩
  have hrp := ENNReal.rpow_le_rpow hg_eLp hp_pos.le
  rw [eLpNorm_rpow_eq_ofReal_integral_norm hp_pos hg_mem,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC _) hp_pos.le,
    ← Real.rpow_mul hC, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hrp
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hrp

end

/-! ### Dyadic subdivision and `L^p` moment inequality for deterministic Lévy integrals -/

namespace IsLevyProcess

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℝ → Ω → ℝ}

private lemma two_point_abs_rpow_ineq (a b : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    |a| ^ p + |b| ^ p ≤ ((1 : ℝ) / 2) * (|a + b| ^ p + |a - b| ^ p) := by
  have hp2 : 1 ≤ p / 2 := by linarith
  have h_par : (|a + b| ^ 2 + |a - b| ^ 2) / 2 = |a| ^ 2 + |b| ^ 2 := by
    rw [sq_abs, sq_abs, sq_abs, sq_abs]; ring
  have h_sub : (|a| ^ 2) ^ (p / 2) + (|b| ^ 2) ^ (p / 2) ≤ (|a| ^ 2 + |b| ^ 2) ^ (p / 2) :=
    Real.add_rpow_le_rpow_add (sq_nonneg _) (sq_nonneg _) hp2
  have h_jensen : (((1 : ℝ) / 2) • |a + b| ^ 2 + ((1 : ℝ) / 2) • |a - b| ^ 2) ^ (p / 2) ≤
      ((1 : ℝ) / 2) • (|a + b| ^ 2) ^ (p / 2) + ((1 : ℝ) / 2) • (|a - b| ^ 2) ^ (p / 2) :=
    (convexOn_rpow hp2).2 (sq_nonneg _) (sq_nonneg _) (by positivity) (by positivity) (by norm_num)
  have hrp (u : ℝ) : (|u| ^ 2) ^ (p / 2) = |u| ^ p := by
    rw [← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u)]; ring_nf
  simp only [smul_eq_mul, hrp] at h_sub h_jensen
  have heq : ((1 : ℝ) / 2) * |a + b| ^ 2 + ((1 : ℝ) / 2) * |a - b| ^ 2 = |a| ^ 2 + |b| ^ 2 := by
    linarith [h_par]
  rw [heq] at h_jensen
  linarith

private lemma abs_rpow_left_le_half_add_sub (a b : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |a| ^ p ≤ ((1 : ℝ) / 2) * (|a + b| ^ p + |a - b| ^ p) := by
  have h1 : |a| ≤ ((1 : ℝ) / 2) * |a + b| + ((1 : ℝ) / 2) * |a - b| := by
    have := abs_add_le (a + b) (a - b)
    have heq : (a + b) + (a - b) = 2 * a := by ring
    rw [heq, abs_mul, abs_of_pos two_pos] at this
    linarith
  refine (Real.rpow_le_rpow (abs_nonneg a) h1 (by linarith)).trans ?_
  simpa [smul_eq_mul, mul_add] using
    (convexOn_rpow hp).2 (abs_nonneg (a + b)) (abs_nonneg (a - b))
      (by positivity) (by positivity) (by norm_num)

private lemma convexOn_univ_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : |a • x + b • y| ≤ a • |x| + b • |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans ?_
  exact (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab

private lemma sum_integral_abs_rpow_le_of_symm_indep {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {m : ℕ} {Y : Fin m → α → ℝ} {p : ℝ}
    (hp : 2 ≤ p) (hYm : ∀ i, Measurable (Y i)) (hYi : iIndepFun Y μ)
    (hYs : ∀ i, μ.map (Y i) = μ.map (-Y i)) (hYLp : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ) :
    ∑ i : Fin m, ∫ x, |Y i x| ^ p ∂μ ≤ ∫ x, |∑ i : Fin m, Y i x| ^ p ∂μ := by
  have hp_pos : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hint {Z : α → ℝ} (hZ : MemLp Z (ENNReal.ofReal p) μ) : Integrable (fun x ↦ |Z x| ^ p) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      hZ.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  classical
  have hstep : ∀ s : Finset (Fin m),
      ∑ i ∈ s, ∫ x, |Y i x| ^ p ∂μ ≤ ∫ x, |∑ i ∈ s, Y i x| ^ p ∂μ := by
    intro s; induction s using Finset.induction with
    | empty => simp [Real.zero_rpow hp_pos.ne']
    | insert a s ha ih =>
      let S : α → ℝ := fun x ↦ ∑ i ∈ s, Y i x
      have hSm : Measurable S := Finset.measurable_sum s fun i _ ↦ hYm i
      have hSLp : MemLp S (ENNReal.ofReal p) μ := memLp_finsetSum s fun i _ ↦ hYLp i
      have hSa : IndepFun S (Y a) μ := hYi.indepFun_finsetSum_of_aestronglyMeasurable ha
        (fun i _ ↦ (hYLp i).aestronglyMeasurable) (hYLp a).aestronglyMeasurable
      have hpm : ∫ x, |S x - Y a x| ^ p ∂μ = ∫ x, |S x + Y a x| ^ p ∂μ := by
        have hid : IdentDistrib (fun x ↦ (S x, Y a x)) (fun x ↦ (S x, -Y a x)) μ μ :=
          (IdentDistrib.refl hSm.aemeasurable).prodMk ⟨(hYm a).aemeasurable,
            (hYm a).neg.aemeasurable, hYs a⟩ hSa (hSa.comp measurable_id measurable_neg)
        simpa [Function.comp_def, sub_eq_add_neg] using
          (hid.comp (show Measurable fun q : ℝ × ℝ ↦ |q.1 + q.2| ^ p by fun_prop)).integral_eq.symm
      have h2 : ∫ x, |S x| ^ p ∂μ + ∫ x, |Y a x| ^ p ∂μ ≤
          1 / 2 * (∫ x, |S x + Y a x| ^ p ∂μ + ∫ x, |S x - Y a x| ^ p ∂μ) := by
        have hm := integral_mono ((hint hSLp).add (hint (hYLp a)))
          (((hint (hSLp.add (hYLp a))).add (hint (hSLp.sub (hYLp a)))).const_mul (1 / 2))
          fun x ↦ two_point_abs_rpow_ineq (S x) (Y a x) hp
        calc ∫ x, |S x| ^ p ∂μ + ∫ x, |Y a x| ^ p ∂μ
            = ∫ x, ((fun x ↦ |S x| ^ p) + (fun x ↦ |Y a x| ^ p)) x ∂μ :=
              (integral_add (hint hSLp) (hint (hYLp a))).symm
          _ ≤ ∫ x, (1 / 2 * ((fun x ↦ |(S + Y a) x| ^ p) + (fun x ↦ |(S - Y a) x| ^ p))) x ∂μ :=
              hm
          _ = ∫ x, 1 / 2 * ((fun x ↦ |(S + Y a) x| ^ p) + (fun x ↦ |(S - Y a) x| ^ p)) x ∂μ :=
              rfl
          _ = 1 / 2 * (∫ x, |S x + Y a x| ^ p ∂μ + ∫ x, |S x - Y a x| ^ p ∂μ) := by
              rw [integral_const_mul]; congr 1
              exact integral_add (hint (hSLp.add (hYLp a))) (hint (hSLp.sub (hYLp a)))
      rw [hpm] at h2
      rw [Finset.sum_insert ha, show (fun x ↦ |∑ i ∈ insert a s, Y i x| ^ p) =
        fun x ↦ |S x + Y a x| ^ p from funext fun x ↦ by rw [Finset.sum_insert ha, add_comm]]
      linarith
  exact hstep Finset.univ

private lemma symm_indep_abs_rpow_mono_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {U V : α → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hUm : Measurable U) (hVm : Measurable V) (hind : IndepFun U V μ)
    (hVs : μ.map V = μ.map (-V)) (hULp : MemLp U (ENNReal.ofReal p) μ)
    (hVLp : MemLp V (ENNReal.ofReal p) μ) :
    ∫ x, |U x| ^ p ∂μ ≤ ∫ x, |U x + V x| ^ p ∂μ := by
  have hp_pos : 0 < p := by linarith
  have hint {Z : α → ℝ} (hZ : MemLp Z (ENNReal.ofReal p) μ) : Integrable (fun x ↦ |Z x| ^ p) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      hZ.integrable_norm_rpow (by simp [hp_pos]) ENNReal.ofReal_ne_top
  have hpm : ∫ x, |U x - V x| ^ p ∂μ = ∫ x, |U x + V x| ^ p ∂μ := by
    have hid : IdentDistrib (fun x ↦ (U x, V x)) (fun x ↦ (U x, -V x)) μ μ :=
      (IdentDistrib.refl hUm.aemeasurable).prodMk ⟨hVm.aemeasurable, hVm.neg.aemeasurable, hVs⟩
        hind (hind.comp measurable_id measurable_neg)
    simpa [Function.comp_def, sub_eq_add_neg] using
      (hid.comp (show Measurable fun q : ℝ × ℝ ↦ |q.1 + q.2| ^ p by fun_prop)).integral_eq.symm
  have hle : ∫ x, |U x| ^ p ∂μ ≤
      1 / 2 * (∫ x, |U x + V x| ^ p ∂μ + ∫ x, |U x - V x| ^ p ∂μ) := by
    have hm := integral_mono (hint hULp)
      (((hint (hULp.add hVLp)).add (hint (hULp.sub hVLp))).const_mul (1 / 2))
      fun x ↦ abs_rpow_left_le_half_add_sub (U x) (V x) hp
    calc ∫ x, |U x| ^ p ∂μ
        ≤ ∫ x, (1 / 2 * ((fun x ↦ |(U + V) x| ^ p) + (fun x ↦ |(U - V) x| ^ p))) x ∂μ := hm
      _ = ∫ x, 1 / 2 * ((fun x ↦ |(U + V) x| ^ p) + (fun x ↦ |(U - V) x| ^ p)) x ∂μ := rfl
      _ = 1 / 2 * (∫ x, |U x + V x| ^ p ∂μ + ∫ x, |U x - V x| ^ p ∂μ) := by
          rw [integral_const_mul]; congr 1
          exact integral_add (hint (hULp.add hVLp)) (hint (hULp.sub hVLp))
  rw [hpm] at hle
  linarith

private lemma nat_subdiv_abs_rpow_le {M₀ : ℝ → Ω → ℝ} (hM₀ : IsLevyProcess P M₀)
    {p : ℝ} (hp : 2 ≤ p) (hmean : ∫ ω, M₀ 1 ω ∂P = 0)
    (hLp1 : MemLp (M₀ 1) (ENNReal.ofReal p) P) (m : ℕ) {h : ℝ} (hh0 : 0 ≤ h)
    (hh1 : (m : ℝ) * h ≤ 1) :
    (m : ℝ) * ∫ ω, |M₀ h ω| ^ p ∂P ≤ (2 : ℝ) ^ p * ∫ ω, |M₀ 1 ω| ^ p ∂P := by
  have := hM₀.isProbabilityMeasure
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  let hnn : ℝ≥0 := ⟨h, hh0⟩
  let τ : Fin (m + 2) → ℝ≥0 := fun j ↦ if (j : ℕ) ≤ m then ((j : ℕ) : ℝ≥0) * hnn else 1
  have hτ_val {j : Fin (m + 2)} (hj : (j : ℕ) ≤ m) : (τ j : ℝ) = (j : ℝ) * h := by
    dsimp only [τ]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot]; push_cast; rfl
  have hτ_mono : Monotone τ := fun i j hij ↦ by
    change (τ i : ℝ) ≤ (τ j : ℝ)
    by_cases hi : (i : ℕ) ≤ m <;> by_cases hj : (j : ℕ) ≤ m
    · rw [hτ_val hi, hτ_val hj]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hij)) hh0
    · rw [hτ_val hi]; simp only [τ, hj, ↓reduceIte, NNReal.coe_one]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh0).trans hh1
    · exact False.elim (hi ((Fin.le_iff_val_le_val.mp hij).trans hj))
    · simp only [τ, hi, hj, ↓reduceIte, NNReal.coe_one, le_refl]
  let inc : Fin (m + 1) → Ω → ℝ := fun j ω ↦ M₀ (τ j.succ) ω - M₀ (τ j.castSucc) ω
  have hinc_m (j : Fin (m + 1)) : Measurable (inc j) :=
    (hM₀.measurable_eval (τ j.succ).2).sub (hM₀.measurable_eval (τ j.castSucc).2)
  have hinc_ind : iIndepFun inc P := hM₀.hasIndepIncrements (m + 1) τ hτ_mono
  have hinc_law (j : Fin m) : P.map (inc j.castSucc) = P.map (M₀ h) := by
    have hsub : (τ j.castSucc.succ : ℝ) - (τ j.castSucc.castSucc : ℝ) = h := by
      rw [hτ_val (j := j.castSucc.succ) (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
        hτ_val (j := j.castSucc.castSucc) (by simp only [Fin.val_castSucc]; omega)]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    simpa [inc, hsub] using (hM₀.identDistrib_sub (τ j.castSucc.castSucc).2
      (NNReal.coe_le_coe.mpr (hτ_mono (Fin.castSucc_le_succ j.castSucc)))).map_eq
  let ν : Fin (m + 1) → Measure ℝ := fun j ↦ P.map (inc j)
  have hν_prob (j : Fin (m + 1)) : IsProbabilityMeasure (ν j) :=
    (Measure.isProbabilityMeasure_map_iff (hinc_m j).aemeasurable).mpr inferInstance
  let μ : Measure (Fin (m + 1) → ℝ × ℝ) := Measure.pi fun j ↦ (ν j).prod (ν j)
  have (j : Fin (m + 1)) : IsProbabilityMeasure ((ν j).prod (ν j)) := inferInstance
  have hint {Z : (Fin (m + 1) → ℝ × ℝ) → ℝ} (hZ : MemLp Z (ENNReal.ofReal p) μ) :
      Integrable (fun x ↦ |Z x| ^ p) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      hZ.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  let X : Fin (m + 1) → (Fin (m + 1) → ℝ × ℝ) → ℝ := fun j z ↦ (z j).1
  let X' : Fin (m + 1) → (Fin (m + 1) → ℝ × ℝ) → ℝ := fun j z ↦ (z j).2
  let W : Fin (m + 1) → (Fin (m + 1) → ℝ × ℝ) → ℝ := fun j z ↦ (z j).1 - (z j).2
  have hXm (j : Fin (m + 1)) : Measurable (X j) := measurable_fst.comp (measurable_pi_apply j)
  have hX'm (j : Fin (m + 1)) : Measurable (X' j) := measurable_snd.comp (measurable_pi_apply j)
  have hWm (j : Fin (m + 1)) : Measurable (W j) :=
    (measurable_fst.sub measurable_snd).comp (measurable_pi_apply j)
  have hmp_p (j : Fin (m + 1)) : MeasurePreserving (fun z : Fin (m + 1) → ℝ × ℝ ↦ z j) μ
      ((ν j).prod (ν j)) := measurePreserving_eval _ j
  have hmp_X (j : Fin (m + 1)) : MeasurePreserving (X j) μ (ν j) :=
    measurePreserving_fst.comp (hmp_p j)
  have hmp_X' (j : Fin (m + 1)) : MeasurePreserving (X' j) μ (ν j) :=
    measurePreserving_snd.comp (hmp_p j)
  have hνLp (j : Fin (m + 1)) : MemLp id (ENNReal.ofReal p) (ν j) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hinc_m j).aemeasurable).mpr
      (hM₀.memLp_sub_eval (τ j.castSucc).2
        (NNReal.coe_le_coe.mpr (hτ_mono (Fin.castSucc_le_succ j))) hLp1)
  have hXLp (j : Fin (m + 1)) : MemLp (X j) (ENNReal.ofReal p) μ :=
    (hνLp j).comp_measurePreserving (hmp_X j)
  have hX'Lp (j : Fin (m + 1)) : MemLp (X' j) (ENNReal.ofReal p) μ :=
    (hνLp j).comp_measurePreserving (hmp_X' j)
  have hWLp (j : Fin (m + 1)) : MemLp (W j) (ENNReal.ofReal p) μ := (hXLp j).sub (hX'Lp j)
  have hW_symm (j : Fin (m + 1)) : μ.map (W j) = μ.map (-W j) := by
    let sp : ℝ × ℝ → ℝ := fun q ↦ q.1 - q.2
    have hsm : Measurable sp := measurable_fst.sub measurable_snd
    rw [show μ.map (W j) = ((ν j).prod (ν j)).map sp from by
          rw [← (hmp_p j).map_eq, Measure.map_map hsm (measurable_pi_apply j)]; rfl,
      show μ.map (-W j) = ((ν j).prod (ν j)).map (fun q : ℝ × ℝ ↦ -(q.1 - q.2)) from by
          rw [← (hmp_p j).map_eq]
          exact (Measure.map_map hsm.neg (measurable_pi_apply j)).symm,
      show (fun q : ℝ × ℝ ↦ -(q.1 - q.2)) = sp ∘ Prod.swap from funext fun ⟨a, b⟩ ↦ by simp [sp],
      ← Measure.map_map hsm measurable_swap, Measure.measurePreserving_swap.map_eq]
  have h_desym (j : Fin m) : ∫ ω, |M₀ h ω| ^ p ∂P ≤ ∫ z, |W j.castSucc z| ^ p ∂μ := by
    have hind1 : IndepFun (X j.castSucc) (X' j.castSucc) μ := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (hXm _).aemeasurable (hX'm _).aemeasurable,
        (hmp_X _).map_eq, (hmp_X' _).map_eq]
      exact (hmp_p j.castSucc).map_eq
    have hmeanX' : ∫ z, X' j.castSucc z ∂μ = 0 := by
      calc ∫ z, X' j.castSucc z ∂μ
          = ∫ x, x ∂(ν j.castSucc) := by
            rw [← (hmp_X' _).map_eq]
            exact (integral_map (hX'm _).aemeasurable aestronglyMeasurable_id).symm
        _ = ∫ x, x ∂(P.map (M₀ h)) := congrArg (fun ρ ↦ ∫ x, x ∂ρ) (hinc_law j)
        _ = ∫ ω, M₀ h ω ∂P :=
            integral_map (hM₀.measurable_eval hh0).aemeasurable aestronglyMeasurable_id
        _ = 0 := by
            rw [hM₀.integral_eval hh0
              (hLp1.integrable (by simpa using ENNReal.ofReal_le_ofReal hp1)), hmean, smul_zero]
    have hconv := (convexOn_univ_abs_rpow hp1).integral_comp_sum_le_integral_comp_sum_sub
      (ι := Unit) (X := fun _ ↦ X j.castSucc) (X' := fun _ ↦ X' j.castSucc)
      (hind1.comp (Measurable.of_eval fun _ ↦ measurable_id)
        (Measurable.of_eval fun _ ↦ measurable_id))
      (fun _ ↦ hXm _) (fun _ ↦ hX'm _)
      (fun _ ↦ (hX'Lp j.castSucc).integrable (by simpa using ENNReal.ofReal_le_ofReal hp1))
      (fun _ ↦ hmeanX') (by simpa using hint (hXLp j.castSucc))
      (by simpa using hint (hWLp j.castSucc))
    simp only [Fintype.sum_unique] at hconv
    have hid_h : ∫ z, |X j.castSucc z| ^ p ∂μ = ∫ ω, |M₀ h ω| ^ p ∂P :=
      (IdentDistrib.comp ⟨(hXm _).aemeasurable, (hM₀.measurable_eval hh0).aemeasurable,
        by rw [(hmp_X _).map_eq]; exact hinc_law j⟩
        (by fun_prop : Measurable fun x : ℝ ↦ |x| ^ p)).integral_eq
    linarith
  have hWi : iIndepFun W μ := iIndepFun_pi fun _ ↦ (measurable_fst.sub measurable_snd).aemeasurable
  have hsum_init : ∑ j : Fin m, ∫ z, |W j.castSucc z| ^ p ∂μ ≤
      ∫ z, |∑ j : Fin m, W j.castSucc z| ^ p ∂μ :=
    sum_integral_abs_rpow_le_of_symm_indep hp (fun j ↦ hWm j.castSucc)
      (hWi.precomp (Fin.castSucc_injective m)) (fun j ↦ hW_symm j.castSucc)
      (fun j ↦ hWLp j.castSucc)
  have hind_last : IndepFun (fun z ↦ ∑ j : Fin m, W j.castSucc z) (W (Fin.last m)) μ := by
    rw [show (fun z ↦ ∑ j : Fin m, W j.castSucc z) =
        fun z ↦ ∑ i ∈ Finset.univ.image Fin.castSucc, W i z from
      funext fun z ↦ (Finset.sum_image (f := fun i ↦ W i z)
        fun _ _ _ _ h ↦ Fin.castSucc_injective m h).symm]
    exact hWi.indepFun_finsetSum_of_aestronglyMeasurable (by simp)
      (fun i _ ↦ (hWLp i).aestronglyMeasurable) (hWLp (Fin.last m)).aestronglyMeasurable
  have h_add_rem : ∫ z, |∑ j : Fin m, W j.castSucc z| ^ p ∂μ ≤
      ∫ z, |∑ j : Fin (m + 1), W j z| ^ p ∂μ :=
    (symm_indep_abs_rpow_mono_add hp1 (Finset.measurable_sum _ fun j _ ↦ hWm j.castSucc)
      (hWm (Fin.last m)) hind_last (hW_symm (Fin.last m))
      (memLp_finsetSum _ fun j _ ↦ hWLp j.castSucc) (hWLp (Fin.last m))).trans_eq
      (congrArg (fun g ↦ ∫ z, |g z| ^ p ∂μ)
        (funext fun z ↦ (Fin.sum_univ_castSucc (fun i ↦ W i z)).symm))
  have hsum_inc : (fun ω ↦ ∑ j : Fin (m + 1), inc j ω) =ᵐ[P] M₀ 1 :=
    Eventually.of_forall fun ω ↦ by
      dsimp only
      let f : ℕ → ℝ := fun k ↦ if hk : k < m + 2 then M₀ (τ ⟨k, hk⟩) ω else 0
      have hseq : (∑ j : Fin (m + 1), inc j ω) = ∑ k ∈ Finset.range (m + 1), (f (k + 1) - f k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (j : ℕ) + 1 < m + 2 := by omega
        have h0 : (j : ℕ) < m + 2 := by omega
        simp [inc, f, h1, h0, show j.succ = ⟨(j : ℕ) + 1, h1⟩ from Fin.ext rfl,
          show j.castSucc = ⟨(j : ℕ), h0⟩ from Fin.ext rfl]
      rw [hseq, Finset.sum_range_sub]
      have hτ0 : (τ ⟨0, by omega⟩ : ℝ) = 0 := by rw [hτ_val (Nat.zero_le m)]; simp
      have hτ1 : (τ ⟨m + 1, by omega⟩ : ℝ) = 1 := by
        simp only [τ, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, NNReal.coe_one]
      have hf0 : f 0 = 0 := by
        simp only [f, Nat.zero_lt_succ, ↓reduceDIte]; rw [hτ0, hM₀.zero_apply ω]
      have hf1 : f (m + 1) = M₀ 1 ω := by
        simp only [f, Nat.lt_succ_self, ↓reduceDIte]; rw [hτ1]
      rw [hf1, hf0, sub_zero]
  have hsum_int (Y : Fin (m + 1) → (Fin (m + 1) → ℝ × ℝ) → ℝ) (hYm : ∀ j, Measurable (Y j))
      (hindY : iIndepFun Y μ) (hmpY : ∀ j, μ.map (Y j) = ν j) :
      ∫ z, |∑ j : Fin (m + 1), Y j z| ^ p ∂μ = ∫ ω, |M₀ 1 ω| ^ p ∂P := by
    let φ : (Fin (m + 1) → ℝ) → ℝ := fun v ↦ |∑ j, v j| ^ p
    have hφ : Measurable φ := by fun_prop
    have hlaw : μ.map (fun z j ↦ Y j z) = P.map (fun ω j ↦ inc j ω) := by
      rw [hinc_ind.map_fun_eq_pi_map (fun j ↦ (hinc_m j).aemeasurable),
        hindY.map_fun_eq_pi_map (fun j ↦ (hYm j).aemeasurable)]
      exact congrArg Measure.pi (funext hmpY)
    calc ∫ z, |∑ j : Fin (m + 1), Y j z| ^ p ∂μ
        = ∫ v, φ v ∂(μ.map (fun z j ↦ Y j z)) :=
          (integral_map (Measurable.of_eval hYm).aemeasurable hφ.aestronglyMeasurable).symm
      _ = ∫ ω, φ (fun j ↦ inc j ω) ∂P := by
          rw [hlaw]
          exact integral_map (Measurable.of_eval hinc_m).aemeasurable hφ.aestronglyMeasurable
      _ = ∫ ω, |M₀ 1 ω| ^ p ∂P := integral_congr_ae (hsum_inc.mono fun ω hω ↦ by simp [φ, hω])
  have hSX := memLp_finsetSum Finset.univ fun j _ ↦ hXLp j
  have hSX' := memLp_finsetSum Finset.univ fun j _ ↦ hX'Lp j
  have hint_le := integral_mono (hint (memLp_finsetSum Finset.univ fun j _ ↦ hWLp j))
    (Integrable.const_mul (Integrable.add (by simpa using hint hSX)
      (by simpa using hint hSX')) ((2 : ℝ) ^ (p - 1))) fun z ↦ by
    have heq : (∑ j : Fin (m + 1), W j z) = (∑ j, X j z) + -(∑ j, X' j z) := by
      change (∑ j : Fin (m + 1), (X j z - X' j z)) = _; rw [Finset.sum_sub_distrib, sub_eq_add_neg]
    rw [heq]; exact (abs_add_rpow_le (∑ j, X j z) (-(∑ j, X' j z)) hp1).trans_eq (by simp)
  rw [integral_const_mul, integral_add' (by simpa using hint hSX) (by simpa using hint hSX'),
    hsum_int X hXm (iIndepFun_pi fun _ ↦ measurable_fst.aemeasurable) (fun j ↦ (hmp_X j).map_eq),
    hsum_int X' hX'm (iIndepFun_pi fun _ ↦ measurable_snd.aemeasurable)
      (fun j ↦ (hmp_X' j).map_eq)] at hint_le
  have hupper : ∫ z, |∑ j : Fin (m + 1), W j z| ^ p ∂μ ≤ (2 : ℝ) ^ p * ∫ ω, |M₀ 1 ω| ^ p ∂P := by
    calc ∫ z, |∑ j : Fin (m + 1), W j z| ^ p ∂μ
        ≤ (2 : ℝ) ^ (p - 1) * (∫ ω, |M₀ 1 ω| ^ p ∂P + ∫ ω, |M₀ 1 ω| ^ p ∂P) := hint_le
      _ = ((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 : ℝ)) * ∫ ω, |M₀ 1 ω| ^ p ∂P := by
          rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ p * ∫ ω, |M₀ 1 ω| ^ p ∂P := by rw [← Real.rpow_add two_pos, sub_add_cancel]
  calc (m : ℝ) * ∫ ω, |M₀ h ω| ^ p ∂P
      = ∑ _j : Fin m, ∫ ω, |M₀ h ω| ^ p ∂P := by simp
    _ ≤ ∑ j : Fin m, ∫ z, |W j.castSucc z| ^ p ∂μ := Finset.sum_le_sum fun j _ ↦ h_desym j
    _ ≤ ∫ z, |∑ j : Fin m, W j.castSucc z| ^ p ∂μ := hsum_init
    _ ≤ ∫ z, |∑ j : Fin (m + 1), W j z| ^ p ∂μ := h_add_rem
    _ ≤ (2 : ℝ) ^ p * ∫ ω, |M₀ 1 ω| ^ p ∂P := hupper

/-- **Dyadic subdivision moment inequality for centered real càdlàg Lévy processes**: for any
centered càdlàg Lévy process `M₀` with `M₀ 1 ∈ L^p(P)` (`p ≥ 2`), any `n : ℕ`, and any step size
`0 ≤ h` with `(2 ^ n : ℝ) * h ≤ 1`,
`(2 ^ n : ℝ) * ∫ ω, |M₀ h ω| ^ p ∂P ≤ 2 ^ (p + 1) * ∫ ω, |M₀ 1 ω| ^ p ∂P`. -/
theorem dyadic_subdiv_abs_rpow_le {M₀ : ℝ → Ω → ℝ} (hM₀ : IsLevyProcess P M₀)
    {p : ℝ} (hp : 2 ≤ p) (hmean : ∫ ω, M₀ 1 ω ∂P = 0)
    (hLp1 : MemLp (M₀ 1) (ENNReal.ofReal p) P) (n : ℕ) {h : ℝ} (hh0 : 0 ≤ h)
    (hh1 : (2 : ℝ) ^ n * h ≤ 1) :
    (2 : ℝ) ^ n * ∫ ω, |M₀ h ω| ^ p ∂P ≤ (2 : ℝ) ^ (p + 1) * ∫ ω, |M₀ 1 ω| ^ p ∂P := by
  have h1 : (2 : ℝ) ^ n * ∫ ω, |M₀ h ω| ^ p ∂P ≤ (2 : ℝ) ^ p * ∫ ω, |M₀ 1 ω| ^ p ∂P := by
    simpa using nat_subdiv_abs_rpow_le hM₀ hp hmean hLp1 (2 ^ n) hh0 (by simpa using hh1)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))

private lemma small_step_abs_rpow_le {M₀ : ℝ → Ω → ℝ} (hM₀ : IsLevyProcess P M₀)
    {p : ℝ} (hp : 2 ≤ p) (hmean : ∫ ω, M₀ 1 ω ∂P = 0)
    (hLp1 : MemLp (M₀ 1) (ENNReal.ofReal p) P) {h : ℝ} (hh0 : 0 ≤ h) (hh_half : h ≤ 1 / 2) :
    ∫ ω, |M₀ h ω| ^ p ∂P ≤ ((3 : ℝ) / 2 * (2 : ℝ) ^ p) * h * ∫ ω, |M₀ 1 ω| ^ p ∂P := by
  have hp_pos : 0 < p := by linarith
  rcases eq_or_lt_of_le hh0 with rfl | hh_pos
  · simp [show M₀ 0 = 0 from funext hM₀.zero_apply, Real.zero_rpow hp_pos.ne']
  · let k : ℕ := ⌊1 / h⌋₊
    have hk_ge2 : 2 ≤ k := Nat.le_floor ((le_div_iff₀ hh_pos).mpr (by norm_num; linarith))
    have hkh : (k : ℝ) * h ≤ 1 := (le_div_iff₀ hh_pos).mp (Nat.floor_le (by positivity))
    have hk1_le : 1 / h ≤ ((3 : ℝ) / 2) * k := (Nat.lt_floor_add_one (1 / h)).le.trans (by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
      linarith)
    have h1_le : 1 ≤ ((3 : ℝ) / 2) * k * h := by
      have := mul_le_mul_of_nonneg_right hk1_le hh_pos.le
      rwa [one_div_mul_cancel hh_pos.ne'] at this
    have hlhs :
        ∫ ω, |M₀ h ω| ^ p ∂P ≤ (((3 : ℝ) / 2) * h) * ((k : ℝ) * ∫ ω, |M₀ h ω| ^ p ∂P) := by
      have hnn :
          0 ≤ ∫ ω, |M₀ h ω| ^ p ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      linarith [mul_le_mul_of_nonneg_right h1_le hnn]
    exact hlhs.trans ((mul_le_mul_of_nonneg_left (nat_subdiv_abs_rpow_le hM₀ hp hmean hLp1 k
      hh_pos.le hkh) (by positivity)).trans_eq (by ring))

private abbrev unifCell (T : ℝ≥0) (N : ℕ) (j : Fin N) : Set ℝ≥0 :=
  Ioc ((j : ℝ≥0) * (T / N)) (((j : ℝ≥0) + 1) * (T / N))

private lemma unifCell_le_T (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (j : Fin N) :
    ((j : ℝ≥0) + 1) * (T / N) ≤ T := by
  rw [← NNReal.coe_le_coe]; push_cast
  calc ((j : ℝ) + 1) * ((T : ℝ) / N) ≤ (N : ℝ) * ((T : ℝ) / N) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.isLt) (by positivity)
    _ = T := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')

private lemma unifCell_meas (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (j : Fin N) :
    timeMeasure T (unifCell T N j) = ENNReal.ofReal ((T : ℝ) / N) := by
  rw [unifCell, timeMeasure_Ioc, min_eq_left (unifCell_le_T T hN j)]; push_cast; congr 1; ring

private lemma unifCell_disjoint {T : ℝ≥0} {N : ℕ} : Pairwise (Disjoint on unifCell T N) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact (hxi.2.trans (mul_le_mul_left (by exact_mod_cast Nat.succ_le_of_lt hlt) _)).not_gt hxj.1
  · exact (hxj.2.trans (mul_le_mul_left (by exact_mod_cast Nat.succ_le_of_lt hlt) _)).not_gt hxi.1

private lemma unifCell_iUnion (T : ℝ≥0) {N : ℕ} (hN : 0 < N) :
    (⋃ j : Fin N, unifCell T N j) = Ioc 0 T := by
  ext x; simp only [Set.mem_iUnion, unifCell, Set.mem_Ioc]; refine ⟨?_, ?_⟩
  · rintro ⟨j, h1, h2⟩; exact ⟨lt_of_le_of_lt (by positivity) h1, h2.trans (unifCell_le_T T hN j)⟩
  · rintro ⟨hx0, hxT⟩
    have hh_pos : 0 < (T : ℝ) / N :=
      div_pos (by exact_mod_cast hx0.trans_le hxT) (Nat.cast_pos.mpr hN)
    let k : ℕ := ⌈(x : ℝ) / ((T : ℝ) / N)⌉₊
    have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hx0) hh_pos)
    have hk_le : k ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hh_pos).mpr <|
      calc (x : ℝ) ≤ T := by exact_mod_cast hxT
        _ = (N : ℝ) * ((T : ℝ) / N) := (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')).symm)
    let idx : Fin N := ⟨k - 1, by omega⟩
    have hk1 : ((idx : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [idx, Nat.cast_sub hk_pos]
    refine ⟨idx, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe]
      simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, hk1]
      have hlt_k : ((k - 1 : ℕ) : ℝ) < (x : ℝ) / ((T : ℝ) / N) :=
        Nat.lt_ceil.mp (by omega : k - 1 < k)
      rw [Nat.cast_sub hk_pos, Nat.cast_one] at hlt_k
      exact (lt_div_iff₀ hh_pos).mp hlt_k
    · rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_div,
        NNReal.coe_natCast, hk1, sub_add_cancel]
      exact (div_le_iff₀ hh_pos).mp (Nat.le_ceil _)

private lemma timeMeasure_restrict_Ioc_self (T : ℝ≥0) :
    (timeMeasure T).restrict (Ioc 0 T) = timeMeasure T :=
  Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (by
    rw [show {x | x ∈ Ioc (0 : ℝ≥0) T}ᶜ = (Ioc 0 T)ᶜ from rfl,
      measure_compl measurableSet_Ioc (measure_ne_top _ _), timeMeasure_univ, timeMeasure_Ioc,
      min_self, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal, tsub_self]))

private lemma centeredDetIntegralL2_unifCell_ae (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) :
    have := hM.isProbabilityMeasure
    ⇑(hM.centeredDetIntegralL2 hM2 T
      (∑ j : Fin N, indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j)
        measurableSet_Ioc (measure_ne_top _ _) (c j))) =ᵐ[P]
      fun ω ↦ ∑ j : Fin N, c j *
        ((M (((j : ℝ≥0) + 1) * (T / N)) ω -
            (((j : ℝ≥0) + 1) * (T / N) : ℝ) * ∫ ω', M 1 ω' ∂P) -
          (M ((j : ℝ≥0) * (T / N)) ω - ((j : ℝ≥0) * (T / N) : ℝ) * ∫ ω', M 1 ω' ∂P)) := by
  have := hM.isProbabilityMeasure
  let μ1 := ∫ ω, M 1 ω ∂P
  have hterm (j : Fin N) :
      ⇑(hM.centeredDetIntegralL2 hM2 T
        (indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j)
          measurableSet_Ioc (measure_ne_top _ _) (c j))) =ᵐ[P]
      fun ω ↦ c j * ((M (((j : ℝ≥0) + 1) * (T / N)) ω -
          (((j : ℝ≥0) + 1) * (T / N) : ℝ) * μ1) -
        (M ((j : ℝ≥0) * (T / N)) ω - ((j : ℝ≥0) * (T / N) : ℝ) * μ1)) := by
    let b : ℝ≥0 := ((j : ℝ≥0) + 1) * (T / N)
    let a : ℝ≥0 := (j : ℝ≥0) * (T / N)
    have hab : a ≤ b := mul_le_mul_left (le_add_of_nonneg_right zero_le_one) _
    have hbT : b ≤ T := unifCell_le_T T hN j
    rw [hM.centeredDetIntegralL2_indicatorConstLp_Ioc_of_le hM2 T hab (c j),
      min_eq_left hbT, min_eq_left (hab.trans hbT)]
    filter_upwards [Lp.coeFn_smul (c j) (hM.toL2 hM2 b - hM.toL2 hM2 a -
        Lp.const 2 P (((b : ℝ) - a) * μ1)),
      Lp.coeFn_sub (hM.toL2 hM2 b - hM.toL2 hM2 a) (Lp.const 2 P (((b : ℝ) - a) * μ1)),
      Lp.coeFn_sub (hM.toL2 hM2 b) (hM.toL2 hM2 a),
      hM.coeFn_toL2 hM2 b.2, hM.coeFn_toL2 hM2 a.2,
      Lp.coeFn_const 2 P (((b : ℝ) - a) * μ1)] with ω hsm h1 h2 hv1 hv0 hvc
    change ⇑(c j • (hM.toL2 hM2 b - hM.toL2 hM2 a - Lp.const 2 P (((b : ℝ) - a) * μ1))) ω = _
    rw [hsm, Pi.smul_apply, smul_eq_mul, h1, Pi.sub_apply, h2, Pi.sub_apply,
      show ⇑(hM.toL2 hM2 b) ω = M b ω from hv1,
      show ⇑(hM.toL2 hM2 a) ω = M a ω from hv0,
      show ⇑(Lp.const 2 P (((b : ℝ) - a) * μ1)) ω = ((b : ℝ) - a) * μ1 from hvc]
    dsimp only [μ1, a, b]; push_cast; ring
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j : Fin N ↦ hM.centeredDetIntegralL2 hM2 T
        (indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j)
          measurableSet_Ioc (measure_ne_top _ _) (c j))),
    (eventually_all_finset Finset.univ).mpr fun j _ ↦ hterm j] with ω hsum hall
  rw [hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun j hj ↦ hall j hj

private lemma uniform_step_centered_rpow_le (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p) (hMp : MemLp (M 1) (ENNReal.ofReal p) P)
    {N : ℕ} (hN_pos : 0 < N) (hTh : (T : ℝ) / N ≤ 1 / 2) (c : Fin N → ℝ) :
    have := hM.isProbabilityMeasure
    ∫ ω, |hM.centeredDetIntegralL2 hM2 T
        (∑ j : Fin N, indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j)
          measurableSet_Ioc (measure_ne_top _ _) (c j)) ω| ^ p ∂P ≤
      levySubdivConst p * levyTimeScaleConst p T *
        (∫ ω, |M 1 ω - ∫ ω', M 1 ω' ∂P| ^ p ∂P) * (∑ j : Fin N, |c j| ^ p * ((T : ℝ) / N)) := by
  have := hM.isProbabilityMeasure; dsimp only
  have hp_pos : 0 < p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  let h : ℝ := (T : ℝ) / N
  have hh0 : 0 ≤ h := by positivity
  let μ1 : ℝ := ∫ ω, M 1 ω ∂P
  let M₀ : ℝ → Ω → ℝ := fun t ω ↦ M t ω - t * μ1
  have hM₀ : IsLevyProcess P M₀ := by
    convert isLevyProcess_add_mul_const hM (-μ1) using 2; ext ω; simp [M₀, sub_eq_add_neg]
  have hM₀_mean1 : ∫ ω, M₀ 1 ω ∂P = 0 := by
    simp [M₀, integral_sub (hM2.integrable one_le_two) (integrable_const _), μ1]
  have hM₀_Lp1 : MemLp (M₀ 1) (ENNReal.ofReal p) P := by
    convert hMp.sub (memLp_const μ1) using 1; ext ω; simp [M₀]
  have hM₀_L2 : MemLp (M₀ 1) 2 P := by
    convert hM2.sub (memLp_const μ1) using 1; ext ω; simp [M₀]
  let τ : Fin (N + 1) → ℝ≥0 := fun j ↦ (j : ℝ≥0) * (T / N)
  have hτ_mono : Monotone τ := fun i j hij ↦
    mul_le_mul_left (Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hij)) (T / N)
  let inc : Fin N → Ω → ℝ := fun j ω ↦ M₀ (τ j.succ) ω - M₀ (τ j.castSucc) ω
  let X : Fin N → Ω → ℝ := fun j ω ↦ c j * inc j ω
  have hX_indep : iIndepFun X P := (hM₀.hasIndepIncrements N τ hτ_mono).comp
    (fun j x ↦ c j * x) (fun _ ↦ measurable_const.mul measurable_id)
  have hinc_Lp (j : Fin N) : MemLp (inc j) (ENNReal.ofReal p) P :=
    hM₀.memLp_sub_eval (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.mpr (hτ_mono (Fin.castSucc_le_succ j))) hM₀_Lp1
  have hinc_mean (j : Fin N) : ∫ ω, inc j ω ∂P = 0 := by
    simpa [inc, hM₀_mean1] using hM₀.integral_sub_eval (s := (τ j.castSucc : ℝ))
      (t := (τ j.succ : ℝ)) (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.mpr (hτ_mono (Fin.castSucc_le_succ j))) (hM₀_L2.integrable one_le_two)
  have hros := integral_norm_pow_sum_le_hilbert_rosenthal (H := ℝ) (s := Finset.univ)
    hp hX_indep (fun j _ ↦ by dsimp only [X]; rw [integral_const_mul, hinc_mean j, mul_zero])
    (fun j _ ↦ (hinc_Lp j).const_mul (c j))
  let E1p : ℝ := ∫ ω, |M₀ 1 ω| ^ p ∂P
  have hE1p_nn : 0 ≤ E1p := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hrp_sq_abs (u : ℝ) : (u ^ 2) ^ (p / 2) = |u| ^ p := by
    rw [← sq_abs, ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg _)]; ring_nf
  have hvar_rpow_le : (∫ ω, (M₀ 1 ω) ^ 2 ∂P) ^ (p / 2) ≤ E1p := by
    have hp_int : Integrable (fun ω ↦ ((M₀ 1 ω) ^ 2) ^ (p / 2)) P := by
      rw [show (fun ω ↦ ((M₀ 1 ω) ^ 2) ^ (p / 2)) = fun ω ↦ |M₀ 1 ω| ^ p from
        funext fun _ ↦ hrp_sq_abs _]
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        hM₀_Lp1.integrable_norm_rpow (by simp [hp_pos]) ENNReal.ofReal_ne_top
    exact ((convexOn_rpow hp2).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)) isClosed_Ici
      (Eventually.of_forall fun ω ↦ sq_nonneg (M₀ 1 ω)) hM₀_L2.integrable_sq hp_int).trans_eq
      (integral_congr_ae (Eventually.of_forall fun ω ↦ hrp_sq_abs _))
  have hstep_len (j : Fin N) : (τ j.succ : ℝ) - (τ j.castSucc : ℝ) = h := by
    simp only [τ, h, NNReal.coe_mul, NNReal.coe_natCast, Fin.val_succ, Fin.val_castSucc]
    push_cast; ring
  have hdisc_jensen : (∑ j : Fin N, c j ^ 2 * h) ^ (p / 2) ≤
      levyTimeScaleConst p T * (∑ j : Fin N, |c j| ^ p * h) := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg T) with hT0 | hT_pos
    · have hh0' : h = 0 := by simp [h, ← hT0]
      simp [hh0', Real.zero_rpow (by linarith : p / 2 ≠ 0)]
    · have hw : ∑ _j ∈ (Finset.univ : Finset (Fin N)), ((1 : ℝ) / N) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hN_pos.ne')
      have hj := mul_le_mul_of_nonneg_left
        ((convexOn_rpow hp2).map_sum_le (fun _ _ ↦ by positivity) hw (fun j _ ↦ sq_nonneg (c j)))
        (Real.rpow_nonneg hT_pos.le (p / 2))
      simp only [smul_eq_mul, hrp_sq_abs] at hj
      have hl : (T : ℝ) ^ (p / 2) * (∑ j : Fin N, (1 : ℝ) / N * c j ^ 2) ^ (p / 2) =
          (∑ j : Fin N, c j ^ 2 * h) ^ (p / 2) := by
        rw [← Real.mul_rpow hT_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity), Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [h]; ring
      have hr : (T : ℝ) ^ (p / 2) * ∑ j : Fin N, (1 : ℝ) / N * |c j| ^ p =
          (T : ℝ) ^ (p / 2 - 1) * ∑ j : Fin N, |c j| ^ p * h := by
        rw [show (T : ℝ) ^ (p / 2) = (T : ℝ) ^ (p / 2 - 1) * T from by
          conv_lhs => rw [show p / 2 = (p / 2 - 1) + 1 by ring]
          rw [Real.rpow_add hT_pos, Real.rpow_one], mul_assoc, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [h]; ring
      rw [hl, hr] at hj
      exact hj.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hquad : ∑ j : Fin N, ∫ ω, ‖X j ω‖ ^ 2 ∂P =
      (∫ ω, (M₀ 1 ω) ^ 2 ∂P) * ∑ j : Fin N, c j ^ 2 * h := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvar_j : Var[inc j; P] = h * Var[M₀ 1; P] := by
      simpa [inc, hstep_len j] using hM₀.variance_sub_eval hM₀_L2 (s := (τ j.castSucc : ℝ))
        (t := (τ j.succ : ℝ)) (NNReal.coe_nonneg _)
        (NNReal.coe_le_coe.mpr (hτ_mono (Fin.castSucc_le_succ j)))
    simp only [X, Real.norm_eq_abs, sq_abs, mul_pow, integral_const_mul]
    rw [← variance_of_integral_eq_zero (hinc_Lp j).aemeasurable (hinc_mean j), hvar_j,
      variance_of_integral_eq_zero hM₀_L2.aemeasurable hM₀_mean1]; ring
  have hterm1 : (∑ j : Fin N, ∫ ω, ‖X j ω‖ ^ 2 ∂P) ^ (p / 2) ≤
      levyTimeScaleConst p T * E1p * ∑ j : Fin N, |c j| ^ p * h := by
    rw [hquad, Real.mul_rpow (integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact (mul_le_mul hvar_rpow_le hdisc_jensen
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hE1p_nn).trans_eq (by ring)
  have hsmall := small_step_abs_rpow_le hM₀ hp hM₀_mean1 hM₀_Lp1 hh0 hTh
  have hterm2 : ∑ j : Fin N, ∫ ω, ‖X j ω‖ ^ p ∂P ≤
      ((3 : ℝ) / 2 * (2 : ℝ) ^ p) * E1p * ∑ j : Fin N, |c j| ^ p * h := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hid : IdentDistrib (inc j) (M₀ h) P P := by
      simpa [inc, hstep_len j] using hM₀.identDistrib_sub (τ j.castSucc).2
        (NNReal.coe_le_coe.mpr (hτ_mono (Fin.castSucc_le_succ j)))
    have heq : ∫ ω, ‖X j ω‖ ^ p ∂P = |c j| ^ p * ∫ ω, |M₀ h ω| ^ p ∂P := by
      rw [show (fun ω ↦ ‖X j ω‖ ^ p) = fun ω ↦ |c j| ^ p * |inc j ω| ^ p from
        funext fun ω ↦ by simp [X, Real.norm_eq_abs, Real.mul_rpow], integral_const_mul]
      exact congrArg (|c j| ^ p * ·)
        (hid.comp (by fun_prop : Measurable fun u : ℝ ↦ |u| ^ p)).integral_eq
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg (abs_nonneg _) p)).trans_eq (by ring)
  have hlhs_eq : ∫ ω, |hM.centeredDetIntegralL2 hM2 T
      (∑ j : Fin N, indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j)
        measurableSet_Ioc (measure_ne_top _ _) (c j)) ω| ^ p ∂P =
      ∫ ω, ‖∑ j : Fin N, X j ω‖ ^ p ∂P :=
    integral_congr_ae ((centeredDetIntegralL2_unifCell_ae hM hM2 T hN_pos c).mono fun ω hω ↦ by
      dsimp only; rw [hω]; simp only [X, inc, τ, M₀, μ1, Real.norm_eq_abs, Fin.val_succ,
        Fin.val_castSucc]; push_cast; rfl)
  have hE1p_eq : ∫ ω, |M 1 ω - ∫ ω', M 1 ω' ∂P| ^ p ∂P = E1p :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [M₀, μ1])
  rw [hlhs_eq, hE1p_eq]
  set I_sum : ℝ := ∑ j : Fin N, |c j| ^ p * h
  have hI_nn : 0 ≤ I_sum := Finset.sum_nonneg fun _ _ ↦ by positivity
  let R : ℝ := hilbertRosenthalConst p
  have hRp : R ^ p = (p * (p - 1) * (2 : ℝ) ^ (p - 2)) ^ (p / 2) := hilbertRosenthalConst_rpow hp
  have hR_sq_le : R ^ 2 ≤ R ^ p := by
    rw [← Real.rpow_natCast R 2]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_hilbertRosenthalConst hp) hp
  have hcoef_le : R ^ p + R ^ 2 * ((3 : ℝ) / 2 * (2 : ℝ) ^ p) ≤ levySubdivConst p := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ p :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)) ▸ Real.rpow_le_rpow_of_exponent_le one_le_two hp
    have h2 : 1 + (3 : ℝ) / 2 * (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p + 1) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; linarith
    have h1 : R ^ p + R ^ 2 * ((3 : ℝ) / 2 * (2 : ℝ) ^ p) ≤
        (1 + (3 : ℝ) / 2 * (2 : ℝ) ^ p) * R ^ p := by
      have := mul_le_mul_of_nonneg_right hR_sq_le (by positivity : 0 ≤ (3 : ℝ) / 2 * (2 : ℝ) ^ p)
      linarith
    calc R ^ p + R ^ 2 * ((3 : ℝ) / 2 * (2 : ℝ) ^ p) ≤ (1 + (3 : ℝ) / 2 * (2 : ℝ) ^ p) * R ^ p := h1
      _ ≤ (2 : ℝ) ^ (p + 1) * R ^ p :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (hilbertRosenthalConst_nonneg p) p)
      _ = levySubdivConst p := by rw [levySubdivConst_def, hRp]
  have hros' : ∫ ω, ‖∑ j : Fin N, X j ω‖ ^ p ∂P ≤
      R ^ p * (∑ j : Fin N, ∫ ω, ‖X j ω‖ ^ 2 ∂P) ^ (p / 2) +
        R ^ 2 * ∑ j : Fin N, ∫ ω, ‖X j ω‖ ^ p ∂P := by rwa [hRp, hilbertRosenthalConst_sq hp]
  have hterm2' : ∑ j : Fin N, ∫ ω, ‖X j ω‖ ^ p ∂P ≤
      ((3 : ℝ) / 2 * (2 : ℝ) ^ p) * (levyTimeScaleConst p T * E1p * I_sum) :=
    hterm2.trans (by
      have h1 : (1 : ℝ) ≤ levyTimeScaleConst p T := by
        rw [levyTimeScaleConst_def]; exact le_max_left 1 _
      have hsc : E1p * I_sum ≤ levyTimeScaleConst p T * E1p * I_sum := by
        simpa [mul_assoc] using le_mul_of_one_le_left (mul_nonneg hE1p_nn hI_nn) h1
      rw [mul_assoc ((3 : ℝ) / 2 * (2 : ℝ) ^ p)]
      exact mul_le_mul_of_nonneg_left hsc (by positivity))
  calc ∫ ω, ‖∑ j : Fin N, X j ω‖ ^ p ∂P
      ≤ R ^ p * (levyTimeScaleConst p T * E1p * I_sum) +
          R ^ 2 * (((3 : ℝ) / 2 * (2 : ℝ) ^ p) * (levyTimeScaleConst p T * E1p * I_sum)) :=
        hros'.trans (add_le_add
          (mul_le_mul_of_nonneg_left hterm1 (Real.rpow_nonneg (hilbertRosenthalConst_nonneg p) p))
          (mul_le_mul_of_nonneg_left hterm2' (sq_nonneg R)))
    _ = (R ^ p + R ^ 2 * ((3 : ℝ) / 2 * (2 : ℝ) ^ p)) *
          (levyTimeScaleConst p T * E1p * I_sum) := by ring
    _ ≤ levySubdivConst p * (levyTimeScaleConst p T * E1p * I_sum) :=
        mul_le_mul_of_nonneg_right hcoef_le
          (mul_nonneg (mul_nonneg (levyTimeScaleConst_nonneg p T) hE1p_nn) hI_nn)
    _ = levySubdivConst p * levyTimeScaleConst p T * E1p * I_sum := by ring

private noncomputable def cellAvg (T : ℝ≥0) (N : ℕ) (g : Lp ℝ 2 (timeMeasure T)) (j : Fin N) : ℝ :=
  if (T : ℝ) = 0 then 0 else ((N : ℝ) / (T : ℝ)) * ∫ s in unifCell T N j, g s ∂timeMeasure T

private noncomputable def projUnifLp (T : ℝ≥0) (N : ℕ) (g : Lp ℝ 2 (timeMeasure T)) :
    Lp ℝ 2 (timeMeasure T) :=
  ∑ j : Fin N, indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j)
    measurableSet_Ioc (measure_ne_top _ _) (cellAvg T N g j)

private lemma projUnifLp_sub (T : ℝ≥0) (N : ℕ) (f g : Lp ℝ 2 (timeMeasure T)) :
    projUnifLp T N (f - g) = projUnifLp T N f - projUnifLp T N g := by
  have hind_sub (s : Set ℝ≥0) (hs : MeasurableSet s) (hμs : timeMeasure T s ≠ ∞) (a b : ℝ) :
      indicatorConstLp (μ := timeMeasure T) 2 hs hμs (a - b) =
        indicatorConstLp (μ := timeMeasure T) 2 hs hμs a -
          indicatorConstLp (μ := timeMeasure T) 2 hs hμs b := by
    have heq (c : ℝ) : indicatorConstLp (μ := timeMeasure T) 2 hs hμs c =
        c • indicatorConstLp (μ := timeMeasure T) 2 hs hμs (1 : ℝ) := by
      simpa [smul_eq_mul, mul_one] using TauCeti.indicatorConstLp_smul hs hμs c (1 : ℝ)
    rw [heq (a - b), heq a, heq b, sub_smul]
  dsimp only [projUnifLp]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hind_sub]; congr 1
  by_cases hT0 : (T : ℝ) = 0
  · simp [cellAvg, hT0]
  · simp only [cellAvg, hT0, ↓reduceIte, ← mul_sub]; congr 1
    rw [← integral_sub ((Lp.memLp f).integrable one_le_two).integrableOn
      ((Lp.memLp g).integrable one_le_two).integrableOn]
    exact setIntegral_congr_ae measurableSet_Ioc ((Lp.coeFn_sub f g).mono fun _ hx _ ↦ hx)

private lemma jensen_cellAvg_le (T : ℝ≥0) {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q)
    (g : Lp ℝ 2 (timeMeasure T)) (hg : MemLp g (ENNReal.ofReal q) (timeMeasure T)) :
    ∑ j : Fin N, |cellAvg T N g j| ^ q * ((T : ℝ) / N) ≤ ∫ s, |g s| ^ q ∂timeMeasure T := by
  have hq_pos : 0 < q := by linarith
  rcases eq_or_lt_of_le (NNReal.coe_nonneg T) with hT0 | hT_pos
  · have hTn : T = 0 := NNReal.coe_eq_zero.mp hT0.symm; subst hTn; simp [cellAvg, timeMeasure_zero]
  · have hh_pos : 0 < (T : ℝ) / N := div_pos hT_pos (Nat.cast_pos.mpr hN)
    have hint_g : Integrable g (timeMeasure T) :=
      hg.integrable (by simpa using ENNReal.ofReal_le_ofReal hq)
    have hint_gq : Integrable (fun s ↦ |g s| ^ q) (timeMeasure T) := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using
        hg.integrable_norm_rpow (by simp [hq_pos]) ENNReal.ofReal_ne_top
    have hcell (j : Fin N) : |cellAvg T N g j| ^ q * ((T : ℝ) / N) ≤
        ∫ s in unifCell T N j, |g s| ^ q ∂timeMeasure T := by
      let μS := (ENNReal.ofReal ((N : ℝ) / (T : ℝ))) • (timeMeasure T).restrict (unifCell T N j)
      have : IsProbabilityMeasure μS := ⟨by
        simp only [μS, smul_apply, Measure.restrict_apply_univ, unifCell_meas T hN j, smul_eq_mul,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ) / (T : ℝ))]
        rw [show ((N : ℝ) / (T : ℝ)) * ((T : ℝ) / N) = 1 by field_simp [hT_pos.ne', hN.ne'],
          ENNReal.ofReal_one]⟩
      have hj := (convexOn_univ_abs_rpow hq).map_integral_le (μ := μS)
        (continuous_abs.rpow_const fun _ ↦ Or.inr hq_pos.le).continuousOn isClosed_univ
        (Eventually.of_forall fun _ ↦ Set.mem_univ _)
        (hint_g.restrict.smul_measure ENNReal.ofReal_ne_top)
        (hint_gq.restrict.smul_measure ENNReal.ofReal_ne_top)
      rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul, smul_eq_mul, show ((N : ℝ) / (T : ℝ)) * ∫ s in unifCell T N j, g s
          ∂timeMeasure T = cellAvg T N g j by simp [cellAvg, hT_pos.ne']] at hj
      exact (mul_le_mul_of_nonneg_right hj hh_pos.le).trans_eq (by
        rw [mul_right_comm, show ((N : ℝ) / (T : ℝ)) * ((T : ℝ) / N) = 1 by
          field_simp [hT_pos.ne', hN.ne'], one_mul])
    calc ∑ j : Fin N, |cellAvg T N g j| ^ q * ((T : ℝ) / N)
        ≤ ∑ j : Fin N, ∫ s in unifCell T N j, |g s| ^ q ∂timeMeasure T :=
          Finset.sum_le_sum fun j _ ↦ hcell j
      _ = ∫ s in ⋃ j ∈ (Finset.univ : Finset (Fin N)), unifCell T N j, |g s| ^ q ∂timeMeasure T :=
          (integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc)
            (fun _ _ _ _ hij ↦ unifCell_disjoint hij) (fun _ _ ↦ hint_gq.integrableOn)).symm
      _ = ∫ s, |g s| ^ q ∂timeMeasure T := by
          rw [show (⋃ j ∈ (Finset.univ : Finset (Fin N)), unifCell T N j) =
              ⋃ j : Fin N, unifCell T N j by simp,
            unifCell_iUnion T hN, timeMeasure_restrict_Ioc_self]

private lemma norm_projUnifLp_le (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (g : Lp ℝ 2 (timeMeasure T)) :
    ‖projUnifLp T N g‖ ≤ ‖g‖ := by
  have horth : Pairwise fun i j : Fin N ↦
      ⟪indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N i) measurableSet_Ioc
          (measure_ne_top _ _) (cellAvg T N g i),
        indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j) measurableSet_Ioc
          (measure_ne_top _ _) (cellAvg T N g j)⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only
    rw [L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
      (unifCell_disjoint hij).inter_eq, Measure.real, measure_empty, ENNReal.toReal_zero, zero_smul]
  have hsq_eq : ‖projUnifLp T N g‖ ^ 2 = ∑ j : Fin N, |cellAvg T N g j| ^ 2 * ((T : ℝ) / N) := by
    rw [projUnifLp,
      TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_indicatorConstLp (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num),
      Measure.real, unifCell_meas T hN j, ENNReal.toReal_ofReal (by positivity), mul_pow,
      Real.norm_eq_abs, show (1 : ℝ) / ENNReal.toReal 2 = (1 : ℝ) / 2 by norm_num,
      ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hg2 : MemLp g (ENNReal.ofReal 2) (timeMeasure T) := by simpa using Lp.memLp g
  have hL2 : ‖g‖ ^ 2 = ∫ s, |g s| ^ (2 : ℝ) ∂timeMeasure T := by
    have h := eLpNorm_rpow_eq_ofReal_integral_norm (p := 2) zero_lt_two hg2
    have hp : (eLpNorm (g : ℝ≥0 → ℝ) 2 (timeMeasure T)) ^ (2 : ℕ) =
        ENNReal.ofReal (∫ s, |g s| ^ (2 : ℝ) ∂timeMeasure T) := by
      rw [← ENNReal.rpow_natCast]; convert h using 2; norm_num
    rw [Lp.norm_def, ← ENNReal.toReal_pow, hp,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  have h2 : ‖projUnifLp T N g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [hsq_eq]; simpa [Real.rpow_two, hL2] using jensen_cellAvg_le T hN one_le_two g hg2
  nlinarith [norm_nonneg (projUnifLp T N g), norm_nonneg g]

private lemma projUnifLp_continuous_approx (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (φ : BoundedContinuousFunction ℝ≥0 ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ (T : ℝ) / N ≤ 1 / 2 ∧
      ‖projUnifLp T N (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ φ) -
        BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ φ‖ ≤ ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous φ.continuous.continuousOn)
    (ε / Real.sqrt T) (div_pos hε (Real.sqrt_pos.mpr hT))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ((T : ℝ) / δ) (2 * (T : ℝ)))
  let N := N₀ + 1; have hN : 0 < N := Nat.succ_pos N₀
  have hh_pos : 0 < (T : ℝ) / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hTM : (T : ℝ) / N ≤ 1 / 2 := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr <| by
    have : 2 * (T : ℝ) < N := (le_max_right _ _).trans_lt (hN₀.trans (by norm_cast; omega))
    linarith
  have hh_lt_δ : (T : ℝ) / N < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr <| by
    have h1 : (T : ℝ) / δ < N := (le_max_left _ _).trans_lt (hN₀.trans (by norm_cast; omega))
    rw [mul_comm]; exact (div_lt_iff₀ hδ_pos).mp h1
  let fLp := BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ φ
  have hf_ae : (fLp : ℝ≥0 → ℝ) =ᵐ[timeMeasure T] φ :=
    BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ φ
  have hint_φ : Integrable φ (timeMeasure T) := Integrable.of_bound
    φ.continuous.aestronglyMeasurable ‖φ‖ (Eventually.of_forall fun x ↦ φ.norm_coe_le_norm x)
  have hosc (j : Fin N) (s : ℝ≥0) (hs : s ∈ unifCell T N j) :
      |cellAvg T N fLp j - φ s| ≤ ε / Real.sqrt T := by
    have hpt : ∀ t ∈ unifCell T N j, |φ t - φ s| ≤ ε / Real.sqrt T := fun t ht ↦ by
      have hdist : dist t s < δ := by
        rw [NNReal.dist_eq, abs_sub_lt_iff]
        have hlt1 : (t : ℝ) - s < (T : ℝ) / N := by
          have ht2 : (t : ℝ) ≤ ((j : ℝ) + 1) * ((T : ℝ) / N) := by exact_mod_cast ht.2
          have hs1 : (j : ℝ) * ((T : ℝ) / N) < s := by exact_mod_cast hs.1
          linarith
        have hlt2 : (s : ℝ) - t < (T : ℝ) / N := by
          have hs2 : (s : ℝ) ≤ ((j : ℝ) + 1) * ((T : ℝ) / N) := by exact_mod_cast hs.2
          have ht1 : (j : ℝ) * ((T : ℝ) / N) < t := by exact_mod_cast ht.1
          linarith
        exact ⟨hlt1.trans hh_lt_δ, hlt2.trans hh_lt_δ⟩
      exact (Real.dist_eq _ _ ▸ hδ t ⟨by positivity, ht.2.trans (unifCell_le_T T hN j)⟩
        s ⟨by positivity, hs.2.trans (unifCell_le_T T hN j)⟩ hdist).le
    have havg :
        cellAvg T N fLp j = ((N : ℝ) / (T : ℝ)) * ∫ t in unifCell T N j, φ t ∂timeMeasure T := by
      simp only [cellAvg, hT.ne', ↓reduceIte]
      rw [setIntegral_congr_ae measurableSet_Ioc (hf_ae.mono fun _ ht _ ↦ ht)]
    have hm_real : (timeMeasure T).real (unifCell T N j) = (T : ℝ) / N := by
      rw [Measure.real, unifCell_meas T hN j, ENNReal.toReal_ofReal hh_pos.le]
    have hdiff : cellAvg T N fLp j - φ s =
        ((N : ℝ) / (T : ℝ)) * ∫ t in unifCell T N j, (φ t - φ s) ∂timeMeasure T := by
      rw [havg, integral_sub hint_φ.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
        setIntegral_const, smul_eq_mul, hm_real, mul_sub]
      congr 1; field_simp [hT.ne', hN.ne']
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := timeMeasure T)
      (measure_lt_top (timeMeasure T) (unifCell T N j))
      (fun t ht ↦ show ‖φ t - φ s‖ ≤ ε / Real.sqrt T by rw [Real.norm_eq_abs]; exact hpt t ht)
    rw [Real.norm_eq_abs, hm_real] at hnorm
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq
      (by field_simp [hT.ne', hN.ne'])
  refine ⟨N, hN, hTM, ?_⟩
  have hnorm_eq : ‖projUnifLp T N fLp - fLp‖ ^ 2 =
      ∫ s, ((projUnifLp T N fLp - fLp) s) ^ 2 ∂timeMeasure T := by
    have h := eLpNorm_rpow_eq_ofReal_integral_norm (p := 2) zero_lt_two
      (by simpa using Lp.memLp (projUnifLp T N fLp - fLp))
    have hp : (eLpNorm (⇑(projUnifLp T N fLp - fLp)) 2 (timeMeasure T)) ^ (2 : ℕ) =
        ENNReal.ofReal (∫ s, ((projUnifLp T N fLp - fLp) s) ^ 2 ∂timeMeasure T) := by
      rw [← ENNReal.rpow_natCast]; convert h using 2 <;> simp
    rw [Lp.norm_def, ← ENNReal.toReal_pow, hp,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hproj_ae : (projUnifLp T N fLp : ℝ≥0 → ℝ) =ᵐ[timeMeasure T]
      fun s ↦ ∑ j : Fin N, (unifCell T N j).indicator (fun _ ↦ cellAvg T N fLp j) s := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin N ↦
        indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j)
          measurableSet_Ioc (measure_ne_top _ _) (cellAvg T N fLp j)),
      (eventually_all_finset Finset.univ).mpr fun j _ ↦
        (indicatorConstLp_coeFn : (indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j)
          measurableSet_Ioc (measure_ne_top _ _) (cellAvg T N fLp j) : ℝ≥0 → ℝ) =ᵐ[timeMeasure T]
          (unifCell T N j).indicator fun _ ↦ cellAvg T N fLp j)] with s hsum hall
    change (⇑(∑ j : Fin N, indicatorConstLp (μ := timeMeasure T) 2 (s := unifCell T N j)
        measurableSet_Ioc (measure_ne_top _ _) (cellAvg T N fLp j))) s = _
    rw [hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun j hj ↦ hall j hj
  have hpt_bd :
      ∀ᵐ s ∂timeMeasure T, ((projUnifLp T N fLp - fLp) s) ^ 2 ≤ (ε / Real.sqrt T) ^ 2 := by
    have h_mem : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
      have h1 : ∀ᵐ s ∂(timeMeasure T).restrict (Ioc 0 T), s ∈ Ioc 0 T :=
        ae_restrict_mem measurableSet_Ioc
      rwa [timeMeasure_restrict_Ioc_self] at h1
    filter_upwards [Lp.coeFn_sub (projUnifLp T N fLp) fLp, hproj_ae, hf_ae, h_mem]
      with s hsub hproj hfs hsIoc
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((unifCell_iUnion T hN).symm ▸ hsIoc)
    have hsum_j : ∑ k : Fin N, (unifCell T N k).indicator (fun _ ↦ cellAvg T N fLp k) s =
        cellAvg T N fLp j := by
      rw [Finset.sum_eq_single j]
      · exact Set.indicator_of_mem hj _
      · intro k _ hkj
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (unifCell_disjoint hkj.symm) hj) _
      · intro hj0; exact absurd (Finset.mem_univ j) hj0
    rw [hsub, Pi.sub_apply, hproj, hsum_j, hfs, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hosc j s hj) 2
  have hsq : ‖projUnifLp T N fLp - fLp‖ ^ 2 ≤ ε ^ 2 := by
    calc ‖projUnifLp T N fLp - fLp‖ ^ 2
        = ∫ s, ((projUnifLp T N fLp - fLp) s) ^ 2 ∂timeMeasure T := hnorm_eq
      _ ≤ ∫ _s, (ε / Real.sqrt T) ^ 2 ∂timeMeasure T :=
          integral_mono_ae ((Lp.memLp _).integrable_sq) (integrable_const _) hpt_bd
      _ = (T : ℝ) * (ε / Real.sqrt T) ^ 2 := by
          simp [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ]
      _ = ε ^ 2 := by rw [div_pow, Real.sq_sqrt hT.le]; field_simp [hT.ne']
  nlinarith [norm_nonneg (projUnifLp T N fLp - fLp), hε]

private lemma uniform_avg_approx_Lp (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (g : Lp ℝ 2 (timeMeasure T)) :
    ∃ u : ℕ → ℕ, (∀ n, 0 < u n) ∧ (∀ n, (T : ℝ) / u n ≤ 1 / 2) ∧
      Tendsto (fun n ↦ projUnifLp T (u n) g) atTop (𝓝 g) := by
  have : SigmaCompactSpace ℝ≥0 := NNReal.isClosedEmbedding_coe.sigmaCompactSpace
  have hdense : DenseRange (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ) :=
    BoundedContinuousFunction.toLp_denseRange ℝ (timeMeasure T) ℝ ENNReal.ofNat_ne_top
  have hstep (n : ℕ) : ∃ N : ℕ, 0 < N ∧ (T : ℝ) / N ≤ 1 / 2 ∧
      ‖projUnifLp T N g - g‖ ≤ 1 / ((n : ℝ) + 1) := by
    let δ : ℝ := 1 / (3 * ((n : ℝ) + 1))
    obtain ⟨_, ⟨φ, rfl⟩, hφ_dist⟩ := Metric.mem_closure_iff.mp (hdense g) δ (by positivity)
    obtain ⟨N, hN, hTM, hN_le⟩ := projUnifLp_continuous_approx T hT φ (by positivity : 0 < δ)
    refine ⟨N, hN, hTM, ?_⟩
    let φLp := BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ φ
    have htri : ‖projUnifLp T N g - g‖ ≤
        ‖projUnifLp T N (g - φLp)‖ + ‖projUnifLp T N φLp - φLp‖ + ‖φLp - g‖ := by
      rw [show projUnifLp T N g - g =
        projUnifLp T N (g - φLp) + (projUnifLp T N φLp - φLp) + (φLp - g) from by
        rw [projUnifLp_sub]; abel]
      linarith [norm_add_le (projUnifLp T N (g - φLp) + (projUnifLp T N φLp - φLp)) (φLp - g),
        norm_add_le (projUnifLp T N (g - φLp)) (projUnifLp T N φLp - φLp)]
    have h1 : ‖projUnifLp T N (g - φLp)‖ ≤ δ :=
      (norm_projUnifLp_le T hN _).trans (by simpa [dist_eq_norm, norm_sub_rev] using hφ_dist.le)
    have h3 : ‖φLp - g‖ ≤ δ := by simpa [φLp, dist_eq_norm, norm_sub_rev] using hφ_dist.le
    calc ‖projUnifLp T N g - g‖ ≤ δ + δ + δ := htri.trans (add_le_add (add_le_add h1 hN_le) h3)
      _ = 1 / ((n : ℝ) + 1) := by dsimp only [δ]; field_simp; ring
  choose u hu_pos hu_M hu_le using hstep
  exact ⟨u, hu_pos, hu_M, tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hu_le tendsto_one_div_add_atTop_nhds_zero_nat)⟩

private lemma centeredDetIntegralL2_memLp_and_bound (hM : IsLevyProcess P M)
    (hM2 : MemLp (M 1) 2 P) (T : ℝ≥0) {f : Lp ℝ 2 (timeMeasure T)} {p : ℝ} (hp : 2 ≤ p)
    (hMp : MemLp (M 1) (ENNReal.ofReal p) P) (hf : MemLp f (ENNReal.ofReal p) (timeMeasure T)) :
    have := hM.isProbabilityMeasure
    MemLp (hM.centeredDetIntegralL2 hM2 T f) (ENNReal.ofReal p) P ∧
      ∫ ω, |hM.centeredDetIntegralL2 hM2 T f ω| ^ p ∂P ≤
        levySubdivConst p * levyTimeScaleConst p T *
          (∫ ω, |M 1 ω - ∫ ω', M 1 ω' ∂P| ^ p ∂P) * ∫ s, |f s| ^ p ∂timeMeasure T := by
  have := hM.isProbabilityMeasure; dsimp only
  have hp_pos : 0 < p := by linarith
  rcases eq_or_lt_of_le (NNReal.coe_nonneg T) with hT0 | hT_pos
  · have hTn : T = 0 := NNReal.coe_eq_zero.mp hT0.symm; subst hTn
    rw [hM.centeredDetIntegralL2_zero hM2 f]
    exact ⟨(MemLp.zero (α := Ω) (p := ENNReal.ofReal p) (μ := P)).ae_eq
      (Lp.coeFn_zero ℝ 2 P).symm, by simp [Real.zero_rpow hp_pos.ne']⟩
  · obtain ⟨u, hu_pos, hu_M, hu_tend⟩ := uniform_avg_approx_Lp T hT_pos f
    let Zn : ℕ → Lp ℝ 2 P := fun n ↦ hM.centeredDetIntegralL2 hM2 T (projUnifLp T (u n) f)
    let C : ℝ := levySubdivConst p * levyTimeScaleConst p T *
      (∫ ω, |M 1 ω - ∫ ω', M 1 ω' ∂P| ^ p ∂P) * ∫ s, |f s| ^ p ∂timeMeasure T
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (levySubdivConst_nonneg hp)
      (levyTimeScaleConst_nonneg p T)) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hZn_mem (n : ℕ) : MemLp (Zn n : Ω → ℝ) (ENNReal.ofReal p) P := by
      let μ1 := ∫ ω, M 1 ω ∂P
      let M₀ : ℝ → Ω → ℝ := fun t ω ↦ M t ω - t * μ1
      have hM₀ : IsLevyProcess P M₀ := by
        convert isLevyProcess_add_mul_const hM (-μ1) using 2; ext ω; simp [M₀, sub_eq_add_neg]
      have hM₀p : MemLp (M₀ 1) (ENNReal.ofReal p) P := by
        convert hMp.sub (memLp_const μ1) using 1; ext ω; simp [M₀]
      have hterm_mem (j : Fin (u n)) : MemLp (fun ω ↦ cellAvg T (u n) f j *
          (M₀ (((j : ℝ≥0) + 1) * (T / u n)) ω - M₀ ((j : ℝ≥0) * (T / u n)) ω))
          (ENNReal.ofReal p) P := by
        let a : ℝ≥0 := (j : ℝ≥0) * (T / u n)
        let b : ℝ≥0 := ((j : ℝ≥0) + 1) * (T / u n)
        have hab : (a : ℝ) ≤ (b : ℝ) :=
          NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (NNReal.coe_nonneg _))
        exact (hM₀.memLp_sub_eval a.2 hab hM₀p).const_mul _
      have hae : (fun ω ↦ ∑ j : Fin (u n), cellAvg T (u n) f j *
          (M₀ (((j : ℝ≥0) + 1) * (T / u n)) ω - M₀ ((j : ℝ≥0) * (T / u n)) ω)) =ᵐ[P]
          (Zn n : Ω → ℝ) :=
        (centeredDetIntegralL2_unifCell_ae hM hM2 T (hu_pos n) (cellAvg T (u n) f)).symm.mono
          fun ω hω ↦ by dsimp only [Zn, M₀, μ1] at hω ⊢; rw [hω]; rfl
      exact (memLp_finsetSum Finset.univ fun j _ ↦ hterm_mem j).ae_eq hae
    have hZn_bd (n : ℕ) : ∫ ω, |Zn n ω| ^ p ∂P ≤ C :=
      (uniform_step_centered_rpow_le hM hM2 T hp hMp (hu_pos n) (hu_M n)
        (cellAvg T (u n) f)).trans (mul_le_mul_of_nonneg_left
          (jensen_cellAvg_le T (hu_pos n) (one_le_two.trans hp) f hf)
          (mul_nonneg (mul_nonneg (levySubdivConst_nonneg hp) (levyTimeScaleConst_nonneg p T))
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))
    have hlim_eLp : Tendsto (fun n ↦ eLpNorm ((Zn n : Ω → ℝ) -
        ⇑(hM.centeredDetIntegralL2 hM2 T f)) 2 P) atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' Zn (hM.centeredDetIntegralL2 hM2 T f)).mp
        (((hM.centeredDetIntegralL2 hM2 T).continuous.tendsto f).comp hu_tend)
    have hres := memLp_and_integral_rpow_le_of_tendsto_L2 hp hC_nn hZn_mem hlim_eLp
      (fun n ↦ by simpa [Real.norm_eq_abs] using hZn_bd n)
    exact ⟨hres.1, by simpa [Real.norm_eq_abs] using hres.2⟩

/-- **Centered deterministic Lévy `L^p` integrability (`p ≥ 2`)**: if `M 1 ∈ L^p(P)` and
`f ∈ L^p(timeMeasure T)`, then `hM.centeredDetIntegralL2 hM2 T f ∈ L^p(P)`. -/
theorem memLp_centeredDetIntegralL2 (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) {f : Lp ℝ 2 (timeMeasure T)} {p : ℝ} (hp : 2 ≤ p)
    (hMp : MemLp (M 1) (ENNReal.ofReal p) P)
    (hf : MemLp f (ENNReal.ofReal p) (timeMeasure T)) :
    MemLp (hM.centeredDetIntegralL2 hM2 T f) (ENNReal.ofReal p) P :=
  (centeredDetIntegralL2_memLp_and_bound hM hM2 T hp hMp hf).1

/-- **Centered deterministic Lévy `L^p` moment inequality (`p ≥ 2`)**:
`∫ ω, |hM.centeredDetIntegralL2 hM2 T f ω| ^ p ∂P ≤ levySubdivConst p * levyTimeScaleConst p T *
(∫ ω, |M 1 ω - ∫ ω', M 1 ω' ∂P| ^ p ∂P) * ∫ s, |f s| ^ p ∂timeMeasure T`. -/
theorem integral_rpow_centeredDetIntegralL2_le (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) {f : Lp ℝ 2 (timeMeasure T)} {p : ℝ} (hp : 2 ≤ p)
    (hMp : MemLp (M 1) (ENNReal.ofReal p) P)
    (hf : MemLp f (ENNReal.ofReal p) (timeMeasure T)) :
    have := hM.isProbabilityMeasure
    ∫ ω, |hM.centeredDetIntegralL2 hM2 T f ω| ^ p ∂P ≤
      levySubdivConst p * levyTimeScaleConst p T *
        (∫ ω, |M 1 ω - ∫ ω', M 1 ω' ∂P| ^ p ∂P) * ∫ s, |f s| ^ p ∂timeMeasure T :=
  (centeredDetIntegralL2_memLp_and_bound hM hM2 T hp hMp hf).2

/-- **Uncentered deterministic Lévy `L^p` integrability (`p ≥ 2`)**: if `M 1 ∈ L^p(P)` and
`f ∈ L^p(timeMeasure T)`, then `hM.detIntegralL2 hM2 T f ∈ L^p(P)`. -/
theorem memLp_detIntegralL2 (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) {f : Lp ℝ 2 (timeMeasure T)} {p : ℝ} (hp : 2 ≤ p)
    (hMp : MemLp (M 1) (ENNReal.ofReal p) P)
    (hf : MemLp f (ENNReal.ofReal p) (timeMeasure T)) :
    MemLp (hM.detIntegralL2 hM2 T f) (ENNReal.ofReal p) P := by
  have := hM.isProbabilityMeasure
  have h1 := hM.memLp_centeredDetIntegralL2 hM2 T hp hMp hf
  have hc : MemLp (Lp.const 2 P ((∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T) : Ω → ℝ)
      (ENNReal.ofReal p) P :=
    (memLp_const _).ae_eq (Lp.coeFn_const 2 P _).symm
  rw [hM.detIntegralL2_def hM2 T f]
  exact (h1.add hc).ae_eq (Lp.coeFn_add _ _).symm

/-- **Uncentered deterministic Lévy `L^p` moment inequality (`p ≥ 2`)**:
`∫ ω, |hM.detIntegralL2 hM2 T f ω| ^ p ∂P ≤ 2 ^ (p - 1) * (levySubdivConst p *
levyTimeScaleConst p T * (∫ ω, |M 1 ω - ∫ ω', M 1 ω' ∂P| ^ p ∂P) *
∫ s, |f s| ^ p ∂timeMeasure T + |(∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T| ^ p)`. -/
theorem integral_rpow_detIntegralL2_le (hM : IsLevyProcess P M) (hM2 : MemLp (M 1) 2 P)
    (T : ℝ≥0) {f : Lp ℝ 2 (timeMeasure T)} {p : ℝ} (hp : 2 ≤ p)
    (hMp : MemLp (M 1) (ENNReal.ofReal p) P)
    (hf : MemLp f (ENNReal.ofReal p) (timeMeasure T)) :
    have := hM.isProbabilityMeasure
    ∫ ω, |hM.detIntegralL2 hM2 T f ω| ^ p ∂P ≤
      (2 : ℝ) ^ (p - 1) *
        (levySubdivConst p * levyTimeScaleConst p T *
          (∫ ω, |M 1 ω - ∫ ω', M 1 ω' ∂P| ^ p ∂P) * ∫ s, |f s| ^ p ∂timeMeasure T +
          |(∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T| ^ p) := by
  have := hM.isProbabilityMeasure
  have hp_pos : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  let c : ℝ := (∫ ω, M 1 ω ∂P) * ∫ s, f s ∂timeMeasure T
  let Z0 : Lp ℝ 2 P := hM.centeredDetIntegralL2 hM2 T f
  have hZ0_Lp : MemLp Z0 (ENNReal.ofReal p) P :=
    hM.memLp_centeredDetIntegralL2 hM2 T hp hMp hf
  have hZ0_int : Integrable (fun ω ↦ |Z0 ω| ^ p) P := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      hZ0_Lp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hZ_ae : (hM.detIntegralL2 hM2 T f : Ω → ℝ) =ᵐ[P] fun ω ↦ Z0 ω + c := by
    rw [hM.detIntegralL2_def hM2 T f]
    filter_upwards [Lp.coeFn_add Z0 (Lp.const 2 P c), Lp.coeFn_const 2 P c] with ω ha hc
    rw [ha, Pi.add_apply, hc]; rfl
  have h_eq : ∫ ω, |hM.detIntegralL2 hM2 T f ω| ^ p ∂P = ∫ ω, |Z0 ω + c| ^ p ∂P :=
    integral_congr_ae (hZ_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  have h_mono : ∫ ω, |Z0 ω + c| ^ p ∂P ≤
      ∫ ω, (2 : ℝ) ^ (p - 1) * (|Z0 ω| ^ p + |c| ^ p) ∂P :=
    integral_mono (by simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        (hZ0_Lp.add (memLp_const c)).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top)
      ((hZ0_int.add (integrable_const _)).const_mul ((2 : ℝ) ^ (p - 1)))
      fun ω ↦ abs_add_rpow_le (Z0 ω) c (by linarith)
  rw [h_eq]; refine h_mono.trans ?_
  rw [integral_const_mul, integral_add hZ0_int (integrable_const _), integral_const,
    probReal_univ, one_smul]
  have hbd := hM.integral_rpow_centeredDetIntegralL2_le hM2 T hp hMp hf
  gcongr

end

end IsLevyProcess

/-! ### Non-degenerate `L^p` witness on `unitPoissonProcess` -/

section

/-- At time `1`, `unitPoissonProcess 1` belongs to `L^p` for every `0 ≤ p`. -/
theorem unitPoissonProcess_memLp_rpow {p : ℝ} (hp : 0 ≤ p) :
    MemLp (unitPoissonProcess 1) (ENNReal.ofReal p)
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) := by
  let P₀ := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have hlaw : HasLaw (unitPoissonProcess 1) ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) P₀ := by
    simpa [P₀] using hasLaw_unitPoissonProcess zero_le_one
  let q : ℝ≥0 := ⟨p, hp⟩
  have hm : MemLp id (q : ℝ≥0∞) (Measure.map (unitPoissonProcess 1) P₀) := by
    rw [hlaw.map_eq]
    exact TauCeti.Probability.memLp_id_map_cast_poissonMeasure 1 q
  rw [ENNReal.ofReal_eq_coe_nnreal hp]
  exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp hm

/-- Concrete `L^p` (`p ≥ 2`) moment bound witness for `detIntegralL2` on `unitPoissonProcess`
over `(0, 1]`. -/
theorem integral_rpow_detIntegralL2_unitPoissonProcess_Ioc_one_le {p : ℝ} (hp : 2 ≤ p) :
    ∫ ω, |isLevyProcess_unitPoissonProcess.detIntegralL2 unitPoissonProcess_memLp_two 1
        (indicatorConstLp 2 (s := Ioc 0 1) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) ω| ^
        p ∂(((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) ≤
      (2 : ℝ) ^ (p - 1) * (levySubdivConst p *
        (∫ ω, |unitPoissonProcess 1 ω - 1| ^ p
          ∂(((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)) + 1) := by
  let f : Lp ℝ 2 (timeMeasure 1) :=
    indicatorConstLp 2 (s := Ioc 0 1) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
  have hf_ae : (f : ℝ≥0 → ℝ) =ᵐ[timeMeasure 1] (Ioc (0 : ℝ≥0) 1).indicator (fun _ ↦ 1) :=
    indicatorConstLp_coeFn
  have hf_Lp : MemLp (f : ℝ≥0 → ℝ) (ENNReal.ofReal p) (timeMeasure 1) :=
    ((memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet).ae_eq hf_ae.symm
  have hbd := isLevyProcess_unitPoissonProcess.integral_rpow_detIntegralL2_le
    unitPoissonProcess_memLp_two 1 hp (unitPoissonProcess_memLp_rpow (by linarith)) hf_Lp
  have hint_f : ∫ s, f s ∂timeMeasure 1 = 1 := by
    rw [integral_congr_ae hf_ae, integral_indicator measurableSet_Ioc, integral_const,
      measureReal_restrict_apply_univ, Measure.real, timeMeasure_Ioc, min_self, NNReal.coe_one,
      NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one]
  have hf_p_ae :
      (fun s ↦ |f s| ^ p) =ᵐ[timeMeasure 1] (Ioc (0 : ℝ≥0) 1).indicator (fun _ ↦ 1) :=
    hf_ae.mono fun s hs ↦ by
      dsimp only; rw [hs]
      by_cases h : s ∈ Ioc (0 : ℝ≥0) 1 <;> simp [h, Real.zero_rpow (by linarith : p ≠ 0)]
  have hint_fp : ∫ s, |f s| ^ p ∂timeMeasure 1 = 1 :=
    (integral_congr_ae hf_p_ae).trans ((integral_congr_ae hf_ae).symm.trans hint_f)
  have hT : levyTimeScaleConst p (1 : ℝ≥0) = 1 := by
    simp [levyTimeScaleConst_def]
  rw [integral_unitPoissonProcess_one, hint_f, hint_fp, hT] at hbd
  refine hbd.trans_eq ?_
  simp only [mul_one, abs_one, Real.one_rpow]

end

end ProbabilityTheory
