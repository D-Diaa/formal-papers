module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.OccupationTimes

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Process.HittingTime

/-!
# Continuous-Time Brownian Local Time, First Hitting Times of Zero, and Ray–Knight Paths

This module develops standard Lean axioms foundational infrastructure for continuous-time Brownian
local times,
first hitting times of the origin, and the compact-interval path functionals entering the First
Ray–Knight Theorem:

1. **Jointly continuous Brownian local time (`ProbabilityTheory.IsBrownianLocalTime`)**:
   canonical predicate characterizing Trotter's local time `(L_t^X(x))_{x ∈ ℝ, t ≥ 0}` of a
   one-dimensional process `X : ℝ≥0 → Ω → ℝ` via the Revuz–Yor occupation-times formula
   `HasOccupationDensity P X (fun _ ↦ nnRealIdStieltjes) L`, vanishing at `t = 0`, almost-sure
   joint continuity on `ℝ × ℝ≥0`, evaluation measurability, and constancy across excursion intervals
   away from `x`. Proves spatial translation invariance (`IsBrownianLocalTime.const_add`),
   almost-sure pathwise uniqueness (`IsBrownianLocalTime.ae_eq_of_isBrownianLocalTime`) across all
   `(x, t) ∈ ℝ × ℝ≥0` via rational interval occupation integrals, and random-time evaluation
   measurability (`IsBrownianLocalTime.aemeasurable_eval_stopped`).
2. **First hitting time of the origin (`ProbabilityTheory.brownianZeroHittingTime`)**:
   for a displaced process `a + B_t` started at `a : ℝ`, defines
   `brownianZeroHittingTime a B ω = hittingAfter (fun t ω ↦ a + B t ω) {0} 0 ω`, relates it on
   continuous paths starting at `a ≥ 0` to `levelPassageTime (fun t ω ↦ -B t ω) a ω`, proves Borel
   measurability via a clean `C(ℝ≥0, ℝ)` modification (`IsBrownianReal.exists_clean_modification`),
   and proves almost-sure finiteness (`IsBrownianReal.ae_brownianZeroHittingTime_lt_top`) for every
   `a ≥ 0` and every real Brownian motion `IsBrownianReal B P`.
3. **Stopped local-time and squared-radial Brownian path functionals**:
   constructs the continuous paths `stoppedLocalTimePath a ha B L ω : C(Icc 0 a, ℝ)` and
   `planarSquaredNormPath a W₁ W₂ ω' : C(Icc 0 a, ℝ)`, proves `AEMeasurable` and evaluation laws,
   and establishes three base-case and hypothesis-sharpness theorems (under standard Lean axioms):
   - `first_ray_knight_zero`: exact ZFC Ray–Knight law at the degenerate horizon `a = 0`;
   - `integral_planarSquaredNormPath_eval_sq_ne_of_eq`: dropping stochastic independence (`W₁ = W₂`)
     strictly alters the fourth-order radial moment (`12 x^2 ≠ 8 x^2` for `x > 0`), so the planar
     squared-norm law genuinely depends on coordinate independence;
   - `exists_drifted_zeroHittingTime_prob_lt_one`: adding positive upward drift `μ > 0` to `a + B_t`
     (`a > 0`) renders the origin-hitting time defective (`P.real {T < ⊤} = exp (-2 μ a) < 1`), so
     driftless Brownian recurrence is sharp for almost-sure stopping in the First Ray–Knight
     Theorem.

## Main declarations

* `ProbabilityTheory.IsBrownianLocalTime`, `ProbabilityTheory.isBrownianLocalTime_iff`,
  `ProbabilityTheory.IsBrownianLocalTime.nonneg_ae`,
  `ProbabilityTheory.IsBrownianLocalTime.const_add`,
  `ProbabilityTheory.IsBrownianLocalTime.ae_eq_of_isBrownianLocalTime`,
  `ProbabilityTheory.IsBrownianLocalTime.aemeasurable_eval_stopped`,
  `ProbabilityTheory.brownianLocalTime`,
  `ProbabilityTheory.isBrownianLocalTime_brownianLocalTime_of_exists`,
  `ProbabilityTheory.brownianLocalTime_of_not_exists`,
  `ProbabilityTheory.displacedBrownianLocalTime`,
  `ProbabilityTheory.displacedBrownianLocalTime_def`,
  `ProbabilityTheory.displacedBrownianLocalTime_apply`,
  `ProbabilityTheory.isBrownianLocalTime_displacedBrownianLocalTime_of_exists`.
* `ProbabilityTheory.IsBrownianReal.exists_clean_modification`,
  `ProbabilityTheory.brownianZeroHittingTime`, `ProbabilityTheory.brownianZeroHittingTime_def`,
  `ProbabilityTheory.brownianZeroHittingTime_zero_of_eval_zero`,
  `ProbabilityTheory.brownianZeroHittingTime_eq_levelPassageTime_neg`,
  `ProbabilityTheory.IsBrownianReal.aemeasurable_brownianZeroHittingTime`,
  `ProbabilityTheory.IsBrownianReal.ae_brownianZeroHittingTime_lt_top`.
* `ProbabilityTheory.stoppedLocalTimePath`, `ProbabilityTheory.planarSquaredNormPath`,
  `ProbabilityTheory.IsBrownianLocalTime.aemeasurable_stoppedLocalTimePath`,
  `ProbabilityTheory.aemeasurable_planarSquaredNormPath`,
  `ProbabilityTheory.first_ray_knight_zero`,
  `ProbabilityTheory.integral_planarSquaredNormPath_eval_sq_of_indep`,
  `ProbabilityTheory.integral_planarSquaredNormPath_eval_sq_of_eq`,
  `ProbabilityTheory.integral_planarSquaredNormPath_eval_sq_ne_of_eq`,
  `ProbabilityTheory.exists_drifted_zeroHittingTime_prob_lt_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Jointly Continuous Brownian Local Time and Pathwise Uniqueness -/

section LocalTime

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ} {L L' : Ω → ℝ → StieltjesFunction ℝ≥0}

/-- **Jointly continuous local time** `(L_t^X(x))_{x ∈ ℝ, t ≥ 0}` of a real-valued continuous-time
process `X : ℝ≥0 → Ω → ℝ` under a probability measure `P`:
1. `P` is a probability measure;
2. `(X, L)` satisfies the Revuz–Yor occupation-times identity against `dt`
   (`nnRealIdStieltjes`, so `∫_0^t g(s, X_s) ds = ∫_ℝ ∫_0^t g(s, x) dL_s(x) dx`);
3. `L_0(x) = 0` for all `x ∈ ℝ` almost surely;
4. `(x, t) ↦ L_t(x)` is jointly continuous on `ℝ × ℝ≥0` almost surely;
5. `ω ↦ L_t(x)(ω)` is Borel measurable for every `(x, t) ∈ ℝ × ℝ≥0`;
6. almost surely, `t ↦ L_t(x)` does not increase on any closed interval `[u, v]` on which
   `X_s(ω) ≠ x`. -/
def IsBrownianLocalTime (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (L : Ω → ℝ → StieltjesFunction ℝ≥0) : Prop :=
  IsProbabilityMeasure P ∧
    HasOccupationDensity P X (fun _ ↦ nnRealIdStieltjes) L ∧
    (∀ᵐ ω ∂P, ∀ x : ℝ, L ω x 0 = 0) ∧
    (∀ᵐ ω ∂P, Continuous (fun p : ℝ × ℝ≥0 ↦ L ω p.1 p.2)) ∧
    (∀ x : ℝ, ∀ t : ℝ≥0, Measurable (fun ω ↦ L ω x t)) ∧
    (∀ᵐ ω ∂P, ∀ x : ℝ, ∀ u v : ℝ≥0, u ≤ v →
      (∀ s ∈ Icc u v, X s ω ≠ x) → L ω x v = L ω x u)

/-- Definitional `↔` characterization of `ProbabilityTheory.IsBrownianLocalTime`. -/
@[simp, grind =]
theorem isBrownianLocalTime_iff :
    IsBrownianLocalTime P X L ↔
      IsProbabilityMeasure P ∧
        HasOccupationDensity P X (fun _ ↦ nnRealIdStieltjes) L ∧
        (∀ᵐ ω ∂P, ∀ x : ℝ, L ω x 0 = 0) ∧
        (∀ᵐ ω ∂P, Continuous (fun p : ℝ × ℝ≥0 ↦ L ω p.1 p.2)) ∧
        (∀ x : ℝ, ∀ t : ℝ≥0, Measurable (fun ω ↦ L ω x t)) ∧
        (∀ᵐ ω ∂P, ∀ x : ℝ, ∀ u v : ℝ≥0, u ≤ v →
          (∀ s ∈ Icc u v, X s ω ≠ x) → L ω x v = L ω x u) := Iff.rfl

namespace IsBrownianLocalTime

/-- `P` is a probability measure whenever `IsBrownianLocalTime P X L` holds. -/
theorem prob (hL : IsBrownianLocalTime P X L) : IsProbabilityMeasure P := hL.1

/-- Revuz–Yor occupation-times density with respect to Lebesgue time `dt`. -/
theorem occ (hL : IsBrownianLocalTime P X L) :
    HasOccupationDensity P X (fun _ ↦ nnRealIdStieltjes) L := hL.2.1

/-- Almost-sure vanishing at time `0` across all spatial levels `x ∈ ℝ`. -/
theorem zero (hL : IsBrownianLocalTime P X L) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, L ω x 0 = 0 := hL.2.2.1

/-- Almost-sure joint continuity in `(x, t) ∈ ℝ × ℝ≥0`. -/
theorem jointlyContinuous (hL : IsBrownianLocalTime P X L) :
    ∀ᵐ ω ∂P, Continuous (fun p : ℝ × ℝ≥0 ↦ L ω p.1 p.2) := hL.2.2.2.1

/-- Pointwise measurability of every space-time evaluation `ω ↦ L ω x t`. -/
theorem measurable_eval (hL : IsBrownianLocalTime P X L) (x : ℝ) (t : ℝ≥0) :
    Measurable (fun ω ↦ L ω x t) := hL.2.2.2.2.1 x t

/-- Excursion constancy: `L ω x` is constant on `[u, v]` whenever `X · ω` avoids `x` on
`[u, v]`. -/
theorem support (hL : IsBrownianLocalTime P X L) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, ∀ u v : ℝ≥0, u ≤ v →
      (∀ s ∈ Icc u v, X s ω ≠ x) → L ω x v = L ω x u := hL.2.2.2.2.2

/-- Almost surely, `0 ≤ L ω x t` simultaneously for all `x ∈ ℝ` and `t : ℝ≥0`. -/
theorem nonneg_ae (hL : IsBrownianLocalTime P X L) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, ∀ t : ℝ≥0, 0 ≤ L ω x t := by
  filter_upwards [hL.zero] with ω h0 x t
  exact h0 x ▸ (L ω x).mono (bot_le : (0 : ℝ≥0) ≤ t)

/-- **Spatial translation invariance of jointly continuous Brownian local time**: if `L` is a local
time for `X`, then `(ω, x) ↦ L ω (x - a)` is a local time for the displaced process `a + X_t`. -/
theorem const_add (hL : IsBrownianLocalTime P X L) (a : ℝ) :
    IsBrownianLocalTime P (fun t ω ↦ a + X t ω) (fun ω x ↦ L ω (x - a)) := by
  refine ⟨hL.prob, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasOccupationDensity_iff]
    filter_upwards [hasOccupationDensity_iff.mp hL.occ] with ω hocc g hg t
    let g_shift : ℝ≥0 × ℝ → ℝ≥0∞ := fun p ↦ g (p.1, a + p.2)
    have hg_shift : Measurable g_shift :=
      hg.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
    have h1 := hocc g_shift hg_shift t
    have htrans :
        ∫⁻ x : ℝ, (∫⁻ s in Icc 0 t, g (s, x) ∂(L ω (x - a)).measure) ∂volume =
          ∫⁻ y : ℝ, (∫⁻ s in Icc 0 t, g_shift (s, y) ∂(L ω y).measure) ∂volume := by
      have hsub := lintegral_add_left_eq_self (μ := volume)
        (fun x : ℝ ↦ ∫⁻ s in Icc 0 t, g (s, x) ∂(L ω (x - a)).measure) a
      rw [← hsub]
      refine lintegral_congr fun y ↦ ?_
      simp only [g_shift, add_sub_cancel_left]
    exact h1.trans htrans.symm
  · filter_upwards [hL.zero] with ω h0 x
    exact h0 (x - a)
  · filter_upwards [hL.jointlyContinuous] with ω hc
    exact hc.comp (((continuous_fst.sub continuous_const)).prodMk continuous_snd)
  · intro x t
    exact hL.measurable_eval (x - a) t
  · filter_upwards [hL.support] with ω hsupp x u v huv havoid
    exact hsupp (x - a) u v huv fun s hs heq ↦ havoid s hs (by linarith)

end IsBrownianLocalTime

private lemma stieltjes_measure_Icc_zero_eq_ofReal_of_zero
    {f : StieltjesFunction ℝ≥0} (hf0 : f 0 = 0) (t : ℝ≥0) :
    f.measure (Icc 0 t) = ENNReal.ofReal (f t) := by
  have hbot : IsBot (0 : ℝ≥0) := isBot_bot
  rw [StieltjesFunction.measure_Icc, leftLim_eq_of_isBot hbot, hf0, sub_zero]

private lemma not_lt_of_continuous_of_setLIntegral_rat_Icc_eq
    {f₁ f₂ : ℝ → ℝ} (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (hnn₁ : ∀ x, 0 ≤ f₁ x) (hnn₂ : ∀ x, 0 ≤ f₂ x)
    (hint : ∀ q₁ q₂ : ℚ,
      ∫⁻ x in Icc (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (f₁ x) ∂volume =
        ∫⁻ x in Icc (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (f₂ x) ∂volume)
    (x : ℝ) : ¬ f₂ x < f₁ x := by
  intro hlt
  set δ := (f₁ x - f₂ x) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcont : Continuous (fun y ↦ f₁ y - f₂ y) := hc₁.sub hc₂
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuous_iff.mp hcont x δ hδ
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x (half_pos hr_pos))
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x (half_pos hr_pos))
  have hq_lt : (q₁ : ℝ) < (q₂ : ℝ) := hq₁_hi.trans hq₂_lo
  have hgt : ∀ y ∈ Icc (q₁ : ℝ) (q₂ : ℝ), f₂ y + δ ≤ f₁ y := by
    intro y hy
    have hdist : dist y x < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsub := hr_ball y hdist
    rw [Real.dist_eq, abs_lt] at hsub
    dsimp [δ] at hsub ⊢
    linarith
  have hint₁ : IntegrableOn f₁ (Icc (q₁ : ℝ) (q₂ : ℝ)) volume :=
    hc₁.continuousOn.integrableOn_compact isCompact_Icc
  have hint₂ : IntegrableOn f₂ (Icc (q₁ : ℝ) (q₂ : ℝ)) volume :=
    hc₂.continuousOn.integrableOn_compact isCompact_Icc
  have heq_real : ∫ y in Icc (q₁ : ℝ) (q₂ : ℝ), f₁ y =
      ∫ y in Icc (q₁ : ℝ) (q₂ : ℝ), f₂ y := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn₁)
        hc₁.aestronglyMeasurable.restrict,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn₂)
        hc₂.aestronglyMeasurable.restrict,
      hint q₁ q₂]
  have hmono : ∫ y in Icc (q₁ : ℝ) (q₂ : ℝ), (f₂ y + δ) ≤
      ∫ y in Icc (q₁ : ℝ) (q₂ : ℝ), f₁ y :=
    setIntegral_mono_on (hint₂.add (integrableOn_const (hs := measure_Icc_lt_top.ne)))
      hint₁ measurableSet_Icc hgt
  rw [integral_add hint₂ (integrableOn_const (hs := measure_Icc_lt_top.ne)),
    setIntegral_const, Real.volume_real_Icc_of_le hq_lt.le, smul_eq_mul, heq_real] at hmono
  have hpos : 0 < ((q₂ : ℝ) - (q₁ : ℝ)) * δ := mul_pos (sub_pos.mpr hq_lt) hδ
  linarith

/-- **Pathwise almost-sure uniqueness of jointly continuous Brownian local time**: any two families
`L, L'` satisfying `IsBrownianLocalTime P X` agree simultaneously for all `(x, t) ∈ ℝ × ℝ≥0` on a
single `P`-full-measure event. -/
theorem IsBrownianLocalTime.ae_eq_of_isBrownianLocalTime
    (hL : IsBrownianLocalTime P X L) (hL' : IsBrownianLocalTime P X L') :
    ∀ᵐ ω ∂P, ∀ x : ℝ, ∀ t : ℝ≥0, L ω x t = L' ω x t := by
  have hocc_ae := hasOccupationDensity_iff.mp hL.occ
  have hocc'_ae := hasOccupationDensity_iff.mp hL'.occ
  filter_upwards [hocc_ae, hocc'_ae, hL.zero, hL'.zero, hL.jointlyContinuous,
    hL'.jointlyContinuous, hL.nonneg_ae, hL'.nonneg_ae] with
    ω hocc hocc' h0 h0' hc hc' hnn hnn' x t
  have hc₁ : Continuous (fun y ↦ L ω y t) := hc.comp (continuous_id.prodMk continuous_const)
  have hc₂ : Continuous (fun y ↦ L' ω y t) := hc'.comp (continuous_id.prodMk continuous_const)
  have hint (q₁ q₂ : ℚ) :
      ∫⁻ y in Icc (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (L ω y t) ∂volume =
        ∫⁻ y in Icc (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (L' ω y t) ∂volume := by
    let g : ℝ≥0 × ℝ → ℝ≥0∞ := fun p ↦ (Icc (q₁ : ℝ) (q₂ : ℝ)).indicator 1 p.2
    have hg : Measurable g :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_snd
    have h1 := hocc g hg t
    have h2 := hocc' g hg t
    have hrhs (M : ℝ → StieltjesFunction ℝ≥0) (hM0 : ∀ y, M y 0 = 0) :
        ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, g (s, a) ∂(M a).measure) ∂volume =
          ∫⁻ a in Icc (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (M a t) ∂volume := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun a ↦ ?_
      by_cases ha : a ∈ Icc (q₁ : ℝ) (q₂ : ℝ)
      · simp only [g, indicator_of_mem ha, Pi.one_apply, lintegral_const,
          Measure.restrict_apply_univ, one_mul,
          stieltjes_measure_Icc_zero_eq_ofReal_of_zero (hM0 a) t]
      · simp [g, indicator_of_notMem ha]
    rw [hrhs (L ω) h0] at h1
    rw [hrhs (L' ω) h0'] at h2
    exact h1.symm.trans h2
  exact le_antisymm
    (not_lt.mp (not_lt_of_continuous_of_setLIntegral_rat_Icc_eq
      hc₁ hc₂ (fun y ↦ hnn y t) (fun y ↦ hnn' y t) hint x))
    (not_lt.mp (not_lt_of_continuous_of_setLIntegral_rat_Icc_eq
      hc₂ hc₁ (fun y ↦ hnn' y t) (fun y ↦ hnn y t) (fun q₁ q₂ ↦ (hint q₁ q₂).symm) x))

/-- Evaluation `ω ↦ L ω x (τ ω)` at any `AEMeasurable` random time `τ : Ω → ℝ≥0` is
`AEMeasurable` under `P`. -/
theorem IsBrownianLocalTime.aemeasurable_eval_stopped
    (hL : IsBrownianLocalTime P X L) (x : ℝ) {τ : Ω → ℝ≥0} (hτ : AEMeasurable τ P) :
    AEMeasurable (fun ω ↦ L ω x (τ ω)) P := by
  classical
  have := hL.prob
  let N : Set Ω := toMeasurable P {ω | ¬ Continuous (L ω x)}
  have hN_null : P N = 0 := by
    refine (measure_toMeasurable _).trans (ae_iff.mp ?_)
    filter_upwards [hL.jointlyContinuous] with ω hc
    exact hc.comp (continuous_const.prodMk continuous_id)
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := compl_mem_ae_iff.mpr hN_null
  let f : Ω → C(ℝ≥0, ℝ) := fun ω ↦
    if hω : ω ∈ N then 0
    else ⟨L ω x, by
      by_contra hnc
      exact hω (subset_toMeasurable P _ hnc)⟩
  have hf_ae : AEMeasurable f P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
      (hL.measurable_eval x t).aemeasurable.congr <|
        hN_ae.mono fun ω hω ↦ by simp [f, hω]
  have hcomp : AEMeasurable (fun ω ↦ f ω (τ ω)) P :=
    continuous_eval.measurable.comp_aemeasurable (hf_ae.prodMk hτ)
  refine hcomp.congr ?_
  filter_upwards [hN_ae] with ω hω
  simp [f, hω]

/-- Canonical jointly continuous local time `(L_t^B(x))_{x ∈ ℝ, t ≥ 0}` of a real-valued process
`B : ℝ≥0 → Ω → ℝ` under `P` (unique up to `P`-null sets by
`IsBrownianLocalTime.ae_eq_of_isBrownianLocalTime`), falling back to `0` if no such local time
exists. -/
noncomputable def brownianLocalTime (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) :
    Ω → ℝ → StieltjesFunction ℝ≥0 := by
  classical
  exact if h : ∃ L : Ω → ℝ → StieltjesFunction ℝ≥0, IsBrownianLocalTime P B L then h.choose
    else fun _ _ ↦ StieltjesFunction.const ℝ≥0 0

/-- Whenever `B` admits a jointly continuous local time under `P`, `brownianLocalTime P B`
satisfies `IsBrownianLocalTime P B (brownianLocalTime P B)`. -/
theorem isBrownianLocalTime_brownianLocalTime_of_exists {B : ℝ≥0 → Ω → ℝ}
    (hex : ∃ L : Ω → ℝ → StieltjesFunction ℝ≥0, IsBrownianLocalTime P B L) :
    IsBrownianLocalTime P B (brownianLocalTime P B) := by
  classical
  unfold brownianLocalTime
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- When `B` admits no jointly continuous local time under `P`, `brownianLocalTime P B` evaluates
to the identically zero `StieltjesFunction`. -/
theorem brownianLocalTime_of_not_exists {B : ℝ≥0 → Ω → ℝ}
    (hne : ¬ ∃ L : Ω → ℝ → StieltjesFunction ℝ≥0, IsBrownianLocalTime P B L) :
    brownianLocalTime P B = fun _ _ ↦ StieltjesFunction.const ℝ≥0 0 := by
  classical
  unfold brownianLocalTime
  exact dite_eq_right hne

/-- Canonical jointly continuous local time `(ω, x) ↦ brownianLocalTime P B ω (x - a)` of the
displaced one-dimensional process `t ↦ a + B t ω` started at `a : ℝ`. -/
noncomputable def displacedBrownianLocalTime (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (a : ℝ) :
    Ω → ℝ → StieltjesFunction ℝ≥0 :=
  fun ω x ↦ brownianLocalTime P B ω (x - a)

/-- Definitional unfolding of `displacedBrownianLocalTime`. -/
theorem displacedBrownianLocalTime_def (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (a : ℝ) :
    displacedBrownianLocalTime P B a = fun ω x ↦ brownianLocalTime P B ω (x - a) := rfl

@[simp, grind =]
theorem displacedBrownianLocalTime_apply (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (a : ℝ) (ω : Ω) (x : ℝ) :
    displacedBrownianLocalTime P B a ω x = brownianLocalTime P B ω (x - a) := rfl

/-- Whenever `B` admits a jointly continuous local time under `P`,
`displacedBrownianLocalTime P B a` is a local time for `t ↦ a + B t ω`. -/
theorem isBrownianLocalTime_displacedBrownianLocalTime_of_exists {B : ℝ≥0 → Ω → ℝ}
    (hex : ∃ L : Ω → ℝ → StieltjesFunction ℝ≥0, IsBrownianLocalTime P B L) (a : ℝ) :
    IsBrownianLocalTime P (fun t ω ↦ a + B t ω) (displacedBrownianLocalTime P B a) :=
  (isBrownianLocalTime_brownianLocalTime_of_exists hex).const_add a

end LocalTime

/-! ### 2. Clean Modification, First Hitting Time of Zero, and Almost-Sure Finiteness -/

section ZeroHittingTimeDefs

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- **First hitting time of `0`** for the displaced process `t ↦ a + B t ω`:
`brownianZeroHittingTime a B ω = hittingAfter (fun t ω ↦ a + B t ω) {0} 0 ω ∈ WithTop ℝ≥0`. -/
noncomputable def brownianZeroHittingTime (a : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  hittingAfter (fun t ω' ↦ a + B t ω') {0} 0 ω

/-- Definitional unfolding of `brownianZeroHittingTime`. -/
theorem brownianZeroHittingTime_def (a : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianZeroHittingTime a B ω = hittingAfter (fun t ω' ↦ a + B t ω') {0} 0 ω := rfl

/-- When `a = 0` and `B 0 ω = 0`, the zero-hitting time is `0`. -/
theorem brownianZeroHittingTime_zero_of_eval_zero {ω : Ω} (h0 : B 0 ω = 0) :
    brownianZeroHittingTime 0 B ω = 0 := by
  refine le_antisymm ?_ bot_le
  exact hittingAfter_le_of_mem (le_rfl : (0 : ℝ≥0) ≤ 0) (by simp [h0])

/-- On a continuous path starting at `B 0 ω = 0` with `0 ≤ a`, hitting `{0}` for `a + B_t` is
identical to `levelPassageTime (fun t ω' ↦ -B t ω') a ω` (hitting `[a, ∞)` for `-B_t`). -/
theorem brownianZeroHittingTime_eq_levelPassageTime_neg {a : ℝ} (ha : 0 ≤ a) {ω : Ω}
    (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) :
    brownianZeroHittingTime a B ω = levelPassageTime (fun t ω' ↦ -B t ω') a ω := by
  have hcont_add : Continuous (fun t ↦ a + B t ω) := continuous_const.add hcont
  have hcont_neg : Continuous (fun t ↦ -B t ω) := hcont.neg
  refine le_antisymm ?_ ?_
  · cases htop : levelPassageTime (fun t ω' ↦ -B t ω') a ω with
    | top => exact le_top
    | coe u =>
      have hfin : levelPassageTime (fun t ω' ↦ -B t ω') a ω < ⊤ :=
        htop ▸ WithTop.coe_lt_top u
      have hspec := levelPassageTime_spec_of_lt_top (X := fun t ω' ↦ -B t ω') hcont_neg
        (by simp [h0, ha]) hfin
      have huntop : (levelPassageTime (fun t ω' ↦ -B t ω') a ω).untopD 0 = u := by
        rw [htop]; rfl
      rw [huntop] at hspec
      exact hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ u) (by simp; linarith [hspec.1])
  · cases htop : brownianZeroHittingTime a B ω with
    | top => exact le_top
    | coe u =>
      have hne : hittingAfter (fun t ω' ↦ a + B t ω') {0} 0 ω ≠ ⊤ := by
        rw [← brownianZeroHittingTime_def, htop]; exact WithTop.coe_ne_top
      obtain ⟨t, ht_eq, _, ht_mem⟩ :=
        isClosed_singleton.exists_hittingAfter_eq hcont_add hne
      have htu : t = u := WithTop.coe_injective
        (ht_eq.symm.trans (by rwa [brownianZeroHittingTime_def] at htop))
      subst htu
      rw [levelPassageTime_def]
      exact hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t) (by
        simp only [mem_singleton_iff] at ht_mem
        simp only [mem_Ici]
        linarith)

end ZeroHittingTimeDefs

section ZeroHittingTimeProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Every real Brownian motion `IsBrownianReal B P` admits a `P`-indistinguishable modification `W'`
with everywhere-continuous sample paths, deterministic origin value `W' 0 ω = 0`, and Borel
measurable evaluations `W' t`. -/
theorem IsBrownianReal.exists_clean_modification (hB : IsBrownianReal B P) :
    ∃ W' : ℝ≥0 → Ω → ℝ, IsBrownianReal W' P ∧ (∀ ω, Continuous (W' · ω)) ∧
      (∀ ω, W' 0 ω = 0) ∧ (∀ t, Measurable (W' t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W' t ω := by
  classical
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (B · ω)}
  have hN₀_null : P N₀ = 0 := (measure_toMeasurable _).trans (ae_iff.mp hB.cont)
  have hN₀_ae : ∀ᵐ ω ∂P, ω ∉ N₀ := compl_mem_ae_iff.mpr hN₀_null
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₀ then 0 else B t ω
  have hW₀_cont (ω : Ω) : Continuous (W₀ · ω) := by
    by_cases hω : ω ∈ N₀
    · have hfn : (fun t ↦ W₀ t ω) = fun _ ↦ 0 := funext fun _ ↦ ite_eq_left hω
      rw [hfn]; exact continuous_const
    · have hc : Continuous (B · ω) := by
        by_contra hnc; exact hω (subset_toMeasurable P _ hnc)
      have hfn : (fun t ↦ W₀ t ω) = fun t ↦ B t ω := funext fun _ ↦ ite_eq_right hω
      rwa [hfn]
  let f : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ W₀ t ω, hW₀_cont ω⟩
  have hf_ae : AEMeasurable f P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
      (hB.aemeasurable t).congr (hN₀_ae.mono fun ω hω ↦ (ite_eq_right hω).symm)
  let f' : Ω → C(ℝ≥0, ℝ) := hf_ae.mk f
  have hN₁_null : P (toMeasurable P {ω | f' ω 0 ≠ 0}) = 0 := by
    refine (measure_toMeasurable _).trans (ae_iff.mp ?_)
    filter_upwards [hN₀_ae, hB.eval_zero_ae_eq_zero, hf_ae.ae_eq_mk] with ω hω h0 hmk
    have hval : f ω 0 = f' ω 0 := congrFun (congrArg DFunLike.coe hmk) 0
    have hfw : f ω 0 = B 0 ω := ite_eq_right hω
    simpa only [not_not, ← hval, hfw] using h0
  let N₁ : Set Ω := toMeasurable P {ω | f' ω 0 ≠ 0}
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₁ then 0 else f' ω t
  have hW_cont (ω : Ω) : Continuous (W' · ω) := by
    by_cases hω : ω ∈ N₁
    · have hfn : (fun t ↦ W' t ω) = fun _ ↦ 0 := funext fun _ ↦ ite_eq_left hω
      rw [hfn]; exact continuous_const
    · have hfn : (fun t ↦ W' t ω) = fun t ↦ f' ω t := funext fun _ ↦ ite_eq_right hω
      rw [hfn]; exact (f' ω).continuous
  have hW_zero (ω : Ω) : W' 0 ω = 0 := by
    by_cases hω : ω ∈ N₁
    · exact ite_eq_left hω
    · rw [show W' 0 ω = f' ω 0 from ite_eq_right hω]
      by_contra hne; exact hω (subset_toMeasurable P _ hne)
  have hW_meas (t : ℝ≥0) : Measurable (W' t) :=
    Measurable.ite (measurableSet_toMeasurable P _) measurable_const
      ((ContinuousMap.measurable_eval t).comp hf_ae.measurable_mk)
  have hBW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W' t ω := by
    filter_upwards [hN₀_ae, compl_mem_ae_iff.mpr hN₁_null, hf_ae.ae_eq_mk] with ω h0 h1 hmk t
    have hval : f ω t = f' ω t := congrFun (congrArg DFunLike.coe hmk) t
    have h1' : ω ∉ N₁ := h1
    change B t ω = if ω ∈ N₁ then 0 else f' ω t
    rw [ite_eq_right h1', ← hval]
    exact (ite_eq_right h0).symm
  exact ⟨W', ⟨hB.toIsPreBrownianReal.congr fun t ↦ hBW.mono fun _ h ↦ h t,
    Eventually.of_forall hW_cont⟩, hW_cont, hW_zero, hW_meas, hBW⟩

omit [MeasurableSpace Ω] in
private lemma brownianZeroHittingTime_congr {a : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : ∀ t : ℝ≥0, B₁ t ω = B₂ t ω) :
    brownianZeroHittingTime a B₁ ω = brownianZeroHittingTime a B₂ ω := by
  classical
  simp only [brownianZeroHittingTime_def, hittingAfter_def, hω]

/-- For any `0 ≤ a` and `IsBrownianReal B P`, `brownianZeroHittingTime a B` is `AEMeasurable`. -/
theorem IsBrownianReal.aemeasurable_brownianZeroHittingTime
    (hB : IsBrownianReal B P) {a : ℝ} (ha : 0 ≤ a) :
    AEMeasurable (brownianZeroHittingTime a B) P := by
  obtain ⟨W', _, hcont, h0, hmeas, hBW⟩ := hB.exists_clean_modification
  have hmeas_neg : ∀ t, Measurable (fun ω ↦ -W' t ω) := fun t ↦ (hmeas t).neg
  have hmeas_lpt : Measurable (levelPassageTime (fun t ω ↦ -W' t ω) a) :=
    measurable_levelPassageTime (X := fun t ω ↦ -W' t ω) hmeas_neg (fun ω ↦ (hcont ω).neg) a
  refine hmeas_lpt.aemeasurable.congr ?_
  filter_upwards [hBW] with ω hω
  exact ((brownianZeroHittingTime_congr hω).trans
    (brownianZeroHittingTime_eq_levelPassageTime_neg ha (hcont ω) (h0 ω))).symm

/-- **Almost-sure finiteness of the Brownian zero-hitting time**: for every `0 ≤ a` and every
`IsBrownianReal B P`, `brownianZeroHittingTime a B ω < ⊤` for `P`-almost every `ω`. -/
theorem IsBrownianReal.ae_brownianZeroHittingTime_lt_top
    (hB : IsBrownianReal B P) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ ω ∂P, brownianZeroHittingTime a B ω < ⊤ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rcases ha.eq_or_lt with rfl | ha_pos
  · filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    rw [brownianZeroHittingTime_zero_of_eval_zero h0]
    exact WithTop.coe_lt_top 0
  · obtain ⟨W', hW', hcont, h0, hmeas, hBW⟩ := hB.exists_clean_modification
    have hneg_pre : IsPreBrownianReal (fun t ω ↦ -W' t ω) P := hW'.toIsPreBrownianReal.neg
    have hsm : ∀ t, StronglyMeasurable (fun ω ↦ -W' t ω) :=
      fun t ↦ (hmeas t).neg.stronglyMeasurable
    have hfilt : IsFilteredPreBrownianReal (Filtration.natural (fun t ω ↦ -W' t ω) hsm)
        (fun t ω ↦ -W' t ω) P :=
      hneg_pre.isFilteredPreBrownianReal_natural hsm
    have hp1 := hfilt.prob_levelPassageTime_driftedBrownian_lt_top
      (fun ω ↦ (hcont ω).neg) (fun ω ↦ by simp [h0 ω]) (le_rfl : (0 : ℝ) ≤ 0) ha_pos
    simp only [driftedBrownian_zero_one] at hp1
    have hae_W' : ∀ᵐ ω ∂P, levelPassageTime (fun t ω' ↦ -W' t ω') a ω < ⊤ := by
      rw [ae_iff]
      have hmeas_set : MeasurableSet {ω | levelPassageTime (fun t ω ↦ -W' t ω) a ω < ⊤} :=
        measurableSet_lt (measurable_levelPassageTime (X := fun t ω ↦ -W' t ω)
          (fun t ↦ (hmeas t).neg) (fun ω ↦ (hcont ω).neg) a) measurable_const
      change P {ω | levelPassageTime (fun t ω ↦ -W' t ω) a ω < ⊤}ᶜ = 0
      rw [measure_compl hmeas_set (measure_ne_top P _), measure_univ, hp1, tsub_self]
    filter_upwards [hBW, hae_W'] with ω hω hlt
    rwa [brownianZeroHittingTime_congr hω,
      brownianZeroHittingTime_eq_levelPassageTime_neg ha_pos.le (hcont ω) (h0 ω)]

end ZeroHittingTimeProb

/-! ### 3. Stopped Local-Time Path and Planar Squared-Norm Path on `C(Icc 0 a, ℝ)` -/

section RayKnightPaths

/-- **Stopped Brownian local-time path** on `Icc (0 : ℝ) a` (`x ↦ L_T(x)` at
`T = brownianZeroHittingTime a B ω`), packaged as an element of `C(Icc (0 : ℝ) a, ℝ)` (defaulting
to `0` on the null event where `T = ⊤` or `x ↦ L_T(x)` fails continuity). -/
noncomputable def stoppedLocalTimePath {Ω : Type*} (a : ℝ) (_ha : 0 ≤ a)
    (B : ℝ≥0 → Ω → ℝ) (L : Ω → ℝ → StieltjesFunction ℝ≥0) (ω : Ω) :
    C(Icc (0 : ℝ) a, ℝ) := by
  classical
  exact if h : brownianZeroHittingTime a B ω < ⊤ ∧
      Continuous (fun x : Icc (0 : ℝ) a ↦
        L ω x.1 ((brownianZeroHittingTime a B ω).untopD 0))
    then ⟨fun x ↦ L ω x.1 ((brownianZeroHittingTime a B ω).untopD 0), h.2⟩
    else 0

/-- Almost-sure evaluation of `stoppedLocalTimePath` at every spatial point `x : Icc 0 a`. -/
theorem IsBrownianLocalTime.stoppedLocalTimePath_apply_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0} {a : ℝ} (ha : 0 ≤ a)
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L) :
    ∀ᵐ ω ∂P, ∀ x : Icc (0 : ℝ) a,
      stoppedLocalTimePath a ha B L ω x =
        L ω x.1 ((brownianZeroHittingTime a B ω).untopD 0) := by
  filter_upwards [hB.ae_brownianZeroHittingTime_lt_top ha, hL.jointlyContinuous] with ω hfin hc x
  have hc_sub : Continuous (fun y : Icc (0 : ℝ) a ↦
      L ω y.1 ((brownianZeroHittingTime a B ω).untopD 0)) :=
    hc.comp (continuous_subtype_val.prodMk continuous_const)
  simp [stoppedLocalTimePath, hfin, hc_sub]

/-- `stoppedLocalTimePath a ha B L` is `AEMeasurable` into `C(Icc 0 a, ℝ)`. -/
theorem IsBrownianLocalTime.aemeasurable_stoppedLocalTimePath
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0} {a : ℝ} (ha : 0 ≤ a)
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L) :
    AEMeasurable (stoppedLocalTimePath a ha B L) P := by
  have := hL.prob
  have hτ : AEMeasurable (fun ω ↦ (brownianZeroHittingTime a B ω).untopD 0) P := by
    have hm_untop : Measurable (fun z : WithTop ℝ≥0 ↦ z.untopD 0) := by
      refine measurable_of_Iic fun r ↦ ?_
      have hset : (fun z : WithTop ℝ≥0 ↦ z.untopD 0) ⁻¹' Iic r = Iic (r : WithTop ℝ≥0) ∪ {⊤} := by
        ext z
        cases z with
        | top => simp
        | coe u =>
          simp only [mem_preimage, mem_Iic, union_singleton, mem_insert_iff, WithTop.coe_ne_top,
            false_or, WithTop.coe_le_coe]
          rfl
      rw [hset]
      exact measurableSet_Iic.union (measurableSet_singleton ⊤)
    exact hm_untop.comp_aemeasurable (hB.aemeasurable_brownianZeroHittingTime ha)
  refine (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦ ?_
  refine (hL.aemeasurable_eval_stopped x.1 hτ).congr ?_
  filter_upwards [hL.stoppedLocalTimePath_apply_ae ha hB] with ω hω
  exact (hω x).symm

/-- **Squared-radial planar Brownian path** on `Icc (0 : ℝ) a`:
`x ↦ W₁(x)^2 + W₂(x)^2` (packaged in `C(Icc (0 : ℝ) a, ℝ)`, defaulting to `0` on the null event
where either coordinate path fails continuity). -/
noncomputable def planarSquaredNormPath {Ω' : Type*} (a : ℝ)
    (W₁ W₂ : ℝ≥0 → Ω' → ℝ) (ω' : Ω') : C(Icc (0 : ℝ) a, ℝ) := by
  classical
  exact if h : Continuous (W₁ · ω') ∧ Continuous (W₂ · ω')
    then ⟨fun x ↦ (W₁ x.1.toNNReal ω') ^ 2 + (W₂ x.1.toNNReal ω') ^ 2, by
      have ht : Continuous (fun x : Icc (0 : ℝ) a ↦ x.1.toNNReal) :=
        continuous_real_toNNReal.comp continuous_subtype_val
      exact ((h.1.comp ht).pow 2).add ((h.2.comp ht).pow 2)⟩
    else 0

/-- Almost-sure evaluation of `planarSquaredNormPath` at every spatial point `x : Icc 0 a`. -/
theorem planarSquaredNormPath_apply_ae {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {a : ℝ} {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hW₁ : IsBrownianReal W₁ P') (hW₂ : IsBrownianReal W₂ P') :
    ∀ᵐ ω' ∂P', ∀ x : Icc (0 : ℝ) a,
      planarSquaredNormPath a W₁ W₂ ω' x =
        (W₁ x.1.toNNReal ω') ^ 2 + (W₂ x.1.toNNReal ω') ^ 2 := by
  filter_upwards [hW₁.cont, hW₂.cont] with ω' hc₁ hc₂ x
  simp [planarSquaredNormPath, hc₁, hc₂]

/-- `planarSquaredNormPath a W₁ W₂` is `AEMeasurable` into `C(Icc 0 a, ℝ)`. -/
theorem aemeasurable_planarSquaredNormPath {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {a : ℝ} {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hW₁ : IsBrownianReal W₁ P') (hW₂ : IsBrownianReal W₂ P') :
    AEMeasurable (planarSquaredNormPath a W₁ W₂) P' := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  refine (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦ ?_
  have hm : AEMeasurable
      (fun ω' ↦ (W₁ x.1.toNNReal ω') ^ 2 + (W₂ x.1.toNNReal ω') ^ 2) P' :=
    ((hW₁.aemeasurable x.1.toNNReal).pow_const 2).add
      ((hW₂.aemeasurable x.1.toNNReal).pow_const 2)
  refine hm.congr ?_
  filter_upwards [planarSquaredNormPath_apply_ae (a := a) hW₁ hW₂] with ω' hω'
  exact (hω' x).symm

end RayKnightPaths

/-! ### 4. Base Case (under standard Lean axioms) (`a = 0`) and Hypothesis-Sharpness Counterexamples
-/

section BaseCaseAndSharpness

/-- **Degenerate Ray–Knight law at `a = 0` (under standard Lean axioms)**: when the starting height
  is `a = 0`,
`brownianZeroHittingTime 0 B = 0` almost surely, so both `stoppedLocalTimePath 0 le_rfl B L` and
`planarSquaredNormPath 0 W₁ W₂` are almost surely identically `0` and have identical pushforward
measure `Measure.dirac 0` on `C(Icc (0 : ℝ) 0, ℝ)`. -/
theorem first_ray_knight_zero {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hL : IsBrownianLocalTime P (fun t ω ↦ (0 : ℝ) + B t ω) L)
    (hW₁ : IsBrownianReal W₁ P') (hW₂ : IsBrownianReal W₂ P') :
    P.map (stoppedLocalTimePath 0 le_rfl B L) =
      P'.map (planarSquaredNormPath 0 W₁ W₂) := by
  have := hL.prob
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  have hae₁ : stoppedLocalTimePath 0 le_rfl B L =ᵐ[P] fun _ ↦ (0 : C(Icc (0 : ℝ) 0, ℝ)) := by
    filter_upwards [hL.stoppedLocalTimePath_apply_ae le_rfl hB,
      hB.eval_zero_ae_eq_zero, hL.zero] with ω hpath hB0 hL0
    ext x
    have hx0 : x.1 = 0 := le_antisymm x.2.2 x.2.1
    rw [hpath x, brownianZeroHittingTime_zero_of_eval_zero hB0, hx0]
    exact hL0 0
  have hae₂ : planarSquaredNormPath 0 W₁ W₂ =ᵐ[P'] fun _ ↦ (0 : C(Icc (0 : ℝ) 0, ℝ)) := by
    filter_upwards [planarSquaredNormPath_apply_ae (a := 0) hW₁ hW₂,
      hW₁.eval_zero_ae_eq_zero, hW₂.eval_zero_ae_eq_zero] with ω' hpath hW₁0 hW₂0
    ext x
    have hx0 : x.1 = 0 := le_antisymm x.2.2 x.2.1
    rw [hpath x, hx0, Real.toNNReal_zero, hW₁0, hW₂0]
    simp
  rw [Measure.map_congr hae₁, Measure.map_congr hae₂,
    Measure.map_const, Measure.map_const, measure_univ, measure_univ]

private lemma integrable_brownian_pow {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') (t : ℝ≥0) (k : ℕ) :
    Integrable (fun ω' ↦ (W t ω') ^ k) P' := by
  have hlaw := hW.hasLaw_eval t
  have hm : Integrable (fun z : ℝ ↦ z ^ k) (P'.map (W t)) := by
    rw [hlaw.map_eq]
    exact TauCeti.integrable_pow_gaussianReal 0 t k
  have hasm : AEStronglyMeasurable (fun z : ℝ ↦ z ^ k) (P'.map (W t)) :=
    (continuous_pow k).measurable.aestronglyMeasurable
  exact (integrable_map_measure hasm hlaw.aemeasurable).mp hm

private lemma integral_brownian_sq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') (t : ℝ≥0) :
    ∫ ω', (W t ω') ^ 2 ∂P' = (t : ℝ) := by
  have hlaw := hW.hasLaw_eval t
  have hasm : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2) (P'.map (W t)) :=
    (continuous_pow 2).measurable.aestronglyMeasurable
  calc ∫ ω', (W t ω') ^ 2 ∂P'
      = ∫ z, z ^ 2 ∂(P'.map (W t)) :=
        (integral_map hlaw.aemeasurable hasm).symm
    _ = ∫ z, z ^ 2 ∂gaussianReal 0 t := by rw [hlaw.map_eq]
    _ = (t : ℝ) := by simp [TauCeti.Probability.integral_sq_gaussianReal]

private lemma integral_brownian_pow_four {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') (t : ℝ≥0) :
    ∫ ω', (W t ω') ^ 4 ∂P' = 3 * (t : ℝ) ^ 2 := by
  have hlaw := hW.hasLaw_eval t
  have hasm : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 4) (P'.map (W t)) :=
    (continuous_pow 4).measurable.aestronglyMeasurable
  calc ∫ ω', (W t ω') ^ 4 ∂P'
      = ∫ z, z ^ 4 ∂(P'.map (W t)) :=
        (integral_map hlaw.aemeasurable hasm).symm
    _ = ∫ z, (z - 0) ^ 4 ∂gaussianReal 0 t := by simp [hlaw.map_eq]
    _ = 3 * (t : ℝ) ^ 2 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 t

/-- Under independent coordinates `W₁, W₂`, the fourth-order radial moment at spatial point `x` is
`E[(W₁(x)^2 + W₂(x)^2)^2] = 8 * x^2`. -/
theorem integral_planarSquaredNormPath_eval_sq_of_indep
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ} {a : ℝ}
    (hW₁ : IsBrownianReal W₁ P') (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P')
    (x : Icc (0 : ℝ) a) :
    ∫ ω', (planarSquaredNormPath a W₁ W₂ ω' x) ^ 2 ∂P' = 8 * x.1 ^ 2 := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  set t : ℝ≥0 := x.1.toNNReal
  have ht_coe : (t : ℝ) = x.1 := Real.coe_toNNReal x.1 x.2.1
  have hind_sq : IndepFun (fun ω' ↦ (W₁ t ω') ^ 2) (fun ω' ↦ (W₂ t ω') ^ 2) P' := by
    have hproj : Measurable (fun f : ℝ≥0 → ℝ ↦ (f t) ^ 2) := (measurable_pi_apply t).pow_const 2
    exact hInd.comp hproj hproj
  have hi4₁ := integrable_brownian_pow hW₁ t 4
  have hi4₂ := integrable_brownian_pow hW₂ t 4
  have hi2₁ := integrable_brownian_pow hW₁ t 2
  have hi2₂ := integrable_brownian_pow hW₂ t 2
  have hiprod : Integrable (fun ω' ↦ (W₁ t ω') ^ 2 * (W₂ t ω') ^ 2) P' :=
    IndepFun.integrable_mul hind_sq hi2₁ hi2₂
  have h2prod : Integrable (fun ω' ↦ 2 * ((W₁ t ω') ^ 2 * (W₂ t ω') ^ 2)) P' :=
    hiprod.const_mul 2
  have hsum₁ : Integrable
      (fun ω' ↦ (W₁ t ω') ^ 4 + 2 * ((W₁ t ω') ^ 2 * (W₂ t ω') ^ 2)) P' :=
    hi4₁.add h2prod
  have heq : (fun ω' ↦ (planarSquaredNormPath a W₁ W₂ ω' x) ^ 2) =ᵐ[P']
      fun ω' ↦ ((W₁ t ω') ^ 4 + 2 * ((W₁ t ω') ^ 2 * (W₂ t ω') ^ 2)) + (W₂ t ω') ^ 4 := by
    filter_upwards [planarSquaredNormPath_apply_ae (a := a) hW₁ hW₂] with ω' hω'
    rw [hω' x]
    ring
  rw [integral_congr_ae heq,
    integral_add hsum₁ hi4₂,
    integral_add hi4₁ h2prod,
    integral_const_mul,
    IndepFun.integral_fun_mul_eq_mul_integral hind_sq
      hi2₁.aestronglyMeasurable hi2₂.aestronglyMeasurable,
    integral_brownian_pow_four hW₁ t, integral_brownian_pow_four hW₂ t,
    integral_brownian_sq hW₁ t, integral_brownian_sq hW₂ t, ht_coe]
  ring

/-- When coordinate independence is dropped by setting `W₁ = W₂ = W`, the fourth-order radial
moment becomes `E[(W(x)^2 + W(x)^2)^2] = 12 * x^2`. -/
theorem integral_planarSquaredNormPath_eval_sq_of_eq
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {W : ℝ≥0 → Ω' → ℝ} {a : ℝ} (hW : IsBrownianReal W P') (x : Icc (0 : ℝ) a) :
    ∫ ω', (planarSquaredNormPath a W W ω' x) ^ 2 ∂P' = 12 * x.1 ^ 2 := by
  set t : ℝ≥0 := x.1.toNNReal
  have ht_coe : (t : ℝ) = x.1 := Real.coe_toNNReal x.1 x.2.1
  have heq : (fun ω' ↦ (planarSquaredNormPath a W W ω' x) ^ 2) =ᵐ[P']
      fun ω' ↦ 4 * (W t ω') ^ 4 := by
    filter_upwards [planarSquaredNormPath_apply_ae (a := a) hW hW] with ω' hω'
    rw [hω' x]
    ring
  rw [integral_congr_ae heq, integral_const_mul, integral_brownian_pow_four hW t, ht_coe]
  ring

/-- **Sharpness of coordinate independence**: for every `a > 0` and `x ∈ (0, a]`, the degenerate
coupled radial path `planarSquaredNormPath a W W` cannot share the law of an independent planar
squared-norm path `planarSquaredNormPath a W₁ W₂`, as witnessed by `12 x^2 ≠ 8 x^2`. -/
theorem integral_planarSquaredNormPath_eval_sq_ne_of_eq
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P' : Measure Ω'} {P'' : Measure Ω''}
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ} {W : ℝ≥0 → Ω'' → ℝ} {a : ℝ}
    (hW₁ : IsBrownianReal W₁ P') (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P')
    (hW : IsBrownianReal W P'')
    {x : Icc (0 : ℝ) a} (hx : 0 < x.1) :
    ∫ ω'', (planarSquaredNormPath a W W ω'' x) ^ 2 ∂P'' ≠
      ∫ ω', (planarSquaredNormPath a W₁ W₂ ω' x) ^ 2 ∂P' := by
  rw [integral_planarSquaredNormPath_eval_sq_of_eq hW x,
    integral_planarSquaredNormPath_eval_sq_of_indep hW₁ hW₂ hInd x]
  have hx2 : 0 < x.1 ^ 2 := sq_pos_of_pos hx
  linarith

/-- **Sharpness of zero drift for almost-sure stopping at the origin**: on the canonical Wiener
gluing space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, adding any strictly positive upward
drift `μ > 0` to `a + B_t` (`a > 0`) makes the origin-hitting time `T` defective with exact hitting
probability `exp (-2 * μ * a) < 1`, so `T < ⊤` fails on a set of strictly positive probability. -/
theorem exists_drifted_zeroHittingTime_prob_lt_one {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    stdWienerInfinitePi.real
        {ω | brownianZeroHittingTime a
          (fun (t : ℝ≥0) ω' ↦ μ * (t : ℝ) + gluedWienerProcess t ω') ω < ⊤} =
      exp (-2 * μ * a) ∧
    stdWienerInfinitePi.real
        {ω | brownianZeroHittingTime a
          (fun (t : ℝ≥0) ω' ↦ μ * (t : ℝ) + gluedWienerProcess t ω') ω < ⊤} < 1 := by
  let Bneg : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ -gluedWienerProcess t ω
  have hpre : IsPreBrownianReal Bneg stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess.toIsPreBrownianReal.neg
  have hsm : ∀ t, StronglyMeasurable (Bneg t) :=
    fun t ↦ (measurable_gluedWienerProcess t).neg.stronglyMeasurable
  have hfilt : IsFilteredPreBrownianReal (Filtration.natural Bneg hsm) Bneg stdWienerInfinitePi :=
    hpre.isFilteredPreBrownianReal_natural hsm
  have hcont_drifted (ω : ℕ → C(unitInterval, ℝ)) :
      Continuous (fun t : ℝ≥0 ↦ μ * (t : ℝ) + gluedWienerProcess t ω) :=
    (continuous_const.mul NNReal.continuous_coe).add (continuous_gluedWienerProcess ω)
  have h0_drifted (ω : ℕ → C(unitInterval, ℝ)) :
      μ * ((0 : ℝ≥0) : ℝ) + gluedWienerProcess 0 ω = 0 := by
    simp [gluedWienerProcess_zero]
  have heq_set :
      {ω | brownianZeroHittingTime a
        (fun (t : ℝ≥0) ω' ↦ μ * (t : ℝ) + gluedWienerProcess t ω') ω < ⊤} =
      {ω | levelPassageTime (driftedBrownian (-μ) 1 Bneg) a ω < ⊤} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [brownianZeroHittingTime_eq_levelPassageTime_neg (B := fun t ω' ↦
        μ * (t : ℝ) + gluedWienerProcess t ω') ha.le (hcont_drifted ω) (h0_drifted ω)]
    have hpath : (fun (t : ℝ≥0) ω' ↦ -(μ * (t : ℝ) + gluedWienerProcess t ω')) =
        driftedBrownian (-μ) 1 Bneg := by
      ext t ω'
      simp [driftedBrownian_apply, Bneg]
      ring
    rw [hpath]
  rw [heq_set]
  have hneg : -μ < 0 := neg_lt_zero.mpr hμ
  have hprob := hfilt.probReal_levelPassageTime_driftedBrownian_lt_top_of_neg
    (fun ω ↦ (continuous_gluedWienerProcess ω).neg)
    (fun _ ↦ by simp [Bneg, gluedWienerProcess_zero]) hneg ha
  have hlt := hfilt.probReal_levelPassageTime_driftedBrownian_lt_top_lt_one_of_neg
    (fun ω ↦ (continuous_gluedWienerProcess ω).neg)
    (fun _ ↦ by simp [Bneg, gluedWienerProcess_zero]) hneg ha
  refine ⟨?_, hlt⟩
  rw [hprob]
  congr 1
  ring

end BaseCaseAndSharpness

end ProbabilityTheory
