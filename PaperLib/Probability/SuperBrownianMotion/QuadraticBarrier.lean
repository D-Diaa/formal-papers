module

public import PaperLib.Probability.SuperBrownianMotion.EuclideanWiener

import PaperLib.Probability.MarkovProcess.FeynmanKac
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Linear Stopped Feynman–Kac Disintegration and Radial Quadratic Blow-Up Barrier

Building on `PaperLib.Probability.SuperBrownianMotion.EuclideanWiener` and
`PaperLib.Probability.MarkovProcess.PathStopping`, this module develops two analytical tools for
mild parabolic equations, nonlinear cumulant evolutions, and exterior-source barrier estimates:

1. **Linear inhomogeneous stopped Feynman–Kac operator and mild equivalence**: on any Borel
   topological state space `S` equipped with a continuous-path Markov law family `P`, we define
   `ProbabilityTheory.linearStoppedFeynmanKac` and prove its almost-everywhere nonpositivity, joint
   measurability, Bochner integrability, unstopped Duhamel identity, mild-to-Feynman–Kac
   equivalence, and strong Markov disintegration at `clampedStopTime t τ`.
2. **Smooth compactly supported radial quadratic blow-up barrier on `ℝ^d`**: we construct the `C²`
   quintic cutoff `ProbabilityTheory.quinticCutoff` and truncate the radial Keller–Osserman / Iscoe
   blow-up profile into a nonnegative `C_c²(ℝ^d)` barrier satisfying `(1 / 2) Δ W + β W - α W² ≤ 0`
   on `B(x₀, r₁)`, `W ≥ M_target` on `∂B(x₀, r₁)`, `W x₀ = 2 (d + 6) / (α R²) + β / α`, and the
   mild Dynkin identity along `euclideanWienerPathLaw d`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Linear inhomogeneous stopped Feynman–Kac operator and mild equivalence -/

section LinearStoppedFeynmanKacDef

variable {S : Type*} [TopologicalSpace S]

/-- Given a continuous-path measure family `P` on `S`, potential `c : ℝ≥0 → S → ℝ`, source
`f : ℝ≥0 → S → ℝ`, terminal-boundary profile `u : ℝ≥0 → S → ℝ`, horizon `t : ℝ≥0`, and random
time `σ : C(ℝ≥0, S) → ℝ≥0`, `linearStoppedFeynmanKac P c f u t σ x` integrates the linear
Feynman–Kac payoff stopped at `σ ω` under `P x`. -/
def linearStoppedFeynmanKac (P : S → Measure C(ℝ≥0, S))
    (c f u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (σ : C(ℝ≥0, S) → ℝ≥0) (x : S) : ℝ :=
  ∫ ω, (u (t - σ ω) (ω (σ ω)) *
      Real.exp (-∫ r in (0 : ℝ)..(σ ω : ℝ), c (t - Real.toNNReal r) (ω (Real.toNNReal r))) +
    ∫ s in (0 : ℝ)..(σ ω : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
      Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))) ∂P x

/-- Definitional unfolding of `ProbabilityTheory.linearStoppedFeynmanKac`. -/
theorem linearStoppedFeynmanKac_def (P : S → Measure C(ℝ≥0, S))
    (c f u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (σ : C(ℝ≥0, S) → ℝ≥0) :
    linearStoppedFeynmanKac P c f u t σ = fun x ↦
      ∫ ω, (u (t - σ ω) (ω (σ ω)) *
          Real.exp (-∫ r in (0 : ℝ)..(σ ω : ℝ), c (t - Real.toNNReal r) (ω (Real.toNNReal r))) +
        ∫ s in (0 : ℝ)..(σ ω : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))) ∂P x := by
  ext x; rfl

@[simp, grind =]
theorem linearStoppedFeynmanKac_apply (P : S → Measure C(ℝ≥0, S))
    (c f u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (σ : C(ℝ≥0, S) → ℝ≥0) (x : S) :
    linearStoppedFeynmanKac P c f u t σ x =
      ∫ ω, (u (t - σ ω) (ω (σ ω)) *
          Real.exp (-∫ r in (0 : ℝ)..(σ ω : ℝ), c (t - Real.toNNReal r) (ω (Real.toNNReal r))) +
        ∫ s in (0 : ℝ)..(σ ω : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))) ∂P x := by
  rw [linearStoppedFeynmanKac_def]

/-- Unstopped specialization of `ProbabilityTheory.linearStoppedFeynmanKac` at deterministic
horizon `σ = fun _ ↦ t`, evaluating the initial datum `u 0 (ω t)` at `ω t`. -/
theorem linearStoppedFeynmanKac_const_self (P : S → Measure C(ℝ≥0, S))
    (c f u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) :
    linearStoppedFeynmanKac P c f u t (fun _ ↦ t) x =
      ∫ ω, (u 0 (ω t) *
          Real.exp (-∫ r in (0 : ℝ)..(t : ℝ), c (t - Real.toNNReal r) (ω (Real.toNNReal r))) +
        ∫ s in (0 : ℝ)..(t : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))) ∂P x := by
  simp

/-- Pointwise nonpositivity criterion for `ProbabilityTheory.linearStoppedFeynmanKac`: if the
stopped boundary term is nonpositive almost everywhere and the source term is nonpositive strictly
before `σ ω` almost everywhere, then `linearStoppedFeynmanKac P c f u t σ x ≤ 0`. -/
theorem linearStoppedFeynmanKac_nonpos_of_ae {P : S → Measure C(ℝ≥0, S)} {c f u : ℝ≥0 → S → ℝ}
    {t : ℝ≥0} {σ : C(ℝ≥0, S) → ℝ≥0} {x : S} (hu : ∀ᵐ ω ∂P x, u (t - σ ω) (ω (σ ω)) ≤ 0)
    (hf : ∀ᵐ ω ∂P x, ∀ s : ℝ≥0, s < σ ω → f (t - s) (ω s) ≤ 0) :
    linearStoppedFeynmanKac P c f u t σ x ≤ 0 := by
  rw [linearStoppedFeynmanKac_apply]; refine integral_nonpos_of_ae ?_
  filter_upwards [hu, hf] with ω hωu hωf
  refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg hωu (Real.exp_nonneg _)) ?_
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg
    (hωf (Real.toNNReal s) (by
      rw [← Real.toNNReal_coe (r := σ ω)]
      exact (Real.toNNReal_lt_toNNReal_iff (hs.1.trans hs.2)).mpr hs.2))
    (Real.exp_nonneg _)

/-- Under `IsMarkovPathLawFamily P`, `linearStoppedFeynmanKac` at horizon `0` and stopping time `0`
recovers `u 0 x`. -/
theorem linearStoppedFeynmanKac_zero [MeasurableSpace S] {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (c f u : ℝ≥0 → S → ℝ) (x : S) :
    linearStoppedFeynmanKac P c f u 0 (fun _ ↦ 0) x = u 0 x := by
  have := hP.isProbabilityMeasure x; rw [linearStoppedFeynmanKac_apply]
  have hae : (fun ω : C(ℝ≥0, S) ↦ u (0 - 0) (ω 0) * Real.exp (-∫ r in (0 : ℝ)..((0 : ℝ≥0) : ℝ),
        c (0 - Real.toNNReal r) (ω (Real.toNNReal r))) + ∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ),
      f (0 - Real.toNNReal s) (ω (Real.toNNReal s)) * Real.exp (-∫ r in (0 : ℝ)..s,
        c (0 - Real.toNNReal r) (ω (Real.toNNReal r)))) =ᵐ[P x] fun _ ↦ u 0 x := by
    filter_upwards [hP.ae_eval_zero_eq x] with ω hω; simp [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

end LinearStoppedFeynmanKacDef

section LinearVariationOfConstants

private lemma integrable_of_meas_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ a, |g a| ≤ B) :
    Integrable g μ :=
  Integrable.mono' (integrable_const B) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hb a)

private lemma intervalIntegrable_of_meas_bdd {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ}
    (hb : ∀ s, |g s| ≤ B) (a b : ℝ) : IntervalIntegrable g volume a b :=
  MeasureTheory.IntegrableOn.intervalIntegrable
    (Integrable.mono' (integrableOn_const (C := B) (hs := by simp)) hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hb s))

private lemma exp_neg_intervalIntegral_eq_one_sub {q : ℝ → ℝ} {b : ℝ}
    (hq : IntervalIntegrable q volume 0 b) :
    Real.exp (-∫ r in (0 : ℝ)..b, q r) =
      1 - ∫ τ in (0 : ℝ)..b, q τ * Real.exp (-∫ r in τ..b, q r) := by
  let G : ℝ → ℝ := fun τ ↦ (∫ r in (0 : ℝ)..τ, q r) - ∫ r in (0 : ℝ)..b, q r
  have hG_eq : ∀ τ ∈ uIcc 0 b, G τ = -∫ r in τ..b, q r := fun τ hτ ↦ by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hq.mono_set (uIcc_subset_uIcc_left hτ)) (hq.mono_set (uIcc_subset_uIcc_right hτ))]
  have hG_ac : AbsolutelyContinuousOnInterval G 0 b :=
    (hq.absolutelyContinuousOnInterval_intervalIntegral (by simp)).sub
      ((contDiff_const.contDiffOn (s := uIcc 0 b)).absolutelyContinuousOnInterval)
  have hV : ∀ᵐ τ, τ ∈ uIoc 0 b → HasDerivAt G (q τ) τ := by
    filter_upwards [hq.ae_hasDerivAt_integral] with τ hτ hmem
    convert (hτ (uIoc_subset_uIcc hmem) 0 (by simp)).sub
      (hasDerivAt_const τ (∫ r in (0 : ℝ)..b, q r)) using 1; ring
  have hftc := hG_ac.integral_fderiv_apply_eq_sub hV (Real.contDiff_exp.of_le le_top)
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hmem ↦ by
    rw [(Real.hasDerivAt_exp (G τ)).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, hG_eq τ (uIoc_subset_uIcc hmem)])] at hftc
  simp only [G, intervalIntegral.integral_same, zero_sub, sub_self, Real.exp_zero] at hftc; linarith

variable {S : Type*} [TopologicalSpace S]

private def linearTermPayoff (c u : ℝ≥0 → S → ℝ) (t b : ℝ≥0) (ω : C(ℝ≥0, S)) : ℝ :=
  u (t - b) (ω b) *
    Real.exp (-∫ r in (0 : ℝ)..(b : ℝ), c (t - Real.toNNReal r) (ω (Real.toNNReal r)))

private def linearSrcPayoff (c f : ℝ≥0 → S → ℝ) (t b : ℝ≥0) (ω : C(ℝ≥0, S)) : ℝ :=
  ∫ s in (0 : ℝ)..(b : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
    Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))

private def linearPayoffZero (c f : ℝ≥0 → S → ℝ) (u₀ : S → ℝ) (p : ℝ≥0 × C(ℝ≥0, S)) : ℝ :=
  u₀ (p.2 p.1) * Real.exp (-∫ ξ in (0 : ℝ)..(p.1 : ℝ),
    c (p.1 - Real.toNNReal ξ) (p.2 (Real.toNNReal ξ))) + linearSrcPayoff c f p.1 p.1 p.2

private lemma abs_intervalIntegral_linearPot_le {c : ℝ≥0 → S → ℝ} {T : ℝ≥0} {Mc : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) {t : ℝ≥0} (ht : t ≤ T) (ω : C(ℝ≥0, S))
    {a b : ℝ} (hab : a ≤ b) :
    |∫ r in a..b, c (t - Real.toNNReal r) (ω (Real.toNNReal r))| ≤ Mc * (b - a) := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r ↦ c (t - Real.toNNReal r) (ω (Real.toNNReal r))) (C := Mc) (a := a) (b := b)
    fun _ _ ↦ by rw [Real.norm_eq_abs]; exact hc_bdd _ (tsub_le_self.trans ht) _
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hle

private lemma abs_linearTermPayoff_le {c u : ℝ≥0 → S → ℝ} {T : ℝ≥0} {Mc Mu : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) (hu_bdd : ∀ s ≤ T, ∀ y, |u s y| ≤ Mu)
    {t b : ℝ≥0} (hb : b ≤ t) (ht : t ≤ T) (ω : C(ℝ≥0, S)) :
    |linearTermPayoff c u t b ω| ≤ Mu * Real.exp (Mc * (T : ℝ)) := by
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hc_bdd 0 zero_le (ω 0))
  have hpot := abs_intervalIntegral_linearPot_le hc_bdd ht ω (NNReal.coe_nonneg b)
  rw [sub_zero] at hpot; dsimp only [linearTermPayoff]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (hu_bdd _ (tsub_le_self.trans ht) _) (Real.exp_le_exp.mpr ((neg_le_abs _).trans
    (hpot.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hb.trans ht)) hMc))))
    (Real.exp_nonneg _) ((abs_nonneg _).trans (hu_bdd 0 zero_le (ω 0)))

private lemma abs_linearSrcPayoff_le {c f : ℝ≥0 → S → ℝ} {T : ℝ≥0} {Mc Mf : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf)
    {t b : ℝ≥0} (hb : b ≤ t) (ht : t ≤ T) (ω : C(ℝ≥0, S)) :
    |linearSrcPayoff c f t b ω| ≤ (T : ℝ) * Mf * Real.exp (Mc * (T : ℝ)) := by
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hc_bdd 0 zero_le (ω 0))
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hf_bdd 0 zero_le (ω 0))
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s ↦ f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
      Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r))))
    (C := Mf * Real.exp (Mc * (T : ℝ))) (a := (0 : ℝ)) (b := (b : ℝ)) fun s hs ↦ by
      rw [uIoc_of_le (NNReal.coe_nonneg b), mem_Ioc] at hs
      have hpot := abs_intervalIntegral_linearPot_le hc_bdd ht ω hs.1.le
      rw [sub_zero] at hpot; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hf_bdd _ (tsub_le_self.trans ht) _) (Real.exp_le_exp.mpr
        ((neg_le_abs _).trans (hpot.trans (mul_le_mul_of_nonneg_left
          (hs.2.trans (NNReal.coe_le_coe.mpr (hb.trans ht))) hMc)))) (Real.exp_nonneg _) hMf
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg b)] at hle
  exact (hle.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hb.trans ht))
    (by positivity))).trans_eq (by ring)

private lemma abs_linearPayoffZero_le {c f : ℝ≥0 → S → ℝ} {u₀ : S → ℝ} {T : ℝ≥0} {Mc Mf Mu : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf)
    (hu₀_bdd : ∀ y, |u₀ y| ≤ Mu) {r : ℝ≥0} (hr : r ≤ T) (ω : C(ℝ≥0, S)) :
    |linearPayoffZero c f u₀ (r, ω)| ≤ (Mu + (T : ℝ) * Mf) * Real.exp (Mc * (T : ℝ)) :=
  ((abs_add_le _ _).trans (add_le_add
    (abs_linearTermPayoff_le (u := fun _ y ↦ u₀ y) hc_bdd (fun _ _ y ↦ hu₀_bdd y) le_rfl hr ω)
    (abs_linearSrcPayoff_le hc_bdd hf_bdd le_rfl hr ω))).trans_eq (by ring)

private lemma abs_linearStoppedFeynmanKac_const_le [MeasurableSpace S] {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {c f u : ℝ≥0 → S → ℝ} {T : ℝ≥0} {Mc Mf Mu : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf)
    (hu₀_bdd : ∀ y, |u 0 y| ≤ Mu) {r : ℝ≥0} (hr : r ≤ T) (y : S) :
    |linearStoppedFeynmanKac P c f u r (fun _ ↦ r) y| ≤
      (Mu + (T : ℝ) * Mf) * Real.exp (Mc * (T : ℝ)) := by
  have := hP.isProbabilityMeasure y; rw [linearStoppedFeynmanKac_const_self, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := (Mu + (T : ℝ) * Mf) * Real.exp (Mc * (T : ℝ)))
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_linearPayoffZero_le hc_bdd hf_bdd hu₀_bdd hr ω)).trans_eq
    (by simp)

private lemma shift_intervalIntegral_linearPot (c : ℝ≥0 → S → ℝ) (ω : C(ℝ≥0, S))
    (τ t : ℝ≥0) {η : ℝ} (hη : 0 ≤ η) :
    ∫ r in (τ : ℝ)..(η + (τ : ℝ)), c (t - Real.toNNReal r) (ω (Real.toNNReal r)) =
      ∫ ξ in (0 : ℝ)..η, c (t - τ - Real.toNNReal ξ) (pathShift τ ω (Real.toNNReal ξ)) := by
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun r ↦ c (t - Real.toNNReal r) (ω (Real.toNNReal r))) (τ : ℝ) (a := 0) (b := η)
  rw [zero_add] at hcomp; rw [← hcomp]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
  rw [uIoc_of_le hη, mem_Ioc] at hξ
  rw [Real.toNNReal_add hξ.1.le (NNReal.coe_nonneg τ), Real.toNNReal_coe,
    add_comm (Real.toNNReal ξ), tsub_add_eq_tsub_tsub, add_comm τ, pathShift_apply]

variable [MeasurableSpace S] [BorelSpace S]

private lemma measurable_timeEval {g : ℝ≥0 → S → ℝ} (hg : Measurable (Function.uncurry g))
    (t : ℝ≥0) (ω : C(ℝ≥0, S)) :
    Measurable (fun s : ℝ ↦ g (t - Real.toNNReal s) (ω (Real.toNNReal s))) :=
  hg.comp ((measurable_const.sub measurable_real_toNNReal).prodMk
    (ω.continuous.measurable.comp measurable_real_toNNReal))

private lemma measurable_linearPotIntegral {c : ℝ≥0 → S → ℝ}
    (hc : Measurable (Function.uncurry c)) :
    Measurable (fun p : (ℝ≥0 × C(ℝ≥0, S)) × ℝ ↦
      ∫ r in (0 : ℝ)..max p.2 0, c (p.1.1 - Real.toNNReal r) (p.1.2 (Real.toNNReal r))) :=
  measurable_intervalIntegral_zero (measurable_snd.max measurable_const) (fun _ ↦ le_max_right _ _)
    (hc.comp ((measurable_fst.fst.fst.sub (measurable_real_toNNReal.comp measurable_snd)).prodMk
      ((continuous_eval.comp continuous_swap).measurable.comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.fst.snd))))

private lemma measurable_linearTermPayoff_uncurry {c u : ℝ≥0 → S → ℝ}
    (hc : Measurable (Function.uncurry c)) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun p : (ℝ≥0 × ℝ≥0) × C(ℝ≥0, S) ↦ linearTermPayoff c u p.1.1 p.1.2 p.2) := by
  have hpot : Measurable (fun p : (ℝ≥0 × ℝ≥0) × C(ℝ≥0, S) ↦
      ∫ r in (0 : ℝ)..(p.1.2 : ℝ), c (p.1.1 - Real.toNNReal r) (p.2 (Real.toNNReal r))) := by
    rw [show (fun p : (ℝ≥0 × ℝ≥0) × C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(p.1.2 : ℝ),
        c (p.1.1 - Real.toNNReal r) (p.2 (Real.toNNReal r))) = fun p ↦ ∫ r in (0 : ℝ)..
        max (p.1.2 : ℝ) 0, c (p.1.1 - Real.toNNReal r) (p.2 (Real.toNNReal r)) from by
      ext p; rw [max_eq_left (NNReal.coe_nonneg _)]]
    exact (measurable_linearPotIntegral hc).comp ((measurable_fst.fst.prodMk
      measurable_snd).prodMk (NNReal.continuous_coe.measurable.comp measurable_fst.snd))
  exact (hu.comp ((measurable_fst.fst.sub measurable_fst.snd).prodMk
    ((continuous_eval.comp continuous_swap).measurable.comp
      (measurable_fst.snd.prodMk measurable_snd)))).mul
    (Real.continuous_exp.measurable.comp hpot.neg)

private lemma measurable_linearSrcPayoff_uncurry {c f : ℝ≥0 → S → ℝ}
    (hc : Measurable (Function.uncurry c)) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : (ℝ≥0 × ℝ≥0) × C(ℝ≥0, S) ↦ linearSrcPayoff c f p.1.1 p.1.2 p.2) := by
  rw [show (fun p : (ℝ≥0 × ℝ≥0) × C(ℝ≥0, S) ↦ linearSrcPayoff c f p.1.1 p.1.2 p.2) =
      fun p ↦ ∫ s in (0 : ℝ)..(p.1.2 : ℝ), f (p.1.1 - Real.toNNReal s) (p.2 (Real.toNNReal s)) *
        Real.exp (-∫ r in (0 : ℝ)..max s 0,
          c (p.1.1 - Real.toNNReal r) (p.2 (Real.toNNReal r))) from by
    ext p; refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_nonneg _), mem_Ioc] at hs; rw [max_eq_left hs.1.le]]
  refine measurable_intervalIntegral_zero
    (NNReal.continuous_coe.measurable.comp measurable_fst.snd) (fun p ↦ NNReal.coe_nonneg p.1.2) ?_
  exact (hf.comp ((measurable_fst.fst.fst.sub (measurable_real_toNNReal.comp measurable_snd)).prodMk
    ((continuous_eval.comp continuous_swap).measurable.comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd)))).mul
    (Real.continuous_exp.measurable.comp (((measurable_linearPotIntegral hc).comp
      ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd)).neg))

private lemma measurable_linearPayoffZero {c f : ℝ≥0 → S → ℝ} (hc : Measurable (Function.uncurry c))
    (hf : Measurable (Function.uncurry f)) {u₀ : S → ℝ} (hu₀ : Measurable u₀) :
    Measurable (linearPayoffZero c f u₀) :=
  ((measurable_linearTermPayoff_uncurry (u := fun _ y ↦ u₀ y) hc (hu₀.comp measurable_snd)).comp
    ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd)).add
    ((measurable_linearSrcPayoff_uncurry hc hf).comp
      ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd))

private lemma intervalIntegrable_linearSrcIntegrand {c f : ℝ≥0 → S → ℝ}
    (hc_meas : Measurable (Function.uncurry c)) (hf_meas : Measurable (Function.uncurry f))
    {T : ℝ≥0} {Mc Mf : ℝ} (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc)
    (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf) {t : ℝ≥0} (ht : t ≤ T) (ω : C(ℝ≥0, S))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ (T : ℝ)) :
    IntervalIntegrable (fun s ↦ f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
      Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))) volume a b := by
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hc_bdd 0 zero_le (ω 0))
  let cl : ℝ → ℝ := fun s ↦ min (max s 0) (T : ℝ)
  have hcl_nn : ∀ s : ℝ, 0 ≤ cl s := fun s ↦ le_min (le_max_right s 0) (NNReal.coe_nonneg T)
  have hpot_m : Measurable (fun s : ℝ ↦ ∫ r in (0 : ℝ)..max (cl s) 0,
      c (t - Real.toNNReal r) (ω (Real.toNNReal r))) := (measurable_linearPotIntegral hc_meas).comp
    ((measurable_const (a := (t, ω))).prodMk
      ((measurable_id.max measurable_const).min measurable_const))
  have hm : Measurable (fun s : ℝ ↦ f (t - Real.toNNReal s) (ω (Real.toNNReal s)) * Real.exp
      (-∫ r in (0 : ℝ)..max (cl s) 0, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))) :=
    (measurable_timeEval hf_meas t ω).mul (Real.continuous_exp.measurable.comp hpot_m.neg)
  refine (intervalIntegrable_of_meas_bdd hm (B := Mf * Real.exp (Mc * (T : ℝ))) (fun s ↦ ?_)
    a b) |>.congr fun s hs ↦ ?_
  · rw [max_eq_left (hcl_nn s), abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpot := abs_intervalIntegral_linearPot_le hc_bdd ht ω (hcl_nn s); rw [sub_zero] at hpot
    exact mul_le_mul (hf_bdd _ (tsub_le_self.trans ht) _) (Real.exp_le_exp.mpr ((neg_le_abs _).trans
      (hpot.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hMc))))
      (Real.exp_nonneg _) ((abs_nonneg _).trans (hf_bdd 0 zero_le (ω 0)))
  · rw [uIoc_of_le hab, mem_Ioc] at hs; dsimp only [cl]
    simp only [max_eq_left (ha0.trans hs.1.le), min_eq_left (hs.2.trans hbT)]

/-- Joint Borel measurability on `ℝ≥0 × S` of the unstopped linear Feynman–Kac functional
`(t, x) ↦ linearStoppedFeynmanKac P c f u t (fun _ ↦ t) x`. -/
theorem measurable_linearStoppedFeynmanKac_const {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {c f u : ℝ≥0 → S → ℝ}
    (hc : Measurable (Function.uncurry c)) (hf : Measurable (Function.uncurry f))
    (hu₀ : Measurable (u 0)) :
    Measurable (Function.uncurry (fun t x ↦ linearStoppedFeynmanKac P c f u t (fun _ ↦ t) x)) := by
  rw [show Function.uncurry (fun t x ↦ linearStoppedFeynmanKac P c f u t (fun _ ↦ t) x) =
      fun p : ℝ≥0 × S ↦ ∫ ω, linearPayoffZero c f (u 0) (p.1, ω) ∂P p.2 from by
    ext ⟨t, x⟩; simp [linearPayoffZero, linearSrcPayoff]]
  exact measurable_integral_pathLaw hP
    ((measurable_linearPayoffZero hc hf hu₀).comp (measurable_fst.prodMk measurable_snd.snd))

/-- Bochner integrability under `P x` (for any finite measure `P x`) of the stopped linear
Feynman–Kac path payoff when `c, f, u` are jointly measurable and bounded on `[0, T] × S`, `t ≤ T`,
and `σ` is measurable with `σ ω ≤ t`. -/
theorem integrable_linearStoppedFeynmanKac_payoff (P : S → Measure C(ℝ≥0, S))
    {c f u : ℝ≥0 → S → ℝ} (hc_meas : Measurable (Function.uncurry c))
    (hf_meas : Measurable (Function.uncurry f)) (hu_meas : Measurable (Function.uncurry u))
    {T : ℝ≥0} {Mc Mf Mu : ℝ} (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc)
    (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf) (hu_bdd : ∀ s ≤ T, ∀ y, |u s y| ≤ Mu)
    {t : ℝ≥0} (ht : t ≤ T) {σ : C(ℝ≥0, S) → ℝ≥0} (hσ_meas : Measurable σ)
    (hσ_le : ∀ ω, σ ω ≤ t) (x : S) [IsFiniteMeasure (P x)] :
    Integrable (fun ω ↦ u (t - σ ω) (ω (σ ω)) *
        Real.exp (-∫ r in (0 : ℝ)..(σ ω : ℝ), c (t - Real.toNNReal r) (ω (Real.toNNReal r))) +
      ∫ s in (0 : ℝ)..(σ ω : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
        Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))) (P x) :=
  (integrable_of_meas_bdd ((measurable_linearTermPayoff_uncurry hc_meas hu_meas).comp
    ((measurable_const.prodMk hσ_meas).prodMk measurable_id))
    fun ω ↦ abs_linearTermPayoff_le hc_bdd hu_bdd (hσ_le ω) ht ω).add
    (integrable_of_meas_bdd ((measurable_linearSrcPayoff_uncurry hc_meas hf_meas).comp
      ((measurable_const.prodMk hσ_meas).prodMk measurable_id))
      fun ω ↦ abs_linearSrcPayoff_le hc_bdd hf_bdd (hσ_le ω) ht ω)

private lemma integrable_time_slice {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (g : ℝ≥0 → S → ℝ) (hg_meas : Measurable (Function.uncurry g)) {T : ℝ≥0} {Mg : ℝ}
    (hg_bdd : ∀ s ≤ T, ∀ y, |g s y| ≤ Mg) {t : ℝ≥0} (ht : t ≤ T) (x : S) :
    Integrable (fun p : ℝ × C(ℝ≥0, S) ↦ g (t - Real.toNNReal p.1) (p.2 (Real.toNNReal p.1)))
        ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (P x)) ∧
      (∀ s : ℝ, Integrable (fun ω : C(ℝ≥0, S) ↦ g (t - Real.toNNReal s) (ω (Real.toNNReal s)))
        (P x)) ∧
      IntervalIntegrable (fun s ↦ ∫ ω, g (t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x)
        volume 0 (t : ℝ) := by
  have := hP.isProbabilityMeasure x
  have : IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (P x)) := inferInstance
  have hm_prod : Measurable (fun p : ℝ × C(ℝ≥0, S) ↦ g (t - Real.toNNReal p.1)
      (p.2 (Real.toNNReal p.1))) := hg_meas.comp ((measurable_const.sub
    (measurable_real_toNNReal.comp measurable_fst)).prodMk ((continuous_eval.comp
      continuous_swap).measurable.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
        measurable_snd)))
  exact ⟨integrable_of_meas_bdd hm_prod fun _ ↦ hg_bdd _ (tsub_le_self.trans ht) _,
    fun _ ↦ integrable_of_meas_bdd (hm_prod.comp (measurable_prodMk_left (m := inferInstance)))
      fun _ ↦ hg_bdd _ (tsub_le_self.trans ht) _,
    intervalIntegrable_of_meas_bdd ((measurable_integral_pathLaw hP
      (hm_prod.comp (measurable_fst.prodMk measurable_snd.snd))).comp
        (measurable_prodMk_right (m := inferInstance))) (B := Mg) (fun s ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := Mg) (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hg_bdd _ (tsub_le_self.trans ht) _)).trans_eq (by simp))
      0 (t : ℝ)⟩

private lemma pathwise_linearPayoff_duhamel {c f u : ℝ≥0 → S → ℝ}
    (hc_meas : Measurable (Function.uncurry c)) (hf_meas : Measurable (Function.uncurry f))
    (hu₀_meas : Measurable (u 0)) {T : ℝ≥0} {Mc Mf Mu : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf)
    (hu₀_bdd : ∀ y, |u 0 y| ≤ Mu) {t : ℝ≥0} (ht : t ≤ T) (ω : C(ℝ≥0, S)) :
    linearPayoffZero c f (u 0) (t, ω) =
      u 0 (ω t) + (∫ s in Ioc (0 : ℝ) (t : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s))) -
        ∫ τ in Ioc (0 : ℝ) (t : ℝ), c (t - Real.toNNReal τ) (ω (Real.toNNReal τ)) *
          linearPayoffZero c f (u 0) (t - Real.toNNReal τ, pathShift (Real.toNNReal τ) ω) := by
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hc_bdd 0 zero_le (ω 0))
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hf_bdd 0 zero_le (ω 0))
  let q : ℝ → ℝ := fun r ↦ c (t - Real.toNNReal r) (ω (Real.toNNReal r))
  have hq_int : ∀ a b : ℝ, IntervalIntegrable q volume a b :=
    intervalIntegrable_of_meas_bdd (measurable_timeEval hc_meas t ω)
      fun _ ↦ hc_bdd _ (tsub_le_self.trans ht) _
  have hterm_ftc : u 0 (ω t) * Real.exp (-∫ r in (0 : ℝ)..(t : ℝ), q r) =
      u 0 (ω t) - ∫ τ in Ioc (0 : ℝ) (t : ℝ), q τ *
        (u 0 (pathShift (Real.toNNReal τ) ω (t - Real.toNNReal τ)) * Real.exp
          (-∫ ξ in (0 : ℝ)..((t - Real.toNNReal τ : ℝ≥0) : ℝ),
            c (t - Real.toNNReal τ - Real.toNNReal ξ)
              (pathShift (Real.toNNReal τ) ω (Real.toNNReal ξ)))) := by
    rw [exp_neg_intervalIntegral_eq_one_sub (hq_int 0 (t : ℝ)), mul_sub, mul_one,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hτ_le : Real.toNNReal τ ≤ t := Real.toNNReal_le_iff_le_coe.mpr hτ.2
    have hsh := shift_intervalIntegral_linearPot c ω (Real.toNNReal τ) t
      (NNReal.coe_nonneg (t - Real.toNNReal τ))
    rw [show ((t - Real.toNNReal τ : ℝ≥0) : ℝ) + ((Real.toNNReal τ : ℝ≥0) : ℝ) = (t : ℝ) by
        rw [NNReal.coe_sub hτ_le, sub_add_cancel], Real.coe_toNNReal τ hτ.1.le] at hsh
    dsimp only [q]; rw [pathShift_apply, tsub_add_cancel_of_le hτ_le, ← hsh]; ring
  let Qpos : ℝ → ℝ := fun z ↦ ∫ r in (0 : ℝ)..max z 0, q r
  have hQ_meas : Measurable Qpos := (measurable_linearPotIntegral hc_meas).comp
    ((measurable_const (a := (t, ω))).prodMk measurable_id)
  have hQ_diff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Qpos b - Qpos a = ∫ r in a..b, q r := fun a b ha hb ↦ by
    dsimp only [Qpos]; rw [max_eq_left ha, max_eq_left (ha.trans hb)]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hq_int 0 a) (hq_int a b)]
  let μ_t : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let Φ : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ (t : ℝ) then
    f (t - Real.toNNReal p.1) (ω (Real.toNNReal p.1)) * q p.2 * Real.exp (-(Qpos p.1 - Qpos p.2))
    else 0
  have hΦ_meas : Measurable Φ := Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)))
    ((((measurable_timeEval hf_meas t ω).comp measurable_fst).mul
      ((measurable_timeEval hc_meas t ω).comp measurable_snd)).mul
      (Real.continuous_exp.measurable.comp
        (((hQ_meas.comp measurable_fst).sub (hQ_meas.comp measurable_snd)).neg))) measurable_const
  have hΦ_bdd : ∀ p : ℝ × ℝ, |Φ p| ≤ Mf * Mc * Real.exp (Mc * (t : ℝ)) := fun ⟨s, τ⟩ ↦ by
    dsimp only [Φ]; split_ifs with hmem
    · rcases hmem with ⟨hτ0, hle, hst⟩
      rw [hQ_diff τ s hτ0.le hle, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul (hf_bdd _ (tsub_le_self.trans ht) _)
        (hc_bdd _ (tsub_le_self.trans ht) _) (abs_nonneg _) hMf) (Real.exp_le_exp.mpr
        ((neg_le_abs _).trans ((abs_intervalIntegral_linearPot_le hc_bdd ht ω hle).trans
          (mul_le_mul_of_nonneg_left (by linarith) hMc))))
        (Real.exp_nonneg _) (mul_nonneg hMf hMc)
    · rw [abs_zero]; positivity
  have hLHS_s : ∀ s ∈ Ioc (0 : ℝ) (t : ℝ), (∫ τ, Φ (s, τ) ∂μ_t) =
      f (t - Real.toNNReal s) (ω (Real.toNNReal s)) * (1 - Real.exp (-∫ r in (0 : ℝ)..s, q r)) := by
    intro s hs; dsimp only [μ_t]
    have hΦ_s : ∀ a b, IntervalIntegrable (fun τ ↦ Φ (s, τ)) volume a b :=
      intervalIntegrable_of_meas_bdd (hΦ_meas.comp (measurable_prodMk_left (m := inferInstance)))
        (fun τ ↦ hΦ_bdd (s, τ))
    rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
      ← intervalIntegral.integral_add_adjacent_intervals (hΦ_s 0 s) (hΦ_s s (t : ℝ)),
      show (∫ τ in s..(t : ℝ), Φ (s, τ)) = 0 from by
        rw [intervalIntegral.integral_of_le hs.2]
        exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
          simp [Φ, show ¬(0 < τ ∧ τ ≤ s ∧ s ≤ (t : ℝ)) from fun h ↦ hτ.1.not_ge h.2.1],
      add_zero, show (∫ τ in (0 : ℝ)..s, Φ (s, τ)) = f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          ∫ τ in (0 : ℝ)..s, q τ * Real.exp (-∫ r in τ..s, q r) from by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
        rw [uIoc_of_le hs.1.le, mem_Ioc] at hτ
        simp only [Φ, hτ.1, hτ.2, hs.2, and_self, ↓reduceIte, hQ_diff τ s hτ.1.le hτ.2]; ring,
      exp_neg_intervalIntegral_eq_one_sub (hq_int 0 s)]; ring
  have hRHS_τ : ∀ τ ∈ Ioc (0 : ℝ) (t : ℝ), (∫ s, Φ (s, τ) ∂μ_t) = q τ *
      linearSrcPayoff c f (t - Real.toNNReal τ) (t - Real.toNNReal τ)
        (pathShift (Real.toNNReal τ) ω) := by
    intro τ hτ; dsimp only [μ_t]
    have hΦ_τ : ∀ a b, IntervalIntegrable (fun s ↦ Φ (s, τ)) volume a b :=
      intervalIntegrable_of_meas_bdd (hΦ_meas.comp (measurable_prodMk_right (m := inferInstance)))
        (fun s ↦ hΦ_bdd (s, τ))
    rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
      ← intervalIntegral.integral_add_adjacent_intervals (hΦ_τ 0 τ) (hΦ_τ τ (t : ℝ)),
      show (∫ s in (0 : ℝ)..τ, Φ (s, τ)) = 0 from by
        rw [intervalIntegral.integral_of_le hτ.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          simp [Φ, show ¬(0 < τ ∧ τ ≤ s ∧ s ≤ (t : ℝ)) from fun h ↦ hs.2.not_ge h.2.1],
      zero_add, show (∫ s in τ..(t : ℝ), Φ (s, τ)) = q τ * ∫ s in τ..(t : ℝ),
          f (t - Real.toNNReal s) (ω (Real.toNNReal s)) * Real.exp (-∫ r in τ..s, q r) from by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hτ.2, mem_Ioc] at hs
        simp only [Φ, hτ.1, hs.1.le, hs.2, and_self, ↓reduceIte, hQ_diff τ s hτ.1.le hs.1.le]; ring]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun s ↦ f (t - Real.toNNReal s) (ω (Real.toNNReal s)) * Real.exp (-∫ r in τ..s, q r))
      τ (a := 0) (b := ((t - Real.toNNReal τ : ℝ≥0) : ℝ))
    rw [zero_add, show ((t - Real.toNNReal τ : ℝ≥0) : ℝ) + τ = (t : ℝ) by
      rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hτ.2), Real.coe_toNNReal τ hτ.1.le,
        sub_add_cancel]] at hcomp
    rw [← hcomp]; dsimp only [linearSrcPayoff]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun η hη ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_nonneg _), mem_Ioc] at hη
    have hsh := shift_intervalIntegral_linearPot c ω (Real.toNNReal τ) t hη.1.le
    rw [Real.coe_toNNReal τ hτ.1.le] at hsh
    have htoNN : Real.toNNReal (η + τ) = Real.toNNReal τ + Real.toNNReal η := by
      rw [Real.toNNReal_add hη.1.le hτ.1.le, add_comm]
    rw [htoNN, tsub_add_eq_tsub_tsub, add_comm (Real.toNNReal τ), ← pathShift_apply, hsh]
  have hsrc_diff : (∫ s in Ioc (0 : ℝ) (t : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s))) -
      linearSrcPayoff c f t t ω = ∫ τ in Ioc (0 : ℝ) (t : ℝ), q τ *
        linearSrcPayoff c f (t - Real.toNNReal τ) (t - Real.toNNReal τ)
          (pathShift (Real.toNNReal τ) ω) := by
    have : IsFiniteMeasure (μ_t.prod μ_t) := inferInstance
    rw [show linearSrcPayoff c f t t ω = ∫ s in (0 : ℝ)..(t : ℝ), f (t - Real.toNNReal s)
        (ω (Real.toNNReal s)) * Real.exp (-∫ r in (0 : ℝ)..s, q r) from rfl,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
      ← intervalIntegral.integral_sub
        (intervalIntegrable_of_meas_bdd (measurable_timeEval hf_meas t ω)
          (fun _ ↦ hf_bdd _ (tsub_le_self.trans ht) _) 0 (t : ℝ))
        (intervalIntegrable_linearSrcIntegrand hc_meas hf_meas hc_bdd hf_bdd ht ω le_rfl
          (NNReal.coe_nonneg t) (NNReal.coe_le_coe.mpr ht)),
      intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
      show (∫ s in Ioc (0 : ℝ) (t : ℝ), _) = ∫ s, (∫ τ, Φ (s, τ) ∂μ_t) ∂μ_t from
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hLHS_s s hs]; ring,
      integral_integral_swap (integrable_of_meas_bdd hΦ_meas hΦ_bdd),
      setIntegral_congr_fun measurableSet_Ioc hRHS_τ]
  have : IsFiniteMeasure μ_t := inferInstance
  have hτ_m : Measurable (fun τ : ℝ ↦ Real.toNNReal τ) := measurable_real_toNNReal
  have hk1_int : Integrable (fun τ ↦ q τ *
      (u 0 (pathShift (Real.toNNReal τ) ω (t - Real.toNNReal τ)) * Real.exp
        (-∫ ξ in (0 : ℝ)..((t - Real.toNNReal τ : ℝ≥0) : ℝ),
          c (t - Real.toNNReal τ - Real.toNNReal ξ)
            (pathShift (Real.toNNReal τ) ω (Real.toNNReal ξ))))) μ_t :=
    integrable_of_meas_bdd ((measurable_timeEval hc_meas t ω).mul
      ((measurable_linearTermPayoff_uncurry (u := fun _ y ↦ u 0 y) hc_meas
        (hu₀_meas.comp measurable_snd)).comp
        (((measurable_const.sub hτ_m).prodMk (measurable_const.sub hτ_m)).prodMk
          (measurable_uncurry_pathShift.comp (hτ_m.prodMk measurable_const))))) fun _ ↦ by
      rw [abs_mul]; exact mul_le_mul (hc_bdd _ (tsub_le_self.trans ht) _)
        (abs_linearTermPayoff_le (u := fun _ y ↦ u 0 y) hc_bdd (fun _ _ y ↦ hu₀_bdd y) le_rfl
          (tsub_le_self.trans ht) _) (abs_nonneg _) hMc
  have hk2_int : Integrable (fun τ ↦ q τ * linearSrcPayoff c f (t - Real.toNNReal τ)
      (t - Real.toNNReal τ) (pathShift (Real.toNNReal τ) ω)) μ_t :=
    integrable_of_meas_bdd ((measurable_timeEval hc_meas t ω).mul
      ((measurable_linearSrcPayoff_uncurry hc_meas hf_meas).comp
        (((measurable_const.sub hτ_m).prodMk (measurable_const.sub hτ_m)).prodMk
          (measurable_uncurry_pathShift.comp (hτ_m.prodMk measurable_const))))) fun _ ↦ by
      rw [abs_mul]; exact mul_le_mul (hc_bdd _ (tsub_le_self.trans ht) _)
        (abs_linearSrcPayoff_le hc_bdd hf_bdd le_rfl (tsub_le_self.trans ht) _) (abs_nonneg _) hMc
  have hsum_k := (integral_add hk1_int hk2_int).symm.trans
    (setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ (mul_add (q τ) _ _).symm)
  dsimp only [linearPayoffZero, μ_t, q] at hterm_ftc hsrc_diff hsum_k ⊢; linarith

/-- **Unstopped Linear Feynman–Kac Duhamel Identity**: on a Borel space `S` equipped with a Markov
path law family `P`, for jointly Borel measurable `c, f : ℝ≥0 → S → ℝ` bounded on `[0, T] × S` and
Borel measurable initial profile `u 0 : S → ℝ` bounded on `S`, the unstopped linear Feynman–Kac
functional `F r y := linearStoppedFeynmanKac P c f u r (fun _ ↦ r) y` satisfies the mild Duhamel
equation on `[0, T] × S`. -/
theorem linearStoppedFeynmanKac_const_eq_duhamel
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {c f u : ℝ≥0 → S → ℝ}
    (hc_meas : Measurable (Function.uncurry c)) (hf_meas : Measurable (Function.uncurry f))
    (hu₀_meas : Measurable (u 0)) {T : ℝ≥0} {Mc Mf Mu : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf)
    (hu₀_bdd : ∀ y, |u 0 y| ≤ Mu) {t : ℝ≥0} (ht : t ≤ T) (x : S) :
    linearStoppedFeynmanKac P c f u t (fun _ ↦ t) x = (∫ ω, u 0 (ω t) ∂P x) +
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, (f (t - Real.toNNReal s) (ω (Real.toNNReal s)) -
        c (t - Real.toNNReal s) (ω (Real.toNNReal s)) * linearStoppedFeynmanKac P c f u
          (t - Real.toNNReal s) (fun _ ↦ t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x := by
  have := hP.isProbabilityMeasure x
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hc_bdd 0 zero_le x)
  let Bpay : ℝ := (Mu + (T : ℝ) * Mf) * Real.exp (Mc * (T : ℝ))
  have hHpay_meas := measurable_linearPayoffZero hc_meas hf_meas hu₀_meas
  have hHpay_bdd : ∀ r ≤ T, ∀ ω, |linearPayoffZero c f (u 0) (r, ω)| ≤ Bpay := fun r hr ω ↦
    abs_linearPayoffZero_le hc_bdd hf_bdd hu₀_bdd hr ω
  obtain ⟨hF_prod, hF_ω, _⟩ := integrable_time_slice hP f hf_meas hf_bdd ht x
  let K : ℝ × C(ℝ≥0, S) → ℝ := fun p ↦ c (t - Real.toNNReal p.1) (p.2 (Real.toNNReal p.1)) *
    linearPayoffZero c f (u 0) (t - Real.toNNReal p.1, pathShift (Real.toNNReal p.1) p.2)
  have hτ' : Measurable (fun p : ℝ × C(ℝ≥0, S) ↦ Real.toNNReal p.1) :=
    measurable_real_toNNReal.comp measurable_fst
  have hK_int : Integrable K ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (P x)) := by
    have : IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (P x)) := inferInstance
    exact integrable_of_meas_bdd ((hc_meas.comp ((measurable_const.sub hτ').prodMk
      ((continuous_eval.comp continuous_swap).measurable.comp (hτ'.prodMk measurable_snd)))).mul
      (hHpay_meas.comp ((measurable_const.sub hτ').prodMk
        (measurable_uncurry_pathShift.comp (hτ'.prodMk measurable_snd))))) fun p ↦ by
      dsimp only [K]; rw [abs_mul]
      exact mul_le_mul (hc_bdd _ (tsub_le_self.trans ht) _) (hHpay_bdd _ (tsub_le_self.trans ht) _)
        (abs_nonneg _) hMc
  have hu₀_int : Integrable (fun ω : C(ℝ≥0, S) ↦ u 0 (ω t)) (P x) :=
    integrable_of_meas_bdd (hu₀_meas.comp (ContinuousMap.measurable_eval t)) fun ω ↦ hu₀_bdd (ω t)
  have hF_r := hF_prod.integral_prod_right; have hK_r := hK_int.integral_prod_right
  rw [linearStoppedFeynmanKac_const_self]
  change (∫ ω, linearPayoffZero c f (u 0) (t, ω) ∂P x) = _
  rw [show (fun ω : C(ℝ≥0, S) ↦ linearPayoffZero c f (u 0) (t, ω)) = fun ω ↦ (u 0 (ω t) +
      ∫ s in Ioc (0 : ℝ) (t : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s))) -
      ∫ τ in Ioc (0 : ℝ) (t : ℝ), K (τ, ω) from
      funext (pathwise_linearPayoff_duhamel hc_meas hf_meas hu₀_meas hc_bdd hf_bdd hu₀_bdd ht),
    (integral_sub (hu₀_int.add hF_r) hK_r : (∫ ω, ((u 0 (ω t) + ∫ s in Ioc (0 : ℝ) (t : ℝ),
      f (t - Real.toNNReal s) (ω (Real.toNNReal s))) - ∫ τ in Ioc (0 : ℝ) (t : ℝ),
      K (τ, ω)) ∂P x) = _), (integral_add hu₀_int hF_r : (∫ ω, (u 0 (ω t) + ∫ s in Ioc (0 : ℝ)
      (t : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) = _),
    ← integral_integral_swap (f := fun s (ω : C(ℝ≥0, S)) ↦
      f (t - Real.toNNReal s) (ω (Real.toNNReal s))) hF_prod,
    ← integral_integral_swap (f := fun τ ω ↦ K (τ, ω)) hK_int]
  obtain ⟨hcFK_prod, hcFK_ω, _⟩ := integrable_time_slice hP
    (fun r y ↦ c r y * linearStoppedFeynmanKac P c f u r (fun _ ↦ r) y)
    (hc_meas.mul (measurable_linearStoppedFeynmanKac_const hP hc_meas hf_meas hu₀_meas))
    (Mg := Mc * Bpay) (fun r hr y ↦ by
      rw [abs_mul]; exact mul_le_mul (hc_bdd r hr y)
        (abs_linearStoppedFeynmanKac_const_le hP hc_bdd hf_bdd hu₀_bdd hr y) (abs_nonneg _) hMc)
    ht x
  rw [show (∫ τ in Ioc (0 : ℝ) (t : ℝ), ∫ ω, K (τ, ω) ∂P x) = ∫ s in Ioc (0 : ℝ) (t : ℝ),
      ∫ ω, c (t - Real.toNNReal s) (ω (Real.toNNReal s)) * linearStoppedFeynmanKac P c f u
        (t - Real.toNNReal s) (fun _ ↦ t - Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x from by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      let s' : ℝ≥0 := Real.toNNReal s
      have hG_m : Measurable (fun γ : C(ℝ≥0, S) ↦ c (t - s') (γ s')) :=
        (hc_meas.comp (measurable_prodMk_left (m := inferInstance))).comp
          (ContinuousMap.measurable_eval s')
      have hH_m : Measurable (fun ω' ↦ linearPayoffZero c f (u 0) (t - s', ω')) :=
        hHpay_meas.comp (measurable_prodMk_left (m := inferInstance))
      rw [show (fun ω ↦ K (s, ω)) = fun ω ↦ (fun γ : C(ℝ≥0, S) ↦ c (t - s') (γ s'))
          (pathStop s' ω) * (fun ω' ↦ linearPayoffZero c f (u 0) (t - s', ω')) (pathShift s' ω) by
        ext ω; simp [K, s'], hP.markov_integral s' x hG_m hH_m
        (fun _ ↦ hc_bdd _ (tsub_le_self.trans ht) _) (hHpay_bdd _ (tsub_le_self.trans ht))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [pathStop_apply, min_self, linearStoppedFeynmanKac_const_self]; rfl,
    add_sub_assoc, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]; congr 1
  exact (integral_sub hF_prod.integral_prod_left hcFK_prod.integral_prod_left).symm.trans
    (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (integral_sub (hF_ω s) (hcFK_ω s)).symm)

/-- **Unstopped Linear Mild-to-Feynman–Kac Theorem**: if `c, f, w : ℝ≥0 → S → ℝ` are jointly Borel
measurable, bounded on `[0, T] × S`, and `w` satisfies the linear mild Duhamel equation on
`[0, T] × S`, then `w t x = linearStoppedFeynmanKac P c f w t (fun _ ↦ t) x` for all `t ≤ T` and
`x : S`. -/
theorem eq_linearStoppedFeynmanKac_const_of_mild
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {c f w : ℝ≥0 → S → ℝ}
    (hc_meas : Measurable (Function.uncurry c)) (hf_meas : Measurable (Function.uncurry f))
    (hw_meas : Measurable (Function.uncurry w)) {T : ℝ≥0} {Mc Mf Mw : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf)
    (hw_bdd : ∀ s ≤ T, ∀ y, |w s y| ≤ Mw)
    (hmild : ∀ t ≤ T, ∀ x, w t x = (∫ ω, w 0 (ω t) ∂P x) +
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, (f (t - Real.toNNReal s) (ω (Real.toNNReal s)) -
        c (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          w (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x)
    {t : ℝ≥0} (ht : t ≤ T) (x : S) :
    w t x = linearStoppedFeynmanKac P c f w t (fun _ ↦ t) x := by
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hc_bdd 0 zero_le x)
  have hw₀_meas : Measurable (w 0) := hw_meas.comp (measurable_prodMk_left (m := inferInstance))
  let F : ℝ≥0 → S → ℝ := fun r y ↦ linearStoppedFeynmanKac P c f w r (fun _ ↦ r) y
  have hF_meas := measurable_linearStoppedFeynmanKac_const hP hc_meas hf_meas hw₀_meas
  let Bpay : ℝ := (Mw + (T : ℝ) * Mf) * Real.exp (Mc * (T : ℝ))
  have hF_bdd : ∀ r ≤ T, ∀ y, |F r y| ≤ Bpay := fun r hr y ↦
    abs_linearStoppedFeynmanKac_const_le hP hc_bdd hf_bdd (hw_bdd 0 zero_le) hr y
  let δ : ℝ≥0 → S → ℝ := fun r y ↦ F r y - w r y; let C : ℝ := Bpay + Mw
  have hδ_bdd : ∀ r ≤ T, ∀ y, |δ r y| ≤ C := fun r hr y ↦
    (abs_sub _ _).trans (add_le_add (hF_bdd r hr y) (hw_bdd r hr y))
  let L : ℝ := 2 * Mc + 1; have hL_pos : 0 < L := by positivity
  let Sset : Set ℝ :=
    Set.range (fun p : Set.Iic T × S ↦ Real.exp (-L * (p.1.1 : ℝ)) * |δ p.1.1 p.2|)
  have hS_bdd : BddAbove Sset := ⟨C, by
    rintro _ ⟨⟨⟨r, hr⟩, y⟩, rfl⟩
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg r]))).trans (hδ_bdd r hr y)⟩
  let D : ℝ := sSup Sset
  have hD_nn : 0 ≤ D := (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)).trans
    (le_csSup hS_bdd ⟨(⟨T, le_rfl⟩, x), rfl⟩)
  have hδ_le_D : ∀ r ≤ T, ∀ z, |δ r z| ≤ Real.exp (L * (r : ℝ)) * D := fun r hr z ↦ by
    calc |δ r z| = Real.exp (L * (r : ℝ)) * (Real.exp (-L * (r : ℝ)) * |δ r z|) := by
          rw [← mul_assoc, ← Real.exp_add, show L * (r : ℝ) + -L * (r : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (L * (r : ℝ)) * D :=
          mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨(⟨r, hr⟩, z), rfl⟩) (Real.exp_nonneg _)
  have hD_contr : D ≤ (1 / 2 : ℝ) * D := by
    refine csSup_le ⟨_, ⟨(⟨T, le_rfl⟩, x), rfl⟩⟩ ?_
    rintro _ ⟨⟨⟨r, hr⟩, y⟩, rfl⟩; have := hP.isProbabilityMeasure y
    have h1 := linearStoppedFeynmanKac_const_eq_duhamel hP hc_meas hf_meas hw₀_meas hc_bdd hf_bdd
      (hw_bdd 0 zero_le) hr y
    have h2 := hmild r hr y
    obtain ⟨_, hF_ω, hF_ii⟩ := integrable_time_slice hP (fun q z ↦ f q z - c q z * F q z)
      (hf_meas.sub (hc_meas.mul hF_meas)) (Mg := Mf + Mc * Bpay)
      (fun q hq z ↦ (abs_sub _ _).trans (add_le_add (hf_bdd q hq z)
        ((abs_mul _ _).trans_le (mul_le_mul (hc_bdd q hq z) (hF_bdd q hq z) (abs_nonneg _) hMc))))
      hr y
    obtain ⟨_, hw_ω, hw_ii⟩ := integrable_time_slice hP (fun q z ↦ f q z - c q z * w q z)
      (hf_meas.sub (hc_meas.mul hw_meas)) (Mg := Mf + Mc * Mw)
      (fun q hq z ↦ (abs_sub _ _).trans (add_le_add (hf_bdd q hq z)
        ((abs_mul _ _).trans_le (mul_le_mul (hc_bdd q hq z) (hw_bdd q hq z) (abs_nonneg _) hMc))))
      hr y
    obtain ⟨_, _, hδ_ii⟩ := integrable_time_slice hP (fun q z ↦ -c q z * δ q z)
      (hc_meas.neg.mul (hF_meas.sub hw_meas)) (Mg := Mc * C) (fun q hq z ↦ by
        rw [abs_mul, abs_neg]; exact mul_le_mul (hc_bdd q hq z) (hδ_bdd q hq z) (abs_nonneg _) hMc)
      hr y
    have hrel : δ r y = ∫ s in (0 : ℝ)..(r : ℝ), ∫ ω,
        (-c (r - Real.toNNReal s) (ω (Real.toNNReal s)) *
          δ (r - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y := by
      have hdiff : δ r y = (∫ s in (0 : ℝ)..(r : ℝ), ∫ ω, (f (r - Real.toNNReal s)
            (ω (Real.toNNReal s)) - c (r - Real.toNNReal s) (ω (Real.toNNReal s)) *
              F (r - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y) -
          ∫ s in (0 : ℝ)..(r : ℝ), ∫ ω, (f (r - Real.toNNReal s) (ω (Real.toNNReal s)) -
            c (r - Real.toNNReal s) (ω (Real.toNNReal s)) *
              w (r - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y := by
        dsimp only [δ, F] at h1 ⊢; linarith
      rw [hdiff, ← intervalIntegral.integral_sub hF_ii hw_ii]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ ?_)
      rw [← integral_sub (hF_ω s) (hw_ω s)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [δ]; ring)
    have hint_le : |δ r y| ≤ (Mc * D) * ((Real.exp (L * (r : ℝ)) - 1) / L) := by
      rw [← integral_exp_linear_sub L (r : ℝ) hL_pos.ne', hrel,
        ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_nonneg r)).trans
        (intervalIntegral.integral_mono_on (NNReal.coe_nonneg r) hδ_ii.norm
          (Continuous.intervalIntegrable (by fun_prop) 0 (r : ℝ)) fun s ⟨hs0, hsr⟩ ↦ ?_)
      refine (norm_integral_le_of_norm_le_const (C := Mc * D * Real.exp (L * ((r : ℝ) - s)))
        (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      have hδ_b := hδ_le_D (r - Real.toNNReal s) (tsub_le_self.trans hr) (ω (Real.toNNReal s))
      rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hsr), Real.coe_toNNReal s hs0] at hδ_b
      exact (mul_le_mul (hc_bdd _ (tsub_le_self.trans hr) _) hδ_b (abs_nonneg _) hMc).trans_eq
        (by ring)
    have he_sub : Real.exp (-L * (r : ℝ)) * ((Real.exp (L * (r : ℝ)) - 1) / L) ≤ 1 / L := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hL_pos, mul_sub, ← Real.exp_add, mul_one,
        neg_mul, neg_add_cancel, Real.exp_zero]; linarith [Real.exp_pos (-(L * (r : ℝ)))]
    calc Real.exp (-L * (r : ℝ)) * |δ r y|
        ≤ Mc * D * (Real.exp (-L * (r : ℝ)) * ((Real.exp (L * (r : ℝ)) - 1) / L)) :=
          (mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg _)).trans_eq (by ring)
      _ ≤ (Mc / L) * D := (mul_le_mul_of_nonneg_left he_sub (by positivity)).trans_eq (by ring)
      _ ≤ (1 / 2 : ℝ) * D := mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ hL_pos (by norm_num)).mpr (by dsimp only [L]; linarith)) hD_nn
  have h0 := hδ_le_D t ht x; rw [show D = 0 by linarith, mul_zero] at h0
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h0)).symm

/-- **Stopped Linear Feynman–Kac Disintegration**: under the same mild hypotheses on `[0, T] × S`,
for any `t ≤ T` and any extended-time functional `τ : C(ℝ≥0, S) → ℝ≥0∞` such that `P` satisfies
`HasStrongMarkovAt` at `clampedStopTime t τ`, `w t x` equals the stopped linear Feynman–Kac
integral `linearStoppedFeynmanKac P c f w t (clampedStopTime t τ) x`. -/
theorem eq_linearStoppedFeynmanKac_clampedStopTime_of_mild
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {c f w : ℝ≥0 → S → ℝ}
    (hc_meas : Measurable (Function.uncurry c)) (hf_meas : Measurable (Function.uncurry f))
    (hw_meas : Measurable (Function.uncurry w)) {T : ℝ≥0} {Mc Mf Mw : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf)
    (hw_bdd : ∀ s ≤ T, ∀ y, |w s y| ≤ Mw)
    (hmild : ∀ t ≤ T, ∀ x, w t x = (∫ ω, w 0 (ω t) ∂P x) +
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, (f (t - Real.toNNReal s) (ω (Real.toNNReal s)) -
        c (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          w (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x)
    {t : ℝ≥0} (ht : t ≤ T) {τ : C(ℝ≥0, S) → ℝ≥0∞}
    (hSM : HasStrongMarkovAt P (clampedStopTime t τ)) (x : S) :
    w t x = linearStoppedFeynmanKac P c f w t (clampedStopTime t τ) x := by
  have := hP.isProbabilityMeasure x
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hc_bdd 0 zero_le x)
  have hw₀_meas : Measurable (w 0) := hw_meas.comp (measurable_prodMk_left (m := inferInstance))
  let σ := clampedStopTime t τ
  have hσ_meas : Measurable σ := hSM.measurable; have hσ_le : ∀ ω, σ ω ≤ t := clampedStopTime_le t τ
  let G : ℝ≥0 × C(ℝ≥0, S) → ℝ := fun p ↦ Real.exp (-∫ r in (0 : ℝ)..((min p.1 t : ℝ≥0) : ℝ),
    c (t - Real.toNNReal r) (p.2 (Real.toNNReal r)))
  let H : ℝ≥0 × C(ℝ≥0, S) → ℝ := fun p ↦ linearPayoffZero c f (w 0) (t - p.1, p.2)
  have hG_meas : Measurable G := by
    rw [show G = fun p : ℝ≥0 × C(ℝ≥0, S) ↦ Real.exp (-∫ r in (0 : ℝ)..
        max ((min p.1 t : ℝ≥0) : ℝ) 0, c (t - Real.toNNReal r) (p.2 (Real.toNNReal r))) from by
      ext p; dsimp only [G]; rw [max_eq_left (NNReal.coe_nonneg _)]]
    exact Real.continuous_exp.measurable.comp
      (((measurable_linearPotIntegral hc_meas).comp ((measurable_const.prodMk measurable_snd).prodMk
        (NNReal.continuous_coe.measurable.comp (measurable_fst.min measurable_const)))).neg)
  have hH_meas : Measurable H := (measurable_linearPayoffZero hc_meas hf_meas hw₀_meas).comp
    ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hG_bdd : ∀ p, |G p| ≤ Real.exp (Mc * (T : ℝ)) := fun ⟨s, ω⟩ ↦ by
    dsimp only [G]; rw [abs_of_pos (Real.exp_pos _)]
    have hpot := abs_intervalIntegral_linearPot_le hc_bdd ht ω (NNReal.coe_nonneg (min s t))
    rw [sub_zero] at hpot; exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hpot.trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ((min_le_right s t).trans ht)) hMc)))
  have hH_bdd : ∀ p, |H p| ≤ (Mw + (T : ℝ) * Mf) * Real.exp (Mc * (T : ℝ)) := fun ⟨_, ω⟩ ↦
    abs_linearPayoffZero_le hc_bdd hf_bdd (hw_bdd 0 zero_le) (tsub_le_self.trans ht) ω
  have hG_stop : ∀ ω : C(ℝ≥0, S), G (σ ω, pathStop (σ ω) ω) =
      Real.exp (-∫ r in (0 : ℝ)..(σ ω : ℝ), c (t - Real.toNNReal r) (ω (Real.toNNReal r))) := by
    intro ω; dsimp only [G]; rw [min_eq_left (hσ_le ω)]; congr 2
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_nonneg _), mem_Ioc] at hr
    simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  have hpath_split : ∀ ω : C(ℝ≥0, S), linearPayoffZero c f (w 0) (t, ω) =
      G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω) + linearSrcPayoff c f t (σ ω) ω := by
    intro ω; have hle := hσ_le ω
    have hq_int : ∀ a b, IntervalIntegrable
        (fun r ↦ c (t - Real.toNNReal r) (ω (Real.toNNReal r))) volume a b :=
      intervalIntegrable_of_meas_bdd (measurable_timeEval hc_meas t ω)
        fun _ ↦ hc_bdd _ (tsub_le_self.trans ht) _
    have hend : ((t - σ ω : ℝ≥0) : ℝ) + (σ ω : ℝ) = (t : ℝ) := by
      rw [NNReal.coe_sub hle, sub_add_cancel]
    have hterm_eq : w 0 (ω t) * Real.exp (-∫ r in (0 : ℝ)..(t : ℝ),
          c (t - Real.toNNReal r) (ω (Real.toNNReal r))) =
        G (σ ω, pathStop (σ ω) ω) * (w 0 (pathShift (σ ω) ω (t - σ ω)) *
          Real.exp (-∫ ξ in (0 : ℝ)..((t - σ ω : ℝ≥0) : ℝ),
            c (t - σ ω - Real.toNNReal ξ) (pathShift (σ ω) ω (Real.toNNReal ξ)))) := by
      have hsh := shift_intervalIntegral_linearPot c ω (σ ω) t (NNReal.coe_nonneg (t - σ ω))
      rw [hend] at hsh
      rw [hG_stop ω, pathShift_apply, tsub_add_cancel_of_le hle, ← hsh,
        ← intervalIntegral.integral_add_adjacent_intervals (hq_int 0 (σ ω : ℝ))
          (hq_int (σ ω : ℝ) (t : ℝ)), neg_add, Real.exp_add]; ring
    have hsrc_split := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_linearSrcIntegrand hc_meas hf_meas hc_bdd hf_bdd ht ω le_rfl
        (NNReal.coe_nonneg (σ ω)) (NNReal.coe_le_coe.mpr (hle.trans ht)))
      (intervalIntegrable_linearSrcIntegrand hc_meas hf_meas hc_bdd hf_bdd ht ω
        (NNReal.coe_nonneg (σ ω)) (NNReal.coe_le_coe.mpr hle) (NNReal.coe_le_coe.mpr ht))
    have hsrc_post : (∫ s in (σ ω : ℝ)..(t : ℝ), f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))) =
        G (σ ω, pathStop (σ ω) ω) *
          linearSrcPayoff c f (t - σ ω) (t - σ ω) (pathShift (σ ω) ω) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun s ↦ f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r))))
        (σ ω : ℝ) (a := 0) (b := ((t - σ ω : ℝ≥0) : ℝ))
      rw [zero_add, hend] at hcomp; rw [← hcomp, hG_stop ω]
      dsimp only [linearSrcPayoff]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun η hη ↦ ?_)
      rw [uIoc_of_le (NNReal.coe_nonneg _), mem_Ioc] at hη
      have htoNN : Real.toNNReal (η + (σ ω : ℝ)) = σ ω + Real.toNNReal η := by
        rw [Real.toNNReal_add hη.1.le (NNReal.coe_nonneg (σ ω)), Real.toNNReal_coe, add_comm]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hq_int 0 (σ ω : ℝ))
        (hq_int (σ ω : ℝ) (η + (σ ω : ℝ))),
        shift_intervalIntegral_linearPot c ω (σ ω) t hη.1.le, htoNN, tsub_add_eq_tsub_tsub,
        add_comm (σ ω), ← pathShift_apply, neg_add, Real.exp_add]; ring
    dsimp only [H, linearPayoffZero, linearSrcPayoff] at hsrc_post ⊢; linarith
  have hGH_int : Integrable (fun ω ↦ G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω))
      (P x) := integrable_of_meas_bdd ((hG_meas.comp (hσ_meas.prodMk
      (measurable_uncurry_pathStop.comp (hσ_meas.prodMk measurable_id)))).mul
      (hH_meas.comp (hσ_meas.prodMk
        (measurable_uncurry_pathShift.comp (hσ_meas.prodMk measurable_id))))) fun _ ↦ by
    rw [abs_mul]; exact mul_le_mul (hG_bdd _) (hH_bdd _) (abs_nonneg _) (Real.exp_nonneg _)
  have hpre_int : Integrable (fun ω ↦ linearSrcPayoff c f t (σ ω) ω) (P x) :=
    integrable_of_meas_bdd ((measurable_linearSrcPayoff_uncurry hc_meas hf_meas).comp
      ((measurable_const.prodMk hσ_meas).prodMk measurable_id))
      fun ω ↦ abs_linearSrcPayoff_le hc_bdd hf_bdd (hσ_le ω) ht ω
  have hterm_int : Integrable (fun ω ↦ linearTermPayoff c w t (σ ω) ω) (P x) :=
    integrable_of_meas_bdd ((measurable_linearTermPayoff_uncurry hc_meas hw_meas).comp
      ((measurable_const.prodMk hσ_meas).prodMk measurable_id))
      fun ω ↦ abs_linearTermPayoff_le hc_bdd hw_bdd (hσ_le ω) ht ω
  rw [eq_linearStoppedFeynmanKac_const_of_mild hP hc_meas hf_meas hw_meas hc_bdd hf_bdd hw_bdd
    hmild ht x, linearStoppedFeynmanKac_const_self]
  change (∫ ω, linearPayoffZero c f (w 0) (t, ω) ∂P x) = _
  simp_rw [hpath_split]
  rw [integral_add hGH_int hpre_int, hSM.markov_integral x hG_meas hH_meas hG_bdd hH_bdd,
    show (fun ω : C(ℝ≥0, S) ↦ G (σ ω, pathStop (σ ω) ω) * ∫ ω', H (σ ω, ω') ∂P (ω (σ ω))) =
      fun ω ↦ linearTermPayoff c w t (σ ω) ω from by
      ext ω
      have hH_w : (∫ ω', H (σ ω, ω') ∂P (ω (σ ω))) = w (t - σ ω) (ω (σ ω)) := by
        rw [eq_linearStoppedFeynmanKac_const_of_mild hP hc_meas hf_meas hw_meas hc_bdd hf_bdd hw_bdd
          hmild (tsub_le_self.trans ht) (ω (σ ω)), linearStoppedFeynmanKac_const_self]; rfl
      rw [hH_w, hG_stop ω, mul_comm]; rfl,
    ← integral_add hterm_int hpre_int, linearStoppedFeynmanKac_apply]; rfl

/-- Deterministic intermediate-time (`s ≤ t ≤ T`) dynamic-programming specialization of
`eq_linearStoppedFeynmanKac_clampedStopTime_of_mild`. -/
theorem eq_linearStoppedFeynmanKac_intermediate_of_mild
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {c f w : ℝ≥0 → S → ℝ}
    (hc_meas : Measurable (Function.uncurry c)) (hf_meas : Measurable (Function.uncurry f))
    (hw_meas : Measurable (Function.uncurry w)) {T : ℝ≥0} {Mc Mf Mw : ℝ}
    (hc_bdd : ∀ s ≤ T, ∀ y, |c s y| ≤ Mc) (hf_bdd : ∀ s ≤ T, ∀ y, |f s y| ≤ Mf)
    (hw_bdd : ∀ s ≤ T, ∀ y, |w s y| ≤ Mw)
    (hmild : ∀ t ≤ T, ∀ x, w t x = (∫ ω, w 0 (ω t) ∂P x) +
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, (f (t - Real.toNNReal s) (ω (Real.toNNReal s)) -
        c (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          w (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (x : S) :
    w t x = linearStoppedFeynmanKac P c f w t (fun _ ↦ s) x := by
  have hcl : clampedStopTime (S := S) t (fun _ ↦ (s : ℝ≥0∞)) = fun _ ↦ s :=
    funext (clampedStopTime_const_of_le hst)
  have hres := eq_linearStoppedFeynmanKac_clampedStopTime_of_mild hP hc_meas hf_meas hw_meas
    hc_bdd hf_bdd hw_bdd hmild ht (hcl ▸ hP.hasStrongMarkovAt_const s) x
  rwa [hcl] at hres

end LinearVariationOfConstants

/-! ### 2. Smooth compactly supported radial quadratic blow-up barrier on `ℝ^d` -/

section RadialQuadraticBarrier

/-- One-dimensional `C²` quintic transition cutoff equal to `1` on `(-∞, 0]`, equal to
`(1 - ξ)³ (1 + 3 ξ + 6 ξ²) = 1 - 10 ξ³ + 15 ξ⁴ - 6 ξ⁵` on `(0, 1)`, and equal to `0` on
`[1, ∞)`. -/
def quinticCutoff (ξ : ℝ) : ℝ :=
  if ξ ≤ 0 then 1 else if ξ < 1 then (1 - ξ) ^ 3 * (1 + 3 * ξ + 6 * ξ ^ 2) else 0

/-- Definitional unfolding of `ProbabilityTheory.quinticCutoff`. -/
theorem quinticCutoff_def : quinticCutoff = fun ξ : ℝ ↦
    if ξ ≤ 0 then 1 else if ξ < 1 then (1 - ξ) ^ 3 * (1 + 3 * ξ + 6 * ξ ^ 2) else 0 := by
  ext ξ; rfl

/-- On `(-∞, 0]`, `quinticCutoff ξ = 1`. -/
theorem quinticCutoff_of_nonpos {ξ : ℝ} (hξ : ξ ≤ 0) : quinticCutoff ξ = 1 := by
  simp [quinticCutoff_def, hξ]

/-- On `[1, ∞)`, `quinticCutoff ξ = 0`. -/
theorem quinticCutoff_of_one_le {ξ : ℝ} (hξ : 1 ≤ ξ) : quinticCutoff ξ = 0 := by
  simp [quinticCutoff_def, not_le.mpr (zero_lt_one.trans_le hξ), not_lt.mpr hξ]

/-- On `[0, 1]`, `quinticCutoff ξ = (1 - ξ) ^ 3 * (1 + 3 * ξ + 6 * ξ ^ 2)`. -/
theorem quinticCutoff_of_mem_Icc {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    quinticCutoff ξ = (1 - ξ) ^ 3 * (1 + 3 * ξ + 6 * ξ ^ 2) := by
  rw [quinticCutoff_def]; dsimp only; split_ifs with hle0 hlt1
  · rw [le_antisymm hle0 h0]; norm_num
  · rfl
  · rw [le_antisymm h1 (not_lt.mp hlt1)]; norm_num

@[simp, grind =] theorem quinticCutoff_zero : quinticCutoff 0 = 1 := quinticCutoff_of_nonpos le_rfl

@[simp, grind =] theorem quinticCutoff_one : quinticCutoff 1 = 0 := quinticCutoff_of_one_le le_rfl

/-- `quinticCutoff` is nonnegative everywhere on `ℝ`. -/
theorem quinticCutoff_nonneg (ξ : ℝ) : 0 ≤ quinticCutoff ξ := by
  rw [quinticCutoff_def]; dsimp only; split_ifs with h0 h1
  · exact zero_le_one
  · have : 0 < ξ := not_le.mp h0; have : 0 ≤ 1 - ξ := by linarith
    positivity
  · exact le_rfl

/-- `quinticCutoff` is bounded above by `1` everywhere on `ℝ`. -/
theorem quinticCutoff_le_one (ξ : ℝ) : quinticCutoff ξ ≤ 1 := by
  rw [quinticCutoff_def]; dsimp only; split_ifs with h0 h1
  · exact le_rfl
  · have : 0 < ξ := not_le.mp h0
    linarith [show 1 - (1 - ξ) ^ 3 * (1 + 3 * ξ + 6 * ξ ^ 2) =
      ξ ^ 3 * (6 * (ξ - 5 / 4) ^ 2 + 5 / 8) by ring,
      show 0 ≤ ξ ^ 3 * (6 * (ξ - 5 / 4) ^ 2 + 5 / 8) by positivity]
  · exact zero_le_one

private lemma hasDerivAt_piecewise_unit {g g' : ℝ → ℝ} (hg_deriv : ∀ ξ : ℝ, HasDerivAt g (g' ξ) ξ)
    {c₀ c₁ : ℝ} (hg0 : g 0 = c₀) (hg1 : g 1 = c₁) (hg'0 : g' 0 = 0) (hg'1 : g' 1 = 0) :
    ∀ ξ : ℝ, HasDerivAt (fun x ↦ if x ≤ 0 then c₀ else if x < 1 then g x else c₁)
      (if ξ ≤ 0 then 0 else if ξ < 1 then g' ξ else 0) ξ := by
  let F : ℝ → ℝ := fun x ↦ if x ≤ 0 then c₀ else if x < 1 then g x else c₁
  have hF_Iic : ∀ x ∈ Iic (0 : ℝ), F x = c₀ := fun x hx ↦ by simp [F, mem_Iic.mp hx]
  have hF_Icc : ∀ x ∈ Icc (0 : ℝ) 1, F x = g x := fun x ⟨hx0, hx1⟩ ↦ by
    dsimp only [F]; split_ifs with hle0 hlt1
    · rw [le_antisymm hle0 hx0, hg0]
    · rfl
    · rw [le_antisymm hx1 (not_lt.mp hlt1), hg1]
  have hF_Ici : ∀ x ∈ Ici (1 : ℝ), F x = c₁ := fun x hx ↦ by
    simp [F, not_le.mpr (zero_lt_one.trans_le hx), not_lt.mpr hx]
  intro ξ; rcases lt_trichotomy ξ 0 with hlt0 | rfl | hgt0
  · simp only [hlt0.le, ↓reduceIte]
    exact (hasDerivAt_const ξ c₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun x hx ↦ hF_Iic x hx.le)
  · simp only [le_refl, ↓reduceIte]
    have hu := ((hasDerivWithinAt_const 0 (Iic 0) c₀).congr hF_Iic (hF_Iic 0 le_rfl)).union
      ((hg'0 ▸ (hg_deriv 0).hasDerivWithinAt (s := Icc 0 1)).congr hF_Icc
        (hF_Icc 0 ⟨le_rfl, zero_le_one⟩))
    rw [show Iic (0 : ℝ) ∪ Icc 0 1 = Iic 1 by ext x; simp] at hu
    exact hu.hasDerivAt (Iic_mem_nhds zero_lt_one)
  · rcases lt_trichotomy ξ 1 with hlt1 | rfl | hgt1
    · simp only [not_le.mpr hgt0, hlt1, ↓reduceIte]
      exact (hg_deriv ξ).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt0 hlt1) fun x hx ↦ hF_Icc x ⟨hx.1.le, hx.2.le⟩)
    · simp only [show ¬(1 : ℝ) ≤ 0 by norm_num, lt_self_iff_false, ↓reduceIte]
      have hu := ((hg'1 ▸ (hg_deriv 1).hasDerivWithinAt (s := Icc 0 1)).congr hF_Icc
        (hF_Icc 1 ⟨zero_le_one, le_rfl⟩)).union
          ((hasDerivWithinAt_const 1 (Ici 1) c₁).congr hF_Ici (hF_Ici 1 le_rfl))
      rw [show Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 by ext x; simp] at hu
      exact hu.hasDerivAt (Ici_mem_nhds zero_lt_one)
    · simp only [not_le.mpr hgt0, not_lt.mpr hgt1.le, ↓reduceIte]
      exact (hasDerivAt_const ξ c₁).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun x hx ↦ hF_Ici x hx.le)

/-- `quinticCutoff` is globally `C²` on `ℝ` (`ContDiff ℝ 2 quinticCutoff`). -/
theorem contDiff_quinticCutoff : ContDiff ℝ 2 quinticCutoff := by
  let d1 : ℝ → ℝ := fun ξ ↦ if ξ ≤ 0 then 0 else if ξ < 1 then -30 * ξ ^ 2 * (1 - ξ) ^ 2 else 0
  let d2 : ℝ → ℝ := fun ξ ↦
    if ξ ≤ 0 then 0 else if ξ < 1 then -60 * ξ * (1 - ξ) * (1 - 2 * ξ) else 0
  have hd1 : ∀ ξ : ℝ, HasDerivAt quinticCutoff (d1 ξ) ξ := by
    rw [quinticCutoff_def]
    refine hasDerivAt_piecewise_unit (g := fun ξ : ℝ ↦ (1 - ξ) ^ 3 * (1 + 3 * ξ + 6 * ξ ^ 2))
      (g' := fun ξ : ℝ ↦ -30 * ξ ^ 2 * (1 - ξ) ^ 2) (fun ξ ↦ ?_) (by ring) (by ring) (by ring)
      (by ring)
    rw [show (fun x : ℝ ↦ (1 - x) ^ 3 * (1 + 3 * x + 6 * x ^ 2)) =
      fun x : ℝ ↦ 1 - 10 * x ^ 3 + 15 * x ^ 4 - 6 * x ^ 5 by ext x; ring]
    convert (((hasDerivAt_const ξ (1 : ℝ)).sub ((hasDerivAt_pow 3 ξ).const_mul 10)).add
      ((hasDerivAt_pow 4 ξ).const_mul 15)).sub ((hasDerivAt_pow 5 ξ).const_mul 6) using 1; ring
  have hd2 : ∀ ξ : ℝ, HasDerivAt d1 (d2 ξ) ξ := by
    refine hasDerivAt_piecewise_unit (g := fun ξ : ℝ ↦ -30 * ξ ^ 2 * (1 - ξ) ^ 2)
      (g' := fun ξ : ℝ ↦ -60 * ξ * (1 - ξ) * (1 - 2 * ξ)) (fun ξ ↦ ?_) (by ring) (by ring)
      (by ring) (by ring)
    rw [show (fun x : ℝ ↦ -30 * x ^ 2 * (1 - x) ^ 2) =
      fun x : ℝ ↦ -30 * x ^ 2 + 60 * x ^ 3 - 30 * x ^ 4 by ext x; ring]
    convert (((hasDerivAt_pow 2 ξ).const_mul (-30)).add
      ((hasDerivAt_pow 3 ξ).const_mul 60)).sub ((hasDerivAt_pow 4 ξ).const_mul 30) using 1; ring
  have hcont2 : Continuous d2 := by
    rw [show d2 = fun x : ℝ ↦
        -60 * max 0 (min x 1) * (1 - max 0 (min x 1)) * (1 - 2 * max 0 (min x 1)) by
      ext x; dsimp only [d2]; split_ifs with h0 h1
      · rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0]; ring
      · rw [min_eq_left h1.le, max_eq_right (not_le.mp h0).le]
      · rw [min_eq_right (not_lt.mp h1), max_eq_right zero_le_one]; ring]; fun_prop
  change ContDiff ℝ (1 + 1) quinticCutoff; rw [contDiff_succ_iff_deriv]
  refine ⟨fun ξ ↦ (hd1 ξ).differentiableAt, by simp, ?_⟩
  rw [deriv_eq hd1, contDiff_one_iff_deriv]
  exact ⟨fun ξ ↦ (hd2 ξ).differentiableAt, (deriv_eq hd2).symm ▸ hcont2⟩

private lemma hasDerivAt_inv_pow_sub (n : ℕ) (C A B : ℝ) {s : ℝ} (hs : C - s ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ A / (C - u) ^ (n + 1) + B)
      (((n + 1 : ℕ) : ℝ) * A / (C - s) ^ (n + 2)) s := by
  have hsub : HasDerivAt (fun u : ℝ ↦ C - u) (-1) s := by
    convert (hasDerivAt_const s C).sub (hasDerivAt_id' s) using 1; ring
  convert (((hsub.pow (n + 1)).inv (pow_ne_zero (n + 1) hs)).const_mul A).add
    (hasDerivAt_const s B) using 1
  · ext u; simp only [Pi.add_apply, Pi.inv_apply, Pi.pow_apply, div_eq_mul_inv]
  · simp only [Pi.pow_apply, Nat.add_sub_cancel]; field_simp [hs]; ring

/-- **Smooth Compactly Supported Radial Quadratic Blow-Up Barrier on `ℝ^d`**: for any dimension
`d : ℕ`, branching parameters `β ≥ 0` and `α > 0`, center `x₀ : EuclideanSpace ℝ (Fin d)`, radius
`R > 0`, and boundary target height `M_target : ℝ`, there exist an inner radius `r₁ ∈ (0, R)` and a
nonnegative `C_c²(ℝ^d)` function `W` satisfying `W x₀ = 2 (d + 6) / (α R²) + β / α`,
`W ≥ M_target` on `frontier (Metric.ball x₀ r₁)`, `(1 / 2) Δ W + β W - α W² ≤ 0` throughout
`Metric.ball x₀ r₁`, and the mild Dynkin identity along `euclideanWienerPathLaw d`. -/
theorem exists_radial_quadratic_subsolution (d : ℕ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (M_target : ℝ) :
    ∃ r₁ ∈ Ioo (0 : ℝ) R, ∃ W : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 W ∧ HasCompactSupport W ∧ (∀ y, 0 ≤ W y) ∧
      W x₀ = 2 * ((d : ℝ) + 6) / (α * R ^ 2) + β / α ∧
      (∀ y ∈ frontier (Metric.ball x₀ r₁), M_target ≤ W y) ∧
      (∀ y ∈ Metric.ball x₀ r₁, (1 / 2 : ℝ) * Δ W y + β * W y - α * W y ^ 2 ≤ 0) ∧
      ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
        W x = (∫ ω, W (ω t) ∂euclideanWienerPathLaw d x) + ∫ s in (0 : ℝ)..(t : ℝ),
          ∫ ω, (-(1 / 2 : ℝ) * Δ W (ω (Real.toNNReal s))) ∂euclideanWienerPathLaw d x := by
  let A : ℝ := 2 * ((d : ℝ) + 6) * R ^ 2 / α; have hA_pos : 0 < A := by positivity
  let K : ℝ := max M_target 1; have hK_pos : 0 < K := lt_max_of_lt_right zero_lt_one
  let η : ℝ := min (R ^ 2 / 2) (Real.sqrt (A / K))
  have hη_pos : 0 < η := lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos hA_pos hK_pos))
  let s₁ : ℝ := R ^ 2 - η
  have hs₁_pos : 0 < s₁ := by
    dsimp only [s₁, η]; linarith [min_le_left (R ^ 2 / 2) (Real.sqrt (A / K)), sq_pos_of_pos hR]
  have hs₁_lt : s₁ < R ^ 2 := by dsimp only [s₁]; linarith
  let r₁ : ℝ := Real.sqrt s₁; have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hs₁_pos
  have hr₁_sq : r₁ ^ 2 = s₁ := Real.sq_sqrt hs₁_pos.le
  have hr₁_lt : r₁ < R := by nlinarith [hr₁_sq, hs₁_lt, hr₁_pos, hR]
  have hR_sub_r₁ : R ^ 2 - r₁ ^ 2 = η := by rw [hr₁_sq]; dsimp only [s₁]; ring
  have hM_le_bdry : M_target ≤ A / (R ^ 2 - r₁ ^ 2) ^ 2 + β / α := by
    rw [hR_sub_r₁]
    have hη_sq : η ^ 2 ≤ A / K := (pow_le_pow_left₀ hη_pos.le (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (div_pos hA_pos hK_pos).le)
    have hK_le : K ≤ A / η ^ 2 := (le_div_iff₀ (sq_pos_of_pos hη_pos)).mpr
      ((mul_comm K (η ^ 2)).trans_le ((le_div_iff₀ hK_pos).mp hη_sq))
    linarith [le_max_left M_target 1, div_nonneg hβ hα.le]
  let δ₀ : ℝ := (R ^ 2 - r₁ ^ 2) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; rw [hR_sub_r₁]; positivity
  let s_cut : ℝ := r₁ ^ 2 + δ₀
  have hs_cut_lt : s_cut < R ^ 2 := by dsimp only [s_cut, δ₀]; linarith [hs₁_lt, hr₁_sq]
  let ρ : ℝ → ℝ := fun s ↦
    if s < R ^ 2 then (A / (R ^ 2 - s) ^ 2 + β / α) * quinticCutoff ((s - r₁ ^ 2) / δ₀) else 0
  have hρ_c2 : ContDiff ℝ 2 ρ := by
    rw [contDiff_iff_contDiffAt]; intro s; rcases lt_or_ge s (R ^ 2) with hs_lt | hs_ge
    · have hsub : ContDiffAt ℝ 2 (fun u : ℝ ↦ (R ^ 2 - u) ^ 2) s := by fun_prop
      have haff : ContDiffAt ℝ 2 (fun u : ℝ ↦ (u - r₁ ^ 2) / δ₀) s := by fun_prop
      exact (((contDiffAt_const (c := A)).div hsub (pow_ne_zero 2 (sub_ne_zero.mpr hs_lt.ne'))).add
          (contDiffAt_const (c := β / α))).mul (contDiff_quinticCutoff.contDiffAt.comp s haff)
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hs_lt)
          fun u hu ↦ by simp [ρ, mem_Iio.mp hu])
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (hs_cut_lt.trans_le hs_ge)) fun u hu ↦ ?_)
      dsimp only [ρ]; split_ifs with hu_lt
      · rw [quinticCutoff_of_one_le ((le_div_iff₀ hδ₀_pos).mpr (by
          dsimp only [s_cut] at hu; linarith [mem_Ioi.mp hu])), mul_zero]
      · rfl
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ (‖y - x₀‖ ^ 2)
  have hW_c2 : ContDiff ℝ 2 W := hρ_c2.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hW_supp : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R) fun y hy ↦ by
      rw [Function.mem_support] at hy; rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt; push Not at hgt
      exact hy (by simp [W, ρ, not_lt.mpr ((sq_lt_sq₀ hR.le (hR.le.trans hgt.le)).mpr hgt).le])
  refine ⟨r₁, ⟨hr₁_pos, hr₁_lt⟩, W, hW_c2, hW_supp, fun y ↦ ?_, ?_, fun y hy ↦ ?_,
    fun y hy ↦ ?_, fun t x ↦ ?_⟩
  · dsimp only [W, ρ]; split_ifs
    · exact mul_nonneg (add_nonneg (div_nonneg hA_pos.le (sq_nonneg _)) (div_nonneg hβ hα.le))
        (quinticCutoff_nonneg _)
    · exact le_rfl
  · dsimp only [W, ρ]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sq_pos_of_pos hR, ↓reduceIte, sub_zero, zero_sub]
    rw [quinticCutoff_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r₁))
      hδ₀_pos.le), mul_one]
    dsimp only [A]; have := hR.ne'; have := hα.ne'; field_simp
  · have hle := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy.1)
    have h2 := hy.2; rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, not_lt] at h2
    have hnorm : ‖y - x₀‖ = r₁ := by rw [← dist_eq_norm]; exact le_antisymm hle h2
    simp only [W, ρ, hnorm, hr₁_sq ▸ hs₁_lt, ↓reduceIte, sub_self, zero_div, quinticCutoff_zero,
      mul_one]; exact hM_le_bdry
  · rw [Metric.mem_ball, dist_eq_norm] at hy
    let s : ℝ := ‖y - x₀‖ ^ 2; have hs_nn : 0 ≤ s := sq_nonneg _
    have hs_lt_r₁ : s < r₁ ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hr₁_pos.le).mpr hy
    have hs_lt_R : s < R ^ 2 := hs_lt_r₁.trans (hr₁_sq ▸ hs₁_lt)
    have hD_pos : 0 < R ^ 2 - s := sub_pos.mpr hs_lt_R
    have hlap : Δ W y = 4 * s * deriv (deriv ρ) s + 2 * (d : ℝ) * deriv ρ s := by
      rw [show W = fun z ↦ (fun w : EuclideanSpace ℝ (Fin d) ↦ ρ (‖w‖ ^ 2)) (z + -x₀) from by
          ext z; dsimp only [W]; rw [sub_eq_add_neg],
        congrFun (TauCeti.laplacian_comp_add_right
          (fun w : EuclideanSpace ℝ (Fin d) ↦ ρ (‖w‖ ^ 2)) (-x₀)) y,
        hρ_c2.laplacian_comp_norm_sq, ← sub_eq_add_neg, finrank_euclideanSpace_fin]
    let hfun : ℝ → ℝ := fun u ↦ A / (R ^ 2 - u) ^ 2 + β / α
    have hρ_eq_h : ρ =ᶠ[𝓝 s] hfun :=
      Filter.eventually_of_mem (Iio_mem_nhds hs_lt_r₁) fun u hu ↦ by
        have huR : u < R ^ 2 := (mem_Iio.mp hu).trans (hr₁_sq ▸ hs₁_lt)
        simp only [ρ, hfun, huR, ↓reduceIte]
        rw [quinticCutoff_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (mem_Iio.mp hu).le) hδ₀_pos.le), mul_one]
    have hderiv_h : ∀ u ∈ Iio (R ^ 2), deriv hfun u = 2 * A / (R ^ 2 - u) ^ 3 := fun u hu ↦ by
      have hd := (hasDerivAt_inv_pow_sub 1 (R ^ 2) A (β / α) (sub_pos.mpr hu).ne').deriv
      exact hd.trans (by norm_num)
    have hρ' : deriv ρ s = 2 * A / (R ^ 2 - s) ^ 3 := hρ_eq_h.deriv_eq.trans (hderiv_h s hs_lt_R)
    have hρ'' : deriv (deriv ρ) s = 6 * A / (R ^ 2 - s) ^ 4 := by
      refine ((hρ_eq_h.deriv.trans (Filter.eventually_of_mem (Iio_mem_nhds hs_lt_R)
        hderiv_h)).deriv_eq).trans ?_
      have hd3 := (hasDerivAt_inv_pow_sub 2 (R ^ 2) (2 * A) 0 hD_pos.ne').deriv
      simp only [add_zero] at hd3; rw [hd3]; norm_num; ring
    rw [show (1 / 2 : ℝ) * Δ W y + β * W y - α * W y ^ 2 =
        -(2 * A * (6 * (R ^ 2 - s) + (d : ℝ) * s) / (R ^ 2 - s) ^ 4 +
          β * A / (R ^ 2 - s) ^ 2) from by
      rw [hlap, hρ', hρ'', show W y = A / (R ^ 2 - s) ^ 2 + β / α from hρ_eq_h.self_of_nhds]
      dsimp only [A]; have := hα.ne'; have := hD_pos.ne'; field_simp; ring]
    exact neg_nonpos.mpr (by positivity)
  · have hdyn := integral_eval_sub_eq_intervalIntegral_half_laplacian_euclideanWienerPathLaw
      hW_c2 hW_supp t x
    have hneg : (∫ s in (0 : ℝ)..(t : ℝ),
        ∫ ω, (-(1 / 2 : ℝ) * Δ W (ω (Real.toNNReal s))) ∂euclideanWienerPathLaw d x) =
        -∫ s in (0 : ℝ)..(t : ℝ),
          ∫ ω, (1 / 2 : ℝ) * Δ W (ω (Real.toNNReal s)) ∂euclideanWienerPathLaw d x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ _ ↦ ?_)
      rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    linarith

end RadialQuadraticBarrier

end ProbabilityTheory

end
