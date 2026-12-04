module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Generalized Mutual Information for Measurable-Output Channels

This module develops the **generalized mutual information (GMI)** $I_{\mathrm{GMI}}(p, W, q)$ of a
finite-input Markov channel $W : X \leadsto Y$ into an arbitrary measurable output space $Y$ under a
positive measurable decoding metric $q : X \times Y \to \mathbb{R}_{>0}$ and an i.i.d.\
random-coding input distribution $p \in \mathcal{P}(X)$.

## Main declarations

- `InformationTheory.gmiScore`: single-letter GMI integrand
  $s \log q(x, y) - \log \sum_{x' \in X} p(x') q(x', y)^s$.
- `InformationTheory.gmiObjective`: expected GMI objective $I_s(p, W, q)$ at parameter
  $s \in \mathbb{R}$.
- `InformationTheory.gmi`: generalized mutual information $\sup_{s \ge 0} I_s(p, W, q)$.
- `InformationTheory.gmiObjective_zero`, `InformationTheory.gmiObjective_eq_sum_integral`,
  `InformationTheory.gmiObjective_uniform`, `InformationTheory.gmi_eq_zero_of_subsingleton`:
  exact evaluation identities and degenerate-alphabet vanishing.
- `InformationTheory.integrable_gmiScore`, `InformationTheory.convexOn_neg_gmiObjective`,
  `InformationTheory.concaveOn_gmiObjective`, `InformationTheory.continuous_gmiObjective`:
  integrability, concavity, and continuity in $s$.
- `InformationTheory.channelMutualInfo_le_pmfShannonEntropyReal`,
  `InformationTheory.channelMutualInfo_le_log_card`,
  `InformationTheory.channelMutualInfo_ne_top_of_finite`,
  `InformationTheory.gmiObjective_le_channelMutualInfo`,
  `InformationTheory.gmi_le_channelMutualInfo`: finiteness of finite-input `channelMutualInfo` and
  the Bayes-posterior Kullback–Leibler upper bound $I_{\mathrm{GMI}}(p, W, q) \le I(p, W)$.
- `InformationTheory.gmiObjective_one_eq_channelMutualInfo_of_density`,
  `InformationTheory.gmi_eq_channelMutualInfo_of_density`: attainment of $I(p, W)$ at $s = 1$
  when $q(x, y)$ is proportional in $x$ to the channel conditional density.
- `InformationTheory.exists_gmi_strict_lt_channelMutualInfo_witness`: non-vacuity and strict-gap
  witness on a continuous-output binary Gaussian channel.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section GmiDefinitions

section Score

variable {X : Type*} {Y : Type*} [Fintype X]

/-- Single-letter GMI log-likelihood score
$s \log q(x, y) - \log \sum_{x' \in X} p(x') q(x', y)^s$ at exponent `s : ℝ`. -/
def gmiScore (p : PMF X) (q : X → Y → ℝ) (s : ℝ) (x : X) (y : Y) : ℝ :=
  s * Real.log (q x y) - Real.log (∑ x' : X, (p x').toReal * (q x' y) ^ s)

/-- Definitional unfolding of `gmiScore`. -/
theorem gmiScore_def (p : PMF X) (q : X → Y → ℝ) (s : ℝ) (x : X) (y : Y) :
    gmiScore p q s x y =
      s * Real.log (q x y) - Real.log (∑ x' : X, (p x').toReal * (q x' y) ^ s) := by
  rfl

/-- At `s = 0`, `gmiScore p q 0 x y = 0` for all `x` and `y`. -/
@[simp, grind =]
theorem gmiScore_zero (p : PMF X) (q : X → Y → ℝ) (x : X) (y : Y) :
    gmiScore p q 0 x y = 0 := by
  simp [gmiScore_def, p.sum_toReal_eq_one]

/-- When `q x y = c` is constant across `x` (`0 < c`), `gmiScore p q s x y = 0`. -/
theorem gmiScore_const_metric (p : PMF X) {c : ℝ} (hc : 0 < c) (s : ℝ) (x : X) (y : Y) :
    gmiScore p (fun _ _ ↦ c) s x y = 0 := by
  rw [gmiScore_def, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul,
    Real.log_rpow hc, sub_self]

/-- Simplification of `gmiScore` for the uniform input distribution `PMF.uniformFintype X` when
`q` is positive. -/
theorem gmiScore_uniform [Nonempty X] (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y)
    (s : ℝ) (x : X) (y : Y) :
    gmiScore (PMF.uniformFintype X) q s x y =
      Real.log (Fintype.card X : ℝ) -
        (Real.log (∑ x' : X, (q x' y) ^ s) - s * Real.log (q x y)) := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_pos : 0 < ∑ x' : X, (q x' y) ^ s :=
    Finset.sum_pos (fun x' _ ↦ Real.rpow_pos_of_pos (hq x' y) s) Finset.univ_nonempty
  have hunif : ∀ x' : X, (PMF.uniformFintype X x').toReal = (Fintype.card X : ℝ)⁻¹ :=
    fun x' ↦ by simp [PMF.uniformFintype_apply]
  rw [gmiScore_def]
  simp_rw [hunif, ← Finset.mul_sum]
  rw [Real.log_mul (inv_pos.mpr hcard).ne' hsum_pos.ne', Real.log_inv]
  ring

/-- Pointwise upper bound on `gmiScore` for uniform input:
`gmiScore (PMF.uniformFintype X) q s x y ≤ Real.log (Fintype.card X)`. -/
theorem gmiScore_uniform_le_log_card [Nonempty X] (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y)
    (s : ℝ) (x : X) (y : Y) :
    gmiScore (PMF.uniformFintype X) q s x y ≤ Real.log (Fintype.card X : ℝ) := by
  rw [gmiScore_uniform q hq s x y]
  have hle : (q x y) ^ s ≤ ∑ x' : X, (q x' y) ^ s :=
    Finset.single_le_sum (f := fun x' ↦ (q x' y) ^ s)
      (fun x' _ ↦ (Real.rpow_pos_of_pos (hq x' y) s).le) (Finset.mem_univ x)
  have hlog : s * Real.log (q x y) ≤ Real.log (∑ x' : X, (q x' y) ^ s) := by
    rw [← Real.log_rpow (hq x y)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (hq x y) s) hle
  linarith

/-- Measurability of `gmiScore p q s` on `X × Y` when `Y` has measurable metric slices
`q x'`. -/
theorem measurable_gmiScore [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (p : PMF X) (q : X → Y → ℝ) (hq : ∀ x', Measurable (q x')) (s : ℝ) :
    Measurable fun z : X × Y ↦ gmiScore p q s z.1 z.2 := by
  have h1 : Measurable fun z : X × Y ↦ s * Real.log (q z.1 z.2) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_from_prod_countable_right hq))
  have h2 : Measurable fun y : Y ↦ Real.log (∑ x' : X, (p x').toReal * (q x' y) ^ s) :=
    Real.measurable_log.comp <| Finset.measurable_sum _ fun x' _ ↦
      measurable_const.mul ((hq x').pow_const s)
  exact h1.sub (h2.comp measurable_snd)

end Score

section Objective

variable {X : Type*} {Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSpace Y]

/-- Single-letter GMI objective $I_s(p, W, q) = \mathbb{E}_{(X, Y) \sim p \otimes_m W}
[\mathrm{gmiScore}(p, q, s, X, Y)]$ at parameter `s : ℝ` (in nats). -/
def gmiObjective (p : PMF X) (W : Kernel X Y) (q : X → Y → ℝ) (s : ℝ) : ℝ :=
  ∫ z : X × Y, gmiScore p q s z.1 z.2 ∂(p.toMeasure ⊗ₘ W)

/-- Definitional unfolding of `gmiObjective`. -/
theorem gmiObjective_def (p : PMF X) (W : Kernel X Y) (q : X → Y → ℝ) (s : ℝ) :
    gmiObjective p W q s =
      ∫ z : X × Y, gmiScore p q s z.1 z.2 ∂(p.toMeasure ⊗ₘ W) := by
  rfl

/-- At `s = 0`, `gmiObjective p W q 0 = 0`. -/
@[simp, grind =]
theorem gmiObjective_zero (p : PMF X) (W : Kernel X Y) (q : X → Y → ℝ) :
    gmiObjective p W q 0 = 0 := by
  rw [gmiObjective_def]
  simp only [gmiScore_zero, integral_zero]

/-- For a constant positive metric `q _ _ = c`, `gmiObjective p W (fun _ _ ↦ c) s = 0`. -/
theorem gmiObjective_const_metric (p : PMF X) (W : Kernel X Y) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    gmiObjective p W (fun _ _ ↦ c) s = 0 := by
  rw [gmiObjective_def]
  simp only [gmiScore_const_metric p hc, integral_zero]

/-- **Generalized mutual information (GMI)**
$I_{\mathrm{GMI}}(p, W, q) = \sup_{s \ge 0} I_s(p, W, q)$ in nats. -/
def gmi (p : PMF X) (W : Kernel X Y) (q : X → Y → ℝ) : ℝ :=
  sSup ((fun s : ℝ ↦ gmiObjective p W q s) '' Set.Ici 0)

/-- Definitional unfolding of `gmi`. -/
theorem gmi_def (p : PMF X) (W : Kernel X Y) (q : X → Y → ℝ) :
    gmi p W q = sSup ((fun s : ℝ ↦ gmiObjective p W q s) '' Set.Ici 0) := by
  rfl

/-- Any parameter `s ≥ 0` gives a lower bound `gmiObjective p W q s ≤ gmi p W q` whenever the
objective family is bounded above on `[0, ∞)`. -/
theorem gmiObjective_le_gmi {p : PMF X} {W : Kernel X Y} {q : X → Y → ℝ}
    (hbdd : BddAbove ((fun s : ℝ ↦ gmiObjective p W q s) '' Set.Ici 0))
    {s : ℝ} (hs : 0 ≤ s) :
    gmiObjective p W q s ≤ gmi p W q :=
  le_csSup hbdd ⟨s, hs, rfl⟩

/-- `gmi p W q ≥ 0` whenever the GMI objective is bounded above on `[0, ∞)`. -/
theorem gmi_nonneg {p : PMF X} {W : Kernel X Y} {q : X → Y → ℝ}
    (hbdd : BddAbove ((fun s : ℝ ↦ gmiObjective p W q s) '' Set.Ici 0)) :
    0 ≤ gmi p W q :=
  (gmiObjective_zero p W q).symm.trans_le (gmiObjective_le_gmi hbdd le_rfl)

/-- For a constant positive metric `q _ _ = c`, `gmi p W (fun _ _ ↦ c) = 0`. -/
theorem gmi_const_metric (p : PMF X) (W : Kernel X Y) {c : ℝ} (hc : 0 < c) :
    gmi p W (fun _ _ ↦ c) = 0 := by
  rw [gmi_def]
  simp only [gmiObjective_const_metric p W hc]
  rw [Set.Nonempty.image_const Set.nonempty_Ici, csSup_singleton]

/-- On a subsingleton input alphabet `X`, `gmiScore p q s x y = 0`, hence `gmi p W q = 0`. -/
@[simp]
theorem gmi_eq_zero_of_subsingleton [Subsingleton X] (p : PMF X) (W : Kernel X Y)
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) :
    gmi p W q = 0 := by
  have hscore : ∀ s x y, gmiScore p q s x y = 0 := fun s x y ↦ by
    have hp1 : (p x).toReal = 1 := by
      have h := p.sum_toReal_eq_one
      rw [Fintype.sum_subsingleton _ x] at h
      exact h
    rw [gmiScore_def, Fintype.sum_subsingleton _ x, hp1, one_mul,
      Real.log_rpow (hq x y), sub_self]
  have hobj : ∀ s, gmiObjective p W q s = 0 := fun s ↦ by
    rw [gmiObjective_def]
    simp only [hscore, integral_zero]
  rw [gmi_def]
  simp only [hobj]
  rw [Set.Nonempty.image_const Set.nonempty_Ici, csSup_singleton]

end Objective

end GmiDefinitions

section Helpers

private lemma integral_pmf_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (g : X → ℝ) :
    (∫ x : X, g x ∂p.toMeasure) = ∑ x : X, (p x).toReal * g x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton p x (measurableSet_singleton x), smul_eq_mul]

private lemma lintegral_pmf_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (g : X → ℝ≥0∞) :
    (∫⁻ x : X, g x ∂p.toMeasure) = ∑ x : X, p x * g x := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x), mul_comm]

private lemma ae_pmf_iff {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (P : X → Prop) :
    (∀ᵐ x ∂p.toMeasure, P x) ↔ ∀ x : X, p x ≠ 0 → P x := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet]
  constructor
  · intro h x hx
    by_contra hnot
    exact (Set.disjoint_right.mp h hnot) ((p.mem_support_iff x).mpr hx)
  · intro h
    rw [Set.disjoint_left]
    intro x hxs hnot
    exact hnot (h x ((p.mem_support_iff x).mp hxs))

private lemma integrable_compProd_pmf_of_measurable {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (p : PMF X) (W : Kernel X Y)
    [IsSFiniteKernel W] {f : X → Y → ℝ} (hm : ∀ x, Measurable (f x)) :
    Integrable (fun z : X × Y ↦ f z.1 z.2) (p.toMeasure ⊗ₘ W) ↔
      ∀ x : X, p x ≠ 0 → Integrable (f x) (W x) := by
  have hmeas : Measurable (fun z : X × Y ↦ f z.1 z.2) :=
    measurable_from_prod_countable_right hm
  rw [Measure.integrable_compProd_iff hmeas.aestronglyMeasurable, ae_pmf_iff p]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Integrable.of_finite⟩⟩

private lemma integral_compProd_pmf_of_measurable {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (p : PMF X) (W : Kernel X Y)
    [IsSFiniteKernel W] {f : X → Y → ℝ} (hm : ∀ x, Measurable (f x))
    (hf : ∀ x : X, p x ≠ 0 → Integrable (f x) (W x)) :
    (∫ z : X × Y, f z.1 z.2 ∂(p.toMeasure ⊗ₘ W)) =
      ∑ x : X, (p x).toReal * ∫ y : Y, f x y ∂(W x) := by
  have hint := (integrable_compProd_pmf_of_measurable p W hm).mpr hf
  rw [Measure.integral_compProd hint, integral_pmf_eq_sum]

end Helpers

section IntegrabilityAndConcavity

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

private lemma ae_measurable_gmiScore_slice (p : PMF X) (q : X → Y → ℝ)
    (hqm : ∀ x', Measurable (q x')) (s : ℝ) (x : X) :
    Measurable (gmiScore p q s x) :=
  (measurable_gmiScore p q hqm s).comp measurable_prodMk_left

/-- Integrability of `gmiScore p q s` under `p.toMeasure ⊗ₘ W` for every `s : ℝ` whenever
`q x'` is positive and measurable and `y ↦ Real.log (q x' y)` is `W x`-integrable on the
support of `p`. -/
theorem integrable_gmiScore (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x))
    (s : ℝ) :
    Integrable (fun z : X × Y ↦ gmiScore p q s z.1 z.2) (p.toMeasure ⊗ₘ W) := by
  refine (integrable_compProd_pmf_of_measurable p W (ae_measurable_gmiScore_slice p q hqm s)).mpr ?_
  intro x hx
  let S : Finset X := Finset.univ.filter fun x' ↦ p x' ≠ 0
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  have hS_sum : ∑ x' ∈ S, (p x').toReal = 1 := by
    rw [← p.sum_toReal_eq_one, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x' _ ↦ by
      by_cases hx' : p x' = 0 <;> simp [hx']
  have h1 : Integrable (fun y ↦ s * Real.log (q x y)) (W x) :=
    (hInt x x hx hx).const_mul s
  have h2_meas : Measurable fun y : Y ↦ Real.log (∑ x' : X, (p x').toReal * (q x' y) ^ s) :=
    Real.measurable_log.comp <| Finset.measurable_sum _ fun x' _ ↦
      measurable_const.mul ((hqm x').pow_const s)
  have h2_bound : ∀ y : Y,
      ‖Real.log (∑ x' : X, (p x').toReal * (q x' y) ^ s)‖ ≤
        |Real.log (p x).toReal| + |s| * |Real.log (q x y)| +
          ∑ x' ∈ S, |s| * |Real.log (q x' y)| := fun y ↦ by
    have hsum_eq : (∑ x' : X, (p x').toReal * (q x' y) ^ s) =
        ∑ x' ∈ S, (p x').toReal * (q x' y) ^ s := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x' _ ↦ by
        by_cases hx' : p x' = 0 <;> simp [hx']
    have hsum_pos : 0 < ∑ x' ∈ S, (p x').toReal * (q x' y) ^ s :=
      Finset.sum_pos' (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_pos_of_pos (hq x' y) s).le) ⟨x, hxS, mul_pos
          (ENNReal.toReal_pos hx (p.apply_ne_top x)) (Real.rpow_pos_of_pos (hq x y) s)⟩
    have hlow : Real.log (p x).toReal + s * Real.log (q x y) ≤
        Real.log (∑ x' ∈ S, (p x').toReal * (q x' y) ^ s) := by
      have hterm := Finset.single_le_sum (f := fun x' ↦ (p x').toReal * (q x' y) ^ s)
        (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_pos_of_pos (hq x' y) s).le) hxS
      have hpos_x : 0 < (p x).toReal * (q x y) ^ s :=
        mul_pos (ENNReal.toReal_pos hx (p.apply_ne_top x)) (Real.rpow_pos_of_pos (hq x y) s)
      calc Real.log (p x).toReal + s * Real.log (q x y)
          = Real.log ((p x).toReal * (q x y) ^ s) := by
            rw [Real.log_mul (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne'
              (Real.rpow_pos_of_pos (hq x y) s).ne', Real.log_rpow (hq x y)]
        _ ≤ Real.log (∑ x' ∈ S, (p x').toReal * (q x' y) ^ s) :=
            Real.log_le_log hpos_x hterm
    obtain ⟨xm, hxmS, hxm_max⟩ := Finset.exists_max_image S (fun x' ↦ (q x' y) ^ s) ⟨x, hxS⟩
    have hup : Real.log (∑ x' ∈ S, (p x').toReal * (q x' y) ^ s) ≤
        s * Real.log (q xm y) := by
      have hsum_le : (∑ x' ∈ S, (p x').toReal * (q x' y) ^ s) ≤ (q xm y) ^ s := by
        calc (∑ x' ∈ S, (p x').toReal * (q x' y) ^ s)
            ≤ ∑ x' ∈ S, (p x').toReal * (q xm y) ^ s :=
              Finset.sum_le_sum fun x' hx' ↦
                mul_le_mul_of_nonneg_left (hxm_max x' hx') ENNReal.toReal_nonneg
          _ = (q xm y) ^ s := by rw [← Finset.sum_mul, hS_sum, one_mul]
      calc Real.log (∑ x' ∈ S, (p x').toReal * (q x' y) ^ s)
          ≤ Real.log ((q xm y) ^ s) := Real.log_le_log hsum_pos hsum_le
        _ = s * Real.log (q xm y) := Real.log_rpow (hq xm y) s
    have hup' : s * Real.log (q xm y) ≤ ∑ x' ∈ S, |s| * |Real.log (q x' y)| :=
      (le_abs_self _).trans <| by
        rw [abs_mul]
        exact Finset.single_le_sum (f := fun x' ↦ |s| * |Real.log (q x' y)|)
          (fun x' _ ↦ mul_nonneg (abs_nonneg s) (abs_nonneg _)) hxmS
    rw [hsum_eq, Real.norm_eq_abs, abs_le]
    have hnn_sum : 0 ≤ ∑ x' ∈ S, |s| * |Real.log (q x' y)| :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hneg_low : -(|Real.log (p x).toReal| + |s| * |Real.log (q x y)|) ≤
        Real.log (p x).toReal + s * Real.log (q x y) := by
      have ha : -|Real.log (p x).toReal| ≤ Real.log (p x).toReal := neg_abs_le _
      have hb : -(|s| * |Real.log (q x y)|) ≤ s * Real.log (q x y) := by
        rw [← abs_mul]; exact neg_abs_le _
      linarith
    have ha0 : 0 ≤ |Real.log (p x).toReal| := abs_nonneg _
    have hb0 : 0 ≤ |s| * |Real.log (q x y)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    exact ⟨by linarith, by linarith⟩
  have h2_int : Integrable (fun y : Y ↦ Real.log (∑ x' : X, (p x').toReal * (q x' y) ^ s))
      (W x) := by
    refine Integrable.mono (g := fun y ↦
        |Real.log (p x).toReal| + |s| * |Real.log (q x y)| +
          ∑ x' ∈ S, |s| * |Real.log (q x' y)|) ?_ h2_meas.aestronglyMeasurable ?_
    · refine ((integrable_const _).add ((hInt x x hx hx).abs.const_mul |s|)).add ?_
      exact integrable_finsetSum S fun x' hx' ↦
        ((hInt x x' hx (Finset.mem_filter.mp hx').2).abs.const_mul |s|)
    · filter_upwards with y
      refine (h2_bound y).trans (le_abs_self _)
  exact h1.sub h2_int

/-- Finite-sum integral identity for `gmiObjective p W q s`. -/
theorem gmiObjective_eq_sum_integral (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x))
    (s : ℝ) :
    gmiObjective p W q s = ∑ x : X, (p x).toReal * ∫ y : Y, gmiScore p q s x y ∂(W x) := by
  rw [gmiObjective_def]
  have hint := integrable_gmiScore p W q hq hqm hInt s
  have hslice := (integrable_compProd_pmf_of_measurable p W
    (ae_measurable_gmiScore_slice p q hqm s)).mp hint
  exact integral_compProd_pmf_of_measurable p W (ae_measurable_gmiScore_slice p q hqm s) hslice

/-- Uniform-input evaluation of `gmiObjective (PMF.uniformFintype X) W q s`. -/
theorem gmiObjective_uniform [Nonempty X] (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', Integrable (fun y ↦ Real.log (q x' y)) (W x)) (s : ℝ) :
    gmiObjective (PMF.uniformFintype X) W q s =
      Real.log (Fintype.card X : ℝ) - (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
        ∫ y : Y, (Real.log (∑ x' : X, (q x' y) ^ s) - s * Real.log (q x y)) ∂(W x) := by
  have hunif_ne : ∀ x : X, PMF.uniformFintype X x ≠ 0 := fun x ↦ by
    rw [PMF.uniformFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  rw [gmiObjective_eq_sum_integral (PMF.uniformFintype X) W q hq hqm
    (fun x x' _ _ ↦ hInt x x') s]
  have hsum_int : ∀ x : X,
      (∫ y : Y, gmiScore (PMF.uniformFintype X) q s x y ∂(W x)) =
        Real.log (Fintype.card X : ℝ) -
          ∫ y : Y, (Real.log (∑ x' : X, (q x' y) ^ s) - s * Real.log (q x y)) ∂(W x) := by
    intro x
    simp_rw [gmiScore_uniform q hq s x]
    have hscore_int : Integrable (fun y ↦ gmiScore (PMF.uniformFintype X) q s x y) (W x) :=
      (integrable_compProd_pmf_of_measurable (PMF.uniformFintype X) W
        (ae_measurable_gmiScore_slice (PMF.uniformFintype X) q hqm s)).mp
        (integrable_gmiScore (PMF.uniformFintype X) W q hq hqm
          (fun a b _ _ ↦ hInt a b) s) x (hunif_ne x)
    have hdiff_int :
        Integrable (fun y ↦ Real.log (∑ x' : X, (q x' y) ^ s) - s * Real.log (q x y)) (W x) := by
      have hcongr : (fun y ↦ Real.log (∑ x' : X, (q x' y) ^ s) - s * Real.log (q x y)) =
          fun y ↦ Real.log (Fintype.card X : ℝ) - gmiScore (PMF.uniformFintype X) q s x y := by
        funext y
        rw [gmiScore_uniform q hq s x y]
        ring
      rw [hcongr]
      exact (integrable_const _).sub hscore_int
    rw [integral_sub (integrable_const _) hdiff_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  simp_rw [hsum_int, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_sub]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Uniform upper bound `gmiObjective (PMF.uniformFintype X) W q s ≤ Real.log (Fintype.card X)`. -/
theorem gmiObjective_uniform_le_log_card [Nonempty X] (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', Integrable (fun y ↦ Real.log (q x' y)) (W x)) (s : ℝ) :
    gmiObjective (PMF.uniformFintype X) W q s ≤ Real.log (Fintype.card X : ℝ) := by
  rw [gmiObjective_def]
  calc ∫ z : X × Y, gmiScore (PMF.uniformFintype X) q s z.1 z.2
        ∂((PMF.uniformFintype X).toMeasure ⊗ₘ W)
      ≤ ∫ _z : X × Y, Real.log (Fintype.card X : ℝ)
          ∂((PMF.uniformFintype X).toMeasure ⊗ₘ W) := by
        refine integral_mono
          (integrable_gmiScore (PMF.uniformFintype X) W q hq hqm (fun a b _ _ ↦ hInt a b) s)
          (integrable_const _) ?_
        intro z
        exact gmiScore_uniform_le_log_card q hq s z.1 z.2
    _ = Real.log (Fintype.card X : ℝ) := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Convexity of `s ↦ -gmiObjective p W q s` on `ℝ`. -/
theorem convexOn_neg_gmiObjective (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x)) :
    ConvexOn ℝ Set.univ (fun s ↦ -gmiObjective p W q s) := by
  let S : Finset X := Finset.univ.filter fun x' ↦ p x' ≠ 0
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hS_ne : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀,
    (p.mem_support_iff x₀).mp hx₀⟩⟩
  have hscore_neg_eq : ∀ s x y, -gmiScore p q s x y =
      S.logSumExp (fun x' ↦ Real.log (p x').toReal + s * Real.log (q x' y)) -
        s * Real.log (q x y) := fun s x y ↦ by
    rw [gmiScore_def, Finset.logSumExp_def]
    have hsum : (∑ x' : X, (p x').toReal * (q x' y) ^ s) =
        ∑ x' ∈ S, Real.exp (Real.log (p x').toReal + s * Real.log (q x' y)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      by_cases hx' : p x' = 0
      · simp [hx']
      · simp only [hx', ne_eq, not_false_eq_true, ↓reduceIte]
        rw [Real.exp_add, Real.exp_log (ENNReal.toReal_pos hx' (p.apply_ne_top x')),
          Real.rpow_def_of_pos (hq x' y), mul_comm (Real.log (q x' y)) s]
    rw [hsum]; ring
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  have hpt : ∀ z : X × Y,
      -gmiScore p q (a * s₁ + b * s₂) z.1 z.2 ≤
        a * (-gmiScore p q s₁ z.1 z.2) + b * (-gmiScore p q s₂ z.1 z.2) := fun ⟨x, y⟩ ↦ by
    rw [hscore_neg_eq, hscore_neg_eq, hscore_neg_eq]
    let f₁ : X → ℝ := fun x' ↦ Real.log (p x').toReal + s₁ * Real.log (q x' y)
    let f₂ : X → ℝ := fun x' ↦ Real.log (p x').toReal + s₂ * Real.log (q x' y)
    have hconv := (Finset.convexOn_univ_logSumExp hS_ne).2 (Set.mem_univ f₁) (Set.mem_univ f₂)
      ha hb hab
    have hcomb : (fun x' ↦ Real.log (p x').toReal + (a * s₁ + b * s₂) * Real.log (q x' y)) =
        a • f₁ + b • f₂ := by
      ext x'
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂]
      calc Real.log (p x').toReal + (a * s₁ + b * s₂) * Real.log (q x' y)
          = (a + b) * Real.log (p x').toReal + (a * s₁ + b * s₂) * Real.log (q x' y) := by
            rw [hab, one_mul]
        _ = a * (Real.log (p x').toReal + s₁ * Real.log (q x' y)) +
            b * (Real.log (p x').toReal + s₂ * Real.log (q x' y)) := by ring
    rw [hcomb]
    have hlin : (a * s₁ + b * s₂) * Real.log (q x y) =
        a * (s₁ * Real.log (q x y)) + b * (s₂ * Real.log (q x y)) := by ring
    simp only [smul_eq_mul] at hconv
    linarith
  have hi₁ : Integrable (fun z : X × Y ↦ -gmiScore p q s₁ z.1 z.2) (p.toMeasure ⊗ₘ W) :=
    (integrable_gmiScore p W q hq hqm hInt s₁).neg
  have hi₂ : Integrable (fun z : X × Y ↦ -gmiScore p q s₂ z.1 z.2) (p.toMeasure ⊗ₘ W) :=
    (integrable_gmiScore p W q hq hqm hInt s₂).neg
  have hi_comb : Integrable (fun z : X × Y ↦ -gmiScore p q (a * s₁ + b * s₂) z.1 z.2)
      (p.toMeasure ⊗ₘ W) :=
    (integrable_gmiScore p W q hq hqm hInt (a * s₁ + b * s₂)).neg
  have hi_rhs : Integrable (fun z : X × Y ↦
      a * (-gmiScore p q s₁ z.1 z.2) + b * (-gmiScore p q s₂ z.1 z.2)) (p.toMeasure ⊗ₘ W) :=
    (hi₁.const_mul a).add (hi₂.const_mul b)
  have hint := integral_mono hi_comb hi_rhs hpt
  rw [integral_add (f := fun z : X × Y ↦ a * -gmiScore p q s₁ z.1 z.2)
      (g := fun z : X × Y ↦ b * -gmiScore p q s₂ z.1 z.2) (hi₁.const_mul a) (hi₂.const_mul b),
    integral_const_mul (μ := p.toMeasure ⊗ₘ W) a (fun z ↦ -gmiScore p q s₁ z.1 z.2),
    integral_const_mul (μ := p.toMeasure ⊗ₘ W) b (fun z ↦ -gmiScore p q s₂ z.1 z.2),
    integral_neg, integral_neg, integral_neg] at hint
  simpa only [gmiObjective_def, smul_eq_mul] using hint

/-- **Concavity of `gmiObjective`** in `s : ℝ` (`s ↦ I_s(p, W, q)` is concave on `ℝ`). -/
theorem concaveOn_gmiObjective (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x)) :
    ConcaveOn ℝ Set.univ (gmiObjective p W q) := by
  refine ⟨convex_univ, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_neg_gmiObjective p W q hq hqm hInt).2 hs₁ hs₂ ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- Continuity of `s ↦ gmiObjective p W q s` on `ℝ`. -/
theorem continuous_gmiObjective (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x)) :
    Continuous (gmiObjective p W q) := by
  rw [← continuousOn_univ]
  exact (concaveOn_gmiObjective p W q hq hqm hInt).continuousOn isOpen_univ

end IntegrabilityAndConcavity

section KullbackLeiblerUpperBound

section FiniteInputKL

variable {X Y : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

private lemma smul_le_comp_pmf (p : PMF X) (W : Kernel X Y) (x : X) :
    p x • W x ≤ W ∘ₘ p.toMeasure := by
  rw [Measure.le_iff]
  intro s hs
  rw [smul_apply, smul_eq_mul, Measure.bind_apply hs W.aemeasurable,
    @lintegral_pmf_eq_sum _ (Fintype.ofFinite X) _ _ p]
  exact Finset.single_le_sum (f := fun x' ↦ p x' * W x' s)
    (fun _ _ ↦ zero_le) (@Finset.mem_univ _ (Fintype.ofFinite X) x)

private lemma le_inv_smul_comp_pmf (p : PMF X) (W : Kernel X Y) {x : X} (hx : p x ≠ 0) :
    W x ≤ (p x)⁻¹ • (W ∘ₘ p.toMeasure) := by
  rw [Measure.le_iff]
  intro s hs
  have h1 := smul_le_comp_pmf p W x s
  rw [smul_apply, smul_eq_mul] at h1 ⊢
  calc W x s = (p x)⁻¹ * (p x * W x s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hx (p.apply_ne_top x), one_mul]
    _ ≤ (p x)⁻¹ * (W ∘ₘ p.toMeasure) s := by gcongr

private lemma rnDeriv_le_inv_ae (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    {x : X} (hx : p x ≠ 0) :
    ∀ᵐ y ∂(W ∘ₘ p.toMeasure), (W x).rnDeriv (W ∘ₘ p.toMeasure) y ≤ (p x)⁻¹ := by
  let ν := W ∘ₘ p.toMeasure
  have hle := le_inv_smul_comp_pmf p W hx
  let E : Set Y := {y | ¬(W x).rnDeriv ν y ≤ (p x)⁻¹}
  have hEm : MeasurableSet E :=
    (measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const).compl
  rw [ae_iff]
  change ν E = 0
  by_contra hE0
  have hpos_int : ∫⁻ y in E, (p x)⁻¹ ∂ν < ∫⁻ y in E, (W x).rnDeriv ν y ∂ν := by
    have hlt : ∀ y ∈ E, (p x)⁻¹ < (W x).rnDeriv ν y := fun _ hy ↦ lt_of_not_ge hy
    have hconst_fin : ∫⁻ _y in E, (p x)⁻¹ ∂ν ≠ ∞ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hx) (measure_ne_top ν E)
    exact setLIntegral_strict_mono hEm hE0 (Measure.measurable_rnDeriv _ _) hconst_fin
      (Eventually.of_forall fun y hy ↦ hlt y hy)
  have hac : W x ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const] at hpos_int
  have hleE := hle E
  rw [smul_apply, smul_eq_mul] at hleE
  exact (not_le_of_gt hpos_int) hleE

private lemma integrable_mul_log_of_bounded {ν : Measure Y} [IsProbabilityMeasure ν]
    {r : Y → ℝ} (hrm : AEMeasurable r ν) (hr0 : ∀ᵐ y ∂ν, 0 ≤ r y)
    {C : ℝ} (hrC : ∀ᵐ y ∂ν, r y ≤ C) :
    Integrable (fun y ↦ r y * Real.log (r y)) ν := by
  let M : ℝ := max 1 |C|
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left 1 |C|)
  have hbound : ∀ᵐ y ∂ν, ‖r y * Real.log (r y)‖ ≤ M * (Real.log M + 1) := by
    filter_upwards [hr0, hrC] with y hy0 hyC
    have hyM : r y ≤ M := hyC.trans ((le_abs_self C).trans (le_max_right 1 |C|))
    rw [Real.norm_eq_abs, abs_mul]
    rcases eq_or_lt_of_le hy0 with hy0_eq | hypos
    · rw [← hy0_eq]
      simp only [abs_zero, zero_mul]
      exact mul_nonneg hM0 (by linarith [Real.log_nonneg (le_max_left (1 : ℝ) |C|)])
    · have hlog_bound : |Real.log (r y)| * r y ≤ M * (Real.log M + 1) := by
        by_cases hy1 : r y ≤ 1
        · have hneg : -Real.log (r y) * r y ≤ 1 := by
            have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hypos)
            rw [Real.log_inv] at h
            have hmul := mul_le_mul_of_nonneg_right h hypos.le
            rw [sub_mul, inv_mul_cancel₀ hypos.ne', one_mul] at hmul
            linarith
          have h1 : |Real.log (r y)| * r y = -Real.log (r y) * r y := by
            rw [abs_of_nonpos (Real.log_nonpos hypos.le hy1)]
          rw [h1]
          have hM1 : 1 ≤ M := le_max_left 1 |C|
          have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
          nlinarith
        · push Not at hy1
          have h1 : |Real.log (r y)| * r y = r y * Real.log (r y) := by
            rw [abs_of_nonneg (Real.log_nonneg hy1.le), mul_comm]
          rw [h1]
          have hle_M : r y * Real.log (r y) ≤ M * Real.log M :=
            mul_le_mul hyM (Real.log_le_log hypos hyM) (Real.log_nonneg hy1.le) hM0
          nlinarith
      rw [mul_comm, abs_of_nonneg hypos.le]
      exact hlog_bound
  refine Integrable.of_bound ?_ (M * (Real.log M + 1)) hbound
  exact (hrm.mul (Real.measurable_log.comp_aemeasurable hrm)).aestronglyMeasurable

private lemma integrable_rnDeriv_real (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    {x : X} (hx : p x ≠ 0) :
    Integrable (fun y ↦ ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal) (W ∘ₘ p.toMeasure) := by
  let ν := W ∘ₘ p.toMeasure
  have hmeas : AEMeasurable (fun y ↦ ((W x).rnDeriv ν y).toReal) ν :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).aemeasurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (p x).toReal⁻¹ ?_
  filter_upwards [rnDeriv_le_inv_ae p W hx] with y hy
  have hy0 : 0 ≤ ((W x).rnDeriv ν y).toReal := ENNReal.toReal_nonneg
  have hyC : ((W x).rnDeriv ν y).toReal ≤ (p x).toReal⁻¹ := by
    simpa [ENNReal.toReal_inv] using ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hx) hy
  simpa [Real.norm_eq_abs, abs_of_nonneg hy0] using hyC

private lemma integrable_rnDeriv_mul_log (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    {x : X} (hx : p x ≠ 0) :
    Integrable (fun y ↦ ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal *
      Real.log ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal) (W ∘ₘ p.toMeasure) := by
  let ν := W ∘ₘ p.toMeasure
  have hrm : AEMeasurable (fun y ↦ ((W x).rnDeriv ν y).toReal) ν :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).aemeasurable
  have hr0 : ∀ᵐ y ∂ν, 0 ≤ ((W x).rnDeriv ν y).toReal :=
    Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hrC : ∀ᵐ y ∂ν, ((W x).rnDeriv ν y).toReal ≤ (p x).toReal⁻¹ := by
    filter_upwards [rnDeriv_le_inv_ae p W hx] with y hy
    simpa [ENNReal.toReal_inv] using ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hx) hy
  exact integrable_mul_log_of_bounded hrm hr0 hrC

private lemma integral_rnDeriv_eq_one (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    {x : X} (hx : p x ≠ 0) :
    ∫ y, ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal ∂(W ∘ₘ p.toMeasure) = 1 := by
  let ν := W ∘ₘ p.toMeasure
  have hac : W x ≪ ν := Measure.absolutelyContinuous_of_le_smul (le_inv_smul_comp_pmf p W hx)
  have hlt_top : ∀ᵐ y ∂ν, (W x).rnDeriv ν y < ∞ := Measure.rnDeriv_lt_top _ _
  have hid := integral_withDensity_eq_integral_toReal_smul (μ := ν)
    (Measure.measurable_rnDeriv (W x) ν) hlt_top (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hid
  rw [Measure.withDensity_rnDeriv_eq (W x) ν hac, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hid
  exact hid.symm

private lemma klDiv_le_neg_log_of_le_inv (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    {x : X} (hx : p x ≠ 0) :
    klDiv (W x) (W ∘ₘ p.toMeasure) ≤ ENNReal.ofReal (-Real.log (p x).toReal) := by
  let ν := W ∘ₘ p.toMeasure
  have hac : W x ≪ ν := Measure.absolutelyContinuous_of_le_smul (le_inv_smul_comp_pmf p W hx)
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  let r : Y → ℝ := fun y ↦ ((W x).rnDeriv ν y).toReal
  have hr0 : ∀ᵐ y ∂ν, 0 ≤ r y := Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hrC : ∀ᵐ y ∂ν, r y ≤ (p x).toReal⁻¹ := by
    filter_upwards [rnDeriv_le_inv_ae p W hx] with y hy
    simpa [r, ENNReal.toReal_inv] using ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hx) hy
  have hint_r : Integrable r ν := integrable_rnDeriv_real p W hx
  have hint_ml : Integrable (fun y ↦ r y * Real.log (r y)) ν := integrable_rnDeriv_mul_log p W hx
  have h1sub : Integrable (fun y ↦ 1 - r y) ν := (integrable_const 1).sub hint_r
  have hfun : (fun y ↦ klFun (r y)) = fun y ↦ r y * Real.log (r y) + (1 - r y) := by
    ext y; simp [klFun, add_sub_assoc]
  have hint_kl : Integrable (fun y ↦ klFun (r y)) ν := hfun ▸ hint_ml.add h1sub
  rw [← ofReal_integral_eq_lintegral_ofReal hint_kl
    (Eventually.of_forall fun y ↦ klFun_nonneg ENNReal.toReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_r1 : ∫ y, r y ∂ν = 1 := integral_rnDeriv_eq_one p W hx
  have hle_kl : (fun y ↦ klFun (r y)) ≤ᵐ[ν] fun y ↦
      r y * (-Real.log (p x).toReal) + (1 - r y) := by
    filter_upwards [hr0, hrC] with y hy0 hyC
    simp only [klFun]
    have hinv_log : Real.log ((p x).toReal⁻¹) = -Real.log (p x).toReal := Real.log_inv _
    rcases eq_or_lt_of_le hy0 with hy0_eq | hypos
    · rw [← hy0_eq]; simp
    · have hlog := Real.log_le_log hypos hyC
      rw [hinv_log] at hlog
      linarith [mul_le_mul_of_nonneg_left hlog hy0]
  calc ∫ y, klFun (r y) ∂ν
      ≤ ∫ y, (r y * (-Real.log (p x).toReal) + (1 - r y)) ∂ν :=
        integral_mono_ae hint_kl ((hint_r.mul_const _).add h1sub) hle_kl
    _ = -Real.log (p x).toReal := by
        rw [integral_add (f := fun y ↦ r y * (-Real.log (p x).toReal)) (g := fun y ↦ 1 - r y)
            (hint_r.mul_const _) h1sub,
          integral_mul_const, hint_r1, one_mul,
          integral_sub (f := fun _ ↦ (1 : ℝ)) (g := r) (integrable_const 1) hint_r,
          integral_const, probReal_univ, smul_eq_mul, one_mul, hint_r1, sub_self, add_zero]

private lemma toReal_klDiv_eq_integral_rnDeriv_mul_log (p : PMF X) (W : Kernel X Y)
    [IsMarkovKernel W] {x : X} (hx : p x ≠ 0) :
    (klDiv (W x) (W ∘ₘ p.toMeasure)).toReal =
      ∫ y, ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal *
        Real.log ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal ∂(W ∘ₘ p.toMeasure) := by
  let ν := W ∘ₘ p.toMeasure
  let r : Y → ℝ := fun y ↦ ((W x).rnDeriv ν y).toReal
  have hac : W x ≪ ν := Measure.absolutelyContinuous_of_le_smul (le_inv_smul_comp_pmf p W hx)
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hint_r : Integrable r ν := integrable_rnDeriv_real p W hx
  have hint_ml : Integrable (fun y ↦ r y * Real.log (r y)) ν := integrable_rnDeriv_mul_log p W hx
  have h1sub : Integrable (fun y ↦ 1 - r y) ν := (integrable_const 1).sub hint_r
  have hfun : (fun y ↦ klFun (r y)) = fun y ↦ r y * Real.log (r y) + (1 - r y) := by
    ext y; simp [klFun, add_sub_assoc]
  have hint_kl : Integrable (fun y ↦ klFun (r y)) ν := hfun ▸ hint_ml.add h1sub
  rw [← ofReal_integral_eq_lintegral_ofReal hint_kl
      (Eventually.of_forall fun y ↦ klFun_nonneg ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ klFun_nonneg ENNReal.toReal_nonneg),
    hfun, integral_add (f := fun y ↦ r y * Real.log (r y)) (g := fun y ↦ 1 - r y)
      hint_ml h1sub,
    integral_sub (f := fun _ ↦ (1 : ℝ)) (g := r) (integrable_const 1) hint_r,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_rnDeriv_eq_one p W hx, sub_self, add_zero]

end FiniteInputKL

section FintypeInputKL

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

/-- **Shannon entropy upper bound** on `channelMutualInfo`:
`channelMutualInfo p.toMeasure W ≤ ENNReal.ofReal (pmfShannonEntropyReal p)`. -/
theorem channelMutualInfo_le_pmfShannonEntropyReal (p : PMF X) (W : Kernel X Y)
    [IsMarkovKernel W] :
    channelMutualInfo p.toMeasure W ≤ ENNReal.ofReal (pmfShannonEntropyReal p) := by
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_pmf_eq_sum]
  calc ∑ x : X, p x * klDiv (W x) (W ∘ₘ p.toMeasure)
      ≤ ∑ x : X, p x * ENNReal.ofReal (-Real.log (p x).toReal) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hx : p x = 0
        · simp [hx]
        · gcongr
          exact klDiv_le_neg_log_of_le_inv p W hx
    _ = ENNReal.ofReal (pmfShannonEntropyReal p) := by
        rw [pmfShannonEntropyReal_def]
        have hterm : ∀ x : X, p x * ENNReal.ofReal (-Real.log (p x).toReal) =
            ENNReal.ofReal (Real.negMulLog (p x).toReal) := fun x ↦ by
          by_cases hx : p x = 0
          · simp [hx]
          · calc p x * ENNReal.ofReal (-Real.log (p x).toReal)
                = ENNReal.ofReal (p x).toReal * ENNReal.ofReal (-Real.log (p x).toReal) := by
                  rw [ENNReal.ofReal_toReal (p.apply_ne_top x)]
              _ = ENNReal.ofReal ((p x).toReal * -Real.log (p x).toReal) := by
                  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
              _ = ENNReal.ofReal (Real.negMulLog (p x).toReal) := by
                  rw [Real.negMulLog_def]; ring_nf
        simp_rw [hterm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
          Real.negMulLog_nonneg ENNReal.toReal_nonneg
            (by rw [← p.sum_toReal_eq_one]
                exact Finset.single_le_sum (f := fun x' ↦ (p x').toReal)
                  (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x))]

/-- Cardinality upper bound on finite-input `channelMutualInfo`:
`channelMutualInfo p.toMeasure W ≤ ENNReal.ofReal (Real.log (Fintype.card X))`. -/
theorem channelMutualInfo_le_log_card (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W] :
    channelMutualInfo p.toMeasure W ≤ ENNReal.ofReal (Real.log (Fintype.card X : ℝ)) :=
  (channelMutualInfo_le_pmfShannonEntropyReal p W).trans
    (ENNReal.ofReal_le_ofReal (pmfShannonEntropyReal_le_log_card p))

/-- Finiteness of finite-input `channelMutualInfo` into an arbitrary measurable output space. -/
theorem channelMutualInfo_ne_top_of_finite {X' : Type*} [Finite X'] [MeasurableSpace X']
    [MeasurableSingletonClass X'] (p : PMF X') (W : Kernel X' Y) [IsMarkovKernel W] :
    channelMutualInfo p.toMeasure W ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (@channelMutualInfo_le_log_card X' Y (Fintype.ofFinite X') _ _ _ p W _)

private lemma channelMutualInfo_toReal_eq_sum_rnDeriv (p : PMF X) (W : Kernel X Y)
    [IsMarkovKernel W] :
    (channelMutualInfo p.toMeasure W).toReal =
      ∑ x : X, (p x).toReal * ∫ y, ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal *
        Real.log ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal ∂(W ∘ₘ p.toMeasure) := by
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_pmf_eq_sum,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : p x = 0
      · simp [hx]
      · exact ENNReal.mul_ne_top (p.apply_ne_top x)
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_le_neg_log_of_le_inv p W hx))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p x = 0
  · simp [hx]
  · rw [ENNReal.toReal_mul, toReal_klDiv_eq_integral_rnDeriv_mul_log p W hx]

private lemma sum_toReal_mul_rnDeriv_ae (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W] :
    ∀ᵐ y ∂(W ∘ₘ p.toMeasure),
      ∑ x : X, (p x).toReal * ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal = 1 := by
  let ν := W ∘ₘ p.toMeasure
  let r : X → Y → ℝ := fun x y ↦ ((W x).rnDeriv ν y).toReal
  have hsum_int : Integrable (fun y ↦ ∑ x : X, (p x).toReal * r x y) ν := by
    refine integrable_finsetSum Finset.univ fun x _ ↦ ?_
    by_cases hx : p x = 0
    · simp [hx]
    · exact (integrable_rnDeriv_real p W hx).const_mul _
  refine Integrable.ae_eq_of_forall_setIntegral_eq (fun y ↦ ∑ x : X, (p x).toReal * r x y)
    (fun _ ↦ (1 : ℝ)) hsum_int (integrable_const 1) fun s hs _ ↦ ?_
  have h1 : (∫ y in s, ∑ x : X, (p x).toReal * r x y ∂ν) =
      ∑ x : X, (p x).toReal * ∫ y in s, r x y ∂ν := by
    have hint_term :
        ∀ x ∈ (Finset.univ : Finset X), IntegrableOn (fun y ↦ (p x).toReal * r x y) s ν :=
      fun x _ ↦ by
        by_cases hx : p x = 0
        · simp [hx]
        · exact ((integrable_rnDeriv_real p W hx).const_mul _).integrableOn
    rw [integral_finsetSum _ hint_term]
    exact Finset.sum_congr rfl fun x _ ↦ integral_const_mul _ _
  have h2 : ∀ x : X, (p x).toReal * ∫ y in s, r x y ∂ν = (p x).toReal * (W x).real s := fun x ↦ by
    by_cases hx : p x = 0
    · simp [hx]
    · have hac : W x ≪ ν := Measure.absolutelyContinuous_of_le_smul (le_inv_smul_comp_pmf p W hx)
      have hlt_top : ∀ᵐ y ∂ν.restrict s, (W x).rnDeriv ν y < ∞ :=
        ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _)
      have hid := setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := ν)
        (Measure.measurable_rnDeriv (W x) ν) hlt_top (fun _ ↦ (1 : ℝ)) hs
      simp only [smul_eq_mul, mul_one] at hid
      rw [Measure.withDensity_rnDeriv_eq (W x) ν hac, setIntegral_const, Measure.real_def,
        smul_eq_mul, mul_one] at hid
      rw [← hid, Measure.real_def]
  rw [h1]
  simp_rw [h2, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hbind : ν s = ∑ x : X, p x * W x s := by
    dsimp [ν]
    rw [Measure.bind_apply hs W.aemeasurable, lintegral_pmf_eq_sum]
  rw [hbind, ENNReal.toReal_sum fun x _ ↦
    ENNReal.mul_ne_top (p.apply_ne_top x) (measure_ne_top (W x) s)]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul.symm

private lemma integrable_rnDeriv_mul_gmiScore (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x))
    (s : ℝ) {x : X} (hx : p x ≠ 0) :
    Integrable (fun y ↦ ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal * gmiScore p q s x y)
      (W ∘ₘ p.toMeasure) := by
  let ν := W ∘ₘ p.toMeasure
  have hac : W x ≪ ν := Measure.absolutelyContinuous_of_le_smul (le_inv_smul_comp_pmf p W hx)
  have hlt_top : ∀ᵐ y ∂ν, (W x).rnDeriv ν y < ∞ := Measure.rnDeriv_lt_top _ _
  have hsc_w : Integrable (gmiScore p q s x) (ν.withDensity ((W x).rnDeriv ν)) := by
    rw [Measure.withDensity_rnDeriv_eq (W x) ν hac]
    exact (integrable_compProd_pmf_of_measurable p W
      (ae_measurable_gmiScore_slice p q hqm s)).mp
      (integrable_gmiScore p W q hq hqm hInt s) x hx
  have hmul := (integrable_withDensity_iff_integrable_smul'
    (Measure.measurable_rnDeriv (W x) ν) hlt_top).mp hsc_w
  simpa only [smul_eq_mul] using hmul

private lemma integral_rnDeriv_mul_gmiScore_eq (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (s : ℝ) {x : X} (hx : p x ≠ 0) :
    ∫ y, ((W x).rnDeriv (W ∘ₘ p.toMeasure) y).toReal * gmiScore p q s x y ∂(W ∘ₘ p.toMeasure) =
      ∫ y, gmiScore p q s x y ∂(W x) := by
  let ν := W ∘ₘ p.toMeasure
  have hac : W x ≪ ν := Measure.absolutelyContinuous_of_le_smul (le_inv_smul_comp_pmf p W hx)
  have hlt_top : ∀ᵐ y ∂ν, (W x).rnDeriv ν y < ∞ := Measure.rnDeriv_lt_top _ _
  have hid := integral_withDensity_eq_integral_toReal_smul (μ := ν)
    (Measure.measurable_rnDeriv (W x) ν) hlt_top (gmiScore p q s x)
  simp only [smul_eq_mul] at hid
  rw [Measure.withDensity_rnDeriv_eq (W x) ν hac] at hid
  exact hid.symm

/-- **Bayes-posterior KL bound for `gmiObjective`**:
`gmiObjective p W q s ≤ (channelMutualInfo p.toMeasure W).toReal` for every `s : ℝ`. -/
theorem gmiObjective_le_channelMutualInfo (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x))
    (s : ℝ) :
    gmiObjective p W q s ≤ (channelMutualInfo p.toMeasure W).toReal := by
  let ν := W ∘ₘ p.toMeasure
  let r : X → Y → ℝ := fun x y ↦ ((W x).rnDeriv ν y).toReal
  have hmi_eq := channelMutualInfo_toReal_eq_sum_rnDeriv p W
  have hgmi_eq : gmiObjective p W q s =
      ∑ x : X, (p x).toReal * ∫ y, r x y * gmiScore p q s x y ∂ν := by
    rw [gmiObjective_eq_sum_integral p W q hq hqm hInt s]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : p x = 0
    · simp [hx]
    · rw [integral_rnDeriv_mul_gmiScore_eq p W q s hx]
  have hint_diff : ∀ x : X, p x ≠ 0 →
      Integrable (fun y ↦ r x y * Real.log (r x y) - r x y * gmiScore p q s x y) ν :=
    fun x hx ↦
      (integrable_rnDeriv_mul_log p W hx).sub
        (integrable_rnDeriv_mul_gmiScore p W q hq hqm hInt s hx)
  have hsub : (channelMutualInfo p.toMeasure W).toReal - gmiObjective p W q s =
      ∫ y, ∑ x : X, (p x).toReal * (r x y * Real.log (r x y) - r x y * gmiScore p q s x y) ∂ν := by
    rw [hmi_eq, hgmi_eq, ← Finset.sum_sub_distrib]
    have hterm : ∀ x : X,
        (p x).toReal * ∫ y, r x y * Real.log (r x y) ∂ν -
          (p x).toReal * ∫ y, r x y * gmiScore p q s x y ∂ν =
          ∫ y, (p x).toReal * (r x y * Real.log (r x y) - r x y * gmiScore p q s x y) ∂ν := by
      intro x
      by_cases hx : p x = 0
      · simp [hx]
      · rw [← mul_sub, ← integral_sub (integrable_rnDeriv_mul_log p W hx)
          (integrable_rnDeriv_mul_gmiScore p W q hq hqm hInt s hx), ← integral_const_mul]
    have hsum_eq :
        (∑ x : X, ((p x).toReal * ∫ y, r x y * Real.log (r x y) ∂ν -
          (p x).toReal * ∫ y, r x y * gmiScore p q s x y ∂ν)) =
        ∑ x : X,
          ∫ y, (p x).toReal * (r x y * Real.log (r x y) - r x y * gmiScore p q s x y) ∂ν :=
      Finset.sum_congr rfl fun x _ ↦ hterm x
    rw [hsum_eq, integral_finsetSum]
    intro x _
    by_cases hx : p x = 0
    · simp [hx]
    · exact (hint_diff x hx).const_mul _
  have hae_nn : ∀ᵐ y ∂ν,
      0 ≤ ∑ x : X, (p x).toReal * (r x y * Real.log (r x y) - r x y * gmiScore p q s x y) := by
    filter_upwards [sum_toReal_mul_rnDeriv_ae p W] with y hy_sum
    let u : X → ℝ := fun x ↦ (p x).toReal * r x y
    let Zq : ℝ := ∑ x' : X, (p x').toReal * (q x' y) ^ s
    have hZq_pos : 0 < Zq := by
      obtain ⟨x₀, hx₀⟩ := p.support_nonempty
      exact Finset.sum_pos' (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_pos_of_pos (hq x' y) s).le) ⟨x₀, Finset.mem_univ x₀,
          mul_pos (ENNReal.toReal_pos ((p.mem_support_iff x₀).mp hx₀) (p.apply_ne_top x₀))
            (Real.rpow_pos_of_pos (hq x₀ y) s)⟩
    let v : X → ℝ := fun x ↦ (p x).toReal * (q x y) ^ s / Zq
    have hkl_nn : 0 ≤ discreteKLDiv u v := by
      refine discreteKLDiv_nonneg
        (fun x ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun x ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_pos_of_pos (hq x y) s).le) hZq_pos.le)
        hy_sum
        (by dsimp [v]; rw [← Finset.sum_div, div_self hZq_pos.ne'])
        (fun x hv ↦ ?_)
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right hZq_pos.ne') with hp0 | hq0
      · simp [u, hp0]
      · exact False.elim ((Real.rpow_pos_of_pos (hq x y) s).ne' hq0)
    have hkl_eq : discreteKLDiv u v =
        ∑ x : X, (p x).toReal * (r x y * Real.log (r x y) - r x y * gmiScore p q s x y) := by
      rw [discreteKLDiv_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : p x = 0
      · simp [u, hx]
      · by_cases hrx : r x y = 0
        · simp [u, hrx]
        · have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
          have hrx_pos : 0 < r x y := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hrx)
          have hq_pos : 0 < (q x y) ^ s / Zq :=
            div_pos (Real.rpow_pos_of_pos (hq x y) s) hZq_pos
          have huv : u x / v x = r x y / ((q x y) ^ s / Zq) := by
            dsimp [u, v]
            field_simp [hpx_pos.ne', hZq_pos.ne']
          rw [huv, Real.log_div hrx_pos.ne' hq_pos.ne', Real.log_div
            (Real.rpow_pos_of_pos (hq x y) s).ne' hZq_pos.ne', Real.log_rpow (hq x y),
            ← gmiScore_def]
          dsimp [u]
          ring
    linarith
  have hint_nn : 0 ≤ (channelMutualInfo p.toMeasure W).toReal - gmiObjective p W q s := by
    rw [hsub]
    exact integral_nonneg_of_ae hae_nn
  linarith

/-- **Upper bound of GMI by mutual information**:
`gmi p W q ≤ (channelMutualInfo p.toMeasure W).toReal`. -/
theorem gmi_le_channelMutualInfo (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x)) :
    gmi p W q ≤ (channelMutualInfo p.toMeasure W).toReal := by
  rw [gmi_def]
  exact csSup_le ⟨gmiObjective p W q 0, ⟨0, le_rfl, rfl⟩⟩ fun _ ⟨s, _, hs⟩ ↦
    hs ▸ gmiObjective_le_channelMutualInfo p W q hq hqm hInt s

/-- `BddAbove` certificate for `s ↦ gmiObjective p W q s` on `Set.Ici 0`. -/
theorem bddAbove_gmiObjective (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x)) :
    BddAbove ((fun s : ℝ ↦ gmiObjective p W q s) '' Set.Ici 0) :=
  ⟨(channelMutualInfo p.toMeasure W).toReal, fun _ ⟨s, _, hs⟩ ↦
    hs ▸ gmiObjective_le_channelMutualInfo p W q hq hqm hInt s⟩

/-- **Attainment of matched mutual information at `s = 1`**: when `W x` has measurable positive
density `w x` w.r.t. a reference measure `ρ` and `q x y = c y * w x y` (`0 < c y`),
`gmiObjective p W q 1 = (channelMutualInfo p.toMeasure W).toReal`. -/
theorem gmiObjective_one_eq_channelMutualInfo_of_density (p : PMF X) (W : Kernel X Y)
    [IsMarkovKernel W] (ρ : Measure Y) (w : X → Y → ℝ)
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_meas : ∀ x, Measurable (w x))
    (hW : ∀ x, W x = ρ.withDensity (fun y ↦ ENNReal.ofReal (w x y)))
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (c : Y → ℝ) (hc : ∀ y, 0 < c y) (hq_eq : ∀ x y, q x y = c y * w x y)
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x)) :
    gmiObjective p W q 1 = (channelMutualInfo p.toMeasure W).toReal := by
  let ν := W ∘ₘ p.toMeasure
  let wbar : Y → ℝ := fun y ↦ ∑ x' : X, (p x').toReal * w x' y
  have hwbar_meas : Measurable wbar :=
    Finset.measurable_sum _ fun x' _ ↦ measurable_const.mul (hw_meas x')
  have hwbar_pos : ∀ y : Y, 0 < wbar y := fun y ↦ by
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    have hpx₀ : 0 < (p x₀).toReal :=
      ENNReal.toReal_pos ((p.mem_support_iff x₀).mp hx₀) (p.apply_ne_top x₀)
    have hwx₀ : 0 < w x₀ y := by
      have hq0 := hq x₀ y
      rw [hq_eq] at hq0
      exact pos_of_mul_pos_right hq0 (hc y).le
    exact Finset.sum_pos' (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nonneg x' y))
      ⟨x₀, Finset.mem_univ x₀, mul_pos hpx₀ hwx₀⟩
  have hν_eq : ν = ρ.withDensity (fun y ↦ ENNReal.ofReal (wbar y)) := by
    ext s hs
    have hbind : ν s = ∑ x' : X, p x' * W x' s := by
      dsimp [ν]
      rw [Measure.bind_apply hs W.aemeasurable, lintegral_pmf_eq_sum]
    rw [hbind, withDensity_apply _ hs]
    have hterm : ∀ x' : X, p x' * W x' s =
        ∫⁻ y in s, ENNReal.ofReal ((p x').toReal * w x' y) ∂ρ := fun x' ↦ by
      rw [hW x', withDensity_apply _ hs,
        ← lintegral_const_mul (p x') (f := fun y ↦ ENNReal.ofReal (w x' y))
          (ENNReal.measurable_ofReal.comp (hw_meas x'))]
      refine lintegral_congr fun y ↦ ?_
      calc p x' * ENNReal.ofReal (w x' y)
          = ENNReal.ofReal (p x').toReal * ENNReal.ofReal (w x' y) := by
            rw [ENNReal.ofReal_toReal (p.apply_ne_top x')]
        _ = ENNReal.ofReal ((p x').toReal * w x' y) := by
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    simp_rw [hterm]
    rw [← lintegral_finsetSum Finset.univ (f := fun x' y ↦ ENNReal.ofReal ((p x').toReal * w x' y))
      fun x' _ ↦ ENNReal.measurable_ofReal.comp (measurable_const.mul (hw_meas x'))]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun x' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hw_nonneg x' y)]
  have hrn_eq : ∀ x : X, p x ≠ 0 →
      ∀ᵐ y ∂ν, ((W x).rnDeriv ν y).toReal = w x y / wbar y := by
    intro x _
    have hquot_meas : Measurable (fun y ↦ ENNReal.ofReal (w x y / wbar y)) :=
      ENNReal.measurable_ofReal.comp ((hw_meas x).div hwbar_meas)
    have hWx_wd : W x = ν.withDensity (fun y ↦ ENNReal.ofReal (w x y / wbar y)) := by
      rw [hW x, hν_eq, ← withDensity_mul ρ (f := fun y ↦ ENNReal.ofReal (wbar y))
        (g := fun y ↦ ENNReal.ofReal (w x y / wbar y))
        (ENNReal.measurable_ofReal.comp hwbar_meas) hquot_meas]
      congr 1
      funext y
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hwbar_pos y).le,
        mul_div_cancel₀ (w x y) (hwbar_pos y).ne']
    have hrn := ν.rnDeriv_withDensity hquot_meas
    rw [← hWx_wd] at hrn
    filter_upwards [hrn] with y hy
    rw [hy, ENNReal.toReal_ofReal (div_nonneg (hw_nonneg x y) (hwbar_pos y).le)]
  have hscore_one : ∀ x : X, ∀ y : Y,
      gmiScore p q 1 x y = Real.log (w x y / wbar y) := fun x y ↦ by
    have hwx : 0 < w x y := pos_of_mul_pos_right (hq_eq x y ▸ hq x y) (hc y).le
    rw [gmiScore_def, one_mul]
    have hsum : (∑ x' : X, (p x').toReal * (q x' y) ^ (1 : ℝ)) = c y * wbar y := by
      simp_rw [Real.rpow_one, hq_eq]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x' _ ↦ by ring
    rw [hsum, hq_eq x y, Real.log_mul (hc y).ne' hwx.ne',
      Real.log_mul (hc y).ne' (hwbar_pos y).ne', Real.log_div hwx.ne' (hwbar_pos y).ne']
    ring
  refine le_antisymm (gmiObjective_le_channelMutualInfo p W q hq hqm hInt 1) ?_
  rw [channelMutualInfo_toReal_eq_sum_rnDeriv p W,
    gmiObjective_eq_sum_integral p W q hq hqm hInt 1]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : p x = 0
  · simp [hx]
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← integral_rnDeriv_mul_gmiScore_eq p W q 1 hx]
    refine le_of_eq (integral_congr_ae ?_).symm
    filter_upwards [hrn_eq x hx] with y hy
    rw [hscore_one x y, ← hy]

/-- When `q x y = c y * w x y` (`0 < c y`), GMI equals the channel mutual information
`(channelMutualInfo p.toMeasure W).toReal`. -/
theorem gmi_eq_channelMutualInfo_of_density (p : PMF X) (W : Kernel X Y) [IsMarkovKernel W]
    (ρ : Measure Y) (w : X → Y → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : ∀ x, Measurable (w x))
    (hW : ∀ x, W x = ρ.withDensity (fun y ↦ ENNReal.ofReal (w x y)))
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hqm : ∀ x', Measurable (q x'))
    (c : Y → ℝ) (hc : ∀ y, 0 < c y) (hq_eq : ∀ x y, q x y = c y * w x y)
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x)) :
    gmi p W q = (channelMutualInfo p.toMeasure W).toReal := by
  refine le_antisymm (gmi_le_channelMutualInfo p W q hq hqm hInt) ?_
  rw [← gmiObjective_one_eq_channelMutualInfo_of_density p W ρ w hw_nonneg hw_meas hW q hq hqm c
    hc hq_eq hInt]
  exact gmiObjective_le_gmi (bddAbove_gmiObjective p W q hq hqm hInt) zero_le_one

end FintypeInputKL

end KullbackLeiblerUpperBound

section Witness

/-- Non-vacuity and strict-gap witness on a continuous-output binary Gaussian channel: under a
constant mismatched metric `q _ _ = 1`, `gmi = 0 < (channelMutualInfo p.toMeasure W).toReal`. -/
theorem exists_gmi_strict_lt_channelMutualInfo_witness :
    ∃ (p : PMF Bool) (W : Kernel Bool ℝ) (q : Bool → ℝ → ℝ),
      IsMarkovKernel W ∧ (∀ x y, 0 < q x y) ∧
        gmi p W q < (channelMutualInfo p.toMeasure W).toReal := by
  let p : PMF Bool := PMF.uniformFintype Bool
  let W : Kernel Bool ℝ :=
    { toFun := fun b ↦ if b then gaussianReal 1 1 else gaussianReal 0 1
      measurable' := Measurable.of_discrete }
  have hW : IsMarkovKernel W :=
    ⟨fun b ↦ by dsimp [W]; split_ifs <;> infer_instance⟩
  let q : Bool → ℝ → ℝ := fun _ _ ↦ 1
  have hq : ∀ x y, 0 < q x y := fun _ _ ↦ zero_lt_one
  have hgmi : gmi p W q = 0 := gmi_const_metric p W zero_lt_one
  have hmi_pos : 0 < (channelMutualInfo p.toMeasure W).toReal := by
    refine ENNReal.toReal_pos ?_ (channelMutualInfo_ne_top_of_finite p W)
    intro h0
    have hae := channelMutualInfo_eq_zero_iff_ae_eq.mp h0
    have ht : W true = W ∘ₘ p.toMeasure := by
      have hp_t : p true ≠ 0 := by simp [p, PMF.uniformFintype_apply]
      rw [ae_pmf_iff] at hae
      exact hae true hp_t
    have hf : W false = W ∘ₘ p.toMeasure := by
      have hp_f : p false ≠ 0 := by simp [p, PMF.uniformFintype_apply]
      rw [ae_pmf_iff] at hae
      exact hae false hp_f
    have heq : gaussianReal 1 1 = gaussianReal 0 1 := by
      simpa [W] using ht.trans hf.symm
    have hmean := (gaussianReal_ext_iff.mp heq).1
    norm_num at hmean
  exact ⟨p, W, q, hW, hq, hgmi.symm ▸ hmi_pos⟩

end Witness

end InformationTheory

end
