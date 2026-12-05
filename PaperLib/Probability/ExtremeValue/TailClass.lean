module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import PaperLib.Probability.ExtremeValue.VonMises
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Exponential.Hazard
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Weibull.Hazard

/-!
# Tail-Heaviness Classes, Extreme-Value Tail Relations, and Cumulative-Hazard Elasticity

Functional tail-comparison relations (`HasInfiniteRightEndpoint`, `HasSameTail`, `HasLighterTail`),
asymptotic tail-heaviness classes (`HasWeibullTailIndex`, `IsLogWeibullTail`, `IsSuperHeavyTailed`),
canonical parametric CDFs (`logWeibullCdf`, `logParetoCdf`), and smooth cumulative-hazard
elasticity predicates (`HasWeibullHazardElasticity`, `HasLogWeibullHazardElasticity`,
`HasFrechetHazardElasticity`, `HasLogParetoHazardElasticity`) bridged to `ProbabilityTheory.cdf`,
`ProbabilityTheory.rightEndpoint`, `InMaxDomainOfAttraction`, `Asymptotics.IsRegularlyVarying`,
and canonical `Mathlib`/`TauCeti` probability laws.

## Main declarations

* `ProbabilityTheory.HasInfiniteRightEndpoint`, `ProbabilityTheory.HasSameTail`,
  `ProbabilityTheory.HasLighterTail`: functional right-endpoint infinitude, eventual tail equality,
  and strict tail dominance with bridges to `ProbabilityTheory.rightEndpoint` and canonical laws.
* `ProbabilityTheory.HasWeibullTailIndex`, `ProbabilityTheory.IsLogWeibullTail`,
  `ProbabilityTheory.IsSuperHeavyTailed`: Weibull-type, log-Weibull-type, and super-heavy tail
  classes, index uniqueness, invariance under `HasSameTail`, Fréchet-MDA dominance, and canonical
  distribution witnesses.
* `ProbabilityTheory.logWeibullCdf`, `ProbabilityTheory.logParetoCdf`: canonical continuous CDFs
  with log-Weibull and log-Pareto (super-heavy) tails.
* `ProbabilityTheory.HasWeibullHazardElasticity`,
  `ProbabilityTheory.HasLogWeibullHazardElasticity`,
  `ProbabilityTheory.HasFrechetHazardElasticity`,
  `ProbabilityTheory.HasLogParetoHazardElasticity`: smooth cumulative-hazard elasticity predicates,
  implications to `HasWeibullTailIndex` and `IsLogWeibullTail`, and canonical law verifications.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Tail Comparison Relations -/

section TailRelations

/-- A function `F : ℝ → ℝ` has an infinite right endpoint if `F x < 1` for every `x : ℝ`. -/
def HasInfiniteRightEndpoint (F : ℝ → ℝ) : Prop := ∀ x : ℝ, F x < 1

@[simp, grind =] theorem hasInfiniteRightEndpoint_iff {F : ℝ → ℝ} :
    HasInfiniteRightEndpoint F ↔ ∀ x : ℝ, F x < 1 := Iff.rfl

/-- If `F` has an infinite right endpoint, then `1 - F x > 0` for every `x : ℝ`. -/
theorem HasInfiniteRightEndpoint.one_sub_pos {F : ℝ → ℝ} (hF : HasInfiniteRightEndpoint F)
    (x : ℝ) : 0 < 1 - F x := sub_pos.mpr (hF x)

/-- For any measure `μ` on `ℝ`, `HasInfiniteRightEndpoint (cdf μ)` holds iff `rightEndpoint μ = ⊤`.
-/
theorem hasInfiniteRightEndpoint_cdf_iff_rightEndpoint_eq_top (μ : Measure ℝ) :
    HasInfiniteRightEndpoint (cdf μ) ↔ rightEndpoint μ = ⊤ := (rightEndpoint_eq_top_iff μ).symm

/-- Every positive-rate exponential law has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_cdf_expMeasure {r : ℝ} (hr : 0 < r) :
    HasInfiniteRightEndpoint (cdf (expMeasure r)) := cdf_expMeasure_lt_one hr

/-- Every non-degenerate Gaussian law has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasInfiniteRightEndpoint (cdf (gaussianReal m v)) := cdf_gaussianReal_lt_one m hv

/-- Every valid Weibull law has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_cdf_weibullMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    HasInfiniteRightEndpoint (cdf (weibullMeasure k lam)) := cdf_weibullMeasure_lt_one hk hlam

/-- Every positive-variance log-normal law has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_cdf_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasInfiniteRightEndpoint (cdf (logNormalMeasure m v)) := cdf_logNormalMeasure_lt_one m hv

/-- Every valid Pareto law has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_cdf_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    HasInfiniteRightEndpoint (cdf (paretoMeasure x₀ α)) :=
  (hasInfiniteRightEndpoint_cdf_iff_rightEndpoint_eq_top _).mpr (rightEndpoint_paretoMeasure hx₀ hα)

/-- Every non-degenerate Cauchy law has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_cdf_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    HasInfiniteRightEndpoint (cdf (cauchyMeasure x₀ γ)) := fun x ↦ by
  rw [cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ x]
  have hdiv : arctan ((x - x₀) / (γ : ℝ)) / π < 1 / 2 := by
    rw [div_lt_div_iff₀ pi_pos two_pos]; linarith [arctan_lt_pi_div_two ((x - x₀) / (γ : ℝ))]
  linarith

/-- Every non-degenerate uniform law fails `HasInfiniteRightEndpoint`. -/
theorem not_hasInfiniteRightEndpoint_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    ¬ HasInfiniteRightEndpoint (cdf (uniformMeasure a b)) := fun h ↦ by
  have hb := h b
  rw [cdf_uniformMeasure hab b, ite_eq_right hab.not_ge, ite_eq_left le_rfl] at hb
  exact lt_irrefl 1 hb

/-- Every Dirac point mass fails `HasInfiniteRightEndpoint`. -/
theorem not_hasInfiniteRightEndpoint_cdf_dirac (a : ℝ) :
    ¬ HasInfiniteRightEndpoint (cdf (Measure.dirac a)) := fun h ↦ by
  have ha := h a; rw [cdf_dirac a a, ite_eq_left le_rfl] at ha; exact lt_irrefl 1 ha

/-- Two functions `F, G : ℝ → ℝ` have the same right tail if they agree above some threshold. -/
def HasSameTail (F G : ℝ → ℝ) : Prop := ∃ x₀ : ℝ, ∀ x > x₀, F x = G x

@[simp, grind =] theorem hasSameTail_iff {F G : ℝ → ℝ} :
    HasSameTail F G ↔ ∃ x₀ : ℝ, ∀ x > x₀, F x = G x := Iff.rfl

/-- `HasSameTail F G` is equivalent to eventual equality along `atTop`. -/
theorem hasSameTail_iff_eventuallyEq {F G : ℝ → ℝ} : HasSameTail F G ↔ F =ᶠ[atTop] G := by
  constructor
  · rintro ⟨x₀, hx₀⟩; exact (eventually_gt_atTop x₀).mono fun x hx ↦ hx₀ x hx
  · intro h; obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp h; exact ⟨x₀, fun x hx ↦ hx₀ x hx.le⟩

/-- Reflexivity of `HasSameTail`. -/
theorem HasSameTail.refl (F : ℝ → ℝ) : HasSameTail F F := ⟨0, fun _ _ ↦ rfl⟩

/-- Symmetry of `HasSameTail`. -/
theorem HasSameTail.symm {F G : ℝ → ℝ} (h : HasSameTail F G) : HasSameTail G F :=
  let ⟨x₀, hx₀⟩ := h; ⟨x₀, fun x hx ↦ (hx₀ x hx).symm⟩

/-- Transitivity of `HasSameTail`. -/
theorem HasSameTail.trans {F G H : ℝ → ℝ} (h₁ : HasSameTail F G) (h₂ : HasSameTail G H) :
    HasSameTail F H :=
  let ⟨x₁, hx₁⟩ := h₁; let ⟨x₂, hx₂⟩ := h₂
  ⟨max x₁ x₂, fun x hx ↦ (hx₁ x ((le_max_left x₁ x₂).trans_lt hx)).trans
    (hx₂ x ((le_max_right x₁ x₂).trans_lt hx))⟩

/-- `HasSameTail` is an equivalence relation on `ℝ → ℝ`. -/
theorem equivalence_hasSameTail : Equivalence HasSameTail :=
  ⟨HasSameTail.refl, HasSameTail.symm, HasSameTail.trans⟩

/-- Eventual tail equality transfers `HasInfiniteRightEndpoint` to any monotone function. -/
theorem HasSameTail.hasInfiniteRightEndpoint {F G : ℝ → ℝ} (h : HasSameTail F G)
    (hG_mono : Monotone G) (hF : HasInfiniteRightEndpoint F) : HasInfiniteRightEndpoint G := by
  obtain ⟨x₀, hx₀⟩ := h; intro y; let z : ℝ := max y x₀ + 1
  calc G y ≤ G z := hG_mono (by dsimp [z]; linarith [le_max_left y x₀])
    _ = F z := (hx₀ z (by dsimp [z]; linarith [le_max_right y x₀])).symm
    _ < 1 := hF z

/-- Eventual tail equality preserves `HasInfiniteRightEndpoint` between monotone functions. -/
theorem hasSameTail_hasInfiniteRightEndpoint_iff {F G : ℝ → ℝ} (h : HasSameTail F G)
    (hF_mono : Monotone F) (hG_mono : Monotone G) :
    HasInfiniteRightEndpoint F ↔ HasInfiniteRightEndpoint G :=
  ⟨h.hasInfiniteRightEndpoint hG_mono, h.symm.hasInfiniteRightEndpoint hF_mono⟩

/-- Eventual tail equality transfers limits at `+∞`. -/
theorem HasSameTail.tendsto_atTop {F G : ℝ → ℝ} {L : ℝ} (h : HasSameTail F G)
    (hF : Tendsto F atTop (𝓝 L)) : Tendsto G atTop (𝓝 L) :=
  hF.congr' (hasSameTail_iff_eventuallyEq.mp h)

/-- Eventual tail equality preserves limits at `+∞`. -/
theorem hasSameTail_tendsto_atTop_iff {F G : ℝ → ℝ} {L : ℝ} (h : HasSameTail F G) :
    Tendsto F atTop (𝓝 L) ↔ Tendsto G atTop (𝓝 L) :=
  ⟨h.tendsto_atTop, h.symm.tendsto_atTop⟩

/-- `H` has a strictly lighter right tail than `G` if `1 - G x > 0` eventually and
`(1 - H x) / (1 - G x) → 0` as `x → +∞`. -/
def HasLighterTail (H G : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < 1 - G x) ∧ Tendsto (fun x ↦ (1 - H x) / (1 - G x)) atTop (𝓝 0)

@[simp, grind =] theorem hasLighterTail_iff {H G : ℝ → ℝ} :
    HasLighterTail H G ↔
      (∀ᶠ x in atTop, 0 < 1 - G x) ∧ Tendsto (fun x ↦ (1 - H x) / (1 - G x)) atTop (𝓝 0) :=
  Iff.rfl

/-- No function has a strictly lighter right tail than itself. -/
theorem not_hasLighterTail_self (F : ℝ → ℝ) : ¬ HasLighterTail F F := by
  rintro ⟨hpos, hlim⟩
  have h1 : Tendsto (fun x ↦ (1 - F x) / (1 - F x)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hpos.mono fun _ hx ↦ (div_self hx.ne').symm)
  exact one_ne_zero (tendsto_nhds_unique h1 hlim)

/-- `HasLighterTail` is asymmetric. -/
theorem HasLighterTail.asymm {H G : ℝ → ℝ} (hHG : HasLighterTail H G) :
    ¬ HasLighterTail G H := fun hGH ↦ by
  have hprod : Tendsto (fun x ↦ ((1 - H x) / (1 - G x)) * ((1 - G x) / (1 - H x))) atTop
      (𝓝 0) := by simpa using hHG.2.mul hGH.2
  have h1 : Tendsto (fun x ↦ ((1 - H x) / (1 - G x)) * ((1 - G x) / (1 - H x))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hHG.1, hGH.1] with x hG hH; field_simp [hG.ne', hH.ne'])
  exact one_ne_zero (tendsto_nhds_unique h1 hprod)

/-- `HasLighterTail` is transitive. -/
theorem HasLighterTail.trans {F G H : ℝ → ℝ} (hFG : HasLighterTail F G)
    (hGH : HasLighterTail G H) : HasLighterTail F H := by
  refine ⟨hGH.1, (by simpa using hFG.2.mul hGH.2 :
    Tendsto (fun x ↦ ((1 - F x) / (1 - G x)) * ((1 - G x) / (1 - H x))) atTop (𝓝 0)).congr' ?_⟩
  filter_upwards [hFG.1] with x hG; field_simp [hG.ne']

/-- `HasLighterTail` is invariant under `HasSameTail` in its left argument. -/
theorem HasLighterTail.congr_left {H₁ H₂ G : ℝ → ℝ} (h : HasSameTail H₁ H₂)
    (hHG : HasLighterTail H₁ G) : HasLighterTail H₂ G :=
  ⟨hHG.1, hHG.2.congr' (by filter_upwards [hasSameTail_iff_eventuallyEq.mp h] with x hx; rw [hx])⟩

/-- `HasLighterTail` is invariant under `HasSameTail` in its right argument. -/
theorem HasLighterTail.congr_right {H G₁ G₂ : ℝ → ℝ} (h : HasSameTail G₁ G₂)
    (hHG : HasLighterTail H G₁) : HasLighterTail H G₂ := by
  have heq := hasSameTail_iff_eventuallyEq.mp h
  exact ⟨by filter_upwards [hHG.1, heq] with x hpos hx; rwa [← hx],
    hHG.2.congr' (by filter_upwards [heq] with x hx; rw [hx])⟩

/-- `HasLighterTail` respects `HasSameTail` in both arguments. -/
theorem hasLighterTail_congr {H₁ H₂ G₁ G₂ : ℝ → ℝ} (hH : HasSameTail H₁ H₂)
    (hG : HasSameTail G₁ G₂) : HasLighterTail H₁ G₁ ↔ HasLighterTail H₂ G₂ :=
  ⟨fun h ↦ (h.congr_left hH).congr_right hG, fun h ↦ (h.congr_left hH.symm).congr_right hG.symm⟩

/-- An exponential law of larger rate has a strictly lighter right tail than one of smaller rate. -/
theorem hasLighterTail_cdf_expMeasure_of_lt {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : r₂ < r₁) : HasLighterTail (cdf (expMeasure r₁)) (cdf (expMeasure r₂)) := by
  refine ⟨Eventually.of_forall fun x ↦ sub_pos.mpr (cdf_expMeasure_lt_one hr₂ x),
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(r₁ - r₂) < 0)))
      |>.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_apply, id_eq]
  rw [cdf_expMeasure_eq hr₁ x, cdf_expMeasure_eq hr₂ x, ite_eq_left hx, ite_eq_left hx,
    sub_sub_cancel, sub_sub_cancel, ← exp_sub]; congr 1; ring

/-- Every exponential law has a strictly lighter right tail than every Pareto law. -/
theorem hasLighterTail_cdf_expMeasure_paretoMeasure {r x₀ α : ℝ} (hr : 0 < r) (hx₀ : 0 < x₀)
    (hα : 0 < α) : HasLighterTail (cdf (expMeasure r)) (cdf (paretoMeasure x₀ α)) := by
  refine ⟨Eventually.of_forall fun x ↦
    (hasInfiniteRightEndpoint_cdf_paretoMeasure hx₀ hα).one_sub_pos x, ?_⟩
  have hexp : Tendsto (fun x : ℝ ↦ exp (r * x) / (r * x) ^ α) atTop atTop :=
    (tendsto_exp_div_rpow_atTop α).comp (tendsto_id.const_mul_atTop hr)
  refine (by simpa using (tendsto_inv_atTop_zero.comp hexp).const_mul ((r * x₀) ^ α)⁻¹ :
    Tendsto (fun x : ℝ ↦ ((r * x₀) ^ α)⁻¹ * (exp (r * x) / (r * x) ^ α)⁻¹) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (max 0 x₀)] with x hx
  have hx0 : 0 ≤ x := (le_max_left 0 x₀).trans hx
  have hxx₀ : x₀ ≤ x := (le_max_right 0 x₀).trans hx
  have hx_pos : 0 < x := hx₀.trans_le hxx₀
  rw [cdf_expMeasure_eq hr x, ite_eq_left hx0, sub_sub_cancel,
    cdf_paretoMeasure_eq hx₀ hα x, ite_eq_right (not_lt.mpr hxx₀), sub_sub_cancel,
    inv_div, exp_neg, div_rpow hx₀.le hx_pos.le, mul_rpow hr.le hx₀.le, mul_rpow hr.le hx_pos.le]
  field_simp [(rpow_pos_of_pos hx₀ α).ne', (rpow_pos_of_pos hr α).ne',
    (rpow_pos_of_pos hx_pos α).ne', (exp_pos (r * x)).ne']

/-- No Pareto law has a strictly lighter right tail than an exponential law. -/
theorem not_hasLighterTail_cdf_paretoMeasure_expMeasure {r x₀ α : ℝ} (hr : 0 < r) (hx₀ : 0 < x₀)
    (hα : 0 < α) : ¬ HasLighterTail (cdf (paretoMeasure x₀ α)) (cdf (expMeasure r)) :=
  (hasLighterTail_cdf_expMeasure_paretoMeasure hr hx₀ hα).asymm

end TailRelations

/-! ### 2. Weibull-Type, Log-Weibull-Type, and Super-Heavy Tail Classes -/

section TailClasses
private theorem log_pos_of_exp_one_lt {x : ℝ} (hx : exp 1 < x) : 0 < Real.log x := by
  have := Real.log_lt_log (exp_pos 1) hx; rw [log_exp] at this; linarith

private theorem continuous_piecewise_zero_left {a : ℝ} {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici a)) (hga : g a = 0)
    (hle : ∀ x ≤ a, f x = 0) (hlt : ∀ x > a, f x = g x) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x a with hx | rfl | hx
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      ((eventually_lt_nhds hx).mono fun y hy ↦ (hle y hy.le).symm)
  · have hleft : ContinuousWithinAt f (Iic x) x :=
      (continuousOn_const (c := (0 : ℝ)) x le_rfl).congr (fun y hy ↦ hle y hy) (hle x le_rfl)
    have hright : ContinuousWithinAt f (Ici x) x := by
      refine (hg x le_rfl).congr (fun y hy ↦ ?_) (by rw [hle x le_rfl, hga])
      rcases eq_or_lt_of_le hy with rfl | hlt'
      · rw [hle x le_rfl, hga]
      · exact hlt y hlt'
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · exact (hg.continuousAt (Ici_mem_nhds hx)).congr
      ((eventually_gt_nhds hx).mono fun y hy ↦ (hlt y hy).symm)

private theorem isCdf_piecewise_zero_left {a : ℝ} {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_mono : MonotoneOn g (Ici a)) (hga : g a = 0) (hg_top : Tendsto g atTop (𝓝 1))
    (hle : ∀ x ≤ a, f x = 0) (hlt : ∀ x > a, f x = g x) : IsCdf f := by
  refine isCdf_iff.mpr ⟨?_, fun x ↦ hf_cont.continuousAt.continuousWithinAt,
    tendsto_const_nhds.congr' ((eventually_le_atBot a).mono fun x hx ↦ (hle x hx).symm),
    hg_top.congr' ((eventually_gt_atTop a).mono fun x hx ↦ (hlt x hx).symm)⟩
  intro x y hxy
  by_cases hx : x ≤ a
  · rw [hle x hx]; by_cases hy : y ≤ a
    · rw [hle y hy]
    · have hya : a < y := not_le.mp hy
      rw [hlt y hya, ← hga]; exact hg_mono le_rfl hya.le hya.le
  · have hxa : a < x := not_le.mp hx
    rw [hlt x hxa, hlt y (hxa.trans_le hxy)]; exact hg_mono hxa.le (hxa.trans_le hxy).le hxy

/-- `F : ℝ → ℝ` has Weibull-type tail index `θ > 0` if `F` has an infinite right endpoint and
`log (1 - F (lam * x)) / log (1 - F x) → lam ^ θ` as `x → +∞` for every `lam > 0`. -/
def HasWeibullTailIndex (F : ℝ → ℝ) (θ : ℝ) : Prop :=
  0 < θ ∧ HasInfiniteRightEndpoint F ∧
    ∀ lam > (0 : ℝ), Tendsto (fun x ↦ Real.log (1 - F (lam * x)) / Real.log (1 - F x))
      atTop (𝓝 (lam ^ θ))

@[simp, grind =] theorem hasWeibullTailIndex_iff {F : ℝ → ℝ} {θ : ℝ} :
    HasWeibullTailIndex F θ ↔ 0 < θ ∧ HasInfiniteRightEndpoint F ∧
      ∀ lam > (0 : ℝ), Tendsto (fun x ↦ Real.log (1 - F (lam * x)) / Real.log (1 - F x))
        atTop (𝓝 (lam ^ θ)) := Iff.rfl

/-- The Weibull-type tail index `θ` of a function `F` is unique. -/
theorem HasWeibullTailIndex.eq {F : ℝ → ℝ} {θ₁ θ₂ : ℝ} (h₁ : HasWeibullTailIndex F θ₁)
    (h₂ : HasWeibullTailIndex F θ₂) : θ₁ = θ₂ :=
  (rpow_right_inj two_pos (by norm_num)).mp
    (tendsto_nhds_unique (h₁.2.2 2 two_pos) (h₂.2.2 2 two_pos))

/-- `HasWeibullTailIndex` is transferred across `HasSameTail` to any monotone function. -/
theorem HasWeibullTailIndex.congr {F G : ℝ → ℝ} {θ : ℝ} (hFG : HasSameTail F G)
    (hG_mono : Monotone G) (hF : HasWeibullTailIndex F θ) : HasWeibullTailIndex G θ := by
  have ⟨x₀, hx₀⟩ := hFG
  refine ⟨hF.1, hFG.hasInfiniteRightEndpoint hG_mono hF.2.1, fun lam hlam ↦ (hF.2.2 lam hlam).congr'
    ?_⟩
  filter_upwards [eventually_gt_atTop (max x₀ (x₀ / lam))] with x hx
  have hx2 : x₀ < lam * x := by
    have hdiv := (div_lt_iff₀ hlam).mp ((le_max_right _ _).trans_lt hx); linarith
  rw [hx₀ (lam * x) hx2, hx₀ x ((le_max_left _ _).trans_lt hx)]

/-- `HasWeibullTailIndex` is invariant under `HasSameTail` between monotone functions. -/
theorem hasWeibullTailIndex_congr {F G : ℝ → ℝ} {θ : ℝ} (hFG : HasSameTail F G)
    (hF_mono : Monotone F) (hG_mono : Monotone G) :
    HasWeibullTailIndex F θ ↔ HasWeibullTailIndex G θ :=
  ⟨fun h ↦ h.congr hFG hG_mono, fun h ↦ h.congr hFG.symm hF_mono⟩

/-- For any `IsCdf F` with Weibull tail index `θ`, `-log (1 - F x)` is regularly varying of
index `θ`. -/
theorem HasWeibullTailIndex.isRegularlyVarying_neg_log {F : ℝ → ℝ} {θ : ℝ} (hCdf : IsCdf F)
    (hF : HasWeibullTailIndex F θ) :
    Asymptotics.IsRegularlyVarying (fun x ↦ -Real.log (1 - F x)) θ := by
  refine Asymptotics.isRegularlyVarying_iff.mpr ⟨?_, fun lam hlam ↦
    (hF.2.2 lam hlam).congr fun _ ↦ (neg_div_neg_eq _ _).symm⟩
  filter_upwards [(hF.2.2 2 two_pos).eventually (Ioi_mem_nhds (rpow_pos_of_pos two_pos θ))]
    with x hx
  have hne : Real.log (1 - F x) ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hx; exact lt_irrefl 0 hx
  exact neg_pos.mpr (lt_of_le_of_ne
    (log_nonpos (hF.2.1.one_sub_pos x).le (by linarith [hCdf.nonneg x])) hne)

/-- Every valid Weibull law `weibullMeasure k lam` has Weibull tail index `k`. -/
theorem hasWeibullTailIndex_cdf_weibullMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    HasWeibullTailIndex (cdf (weibullMeasure k lam)) k := by
  refine ⟨hk, hasInfiniteRightEndpoint_cdf_weibullMeasure hk hlam, fun c hc ↦
    tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [cdf_weibullMeasure_eq hk hlam (c * x), cdf_weibullMeasure_eq hk hlam x,
    ite_eq_right (mul_pos hc hx).not_ge, ite_eq_right hx.not_ge, sub_sub_cancel, sub_sub_cancel,
    log_exp, log_exp, neg_div_neg_eq, mul_div_assoc, mul_rpow hc.le (div_pos hx hlam).le,
    mul_div_cancel_right₀ _ (rpow_pos_of_pos (div_pos hx hlam) k).ne']

/-- Every positive-rate exponential law `expMeasure r` has Weibull tail index `1`. -/
theorem hasWeibullTailIndex_cdf_expMeasure {r : ℝ} (hr : 0 < r) :
    HasWeibullTailIndex (cdf (expMeasure r)) 1 := by
  have h := hasWeibullTailIndex_cdf_weibullMeasure one_pos (inv_pos.mpr hr)
  rwa [weibullMeasure_one_eq_expMeasure, inv_inv] at h

/-- No valid Pareto law has a Weibull tail index of any order `θ`. -/
theorem not_hasWeibullTailIndex_cdf_paretoMeasure {x₀ α θ : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    ¬ HasWeibullTailIndex (cdf (paretoMeasure x₀ α)) θ := fun h ↦ by
  have hlim1 : Tendsto (fun x : ℝ ↦
      Real.log (1 - cdf (paretoMeasure x₀ α) (2 * x)) /
        Real.log (1 - cdf (paretoMeasure x₀ α) x)) atTop (𝓝 1) := by
    have hlin (c : ℝ) : Tendsto (fun x : ℝ ↦ c / Real.log x - 1) atTop (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_log_atTop).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    have hq := (hlin (Real.log x₀ - Real.log 2)).div (hlin (Real.log x₀)) (by norm_num)
    rw [div_self (by norm_num : (-1 : ℝ) ≠ 0)] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (max (max x₀ 1) (exp 1))] with x hx
    have hxx₀ : x₀ ≤ x := ((le_max_left x₀ 1).trans (le_max_left _ _)).trans hx.le
    have hx_pos : 0 < x := hx₀.trans_le hxx₀
    have hlog_pos := log_pos_of_exp_one_lt ((le_max_right _ _).trans_lt hx)
    dsimp only [Pi.div_apply]
    rw [cdf_paretoMeasure_eq hx₀ hα (2 * x), cdf_paretoMeasure_eq hx₀ hα x,
      ite_eq_right (not_lt.mpr (by linarith : x₀ ≤ 2 * x)), ite_eq_right (not_lt.mpr hxx₀),
      sub_sub_cancel, sub_sub_cancel,
      log_rpow (div_pos hx₀ (mul_pos two_pos hx_pos)), log_rpow (div_pos hx₀ hx_pos),
      log_div hx₀.ne' (mul_pos two_pos hx_pos).ne', log_mul two_pos.ne' hx_pos.ne',
      log_div hx₀.ne' hx_pos.ne']
    field_simp [hα.ne', hlog_pos.ne']; ring
  linarith [tendsto_nhds_unique (h.2.2 2 two_pos) hlim1, one_lt_rpow one_lt_two h.1]

/-- `F : ℝ → ℝ` has a log-Weibull tail if `x ↦ F (exp x)` has a Weibull tail index `θ > 1`. -/
def IsLogWeibullTail (F : ℝ → ℝ) : Prop :=
  ∃ θ > (1 : ℝ), HasWeibullTailIndex (fun x ↦ F (Real.exp x)) θ

@[simp, grind =] theorem isLogWeibullTail_iff {F : ℝ → ℝ} :
    IsLogWeibullTail F ↔ ∃ θ > (1 : ℝ), HasWeibullTailIndex (fun x ↦ F (Real.exp x)) θ := Iff.rfl

/-- Every monotone function with a log-Weibull tail has an infinite right endpoint. -/
theorem IsLogWeibullTail.hasInfiniteRightEndpoint {F : ℝ → ℝ} (hF_mono : Monotone F)
    (h : IsLogWeibullTail F) : HasInfiniteRightEndpoint F :=
  let ⟨_, _, hW⟩ := h; fun x ↦ (hF_mono (by linarith [add_one_le_exp x])).trans_lt (hW.2.1 x)

/-- `IsLogWeibullTail` is transferred across `HasSameTail` to any monotone function. -/
theorem IsLogWeibullTail.congr {F G : ℝ → ℝ} (hFG : HasSameTail F G) (hG_mono : Monotone G)
    (hF : IsLogWeibullTail F) : IsLogWeibullTail G := by
  obtain ⟨θ, hθ, hW⟩ := hF; obtain ⟨x₀, hx₀⟩ := hFG
  have hsame : HasSameTail (fun x ↦ F (exp x)) (fun x ↦ G (exp x)) := by
    refine ⟨Real.log (max x₀ 1), fun x hx ↦ hx₀ (exp x) ?_⟩
    have hlt := exp_lt_exp.mpr hx
    rw [exp_log (lt_of_lt_of_le zero_lt_one (le_max_right x₀ 1))] at hlt
    exact (le_max_left x₀ 1).trans_lt hlt
  exact ⟨θ, hθ, hW.congr hsame (hG_mono.comp exp_monotone)⟩

/-- `IsLogWeibullTail` is invariant under `HasSameTail` between monotone functions. -/
theorem isLogWeibullTail_congr {F G : ℝ → ℝ} (hFG : HasSameTail F G) (hF_mono : Monotone F)
    (hG_mono : Monotone G) : IsLogWeibullTail F ↔ IsLogWeibullTail G :=
  ⟨fun h ↦ h.congr hFG hG_mono, fun h ↦ h.congr hFG.symm hF_mono⟩

/-- The canonical log-Weibull CDF: `0` for `x ≤ 1`, `1 - exp (-(log x / lam) ^ θ)` for `x > 1`. -/
noncomputable def logWeibullCdf (θ lam : ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else 1 - Real.exp (-(Real.log x / lam) ^ θ)

theorem logWeibullCdf_def (θ lam x : ℝ) :
    logWeibullCdf θ lam x = if x ≤ 1 then 0 else 1 - Real.exp (-(Real.log x / lam) ^ θ) := by rfl

@[simp, grind =] theorem logWeibullCdf_of_le_one {θ lam x : ℝ} (hx : x ≤ 1) :
    logWeibullCdf θ lam x = 0 := ite_eq_left hx

theorem logWeibullCdf_of_one_lt {θ lam x : ℝ} (hx : 1 < x) :
    logWeibullCdf θ lam x = 1 - Real.exp (-(Real.log x / lam) ^ θ) := ite_eq_right hx.not_ge

/-- For `0 < θ` and any `lam : ℝ`, `logWeibullCdf θ lam` is continuous on `ℝ`. -/
theorem continuous_logWeibullCdf {θ : ℝ} (hθ : 0 < θ) (lam : ℝ) :
    Continuous (logWeibullCdf θ lam) := by
  have h2 : ContinuousOn (fun x : ℝ ↦ 1 - exp (-(Real.log x / lam) ^ θ)) (Ici 1) :=
    continuousOn_const.sub (continuous_exp.comp_continuousOn (ContinuousOn.neg
      (ContinuousOn.rpow_const ((continuousOn_log.mono fun _ hx ↦
        (zero_lt_one.trans_le hx).ne').div_const lam) fun _ _ ↦ Or.inr hθ.le)))
  exact continuous_piecewise_zero_left h2
    (by rw [Real.log_one, zero_div, zero_rpow hθ.ne', neg_zero, exp_zero, sub_self])
    (fun _ hx ↦ logWeibullCdf_of_le_one hx) (fun _ hx ↦ logWeibullCdf_of_one_lt hx)

/-- For `0 < θ` and `0 < lam`, `logWeibullCdf θ lam` satisfies `IsCdf`. -/
theorem isCdf_logWeibullCdf {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam) :
    IsCdf (logWeibullCdf θ lam) := by
  refine isCdf_piecewise_zero_left (continuous_logWeibullCdf hθ lam) ?_
    (by rw [Real.log_one, zero_div, zero_rpow hθ.ne', neg_zero, exp_zero, sub_self]) ?_
    (fun _ hx ↦ logWeibullCdf_of_le_one hx) (fun _ hx ↦ logWeibullCdf_of_one_lt hx)
  · intro x hx y _ hxy
    have hpow : (Real.log x / lam) ^ θ ≤ (Real.log y / lam) ^ θ :=
      rpow_le_rpow (div_nonneg (log_nonneg hx) hlam.le)
        (div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans_le hx) hxy) hlam.le) hθ.le
    linarith [exp_le_exp.mpr (neg_le_neg hpow)]
  · have hexp : Tendsto (fun x : ℝ ↦ exp (-(Real.log x / lam) ^ θ)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_rpow_atTop hθ).comp (tendsto_log_atTop.atTop_div_const hlam)))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp

/-- `logWeibullCdf θ lam` always has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_logWeibullCdf (θ lam : ℝ) :
    HasInfiniteRightEndpoint (logWeibullCdf θ lam) := fun x ↦ by
  by_cases hx : x ≤ 1
  · rw [logWeibullCdf_of_le_one hx]; exact zero_lt_one
  · rw [logWeibullCdf_of_one_lt (not_le.mp hx)]; linarith [exp_pos (-(Real.log x / lam) ^ θ)]

/-- For `1 < θ` and `0 < lam`, `logWeibullCdf θ lam` has a log-Weibull tail. -/
theorem isLogWeibullTail_logWeibullCdf {θ lam : ℝ} (hθ : 1 < θ) (hlam : 0 < lam) :
    IsLogWeibullTail (logWeibullCdf θ lam) := by
  refine ⟨θ, hθ, ?_⟩
  have heq : (fun x ↦ logWeibullCdf θ lam (exp x)) = cdf (weibullMeasure θ lam) := by
    funext x; rw [logWeibullCdf_def, cdf_weibullMeasure_eq (zero_lt_one.trans hθ) hlam x, log_exp]
    simp only [exp_le_one_iff]
  rw [heq]; exact hasWeibullTailIndex_cdf_weibullMeasure (zero_lt_one.trans hθ) hlam

/-- No positive-rate exponential law has a log-Weibull tail. -/
theorem not_isLogWeibullTail_cdf_expMeasure {r : ℝ} (hr : 0 < r) :
    ¬ IsLogWeibullTail (cdf (expMeasure r)) := by
  rintro ⟨θ, _, hW⟩
  have htop : Tendsto (fun x : ℝ ↦
      Real.log (1 - cdf (expMeasure r) (exp (2 * x))) /
        Real.log (1 - cdf (expMeasure r) (exp x))) atTop atTop := by
    refine tendsto_exp_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [cdf_expMeasure_eq hr (exp (2 * x)), cdf_expMeasure_eq hr (exp x),
      ite_eq_left (exp_pos _).le, ite_eq_left (exp_pos _).le, sub_sub_cancel, sub_sub_cancel,
      log_exp, log_exp, neg_div_neg_eq, mul_div_mul_left _ _ hr.ne', ← exp_sub]
    congr 1; ring
  exact not_tendsto_atTop_of_tendsto_nhds (hW.2.2 2 two_pos) htop

/-- `F : ℝ → ℝ` is super-heavy-tailed if `F` has an infinite right endpoint and its tail dominates
every negative power `x ^ (-(1 / γ))` (`γ > 0`): `x ^ (-(1 / γ)) / (1 - F x) → 0` as `x → +∞`. -/
def IsSuperHeavyTailed (F : ℝ → ℝ) : Prop :=
  HasInfiniteRightEndpoint F ∧
    ∀ γ > (0 : ℝ), Tendsto (fun x ↦ x ^ (-(1 / γ)) / (1 - F x)) atTop (𝓝 0)

@[simp, grind =] theorem isSuperHeavyTailed_iff {F : ℝ → ℝ} :
    IsSuperHeavyTailed F ↔ HasInfiniteRightEndpoint F ∧
      ∀ γ > (0 : ℝ), Tendsto (fun x ↦ x ^ (-(1 / γ)) / (1 - F x)) atTop (𝓝 0) := Iff.rfl

/-- `IsSuperHeavyTailed` is transferred across `HasSameTail` to any monotone function. -/
theorem IsSuperHeavyTailed.congr {F G : ℝ → ℝ} (hFG : HasSameTail F G) (hG_mono : Monotone G)
    (hF : IsSuperHeavyTailed F) : IsSuperHeavyTailed G :=
  ⟨hFG.hasInfiniteRightEndpoint hG_mono hF.1, fun γ hγ ↦
    (hF.2 γ hγ).congr' (by filter_upwards [hasSameTail_iff_eventuallyEq.mp hFG] with x hx; rw [hx])⟩

/-- `IsSuperHeavyTailed` is invariant under `HasSameTail` between monotone functions. -/
theorem isSuperHeavyTailed_congr {F G : ℝ → ℝ} (hFG : HasSameTail F G) (hF_mono : Monotone F)
    (hG_mono : Monotone G) : IsSuperHeavyTailed F ↔ IsSuperHeavyTailed G :=
  ⟨fun h ↦ h.congr hFG hG_mono, fun h ↦ h.congr hFG.symm hF_mono⟩

/-- Every law `μ` in the Fréchet maximum domain of attraction `InMaxDomainOfAttraction μ
(frechetMeasure α)` (`0 < α`) has a strictly lighter right tail than any super-heavy-tailed `F`. -/
theorem IsSuperHeavyTailed.hasLighterTail_of_inMaxDomainOfAttraction_frechet {F : ℝ → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) (hF : IsSuperHeavyTailed F)
    (hμ : InMaxDomainOfAttraction μ (frechetMeasure α)) : HasLighterTail (cdf μ) F := by
  obtain ⟨_, hrv⟩ := (inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying μ hα).mp hμ
  have hL : Asymptotics.IsSlowlyVarying (fun x ↦ x ^ (-(-α)) * survivalFun μ x) :=
    Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv
  have hL_meas : Measurable (fun x : ℝ ↦ x ^ (-(-α)) * survivalFun μ x) :=
    (measurable_id.pow_const (-(-α))).mul (measurable_survivalFun μ)
  have hprod := (hL.tendsto_rpow_neg_mul_nhds_zero hL_meas (half_pos hα)).mul
    (hF.2 (2 / α) (div_pos two_pos hα))
  rw [mul_zero] at hprod
  refine ⟨Eventually.of_forall fun x ↦ hF.1.one_sub_pos x, hprod.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [neg_neg, show -(1 / (2 / α)) = -(α / 2) by field_simp [hα.ne'], survivalFun_def]
  have hrpow : x ^ (-(α / 2)) * x ^ α * x ^ (-(α / 2)) = 1 := by
    rw [← rpow_add hx, ← rpow_add hx, show -(α / 2) + α + -(α / 2) = 0 by ring, rpow_zero]
  calc x ^ (-(α / 2)) * (x ^ α * (1 - cdf μ x)) * (x ^ (-(α / 2)) / (1 - F x))
      = (x ^ (-(α / 2)) * x ^ α * x ^ (-(α / 2))) * ((1 - cdf μ x) / (1 - F x)) := by ring
    _ = (1 - cdf μ x) / (1 - F x) := by rw [hrpow, one_mul]

/-- Every valid Pareto law has a strictly lighter right tail than any super-heavy-tailed `F`. -/
theorem IsSuperHeavyTailed.hasLighterTail_pareto {F : ℝ → ℝ} (hF : IsSuperHeavyTailed F)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) : HasLighterTail (cdf (paretoMeasure x₀ α)) F := by
  let _ := isProbabilityMeasure_paretoMeasure hx₀ hα
  exact hF.hasLighterTail_of_inMaxDomainOfAttraction_frechet hα
    (inMaxDomainOfAttraction_paretoMeasure hx₀ hα)

/-- No probability law with a super-heavy tail belongs to any Fréchet domain of attraction. -/
theorem IsSuperHeavyTailed.not_inMaxDomainOfAttraction_frechet {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : IsSuperHeavyTailed (cdf μ)) {α : ℝ} (hα : 0 < α) :
    ¬ InMaxDomainOfAttraction μ (frechetMeasure α) := fun hdoa ↦
  not_hasLighterTail_self (cdf μ) (hμ.hasLighterTail_of_inMaxDomainOfAttraction_frechet hα hdoa)

/-- The canonical log-Pareto CDF: `0` for `x ≤ exp 1`, `1 - (log x) ^ (-θ)` for `x > exp 1`. -/
noncomputable def logParetoCdf (θ : ℝ) (x : ℝ) : ℝ :=
  if x ≤ Real.exp 1 then 0 else 1 - (Real.log x) ^ (-θ)

theorem logParetoCdf_def (θ x : ℝ) :
    logParetoCdf θ x = if x ≤ Real.exp 1 then 0 else 1 - (Real.log x) ^ (-θ) := by rfl

@[simp, grind =] theorem logParetoCdf_of_le_exp_one {θ x : ℝ} (hx : x ≤ Real.exp 1) :
    logParetoCdf θ x = 0 := ite_eq_left hx

theorem logParetoCdf_of_exp_one_lt {θ x : ℝ} (hx : Real.exp 1 < x) :
    logParetoCdf θ x = 1 - (Real.log x) ^ (-θ) := ite_eq_right hx.not_ge

/-- For every `θ : ℝ`, `logParetoCdf θ` is continuous on `ℝ`. -/
theorem continuous_logParetoCdf (θ : ℝ) : Continuous (logParetoCdf θ) := by
  have h2 : ContinuousOn (fun x : ℝ ↦ 1 - (Real.log x) ^ (-θ)) (Ici (exp 1)) := by
    refine continuousOn_const.sub (ContinuousOn.rpow_const
      (continuousOn_log.mono fun x hx ↦ ((exp_pos 1).trans_le hx).ne') fun x hx ↦ Or.inl ?_)
    have hlog := Real.log_le_log (exp_pos 1) hx
    rw [log_exp] at hlog; exact (zero_lt_one.trans_le hlog).ne'
  exact continuous_piecewise_zero_left h2 (by rw [log_exp, one_rpow, sub_self])
    (fun _ hx ↦ logParetoCdf_of_le_exp_one hx) (fun _ hx ↦ logParetoCdf_of_exp_one_lt hx)

/-- For `0 < θ`, `logParetoCdf θ` satisfies `IsCdf`. -/
theorem isCdf_logParetoCdf {θ : ℝ} (hθ : 0 < θ) : IsCdf (logParetoCdf θ) := by
  refine isCdf_piecewise_zero_left (continuous_logParetoCdf θ) ?_
    (by rw [log_exp, one_rpow, sub_self]) ?_
    (fun _ hx ↦ logParetoCdf_of_le_exp_one hx) (fun _ hx ↦ logParetoCdf_of_exp_one_lt hx)
  · intro x hx y _ hxy
    have hlogx : 0 < Real.log x := by
      have := Real.log_le_log (exp_pos 1) hx; rw [log_exp] at this; linarith
    linarith [rpow_le_rpow_of_nonpos hlogx (log_le_log ((exp_pos 1).trans_le hx) hxy)
      (neg_nonpos.mpr hθ.le)]
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_rpow_neg_atTop hθ).comp tendsto_log_atTop)

/-- `logParetoCdf θ` always has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_logParetoCdf (θ : ℝ) :
    HasInfiniteRightEndpoint (logParetoCdf θ) := fun x ↦ by
  by_cases hx : x ≤ exp 1
  · rw [logParetoCdf_of_le_exp_one hx]; exact zero_lt_one
  · have hx1 : exp 1 < x := not_le.mp hx
    rw [logParetoCdf_of_exp_one_lt hx1]
    linarith [rpow_pos_of_pos (log_pos_of_exp_one_lt hx1) (-θ)]

/-- For `0 < θ`, `logParetoCdf θ` is super-heavy-tailed. -/
theorem isSuperHeavyTailed_logParetoCdf {θ : ℝ} (hθ : 0 < θ) :
    IsSuperHeavyTailed (logParetoCdf θ) := by
  refine ⟨hasInfiniteRightEndpoint_logParetoCdf θ, fun γ hγ ↦ ?_⟩
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / (γ * θ))) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity : 0 < 1 / (γ * θ))).tendsto_div_nhds_zero
  have hpow : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / (γ * θ))) ^ θ) atTop (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ u ^ θ) := continuous_id.rpow_const fun _ ↦ Or.inr hθ.le
    simpa only [Function.comp_def, zero_rpow hθ.ne'] using (hc.tendsto 0).comp hlog_div
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (exp 1)] with x hx
  have hx_pos : 0 < x := (exp_pos 1).trans hx
  have hlogx := log_pos_of_exp_one_lt hx
  rw [logParetoCdf_of_exp_one_lt hx, sub_sub_cancel,
    div_rpow hlogx.le (rpow_nonneg hx_pos.le _), ← rpow_mul hx_pos.le,
    show 1 / (γ * θ) * θ = 1 / γ by field_simp [hγ.ne', hθ.ne'],
    rpow_neg hx_pos.le, rpow_neg hlogx.le, div_inv_eq_mul, inv_mul_eq_div]

/-- No valid Pareto law is super-heavy-tailed. -/
theorem not_isSuperHeavyTailed_cdf_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    ¬ IsSuperHeavyTailed (cdf (paretoMeasure x₀ α)) := fun h ↦ by
  let _ := isProbabilityMeasure_paretoMeasure hx₀ hα
  exact h.not_inMaxDomainOfAttraction_frechet hα (inMaxDomainOfAttraction_paretoMeasure hx₀ hα)

end TailClasses

/-! ### 3. Cumulative-Hazard Elasticity -/

section HazardElasticity
private theorem tendsto_div_sub_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x / (x - c)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun x : ℝ ↦ 1 - c / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hinv := hsub.inv₀ one_ne_zero; rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 c)] with x hx
  field_simp [((le_max_left 0 c).trans_lt hx).ne',
    (sub_pos.mpr ((le_max_right 0 c).trans_lt hx)).ne']

private theorem log_gaussianPDFReal_zero_one (x : ℝ) :
    Real.log (gaussianPDFReal 0 1 x) = -Real.log √(2 * π) - x ^ 2 / 2 := by
  rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [log_mul (inv_ne_zero (sqrt_pos.mpr (by positivity)).ne') (exp_pos _).ne', log_inv, log_exp]
  ring

private theorem tendsto_log_one_sub_cdf_gaussianReal_zero_one_div_sq :
    Tendsto (fun x : ℝ ↦ Real.log (1 - cdf (gaussianReal 0 1) x) / x ^ 2)
      atTop (𝓝 (-(1 / 2))) := by
  have hsq_top : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ 2) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (two_pos : (0 : ℝ) < 2)).tendsto_div_nhds_zero.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by rw [rpow_two])
  have hconst_div : Tendsto (fun x : ℝ ↦ Real.log √(2 * π) / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq_top
  have hinv_sq : Tendsto (fun x : ℝ ↦ 1 - (x ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hsq_top)
  have hlog_corr : Tendsto (fun x : ℝ ↦ Real.log (1 - (x ^ 2)⁻¹) / x ^ 2) atTop (𝓝 0) :=
    (by simpa only [Function.comp_def, Real.log_one] using
      (continuousAt_log one_ne_zero).tendsto.comp hinv_sq :
      Tendsto (fun x : ℝ ↦ Real.log (1 - (x ^ 2)⁻¹)) atTop (𝓝 0)).div_atTop hsq_top
  have hupper : Tendsto (fun x : ℝ ↦ (-Real.log x - Real.log √(2 * π)) / x ^ 2 - 1 / 2)
      atTop (𝓝 (-(1 / 2))) := by
    simpa [sub_div, neg_div] using (hlog_div.neg.sub hconst_div).sub
      (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hlower : Tendsto (fun x : ℝ ↦
      (Real.log (1 - (x ^ 2)⁻¹) - Real.log x - Real.log √(2 * π)) / x ^ 2 - 1 / 2)
      atTop (𝓝 (-(1 / 2))) := by
    simpa [sub_div] using ((hlog_corr.sub hlog_div).sub hconst_div).sub
      (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have h1_sub : 0 < 1 - (x ^ 2)⁻¹ := by
      linarith [inv_lt_one_of_one_lt₀ (by nlinarith : 1 < x ^ 2)]
    have hceq : x⁻¹ - (x ^ 3)⁻¹ = (1 - (x ^ 2)⁻¹) * x⁻¹ := by field_simp [hx_pos.ne']
    have hcpos : 0 < x⁻¹ - (x ^ 3)⁻¹ := by rw [hceq]; positivity
    have hlb := Real.log_le_log (mul_pos hcpos (gaussianPDFReal_pos 0 1 x one_ne_zero))
      (sub_inv_cube_mul_gaussianPDFReal_le_one_sub_cdf hx_pos)
    rw [log_mul hcpos.ne' (gaussianPDFReal_pos 0 1 x one_ne_zero).ne', hceq,
      log_mul h1_sub.ne' (inv_ne_zero hx_pos.ne'), log_inv, log_gaussianPDFReal_zero_one] at hlb
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hlb (sq_nonneg x))
    field_simp [(sq_pos_of_pos hx_pos).ne']; ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hub := Real.log_le_log (sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero x))
      (one_sub_cdf_gaussianReal_zero_one_le_inv_mul hx_pos)
    rw [log_mul (inv_ne_zero hx_pos.ne') (gaussianPDFReal_pos 0 1 x one_ne_zero).ne', log_inv,
      log_gaussianPDFReal_zero_one] at hub
    refine (div_le_div_of_nonneg_right hub (sq_nonneg x)).trans (le_of_eq ?_)
    field_simp [(sq_pos_of_pos hx_pos).ne']; ring

/-- `F` with eventual right-tail derivative `f` has Weibull cumulative-hazard elasticity `θ > 0`
if `IsCdf F`, `HasInfiniteRightEndpoint F`, and
`x * f x / ((1 - F x) * (-log (1 - F x))) → θ` as `x → +∞`. -/
def HasWeibullHazardElasticity (F f : ℝ → ℝ) (θ : ℝ) : Prop :=
  IsCdf F ∧ HasInfiniteRightEndpoint F ∧ 0 < θ ∧ (∀ᶠ x in atTop, HasDerivAt F (f x) x) ∧
    Tendsto (fun x ↦ x * f x / ((1 - F x) * (-Real.log (1 - F x)))) atTop (𝓝 θ)

@[simp, grind =] theorem hasWeibullHazardElasticity_iff {F f : ℝ → ℝ} {θ : ℝ} :
    HasWeibullHazardElasticity F f θ ↔
      IsCdf F ∧ HasInfiniteRightEndpoint F ∧ 0 < θ ∧ (∀ᶠ x in atTop, HasDerivAt F (f x) x) ∧
        Tendsto (fun x ↦ x * f x / ((1 - F x) * (-Real.log (1 - F x)))) atTop (𝓝 θ) := Iff.rfl

/-- `F` with eventual right-tail derivative `f` has log-Weibull cumulative-hazard elasticity
`θ > 1` if `IsCdf F`, `HasInfiniteRightEndpoint F`, and
`x * log x * f x / ((1 - F x) * (-log (1 - F x))) → θ` as `x → +∞`. -/
def HasLogWeibullHazardElasticity (F f : ℝ → ℝ) (θ : ℝ) : Prop :=
  IsCdf F ∧ HasInfiniteRightEndpoint F ∧ 1 < θ ∧ (∀ᶠ x in atTop, HasDerivAt F (f x) x) ∧
    Tendsto (fun x ↦ x * Real.log x * f x / ((1 - F x) * (-Real.log (1 - F x)))) atTop (𝓝 θ)

@[simp, grind =] theorem hasLogWeibullHazardElasticity_iff {F f : ℝ → ℝ} {θ : ℝ} :
    HasLogWeibullHazardElasticity F f θ ↔
      IsCdf F ∧ HasInfiniteRightEndpoint F ∧ 1 < θ ∧ (∀ᶠ x in atTop, HasDerivAt F (f x) x) ∧
        Tendsto (fun x ↦ x * Real.log x * f x / ((1 - F x) * (-Real.log (1 - F x))))
          atTop (𝓝 θ) := Iff.rfl

/-- `F` with eventual right-tail derivative `f` has Fréchet (Pareto) hazard elasticity `γ > 0`
if `IsCdf F`, `HasInfiniteRightEndpoint F`, and `x * f x / (1 - F x) → γ⁻¹` as `x → +∞`. -/
def HasFrechetHazardElasticity (F f : ℝ → ℝ) (γ : ℝ) : Prop :=
  IsCdf F ∧ HasInfiniteRightEndpoint F ∧ 0 < γ ∧ (∀ᶠ x in atTop, HasDerivAt F (f x) x) ∧
    Tendsto (fun x ↦ x * f x / (1 - F x)) atTop (𝓝 γ⁻¹)

@[simp, grind =] theorem hasFrechetHazardElasticity_iff {F f : ℝ → ℝ} {γ : ℝ} :
    HasFrechetHazardElasticity F f γ ↔
      IsCdf F ∧ HasInfiniteRightEndpoint F ∧ 0 < γ ∧ (∀ᶠ x in atTop, HasDerivAt F (f x) x) ∧
        Tendsto (fun x ↦ x * f x / (1 - F x)) atTop (𝓝 γ⁻¹) := Iff.rfl

/-- `F` with eventual right-tail derivative `f` has log-Pareto hazard elasticity `θ > 0` if
`IsCdf F`, `HasInfiniteRightEndpoint F`, and `x * log x * f x / (1 - F x) → θ` as `x → +∞`. -/
def HasLogParetoHazardElasticity (F f : ℝ → ℝ) (θ : ℝ) : Prop :=
  IsCdf F ∧ HasInfiniteRightEndpoint F ∧ 0 < θ ∧ (∀ᶠ x in atTop, HasDerivAt F (f x) x) ∧
    Tendsto (fun x ↦ x * Real.log x * f x / (1 - F x)) atTop (𝓝 θ)

@[simp, grind =] theorem hasLogParetoHazardElasticity_iff {F f : ℝ → ℝ} {θ : ℝ} :
    HasLogParetoHazardElasticity F f θ ↔
      IsCdf F ∧ HasInfiniteRightEndpoint F ∧ 0 < θ ∧ (∀ᶠ x in atTop, HasDerivAt F (f x) x) ∧
        Tendsto (fun x ↦ x * Real.log x * f x / (1 - F x)) atTop (𝓝 θ) := Iff.rfl

private theorem tendsto_sub_add_of_hasDerivAt_tendsto {g g' : ℝ → ℝ} {θ c : ℝ} (hc : 0 < c)
    (hderiv : ∀ᶠ t in atTop, HasDerivAt g (g' t) t) (hlim : Tendsto g' atTop (𝓝 θ)) :
    Tendsto (fun t ↦ g (t + c) - g t) atTop (𝓝 (c * θ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds θ (div_pos hε hc)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hderiv
  refine eventually_atTop.mpr ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have hlt : t < t + c := by linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
    (fun u hu ↦ (hT₂ u ((le_max_right T₁ T₂).trans (ht.trans hu.1))).continuousAt
      |>.continuousWithinAt)
    (fun u hu ↦ hT₂ u ((le_max_right T₁ T₂).trans (ht.trans hu.1.le)))
  have hball : |g' ξ - θ| < ε / c := by
    simpa [Real.dist_eq] using hT₁ ξ ((le_max_left T₁ T₂).trans (ht.trans hξ.1.le))
  have hsub : g (t + c) - g t = c * g' ξ := by
    have hs := (eq_div_iff (sub_pos.mpr hlt).ne').mp hslope; linarith
  rw [Real.dist_eq, hsub, show c * g' ξ - c * θ = c * (g' ξ - θ) by ring, abs_mul, abs_of_pos hc]
  exact (lt_div_iff₀' hc).mp hball

private theorem hasWeibullTailIndex_of_hazard_elasticity {F f : ℝ → ℝ} {θ : ℝ}
    (hnonneg : ∀ x, 0 ≤ F x) (hinf : HasInfiniteRightEndpoint F) (hθ : 0 < θ)
    (hderiv : ∀ᶠ x in atTop, HasDerivAt F (f x) x)
    (hlim : Tendsto (fun x ↦ x * f x / ((1 - F x) * (-Real.log (1 - F x)))) atTop (𝓝 θ)) :
    HasWeibullTailIndex F θ := by
  refine ⟨hθ, hinf, fun lam hlam ↦ ?_⟩
  let H : ℝ → ℝ := fun x ↦ -Real.log (1 - F x)
  let g : ℝ → ℝ := fun t ↦ Real.log (H (exp t))
  let g' : ℝ → ℝ := fun t ↦ exp t * f (exp t) / ((1 - F (exp t)) * H (exp t))
  have hH_pos : ∀ᶠ x in atTop, 0 < H x := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds hθ)] with x hx
    have hne : H x ≠ 0 := fun h0 ↦ by
      rw [show -Real.log (1 - F x) = H x from rfl, h0, mul_zero, div_zero] at hx
      exact lt_irrefl 0 hx
    exact lt_of_le_of_ne
      (neg_nonneg.mpr (log_nonpos (hinf.one_sub_pos x).le (by linarith [hnonneg x]))) hne.symm
  have hg_deriv : ∀ᶠ t in atTop, HasDerivAt g (g' t) t := by
    filter_upwards [tendsto_exp_atTop.eventually (hderiv.and hH_pos)] with t ⟨hdF, hHp⟩
    have hS_pos : 0 < 1 - F (exp t) := hinf.one_sub_pos (exp t)
    have hd1 : HasDerivAt (fun u ↦ 1 - F u) (-f (exp t)) (exp t) := by
      simpa using hdF.const_sub 1
    have hdH : HasDerivAt H (f (exp t) / (1 - F (exp t))) (exp t) :=
      (hd1.log hS_pos.ne').neg.congr_deriv (by ring)
    refine ((hdH.log hHp.ne').comp t (hasDerivAt_exp t)).congr_deriv ?_
    dsimp only [g']; field_simp [hS_pos.ne', hHp.ne']
  have hg'_lim : Tendsto g' atTop (𝓝 θ) := hlim.comp tendsto_exp_atTop
  let c : ℝ := Real.log lam
  have hdiff : Tendsto (fun t : ℝ ↦ g (t + c) - g t) atTop (𝓝 (c * θ)) := by
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have hpos := tendsto_sub_add_of_hasDerivAt_tendsto (neg_pos.mpr hc) hg_deriv hg'_lim
      have hcomp := (hpos.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))).neg
      rw [show -(-c * θ) = c * θ by ring] at hcomp
      exact hcomp.congr fun _ ↦ by dsimp only [Function.comp_apply, id_eq]; ring_nf
    · rw [hc, zero_mul]; exact tendsto_const_nhds.congr fun _ ↦ by simp
    · exact tendsto_sub_add_of_hasDerivAt_tendsto hc hg_deriv hg'_lim
  have hexp_lim : Tendsto (fun x : ℝ ↦ exp (g (Real.log x + c) - g (Real.log x)))
      atTop (𝓝 (lam ^ θ)) := by
    have hcomp := (continuous_exp.tendsto (c * θ)).comp (hdiff.comp tendsto_log_atTop)
    rwa [show exp (c * θ) = lam ^ θ by rw [rpow_def_of_pos hlam]] at hcomp
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hH_pos,
    (tendsto_id.const_mul_atTop hlam).eventually hH_pos] with x hx hHx hHlx
  dsimp only [Function.comp_apply, id_eq, g, c] at hHlx ⊢
  rw [exp_add, exp_log hx, exp_log hlam, mul_comm x lam, exp_sub, exp_log hHlx, exp_log hHx]
  exact neg_div_neg_eq _ _

/-- Every function with Weibull cumulative-hazard elasticity `θ` has Weibull tail index `θ`. -/
theorem HasWeibullHazardElasticity.hasWeibullTailIndex {F f : ℝ → ℝ} {θ : ℝ}
    (h : HasWeibullHazardElasticity F f θ) : HasWeibullTailIndex F θ :=
  hasWeibullTailIndex_of_hazard_elasticity h.1.nonneg h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Every function with log-Weibull cumulative-hazard elasticity `θ > 1` has a log-Weibull tail. -/
theorem HasLogWeibullHazardElasticity.isLogWeibullTail {F f : ℝ → ℝ} {θ : ℝ}
    (h : HasLogWeibullHazardElasticity F f θ) : IsLogWeibullTail F := by
  refine ⟨θ, h.2.2.1, hasWeibullTailIndex_of_hazard_elasticity (f := fun y ↦ exp y * f (exp y))
    (fun y ↦ h.1.nonneg (exp y)) (fun y ↦ h.2.1 (exp y)) (zero_lt_one.trans h.2.2.1) ?_ ?_⟩
  · filter_upwards [tendsto_exp_atTop.eventually h.2.2.2.1] with y hy
    exact (hy.comp y (hasDerivAt_exp y)).congr_deriv (mul_comm _ _)
  · refine (h.2.2.2.2.comp tendsto_exp_atTop).congr fun y ↦ ?_
    dsimp only [Function.comp_apply]; rw [log_exp]; ring

/-- Every valid Weibull law satisfies `HasWeibullHazardElasticity` with its shape parameter `k`. -/
theorem hasWeibullHazardElasticity_weibullMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    HasWeibullHazardElasticity (cdf (weibullMeasure k lam)) (weibullPDFReal k lam) k := by
  refine ⟨isCdf_cdf _, hasInfiniteRightEndpoint_cdf_weibullMeasure hk hlam, hk, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpow := (((hasDerivAt_id x).div_const lam).rpow_const (p := k)
      (Or.inl (div_pos hx hlam).ne')).neg.exp
    have hd : HasDerivAt (fun u ↦ 1 - exp (-(u / lam) ^ k)) (weibullPDFReal k lam x) x := by
      rw [weibullPDFReal_of_pos hk hlam hx]
      refine (hpow.const_sub 1).congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
    exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun u hu ↦ by
      rw [cdf_weibullMeasure_eq hk hlam u, ite_eq_right hu.not_ge])
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hlog : -Real.log (1 - cdf (weibullMeasure k lam) x) = (x / lam) ^ k := by
      rw [cdf_weibullMeasure_eq hk hlam x, ite_eq_right hx.not_ge, sub_sub_cancel, log_exp, neg_neg]
    rw [hlog, div_mul_eq_div_div, mul_div_assoc, weibullPDFReal_div_one_sub_cdf hk hlam hx,
      show (x / lam) ^ k = (x / lam) * (x / lam) ^ (k - 1) by
        rw [← rpow_one_add' (div_pos hx hlam).le (by linarith)]; congr 1; ring]
    field_simp [hlam.ne', hx.ne', (rpow_pos_of_pos (div_pos hx hlam) (k - 1)).ne']

/-- Every positive-rate exponential law satisfies `HasWeibullHazardElasticity` with index `1`. -/
theorem hasWeibullHazardElasticity_expMeasure {r : ℝ} (hr : 0 < r) :
    HasWeibullHazardElasticity (cdf (expMeasure r)) (exponentialPDFReal r) 1 := by
  refine ⟨isCdf_cdf _, hasInfiniteRightEndpoint_cdf_expMeasure hr, one_pos, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpdf : exponentialPDFReal r x = r * exp (-(r * x)) := by
      have hhaz := exponentialPDFReal_div_one_sub_cdf hr hx.le
      rw [cdf_expMeasure_eq hr x, ite_eq_left hx.le, sub_sub_cancel] at hhaz
      exact (div_eq_iff (exp_pos _).ne').mp hhaz
    have h1 : HasDerivAt (fun u : ℝ ↦ -(r * u)) (-r) x :=
      ((hasDerivAt_id x).const_mul r).neg.congr_deriv (by ring)
    exact ((h1.exp.const_sub 1).congr_deriv (by rw [hpdf]; ring)).congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono fun u hu ↦ by rw [cdf_expMeasure_eq hr u, ite_eq_left hu.le])
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hlog : -Real.log (1 - cdf (expMeasure r) x) = r * x := by
      rw [cdf_expMeasure_eq hr x, ite_eq_left hx.le, sub_sub_cancel, log_exp, neg_neg]
    rw [hlog, div_mul_eq_div_div, mul_div_assoc, exponentialPDFReal_div_one_sub_cdf hr hx.le]
    field_simp [hr.ne', hx.ne']

/-- Every non-degenerate Gaussian law satisfies `HasWeibullHazardElasticity` with index `2`. -/
theorem hasWeibullHazardElasticity_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasWeibullHazardElasticity (cdf (gaussianReal m v)) (gaussianPDFReal m v) 2 := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsq_pos : 0 < √(v : ℝ) := sqrt_pos.mpr hv_pos
  refine ⟨isCdf_cdf _, hasInfiniteRightEndpoint_cdf_gaussianReal m hv, two_pos,
    Eventually.of_forall (hasDerivAt_cdf_gaussianReal m hv), ?_⟩
  have hz_top : Tendsto (fun x : ℝ ↦ (x - m) / √(v : ℝ)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hsq_pos
  have h2 : Tendsto (fun x : ℝ ↦ (((x - m) / √(v : ℝ)) *
      (1 - cdf (gaussianReal 0 1) ((x - m) / √(v : ℝ))) /
        gaussianPDFReal 0 1 ((x - m) / √(v : ℝ)))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_mul_one_sub_cdf_div_gaussianPDFReal_zero_one.comp hz_top).inv₀ one_ne_zero
  have h3 : Tendsto (fun x : ℝ ↦
      (-Real.log (1 - cdf (gaussianReal 0 1) ((x - m) / √(v : ℝ))) /
        ((x - m) / √(v : ℝ)) ^ 2)⁻¹) atTop (𝓝 2) := by
    have hneg := (tendsto_log_one_sub_cdf_gaussianReal_zero_one_div_sq.comp hz_top).neg
    rw [neg_neg] at hneg
    have hinv := hneg.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0); rw [one_div, inv_inv] at hinv
    exact hinv.congr fun _ ↦ by dsimp only [Function.comp_apply]; rw [neg_div]
  have hprod := ((tendsto_div_sub_atTop m).mul h2).mul h3
  rw [one_mul, one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 m)] with x hx
  set z : ℝ := (x - m) / √(v : ℝ)
  have hz_pos : 0 < z := div_pos (sub_pos.mpr ((le_max_right 0 m).trans_lt hx)) hsq_pos
  have hpdf_rel : gaussianPDFReal m v x = gaussianPDFReal 0 1 z / √(v : ℝ) := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [show -(x - m) ^ 2 / (2 * (v : ℝ)) = -z ^ 2 / 2 by
        dsimp only [z]; rw [div_pow, sq_sqrt hv_pos.le]; field_simp [hv_pos.ne'],
      show 2 * π * (v : ℝ) = (2 * π) * (v : ℝ) by ring,
      sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), mul_inv]; ring
  have hS_pos : 0 < 1 - cdf (gaussianReal 0 1) z :=
    sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero z)
  have hlog_pos : 0 < -Real.log (1 - cdf (gaussianReal 0 1) z) :=
    neg_pos.mpr (log_neg hS_pos (by linarith [cdf_gaussianReal_pos 0 one_ne_zero z]))
  rw [cdf_gaussianReal_eq_cdf_zero_one m hv x, hpdf_rel,
    show x - m = z * √(v : ℝ) from (div_eq_iff hsq_pos.ne').mp rfl]
  field_simp [hz_pos.ne', hsq_pos.ne', hS_pos.ne', hlog_pos.ne',
    (gaussianPDFReal_pos 0 1 z one_ne_zero).ne']

/-- Every non-degenerate Gaussian law `gaussianReal m v` (`v ≠ 0`) has Weibull tail index `2`. -/
theorem hasWeibullTailIndex_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasWeibullTailIndex (cdf (gaussianReal m v)) 2 :=
  (hasWeibullHazardElasticity_gaussianReal m hv).hasWeibullTailIndex

/-- Every Dirac point mass fails `HasWeibullHazardElasticity`. -/
theorem not_hasWeibullHazardElasticity_dirac (a : ℝ) (f : ℝ → ℝ) (θ : ℝ) :
    ¬ HasWeibullHazardElasticity (cdf (Measure.dirac a)) f θ := fun h ↦
  not_hasInfiniteRightEndpoint_cdf_dirac a h.2.1

/-- For `1 < θ` and `0 < lam`, `logWeibullCdf θ lam` satisfies `HasLogWeibullHazardElasticity`
with parameter `θ`. -/
theorem hasLogWeibullHazardElasticity_logWeibullCdf {θ lam : ℝ} (hθ : 1 < θ) (hlam : 0 < lam) :
    HasLogWeibullHazardElasticity (logWeibullCdf θ lam)
      (fun x ↦ (θ / (x * lam)) * (Real.log x / lam) ^ (θ - 1) *
        Real.exp (-(Real.log x / lam) ^ θ)) θ := by
  refine ⟨isCdf_logWeibullCdf (zero_lt_one.trans hθ) hlam,
    hasInfiniteRightEndpoint_logWeibullCdf θ lam, hθ, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hd_pow := (((hasDerivAt_log hx_pos.ne').div_const lam).rpow_const (p := θ)
      (Or.inl (div_pos (log_pos hx) hlam).ne')).neg.exp
    refine ((hd_pow.const_sub 1).congr_deriv (by
      dsimp only [Pi.neg_apply]; field_simp [hx_pos.ne', hlam.ne'])).congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono fun _ hu ↦ logWeibullCdf_of_one_lt hu)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog_pos : 0 < Real.log x := log_pos hx
    rw [logWeibullCdf_of_one_lt hx, sub_sub_cancel, log_exp, neg_neg,
      show (Real.log x / lam) ^ θ = (Real.log x / lam) * (Real.log x / lam) ^ (θ - 1) by
        rw [← rpow_one_add' (div_pos hlog_pos hlam).le (by linarith)]; congr 1; ring]
    field_simp [(zero_lt_one.trans hx).ne', hlog_pos.ne', hlam.ne',
      (rpow_pos_of_pos (div_pos hlog_pos hlam) (θ - 1)).ne', (exp_pos _).ne']

/-- Every positive-variance log-normal law satisfies `HasLogWeibullHazardElasticity` with
index `2`. -/
theorem hasLogWeibullHazardElasticity_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasLogWeibullHazardElasticity (cdf (logNormalMeasure m v)) (logNormalPDFReal m v) 2 := by
  have hpdf_rel {x : ℝ} (hx : 0 < x) :
      logNormalPDFReal m v x = gaussianPDFReal m v (Real.log x) * x⁻¹ := by
    rw [logNormalPDFReal_of_pos hx m v, gaussianPDFReal_def, mul_inv]; ring
  refine ⟨isCdf_cdf _, hasInfiniteRightEndpoint_cdf_logNormalMeasure m hv, one_lt_two, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hd : HasDerivAt (fun u ↦ cdf (gaussianReal m v) (Real.log u))
        (logNormalPDFReal m v x) x := by
      rw [hpdf_rel hx]
      exact (hasDerivAt_cdf_gaussianReal m hv (Real.log x)).comp x (hasDerivAt_log hx.ne')
    exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun u hu ↦ by
      rw [cdf_logNormalMeasure_eq m hv u, ite_eq_right hu.not_ge, ← cdf_gaussianReal_eq m hv])
  · refine ((hasWeibullHazardElasticity_gaussianReal m hv).2.2.2.2.comp tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [cdf_logNormalMeasure_eq m hv x, ite_eq_right hx.not_ge, ← cdf_gaussianReal_eq m hv,
      hpdf_rel hx]
    field_simp [hx.ne']

/-- Every positive-variance log-normal law `logNormalMeasure m v` (`v ≠ 0`) has a log-Weibull
tail (with index `θ = 2`). -/
theorem isLogWeibullTail_cdf_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsLogWeibullTail (cdf (logNormalMeasure m v)) :=
  (hasLogWeibullHazardElasticity_logNormalMeasure m hv).isLogWeibullTail

/-- Every Dirac point mass fails `HasLogWeibullHazardElasticity`. -/
theorem not_hasLogWeibullHazardElasticity_dirac (a : ℝ) (f : ℝ → ℝ) (θ : ℝ) :
    ¬ HasLogWeibullHazardElasticity (cdf (Measure.dirac a)) f θ := fun h ↦
  not_hasInfiniteRightEndpoint_cdf_dirac a h.2.1

/-- Every valid Pareto law `paretoMeasure x₀ α` satisfies `HasFrechetHazardElasticity` with
tail index `γ = α⁻¹`. -/
theorem hasFrechetHazardElasticity_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    HasFrechetHazardElasticity (cdf (paretoMeasure x₀ α)) (paretoPDFReal x₀ α) α⁻¹ := by
  have hpdf {x : ℝ} (hx : x₀ ≤ x) : paretoPDFReal x₀ α x = α * x₀ ^ α * x ^ (-(α + 1)) := by
    have hx_pos : 0 < x := hx₀.trans_le hx
    exact (ENNReal.ofReal_eq_ofReal_iff (paretoPDFReal_nonneg hx₀.le hα.le x)
      (by positivity)).mp (paretoPDF_of_le hx)
  refine ⟨isCdf_cdf _, hasInfiniteRightEndpoint_cdf_paretoMeasure hx₀ hα, inv_pos.mpr hα, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop x₀] with x hx
    have hx_pos : 0 < x := hx₀.trans hx
    have hd_pow := ((hasDerivAt_id x).rpow_const (p := -α) (Or.inl hx_pos.ne')).const_mul (x₀ ^ α)
    have hd : HasDerivAt (fun u ↦ 1 - x₀ ^ α * u ^ (-α)) (paretoPDFReal x₀ α x) x := by
      refine (hd_pow.const_sub 1).congr_deriv ?_
      dsimp only [id_eq]; rw [hpdf hx.le, show -α - 1 = -(α + 1) by ring]; ring
    exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun u hu ↦ by
      have hu_pos : 0 < u := hx₀.trans hu
      rw [cdf_paretoMeasure_eq hx₀ hα u, ite_eq_right hu.not_gt, div_rpow hx₀.le hu_pos.le,
        div_eq_mul_inv, ← rpow_neg hu_pos.le])
  · rw [inv_inv]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop x₀] with x hx
    have hx_pos : 0 < x := hx₀.trans hx
    rw [cdf_paretoMeasure_eq hx₀ hα x, ite_eq_right hx.not_gt, sub_sub_cancel, hpdf hx.le,
      div_rpow hx₀.le hx_pos.le, rpow_neg hx_pos.le, rpow_add hx_pos, rpow_one]
    field_simp [(rpow_pos_of_pos hx₀ α).ne', (rpow_pos_of_pos hx_pos α).ne', hx_pos.ne']

/-- Every non-degenerate Cauchy law `cauchyMeasure x₀ γ` (`γ ≠ 0`) satisfies
`HasFrechetHazardElasticity` with tail index `1`. -/
theorem hasFrechetHazardElasticity_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    HasFrechetHazardElasticity (cdf (cauchyMeasure x₀ γ)) (cauchyPDFReal x₀ γ) 1 := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  refine ⟨isCdf_cdf _, hasInfiniteRightEndpoint_cdf_cauchyMeasure x₀ hγ, one_pos, ?_, ?_⟩
  · refine Eventually.of_forall fun x ↦ ?_
    rw [show cdf (cauchyMeasure x₀ γ) = fun z ↦ 1 / 2 + arctan ((z - x₀) / (γ : ℝ)) / π from
      funext (cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ)]
    exact (hasDerivAt_arctan_div_pi x₀ γ x).const_add (1 / 2)
  · rw [inv_one]
    have hu_top : Tendsto (fun x : ℝ ↦ (x - x₀) / (γ : ℝ)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hγ_pos
    have h2 : Tendsto (fun x : ℝ ↦
        ((x - x₀) / (γ : ℝ)) ^ 2 / (((x - x₀) / (γ : ℝ)) ^ 2 + 1)) atTop (𝓝 1) := by
      have hsum : Tendsto (fun u : ℝ ↦ 1 + (u ^ 2)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      refine ((by simpa using hsum.inv₀ one_ne_zero :
        Tendsto (fun u : ℝ ↦ (1 + (u ^ 2)⁻¹)⁻¹) atTop (𝓝 1)).comp hu_top).congr' ?_
      filter_upwards [eventually_gt_atTop x₀] with x hx
      dsimp only [Function.comp_apply]
      field_simp [(sq_pos_of_pos (div_pos (sub_pos.mpr hx) hγ_pos)).ne']
    have h3 : Tendsto (fun x : ℝ ↦
        (((x - x₀) / (γ : ℝ)) * arctan (((x - x₀) / (γ : ℝ))⁻¹))⁻¹) atTop (𝓝 1) := by
      have harctan : Tendsto (fun t : ℝ ↦ arctan t / t) (𝓝[≠] 0) (𝓝 1) := by
        simpa [arctan_zero, sub_zero, smul_eq_mul, inv_mul_eq_div] using
          (hasDerivAt_arctan 0).tendsto_slope_zero
      have hinv_nhds : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
          ((eventually_gt_atTop (0 : ℝ)).mono fun _ hu ↦ inv_ne_zero hu.ne')
      have hlim : Tendsto (fun u : ℝ ↦ u * arctan u⁻¹) atTop (𝓝 1) :=
        (harctan.comp hinv_nhds).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by
          dsimp only [Function.comp_apply]; rw [div_inv_eq_mul, mul_comm])
      simpa using (hlim.comp hu_top).inv₀ one_ne_zero
    have hprod := ((tendsto_div_sub_atTop x₀).mul h2).mul h3
    rw [one_mul, one_mul] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop x₀] with x hx
    set u : ℝ := (x - x₀) / (γ : ℝ)
    have hu_pos : 0 < u := div_pos (sub_pos.mpr hx) hγ_pos
    rw [cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ x, cauchyPDFReal_def,
      show 1 - (1 / 2 + arctan u / π) = arctan u⁻¹ / π by
        rw [arctan_inv_of_pos hu_pos]; field_simp [pi_ne_zero]; ring,
      show x - x₀ = u * (γ : ℝ) from (div_eq_iff hγ_pos.ne').mp rfl]
    field_simp [hγ_pos.ne', hu_pos.ne', pi_ne_zero, (arctan_pos.mpr (inv_pos.mpr hu_pos)).ne',
      (by positivity : u ^ 2 + 1 ≠ 0), (by positivity : (u * (γ : ℝ)) ^ 2 + (γ : ℝ) ^ 2 ≠ 0)]

/-- Every Dirac point mass fails `HasFrechetHazardElasticity`. -/
theorem not_hasFrechetHazardElasticity_dirac (a : ℝ) (f : ℝ → ℝ) (γ : ℝ) :
    ¬ HasFrechetHazardElasticity (cdf (Measure.dirac a)) f γ := fun h ↦
  not_hasInfiniteRightEndpoint_cdf_dirac a h.2.1

/-- For `0 < θ`, `logParetoCdf θ` satisfies `HasLogParetoHazardElasticity` with index `θ`. -/
theorem hasLogParetoHazardElasticity_logParetoCdf {θ : ℝ} (hθ : 0 < θ) :
    HasLogParetoHazardElasticity (logParetoCdf θ)
      (fun x ↦ θ * (Real.log x) ^ (-(θ + 1)) / x) θ := by
  refine ⟨isCdf_logParetoCdf hθ, hasInfiniteRightEndpoint_logParetoCdf θ, hθ, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (exp 1)] with x hx
    have hx_pos : 0 < x := (exp_pos 1).trans hx
    have hd_pow := (hasDerivAt_log hx_pos.ne').rpow_const (p := -θ)
      (Or.inl (log_pos_of_exp_one_lt hx).ne')
    refine ((hd_pow.const_sub 1).congr_deriv (by
      rw [show -θ - 1 = -(θ + 1) by ring]; field_simp [hx_pos.ne'])).congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono fun _ hu ↦ logParetoCdf_of_exp_one_lt hu)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (exp 1)] with x hx
    have hx_pos : 0 < x := (exp_pos 1).trans hx
    have hlog_pos := log_pos_of_exp_one_lt hx
    rw [logParetoCdf_of_exp_one_lt hx, sub_sub_cancel,
      show x * Real.log x * (θ * (Real.log x) ^ (-(θ + 1)) / x) =
        θ * (Real.log x * (Real.log x) ^ (-(θ + 1))) by field_simp [hx_pos.ne'],
      show Real.log x * (Real.log x) ^ (-(θ + 1)) = (Real.log x) ^ (-θ) by
        rw [← rpow_one_add' hlog_pos.le (by linarith)]; congr 1; ring]
    field_simp [(rpow_pos_of_pos hlog_pos (-θ)).ne']

/-- Every Dirac point mass fails `HasLogParetoHazardElasticity`. -/
theorem not_hasLogParetoHazardElasticity_dirac (a : ℝ) (f : ℝ → ℝ) (θ : ℝ) :
    ¬ HasLogParetoHazardElasticity (cdf (Measure.dirac a)) f θ := fun h ↦
  not_hasInfiniteRightEndpoint_cdf_dirac a h.2.1

end HazardElasticity

end ProbabilityTheory
