/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.LiminfLimsup

/-!
# Pointwise Modulus-of-Continuity Coefficients and Bi-Lipschitz Invariance

Pointwise asymptotic modulus-of-continuity coefficients
$$[f]_{\delta; x_0} = \lim_{r \to 0^+} \sup_{x \in B_r(x_0) \setminus \{x_0\}}
  \frac{\|f(x) - f(x_0)\|}{\delta(d(x, x_0))} \in [0, \infty]$$
on metric spaces $(X, d)$ valued in normed additive groups $(Y, \|\cdot\|)$, specialized to the
pointwise $\beta$-Hölder coefficient $[f]_{\beta; x_0}$ ($\delta(s) = s^\beta$) and the pointwise
log-Hölder coefficient $[f]_{(\log(1/s))^{-\gamma}; x_0}$ ($\delta(s) = (\log(1/s))^{-\gamma}$).

## Main declarations

* `Metric.ballModulusSup`: local ball supremum of the modulus incremental quotient.
* `Metric.modulusCoeff`: pointwise asymptotic modulus-of-continuity coefficient in `ℝ≥0∞`.
* `Metric.holderCoeff`: pointwise $\beta$-Hölder coefficient ($\delta(s) = s^\beta$).
* `Metric.logHolderModulus`: the logarithmic modulus $\delta_\gamma(s) = (\log(1 / s))^{-\gamma}$.
* `Metric.logHolderCoeff`: pointwise log-Hölder coefficient $[f]_{(\log(1/s))^{-\gamma}; x_0}$.
* `Metric.tendsto_ballModulusSup_modulusCoeff`, `Metric.modulusCoeff_eq_limsup`: right-hand limit
  and `limsup` characterizations.
* `Metric.iInf_ball_sup_comp_eq`: ball-supremum transfer under a local bi-Lipschitz map.
* `Metric.logHolderModulus_ratio_tendsto_one`: asymptotic invariance
  $(\log(1 / d(\varphi(x), \varphi(x_0))))^{-\gamma} / (\log(1 / d(x, x_0)))^{-\gamma} \to 1$
  for any locally bi-Lipschitz map $\varphi$.
* `Metric.logHolderCoeff_comp_eq`, `Metric.logHolderCoeff_comp_equiv_eq`: exact invariance of the
  pointwise log-Hölder coefficient under any local or global bi-Lipschitz map.
* `Metric.holderCoeff_comp_bounds`: sharp two-sided scaling bounds
  $L_1^{-\beta} [f]_{\beta; \varphi(x_0)} \le [f \circ \varphi]_{\beta; x_0} \le
  L_2^\beta [f]_{\beta; \varphi(x_0)}$ for a local $(L_1, L_2)$-bi-Lipschitz map.
* `Metric.modulusCoeff_add_le`, `Metric.logHolderCoeff_add_le`,
  `Metric.modulusCoeff_add_eq_of_eq_zero`, `Metric.modulusCoeff_smul`, `Metric.modulusCoeff_neg`:
  algebraic properties.
* `Metric.logHolderCoeff_logHolderModulus_dist_eq_one`, `Metric.holderCoeff_id_eq_one`,
  `Metric.logHolderCoeff_eq_zero_of_holderCoeff_lt_top`: positive and sharpness witnesses.
-/

@[expose] public section

noncomputable section

namespace Metric

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Private `ENNReal` and `limsup` helpers -/

section Helpers

private lemma tendsto_dist_nhdsNE_nhdsGT_zero {X : Type*} [MetricSpace X] (x₀ : X) :
    Tendsto (fun x : X ↦ dist x x₀) (𝓝[≠] x₀) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_id.dist continuous_const).tendsto' x₀ 0 (dist_self x₀)).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hx ↦ dist_pos.mpr hx)

private lemma limsup_add_le_ennreal {α : Type*} {l : Filter α} (f g : α → ℝ≥0∞) :
    limsup (fun x ↦ f x + g x) l ≤ limsup f l + limsup g l := by
  rw [limsup_eq, limsup_eq, limsup_eq]
  refine le_of_forall_gt fun c hc ↦ ?_
  by_cases hf : sInf {a | ∀ᶠ x in l, f x ≤ a} = ⊤
  · simp [hf] at hc
  by_cases hg : sInf {a | ∀ᶠ x in l, g x ≤ a} = ⊤
  · simp [hg] at hc
  let af := sInf {a | ∀ᶠ x in l, f x ≤ a}
  let ag := sInf {a | ∀ᶠ x in l, g x ≤ a}
  have hlt : af + ag < c := hc
  obtain ⟨d, hd0, hle⟩ : ∃ d : ℝ≥0∞, 0 < d ∧ af + d + (ag + d) ≤ c := by
    have hdiff : 0 < c - (af + ag) := tsub_pos_of_lt hlt
    let d := min 1 ((c - (af + ag)) / 2)
    refine ⟨d, lt_min one_pos (ENNReal.div_pos hdiff.ne' (by norm_num)), ?_⟩
    have h2d : d + d ≤ c - (af + ag) := by
      have h1 : d ≤ (c - (af + ag)) / 2 := min_le_right _ _
      calc d + d ≤ (c - (af + ag)) / 2 + (c - (af + ag)) / 2 := add_le_add h1 h1
        _ = c - (af + ag) := ENNReal.add_halves _
    calc af + d + (ag + d) = af + ag + (d + d) := by ac_rfl
      _ ≤ af + ag + (c - (af + ag)) := add_le_add_right h2d (af + ag)
      _ = c := add_tsub_cancel_of_le hlt.le
  obtain ⟨a, ha_ev, ha_lt⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right hf hd0.ne')
  obtain ⟨b, hb_ev, hb_lt⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right hg hd0.ne')
  have hmem : a + b ∈ {u | ∀ᶠ x in l, f x + g x ≤ u} := by
    change ∀ᶠ x in l, f x + g x ≤ a + b
    filter_upwards [ha_ev, hb_ev] with x hx hy using add_le_add hx hy
  exact (sInf_le hmem).trans_lt ((ENNReal.add_lt_add ha_lt hb_lt).trans_le hle)

private lemma limsup_const_mul_ennreal {α : Type*} {l : Filter α} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (f : α → ℝ≥0∞) :
    limsup (fun x ↦ c * f x) l = c * limsup f l := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [zero_mul]
    rw [limsup_eq]
    exact le_antisymm (sInf_le (Eventually.of_forall fun _ ↦ le_rfl)) bot_le
  apply le_antisymm
  · rw [limsup_eq, limsup_eq]
    refine le_of_forall_gt fun b hb ↦ ?_
    have hdiv_lt : sInf {a | ∀ᶠ x in l, f x ≤ a} < b / c := by
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc), mul_comm]
    obtain ⟨a, ha_ev, ha_lt⟩ := sInf_lt_iff.mp hdiv_lt
    have hmem : c * a ∈ {u | ∀ᶠ x in l, c * f x ≤ u} := by
      change ∀ᶠ x in l, c * f x ≤ c * a
      filter_upwards [ha_ev] with x hx using mul_le_mul_right hx c
    have hca : c * a < b := by
      rw [mul_comm]
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc)).mp ha_lt
    exact (sInf_le hmem).trans_lt hca
  · rw [limsup_eq, limsup_eq]
    refine le_sInf fun a ha ↦ ?_
    have hfa : a / c ∈ {d | ∀ᶠ x in l, f x ≤ d} := by
      change ∀ᶠ x in l, f x ≤ a / c
      exact ha.mono fun x hx ↦ by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc), mul_comm]
        exact hx
    have hle : sInf {d | ∀ᶠ x in l, f x ≤ d} ≤ a / c := sInf_le hfa
    calc c * sInf {d | ∀ᶠ x in l, f x ≤ d} ≤ c * (a / c) := mul_le_mul_right hle c
      _ = a := ENNReal.mul_div_cancel hc0 hc

private lemma limsup_eq_iInf_ball_sup {X : Type*} [PseudoMetricSpace X] (F : X → ℝ≥0∞) (x₀ : X) :
    limsup F (𝓝[≠] x₀) =
      ⨅ (r : ℝ) (_ : 0 < r), ⨆ (x : X) (_ : x ∈ ball x₀ r) (_ : x ≠ x₀), F x := by
  apply le_antisymm
  · refine le_iInf₂ fun r hr ↦ ?_
    rw [limsup_eq]
    refine sInf_le (show ∀ᶠ x in 𝓝[≠] x₀, F x ≤ _ by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      exact ⟨r, hr, fun x hx hne ↦ le_iSup₂_of_le x hx (le_iSup_of_le hne le_rfl)⟩)
  · rw [limsup_eq]
    refine le_sInf fun a ha ↦ ?_
    rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ha) with ⟨r, hr, hball⟩
    exact iInf₂_le_of_le r hr (iSup₂_le fun x hx ↦ iSup_le fun hne ↦ hball hx hne)

private lemma neBot_nhdsNE_of_normedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (x₀ : E) : NeBot (𝓝[≠] x₀) := by
  rw [nhdsWithin_neBot]
  intro s hs
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨x₀ + (r / (2 * ‖v‖)) • v, hsub ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hnv.ne']
    linarith
  · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, smul_eq_zero]
    push Not; exact ⟨by positivity, hv⟩

end Helpers

/-! ### 1. Pointwise modulus-of-continuity coefficient -/

section Definitions

variable {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]

/-- The local supremum on the punctured ball `ball x₀ r \ {x₀}` of the incremental quotient
`‖f x - f x₀‖ / δ (dist x x₀)` in `ℝ≥0∞`. -/
def ballModulusSup (δ : ℝ → ℝ) (f : X → Y) (x₀ : X) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (_ : x ∈ ball x₀ r) (_ : x ≠ x₀),
    ENNReal.ofReal (‖f x - f x₀‖ / δ (dist x x₀))

theorem ballModulusSup_def (δ : ℝ → ℝ) (f : X → Y) (x₀ : X) (r : ℝ) :
    ballModulusSup δ f x₀ r =
      ⨆ (x : X) (_ : x ∈ ball x₀ r) (_ : x ≠ x₀),
        ENNReal.ofReal (‖f x - f x₀‖ / δ (dist x x₀)) := rfl

/-- Monotonicity of `ballModulusSup` in the ball radius `r`. -/
theorem ballModulusSup_mono {δ : ℝ → ℝ} {f : X → Y} {x₀ : X} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    ballModulusSup δ f x₀ r₁ ≤ ballModulusSup δ f x₀ r₂ := by
  refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
  exact le_iSup₂_of_le x (ball_subset_ball h hx) (le_iSup_of_le hne le_rfl)

/-- Pointwise asymptotic modulus-of-continuity coefficient of `f` at `x₀` with respect to a
modulus function `δ : ℝ → ℝ`:
$$[f]_{\delta; x_0} = \inf_{r > 0} \sup_{x \in B_r(x_0) \setminus \{x_0\}}
  \frac{\|f(x) - f(x_0)\|}{\delta(d(x, x_0))} \in [0, \infty].$$
Since `r ↦ ballModulusSup δ f x₀ r` is monotone on `(0, ∞)`, this infimum equals the right-hand
limit `lim_{r → 0⁺} ballModulusSup δ f x₀ r`. -/
def modulusCoeff (δ : ℝ → ℝ) (f : X → Y) (x₀ : X) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 < r), ballModulusSup δ f x₀ r

theorem modulusCoeff_def (δ : ℝ → ℝ) (f : X → Y) (x₀ : X) :
    modulusCoeff δ f x₀ = ⨅ (r : ℝ) (_ : 0 < r), ballModulusSup δ f x₀ r := rfl

/-- The monotone family `r ↦ ballModulusSup δ f x₀ r` converges to `modulusCoeff δ f x₀` as
`r → 0⁺`. -/
theorem tendsto_ballModulusSup_modulusCoeff (δ : ℝ → ℝ) (f : X → Y) (x₀ : X) :
    Tendsto (ballModulusSup δ f x₀) (𝓝[>] 0) (𝓝 (modulusCoeff δ f x₀)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact ha.trans_le (iInf₂_le r hr)
  · rw [modulusCoeff_def] at hb
    obtain ⟨r₀, hr₀_lt⟩ := iInf_lt_iff.mp hb
    obtain ⟨hr₀, hlt⟩ := iInf_lt_iff.mp hr₀_lt
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact (ballModulusSup_mono hr.2.le).trans_lt hlt

/-- Characterization of `modulusCoeff` as the limit superior along punctured neighborhoods
`𝓝[≠] x₀`. -/
theorem modulusCoeff_eq_limsup (δ : ℝ → ℝ) (f : X → Y) (x₀ : X) :
    modulusCoeff δ f x₀ =
      limsup (fun x ↦ ENNReal.ofReal (‖f x - f x₀‖ / δ (dist x x₀))) (𝓝[≠] x₀) :=
  (limsup_eq_iInf_ball_sup _ x₀).symm

/-- Pointwise $\beta$-Hölder coefficient `[f]_{β; x₀}` with modulus $\delta(s) = s^\beta$. -/
def holderCoeff (β : ℝ) (f : X → Y) (x₀ : X) : ℝ≥0∞ :=
  modulusCoeff (fun s ↦ s ^ β) f x₀

theorem holderCoeff_def (β : ℝ) (f : X → Y) (x₀ : X) :
    holderCoeff β f x₀ = modulusCoeff (fun s ↦ s ^ β) f x₀ := rfl

/-- The logarithmic modulus of continuity $\delta_\gamma(s) = (\log(1 / s))^{-\gamma}$ for
`s > 0` and `γ ∈ ℝ`. -/
def logHolderModulus (γ : ℝ) (s : ℝ) : ℝ :=
  (Real.log (1 / s)) ^ (-γ)

theorem logHolderModulus_def (γ : ℝ) (s : ℝ) :
    logHolderModulus γ s = (Real.log (1 / s)) ^ (-γ) := rfl

/-- Pointwise log-Hölder coefficient `[f]_{(log(1/s))^{-γ}; x₀}` of exponent `γ`. -/
def logHolderCoeff (γ : ℝ) (f : X → Y) (x₀ : X) : ℝ≥0∞ :=
  modulusCoeff (logHolderModulus γ) f x₀

theorem logHolderCoeff_def (γ : ℝ) (f : X → Y) (x₀ : X) :
    logHolderCoeff γ f x₀ = modulusCoeff (logHolderModulus γ) f x₀ := rfl

end Definitions

/-! ### 2. Algebraic properties of pointwise coefficients -/

section Algebra

variable {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]

@[simp]
theorem ballModulusSup_const (δ : ℝ → ℝ) (c : Y) (x₀ : X) (r : ℝ) :
    ballModulusSup δ (fun _ ↦ c) x₀ r = 0 := by
  simp [ballModulusSup_def]

@[simp]
theorem modulusCoeff_const (δ : ℝ → ℝ) (c : Y) (x₀ : X) :
    modulusCoeff δ (fun _ ↦ c) x₀ = 0 := by
  rw [modulusCoeff_def]
  exact le_antisymm (iInf₂_le_of_le 1 zero_lt_one (by simp)) bot_le

@[simp]
theorem holderCoeff_const (β : ℝ) (c : Y) (x₀ : X) :
    holderCoeff β (fun _ ↦ c) x₀ = 0 :=
  modulusCoeff_const _ c x₀

@[simp]
theorem logHolderCoeff_const (γ : ℝ) (c : Y) (x₀ : X) :
    logHolderCoeff γ (fun _ ↦ c) x₀ = 0 :=
  modulusCoeff_const _ c x₀

@[simp]
theorem modulusCoeff_zero (δ : ℝ → ℝ) (x₀ : X) :
    modulusCoeff δ (0 : X → Y) x₀ = 0 :=
  modulusCoeff_const δ 0 x₀

@[simp]
theorem logHolderCoeff_zero (γ : ℝ) (x₀ : X) :
    logHolderCoeff γ (0 : X → Y) x₀ = 0 :=
  modulusCoeff_zero _ x₀

/-- Negation invariance of `modulusCoeff`. -/
@[simp]
theorem modulusCoeff_neg (δ : ℝ → ℝ) (f : X → Y) (x₀ : X) :
    modulusCoeff δ (-f) x₀ = modulusCoeff δ f x₀ := by
  rw [modulusCoeff_eq_limsup, modulusCoeff_eq_limsup]
  refine limsup_congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev]

/-- Local congruence: if `f = g` on a neighborhood of `x₀`, then they have the same pointwise
modulus-of-continuity coefficient at `x₀`. -/
theorem modulusCoeff_congr_nhds {δ : ℝ → ℝ} {f g : X → Y} {x₀ : X}
    (hfg : f =ᶠ[𝓝 x₀] g) :
    modulusCoeff δ f x₀ = modulusCoeff δ g x₀ := by
  have hx₀ : f x₀ = g x₀ := hfg.self_of_nhds
  rw [modulusCoeff_eq_limsup, modulusCoeff_eq_limsup]
  refine limsup_congr ?_
  filter_upwards [nhdsWithin_le_nhds hfg] with x hx
  rw [hx, hx₀]

/-- Monotonicity of `modulusCoeff` in the numerator bound near `x₀`. -/
theorem modulusCoeff_le_of_eventually_norm_le {δ₁ δ₂ : ℝ → ℝ} {f g : X → Y} {x₀ : X}
    (h : ∀ᶠ x in 𝓝[≠] x₀,
      ‖f x - f x₀‖ / δ₁ (dist x x₀) ≤ ‖g x - g x₀‖ / δ₂ (dist x x₀)) :
    modulusCoeff δ₁ f x₀ ≤ modulusCoeff δ₂ g x₀ := by
  rw [modulusCoeff_eq_limsup, modulusCoeff_eq_limsup]
  exact limsup_le_limsup (h.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)

/-- Scalar homogeneity of `modulusCoeff`. -/
theorem modulusCoeff_smul [NormedSpace ℝ Y] {δ : ℝ → ℝ} {f : X → Y} {x₀ : X} (c : ℝ) :
    modulusCoeff δ (c • f) x₀ = ENNReal.ofReal |c| * modulusCoeff δ f x₀ := by
  rw [modulusCoeff_eq_limsup, modulusCoeff_eq_limsup,
    ← limsup_const_mul_ennreal ENNReal.ofReal_ne_top]
  refine limsup_congr (Eventually.of_forall fun x ↦ ?_)
  rw [← ENNReal.ofReal_mul (abs_nonneg c)]
  congr 1
  simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]

end Algebra

section MetricAlgebra

variable {X Y : Type*} [MetricSpace X] [SeminormedAddCommGroup Y]

/-- Subadditivity of `modulusCoeff` on a metric space when the modulus `δ` is eventually
nonnegative near `0⁺`. -/
theorem modulusCoeff_add_le {δ : ℝ → ℝ} {f g : X → Y} {x₀ : X}
    (hδ : ∀ᶠ s in 𝓝[>] 0, 0 ≤ δ s) :
    modulusCoeff δ (f + g) x₀ ≤ modulusCoeff δ f x₀ + modulusCoeff δ g x₀ := by
  have hδ_x : ∀ᶠ x in 𝓝[≠] x₀, 0 ≤ δ (dist x x₀) :=
    (tendsto_dist_nhdsNE_nhdsGT_zero x₀).eventually hδ
  rw [modulusCoeff_eq_limsup, modulusCoeff_eq_limsup, modulusCoeff_eq_limsup]
  refine (limsup_le_limsup (hδ_x.mono fun x hδx ↦ ?_)).trans (limsup_add_le_ennreal _ _)
  rw [← ENNReal.ofReal_add (div_nonneg (norm_nonneg _) hδx) (div_nonneg (norm_nonneg _) hδx)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hδx
  simpa only [Pi.add_apply, add_sub_add_comm] using norm_add_le (f x - f x₀) (g x - g x₀)

/-- Subadditivity of the pointwise log-Hölder coefficient `[f + g] ≤ [f] + [g]`. -/
theorem logHolderCoeff_add_le {γ : ℝ} {f g : X → Y} {x₀ : X} :
    logHolderCoeff γ (f + g) x₀ ≤ logHolderCoeff γ f x₀ + logHolderCoeff γ g x₀ := by
  refine modulusCoeff_add_le ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  have hlog : 0 < Real.log (1 / s) := Real.log_pos ((one_lt_div hs.1).mpr (by linarith [hs.2]))
  exact (Real.rpow_pos_of_pos hlog (-γ)).le

/-- Perturbation invariance: if `modulusCoeff δ r x₀ = 0`, then adding `r` preserves
`modulusCoeff δ f x₀` (for eventually nonnegative `δ`). -/
theorem modulusCoeff_add_eq_of_eq_zero {δ : ℝ → ℝ} {f r : X → Y} {x₀ : X}
    (hδ : ∀ᶠ s in 𝓝[>] 0, 0 ≤ δ s) (hr : modulusCoeff δ r x₀ = 0) :
    modulusCoeff δ (f + r) x₀ = modulusCoeff δ f x₀ := by
  have hneg : modulusCoeff δ (-r) x₀ = 0 := by rw [modulusCoeff_neg, hr]
  apply le_antisymm
  · calc modulusCoeff δ (f + r) x₀ ≤ modulusCoeff δ f x₀ + modulusCoeff δ r x₀ :=
          modulusCoeff_add_le hδ
      _ = modulusCoeff δ f x₀ := by rw [hr, add_zero]
  · calc modulusCoeff δ f x₀ = modulusCoeff δ ((f + r) + (-r)) x₀ := by simp
      _ ≤ modulusCoeff δ (f + r) x₀ + modulusCoeff δ (-r) x₀ := modulusCoeff_add_le hδ
      _ = modulusCoeff δ (f + r) x₀ := by rw [hneg, add_zero]

end MetricAlgebra

/-! ### 3. Bi-Lipschitz transfer of ball suprema and pointwise coefficients -/

section BiLipschitz

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Z] [SeminormedAddCommGroup Y]

/-- For a map `φ : X → Z` satisfying two-sided local Lipschitz bounds on `ball x₀ r₀` and
covering `ball (φ x₀) (r₀ / L)` inside `φ '' ball x₀ r₀`, the right-hand limit of the ball
supremum of any function `F : Z → ℝ≥0∞` is preserved under precomposition by `φ`. -/
theorem iInf_ball_sup_comp_eq {φ : X → Z} {x₀ : X} {r₀ L : ℝ} (hr₀ : 0 < r₀) (hL : 0 < L)
    (hupper : ∀ x ∈ ball x₀ r₀, dist (φ x) (φ x₀) ≤ L * dist x x₀)
    (hlower : ∀ x ∈ ball x₀ r₀, dist x x₀ ≤ L * dist (φ x) (φ x₀))
    (hcover : ∀ r ∈ Ioo 0 (r₀ / L), ball (φ x₀) r ⊆ φ '' ball x₀ (L * r))
    (F : Z → ℝ≥0∞) :
    (⨅ (r : ℝ) (_ : 0 < r), ⨆ (x : X) (_ : x ∈ ball x₀ r) (_ : x ≠ x₀), F (φ x)) =
      ⨅ (r : ℝ) (_ : 0 < r), ⨆ (y : Z) (_ : y ∈ ball (φ x₀) r) (_ : y ≠ φ x₀), F y := by
  have hφ_ne : ∀ {x : X}, x ∈ ball x₀ r₀ → x ≠ x₀ → φ x ≠ φ x₀ := by
    intro x hx hne heq
    have h1 := hlower x hx
    rw [heq, dist_self, mul_zero] at h1
    exact hne (dist_le_zero.mp h1)
  apply le_antisymm
  · refine le_iInf₂ fun r hr ↦ ?_
    set r' : ℝ := min (r₀ / 2) (r / L)
    have hr' : 0 < r' := lt_min (half_pos hr₀) (div_pos hr hL)
    refine iInf₂_le_of_le r' hr' ?_
    refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
    have hxr₀ : x ∈ ball x₀ r₀ :=
      ball_subset_ball ((min_le_left _ _).trans (half_le_self hr₀.le)) hx
    have hφx : φ x ∈ ball (φ x₀) r := by
      rw [mem_ball] at hx ⊢
      calc dist (φ x) (φ x₀) ≤ L * dist x x₀ := hupper x hxr₀
        _ < L * r' := mul_lt_mul_of_pos_left hx hL
        _ ≤ L * (r / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
        _ = r := mul_div_cancel₀ r hL.ne'
    exact le_iSup₂_of_le (φ x) hφx (le_iSup_of_le (hφ_ne hxr₀ hne) le_rfl)
  · refine le_iInf₂ fun r hr ↦ ?_
    set r' : ℝ := min (r₀ / (2 * L)) (r / L)
    have hr' : 0 < r' := lt_min (div_pos hr₀ (by positivity)) (div_pos hr hL)
    have hr'_lt : r' < r₀ / L := by
      refine (min_le_left _ _).trans_lt ?_
      rw [div_lt_div_iff₀ (by positivity) hL]
      nlinarith
    refine iInf₂_le_of_le r' hr' ?_
    refine iSup₂_le fun y hy ↦ iSup_le fun hne ↦ ?_
    have hmem : y ∈ φ '' ball x₀ (L * r') := hcover r' ⟨hr', hr'_lt⟩ hy
    rcases hmem with ⟨x, hx, rfl⟩
    have hx_r : x ∈ ball x₀ r := by
      refine ball_subset_ball ?_ hx
      calc L * r' ≤ L * (r / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
        _ = r := mul_div_cancel₀ r hL.ne'
    have hxne : x ≠ x₀ := by
      intro heq; subst heq; exact hne rfl
    exact le_iSup₂_of_le x hx_r (le_iSup_of_le hxne le_rfl)

/-- For `γ > 0` and any map `φ : X → Z` with local two-sided Lipschitz constant `L ≥ 1` at `x₀`,
the log-Hölder modulus ratio
`logHolderModulus γ (dist (φ x) (φ x₀)) / logHolderModulus γ (dist x x₀)` tends to `1` as
`x → x₀` (`x ≠ x₀`). -/
theorem logHolderModulus_ratio_tendsto_one {γ L r₀ : ℝ} (hγ : 0 < γ) (hL : 1 ≤ L) (hr₀ : 0 < r₀)
    {φ : X → Z} {x₀ : X}
    (hupper : ∀ x ∈ ball x₀ r₀, dist (φ x) (φ x₀) ≤ L * dist x x₀)
    (hlower : ∀ x ∈ ball x₀ r₀, dist x x₀ ≤ L * dist (φ x) (φ x₀)) :
    Tendsto
      (fun x ↦ logHolderModulus γ (dist (φ x) (φ x₀)) / logHolderModulus γ (dist x x₀))
      (𝓝[≠] x₀) (𝓝 1) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let u : X → ℝ := fun x ↦ Real.log L / Real.log (1 / dist x x₀)
  have hu_tend : Tendsto u (𝓝[≠] x₀) (𝓝 0) := by
    have hdist := tendsto_dist_nhdsNE_nhdsGT_zero x₀
    have hinv : Tendsto (fun x ↦ 1 / dist x x₀) (𝓝[≠] x₀) atTop := by
      have h1 := tendsto_inv_nhdsGT_zero.comp hdist
      simpa only [Function.comp_def, one_div] using h1
    have hlog : Tendsto (fun x ↦ Real.log (1 / dist x x₀)) (𝓝[≠] x₀) atTop :=
      Real.tendsto_log_atTop.comp hinv
    exact tendsto_const_nhds.div_atTop hlog
  have hlow_tend : Tendsto (fun x ↦ (1 + u x) ^ (-γ)) (𝓝[≠] x₀) (𝓝 1) := by
    have h1 : Tendsto (fun x ↦ 1 + u x) (𝓝[≠] x₀) (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hu_tend
    have h2 := (Real.continuousAt_rpow_const 1 (-γ) (Or.inl one_ne_zero)).tendsto.comp h1
    simpa only [Function.comp_def, Real.one_rpow] using h2
  have hhigh_tend : Tendsto (fun x ↦ (1 - u x) ^ (-γ)) (𝓝[≠] x₀) (𝓝 1) := by
    have h1 : Tendsto (fun x ↦ 1 - u x) (𝓝[≠] x₀) (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hu_tend
    have h2 := (Real.continuousAt_rpow_const 1 (-γ) (Or.inl one_ne_zero)).tendsto.comp h1
    simpa only [Function.comp_def, Real.one_rpow] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend ?_ ?_
  · set r₁ : ℝ := min r₀ (1 / (2 * L * Real.exp 1))
    have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r₁, hr₁, fun x hx hne ↦ ?_⟩
    have hxr₀ : x ∈ ball x₀ r₀ := ball_subset_ball (min_le_left _ _) hx
    have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
    have hdx_lt : dist x x₀ < 1 / (2 * L * Real.exp 1) :=
      lt_of_lt_of_le hx (min_le_right _ _)
    have hLdx_lt : L * dist x x₀ < 1 / Real.exp 1 := by
      calc L * dist x x₀ < L * (1 / (2 * L * Real.exp 1)) := mul_lt_mul_of_pos_left hdx_lt hLpos
        _ = 1 / (2 * Real.exp 1) := by field_simp [hLpos.ne']
        _ < 1 / Real.exp 1 := by
            rw [div_lt_div_iff₀ (by positivity) (Real.exp_pos 1)]; linarith [Real.exp_pos 1]
    have hφ_pos : 0 < dist (φ x) (φ x₀) := by
      have h1 := hlower x hxr₀; nlinarith
    have hφ_le : dist (φ x) (φ x₀) ≤ L * dist x x₀ := hupper x hxr₀
    have hlog_x_pos : 0 < Real.log (1 / dist x x₀) := by
      refine Real.log_pos ?_; rw [one_lt_div hdx_pos]
      have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      exact hdx_lt.trans ((div_lt_one (by positivity)).mpr (by nlinarith))
    have hlog_φ_pos : 0 < Real.log (1 / dist (φ x) (φ x₀)) := by
      refine Real.log_pos ?_; rw [one_lt_div hφ_pos]
      have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      exact hφ_le.trans_lt (hLdx_lt.trans ((div_lt_one (Real.exp_pos 1)).mpr he))
    have hlog_upper : Real.log (1 / dist (φ x) (φ x₀)) ≤
        Real.log (1 / dist x x₀) * (1 + u x) := by
      have hdiv : 1 / dist (φ x) (φ x₀) ≤ L * (1 / dist x x₀) := by
        rw [mul_one_div, div_le_div_iff₀ hφ_pos hdx_pos]
        simpa [mul_comm] using hlower x hxr₀
      have h1 : Real.log (1 / dist (φ x) (φ x₀)) ≤ Real.log (L * (1 / dist x x₀)) :=
        Real.log_le_log (by positivity) hdiv
      rw [Real.log_mul hLpos.ne' (by positivity)] at h1
      have h2 : Real.log (1 / dist x x₀) * (1 + u x) = Real.log L + Real.log (1 / dist x x₀) := by
        dsimp only [u]; field_simp [hlog_x_pos.ne']; ring
      linarith
    have hratio : Real.log (1 / dist (φ x) (φ x₀)) / Real.log (1 / dist x x₀) ≤ 1 + u x :=
      (div_le_iff₀ hlog_x_pos).mpr (by linarith)
    have hratio_pos : 0 < Real.log (1 / dist (φ x) (φ x₀)) / Real.log (1 / dist x x₀) :=
      div_pos hlog_φ_pos hlog_x_pos
    rw [logHolderModulus_def, logHolderModulus_def,
      ← Real.div_rpow hlog_φ_pos.le hlog_x_pos.le (-γ)]
    exact Real.rpow_le_rpow_of_nonpos hratio_pos hratio (neg_nonpos.mpr hγ.le)
  · set r₁ : ℝ := min r₀ (1 / (2 * L * Real.exp 1))
    have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r₁, hr₁, fun x hx hne ↦ ?_⟩
    have hxr₀ : x ∈ ball x₀ r₀ := ball_subset_ball (min_le_left _ _) hx
    have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
    have hdx_lt : dist x x₀ < 1 / (2 * L * Real.exp 1) :=
      lt_of_lt_of_le hx (min_le_right _ _)
    have hLdx_lt : L * dist x x₀ < 1 / Real.exp 1 := by
      calc L * dist x x₀ < L * (1 / (2 * L * Real.exp 1)) := mul_lt_mul_of_pos_left hdx_lt hLpos
        _ = 1 / (2 * Real.exp 1) := by field_simp [hLpos.ne']
        _ < 1 / Real.exp 1 := by
            rw [div_lt_div_iff₀ (by positivity) (Real.exp_pos 1)]; linarith [Real.exp_pos 1]
    have hφ_pos : 0 < dist (φ x) (φ x₀) := by
      have h1 := hlower x hxr₀; nlinarith
    have hφ_le : dist (φ x) (φ x₀) ≤ L * dist x x₀ := hupper x hxr₀
    have hlog_x_gt : Real.log L + 1 < Real.log (1 / dist x x₀) := by
      have h1 : L * Real.exp 1 < 1 / dist x x₀ := by
        rw [lt_div_iff₀ hdx_pos]
        have := mul_lt_mul_of_pos_left hdx_lt (show (0 : ℝ) < 2 * L * Real.exp 1 by positivity)
        rw [mul_one_div_cancel (by positivity)] at this
        nlinarith [Real.exp_pos 1]
      have h2 := Real.log_lt_log (by positivity) h1
      rwa [Real.log_mul hLpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h2
    have hlog_x_pos : 0 < Real.log (1 / dist x x₀) := by linarith [Real.log_nonneg hL]
    have hlog_φ_pos : 0 < Real.log (1 / dist (φ x) (φ x₀)) := by
      refine Real.log_pos ?_; rw [one_lt_div hφ_pos]
      have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      exact hφ_le.trans_lt (hLdx_lt.trans ((div_lt_one (Real.exp_pos 1)).mpr he))
    have hlog_lower : Real.log (1 / dist x x₀) * (1 - u x) ≤
        Real.log (1 / dist (φ x) (φ x₀)) := by
      have hdiv : (1 / dist x x₀) / L ≤ 1 / dist (φ x) (φ x₀) := by
        rw [div_div, div_le_div_iff₀ (by positivity) hφ_pos]
        simpa [mul_comm] using hφ_le
      have h1 : Real.log ((1 / dist x x₀) / L) ≤ Real.log (1 / dist (φ x) (φ x₀)) :=
        Real.log_le_log (by positivity) hdiv
      rw [Real.log_div (by positivity) hLpos.ne'] at h1
      have h2 : Real.log (1 / dist x x₀) * (1 - u x) = Real.log (1 / dist x x₀) - Real.log L := by
        dsimp only [u]; field_simp [hlog_x_pos.ne']
      linarith
    have h1mu_pos : 0 < 1 - u x := by
      dsimp only [u]
      rw [sub_pos, div_lt_one hlog_x_pos]
      linarith
    have hratio : 1 - u x ≤ Real.log (1 / dist (φ x) (φ x₀)) / Real.log (1 / dist x x₀) :=
      (le_div_iff₀ hlog_x_pos).mpr (by linarith)
    rw [logHolderModulus_def, logHolderModulus_def,
      ← Real.div_rpow hlog_φ_pos.le hlog_x_pos.le (-γ)]
    exact Real.rpow_le_rpow_of_nonpos h1mu_pos hratio (neg_nonpos.mpr hγ.le)

/-- **Product-by-unit-limit lemma for `limsup` in `ℝ≥0∞`.** If `g : α → ℝ≥0∞` satisfies
`g x → 1` along a filter `l`, then `limsup (fun x ↦ F x * g x) l = limsup F l`. -/
theorem limsup_mul_eq_of_tendsto_one {α : Type*} {l : Filter α} {F g : α → ℝ≥0∞}
    (hg : Tendsto g l (𝓝 1)) :
    limsup (fun x ↦ F x * g x) l = limsup F l := by
  have hmul_le : ∀ (A B : α → ℝ≥0∞), Tendsto B l (𝓝 1) →
      limsup (fun x ↦ A x * B x) l ≤ limsup A l := by
    intro A B hB
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases htop : limsup A l = ⊤
    · simp [htop]
    by_cases hzero : limsup A l = 0
    · have hle2 : ∀ᶠ x in l, B x ≤ 2 :=
        (hB.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ≥0∞) < 2))).mono fun _ h ↦ h.le
      have hAB_le : limsup (fun x ↦ A x * B x) l ≤ limsup (fun x ↦ (2 : ℝ≥0∞) * A x) l :=
        limsup_le_limsup (hle2.mono fun x hx ↦ by rw [mul_comm]; exact mul_le_mul_left hx _)
      rw [limsup_const_mul_ennreal (by norm_num), hzero, mul_zero] at hAB_le
      exact hAB_le.trans bot_le
    let δ : ℝ≥0∞ := min 1 (ε / (2 * limsup A l))
    have hδ_pos : 0 < δ :=
      lt_min one_pos (ENNReal.div_pos hε.ne' (ENNReal.mul_ne_top (by norm_num) htop))
    have h1lt : (1 : ℝ≥0∞) < 1 + δ := ENNReal.lt_add_right ENNReal.one_ne_top hδ_pos.ne'
    have hB_le : ∀ᶠ x in l, B x ≤ 1 + δ :=
      (hB.eventually (Iio_mem_nhds h1lt)).mono fun _ h ↦ h.le
    have hstep1 : limsup (fun x ↦ A x * B x) l ≤ limsup (fun x ↦ (1 + δ) * A x) l :=
      limsup_le_limsup (hB_le.mono fun x hx ↦ by rw [mul_comm]; exact mul_le_mul_left hx _)
    have h1δ_ne_top : (1 + δ : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
        ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)⟩
    rw [limsup_const_mul_ennreal h1δ_ne_top, add_mul, one_mul] at hstep1
    refine hstep1.trans (add_le_add_right ?_ (limsup A l))
    calc δ * limsup A l ≤ (ε / (2 * limsup A l)) * limsup A l :=
          mul_le_mul_left (min_le_right _ _) _
      _ = ε / 2 := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          calc (2 : ℝ≥0∞)⁻¹ * (limsup A l)⁻¹ * ε * limsup A l
            _ = ε * (2 : ℝ≥0∞)⁻¹ * ((limsup A l)⁻¹ * limsup A l) := by ring
            _ = ε * (2 : ℝ≥0∞)⁻¹ * 1 := by rw [ENNReal.inv_mul_cancel hzero htop]
            _ = ε / 2 := by rw [mul_one, ENNReal.div_eq_inv_mul, mul_comm]
      _ ≤ ε := ENNReal.half_le_self
  apply le_antisymm (hmul_le F g hg)
  have hg_inv : Tendsto (fun x ↦ (g x)⁻¹) l (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have h1lt : (1 : ℝ≥0∞) < a⁻¹ := by
        rw [← inv_one]; exact ENNReal.inv_lt_inv.mpr ha
      exact (hg.eventually (Iio_mem_nhds h1lt)).mono fun x hx ↦ by
        rw [← inv_inv a]; exact ENNReal.inv_lt_inv.mpr hx
    · have hlt1 : b⁻¹ < (1 : ℝ≥0∞) := by
        rw [← inv_one]; exact ENNReal.inv_lt_inv.mpr hb
      exact (hg.eventually (Ioi_mem_nhds hlt1)).mono fun x hx ↦ by
        rw [← inv_inv b]; exact ENNReal.inv_lt_inv.mpr hx
  have hg_ne0 : ∀ᶠ x in l, g x ≠ 0 :=
    (hg.eventually (Ioi_mem_nhds zero_lt_one)).mono fun _ h ↦ h.ne'
  have hg_netop : ∀ᶠ x in l, g x ≠ ⊤ :=
    (hg.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ≥0∞) < 2))).mono fun _ h ↦ ne_top_of_lt h
  have hEq : limsup F l = limsup (fun x ↦ (F x * g x) * (g x)⁻¹) l := by
    refine limsup_congr ?_
    filter_upwards [hg_ne0, hg_netop] with x h0 htop
    rw [mul_assoc, ENNReal.mul_inv_cancel h0 htop, mul_one]
  rw [hEq]
  exact hmul_le (fun x ↦ F x * g x) (fun x ↦ (g x)⁻¹) hg_inv

/-- **Bi-Lipschitz invariance of pointwise log-Hölder coefficients.**
If `γ > 0` and `φ : X → Z` is locally bi-Lipschitz at `x₀` (covering small balls around `φ x₀`),
then for every `f : Z → Y`,
$$[f \circ \varphi]_{(\log(1/s))^{-\gamma}; x_0} = [f]_{(\log(1/s))^{-\gamma}; \varphi(x_0)}.$$ -/
theorem logHolderCoeff_comp_eq {γ L r₀ : ℝ} (hγ : 0 < γ) (hL : 1 ≤ L) (hr₀ : 0 < r₀)
    {φ : X → Z} {x₀ : X}
    (hupper : ∀ x ∈ ball x₀ r₀, dist (φ x) (φ x₀) ≤ L * dist x x₀)
    (hlower : ∀ x ∈ ball x₀ r₀, dist x x₀ ≤ L * dist (φ x) (φ x₀))
    (hcover : ∀ r ∈ Ioo 0 (r₀ / L), ball (φ x₀) r ⊆ φ '' ball x₀ (L * r))
    (f : Z → Y) :
    logHolderCoeff γ (f ∘ φ) x₀ = logHolderCoeff γ f (φ x₀) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hrat_real := logHolderModulus_ratio_tendsto_one hγ hL hr₀ hupper hlower
  have hrat_enn : Tendsto
      (fun x ↦ ENNReal.ofReal
        (logHolderModulus γ (dist (φ x) (φ x₀)) / logHolderModulus γ (dist x x₀)))
      (𝓝[≠] x₀) (𝓝 1) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp hrat_real
    simpa only [Function.comp_def, ENNReal.ofReal_one] using h1
  have hstep1 : logHolderCoeff γ (f ∘ φ) x₀ =
      limsup (fun x ↦
        ENNReal.ofReal (‖f (φ x) - f (φ x₀)‖ / logHolderModulus γ (dist (φ x) (φ x₀))))
        (𝓝[≠] x₀) := by
    rw [logHolderCoeff_def, modulusCoeff_eq_limsup]
    have hcongr : (fun x ↦ ENNReal.ofReal
        (‖(f ∘ φ) x - (f ∘ φ) x₀‖ / logHolderModulus γ (dist x x₀))) =ᶠ[𝓝[≠] x₀]
      (fun x ↦
        ENNReal.ofReal (‖f (φ x) - f (φ x₀)‖ / logHolderModulus γ (dist (φ x) (φ x₀))) *
        ENNReal.ofReal
          (logHolderModulus γ (dist (φ x) (φ x₀)) / logHolderModulus γ (dist x x₀))) := by
      set r₁ : ℝ := min r₀ (1 / (2 * L * Real.exp 1))
      have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
      refine (eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
        ⟨r₁, hr₁, fun x hx hne ↦ ?_⟩))
      dsimp only [Function.comp_apply]
      have hxr₀ : x ∈ ball x₀ r₀ := ball_subset_ball (min_le_left _ _) hx
      have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
      have hdx_lt : dist x x₀ < 1 / (2 * L * Real.exp 1) :=
        lt_of_lt_of_le hx (min_le_right _ _)
      have hLdx_lt : L * dist x x₀ < 1 / Real.exp 1 := by
        calc L * dist x x₀ < L * (1 / (2 * L * Real.exp 1)) := mul_lt_mul_of_pos_left hdx_lt hLpos
          _ = 1 / (2 * Real.exp 1) := by field_simp [hLpos.ne']
          _ < 1 / Real.exp 1 := by
              rw [div_lt_div_iff₀ (by positivity) (Real.exp_pos 1)]; linarith [Real.exp_pos 1]
      have hφ_pos : 0 < dist (φ x) (φ x₀) := by
        have h1 := hlower x hxr₀; nlinarith
      have hφ_le : dist (φ x) (φ x₀) ≤ L * dist x x₀ := hupper x hxr₀
      have hlog_x_pos : 0 < Real.log (1 / dist x x₀) := by
        refine Real.log_pos ?_; rw [one_lt_div hdx_pos]
        have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        exact hdx_lt.trans ((div_lt_one (by positivity)).mpr (by nlinarith))
      have hlog_φ_pos : 0 < Real.log (1 / dist (φ x) (φ x₀)) := by
        refine Real.log_pos ?_; rw [one_lt_div hφ_pos]
        have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        exact hφ_le.trans_lt (hLdx_lt.trans ((div_lt_one (Real.exp_pos 1)).mpr he))
      have hmod_x_pos : 0 < logHolderModulus γ (dist x x₀) :=
        Real.rpow_pos_of_pos hlog_x_pos _
      have hmod_φ_pos : 0 < logHolderModulus γ (dist (φ x) (φ x₀)) :=
        Real.rpow_pos_of_pos hlog_φ_pos _
      rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hmod_φ_pos.le)]
      congr 1
      field_simp [hmod_x_pos.ne', hmod_φ_pos.ne']
    rw [limsup_congr hcongr]
    exact limsup_mul_eq_of_tendsto_one hrat_enn
  let F : Z → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (‖f y - f (φ x₀)‖ / logHolderModulus γ (dist y (φ x₀)))
  have htrans := iInf_ball_sup_comp_eq hr₀ hLpos hupper hlower hcover F
  rw [hstep1, limsup_eq_iInf_ball_sup]
  exact htrans

/-- **Bi-Lipschitz invariance of pointwise log-Hölder coefficients for global bi-Lipschitz
bijections `φ : X ≃ Z`.** -/
theorem logHolderCoeff_comp_equiv_eq {γ L : ℝ} (hγ : 0 < γ) (hL : 1 ≤ L)
    (φ : X ≃ Z)
    (hupper : ∀ x y : X, dist (φ x) (φ y) ≤ L * dist x y)
    (hlower : ∀ x y : X, dist x y ≤ L * dist (φ x) (φ y))
    (f : Z → Y) (x₀ : X) :
    logHolderCoeff γ (f ∘ φ) x₀ = logHolderCoeff γ f (φ x₀) := by
  refine logHolderCoeff_comp_eq hγ hL zero_lt_one (fun x _ ↦ hupper x x₀)
    (fun x _ ↦ hlower x x₀) (fun r _ y hy ↦ ?_) f
  refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
  rw [mem_ball] at hy ⊢
  calc dist (φ.symm y) x₀ ≤ L * dist (φ (φ.symm y)) (φ x₀) := hlower _ _
    _ = L * dist y (φ x₀) := by rw [φ.apply_symm_apply]
    _ < L * r := mul_lt_mul_of_pos_left hy (zero_lt_one.trans_le hL)

/-- **Two-sided scaling bounds for pointwise $\beta$-Hölder coefficients under a local
bi-Lipschitz map.** If `β > 0` and `φ : X → Z` satisfies
`L₁⁻¹ * dist x x₀ ≤ dist (φ x) (φ x₀) ≤ L₂ * dist x x₀` near `x₀` and covers small balls, then
`L₁⁻¹ ^ β * holderCoeff β f (φ x₀) ≤ holderCoeff β (f ∘ φ) x₀ ≤ L₂ ^ β * holderCoeff β f (φ x₀)`. -/
theorem holderCoeff_comp_bounds {β L₁ L₂ r₀ : ℝ} (hβ : 0 < β) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hr₀ : 0 < r₀) {φ : X → Z} {x₀ : X}
    (hupper : ∀ x ∈ ball x₀ r₀, dist (φ x) (φ x₀) ≤ L₂ * dist x x₀)
    (hlower : ∀ x ∈ ball x₀ r₀, dist x x₀ ≤ L₁ * dist (φ x) (φ x₀))
    (hcover : ∀ r ∈ Ioo 0 (r₀ / max L₁ L₂), ball (φ x₀) r ⊆ φ '' ball x₀ (max L₁ L₂ * r))
    (f : Z → Y) :
    ENNReal.ofReal (L₁ ^ (-β)) * holderCoeff β f (φ x₀) ≤ holderCoeff β (f ∘ φ) x₀ ∧
    holderCoeff β (f ∘ φ) x₀ ≤ ENNReal.ofReal (L₂ ^ β) * holderCoeff β f (φ x₀) := by
  let L : ℝ := max L₁ L₂
  have hL : 0 < L := lt_of_lt_of_le hL₁ (le_max_left _ _)
  let F : Z → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖f y - f (φ x₀)‖ / (dist y (φ x₀)) ^ β)
  have hF_eq : limsup (fun x ↦ F (φ x)) (𝓝[≠] x₀) = holderCoeff β f (φ x₀) := by
    rw [limsup_eq_iInf_ball_sup, iInf_ball_sup_comp_eq hr₀ hL
      (fun x hx ↦ (hupper x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
      (fun x hx ↦ (hlower x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
      hcover F, holderCoeff_def, modulusCoeff_def]
    rfl
  constructor
  · rw [← hF_eq, ← limsup_const_mul_ennreal ENNReal.ofReal_ne_top,
      holderCoeff_def, modulusCoeff_eq_limsup]
    refine limsup_le_limsup ?_
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r₀, hr₀, fun x hx hne ↦ ?_⟩
    have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
    have hφ_pos : 0 < dist (φ x) (φ x₀) := by
      have h1 := hlower x hx; nlinarith
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL₁.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [Function.comp_apply]
    have hpow : (dist x x₀) ^ β ≤ L₁ ^ β * (dist (φ x) (φ x₀)) ^ β := by
      rw [← Real.mul_rpow hL₁.le hφ_pos.le]
      exact Real.rpow_le_rpow hdx_pos.le (hlower x hx) hβ.le
    have hdiv : L₁ ^ (-β) * (‖f (φ x) - f (φ x₀)‖ / (dist (φ x) (φ x₀)) ^ β) =
        ‖f (φ x) - f (φ x₀)‖ / (L₁ ^ β * (dist (φ x) (φ x₀)) ^ β) := by
      rw [Real.rpow_neg hL₁.le, inv_mul_eq_div, div_div, mul_comm]
    rw [hdiv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hdx_pos β) hpow
  · rw [← hF_eq, ← limsup_const_mul_ennreal ENNReal.ofReal_ne_top,
      holderCoeff_def, modulusCoeff_eq_limsup]
    refine limsup_le_limsup ?_
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r₀, hr₀, fun x hx hne ↦ ?_⟩
    have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
    have hφ_pos : 0 < dist (φ x) (φ x₀) := by
      have h1 := hlower x hx; nlinarith
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL₂.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [Function.comp_apply]
    have hpow : (dist (φ x) (φ x₀)) ^ β ≤ L₂ ^ β * (dist x x₀) ^ β := by
      rw [← Real.mul_rpow hL₂.le hdx_pos.le]
      exact Real.rpow_le_rpow hφ_pos.le (hupper x hx) hβ.le
    have hdiv : L₂ ^ β * (‖f (φ x) - f (φ x₀)‖ / (dist (φ x) (φ x₀)) ^ β) =
        ‖f (φ x) - f (φ x₀)‖ / ((dist (φ x) (φ x₀)) ^ β / L₂ ^ β) := by
      rw [div_div_eq_mul_div, mul_comm]
      ring
    rw [hdiv]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hL₂ β)).mpr (by linarith)

end BiLipschitz

/-! ### 4. Concrete positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: on any nontrivial real normed space, the function equal to `0` at `x₀` and
`(log (1 / ‖x - x₀‖)) ^ (-γ)` for `x ≠ x₀` has exact pointwise log-Hölder coefficient `1` at `x₀`
for every `γ : ℝ`. -/
theorem logHolderCoeff_logHolderModulus_dist_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (γ : ℝ) (x₀ : E) :
    logHolderCoeff γ
      (Set.indicator {x₀}ᶜ (fun x ↦ logHolderModulus γ (dist x x₀))) x₀ = 1 := by
  rw [logHolderCoeff_def, modulusCoeff_eq_limsup]
  have hcongr : (fun x ↦ ENNReal.ofReal
      (‖Set.indicator {x₀}ᶜ (fun y ↦ logHolderModulus γ (dist y x₀)) x -
          Set.indicator {x₀}ᶜ (fun y ↦ logHolderModulus γ (dist y x₀)) x₀‖ /
        logHolderModulus γ (dist x x₀))) =ᶠ[𝓝[≠] x₀] fun _ ↦ (1 : ℝ≥0∞) := by
    refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
      ⟨1 / 2, by norm_num, fun x hx hne ↦ ?_⟩)
    dsimp only
    have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
    have hlog_pos : 0 < Real.log (1 / dist x x₀) := by
      refine Real.log_pos ?_; rw [one_lt_div hdx_pos]; linarith
    have hmod_pos : 0 < logHolderModulus γ (dist x x₀) := Real.rpow_pos_of_pos hlog_pos _
    have hmem : x ∈ ({x₀}ᶜ : Set E) := hne
    have hnot : x₀ ∉ ({x₀}ᶜ : Set E) := by simp
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, sub_zero, Real.norm_eq_abs,
      abs_of_pos hmod_pos, div_self hmod_pos.ne', ENNReal.ofReal_one]
  rw [limsup_congr hcongr]
  have hneBot : NeBot (𝓝[≠] x₀) := neBot_nhdsNE_of_normedSpace x₀
  exact limsup_const (1 : ℝ≥0∞)

/-- Positive witness: on any nontrivial real normed space, the identity map has pointwise
Lipschitz (`β = 1`) coefficient `1` at every point `x₀`. -/
theorem holderCoeff_id_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (x₀ : E) :
    holderCoeff 1 (id : E → E) x₀ = 1 := by
  rw [holderCoeff_def, modulusCoeff_eq_limsup]
  have hcongr : (fun x : E ↦ ENNReal.ofReal (‖id x - id x₀‖ / (dist x x₀) ^ (1 : ℝ))) =ᶠ[𝓝[≠] x₀]
      fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with x hne
    have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
    rw [id_eq, id_eq, Real.rpow_one, ← dist_eq_norm, div_self hdx_pos.ne', ENNReal.ofReal_one]
  rw [limsup_congr hcongr]
  have hneBot : NeBot (𝓝[≠] x₀) := neBot_nhdsNE_of_normedSpace x₀
  exact limsup_const (1 : ℝ≥0∞)

/-- Sharpness witness: any function with finite pointwise $\beta$-Hölder coefficient (`β > 0`) at
`x₀` has vanishing pointwise log-Hölder coefficient `[f]_{(log(1/s))^{-γ}; x₀} = 0` for every
`γ ∈ ℝ`. -/
theorem logHolderCoeff_eq_zero_of_holderCoeff_lt_top {X Y : Type*} [MetricSpace X]
    [SeminormedAddCommGroup Y] {β γ : ℝ} (hβ : 0 < β)
    {f : X → Y} {x₀ : X} (hf : holderCoeff β f x₀ < ⊤) :
    logHolderCoeff γ f x₀ = 0 := by
  by_cases hbot : 𝓝[≠] x₀ = ⊥
  · rw [logHolderCoeff_def, modulusCoeff_eq_limsup, hbot, limsup_eq]
    exact le_antisymm (sInf_le (by simp)) bot_le
  have hneBot : NeBot (𝓝[≠] x₀) := ⟨hbot⟩
  obtain ⟨r₀, hr₀, M, hM⟩ : ∃ r₀ > 0, ∃ M ≥ (0 : ℝ),
      ∀ x ∈ ball x₀ r₀, x ≠ x₀ → ‖f x - f x₀‖ ≤ M * (dist x x₀) ^ β := by
    rw [holderCoeff_def, modulusCoeff_def] at hf
    have hlt : ∃ r > 0, ballModulusSup (fun s ↦ s ^ β) f x₀ r < ⊤ := by
      by_contra h
      push Not at h
      have htop : (⨅ (r : ℝ) (_ : 0 < r), ballModulusSup (fun s ↦ s ^ β) f x₀ r) = ⊤ := by
        rw [eq_top_iff]; refine le_iInf₂ fun r hr ↦ top_le_iff.mpr (top_unique (h r hr))
      exact hf.ne htop
    rcases hlt with ⟨r₀, hr₀, hfin⟩
    refine ⟨r₀, hr₀, (ballModulusSup (fun s ↦ s ^ β) f x₀ r₀).toReal, ENNReal.toReal_nonneg,
      fun x hx hne ↦ ?_⟩
    have hle : ENNReal.ofReal (‖f x - f x₀‖ / (dist x x₀) ^ β) ≤
        ballModulusSup (fun s ↦ s ^ β) f x₀ r₀ :=
      le_iSup₂_of_le x hx (le_iSup_of_le hne le_rfl)
    have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
    have hpow_pos : 0 < (dist x x₀) ^ β := Real.rpow_pos_of_pos hdx_pos β
    have h1 : ‖f x - f x₀‖ / (dist x x₀) ^ β ≤ (ballModulusSup (fun s ↦ s ^ β) f x₀ r₀).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hle
    exact (div_le_iff₀ hpow_pos).mp h1
  have htend : Tendsto (fun s : ℝ ↦ s ^ β * (Real.log (1 / s)) ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun s : ℝ ↦ 1 / s) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hpow : Tendsto (fun t : ℝ ↦ (Real.log t) ^ γ / t ^ β) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop γ hβ).tendsto_div_nhds_zero
    refine (hpow.comp hinv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [Function.comp_apply]
    rw [one_div, Real.inv_rpow hs.le, div_inv_eq_mul, mul_comm]
  have hzero : Tendsto (fun x : X ↦ ENNReal.ofReal
      (‖f x - f x₀‖ / logHolderModulus γ (dist x x₀))) (𝓝[≠] x₀) (𝓝 0) := by
    have hdist := tendsto_dist_nhdsNE_nhdsGT_zero x₀
    have hbound_tend : Tendsto (fun x : X ↦ ENNReal.ofReal
        (M * ((dist x x₀) ^ β * (Real.log (1 / dist x x₀)) ^ γ))) (𝓝[≠] x₀) (𝓝 0) := by
      have hcomp : Tendsto (fun x : X ↦ (dist x x₀) ^ β * (Real.log (1 / dist x x₀)) ^ γ)
          (𝓝[≠] x₀) (𝓝 0) := by
        simpa only [Function.comp_def] using htend.comp hdist
      have h1 : Tendsto (fun x : X ↦ M * ((dist x x₀) ^ β * (Real.log (1 / dist x x₀)) ^ γ))
          (𝓝[≠] x₀) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hcomp
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min r₀ (1 / 2), lt_min hr₀ (by norm_num), fun x hx hne ↦ ?_⟩
    have hxr₀ : x ∈ ball x₀ r₀ := ball_subset_ball (min_le_left _ _) hx
    have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
    have hdx_lt : dist x x₀ < 1 / 2 := lt_of_lt_of_le hx (min_le_right _ _)
    have hlog_pos : 0 < Real.log (1 / dist x x₀) := by
      refine Real.log_pos ?_; rw [one_lt_div hdx_pos]; linarith
    refine ENNReal.ofReal_le_ofReal ?_
    rw [logHolderModulus_def, Real.rpow_neg hlog_pos.le, div_inv_eq_mul]
    have hle := hM.2 x hxr₀ hne
    calc ‖f x - f x₀‖ * (Real.log (1 / dist x x₀)) ^ γ
      _ ≤ (M * (dist x x₀) ^ β) * (Real.log (1 / dist x x₀)) ^ γ :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hlog_pos.le γ)
      _ = M * ((dist x x₀) ^ β * (Real.log (1 / dist x x₀)) ^ γ) := by ring
  rw [logHolderCoeff_def, modulusCoeff_eq_limsup]
  exact le_antisymm (hzero.limsup_eq.le) bot_le

end Witnesses

end Metric
