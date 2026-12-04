module

public import TauCeti.Analysis.GradientFlow.UpperGradient

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.CurveAction.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Topology.Semicontinuity.Approximation

/-!
# Path-Infimum Potentials, Upper Gradients, Crossing Bounds, and Semicontinuity

This module formalizes truncated path-infimum potentials `pathInfimum A g` associated to a base
set `A` and extended-nonnegative weight `g` on a pseudometric space, establishes that `g` is a
strong upper gradient of `pathInfimum A g`, proves annulus-crossing and ball-doubling weighted
line-integral lower bounds along absolutely continuous curves, and proves Arzelà–Ascoli lower
semicontinuity and Borel measurability of `pathInfimum K g` for compact `K` on proper spaces.

## Main declarations

* `MeasureTheory.pathInfimum`, `MeasureTheory.pathInfimum_def`,
  `MeasureTheory.ofReal_pathInfimum`, `MeasureTheory.pathInfimum_nonneg`,
  `MeasureTheory.pathInfimum_le_one`, `MeasureTheory.pathInfimum_eq_zero_of_mem`,
  `MeasureTheory.ofReal_pathInfimum_le_lintegral`,
  `MeasureTheory.pathInfimum_eq_one_of_forall_one_le`.
* `MeasureTheory.isStrongUpperGradient_pathInfimum`.
* `MeasureTheory.one_le_lintegral_indicator_annulus_of_cross`,
  `MeasureTheory.one_le_lintegral_indicator_ball_two_mul_of_cross`.
* `MeasureTheory.lowerSemicontinuous_pathInfimum`, `MeasureTheory.measurable_pathInfimum`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Interval

namespace MeasureTheory

section PathInfimum

variable {X : Type*} [PseudoMetricSpace X]

/-- The **truncated path-infimum potential** associated to `A : Set X` and `g : X → ℝ≥0∞`, defined
as the real value of `min 1 (⨅ γ AC on [0, 1] from A to x, ∫⁻ t in Ioc 0 1, g (γ t) * |γ'|(t))`. -/
noncomputable def pathInfimum (A : Set X) (g : X → ℝ≥0∞) (x : X) : ℝ :=
  (min (1 : ℝ≥0∞) (⨅ (γ : ℝ → X) (_ : AbsolutelyContinuousOnInterval γ 0 1) (_ : γ 0 ∈ A)
    (_ : γ 1 = x), ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t)).toReal

/-- Definitional unfolding of `MeasureTheory.pathInfimum`. -/
theorem pathInfimum_def (A : Set X) (g : X → ℝ≥0∞) (x : X) :
    pathInfimum A g x =
      (min (1 : ℝ≥0∞) (⨅ (γ : ℝ → X) (_ : AbsolutelyContinuousOnInterval γ 0 1) (_ : γ 0 ∈ A)
        (_ : γ 1 = x), ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t)).toReal := rfl

/-- Extended-nonnegative representation of `pathInfimum A g x`. -/
theorem ofReal_pathInfimum (A : Set X) (g : X → ℝ≥0∞) (x : X) :
    ENNReal.ofReal (pathInfimum A g x) =
      min (1 : ℝ≥0∞) (⨅ (γ : ℝ → X) (_ : AbsolutelyContinuousOnInterval γ 0 1) (_ : γ 0 ∈ A)
        (_ : γ 1 = x), ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))

/-- `pathInfimum A g x` is always nonnegative. -/
theorem pathInfimum_nonneg (A : Set X) (g : X → ℝ≥0∞) (x : X) : 0 ≤ pathInfimum A g x :=
  ENNReal.toReal_nonneg

/-- `pathInfimum A g x` is always at most `1`. -/
theorem pathInfimum_le_one (A : Set X) (g : X → ℝ≥0∞) (x : X) : pathInfimum A g x ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)

/-- `pathInfimum A g` vanishes on the base set `A`. -/
theorem pathInfimum_eq_zero_of_mem {A : Set X} (g : X → ℝ≥0∞) {x : X} (hx : x ∈ A) :
    pathInfimum A g x = 0 := by
  have hle : ENNReal.ofReal (pathInfimum A g x) ≤ 0 := by
    rw [ofReal_pathInfimum]
    refine (min_le_right _ _).trans <|
      iInf_le_of_le (fun _ : ℝ ↦ x) <|
      iInf_le_of_le (LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval <|
      iInf_le_of_le hx <| iInf_le_of_le rfl ?_
    simp [TauCeti.metricDerivative_def]
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hle))
    (pathInfimum_nonneg A g x)

/-- Upper bound on `pathInfimum A g x` by the weighted line integral along any admissible curve. -/
theorem ofReal_pathInfimum_le_lintegral {A : Set X} {g : X → ℝ≥0∞} {x : X} {γ : ℝ → X}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (h0 : γ 0 ∈ A) (h1 : γ 1 = x) :
    ENNReal.ofReal (pathInfimum A g x) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t := by
  rw [ofReal_pathInfimum]
  exact (min_le_right _ _).trans <|
    iInf_le_of_le γ <| iInf_le_of_le hγ <| iInf_le_of_le h0 <| iInf_le_of_le h1 le_rfl

/-- Lower bound `pathInfimum A g x = 1` when every admissible curve from `A` to `x` has weighted
line integral at least `1`. -/
theorem pathInfimum_eq_one_of_forall_one_le {A : Set X} {g : X → ℝ≥0∞} {x : X}
    (h : ∀ γ : ℝ → X, AbsolutelyContinuousOnInterval γ 0 1 → γ 0 ∈ A → γ 1 = x →
      1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t) :
    pathInfimum A g x = 1 := by
  have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (pathInfimum A g x) := by
    rw [ENNReal.ofReal_one, ofReal_pathInfimum]
    exact le_min le_rfl (le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦
      h γ hγ h0 h1)
  exact le_antisymm (pathInfimum_le_one A g x)
    ((ENNReal.ofReal_le_ofReal_iff (pathInfimum_nonneg A g x)).mp h1)

private lemma lintegral_metricDerivative_comp_mul_add (γ : ℝ → X) (g : X → ℝ≥0∞)
    {c : ℝ} (hc : c ≠ 0) (d a b : ℝ) :
    ∫⁻ t in Ι a b, g (γ (c * t + d)) * TauCeti.metricDerivative (fun s ↦ γ (c * s + d)) t =
      ∫⁻ u in Ι (c * a + d) (c * b + d), g (γ u) * TauCeti.metricDerivative γ u := by
  have hscale : ENNReal.ofReal |c| * ENNReal.ofReal |c⁻¹| = 1 := by
    rw [abs_inv, ← ENNReal.ofReal_mul (abs_nonneg c), mul_inv_cancel₀ (abs_ne_zero.mpr hc),
      ENNReal.ofReal_one]
  let f : ℝ → ℝ≥0∞ := fun u ↦ g (γ u) * TauCeti.metricDerivative γ u
  have heq : (fun t ↦ g (γ (c * t + d)) * TauCeti.metricDerivative (fun s ↦ γ (c * s + d)) t) =
      fun t ↦ ENNReal.ofReal |c| * f (c * t + d) :=
    funext fun t ↦ by rw [TauCeti.metricDerivative_comp_mul_add γ c d t]; dsimp [f]; ring
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.setLIntegral_comp_mul_add_uIoc f hc d a b, ← mul_assoc, hscale, one_mul]

private lemma lintegral_metricDerivative_congr_Ioo {γ₁ γ₂ : ℝ → X} (g : X → ℝ≥0∞) {a b : ℝ}
    (h : EqOn γ₁ γ₂ (Ioo a b)) :
    ∫⁻ t in Ioc a b, g (γ₁ t) * TauCeti.metricDerivative γ₁ t =
      ∫⁻ t in Ioc a b, g (γ₂ t) * TauCeti.metricDerivative γ₂ t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hnhds : γ₁ =ᶠ[𝓝 t] γ₂ := by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact h hs
  have hmd : TauCeti.metricDerivative γ₁ t = TauCeti.metricDerivative γ₂ t := by
    simp only [TauCeti.metricDerivative_def]
    refine limsup_congr ?_
    filter_upwards [nhdsWithin_le_nhds hnhds] with s hs; rw [hs, hnhds.eq_of_nhds]
  rw [hnhds.eq_of_nhds, hmd]

/-- **Strong upper gradient property of `pathInfimum`:** for any base set `A : Set X` and any
weight `g : X → ℝ≥0∞`, `g` is a strong upper gradient of `pathInfimum A g`. -/
theorem isStrongUpperGradient_pathInfimum (A : Set X) (g : X → ℝ≥0∞) :
    TauCeti.IsStrongUpperGradient (fun x ↦ (pathInfimum A g x : EReal)) g := by
  rw [TauCeti.isStrongUpperGradient_iff]; intro γ a b hγ
  set J : ℝ≥0∞ := ∫⁻ t in Ι a b, g (γ t) * TauCeti.metricDerivative γ t
  rcases eq_or_ne J ∞ with hJ | hJ
  · rw [hJ, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  rw [EReal.coe_le_coe_add_coe_ennreal_iff hJ]
  suffices henn : ENNReal.ofReal (pathInfimum A g (γ a)) ≤
      ENNReal.ofReal (pathInfimum A g (γ b)) + J by
    rw [← ENNReal.ofReal_toReal hJ, ← ENNReal.ofReal_add (pathInfimum_nonneg A g (γ b))
      ENNReal.toReal_nonneg] at henn
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (pathInfimum_nonneg A g (γ b))
      ENNReal.toReal_nonneg)).mp henn
  rw [ofReal_pathInfimum A g (γ b)]
  rcases le_total (1 : ℝ≥0∞) (⨅ (η : ℝ → X) (_ : AbsolutelyContinuousOnInterval η 0 1)
      (_ : η 0 ∈ A) (_ : η 1 = γ b),
      ∫⁻ t in Ioc (0 : ℝ) 1, g (η t) * TauCeti.metricDerivative η t) with hge1 | hle1
  · rw [min_eq_left hge1]
    exact (ENNReal.ofReal_le_one.mpr (pathInfimum_le_one A g (γ a))).trans le_self_add
  rw [min_eq_right hle1, ENNReal.iInf_add]; refine le_iInf fun η ↦ ?_
  rw [ENNReal.iInf_add]; refine le_iInf fun hη ↦ ?_
  rw [ENNReal.iInf_add]; refine le_iInf fun hη0 ↦ ?_
  rw [ENNReal.iInf_add]; refine le_iInf fun hη1 ↦ ?_
  let σ : ℝ → X := fun s ↦ γ ((a - b) * s + b)
  have hσ_ac : AbsolutelyContinuousOnInterval σ 0 1 := by
    rcases eq_or_ne a b with rfl | hab
    · exact ((LipschitzWith.const (γ a)).lipschitzOnWith.absolutelyContinuousOnInterval).congr
        fun _ _ ↦ by simp [σ]
    · exact AbsolutelyContinuousOnInterval.comp_mul_add (by simpa using hγ.symm :
        AbsolutelyContinuousOnInterval γ ((a - b) * 0 + b) ((a - b) * 1 + b))
  have hσ_int : ∫⁻ s in Ioc (0 : ℝ) 1, g (σ s) * TauCeti.metricDerivative σ s = J := by
    rcases eq_or_ne a b with rfl | hab
    · have : σ = fun _ ↦ γ a := funext fun _ ↦ by simp [σ]
      simp [this, J, TauCeti.metricDerivative_def]
    · rw [← uIoc_of_le (zero_le_one' ℝ)]
      simpa [J, uIoc_comm] using
        lintegral_metricDerivative_comp_mul_add γ g (sub_ne_zero.mpr hab) b 0 1
  let ζ : ℝ → X := fun t ↦ if t ≤ (1 / 2 : ℝ) then η (2 * t) else σ (2 * t - 1)
  have hζ_ac₁ : AbsolutelyContinuousOnInterval ζ 0 (1 / 2) := by
    have h1 : AbsolutelyContinuousOnInterval η (2 * 0 + 0) (2 * (1 / 2) + 0) := by simpa using hη
    refine (AbsolutelyContinuousOnInterval.comp_mul_add h1).congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht; simp only [ζ, ht.2, ↓reduceIte, add_zero]
  have hζ_ac₂ : AbsolutelyContinuousOnInterval ζ (1 / 2) 1 := by
    have h2 : AbsolutelyContinuousOnInterval σ (2 * (1 / 2) + (-1)) (2 * 1 + (-1)) := by
      have ha' : (2 : ℝ) * (1 / 2) + (-1) = 0 := by norm_num
      have hb' : (2 : ℝ) * 1 + (-1) = 1 := by norm_num
      rwa [ha', hb']
    refine (AbsolutelyContinuousOnInterval.comp_mul_add h2).congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · simp only [ζ, le_rfl, ↓reduceIte, show (2 : ℝ) * (1 / 2) = 1 by norm_num, σ]
      rw [show (a - b) * (1 + -1) + b = b by ring]; exact hη1.symm
    · simp only [ζ, hgt.not_ge, ↓reduceIte, sub_eq_add_neg]
  have hζ_int : ∫⁻ t in Ioc (0 : ℝ) 1, g (ζ t) * TauCeti.metricDerivative ζ t =
      (∫⁻ t in Ioc (0 : ℝ) 1, g (η t) * TauCeti.metricDerivative η t) + J := by
    have hunion : Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 1 = Ioc (0 : ℝ) 1 :=
      Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
    nth_rw 1 [← hunion]
    rw [lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      lintegral_metricDerivative_congr_Ioo g (a := 0) (b := 1 / 2) (γ₂ := fun t ↦ η (2 * t + 0))
        (fun t ht ↦ by simp only [ζ, ht.2.le, ↓reduceIte, add_zero]),
      lintegral_metricDerivative_congr_Ioo g (a := 1 / 2) (b := 1) (γ₂ := fun t ↦ σ (2 * t + (-1)))
        (fun t ht ↦ by simp only [ζ, ht.1.not_ge, ↓reduceIte, sub_eq_add_neg]),
      ← uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      lintegral_metricDerivative_comp_mul_add η g two_ne_zero 0 0 (1 / 2),
      lintegral_metricDerivative_comp_mul_add σ g two_ne_zero (-1) (1 / 2) 1]
    norm_num; rw [hσ_int]
  have hζ1 : ζ 1 = γ a := by
    have hnot : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [ζ, hnot, ↓reduceIte, σ]; norm_num
  exact (ofReal_pathInfimum_le_lintegral (hζ_ac₁.trans hζ_ac₂) (by simpa [ζ] using hη0)
    hζ1).trans_eq hζ_int

/-- **Annulus-crossing line-integral lower bound:** if `γ` is absolutely continuous on `[0, 1]` and
visits both `closedBall c R₁` and `(ball c R₂)ᶜ` (`R₁ < R₂`), then the weighted line integral of
`(R₂ - R₁)⁻¹` over the open annulus `ball c R₂ \ closedBall c R₁` is at least `1`. -/
theorem one_le_lintegral_indicator_annulus_of_cross {c : X} {R₁ R₂ : ℝ} (hR : R₁ < R₂)
    {γ : ℝ → X} (hγ : AbsolutelyContinuousOnInterval γ 0 1) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (h1 : dist (γ t₁) c ≤ R₁) (h2 : R₂ ≤ dist (γ t₂) c) :
    1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
      (ball c R₂ \ closedBall c R₁).indicator (fun _ ↦ (ENNReal.ofReal (R₂ - R₁))⁻¹) (γ t) *
        TauCeti.metricDerivative γ t := by
  wlog hle : t₁ ≤ t₂ generalizing γ t₁ t₂
  · let γ' : ℝ → X := fun s ↦ γ (-1 * s + 1)
    have hγ' : AbsolutelyContinuousOnInterval γ' 0 1 :=
      AbsolutelyContinuousOnInterval.comp_mul_add (by simpa using hγ.symm :
        AbsolutelyContinuousOnInterval γ (-1 * 0 + 1) (-1 * 1 + 1))
    refine (this hγ' (t₁ := 1 - t₁) (t₂ := 1 - t₂)
      ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
      (by simpa [γ'] using h1) (by simpa [γ'] using h2) (by linarith)).trans_eq ?_
    rw [← uIoc_of_le (zero_le_one' ℝ)]
    simpa [γ', uIoc_comm] using lintegral_metricDerivative_comp_mul_add γ
      ((ball c R₂ \ closedBall c R₁).indicator fun _ ↦ (ENNReal.ofReal (R₂ - R₁))⁻¹)
      (by norm_num : (-1 : ℝ) ≠ 0) 1 0 1
  have hcont : ContinuousOn (fun t ↦ dist (γ t) c) (Icc t₁ t₂) :=
    (continuous_id.dist continuous_const).comp_continuousOn <|
      hγ.continuousOn'.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc ht₁.1 ht₂.2)
  set S₂ : Set ℝ := {t ∈ Icc t₁ t₂ | R₂ ≤ dist (γ t) c}
  have hS₂_bdd : BddBelow S₂ := ⟨t₁, fun _ h ↦ h.1.1⟩
  set s₂ : ℝ := sInf S₂
  have hs₂_mem : s₂ ∈ S₂ :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t₂, right_mem_Icc.mpr hle, h2⟩ hS₂_bdd
  have hs₂_eq : dist (γ s₂) c = R₂ := by
    refine le_antisymm ?_ hs₂_mem.2
    by_contra! hgt
    have hs₂_gt : t₁ < s₂ := lt_of_le_of_ne hs₂_mem.1.1 fun h ↦ by rw [← h] at hgt; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont s₂ hs₂_mem.1)
      (dist (γ s₂) c - R₂) (sub_pos.mpr hgt)
    set s' : ℝ := max t₁ (s₂ - δ / 2)
    have hs'_lt : s' < s₂ := max_lt hs₂_gt (by linarith)
    have hs'_Icc : s' ∈ Icc t₁ t₂ := ⟨le_max_left _ _, hs'_lt.le.trans hs₂_mem.1.2⟩
    have hd := hball hs'_Icc (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt), neg_sub]
      linarith [le_max_right t₁ (s₂ - δ / 2)])
    rw [Real.dist_eq] at hd
    exact (csInf_le hS₂_bdd ⟨hs'_Icc, by linarith [(abs_lt.mp hd).1]⟩).not_gt hs'_lt
  set S₁ : Set ℝ := {t ∈ Icc t₁ s₂ | dist (γ t) c ≤ R₁}
  have hS₁_bdd : BddAbove S₁ := ⟨s₂, fun _ h ↦ h.1.2⟩
  set s₁ : ℝ := sSup S₁
  have hs₁_mem : s₁ ∈ S₁ :=
    ((hcont.mono (Icc_subset_Icc_right hs₂_mem.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic).csSup_mem ⟨t₁, left_mem_Icc.mpr hs₂_mem.1.1, h1⟩ hS₁_bdd
  have hs₁_lt_s₂ : s₁ < s₂ := lt_of_le_of_ne hs₁_mem.1.2 fun h ↦ by
    have := hs₁_mem.2; rw [h, hs₂_eq] at this; linarith
  have hopen_in : ∀ t ∈ Ioo s₁ s₂, γ t ∈ ball c R₂ \ closedBall c R₁ := fun t ht ↦
    ⟨mem_ball.mpr (lt_of_not_ge fun hge ↦ (csInf_le hS₂_bdd
      ⟨⟨hs₁_mem.1.1.trans ht.1.le, ht.2.le.trans hs₂_mem.1.2⟩, hge⟩).not_gt ht.2),
      by rw [mem_closedBall, not_le]; exact lt_of_not_ge fun hle' ↦
        (le_csSup hS₁_bdd ⟨⟨hs₁_mem.1.1.trans ht.1.le, ht.2.le⟩, hle'⟩).not_gt ht.1⟩
  have hdiff_pos : 0 < R₂ - R₁ := sub_pos.mpr hR
  have hlen : ENNReal.ofReal (R₂ - R₁) ≤ ∫⁻ t in Ioo s₁ s₂, TauCeti.metricDerivative γ t := by
    have hdist_ge : ENNReal.ofReal (R₂ - R₁) ≤ edist (γ s₁) (γ s₂) := by
      rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
      have htri := dist_triangle (γ s₂) (γ s₁) c
      rw [dist_comm (γ s₂) (γ s₁), hs₂_eq] at htri; linarith [hs₁_mem.2]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← uIoc_of_le hs₁_lt_s₂.le]
    refine hdist_ge.trans (hγ.edist_le_lintegral_metricDerivative ?_ ?_) <;>
      rw [uIcc_of_le zero_le_one]
    · exact ⟨ht₁.1.trans hs₁_mem.1.1, hs₁_mem.1.2.trans (hs₂_mem.1.2.trans ht₂.2)⟩
    · exact ⟨ht₁.1.trans hs₂_mem.1.1, hs₂_mem.1.2.trans ht₂.2⟩
  calc (1 : ℝ≥0∞)
      = (ENNReal.ofReal (R₂ - R₁))⁻¹ * ENNReal.ofReal (R₂ - R₁) :=
        (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hdiff_pos).ne' ENNReal.ofReal_ne_top).symm
    _ ≤ (ENNReal.ofReal (R₂ - R₁))⁻¹ * ∫⁻ t in Ioo s₁ s₂, TauCeti.metricDerivative γ t := by gcongr
    _ = ∫⁻ t in Ioo s₁ s₂, (ENNReal.ofReal (R₂ - R₁))⁻¹ * TauCeti.metricDerivative γ t :=
        (lintegral_const_mul' _ _
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hdiff_pos).ne')).symm
    _ = ∫⁻ t in Ioo s₁ s₂,
          (ball c R₂ \ closedBall c R₁).indicator (fun _ ↦ (ENNReal.ofReal (R₂ - R₁))⁻¹) (γ t) *
            TauCeti.metricDerivative γ t :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [indicator_of_mem (hopen_in t ht)]
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
          (ball c R₂ \ closedBall c R₁).indicator (fun _ ↦ (ENNReal.ofReal (R₂ - R₁))⁻¹) (γ t) *
            TauCeti.metricDerivative γ t :=
        lintegral_mono_set fun t ht ↦
          ⟨(ht₁.1.trans hs₁_mem.1.1).trans_lt ht.1, ht.2.le.trans (hs₂_mem.1.2.trans ht₂.2)⟩

/-- **Ball-doubling crossing lower bound:** if `γ` is absolutely continuous on `[0, 1]`, visits
`closedBall c r`, and also visits `(ball c (2 * r))ᶜ` (`0 < r`), then the line integral of
`(ball c (2 * r)).indicator (fun _ ↦ (ENNReal.ofReal r)⁻¹)` along `γ` is at least `1`. -/
theorem one_le_lintegral_indicator_ball_two_mul_of_cross {c : X} {r : ℝ} (hr : 0 < r)
    {γ : ℝ → X} (hγ : AbsolutelyContinuousOnInterval γ 0 1) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (h1 : dist (γ t₁) c ≤ r) (h2 : 2 * r ≤ dist (γ t₂) c) :
    1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
      (ball c (2 * r)).indicator (fun _ ↦ (ENNReal.ofReal r)⁻¹) (γ t) *
        TauCeti.metricDerivative γ t := by
  have h := one_le_lintegral_indicator_annulus_of_cross (by linarith : r < 2 * r) hγ ht₁ ht₂ h1 h2
  rw [show 2 * r - r = r by ring] at h
  exact h.trans (lintegral_mono fun t ↦ mul_le_mul_left
    (indicator_le_indicator_of_subset sdiff_subset (fun _ ↦ zero_le) (γ t)) _)

end PathInfimum

section PathInfimumLSC

variable {X : Type*} [MetricSpace X]

private lemma exists_constantSpeed_reparam_le {γ : ℝ → X}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) {g : X → ℝ≥0∞}
    (hg : LowerSemicontinuous g) :
    ∃ (L : ℝ≥0) (σ : ℝ → X),
      (L : ℝ≥0∞) = ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t ∧
      LipschitzOnWith L σ (Icc 0 1) ∧ AbsolutelyContinuousOnInterval σ 0 1 ∧
      σ 0 = γ 0 ∧ σ 1 = γ 1 ∧
      ∫⁻ t in Ioc (0 : ℝ) 1, g (σ t) * TauCeti.metricDerivative σ t ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t := by
  borelize X
  have hBV : BoundedVariationOn γ (Icc 0 1) := by
    simpa [uIcc_of_le (zero_le_one' ℝ)] using hγ.boundedVariationOn'
  have hcont : ContinuousOn γ (Icc 0 1) := by
    simpa [uIcc_of_le (zero_le_one' ℝ)] using hγ.continuousOn'
  have hL_eq : eVariationOn γ (Icc 0 1) = ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t := by
    simpa [uIcc_of_le (zero_le_one' ℝ), uIoc_of_le (zero_le_one' ℝ)] using
      hγ.eVariationOn_eq_lintegral_metricDerivative
  set L : ℝ≥0 := (eVariationOn γ (Icc 0 1)).toNNReal
  have hL_coe : (L : ℝ≥0∞) = ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t := by
    rw [← hL_eq]; exact ENNReal.coe_toNNReal hBV
  rcases eq_or_lt_of_le (zero_le (a := L)) with hL0 | hL_pos
  · have hvar0 : eVariationOn γ (Icc 0 1) = 0 := by rw [hL_eq, ← hL_coe, ← hL0]; simp
    have h01 : γ 0 = γ 1 := edist_eq_zero.mp <| le_antisymm
      ((eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one)).trans_eq hvar0) zero_le
    refine ⟨0, fun _ ↦ γ 0, by rw [← hL_coe, ← hL0], (LipschitzWith.const (γ 0)).lipschitzOnWith,
      (LipschitzWith.const (γ 0)).lipschitzOnWith.absolutelyContinuousOnInterval, rfl, h01,
      by simp [TauCeti.metricDerivative_def]⟩
  · set η : ℝ → X := naturalParameterization γ (Icc 0 1) 0
    set σ : ℝ → X := fun t ↦ η ((L : ℝ) * t)
    have hL_real : (L : ℝ) = (eVariationOn γ (Icc 0 1)).toReal := rfl
    have hη_lip : LipschitzOnWith 1 η (Icc 0 (L : ℝ)) :=
      (by simpa [hL_real, η] using hBV.hasUnitSpeedOn_naturalParameterization hcont zero_le_one :
        HasUnitSpeedOn η (Icc 0 (L : ℝ))).lipschitzOnWith
    have hσ_lip : LipschitzOnWith L σ (Icc 0 1) := fun s hs t ht ↦ by
      calc edist (σ s) (σ t)
          ≤ 1 * edist ((L : ℝ) * s) ((L : ℝ) * t) :=
            hη_lip ⟨mul_nonneg L.2 hs.1, mul_le_of_le_one_right L.2 hs.2⟩
              ⟨mul_nonneg L.2 ht.1, mul_le_of_le_one_right L.2 ht.2⟩
        _ = (L : ℝ≥0∞) * edist s t := by
            rw [one_mul, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
              abs_of_nonneg (NNReal.coe_nonneg L), ENNReal.ofReal_mul (NNReal.coe_nonneg L),
              ENNReal.ofReal_coe_nnreal]
    have hσ_speed_le : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
        TauCeti.metricDerivative σ t ≤ (L : ℝ≥0∞) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hσ_lip.metricDerivative_le (Icc_mem_nhds ht.1 ht.2)
    have hL_real_pos : (0 : ℝ) < (L : ℝ) := hL_pos
    have hσ_int_le : ∫⁻ t in Ioc (0 : ℝ) 1, g (σ t) * TauCeti.metricDerivative σ t ≤
        ∫⁻ u in Icc (0 : ℝ) (L : ℝ), g (η u) := by
      calc ∫⁻ t in Ioc (0 : ℝ) 1, g (σ t) * TauCeti.metricDerivative σ t
          ≤ ∫⁻ t in Ioc (0 : ℝ) 1, g (η ((L : ℝ) * t)) * (L : ℝ≥0∞) :=
            lintegral_mono_ae (hσ_speed_le.mono fun _ ht ↦ mul_le_mul_right ht _)
        _ = (L : ℝ≥0∞) * ∫⁻ t in Ι (0 : ℝ) 1, g (η ((L : ℝ) * t + 0)) := by
            rw [uIoc_of_le zero_le_one, ← lintegral_const_mul' (L : ℝ≥0∞) _ ENNReal.coe_ne_top]
            exact lintegral_congr fun t ↦ by simp [mul_comm]
        _ = ∫⁻ u in Ioc (0 : ℝ) (L : ℝ), g (η u) := by
            rw [TauCeti.setLIntegral_comp_mul_add_uIoc (fun u ↦ g (η u)) hL_real_pos.ne' 0 0 1]
            have hcancel : (L : ℝ≥0∞) * ENNReal.ofReal |(L : ℝ)⁻¹| = 1 := by
              rw [abs_of_pos (inv_pos.mpr hL_real_pos), ← ENNReal.ofReal_coe_nnreal,
                ← ENNReal.ofReal_mul (NNReal.coe_nonneg L), mul_inv_cancel₀ hL_real_pos.ne',
                ENNReal.ofReal_one]
            rw [mul_zero, add_zero, mul_one, add_zero, uIoc_of_le (NNReal.coe_nonneg L),
              ← mul_assoc, hcancel, one_mul]
        _ = ∫⁻ u in Icc (0 : ℝ) (L : ℝ), g (η u) := by rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    set v : ℝ → ℝ := variationOnFromTo γ (Icc 0 1) 0
    have hv_ac : AbsolutelyContinuousOnInterval v 0 1 := by
      simpa [v, uIcc_of_le (zero_le_one' ℝ)] using
        hγ.absolutelyContinuousOnInterval_variationOnFromTo
    have hv_mono : MonotoneOn v (Icc 0 1) :=
      variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn (left_mem_Icc.mpr zero_le_one)
    have hv0 : v 0 = 0 := variationOnFromTo.self _ _ _
    have hv1 : v 1 = (L : ℝ) := by
      dsimp [v, L]; rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]; rfl
    have hmap := hv_ac.map_withDensity_deriv_of_monotoneOn zero_le_one hv_mono
    rw [hv0, hv1] at hmap
    have hderiv_le : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (deriv v t) ≤ TauCeti.metricDerivative γ t := by
      have hnonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ deriv v t := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]; exact hv_mono.derivWithin_nonneg
      have hge : TauCeti.metricDerivative γ ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun t ↦ ENNReal.ofReal (deriv v t) := by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hγ.boundedVariationOn'.ae_metricDerivative_le_enorm_deriv_variationOnFromTo,
          (ae_restrict_iff' measurableSet_Icc).mp hnonneg] with t ht hnn hmem
        have ht' := ht (by simpa [uIcc_of_le (zero_le_one' ℝ)] using hmem)
        rw [uIcc_of_le (zero_le_one' ℝ)] at ht'
        exact ht'.trans_eq (Real.eNorm_eq_ofReal (hnn hmem))
      have hint_eq : ∫⁻ t in Icc (0 : ℝ) 1, TauCeti.metricDerivative γ t =
          ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (deriv v t) := by
        have hv_int : IntegrableOn (deriv v) (Icc (0 : ℝ) 1) volume :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
            hv_ac.intervalIntegrable_deriv
        rw [← ofReal_integral_eq_lintegral_ofReal hv_int hnonneg, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one, hv_ac.integral_deriv_eq_sub, hv0, hv1,
          sub_zero, ENNReal.ofReal_coe_nnreal, hL_coe, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (ae_eq_of_ae_le_of_lintegral_le hge
        (by rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hL_coe]; exact ENNReal.coe_ne_top)
        (measurable_deriv v).ennreal_ofReal.aemeasurable hint_eq.symm.le).symm.mono fun _ h ↦ h.le
    have hsubst : ∫⁻ u in Icc (0 : ℝ) (L : ℝ), g (η u) ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t := by
      have hv_aem_Icc : AEMeasurable v (volume.restrict (Icc (0 : ℝ) 1)) := by
        simpa [uIcc_of_le (zero_le_one' ℝ)] using hv_ac.continuousOn.aemeasurable measurableSet_uIcc
      have hmaps : MapsTo v (Icc (0 : ℝ) 1) (Icc 0 (L : ℝ)) := fun t ht ↦ by
        have h1 := hv_mono (left_mem_Icc.mpr zero_le_one) ht ht.1
        have h2 := hv_mono ht (right_mem_Icc.mpr zero_le_one) ht.2
        rw [hv0] at h1; rw [hv1] at h2; exact ⟨h1, h2⟩
      have hη_meas : AEMeasurable (fun u ↦ g (η u))
          (Measure.map v ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
            fun t ↦ ENNReal.ofReal (deriv v t))) :=
        hmap.symm ▸ hg.measurable.comp_aemeasurable
          (hη_lip.continuousOn.aemeasurable measurableSet_Icc)
      have hgηv_meas : AEMeasurable (fun t ↦ g (η (v t))) (volume.restrict (Icc (0 : ℝ) 1)) :=
        hg.measurable.comp_aemeasurable ((hη_lip.continuousOn.comp
          (uIcc_of_le (zero_le_one' ℝ) ▸ hv_ac.continuousOn) hmaps).aemeasurable measurableSet_Icc)
      rw [← hmap,
        lintegral_map' hη_meas (hv_aem_Icc.mono_ac (withDensity_absolutelyContinuous _ _)),
        lintegral_withDensity_eq_lintegral_mul₀ (measurable_deriv v).ennreal_ofReal.aemeasurable
          hgηv_meas, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hderiv_le] with t ht hdt
      have hfac : η (v t) = γ t :=
        hBV.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
          (left_mem_Icc.mpr zero_le_one) ht
      rw [Pi.mul_apply, hfac, mul_comm]; exact mul_le_mul_right hdt _
    have hσ0 : σ 0 = γ 0 := by
      simpa [σ, η] using hBV.locallyBoundedVariationOn.naturalParameterization_zero
        (left_mem_Icc.mpr zero_le_one)
    have hσ1 : σ 1 = γ 1 := by
      simpa [σ, η, hL_real] using hBV.naturalParameterization_toReal_eVariationOn zero_le_one
    exact ⟨L, σ, hL_coe, hσ_lip,
      (uIcc_of_le (zero_le_one' ℝ) ▸ hσ_lip).absolutelyContinuousOnInterval, hσ0, hσ1,
      hσ_int_le.trans hsubst⟩

private lemma setLIntegral_Ioc_unit_eq_sum {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioc (0 : ℝ) 1, f t =
      ∑ j ∈ Finset.range N, ∫⁻ t in Ioc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N), f t := by
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hrec (k : ℕ) : ∫⁻ t in Ioc (0 : ℝ) ((k : ℝ) / N), f t =
      ∑ j ∈ Finset.range k, ∫⁻ t in Ioc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N), f t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, ← lintegral_union measurableSet_Ioc
        (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc (div_nonneg (Nat.cast_nonneg k) hNp.le)
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNp.le)]
  simpa [div_self hNp.ne'] using hrec N

private lemma lintegral_lipschitz_mul_metricDerivative_le_liminf {L K : ℝ≥0} {γs : ℕ → ℝ → X}
    {γ : ℝ → X} (hγs_lip : ∀ n, LipschitzOnWith L (γs n) (Icc 0 1))
    (hγ_lip : LipschitzOnWith L γ (Icc 0 1)) (hconv : TendstoUniformlyOn γs γ atTop (Icc 0 1))
    {h : X → ℝ≥0} (hh_lip : LipschitzWith K fun x : X ↦ (h x : ℝ)) :
    ∫⁻ t in Ioc (0 : ℝ) 1, (h (γ t) : ℝ≥0∞) * TauCeti.metricDerivative γ t ≤
      liminf (fun n ↦ ∫⁻ t in Ioc (0 : ℝ) 1,
        (h (γs n t) : ℝ≥0∞) * TauCeti.metricDerivative (γs n) t) atTop := by
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 :=
    (uIcc_of_le (zero_le_one' ℝ) ▸ hγ_lip).absolutelyContinuousOnInterval
  have hγs_ac (n : ℕ) : AbsolutelyContinuousOnInterval (γs n) 0 1 :=
    (uIcc_of_le (zero_le_one' ℝ) ▸ hγs_lip n).absolutelyContinuousOnInterval
  have hlen_le : ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t ≤ (L : ℝ≥0∞) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦
      hγ_lip.metricDerivative_le (Icc_mem_nhds ht.1 ht.2)).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioo]; simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ := (ε : ℝ) / (3 * ((L : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have h3δL : ENNReal.ofReal (3 * δ) * (L : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := L), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_coe_nnreal (p := ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos1 : (0 : ℝ) < 3 * ((L : ℝ) + 1) := by positivity
    calc 3 * δ * (L : ℝ) = (ε : ℝ) * ((3 * (L : ℝ)) / (3 * ((L : ℝ) + 1))) := by dsimp [δ]; ring
      _ ≤ (ε : ℝ) * 1 := by gcongr; rw [div_le_one hpos1]; linarith
      _ = (ε : ℝ) := mul_one _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K : ℝ) * (L : ℝ) / δ)
  set N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / (N : ℝ)
  let c : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((h (γ (a j)) : ℝ) - 2 * δ)
  have hcell_osc (j : ℕ) {t : ℝ} (ht : t ∈ Icc (a j) (a (j + 1))) (hj : j < N) :
      |(h (γ t) : ℝ) - (h (γ (a j)) : ℝ)| ≤ δ := by
    have hj0 : a j ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp [a]; positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj.le)⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_nonneg (Nat.cast_nonneg j) hN_pos.le).trans ht.1,
        ht.2.trans ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj))⟩
    calc |(h (γ t) : ℝ) - (h (γ (a j)) : ℝ)|
        ≤ (K : ℝ) * ((L : ℝ) * dist t (a j)) := by
          rw [← Real.dist_eq]
          exact (hh_lip.dist_le_mul _ _).trans
            (mul_le_mul_of_nonneg_left (hγ_lip.dist_le_mul t ht01 (a j) hj0) K.2)
      _ ≤ (K : ℝ) * ((L : ℝ) * (1 / (N : ℝ))) := by
          gcongr; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have : a (j + 1) - a j = 1 / (N : ℝ) := by dsimp [a]; push_cast; field_simp; ring
          linarith [ht.2]
      _ ≤ δ := by
          rw [show (K : ℝ) * ((L : ℝ) * (1 / (N : ℝ))) = (K : ℝ) * (L : ℝ) / (N : ℝ) by ring,
            div_le_iff₀ hN_pos]
          have h1 : (K : ℝ) * (L : ℝ) < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
          have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ N₀
          nlinarith
  have hev_close : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      |(h (γs n t) : ℝ) - (h (γ t) : ℝ)| ≤ δ := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) (δ / ((K : ℝ) + 1))
      (div_pos hδ_pos (by positivity))] with n hn t ht
    calc |(h (γs n t) : ℝ) - (h (γ t) : ℝ)|
        ≤ (K : ℝ) * (δ / ((K : ℝ) + 1)) := by
          rw [← Real.dist_eq]
          exact (hh_lip.dist_le_mul _ _).trans
            (mul_le_mul_of_nonneg_left (dist_comm (γ t) (γs n t) ▸ hn t ht).le K.2)
      _ ≤ δ := by
          rw [show (K : ℝ) * (δ / ((K : ℝ) + 1)) = δ * ((K : ℝ) / ((K : ℝ) + 1)) by ring]
          exact mul_le_of_le_one_right hδ_pos.le
            ((div_le_one (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mpr (by linarith))
  have hlhs_le :
      ∫⁻ t in Ioc (0 : ℝ) 1, (h (γ t) : ℝ≥0∞) * TauCeti.metricDerivative γ t ≤
        (∑ j ∈ Finset.range N, c j * ∫⁻ t in Ioc (a j) (a (j + 1)), TauCeti.metricDerivative γ t) +
          (ε : ℝ≥0∞) := by
    rw [setLIntegral_Ioc_unit_eq_sum (Nat.succ_pos N₀)]
    have hstep (j : ℕ) (hj : j ∈ Finset.range N) :
        ∫⁻ t in Ioc (a j) (a (j + 1)), (h (γ t) : ℝ≥0∞) * TauCeti.metricDerivative γ t ≤
          c j * (∫⁻ t in Ioc (a j) (a (j + 1)), TauCeti.metricDerivative γ t) +
          ENNReal.ofReal (3 * δ) * ∫⁻ t in Ioc (a j) (a (j + 1)), TauCeti.metricDerivative γ t := by
      rw [← add_mul, ← lintegral_const_mul' _ _ (ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)]
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ mul_le_mul_left ?_ _
      have hosc := hcell_osc j (Ioc_subset_Icc_self ht) (Finset.mem_range.mp hj)
      rw [← ENNReal.ofReal_coe_nnreal (p := h (γ t))]
      calc ENNReal.ofReal (h (γ t) : ℝ)
          ≤ ENNReal.ofReal (max ((h (γ (a j)) : ℝ) - 2 * δ) 0 + 3 * δ) :=
            ENNReal.ofReal_le_ofReal (by
              linarith [(abs_le.mp hosc).2, le_max_left ((h (γ (a j)) : ℝ) - 2 * δ) 0])
        _ = ENNReal.ofReal (max ((h (γ (a j)) : ℝ) - 2 * δ) 0) + ENNReal.ofReal (3 * δ) :=
            ENNReal.ofReal_add (le_max_right _ _) (by positivity)
        _ = c j + ENNReal.ofReal (3 * δ) := by
            congr 1; dsimp [c]
            rcases le_total ((h (γ (a j)) : ℝ) - 2 * δ) 0 with hneg | hpos'
            · rw [max_eq_right hneg, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hneg]
            · rw [max_eq_left hpos']
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← setLIntegral_Ioc_unit_eq_sum (Nat.succ_pos N₀)]
    exact add_le_add_right ((mul_le_mul_right hlen_le _).trans h3δL) _
  have hcell_lsc (j : ℕ) (hj : j ∈ Finset.range N) :
      c j * ∫⁻ t in Ioc (a j) (a (j + 1)), TauCeti.metricDerivative γ t ≤
        liminf (fun n ↦ c j * ∫⁻ t in Ioc (a j) (a (j + 1)), TauCeti.metricDerivative (γs n) t)
          atTop := by
    have haj_le : a j ≤ a (j + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hN_pos.le
    have hsub_01 : uIcc (a j) (a (j + 1)) ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le haj_le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (div_nonneg (Nat.cast_nonneg j) hN_pos.le)
        ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
    have hca := TauCeti.curveAction_le_liminf (p := 1) le_rfl
      (Eventually.of_forall fun n ↦ (hγs_ac n).mono hsub_01) (hγ_ac.mono hsub_01)
      (fun t ht ↦ hconv.tendsto_at (uIcc_of_le (zero_le_one' ℝ) ▸ hsub_01 ht))
    simp only [TauCeti.curveAction_def, ENNReal.rpow_one, uIoc_of_le haj_le] at hca
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hca (c j)
  have hsum_le_ev : ∀ᶠ n in atTop,
      ∑ j ∈ Finset.range N, c j * ∫⁻ t in Ioc (a j) (a (j + 1)), TauCeti.metricDerivative (γs n) t ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, (h (γs n t) : ℝ≥0∞) * TauCeti.metricDerivative (γs n) t := by
    filter_upwards [hev_close] with n hn
    rw [setLIntegral_Ioc_unit_eq_sum (Nat.succ_pos N₀)]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← lintegral_const_mul' (c j) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ mul_le_mul_left ?_ _
    have ht01 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_nonneg (Nat.cast_nonneg j) hN_pos.le).trans ht.1.le,
        ht.2.trans ((div_le_one hN_pos).mpr (by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)))⟩
    rw [← ENNReal.ofReal_coe_nnreal (p := h (γs n t))]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [(abs_le.mp (hcell_osc j (Ioc_subset_Icc_self ht) (Finset.mem_range.mp hj))).1,
        (abs_le.mp (hn t ht01)).1])
  refine hlhs_le.trans (add_le_add_left ?_ (ε : ℝ≥0∞))
  exact (Finset.sum_le_sum hcell_lsc).trans <|
    (ENNReal.sum_liminf_le_liminf_sum _ _).trans (liminf_le_liminf hsum_le_ev)

private lemma lintegral_mul_metricDerivative_le_liminf {L : ℝ≥0} {γs : ℕ → ℝ → X} {γ : ℝ → X}
    (hγs_lip : ∀ n, LipschitzOnWith L (γs n) (Icc 0 1))
    (hγ_lip : LipschitzOnWith L γ (Icc 0 1)) (hconv : TendstoUniformlyOn γs γ atTop (Icc 0 1))
    {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t ≤
      liminf (fun n ↦ ∫⁻ t in Ioc (0 : ℝ) 1, g (γs n t) * TauCeti.metricDerivative (γs n) t)
        atTop := by
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 :=
    (uIcc_of_le (zero_le_one' ℝ) ▸ hγ_lip).absolutelyContinuousOnInterval
  let F : ℕ → ℝ → ℝ≥0∞ :=
    fun m t ↦ ((TauCeti.lscApprox g m (γ t) : ℝ≥0) : ℝ≥0∞) * TauCeti.metricDerivative γ t
  have hF_meas (m : ℕ) : AEMeasurable (F m) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (((ENNReal.continuous_coe.comp (TauCeti.lscApprox g m).continuous).comp_continuousOn
      (hγ_lip.continuousOn.mono Ioc_subset_Icc_self)).aemeasurable measurableSet_Ioc).mul
      (by simpa [uIoc_of_le (zero_le_one' ℝ)] using hγ_ac.aemeasurable_metricDerivative)
  have hsup : ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t =
      ⨆ m : ℕ, ∫⁻ t in Ioc (0 : ℝ) 1, F m t := by
    rw [← lintegral_iSup' hF_meas (.of_forall fun t _ _ hm ↦
      mul_le_mul_left (TauCeti.monotone_coe_lscApprox g hm (γ t)) _)]
    exact lintegral_congr fun t ↦ by
      dsimp [F]; rw [← ENNReal.iSup_mul, TauCeti.iSup_coe_lscApprox (hg (γ t))]
  rw [hsup]; refine iSup_le fun m ↦ ?_
  have hh_lip : LipschitzWith (m : ℝ≥0) fun x : X ↦ (TauCeti.lscApprox g m x : ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hnn (z : X) : (TauCeti.lscApprox g m z : ℝ) = TauCeti.lscApproxAux g m z := by
        rw [TauCeti.lscApprox_apply, Real.coe_toNNReal _ (TauCeti.lscApproxAux_nonneg g m z)]
      rw [hnn x, hnn y]; exact (TauCeti.lipschitzWith_lscApproxAux g m).dist_le_mul x y
  exact (lintegral_lipschitz_mul_metricDerivative_le_liminf hγs_lip hγ_lip hconv hh_lip).trans <|
    liminf_le_liminf <| Eventually.of_forall fun n ↦ lintegral_mono fun t ↦ mul_le_mul_left
      (by rw [TauCeti.coe_lscApprox_apply]; exact TauCeti.ofReal_lscApproxAux_le g m _) _

/-- **Lower semicontinuity of `pathInfimum` on a proper metric space:** if `K` is compact, `g` is
lower semicontinuous, and `g` is uniformly bounded below by a positive constant `ε > 0`, then
`pathInfimum K g` is lower semicontinuous on `X`. -/
theorem lowerSemicontinuous_pathInfimum [ProperSpace X] {K : Set X} (hK : IsCompact K)
    {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g) {ε : ℝ≥0∞} (hε0 : 0 < ε) (hεg : ∀ x, ε ≤ g x) :
    LowerSemicontinuous (pathInfimum K g) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
  refine IsSeqClosed.isClosed fun x x₀ hx hx₀ ↦ ?_
  change pathInfimum K g x₀ ≤ α
  by_cases hα1 : 1 ≤ α; · exact (pathInfimum_le_one K g x₀).trans hα1
  push Not at hα1
  by_cases hα0 : α < 0
  · exact False.elim (hα0.not_ge ((pathInfimum_nonneg K g (x 0)).trans (hx 0)))
  push Not at hα0
  refine le_of_forall_gt_imp_ge_of_dense fun β hαβ ↦ ?_
  by_cases hβ1 : 1 ≤ β; · exact (pathInfimum_le_one K g x₀).trans hβ1
  push Not at hβ1
  have hβ_pos : 0 < β := hα0.trans_lt hαβ
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ (ε₀ : ℝ≥0∞) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toNNReal, ENNReal.toNNReal_pos hε0.ne' hε_top, (ENNReal.coe_toNNReal hε_top).le⟩
  set M : ℝ≥0 := ε₀⁻¹
  have hex_reparam (n : ℕ) : ∃ σ : ℝ → X, LipschitzOnWith M σ (Icc 0 1) ∧
      AbsolutelyContinuousOnInterval σ 0 1 ∧ σ 0 ∈ K ∧ σ 1 = x n ∧
      ∫⁻ t in Ioc (0 : ℝ) 1, g (σ t) * TauCeti.metricDerivative σ t < ENNReal.ofReal β := by
    have hlt : ENNReal.ofReal (pathInfimum K g (x n)) < ENNReal.ofReal β :=
      (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mpr ((hx n).trans_lt hαβ)
    rw [ofReal_pathInfimum] at hlt
    have hlt' : (⨅ (γ : ℝ → X) (_ : AbsolutelyContinuousOnInterval γ 0 1) (_ : γ 0 ∈ K)
        (_ : γ 1 = x n), ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t) <
        ENNReal.ofReal β := by
      have h1 : ENNReal.ofReal β < 1 := by
        rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hβ1
      by_contra! hge; exact hlt.not_ge (le_min h1.le hge)
    simp only [iInf_lt_iff] at hlt'
    rcases hlt' with ⟨γ₀, hγ₀_ac, hγ₀_0, hγ₀_1, hγ₀_int⟩
    obtain ⟨L, σ, hL_eq, hσ_lip, hσ_ac, hσ0, hσ1, hσ_int⟩ :=
      exists_constantSpeed_reparam_le hγ₀_ac hg
    have hL_le_M : L ≤ M := by
      have hmul : (ε₀ : ℝ≥0∞) * (L : ℝ≥0∞) ≤ 1 := by
        calc (ε₀ : ℝ≥0∞) * (L : ℝ≥0∞)
            = ∫⁻ t in Ioc (0 : ℝ) 1, (ε₀ : ℝ≥0∞) * TauCeti.metricDerivative γ₀ t := by
              rw [hL_eq, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, g (γ₀ t) * TauCeti.metricDerivative γ₀ t :=
              lintegral_mono fun t ↦ mul_le_mul_left (hε₀_le.trans (hεg _)) _
          _ ≤ 1 := hγ₀_int.le.trans (ENNReal.ofReal_le_one.mpr hβ1.le)
      rw [← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe] at hmul
      rw [← mul_le_mul_iff_left₀ hε₀_pos]
      simpa [M, inv_mul_cancel₀ hε₀_pos.ne', mul_comm] using hmul
    exact ⟨σ, hσ_lip.weaken hL_le_M, hσ_ac, hσ0 ▸ hγ₀_0, hσ1 ▸ hγ₀_1, hσ_int.trans_lt hγ₀_int⟩
  choose σ hσ_lip _ hσ0 hσ1 hσ_int using hex_reparam
  let F : ℕ → C(unitInterval, X) := fun n ↦
    ⟨fun t ↦ σ n (t : ℝ),
      (hσ_lip n).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hF_equi : Equicontinuous fun n ↦ ⇑(F n) :=
    (Metric.uniformEquicontinuous_iff.mpr fun r hr ↦ ⟨r / ((M : ℝ) + 1), div_pos hr (by positivity),
      fun s t hst n ↦ (((hσ_lip n).dist_le_mul s.1 s.2 t.1 t.2).trans
        (mul_le_mul_of_nonneg_left (Subtype.dist_eq s t ▸ hst).le M.2)).trans_lt <| by
        rw [show (M : ℝ) * (r / ((M : ℝ) + 1)) = r * ((M : ℝ) / ((M : ℝ) + 1)) by ring]
        exact (mul_lt_mul_of_pos_left ((div_lt_one (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mpr
          (lt_add_one _)) hr).trans_eq (mul_one r)⟩).equicontinuous
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (σ 0 0)
  have hF_in (t : unitInterval) : ∃ Q : Set X, IsCompact Q ∧ ∀ n, F n t ∈ Q := by
    refine ⟨closedBall (σ 0 0) (R + M), isCompact_closedBall _ _, fun n ↦ mem_closedBall.mpr ?_⟩
    have ht := (hσ_lip n).dist_le_mul t.1 t.2 0 (left_mem_Icc.mpr zero_le_one)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1] at ht
    have h0 : dist (σ n 0) (σ 0 0) ≤ R := mem_closedBall.mp (hR (hσ0 n))
    have h1 : (M : ℝ) * (t : ℝ) ≤ (M : ℝ) := mul_le_of_le_one_right M.2 t.2.2
    change dist (σ n (t : ℝ)) (σ 0 0) ≤ R + M
    linarith [dist_triangle (σ n (t : ℝ)) (σ n 0) (σ 0 0)]
  obtain ⟨g_lim, -, φ, hφ, hlim_F⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_equi hF_in).tendsto_subseq
      fun n ↦ subset_closure (mem_range_self n)
  set γ_lim : ℝ → X := IccExtend zero_le_one g_lim
  have hpt (u : unitInterval) : Tendsto (fun n ↦ F (φ n) u) atTop (𝓝 (g_lim u)) :=
    ((continuous_eval_const u).tendsto g_lim).comp hlim_F
  have hγ_lim_lip : LipschitzOnWith M γ_lim (Icc 0 1) := fun s hs t ht ↦ by
    have hdist : dist (g_lim ⟨s, hs⟩) (g_lim ⟨t, ht⟩) ≤ (M : ℝ) * dist s t :=
      le_of_tendsto ((hpt ⟨s, hs⟩).dist (hpt ⟨t, ht⟩))
        (Eventually.of_forall fun n ↦ by
          simpa [F, Subtype.dist_eq] using (hσ_lip (φ n)).dist_le_mul s hs t ht)
    rw [edist_dist, edist_dist,
      show γ_lim s = g_lim ⟨s, hs⟩ from IccExtend_of_mem zero_le_one g_lim hs,
      show γ_lim t = g_lim ⟨t, ht⟩ from IccExtend_of_mem zero_le_one g_lim ht,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)]
    exact ENNReal.ofReal_le_ofReal hdist
  have hconv : TendstoUniformlyOn (fun n ↦ σ (φ n)) γ_lim atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro r hr
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_F r hr
    refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    simpa [F, γ_lim, IccExtend_of_mem zero_le_one g_lim ht] using
      (ContinuousMap.dist_apply_le_dist (f := g_lim) (g := F (φ n)) ⟨t, ht⟩).trans_lt
        (by rw [dist_comm]; exact hN n hn)
  have hint_le : ∫⁻ t in Ioc (0 : ℝ) 1, g (γ_lim t) * TauCeti.metricDerivative γ_lim t ≤
      ENNReal.ofReal β :=
    (lintegral_mul_metricDerivative_le_liminf (fun n ↦ hσ_lip (φ n)) hγ_lim_lip hconv hg).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ (hσ_int (φ n)).le))
  exact (ENNReal.ofReal_le_ofReal_iff hβ_pos.le).mp <|
    (ofReal_pathInfimum_le_lintegral
      ((uIcc_of_le (zero_le_one' ℝ) ▸ hγ_lim_lip).absolutelyContinuousOnInterval)
      (hK.isClosed.mem_of_tendsto (by simpa [F, γ_lim, IccExtend_left] using hpt 0)
        (Eventually.of_forall fun n ↦ hσ0 (φ n)))
      (tendsto_nhds_unique (by simpa [F, γ_lim, IccExtend_right, hσ1] using hpt 1)
        (show Tendsto (fun n ↦ x (φ n)) atTop (𝓝 x₀) from hx₀.comp hφ.tendsto_atTop))).trans
      hint_le

/-- **Borel measurability of `pathInfimum`** on a proper opens-measurable metric space when `K` is
compact, `g` is lower semicontinuous, and `g` is uniformly bounded below by a positive constant
`ε > 0`. -/
theorem measurable_pathInfimum [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {K : Set X} (hK : IsCompact K) {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g)
    {ε : ℝ≥0∞} (hε0 : 0 < ε) (hεg : ∀ x, ε ≤ g x) :
    Measurable (pathInfimum K g) :=
  (lowerSemicontinuous_pathInfimum hK hg hε0 hεg).measurable

end PathInfimumLSC

end MeasureTheory
