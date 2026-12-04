/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.GradientFlow.DeGiorgiInterpolation
public import TauCeti.Analysis.GradientFlow.MaximalSlope.Basic

/-!
# Weighted Curves of Maximal Slope and Perturbed De Giorgi Interpolation

This module extends the quadratic metric gradient-flow theory of `TauCeti` to time-dependent rate
functions `λ : ℝ → ℝ≥0∞` (Tribuzio 2018; Braides–Tribuzio 2020) and weighted minimizing-movement
schemes with step-dependent weights `a : ℕ → ℝ≥0`.

## Main declarations

* `TauCeti.weightedDissipation`, `TauCeti.IsWeightedCurveOfMaximalSlope`,
  `AbsolutelyContinuousOnInterval.lintegral_mul_metricDerivative_le_weightedDissipation`,
  `TauCeti.IsStrongUpperGradient.le_add_weightedDissipation`,
  `TauCeti.IsWeightedCurveOfMaximalSlope.apply_eq_add_weightedDissipation`,
  `TauCeti.isWeightedCurveOfMaximalSlope_const_one_iff`,
  `TauCeti.isWeightedCurveOfMaximalSlope_Icc_iff`,
  `TauCeti.isWeightedCurveOfMaximalSlope_of_hasDerivAt`,
  `TauCeti.isWeightedCurveOfMaximalSlope_integral_neg_id`,
  `TauCeti.not_isWeightedCurveOfMaximalSlope_const_zero_neg_id`.
* `TauCeti.mem_moreauYosidaResolvent_div_iff`,
  `TauCeti.descendingSlope_le_mul_edist_div_of_mem_moreauYosidaResolvent_div`,
  `TauCeti.moreauYosida_div_add_weighted_integral_eq`,
  `TauCeti.apply_add_weighted_penalty_add_weighted_integral_eq`,
  `TauCeti.apply_add_weighted_penalty_add_weighted_lintegral_le`,
  `TauCeti.apply_add_weighted_penalty_add_lintegral_descendingSlope_le`.
* `TauCeti.weightedDeGiorgiSlope`, `TauCeti.discreteMetricSpeed`,
  `TauCeti.descendingSlope_deGiorgiInterpolant_le_weightedDeGiorgiSlope`,
  `TauCeti.weighted_discrete_energy_identity`,
  `TauCeti.weighted_discrete_energy_lintegral_le`,
  `TauCeti.weighted_discrete_energy_lintegral_descendingSlope_le`,
  `TauCeti.edist_sq_le_mul_sum_inv_mul_sum_weighted_penalty`,
  `TauCeti.edist_sq_le_mul_sum_inv_of_perturbed_orbit`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace TauCeti

/-! ### Weighted dissipation -/

section WeightedDissipation

variable {X : Type*} [PseudoEMetricSpace X] {lam : ℝ → ℝ≥0∞} {g : X → ℝ≥0∞} {u : ℝ → X}

/-- The rate-`lam` quadratic dissipation of `u` between `s` and `t` with respect to `g`. -/
def weightedDissipation (lam : ℝ → ℝ≥0∞) (g : X → ℝ≥0∞) (u : ℝ → X) (s t : ℝ) : ℝ≥0∞ :=
  (∫⁻ r in Ι s t, (lam r)⁻¹ * metricDerivative u r ^ 2) / 2 +
    (∫⁻ r in Ι s t, lam r * g (u r) ^ 2) / 2

/-- The defining formula of `TauCeti.weightedDissipation`. -/
theorem weightedDissipation_def (lam : ℝ → ℝ≥0∞) (g : X → ℝ≥0∞) (u : ℝ → X) (s t : ℝ) :
    weightedDissipation lam g u s t =
      (∫⁻ r in Ι s t, (lam r)⁻¹ * metricDerivative u r ^ 2) / 2 +
        (∫⁻ r in Ι s t, lam r * g (u r) ^ 2) / 2 := by rfl

/-- The weighted dissipation does not depend on the orientation of the interval. -/
theorem weightedDissipation_comm (lam : ℝ → ℝ≥0∞) (g : X → ℝ≥0∞) (u : ℝ → X) (s t : ℝ) :
    weightedDissipation lam g u s t = weightedDissipation lam g u t s := by
  rw [weightedDissipation_def, weightedDissipation_def, uIoc_comm]

/-- The weighted dissipation over a degenerate interval vanishes. -/
@[simp, grind =]
theorem weightedDissipation_self (lam : ℝ → ℝ≥0∞) (g : X → ℝ≥0∞) (u : ℝ → X) (s : ℝ) :
    weightedDissipation lam g u s s = 0 := by
  simp [weightedDissipation_def]

private theorem lintegral_uIoc_add (f : ℝ → ℝ≥0∞) {a b c : ℝ} (hb : b ∈ uIcc a c) :
    (∫⁻ r in Ι a b, f r) + ∫⁻ r in Ι b c, f r = ∫⁻ r in Ι a c, f r := by
  rw [← uIoc_union_uIoc hb, lintegral_union measurableSet_uIoc]
  rcases mem_uIcc.1 hb with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · rw [uIoc_of_le hab, uIoc_of_le hbc]; exact Ioc_disjoint_Ioc_of_le le_rfl
  · rw [uIoc_of_ge hba, uIoc_of_ge hcb]; exact (Ioc_disjoint_Ioc_of_le le_rfl).symm

/-- The weighted dissipation is additive over adjacent intervals. -/
theorem weightedDissipation_add (lam : ℝ → ℝ≥0∞) (g : X → ℝ≥0∞) (u : ℝ → X) {a b c : ℝ}
    (hb : b ∈ uIcc a c) :
    weightedDissipation lam g u a b + weightedDissipation lam g u b c =
      weightedDissipation lam g u a c := by
  rw [weightedDissipation_def, weightedDissipation_def, weightedDissipation_def,
    ← lintegral_uIoc_add (fun r ↦ (lam r)⁻¹ * metricDerivative u r ^ 2) hb,
    ← lintegral_uIoc_add (fun r ↦ lam r * g (u r) ^ 2) hb, ENNReal.add_div, ENNReal.add_div]; ring

/-- At unit rate `lam ≡ 1`, `weightedDissipation` coincides with `TauCeti.dissipation 2 2`. -/
theorem weightedDissipation_const_one (g : X → ℝ≥0∞) (u : ℝ → X) (s t : ℝ) :
    weightedDissipation (fun _ ↦ 1) g u s t = dissipation 2 2 g u s t := by
  rw [weightedDissipation_def, dissipation_def, curveAction_def]; simp

end WeightedDissipation

/-! ### Weighted Young inequality and rate-`λ` curves of maximal slope -/

section WeightedMaximalSlope

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {lam : ℝ → ℝ≥0∞}
  {u : ℝ → X} {I J : Set ℝ} {s t a b : ℝ}

private theorem ennreal_mul_le_weighted_sq {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcTop : c ≠ ⊤)
    (x y : ℝ≥0∞) : y * x ≤ (c⁻¹ * x ^ 2) / 2 + (c * y ^ 2) / 2 := by
  rcases eq_or_ne x 0 with rfl | _; · simp
  rcases eq_or_ne y 0 with rfl | _; · simp
  rcases eq_or_ne x ⊤ with rfl | hxTop
  · simp [ENNReal.inv_ne_zero.2 hcTop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
  rcases eq_or_ne y ⊤ with rfl | hyTop
  · simp [hc0, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
  have h1 : (c⁻¹ * x ^ 2) / 2 ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) (ENNReal.pow_ne_top hxTop)) two_ne_zero
  have h2 : (c * y ^ 2) / 2 ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top hcTop (ENNReal.pow_ne_top hyTop)) two_ne_zero
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hyTop hxTop) (ENNReal.add_ne_top.2 ⟨h1, h2⟩),
    ENNReal.toReal_mul, ENNReal.toReal_add h1 h2, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hcTop
  rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * c.toReal)]
  have : (2 * c.toReal) * (c.toReal⁻¹ * x.toReal ^ 2 / 2 + c.toReal * y.toReal ^ 2 / 2) =
      x.toReal ^ 2 + c.toReal ^ 2 * y.toReal ^ 2 := by field_simp
  nlinarith [sq_nonneg (x.toReal - c.toReal * y.toReal)]

/-- Along an absolutely continuous curve with a.e.-measurable rate `lam`, the weighted dissipation
equals the single integral of `((lam r)⁻¹ * |u'|(r)² + lam r * g(u r)²) / 2`. -/
theorem _root_.AbsolutelyContinuousOnInterval.weightedDissipation_eq_lintegral
    (hu : AbsolutelyContinuousOnInterval u s t)
    (hlam_meas : AEMeasurable lam (volume.restrict (Ι s t))) :
    weightedDissipation lam g u s t =
      ∫⁻ r in Ι s t, ((lam r)⁻¹ * metricDerivative u r ^ 2) / 2 + (lam r * g (u r) ^ 2) / 2 := by
  have hm : AEMeasurable (fun r ↦ (lam r)⁻¹ * metricDerivative u r ^ 2)
      (volume.restrict (Ι s t)) :=
    hlam_meas.inv.mul (hu.aemeasurable_metricDerivative.pow_const 2)
  simp_rw [div_eq_mul_inv]
  rw [lintegral_add_left' (hm.mul_const _), lintegral_mul_const'' _ hm,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 two_ne_zero), weightedDissipation_def,
    div_eq_mul_inv, div_eq_mul_inv]

/-- **Weighted Young inequality along a curve**: for a.e.-measurable, positive, finite `lam` on
`Ι s t`, `∫⁻ r in Ι s t, g (u r) * |u'|(r) ≤ weightedDissipation lam g u s t`. -/
theorem _root_.AbsolutelyContinuousOnInterval.lintegral_mul_metricDerivative_le_weightedDissipation
    (hu : AbsolutelyContinuousOnInterval u s t)
    (hlam_meas : AEMeasurable lam (volume.restrict (Ι s t)))
    (hlam : ∀ᵐ r ∂volume.restrict (Ι s t), lam r ≠ 0 ∧ lam r ≠ ⊤) :
    ∫⁻ r in Ι s t, g (u r) * metricDerivative u r ≤ weightedDissipation lam g u s t := by
  rw [hu.weightedDissipation_eq_lintegral hlam_meas]
  exact lintegral_mono_ae <| hlam.mono fun r ⟨h0, htop⟩ ↦
    ennreal_mul_le_weighted_sq h0 htop (metricDerivative u r) (g (u r))

/-- Along an absolutely continuous curve, an energy with strong upper gradient `g` drops by at most
the rate-`lam` weighted dissipation. -/
theorem IsStrongUpperGradient.le_add_weightedDissipation (hg : IsStrongUpperGradient φ g)
    (hu : AbsolutelyContinuousOnInterval u s t)
    (hlam_meas : AEMeasurable lam (volume.restrict (Ι s t)))
    (hlam : ∀ᵐ r ∂volume.restrict (Ι s t), lam r ≠ 0 ∧ lam r ≠ ⊤) :
    φ (u s) ≤ φ (u t) + weightedDissipation lam g u s t :=
  (hg.le_add_lintegral hu).trans <| add_le_add_right
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (hu.lintegral_mul_metricDerivative_le_weightedDissipation hlam_meas hlam)) _

/-- `u` is a *rate-`lam` curve of maximal slope* for `φ` with respect to `g` on `I` if `φ (u s)`
is finite for all `s ∈ I`, and for all `s ≤ t` in `I`, `u` is absolutely continuous on `[s, t]`
and satisfies `φ (u t) + weightedDissipation lam g u s t ≤ φ (u s)`. -/
def IsWeightedCurveOfMaximalSlope (φ : X → EReal) (g : X → ℝ≥0∞) (lam : ℝ → ℝ≥0∞) (u : ℝ → X)
    (I : Set ℝ) : Prop :=
  (∀ ⦃s⦄, s ∈ I → φ (u s) ≠ ⊤ ∧ φ (u s) ≠ ⊥) ∧
    ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      AbsolutelyContinuousOnInterval u s t ∧ φ (u t) + weightedDissipation lam g u s t ≤ φ (u s)

@[simp, grind =]
theorem isWeightedCurveOfMaximalSlope_iff :
    IsWeightedCurveOfMaximalSlope φ g lam u I ↔
      (∀ ⦃s⦄, s ∈ I → φ (u s) ≠ ⊤ ∧ φ (u s) ≠ ⊥) ∧
        ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
          AbsolutelyContinuousOnInterval u s t ∧
            φ (u t) + weightedDissipation lam g u s t ≤ φ (u s) := Iff.rfl

namespace IsWeightedCurveOfMaximalSlope

theorem apply_ne_top (h : IsWeightedCurveOfMaximalSlope φ g lam u I) (hs : s ∈ I) :
    φ (u s) ≠ ⊤ := (h.1 hs).1

theorem apply_ne_bot (h : IsWeightedCurveOfMaximalSlope φ g lam u I) (hs : s ∈ I) :
    φ (u s) ≠ ⊥ := (h.1 hs).2

theorem absolutelyContinuousOnInterval (h : IsWeightedCurveOfMaximalSlope φ g lam u I)
    (hs : s ∈ I) (ht : t ∈ I) : AbsolutelyContinuousOnInterval u s t := by
  rcases le_total s t with hst | hts
  · exact (h.2 hs ht hst).1
  · exact (h.2 ht hs hts).1.symm

theorem apply_add_weightedDissipation_le (h : IsWeightedCurveOfMaximalSlope φ g lam u I)
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    φ (u t) + weightedDissipation lam g u s t ≤ φ (u s) := (h.2 hs ht hst).2

theorem mono (h : IsWeightedCurveOfMaximalSlope φ g lam u I) (hJI : J ⊆ I) :
    IsWeightedCurveOfMaximalSlope φ g lam u J :=
  ⟨fun _ hs ↦ h.1 (hJI hs), fun _ hs _ ht hst ↦ h.2 (hJI hs) (hJI ht) hst⟩

theorem antitoneOn (h : IsWeightedCurveOfMaximalSlope φ g lam u I) :
    AntitoneOn (fun t ↦ φ (u t)) I :=
  fun _ hs _ ht hst ↦ le_trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
    (h.apply_add_weightedDissipation_le hs ht hst)

/-- The **weighted energy identity**: when `g` is a strong upper gradient and `lam` is
a.e.-measurable, positive, and finite on `Ι s t`, `φ (u s) = φ (u t) + weightedDissipation`. -/
theorem apply_eq_add_weightedDissipation (h : IsWeightedCurveOfMaximalSlope φ g lam u I)
    (hg : IsStrongUpperGradient φ g) (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t)
    (hlam_meas : AEMeasurable lam (volume.restrict (Ι s t)))
    (hlam : ∀ᵐ r ∂volume.restrict (Ι s t), lam r ≠ 0 ∧ lam r ≠ ⊤) :
    φ (u s) = φ (u t) + weightedDissipation lam g u s t :=
  le_antisymm (hg.le_add_weightedDissipation (h.2 hs ht hst).1 hlam_meas hlam)
    (h.apply_add_weightedDissipation_le hs ht hst)

end IsWeightedCurveOfMaximalSlope

/-- At unit rate `lam ≡ 1`, rate-`lam` curves of maximal slope coincide with
`TauCeti.IsCurveOfMaximalSlope 2 2`. -/
theorem isWeightedCurveOfMaximalSlope_const_one_iff :
    IsWeightedCurveOfMaximalSlope φ g (fun _ ↦ 1) u I ↔ IsCurveOfMaximalSlope 2 2 φ g u I := by
  simp only [isWeightedCurveOfMaximalSlope_iff, isCurveOfMaximalSlope_iff,
    weightedDissipation_const_one]

/-- Endpoint characterization on `[a, b]` for a strong upper gradient `g` and an a.e.-measurable
positive finite rate `lam` on `Ι a b`. -/
theorem isWeightedCurveOfMaximalSlope_Icc_iff (hg : IsStrongUpperGradient φ g) (hab : a ≤ b)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hlam_meas : AEMeasurable lam (volume.restrict (Ι a b)))
    (hlam : ∀ᵐ r ∂volume.restrict (Ι a b), lam r ≠ 0 ∧ lam r ≠ ⊤) :
    IsWeightedCurveOfMaximalSlope φ g lam u (Icc a b) ↔
      φ (u a) ≠ ⊤ ∧ φ (u b) ≠ ⊥ ∧ φ (u b) + weightedDissipation lam g u a b ≤ φ (u a) := by
  have ha₀ : a ∈ Icc a b := ⟨le_rfl, hab⟩; have hb₀ : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine ⟨fun h ↦ ⟨h.apply_ne_top ha₀, h.apply_ne_bot hb₀,
    h.apply_add_weightedDissipation_le ha₀ hb₀ hab⟩, fun ⟨ha, hb, h⟩ ↦ ?_⟩
  have hsub : ∀ ⦃x y⦄, x ∈ Icc a b → y ∈ Icc a b → AbsolutelyContinuousOnInterval u x y :=
    fun _ _ hx hy ↦ hu.mono (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))
  have hsub_uIoc : ∀ ⦃x y⦄, x ∈ Icc a b → y ∈ Icc a b → Ι x y ⊆ Ι a b := fun _ _ hx hy r hr ↦ by
    rw [uIoc_of_le hab]; exact ⟨(le_min hx.1 hy.1).trans_lt hr.1, hr.2.trans (max_le hx.2 hy.2)⟩
  have hug : ∀ ⦃x y⦄, x ∈ Icc a b → y ∈ Icc a b →
      φ (u x) ≤ φ (u y) + weightedDissipation lam g u x y := fun _ _ hx hy ↦
    hg.le_add_weightedDissipation (hsub hx hy)
      (hlam_meas.mono_measure (Measure.restrict_mono (hsub_uIoc hx hy) le_rfl))
      (ae_restrict_of_ae_restrict_of_subset (hsub_uIoc hx hy) hlam)
  have hDab : weightedDissipation lam g u a b ≠ ∞ := fun h' ↦ ha <| top_le_iff.1 <| by
    simpa [h', EReal.add_top_of_ne_bot hb] using h
  have ha' : φ (u a) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨hb, EReal.coe_ennreal_ne_bot _⟩) h
  have hb' : φ (u b) ≠ ⊤ :=
    ne_top_of_le_ne_top ha ((le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans h)
  have hfin : ∀ ⦃x⦄, x ∈ Icc a b → φ (u x) ≠ ⊤ ∧ φ (u x) ≠ ⊥ := fun x hx ↦ by
    have hDxb : weightedDissipation lam g u x b ≠ ∞ := ne_top_of_le_ne_top hDab
      (weightedDissipation_add lam g u (mem_uIcc_of_le hx.1 hx.2) ▸ le_add_self)
    refine ⟨ne_top_of_le_ne_top ?_ (hug hx hb₀), fun h' ↦ ?_⟩
    · rw [← EReal.coe_ennreal_toReal hDxb]; exact EReal.add_ne_top hb' (EReal.coe_ne_top _)
    · have h₁ := hug ha₀ hx; rw [h', EReal.bot_add, le_bot_iff] at h₁; exact ha' h₁
  refine ⟨hfin, fun s hs t ht hst ↦ ⟨hsub hs ht, ?_⟩⟩
  have h₁ := hug ha₀ hs; have h₃ := hug ht hb₀
  have hD : weightedDissipation lam g u a s + weightedDissipation lam g u s t +
      weightedDissipation lam g u t b = weightedDissipation lam g u a b := by
    rw [weightedDissipation_add lam g u (mem_uIcc_of_le hs.1 hst),
      weightedDissipation_add lam g u (mem_uIcc_of_le (hs.1.trans hst) ht.2)]
  have hDas : weightedDissipation lam g u a s ≠ ∞ :=
    ne_top_of_le_ne_top hDab (hD ▸ le_self_add.trans le_self_add)
  have hDst : weightedDissipation lam g u s t ≠ ∞ :=
    ne_top_of_le_ne_top hDab (hD ▸ le_add_self.trans le_self_add)
  have hDtb : weightedDissipation lam g u t b ≠ ∞ := ne_top_of_le_ne_top hDab (hD ▸ le_add_self)
  have hsum : (weightedDissipation lam g u a s).toReal +
      (weightedDissipation lam g u s t).toReal + (weightedDissipation lam g u t b).toReal =
      (weightedDissipation lam g u a b).toReal := by
    rw [← hD, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hDas, hDst⟩) hDtb,
      ENNReal.toReal_add hDas hDst]
  rw [← EReal.coe_ennreal_toReal hDab] at h; rw [← EReal.coe_ennreal_toReal hDas] at h₁
  rw [← EReal.coe_ennreal_toReal hDtb] at h₃; rw [← EReal.coe_ennreal_toReal hDst]
  lift φ (u a) to ℝ using ⟨ha, ha'⟩ with ra; lift φ (u b) to ℝ using ⟨hb', hb⟩ with rb
  lift φ (u s) to ℝ using hfin hs with rs; lift φ (u t) to ℝ using hfin ht with rt
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h h₁ h₃ ⊢; linarith

end WeightedMaximalSlope

/-! ### Smooth one-dimensional weighted gradient flows and witnesses -/

section RealWeightedFlow

/-- On `ℝ`, a solution of `u'(t) = -lam(t) * f'(u(t))` with continuous positive `lam` and
continuous `df` along `u` is a rate-`lam` curve of maximal slope for `f` with respect to its
descending slope. -/
theorem isWeightedCurveOfMaximalSlope_of_hasDerivAt {f u df lam : ℝ → ℝ} {I : Set ℝ}
    [I.OrdConnected] (hf : ∀ t ∈ I, HasDerivAt f (df t) (u t))
    (hu : ∀ t ∈ I, HasDerivAt u (-(lam t * df t)) t) (hlam_pos : ∀ t ∈ I, 0 < lam t)
    (hlam_cont : ContinuousOn lam I) (hdf : ContinuousOn df I) :
    IsWeightedCurveOfMaximalSlope (fun x ↦ (f x : EReal))
      (descendingSlope fun x ↦ (f x : EReal)) (fun t ↦ ENNReal.ofReal (lam t)) u I := by
  refine ⟨fun _ _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, fun s hs t ht hst ↦ ?_⟩
  have hsub : uIcc s t ⊆ I := uIcc_of_le hst ▸ Set.OrdConnected.out ‹_› hs ht
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((hlam_cont.mono hsub).mul (hdf.mono hsub))
  have hAC : AbsolutelyContinuousOnInterval u s t :=
    LipschitzOnWith.absolutelyContinuousOnInterval (K := C.toNNReal) <|
      (convex_uIcc s t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun r hr ↦ (hu r (hsub hr)).hasDerivWithinAt) fun r hr ↦ by
          rw [nnNorm_neg, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
          exact (hC r hr).trans (le_max_left _ _)
  refine ⟨hAC, ?_⟩
  have hcont : ContinuousOn (fun r ↦ lam r * df r ^ 2) (uIcc s t) :=
    (hlam_cont.mono hsub).mul ((hdf.mono hsub).pow 2)
  have hderiv : ∀ r ∈ uIcc s t, HasDerivAt (fun r ↦ f (u r)) (-(lam r * df r ^ 2)) r :=
    fun r hr ↦ ((hf r (hsub hr)).comp r (hu r (hsub hr))).congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hFTC
  have hdiss : weightedDissipation (fun r ↦ ENNReal.ofReal (lam r))
      (descendingSlope fun x ↦ (f x : EReal)) u s t =
      ENNReal.ofReal (∫ r in s..t, lam r * df r ^ 2) := by
    have hnn : ∀ r ∈ Ioc s t, 0 ≤ lam r * df r ^ 2 := fun r hr ↦
      mul_nonneg (hlam_pos r (hsub (uIcc_of_le hst ▸ Ioc_subset_Icc_self hr))).le (sq_nonneg _)
    have hint : IntegrableOn (fun r ↦ lam r * df r ^ 2) (Ioc s t) :=
      (hcont.integrableOn_compact isCompact_uIcc).mono_set (uIcc_of_le hst ▸ Ioc_subset_Icc_self)
    have hlam_m : AEMeasurable (fun r ↦ ENNReal.ofReal (lam r)) (volume.restrict (Ι s t)) :=
      (((hlam_cont.mono hsub).mono uIoc_subset_uIcc).aemeasurable measurableSet_uIoc).ennreal_ofReal
    rw [hAC.weightedDissipation_eq_lintegral hlam_m, intervalIntegral.integral_of_le hst,
      ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hnn),
      ← uIoc_of_le hst]
    refine setLIntegral_congr_fun measurableSet_uIoc fun r hr ↦ ?_
    have hr' := hsub (uIoc_subset_uIcc hr); have hlp : 0 < lam r := hlam_pos r hr'
    rw [(hu r hr').metricDerivative_eq, (hf r hr').descendingSlope_eq, eNorm_neg,
      Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos hlp,
      ENNReal.ofReal_mul hlp.le, mul_pow, ← mul_assoc, sq (ENNReal.ofReal (lam r)), ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hlp).ne' ENNReal.ofReal_ne_top, one_mul,
      ← ENNReal.add_div, ← two_mul, div_eq_mul_inv, mul_comm 2, mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.ofReal_mul hlp.le]
  have hnn : 0 ≤ ∫ r in s..t, lam r * df r ^ 2 := intervalIntegral.integral_nonneg hst fun r hr ↦
    mul_nonneg (hlam_pos r (hsub (uIcc_of_le hst ▸ hr))).le (sq_nonneg _)
  rw [hdiss, EReal.coe_ennreal_ofReal, max_eq_left hnn, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Positive witness**: for any continuous positive rate `lam : ℝ → ℝ`, `u(t) = ∫₀^t lam r dr`
is a rate-`lam` curve of maximal slope for `φ(x) = -x` on `ℝ`. -/
theorem isWeightedCurveOfMaximalSlope_integral_neg_id {lam : ℝ → ℝ} (hlam_cont : Continuous lam)
    (hlam_pos : ∀ t, 0 < lam t) :
    IsWeightedCurveOfMaximalSlope (fun x : ℝ ↦ (-x : EReal))
      (descendingSlope fun x : ℝ ↦ (-x : EReal)) (fun t ↦ ENNReal.ofReal (lam t))
      (fun t ↦ ∫ r in (0 : ℝ)..t, lam r) univ := by
  refine isWeightedCurveOfMaximalSlope_of_hasDerivAt (df := fun _ ↦ -1)
    (fun t _ ↦ hasDerivAt_neg _) (fun t _ ↦ ?_) (fun t _ ↦ hlam_pos t) hlam_cont.continuousOn
    continuousOn_const
  simpa using intervalIntegral.integral_hasDerivAt_right (hlam_cont.intervalIntegrable 0 t)
    (hlam_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hlam_cont.continuousAt

/-- **Negative witness**: the constant curve `0` is not a rate-`1` curve of maximal slope for
`φ(x) = -x` on `[0, 1]`. -/
theorem not_isWeightedCurveOfMaximalSlope_const_zero_neg_id :
    ¬ IsWeightedCurveOfMaximalSlope (fun x : ℝ ↦ (-x : EReal))
      (descendingSlope fun x : ℝ ↦ (-x : EReal)) (fun _ ↦ 1) (fun _ ↦ (0 : ℝ)) (Icc 0 1) := by
  intro h
  have hineq := h.apply_add_weightedDissipation_le (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hslope : descendingSlope (fun x : ℝ ↦ (-x : EReal)) (0 : ℝ) = 1 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).descendingSlope_eq
  have hhalf : (1 : ℝ≥0∞) / 2 ≤ weightedDissipation (fun _ ↦ 1)
      (descendingSlope fun x : ℝ ↦ (-x : EReal)) (fun _ ↦ (0 : ℝ)) 0 1 := by
    rw [weightedDissipation_def]; exact le_add_self.trans' (le_of_eq (by simp [hslope]))
  have hcontra : ((1 / 2 : ℝ≥0∞) : EReal) ≤ 0 := by
    simpa using (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.2 hhalf) _).trans hineq
  rw [show (0 : EReal) = ((0 : ℝ≥0∞) : EReal) from rfl, EReal.coe_ennreal_le_coe_ennreal_iff,
    le_zero_iff] at hcontra
  exact (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top).ne' hcontra

end RealWeightedFlow

/-! ### Weighted Moreau–Yosida resolvent steps and single-step De Giorgi identity -/

section WeightedResolvent

variable {X : Type*} [PseudoEMetricSpace X] {φ : X → EReal} {a τ : ℝ≥0} {x y : X}

private theorem edist_div_coe_div (ha : 0 < a) (hτ : 0 < τ) (d : ℝ≥0∞) :
    d / ((τ / a : ℝ≥0) : ℝ≥0∞) = (a : ℝ≥0∞) * d / (τ : ℝ≥0∞) := by
  have hτ0 : (τ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hτ.ne'
  rw [ENNReal.coe_div ha.ne', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hτ0) (Or.inl ENNReal.coe_ne_top), inv_inv]; ring

private theorem edist_sq_div_two_mul_div (ha : 0 < a) (hτ : 0 < τ) (d : ℝ≥0∞) :
    d ^ 2 / (2 * ((τ / a : ℝ≥0) : ℝ≥0∞)) = (a : ℝ≥0∞) * d ^ 2 / (2 * (τ : ℝ≥0∞)) := by
  have hτ0 : (τ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hτ.ne'
  rw [ENNReal.coe_div ha.ne', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    ENNReal.mul_inv (Or.inl hτ0) (Or.inl ENNReal.coe_ne_top), inv_inv,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; ring

/-- Characterization of the weighted Moreau–Yosida resolvent `J_{τ / a}(x)`: `y ∈ J_{τ / a}(x)` if
and only if `d(x, y) < ∞` and `y` minimizes `z ↦ φ z + a * d(x, z)² / (2τ)`. -/
theorem mem_moreauYosidaResolvent_div_iff (ha : 0 < a) (hτ : 0 < τ) :
    y ∈ moreauYosidaResolvent φ (τ / a) x ↔
      edist x y ≠ ⊤ ∧ ∀ z, edist x z ≠ ⊤ →
        φ y + ((a : ℝ≥0∞) * edist x y ^ 2 / (2 * τ) : ℝ≥0∞) ≤
          φ z + ((a : ℝ≥0∞) * edist x z ^ 2 / (2 * τ) : ℝ≥0∞) := by
  simp only [mem_moreauYosidaResolvent_iff, edist_sq_div_two_mul_div ha hτ]

private theorem mem_moreauYosidaResolvent_div_eq (ha : 0 < a) (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ (τ / a) x) :
    φ y + ((a : ℝ≥0∞) * edist x y ^ 2 / (2 * τ) : ℝ≥0∞) = moreauYosida φ (τ / a) x := by
  simpa only [edist_sq_div_two_mul_div ha hτ] using
    (mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hy).2

private theorem apply_add_weighted_penalty_le (ha : 0 < a) (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ (τ / a) x) :
    φ y + ((a : ℝ≥0∞) * edist x y ^ 2 / (2 * τ) : ℝ≥0∞) ≤ φ x := by
  simpa only [edist_sq_div_two_mul_div ha hτ] using apply_add_le_of_mem_moreauYosidaResolvent hy

private theorem scaled_mem_resolvent (ha : 0 < a) {V : ℝ → X}
    (hV : ∀ δ ∈ Ioc 0 (τ : ℝ), V δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a) x) :
    ∀ r ∈ Ioc 0 ((τ : ℝ) / a), V ((a : ℝ) * r) ∈ moreauYosidaResolvent φ r.toNNReal x := by
  have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
  intro r hr
  have hδ : (a : ℝ) * r ∈ Ioc 0 (τ : ℝ) := ⟨mul_pos ha' hr.1, (le_div_iff₀' ha').1 hr.2⟩
  have hnn : ((a : ℝ) * r).toNNReal / a = r.toNNReal := by
    ext; simp [Real.coe_toNNReal _ (mul_pos ha' hr.1).le, Real.coe_toNNReal _ hr.1.le, ha'.ne']
  simpa only [hnn] using hV _ hδ

private theorem weighted_integral_change_of_var (ha : 0 < a) (V : ℝ → X) :
    ∫ r in (0 : ℝ)..((τ : ℝ) / a), (edist x (V ((a : ℝ) * r))).toReal ^ 2 / (2 * r ^ 2) =
      (1 / 2) * ∫ δ in (0 : ℝ)..(τ : ℝ),
        (a : ℝ)⁻¹ * ((a : ℝ) * (edist x (V δ)).toReal / δ) ^ 2 := by
  have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
  have h1 := intervalIntegral.integral_comp_mul_left
    (f := fun δ ↦ (1 / 2 : ℝ) * ((a : ℝ) * (edist x (V δ)).toReal / δ) ^ 2)
    (a := (0 : ℝ)) (b := (τ : ℝ) / a) ha'.ne'
  rw [mul_zero, mul_div_cancel₀ _ ha'.ne', smul_eq_mul] at h1
  have h2 : ∫ r in (0 : ℝ)..((τ : ℝ) / a),
      (edist x (V ((a : ℝ) * r))).toReal ^ 2 / (2 * r ^ 2) =
      ∫ r in (0 : ℝ)..((τ : ℝ) / a),
        (1 / 2 : ℝ) * ((a : ℝ) * (edist x (V ((a : ℝ) * r))).toReal / ((a : ℝ) * r)) ^ 2 :=
    intervalIntegral.integral_congr fun r _ ↦ by
      by_cases hr : r = 0 <;> [simp [hr]; (field_simp [ha'.ne', hr])]
  rw [h2, h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private theorem intervalIntegrable_weighted_edist_sq_div (ha : 0 < a) (hτ : 0 < τ) {V : ℝ → X}
    (hV : ∀ δ ∈ Ioc 0 (τ : ℝ), V δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a) x)
    (hx : φ x ≠ ⊤) (hbot : moreauYosida φ (τ / a) x ≠ ⊥) :
    IntervalIntegrable
      (fun δ ↦ (a : ℝ)⁻¹ * ((a : ℝ) * (edist x (V δ)).toReal / δ) ^ 2) volume (0 : ℝ) (τ : ℝ) := by
  have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
  have hσ : (0 : ℝ) < (τ : ℝ) / a := div_pos (NNReal.coe_pos.2 hτ) ha'
  have hσ_eq : ((τ : ℝ) / a).toNNReal = τ / a := by ext; simp [Real.coe_toNNReal _ hσ.le]
  have hint := intervalIntegrable_edist_sq_div_of_forall_mem_moreauYosidaResolvent hσ
    (scaled_mem_resolvent ha hV) hx (hσ_eq.symm ▸ hbot)
  have hcomp : IntervalIntegrable
      (fun δ ↦ (2 / (a : ℝ)) * ((edist x (V ((a : ℝ) * ((a : ℝ)⁻¹ * δ)))).toReal ^ 2 /
        (2 * ((a : ℝ)⁻¹ * δ) ^ 2))) volume (0 : ℝ) (τ : ℝ) := by
    simpa [div_inv_eq_mul, div_mul_cancel₀ _ ha'.ne'] using
      (hint.const_mul (2 / (a : ℝ))).comp_mul_left (c := (a : ℝ)⁻¹)
  refine hcomp.congr_ae <| ae_of_all _ fun δ ↦ ?_
  dsimp only; rw [mul_inv_cancel_left₀ ha'.ne']
  by_cases hδ : δ = 0 <;> [simp [hδ]; (field_simp [ha'.ne', hδ])]

/-- **Weighted single-step De Giorgi energy identity**: if `φ` is lower semicontinuous at `x` with
`φ x ≠ ⊤` and `φ_{τ / a}(x) ≠ ⊥`, and `V δ ∈ J_{δ / a}(x)` for `δ ∈ (0, τ]`, then
`φ_{τ / a}(x) + (1 / 2) ∫₀^τ a⁻¹ (a d(x, V δ) / δ)² dδ = φ(x)`. -/
theorem moreauYosida_div_add_weighted_integral_eq (ha : 0 < a) (hτ : 0 < τ)
    (hφ : LowerSemicontinuousAt φ x) (hx : φ x ≠ ⊤) (hbot : moreauYosida φ (τ / a) x ≠ ⊥)
    {V : ℝ → X} (hV : ∀ δ ∈ Ioc 0 (τ : ℝ), V δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a) x) :
    (moreauYosida φ (τ / a) x).toReal +
      (1 / 2) * ∫ δ in (0 : ℝ)..(τ : ℝ),
        (a : ℝ)⁻¹ * ((a : ℝ) * (edist x (V δ)).toReal / δ) ^ 2 = (φ x).toReal := by
  have hσ : (0 : ℝ) < (τ : ℝ) / a := div_pos (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 ha)
  have hσ_eq : ((τ : ℝ) / a).toNNReal = τ / a := by ext; simp [Real.coe_toNNReal _ hσ.le]
  have heq := moreauYosida_add_integral_eq hφ hσ (scaled_mem_resolvent ha hV) hx (hσ_eq.symm ▸ hbot)
  rw [hσ_eq, weighted_integral_change_of_var ha V,
    ← EReal.coe_toReal (ne_top_of_le_ne_top hx (moreauYosida_le_self φ _ x)) hbot,
    ← EReal.coe_add, ← EReal.coe_toReal hx (ne_bot_of_le_ne_bot hbot (moreauYosida_le_self φ _ x)),
    EReal.coe_eq_coe_iff] at heq
  exact heq

/-- Weighted single-step De Giorgi energy identity written in terms of a resolvent step
`y ∈ J_{τ / a}(x)`. -/
theorem apply_add_weighted_penalty_add_weighted_integral_eq (ha : 0 < a) (hτ : 0 < τ)
    (hφ : LowerSemicontinuousAt φ x) (hx : φ x ≠ ⊤) (hybot : φ y ≠ ⊥)
    (hy : y ∈ moreauYosidaResolvent φ (τ / a) x) {V : ℝ → X}
    (hV : ∀ δ ∈ Ioc 0 (τ : ℝ), V δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a) x) :
    (φ y).toReal + (a : ℝ) * (edist x y).toReal ^ 2 / (2 * τ) +
      (1 / 2) * ∫ δ in (0 : ℝ)..(τ : ℝ),
        (a : ℝ)⁻¹ * ((a : ℝ) * (edist x (V δ)).toReal / δ) ^ 2 = (φ x).toReal := by
  have hMY := mem_moreauYosidaResolvent_div_eq ha hτ hy
  have hbot : moreauYosida φ (τ / a) x ≠ ⊥ := by
    rw [← hMY]; exact fun h ↦ (EReal.add_eq_bot_iff.1 h).elim hybot (EReal.coe_ennreal_ne_bot _)
  have hpen : (a : ℝ≥0∞) * edist x y ^ 2 / (2 * τ) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.pow_ne_top (edist_ne_top_of_mem_moreauYosidaResolvent hy))) (by simp [hτ.ne'])
  have hytop : φ y ≠ ⊤ := apply_ne_top_of_mem_moreauYosidaResolvent hy
    (ne_top_of_le_ne_top hx (moreauYosida_le_self _ _ _))
  have hmy_real : (moreauYosida φ (τ / a) x).toReal =
      (φ y).toReal + (a : ℝ) * (edist x y).toReal ^ 2 / (2 * τ) := by
    have he := hMY.symm
    rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_ennreal_toReal hpen, ← EReal.coe_add,
      ← EReal.coe_toReal (ne_top_of_le_ne_top hx (moreauYosida_le_self φ _ x)) hbot,
      EReal.coe_eq_coe_iff] at he
    rw [he]; simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow]
  rw [← hmy_real]; exact moreauYosida_div_add_weighted_integral_eq ha hτ hφ hx hbot hV

/-- Weighted single-step De Giorgi energy inequality in `EReal` / `lintegral` form, requiring
neither lower semicontinuity nor finiteness. -/
theorem apply_add_weighted_penalty_add_weighted_lintegral_le (ha : 0 < a) (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ (τ / a) x) {V : ℝ → X}
    (hV : ∀ δ ∈ Ioc 0 (τ : ℝ), V δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a) x) :
    φ y + ((a : ℝ≥0∞) * edist x y ^ 2 / (2 * τ) : ℝ≥0∞) +
      ((∫⁻ δ in Ioc 0 (τ : ℝ),
        (a : ℝ≥0∞)⁻¹ * ((a : ℝ≥0∞) * edist x (V δ) / ENNReal.ofReal δ) ^ 2 : ℝ≥0∞) / 2 : ℝ≥0∞) ≤
      φ x := by
  by_cases hx : φ x = ⊤; · exact hx ▸ le_top
  by_cases hybot : φ y = ⊥; · simp [hybot]
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ : (0 : ℝ) < (τ : ℝ) / a := div_pos hτ' (NNReal.coe_pos.2 ha)
  have hσ_eq : ((τ : ℝ) / a).toNNReal = τ / a := by ext; simp [Real.coe_toNNReal _ hσ.le]
  have hMY := mem_moreauYosidaResolvent_div_eq ha hτ hy
  have hbot : moreauYosida φ (τ / a) x ≠ ⊥ := by
    rw [← hMY]; exact fun h ↦ (EReal.add_eq_bot_iff.1 h).elim hybot (EReal.coe_ennreal_ne_bot _)
  have hineq := moreauYosida_add_integral_le hσ (scaled_mem_resolvent ha hV) hx (hσ_eq.symm ▸ hbot)
  rw [hσ_eq, ← hMY, weighted_integral_change_of_var ha V] at hineq
  refine le_trans (add_le_add_right ?_ _) hineq
  set g : ℝ → ℝ := fun δ ↦ (a : ℝ)⁻¹ * ((a : ℝ) * (edist x (V δ)).toReal / δ) ^ 2
  have hg : ∀ δ ∈ Ioc 0 (τ : ℝ), 0 ≤ g δ := fun _ _ ↦ by positivity
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ δ in (0 : ℝ)..(τ : ℝ), g δ :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hτ'.le fun _ _ ↦ by positivity)
  have hint := (intervalIntegrable_weighted_edist_sq_div ha hτ hV hx hbot).1
  rw [← max_eq_left hnn, ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff,
    ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hτ'.le,
    ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hg),
    ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div,
    mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_Ioc fun δ hδ ↦ ?_) 2
  have hfin : (a : ℝ≥0∞)⁻¹ * ((a : ℝ≥0∞) * edist x (V δ) / ENNReal.ofReal δ) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 ha.ne'))
      (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (edist_ne_top_of_mem_moreauYosidaResolvent (hV δ hδ))) (ENNReal.ofReal_pos.2 hδ.1).ne'))
  refine (ENNReal.le_ofReal_iff_toReal_le hfin (hg δ hδ)).2 (le_of_eq ?_)
  simp [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hδ.1.le, g]

end WeightedResolvent

section WeightedResolventEMetric

variable {X : Type*} [EMetricSpace X] {φ : X → EReal} {a τ : ℝ≥0} {x y : X}

/-- **Weighted slope estimate for resolvent steps**: if `y ∈ J_{τ / a}(x)` with `0 < a` and
`0 < τ`, then `|∂φ|(y) ≤ a * d(x, y) / τ`. -/
theorem descendingSlope_le_mul_edist_div_of_mem_moreauYosidaResolvent_div (ha : 0 < a) (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ (τ / a) x) :
    descendingSlope φ y ≤ (a : ℝ≥0∞) * edist x y / τ :=
  (descendingSlope_le_of_mem_moreauYosidaResolvent (div_pos hτ ha) hy).trans_eq
    (edist_div_coe_div ha hτ _)

/-- Weighted single-step De Giorgi energy-dissipation inequality with the descending slope. -/
theorem apply_add_weighted_penalty_add_lintegral_descendingSlope_le (ha : 0 < a) (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ (τ / a) x) {V : ℝ → X}
    (hV : ∀ δ ∈ Ioc 0 (τ : ℝ), V δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a) x) :
    φ y + ((a : ℝ≥0∞) * edist x y ^ 2 / (2 * τ) : ℝ≥0∞) +
      ((∫⁻ δ in Ioc 0 (τ : ℝ),
        (a : ℝ≥0∞)⁻¹ * descendingSlope φ (V δ) ^ 2 : ℝ≥0∞) / 2 : ℝ≥0∞) ≤ φ x :=
  (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.2 <| ENNReal.div_le_div_right
    (setLIntegral_mono' measurableSet_Ioc fun δ hδ ↦ by
      have hslope : descendingSlope φ (V δ) ≤ (a : ℝ≥0∞) * edist x (V δ) / ENNReal.ofReal δ :=
        descendingSlope_le_mul_edist_div_of_mem_moreauYosidaResolvent_div ha
          (Real.toNNReal_pos.2 hδ.1) (hV δ hδ)
      gcongr) 2) _).trans (apply_add_weighted_penalty_add_weighted_lintegral_le ha hτ hy hV)

end WeightedResolventEMetric

/-! ### Weighted De Giorgi variational interpolation and multi-step estimates -/

section WeightedDeGiorgi

variable {X : Type*} [PseudoEMetricSpace X] {φ : X → EReal} {τ : ℝ≥0} {a : ℕ → ℝ≥0}
  {U : ℕ → X} {V : ℕ → ℝ → X}

/-- The *weighted De Giorgi slope* along a perturbed discrete orbit `U` with weights `a` and
variational selection `V`. -/
def weightedDeGiorgiSlope (τ : ℝ≥0) (a : ℕ → ℝ≥0) (U : ℕ → X) (V : ℕ → ℝ → X) (t : ℝ) : ℝ≥0∞ :=
  (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞) * edist (U (⌈t / (τ : ℝ)⌉₊ - 1)) (deGiorgiInterpolant τ V t) /
    ENNReal.ofReal (t - (⌈t / (τ : ℝ)⌉₊ - 1 : ℕ) * (τ : ℝ))

theorem weightedDeGiorgiSlope_def (τ : ℝ≥0) (a : ℕ → ℝ≥0) (U : ℕ → X) (V : ℕ → ℝ → X) (t : ℝ) :
    weightedDeGiorgiSlope τ a U V t =
      (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞) * edist (U (⌈t / (τ : ℝ)⌉₊ - 1)) (deGiorgiInterpolant τ V t) /
        ENNReal.ofReal (t - (⌈t / (τ : ℝ)⌉₊ - 1 : ℕ) * (τ : ℝ)) := by rfl

private theorem nat_ceil_div_eq_succ_of_mem_Ioc (hτ : 0 < τ) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (n * τ : ℝ) ((n + 1) * τ)) : ⌈t / (τ : ℝ)⌉₊ = n + 1 := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  exact (Nat.ceil_eq_iff n.succ_ne_zero).2
    ⟨by simpa [lt_div_iff₀ hτ'] using ht.1, by simpa [div_le_iff₀ hτ'] using ht.2⟩

private theorem mem_Ioc_ceil_sub_one (hτ : 0 < τ) {t : ℝ} (ht : 0 < t) :
    t ∈ Ioc ((⌈t / (τ : ℝ)⌉₊ - 1 : ℕ) * (τ : ℝ))
      (((⌈t / (τ : ℝ)⌉₊ - 1 : ℕ) + 1 : ℝ) * (τ : ℝ)) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have h1 : 1 ≤ ⌈t / (τ : ℝ)⌉₊ := Nat.one_le_ceil_iff.2 (div_pos ht hτ')
  have hc := (Nat.ceil_eq_iff (by omega : (⌈t / (τ : ℝ)⌉₊ - 1) + 1 ≠ 0)).1
    (by omega : ⌈t / (τ : ℝ)⌉₊ = (⌈t / (τ : ℝ)⌉₊ - 1) + 1)
  exact ⟨(lt_div_iff₀ hτ').1 (by simpa using hc.1), (div_le_iff₀ hτ').1 (by simpa using hc.2)⟩

/-- On `(n τ, (n + 1) τ]`, `weightedDeGiorgiSlope` equals
`a (n + 1) * d(U n, V n (t - n τ)) / (t - n τ)`. -/
theorem weightedDeGiorgiSlope_of_mem_Ioc (hτ : 0 < τ) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (n * τ : ℝ) ((n + 1) * τ)) :
    weightedDeGiorgiSlope τ a U V t =
      (a (n + 1) : ℝ≥0∞) * edist (U n) (V n (t - n * τ)) / ENNReal.ofReal (t - n * τ) := by
  rw [weightedDeGiorgiSlope_def, nat_ceil_div_eq_succ_of_mem_Ioc hτ ht, Nat.add_sub_cancel,
    deGiorgiInterpolant_of_mem_Ioc hτ ht]

/-- The *discrete metric speed* of a discrete orbit `U` with time step `τ`. -/
def discreteMetricSpeed (τ : ℝ≥0) (U : ℕ → X) (t : ℝ) : ℝ≥0∞ :=
  edist (U (⌈t / (τ : ℝ)⌉₊ - 1)) (U ⌈t / (τ : ℝ)⌉₊) / τ

theorem discreteMetricSpeed_def (τ : ℝ≥0) (U : ℕ → X) (t : ℝ) :
    discreteMetricSpeed τ U t = edist (U (⌈t / (τ : ℝ)⌉₊ - 1)) (U ⌈t / (τ : ℝ)⌉₊) / τ := by rfl

/-- On `(n τ, (n + 1) τ]`, `discreteMetricSpeed` equals `d(U n, U (n + 1)) / τ`. -/
theorem discreteMetricSpeed_of_mem_Ioc (hτ : 0 < τ) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (n * τ : ℝ) ((n + 1) * τ)) :
    discreteMetricSpeed τ U t = edist (U n) (U (n + 1)) / τ := by
  rw [discreteMetricSpeed_def, nat_ceil_div_eq_succ_of_mem_Ioc hτ ht, Nat.add_sub_cancel]

@[simp, grind =]
theorem discreteMetricSpeed_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    discreteMetricSpeed τ U t = 0 := by
  have hceil : ⌈t / (τ : ℝ)⌉₊ = 0 := Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg ht τ.2)
  simp [discreteMetricSpeed_def, hceil]

private theorem setLIntegral_weighted_discreteMetricSpeed_step (hτ : 0 < τ) (n : ℕ) :
    (∫⁻ t in Ioc (n * τ : ℝ) ((n + 1) * τ),
      (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞) * discreteMetricSpeed τ U t ^ 2) / 2 =
      (a (n + 1) : ℝ≥0∞) * edist (U n) (U (n + 1)) ^ 2 / (2 * τ) := by
  have hτ0 : (τ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hτ.ne'
  rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (by
    rw [nat_ceil_div_eq_succ_of_mem_Ioc hτ ht, discreteMetricSpeed_of_mem_Ioc hτ ht]),
    setLIntegral_const, Real.volume_Ioc, show ((n : ℝ) + 1) * τ - n * τ = τ by ring,
    ENNReal.ofReal_coe_nnreal, div_eq_mul_inv (edist _ _), mul_pow, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), sq (τ : ℝ≥0∞)⁻¹]
  have hc : (τ : ℝ≥0∞)⁻¹ * (τ : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel hτ0 ENNReal.coe_ne_top
  calc (a (n + 1) : ℝ≥0∞) * (edist (U n) (U (n + 1)) ^ 2 * ((τ : ℝ≥0∞)⁻¹ * (τ : ℝ≥0∞)⁻¹)) *
        (τ : ℝ≥0∞) * 2⁻¹
      = (a (n + 1) : ℝ≥0∞) * edist (U n) (U (n + 1)) ^ 2 * (τ : ℝ≥0∞)⁻¹ *
          ((τ : ℝ≥0∞)⁻¹ * (τ : ℝ≥0∞)) * 2⁻¹ := by ring
    _ = _ := by rw [hc, mul_one]; ring

private theorem setLIntegral_weighted_deGiorgiSlope_step (hτ : 0 < τ) (n : ℕ) :
    ∫⁻ t in Ioc (n * τ : ℝ) ((n + 1) * τ),
      (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞)⁻¹ * weightedDeGiorgiSlope τ a U V t ^ 2 =
      ∫⁻ δ in Ioc 0 (τ : ℝ), (a (n + 1) : ℝ≥0∞)⁻¹ *
        ((a (n + 1) : ℝ≥0∞) * edist (U n) (V n δ) / ENNReal.ofReal δ) ^ 2 := by
  rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (by
    rw [nat_ceil_div_eq_succ_of_mem_Ioc hτ ht, weightedDeGiorgiSlope_of_mem_Ioc hτ ht])]
  have h := (measurePreserving_add_right volume (n * τ : ℝ)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight (n * τ : ℝ))
    (fun t ↦ (a (n + 1) : ℝ≥0∞)⁻¹ *
      ((a (n + 1) : ℝ≥0∞) * edist (U n) (V n (t - n * τ)) / ENNReal.ofReal (t - n * τ)) ^ 2)
    (Ioc (n * τ : ℝ) ((n + 1) * τ))
  rw [← h, preimage_add_const_Ioc]
  simp only [add_sub_cancel_right, sub_self, show ((n : ℝ) + 1) * τ - n * τ = τ by ring]

/-- **Multi-step weighted discrete energy inequality (`EReal` / `lintegral` form)** along a
perturbed discrete orbit with variational selections. -/
theorem weighted_discrete_energy_lintegral_le (hτ : 0 < τ) {N : ℕ}
    (ha : ∀ n < N, 0 < a (n + 1))
    (hU : ∀ n < N, U (n + 1) ∈ moreauYosidaResolvent φ (τ / a (n + 1)) (U n))
    (hV : ∀ n < N, ∀ δ ∈ Ioc 0 (τ : ℝ),
      V n δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a (n + 1)) (U n)) :
    φ (U N) +
      ((∫⁻ t in Ioc 0 (N * τ : ℝ),
        (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞) * discreteMetricSpeed τ U t ^ 2 : ℝ≥0∞) / 2 : ℝ≥0∞) +
      ((∫⁻ t in Ioc 0 (N * τ : ℝ),
        (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞)⁻¹ * weightedDeGiorgiSlope τ a U V t ^ 2 : ℝ≥0∞) / 2 : ℝ≥0∞) ≤
      φ (U 0) := by
  set G1 : ℝ → ℝ≥0∞ := fun t ↦ (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞) * discreteMetricSpeed τ U t ^ 2
  set G2 : ℝ → ℝ≥0∞ := fun t ↦ (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞)⁻¹ * weightedDeGiorgiSlope τ a U V t ^ 2
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep_le : ((N : ℝ) * τ) ≤ ((N : ℝ) + 1) * τ := by have : (0 : ℝ) ≤ τ := τ.2; nlinarith
    have hsplit : ∀ G : ℝ → ℝ≥0∞, (∫⁻ t in Ioc 0 ((N + 1 : ℕ) * τ : ℝ), G t) / 2 =
        (∫⁻ t in Ioc 0 (N * τ : ℝ), G t) / 2 +
          (∫⁻ t in Ioc (N * τ : ℝ) (((N : ℝ) + 1) * τ), G t) / 2 := fun G ↦ by
      rw [Nat.cast_succ, ← Ioc_union_Ioc_eq_Ioc (by positivity) hstep_le,
        lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ENNReal.add_div]
    have h1 := apply_add_weighted_penalty_add_weighted_lintegral_le (ha N (Nat.lt_succ_self N)) hτ
      (hU N (Nat.lt_succ_self N)) (hV N (Nat.lt_succ_self N))
    have h2 := ih (fun n hn ↦ ha n (Nat.lt_succ_of_lt hn)) (fun n hn ↦ hU n (Nat.lt_succ_of_lt hn))
      (fun n hn ↦ hV n (Nat.lt_succ_of_lt hn))
    rw [hsplit G1, hsplit G2, setLIntegral_weighted_discreteMetricSpeed_step hτ N,
      setLIntegral_weighted_deGiorgiSlope_step hτ N, EReal.coe_ennreal_add, EReal.coe_ennreal_add]
    calc φ (U (N + 1)) + _ + _ =
          (φ (U (N + 1)) + ((a (N + 1) : ℝ≥0∞) * edist (U N) (U (N + 1)) ^ 2 / (2 * τ) : ℝ≥0∞) +
            ((∫⁻ δ in Ioc 0 (τ : ℝ), (a (N + 1) : ℝ≥0∞)⁻¹ *
              ((a (N + 1) : ℝ≥0∞) * edist (U N) (V N δ) / ENNReal.ofReal δ) ^ 2 : ℝ≥0∞) / 2 :
              ℝ≥0∞)) + ((∫⁻ t in Ioc 0 (N * τ : ℝ), G1 t : ℝ≥0∞) / 2 : ℝ≥0∞) +
          ((∫⁻ t in Ioc 0 (N * τ : ℝ), G2 t : ℝ≥0∞) / 2 : ℝ≥0∞) := by ac_rfl
      _ ≤ _ := (by gcongr : _ ≤ φ (U N) + _ + _).trans h2

/-- **Multi-step weighted discrete energy identity**: for a lower semicontinuous energy `φ` along a
perturbed discrete orbit with `φ (U 0) ≠ ⊤` and `φ (U N) ≠ ⊥`,
`(1 / 2) ∫₀^{Nτ} a(t) |U'_τ(t)|² dt + (1 / 2) ∫₀^{Nτ} a(t)⁻¹ G_{τ,a}(t)² dt = φ(U 0) - φ(U N)`. -/
theorem weighted_discrete_energy_identity (hφ : LowerSemicontinuous φ) (hτ : 0 < τ) {N : ℕ}
    (ha : ∀ n < N, 0 < a (n + 1))
    (hU : ∀ n < N, U (n + 1) ∈ moreauYosidaResolvent φ (τ / a (n + 1)) (U n))
    (hV : ∀ n < N, ∀ δ ∈ Ioc 0 (τ : ℝ),
      V n δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a (n + 1)) (U n))
    (h0 : φ (U 0) ≠ ⊤) (hN : φ (U N) ≠ ⊥) :
    ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..((N : ℝ) * τ),
        (a ⌈t / (τ : ℝ)⌉₊ : ℝ) * (discreteMetricSpeed τ U t).toReal ^ 2) +
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..((N : ℝ) * τ),
        (a ⌈t / (τ : ℝ)⌉₊ : ℝ)⁻¹ * (weightedDeGiorgiSlope τ a U V t).toReal ^ 2) =
      (φ (U 0)).toReal - (φ (U N)).toReal := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set F1 : ℝ → ℝ := fun t ↦ (a ⌈t / (τ : ℝ)⌉₊ : ℝ) * (discreteMetricSpeed τ U t).toReal ^ 2
  set F2 : ℝ → ℝ := fun t ↦ (a ⌈t / (τ : ℝ)⌉₊ : ℝ)⁻¹ * (weightedDeGiorgiSlope τ a U V t).toReal ^ 2
  suffices hmain : IntervalIntegrable F1 volume (0 : ℝ) ((N : ℝ) * τ) ∧
      IntervalIntegrable F2 volume (0 : ℝ) ((N : ℝ) * τ) ∧
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..((N : ℝ) * τ), F1 t) +
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..((N : ℝ) * τ), F2 t) =
        (φ (U 0)).toReal - (φ (U N)).toReal from hmain.2.2
  induction N with
  | zero => simp [IntervalIntegrable.refl]
  | succ N ih =>
    have hUN_bot : φ (U N) ≠ ⊥ :=
      ne_bot_of_le_ne_bot hN (apply_le_of_mem_moreauYosidaResolvent (hU N (Nat.lt_succ_self N)))
    have hUN_le : φ (U N) ≤ φ (U 0) := by
      clear ih hN hUN_bot
      induction N with
      | zero => exact le_rfl
      | succ k ihk => exact (apply_le_of_mem_moreauYosidaResolvent
          (hU k (Nat.lt_succ_of_lt (Nat.lt_succ_self k)))).trans (ihk
            (fun n hn ↦ ha n (Nat.lt_succ_of_lt hn)) (fun n hn ↦ hU n (Nat.lt_succ_of_lt hn))
            (fun n hn ↦ hV n (Nat.lt_succ_of_lt hn)))
    have hUN_top : φ (U N) ≠ ⊤ := ne_top_of_le_ne_top h0 hUN_le
    obtain ⟨hI1, hI2, heqN⟩ := ih (fun n hn ↦ ha n (Nat.lt_succ_of_lt hn))
      (fun n hn ↦ hU n (Nat.lt_succ_of_lt hn)) (fun n hn ↦ hV n (Nat.lt_succ_of_lt hn)) hUN_bot
    have hN_le : (N : ℝ) * τ ≤ ((N + 1 : ℕ) : ℝ) * τ := by rw [Nat.cast_succ]; nlinarith
    have hsubτ : ((N + 1 : ℕ) : ℝ) * τ - (N : ℝ) * τ = τ := by rw [Nat.cast_succ]; ring
    have hF1_ae : ∀ t ∈ Ioc ((N : ℝ) * τ) (((N + 1 : ℕ) : ℝ) * τ),
        F1 t = (a (N + 1) : ℝ) * ((edist (U N) (U (N + 1))).toReal / (τ : ℝ)) ^ 2 := fun t ht ↦ by
      have ht' : t ∈ Ioc ((N : ℝ) * τ) (((N : ℝ) + 1) * τ) := by simpa [Nat.cast_succ] using ht
      simp only [F1, nat_ceil_div_eq_succ_of_mem_Ioc hτ ht', discreteMetricSpeed_of_mem_Ioc hτ ht',
        ENNReal.toReal_div, ENNReal.coe_toReal]
    have hF1_int : IntervalIntegrable F1 volume ((N : ℝ) * τ) (((N + 1 : ℕ) : ℝ) * τ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hN_le).2 <|
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
          (fun t ht ↦ (hF1_ae t ht).symm) measurableSet_Ioc
    have hF1_val : (1 / 2 : ℝ) * ∫ t in ((N : ℝ) * τ)..(((N + 1 : ℕ) : ℝ) * τ), F1 t =
        (a (N + 1) : ℝ) * (edist (U N) (U (N + 1))).toReal ^ 2 / (2 * τ) := by
      rw [intervalIntegral.integral_of_le hN_le, setIntegral_congr_fun measurableSet_Ioc hF1_ae,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.2 hN_le), hsubτ]
      field_simp [hτ'.ne']
    set gN : ℝ → ℝ := fun δ ↦
      (a (N + 1) : ℝ)⁻¹ * ((a (N + 1) : ℝ) * (edist (U N) (V N δ)).toReal / δ) ^ 2
    have hF2_ae : ∀ t ∈ Ioc ((N : ℝ) * τ) (((N + 1 : ℕ) : ℝ) * τ), F2 t = gN (t - (N : ℝ) * τ) :=
      fun t ht ↦ by
        have ht' : t ∈ Ioc ((N : ℝ) * τ) (((N : ℝ) + 1) * τ) := by simpa [Nat.cast_succ] using ht
        simp only [F2, gN, nat_ceil_div_eq_succ_of_mem_Ioc hτ ht',
          weightedDeGiorgiSlope_of_mem_Ioc hτ ht', ENNReal.toReal_div, ENNReal.toReal_mul,
          ENNReal.coe_toReal, ENNReal.toReal_ofReal (sub_pos.2 ht'.1).le]
    have hMY_bot : moreauYosida φ (τ / a (N + 1)) (U N) ≠ ⊥ := by
      rw [← mem_moreauYosidaResolvent_div_eq (ha N (Nat.lt_succ_self N)) hτ
        (hU N (Nat.lt_succ_self N))]
      exact fun h ↦ (EReal.add_eq_bot_iff.1 h).elim hN (EReal.coe_ennreal_ne_bot _)
    have hF2_int : IntervalIntegrable F2 volume ((N : ℝ) * τ) (((N + 1 : ℕ) : ℝ) * τ) := by
      have hsh : IntervalIntegrable (fun t ↦ gN (t - (N : ℝ) * τ)) volume ((N : ℝ) * τ)
          (((N + 1 : ℕ) : ℝ) * τ) := by
        simpa only [zero_add, show (τ : ℝ) + (N : ℝ) * τ = ((N + 1 : ℕ) : ℝ) * τ by
          rw [Nat.cast_succ]; ring] using (intervalIntegrable_weighted_edist_sq_div
            (ha N (Nat.lt_succ_self N)) hτ (hV N (Nat.lt_succ_self N)) hUN_top hMY_bot)
            |>.comp_sub_right ((N : ℝ) * τ)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hN_le).2 <|
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hN_le).1 hsh).congr_fun
          (fun t ht ↦ (hF2_ae t ht).symm) measurableSet_Ioc
    have hF2_val : ∫ t in ((N : ℝ) * τ)..(((N + 1 : ℕ) : ℝ) * τ), F2 t =
        ∫ δ in (0 : ℝ)..(τ : ℝ), gN δ := by
      rw [intervalIntegral.integral_of_le hN_le, setIntegral_congr_fun measurableSet_Ioc hF2_ae,
        ← intervalIntegral.integral_of_le hN_le, intervalIntegral.integral_comp_sub_right (f := gN),
        sub_self, hsubτ]
    have hstep := apply_add_weighted_penalty_add_weighted_integral_eq (ha N (Nat.lt_succ_self N))
      hτ (hφ (U N)) hUN_top hN (hU N (Nat.lt_succ_self N)) (hV N (Nat.lt_succ_self N))
    refine ⟨hI1.trans hF1_int, hI2.trans hF2_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hF1_int,
      ← intervalIntegral.integral_add_adjacent_intervals hI2 hF2_int,
      mul_add, mul_add, hF1_val, hF2_val]
    linarith

private theorem edist_le_sum_Ico {m n : ℕ} (hmn : m ≤ n) :
    edist (U m) (U n) ≤ ∑ k ∈ Finset.Ico m n, edist (U k) (U (k + 1)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ihn =>
    rw [Finset.sum_Ico_succ_top hmn]
    exact (edist_triangle (U m) (U n) (U (n + 1))).trans (add_le_add_left ihn _)

/-- Pure metric multi-step weighted Cauchy–Schwarz inequality for any sequence `U : ℕ → X` and
positive weights `a`. -/
theorem edist_sq_le_mul_sum_inv_mul_sum_weighted_penalty (hτ : 0 < τ) {m n : ℕ}
    (ha : ∀ k ∈ Finset.Ico m n, 0 < a (k + 1)) (hmn : m ≤ n) :
    edist (U m) (U n) ^ 2 ≤
      2 * (∑ k ∈ Finset.Ico m n, (τ : ℝ≥0∞) / a (k + 1)) *
        (∑ k ∈ Finset.Ico m n, (a (k + 1) : ℝ≥0∞) * edist (U k) (U (k + 1)) ^ 2 / (2 * τ)) := by
  rcases hmn.eq_or_lt with rfl | hlt; · simp
  by_cases hinf : ∃ k ∈ Finset.Ico m n, edist (U k) (U (k + 1)) = ⊤
  · obtain ⟨k, hk, hdk⟩ := hinf
    have hsum1_pos : (0 : ℝ≥0∞) < ∑ j ∈ Finset.Ico m n, (τ : ℝ≥0∞) / a (j + 1) :=
      lt_of_lt_of_le (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hτ.ne') ENNReal.coe_ne_top)
        (Finset.single_le_sum (f := fun j ↦ (τ : ℝ≥0∞) / a (j + 1)) (fun _ _ ↦ zero_le) hk)
    have hsum2_top : (∑ j ∈ Finset.Ico m n,
        (a (j + 1) : ℝ≥0∞) * edist (U j) (U (j + 1)) ^ 2 / (2 * τ)) = ⊤ :=
      top_le_iff.1 <| (Finset.single_le_sum (fun _ _ ↦ zero_le) hk).trans' <| by
        rw [hdk, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (ha k hk).ne'),
          ENNReal.top_div_of_ne_top (by finiteness)]
    rw [hsum2_top, ENNReal.mul_top (mul_ne_zero two_ne_zero hsum1_pos.ne')]; exact le_top
  push Not at hinf
  have htri := edist_le_sum_Ico (U := U) hmn
  have hsum_fin : (∑ k ∈ Finset.Ico m n, edist (U k) (U (k + 1))) ≠ ⊤ := ENNReal.sum_ne_top.2 hinf
  have h1_fin : ∀ k ∈ Finset.Ico m n, (τ : ℝ≥0∞) / a (k + 1) ≠ ⊤ := fun k hk ↦
    ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.coe_ne_zero.2 (ha k hk).ne')
  have h2_fin : ∀ k ∈ Finset.Ico m n,
      (a (k + 1) : ℝ≥0∞) * edist (U k) (U (k + 1)) ^ 2 / (2 * τ) ≠ ⊤ := fun k hk ↦
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top (hinf k hk)))
      (by simp [hτ.ne'])
  rw [← ENNReal.toReal_le_toReal (ENNReal.pow_ne_top (ne_top_of_le_ne_top hsum_fin htri))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.sum_ne_top.2 h1_fin))
        (ENNReal.sum_ne_top.2 h2_fin)),
    ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum h1_fin, ENNReal.toReal_sum h2_fin]
  have htri_real : (edist (U m) (U n)).toReal ≤
      ∑ k ∈ Finset.Ico m n, (edist (U k) (U (k + 1))).toReal :=
    (ENNReal.toReal_sum hinf).symm ▸ ENNReal.toReal_mono hsum_fin htri
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico m n)
    (fun k ↦ Real.sqrt ((τ : ℝ) / (a (k + 1) : ℝ)))
    (fun k ↦ Real.sqrt ((a (k + 1) : ℝ) / (τ : ℝ)) * (edist (U k) (U (k + 1))).toReal)
  have hlhs : ∑ k ∈ Finset.Ico m n, Real.sqrt ((τ : ℝ) / (a (k + 1) : ℝ)) *
      (Real.sqrt ((a (k + 1) : ℝ) / (τ : ℝ)) * (edist (U k) (U (k + 1))).toReal) =
      ∑ k ∈ Finset.Ico m n, (edist (U k) (U (k + 1))).toReal :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hak : (0 : ℝ) < a (k + 1) := NNReal.coe_pos.2 (ha k hk)
      rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
        show (τ : ℝ) / a (k + 1) * ((a (k + 1) : ℝ) / τ) = 1 by field_simp [hτ'.ne', hak.ne'],
        Real.sqrt_one, one_mul]
  have hrhs1 : ∑ k ∈ Finset.Ico m n, Real.sqrt ((τ : ℝ) / (a (k + 1) : ℝ)) ^ 2 =
      ∑ k ∈ Finset.Ico m n, ((τ : ℝ≥0∞) / a (k + 1)).toReal :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hak : (0 : ℝ) < a (k + 1) := NNReal.coe_pos.2 (ha k hk)
      rw [Real.sq_sqrt (by positivity), ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hrhs2 : ∑ k ∈ Finset.Ico m n,
      (Real.sqrt ((a (k + 1) : ℝ) / (τ : ℝ)) * (edist (U k) (U (k + 1))).toReal) ^ 2 =
      2 * ∑ k ∈ Finset.Ico m n,
        ((a (k + 1) : ℝ≥0∞) * edist (U k) (U (k + 1)) ^ 2 / (2 * τ)).toReal := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hak : (0 : ℝ) < a (k + 1) := NNReal.coe_pos.2 (ha k hk)
    rw [mul_pow, Real.sq_sqrt (by positivity), ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal,
      ENNReal.toReal_ofNat]; field_simp [hτ'.ne']
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg htri_real 2).trans (by linarith)

/-- **Multi-step weighted Cauchy–Schwarz distance estimate** for a perturbed discrete orbit
`U (k + 1) ∈ J_{τ / a (k + 1)}(U k)`: for `m ≤ n` with `φ (U m) ≠ ⊤` and `φ (U n) ≠ ⊥`,
`d(U m, U n)² ≤ 2 * (∑_{k=m}^{n-1} τ / a (k + 1)) * (φ (U m) - φ (U n))⁺`. -/
theorem edist_sq_le_mul_sum_inv_of_perturbed_orbit (hτ : 0 < τ) {m n : ℕ}
    (ha : ∀ k ∈ Finset.Ico m n, 0 < a (k + 1))
    (hU : ∀ k ∈ Finset.Ico m n, U (k + 1) ∈ moreauYosidaResolvent φ (τ / a (k + 1)) (U k))
    (hmn : m ≤ n) (hm : φ (U m) ≠ ⊤) (hn : φ (U n) ≠ ⊥) :
    edist (U m) (U n) ^ 2 ≤
      2 * (∑ k ∈ Finset.Ico m n, (τ : ℝ≥0∞) / a (k + 1)) * (φ (U m) - φ (U n)).toENNReal := by
  have henergy : φ (U n) + ((∑ k ∈ Finset.Ico m n,
      (a (k + 1) : ℝ≥0∞) * edist (U k) (U (k + 1)) ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) ≤ φ (U m) := by
    clear hm
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ihn =>
      have hk : n ∈ Finset.Ico m (n + 1) := Finset.mem_Ico.2 ⟨hmn, Nat.lt_succ_self n⟩
      have hsub : ∀ k ∈ Finset.Ico m n, k ∈ Finset.Ico m (n + 1) := fun _ h ↦
        Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 h).1, Nat.lt_succ_of_lt (Finset.mem_Ico.1 h).2⟩
      rw [Finset.sum_Ico_succ_top hmn, EReal.coe_ennreal_add, ← add_assoc, add_right_comm]
      exact (add_le_add_left (apply_add_weighted_penalty_le (ha n hk) hτ (hU n hk)) _).trans <|
        ihn (fun k h ↦ ha k (hsub k h)) (fun k h ↦ hU k (hsub k h))
          (ne_bot_of_le_ne_bot hn (apply_le_of_mem_moreauYosidaResolvent (hU n hk)))
  set S : ℝ≥0∞ := ∑ k ∈ Finset.Ico m n, (a (k + 1) : ℝ≥0∞) * edist (U k) (U (k + 1)) ^ 2 / (2 * τ)
  have hS_fin : S ≠ ⊤ := fun htop ↦ hm <| top_le_iff.1 <| by
    simpa [htop, EReal.add_top_of_ne_bot hn] using henergy
  have hm_bot : φ (U m) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨hn, EReal.coe_ennreal_ne_bot _⟩) henergy
  have hn_top : φ (U n) ≠ ⊤ :=
    ne_top_of_le_ne_top hm ((le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans henergy)
  have hS_le : S ≤ (φ (U m) - φ (U n)).toENNReal := by
    lift φ (U m) to ℝ using ⟨hm, hm_bot⟩ with rm; lift φ (U n) to ℝ using ⟨hn_top, hn⟩ with rn
    rw [← EReal.coe_ennreal_toReal hS_fin, ← EReal.coe_add, EReal.coe_le_coe_iff] at henergy
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hS_fin]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (edist_sq_le_mul_sum_inv_mul_sum_weighted_penalty hτ ha hmn).trans (by gcongr)

end WeightedDeGiorgi

section WeightedDeGiorgiEMetric

variable {X : Type*} [EMetricSpace X] {φ : X → EReal} {τ : ℝ≥0} {a : ℕ → ℝ≥0}
  {U : ℕ → X} {V : ℕ → ℝ → X}

private theorem descendingSlope_deGiorgiInterpolant_le_at (hτ : 0 < τ) {t : ℝ} (ht : 0 < t)
    (ha : 0 < a (⌈t / (τ : ℝ)⌉₊ - 1 + 1))
    (hV : ∀ δ ∈ Ioc 0 (τ : ℝ), V (⌈t / (τ : ℝ)⌉₊ - 1) δ ∈
      moreauYosidaResolvent φ (δ.toNNReal / a (⌈t / (τ : ℝ)⌉₊ - 1 + 1)) (U (⌈t / (τ : ℝ)⌉₊ - 1))) :
    descendingSlope φ (deGiorgiInterpolant τ V t) ≤ weightedDeGiorgiSlope τ a U V t := by
  have hmem := mem_Ioc_ceil_sub_one hτ ht
  have hδ : t - (⌈t / (τ : ℝ)⌉₊ - 1 : ℕ) * (τ : ℝ) ∈ Ioc 0 (τ : ℝ) :=
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [deGiorgiInterpolant_of_mem_Ioc hτ hmem, weightedDeGiorgiSlope_of_mem_Ioc hτ hmem]
  exact descendingSlope_le_mul_edist_div_of_mem_moreauYosidaResolvent_div ha
    (Real.toNNReal_pos.2 hδ.1) (hV _ hδ)

/-- Along a perturbed variational selection `V n δ ∈ J_{δ / a (n + 1)}(U n)`, the descending slope
at the De Giorgi interpolant is bounded pointwise for `t > 0` by `weightedDeGiorgiSlope`. -/
theorem descendingSlope_deGiorgiInterpolant_le_weightedDeGiorgiSlope (hτ : 0 < τ)
    (ha : ∀ n, 0 < a (n + 1))
    (hV : ∀ n, ∀ δ ∈ Ioc 0 (τ : ℝ),
      V n δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a (n + 1)) (U n))
    {t : ℝ} (ht : 0 < t) :
    descendingSlope φ (deGiorgiInterpolant τ V t) ≤ weightedDeGiorgiSlope τ a U V t :=
  descendingSlope_deGiorgiInterpolant_le_at hτ ht (ha _) (hV _)

/-- **Multi-step weighted discrete energy-dissipation inequality with the descending slope** along
the De Giorgi variational interpolant. -/
theorem weighted_discrete_energy_lintegral_descendingSlope_le (hτ : 0 < τ) {N : ℕ}
    (ha : ∀ n < N, 0 < a (n + 1))
    (hU : ∀ n < N, U (n + 1) ∈ moreauYosidaResolvent φ (τ / a (n + 1)) (U n))
    (hV : ∀ n < N, ∀ δ ∈ Ioc 0 (τ : ℝ),
      V n δ ∈ moreauYosidaResolvent φ (δ.toNNReal / a (n + 1)) (U n)) :
    φ (U N) +
      ((∫⁻ t in Ioc 0 (N * τ : ℝ),
        (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞) * discreteMetricSpeed τ U t ^ 2 : ℝ≥0∞) / 2 : ℝ≥0∞) +
      ((∫⁻ t in Ioc 0 (N * τ : ℝ),
        (a ⌈t / (τ : ℝ)⌉₊ : ℝ≥0∞)⁻¹ *
          descendingSlope φ (deGiorgiInterpolant τ V t) ^ 2 : ℝ≥0∞) / 2 : ℝ≥0∞) ≤
      φ (U 0) := by
  refine (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.2 <| ENNReal.div_le_div_right
    (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_) 2) _).trans
    (weighted_discrete_energy_lintegral_le hτ ha hU hV)
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hnN : ⌈t / (τ : ℝ)⌉₊ - 1 < N := by
    have h1 := Nat.one_le_ceil_iff.2 (div_pos ht.1 hτ')
    have h2 : ⌈t / (τ : ℝ)⌉₊ ≤ N := Nat.ceil_le.2 ((div_le_iff₀ hτ').2 ht.2)
    omega
  have hslope := descendingSlope_deGiorgiInterpolant_le_at hτ ht.1 (ha _ hnN) (hV _ hnN)
  gcongr

end WeightedDeGiorgiEMetric

end TauCeti
