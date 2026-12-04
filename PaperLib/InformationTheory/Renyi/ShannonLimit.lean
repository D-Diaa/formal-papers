module

public import PaperLib.InformationTheory.Renyi.EntropyPower

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Order-One Shannon Limit of Euclidean Differential Rényi Entropy

This module defines the extended-real Euclidean Shannon differential entropy
`PaperLib.InformationTheory.shannonDiffEntropyEReal` via Boltzmann internal energy against Lebesgue
measure, establishes finiteness criteria
(`PaperLib.InformationTheory.shannonDiffEntropyEReal_ne_top_of_integrable_rpow` and
`PaperLib.InformationTheory.shannonDiffEntropyEReal_ne_bot_of_integrable_rpow`) under subcritical
and supercritical $L^s$ integrability, and proves both left-hand ($s \uparrow 1$) and right-hand
($s \downarrow 1$) convergence of Euclidean differential Rényi entropy to Shannon differential
entropy in both `EReal` (`extendedDiffRenyiEntropy`) and `ℝ` (`renyiDiffEntropy`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.shannonDiffEntropyEReal`: extended-real Euclidean Shannon
  differential entropy `h₁(f) ∈ [-∞, +∞]` (`EReal`) defined as the negated Boltzmann internal
  energy of `volume.withDensity (ENNReal.ofReal ∘ f)` against Lebesgue `volume`.

## Main results

* `PaperLib.InformationTheory.shannonDiffEntropyEReal_eq_extendedDiffRenyiEntropy_one`,
  `PaperLib.InformationTheory.shannonDiffEntropyEReal_eq_coe_of_integrable`,
  `PaperLib.InformationTheory.shannonDiffEntropyEReal_max_zero`,
  `PaperLib.InformationTheory.shannonDiffEntropyEReal_congr_ae`:
  bridges between `shannonDiffEntropyEReal`, `extendedDiffRenyiEntropy 1`, and
  `shannonDiffEntropy`, together with positive-part and a.e. invariance.
* `PaperLib.InformationTheory.shannonDiffEntropyEReal_ne_top_of_integrable_rpow`,
  `PaperLib.InformationTheory.shannonDiffEntropyEReal_ne_bot_of_integrable_rpow`:
  exclusion of $+\infty$ and $-\infty$ from subcritical ($s_0 < 1$) and supercritical ($s_1 > 1$)
  moment integrability.
* `PaperLib.InformationTheory.tendsto_extendedDiffRenyiEntropy_ofReal_nhdsLT_one`,
  `PaperLib.InformationTheory.tendsto_extendedDiffRenyiEntropy_ofReal_nhdsGT_one`:
  unconditional extended-real convergence $h_s(f) \to h_1(f)$ as $s \to 1^-$ and $s \to 1^+$.
* `PaperLib.InformationTheory.tendsto_renyiDiffEntropy_nhdsWithin_one_left`,
  `PaperLib.InformationTheory.tendsto_renyiDiffEntropy_nhdsWithin_one_right`:
  real-valued convergence `renyiDiffEntropy s f → shannonDiffEntropy f` along `𝓝[<] 1` and
  `𝓝[>] 1`.

## References

* A. Rényi, *On Measures of Entropy and Information*, Proc. Fourth Berkeley Symp. Math. Statist.
  Probab., Vol. 1 (1961), 547–561.
* S. G. Bobkov and G. P. Chistyakov, *Entropy Power Inequality for the Rényi Entropy*, IEEE Trans.
  Inform. Theory (2014), doi:10.1109/tit.2014.2383379.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology
open _root_.InformationTheory

namespace PaperLib.InformationTheory

section ShannonEReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Extended-real Euclidean Shannon differential entropy $h_1(f) \in [-\infty, +\infty]$ (`EReal`)
defined as the negated Boltzmann internal energy of `volume.withDensity (ENNReal.ofReal ∘ f)`
against Lebesgue `volume`. -/
@[expose] noncomputable def shannonDiffEntropyEReal (f : E → ℝ) : EReal :=
  -TauCeti.boltzmannEntropy volume (volume.withDensity fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `shannonDiffEntropyEReal`. -/
theorem shannonDiffEntropyEReal_def (f : E → ℝ) :
    shannonDiffEntropyEReal f =
      -TauCeti.boltzmannEntropy volume (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := rfl

/-- `shannonDiffEntropyEReal f` coincides with `extendedDiffRenyiEntropy 1 f`. -/
theorem shannonDiffEntropyEReal_eq_extendedDiffRenyiEntropy_one (f : E → ℝ) :
    shannonDiffEntropyEReal f = extendedDiffRenyiEntropy 1 f :=
  (extendedDiffRenyiEntropy_one f).symm

/-- When `f ≥ 0` a.e., `f` is a.e.-measurable, and `f * log f` is Lebesgue integrable,
`shannonDiffEntropyEReal f` agrees with the real-valued `shannonDiffEntropy f`. -/
theorem shannonDiffEntropyEReal_eq_coe_of_integrable {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f)
    (hfm : AEMeasurable f volume)
    (hint : Integrable (fun x : E ↦ f x * Real.log (f x)) volume) :
    shannonDiffEntropyEReal f = ((shannonDiffEntropy f : ℝ) : EReal) :=
  (extendedDiffRenyiEntropy_one f).symm.trans
    (extendedDiffRenyiEntropy_one_of_integrable hf0 hfm hint)

/-- `shannonDiffEntropyEReal` depends on `f` only through its positive part `max (f x) 0`. -/
@[simp] theorem shannonDiffEntropyEReal_max_zero (f : E → ℝ) :
    shannonDiffEntropyEReal (fun x ↦ max (f x) 0) = shannonDiffEntropyEReal f := by
  rw [shannonDiffEntropyEReal_eq_extendedDiffRenyiEntropy_one,
    shannonDiffEntropyEReal_eq_extendedDiffRenyiEntropy_one, extendedDiffRenyiEntropy_max_zero]

/-- Almost-everywhere equal functions have identical `shannonDiffEntropyEReal`. -/
theorem shannonDiffEntropyEReal_congr_ae {f g : E → ℝ} (hfg : f =ᵐ[volume] g) :
    shannonDiffEntropyEReal f = shannonDiffEntropyEReal g := by
  rw [shannonDiffEntropyEReal_eq_extendedDiffRenyiEntropy_one,
    shannonDiffEntropyEReal_eq_extendedDiffRenyiEntropy_one,
    extendedDiffRenyiEntropy_congr_ae 1 hfg]

end ShannonEReal

section SecantHelpers

private noncomputable def secantEntropy (α t : ℝ) : ℝ := (t ^ α - t) / (α - 1)

private lemma secantEntropy_mono {t α β : ℝ} (ht : 0 ≤ t) (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hβ₁ : β ≠ 1) (hαβ : α ≤ β) : secantEntropy α t ≤ secantEntropy β t := by
  have hβ₀ := hα₀.trans_le hαβ
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [secantEntropy, Real.zero_rpow hα₀.ne', Real.zero_rpow hβ₀.ne']
  · have hconv : ConvexOn ℝ univ (fun u : ℝ ↦ t ^ u) := by
      rw [show (fun u : ℝ ↦ t ^ u) = Real.exp ∘ (LinearMap.mulRight ℝ (Real.log t)) by
        ext u; simp [Real.rpow_def_of_pos ht_pos, mul_comm]]
      exact convexOn_exp.comp_linearMap _
    have hsec := hconv.secant_mono (mem_univ 1) (mem_univ α) (mem_univ β) hα₁ hβ₁ hαβ
    simpa [secantEntropy, Real.rpow_one] using hsec

private lemma tendsto_secantEntropy {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun α ↦ secantEntropy α t) (𝓝[≠] 1) (𝓝 (t * Real.log t)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with α hα
    simp [secantEntropy, Real.zero_rpow (mem_Ioi.1 hα).ne']
  · have hderiv : HasDerivAt (fun α : ℝ ↦ t ^ α) (t * Real.log t) 1 := by
      rw [show (fun α : ℝ ↦ t ^ α) = fun α ↦ Real.exp (α * Real.log t) by
        ext α; rw [Real.rpow_def_of_pos ht_pos, mul_comm]]
      have h1 : HasDerivAt (fun α : ℝ ↦ α * Real.log t) (Real.log t) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const (Real.log t)
      convert h1.exp using 1; rw [one_mul, Real.exp_log ht_pos]
    exact hderiv.tendsto_slope.congr'
      (Eventually.of_forall fun α ↦ by simp [secantEntropy, slope_def_field])

private lemma secantEntropy_le_mul_log {t α : ℝ} (ht : 0 ≤ t) (hα₀ : 0 < α) (hα₁ : α < 1) :
    secantEntropy α t ≤ t * Real.log t := by
  refine ge_of_tendsto ((tendsto_secantEntropy ht).mono_left (nhdsLT_le_nhdsNE 1)) ?_
  filter_upwards [Ioo_mem_nhdsLT hα₁] with β ⟨hαβ, hβ₁⟩
  exact secantEntropy_mono ht hα₀ hα₁.ne hβ₁.ne hαβ.le

private lemma mul_log_le_secantEntropy {t α : ℝ} (ht : 0 ≤ t) (hα₁ : 1 < α) :
    t * Real.log t ≤ secantEntropy α t := by
  refine le_of_tendsto ((tendsto_secantEntropy ht).mono_left (nhdsGT_le_nhdsNE 1)) ?_
  filter_upwards [Ioo_mem_nhdsGT hα₁] with β ⟨hβ₁, hβα⟩
  exact secantEntropy_mono ht (zero_lt_one.trans hβ₁) hβ₁.ne' hα₁.ne' hβα.le

private lemma rpow_le_rpow_add_self {y s₀ s : ℝ} (hy : 0 ≤ y) (hs₀ : 0 < s₀) (h1 : s₀ ≤ s)
    (h2 : s ≤ 1) : y ^ s ≤ y ^ s₀ + y := by
  rcases le_total y 1 with hy1 | hy1
  · exact (Real.rpow_le_rpow_of_exponent_ge' hy hy1 hs₀.le h1).trans (le_add_of_nonneg_right hy)
  · exact ((Real.rpow_le_rpow_of_exponent_le hy1 h2).trans_eq (Real.rpow_one y)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hy _))

private lemma rpow_le_self_add_rpow {y s s₁ : ℝ} (hy : 0 ≤ y) (h1 : 1 ≤ s) (h2 : s ≤ s₁) :
    y ^ s ≤ y + y ^ s₁ := by
  rcases le_total y 1 with hy1 | hy1
  · exact ((Real.rpow_le_rpow_of_exponent_ge' hy hy1 zero_le_one h1).trans_eq
      (Real.rpow_one y)).trans (le_add_of_nonneg_right (Real.rpow_nonneg hy _))
  · exact (Real.rpow_le_rpow_of_exponent_le hy1 h2).trans (le_add_of_nonneg_left hy)

private noncomputable def logSlope (z : ℝ) : ℝ :=
  if z = 1 then 1 else Real.log z / (z - 1)

private lemma mul_logSlope_sub_one {z : ℝ} : logSlope z * (z - 1) = Real.log z := by
  by_cases h1 : z = 1
  · simp [logSlope, h1]
  · simp [logSlope, h1, div_mul_cancel₀ _ (sub_ne_zero.2 h1)]

private lemma tendsto_logSlope_one : Tendsto logSlope (𝓝 1) (𝓝 1) := by
  have hcompl : (Set.univ : Set ℝ) = ({1} : Set ℝ) ∪ ({1} : Set ℝ)ᶜ := by ext x; simp
  conv_lhs => rw [nhds_eq_nhdsWithin_sup_nhdsWithin 1 hcompl, nhdsWithin_singleton]
  refine tendsto_sup.2 ⟨?_, ?_⟩
  · have h1 : logSlope 1 = 1 := by simp [logSlope]
    simpa only [h1] using tendsto_pure_nhds logSlope 1
  · have hlim := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
    rw [inv_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : z ≠ 1 := mem_compl_singleton_iff.1 hz
    simp [logSlope, hz1, slope_def_field]

end SecantHelpers

section FinitenessAndLimits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma integrable_of_integral_eq_one {f : E → ℝ} (hf1 : ∫ x, f x = 1) :
    Integrable f volume := by
  by_contra h
  rw [integral_undef h] at hf1
  exact zero_ne_one hf1

private lemma integrable_secantEntropy {f : E → ℝ} (hf_int : Integrable f volume) {s : ℝ}
    (hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume) :
    Integrable (fun x : E ↦ secantEntropy s (f x)) volume := by
  simpa [secantEntropy] using (hs_int.sub hf_int).div_const (s - 1)

private lemma lintegral_ofReal_le_of_integrable {g : E → ℝ} (hg : Integrable g volume) :
    ∫⁻ x : E, ENNReal.ofReal (g x) ≠ ∞ :=
  ((lintegral_mono fun x ↦ Real.ofReal_le_eNorm (g x)).trans_lt hg.2).ne

private lemma boltzmannEntropy_withDensity_ofReal {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) :
    TauCeti.boltzmannEntropy volume (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      TauCeti.potentialEnergy (fun x : E ↦ f x * Real.log (f x)) volume := by
  have hcoe : (fun x : E ↦ ENNReal.ofReal (f x)) = fun x ↦ ((f x).toNNReal : ℝ≥0∞) := rfl
  rw [hcoe, TauCeti.boltzmannEntropy_withDensity hfm.real_toNNReal]
  refine TauCeti.potentialEnergy_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.coe_toNNReal (f x) (hf0 x)]

/-- If `f ≥ 0` is a.e.-measurable with unit integral and `f ^ s₀` is integrable for some
`s₀ ∈ (0, 1)`, then `shannonDiffEntropyEReal f ≠ ⊤`. -/
theorem shannonDiffEntropyEReal_ne_top_of_integrable_rpow {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf1 : ∫ x, f x = 1) {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_lt : s₀ < 1) (hs₀_int : Integrable (fun x : E ↦ (f x) ^ s₀) volume) :
    shannonDiffEntropyEReal f ≠ ⊤ := by
  rw [shannonDiffEntropyEReal_def, boltzmannEntropy_withDensity_ofReal hf0 hfm, ne_eq,
    EReal.neg_eq_top_iff, TauCeti.potentialEnergy_eq_bot_iff, not_and]
  intro _
  have hsec_int : Integrable (fun x : E ↦ -secantEntropy s₀ (f x)) volume :=
    (integrable_secantEntropy (integrable_of_integral_eq_one hf1) hs₀_int).neg
  have hle : ∫⁻ x : E, ENNReal.ofReal (-(f x * Real.log (f x))) ≤
      ∫⁻ x : E, ENNReal.ofReal (-secantEntropy s₀ (f x)) :=
    lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (neg_le_neg (secantEntropy_le_mul_log (hf0 x) hs₀_pos hs₀_lt))
  exact (hle.trans_lt (lt_top_iff_ne_top.2 (lintegral_ofReal_le_of_integrable hsec_int))).ne

/-- If `f ≥ 0` is a.e.-measurable with unit integral and `f ^ s₁` is integrable for some
`s₁ > 1`, then `shannonDiffEntropyEReal f ≠ ⊥`. -/
theorem shannonDiffEntropyEReal_ne_bot_of_integrable_rpow {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf1 : ∫ x, f x = 1) {s₁ : ℝ} (hs₁ : 1 < s₁)
    (hs₁_int : Integrable (fun x : E ↦ (f x) ^ s₁) volume) :
    shannonDiffEntropyEReal f ≠ ⊥ := by
  rw [shannonDiffEntropyEReal_def, boltzmannEntropy_withDensity_ofReal hf0 hfm, ne_eq,
    EReal.neg_eq_bot_iff, TauCeti.potentialEnergy_eq_top_iff]
  have hsec_int : Integrable (fun x : E ↦ secantEntropy s₁ (f x)) volume :=
    integrable_secantEntropy (integrable_of_integral_eq_one hf1) hs₁_int
  have hle : ∫⁻ x : E, ENNReal.ofReal (f x * Real.log (f x)) ≤
      ∫⁻ x : E, ENNReal.ofReal (secantEntropy s₁ (f x)) :=
    lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (mul_log_le_secantEntropy (hf0 x) hs₁)
  exact (hle.trans_lt (lt_top_iff_ne_top.2 (lintegral_ofReal_le_of_integrable hsec_int))).ne

private lemma integral_rpow_pos {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1)
    {s : ℝ} (hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume) :
    0 < ∫ x : E, (f x) ^ s := by
  have hnn : 0 ≤ ∫ x : E, (f x) ^ s := integral_nonneg fun x ↦ Real.rpow_nonneg (hf0 x) s
  refine hnn.lt_of_ne' fun h0 ↦ ?_
  have hae : (fun x : E ↦ (f x) ^ s) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hf0 x) s) hs_int).mp h0
  have hf_ae : f =ᵐ[volume] fun _ : E ↦ (0 : ℝ) := hae.mono fun x hx ↦ by
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hf0 x) (Ne.symm hne)) s).ne' hx
  have h01 : (1 : ℝ) = 0 := by rw [← hf1, integral_congr_ae hf_ae, integral_zero]
  exact one_ne_zero h01

private lemma renyiDiffEntropy_eq_neg_logSlope_mul_secant {f : E → ℝ}
    (hf1 : ∫ x, f x = 1) {s : ℝ} (hs1 : s ≠ 1)
    (hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume) :
    renyiDiffEntropy s f = -logSlope (∫ x, (f x) ^ s) * ∫ x, secantEntropy s (f x) := by
  have hf_int : Integrable f volume := integrable_of_integral_eq_one hf1
  set Z : ℝ := ∫ x, (f x) ^ s
  have hsec_eq : (∫ x, secantEntropy s (f x)) = (Z - 1) / (s - 1) := by
    simp only [secantEntropy]
    rw [integral_div, integral_sub hs_int hf_int, hf1]
  rw [renyiDiffEntropy_of_ne_one hs1, hsec_eq, ← mul_logSlope_sub_one (z := Z)]
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have h1s_sub : 1 - s ≠ 0 := sub_ne_zero.2 hs1.symm
  field_simp [hs_sub, h1s_sub]; ring

private lemma tendsto_rpow_nhds_one {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun s : ℝ ↦ y ^ s) (𝓝 1) (𝓝 y) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    simp [Real.zero_rpow (mem_Ioi.1 hs).ne']
  · simpa only [Real.rpow_one] using
      ((continuousAt_const_rpow hy_pos.ne').tendsto : Tendsto (fun s : ℝ ↦ y ^ s) (𝓝 1)
        (𝓝 (y ^ (1 : ℝ))))

private lemma tendsto_integral_rpow_left {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf1 : ∫ x, f x = 1) {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_lt : s₀ < 1) (hs₀_int : Integrable (fun x : E ↦ (f x) ^ s₀) volume) :
    Tendsto (fun s : ℝ ↦ ∫ x, (f x) ^ s) (𝓝[<] 1) (𝓝 1) := by
  have hf_int : Integrable f volume := integrable_of_integral_eq_one hf1
  have h_int1 : (∫ x : E, (f x) ^ (1 : ℝ)) = 1 := by simpa using hf1
  have hlim : Tendsto (fun s : ℝ ↦ ∫ x, (f x) ^ s) (𝓝[<] 1) (𝓝 (∫ x : E, (f x) ^ (1 : ℝ))) := by
    refine @tendsto_integral_filter_of_dominated_convergence E ℝ _ _ _ volume ℝ (𝓝[<] 1) _
      (fun s x ↦ (f x) ^ s) (fun x ↦ (f x) ^ (1 : ℝ)) (fun x ↦ (f x) ^ s₀ + f x)
      (Eventually.of_forall fun s ↦ (hfm.pow_const s).aestronglyMeasurable) ?_
      (hs₀_int.add hf_int) ?_
    · filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s ⟨hs₀s, hs1⟩
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) s)]
      exact rpow_le_rpow_add_self (hf0 x) hs₀_pos hs₀s.le hs1.le
    · exact Eventually.of_forall fun x ↦ by
        simpa [Real.rpow_one] using (tendsto_rpow_nhds_one (hf0 x)).mono_left nhdsWithin_le_nhds
  convert hlim using 2; exact h_int1.symm

private lemma tendsto_integral_rpow_right {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf1 : ∫ x, f x = 1) {s₁ : ℝ} (hs₁ : 1 < s₁)
    (hs₁_int : Integrable (fun x : E ↦ (f x) ^ s₁) volume) :
    Tendsto (fun s : ℝ ↦ ∫ x, (f x) ^ s) (𝓝[>] 1) (𝓝 1) := by
  have hf_int : Integrable f volume := integrable_of_integral_eq_one hf1
  have h_int1 : (∫ x : E, (f x) ^ (1 : ℝ)) = 1 := by simpa using hf1
  have hlim : Tendsto (fun s : ℝ ↦ ∫ x, (f x) ^ s) (𝓝[>] 1) (𝓝 (∫ x : E, (f x) ^ (1 : ℝ))) := by
    refine @tendsto_integral_filter_of_dominated_convergence E ℝ _ _ _ volume ℝ (𝓝[>] 1) _
      (fun s x ↦ (f x) ^ s) (fun x ↦ (f x) ^ (1 : ℝ)) (fun x ↦ f x + (f x) ^ s₁)
      (Eventually.of_forall fun s ↦ (hfm.pow_const s).aestronglyMeasurable) ?_
      (hf_int.add hs₁_int) ?_
    · filter_upwards [Ioo_mem_nhdsGT hs₁] with s ⟨hs1, hss₁⟩
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) s)]
      exact rpow_le_self_add_rpow (hf0 x) hs1.le hss₁.le
    · exact Eventually.of_forall fun x ↦ by
        simpa [Real.rpow_one] using (tendsto_rpow_nhds_one (hf0 x)).mono_left nhdsWithin_le_nhds
  convert hlim using 2; exact h_int1.symm

private lemma integrable_rpow_of_mem_Icc_left {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf_int : Integrable f volume) {s₀ s : ℝ} (hs₀ : 0 < s₀)
    (h1 : s₀ ≤ s) (h2 : s ≤ 1) (hs₀_int : Integrable (fun x : E ↦ (f x) ^ s₀) volume) :
    Integrable (fun x : E ↦ (f x) ^ s) volume :=
  (hs₀_int.add hf_int).mono' (hfm.pow_const s).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) s)]
      exact rpow_le_rpow_add_self (hf0 x) hs₀ h1 h2)

private lemma integrable_rpow_of_mem_Icc_right {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf_int : Integrable f volume) {s s₁ : ℝ} (h1 : 1 ≤ s)
    (h2 : s ≤ s₁) (hs₁_int : Integrable (fun x : E ↦ (f x) ^ s₁) volume) :
    Integrable (fun x : E ↦ (f x) ^ s) volume :=
  (hf_int.add hs₁_int).mono' (hfm.pow_const s).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) s)]
      exact rpow_le_self_add_rpow (hf0 x) h1 h2)

/-- Left-hand Shannon limit of Euclidean differential Rényi entropy in `ℝ`: if `f ≥ 0` is
a.e.-measurable with unit integral, `f ^ s₀` is integrable for some `s₀ ∈ (0, 1)`, and
`f * log f` is integrable, then `renyiDiffEntropy s f → shannonDiffEntropy f` as `s → 1⁻`. -/
theorem tendsto_renyiDiffEntropy_nhdsWithin_one_left {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf1 : ∫ x, f x = 1) {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_lt : s₀ < 1) (hs₀_int : Integrable (fun x : E ↦ (f x) ^ s₀) volume)
    (hint : Integrable (fun x : E ↦ f x * Real.log (f x)) volume) :
    Tendsto (fun s : ℝ ↦ renyiDiffEntropy s f) (𝓝[<] 1) (𝓝 (shannonDiffEntropy f)) := by
  have hf_int : Integrable f volume := integrable_of_integral_eq_one hf1
  have hsec₀_int : Integrable (fun x : E ↦ secantEntropy s₀ (f x)) volume :=
    integrable_secantEntropy hf_int hs₀_int
  have hZ : Tendsto (fun s : ℝ ↦ -logSlope (∫ x, (f x) ^ s)) (𝓝[<] 1) (𝓝 (-1)) :=
    (tendsto_logSlope_one.comp
      (tendsto_integral_rpow_left hf0 hfm hf1 hs₀_pos hs₀_lt hs₀_int)).neg
  have hI : Tendsto (fun s : ℝ ↦ ∫ x, secantEntropy s (f x)) (𝓝[<] 1)
      (𝓝 (∫ x, f x * Real.log (f x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖secantEntropy s₀ (f x)‖ + ‖f x * Real.log (f x)‖)
      (Eventually.of_forall fun s ↦
        (((hfm.pow_const s).sub hfm).div_const (s - 1)).aestronglyMeasurable) ?_
      (hsec₀_int.norm.add hint.norm) ?_
    · filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s ⟨hs₀s, hs1⟩
      refine Eventually.of_forall fun x ↦ ?_
      have hlo : secantEntropy s₀ (f x) ≤ secantEntropy s (f x) :=
        secantEntropy_mono (hf0 x) hs₀_pos hs₀_lt.ne hs1.ne hs₀s.le
      have hhi : secantEntropy s (f x) ≤ f x * Real.log (f x) :=
        secantEntropy_le_mul_log (hf0 x) (hs₀_pos.trans hs₀s) hs1
      simp_rw [Real.norm_eq_abs]; rw [abs_le]
      constructor <;> linarith [neg_abs_le (secantEntropy s₀ (f x)),
        le_abs_self (f x * Real.log (f x)), abs_nonneg (f x * Real.log (f x)),
        abs_nonneg (secantEntropy s₀ (f x))]
    · exact Eventually.of_forall fun x ↦
        (tendsto_secantEntropy (hf0 x)).mono_left (nhdsLT_le_nhdsNE 1)
  have hprod : Tendsto (fun s : ℝ ↦ -logSlope (∫ x, (f x) ^ s) * ∫ x, secantEntropy s (f x))
      (𝓝[<] 1) (𝓝 (-1 * ∫ x, f x * Real.log (f x))) := hZ.mul hI
  rw [neg_one_mul, ← shannonDiffEntropy_def] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s ⟨hs₀s, hs1⟩
  have hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume :=
    integrable_rpow_of_mem_Icc_left hf0 hfm hf_int hs₀_pos hs₀s.le hs1.le hs₀_int
  exact (renyiDiffEntropy_eq_neg_logSlope_mul_secant hf1 hs1.ne hs_int).symm

/-- Right-hand Shannon limit of Euclidean differential Rényi entropy in `ℝ`: if `f ≥ 0` is
a.e.-measurable with unit integral, `f ^ s₁` is integrable for some `s₁ > 1`, and
`f * log f` is integrable, then `renyiDiffEntropy s f → shannonDiffEntropy f` as `s → 1⁺`. -/
theorem tendsto_renyiDiffEntropy_nhdsWithin_one_right {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf1 : ∫ x, f x = 1) {s₁ : ℝ} (hs₁ : 1 < s₁)
    (hs₁_int : Integrable (fun x : E ↦ (f x) ^ s₁) volume)
    (hint : Integrable (fun x : E ↦ f x * Real.log (f x)) volume) :
    Tendsto (fun s : ℝ ↦ renyiDiffEntropy s f) (𝓝[>] 1) (𝓝 (shannonDiffEntropy f)) := by
  have hf_int : Integrable f volume := integrable_of_integral_eq_one hf1
  have hsec₁_int : Integrable (fun x : E ↦ secantEntropy s₁ (f x)) volume :=
    integrable_secantEntropy hf_int hs₁_int
  have hZ : Tendsto (fun s : ℝ ↦ -logSlope (∫ x, (f x) ^ s)) (𝓝[>] 1) (𝓝 (-1)) :=
    (tendsto_logSlope_one.comp
      (tendsto_integral_rpow_right hf0 hfm hf1 hs₁ hs₁_int)).neg
  have hI : Tendsto (fun s : ℝ ↦ ∫ x, secantEntropy s (f x)) (𝓝[>] 1)
      (𝓝 (∫ x, f x * Real.log (f x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖f x * Real.log (f x)‖ + ‖secantEntropy s₁ (f x)‖)
      (Eventually.of_forall fun s ↦
        (((hfm.pow_const s).sub hfm).div_const (s - 1)).aestronglyMeasurable) ?_
      (hint.norm.add hsec₁_int.norm) ?_
    · filter_upwards [Ioo_mem_nhdsGT hs₁] with s ⟨hs1, hss₁⟩
      refine Eventually.of_forall fun x ↦ ?_
      have hlo : f x * Real.log (f x) ≤ secantEntropy s (f x) :=
        mul_log_le_secantEntropy (hf0 x) hs1
      have hhi : secantEntropy s (f x) ≤ secantEntropy s₁ (f x) :=
        secantEntropy_mono (hf0 x) (zero_lt_one.trans hs1) hs1.ne' hs₁.ne' hss₁.le
      simp_rw [Real.norm_eq_abs]; rw [abs_le]
      constructor <;> linarith [neg_abs_le (f x * Real.log (f x)),
        le_abs_self (secantEntropy s₁ (f x)), abs_nonneg (f x * Real.log (f x)),
        abs_nonneg (secantEntropy s₁ (f x))]
    · exact Eventually.of_forall fun x ↦
        (tendsto_secantEntropy (hf0 x)).mono_left (nhdsGT_le_nhdsNE 1)
  have hprod : Tendsto (fun s : ℝ ↦ -logSlope (∫ x, (f x) ^ s) * ∫ x, secantEntropy s (f x))
      (𝓝[>] 1) (𝓝 (-1 * ∫ x, f x * Real.log (f x))) := hZ.mul hI
  rw [neg_one_mul, ← shannonDiffEntropy_def] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hs₁] with s ⟨hs1, hss₁⟩
  have hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume :=
    integrable_rpow_of_mem_Icc_right hf0 hfm hf_int hs1.le hss₁.le hs₁_int
  exact (renyiDiffEntropy_eq_neg_logSlope_mul_secant hf1 hs1.ne' hs_int).symm

private lemma tendsto_lintegral_ofReal_secant_sub_left {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) {s₀ : ℝ} (hs₀_pos : 0 < s₀) (hs₀_lt : s₀ < 1)
    (hinf : ∫⁻ x : E, ENNReal.ofReal (f x * Real.log (f x) - secantEntropy s₀ (f x)) = ∞) :
    Tendsto (fun s : ℝ ↦
      ∫⁻ x : E, ENNReal.ofReal (secantEntropy s (f x) - secantEntropy s₀ (f x)))
      (𝓝[<] 1) (𝓝 ∞) := by
  let a : ℕ → ℝ := fun n ↦ 1 - (1 - s₀) / ((n : ℝ) + 2)
  have ha_gt : ∀ n, s₀ < a n := fun n ↦ by
    dsimp [a]
    have h1 : (1 - s₀) / ((n : ℝ) + 2) < 1 - s₀ :=
      div_lt_self (sub_pos.2 hs₀_lt) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have ha_lt : ∀ n, a n < 1 := fun n ↦
    sub_lt_self 1 (div_pos (sub_pos.2 hs₀_lt) (by positivity))
  have ha_mono : Monotone a := fun m n hmn ↦
    sub_le_sub_left (div_le_div_of_nonneg_left (sub_pos.2 hs₀_lt).le (by positivity)
      (by gcongr)) 1
  have ha_nhds : Tendsto a atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall ha_lt)
    have hdiv : Tendsto (fun n : ℕ ↦ (1 - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  let F : ℕ → E → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (secantEntropy (a n) (f x) - secantEntropy s₀ (f x))
  have hF_meas : ∀ n, AEMeasurable (F n) volume := fun n ↦ by
    dsimp [F, secantEntropy]; fun_prop
  have hF_mono : Monotone F := fun m n hmn x ↦
    ENNReal.ofReal_le_ofReal (sub_le_sub_right (secantEntropy_mono (hf0 x)
      (hs₀_pos.trans (ha_gt m)) (ha_lt m).ne (ha_lt n).ne (ha_mono hmn)) _)
  have hF_sup : ∀ x : E, (⨆ n, F n x) =
      ENNReal.ofReal (f x * Real.log (f x) - secantEntropy s₀ (f x)) := fun x ↦ by
    refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hF_mono hmn x) ?_
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_secantEntropy (hf0 x)).mono_left (nhdsLT_le_nhdsNE 1)).comp ha_nhds |>.sub_const
        (secantEntropy s₀ (f x)))
  have hsup_eq : (⨆ n, ∫⁻ x : E, F n x) = ∞ := by
    rw [← lintegral_iSup' hF_meas (Eventually.of_forall fun x m n hmn ↦ hF_mono hmn x),
      lintegral_congr hF_sup, hinf]
  refine ENNReal.tendsto_nhds_top fun M ↦ ?_
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (hsup_eq ▸ ENNReal.coe_lt_top)
  filter_upwards [Ioo_mem_nhdsLT (ha_lt n)] with s ⟨hans, hs1⟩
  refine hn.trans_le (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_)
  exact sub_le_sub_right (secantEntropy_mono (hf0 x)
    (hs₀_pos.trans (ha_gt n)) (ha_lt n).ne hs1.ne hans.le) _

private lemma tendsto_lintegral_ofReal_secant_sub_right {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) {s₁ : ℝ} (hs₁ : 1 < s₁)
    (hinf : ∫⁻ x : E, ENNReal.ofReal (secantEntropy s₁ (f x) - f x * Real.log (f x)) = ∞) :
    Tendsto (fun s : ℝ ↦
      ∫⁻ x : E, ENNReal.ofReal (secantEntropy s₁ (f x) - secantEntropy s (f x)))
      (𝓝[>] 1) (𝓝 ∞) := by
  let b : ℕ → ℝ := fun n ↦ 1 + (s₁ - 1) / ((n : ℝ) + 2)
  have hb_gt : ∀ n, 1 < b n := fun n ↦
    lt_add_of_pos_right 1 (div_pos (sub_pos.2 hs₁) (by positivity))
  have hb_anti : Antitone b := fun m n hmn ↦
    add_le_add_right (div_le_div_of_nonneg_left (sub_pos.2 hs₁).le (by positivity)
      (by gcongr)) 1
  have hb_nhds : Tendsto b atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hb_gt)
    have hdiv : Tendsto (fun n : ℕ ↦ (s₁ - 1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
  let K : ℕ → E → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (secantEntropy s₁ (f x) - secantEntropy (b n) (f x))
  have hK_meas : ∀ n, AEMeasurable (K n) volume := fun n ↦ by
    dsimp [K, secantEntropy]; fun_prop
  have hK_mono : Monotone K := fun m n hmn x ↦
    ENNReal.ofReal_le_ofReal (sub_le_sub_left (secantEntropy_mono (hf0 x)
      (zero_lt_one.trans (hb_gt n)) (hb_gt n).ne' (hb_gt m).ne' (hb_anti hmn)) _)
  have hK_sup : ∀ x : E, (⨆ n, K n x) =
      ENNReal.ofReal (secantEntropy s₁ (f x) - f x * Real.log (f x)) := fun x ↦ by
    refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hK_mono hmn x) ?_
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.sub
        (((tendsto_secantEntropy (hf0 x)).mono_left (nhdsGT_le_nhdsNE 1)).comp hb_nhds))
  have hsup_eq : (⨆ n, ∫⁻ x : E, K n x) = ∞ := by
    rw [← lintegral_iSup' hK_meas (Eventually.of_forall fun x m n hmn ↦ hK_mono hmn x),
      lintegral_congr hK_sup, hinf]
  refine ENNReal.tendsto_nhds_top fun M ↦ ?_
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (hsup_eq ▸ ENNReal.coe_lt_top)
  filter_upwards [Ioo_mem_nhdsGT (hb_gt n)] with s ⟨hs1, hsbn⟩
  refine hn.trans_le (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_)
  exact sub_le_sub_left (secantEntropy_mono (hf0 x)
    (zero_lt_one.trans hs1) hs1.ne' (hb_gt n).ne' hsbn.le) _

private lemma integrable_of_nonneg_lintegral_ne_top {g : E → ℝ}
    (hmeas : AEStronglyMeasurable g volume) (hnn : ∀ x, 0 ≤ g x)
    (hne : ∫⁻ x : E, ENNReal.ofReal (g x) ≠ ∞) : Integrable g volume := by
  refine ⟨hmeas, ?_⟩
  change ∫⁻ x : E, ‖g x‖ₑ < ∞
  rw [lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal_abs _).trans (by rw [abs_of_nonneg (hnn x)])]
  exact lt_top_iff_ne_top.2 hne

private lemma lintegral_ofReal_eq_top_of_sub_eq_top {a b : E → ℝ}
    (hma : AEMeasurable a volume) (hb : Integrable b volume)
    (hsub : ∫⁻ x : E, ENNReal.ofReal (a x - b x) = ∞) :
    ∫⁻ x : E, ENNReal.ofReal (a x) = ∞ := by
  by_contra hne_top
  have hm : AEMeasurable (fun x : E ↦ ENNReal.ofReal (a x)) volume := hma.ennreal_ofReal
  have hle : ∫⁻ x : E, ENNReal.ofReal (a x - b x) ≤
      (∫⁻ x : E, ENNReal.ofReal (a x)) + ∫⁻ x : E, ENNReal.ofReal (-b x) := by
    rw [← lintegral_add_left' hm]
    refine lintegral_mono fun x ↦ ?_
    rw [sub_eq_add_neg]
    exact ENNReal.ofReal_add_le
  have hfin : (∫⁻ x : E, ENNReal.ofReal (a x)) + ∫⁻ x : E, ENNReal.ofReal (-b x) < ∞ :=
    ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne_top,
      lt_top_iff_ne_top.2 (lintegral_ofReal_le_of_integrable hb.neg)⟩
  exact (hle.trans_lt hfin).ne hsub

/-- Left-hand Shannon limit of Euclidean differential Rényi entropy in `EReal`:
for any a.e.-measurable `f ≥ 0` with `∫ f = 1` and `Integrable (f ^ s₀)` for some
`s₀ ∈ (0, 1)`, `extendedDiffRenyiEntropy (ENNReal.ofReal s) f → extendedDiffRenyiEntropy 1 f`
along `𝓝[<] 1`. -/
theorem tendsto_extendedDiffRenyiEntropy_ofReal_nhdsLT_one {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf1 : ∫ x, f x = 1) {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_lt : s₀ < 1) (hs₀_int : Integrable (fun x : E ↦ (f x) ^ s₀) volume) :
    Tendsto (fun s : ℝ ↦ extendedDiffRenyiEntropy (ENNReal.ofReal s) f) (𝓝[<] 1)
      (𝓝 (extendedDiffRenyiEntropy 1 f)) := by
  have hf_int : Integrable f volume := integrable_of_integral_eq_one hf1
  have hsec₀_int : Integrable (fun x : E ↦ secantEntropy s₀ (f x)) volume :=
    integrable_secantEntropy hf_int hs₀_int
  -- Step 1: reduce to the real-valued `renyiDiffEntropy s f` on `(s₀, 1)`.
  have hconv : Tendsto (fun s : ℝ ↦ ((renyiDiffEntropy s f : ℝ) : EReal)) (𝓝[<] 1)
      (𝓝 (extendedDiffRenyiEntropy 1 f)) →
      Tendsto (fun s : ℝ ↦ extendedDiffRenyiEntropy (ENNReal.ofReal s) f) (𝓝[<] 1)
        (𝓝 (extendedDiffRenyiEntropy 1 f)) := by
    intro h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s ⟨hs₀s, hs1⟩
    have hs_pos : 0 < s := hs₀_pos.trans hs₀s
    have hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume :=
      integrable_rpow_of_mem_Icc_left hf0 hfm hf_int hs₀_pos hs₀s.le hs1.le hs₀_int
    exact (extendedDiffRenyiEntropy_ofReal_eq_renyiDiffEntropy hs_pos hs1.ne hf0 hs_int
      (integral_rpow_pos hf0 hf1 hs_int)).symm
  refine hconv ?_
  -- Step 2: split on whether `f * log f - secantEntropy s₀ f` is integrable.
  by_cases hdiff : Integrable (fun x : E ↦ f x * Real.log (f x) - secantEntropy s₀ (f x)) volume
  · have hint : Integrable (fun x : E ↦ f x * Real.log (f x)) volume :=
      (hdiff.add hsec₀_int).congr (Eventually.of_forall fun x ↦ sub_add_cancel _ _)
    rw [extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hf0) hfm hint]
    exact EReal.tendsto_coe.2
      (tendsto_renyiDiffEntropy_nhdsWithin_one_left hf0 hfm hf1 hs₀_pos hs₀_lt hs₀_int hint)
  · -- Step 3: in the non-integrable case, monotone convergence drives both sides to `⊥`.
    have hnonneg : ∀ x : E, 0 ≤ f x * Real.log (f x) - secantEntropy s₀ (f x) := fun x ↦
      sub_nonneg.2 (secantEntropy_le_mul_log (hf0 x) hs₀_pos hs₀_lt)
    have hmeas : AEStronglyMeasurable
        (fun x : E ↦ f x * Real.log (f x) - secantEntropy s₀ (f x)) volume :=
      ((hfm.mul hfm.log).sub (((hfm.pow_const s₀).sub hfm).div_const (s₀ - 1))).aestronglyMeasurable
    have hinf_sub :
        ∫⁻ x : E, ENNReal.ofReal (f x * Real.log (f x) - secantEntropy s₀ (f x)) = ∞ := by
      by_contra hne_top
      exact hdiff (integrable_of_nonneg_lintegral_ne_top hmeas hnonneg hne_top)
    have hinf_log : ∫⁻ x : E, ENNReal.ofReal (f x * Real.log (f x)) = ∞ :=
      lintegral_ofReal_eq_top_of_sub_eq_top (hfm.mul hfm.log) hsec₀_int hinf_sub
    have hbot : extendedDiffRenyiEntropy 1 f = ⊥ := by
      rw [extendedDiffRenyiEntropy_one, boltzmannEntropy_withDensity_ofReal hf0 hfm,
        TauCeti.potentialEnergy_eq_top_iff.2 hinf_log]; rfl
    rw [hbot]
    have hG_lim : Tendsto (fun s : ℝ ↦
        ∫⁻ x : E, ENNReal.ofReal (secantEntropy s (f x) - secantEntropy s₀ (f x)))
        (𝓝[<] 1) (𝓝 ∞) :=
      tendsto_lintegral_ofReal_secant_sub_left hf0 hfm hs₀_pos hs₀_lt hinf_sub
    have hI_atTop : Tendsto (fun s : ℝ ↦ ∫ x, secantEntropy s (f x)) (𝓝[<] 1) atTop := by
      refine tendsto_atTop.2 fun b ↦ ?_
      have htop_mem : ENNReal.ofReal (b - ∫ x, secantEntropy s₀ (f x)) < ⊤ :=
        ENNReal.ofReal_lt_top
      filter_upwards [hG_lim.eventually (Ioi_mem_nhds htop_mem),
        Ioo_mem_nhdsLT hs₀_lt] with s hs_gt ⟨hs₀s, hs1⟩
      have hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume :=
        integrable_rpow_of_mem_Icc_left hf0 hfm hf_int hs₀_pos hs₀s.le hs1.le hs₀_int
      have hsub_int :
          Integrable (fun x : E ↦ secantEntropy s (f x) - secantEntropy s₀ (f x)) volume :=
        (integrable_secantEntropy hf_int hs_int).sub hsec₀_int
      have hsub_nn : ∀ x : E, 0 ≤ secantEntropy s (f x) - secantEntropy s₀ (f x) := fun x ↦
        sub_nonneg.2 (secantEntropy_mono (hf0 x) hs₀_pos hs₀_lt.ne hs1.ne hs₀s.le)
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_int (Eventually.of_forall hsub_nn)] at hs_gt
      have hlt : b - ∫ x, secantEntropy s₀ (f x) <
          ∫ x, secantEntropy s (f x) - secantEntropy s₀ (f x) :=
        lt_of_not_ge fun hle ↦ hs_gt.not_ge (ENNReal.ofReal_le_ofReal hle)
      rw [integral_sub (integrable_secantEntropy hf_int hs_int) hsec₀_int] at hlt
      linarith
    have hZ_lim : Tendsto (fun s : ℝ ↦ logSlope (∫ x, (f x) ^ s)) (𝓝[<] 1) (𝓝 1) :=
      tendsto_logSlope_one.comp (tendsto_integral_rpow_left hf0 hfm hf1 hs₀_pos hs₀_lt hs₀_int)
    have h_pos_mul : Tendsto (fun s : ℝ ↦ logSlope (∫ x, (f x) ^ s) * ∫ x, secantEntropy s (f x))
        (𝓝[<] 1) atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one hZ_lim hI_atTop
    refine EReal.tendsto_coe_atBot.comp ((tendsto_neg_atTop_atBot.comp h_pos_mul).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s ⟨hs₀s, hs1⟩
    have hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume :=
      integrable_rpow_of_mem_Icc_left hf0 hfm hf_int hs₀_pos hs₀s.le hs1.le hs₀_int
    dsimp only [Function.comp_apply]
    rw [renyiDiffEntropy_eq_neg_logSlope_mul_secant hf1 hs1.ne hs_int, neg_mul]

/-- Right-hand Shannon limit of Euclidean differential Rényi entropy in `EReal`:
for any a.e.-measurable `f ≥ 0` with `∫ f = 1` and `Integrable (f ^ s₁)` for some `s₁ > 1`,
`extendedDiffRenyiEntropy (ENNReal.ofReal s) f → extendedDiffRenyiEntropy 1 f` along `𝓝[>] 1`. -/
theorem tendsto_extendedDiffRenyiEntropy_ofReal_nhdsGT_one {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f volume) (hf1 : ∫ x, f x = 1) {s₁ : ℝ} (hs₁ : 1 < s₁)
    (hs₁_int : Integrable (fun x : E ↦ (f x) ^ s₁) volume) :
    Tendsto (fun s : ℝ ↦ extendedDiffRenyiEntropy (ENNReal.ofReal s) f) (𝓝[>] 1)
      (𝓝 (extendedDiffRenyiEntropy 1 f)) := by
  have hf_int : Integrable f volume := integrable_of_integral_eq_one hf1
  have hsec₁_int : Integrable (fun x : E ↦ secantEntropy s₁ (f x)) volume :=
    integrable_secantEntropy hf_int hs₁_int
  -- Step 1: reduce to the real-valued `renyiDiffEntropy s f` on `(1, s₁)`.
  have hconv : Tendsto (fun s : ℝ ↦ ((renyiDiffEntropy s f : ℝ) : EReal)) (𝓝[>] 1)
      (𝓝 (extendedDiffRenyiEntropy 1 f)) →
      Tendsto (fun s : ℝ ↦ extendedDiffRenyiEntropy (ENNReal.ofReal s) f) (𝓝[>] 1)
        (𝓝 (extendedDiffRenyiEntropy 1 f)) := by
    intro h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs₁] with s ⟨hs1, hss₁⟩
    have hs_pos : 0 < s := zero_lt_one.trans hs1
    have hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume :=
      integrable_rpow_of_mem_Icc_right hf0 hfm hf_int hs1.le hss₁.le hs₁_int
    exact (extendedDiffRenyiEntropy_ofReal_eq_renyiDiffEntropy hs_pos hs1.ne' hf0 hs_int
      (integral_rpow_pos hf0 hf1 hs_int)).symm
  refine hconv ?_
  -- Step 2: split on whether `secantEntropy s₁ f - f * log f` is integrable.
  by_cases hdiff : Integrable (fun x : E ↦ secantEntropy s₁ (f x) - f x * Real.log (f x)) volume
  · have hint : Integrable (fun x : E ↦ f x * Real.log (f x)) volume :=
      (hsec₁_int.sub hdiff).congr (Eventually.of_forall fun x ↦ sub_sub_cancel _ _)
    rw [extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hf0) hfm hint]
    exact EReal.tendsto_coe.2
      (tendsto_renyiDiffEntropy_nhdsWithin_one_right hf0 hfm hf1 hs₁ hs₁_int hint)
  · -- Step 3: in the non-integrable case, monotone convergence drives both sides to `⊤`.
    have hnonneg : ∀ x : E, 0 ≤ secantEntropy s₁ (f x) - f x * Real.log (f x) := fun x ↦
      sub_nonneg.2 (mul_log_le_secantEntropy (hf0 x) hs₁)
    have hmeas : AEStronglyMeasurable
        (fun x : E ↦ secantEntropy s₁ (f x) - f x * Real.log (f x)) volume :=
      ((((hfm.pow_const s₁).sub hfm).div_const (s₁ - 1)).sub (hfm.mul hfm.log)).aestronglyMeasurable
    have hinf_sub :
        ∫⁻ x : E, ENNReal.ofReal (secantEntropy s₁ (f x) - f x * Real.log (f x)) = ∞ := by
      by_contra hne_top
      exact hdiff (integrable_of_nonneg_lintegral_ne_top hmeas hnonneg hne_top)
    have hinf_sub' :
        ∫⁻ x : E, ENNReal.ofReal (-(f x * Real.log (f x)) - (-secantEntropy s₁ (f x))) = ∞ := by
      simpa only [sub_neg_eq_add, neg_add_eq_sub] using hinf_sub
    have hinf_neg : ∫⁻ x : E, ENNReal.ofReal (-(f x * Real.log (f x))) = ∞ :=
      lintegral_ofReal_eq_top_of_sub_eq_top (hfm.mul hfm.log).neg hsec₁_int.neg hinf_sub'
    have hfin_pos : ∫⁻ x : E, ENNReal.ofReal (f x * Real.log (f x)) ≠ ∞ := by
      have hle : ∫⁻ x : E, ENNReal.ofReal (f x * Real.log (f x)) ≤
          ∫⁻ x : E, ENNReal.ofReal (secantEntropy s₁ (f x)) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (mul_log_le_secantEntropy (hf0 x) hs₁)
      exact (hle.trans_lt (lt_top_iff_ne_top.2 (lintegral_ofReal_le_of_integrable hsec₁_int))).ne
    have htop : extendedDiffRenyiEntropy 1 f = ⊤ := by
      rw [extendedDiffRenyiEntropy_one, boltzmannEntropy_withDensity_ofReal hf0 hfm,
        TauCeti.potentialEnergy_eq_bot_iff.2 ⟨hfin_pos, hinf_neg⟩]; rfl
    rw [htop]
    have hK_lim : Tendsto (fun s : ℝ ↦
        ∫⁻ x : E, ENNReal.ofReal (secantEntropy s₁ (f x) - secantEntropy s (f x)))
        (𝓝[>] 1) (𝓝 ∞) :=
      tendsto_lintegral_ofReal_secant_sub_right hf0 hfm hs₁ hinf_sub
    have hnegI_atTop : Tendsto (fun s : ℝ ↦ -(∫ x, secantEntropy s (f x))) (𝓝[>] 1) atTop := by
      refine tendsto_atTop.2 fun b ↦ ?_
      have htop_mem : ENNReal.ofReal (b + ∫ x, secantEntropy s₁ (f x)) < ⊤ :=
        ENNReal.ofReal_lt_top
      filter_upwards [hK_lim.eventually (Ioi_mem_nhds htop_mem),
        Ioo_mem_nhdsGT hs₁] with s hs_gt ⟨hs1, hss₁⟩
      have hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume :=
        integrable_rpow_of_mem_Icc_right hf0 hfm hf_int hs1.le hss₁.le hs₁_int
      have hsub_int :
          Integrable (fun x : E ↦ secantEntropy s₁ (f x) - secantEntropy s (f x)) volume :=
        hsec₁_int.sub (integrable_secantEntropy hf_int hs_int)
      have hsub_nn : ∀ x : E, 0 ≤ secantEntropy s₁ (f x) - secantEntropy s (f x) := fun x ↦
        sub_nonneg.2 (secantEntropy_mono (hf0 x) (zero_lt_one.trans hs1) hs1.ne' hs₁.ne' hss₁.le)
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_int (Eventually.of_forall hsub_nn)] at hs_gt
      have hlt : b + ∫ x, secantEntropy s₁ (f x) <
          ∫ x, secantEntropy s₁ (f x) - secantEntropy s (f x) :=
        lt_of_not_ge fun hle ↦ hs_gt.not_ge (ENNReal.ofReal_le_ofReal hle)
      rw [integral_sub hsec₁_int (integrable_secantEntropy hf_int hs_int)] at hlt
      linarith
    have hZ_lim : Tendsto (fun s : ℝ ↦ logSlope (∫ x, (f x) ^ s)) (𝓝[>] 1) (𝓝 1) :=
      tendsto_logSlope_one.comp (tendsto_integral_rpow_right hf0 hfm hf1 hs₁ hs₁_int)
    have h_neg_mul :
        Tendsto (fun s : ℝ ↦ -logSlope (∫ x, (f x) ^ s) * ∫ x, secantEntropy s (f x))
          (𝓝[>] 1) atTop := by
      simpa only [mul_neg, neg_mul] using
        Filter.Tendsto.pos_mul_atTop zero_lt_one hZ_lim hnegI_atTop
    refine EReal.tendsto_coe_atTop.comp (h_neg_mul.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hs₁] with s ⟨hs1, hss₁⟩
    have hs_int : Integrable (fun x : E ↦ (f x) ^ s) volume :=
      integrable_rpow_of_mem_Icc_right hf0 hfm hf_int hs1.le hss₁.le hs₁_int
    exact (renyiDiffEntropy_eq_neg_logSlope_mul_secant hf1 hs1.ne' hs_int).symm

end FinitenessAndLimits

end PaperLib.InformationTheory
