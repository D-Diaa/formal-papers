module

public import PaperLib.Probability.FreeConvolution.Basic
public import PaperLib.Probability.FreeConvolution.GlobalInversion
public import PaperLib.Probability.FreeConvolution.NevanlinnaMeasure

import PaperLib.Probability.FreeConvolution.NevanlinnaBoundary
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Poincare.SchwarzPick
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Bercovici–Voiculescu Free Lévy–Khintchine Representation

This module develops the Bercovici–Voiculescu characterization of `⊞`-infinitely divisible Borel
probability measures on `ℝ`, the free Lévy–Khintchine representation `(γ_μ, σ_μ)` and extended
Voiculescu transform `φ_μ` on `ℂ⁺`, and global extension and regularity (`μ.scPart = 0`, at most
one atom) for `⊞`-infinitely divisible laws, together with the definition and basic API of
weakly continuous free additive convolution semigroups.

## Main declarations

* `ProbabilityTheory.IsFreeInfDiv`, `ProbabilityTheory.isFreeInfDiv_def`,
  `ProbabilityTheory.isFreeInfDiv_iff`, `ProbabilityTheory.not_isFreeInfDiv_zero`,
  `ProbabilityTheory.isFreeInfDiv_dirac`, `ProbabilityTheory.not_isFreeInfDiv_bernoulli`:
  `⊞`-infinite divisibility and positive/negative witnesses.
* `ProbabilityTheory.IsFreeConvSemigroup`, `ProbabilityTheory.isFreeConvSemigroup_def`,
  `ProbabilityTheory.isFreeConvSemigroup_iff`, `ProbabilityTheory.isFreeConvSemigroup_dirac_mul`,
  `ProbabilityTheory.not_isFreeConvSemigroup_const`: weakly continuous `⊞`-convolution semigroups
  and witnesses.
* `ProbabilityTheory.isFreeInfDiv_tfae`,
  `ProbabilityTheory.isFreeInfDiv_iff_exists_analytic_voiculescuTransform`,
  `ProbabilityTheory.isFreeInfDiv_iff_exists_freeLevyKhintchine`: Bercovici–Voiculescu
  characterizations of `IsFreeInfDiv`.
* `ProbabilityTheory.freeDrift`, `ProbabilityTheory.freeLevyMeasure`, `ProbabilityTheory.freePhi`,
  `ProbabilityTheory.isFiniteMeasure_freeLevyMeasure`,
  `ProbabilityTheory.freeDrift_of_not_isFreeInfDiv`,
  `ProbabilityTheory.freeLevyMeasure_of_not_isFreeInfDiv`,
  `ProbabilityTheory.freePhi_of_not_isFreeInfDiv`, `ProbabilityTheory.freeDrift_dirac`,
  `ProbabilityTheory.freeLevyMeasure_dirac`, `ProbabilityTheory.freePhi_dirac`,
  `ProbabilityTheory.freeLevyMeasure_eq_zero_iff`,
  `ProbabilityTheory.exists_isFreeInfDiv_with_freeLevyKhintchine`,
  `ProbabilityTheory.eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq`,
  `ProbabilityTheory.differentiableOn_freePhi`, `ProbabilityTheory.im_freePhi_nonpos`,
  `ProbabilityTheory.voiculescuTransform_eq_freePhi`,
  `ProbabilityTheory.voiculescuTransform_eq_freeLevyKhintchine`: free Lévy–Khintchine parameters,
  uniqueness, realization, and `φ_μ` on `ℂ⁺`.
* `ProbabilityTheory.recipCauchyTransform_eq_nevanlinnaGlobalInverse_of_isFreeInfDiv`,
  `ProbabilityTheory.nevanlinnaGlobalInverse_extension_of_isFreeInfDiv`,
  `ProbabilityTheory.injOn_recipCauchyTransform_of_isFreeInfDiv`,
  `ProbabilityTheory.recipCauchyTransform_add_freePhi_of_isFreeInfDiv`,
  `ProbabilityTheory.scPart_eq_zero_of_isFreeInfDiv`,
  `ProbabilityTheory.subsingleton_atoms_of_isFreeInfDiv`: global extension of `F_μ` and regularity.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set
open PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

/-! ### Section 1: Free Infinite Divisibility and Convolution Semigroups -/

/-- A Borel measure `μ` on `ℝ` is *`⊞`-infinitely divisible* if it is a probability measure and
for every `n ≥ 1` there exists a probability measure `μn` with `μn^{⊞ n} = μ`. -/
def IsFreeInfDiv (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ n : ℕ, 1 ≤ n → ∃ μn : Measure ℝ, IsProbabilityMeasure μn ∧ freeAddConvPow μn n = μ

/-- Definitional characterization of `ProbabilityTheory.IsFreeInfDiv`. -/
theorem isFreeInfDiv_def (μ : Measure ℝ) :
    IsFreeInfDiv μ ↔ IsProbabilityMeasure μ ∧
      ∀ n : ℕ, 1 ≤ n → ∃ μn : Measure ℝ, IsProbabilityMeasure μn ∧ freeAddConvPow μn n = μ :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsFreeInfDiv` when `μ` is already known to be a
probability measure. -/
theorem isFreeInfDiv_iff {μ : Measure ℝ} [hμ : IsProbabilityMeasure μ] :
    IsFreeInfDiv μ ↔
      ∀ n : ℕ, 1 ≤ n → ∃ μn : Measure ℝ, IsProbabilityMeasure μn ∧ freeAddConvPow μn n = μ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hμ, h⟩⟩

/-- Any `⊞`-infinitely divisible measure is a probability measure. -/
theorem IsFreeInfDiv.isProbabilityMeasure {μ : Measure ℝ} (h : IsFreeInfDiv μ) :
    IsProbabilityMeasure μ :=
  h.1

/-- The zero measure is not `⊞`-infinitely divisible. -/
@[simp]
theorem not_isFreeInfDiv_zero : ¬ IsFreeInfDiv 0 :=
  fun h ↦ @IsProbabilityMeasure.ne_zero _ _ 0 h.1 rfl

/-- Every Dirac point mass `Measure.dirac c` is `⊞`-infinitely divisible. -/
@[simp]
theorem isFreeInfDiv_dirac (c : ℝ) : IsFreeInfDiv (Measure.dirac c) := by
  refine ⟨inferInstance, fun n hn ↦ ⟨Measure.dirac (c / n), inferInstance, ?_⟩⟩
  rw [freeAddConvPow_dirac]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [mul_div_cancel₀ c hn0]

/-- A family `μ : ℝ → Measure ℝ` is a *(weakly continuous) free additive convolution semigroup* if
each `μ t` (`t ≥ 0`) is a probability measure, `μ 0 = δ_0`, `μ (s + t) = μ s ⊞ μ t` for `s, t ≥ 0`,
and `μ t → δ_0` weakly as `t → 0⁺`. -/
def IsFreeConvSemigroup (μ : ℝ → Measure ℝ) : Prop :=
  (∀ t ≥ 0, IsProbabilityMeasure (μ t)) ∧
    μ 0 = Measure.dirac 0 ∧
    (∀ s ≥ 0, ∀ t ≥ 0, μ (s + t) = freeAddConv (μ s) (μ t)) ∧
    ∀ hprob : ∀ t ≥ 0, IsProbabilityMeasure (μ t),
      Tendsto
        (fun t : ℝ ↦
          if ht : 0 ≤ t then @Measure.toProbabilityMeasure ℝ _ (μ t) (hprob t ht)
          else (Measure.dirac 0).toProbabilityMeasure)
        (𝓝[>] 0) (𝓝 (Measure.dirac 0).toProbabilityMeasure)

/-- Definitional characterization of `ProbabilityTheory.IsFreeConvSemigroup`. -/
theorem isFreeConvSemigroup_def (μ : ℝ → Measure ℝ) :
    IsFreeConvSemigroup μ ↔
      (∀ t ≥ 0, IsProbabilityMeasure (μ t)) ∧
      μ 0 = Measure.dirac 0 ∧
      (∀ s ≥ 0, ∀ t ≥ 0, μ (s + t) = freeAddConv (μ s) (μ t)) ∧
      ∀ hprob : ∀ t ≥ 0, IsProbabilityMeasure (μ t),
        Tendsto
          (fun t : ℝ ↦
            if ht : 0 ≤ t then @Measure.toProbabilityMeasure ℝ _ (μ t) (hprob t ht)
            else (Measure.dirac 0).toProbabilityMeasure)
          (𝓝[>] 0) (𝓝 (Measure.dirac 0).toProbabilityMeasure) :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsFreeConvSemigroup` when `μ t` is a probability
measure for every `t : ℝ`. -/
theorem isFreeConvSemigroup_iff (μ : ℝ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)] :
    IsFreeConvSemigroup μ ↔
      μ 0 = Measure.dirac 0 ∧
      (∀ s ≥ 0, ∀ t ≥ 0, μ (s + t) = freeAddConv (μ s) (μ t)) ∧
      Tendsto (fun t : ℝ ↦ (μ t).toProbabilityMeasure) (𝓝[>] 0)
        (𝓝 (Measure.dirac 0).toProbabilityMeasure) := by
  refine ⟨fun ⟨_, h0, hadd, ht⟩ ↦ ⟨h0, hadd, ?_⟩, fun ⟨h0, hadd, ht⟩ ↦
    ⟨fun _ _ ↦ inferInstance, h0, hadd, fun hprob ↦ ?_⟩⟩
  · exact (ht fun _ _ ↦ inferInstance).congr' (eventually_nhdsWithin_of_forall fun t (ht0 : 0 < t) ↦
      dite_eq_left ht0.le)
  · exact ht.congr' (eventually_nhdsWithin_of_forall fun t (ht0 : 0 < t) ↦ by
      dsimp only; rw [dite_eq_left ht0.le])

/-- Any member `μ t` (`t ≥ 0`) of a free additive convolution semigroup is a probability measure. -/
theorem IsFreeConvSemigroup.isProbabilityMeasure {μ : ℝ → Measure ℝ} (h : IsFreeConvSemigroup μ)
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (μ t) :=
  h.1 t ht

/-- A free additive convolution semigroup evaluates to `Measure.dirac 0` at `t = 0`. -/
theorem IsFreeConvSemigroup.apply_zero {μ : ℝ → Measure ℝ} (h : IsFreeConvSemigroup μ) :
    μ 0 = Measure.dirac 0 :=
  h.2.1

/-- Semigroup property `μ (s + t) = μ s ⊞ μ t` for `s, t ≥ 0`. -/
theorem IsFreeConvSemigroup.freeAddConv_add {μ : ℝ → Measure ℝ} (h : IsFreeConvSemigroup μ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : μ (s + t) = freeAddConv (μ s) (μ t) :=
  h.2.2.1 s hs t ht

/-- Positive witness for `IsFreeConvSemigroup`: the deterministic drift semigroup
`t ↦ Measure.dirac (c * t)` for any `c : ℝ`. -/
theorem isFreeConvSemigroup_dirac_mul (c : ℝ) :
    IsFreeConvSemigroup (fun t : ℝ ↦ Measure.dirac (c * t)) := by
  rw [isFreeConvSemigroup_iff]
  refine ⟨by simp, fun s _ t _ ↦ ?_, ?_⟩
  · rw [mul_add, freeAddConv_dirac]
    exact (Measure.map_dirac (f := fun x : ℝ ↦ x + c * t) (c * s)).symm
  rw [ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]
  intro z hz
  have hz0 : (0 : ℂ) - z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [zero_sub, Complex.neg_im, Complex.zero_im, neg_eq_zero] at him
    exact hz.ne' him
  simp only [Measure.coe_toProbabilityMeasure, resolventTransform_apply,
    integral_dirac, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
  exact (((Complex.continuous_ofReal.tendsto 0).comp
    ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero c) |>.mono_left
      nhdsWithin_le_nhds)).sub tendsto_const_nhds).inv₀ hz0

/-- Negative witness for `IsFreeConvSemigroup`: a nonzero constant Dirac family
`t ↦ Measure.dirac c` (`c ≠ 0`) is not a free additive convolution semigroup. -/
theorem not_isFreeConvSemigroup_const {c : ℝ} (hc : c ≠ 0) :
    ¬ IsFreeConvSemigroup (fun _ : ℝ ↦ Measure.dirac c) := by
  intro h
  have h0 := congrArg (fun m : Measure ℝ ↦ m {c}) h.apply_zero
  simp [hc] at h0

/-! ### Section 2: Bercovici–Voiculescu Free Lévy–Khintchine Representation -/

private lemma integral_nevanlinnaKernel_neg_eq (σ : Measure ℝ) (z : ℂ) :
    ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ = -∫ s, TauCeti.nevanlinnaKernel z s ∂σ := by
  rw [← integral_neg]; congr 1; ext s; rw [TauCeti.nevanlinnaKernel_def, ← div_neg, neg_sub]

private lemma isPreconnected_uhp : IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
  refine Convex.isPreconnected fun z hz w hw a b ha hb hab ↦ ?_
  change 0 < (a • z + b • w).im
  simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | _
  · simp only [zero_add] at hab; simp [hab, show (0 : ℝ) < w.im from hw]
  · nlinarith [show (0 : ℝ) < z.im from hz, show (0 : ℝ) < w.im from hw]

private lemma freq_nhdsNE {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ᶠ w in 𝓝[≠] z, w ∈ U :=
  Filter.Eventually.frequently (show ∀ᶠ w in 𝓝[≠] z, w ∈ U from
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz))

private lemma accPt_of_isOpen {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    AccPt z (𝓟 U) :=
  accPt_iff_frequently.mpr ((frequently_nhdsWithin_iff.mp (freq_nhdsNE hU hz)).mono
    fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)

private lemma eqOn_uhp_of_cone {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (heq : Set.EqOn f g (uhpTruncCone α β)) :
    Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet := by
  have hz₀_c := mul_I_mem_uhpTruncCone hα (by positivity : 0 < β + 1) (lt_add_one β)
  exact (hf.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
    ).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet) isPreconnected_uhp
    (uhpTruncCone_subset_upperHalfPlaneSet hβ hz₀_c)
    ((freq_nhdsNE (isOpen_uhpTruncCone α β) hz₀_c).mono fun _ hw ↦ heq hw)

private lemma eqOn_uhpTruncCone_of_sub {f g : ℂ → ℂ} {α α' β B : ℝ}
    (hα : 0 < α') (hαle : α' ≤ α) (hβ : β ≤ B) (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (uhpTruncCone α β))
    (hg : DifferentiableOn ℂ g (uhpTruncCone α β))
    (heq : Set.EqOn f g (uhpTruncCone α' B)) :
    Set.EqOn f g (uhpTruncCone α β) := by
  have hzB := mul_I_mem_uhpTruncCone hα (by positivity : 0 < B + 1) (lt_add_one B)
  exact (hf.analyticOnNhd (isOpen_uhpTruncCone α β)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (isOpen_uhpTruncCone α β)) (convex_uhpTruncCone α β).isPreconnected
    (uhpTruncCone_mono hαle hβ hB hzB)
    ((freq_nhdsNE (isOpen_uhpTruncCone α' B) hzB).mono fun _ hw ↦ heq hw)

private lemma im_pos_of_im_recipCauchyTransform_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {z : ℂ} (hF : 0 < (recipCauchyTransform μ z).im) : 0 < z.im := by
  by_contra hle; push Not at hle
  have hGim : 0 ≤ (cauchyTransform μ z).im := by
    have him := im_cauchyTransform (μ := μ) z
    have hint : ∫ s : ℝ, z.im / ((s - z.re) ^ 2 + z.im ^ 2) ∂μ ≤ 0 :=
      integral_nonpos fun s ↦ div_nonpos_of_nonpos_of_nonneg hle (by positivity)
    linarith
  have hFim : (recipCauchyTransform μ z).im ≤ 0 := by
    rw [recipCauchyTransform_def, Complex.inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hGim) (Complex.normSq_nonneg _)
  linarith

private lemma isLocallyBoundedOn_of_im_nonneg (f : ℕ → ℂ → ℂ)
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ n, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (f n z).im)
    {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {M : ℝ} (hM : ∀ n, ‖f n z₀‖ ≤ M) :
    TauCeti.IsLocallyBoundedOn f UpperHalfPlane.upperHalfPlaneSet := by
  let h : ℕ → ℂ → ℂ := fun n z ↦ f n z + I
  let cay : ℂ → ℂ := fun v ↦ (v - I) / (v + I)
  let dcay : ℂ → ℂ := fun ζ ↦ I * (1 + ζ) / (1 - ζ)
  have hmaps_h : ∀ n, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      h n z ∈ UpperHalfPlane.upperHalfPlaneSet := fun n z hz ↦ by
    change 0 < (f n z + I).im; rw [Complex.add_im, Complex.I_im]; linarith [him n z hz]
  have hdiff_cay : DifferentiableOn ℂ cay UpperHalfPlane.upperHalfPlaneSet :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hv : 0 < (_ : ℂ).im) ↦ hv.le
  have hdiff_dcay : DifferentiableOn ℂ dcay (Metric.ball 0 1) := fun _ hζ ↦
    (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
      (fun h0 ↦ by simp [h0] at hζ)).differentiableAt.differentiableWithinAt
  let R₀ : ℝ := M + 2; let r₀ : ℝ := Real.sqrt (1 - 4 / R₀ ^ 2)
  have hR0 : 2 ≤ R₀ := by dsimp [R₀]; linarith [norm_nonneg (f 0 z₀), hM 0]
  have hr0_lt : r₀ < 1 := (Real.sqrt_lt' (by norm_num)).2
    (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos (by linarith : 0 < R₀))])
  have hr0_bd : ∀ n, ‖cay (h n z₀)‖ ≤ r₀ := fun n ↦ by
    have hv : 1 ≤ (h n z₀).im := by rw [Complex.add_im, Complex.I_im]; linarith [him n z₀ hz₀]
    have hnorm : ‖h n z₀ + I‖ ≤ R₀ := by
      have h1 := (norm_add_le (f n z₀ + I) I).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [Complex.norm_I] at h1; dsimp [R₀]; linarith [hM n]
    have hnp : 0 < ‖h n z₀ + I‖ :=
      norm_pos_iff.mpr (TauCeti.add_I_ne_zero_of_im_nonneg (by linarith))
    have hid : ‖h n z₀ - I‖ ^ 2 = ‖h n z₀ + I‖ ^ 2 - 4 * (h n z₀).im := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]; simp; ring
    have hsq : ‖cay (h n z₀)‖ ^ 2 = 1 - 4 * (h n z₀).im / ‖h n z₀ + I‖ ^ 2 := by
      rw [norm_div, div_pow, hid, sub_div, div_self (sq_pos_of_pos hnp).ne']
    rw [Real.le_sqrt (norm_nonneg _)
      (by rw [sub_nonneg, div_le_one (sq_pos_of_pos (by linarith))]; nlinarith), hsq]
    have hdiv : 4 / R₀ ^ 2 ≤ 4 * (h n z₀).im / ‖h n z₀ + I‖ ^ 2 :=
      div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hnp)
        (pow_le_pow_left₀ hnp.le hnorm 2)
    linarith
  let toP : ∀ {w : ℂ}, w ∈ UpperHalfPlane.upperHalfPlaneSet → TauCeti.PoincareDisc :=
    fun {w} hw ↦ Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk (cay w)
      (mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hw)))
  rw [TauCeti.isLocallyBoundedOn_def]; intro K hK_sub hK_cpt
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ _ h ↦ h.elim⟩
  obtain ⟨z_max, _, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne
    (TauCeti.continuousOn_hyperbolicDist.comp
      (hdiff_cay.continuousOn.mono hK_sub |>.prodMk continuousOn_const)
      fun z hz ↦ ⟨TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hK_sub hz),
        TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz₀⟩)
  let R_K : ℝ := TauCeti.hyperbolicDist (cay z_max) (cay z₀) + Real.artanh r₀
  let r_K : ℝ := Real.tanh R_K
  have hr_K_lt : r_K < 1 := Real.tanh_lt_one R_K
  refine ⟨2 / (1 - r_K) + 1, fun n z hz ↦ ?_⟩
  let φ : ℂ → ℂ := fun ζ ↦ cay (h n (dcay ζ))
  let F : TauCeti.PoincareDisc → TauCeti.PoincareDisc := fun p ↦
    toP (hmaps_h n _ (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
      (TauCeti.PoincareDisc.coe_mem_ball p)))
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    hdiff_cay.comp (((hdiff n).add (differentiableOn_const I)).comp hdiff_dcay fun ζ hζ ↦
      TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hζ)
      fun ζ hζ ↦ hmaps_h n _ (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hζ)
  have hrep : ∀ p, (TauCeti.PoincareDisc.toUnitDisc (F p) : ℂ) =
      φ (TauCeti.PoincareDisc.toUnitDisc p : ℂ) := fun p ↦ by
    simp [F, toP, φ, dcay, TauCeti.PoincareDisc.toUnitDisc_toPoincare]
  have hFp : ∀ {w : ℂ} (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet),
      (TauCeti.PoincareDisc.toUnitDisc (F (toP hw)) : ℂ) = cay (h n w) := fun {w} hw ↦ by
    rw [hrep]; simp [φ, toP, cay, dcay, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
      TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt (show 0 < w.im from hw)))]
  have hzero_le : TauCeti.hyperbolicDist (cay (h n z₀)) 0 ≤ Real.artanh r₀ :=
    (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh (mem_ball_zero_iff.mp
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hmaps_h n z₀ hz₀)))
      (Real.artanh r₀)).2 (by
        rw [Real.tanh_artanh ⟨by linarith [Real.sqrt_nonneg (1 - 4 / R₀ ^ 2)], hr0_lt⟩]
        exact hr0_bd n)
  have h1 : dist (F (toP (hK_sub hz))) (F (toP hz₀)) ≤
      TauCeti.hyperbolicDist (cay z_max) (cay z₀) :=
    (TauCeti.PoincareDisc.dist_map_le hφ_diff hrep _ _).trans (by
      simpa [TauCeti.PoincareDisc.dist_eq, toP, TauCeti.PoincareDisc.toUnitDisc_toPoincare]
        using hmax hz)
  rw [TauCeti.PoincareDisc.dist_eq, hFp (hK_sub hz), hFp hz₀] at h1
  have h2 := dist_triangle (F (toP (hK_sub hz))) (F (toP hz₀)) (Complex.UnitDisc.toPoincare 0)
  simp_rw [TauCeti.PoincareDisc.dist_eq, hFp (hK_sub hz), hFp hz₀,
    TauCeti.PoincareDisc.toUnitDisc_toPoincare, Complex.UnitDisc.coe_zero] at h2
  have hC_norm : ‖cay (h n z)‖ ≤ r_K :=
    (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh (mem_ball_zero_iff.mp
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hmaps_h n z (hK_sub hz)))) R_K).1
      (by linarith)
  have h_bd : ‖h n z‖ ≤ 2 / (1 - r_K) := by
    rw [← TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt (hmaps_h n z (hK_sub hz)))), norm_div]
    have hnum : ‖I * (1 + cay (h n z))‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      linarith [norm_add_le (1 : ℂ) (cay (h n z)), norm_one (α := ℂ)]
    have hden : 1 - r_K ≤ ‖1 - cay (h n z)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (cay (h n z)); rw [norm_one] at this; linarith
    exact div_le_div₀ (by positivity) hnum (by linarith) hden
  rw [show f n z = h n z - I by simp [h]]
  exact (norm_sub_le (h n z) I).trans (by rw [Complex.norm_I]; linarith)

private lemma exists_freeAddConvPow_subord (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ n : ℕ, 1 ≤ n → ∃ ω : ℂ → ℂ,
      DifferentiableOn ℂ ω UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z : ℂ, 0 < z.im → z.im ≤ (ω z).im) ∧
      (∀ z : ℂ, 0 < z.im →
        recipCauchyTransform (freeAddConvPow ν n) z = recipCauchyTransform ν (ω z)) ∧
      (∀ z : ℂ, 0 < z.im →
        (n : ℂ) * ω z = z + ((n : ℂ) - 1) * recipCauchyTransform (freeAddConvPow ν n) z) := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base => exact ⟨id, differentiableOn_id, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  | succ k hk ih =>
      obtain ⟨ψ, hψ_diff, _, hψ_F, hψ_lin⟩ := ih
      let τ := freeAddConvPow ν k
      let ω₁ := freeSubordLeft τ ν; let ω₂ := freeSubordRight τ ν
      have hcomp_diff : DifferentiableOn ℂ (fun z ↦ ψ (ω₁ z)) UpperHalfPlane.upperHalfPlaneSet :=
        fun z hz ↦ (hψ_diff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
          (hz.trans_le (im_freeSubordLeft_ge hz)))).comp_differentiableWithinAt z
          (differentiableOn_freeSubordLeft τ ν z hz)
      obtain ⟨β, hβ, hinj⟩ := injOn_recipCauchyTransform_uhpTruncCone ν one_pos
      have hmem_cone : ∀ {f : ℝ → ℂ},
          Tendsto (fun y : ℝ ↦ f y / ((y : ℂ) * I)) atTop (𝓝 1) →
          ∀ᶠ y : ℝ in atTop, f y ∈ uhpTruncCone 1 β := fun {f} hf ↦ by
        filter_upwards [Metric.tendsto_nhds.mp hf (1 / 2) (by norm_num),
          eventually_gt_atTop (max (2 * β) 1)] with y hdist hy
        have hy0 : 0 < y := lt_of_lt_of_le one_pos (le_max_right _ _ |>.trans hy.le)
        have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy0.ne') I_ne_zero
        have hlt : ‖f y - (y : ℂ) * I‖ < (1 / 2) * y := by
          rw [dist_eq_norm, show f y / ((y : ℂ) * I) - 1 = (f y - (y : ℂ) * I) / ((y : ℂ) * I)
              by rw [sub_div, div_self hyI], norm_div, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hy0, Complex.norm_I, mul_one, div_lt_iff₀ hy0] at hdist
          exact hdist
        have hre := (Complex.abs_re_le_norm _).trans_lt hlt
        have him := (abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hlt)).1
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
          add_zero] at hre him
        exact mem_uhpTruncCone_iff.mpr
          ⟨by linarith [le_max_left (2 * β) 1], by rw [one_mul]; linarith⟩
      have hψ_ω₁_div : Tendsto (fun y : ℝ ↦ ψ (ω₁ ((y : ℂ) * I)) / ((y : ℂ) * I)) atTop (𝓝 1) := by
        have hω₁_cone : ∀ᶠ y : ℝ in atTop,
            ω₁ ((y : ℂ) * I) ∈ uhpTruncCone 1 0 ∧ 1 ≤ (ω₁ ((y : ℂ) * I)).im := by
          filter_upwards [hmem_cone (tendsto_freeSubordLeft_div_mul_I τ ν),
            eventually_gt_atTop (max β 1)] with y hyc hy1
          have := im_freeSubordLeft_ge (μ := τ) (ν := ν) (z := (y : ℂ) * I)
            (by simp; linarith [le_max_right β 1])
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
            Complex.I_re, mul_zero, add_zero] at this
          exact ⟨uhpTruncCone_mono le_rfl (by positivity) hβ.le hyc,
            by linarith [le_max_right β 1]⟩
        have hF_tend : Tendsto (fun y : ℝ ↦
            recipCauchyTransform τ (ω₁ ((y : ℂ) * I)) / ω₁ ((y : ℂ) * I)) atTop (𝓝 1) :=
          (tendsto_recipCauchyTransform_div_uhpTruncCone τ one_pos).comp (Filter.tendsto_inf.2
            ⟨tendsto_comap_iff.2 (tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono
              fun y hy ↦ by
                simpa using im_freeSubordLeft_ge (μ := τ) (ν := ν) (z := (y : ℂ) * I)
                  (by simpa using hy)) tendsto_id),
              tendsto_principal.2 (hω₁_cone.mono fun _ h ↦ h.1)⟩)
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
        have h1 : Tendsto (fun y : ℝ ↦
            (1 + ((k : ℂ) - 1) * (recipCauchyTransform τ (ω₁ ((y : ℂ) * I)) /
              ω₁ ((y : ℂ) * I))) / (k : ℂ)) atTop (𝓝 1) := by
          have h1' := ((tendsto_const_nhds (x := (1 : ℂ))).add
            ((tendsto_const_nhds (x := ((k : ℂ) - 1))).mul hF_tend)).div_const (k : ℂ)
          rwa [show (1 + ((k : ℂ) - 1) * 1) / (k : ℂ) = 1 by field_simp [hk0]; ring] at h1'
        have hψ_ratio : Tendsto (fun y : ℝ ↦ ψ (ω₁ ((y : ℂ) * I)) / ω₁ ((y : ℂ) * I)) atTop (𝓝 1) :=
          h1.congr' (hω₁_cone.mono fun y ⟨_, hy1⟩ ↦ by
            have hw_im : 0 < (ω₁ ((y : ℂ) * I)).im := by linarith
            have hw0 : ω₁ ((y : ℂ) * I) ≠ 0 := fun h0 ↦ by simp [h0] at hw_im
            have hlin := hψ_lin _ hw_im; dsimp only [τ]; field_simp [hk0, hw0]
            linear_combination -hlin)
        simpa using (hψ_ratio.mul (tendsto_freeSubordLeft_div_mul_I τ ν)).congr'
          (hω₁_cone.mono fun y ⟨_, hy1⟩ ↦ by
            have hw0 : ω₁ ((y : ℂ) * I) ≠ 0 := fun h0 ↦ by rw [h0] at hy1; simp at hy1; linarith
            have h1 : ω₁ ((y : ℂ) * I) = freeSubordLeft τ ν ((y : ℂ) * I) := rfl
            rw [← h1, div_mul_div_cancel₀ hw0])
      obtain ⟨Y, hY⟩ := eventually_atTop.mp
        ((hmem_cone hψ_ω₁_div).and (hmem_cone (tendsto_freeSubordRight_div_mul_I τ ν)))
      let z₀ : ℂ := ((max Y 1 + 1 : ℝ) : ℂ) * I
      have hz₀_im : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := by
        change 0 < z₀.im; dsimp only [z₀]; simp; linarith [le_max_right Y 1]
      have heq_uhp : Set.EqOn (fun z ↦ ψ (ω₁ z)) ω₂ UpperHalfPlane.upperHalfPlaneSet := by
        refine (hcomp_diff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
          ).eqOn_of_preconnected_of_frequently_eq
          ((differentiableOn_freeSubordRight τ ν).analyticOnNhd
            UpperHalfPlane.isOpen_upperHalfPlaneSet) isPreconnected_uhp hz₀_im ?_
        rw [Filter.frequently_iff]; intro V hV
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV
        let t := min (δ / 2) 1; have ht0 : 0 < t := lt_min (half_pos hδ) one_pos
        have hy_gt : Y ≤ max Y 1 + 1 + t := by linarith [le_max_left Y 1]
        have hy_im : 0 < (((max Y 1 + 1 + t : ℝ) : ℂ) * I).im := by
          simp; linarith [le_max_right Y 1]
        refine ⟨((max Y 1 + 1 + t : ℝ) : ℂ) * I, hball ⟨?_, ?_⟩,
          hinj (hY _ hy_gt).1 (hY _ hy_gt).2 ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, show ((max Y 1 + 1 + t : ℝ) : ℂ) * I - z₀ =
              (t : ℂ) * I by dsimp [z₀]; push_cast; ring, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_I, mul_one]
          linarith [min_le_left (δ / 2) 1]
        · intro h; have := congrArg Complex.im h; simp [z₀] at this; linarith
        · rw [← hψ_F _ (hy_im.trans_le (im_freeSubordLeft_ge hy_im)),
            ← recipCauchyTransform_freeAddConv_eq_left τ ν hy_im,
            recipCauchyTransform_freeAddConv_eq_right τ ν hy_im]
      refine ⟨ω₂, differentiableOn_freeSubordRight τ ν, fun _ hz ↦ im_freeSubordRight_ge hz,
        fun _ hz ↦ by
          rw [freeAddConvPow_succ]; exact recipCauchyTransform_freeAddConv_eq_right τ ν hz,
        fun z hz ↦ ?_⟩
      have h1 := hψ_lin _ (hz.trans_le (im_freeSubordLeft_ge (μ := τ) (ν := ν) hz))
      change (k : ℂ) * (fun z ↦ ψ (ω₁ z)) z = _ at h1; rw [heq_uhp hz] at h1
      change (k : ℂ) * ω₂ z = ω₁ z + ((k : ℂ) - 1) * recipCauchyTransform τ (ω₁ z) at h1
      rw [← recipCauchyTransform_freeAddConv_eq_left τ ν hz, ← freeAddConvPow_succ] at h1
      have h2 := recipCauchyTransform_freeAddConv_eq_add_sub τ ν hz
      rw [← freeAddConvPow_succ] at h2; dsimp only [ω₁, ω₂] at h1 ⊢; push_cast
      linear_combination h1 - h2

private lemma exists_analytic_voiculescuTransform_of_isFreeInfDiv {μ : Measure ℝ}
    (hμ : IsFreeInfDiv μ) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (φ z).im ≤ 0) ∧
      ∃ α > 0, ∃ β > 0, Set.EqOn φ (voiculescuTransform μ) (uhpTruncCone α β) := by
  have : IsProbabilityMeasure μ := hμ.1
  choose μs hμs_prob hμs_pow using fun n : ℕ ↦ hμ.2 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  choose ωs _ hωs_im hωs_F hωs_lin using fun n : ℕ ↦
    exists_freeAddConvPow_subord (μs n) (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  obtain ⟨β₀, hβ₀, hFμ_inv⟩ := recipCauchyTransform_recipCauchyInv μ one_pos
  have hG_uhp : TendstoLocallyUniformlyOn (fun n ↦ cauchyTransform (μs n))
      (fun z : ℂ ↦ z⁻¹) atTop UpperHalfPlane.upperHalfPlaneSet := by
    have hloc : TauCeti.IsLocallyBoundedOn (fun n ↦ cauchyTransform (μs n))
        UpperHalfPlane.upperHalfPlaneSet := by
      rw [TauCeti.isLocallyBoundedOn_def]; intro K hK_sub hK_cpt
      rcases K.eq_empty_or_nonempty with rfl | hK_ne
      · exact ⟨0, fun _ _ h ↦ h.elim⟩
      obtain ⟨z_min, hz_min, hmin⟩ :=
        hK_cpt.exists_isMinOn hK_ne Complex.continuous_im.continuousOn
      exact ⟨z_min.im⁻¹, fun n z hz ↦ by
        have hbd := norm_cauchyTransform_le (μ := μs n) (hK_sub hz)
        rw [probReal_univ, one_div] at hbd; exact hbd.trans (inv_anti₀ (hK_sub hz_min) (hmin hz))⟩
    have hpt : ∀ w ∈ uhpTruncCone 1 β₀,
        Tendsto (fun n ↦ cauchyTransform (μs n) w) atTop (𝓝 w⁻¹) := fun w hw ↦ by
      have hw_im : 0 < w.im := hβ₀.trans (mem_uhpTruncCone_iff.mp hw).1
      let z := recipCauchyInv μ w; have hFz : recipCauchyTransform μ z = w := hFμ_inv w hw
      have hz_im : 0 < z.im := im_pos_of_im_recipCauchyTransform_pos (hFz.symm ▸ hw_im)
      let ζ : ℕ → ℂ := fun n ↦ ωs n z
      have hζ_lim : Tendsto ζ atTop (𝓝 w) := by
        have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) :=
          ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
              (tendsto_const_nhds (x := (1 : ℝ)))))).congr fun n ↦ by simp
        have hlim := (hinv0.mul_const z).add
          (((tendsto_const_nhds (x := (1 : ℂ))).sub hinv0).mul_const w)
        simp only [zero_mul, sub_zero, one_mul, zero_add] at hlim
        refine hlim.congr fun n ↦ ?_
        have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have h := hωs_lin n z hz_im; rw [hμs_pow n, hFz] at h; push_cast at h
        dsimp [ζ]; field_simp [hn1]; linear_combination -h
      have hG_ζ : ∀ n, cauchyTransform (μs n) (ζ n) = w⁻¹ := fun n ↦ by
        have h1 := hωs_F n z hz_im; rw [hμs_pow n, hFz, recipCauchyTransform_def] at h1
        simpa [inv_inv] using (congrArg Inv.inv h1).symm
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa using (((tendsto_const_nhds (x := w)).sub hζ_lim).norm).div_const (w.im / 2 * w.im))
      filter_upwards [hζ_lim.eventually
        ((Complex.continuous_im.tendsto w).eventually (lt_mem_nhds (half_lt_self hw_im)))]
        with n hn
      rw [← hG_ζ n, cauchyTransform_def, cauchyTransform_def, sub_neg_eq_add, neg_add_eq_sub,
        norm_sub_rev]
      have hsub := norm_resolventTransform_sub_le (μ := μs n) hw_im.ne'
        (hz_im.trans_le (hωs_im n z hz_im)).ne'
      simp only [abs_of_pos hw_im, abs_of_pos (hz_im.trans_le (hωs_im n z hz_im)), probReal_univ,
        mul_one] at hsub
      exact hsub.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        ((mul_le_mul_of_nonneg_left hn.le hw_im.le).trans_eq' (mul_comm _ _)))
    have hz₀_c := mul_I_mem_uhpTruncCone one_pos (by positivity : 0 < β₀ + 1) (lt_add_one β₀)
    obtain ⟨q, hq_diff, hq_eq, hq_conv⟩ := TauCeti.vitali_of_tendsto
      UpperHalfPlane.isOpen_upperHalfPlaneSet isPreconnected_uhp
      (fun n ↦ differentiableOn_cauchyTransform) hloc
      (uhpTruncCone_subset_upperHalfPlaneSet hβ₀.le)
      (uhpTruncCone_subset_upperHalfPlaneSet hβ₀.le hz₀_c)
      (accPt_of_isOpen (isOpen_uhpTruncCone 1 β₀) hz₀_c) hpt
    exact hq_conv.congr_right fun z hz ↦ eqOn_uhp_of_cone hq_diff (fun w (hw : 0 < w.im) ↦
      (differentiableAt_inv fun h0 ↦ by simp [h0] at hw).differentiableWithinAt)
      one_pos hβ₀.le hq_eq hz
  have hK_loc : TendstoLocallyUniformlyOn (fun n ↦ selfEnergy (μs n)) (fun _ ↦ 0) atTop
      UpperHalfPlane.upperHalfPlaneSet := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet]
    intro K hK_sub hK_cpt
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simp [TendstoUniformlyOn]
    have hG_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact
      UpperHalfPlane.isOpen_upperHalfPlaneSet).1 hG_uhp K hK_sub hK_cpt
    obtain ⟨w₀, hw₀, hmin⟩ := hK_cpt.exists_isMinOn hK_ne
      ((continuousOn_inv₀.mono fun z hz h0 ↦ by
        have := hK_sub hz; rw [Set.mem_singleton_iff.mp h0] at this; simp at this).norm)
    set c : ℝ := ‖w₀⁻¹‖
    have hc0 : 0 < c := norm_pos_iff.mpr (inv_ne_zero fun h0 ↦ by
      have := hK_sub hw₀; rw [h0] at this; simp at this)
    obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
    rw [Metric.tendstoUniformlyOn_iff] at hG_unif ⊢; intro ε hε
    let δ := min (c / 2) (ε * c / (2 * (R + 1)))
    have hδ : 0 < δ := lt_min (half_pos hc0) (div_pos (mul_pos hε hc0)
      (by linarith [(norm_nonneg _).trans (mem_closedBall_zero_iff.mp (hR hK_ne.some_mem))]))
    filter_upwards [hG_unif δ hδ] with n hn z hz
    have hz_im : 0 < z.im := hK_sub hz
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_im
    have hG0 := cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero (μs n)) hz_im
    have hdz := hn z hz; rw [dist_eq_norm, norm_sub_rev] at hdz
    have hG_lb : c / 2 ≤ ‖cauchyTransform (μs n) z‖ := by
      have := (norm_sub_norm_le z⁻¹ (cauchyTransform (μs n) z)).trans_eq (norm_sub_rev _ _)
      linarith [show c ≤ ‖z⁻¹‖ from hmin hz, hdz, min_le_left (c / 2) (ε * c / (2 * (R + 1)))]
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hz)
    have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR
    rw [dist_eq_norm, zero_sub, norm_neg, selfEnergy_def, recipCauchyTransform_def,
      show z - (cauchyTransform (μs n) z)⁻¹ =
        z * (cauchyTransform (μs n) z - z⁻¹) / cauchyTransform (μs n) z by
        field_simp [hz0, hG0], norm_div, norm_mul]
    calc ‖z‖ * ‖cauchyTransform (μs n) z - z⁻¹‖ / ‖cauchyTransform (μs n) z‖
        < (R * δ) / ‖cauchyTransform (μs n) z‖ := div_lt_div_of_pos_right
          ((mul_le_mul_of_nonneg_right hzR (norm_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left hdz (lt_of_lt_of_le (norm_pos_iff.mpr hz0) hzR)))
          (norm_pos_iff.mpr hG0)
      _ ≤ (R * (ε * c / (2 * (R + 1)))) / (c / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (min_le_right _ _) hR0)
            (by positivity) hG_lb
      _ = ε * (R / (R + 1)) := by field_simp [hc0.ne']
      _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  have hdK_loc : TendstoLocallyUniformlyOn (fun n ↦ deriv (selfEnergy (μs n))) (fun _ ↦ 0) atTop
      UpperHalfPlane.upperHalfPlaneSet := by
    simpa [Function.comp_def] using hK_loc.deriv (Eventually.of_forall fun n ↦
      differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero (μs n)))
      UpperHalfPlane.isOpen_upperHalfPlaneSet
  have htight : IsTightMeasureSet (Set.range μs) := by
    refine isTightMeasureSet_range_of_tendsto_resolventTransform (g := fun z : ℂ ↦ -z⁻¹) ?_
      fun y hy ↦ by
      have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact
        UpperHalfPlane.isOpen_upperHalfPlaneSet).1 hG_uhp {((y : ℂ) * I)}
        (by simp [hy]) isCompact_singleton
      simpa [cauchyTransform_def] using (tendstoUniformlyOn_singleton_iff_tendsto.mp ht).neg
    refine (tendsto_const_nhds (x := (-1 : ℂ))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    field_simp [hy0, I_ne_zero]
  obtain ⟨β₁, hβ₁, _, hd_cone, hspec⟩ :=
    exists_cone_recipCauchyInv_of_isTightMeasureSet μs htight one_pos one_pos
  obtain ⟨βv, _, hφμ_diff⟩ := differentiableOn_voiculescuTransform μ one_pos
  let β := max (max β₁ βv) 1; have hβ : 0 < β := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlin_cone : ∀ n : ℕ, ∀ z ∈ uhpTruncCone 1 β,
      ((n + 1 : ℕ) : ℂ) * voiculescuTransform (μs n) z = voiculescuTransform μ z := fun n z hz ↦ by
    have hinv_n_diff : DifferentiableOn ℂ (recipCauchyInv (μs n)) (uhpTruncCone 1 β₁) := by
      let U := uhpTruncCone (2 * 1 + 1) (β₁ / 2)
      have hU_sub :=
        uhpTruncCone_subset_upperHalfPlaneSet (α := 2 * 1 + 1) (by positivity : 0 ≤ β₁ / 2)
      have hF_inj : Set.InjOn (recipCauchyTransform (μs n)) U := fun w₁ hw₁ w₂ hw₂ heq ↦ by
        by_contra hne
        have hK_le := (convex_uhpTruncCone _ _).norm_image_sub_le_of_norm_deriv_le (fun u hu ↦
          (differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero (μs n))).differentiableAt
            (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hU_sub hu)))
          (hd_cone n) hw₁ hw₂
        have h1 := recipCauchyTransform_eq_sub_selfEnergy (μs n) w₁
        have h2 := recipCauchyTransform_eq_sub_selfEnergy (μs n) w₂
        rw [heq] at h1
        have hsub : w₂ - w₁ = selfEnergy (μs n) w₂ - selfEnergy (μs n) w₁ :=
          by linear_combination -(h1.symm.trans h2)
        rw [← hsub] at hK_le; linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))]
      have hinv_diff := ((differentiableOn_recipCauchyTransform
        (IsProbabilityMeasure.ne_zero (μs n))).mono hU_sub).invFunOn
          (isOpen_uhpTruncCone _ _) hF_inj
      refine (hinv_diff.mono fun w hw ↦
        ⟨recipCauchyInv (μs n) w, (hspec n w hw).2.2.1, (hspec n w hw).2.2.2⟩).congr fun w hw ↦
        (hF_inj.leftInvOn_invFunOn (hspec n w hw).2.2.1).symm.trans
          (congrArg (Function.invFunOn _ U) (hspec n w hw).2.2.2)
    have hphi_n_diff : DifferentiableOn ℂ (fun w ↦ ((n + 1 : ℕ) : ℂ) * voiculescuTransform (μs n) w)
        (uhpTruncCone 1 β) :=
      ((hinv_n_diff.mono (uhpTruncCone_mono le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))
        hβ.le)).sub differentiableOn_id |>.congr fun w _ ↦ voiculescuTransform_def _ w).const_mul _
    obtain ⟨βn, _, hpow⟩ := voiculescuTransform_freeAddConvPow (μs n) (n + 1) one_pos
    exact eqOn_uhpTruncCone_of_sub one_pos le_rfl (le_max_left β βn) (by positivity) hphi_n_diff
      (hφμ_diff.mono (uhpTruncCone_mono le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))
        hβ.le))
      (fun w hw ↦ by
        have hpw := hpow w (uhpTruncCone_mono le_rfl (le_max_right _ _) (by positivity) hw)
        rw [hμs_pow n] at hpw; exact hpw.symm) hz
  let g : ℕ → ℂ → ℂ := fun n z ↦ ((n + 1 : ℕ) : ℂ) * (recipCauchyTransform (μs n) z - z)
  have hg_diff : ∀ n, DifferentiableOn ℂ (g n) UpperHalfPlane.upperHalfPlaneSet := fun n ↦
    ((differentiableOn_recipCauchyTransform (IsProbabilityMeasure.ne_zero (μs n))).sub
      differentiableOn_id).const_mul _
  have hg_im : ∀ n, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (g n z).im := fun n z hz ↦ by
    have him := im_recipCauchyTransform_ge (μ := μs n) hz
    change 0 ≤ (((n + 1 : ℕ) : ℂ) * (recipCauchyTransform (μs n) z - z)).im
    rw [show (((n + 1 : ℕ) : ℂ) * (recipCauchyTransform (μs n) z - z)) =
      (((n + 1 : ℕ) : ℝ) : ℂ) * (recipCauchyTransform (μs n) z - z) by push_cast; rfl,
      Complex.im_ofReal_mul, Complex.sub_im]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hg_pt : ∀ z ∈ uhpTruncCone 1 β,
      Tendsto (fun n ↦ g n z) atTop (𝓝 (-voiculescuTransform μ z)) := fun z hz ↦ by
    have hz₁ := uhpTruncCone_mono le_rfl (le_trans (le_max_left _ _) (le_max_left _ _)) hβ.le hz
    have him : 0 < z.im := hβ.trans (mem_uhpTruncCone_iff.mp hz).1
    let r := z.im / 4; have hr : 0 < r := by positivity
    have hball_sub : Metric.closedBall z r ⊆ UpperHalfPlane.upperHalfPlaneSet := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have := (abs_le.mp ((Complex.abs_im_le_norm (w - z)).trans hw)).1
      rw [Complex.sub_im] at this; change 0 < w.im; dsimp [r] at this; linarith
    have hwn_mem : ∀ᶠ n in atTop,
        z + voiculescuTransform μ z / ((n + 1 : ℕ) : ℂ) ∈ Metric.closedBall z r := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ ‖voiculescuTransform μ z‖ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      filter_upwards [hdiv0.eventually (gt_mem_nhds hr)] with n hn
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_natCast]
      simpa using hn.le
    rw [Metric.tendsto_nhds]; intro ε hε
    set δ := ε / (‖voiculescuTransform μ z‖ + 1); have hδ : 0 < δ := by positivity
    have hdK_ball := Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet).1
        hdK_loc _ hball_sub (isCompact_closedBall z r)) δ hδ
    filter_upwards [hdK_ball, hwn_mem] with n hn hwn
    let w := z + voiculescuTransform μ z / ((n + 1 : ℕ) : ℂ)
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hFw : recipCauchyTransform (μs n) w = z := by
      rw [show w = recipCauchyInv (μs n) z by
        dsimp [w]
        rw [← hlin_cone n z hz, mul_div_cancel_left₀ _ hn1, voiculescuTransform_def]; ring]
      exact (hspec n z hz₁).2.2.2
    have hdiff_g : g n z - (-voiculescuTransform μ z) =
        -((n + 1 : ℕ) : ℂ) * (selfEnergy (μs n) z - selfEnergy (μs n) w) := by
      have h1 := recipCauchyTransform_eq_sub_selfEnergy (μs n) z
      have h2 := recipCauchyTransform_eq_sub_selfEnergy (μs n) w; rw [hFw] at h2
      have hzw : ((n + 1 : ℕ) : ℂ) * (w - z) = voiculescuTransform μ z := by
        dsimp [w]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hn1]
      dsimp only [g]; rw [← hzw, h1, sub_sub_cancel_left]
      have h2' : w - z = selfEnergy (μs n) w := by linear_combination -h2
      rw [h2']; ring
    have hmvt := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le (f := selfEnergy (μs n))
      (fun u hu ↦ (differentiableOn_selfEnergy
        (IsProbabilityMeasure.ne_zero (μs n))).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hball_sub hu)))
      (fun u hu ↦ by simpa [dist_zero_left] using (hn u hu).le) hwn
      (Metric.mem_closedBall_self hr.le)
    have hzw_norm : ‖z - w‖ = ‖voiculescuTransform μ z‖ / ((n : ℝ) + 1) := by
      dsimp [w]; rw [sub_add_cancel_left, norm_neg, norm_div, Complex.norm_natCast]; push_cast; rfl
    rw [dist_eq_norm, hdiff_g, norm_mul, norm_neg, RCLike.norm_natCast]
    push_cast
    calc ((n : ℝ) + 1) * ‖selfEnergy (μs n) z - selfEnergy (μs n) w‖
        ≤ ((n : ℝ) + 1) * (δ * (‖voiculescuTransform μ z‖ / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hmvt.trans_eq (by rw [hzw_norm])) (by positivity)
      _ = ε * (‖voiculescuTransform μ z‖ / (‖voiculescuTransform μ z‖ + 1)) := by
          dsimp [δ]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
      _ < ε := mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).2 (by linarith))
  let z₀ : ℂ := ((β + 1 : ℝ) : ℂ) * I
  have hz₀_cone := mul_I_mem_uhpTruncCone one_pos (by positivity : 0 < β + 1) (lt_add_one β)
  have hz₀ := uhpTruncCone_subset_upperHalfPlaneSet hβ.le hz₀_cone
  obtain ⟨M, hM⟩ := ((hg_pt z₀ hz₀_cone).norm).bddAbove_range
  obtain ⟨ψ, hψ_diff, hψ_eq, hψ_conv⟩ := TauCeti.vitali_of_tendsto
    UpperHalfPlane.isOpen_upperHalfPlaneSet isPreconnected_uhp hg_diff
    (isLocallyBoundedOn_of_im_nonneg g hg_diff hg_im hz₀ fun n ↦ hM ⟨n, rfl⟩)
    (uhpTruncCone_subset_upperHalfPlaneSet hβ.le) hz₀
    (accPt_of_isOpen (isOpen_uhpTruncCone 1 β) hz₀_cone) hg_pt
  refine ⟨fun z ↦ -ψ z, hψ_diff.neg, fun z hz ↦ ?_, 1, one_pos, β, hβ, fun z hz ↦ ?_⟩
  · change (-ψ z).im ≤ 0; rw [Complex.neg_im]
    linarith [ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp
      (hψ_conv.tendsto_at hz)) (Eventually.of_forall fun n ↦ hg_im n z hz)]
  · dsimp only; rw [hψ_eq hz, neg_neg]

private lemma exists_freeLevyKhintchine_of_analytic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet)
    (hφ_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (φ z).im ≤ 0)
    {α β : ℝ} (hα : 0 < α) (hφ_eq : Set.EqOn φ (voiculescuTransform μ) (uhpTruncCone α β)) :
    ∃ (γ : ℝ) (σ : Measure ℝ), IsFiniteMeasure σ ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        φ z = (γ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ := by
  let F : ℂ → ℂ := fun z ↦ -φ z
  obtain ⟨a, b, σ, _, hσ, _, hslope, hrep⟩ := exists_nevanlinna_of_pick hφ_diff.neg fun z hz ↦ by
    change 0 ≤ (-φ z).im; rw [Complex.neg_im]; linarith [hφ_im z hz]
  have hF_zero : Tendsto (fun y : ℝ ↦ F ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 0) := by
    have hlim := (voiculescuTransform_div_tendsto_zero μ hα).comp (Filter.tendsto_inf.2
      ⟨tendsto_comap_iff.2 (tendsto_id.congr fun y ↦ by simp),
        tendsto_principal.2 ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦
          mul_I_mem_uhpTruncCone hα hy hy)⟩)
    have hlim' : Tendsto (fun y : ℝ ↦ -(voiculescuTransform μ ((y : ℂ) * I) / ((y : ℂ) * I)))
        atTop (𝓝 0) := by simpa using hlim.neg
    refine hlim'.congr' ((eventually_gt_atTop (max β 0)).mono fun y hy ↦ ?_)
    dsimp only [F]
    rw [hφ_eq (mul_I_mem_uhpTruncCone hα (lt_of_le_of_lt (le_max_right β 0) hy)
      (lt_of_le_of_lt (le_max_left β 0) hy)), neg_div]
  have hb0 : b = 0 := by exact_mod_cast tendsto_nhds_unique hslope hF_zero
  refine ⟨-a, σ, hσ, fun z hz ↦ ?_⟩
  have hz_rep := hrep z hz
  rw [hb0, Complex.ofReal_zero, zero_mul, add_zero] at hz_rep
  rw [← neg_neg (φ z), show -φ z = (-φ) z from rfl, hz_rep, integral_nevanlinnaKernel_neg_eq]
  push_cast; ring

private lemma nevanlinnaGlobalInverse_probMeasure (a : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ ≠ 0) :
    ∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        recipCauchyTransform τ z = nevanlinnaGlobalInverse a 1 ρ z) ∧
      ∀ {α : ℝ}, 0 < α → ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
        voiculescuTransform τ z = (a : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂ρ := by
  let ω := nevanlinnaGlobalInverse a 1 ρ
  have hω_diff := differentiableOn_nevanlinnaGlobalInverse a 1 one_pos hρ
  have hω_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, z.im ≤ (ω z).im := fun z hz ↦ by
    have hw_im : 0 < (ω z).im :=
      (mem_inversionDomain_iff.mp ((bijOn_nevanlinnaGlobalInverse_uhp a 1 one_pos hρ).mapsTo hz)).1
    have hHz := nevanlinnaDifference_nevanlinnaGlobalInverse a 1 one_pos hρ (le_of_lt hz)
    have him := im_nevanlinnaDifference a 1 ρ (ω z).re hw_im
    rw [Complex.re_add_im (ω z), hHz] at him
    have hnn : 0 ≤ poissonNevanlinnaIntegral ρ (ω z).re (ω z).im := by
      rw [poissonNevanlinnaIntegral_def]; exact integral_nonneg fun s ↦ by positivity
    nlinarith
  obtain ⟨_, b, _, _, _, _, hslope, _⟩ :=
    exists_nevanlinna_of_pick hω_diff fun z hz ↦ le_trans (le_of_lt hz) (hω_im z hz)
  have hy_div : ∀ {y : ℝ}, 0 < y →
      ω ((y : ℂ) * I) / ((y : ℂ) * I) = ((y⁻¹ : ℝ) : ℂ) * (ω ((y : ℂ) * I) * (-I)) :=
    fun {y} hy ↦ by
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
      rw [Complex.ofReal_inv]; field_simp [hy0, I_ne_zero]; rw [I_sq]; ring
  have hb_ge : 1 ≤ b := by
    refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hslope) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Function.comp_apply, hy_div hy, Complex.re_ofReal_mul]
    have him := hω_im ((y : ℂ) * I) (by simpa using hy)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      neg_zero] at him ⊢
    rw [← div_eq_inv_mul, le_div_iff₀ hy, one_mul]; linarith
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb_ge
  have hω_cone : ∀ᶠ y : ℝ in atTop, ω ((y : ℂ) * I) ∈ uhpTruncCone 1 1 := by
    have him_lim : Tendsto (fun y : ℝ ↦ (ω ((y : ℂ) * I) / ((y : ℂ) * I)).im) atTop (𝓝 0) :=
      (by simpa [ω] using Complex.continuous_im.continuousAt.tendsto.comp hslope :
        Tendsto (Complex.im ∘ fun y : ℝ ↦ ω ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 0)).congr
        fun _ ↦ rfl
    filter_upwards [Metric.tendsto_nhds.mp him_lim (b / 4) (by positivity),
      (Complex.continuous_re.continuousAt.tendsto.comp hslope).eventually
        (lt_mem_nhds (by linarith : b / 2 < b)),
      eventually_gt_atTop (1 : ℝ)] with y him_ball hre_lt hy1
    have hy0 : 0 < y := zero_lt_one.trans hy1
    have him_eq : (ω ((y : ℂ) * I) / ((y : ℂ) * I)).im = -(ω ((y : ℂ) * I)).re / y := by
      rw [hy_div hy0, Complex.im_ofReal_mul]; simp [div_eq_inv_mul]
    have hre_eq : (ω ((y : ℂ) * I) / ((y : ℂ) * I)).re = (ω ((y : ℂ) * I)).im / y := by
      rw [hy_div hy0, Complex.re_ofReal_mul]; simp [div_eq_inv_mul]
    rw [Real.dist_eq, sub_zero, him_eq, abs_div, abs_neg, abs_of_pos hy0,
      div_lt_iff₀ hy0] at him_ball
    rw [Function.comp_apply, hre_eq, lt_div_iff₀ hy0] at hre_lt
    have him_ge : y ≤ (ω ((y : ℂ) * I)).im := by
      simpa using hω_im ((y : ℂ) * I) (by simpa using hy0)
    exact mem_uhpTruncCone_iff.mpr ⟨by linarith, by rw [one_mul]; linarith⟩
  have him_top : Tendsto (fun y : ℝ ↦ (ω ((y : ℂ) * I)).im) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
      simpa using hω_im ((y : ℂ) * I) (by simpa using hy)) tendsto_id
  have hnorm_top : Tendsto (fun y : ℝ ↦ ‖ω ((y : ℂ) * I)‖) atTop atTop :=
    tendsto_atTop_mono (fun y ↦ (le_abs_self _).trans (Complex.abs_im_le_norm (ω ((y : ℂ) * I))))
      him_top
  have hH_ratio : Tendsto (fun y : ℝ ↦
      nevanlinnaDifference a 1 ρ (ω ((y : ℂ) * I)) / ω ((y : ℂ) * I)) atTop (𝓝 1) := by
    have hint_lim : Tendsto (fun y : ℝ ↦
        (∫ s, (1 + (s : ℂ) * ω ((y : ℂ) * I)) / (ω ((y : ℂ) * I) - (s : ℂ)) ∂ρ) /
          ω ((y : ℂ) * I)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun y : ℝ ↦ ∫ s, ((1 + (s : ℂ) * ω ((y : ℂ) * I)) /
          (ω ((y : ℂ) * I) - (s : ℂ))) / ω ((y : ℂ) * I) ∂ρ)
          atTop (𝓝 (∫ _ : ℝ, (0 : ℂ) ∂ρ)) := by
        refine tendsto_integral_filter_of_dominated_convergence (μ := ρ) (bound := fun _ ↦ (3 : ℝ))
          (Eventually.of_forall fun _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
          ?_ (integrable_const 3) (ae_of_all _ fun s ↦ ?_)
        · filter_upwards [hω_cone] with y hy; refine ae_of_all _ fun s ↦ ?_
          set w := ω ((y : ℂ) * I); have hw1 : 1 < w.im := (mem_uhpTruncCone_iff.mp hy).1
          have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0] at hw1; simp at hw1; linarith
          have hws : w - (s : ℂ) ≠ 0 := fun h0 ↦ by
            have := congrArg Complex.im h0; simp at this; linarith
          rw [show ((1 + (s : ℂ) * w) / (w - (s : ℂ))) / w =
              (w * (w - (s : ℂ)))⁻¹ + (s : ℂ) / (w - (s : ℂ)) by field_simp [hw0, hws]]
          have him : w.im ≤ ‖w - (s : ℂ)‖ := by
            simpa [abs_of_pos (by linarith : 0 < w.im)] using Complex.abs_im_le_norm (w - (s : ℂ))
          have hw_im : 1 ≤ ‖w‖ := hw1.le.trans (by
            simpa [abs_of_pos (by linarith : 0 < w.im)] using Complex.abs_im_le_norm w)
          have h1 : ‖(w * (w - (s : ℂ)))⁻¹‖ ≤ 1 := by
            rw [norm_inv, norm_mul]; exact inv_le_one_of_one_le₀ (by nlinarith [hw1, him])
          have h2 : ‖(s : ℂ) / (w - (s : ℂ))‖ ≤ 2 := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (norm_pos_iff.mpr hws)]
            have hre : |s - w.re| ≤ ‖w - (s : ℂ)‖ := by
              rw [abs_sub_comm]; simpa using Complex.abs_re_le_norm (w - (s : ℂ))
            have htri : |s| ≤ |s - w.re| + |w.re| :=
              by simpa only [sub_add_cancel] using abs_add_le (s - w.re) w.re
            have hre_lt : |w.re| < w.im := by simpa using (mem_uhpTruncCone_iff.mp hy).2
            linarith
          exact (norm_add_le _ _).trans (by linarith)
        · have hws_top : Tendsto (fun y : ℝ ↦ ‖ω ((y : ℂ) * I) - (s : ℂ)‖) atTop atTop :=
            tendsto_atTop_mono (fun y ↦ (le_abs_self _).trans
              (by simpa using Complex.abs_im_le_norm (ω ((y : ℂ) * I) - (s : ℂ)))) him_top
          have h1 : Tendsto (fun y : ℝ ↦
              ((ω ((y : ℂ) * I) * (ω ((y : ℂ) * I) - (s : ℂ)))⁻¹)) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_inv, norm_mul]
            exact tendsto_inv_atTop_zero.comp (hnorm_top.atTop_mul_atTop₀ hws_top)
          have h2 : Tendsto (fun y : ℝ ↦ (s : ℂ) / (ω ((y : ℂ) * I) - (s : ℂ))) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            simp_rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
            simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hws_top)
          have hsum : Tendsto (fun y : ℝ ↦ (ω ((y : ℂ) * I) * (ω ((y : ℂ) * I) - (s : ℂ)))⁻¹ +
              (s : ℂ) / (ω ((y : ℂ) * I) - (s : ℂ))) atTop (𝓝 0) := by simpa using h1.add h2
          refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
          have hy_im : 0 < (ω ((y : ℂ) * I)).im := by
            have := hω_im ((y : ℂ) * I) (by simpa using hy); simp at this; linarith
          have hw0 : ω ((y : ℂ) * I) ≠ 0 := fun h0 ↦ by simp [h0] at hy_im
          have hws0 : ω ((y : ℂ) * I) - (s : ℂ) ≠ 0 := fun h0 ↦ by
            have := congrArg Complex.im h0; simp at this; linarith
          field_simp [hw0, hws0]
      rw [integral_zero] at hdom; exact hdom.congr fun y ↦ by rw [integral_div]
    have ha_lim : Tendsto (fun y : ℝ ↦ (a : ℂ) / ω ((y : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_div, div_eq_mul_inv]
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnorm_top)
    have hsum : Tendsto (fun y : ℝ ↦ (a : ℂ) / ω ((y : ℂ) * I) + 1 +
        (∫ s, (1 + (s : ℂ) * ω ((y : ℂ) * I)) / (ω ((y : ℂ) * I) - (s : ℂ)) ∂ρ) /
          ω ((y : ℂ) * I)) atTop (𝓝 1) := by
      simpa using (ha_lim.add (tendsto_const_nhds (x := (1 : ℂ)))).add hint_lim
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    have hw_im : 0 < (ω ((y : ℂ) * I)).im := by
      have := hω_im ((y : ℂ) * I) (by simpa using hy); simp at this; linarith
    have hw0 : ω ((y : ℂ) * I) ≠ 0 := fun h0 ↦ by simp [h0] at hw_im
    dsimp only; rw [nevanlinnaDifference_eq_add_integral, Complex.ofReal_one, one_mul, add_div,
      add_div, div_self hw0]
  have hH_inv : Tendsto (fun y : ℝ ↦
      nevanlinnaDifference a 1 ρ (ω ((y : ℂ) * I)) / ω ((y : ℂ) * I)) atTop (𝓝 (b : ℂ)⁻¹) :=
    (hslope.inv₀ (Complex.ofReal_ne_zero.2 hb0.ne')).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
        dsimp only
        rw [inv_div, nevanlinnaDifference_nevanlinnaGlobalInverse a 1 one_pos hρ (by simp [hy.le])])
  have hb_eq : (b : ℂ) = 1 := inv_inj.mp ((tendsto_nhds_unique hH_inv hH_ratio).trans inv_one.symm)
  rw [hb_eq] at hslope
  obtain ⟨τ, ⟨hτ_prob, hτ_eq⟩, _⟩ :=
    existsUnique_isProbabilityMeasure_recipCauchyTransform_eq hω_diff hω_im hslope
  refine ⟨τ, hτ_prob, fun z hz ↦ hτ_eq z hz, fun {α} hα ↦ ?_⟩
  obtain ⟨β, hβ, hinv_eq⟩ := recipCauchyTransform_recipCauchyInv τ hα
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  let w := recipCauchyInv τ z
  have hz_im : 0 < z.im := hβ.trans (mem_uhpTruncCone_iff.mp hz).1
  have hw_im : 0 < w.im := im_pos_of_im_recipCauchyTransform_pos ((hinv_eq z hz).symm ▸ hz_im)
  have hHw : nevanlinnaDifference a 1 ρ z = w := by
    rw [← hinv_eq z hz, hτ_eq w hw_im]
    exact nevanlinnaDifference_nevanlinnaGlobalInverse a 1 one_pos hρ hw_im.le
  rw [voiculescuTransform_def, show recipCauchyInv τ z = w from rfl, ← hHw,
    nevanlinnaDifference_eq_add_integral, Complex.ofReal_one, one_mul]
  ring

private lemma exists_freeInfDiv_of_freeLevyKhintchine {μ : Measure ℝ} [hμ : IsProbabilityMeasure μ]
    {γ : ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ] {α β : ℝ} (hα : 0 < α) (_hβ : 0 < β)
    (hrep : ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform μ z = (γ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ) :
    IsFreeInfDiv μ := by
  refine ⟨hμ, fun n hn ↦ ?_⟩
  by_cases hσ : σ = 0
  · refine ⟨Measure.dirac (γ / (n : ℝ)), inferInstance, ?_⟩
    rw [freeAddConvPow_dirac, mul_div_cancel₀ γ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))]
    refine Measure.ext_of_voiculescuTransform_imag (β := max β (4 * |γ| + 1)) fun y hy ↦ ?_
    have hy0 : 0 < y := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 4 * |γ| + 1)
      (lt_of_le_of_lt (le_max_right _ _) hy)
    rw [voiculescuTransform_dirac γ (by simp [hy0])
      (by simpa using (by linarith [le_max_right β (4 * |γ| + 1)] : 4 * |γ| ≤ y)),
      hrep _ (mul_I_mem_uhpTruncCone hα hy0 (lt_of_le_of_lt (le_max_left _ _) hy)),
      hσ, integral_zero_measure, add_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let σn : Measure ℝ := ENNReal.ofReal ((n : ℝ)⁻¹) • σ
    have : IsFiniteMeasure σn := ⟨by
      dsimp only [σn]; rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ univ)⟩
    have hσn_ne : σn ≠ 0 := fun h0 ↦ by
      have h0' : σn univ = 0 := by rw [h0]; rfl
      dsimp only [σn] at h0'
      rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero,
        eq_false (not_le.mpr (inv_pos.mpr hn_pos)), false_or, Measure.measure_univ_eq_zero] at h0'
      exact hσ h0'
    obtain ⟨μn, hμn_prob, _, hμn_phi⟩ := nevanlinnaGlobalInverse_probMeasure (γ / n) hσn_ne
    refine ⟨μn, hμn_prob, ?_⟩
    obtain ⟨β₁, _, hμn_cone⟩ := hμn_phi one_pos
    obtain ⟨β₂, _, hpow⟩ := voiculescuTransform_freeAddConvPow μn n one_pos
    refine Measure.ext_of_voiculescuTransform_imag (β := max (max β₁ β₂) (max β 0)) fun y hy ↦ ?_
    have hy0 : 0 < y := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hy
    rw [hpow _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hy)),
      hμn_cone _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hy)),
      hrep _ (mul_I_mem_uhpTruncCone hα hy0
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hy))]
    dsimp only [σn]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le),
      Complex.real_smul, mul_add]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    push_cast; field_simp [hnc]
    congr 1; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); ring

/-- **Bercovici–Voiculescu characterization of `⊞`-infinite divisibility** (`TFAE`):
for a Borel probability measure `μ` on `ℝ`, `⊞`-infinite divisibility, existence of a
holomorphic extension of `φ_μ` to `ℂ⁺` with `Im ≤ 0`, and the free Lévy–Khintchine integral
representation are equivalent. -/
theorem isFreeInfDiv_tfae (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    List.TFAE
      [IsFreeInfDiv μ,
       ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet ∧
         (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (φ z).im ≤ 0) ∧
         (∃ α > 0, ∃ β > 0, Set.EqOn φ (voiculescuTransform μ) (uhpTruncCone α β)),
       ∃ γ : ℝ, ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
         (∃ α > 0, ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
           voiculescuTransform μ z = (γ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ)] := by
  tfae_have 1 → 2 := exists_analytic_voiculescuTransform_of_isFreeInfDiv
  tfae_have 2 → 3 := by
    rintro ⟨φ, hφ_diff, hφ_im, α, hα, β, hβ, hφ_eq⟩
    obtain ⟨γ, σ, hσ, hrep⟩ := exists_freeLevyKhintchine_of_analytic hφ_diff hφ_im hα hφ_eq
    refine ⟨γ, σ, hσ, α, hα, max β 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z hz ↦ ?_⟩
    have hz_β := uhpTruncCone_mono le_rfl (le_max_left _ _) (lt_of_lt_of_le one_pos
      (le_max_right _ _)).le hz
    rw [← hφ_eq hz_β]
    exact hrep z (uhpTruncCone_subset_upperHalfPlaneSet (by positivity) hz)
  tfae_have 3 → 1 := by
    rintro ⟨γ, σ, hσ, α, hα, β, hβ, hrep⟩
    exact exists_freeInfDiv_of_freeLevyKhintchine hα hβ hrep
  tfae_finish

/-- Analytic-extension characterization of `IsFreeInfDiv`. -/
theorem isFreeInfDiv_iff_exists_analytic_voiculescuTransform (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    IsFreeInfDiv μ ↔
      ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet ∧
        (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (φ z).im ≤ 0) ∧
        (∃ α > 0, ∃ β > 0, Set.EqOn φ (voiculescuTransform μ) (uhpTruncCone α β)) :=
  (isFreeInfDiv_tfae μ).out 1 2

/-- Free Lévy–Khintchine integral characterization of `IsFreeInfDiv`. -/
theorem isFreeInfDiv_iff_exists_freeLevyKhintchine (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsFreeInfDiv μ ↔
      ∃ γ : ℝ, ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
        (∃ α > 0, ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
          voiculescuTransform μ z = (γ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ) :=
  (isFreeInfDiv_tfae μ).out 1 3

private lemma exists_freeLevyKhintchine_pair {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    ∃ p : ℝ × Measure ℝ, IsFiniteMeasure p.2 ∧
      ∃ α > 0, ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
        voiculescuTransform μ z = (p.1 : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂p.2 := by
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨γ, σ, hσ, α, hα, β, hβ, hrep⟩ :=
    (isFreeInfDiv_iff_exists_freeLevyKhintchine μ).mp hμ
  exact ⟨(γ, σ), hσ, α, hα, β, hβ, hrep⟩

private noncomputable def freeLevyKhintchinePair (μ : Measure ℝ) : ℝ × Measure ℝ :=
  @dite _ (IsFreeInfDiv μ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_freeLevyKhintchine_pair h))
    (fun _ ↦ (0, 0))

/-- The **free drift** `γ_μ` in the free Lévy–Khintchine representation of a `⊞`-infinitely
divisible measure `μ` (returning `0` if `¬ IsFreeInfDiv μ`). -/
def freeDrift (μ : Measure ℝ) : ℝ := (freeLevyKhintchinePair μ).1

/-- The **free Lévy measure** `σ_μ` in the free Lévy–Khintchine representation of a `⊞`-infinitely
divisible measure `μ` (returning `0` if `¬ IsFreeInfDiv μ`). -/
def freeLevyMeasure (μ : Measure ℝ) : Measure ℝ := (freeLevyKhintchinePair μ).2

/-- The free Lévy measure `freeLevyMeasure μ` is always a finite measure on `ℝ`. -/
instance isFiniteMeasure_freeLevyMeasure (μ : Measure ℝ) : IsFiniteMeasure (freeLevyMeasure μ) := by
  dsimp only [freeLevyMeasure, freeLevyKhintchinePair]
  by_cases h : IsFreeInfDiv μ
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_freeLevyKhintchine_pair h)).1
  · rw [dite_eq_right h]; infer_instance

/-- Default value of `freeDrift μ` when `¬ IsFreeInfDiv μ`. -/
theorem freeDrift_of_not_isFreeInfDiv {μ : Measure ℝ} (h : ¬ IsFreeInfDiv μ) :
    freeDrift μ = 0 := by
  dsimp only [freeDrift, freeLevyKhintchinePair]; rw [dite_eq_right h]

/-- The free drift of the zero measure is `0`. -/
@[simp]
theorem freeDrift_zero : freeDrift 0 = 0 :=
  freeDrift_of_not_isFreeInfDiv not_isFreeInfDiv_zero

/-- Default value of `freeLevyMeasure μ` when `¬ IsFreeInfDiv μ`. -/
theorem freeLevyMeasure_of_not_isFreeInfDiv {μ : Measure ℝ} (h : ¬ IsFreeInfDiv μ) :
    freeLevyMeasure μ = 0 := by
  dsimp only [freeLevyMeasure, freeLevyKhintchinePair]; rw [dite_eq_right h]

/-- The free Lévy measure of the zero measure is `0`. -/
@[simp]
theorem freeLevyMeasure_zero : freeLevyMeasure 0 = 0 :=
  freeLevyMeasure_of_not_isFreeInfDiv not_isFreeInfDiv_zero

/-- The extended Voiculescu transform `φ_μ(z) = γ_μ + ∫ (1 + s z) / (z - s) dσ_μ(s)` (defined
for all `μ : Measure ℝ` and `z : ℂ`, returning `0` when `¬ IsFreeInfDiv μ`). -/
def freePhi (μ : Measure ℝ) (z : ℂ) : ℂ :=
  (freeDrift μ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂(freeLevyMeasure μ)

/-- Definitional formula for `ProbabilityTheory.freePhi`. -/
theorem freePhi_def (μ : Measure ℝ) (z : ℂ) :
    freePhi μ z =
      (freeDrift μ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂(freeLevyMeasure μ) := by
  rw [freePhi]

/-- Default value of `freePhi μ z` when `¬ IsFreeInfDiv μ`. -/
theorem freePhi_of_not_isFreeInfDiv {μ : Measure ℝ} (h : ¬ IsFreeInfDiv μ) (z : ℂ) :
    freePhi μ z = 0 := by
  rw [freePhi_def, freeDrift_of_not_isFreeInfDiv h, freeLevyMeasure_of_not_isFreeInfDiv h,
    Complex.ofReal_zero, integral_zero_measure, add_zero]

/-- The extended Voiculescu transform of the zero measure is `0`. -/
@[simp]
theorem freePhi_zero (z : ℂ) : freePhi 0 z = 0 :=
  freePhi_of_not_isFreeInfDiv not_isFreeInfDiv_zero z

private lemma freePhi_eq_nevanlinnaDifference_sub (γ : ℝ) (σ : Measure ℝ) (z : ℂ) :
    (γ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ =
      nevanlinnaDifference γ 1 σ z - z := by
  rw [nevanlinnaDifference_eq_add_integral, Complex.ofReal_one, one_mul]; ring

/-- Holomorphy of `freePhi μ` on the open upper half-plane `ℂ⁺`. -/
theorem differentiableOn_freePhi (μ : Measure ℝ) :
    DifferentiableOn ℂ (freePhi μ) UpperHalfPlane.upperHalfPlaneSet := by
  refine ((differentiableOn_nevanlinnaDifference (freeDrift μ) 1 (freeLevyMeasure μ)).sub
    differentiableOn_id).congr fun z _ ↦ ?_
  rw [freePhi_def, freePhi_eq_nevanlinnaDifference_sub]; rfl

/-- Nonpositivity of the imaginary part of `freePhi μ` on `ℂ⁺`: `Im φ_μ(z) ≤ 0`. -/
theorem im_freePhi_nonpos (μ : Measure ℝ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (freePhi μ z).im ≤ 0 := by
  have him : 0 < z.im := hz
  have h1 := im_nevanlinnaDifference (freeDrift μ) 1 (freeLevyMeasure μ) z.re him
  rw [Complex.re_add_im z] at h1
  have hnn : 0 ≤ poissonNevanlinnaIntegral (freeLevyMeasure μ) z.re z.im := by
    rw [poissonNevanlinnaIntegral_def]; exact integral_nonneg fun s ↦ by positivity
  rw [freePhi_def, freePhi_eq_nevanlinnaDifference_sub, Complex.sub_im, h1]
  nlinarith

/-- On any truncated Stolz cone aperture `α > 0`, `voiculescuTransform μ` agrees with `freePhi μ`
at sufficiently high height `β > 0`. -/
theorem voiculescuTransform_eq_freePhi {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β, voiculescuTransform μ z = freePhi μ z := by
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨_, α₀, hα₀, β₀, _, hrep⟩ := by
    have hspec := Classical.choose_spec (exists_freeLevyKhintchine_pair hμ)
    have h1 : freeDrift μ = (Classical.choose (exists_freeLevyKhintchine_pair hμ)).1 := by
      dsimp only [freeDrift, freeLevyKhintchinePair]; rw [dite_eq_left hμ]
    have h2 : freeLevyMeasure μ = (Classical.choose (exists_freeLevyKhintchine_pair hμ)).2 := by
      dsimp only [freeLevyMeasure, freeLevyKhintchinePair]; rw [dite_eq_left hμ]
    rwa [← h1, ← h2] at hspec
  obtain ⟨β₁, _, hφ_diff⟩ := differentiableOn_voiculescuTransform μ hα
  let β := max (max β₀ β₁) 1
  have hβ : 0 < β := lt_of_lt_of_le one_pos (le_max_right _ _)
  let B := max β β₀
  refine ⟨β, hβ, eqOn_uhpTruncCone_of_sub (lt_min hα hα₀) (min_le_left _ _) (le_max_left _ _)
    (by positivity)
    (hφ_diff.mono (uhpTruncCone_mono le_rfl (le_trans (le_max_right _ _) (le_max_left _ _)) hβ.le))
    ((differentiableOn_freePhi μ).mono (uhpTruncCone_subset_upperHalfPlaneSet hβ.le))
    (fun w hw ↦ by
      rw [freePhi_def]
      exact hrep w (uhpTruncCone_mono (min_le_right _ _) (le_max_right _ _) (by positivity) hw))⟩

/-- **Free Lévy–Khintchine formula on truncated Stolz cones** for `IsFreeInfDiv μ`. -/
theorem voiculescuTransform_eq_freeLevyKhintchine {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform μ z =
        (freeDrift μ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂(freeLevyMeasure μ) := by
  simpa only [freePhi_def] using voiculescuTransform_eq_freePhi hμ hα

/-- **Uniqueness of the free Lévy–Khintchine parameters** `(freeDrift μ, freeLevyMeasure μ)`. -/
theorem eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {γ : ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hrep : ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform μ z = (γ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ) :
    γ = freeDrift μ ∧ σ = freeLevyMeasure μ := by
  have hμ : IsFreeInfDiv μ := exists_freeInfDiv_of_freeLevyKhintchine hα hβ hrep
  obtain ⟨β₁, _, hfree⟩ := voiculescuTransform_eq_freeLevyKhintchine hμ hα
  let B := max (max β β₁) 1
  let F₁ : ℂ → ℂ := fun z ↦ -((γ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ)
  let F₂ : ℂ → ℂ := fun z ↦ -freePhi μ z
  have hF₁_diff : DifferentiableOn ℂ F₁ UpperHalfPlane.upperHalfPlaneSet :=
    (((differentiableOn_nevanlinnaDifference γ 1 σ).sub differentiableOn_id).neg).congr
      fun z _ ↦ by dsimp only [F₁]; rw [freePhi_eq_nevanlinnaDifference_sub]; rfl
  have hF_eq : Set.EqOn F₁ F₂ UpperHalfPlane.upperHalfPlaneSet :=
    eqOn_uhp_of_cone hF₁_diff (differentiableOn_freePhi μ).neg hα
      (by positivity : 0 ≤ B) fun w hw ↦ by
      dsimp only [F₁, F₂]
      rw [freePhi_def, ← hrep w (uhpTruncCone_mono le_rfl (le_trans (le_max_left _ _)
        (le_max_left _ _)) (by positivity) hw), ← hfree w (uhpTruncCone_mono le_rfl
        (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity) hw)]
  have hrep1 : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F₁ z = ((-γ : ℝ) : ℂ) + (0 : ℝ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂σ := fun z _ ↦ by
    dsimp only [F₁]; rw [integral_nevanlinnaKernel_neg_eq]; push_cast; ring
  have hrep2 : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F₁ z = ((-freeDrift μ : ℝ) : ℂ) + (0 : ℝ) * z +
        ∫ s, TauCeti.nevanlinnaKernel z s ∂(freeLevyMeasure μ) := fun z hz ↦ by
    rw [hF_eq hz]; dsimp only [F₂]
    rw [freePhi_def, integral_nevanlinnaKernel_neg_eq]; push_cast; ring
  obtain ⟨hγ, _, hσ⟩ := nevanlinna_unique_of_eq hrep1 hrep2
  exact ⟨by linarith, hσ⟩

/-- Characterization of degenerate `⊞`-infinitely divisible measures: `freeLevyMeasure μ = 0` iff
`μ = Measure.dirac (freeDrift μ)`. -/
theorem freeLevyMeasure_eq_zero_iff {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    freeLevyMeasure μ = 0 ↔ μ = Measure.dirac (freeDrift μ) := by
  have : IsProbabilityMeasure μ := hμ.1
  constructor
  · intro h0
    obtain ⟨β, _, hfree⟩ := voiculescuTransform_eq_freeLevyKhintchine hμ one_pos
    refine Measure.ext_of_voiculescuTransform_imag (β := max β (4 * |freeDrift μ| + 1))
      fun y hy ↦ ?_
    have hy0 : 0 < y := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 4 * |freeDrift μ| + 1)
      (lt_of_le_of_lt (le_max_right _ _) hy)
    rw [hfree _ (mul_I_mem_uhpTruncCone one_pos hy0 (lt_of_le_of_lt (le_max_left _ _) hy)),
      h0, integral_zero_measure, add_zero, voiculescuTransform_dirac (freeDrift μ) (by simp [hy0])
        (by simpa using (by linarith [le_max_right β (4 * |freeDrift μ| + 1)] :
          4 * |freeDrift μ| ≤ y))]
  · intro hdirac
    exact (eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq (σ := (0 : Measure ℝ))
      one_pos (by positivity : 0 < 4 * |freeDrift μ| + 1) fun z hz ↦ by
      have hzm := (mem_uhpTruncCone_iff.mp hz).1
      conv_lhs => rw [hdirac]
      rw [voiculescuTransform_dirac (freeDrift μ) (by linarith [abs_nonneg (freeDrift μ)])
        (by linarith), integral_zero_measure, add_zero]).2.symm

/-- The free drift of `Measure.dirac c` is `c`. -/
@[simp]
theorem freeDrift_dirac (c : ℝ) : freeDrift (Measure.dirac c) = c :=
  (eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq (σ := (0 : Measure ℝ))
    one_pos (by positivity : 0 < 4 * |c| + 1) fun z hz ↦ by
    have hzm := (mem_uhpTruncCone_iff.mp hz).1
    rw [voiculescuTransform_dirac c (by linarith [abs_nonneg c]) (by linarith),
      integral_zero_measure, add_zero]).1.symm

/-- The free Lévy measure of `Measure.dirac c` is `0`. -/
@[simp]
theorem freeLevyMeasure_dirac (c : ℝ) : freeLevyMeasure (Measure.dirac c) = 0 := by
  rw [freeLevyMeasure_eq_zero_iff (isFreeInfDiv_dirac c), freeDrift_dirac]

/-- The extended Voiculescu transform of `Measure.dirac c` is the constant `c`. -/
@[simp]
theorem freePhi_dirac (c : ℝ) (z : ℂ) : freePhi (Measure.dirac c) z = (c : ℂ) := by
  rw [freePhi_def, freeDrift_dirac, freeLevyMeasure_dirac, integral_zero_measure, add_zero]

/-- Existence of a `⊞`-infinitely divisible Borel probability measure `μ` on `ℝ` with
prescribed free drift `freeDrift μ = γ` and finite free Lévy measure `freeLevyMeasure μ = σ`.
-/
theorem exists_isFreeInfDiv_with_freeLevyKhintchine (γ : ℝ) {σ : Measure ℝ}
    [IsFiniteMeasure σ] :
    ∃ μ : Measure ℝ, IsFreeInfDiv μ ∧ freeDrift μ = γ ∧ freeLevyMeasure μ = σ := by
  by_cases hσ : σ = 0
  · exact ⟨Measure.dirac γ, isFreeInfDiv_dirac γ, freeDrift_dirac γ,
      by rw [freeLevyMeasure_dirac, hσ]⟩
  · obtain ⟨τ, _, _, hτ_phi⟩ := nevanlinnaGlobalInverse_probMeasure γ hσ
    obtain ⟨β, hβ, hrep⟩ := hτ_phi one_pos
    have huniq := eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq one_pos hβ hrep
    exact ⟨τ, (isFreeInfDiv_iff_exists_freeLevyKhintchine τ).mpr
      ⟨γ, σ, inferInstance, 1, one_pos, β, hβ, hrep⟩, huniq.1.symm, huniq.2.symm⟩

/-! ### Section 3: Global Extension, Regularity, and Bernoulli Counterexample -/

/-- For a nondegenerate `⊞`-infinitely divisible measure `μ` (`freeLevyMeasure μ ≠ 0`),
`recipCauchyTransform μ` coincides on `ℂ⁺` with the global inverse
`nevanlinnaGlobalInverse (freeDrift μ) 1 (freeLevyMeasure μ)`. -/
theorem recipCauchyTransform_eq_nevanlinnaGlobalInverse_of_isFreeInfDiv {μ : Measure ℝ}
    (hμ : IsFreeInfDiv μ) (hσ : freeLevyMeasure μ ≠ 0)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    recipCauchyTransform μ z =
      nevanlinnaGlobalInverse (freeDrift μ) 1 (freeLevyMeasure μ) z := by
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨τ, hτ_prob, hτ_F, hτ_phi⟩ := nevanlinnaGlobalInverse_probMeasure (freeDrift μ) hσ
  obtain ⟨β₁, _, hφ₁⟩ := hτ_phi one_pos
  obtain ⟨β₂, _, hφ₂⟩ := voiculescuTransform_eq_freeLevyKhintchine hμ one_pos
  have hτ_eq : τ = μ := Measure.ext_of_voiculescuTransform_imag (β := max (max β₁ β₂) 1)
    fun y hy ↦ by
    have hy0 : 0 < y := one_pos.trans (lt_of_le_of_lt (le_max_right (max β₁ β₂) 1) hy)
    rw [hφ₁ _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hy)),
      hφ₂ _ (mul_I_mem_uhpTruncCone one_pos hy0
        (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hy))]
  rw [hτ_eq] at hτ_F; exact hτ_F z hz

/-- Global extension properties of `recipCauchyTransform μ` on `ℂ⁺ ∪ ℝ` for nondegenerate
`⊞`-infinitely divisible measures `μ`. -/
theorem nevanlinnaGlobalInverse_extension_of_isFreeInfDiv {μ : Measure ℝ}
    (hμ : IsFreeInfDiv μ) (hσ : freeLevyMeasure μ ≠ 0) :
    let ω := nevanlinnaGlobalInverse (freeDrift μ) 1 (freeLevyMeasure μ)
    Set.EqOn (recipCauchyTransform μ) ω UpperHalfPlane.upperHalfPlaneSet ∧
      ContinuousOn ω {z : ℂ | 0 ≤ z.im} ∧
      Set.BijOn ω {z : ℂ | 0 ≤ z.im}
        (closure (inversionDomain (freeDrift μ) 1 (freeLevyMeasure μ))) ∧
      ω '' (Complex.ofReal '' Set.univ) =
        frontier (inversionDomain (freeDrift μ) 1 (freeLevyMeasure μ)) ∧
      Tendsto (fun z : ℂ ↦ ‖ω z‖)
        (Filter.comap Norm.norm atTop ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) atTop :=
  ⟨fun _ hz ↦ recipCauchyTransform_eq_nevanlinnaGlobalInverse_of_isFreeInfDiv hμ hσ hz,
    continuousOn_nevanlinnaGlobalInverse (freeDrift μ) 1 one_pos hσ,
    bijOn_nevanlinnaGlobalInverse_closure (freeDrift μ) 1 one_pos hσ,
    image_nevanlinnaGlobalInverse_ofReal (freeDrift μ) 1 one_pos hσ,
    tendsto_norm_nevanlinnaGlobalInverse_atTop (freeDrift μ) 1 one_pos hσ⟩

/-- Injectivity of `recipCauchyTransform μ` on `ℂ⁺` for every `IsFreeInfDiv μ`. -/
theorem injOn_recipCauchyTransform_of_isFreeInfDiv {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    Set.InjOn (recipCauchyTransform μ) UpperHalfPlane.upperHalfPlaneSet := by
  by_cases hσ : freeLevyMeasure μ = 0
  · have hdirac := (freeLevyMeasure_eq_zero_iff hμ).mp hσ
    intro z₁ _ z₂ _ heq
    rw [hdirac, recipCauchyTransform_dirac, recipCauchyTransform_dirac] at heq
    exact sub_left_injective heq
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [recipCauchyTransform_eq_nevanlinnaGlobalInverse_of_isFreeInfDiv hμ hσ hz₁,
      recipCauchyTransform_eq_nevanlinnaGlobalInverse_of_isFreeInfDiv hμ hσ hz₂] at heq
    exact (bijOn_nevanlinnaGlobalInverse_uhp (freeDrift μ) 1 one_pos hσ).injOn hz₁ hz₂ heq

/-- Functional inversion identity `F_μ(z) + φ_μ(F_μ(z)) = z` on all of `ℂ⁺` for `IsFreeInfDiv μ`. -/
theorem recipCauchyTransform_add_freePhi_of_isFreeInfDiv {μ : Measure ℝ}
    (hμ : IsFreeInfDiv μ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    recipCauchyTransform μ z + freePhi μ (recipCauchyTransform μ z) = z := by
  by_cases hσ : freeLevyMeasure μ = 0
  · have hdirac := (freeLevyMeasure_eq_zero_iff hμ).mp hσ
    have hF : recipCauchyTransform μ z = z - (freeDrift μ : ℂ) := by
      conv_lhs => rw [hdirac, recipCauchyTransform_dirac]
    rw [freePhi_def, hσ, integral_zero_measure, add_zero, hF]
    ring
  · rw [freePhi_def, freePhi_eq_nevanlinnaDifference_sub,
      recipCauchyTransform_eq_nevanlinnaGlobalInverse_of_isFreeInfDiv hμ hσ hz,
      add_sub_cancel,
      nevanlinnaDifference_nevanlinnaGlobalInverse (freeDrift μ) 1 one_pos hσ (le_of_lt hz)]

private lemma mem_zero_boundary_of_tendsto_neg_im {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    (hσ : freeLevyMeasure μ ≠ 0) {x : ℝ}
    (htop : Tendsto (fun η : ℝ ↦ -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)).im)
      (𝓝[>] (0 : ℝ)) atTop) :
    nevanlinnaGlobalInverse (freeDrift μ) 1 (freeLevyMeasure μ) (x : ℂ) = 0 := by
  let ω := nevanlinnaGlobalInverse (freeDrift μ) 1 (freeLevyMeasure μ)
  have hnorm_top :
      Tendsto (fun η : ℝ ↦ ‖cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)‖) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun η ↦ (le_abs_self _).trans (by
      simpa using Complex.abs_im_le_norm (cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)))) htop
  have hF_zero : Tendsto (fun η : ℝ ↦ recipCauchyTransform μ ((x : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [recipCauchyTransform_def, norm_inv]
    exact tendsto_inv_atTop_zero.comp hnorm_top
  have hω_cont : ContinuousWithinAt ω {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    continuousOn_nevanlinnaGlobalInverse (freeDrift μ) 1 one_pos hσ (x : ℂ) (by simp)
  have harg : Tendsto (fun η : ℝ ↦ (x : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝[ {z : ℂ | 0 ≤ z.im} ] x) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using (tendsto_const_nhds (x := (x : ℂ))).add
        (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const I),
      eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by simp [hη.le]⟩
  have hω_lim : Tendsto (fun η : ℝ ↦ ω ((x : ℂ) + (η : ℂ) * I)) (𝓝[>] 0) (𝓝 (ω (x : ℂ))) :=
    hω_cont.tendsto.comp harg
  have hω_lim' : Tendsto (fun η : ℝ ↦ ω ((x : ℂ) + (η : ℂ) * I)) (𝓝[>] 0) (𝓝 0) :=
    hF_zero.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦
      recipCauchyTransform_eq_nevanlinnaGlobalInverse_of_isFreeInfDiv hμ hσ
        (by simp [hη] : ((x : ℂ) + (η : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet))
  exact tendsto_nhds_unique hω_lim hω_lim'

/-- Every `⊞`-infinitely divisible measure on `ℝ` has zero singular continuous part:
`μ.scPart = 0`. -/
theorem scPart_eq_zero_of_isFreeInfDiv {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    μ.scPart = 0 := by
  have : IsProbabilityMeasure μ := hμ.1
  by_cases hσ : freeLevyMeasure μ = 0
  · rw [(freeLevyMeasure_eq_zero_iff hμ).mp hσ]
    exact Measure.scPart_eq_zero_of_finite_singular_support _
      (le_antisymm ((Measure.singularPart_le (Measure.dirac (freeDrift μ)) volume
        {freeDrift μ}ᶜ).trans (by simp)) bot_le)
      (Set.finite_singleton _)
  · let ω := nevanlinnaGlobalInverse (freeDrift μ) 1 (freeLevyMeasure μ)
    let S : Set ℝ := {x : ℝ | ω (x : ℂ) = 0}
    have hS_sub : S.Subsingleton := fun x₁ hx₁ x₂ hx₂ ↦ by
      have hinj := (bijOn_nevanlinnaGlobalInverse_closure (freeDrift μ) 1 one_pos hσ).injOn
      have h12 : (x₁ : ℂ) = (x₂ : ℂ) :=
        hinj (by simp : (0 : ℝ) ≤ (x₁ : ℂ).im) (by simp : (0 : ℝ) ≤ (x₂ : ℂ).im)
          (hx₁.trans hx₂.symm)
      exact Complex.ofReal_injective h12
    have hsub : Sᶜ ⊆ {x : ℝ |
        ¬ Tendsto (fun η : ℝ ↦ -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)).im)
          (𝓝[>] (0 : ℝ)) atTop} :=
      fun x hx htop ↦ hx (mem_zero_boundary_of_tendsto_neg_im hμ hσ htop)
    have hS_null : (μ.singularPart volume) Sᶜ = 0 :=
      measure_mono_null hsub (singularPart_compl_infinite_im_cauchyTransform_eq_zero μ)
    exact Measure.scPart_eq_zero_of_finite_singular_support μ hS_null hS_sub.finite

/-- Every `⊞`-infinitely divisible measure on `ℝ` has at most one atom. -/
theorem subsingleton_atoms_of_isFreeInfDiv {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    {x : ℝ | μ {x} ≠ 0}.Subsingleton := by
  have : IsProbabilityMeasure μ := hμ.1
  by_cases hσ : freeLevyMeasure μ = 0
  · intro x₁ hx₁ x₂ hx₂
    rw [(freeLevyMeasure_eq_zero_iff hμ).mp hσ] at hx₁ hx₂
    have h1 : x₁ = freeDrift μ := by
      by_contra hne; exact hx₁ (by simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hne])
    have h2 : x₂ = freeDrift μ := by
      by_contra hne; exact hx₂ (by simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hne])
    exact h1.trans h2.symm
  · let ω := nevanlinnaGlobalInverse (freeDrift μ) 1 (freeLevyMeasure μ)
    have hzero : ∀ x : ℝ, μ {x} ≠ 0 → ω (x : ℂ) = 0 := fun x hx ↦ by
      refine mem_zero_boundary_of_tendsto_neg_im hμ hσ ?_
      have hx_pos : 0 < μ.real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
      have hdiv_top : Tendsto (fun η : ℝ ↦ μ.real {x} / η) (𝓝[>] 0) atTop := by
        rw [Filter.tendsto_atTop]; intro M
        filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (by positivity : 0 < (max M 1) / μ.real {x}))]
          with η ⟨hη0, hη1⟩
        have hmul := mul_lt_mul_of_pos_right hη1 (by positivity : 0 < (max M 1) / μ.real {x})
        rw [inv_mul_cancel₀ (by positivity), mul_div_assoc', div_lt_one hx_pos] at hmul
        exact (le_max_left M 1).trans ((lt_div_iff₀ hη0).mpr (by rw [mul_comm]; exact hmul)).le
      refine tendsto_atTop_mono' (𝓝[>] 0) (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ ?_)
        hdiv_top
      dsimp only; rw [im_cauchyTransform, neg_neg]
      have hmeas : Measurable (fun s : ℝ ↦ η / ((s - x) ^ 2 + η ^ 2)) :=
        measurable_const.div
          (((measurable_id.sub measurable_const).pow_const 2).add measurable_const)
      have hint : Integrable (fun s : ℝ ↦ η / ((s - x) ^ 2 + η ^ 2)) μ :=
        Integrable.of_bound hmeas.aestronglyMeasurable η⁻¹ (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity),
            inv_mul_eq_div, le_div_iff₀ hη]
          nlinarith [sq_nonneg (s - x)])
      have hset := setIntegral_le_integral (s := ({x} : Set ℝ)) hint
        (ae_of_all _ fun _ ↦ by positivity)
      rw [integral_singleton, sub_self, zero_pow two_ne_zero, zero_add, sq,
        div_mul_cancel_left₀ hη.ne', smul_eq_mul, ← div_eq_mul_inv] at hset
      simpa [Complex.add_im, Complex.add_re, sq] using hset
    intro x₁ hx₁ x₂ hx₂
    have hinj := (bijOn_nevanlinnaGlobalInverse_closure (freeDrift μ) 1 one_pos hσ).injOn
    exact Complex.ofReal_injective
      (hinj (by simp : (0 : ℝ) ≤ (x₁ : ℂ).im) (by simp : (0 : ℝ) ≤ (x₂ : ℂ).im)
        ((hzero x₁ hx₁).trans (hzero x₂ hx₂).symm))

/-- Negative witness for `IsFreeInfDiv`: the symmetric Bernoulli law
`1/2 (δ_{-1} + δ_1)` is not `⊞`-infinitely divisible since `F_μ(i/2) = 5i/2 = F_μ(2i)`. -/
theorem not_isFreeInfDiv_bernoulli :
    ¬ IsFreeInfDiv ((1 / 2 : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))) := by
  set μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))
  intro hinf
  have hF_eq : ∀ {z : ℂ}, 0 < z.im →
      recipCauchyTransform μ z = z - z⁻¹ := fun {z} hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hz1 : z - 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hz2 : z + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hG : cauchyTransform μ z = z / (z ^ 2 - 1) := by
      rw [cauchyTransform_def, resolventTransform_apply]
      dsimp only [μ]
      rw [integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
        integral_dirac, integral_dirac, Complex.real_smul]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
      push_cast
      rw [show (-1 - z : ℂ) = -(z + 1) by ring, show (1 - z : ℂ) = -(z - 1) by ring,
        show (z ^ 2 - 1 : ℂ) = (z - 1) * (z + 1) by ring]
      field_simp [hz1, hz2]; ring
    rw [recipCauchyTransform_def, hG, inv_div]
    field_simp [hz0]
  have hval : recipCauchyTransform μ ((1 / 2 : ℂ) * I) = recipCauchyTransform μ ((2 : ℂ) * I) := by
    rw [hF_eq (by simp), hF_eq (by simp)]
    have hI : ((1 / 2 : ℂ) * I)⁻¹ = -2 * I := by rw [mul_inv, inv_I]; norm_num
    have hI2 : ((2 : ℂ) * I)⁻¹ = -(1 / 2 : ℂ) * I := by rw [mul_inv, inv_I]; norm_num
    rw [hI, hI2]; ring
  have heq := injOn_recipCauchyTransform_of_isFreeInfDiv hinf
    (by simp : ((1 / 2 : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet)
    (by simp : ((2 : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet) hval
  have him := congrArg Complex.im heq
  simp at him; norm_num at him


end ProbabilityTheory

end
