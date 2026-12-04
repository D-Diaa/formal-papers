/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.NonautonomousGradientFlow.MoreauODE

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Moreau–Yosida Energy Inequality and Uniform Regularized Bounds

Energy inequality and uniform-in-`τ` energy and Yosida-`L²` bounds for Moreau–Yosida regularized
ODE solutions of nonautonomous Yotsutani gradient flows, all proved under standard Lean axioms.

## Main results

* `PaperLib.GradientFlow.moreauEnvelope_sub_le_inner_yosida`
* `PaperLib.GradientFlow.IsMoreauODESolution.exp_variation_moreauEnvelope_sub_le`
* `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_moreauODE_energy_bound`
* `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_moreauODE_dom_bound`
* `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_moreauODE_interior_bound`

## References

* S. Yotsutani, *Evolution equations associated with the subdifferentials*, J. Math. Soc. Japan
  31 (1979), 623–646.
-/

public section

noncomputable section

open Filter GradientFlow MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.GradientFlow

/-! ### Spatial Moreau-envelope subgradient inequality -/

section SpatialBound

/-- Spatial subgradient inequality for the Moreau envelope: for a proper, lower semicontinuous,
convex extended-real functional `φ` on a real Hilbert space `H` and `τ > 0`,
`moreauEnvelope φ τ y - moreauEnvelope φ τ x ≤ ⟪τ⁻¹ • (y - proximalMap φ τ y), y - x⟫_ℝ`. -/
theorem moreauEnvelope_sub_le_inner_yosida {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) (x y : H) :
    moreauEnvelope φ τ y - moreauEnvelope φ τ x ≤
      ⟪(τ : ℝ)⁻¹ • (y - proximalMap φ τ y), y - x⟫_ℝ := by
  have h := TauCeti.div_norm_sub_proximalMap_sq_le_moreauEnvelope_sub hφ hconv hlsc hτ y (x - y)
  rw [show y + (x - y) = x by abel, show ⟪(τ : ℝ)⁻¹ • (y - proximalMap φ τ y), x - y⟫_ℝ =
    -⟪(τ : ℝ)⁻¹ • (y - proximalMap φ τ y), y - x⟫_ℝ by rw [← inner_neg_right, neg_sub]] at h
  linarith [div_nonneg (sq_nonneg ‖(y - proximalMap φ τ y) - (x - proximalMap φ τ x)‖)
    (by positivity : (0 : ℝ) ≤ 2 * (τ : ℝ))]

end SpatialBound

/-! ### Private analytic and Steklov-average helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integrableOn_norm_sq_of_memLp_two {E : Type*} [NormedAddCommGroup E] {s : Set ℝ}
    {f : ℝ → E} (hf : MemLp f 2 (volume.restrict s)) :
    IntegrableOn (fun t ↦ ‖f t‖ ^ 2) s volume := by
  rw [IntegrableOn]; simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    hf.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top

private lemma integral_sq_eq_norm_toLp_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set ℝ} {f : ℝ → E} (hf : MemLp f 2 (volume.restrict s)) :
    ∫ t in s, ‖f t‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  have h1 : ∫ t in s, ‖(hf.toLp f) t‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
  rw [← h1]; exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hs ↦ by dsimp only; rw [hs])

private lemma preimage_add_right_Ioo (a b h : ℝ) :
    (fun t : ℝ ↦ t + h) ⁻¹' Ioo (a + h) b = Ioo a (b - h) := by
  ext t; simp only [mem_preimage, mem_Ioo, lt_sub_iff_add_lt, add_lt_add_iff_right]

private lemma preimage_add_left_Ioo (t h : ℝ) :
    (fun r : ℝ ↦ t + r) ⁻¹' Ioo t (t + h) = Ioo 0 h := by
  ext r; simp only [mem_preimage, mem_Ioo, lt_add_iff_pos_right, add_lt_add_iff_left]

private lemma exists_mem_Ioo_sdiff_null {a b : ℝ} {Z : Set ℝ} (hab : a < b) (hZ : volume Z = 0) :
    ∃ s ∈ Ioo a b, s ∉ Z := by
  by_contra h; push Not at h
  exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
    (le_antisymm ((measure_mono h).trans hZ.le) zero_le)

private lemma exists_seq_Ioo_sdiff_tendsto_right {a b : ℝ} {Z : Set ℝ} (hab : a < b)
    (hZ : volume Z = 0) : ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo a b \ Z) ∧ Tendsto s atTop (𝓝 b) := by
  choose s hm hZ' using fun n : ℕ ↦ exists_mem_Ioo_sdiff_null
    (max_lt hab (sub_lt_self b (div_pos (sub_pos.2 hab) (by positivity : (0 : ℝ) < n + 2)))) hZ
  refine ⟨s, fun n ↦ ⟨⟨(le_max_left _ _).trans_lt (hm n).1, (hm n).2⟩, hZ' n⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ b - (b - a) / ((n : ℝ) + 2))
      (h := fun _ ↦ b) ?_ tendsto_const_nhds
      (fun n ↦ (le_max_right _ _).trans (hm n).1.le) (fun n ↦ (hm n).2.le)⟩
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
    mul_one_div, mul_zero, sub_zero] using tendsto_const_nhds.sub
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_mul (b - a))

private lemma exists_seq_Ioo_sdiff_tendsto_left {a b : ℝ} {Z : Set ℝ} (hab : a < b)
    (hZ : volume Z = 0) : ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo a b \ Z) ∧ Tendsto s atTop (𝓝 a) := by
  choose s hm hZ' using fun n : ℕ ↦ exists_mem_Ioo_sdiff_null
    (lt_min hab (lt_add_of_pos_right a (div_pos (sub_pos.2 hab) (by positivity : (0 : ℝ) < n + 1))))
    hZ
  refine ⟨s, fun n ↦ ⟨⟨(hm n).1, (hm n).2.trans_le (min_le_left _ _)⟩, hZ' n⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ a)
      (h := fun n : ℕ ↦ a + (b - a) / ((n : ℝ) + 1)) tendsto_const_nhds ?_
      (fun n ↦ (hm n).1.le) (fun n ↦ (hm n).2.le.trans (min_le_right _ _))⟩
  simpa only [mul_one_div, mul_zero, add_zero] using tendsto_const_nhds.add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a))

private lemma setIntegral_Ioo_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Ioo a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, restrict_Ioo_eq_restrict_Ioc]

private lemma setIntegral_Ioo_add_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → E} (hf : IntegrableOn f (Ioo a b) volume) :
    (∫ t in Ioo a c, f t) + (∫ t in Ioo c b, f t) = ∫ t in Ioo a b, f t := by
  have hi : IntervalIntegrable f volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (hac.trans hcb), IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc]
  rw [setIntegral_Ioo_eq_intervalIntegral hac, setIntegral_Ioo_eq_intervalIntegral hcb,
    setIntegral_Ioo_eq_intervalIntegral (hac.trans hcb)]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (by
      rw [uIcc_of_le hac, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc le_rfl hcb))
    (hi.mono_set (by
      rw [uIcc_of_le hcb, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc hac le_rfl))

private lemma continuousOn_setIntegral_Ioo_right {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) : ContinuousOn (fun x ↦ ∫ t in a..x, f t) (Icc a b) := by
  have hf_icc : IntegrableOn f (uIcc a b) volume := by
    rwa [uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioo]
  simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hf_icc

private lemma setIntegral_Ioo_le_of_forall_sdiff {a T B : ℝ} {Z : Set ℝ} (haT : a < T)
    (hZ : volume Z = 0) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a T) volume)
    (hB : ∀ b ∈ Icc a T \ Z, ∫ t in Ioo a b, f t ≤ B) : ∫ t in Ioo a T, f t ≤ B := by
  obtain ⟨b, hb_mem, hb_tend⟩ := exists_seq_Ioo_sdiff_tendsto_right haT hZ
  have hlim : Tendsto (fun n ↦ ∫ t in a..b n, f t) atTop (𝓝 (∫ t in a..T, f t)) :=
    ((continuousOn_setIntegral_Ioo_right haT.le hf) T (right_mem_Icc.2 haT.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_tend
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hb_mem n).1))
  rw [setIntegral_Ioo_eq_intervalIntegral haT.le]
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ by
    rw [← setIntegral_Ioo_eq_intervalIntegral (hb_mem n).1.1.le]
    exact hB (b n) ⟨Ioo_subset_Icc_self (hb_mem n).1, (hb_mem n).2⟩)

private lemma sq_setIntegral_Ioo_le_mul_setIntegral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    (∫ s in Ioo a b, f s) ^ 2 ≤ (b - a) * ∫ s in Ioo a b, (f s) ^ 2 := by
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo a b)) := memLp_const (1 : ℝ)
  have hinner : ∫ s in Ioo a b, f s = ⟪h1.toLp _, hf.toLp f⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, hf.coeFn_toLp] with s hs1 hs2
    rw [hs1, hs2, RCLike.inner_apply, conj_trivial, mul_one]
  have hnorm1 : ‖h1.toLp _‖ ^ 2 = b - a := by
    rw [← integral_sq_eq_norm_toLp_sq h1]
    simp only [norm_one, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  have hnormf : ‖hf.toLp f‖ ^ 2 = ∫ s in Ioo a b, (f s) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (integral_sq_eq_norm_toLp_sq hf).symm
  calc (∫ s in Ioo a b, f s) ^ 2 = |∫ s in Ioo a b, f s| ^ 2 := (sq_abs _).symm
    _ ≤ (‖h1.toLp _‖ * ‖hf.toLp f‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hinner ▸ abs_real_inner_le_norm _ _) 2
    _ = (b - a) * ∫ s in Ioo a b, (f s) ^ 2 := by rw [mul_pow, hnorm1, hnormf]

private lemma clampedVariation_monotone {h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hh : BoundedVariationOn h (Icc 0 T)) :
    Monotone (fun t ↦ variationOnZero h (min (max t 0) T)) := fun s t hst ↦
  monotoneOn_variationOnZero hh ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩
    ⟨le_min (le_max_right t 0) hT, min_le_right _ _⟩ (min_le_min_right T (max_le_max_right 0 hst))

private lemma aestronglyMeasurable_exp_neg_variationOnZero {h : ℝ → ℝ} {T a b : ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : b ≤ T) (hh : BoundedVariationOn h (Icc 0 T)) :
    AEStronglyMeasurable (fun t ↦ Real.exp (-variationOnZero h t)) (volume.restrict (Ioo a b)) :=
  (Real.continuous_exp.measurable.comp
    (measurable_neg.comp (clampedVariation_monotone hT hh).measurable)).aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ by
      simp only [Function.comp_def, max_eq_left (ha.trans ht.1.le), min_eq_left (ht.2.le.trans hb)])

private lemma exp_neg_variationOnZero_le_one (h_r : ℝ → ℝ) (t : ℝ) :
    Real.exp (-variationOnZero h_r t) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (variationOnZero_nonneg h_r t))

private lemma ae_notMem_of_measure_zero {s Z : Set ℝ} (hZ : volume Z = 0) :
    ∀ᵐ t ∂volume.restrict s, t ∉ Z :=
  ae_restrict_of_ae (ae_iff.2 (by simpa [Classical.not_not] using hZ))

private lemma integrableOn_exp_mul_nonneg {h_r f : ℝ → ℝ} {T a b : ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : b ≤ T) (hh_bv : BoundedVariationOn h_r (Icc 0 T))
    (hf : IntegrableOn f (Ioo a b) volume) (hf_nn : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ f t) :
    IntegrableOn (fun t ↦ Real.exp (-variationOnZero h_r t) * f t) (Ioo a b) volume :=
  hf.mono' ((aestronglyMeasurable_exp_neg_variationOnZero hT ha hb hh_bv).mul
    hf.aestronglyMeasurable) (hf_nn.mono fun _ hft ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hft)]
      exact mul_le_of_le_one_left hft (exp_neg_variationOnZero_le_one _ _))

private lemma tendsto_steklov_window_of_continuousWithinAt {T : ℝ} {Z : Set ℝ} (hZ : volume Z = 0)
    {Ψ : ℝ → ℝ} {a' b' x : ℝ} (ha'0 : 0 ≤ a') (hab' : a' < b') (hb'T : b' ≤ T)
    (hΨ_int : IntegrableOn Ψ (Ioo a' b') volume) (hcont : ContinuousWithinAt Ψ (Icc 0 T \ Z) x)
    {l r : ℝ → ℝ} (hsub : ∀ h ∈ Ioo 0 (b' - a'), Ioo (l h) (r h) ⊆ Ioo a' b')
    (hlen : ∀ h ∈ Ioo 0 (b' - a'), r h - l h = h)
    (hclose : ∀ h ∈ Ioo 0 (b' - a'), ∀ t ∈ Ioo (l h) (r h), |t - x| < h) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in Ioo (l h) (r h), Ψ t) (𝓝[>] 0) (𝓝 (Ψ x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos (sub_pos.2 hab'))] with h ⟨hh_pos, hh_lt⟩
  have hh_mem : h ∈ Ioo 0 (b' - a') := ⟨hh_pos, hh_lt.trans_le (min_le_right _ _)⟩
  have hae : ∀ᵐ t ∂volume.restrict (Ioo (l h) (r h)), ‖Ψ t - Ψ x‖ ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_notMem_of_measure_zero hZ] with t ht htz
    have ht_ab := hsub h hh_mem ht
    have hlt := hδ ⟨⟨ha'0.trans ht_ab.1.le, ht_ab.2.le.trans hb'T⟩, htz⟩
      (by rw [Real.dist_eq]; exact (hclose h hh_mem t ht).trans (hh_lt.trans_le (min_le_left _ _)))
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hlt.le
  have hvol : (volume (Ioo (l h) (r h))).toReal = h := by
    rw [Real.volume_Ioo, hlen h hh_mem, ENNReal.toReal_ofReal hh_pos.le]
  rw [Real.dist_eq, show h⁻¹ * (∫ t in Ioo (l h) (r h), Ψ t) - Ψ x =
      h⁻¹ * ∫ t in Ioo (l h) (r h), (Ψ t - Ψ x) by
    rw [integral_sub (hΨ_int.mono_set (hsub h hh_mem)) (integrableOn_const (by simp)),
      setIntegral_const, smul_eq_mul, Measure.real_def, hvol]; field_simp [hh_pos.ne'],
    abs_mul, abs_of_pos (inv_pos.2 hh_pos)]
  have hbound : |∫ t in Ioo (l h) (r h), (Ψ t - Ψ x)| ≤ h * (ε / 2) :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((integral_mono_ae ((hΨ_int.mono_set (hsub h hh_mem)).sub
        (integrableOn_const (by simp))).norm (integrableOn_const (C := ε / 2) (by simp))
        hae).trans_eq (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]))
  exact ((mul_le_mul_of_nonneg_left hbound (inv_pos.2 hh_pos).le).trans_eq
    (by field_simp [hh_pos.ne'])).trans_lt (half_lt_self hε)

private lemma integral_shift_sub_eq_boundary {Ψ : ℝ → ℝ} {a' b' h : ℝ} (hh : 0 < h)
    (hh2 : 2 * h < b' - a') (hΨ_int : IntegrableOn Ψ (Ioo a' b') volume) :
    ∫ t in Ioo a' (b' - h), (Ψ (t + h) - Ψ t) =
      (∫ s in Ioo (b' - h) b', Ψ s) - (∫ t in Ioo a' (a' + h), Ψ t) := by
  have hshift : ∫ t in Ioo a' (b' - h), Ψ (t + h) = ∫ s in Ioo (a' + h) b', Ψ s := by
    rw [setIntegral_Ioo_eq_intervalIntegral (by linarith),
      setIntegral_Ioo_eq_intervalIntegral (by linarith),
      intervalIntegral.integral_comp_add_right (f := Ψ) h, sub_add_cancel]
  have hint_shift : IntegrableOn (fun t ↦ Ψ (t + h)) (Ioo a' (b' - h)) volume :=
    preimage_add_right_Ioo a' b' h ▸
      ((measurePreserving_add_right (volume : Measure ℝ) h).integrableOn_comp_preimage
        (MeasurableEquiv.addRight h).measurableEmbedding (s := Ioo (a' + h) b') (f := Ψ)).2
        (hΨ_int.mono_set (Ioo_subset_Ioo_left (by linarith)))
  rw [integral_sub hint_shift (hΨ_int.mono_set (Ioo_subset_Ioo_right (by linarith))), hshift]
  linarith [setIntegral_Ioo_add_Ioo (a := a' + h) (c := b' - h) (b := b') (by linarith)
    (by linarith) (hΨ_int.mono_set (Ioo_subset_Ioo_left (by linarith))),
    setIntegral_Ioo_add_Ioo (a := a') (c := a' + h) (b := b' - h) (by linarith)
      (by linarith) (hΨ_int.mono_set (Ioo_subset_Ioo_right (by linarith)))]

private lemma quasiMeasurePreserving_add_prod_restrict (A B : Set ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2)
      ((volume.restrict A).prod (volume.restrict B)) volume := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  refine le_antisymm ((Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self _).trans
    ?_) zero_le
  rw [Measure.prod_apply_symm (hmeas hs)]
  have hzero : ∀ y : ℝ, volume ((fun x ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) = 0 :=
    fun y ↦ (measurePreserving_add_right volume y).measure_preimage hs.nullMeasurableSet ▸ hvol
  simp only [hzero, lintegral_const, zero_mul, le_rfl]

private lemma integral_norm_mul_le_eLpNorm_mul {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ s : ℝ, ‖f s‖ * ‖g s‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hfn := hf.norm; have hgn := hg.norm
  have hinner : ∫ s : ℝ, ‖f s‖ * ‖g s‖ = ⟪hfn.toLp _, hgn.toLp _⟫_ℝ := by
    rw [L2.inner_def]; exact integral_congr_ae (by
      filter_upwards [hfn.coeFn_toLp, hgn.coeFn_toLp] with s hs1 hs2
      rw [hs1, hs2, RCLike.inner_apply, conj_trivial, mul_comm])
  exact (hinner ▸ real_inner_le_norm _ _).trans_eq (by
    rw [Lp.norm_toLp _ hfn, Lp.norm_toLp _ hgn, eLpNorm_norm f hf.aestronglyMeasurable,
      eLpNorm_norm g hg.aestronglyMeasurable])

private lemma eq_integral_inner_indicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a' b' c h : ℝ} (hh : 0 < h)
    (hc : c ∈ Icc (0 : ℝ) 1) {F G : ℝ → E} (hG : MemLp G 2 (volume.restrict (Ioo a' b')))
    {t : ℝ} (ht : t ∈ Ioo a' (b' - h)) :
    ⟪F (t + c * h), ∫ r in Ioo 0 h, G (t + r)⟫_ℝ =
      ∫ r in Ioo 0 h, ⟪(Ioo a' b').indicator F (t + c * h), (Ioo a' b').indicator G (t + r)⟫_ℝ := by
  have htch : t + c * h ∈ Ioo a' b' := ⟨by nlinarith [ht.1, hc.1], by nlinarith [ht.2, hc.2]⟩
  have hG_int_r : IntegrableOn (fun r ↦ G (t + r)) (Ioo 0 h) volume := by
    let : IsFiniteMeasure (volume.restrict (Ioo a' b')) := ⟨by simp⟩
    exact preimage_add_left_Ioo t h ▸
      ((measurePreserving_add_left (volume : Measure ℝ) t).integrableOn_comp_preimage
        (MeasurableEquiv.addLeft t).measurableEmbedding (s := Ioo t (t + h)) (f := G)).2
        ((hG.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo ht.1.le (by linarith [ht.2])) le_rfl))
  rw [← integral_inner hG_int_r]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
    simp only [indicator_of_mem htch, indicator_of_mem
      (show t + r ∈ Ioo a' b' from ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2]⟩)]

private lemma integrable_prod_inner_steklov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a' b' c h : ℝ} {F₀ G₀ : ℝ → E}
    (hF₀ : MemLp F₀ 2 volume) (hG₀ : MemLp G₀ 2 volume) :
    Integrable (fun p : ℝ × ℝ ↦ ⟪F₀ (p.1 + c * h), G₀ (p.1 + p.2)⟫_ℝ)
      ((volume.restrict (Ioo a' (b' - h))).prod (volume.restrict (Ioo 0 h))) := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 h)) := ⟨by simp⟩
  have hqmp1 : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + c * h)
      ((volume.restrict (Ioo a' (b' - h))).prod (volume.restrict (Ioo 0 h))) volume :=
    (measurePreserving_add_right volume (c * h)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_fst.mono_left
        (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous)
  have hqmp2 := quasiMeasurePreserving_add_prod_restrict (Ioo a' (b' - h)) (Ioo 0 h)
  refine ⟨(hF₀.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp1).inner
    (hG₀.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp2), ?_⟩
  rw [HasFiniteIntegral]
  have hle_sum : ∫⁻ p, ‖⟪F₀ (p.1 + c * h), G₀ (p.1 + p.2)⟫_ℝ‖ₑ
        ∂((volume.restrict (Ioo a' (b' - h))).prod (volume.restrict (Ioo 0 h))) ≤
      ∫⁻ p, (‖F₀ (p.1 + c * h)‖ₑ ^ 2 + ‖G₀ (p.1 + p.2)‖ₑ ^ 2)
        ∂((volume.restrict (Ioo a' (b' - h))).prod (volume.restrict (Ioo 0 h))) :=
    lintegral_mono fun p ↦ by
      have h2 : ‖⟪F₀ (p.1 + c * h), G₀ (p.1 + p.2)⟫_ℝ‖ ≤
          ‖F₀ (p.1 + c * h)‖ ^ 2 + ‖G₀ (p.1 + p.2)‖ ^ 2 := by
        rw [Real.norm_eq_abs]
        nlinarith [abs_real_inner_le_norm (F₀ (p.1 + c * h)) (G₀ (p.1 + p.2)),
          sq_nonneg (‖F₀ (p.1 + c * h)‖ - ‖G₀ (p.1 + p.2)‖)]
      simpa only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using ENNReal.ofReal_le_ofReal h2
  have hmeas_sum : AEMeasurable (fun p : ℝ × ℝ ↦ ‖F₀ (p.1 + c * h)‖ₑ ^ 2 + ‖G₀ (p.1 + p.2)‖ₑ ^ 2)
      ((volume.restrict (Ioo a' (b' - h))).prod (volume.restrict (Ioo 0 h))) :=
    ((hF₀.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp1).eNorm.pow_const 2).add
      ((hG₀.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp2).eNorm.pow_const 2)
  have hfin : ∀ {f : ℝ → E}, MemLp f 2 volume → ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℕ) < ⊤ := fun {f} hf ↦
    (lintegral_mono fun _ ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← ofReal_norm,
        Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), le_rfl]).trans_lt
      (hf.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).2
  refine hle_sum.trans_lt (by
    rw [lintegral_prod_symm _ hmeas_sum]
    have hm1 : AEMeasurable (fun t : ℝ ↦ ‖F₀ (t + c * h)‖ₑ ^ 2) volume :=
      (hF₀.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume (c * h)).quasiMeasurePreserving).eNorm.pow_const 2
    refine (lintegral_mono fun r ↦ (setLIntegral_le_lintegral _ _).trans_eq (by
      rw [lintegral_add_left' hm1, lintegral_add_right_eq_self (fun t ↦ ‖F₀ t‖ₑ ^ 2) (c * h),
        lintegral_add_right_eq_self (fun t ↦ ‖G₀ t‖ₑ ^ 2) r])).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨hfin hF₀, hfin hG₀⟩) (by simp))

private lemma integrableOn_inner_steklov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a' b' c h : ℝ} (hh : 0 < h)
    (hc : c ∈ Icc (0 : ℝ) 1) {F G : ℝ → E}
    (hF : MemLp F 2 (volume.restrict (Ioo a' b'))) (hG : MemLp G 2 (volume.restrict (Ioo a' b'))) :
    IntegrableOn (fun t ↦ ⟪F (t + c * h), ∫ r in Ioo 0 h, G (t + r)⟫_ℝ) (Ioo a' (b' - h)) volume :=
  ((integrable_prod_inner_steklov (a' := a') (b' := b') (c := c) (h := h)
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hF)
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hG)).integral_prod_left
    ).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦
      (eq_integral_inner_indicator hh hc hG ht).symm)

private lemma integrableOn_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set ℝ} {F G : ℝ → E}
    (hF : MemLp F 2 (volume.restrict s)) (hG : MemLp G 2 (volume.restrict s)) :
    IntegrableOn (fun t ↦ ⟪F t, G t⟫_ℝ) s volume :=
  (hF.norm.integrable_mul hG.norm).mono' (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, Pi.mul_apply]; exact abs_real_inner_le_norm _ _)

private lemma tendsto_inv_mul_integral_inner_steklov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a' b' c : ℝ} (hab' : a' < b')
    (hc : c ∈ Icc (0 : ℝ) 1) {F G : ℝ → E}
    (hF : MemLp F 2 (volume.restrict (Ioo a' b')))
    (hG : MemLp G 2 (volume.restrict (Ioo a' b'))) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in Ioo a' (b' - h),
        ⟪F (t + c * h), ∫ r in Ioo 0 h, G (t + r)⟫_ℝ)
      (𝓝[>] 0) (𝓝 (∫ s in Ioo a' b', ⟪F s, G s⟫_ℝ)) := by
  set F₀ : ℝ → E := (Ioo a' b').indicator F; set G₀ : ℝ → E := (Ioo a' b').indicator G
  have hF₀ : MemLp F₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hF
  have hG₀ : MemLp G₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hG
  have hFG_int : IntegrableOn (fun s ↦ ‖F s‖ * ‖G s‖) (Ioo a' b') volume :=
    hF.norm.integrable_mul hG.norm
  have hinner_int := integrableOn_inner_of_memLp_two hF hG
  rw [Metric.tendsto_nhds]; intro ε hε
  set MG : ℝ := (eLpNorm G₀ 2 volume).toReal + 1; have hMG_pos : 0 < MG := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.1 (show Tendsto
      (fun δ : ℝ ↦ (eLpNorm (fun s ↦ F₀ (s + δ) - F₀ s) 2 volume).toReal) (𝓝 0) (𝓝 0) by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (hF₀.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top))
    (ε / (6 * MG)) (by positivity)
  have hcont_FG := continuousOn_setIntegral_Ioo_right hab'.le hFG_int
  have h0_gt : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hleft_t : Tendsto (fun h : ℝ ↦ ∫ s in a'..(a' + h), ‖F s‖ * ‖G s‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, intervalIntegral.integral_same] using
      (hcont_FG a' (left_mem_Icc.2 hab'.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [add_zero] using tendsto_const_nhds.add h0_gt)
          (by filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab')] with h ⟨_, _⟩
              exact ⟨by linarith, by linarith⟩))
  have hright_t : Tendsto (fun h : ℝ ↦ (∫ s in a'..b', ‖F s‖ * ‖G s‖) -
      ∫ s in a'..(b' - h), ‖F s‖ * ‖G s‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (tendsto_const_nhds (x := ∫ s in a'..b', ‖F s‖ * ‖G s‖)).sub
        ((hcont_FG b' (right_mem_Icc.2 hab'.le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa only [sub_zero] using tendsto_const_nhds.sub h0_gt)
            (by filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab')] with h ⟨_, _⟩
                exact ⟨by linarith, by linarith⟩)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hab') hδ₁_pos),
    Metric.tendsto_nhds.1 hleft_t (ε / 6) (by positivity),
    Metric.tendsto_nhds.1 hright_t (ε / 6) (by positivity)] with
      h ⟨hh_pos, hh_lt⟩ hleft_lt hright_lt
  have hh_ba : h < b' - a' := hh_lt.trans_le (min_le_left _ _)
  have hh_δ₁ : h < δ₁ := hh_lt.trans_le (min_le_right _ _)
  have hprod_int := integrable_prod_inner_steklov (a' := a') (b' := b') (c := c) (h := h) hF₀ hG₀
  have htail_le : ∀ {u v u' v' : ℝ}, u' ≤ v' → Ioo u v ⊆ Ioo u' v' → Ioo u' v' ⊆ Ioo a' b' →
      dist (∫ s in u'..v', ‖F s‖ * ‖G s‖) 0 < ε / 6 →
      |∫ s in Ioo u v, ⟪F s, G s⟫_ℝ| ≤ ε / 6 := fun {u v u' v'} huv' h1 h2 hlt ↦
    ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hinner_int.mono_set (h1.trans h2)).norm (hFG_int.mono_set (h1.trans h2))
        (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)).trans
        (setIntegral_mono_set (hFG_int.mono_set h2)
          (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Eventually.of_forall h1)))).trans (by
            rw [setIntegral_Ioo_eq_intervalIntegral huv']; rw [Real.dist_eq, sub_zero] at hlt
            exact (le_abs_self _).trans hlt.le)
  have hright_eq : ∫ s in (b' - h)..b', ‖F s‖ * ‖G s‖ =
      (∫ s in a'..b', ‖F s‖ * ‖G s‖) - ∫ s in a'..(b' - h), ‖F s‖ * ‖G s‖ := by
    have hadd := setIntegral_Ioo_add_Ioo (a := a') (c := b' - h) (b := b') (by linarith)
      (by linarith) hFG_int
    rw [setIntegral_Ioo_eq_intervalIntegral (by linarith),
      setIntegral_Ioo_eq_intervalIntegral (by linarith),
      setIntegral_Ioo_eq_intervalIntegral hab'.le] at hadd; linarith
  have hinner_diff : ∀ r ∈ Ioo 0 h,
      |((∫ t in Ioo a' (b' - h), ⟪F₀ (t + c * h), G₀ (t + r)⟫_ℝ) -
        ∫ s in Ioo a' b', ⟪F s, G s⟫_ℝ)| ≤ ε / 2 := fun r hr ↦ by
    set δ : ℝ := c * h - r
    have hδ_abs : |δ| < δ₁ :=
      (abs_le.2 ⟨by nlinarith [hc.1, hr.2], by nlinarith [hc.2, hr.1]⟩).trans_lt hh_δ₁
    have hsubst : ∫ t in Ioo a' (b' - h), ⟪F₀ (t + c * h), G₀ (t + r)⟫_ℝ =
        ∫ s in Ioo (a' + r) (b' - h + r), ⟪F₀ (s + δ), G₀ s⟫_ℝ := by
      rw [setIntegral_Ioo_eq_intervalIntegral (by linarith),
        setIntegral_Ioo_eq_intervalIntegral (by linarith),
        ← intervalIntegral.integral_comp_add_right (f := fun s ↦ ⟪F₀ (s + δ), G₀ s⟫_ℝ) r]
      exact intervalIntegral.integral_congr fun _ _ ↦ by congr 1; simp only [δ]; ring_nf
    set I1 : ℝ := ∫ s in Ioo (a' + r) (b' - h + r), ⟪F₀ (s + δ) - F₀ s, G₀ s⟫_ℝ
    set I2 : ℝ := ∫ s in Ioo a' (a' + r), ⟪F s, G s⟫_ℝ
    set I3 : ℝ := ∫ s in Ioo (b' - h + r) b', ⟪F s, G s⟫_ℝ
    have hsplit : ∫ s in Ioo a' b', ⟪F s, G s⟫_ℝ =
        I2 + (∫ s in Ioo (a' + r) (b' - h + r), ⟪F₀ s, G₀ s⟫_ℝ) + I3 := by
      have hmid : ∫ s in Ioo (a' + r) (b' - h + r), ⟪F₀ s, G₀ s⟫_ℝ =
          ∫ s in Ioo (a' + r) (b' - h + r), ⟪F s, G s⟫_ℝ :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp only [F₀, G₀, indicator_of_mem (show s ∈ Ioo a' b' from
            ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩)]
      rw [hmid]
      have s1 := setIntegral_Ioo_add_Ioo (a := a') (c := a' + r) (b := b' - h + r)
        (by linarith [hr.1]) (by linarith)
        (hinner_int.mono_set (Ioo_subset_Ioo_right (by linarith [hr.2])))
      have s2 := setIntegral_Ioo_add_Ioo (a := a') (c := b' - h + r) (b := b')
        (by linarith [hr.1]) (by linarith [hr.2]) hinner_int
      simp only [I2, I3]; linarith
    have hF₀_shift : MemLp (fun s ↦ F₀ (s + δ)) 2 volume :=
      hF₀.comp_measurePreserving (measurePreserving_add_right volume δ)
    have hmid_int : ∀ {K : ℝ → E}, MemLp K 2 volume →
        IntegrableOn (fun s ↦ ⟪K s, G₀ s⟫_ℝ) (Ioo (a' + r) (b' - h + r)) volume := fun hK ↦
      integrableOn_inner_of_memLp_two (hK.mono_measure Measure.restrict_le_self)
        (hG₀.mono_measure Measure.restrict_le_self)
    have hterm1 : |I1| ≤ ε / 6 := by
      have hdiff_lp : MemLp (fun s ↦ F₀ (s + δ) - F₀ s) 2 volume := hF₀_shift.sub hF₀
      have hlt := hδ₁ (by simpa only [Real.dist_eq, sub_zero] using hδ_abs)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hlt
      exact (((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hmid_int hdiff_lp).norm
          (hdiff_lp.norm.integrable_mul hG₀.norm).integrableOn (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _))).trans
        (setIntegral_le_integral (hdiff_lp.norm.integrable_mul hG₀.norm)
          (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans
        (((integral_norm_mul_le_eLpNorm_mul hdiff_lp hG₀).trans
          (mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg)).trans
          ((mul_le_mul_of_nonneg_right hlt.le hMG_pos.le).trans_eq (by field_simp [hMG_pos.ne'])))
    have hterm2 := htail_le (u := a') (v := a' + r) (u' := a') (v' := a' + h)
      (by linarith) (Ioo_subset_Ioo_right (by linarith [hr.2]))
      (Ioo_subset_Ioo_right (by linarith)) hleft_lt
    have hterm3 := htail_le (u := b' - h + r) (v := b') (u' := b' - h) (v' := b')
      (by linarith) (Ioo_subset_Ioo_left (by linarith [hr.1]))
      (Ioo_subset_Ioo_left (by linarith)) (hright_eq.symm ▸ hright_lt)
    have hmid_sub : (∫ s in Ioo (a' + r) (b' - h + r), ⟪F₀ (s + δ), G₀ s⟫_ℝ) -
        (∫ s in Ioo (a' + r) (b' - h + r), ⟪F₀ s, G₀ s⟫_ℝ) = I1 := by
      rw [← integral_sub (hmid_int hF₀_shift) (hmid_int hF₀)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ (inner_sub_left _ _ _).symm)
    rw [hsubst, hsplit, show (∫ s in Ioo (a' + r) (b' - h + r), ⟪F₀ (s + δ), G₀ s⟫_ℝ) -
        (I2 + (∫ s in Ioo (a' + r) (b' - h + r), ⟪F₀ s, G₀ s⟫_ℝ) + I3) = I1 - I2 - I3 by linarith]
    linarith [abs_sub (I1 - I2) I3, abs_sub I1 I2]
  have hr_int := hprod_int.integral_prod_right
  have hvol : (volume (Ioo 0 h)).toReal = h := by
    rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hh_pos.le]
  rw [Real.dist_eq, setIntegral_congr_fun measurableSet_Ioo (fun _ ht ↦
      eq_integral_inner_indicator hh_pos hc hG ht), integral_integral_swap hprod_int,
    show h⁻¹ * (∫ r in Ioo 0 h, ∫ t in Ioo a' (b' - h), ⟪F₀ (t + c * h), G₀ (t + r)⟫_ℝ) -
      ∫ s in Ioo a' b', ⟪F s, G s⟫_ℝ = h⁻¹ * ∫ r in Ioo 0 h,
        ((∫ t in Ioo a' (b' - h), ⟪F₀ (t + c * h), G₀ (t + r)⟫_ℝ) -
          ∫ s in Ioo a' b', ⟪F s, G s⟫_ℝ) by
      rw [integral_sub hr_int (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
        Measure.real_def, hvol]; field_simp [hh_pos.ne'], abs_mul, abs_of_pos (inv_pos.2 hh_pos)]
  have havg : |∫ r in Ioo 0 h, ((∫ t in Ioo a' (b' - h), ⟪F₀ (t + c * h), G₀ (t + r)⟫_ℝ) -
      ∫ s in Ioo a' b', ⟪F s, G s⟫_ℝ)| ≤ h * (ε / 2) :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hr_int.sub (integrableOn_const (by simp))).norm
        (integrableOn_const (C := ε / 2) (by simp)) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          rw [Pi.sub_apply, Real.norm_eq_abs]; exact hinner_diff r hr)).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]))
  exact ((mul_le_mul_of_nonneg_left havg (inv_pos.2 hh_pos).le).trans_eq
    (by field_simp [hh_pos.ne'])).trans_lt (half_lt_self hε)

private lemma integrable_and_integral_Ioo_shift_le {a' b' h : ℝ} (hh : 0 < h) (hba : h < b' - a')
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a' b') volume) (hf_nn : ∀ s, 0 ≤ f s) :
    IntegrableOn (fun t ↦ ∫ r in Ioo 0 h, f (t + r)) (Ioo a' (b' - h)) volume ∧
      ∫ t in Ioo a' (b' - h), ∫ r in Ioo 0 h, f (t + r) ≤ h * ∫ s in Ioo a' b', f s := by
  set f₀ : ℝ → ℝ := (Ioo a' b').indicator f
  have hf₀_int : Integrable f₀ volume := hf.integrable_indicator measurableSet_Ioo
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f₀ (p.1 + p.2))
      ((volume.restrict (Ioo a' (b' - h))).prod (volume.restrict (Ioo 0 h))) := by
    have hqmp := quasiMeasurePreserving_add_prod_restrict (Ioo a' (b' - h)) (Ioo 0 h)
    have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ ‖f₀ (p.1 + p.2)‖ₑ)
        ((volume.restrict (Ioo a' (b' - h))).prod (volume.restrict (Ioo 0 h))) :=
      (hf₀_int.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).eNorm
    refine ⟨hf₀_int.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas]
    exact (lintegral_mono fun r ↦ (setLIntegral_le_lintegral _ _).trans_eq
      (lintegral_add_right_eq_self (fun s ↦ ‖f₀ s‖ₑ) r)).trans_lt
      (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top hf₀_int.2 (by simp))
  have hcongr_t : ∀ t ∈ Ioo a' (b' - h),
      (∫ r in Ioo 0 h, f₀ (t + r)) = ∫ r in Ioo 0 h, f (t + r) := fun t ht ↦
    setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      simp only [f₀, indicator_of_mem (show t + r ∈ Ioo a' b' from
        ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2]⟩)]
  refine ⟨hprod_int.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioo hcongr_t),
    ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo hcongr_t, integral_integral_swap hprod_int]
  refine (integral_mono_ae hprod_int.integral_prod_right
    (integrableOn_const (C := ∫ s in Ioo a' b', f s) (by simp))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hsubst : ∫ t in Ioo a' (b' - h), f₀ (t + r) =
            ∫ s in Ioo (a' + r) (b' - h + r), f s := by
          rw [setIntegral_Ioo_eq_intervalIntegral (by linarith),
            intervalIntegral.integral_comp_add_right (f := f₀) r,
            ← setIntegral_Ioo_eq_intervalIntegral (by linarith)]
          exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            simp only [f₀, indicator_of_mem (show s ∈ Ioo a' b' from
              ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩)]
        exact hsubst ▸ setIntegral_mono_set hf (Eventually.of_forall hf_nn)
          (Eventually.of_forall (Ioo_subset_Ioo (by linarith [hr.1])
            (by linarith [hr.2]))))).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hh.le])

end Helpers

/-! ### Exponential integrating factor energy inequality -/

section EnergyInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

/-- One-step exponential integrating factor bound for `s ≤ t` in `[0, T] \ Z`. -/
private lemma exp_variation_step_le
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {r K : ℝ} {g_r h_r : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h_r (Icc 0 T))
    (hreg : ∀ t ∈ Icc 0 T \ Z,
      ∀ w ∈ {x : H | φ t x ≠ ⊤} ∩ Metric.closedBall (0 : H) r,
        0 ≤ (φ t w).toReal + K ∧
        ∀ s ∈ Icc t T \ Z, ∃ w' : H, φ s w' ≠ ⊤ ∧
          ‖w' - w‖ ≤ |g_r s - g_r t| * ((φ t w).toReal + K) ^ α ∧
          (φ s w').toReal ≤ (φ t w).toReal + |h_r s - h_r t| * ((φ t w).toReal + K))
    {τ : ℝ≥0} (hτ : 0 < τ) {u : ℝ → H}
    {s t : ℝ} (hs : s ∈ Icc 0 T \ Z) (ht : t ∈ Icc 0 T \ Z) (hst : s ≤ t)
    (hp_s : ‖proximalMap (φ s) τ (u s)‖ ≤ r) :
    let V := variationOnZero h_r
    let Φ := fun z ↦ moreauEnvelope (φ z) τ (u z) + K
    let Ψ := fun z ↦ Real.exp (-V z) * Φ z
    let A := fun z ↦ (τ : ℝ)⁻¹ • (u z - proximalMap (φ z) τ (u z))
    Ψ t - Ψ s ≤
      Real.exp (-V t) * ⟪A t, u t - u s⟫_ℝ +
      Real.exp (-V t) * ‖A s‖ * |g_r t - g_r s| * Φ s ^ α +
      Real.exp (-V t) * (|g_r t - g_r s| ^ 2 / (2 * (τ : ℝ))) * Φ s ^ (2 * α) := by
  intro V Φ Ψ A
  have hΦs_nn := (moreauEnvelope_add_nonneg_of_norm_proximalMap_le hφ hreg hτ hs hp_s).2.2
  have hsp := moreauEnvelope_sub_le_inner_yosida (IsYotsutaniPotentialFamily.isProper hφ ht)
    (hφ.convex_epigraph t ht)
    (hφ.lsc t ht) hτ (u s) (u t)
  have htm := moreauEnvelope_sub_le_of_regularity hφ hreg hτ hs ht hst hp_s
  have hcomb : Φ t ≤ (1 + |h_r t - h_r s|) * Φ s + ⟪A t, u t - u s⟫_ℝ +
      ‖A s‖ * |g_r t - g_r s| * Φ s ^ α +
      (|g_r t - g_r s| ^ 2 / (2 * (τ : ℝ))) * Φ s ^ (2 * α) := by
    simp only [Φ, A] at hsp htm ⊢; linarith
  have hexp_mul : Real.exp (-V t) * ((1 + |h_r t - h_r s|) * Φ s) ≤ Ψ s := by
    have hexp : 1 + |h_r t - h_r s| ≤ Real.exp (V t - V s) :=
      (by linarith [abs_sub_le_variationOnZero_sub hh_bv hs.1.1 hst ht.1.2] :
        1 + |h_r t - h_r s| ≤ (V t - V s) + 1).trans (Real.add_one_le_exp _)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hΦs_nn)
      (Real.exp_pos (-V t)).le
    have h2 : Real.exp (-V t) * (Real.exp (V t - V s) * Φ s) = Ψ s := by
      simp only [Ψ]; rw [← mul_assoc, ← Real.exp_add]; ring_nf
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-V t)).le
  simp only [Ψ] at hexp_mul ⊢; nlinarith

private lemma integrableOn_exp_dg_sq_rpow
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {M_Φ : ℝ} {g_r h_r Φ : ℝ → ℝ}
    (hg_lp2 : MemLp (deriv g_r) 2 (volume.restrict (Ioo 0 T)))
    (hh_bv : BoundedVariationOn h_r (Icc 0 T))
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioo 0 T)))
    (hΦ_nn : ∀ t ∈ Icc 0 T \ Z, 0 ≤ Φ t) (hΦ_le : ∀ t ∈ Icc 0 T \ Z, Φ t ≤ M_Φ) :
    IntegrableOn (fun t ↦ Real.exp (-variationOnZero h_r t) * |deriv g_r t| ^ 2 *
      Φ t ^ (2 * α)) (Ioo 0 T) volume := by
  have h2α : 0 ≤ 2 * α := by linarith [hφ.alpha_mem.1]
  have hdg_sq : IntegrableOn (fun t ↦ |deriv g_r t| ^ 2) (Ioo 0 T) volume := by
    simpa only [Real.norm_eq_abs] using integrableOn_norm_sq_of_memLp_two hg_lp2
  refine (hdg_sq.const_mul (M_Φ ^ (2 * α))).mono'
    (((aestronglyMeasurable_exp_neg_variationOnZero hφ.T_pos.le le_rfl le_rfl hh_bv).mul
      ((hg_lp2.norm.aestronglyMeasurable.pow 2).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))).mul
      ((Real.continuous_rpow_const h2α).comp_aestronglyMeasurable hΦ_meas))
    (hφ.ae_mem_sdiff.mono fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (Real.rpow_nonneg (hΦ_nn t ht) _))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (exp_neg_variationOnZero_le_one _ _) (sq_nonneg _))
    (Real.rpow_le_rpow (hΦ_nn t ht) (hΦ_le t ht) h2α)
    (Real.rpow_nonneg (hΦ_nn t ht) _) (by positivity)).trans_eq (by ring)

/-- Steklov-average energy inequality between two continuity points `a' < b'` of `Ψ`. -/
private lemma exp_variation_moreauEnvelope_sub_le_of_continuousWithinAt
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {g_r h_r Φ : ℝ → ℝ}
    (hg_ac : AbsolutelyContinuousOnInterval g_r 0 T)
    (hg_lp2 : MemLp (deriv g_r) 2 (volume.restrict (Ioo 0 T)))
    (hh_bv : BoundedVariationOn h_r (Icc 0 T))
    {τ : ℝ≥0} (hτ : 0 < τ) {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {v₀ : H} {u : ℝ → H} (hu : IsMoreauODESolution φ T τ g v₀ u)
    {M_Φ : ℝ} (hMΦ_nn : 0 ≤ M_Φ) (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioo 0 T)))
    (hΦ_nn : ∀ t ∈ Icc 0 T \ Z, 0 ≤ Φ t) (hΦ_le : ∀ t ∈ Icc 0 T \ Z, Φ t ≤ M_Φ)
    (hΨ_int : IntegrableOn (fun t ↦ Real.exp (-variationOnZero h_r t) * Φ t) (Ioo 0 T) volume)
    (hstep_all : ∀ {s t : ℝ}, s ∈ Icc 0 T \ Z → t ∈ Icc 0 T \ Z → s ≤ t →
      Real.exp (-variationOnZero h_r t) * Φ t - Real.exp (-variationOnZero h_r s) * Φ s ≤
        Real.exp (-variationOnZero h_r t) *
          ⟪(τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t)), u t - u s⟫_ℝ +
        Real.exp (-variationOnZero h_r t) *
          ‖(τ : ℝ)⁻¹ • (u s - proximalMap (φ s) τ (u s))‖ * |g_r t - g_r s| * Φ s ^ α +
        Real.exp (-variationOnZero h_r t) * (|g_r t - g_r s| ^ 2 / (2 * (τ : ℝ))) * Φ s ^ (2 * α))
    {a' b' : ℝ} (ha' : a' ∈ Icc 0 T \ Z) (hb' : b' ∈ Icc 0 T \ Z) (hab' : a' < b')
    (hcont_a' : ContinuousWithinAt (fun t ↦ Real.exp (-variationOnZero h_r t) * Φ t)
      (Icc 0 T \ Z) a')
    (hcont_b' : ContinuousWithinAt (fun t ↦ Real.exp (-variationOnZero h_r t) * Φ t)
      (Icc 0 T \ Z) b') :
    let V := variationOnZero h_r
    let Ψ := fun t ↦ Real.exp (-V t) * Φ t
    let A := fun t ↦ (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))
    Ψ b' + (1 / 2) * ∫ t in Ioo a' b', Real.exp (-V t) * ‖A t‖ ^ 2 ≤
      Ψ a' + (∫ t in Ioo a' b', Real.exp (-V t) * ‖g t‖ ^ 2) +
      ∫ t in Ioo a' b', Real.exp (-V t) * |deriv g_r t| ^ 2 * Φ t ^ (2 * α) := by
  intro V Ψ A
  have hT_pos : 0 < T := hφ.T_pos; have h2α : 0 ≤ 2 * α := by linarith [hφ.alpha_mem.1]
  have hsub : Ioo a' b' ⊆ Ioo 0 T := Ioo_subset_Ioo ha'.1.1 hb'.1.2
  have hexp_meas := aestronglyMeasurable_exp_neg_variationOnZero hT_pos.le ha'.1.1 hb'.1.2 hh_bv
  have hμ := Measure.restrict_mono hsub (le_refl volume)
  have hA_lp := hu.memLp_yosida.mono_measure hμ; have hg_lp := hg.mono_measure hμ
  have hv_lp := hu.memLp_deriv.mono_measure hμ; have hdg_lp := hg_lp2.mono_measure hμ
  set F1 : ℝ → H := fun t ↦ Real.exp (-V t) • A t
  set F2 : ℝ → ℝ := fun t ↦ Real.exp (-V t) * ‖A t‖ * Φ t ^ α
  set c3 : ℝ := M_Φ ^ (2 * α) / (2 * (τ : ℝ))
  have hF1_lp : MemLp F1 2 (volume.restrict (Ioo a' b')) :=
    hA_lp.norm.mono' (hexp_meas.smul hA_lp.aestronglyMeasurable) (Eventually.of_forall fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (exp_neg_variationOnZero_le_one h_r t))
  have hF2_lp : MemLp F2 2 (volume.restrict (Ioo a' b')) := by
    refine (hA_lp.norm.const_mul (M_Φ ^ α)).mono'
      ((hexp_meas.mul hA_lp.norm.aestronglyMeasurable).mul
        ((Real.continuous_rpow_const hφ.alpha_mem.1).comp_aestronglyMeasurable
          (hΦ_meas.mono_measure hμ))) ?_
    filter_upwards [ae_mono hμ hφ.ae_mem_sdiff] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (Real.rpow_nonneg (hΦ_nn t ht) _))]
    exact (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (exp_neg_variationOnZero_le_one h_r t))
      (Real.rpow_le_rpow (hΦ_nn t ht) (hΦ_le t ht) hφ.alpha_mem.1)
      (Real.rpow_nonneg (hΦ_nn t ht) _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hG2_lp : MemLp (fun t ↦ |deriv g_r t|) 2 (volume.restrict (Ioo a' b')) := by
    simpa only [Real.norm_eq_abs] using hdg_lp.norm
  have hdg_sq_int : IntegrableOn (fun t ↦ |deriv g_r t| ^ 2) (Ioo a' b') volume := by
    simpa only [Real.norm_eq_abs] using integrableOn_norm_sq_of_memLp_two hdg_lp
  have hlim_lhs : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in Ioo a' (b' - h), (Ψ (t + h) - Ψ t))
      (𝓝[>] 0) (𝓝 (Ψ b' - Ψ a')) := by
    have h1 := tendsto_steklov_window_of_continuousWithinAt hφ.measure_null ha'.1.1 hab' hb'.1.2
      (hΨ_int.mono_set hsub) hcont_b' (l := fun h ↦ b' - h) (r := fun _ ↦ b')
      (fun _ hh ↦ Ioo_subset_Ioo_left (by linarith [hh.2])) (fun _ _ ↦ by ring)
      (fun _ _ _ ht ↦ by rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]; linarith [ht.1])
    have h2 := tendsto_steklov_window_of_continuousWithinAt hφ.measure_null ha'.1.1 hab' hb'.1.2
      (hΨ_int.mono_set hsub) hcont_a' (l := fun _ ↦ a') (r := fun h ↦ a' + h)
      (fun _ hh ↦ Ioo_subset_Ioo_right (by linarith [hh.2])) (fun _ _ ↦ by ring)
      (fun _ _ _ ht ↦ by rw [abs_of_pos (sub_pos.2 ht.1)]; linarith [ht.2])
    refine (h1.sub h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hab'))] with h ⟨hh_pos, hh_lt⟩
    rw [integral_shift_sub_eq_boundary hh_pos (by linarith) (hΨ_int.mono_set hsub), mul_sub]
  have hlim_t1 := tendsto_inv_mul_integral_inner_steklov hab'
    (right_mem_Icc.2 zero_le_one) hF1_lp hv_lp
  have hlim_t2 := tendsto_inv_mul_integral_inner_steklov hab'
    (left_mem_Icc.2 zero_le_one) hF2_lp hG2_lp
  set C_q : ℝ := c3 * ∫ s in Ioo a' b', |deriv g_r s| ^ 2
  have hlim_t3 : Tendsto (fun h : ℝ ↦ C_q * h) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using h0.const_mul C_q
  have hev_le : ∀ᶠ h in 𝓝[>] 0,
      h⁻¹ * ∫ t in Ioo a' (b' - h), (Ψ (t + h) - Ψ t) ≤
        (h⁻¹ * ∫ t in Ioo a' (b' - h),
          ⟪F1 (t + 1 * h), ∫ r in Ioo 0 h, (g (t + r) - A (t + r))⟫_ℝ) +
        (h⁻¹ * ∫ t in Ioo a' (b' - h), ⟪F2 (t + 0 * h), ∫ r in Ioo 0 h, |deriv g_r (t + r)|⟫_ℝ) +
        C_q * h := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hab'))] with h ⟨hh_pos, hh_lt⟩
    have hh_ba : h < b' - a' := by linarith
    have hshift_int : IntegrableOn (fun t ↦ Ψ (t + h) - Ψ t) (Ioo a' (b' - h)) volume :=
      (preimage_add_right_Ioo a' b' h ▸
        ((measurePreserving_add_right (volume : Measure ℝ) h).integrableOn_comp_preimage
          (MeasurableEquiv.addRight h).measurableEmbedding (s := Ioo (a' + h) b') (f := Ψ)).2
          (hΨ_int.mono_set (hsub.trans' (Ioo_subset_Ioo_left (by linarith))))).sub
        (hΨ_int.mono_set (hsub.trans' (Ioo_subset_Ioo_right (by linarith))))
    set T1 : ℝ → ℝ := fun t ↦ ⟪F1 (t + 1 * h), ∫ r in Ioo 0 h, (g (t + r) - A (t + r))⟫_ℝ
    set T2 : ℝ → ℝ := fun t ↦ ⟪F2 (t + 0 * h), ∫ r in Ioo 0 h, |deriv g_r (t + r)|⟫_ℝ
    set T3 : ℝ → ℝ := fun t ↦ c3 * h * ∫ r in Ioo 0 h, |deriv g_r (t + r)| ^ 2
    have ht1_int : IntegrableOn T1 (Ioo a' (b' - h)) volume :=
      integrableOn_inner_steklov hh_pos (right_mem_Icc.2 zero_le_one) hF1_lp hv_lp
    have ht2_int : IntegrableOn T2 (Ioo a' (b' - h)) volume :=
      integrableOn_inner_steklov hh_pos (left_mem_Icc.2 zero_le_one) hF2_lp hG2_lp
    obtain ⟨ht3_raw, ht3_bound⟩ := integrable_and_integral_Ioo_shift_le hh_pos hh_ba hdg_sq_int
      (fun _ ↦ sq_nonneg _)
    have ht3_int : IntegrableOn T3 (Ioo a' (b' - h)) volume := ht3_raw.const_mul (c3 * h)
    have hz2 : ∀ᵐ t ∂volume.restrict (Ioo a' (b' - h)), t + h ∉ Z :=
      ae_restrict_of_ae (ae_iff.2 (by
        simp only [Classical.not_not]; change volume ((· + h) ⁻¹' Z) = 0
        rw [(measurePreserving_add_right (volume : Measure ℝ) h).measure_preimage
          (NullMeasurableSet.of_null hφ.measure_null), hφ.measure_null]))
    have hae_step : ∀ᵐ t ∂volume.restrict (Ioo a' (b' - h)),
        Ψ (t + h) - Ψ t ≤ T1 t + T2 t + T3 t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_notMem_of_measure_zero hφ.measure_null,
        hz2] with t ht htz hthz
      have ht_mem : t ∈ Icc 0 T \ Z := ⟨⟨ha'.1.1.trans ht.1.le, by linarith [ht.2, hb'.1.2]⟩, htz⟩
      have hth_mem : t + h ∈ Icc 0 T \ Z :=
        ⟨⟨by linarith [ha'.1.1, ht.1], by linarith [ht.2, hb'.1.2]⟩, hthz⟩
      have hstep := hstep_all ht_mem hth_mem (by linarith)
      have hu_diff : u (t + h) - u t = ∫ r in Ioo 0 h, (g (t + r) - A (t + r)) := by
        let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
        have hadd := setIntegral_Ioo_add_Ioo ht_mem.1.1 (by linarith : t ≤ t + h)
          (IntegrableOn.mono_set (hu.memLp_deriv.integrable one_le_two)
            (Ioo_subset_Ioo_right hth_mem.1.2))
        have hc_add : ∫ r in (0 : ℝ)..h, (g (t + r) - A (t + r)) =
            ∫ s in t..(t + h), (g s - A s) := by
          simpa only [add_zero] using
            intervalIntegral.integral_comp_add_left (f := fun s ↦ g s - A s) t (a := 0) (b := h)
        rw [setIntegral_Ioo_eq_intervalIntegral ht_mem.1.1,
          setIntegral_Ioo_eq_intervalIntegral (by linarith : t ≤ t + h),
          setIntegral_Ioo_eq_intervalIntegral hth_mem.1.1] at hadd
        rw [hu.integral_eq (t + h) hth_mem.1, hu.integral_eq t ht_mem.1, add_sub_add_left_eq_sub,
          setIntegral_Ioo_eq_intervalIntegral hh_pos.le, hc_add, ← hadd, add_sub_cancel_left]
      have ht1_eq : Real.exp (-V (t + h)) * ⟪A (t + h), u (t + h) - u t⟫_ℝ = T1 t := by
        simp only [T1, F1, one_mul, hu_diff, ← real_inner_smul_left]
      have hg_diff : |g_r (t + h) - g_r t| ≤ ∫ r in Ioo 0 h, |deriv g_r (t + r)| := by
        have heq := (hg_ac.mono (by
          rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hT_pos.le]
          exact Icc_subset_Icc ht_mem.1.1 hth_mem.1.2)).integral_deriv_eq_sub
        rw [← heq, ← setIntegral_Ioo_eq_intervalIntegral (by linarith),
          ← show ∫ s in Ioo t (t + h), |deriv g_r s| = ∫ r in Ioo 0 h, |deriv g_r (t + r)| by
            rw [setIntegral_Ioo_eq_intervalIntegral (by linarith),
              setIntegral_Ioo_eq_intervalIntegral hh_pos.le]
            simpa only [add_zero] using (intervalIntegral.integral_comp_add_left
              (f := fun s ↦ |deriv g_r s|) t (a := 0) (b := h)).symm]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := deriv g_r) (μ := volume.restrict (Ioo t (t + h)))
      have ht2_le : Real.exp (-V (t + h)) * ‖A t‖ * |g_r (t + h) - g_r t| * Φ t ^ α ≤ T2 t := by
        have hexp_m := Real.exp_le_exp.2 (neg_le_neg
          (monotoneOn_variationOnZero hh_bv ht_mem.1 hth_mem.1 (by linarith)))
        simp only [T2, F2, zero_mul, add_zero, RCLike.inner_apply, conj_trivial]
        exact (show Real.exp (-V (t + h)) * ‖A t‖ * |g_r (t + h) - g_r t| * Φ t ^ α =
          (Real.exp (-V (t + h)) * ‖A t‖ * Φ t ^ α) * |g_r (t + h) - g_r t| by ring) ▸
          (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_m
            (norm_nonneg _)) (Real.rpow_nonneg (hΦ_nn t ht_mem) _)) hg_diff (abs_nonneg _)
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
              (Real.rpow_nonneg (hΦ_nn t ht_mem) _))).trans_eq (mul_comm _ _)
      have hg_sq : |g_r (t + h) - g_r t| ^ 2 ≤ h * ∫ r in Ioo 0 h, |deriv g_r (t + r)| ^ 2 := by
        have hmp : MeasurePreserving (fun r ↦ t + r) (volume.restrict (Ioo 0 h))
            (volume.restrict (Ioo t (t + h))) := preimage_add_left_Ioo t h ▸
          (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage_emb
            (MeasurableEquiv.addLeft t).measurableEmbedding (Ioo t (t + h))
        exact ((pow_le_pow_left₀ (abs_nonneg _) hg_diff 2).trans
          (sq_setIntegral_Ioo_le_mul_setIntegral_sq hh_pos.le
            ((hG2_lp.mono_measure (Measure.restrict_mono
              (Ioo_subset_Ioo ht.1.le (by linarith [ht.2])) le_rfl)).comp_measurePreserving
              hmp))).trans_eq (by rw [sub_zero])
      have ht3_le : Real.exp (-V (t + h)) * (|g_r (t + h) - g_r t| ^ 2 / (2 * (τ : ℝ))) *
            Φ t ^ (2 * α) ≤ T3 t := by
        have h1 : Real.exp (-V (t + h)) * (|g_r (t + h) - g_r t| ^ 2 / (2 * (τ : ℝ))) *
              Φ t ^ (2 * α) ≤ (|g_r (t + h) - g_r t| ^ 2 / (2 * (τ : ℝ))) * M_Φ ^ (2 * α) := by
          simpa only [one_mul] using mul_le_mul
            (mul_le_mul_of_nonneg_right (exp_neg_variationOnZero_le_one h_r (t + h))
              (by positivity))
            (Real.rpow_le_rpow (hΦ_nn t ht_mem) (hΦ_le t ht_mem) h2α)
            (Real.rpow_nonneg (hΦ_nn t ht_mem) _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hg_sq (show (0 : ℝ) ≤ 2 * (τ : ℝ) by positivity))
          (Real.rpow_nonneg hMΦ_nn (2 * α))
        exact h1.trans (h2.trans_eq (by simp only [T3, c3]; ring))
      linarith
    have ht12_int : IntegrableOn (fun t ↦ T1 t + T2 t) (Ioo a' (b' - h)) volume :=
      ht1_int.add ht2_int
    have hint_le := integral_mono_ae hshift_int (ht12_int.add ht3_int) hae_step
    simp only [Pi.add_apply] at hint_le
    rw [integral_add ht12_int ht3_int, integral_add ht1_int ht2_int] at hint_le
    have ht3_final : h⁻¹ * ∫ t in Ioo a' (b' - h), T3 t ≤ C_q * h := by
      rw [show ∫ t in Ioo a' (b' - h), T3 t =
          c3 * h * ∫ t in Ioo a' (b' - h), ∫ r in Ioo 0 h, |deriv g_r (t + r)| ^ 2 from
        integral_const_mul _ _, show h⁻¹ * (c3 * h * ∫ t in Ioo a' (b' - h), ∫ r in Ioo 0 h,
          |deriv g_r (t + r)| ^ 2) = c3 * ∫ t in Ioo a' (b' - h), ∫ r in Ioo 0 h,
          |deriv g_r (t + r)| ^ 2 by field_simp [hh_pos.ne']]
      exact (mul_le_mul_of_nonneg_left ht3_bound (by simp only [c3]; positivity)).trans_eq
        (by simp only [C_q]; ring)
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_pos.2 hh_pos).le
    rw [mul_add, mul_add] at hmul; linarith
  have hlim_le := le_of_tendsto_of_tendsto hlim_lhs ((hlim_t1.add hlim_t2).add hlim_t3) hev_le
  have hI1_int := integrableOn_inner_of_memLp_two hF1_lp hv_lp
  have hI2_int := integrableOn_inner_of_memLp_two hF2_lp hG2_lp
  have hA2_int := integrableOn_exp_mul_nonneg hT_pos.le ha'.1.1 hb'.1.2 hh_bv
    (integrableOn_norm_sq_of_memLp_two hA_lp) (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hg2_int := integrableOn_exp_mul_nonneg hT_pos.le ha'.1.1 hb'.1.2 hh_bv
    (integrableOn_norm_sq_of_memLp_two hg_lp) (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hdgΦ_int := (integrableOn_exp_dg_sq_rpow hφ hg_lp2 hh_bv hΦ_meas hΦ_nn hΦ_le).mono_set hsub
  have hyoung_ae : ∀ᵐ s ∂volume.restrict (Ioo a' b'),
      ⟪F1 s, g s - A s⟫_ℝ + ⟪F2 s, |deriv g_r s|⟫_ℝ ≤
        (-(1 / 2) * (Real.exp (-V s) * ‖A s‖ ^ 2) + Real.exp (-V s) * ‖g s‖ ^ 2) +
          Real.exp (-V s) * |deriv g_r s| ^ 2 * Φ s ^ (2 * α) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hφ.ae_mem_sdiff] with s hs
    have h1 : ⟪F1 s, g s - A s⟫_ℝ = Real.exp (-V s) * (⟪A s, g s⟫_ℝ - ‖A s‖ ^ 2) := by
      simp only [F1]; rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have h3 : ⟪F2 s, |deriv g_r s|⟫_ℝ = Real.exp (-V s) * (‖A s‖ * (|deriv g_r s| * Φ s ^ α)) := by
      simp only [F2, RCLike.inner_apply, conj_trivial]; ring
    have hsq : (|deriv g_r s| * Φ s ^ α) ^ 2 = |deriv g_r s| ^ 2 * Φ s ^ (2 * α) := by
      rw [mul_pow, ← Real.rpow_two (Φ s ^ α), ← Real.rpow_mul (hΦ_nn s hs), mul_comm α 2]
    rw [h1, h3]
    have hA_g : ⟪A s, g s⟫_ℝ ≤ 1 / 4 * ‖A s‖ ^ 2 + ‖g s‖ ^ 2 := by
      nlinarith [real_inner_le_norm (A s) (g s), sq_nonneg (1 / 2 * ‖A s‖ - ‖g s‖)]
    have hA_dg : ‖A s‖ * (|deriv g_r s| * Φ s ^ α) ≤
        1 / 4 * ‖A s‖ ^ 2 + |deriv g_r s| ^ 2 * Φ s ^ (2 * α) := by
      nlinarith [sq_nonneg (1 / 2 * ‖A s‖ - |deriv g_r s| * Φ s ^ α)]
    nlinarith [(Real.exp_pos (-V s)).le]
  have hAg_int : IntegrableOn (fun s ↦ -(1 / 2) * (Real.exp (-V s) * ‖A s‖ ^ 2) +
      Real.exp (-V s) * ‖g s‖ ^ 2) (Ioo a' b') volume := (hA2_int.const_mul _).add hg2_int
  have hyoung_int := integral_mono_ae (hI1_int.add hI2_int) (hAg_int.add hdgΦ_int) hyoung_ae
  simp only [Pi.add_apply] at hyoung_int
  rw [integral_add hI1_int hI2_int, integral_add hAg_int hdgΦ_int,
    integral_add (hA2_int.const_mul _) hg2_int, integral_const_mul] at hyoung_int
  linarith

private lemma exists_moreauEnvelope_add_upper_bound
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {K R_u : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {u : ℝ → H} (hu_le : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_u) :
    ∃ M_Φ : ℝ, 0 ≤ M_Φ ∧ ∀ t ∈ Icc 0 T \ Z, moreauEnvelope (φ t) τ (u t) + K ≤ M_Φ := by
  obtain ⟨_, _, _, M₀, R_ref, _, _, _, hR_ref, hbdd⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds hφ
  refine ⟨max (M₀ + (R_u + R_ref) ^ 2 / (2 * (τ : ℝ)) + K) 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hdiv := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [hu_le t ht.1] : ‖u t‖ + R_ref ≤ R_u + R_ref) 2) (by positivity : (0 : ℝ) ≤ 2 * τ)
  exact le_trans (by linarith [(hbdd t ht τ hτ hτ1 (u t)).2.1]) (le_max_left _ _)

/-- **Exponential integrating factor Moreau–Yosida energy inequality.** Along any regularized
Moreau–Yosida ODE solution `u` whose resolvent `J_{t,τ}(u t)` stays inside `closedBall 0 r`,
multiplying `Φ t = φ_{t,τ}(u t) + K` by `exp(-V t)` (where `V t = variationOnZero h_r t`)
eliminates the bounded-variation `h_r` term and yields the energy inequality on every subinterval
`[a, b] ⊆ [0, T]` with endpoints outside `Z`. -/
theorem IsMoreauODESolution.exp_variation_moreauEnvelope_sub_le
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {r K : ℝ} {g_r h_r : ℝ → ℝ}
    (hg_ac : AbsolutelyContinuousOnInterval g_r 0 T)
    (hg_lp2 : MemLp (deriv g_r) 2 (volume.restrict (Ioo 0 T)))
    (hh_bv : BoundedVariationOn h_r (Icc 0 T))
    (hreg : ∀ t ∈ Icc 0 T \ Z,
      ∀ w ∈ {x : H | φ t x ≠ ⊤} ∩ Metric.closedBall (0 : H) r,
        0 ≤ (φ t w).toReal + K ∧
        ∀ s ∈ Icc t T \ Z, ∃ w' : H, φ s w' ≠ ⊤ ∧
          ‖w' - w‖ ≤ |g_r s - g_r t| * ((φ t w).toReal + K) ^ α ∧
          (φ s w').toReal ≤ (φ t w).toReal + |h_r s - h_r t| * ((φ t w).toReal + K))
    {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {v₀ : H} {u : ℝ → H} (hu : IsMoreauODESolution φ T τ g v₀ u)
    (hp_bound : ∀ t ∈ Icc 0 T \ Z, ‖proximalMap (φ t) τ (u t)‖ ≤ r)
    {a b : ℝ} (ha : a ∈ Icc 0 T \ Z) (hb : b ∈ Icc a T \ Z) :
    let V := variationOnZero h_r
    let Φ := fun t ↦ moreauEnvelope (φ t) τ (u t) + K
    let Ψ := fun t ↦ Real.exp (-V t) * Φ t
    let A := fun t ↦ (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))
    Ψ b + (1 / 2) * ∫ t in Ioo a b, Real.exp (-V t) * ‖A t‖ ^ 2 ≤
      Ψ a + (∫ t in Ioo a b, Real.exp (-V t) * ‖g t‖ ^ 2) +
      ∫ t in Ioo a b, Real.exp (-V t) * |deriv g_r t| ^ 2 * Φ t ^ (2 * α) := by
  intro V Φ Ψ A
  rcases hb.1.1.eq_or_lt with rfl | hab; · simp
  have hT_pos : 0 < T := hφ.T_pos; have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  have h2α : 0 ≤ 2 * α := by linarith [hφ.alpha_mem.1]
  have hb_sdiff : b ∈ Icc 0 T \ Z := ⟨⟨ha.1.1.trans hab.le, hb.1.2⟩, hb.2⟩
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  set R_u : ℝ := max R₀ 0
  have hu_le : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_u := fun t ht ↦ (hR₀ t ht).trans (le_max_left _ _)
  obtain ⟨M_Φ, hMΦ_nn, hΦ_le⟩ := exists_moreauEnvelope_add_upper_bound hφ (K := K) hτ hτ1 hu_le
  have hΦ_nn : ∀ t ∈ Icc 0 T \ Z, 0 ≤ Φ t := fun t ht ↦
    (moreauEnvelope_add_nonneg_of_norm_proximalMap_le hφ hreg hτ ht (hp_bound t ht)).2.2
  set M_A : ℝ := (τ : ℝ)⁻¹ * (R_u + max r 0); have hMA_nn : 0 ≤ M_A := by positivity
  have hA_le : ∀ t ∈ Icc 0 T \ Z, ‖A t‖ ≤ M_A := fun t ht ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ_pos).le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (by linarith [hu_le t ht.1, hp_bound t ht, le_max_left r 0])) (inv_pos.2 hτ_pos).le
  have hexp_meas := aestronglyMeasurable_exp_neg_variationOnZero hT_pos.le le_rfl le_rfl hh_bv
  have hexp_le1 := exp_neg_variationOnZero_le_one h_r
  have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioo 0 T)) :=
    (IsYotsutaniPotentialFamily.aestronglyMeasurable_moreauEnvelope_comp hφ hτ hτ1 le_rfl le_rfl
      ((hu.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))).add aestronglyMeasurable_const
  have hΨ_int : IntegrableOn Ψ (Ioo 0 T) volume :=
    (integrableOn_const (C := M_Φ) (by simp)).mono' (hexp_meas.mul hΦ_meas)
      (hφ.ae_mem_sdiff.mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hΦ_nn t ht))]
        exact (mul_le_of_le_one_left (hΦ_nn t ht) (hexp_le1 t)).trans (hΦ_le t ht))
  obtain ⟨D₁, hD₁_cnt, hD₁⟩ :=
    IsYotsutaniPotentialFamily.exists_countable_continuousWithinAt_moreau_comp
      hφ hτ hτ1 hu.continuousOn
  set V_clamp : ℝ → ℝ := fun t ↦ variationOnZero h_r (min (max t 0) T)
  set ZD : Set ℝ := Z ∪ (D₁ ∪ {t : ℝ | ¬ ContinuousAt V_clamp t})
  have hZD_null : volume ZD = 0 := measure_union_null hφ.measure_null
    ((hD₁_cnt.union (clampedVariation_monotone hT_pos.le hh_bv).countable_not_continuousAt
      ).measure_zero volume)
  have hΨ_cont : ∀ t ∈ Icc 0 T \ ZD, ContinuousWithinAt Ψ (Icc 0 T \ Z) t := fun t ht ↦ by
    have hc : ContinuousAt V_clamp t := by by_contra hnc; exact ht.2 (Or.inr (Or.inr hnc))
    have hVc : ContinuousWithinAt V (Icc 0 T \ Z) t :=
      hc.continuousWithinAt.congr (fun _ hs ↦ by
        simp only [V_clamp, V, max_eq_left hs.1.1, min_eq_left hs.1.2])
        (by simp only [V_clamp, V, max_eq_left ht.1.1, min_eq_left ht.1.2])
    exact (Real.continuous_exp.continuousAt.comp_continuousWithinAt hVc.neg).mul
      ((hD₁ t ⟨ht.1, fun h ↦ h.elim (fun hz ↦ ht.2 (Or.inl hz))
        (fun hd ↦ ht.2 (Or.inr (Or.inl hd)))⟩).1.add continuousWithinAt_const)
  set mid : ℝ := (a + b) / 2
  have hmid_a : a < mid := by simp only [mid]; linarith
  have hmid_b : mid < b := by simp only [mid]; linarith
  obtain ⟨an, han_mem, han_tend⟩ := exists_seq_Ioo_sdiff_tendsto_left hmid_a hZD_null
  obtain ⟨bn, hbn_mem, hbn_tend⟩ := exists_seq_Ioo_sdiff_tendsto_right hmid_b hZD_null
  have han_sdiff : ∀ n, an n ∈ Icc 0 T \ Z := fun n ↦
    ⟨⟨ha.1.1.trans (han_mem n).1.1.le, ((han_mem n).1.2.trans hmid_b).le.trans hb.1.2⟩,
      fun hz ↦ (han_mem n).2 (Or.inl hz)⟩
  have hbn_sdiff : ∀ n, bn n ∈ Icc 0 T \ Z := fun n ↦
    ⟨⟨ha.1.1.trans (hmid_a.trans (hbn_mem n).1.1).le, (hbn_mem n).1.2.le.trans hb.1.2⟩,
      fun hz ↦ (hbn_mem n).2 (Or.inl hz)⟩
  have hsub_ab : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha.1.1 hb.1.2
  have hA2_int := integrableOn_exp_mul_nonneg hT_pos.le ha.1.1 hb.1.2 hh_bv
    ((integrableOn_norm_sq_of_memLp_two hu.memLp_yosida).mono_set hsub_ab)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hg2_int := integrableOn_exp_mul_nonneg hT_pos.le ha.1.1 hb.1.2 hh_bv
    ((integrableOn_norm_sq_of_memLp_two hg).mono_set hsub_ab)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hdgΦ_int :=
    (integrableOn_exp_dg_sq_rpow hφ hg_lp2 hh_bv hΦ_meas hΦ_nn hΦ_le).mono_set hsub_ab
  set err : ℝ → ℝ → ℝ := fun s t ↦ M_A * ‖u t - u s‖ + M_A * M_Φ ^ α * |g_r t - g_r s| +
    (M_Φ ^ (2 * α) / (2 * (τ : ℝ))) * |g_r t - g_r s| ^ 2
  have herr_bound : ∀ {s t : ℝ}, s ∈ Icc 0 T \ Z → t ∈ Icc 0 T \ Z → s ≤ t →
      Ψ t - Ψ s ≤ err s t := fun {s t} hs ht hst ↦ by
    have hstep := exp_variation_step_le hφ hh_bv hreg hτ hs ht hst (hp_bound s hs)
    dsimp only at hstep
    have h1 : Real.exp (-V t) * ⟪A t, u t - u s⟫_ℝ ≤ M_A * ‖u t - u s‖ :=
      (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (Real.exp_pos _).le).trans
        ((mul_le_mul (hexp_le1 t) (mul_le_mul_of_nonneg_right (hA_le t ht) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _))
    have h2 : Real.exp (-V t) * ‖A s‖ * |g_r t - g_r s| * Φ s ^ α ≤
        M_A * M_Φ ^ α * |g_r t - g_r s| :=
      (show Real.exp (-V t) * ‖A s‖ * |g_r t - g_r s| * Φ s ^ α =
        (Real.exp (-V t) * ‖A s‖) * Φ s ^ α * |g_r t - g_r s| by ring) ▸
      mul_le_mul_of_nonneg_right (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _)
        (hexp_le1 t)).trans (hA_le s hs)) (Real.rpow_le_rpow (hΦ_nn s hs) (hΦ_le s hs)
        hφ.alpha_mem.1) (Real.rpow_nonneg (hΦ_nn s hs) _) hMA_nn) (abs_nonneg _)
    have h3 : Real.exp (-V t) * (|g_r t - g_r s| ^ 2 / (2 * (τ : ℝ))) * Φ s ^ (2 * α) ≤
        (M_Φ ^ (2 * α) / (2 * (τ : ℝ))) * |g_r t - g_r s| ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (hexp_le1 t) (by positivity))
        (Real.rpow_le_rpow (hΦ_nn s hs) (hΦ_le s hs) h2α)
        (Real.rpow_nonneg (hΦ_nn s hs) _) (by positivity)).trans_eq (by ring)
    simp only [err]; linarith
  have hg_cont : ContinuousOn g_r (Icc 0 T) := by
    simpa only [uIcc_of_le hT_pos.le] using hg_ac.continuousOn
  have herr_tend : ∀ {x : ℝ} {s : ℕ → ℝ} (hx : x ∈ Icc 0 T), (∀ n, s n ∈ Icc 0 T) →
      Tendsto s atTop (𝓝 x) →
      Tendsto (fun n ↦ err x (s n)) atTop (𝓝 0) ∧ Tendsto (fun n ↦ err (s n) x) atTop (𝓝 0) := by
    intro x s hx hs htend
    have hsw := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall hs)
    have hu1 : Tendsto (fun n ↦ ‖u (s n) - u x‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, norm_zero] using
        (((hu.continuousOn x hx).tendsto.comp hsw).sub (tendsto_const_nhds (x := u x))).norm
    have hg1 : Tendsto (fun n ↦ |g_r (s n) - g_r x|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, abs_zero] using
        (((hg_cont x hx).tendsto.comp hsw).sub (tendsto_const_nhds (x := g_r x))).abs
    have hlim : Tendsto (fun n ↦ err x (s n)) atTop (𝓝 0) := by
      simpa only [err, mul_zero, zero_pow two_ne_zero, add_zero] using
        ((hu1.const_mul M_A).add (hg1.const_mul (M_A * M_Φ ^ α))).add
          ((hg1.pow 2).const_mul (M_Φ ^ (2 * α) / (2 * (τ : ℝ))))
    exact ⟨hlim, hlim.congr fun n ↦ by simp only [err, norm_sub_rev, abs_sub_comm]⟩
  have hA2_tend : Tendsto (fun n ↦ ∫ t in Ioo (an n) (bn n), Real.exp (-V t) * ‖A t‖ ^ 2)
      atTop (𝓝 (∫ t in Ioo a b, Real.exp (-V t) * ‖A t‖ ^ 2)) := by
    have hcont := continuousOn_setIntegral_Ioo_right hab.le hA2_int
    have h1 := (hcont b (right_mem_Icc.2 hab.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbn_tend
        (Eventually.of_forall fun n ↦ ⟨(hmid_a.trans (hbn_mem n).1.1).le, (hbn_mem n).1.2.le⟩))
    have h2 := (hcont a (left_mem_Icc.2 hab.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ han_tend
        (Eventually.of_forall fun n ↦ ⟨(han_mem n).1.1.le, ((han_mem n).1.2.trans hmid_b).le⟩))
    refine (show Tendsto (fun n ↦ (∫ t in a..bn n, Real.exp (-V t) * ‖A t‖ ^ 2) -
        ∫ t in a..an n, Real.exp (-V t) * ‖A t‖ ^ 2) atTop
        (𝓝 (∫ t in Ioo a b, Real.exp (-V t) * ‖A t‖ ^ 2)) by
      simpa only [Function.comp_def, intervalIntegral.integral_same, sub_zero,
        setIntegral_Ioo_eq_intervalIntegral hab.le] using h1.sub h2).congr fun n ↦ ?_
    have hab_n : an n ≤ bn n := ((han_mem n).1.2.trans (hbn_mem n).1.1).le
    have hadd := setIntegral_Ioo_add_Ioo (han_mem n).1.1.le hab_n
      (hA2_int.mono_set (Ioo_subset_Ioo_right (hbn_mem n).1.2.le))
    rw [setIntegral_Ioo_eq_intervalIntegral (han_mem n).1.1.le,
      setIntegral_Ioo_eq_intervalIntegral ((han_mem n).1.1.le.trans hab_n)] at hadd; linarith
  refine le_of_tendsto_of_tendsto'
    (by simpa only [sub_zero] using
        (tendsto_const_nhds.sub (herr_tend hb_sdiff.1 (fun n ↦ (hbn_sdiff n).1) hbn_tend).2).add
          (hA2_tend.const_mul (1 / 2)))
    (by simpa only [add_zero] using
        ((tendsto_const_nhds.add (herr_tend ha.1 (fun n ↦ (han_sdiff n).1) han_tend).1).add
          tendsto_const_nhds).add tendsto_const_nhds) fun n ↦ ?_
  have hcore := exp_variation_moreauEnvelope_sub_le_of_continuousWithinAt hφ hg_ac hg_lp2 hh_bv hτ
    hg hu hMΦ_nn hΦ_meas hΦ_nn hΦ_le hΨ_int
    (fun hs ht hst ↦ exp_variation_step_le hφ hh_bv hreg hτ hs ht hst (hp_bound _ hs))
    (han_sdiff n) (hbn_sdiff n) ((han_mem n).1.2.trans (hbn_mem n).1.1)
    (hΨ_cont (an n) ⟨(han_sdiff n).1, (han_mem n).2⟩)
    (hΨ_cont (bn n) ⟨(hbn_sdiff n).1, (hbn_mem n).2⟩)
  dsimp only at hcore
  have hsub_n := Ioo_subset_Ioo (han_mem n).1.1.le (hbn_mem n).1.2.le
  linarith [herr_bound ha (han_sdiff n) (han_mem n).1.1.le,
    herr_bound (hbn_sdiff n) hb_sdiff (hbn_mem n).1.2.le,
    setIntegral_mono_set hg2_int (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le
      (sq_nonneg _)) (Eventually.of_forall hsub_n),
    setIntegral_mono_set hdgΦ_int (by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_ab le_rfl) hφ.ae_mem_sdiff] with t ht
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (Real.rpow_nonneg (hΦ_nn t ht) _)) (Eventually.of_forall hsub_n)]

end EnergyInequality

/-! ### Uniform-in-`τ` energy and Yosida-`L²` bounds -/

section UniformBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

private lemma rpow_le_one_add_of_le_one {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p ≤ 1 + x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_rpow hx hx1 hp0).trans (by rw [Real.one_rpow]; linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hp1).trans (by rw [Real.rpow_one]; linarith)

/-- Uniform Grönwall weight decomposition across the three regimes of `α ∈ [0, 1]`. -/
private lemma exists_yotsutani_gronwall_weight
    {T α C_L : ℝ} {g_r h_r : ℝ → ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hCL : 0 ≤ C_L)
    (hg_lp : MemLp (deriv g_r) (yotsutaniExponent α) (volume.restrict (Ioo 0 T))) :
    ∃ (C_add C_W : ℝ) (add_f : ℝ → ℝ),
      0 ≤ C_add ∧ 0 ≤ C_W ∧ IntegrableOn add_f (Ioo 0 T) volume ∧
      (∀ t, 0 ≤ add_f t) ∧ (∫ t in Ioo 0 T, add_f t) ≤ C_add ∧
      ∀ {Φ : ℝ → ℝ}, (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ Φ t) →
      IntegrableOn Φ (Ioo 0 T) volume → (∫ t in Ioo 0 T, Φ t) ≤ C_L →
      ∃ w : ℝ → ℝ, IntegrableOn w (Ioo 0 T) volume ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ w t) ∧ (∫ t in Ioo 0 T, w t) ≤ C_W ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          Real.exp (-variationOnZero h_r t) * |deriv g_r t| ^ 2 * Φ t ^ (2 * α) ≤
            add_f t + w t * (Real.exp (-variationOnZero h_r t) * Φ t) := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hg_lp2 := hg_lp.mono_exponent (two_le_yotsutaniExponent α)
  have hdg_sq_int : IntegrableOn (fun t ↦ |deriv g_r t| ^ 2) (Ioo 0 T) volume := by
    simpa only [Real.norm_eq_abs] using integrableOn_norm_sq_of_memLp_two hg_lp2
  by_cases hα1 : α ≤ 1 / 2
  · refine ⟨_, _, fun t ↦ |deriv g_r t| ^ 2, integral_nonneg fun _ ↦ sq_nonneg _,
      integral_nonneg fun _ ↦ sq_nonneg _, hdg_sq_int, fun _ ↦ sq_nonneg _, le_rfl,
      fun {Φ} hΦ_nn _ _ ↦ ⟨fun t ↦ |deriv g_r t| ^ 2, hdg_sq_int,
        Eventually.of_forall fun _ ↦ sq_nonneg _, le_rfl, hΦ_nn.mono fun t hΦt ↦ ?_⟩⟩
    have hmul := mul_le_mul_of_nonneg_left
      (rpow_le_one_add_of_le_one hΦt (by linarith [hα.1] : 0 ≤ 2 * α) (by linarith : 2 * α ≤ 1))
      (mul_nonneg (Real.exp_pos (-variationOnZero h_r t)).le (sq_nonneg |deriv g_r t|))
    linarith [mul_le_of_le_one_left (sq_nonneg |deriv g_r t|)
      (exp_neg_variationOnZero_le_one h_r t)]
  · push Not at hα1
    by_cases hα2 : α < 1
    · set p : ℝ := 1 / (1 - α); set q : ℝ := 2 * α - 1
      set p₁ : ℝ := 1 / (2 * (1 - α)); set p₂ : ℝ := 1 / q
      have hp_pos : 0 < p := div_pos one_pos (by linarith); have hq_pos : 0 < q := by linarith
      have hp₁_gt : 1 < p₁ := by rw [one_lt_div (by linarith)]; linarith
      have hp₂_gt : 1 < p₂ := by rw [one_lt_div hq_pos]; linarith
      have hdg_p_lp : MemLp (deriv g_r) (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) := by
        rwa [yotsutaniExponent_of_half_lt_lt_one hα1 hα2] at hg_lp
      have hdg_p_int : IntegrableOn (fun t ↦ |deriv g_r t| ^ p) (Ioo 0 T) volume := by
        rw [IntegrableOn]; simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
          hdg_p_lp.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp_pos).ne' ENNReal.ofReal_ne_top
      have hconj : p₁.HolderConjugate p₂ := Real.holderConjugate_iff.2
        ⟨hp₁_gt, by simp only [p₁, p₂, q, one_div, inv_inv]; ring⟩
      refine ⟨0, (∫ t in Ioo 0 T, |deriv g_r t| ^ p) + C_L, fun _ ↦ 0, le_rfl,
        add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hCL,
        integrableOn_zero, fun _ ↦ le_rfl, by simp, fun {Φ} hΦ_nn hΦ_int hΦ_L1 ↦ ?_⟩
      set w : ℝ → ℝ := fun t ↦ |deriv g_r t| ^ 2 * Φ t ^ q
      have hw_dom : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ w t ∧ w t ≤ |deriv g_r t| ^ p + Φ t := by
        filter_upwards [hΦ_nn] with t hΦt
        refine ⟨mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hΦt _), ?_⟩
        have hy := Real.young_inequality (|deriv g_r t| ^ 2) (Φ t ^ q) hconj
        rw [abs_of_nonneg (sq_nonneg |deriv g_r t|), abs_of_nonneg (Real.rpow_nonneg hΦt q)] at hy
        have h1 : (|deriv g_r t| ^ 2) ^ p₁ = |deriv g_r t| ^ p := by
          rw [← Real.rpow_two |deriv g_r t|, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; simp only [p₁, p]; field_simp [show (1 - α) ≠ 0 by linarith]
        have h2 : (Φ t ^ q) ^ p₂ = Φ t := by
          rw [← Real.rpow_mul hΦt, show q * p₂ = 1 by simp only [p₂]; field_simp [hq_pos.ne'],
            Real.rpow_one]
        have hd1 := div_le_self (Real.rpow_nonneg (sq_nonneg |deriv g_r t|) p₁) hp₁_gt.le
        have hd2 := div_le_self (Real.rpow_nonneg (Real.rpow_nonneg hΦt q) p₂) hp₂_gt.le
        rw [h1, h2] at hy; rw [h1] at hd1; rw [h2] at hd2; simp only [w]; linarith
      have hw_int : IntegrableOn w (Ioo 0 T) volume := (hdg_p_int.add hΦ_int).mono'
        (((hg_lp2.norm.aestronglyMeasurable.pow 2).congr (Eventually.of_forall fun _ ↦ by
          simp [Real.norm_eq_abs])).mul ((Real.continuous_rpow_const hq_pos.le
            ).comp_aestronglyMeasurable hΦ_int.aestronglyMeasurable))
        (hw_dom.mono fun _ ⟨h1, h2⟩ ↦ by rw [Real.norm_of_nonneg h1]; exact h2)
      refine ⟨w, hw_int, hw_dom.mono fun _ ht ↦ ht.1, ?_, hΦ_nn.mono fun t hΦt ↦ ?_⟩
      · have h1 := integral_mono_ae hw_int (hdg_p_int.add hΦ_int) (hw_dom.mono fun _ ht ↦ ht.2)
        simp only [Pi.add_apply] at h1; rw [integral_add hdg_p_int hΦ_int] at h1; linarith
      · have hpow_eq : Φ t ^ (2 * α) = Φ t ^ q * Φ t := by
          rcases hΦt.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
          · rw [show 2 * α = q + 1 by simp only [q]; ring, Real.rpow_add hpos, Real.rpow_one]
        rw [zero_add, hpow_eq]; simp only [w]; linarith
    · have hα_eq : α = 1 := le_antisymm hα.2 (not_lt.1 hα2)
      have hdg_top : MemLp (deriv g_r) ⊤ (volume.restrict (Ioo 0 T)) := by
        rwa [hα_eq, yotsutaniExponent_one] at hg_lp
      set M_g' : ℝ := (eLpNormEssSup (deriv g_r) (volume.restrict (Ioo 0 T))).toReal
      have hdg_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), |deriv g_r t| ≤ M_g' := by
        have hfin : eLpNormEssSup (deriv g_r) (volume.restrict (Ioo 0 T)) ≠ ⊤ := by
          have h := hdg_top.eLpNorm_lt_top.ne
          rwa [eLpNorm_exponent_top] at h; exact hdg_top.aestronglyMeasurable
        refine (ae_le_eLpNormEssSup (f := deriv g_r) (μ := volume.restrict (Ioo 0 T))).mono
          fun t ht ↦ ?_
        have h1 := ENNReal.toReal_mono hfin ht
        rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs] at h1
      refine ⟨0, M_g' ^ 2 * C_L, fun _ ↦ 0, le_rfl, mul_nonneg (sq_nonneg _) hCL,
        integrableOn_zero, fun _ ↦ le_rfl, by simp, fun {Φ} hΦ_nn hΦ_int hΦ_L1 ↦
          ⟨fun t ↦ M_g' ^ 2 * Φ t, hΦ_int.const_mul _,
            hΦ_nn.mono fun _ h ↦ mul_nonneg (sq_nonneg _) h,
            by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hΦ_L1 (sq_nonneg _),
            hdg_ae.mono fun t hdg_t ↦ ?_⟩⟩
      simp only [zero_add, hα_eq, mul_one, Real.rpow_two]
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdg_t 2)
        (mul_nonneg (Real.exp_pos (-variationOnZero h_r t)).le (sq_nonneg (Φ t)))]

/-- **Uniform-in-`τ` energy and Yosida-`L²` bounds on arbitrary subintervals.** For any Yotsutani
potential family `φ` and bounds `R_v, M_g ≥ 0`, there exist constants `R_u, K, C_L, C_E, C_W, V_T`
independent of `τ ∈ (0, 1]` and of `φ 0 v₀` controlling `‖u t‖`, `∫ (φ_{t,τ}(u t) + K)`, and the
growth of `φ_{b,τ}(u b) + K` and `∫_a^b ‖A_{t,τ}(u t)‖²` from any `a ∈ [0, T] \ Z`. -/
theorem IsYotsutaniPotentialFamily.exists_uniform_moreauODE_energy_bound
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {R_v M_g : ℝ} (hRv : 0 ≤ R_v) (hMg : 0 ≤ M_g) :
    ∃ R_u K C_L C_E C_W V_T : ℝ,
      0 ≤ R_u ∧ 0 < K ∧ 0 ≤ C_L ∧ 0 ≤ C_E ∧ 0 ≤ C_W ∧ 0 ≤ V_T ∧
      ∀ {τ : ℝ≥0}, 0 < τ → τ ≤ 1 → ∀ {v₀ : H}, ‖v₀‖ ≤ R_v →
      ∀ {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))), ‖hg.toLp g‖ ≤ M_g →
      ∀ {u : ℝ → H}, IsMoreauODESolution φ T τ g v₀ u →
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_u) ∧ (∀ t ∈ Icc 0 T \ Z, 0 ≤ moreauEnvelope (φ t) τ (u t) + K) ∧
        IntegrableOn (fun t ↦ moreauEnvelope (φ t) τ (u t) + K) (Ioo 0 T) volume ∧
        (∫ t in Ioo 0 T, (moreauEnvelope (φ t) τ (u t) + K)) ≤ C_L ∧
        ∀ a ∈ Icc 0 T \ Z, ∀ b ∈ Icc a T \ Z,
          moreauEnvelope (φ b) τ (u b) + K ≤
            Real.exp V_T * ((moreauEnvelope (φ a) τ (u a) + K + C_E) * (1 + C_W * Real.exp C_W)) ∧
          (∫ t in Ioo a b, ‖(τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))‖ ^ 2) ≤
            2 * Real.exp V_T *
              ((moreauEnvelope (φ a) τ (u a) + K + C_E) * (1 + C_W * Real.exp C_W)) := by
  have hT_pos : 0 < T := hφ.T_pos
  obtain ⟨R_u, C_L₀, hRu, hCL₀, hnorm_L1⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreauODE_norm_and_L1_bound hφ hRv hMg
  obtain ⟨_, _, C₃, _, _, _, _, hC₃, _, hbdd⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds hφ
  set r : ℝ := max (C₃ * (R_u + 1)) 1
  obtain ⟨K, hK, g_r, h_r, hg_ac, hg_lp, hh_bv, hreg⟩ :=
    hφ.regularity r (lt_of_lt_of_le one_pos (le_max_right _ _))
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hg_lp2 := hg_lp.mono_exponent (two_le_yotsutaniExponent α)
  set V := variationOnZero h_r; set V_T : ℝ := V T; set C_L : ℝ := C_L₀ + K * T
  have hCL_nn : 0 ≤ C_L := by positivity
  obtain ⟨C_add, C_W, add_f, hCadd, hCW, hadd_f_int, hadd_f_nn, hadd_int, hweight_ex⟩ :=
    exists_yotsutani_gronwall_weight (h_r := h_r) hφ.alpha_mem hCL_nn hg_lp
  set C_E : ℝ := M_g ^ 2 + C_add
  refine ⟨R_u, K, C_L, C_E, C_W, V_T, hRu, hK, hCL_nn, by positivity, hCW,
    variationOnZero_nonneg h_r T, ?_⟩
  intro τ hτ hτ1 v₀ hv₀ g hg hg_le u hu
  obtain ⟨hu_le, hme_int, hme_L1⟩ := hnorm_L1 hτ hτ1 hv₀ hg hg_le hu
  set Φ : ℝ → ℝ := fun t ↦ moreauEnvelope (φ t) τ (u t) + K
  set Ψ : ℝ → ℝ := fun t ↦ Real.exp (-V t) * Φ t
  set A : ℝ → H := fun t ↦ (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))
  have hp_bound : ∀ t ∈ Icc 0 T \ Z, ‖proximalMap (φ t) τ (u t)‖ ≤ r := fun t ht ↦
    ((hbdd t ht τ hτ hτ1 (u t)).2.2.trans (by nlinarith [hu_le t ht.1])).trans (le_max_left _ _)
  have hΦ_nn : ∀ t ∈ Icc 0 T \ Z, 0 ≤ Φ t := fun t ht ↦
    (moreauEnvelope_add_nonneg_of_norm_proximalMap_le hφ hreg hτ ht (hp_bound t ht)).2.2
  have hΦ_int : IntegrableOn Φ (Ioo 0 T) volume := hme_int.add (integrableOn_const (by simp))
  have hΦ_L1 : ∫ t in Ioo 0 T, Φ t ≤ C_L := by
    rw [integral_add hme_int (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT_pos.le]
    linarith [integral_mono hme_int hme_int.abs (fun t ↦ le_abs_self _)]
  refine ⟨hu_le, hΦ_nn, hΦ_int, hΦ_L1, ?_⟩
  obtain ⟨w, hw_int, hw_nn, hw_le, hw_pt⟩ :=
    hweight_ex (hφ.ae_mem_sdiff.mono fun t ht ↦ hΦ_nn t ht) hΦ_int hΦ_L1
  obtain ⟨M_Φ, _, hΦ_le⟩ := exists_moreauEnvelope_add_upper_bound hφ (K := K) hτ hτ1 hu_le
  have hexp_meas := aestronglyMeasurable_exp_neg_variationOnZero hT_pos.le le_rfl le_rfl hh_bv
  have hexp_le1 := exp_neg_variationOnZero_le_one h_r
  have hexp_ge : ∀ t ∈ Icc 0 T, Real.exp (-V_T) ≤ Real.exp (-V t) := fun t ht ↦
    Real.exp_le_exp.2 (neg_le_neg (monotoneOn_variationOnZero hh_bv ht (right_mem_Icc.2 hT_pos.le)
      ht.2))
  have hwΨ_int : IntegrableOn (fun t ↦ w t * Ψ t) (Ioo 0 T) volume := (hw_int.const_mul M_Φ).mono'
    (hw_int.aestronglyMeasurable.mul (hexp_meas.mul hΦ_int.aestronglyMeasurable)) (by
      filter_upwards [hφ.ae_mem_sdiff, hw_nn] with t ht hwt
      rw [Real.norm_of_nonneg (mul_nonneg hwt (mul_nonneg (Real.exp_pos _).le (hΦ_nn t ht)))]
      exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (hΦ_nn t ht)
        (hexp_le1 t)).trans (hΦ_le t ht)) hwt).trans_eq (mul_comm _ _))
  have hdgΦ_int :=
    integrableOn_exp_dg_sq_rpow hφ hg_lp2 hh_bv hΦ_int.aestronglyMeasurable hΦ_nn hΦ_le
  have hg_sq_int := integrableOn_norm_sq_of_memLp_two hg
  have hA_sq_int := integrableOn_norm_sq_of_memLp_two hu.memLp_yosida
  intro a ha b hb
  have hstep_int : ∀ c ∈ Icc a T \ Z,
      Ψ c + (1 / 2) * ∫ t in Ioo a c, Real.exp (-V t) * ‖A t‖ ^ 2 ≤
        (Ψ a + C_E) + ∫ t in Ioo a c, w t * Ψ t := fun c hc ↦ by
    have henergy := hu.exp_variation_moreauEnvelope_sub_le hφ hg_ac hg_lp2 hh_bv hreg hτ hτ1 hg
      hp_bound ha hc
    dsimp only at henergy
    have hsub_ac : Ioo a c ⊆ Ioo 0 T := Ioo_subset_Ioo ha.1.1 hc.1.2
    have hg_bound : ∫ t in Ioo a c, Real.exp (-V t) * ‖g t‖ ^ 2 ≤ M_g ^ 2 :=
      ((integral_mono_ae (integrableOn_exp_mul_nonneg hT_pos.le ha.1.1 hc.1.2 hh_bv
          (hg_sq_int.mono_set hsub_ac) (Eventually.of_forall fun _ ↦ sq_nonneg _))
          (hg_sq_int.mono_set hsub_ac)
          (Eventually.of_forall fun t ↦ mul_le_of_le_one_left (sq_nonneg _) (hexp_le1 t))).trans
        (setIntegral_mono_set hg_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub_ac))).trans
        ((integral_sq_eq_norm_toLp_sq hg).trans_le (pow_le_pow_left₀ (norm_nonneg _) hg_le 2))
    have hdg_bound : ∫ t in Ioo a c, Real.exp (-V t) * |deriv g_r t| ^ 2 * Φ t ^ (2 * α) ≤
        C_add + ∫ t in Ioo a c, w t * Ψ t := by
      have h1 := integral_mono_ae (hdgΦ_int.mono_set hsub_ac)
        ((hadd_f_int.mono_set hsub_ac).add (hwΨ_int.mono_set hsub_ac))
        (ae_mono (Measure.restrict_mono hsub_ac le_rfl) hw_pt)
      simp only [Pi.add_apply] at h1
      rw [integral_add (hadd_f_int.mono_set hsub_ac) (hwΨ_int.mono_set hsub_ac)] at h1
      linarith [setIntegral_mono_set hadd_f_int (Eventually.of_forall hadd_f_nn)
        (Eventually.of_forall hsub_ac)]
    simp only [C_E]; linarith
  have hsub_ab : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha.1.1 hb.1.2
  have hΨa_nn : 0 ≤ Ψ a := mul_nonneg (Real.exp_pos _).le (hΦ_nn a ha)
  have hae_ab := ae_mono (Measure.restrict_mono hsub_ab le_rfl) hφ.ae_mem_sdiff
  have hgronwall := ae_le_mul_exp_of_ae_le_add_setIntegral (a := a) (b := b) (C := Ψ a + C_E)
    (y := Ψ) (w := w) (by positivity)
    (by filter_upwards [hae_ab] with t ht; exact mul_nonneg (Real.exp_pos _).le (hΦ_nn t ht))
    ⟨M_Φ, by filter_upwards [hae_ab] with t ht
             exact (mul_le_of_le_one_left (hΦ_nn t ht) (hexp_le1 t)).trans (hΦ_le t ht)⟩
    (hw_int.mono_set hsub_ab) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ab] with t ht ht_sdiff
      linarith [hstep_int t ⟨⟨ht.1.le, ht.2.le.trans hb.1.2⟩, ht_sdiff.2⟩,
        integral_nonneg (μ := volume.restrict (Ioo a t))
          fun s ↦ mul_nonneg (Real.exp_pos (-V s)).le (sq_nonneg ‖A s‖)])
  have hΨ_ae_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), Ψ t ≤ (Ψ a + C_E) * Real.exp C_W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgronwall] with t ht hgt
    have hsub_at : Ioo a t ⊆ Ioo 0 T := Ioo_subset_Ioo ha.1.1 (ht.2.le.trans hb.1.2)
    have hmax_le : ∫ s in Ioo a t, max (w s) 0 ≤ C_W :=
      (integral_congr_ae (by
        filter_upwards [ae_mono (Measure.restrict_mono hsub_at le_rfl) hw_nn] with _ hs
        exact max_eq_left hs)).trans_le
        ((setIntegral_mono_set hw_int hw_nn (Eventually.of_forall hsub_at)).trans hw_le)
    exact hgt.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmax_le) (by positivity))
  have hwΨ_le : ∫ t in Ioo a b, w t * Ψ t ≤ C_W * ((Ψ a + C_E) * Real.exp C_W) := by
    have h1 := integral_mono_ae (hwΨ_int.mono_set hsub_ab) ((hw_int.mono_set hsub_ab).mul_const _)
      (by filter_upwards [ae_mono (Measure.restrict_mono hsub_ab le_rfl) hw_nn, hΨ_ae_bound]
          with t hwt hΨt; exact mul_le_mul_of_nonneg_left hΨt hwt)
    rw [integral_mul_const] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((setIntegral_mono_set hw_int hw_nn
      (Eventually.of_forall hsub_ab)).trans hw_le) (mul_nonneg (by positivity) (Real.exp_pos _).le))
  have hcomb_b : Ψ b + (1 / 2) * ∫ t in Ioo a b, Real.exp (-V t) * ‖A t‖ ^ 2 ≤
      (Φ a + C_E) * (1 + C_W * Real.exp C_W) := by
    have hfac_nn : 0 ≤ 1 + C_W * Real.exp C_W := by positivity
    nlinarith [hstep_int b hb, mul_le_of_le_one_left (hΦ_nn a ha) (hexp_le1 a)]
  have hb_sdiff : b ∈ Icc 0 T \ Z := ⟨⟨ha.1.1.trans hb.1.1, hb.1.2⟩, hb.2⟩
  have hexp_inv : Real.exp V_T * Real.exp (-V_T) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨?_, ?_⟩
  · have hA2_nn : 0 ≤ ∫ t in Ioo a b, Real.exp (-V t) * ‖A t‖ ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (hexp_ge b hb_sdiff.1) (hΦ_nn b hb_sdiff)).trans
        (by linarith : Ψ b ≤ (Φ a + C_E) * (1 + C_W * Real.exp C_W))) (Real.exp_pos V_T).le
    rwa [← mul_assoc, hexp_inv, one_mul] at h2
  · have hA_exp_le : Real.exp (-V_T) * ∫ t in Ioo a b, ‖A t‖ ^ 2 ≤
        ∫ t in Ioo a b, Real.exp (-V t) * ‖A t‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono_ae ((hA_sq_int.mono_set hsub_ab).const_mul _)
        (integrableOn_exp_mul_nonneg hT_pos.le ha.1.1 hb.1.2 hh_bv (hA_sq_int.mono_set hsub_ab)
          (Eventually.of_forall fun _ ↦ sq_nonneg _))
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ mul_le_mul_of_nonneg_right
          (hexp_ge t ⟨ha.1.1.trans ht.1.le, ht.2.le.trans hb.1.2⟩) (sq_nonneg _))
    have hΨb_nn : 0 ≤ Ψ b := mul_nonneg (Real.exp_pos _).le (hΦ_nn b hb_sdiff)
    have h2 := mul_le_mul_of_nonneg_left (show Real.exp (-V_T) * ∫ t in Ioo a b, ‖A t‖ ^ 2 ≤
        2 * ((Φ a + C_E) * (1 + C_W * Real.exp C_W)) by linarith) (Real.exp_pos V_T).le
    rw [← mul_assoc, hexp_inv, one_mul] at h2; linarith

/-- **Uniform-in-`τ` global energy and Yosida-`L²` bounds for `v₀ ∈ dom(φ₀)`.** Taking `a = 0` in
`exists_uniform_moreauODE_energy_bound` when `φ 0 v₀ ≠ ⊤` and `(φ 0 v₀).toReal ≤ M_0` yields
uniform bounds on `‖u t‖`, `moreauEnvelope (φ t) τ (u t)`, and `∫_{Ioo 0 T} ‖A_{t,τ}(u t)‖²`. -/
theorem IsYotsutaniPotentialFamily.exists_uniform_moreauODE_dom_bound
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {R_v M_g M_0 : ℝ}
    (hRv : 0 ≤ R_v) (hMg : 0 ≤ M_g) :
    ∃ R_u M_Φ M_A : ℝ, 0 ≤ R_u ∧ 0 ≤ M_A ∧
      ∀ {τ : ℝ≥0}, 0 < τ → τ ≤ 1 →
      ∀ {v₀ : H}, ‖v₀‖ ≤ R_v → φ 0 v₀ ≠ ⊤ → (φ 0 v₀).toReal ≤ M_0 →
      ∀ {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))), ‖hg.toLp g‖ ≤ M_g →
      ∀ {u : ℝ → H}, IsMoreauODESolution φ T τ g v₀ u →
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_u) ∧ (∀ t ∈ Icc 0 T \ Z, moreauEnvelope (φ t) τ (u t) ≤ M_Φ) ∧
        (∫ t in Ioo 0 T, ‖(τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))‖ ^ 2) ≤ M_A := by
  obtain ⟨R_u, K, _, C_E, C_W, V_T, hRu, _, _, hCE, hCW, _, hbound⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreauODE_energy_bound hφ hRv hMg
  set B : ℝ := max (M_0 + K) 0 + C_E; set fac : ℝ := 1 + C_W * Real.exp C_W
  have hfac_nn : 0 ≤ fac := by positivity
  refine ⟨R_u, Real.exp V_T * (B * fac) - K, 2 * Real.exp V_T * (B * fac), hRu, by positivity, ?_⟩
  intro τ hτ hτ1 v₀ hv₀ hv₀_top hv₀_le g hg hg_le u hu
  obtain ⟨hu_le, _, _, _, henergy⟩ := hbound hτ hτ1 hv₀ hg hg_le hu
  have h0 : 0 ∈ Icc 0 T \ Z := hφ.zero_mem_sdiff
  have hme0 : moreauEnvelope (φ 0) τ (u 0) + K ≤ max (M_0 + K) 0 := by
    have h1 : moreauEnvelope (φ 0) τ v₀ ≤ (φ 0 v₀).toReal := by
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero] using
        TauCeti.moreauEnvelope_le_toReal_add_div (IsYotsutaniPotentialFamily.isProper hφ h0)
          (hφ.convex_epigraph 0 h0)
          (hφ.lsc 0 h0) hτ v₀ hv₀_top
    rw [hu.apply_zero]; exact le_trans (by linarith) (le_max_left _ _)
  refine ⟨hu_le, fun t ht ↦ ?_, setIntegral_Ioo_le_of_forall_sdiff hφ.T_pos hφ.measure_null
    (integrableOn_norm_sq_of_memLp_two hu.memLp_yosida) fun b hb ↦ (henergy 0 h0 b hb).2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simp only [B]; linarith) hfac_nn)
        (by positivity))⟩
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simp only [B]; linarith :
    moreauEnvelope (φ 0) τ (u 0) + K + C_E ≤ B) hfac_nn) (Real.exp_pos V_T).le
  simp only [fac] at h2 ⊢; linarith [(henergy 0 h0 t ht).1]

/-- **Uniform-in-`τ` interior Yosida-`L²` bound independent of `φ₀(v₀)`.** For every `δ ∈ (0, T)`,
combining the uniform `L¹` bound on `moreauEnvelope (φ t) τ (u t) + K` over `(0, δ)` with
`exists_uniform_moreauODE_energy_bound` yields a uniform bound on `∫_{Ioo δ T} ‖A_{t,τ}(u t)‖²`
requiring no domain assumption on `v₀`. -/
theorem IsYotsutaniPotentialFamily.exists_uniform_moreauODE_interior_bound
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {R_v M_g δ : ℝ}
    (hRv : 0 ≤ R_v) (hMg : 0 ≤ M_g) (hδ0 : 0 < δ) (hδT : δ < T) :
    ∃ R_u M_A : ℝ, 0 ≤ R_u ∧ 0 ≤ M_A ∧
      ∀ {τ : ℝ≥0}, 0 < τ → τ ≤ 1 → ∀ {v₀ : H}, ‖v₀‖ ≤ R_v →
      ∀ {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))), ‖hg.toLp g‖ ≤ M_g →
      ∀ {u : ℝ → H}, IsMoreauODESolution φ T τ g v₀ u →
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_u) ∧
        (∫ t in Ioo δ T, ‖(τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))‖ ^ 2) ≤ M_A := by
  obtain ⟨R_u, K, C_L, C_E, C_W, V_T, hRu, _, hCL, hCE, hCW, _, hbound⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreauODE_energy_bound hφ hRv hMg
  set B : ℝ := C_L / δ + 1 + C_E; set fac : ℝ := 1 + C_W * Real.exp C_W
  have hfac_nn : 0 ≤ fac := by positivity
  refine ⟨R_u, 2 * Real.exp V_T * (B * fac), hRu, by positivity, ?_⟩
  intro τ hτ hτ1 v₀ hv₀ g hg hg_le u hu
  obtain ⟨hu_le, hΦ_nn, hΦ_int, hΦ_L1, henergy⟩ := hbound hτ hτ1 hv₀ hg hg_le hu
  obtain ⟨a, ha_mem, ha_le⟩ : ∃ a ∈ Ioo 0 δ \ Z, moreauEnvelope (φ a) τ (u a) + K ≤
      C_L / δ + 1 := by
    by_contra h; push Not at h
    have hsub_0δ : Ioo 0 δ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hδT.le
    have h1 := integral_mono_ae (integrableOn_const (C := C_L / δ + 1) (by simp))
      (hΦ_int.mono_set hsub_0δ) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_notMem_of_measure_zero hφ.measure_null] with t ht htz; exact (h t ⟨ht, htz⟩).le)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hδ0.le, mul_comm] at h1
    linarith [setIntegral_mono_set hΦ_int (hφ.ae_mem_sdiff.mono fun t ht ↦ hΦ_nn t ht)
      (Eventually.of_forall hsub_0δ), show (C_L / δ + 1) * δ = C_L + δ by field_simp [hδ0.ne']]
  have ha_sdiff : a ∈ Icc 0 T \ Z := ⟨⟨ha_mem.1.1.le, ha_mem.1.2.le.trans hδT.le⟩, ha_mem.2⟩
  have hA_sq_int := integrableOn_norm_sq_of_memLp_two hu.memLp_yosida
  have hsub_aT : Ioo a T ⊆ Ioo 0 T := Ioo_subset_Ioo_left ha_mem.1.1.le
  refine ⟨hu_le, (setIntegral_mono_set (hA_sq_int.mono_set hsub_aT)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (Ioo_subset_Ioo_left ha_mem.1.2.le))).trans
    (setIntegral_Ioo_le_of_forall_sdiff (ha_mem.1.2.trans hδT) hφ.measure_null
      (hA_sq_int.mono_set hsub_aT) fun b hb ↦ (henergy a ha_sdiff b hb).2.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simp only [B]; linarith) hfac_nn)
          (by positivity)))⟩

end UniformBounds

end PaperLib.GradientFlow
