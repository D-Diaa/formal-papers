/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import PaperLib.MeasureTheory.Function.MaximalRearrangement

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Distribution-Function Representation and Hardy–Lorentz Bounds

Reusable Lorentz-space distribution formulas and pointwise rearrangement bounds on an arbitrary
measure space `(α, μ)`:

1. **Distribution-function integral representation of `eLorentzNorm`**:
   `MeasureTheory.eLorentzNorm_eq_lintegral_distrib`, identifying `eLorentzNorm f p r μ` for
   `0 < p, r < ∞` with the layer-cake distribution integral
   `(p * ∫⁻ λ in Set.Ioi 0, (λ * μ {x | λ < ‖f x‖ₑ} ^ (1 / p)) ^ r * λ⁻¹) ^ (1 / r)` without
   measurability or `σ`-finiteness hypotheses, together with the finiteness equivalences
   `MeasureTheory.eLorentzNorm_lt_top_iff_lintegral_distrib`,
   `MeasureTheory.lintegral_distrib_lt_top_of_memLorentz`, and
   `MeasureTheory.memLorentz_iff_lintegral_distrib_lt_top`.
2. **Pointwise decreasing-rearrangement bounds**:
   `MeasureTheory.ofReal_rpow_mul_decreasingRearrangement_le_top` (`r = ∞`) and
   `MeasureTheory.ofReal_rpow_mul_decreasingRearrangement_le` (`0 < p, r < ∞`), bounding
   `s ^ (1 / p) * f* s` by `(r / p) ^ (1 / r) * ‖f‖_{L^{p,r}(μ)}`.
3. **Hardy–Lorentz maximal-rearrangement inequalities**:
   `MeasureTheory.maximalRearrangement_le_mul_eLorentzNorm` (`1 < p < ∞`, `1 < r ≤ ∞`), bounding
   `f** t` by `(p' / r') ^ (1 / r') * t ^ (-1 / p) * ‖f‖_{L^{p,r}(μ)}`, together with the `r = 1`
   endpoint `MeasureTheory.maximalRearrangement_le_rpow_mul_eLorentzNorm_one` (`1 ≤ p ≤ ∞`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `MeasureTheory.eLorentzNorm_eq_lintegral_distrib`,
  `MeasureTheory.eLorentzNorm_lt_top_iff_lintegral_distrib`,
  `MeasureTheory.lintegral_distrib_lt_top_of_memLorentz`,
  `MeasureTheory.memLorentz_iff_lintegral_distrib_lt_top`.
* `MeasureTheory.ofReal_rpow_mul_decreasingRearrangement_le_top`,
  `MeasureTheory.ofReal_rpow_mul_decreasingRearrangement_le`.
* `MeasureTheory.maximalRearrangement_le_mul_eLorentzNorm`,
  `MeasureTheory.maximalRearrangement_le_rpow_mul_eLorentzNorm_one`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, New York, 2014, `doi:10.1007/978-1-4939-1194-3`.
* C. Bennett and R. Sharpley, *Interpolation of Operators*, Pure and Applied Mathematics 129,
  Academic Press, Boston, MA, 1988, `doi:10.1016/s0079-8169(08)x6053-2`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

section DistributionRepresentation

variable {α : Type*} [MeasurableSpace α]

private lemma ofReal_rpow_sub_one_eq {s a : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s ^ (a - 1)) = ENNReal.ofReal s ^ a * (ENNReal.ofReal s)⁻¹ := by
  rw [ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_inv_of_pos hs,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_neg_one,
    ← Real.rpow_add hs, sub_eq_add_neg]

private lemma ofReal_rpow_div_sub_one_eq {s a b : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s ^ (b / a - 1)) =
      (ENNReal.ofReal s ^ a⁻¹) ^ b * (ENNReal.ofReal s)⁻¹ := by
  rw [← ENNReal.rpow_mul, inv_mul_eq_div]
  exact ofReal_rpow_sub_one_eq hs

private lemma measurable_lorentz_integrand {E : Type*} [ENorm E] (f : α → E)
    (p r : ℝ≥0∞) (μ : Measure α) :
    Measurable fun s : ℝ ↦
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ r.toReal *
        (ENNReal.ofReal s)⁻¹ :=
  (((ENNReal.measurable_ofReal.pow_const _).mul
    (μ.measurable_decreasingRearrangement _)).pow_const _).mul
    ENNReal.measurable_ofReal.fun_inv

private lemma measurable_distrib_integrand {E : Type*} [ENorm E] (f : α → E)
    (p r : ℝ≥0∞) (μ : Measure α) :
    Measurable fun lam : ℝ ↦
      (ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (p⁻¹).toReal) ^ r.toReal *
        (ENNReal.ofReal lam)⁻¹ := by
  have hanti : Antitone fun lam : ℝ ↦ μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} :=
    fun _ _ h ↦ measure_mono fun _ hx ↦ (ENNReal.ofReal_le_ofReal h).trans_lt hx
  exact ((ENNReal.measurable_ofReal.mul (hanti.measurable.pow_const _)).pow_const _).mul
    ENNReal.measurable_ofReal.fun_inv

/-- **Distribution-function integral representation of the Lorentz functional.** For `0 < p < ∞`,
`0 < r < ∞`, and any function `f : α → E` on an arbitrary measure space `(α, μ)` (with no
measurability or `σ`-finiteness assumptions),
`eLorentzNorm f p r μ = (p * ∫⁻ λ in Ioi 0, (λ * μ {λ < ‖f‖ₑ} ^ (1 / p)) ^ r * λ⁻¹) ^ (1 / r)`.
-/
theorem eLorentzNorm_eq_lintegral_distrib {E : Type*} [ENorm E] (f : α → E) {p r : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p r μ =
      (ENNReal.ofReal p.toReal *
        ∫⁻ lam in Ioi (0 : ℝ),
          (ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (p⁻¹).toReal) ^ r.toReal *
            (ENNReal.ofReal lam)⁻¹) ^ (r⁻¹).toReal := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 hr0 hrtop μ]
  congr 1
  -- Step 1: Set up the jointly measurable Tonelli kernel on `(0, ∞) × (0, ∞)`.
  let S : Set (ℝ × ℝ) := {q | ENNReal.ofReal q.2 < μ.decreasingRearrangement (‖f ·‖ₑ) q.1}
  have hS : MeasurableSet S :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      ((μ.measurable_decreasingRearrangement _).comp measurable_fst)
  let K : ℝ → ℝ → ℝ≥0∞ := fun s lam ↦
    S.indicator (fun q ↦
      ENNReal.ofReal (q.1 ^ (r.toReal / p.toReal - 1)) *
        ENNReal.ofReal (q.2 ^ (r.toReal - 1))) (s, lam)
  have hK_meas : Measurable (Function.uncurry K) :=
    ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
      (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _))).indicator hS
  -- Step 2: Integrate first in `lam` to recover the rearrangement Lorentz integral.
  have hleft_slice : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ lam in Ioi (0 : ℝ), K s lam =
        ENNReal.ofReal (1 / r.toReal) *
          ((ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ r.toReal *
            (ENNReal.ofReal s)⁻¹) := fun s (hs : 0 < s) ↦ by
    have hind : ∀ lam : ℝ, K s lam =
        {lam : ℝ | ENNReal.ofReal (1 * lam) <
          μ.decreasingRearrangement (‖f ·‖ₑ) s}.indicator
            (fun lam ↦ ENNReal.ofReal (lam ^ (r.toReal - 1))) lam *
          ENNReal.ofReal (s ^ (r.toReal / p.toReal - 1)) := fun lam ↦ by
      simp only [K, S, indicator_apply, mem_ofPred_eq, one_mul]
      split_ifs <;> ring
    have hm_ind : Measurable fun lam : ℝ ↦
        {lam : ℝ | ENNReal.ofReal (1 * lam) <
          μ.decreasingRearrangement (‖f ·‖ₑ) s}.indicator
            (fun lam ↦ ENNReal.ofReal (lam ^ (r.toReal - 1))) lam :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const_mul 1))
          measurable_const)
    simp_rw [hind]
    rw [lintegral_mul_const _ hm_ind,
      TauCeti.lintegral_indicator_ofReal_rpow_Ioi (by linarith : -1 < r.toReal - 1) one_pos,
      sub_add_cancel, Real.one_rpow, one_div,
      ofReal_rpow_div_sub_one_eq (a := p.toReal) (b := r.toReal) hs, ← ENNReal.toReal_inv p,
      mul_assoc]
    congr 1
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_comm (ENNReal.ofReal s ^ _)]
  have hleft : ENNReal.ofReal r.toReal * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ lam in Ioi (0 : ℝ), K s lam =
      ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ r.toReal *
          (ENNReal.ofReal s)⁻¹ := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hleft_slice,
      lintegral_const_mul _ (measurable_lorentz_integrand f p r μ), ← mul_assoc,
      ← ENNReal.ofReal_mul hr.le, mul_one_div_cancel hr.ne', ENNReal.ofReal_one, one_mul]
  -- Step 3: Integrate first in `s` via `lt_decreasingRearrangement_iff` and swap integrals.
  have hright_slice : ∀ lam ∈ Ioi (0 : ℝ),
      ∫⁻ s in Ioi (0 : ℝ), K s lam =
        ENNReal.ofReal (p.toReal / r.toReal) *
          ((ENNReal.ofReal lam *
            μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (p⁻¹).toReal) ^ r.toReal *
              (ENNReal.ofReal lam)⁻¹) := fun lam (hlam : 0 < lam) ↦ by
    have hind : ∀ s : ℝ, K s lam =
        {s : ℝ | ENNReal.ofReal (1 * s) <
          μ {x | ENNReal.ofReal lam < ‖f x‖ₑ}}.indicator
            (fun s ↦ ENNReal.ofReal (s ^ (r.toReal / p.toReal - 1))) s *
          ENNReal.ofReal (lam ^ (r.toReal - 1)) := fun s ↦ by
      simp only [K, S, indicator_apply, mem_ofPred_eq, one_mul, μ.lt_decreasingRearrangement_iff]
      split_ifs <;> ring
    have hm_ind : Measurable fun s : ℝ ↦
        {s : ℝ | ENNReal.ofReal (1 * s) <
          μ {x | ENNReal.ofReal lam < ‖f x‖ₑ}}.indicator
            (fun s ↦ ENNReal.ofReal (s ^ (r.toReal / p.toReal - 1))) s :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const_mul 1))
          measurable_const)
    have hgt : -1 < r.toReal / p.toReal - 1 := by
      have := div_pos hr hp
      linarith
    simp_rw [hind]
    rw [lintegral_mul_const _ hm_ind, TauCeti.lintegral_indicator_ofReal_rpow_Ioi hgt one_pos,
      sub_add_cancel, Real.one_rpow, one_div_div, mul_assoc]
    congr 1
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, ENNReal.toReal_inv p,
      inv_mul_eq_div, mul_right_comm, ofReal_rpow_sub_one_eq hlam, mul_comm]
  have hright : ENNReal.ofReal r.toReal * ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K s lam =
      ENNReal.ofReal p.toReal *
        ∫⁻ lam in Ioi (0 : ℝ),
          (ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (p⁻¹).toReal) ^ r.toReal *
            (ENNReal.ofReal lam)⁻¹ := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hright_slice,
      lintegral_const_mul _ (measurable_distrib_integrand f p r μ), ← mul_assoc,
      ← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne']
  rw [← hleft, lintegral_lintegral_swap hK_meas.aemeasurable, hright]

/-- Finiteness of `eLorentzNorm f p r μ` (`0 < p, r < ∞`) is equivalent to finiteness of the
distribution-function integral. -/
theorem eLorentzNorm_lt_top_iff_lintegral_distrib {E : Type*} [ENorm E] (f : α → E)
    {p r : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p r μ < ∞ ↔
      ∫⁻ lam in Ioi (0 : ℝ),
        (ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (p⁻¹).toReal) ^ r.toReal *
          (ENNReal.ofReal lam)⁻¹ < ∞ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hrinv : 0 < (r⁻¹).toReal := ENNReal.toReal_inv r ▸ inv_pos.2 (ENNReal.toReal_pos hr0 hrtop)
  rw [eLorentzNorm_eq_lintegral_distrib f hp0 hptop hr0 hrtop μ,
    ENNReal.rpow_lt_top_iff_of_pos hrinv, ENNReal.mul_lt_top_iff]
  refine ⟨fun h ↦ h.elim And.right fun h0 ↦ ?_, fun h ↦ Or.inl ⟨ENNReal.ofReal_lt_top, h⟩⟩
  rcases h0 with h0 | h0
  · exact absurd h0 (ENNReal.ofReal_pos.2 hp).ne'
  · rw [h0]; exact ENNReal.zero_lt_top

/-- Every function `f ∈ L^{p,r}(μ)` (`0 < p, r < ∞`) has a finite distribution-function integral.
-/
theorem lintegral_distrib_lt_top_of_memLorentz {E : Type*} [TopologicalSpace E] [ENorm E]
    {μ : Measure α} {f : α → E} {p r : ℝ≥0∞} (hf : MemLorentz f p r μ) (hp0 : p ≠ 0)
    (hptop : p ≠ ∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞) :
    ∫⁻ lam in Ioi (0 : ℝ),
      (ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (p⁻¹).toReal) ^ r.toReal *
        (ENNReal.ofReal lam)⁻¹ < ∞ :=
  (eLorentzNorm_lt_top_iff_lintegral_distrib f hp0 hptop hr0 hrtop μ).1 (memLorentz_iff.1 hf).2

/-- Membership `MemLorentz f p r μ` (`0 < p, r < ∞`) expressed via `AEStronglyMeasurable f μ` and
finiteness of the distribution-function integral. -/
theorem memLorentz_iff_lintegral_distrib_lt_top {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : α → E) {p r : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (μ : Measure α) :
    MemLorentz f p r μ ↔
      AEStronglyMeasurable f μ ∧
        ∫⁻ lam in Ioi (0 : ℝ),
          (ENNReal.ofReal lam *
            μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (p⁻¹).toReal) ^ r.toReal *
            (ENNReal.ofReal lam)⁻¹ < ∞ := by
  rw [memLorentz_iff, eLorentzNorm_lt_top_iff_lintegral_distrib f hp0 hptop hr0 hrtop μ]

end DistributionRepresentation

section PointwiseBounds

variable {α : Type*} [MeasurableSpace α]

/-- **Pointwise weak-`L^p` rearrangement bound (`r = ∞`).** For `p ≠ 0` and `s > 0`,
`s ^ (1 / p) * f* s ≤ eLorentzNorm f p ∞ μ`. -/
theorem ofReal_rpow_mul_decreasingRearrangement_le_top {E : Type*} [ENorm E] (f : α → E)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {s : ℝ} (hs : 0 < s) (μ : Measure α) :
    ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s ≤
      eLorentzNorm f p ∞ μ := by
  rw [eLorentzNorm_top_right f hp0 μ]
  exact le_iSup₂_of_le s hs le_rfl

/-- **Pointwise decreasing-rearrangement bound in `L^{p,r}`.** For `0 < p < ∞`, `0 < r < ∞`,
and `s > 0`, `s ^ (1 / p) * f* s ≤ (r / p) ^ (1 / r) * eLorentzNorm f p r μ`. -/
theorem ofReal_rpow_mul_decreasingRearrangement_le {E : Type*} [ENorm E] (f : α → E)
    {p r : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    {s : ℝ} (hs : 0 < s) (μ : Measure α) :
    ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s ≤
      ENNReal.ofReal ((r.toReal / p.toReal) ^ (r⁻¹).toReal) * eLorentzNorm f p r μ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hrinv : 0 < (r⁻¹).toReal := ENNReal.toReal_inv r ▸ inv_pos.2 hr
  have hs_gt : -1 < r.toReal / p.toReal - 1 := by have := div_pos hr hp; linarith
  have hint_pow : ∫⁻ τ in Ioo (0 : ℝ) s, ENNReal.ofReal (τ ^ (r.toReal / p.toReal - 1)) =
      ENNReal.ofReal (p.toReal / r.toReal) * ENNReal.ofReal s ^ (r.toReal / p.toReal) := by
    rw [TauCeti.lintegral_ofReal_rpow_Ioo hs_gt hs.le, sub_add_cancel,
      ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hle_int : ENNReal.ofReal (p.toReal / r.toReal) *
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ r.toReal ≤
      ∫⁻ τ in Ioi (0 : ℝ),
        (ENNReal.ofReal τ ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) τ) ^ r.toReal *
          (ENNReal.ofReal τ)⁻¹ := by
    calc ENNReal.ofReal (p.toReal / r.toReal) *
            (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ r.toReal
        = ∫⁻ τ in Ioo (0 : ℝ) s, ENNReal.ofReal (τ ^ (r.toReal / p.toReal - 1)) *
            μ.decreasingRearrangement (‖f ·‖ₑ) s ^ r.toReal := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, ENNReal.toReal_inv,
            inv_mul_eq_div, ← mul_assoc, ← hint_pow, ← lintegral_mul_const _ (by fun_prop)]
      _ ≤ ∫⁻ τ in Ioo (0 : ℝ) s,
            (ENNReal.ofReal τ ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) τ) ^ r.toReal *
              (ENNReal.ofReal τ)⁻¹ :=
          setLIntegral_mono (measurable_lorentz_integrand f p r μ) fun τ ⟨hτ0, hτs⟩ ↦ by
            have hanti := μ.antitone_decreasingRearrangement (‖f ·‖ₑ) hτs.le
            have hrew : ENNReal.ofReal (τ ^ (r.toReal / p.toReal - 1)) =
                (ENNReal.ofReal τ ^ (p⁻¹).toReal) ^ r.toReal * (ENNReal.ofReal τ)⁻¹ := by
              rw [ENNReal.toReal_inv p]; exact ofReal_rpow_div_sub_one_eq hτ0
            rw [hrew, ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_right_comm]; gcongr
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  have hinv_cancel :
      ENNReal.ofReal (r.toReal / p.toReal) * ENNReal.ofReal (p.toReal / r.toReal) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_cancel₀ hp.ne', div_self hr.ne',
      ENNReal.ofReal_one]
  have hmul := mul_le_mul_right hle_int (ENNReal.ofReal (r.toReal / p.toReal))
  rw [← mul_assoc, hinv_cancel, one_mul] at hmul
  have hrpow := ENNReal.rpow_le_rpow hmul hrinv.le
  rw [← ENNReal.rpow_mul, ENNReal.toReal_inv r, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
    ENNReal.ofReal_rpow_of_pos (div_pos hr hp), ← ENNReal.toReal_inv r,
    ← eLorentzNorm_eq_lintegral_rpow f hp0 hr0 hrtop μ] at hrpow
  exact hrpow

end PointwiseBounds

section HardyLorentz

variable {α : Type*} [MeasurableSpace α]

private lemma maximalRearrangement_le_mul_eLorentzNorm_top {E : Type*} [ENorm E] (f : α → E)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) {t : ℝ} (ht : 0 < t) (μ : Measure α) :
    (ENNReal.ofReal t)⁻¹ * ∫⁻ τ in Ioo (0 : ℝ) t, μ.decreasingRearrangement (‖f ·‖ₑ) τ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1) * t ^ (-(p⁻¹).toReal)) *
        eLorentzNorm f p ∞ μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_real : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp1
  have hpinv_lt : (p⁻¹).toReal < 1 := by
    rw [ENNReal.toReal_inv]
    exact inv_lt_one_of_one_lt₀ hp_real
  have hpt : ∀ τ ∈ Ioo (0 : ℝ) t,
      μ.decreasingRearrangement (‖f ·‖ₑ) τ ≤
        ENNReal.ofReal (τ ^ (-(p⁻¹).toReal)) * eLorentzNorm f p ∞ μ := fun τ hτ ↦ by
    have hle := ofReal_rpow_mul_decreasingRearrangement_le_top f hp0 hτ.1 μ
    have hmul := mul_le_mul_right hle (ENNReal.ofReal (τ ^ (-(p⁻¹).toReal)))
    have hcancel : ENNReal.ofReal (τ ^ (-(p⁻¹).toReal)) * ENNReal.ofReal τ ^ (p⁻¹).toReal = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos hτ.1,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hτ.1.le _), ← Real.rpow_add hτ.1,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hpow_meas : Measurable fun τ : ℝ ↦ ENNReal.ofReal (τ ^ (-(p⁻¹).toReal)) := by fun_prop
  have hint_le : ∫⁻ τ in Ioo (0 : ℝ) t, μ.decreasingRearrangement (‖f ·‖ₑ) τ ≤
      (∫⁻ τ in Ioo (0 : ℝ) t, ENNReal.ofReal (τ ^ (-(p⁻¹).toReal))) *
        eLorentzNorm f p ∞ μ := by
    rw [← lintegral_mul_const _ hpow_meas]
    exact setLIntegral_mono' measurableSet_Ioo hpt
  have h_pow : ∫⁻ τ in Ioo (0 : ℝ) t, ENNReal.ofReal (τ ^ (-(p⁻¹).toReal)) =
      ENNReal.ofReal (t ^ (-(p⁻¹).toReal + 1) / (-(p⁻¹).toReal + 1)) :=
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) ht.le
  have h_const : (ENNReal.ofReal t)⁻¹ *
      ENNReal.ofReal (t ^ (-(p⁻¹).toReal + 1) / (-(p⁻¹).toReal + 1)) =
      ENNReal.ofReal (p.toReal / (p.toReal - 1) * t ^ (-(p⁻¹).toReal)) := by
    have hdenom : -(p⁻¹).toReal + 1 = (p.toReal - 1) / p.toReal := by
      rw [ENNReal.toReal_inv]; field_simp; ring
    rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
    congr 1
    rw [← Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add ht,
      show (-1 : ℝ) + (-(p⁻¹).toReal + 1) = -(p⁻¹).toReal by ring,
      hdenom, inv_div, mul_comm]
  calc (ENNReal.ofReal t)⁻¹ * ∫⁻ τ in Ioo (0 : ℝ) t, μ.decreasingRearrangement (‖f ·‖ₑ) τ
      ≤ (ENNReal.ofReal t)⁻¹ *
          ((∫⁻ τ in Ioo (0 : ℝ) t, ENNReal.ofReal (τ ^ (-(p⁻¹).toReal))) *
            eLorentzNorm f p ∞ μ) := mul_le_mul_right hint_le _
    _ = ENNReal.ofReal (p.toReal / (p.toReal - 1) * t ^ (-(p⁻¹).toReal)) *
          eLorentzNorm f p ∞ μ := by rw [← mul_assoc, h_pow, h_const]

private lemma maximalRearrangement_le_mul_eLorentzNorm_lt_top {E : Type*} [ENorm E] (f : α → E)
    {p r : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) (hr1 : 1 < r) (hrtop : r ≠ ∞)
    {t : ℝ} (ht : 0 < t) (μ : Measure α) :
    (ENNReal.ofReal t)⁻¹ * ∫⁻ τ in Ioo (0 : ℝ) t, μ.decreasingRearrangement (‖f ·‖ₑ) τ ≤
      ENNReal.ofReal ((p.toReal / (p.toReal - 1) * (1 - (r⁻¹).toReal)) ^ (1 - (r⁻¹).toReal) *
        t ^ (-(p⁻¹).toReal)) * eLorentzNorm f p r μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hp_real : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  have hr_real : 1 < r.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrtop).2 hr1
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_real
  set r' : ℝ := r.toReal / (r.toReal - 1)
  have hr'_pos : 0 < r' := div_pos hr_pos (sub_pos.2 hr_real)
  have hconj : r.toReal.HolderConjugate r' := (Real.holderConjugate_iff).2
    ⟨hr_real, by dsimp [r']; field_simp; ring⟩
  -- Step 1: Factor `f*(τ) = A(τ) * B(τ)` on `(0, t)` and apply Hölder's inequality.
  set A : ℝ → ℝ≥0∞ := fun τ ↦
    (ENNReal.ofReal τ ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) τ) *
      ENNReal.ofReal (τ ^ (-(r⁻¹).toReal))
  set B : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (τ ^ ((r⁻¹).toReal - (p⁻¹).toReal))
  have hA_meas : Measurable A :=
    ((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_decreasingRearrangement _)).mul
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  have hB_meas : Measurable B :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hsplit : ∫⁻ τ in Ioo (0 : ℝ) t, μ.decreasingRearrangement (‖f ·‖ₑ) τ =
      ∫⁻ τ in Ioo (0 : ℝ) t, (A * B) τ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hpow1 : ENNReal.ofReal τ ^ (p⁻¹).toReal *
        (ENNReal.ofReal (τ ^ (-(r⁻¹).toReal)) *
          ENNReal.ofReal (τ ^ ((r⁻¹).toReal - (p⁻¹).toReal))) = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos hτ.1,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hτ.1.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hτ.1.le _), ← Real.rpow_add hτ.1,
        ← Real.rpow_add hτ.1,
        show (p⁻¹).toReal + (-(r⁻¹).toReal + ((r⁻¹).toReal - (p⁻¹).toReal)) = 0 by ring,
        Real.rpow_zero, ENNReal.ofReal_one]
    dsimp [A, B, Pi.mul_apply]
    calc μ.decreasingRearrangement (‖f ·‖ₑ) τ
        = μ.decreasingRearrangement (‖f ·‖ₑ) τ * 1 := (mul_one _).symm
      _ = μ.decreasingRearrangement (‖f ·‖ₑ) τ *
            (ENNReal.ofReal τ ^ (p⁻¹).toReal *
              (ENNReal.ofReal (τ ^ (-(r⁻¹).toReal)) *
                ENNReal.ofReal (τ ^ ((r⁻¹).toReal - (p⁻¹).toReal)))) := by rw [hpow1]
      _ = _ := by ring
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) t))
    hconj hA_meas.aemeasurable hB_meas.aemeasurable
  -- Step 2: Bound the `L^r` factor of `A` by `eLorentzNorm f p r μ`.
  have hA_le : (∫⁻ τ in Ioo (0 : ℝ) t, A τ ^ r.toReal) ^ (1 / r.toReal) ≤
      eLorentzNorm f p r μ := by
    have hcongr : ∫⁻ τ in Ioo (0 : ℝ) t, A τ ^ r.toReal =
        ∫⁻ τ in Ioo (0 : ℝ) t,
          (ENNReal.ofReal τ ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) τ) ^ r.toReal *
            (ENNReal.ofReal τ)⁻¹ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      dsimp [A]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hτ.1.le _) hr_pos.le,
        ← Real.rpow_mul hτ.1.le, ENNReal.toReal_inv r, neg_mul, inv_mul_cancel₀ hr_pos.ne',
        Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hτ.1]
    have hsub := lintegral_mono_set (μ := volume) (f := fun τ ↦
      (ENNReal.ofReal τ ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) τ) ^ r.toReal *
        (ENNReal.ofReal τ)⁻¹) (Ioo_subset_Ioi_self : Ioo (0 : ℝ) t ⊆ Ioi 0)
    rw [eLorentzNorm_eq_lintegral_rpow f hp0 hr0 hrtop μ, ENNReal.toReal_inv r,
      one_div r.toReal]
    exact ENNReal.rpow_le_rpow (hcongr.symm ▸ hsub) (inv_nonneg.2 hr_pos.le)
  -- Step 3: Evaluate the `L^{r'}` power integral of `B` explicitly and combine powers of `t`.
  set σ : ℝ := ((r⁻¹).toReal - (p⁻¹).toReal) * r'
  have hσ_eq : σ + 1 = r' * ((p.toReal - 1) / p.toReal) := by
    dsimp [σ, r']
    rw [ENNReal.toReal_inv r, ENNReal.toReal_inv p]
    field_simp
    ring
  have hσ_pos : 0 < σ + 1 := hσ_eq ▸ mul_pos hr'_pos (div_pos (sub_pos.2 hp_real) hp_pos)
  have hB_eq : (∫⁻ τ in Ioo (0 : ℝ) t, B τ ^ r') ^ (1 / r') =
      ENNReal.ofReal ((p.toReal / (p.toReal - 1) * (1 - (r⁻¹).toReal)) ^ (1 - (r⁻¹).toReal) *
        t ^ (1 - (p⁻¹).toReal)) := by
    have hcongr : ∫⁻ τ in Ioo (0 : ℝ) t, B τ ^ r' =
        ∫⁻ τ in Ioo (0 : ℝ) t, ENNReal.ofReal (τ ^ σ) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      dsimp [B]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hτ.1.le _) hr'_pos.le,
        ← Real.rpow_mul hτ.1.le]
    rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) ht.le,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hσ_pos.le)
        (one_div_nonneg.2 hr'_pos.le)]
    congr 1
    have hinv_r' : 1 / r' = 1 - (r⁻¹).toReal := by
      rw [ENNReal.toReal_inv r]; dsimp [r']; field_simp
    have hinv_σ : (σ + 1)⁻¹ = p.toReal / (p.toReal - 1) * (1 - (r⁻¹).toReal) := by
      rw [hσ_eq, ← hinv_r']; field_simp
    have hexp : (σ + 1) * (1 / r') = 1 - (p⁻¹).toReal := by
      rw [hσ_eq, ENNReal.toReal_inv p]; field_simp
    rw [Real.div_rpow (Real.rpow_nonneg ht.le _) hσ_pos.le, ← Real.rpow_mul ht.le,
      div_eq_mul_inv, mul_comm _ ((σ + 1) ^ (1 / r'))⁻¹, ← Real.inv_rpow hσ_pos.le, hinv_σ,
      hexp, hinv_r']
  have ht_combine : (ENNReal.ofReal t)⁻¹ *
      ENNReal.ofReal ((p.toReal / (p.toReal - 1) * (1 - (r⁻¹).toReal)) ^ (1 - (r⁻¹).toReal) *
        t ^ (1 - (p⁻¹).toReal)) =
      ENNReal.ofReal ((p.toReal / (p.toReal - 1) * (1 - (r⁻¹).toReal)) ^ (1 - (r⁻¹).toReal) *
        t ^ (-(p⁻¹).toReal)) := by
    rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
    congr 1
    rw [← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add ht,
      show (-1 : ℝ) + (1 - (p⁻¹).toReal) = -(p⁻¹).toReal by ring]
  calc (ENNReal.ofReal t)⁻¹ * ∫⁻ τ in Ioo (0 : ℝ) t, μ.decreasingRearrangement (‖f ·‖ₑ) τ
      = (ENNReal.ofReal t)⁻¹ * ∫⁻ τ in Ioo (0 : ℝ) t, (A * B) τ := by rw [hsplit]
    _ ≤ (ENNReal.ofReal t)⁻¹ *
          ((∫⁻ τ in Ioo (0 : ℝ) t, A τ ^ r.toReal) ^ (1 / r.toReal) *
            (∫⁻ τ in Ioo (0 : ℝ) t, B τ ^ r') ^ (1 / r')) :=
        mul_le_mul_right hholder _
    _ = ((ENNReal.ofReal t)⁻¹ * (∫⁻ τ in Ioo (0 : ℝ) t, B τ ^ r') ^ (1 / r')) *
          (∫⁻ τ in Ioo (0 : ℝ) t, A τ ^ r.toReal) ^ (1 / r.toReal) := by ring
    _ ≤ ENNReal.ofReal ((p.toReal / (p.toReal - 1) * (1 - (r⁻¹).toReal)) ^ (1 - (r⁻¹).toReal) *
          t ^ (-(p⁻¹).toReal)) * eLorentzNorm f p r μ := by
        rw [hB_eq, ht_combine]
        exact mul_le_mul_right hA_le _

/-- **Hardy–Lorentz maximal-rearrangement inequality (`1 < p < ∞`, `1 < r ≤ ∞`).** For `1 < p`,
`p ≠ ∞`, `1 < r`, and `t > 0`,
`f** t ≤ ((p / (p - 1)) * (1 - 1 / r)) ^ (1 - 1 / r) * t ^ (-1 / p) * eLorentzNorm f p r μ`.
At `r = ∞` the constant reduces to `(p / (p - 1)) * t ^ (-1 / p)`. -/
theorem maximalRearrangement_le_mul_eLorentzNorm {E : Type*} [ENorm E] (f : α → E)
    {p r : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) (hr1 : 1 < r)
    {t : ℝ} (ht : 0 < t) (μ : Measure α) :
    μ.maximalRearrangement (‖f ·‖ₑ) t ≤
      ENNReal.ofReal ((p.toReal / (p.toReal - 1) * (1 - (r⁻¹).toReal)) ^ (1 - (r⁻¹).toReal) *
        t ^ (-(p⁻¹).toReal)) * eLorentzNorm f p r μ := by
  rw [μ.maximalRearrangement_of_pos _ ht, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  rcases eq_or_ne r ∞ with rfl | hrtop
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, mul_one, Real.rpow_one]
    exact maximalRearrangement_le_mul_eLorentzNorm_top f hp1 hptop ht μ
  · exact maximalRearrangement_le_mul_eLorentzNorm_lt_top f hp1 hptop hr1 hrtop ht μ

/-- **Endpoint Hardy–Lorentz maximal-rearrangement inequality at `r = 1`.** For `1 ≤ p ≤ ∞` and
`t > 0`, `f** t ≤ t ^ (-1 / p) * eLorentzNorm f p 1 μ`. -/
theorem maximalRearrangement_le_rpow_mul_eLorentzNorm_one {E : Type*} [ENorm E] (f : α → E)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {t : ℝ} (ht : 0 < t) (μ : Measure α) :
    μ.maximalRearrangement (‖f ·‖ₑ) t ≤
      ENNReal.ofReal (t ^ (-(p⁻¹).toReal)) * eLorentzNorm f p 1 μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpinv_le : (p⁻¹).toReal ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · simp
    · rw [ENNReal.toReal_inv]
      exact inv_le_one_of_one_le₀ (ENNReal.toReal_one ▸ ENNReal.toReal_mono hptop hp1)
  have hle_zero : (p⁻¹).toReal - 1 ≤ 0 := sub_nonpos.2 hpinv_le
  rw [μ.maximalRearrangement_of_pos _ ht, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    eLorentzNorm_eq_lintegral_rpow f hp0 one_ne_zero ENNReal.one_ne_top μ]
  have hmeas_rhs : Measurable fun s : ℝ ↦
      ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s *
        (ENNReal.ofReal s)⁻¹ := by
    simpa using measurable_lorentz_integrand f p 1 μ
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, inv_one]
  rw [← lintegral_const_mul _ (μ.measurable_decreasingRearrangement _),
    ← lintegral_const_mul _ hmeas_rhs]
  refine (setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_).trans
    (lintegral_mono_set Ioo_subset_Ioi_self)
  have hpow : t ^ ((p⁻¹).toReal - 1) ≤ τ ^ ((p⁻¹).toReal - 1) :=
    Real.rpow_le_rpow_of_nonpos hτ.1 hτ.2.le hle_zero
  have hleft : (ENNReal.ofReal t)⁻¹ =
      ENNReal.ofReal (t ^ (-(p⁻¹).toReal)) * ENNReal.ofReal (t ^ ((p⁻¹).toReal - 1)) := by
    rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← Real.rpow_add ht, ← Real.rpow_neg_one,
      show -(p⁻¹).toReal + ((p⁻¹).toReal - 1) = -1 by ring]
  calc (ENNReal.ofReal t)⁻¹ * μ.decreasingRearrangement (‖f ·‖ₑ) τ
      = ENNReal.ofReal (t ^ (-(p⁻¹).toReal)) *
          (ENNReal.ofReal (t ^ ((p⁻¹).toReal - 1)) * μ.decreasingRearrangement (‖f ·‖ₑ) τ) := by
        rw [hleft, mul_assoc]
    _ ≤ ENNReal.ofReal (t ^ (-(p⁻¹).toReal)) *
          (ENNReal.ofReal (τ ^ ((p⁻¹).toReal - 1)) * μ.decreasingRearrangement (‖f ·‖ₑ) τ) :=
        mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _) _
    _ = ENNReal.ofReal (t ^ (-(p⁻¹).toReal)) *
          (ENNReal.ofReal τ ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) τ *
            (ENNReal.ofReal τ)⁻¹) := by rw [ofReal_rpow_sub_one_eq hτ.1]; ring

end HardyLorentz

end MeasureTheory
