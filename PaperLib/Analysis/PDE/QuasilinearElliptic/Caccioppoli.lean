/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.QuasilinearElliptic.WeakDivSolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth Lower Shifts and Negative-Power Caccioppoli Estimates

This module defines smooth positive lower-shifted power functions extending `t ↦ (t + δ)^q` from
`[0, ∞)` (`smoothPosShift`, `smoothShiftPow`), proves negative-power Caccioppoli estimates
(`negPow_caccioppoli_supersol`) for nonnegative weak divergence supersolutions
`-div A(x, ∇u) ≥ a(x)` of Carathéodory `p`-elliptic inequalities (`1 < p`), and provides the
Euclidean ball scaling identity `volume_real_ball_mul_pos`.

## Main declarations

* `PDE.smoothPosShift`, `PDE.smoothShiftPow`: smooth positive lower shift extending
  `t ↦ t + δ` and `t ↦ (t + δ) ^ q` from `[0, ∞)` with global lower bound `δ / 2`.
* `PDE.negPow_caccioppoli_integrableOn`: local integrability of weighted Caccioppoli terms on
  compact cutoff support `tsupport ψ`.
* `PDE.negPow_caccioppoli_supersol`: negative-power Caccioppoli inequality for `(u + δ) ^ (-γ)`.
* `PDE.volume_real_ball_mul_pos`: scaling law
  `volume.real (ball x₀ (k * r)) = k^n * volume.real (ball x₀ r)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

/-! ### Smooth lower shift and shifted power functions -/

section SmoothShift

/-- Smooth strictly positive extension of `t ↦ t + δ` from `[0, ∞)` to `ℝ`, bounded below by
`δ / 2` for `0 < δ`. -/
def smoothPosShift (δ t : ℝ) : ℝ :=
  δ / 2 + Real.smoothTransition ((t + δ / 2) / (δ / 2)) * (t + δ / 2)

/-- Smooth positive shifted power `t ↦ (smoothPosShift δ t) ^ q`, agreeing with `(t + δ) ^ q`
on `[0, ∞)` for `0 < δ`. -/
def smoothShiftPow (δ q t : ℝ) : ℝ :=
  (smoothPosShift δ t) ^ q

/-- Definitional unfolding of `smoothPosShift`. -/
theorem smoothPosShift_def (δ t : ℝ) :
    smoothPosShift δ t =
      δ / 2 + Real.smoothTransition ((t + δ / 2) / (δ / 2)) * (t + δ / 2) := (rfl)

/-- Definitional unfolding of `smoothShiftPow`. -/
theorem smoothShiftPow_def (δ q t : ℝ) :
    smoothShiftPow δ q t = (smoothPosShift δ t) ^ q := (rfl)

/-- For `0 < δ` and `0 ≤ t`, `smoothPosShift δ t = t + δ`. -/
theorem smoothPosShift_eq_add {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    smoothPosShift δ t = t + δ := by
  have hge : 1 ≤ (t + δ / 2) / (δ / 2) := (one_le_div (half_pos hδ)).2 (by linarith)
  rw [smoothPosShift_def, Real.smoothTransition.one_of_one_le hge, one_mul]
  ring

/-- For `0 < δ` and `t ≤ -δ / 2`, `smoothPosShift δ t = δ / 2`. -/
theorem smoothPosShift_eq_half {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ / 2) :
    smoothPosShift δ t = δ / 2 := by
  have hle : (t + δ / 2) / (δ / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ).le
  rw [smoothPosShift_def, Real.smoothTransition.zero_of_nonpos hle, zero_mul, add_zero]

/-- For `0 < δ` and every `t : ℝ`, `δ / 2 ≤ smoothPosShift δ t`. -/
theorem smoothPosShift_ge_half {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    δ / 2 ≤ smoothPosShift δ t := by
  rw [smoothPosShift_def]
  rcases le_total (t + δ / 2) 0 with h | h
  · have hle : (t + δ / 2) / (δ / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (half_pos hδ).le
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul, add_zero]
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) h)

/-- `smoothPosShift δ` is smooth on `ℝ`. -/
theorem contDiff_smoothPosShift (δ : ℝ) {k : ℕ∞} : ContDiff ℝ k (smoothPosShift δ) :=
  contDiff_const.add
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
      (contDiff_id.add contDiff_const))

/-- For `0 < δ`, `smoothShiftPow δ q` is smooth on `ℝ` for every real exponent `q`. -/
theorem contDiff_smoothShiftPow {δ : ℝ} (hδ : 0 < δ) (q : ℝ) {k : ℕ∞} :
    ContDiff ℝ k (smoothShiftPow δ q) :=
  contDiff_iff_contDiffAt.2 fun t ↦
    (Real.contDiffAt_rpow_const_of_ne
      ((half_pos hδ).trans_le (smoothPosShift_ge_half hδ t)).ne').comp t
      ((contDiff_smoothPosShift δ (k := k)).contDiffAt)

/-- For `0 < δ` and `0 ≤ t`, `smoothShiftPow δ q t = (t + δ) ^ q`. -/
theorem smoothShiftPow_eq_add_rpow {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (q : ℝ) :
    smoothShiftPow δ q t = (t + δ) ^ q := by
  rw [smoothShiftPow_def, smoothPosShift_eq_add hδ ht]

/-- `smoothShiftPow δ q` is nonnegative everywhere for `0 < δ`. -/
theorem smoothShiftPow_nonneg {δ : ℝ} (hδ : 0 < δ) (q t : ℝ) :
    0 ≤ smoothShiftPow δ q t :=
  Real.rpow_nonneg ((half_pos hδ).le.trans (smoothPosShift_ge_half hδ t)) q

/-- For `0 < δ` and `q ≤ 0`, `smoothShiftPow δ q` is globally bounded by `(δ / 2) ^ q`. -/
theorem smoothShiftPow_le_of_nonpos {δ q : ℝ} (hδ : 0 < δ) (hq : q ≤ 0) (t : ℝ) :
    smoothShiftPow δ q t ≤ (δ / 2) ^ q :=
  Real.rpow_le_rpow_of_nonpos (half_pos hδ) (smoothPosShift_ge_half hδ t) hq

/-- On `[0, ∞)`, `deriv (smoothShiftPow δ q) t = q * (t + δ) ^ (q - 1)` for `0 < δ`. -/
theorem deriv_smoothShiftPow_of_nonneg {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (q : ℝ) :
    deriv (smoothShiftPow δ q) t = q * (t + δ) ^ (q - 1) := by
  have hd1 : HasDerivWithinAt (smoothShiftPow δ q) (deriv (smoothShiftPow δ q) t) (Set.Ici 0) t :=
    ((contDiff_smoothShiftPow hδ q (k := 1)).differentiable one_ne_zero
      t).hasDerivAt.hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun s : ℝ ↦ (s + δ) ^ q) (q * (t + δ) ^ (q - 1)) (Set.Ici 0) t := by
    have hadd : HasDerivAt (fun s : ℝ ↦ s + δ) 1 t := (hasDerivAt_id t).add_const δ
    have hpow := Real.hasDerivAt_rpow_const (p := q) (x := t + δ) (Or.inl (by linarith))
    simpa [Function.comp_def] using (hpow.comp t hadd).hasDerivWithinAt
  have heq : Set.EqOn (smoothShiftPow δ q) (fun s : ℝ ↦ (s + δ) ^ q) (Set.Ici 0) :=
    fun _ hs ↦ smoothShiftPow_eq_add_rpow hδ hs q
  simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffOn_Ici (0 : ℝ) t ht).eq hd1 (hd2.congr heq (heq ht)))

/-- For `0 < δ` and `q ≤ 1`, `|deriv (smoothShiftPow δ q)|` is globally bounded on `ℝ`. -/
theorem exists_abs_deriv_smoothShiftPow_le {δ q : ℝ} (hδ : 0 < δ) (hq : q ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv (smoothShiftPow δ q) t| ≤ M := by
  have hcont : Continuous fun t ↦ |deriv (smoothShiftPow δ q) t| :=
    ((contDiff_smoothShiftPow hδ q (k := 1)).continuous_deriv le_rfl).abs
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  set M : ℝ := max 0 (max M₀ (|q| * δ ^ (q - 1)))
  refine ⟨M, le_max_left _ _, fun t ↦ ?_⟩
  rcases le_total t (-δ / 2) with ht1 | ht1
  · have hd1 : HasDerivWithinAt (smoothShiftPow δ q)
        (deriv (smoothShiftPow δ q) t) (Set.Iic (-δ / 2)) t :=
      ((contDiff_smoothShiftPow hδ q (k := 1)).differentiable one_ne_zero
        t).hasDerivAt.hasDerivWithinAt
    have heq : Set.EqOn (smoothShiftPow δ q) (fun _ ↦ (δ / 2) ^ q) (Set.Iic (-δ / 2)) :=
      fun s hs ↦ by rw [smoothShiftPow_def, smoothPosShift_eq_half hδ hs]
    have h0 : deriv (smoothShiftPow δ q) t = 0 := by
      simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
        ((uniqueDiffOn_Iic (-δ / 2) t ht1).eq hd1
          ((hasDerivWithinAt_const t (Set.Iic (-δ / 2)) ((δ / 2) ^ q)).congr heq (heq ht1)))
    rw [h0, abs_zero]
    exact le_max_left _ _
  · rcases le_total t 0 with ht2 | ht2
    · exact (hM₀ ⟨t, ⟨ht1, ht2⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [deriv_smoothShiftPow_of_nonneg hδ ht2 q, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have hpow : (t + δ) ^ (q - 1) ≤ δ ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos hδ (by linarith) (sub_nonpos.2 hq)
      exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg q)).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end SmoothShift

/-! ### Negative-power Caccioppoli estimate -/

section NegPowCaccioppoli

/-- Local integrability of the weighted source, energy, and gradient terms in the
negative-power Caccioppoli estimate on `L = tsupport ψ`. -/
theorem negPow_caccioppoli_integrableOn {n : ℕ} {p C₁ C₂ γ δ : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u)
    (hγ : 0 < γ) (hδ : 0 < δ) (m : ℕ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hψ01 : ∀ x, ψ x ∈ Set.Icc 0 1) :
    let L := tsupport ψ
    IntegrableOn (fun x ↦ a x * (ψ x ^ m * (u x + δ) ^ (-γ))) L volume ∧
      IntegrableOn (fun x ↦ ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) L volume ∧
      IntegrableOn (fun x ↦ ‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ)) L volume := by
  intro L
  have hp1 : 1 < p := hu.elliptic.one_lt_p
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hpE_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨huL_mem, hgL_mem⟩ := hu.w1pLoc.memLp_of_isCompact hψc.isCompact hψΩ
  have huL_nn : 0 ≤ᵐ[volume.restrict L] u :=
    ae_restrict_of_ae_restrict_of_subset hψΩ hu_nn
  have huL_sm : AEStronglyMeasurable u (volume.restrict L) :=
    hu.w1pLoc.aestronglyMeasurable_val.mono_measure (Measure.restrict_mono hψΩ le_rfl)
  have haL : IntegrableOn a L volume :=
    hu.source_locInt.integrableOn_compact_subset hψΩ hψc.isCompact
  have hg_p : IntegrableOn (fun x ↦ ‖gradU x‖ ^ p) L volume := by
    change Integrable (fun x ↦ ‖gradU x‖ ^ p) (volume.restrict (tsupport ψ))
    simpa only [ENNReal.toReal_ofReal hp_pos.le] using hgL_mem.integrable_norm_rpow hpE0 hpE_top
  have ha_int : IntegrableOn (fun x ↦ a x * (ψ x ^ m * (u x + δ) ^ (-γ))) L volume := by
    let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ a x * (ψ x ^ m * smoothShiftPow δ (-γ) (u x))
    have hf₀_sm : AEStronglyMeasurable f₀ (volume.restrict L) :=
      haL.aestronglyMeasurable.mul ((hψ.continuous.pow m).aestronglyMeasurable.mul
        ((contDiff_smoothShiftPow hδ (-γ) (k := 1)).continuous.comp_aestronglyMeasurable huL_sm))
    have hf₀_int : IntegrableOn f₀ L volume := by
      refine (haL.norm.const_mul ((δ / 2) ^ (-γ))).mono' hf₀_sm (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm ((δ / 2) ^ (-γ)), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hψm : |ψ x ^ m| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (hψ01 x).1 _)]
        exact pow_le_one₀ (hψ01 x).1 (hψ01 x).2
      have hG : |smoothShiftPow δ (-γ) (u x)| ≤ (δ / 2) ^ (-γ) := by
        rw [abs_of_nonneg (smoothShiftPow_nonneg hδ _ _)]
        exact smoothShiftPow_le_of_nonpos hδ (by linarith) _
      simpa [mul_one] using mul_le_mul hψm hG (abs_nonneg _) zero_le_one
    exact hf₀_int.congr_fun_ae (huL_nn.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx
      simp only [f₀, smoothShiftPow_eq_add_rpow hδ hx (-γ)])
  have hg_int : IntegrableOn (fun x ↦ ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) L volume := by
    let g₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ ψ x ^ m * smoothShiftPow δ (-γ - 1) (u x) * ‖gradU x‖ ^ p
    have hg₀_sm : AEStronglyMeasurable g₀ (volume.restrict L) :=
      (((hψ.continuous.pow m).aestronglyMeasurable.mul
        ((contDiff_smoothShiftPow hδ (-γ - 1) (k := 1)).continuous.comp_aestronglyMeasurable
          huL_sm)).mul hg_p.aestronglyMeasurable)
    have hg₀_int : IntegrableOn g₀ L volume := by
      refine (hg_p.norm.const_mul ((δ / 2) ^ (-γ - 1))).mono' hg₀_sm (ae_of_all _ fun x ↦ ?_)
      have hψm : |ψ x ^ m| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (hψ01 x).1 _)]
        exact pow_le_one₀ (hψ01 x).1 (hψ01 x).2
      have hG : |smoothShiftPow δ (-γ - 1) (u x)| ≤ (δ / 2) ^ (-γ - 1) := by
        rw [abs_of_nonneg (smoothShiftPow_nonneg hδ _ _)]
        exact smoothShiftPow_le_of_nonpos hδ (by linarith) _
      calc ‖g₀ x‖ = (|ψ x ^ m| * |smoothShiftPow δ (-γ - 1) (u x)|) * ‖gradU x‖ ^ p := by
            simp only [g₀, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        _ ≤ (1 * (δ / 2) ^ (-γ - 1)) * ‖gradU x‖ ^ p :=
            mul_le_mul_of_nonneg_right (mul_le_mul hψm hG (abs_nonneg _) zero_le_one)
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (δ / 2) ^ (-γ - 1) * ‖‖gradU x‖ ^ p‖ := by
            rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hg₀_int.congr_fun_ae (huL_nn.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx
      simp only [g₀, smoothShiftPow_eq_add_rpow hδ hx (-γ - 1)])
  have hrhs_int : IntegrableOn (fun x ↦ ‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ)) L volume := by
    have hgrad_cpt : HasCompactSupport (fun x ↦ ‖∇ ψ x‖) :=
      HasCompactSupport.intro hψc.isCompact fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
    obtain ⟨Mgrad, hMgrad⟩ :=
      (hψ.continuous_gradient (by simp)).norm.bddAbove_range_of_hasCompactSupport hgrad_cpt
    have hMgrad_nn : 0 ≤ Mgrad := (norm_nonneg _).trans (hMgrad ⟨0, rfl⟩)
    let h₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ ‖∇ ψ x‖ ^ p * smoothShiftPow δ (p - 1 - γ) (u x)
    have hh₀_sm : AEStronglyMeasurable h₀ (volume.restrict L) :=
      (((hψ.continuous_gradient (by simp)).norm.rpow_const
        (fun _ ↦ Or.inr hp_pos.le)).aestronglyMeasurable.mul
        ((contDiff_smoothShiftPow hδ (p - 1 - γ) (k := 1)).continuous.comp_aestronglyMeasurable
          huL_sm))
    have hfin : IsFiniteMeasure (volume.restrict L) :=
      isFiniteMeasure_restrict.2 hψc.isCompact.measure_lt_top.ne
    have hdom_int : IntegrableOn (fun x ↦ (u x + δ) ^ p + 1) L volume := by
      have huδ : MemLp (fun x ↦ u x + δ) (ENNReal.ofReal p) (volume.restrict L) :=
        huL_mem.add (memLp_const δ)
      have huδ_p : IntegrableOn (fun x ↦ ‖u x + δ‖ ^ p) L volume := by
        change Integrable (fun x ↦ ‖u x + δ‖ ^ p) (volume.restrict L)
        simpa only [ENNReal.toReal_ofReal hp_pos.le] using
          huδ.integrable_norm_rpow hpE0 hpE_top
      exact (huδ_p.congr_fun_ae (huL_nn.mono fun x hx ↦ by
        dsimp only [Pi.zero_apply] at hx
        dsimp only
        rw [Real.norm_of_nonneg (by linarith)])).add
        (integrableOn_const hψc.isCompact.measure_lt_top.ne)
    have hh₀_int : IntegrableOn h₀ L volume := by
      rcases le_or_gt (p - 1 - γ) 0 with hexp | hexp
      · have hC : IntegrableOn (fun _ ↦ Mgrad ^ p * (δ / 2) ^ (p - 1 - γ)) L volume :=
          integrableOn_const hψc.isCompact.measure_lt_top.ne
        refine hC.mono' hh₀_sm (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (smoothShiftPow_nonneg hδ _ _)]
        refine mul_le_mul ?_ (smoothShiftPow_le_of_nonpos hδ hexp _)
          (smoothShiftPow_nonneg hδ _ _) (Real.rpow_nonneg hMgrad_nn _)
        exact Real.rpow_le_rpow (norm_nonneg _)
          (by simpa [Real.norm_eq_abs] using hMgrad ⟨x, rfl⟩) hp_pos.le
      · refine (hdom_int.const_mul (Mgrad ^ p)).mono' hh₀_sm ?_
        filter_upwards [huL_nn] with x hx
        dsimp only [Pi.zero_apply] at hx
        have hpos_ud : 0 ≤ u x + δ := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (smoothShiftPow_nonneg hδ _ _),
          smoothShiftPow_eq_add_rpow hδ hx (p - 1 - γ)]
        refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hpos_ud _) (Real.rpow_nonneg hMgrad_nn _)
        · exact Real.rpow_le_rpow (norm_nonneg _)
            (by simpa [Real.norm_eq_abs] using hMgrad ⟨x, rfl⟩) hp_pos.le
        · rcases le_total (u x + δ) 1 with hle | hge
          · exact (Real.rpow_le_one hpos_ud hle hexp.le).trans
              (by linarith [Real.rpow_nonneg hpos_ud p])
          · exact (Real.rpow_le_rpow_of_exponent_le hge
              (by linarith : p - 1 - γ ≤ p)).trans (by linarith)
    exact hh₀_int.congr_fun_ae (huL_nn.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx
      simp only [h₀, smoothShiftPow_eq_add_rpow hδ hx (p - 1 - γ)])
  exact ⟨ha_int, hg_int, hrhs_int⟩

/-- **Negative-power Caccioppoli inequality**: testing a nonnegative weak divergence supersolution
`-div A(x, ∇u) ≥ a(x)` against `ψ^m (u + δ)^(-γ)` (`γ, δ > 0`, `m > p > 1`, `0 ≤ ψ ≤ 1`) yields
the weighted energy bound with `(u + δ)^(-γ - 1) |gradU|^p` on compact `L = tsupport ψ`. -/
theorem negPow_caccioppoli_supersol {n : ℕ} {p C₁ C₂ γ δ : ℝ} {m : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u)
    (hγ : 0 < γ) (hδ : 0 < δ) (hm : p < (m : ℝ))
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hψ01 : ∀ x, ψ x ∈ Set.Icc 0 1) :
    let q : ℝ := p / (p - 1)
    let L : Set (EuclideanSpace ℝ (Fin n)) := tsupport ψ
    (∫ x in L, a x * (ψ x ^ m * (u x + δ) ^ (-γ)) ∂volume) +
        (C₁ * γ / 2) * ∫ x in L, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume ≤
      (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
        ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ) ∂volume := by
  intro q L
  have hp1 : 1 < p := hu.elliptic.one_lt_p
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hC₁ : 0 < C₁ := hu.elliptic.c1_pos
  have hC₂ : 0 < C₂ := hu.elliptic.c2_pos
  have hq_pos : 0 < q := div_pos hp_pos hp1_pos
  have hpq : Real.HolderConjugate q p := (Real.HolderConjugate.conjExponent hp1).symm
  have hm_ne : m ≠ 0 := by
    have : (1 : ℝ) < (m : ℝ) := hp1.trans hm
    exact_mod_cast (by linarith : (0 : ℝ) < m).ne'
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ψ x ^ m
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := hψ.pow m
  have hη_supp : ∀ x, x ∉ L → η x = 0 := fun x hx ↦ by
    simp [η, image_eq_zero_of_notMem_tsupport hx, zero_pow hm_ne]
  have hηc : HasCompactSupport η := HasCompactSupport.intro hψc.isCompact hη_supp
  have hηΩ : tsupport η ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (closure_minimal (fun x hx ↦ by
      by_contra hnot; exact hx (hη_supp x hnot)) hψc.isCompact.isClosed).trans hψΩ
  have hη0 : ∀ x, 0 ≤ η x := fun x ↦ pow_nonneg (hψ01 x).1 m
  let G : ℝ → ℝ := smoothShiftPow δ (-γ)
  have hG : ContDiff ℝ 1 G := contDiff_smoothShiftPow hδ (-γ)
  have hG_bdd : ∀ t, |G t| ≤ (δ / 2) ^ (-γ) := fun t ↦ by
    rw [abs_of_nonneg (smoothShiftPow_nonneg hδ _ _)]
    exact smoothShiftPow_le_of_nonpos hδ (by linarith) t
  obtain ⟨M₁, _, hG'_bdd⟩ := exists_abs_deriv_smoothShiftPow_le (δ := δ) (q := -γ) hδ (by linarith)
  have hG_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ G (u x) :=
    ae_of_all _ fun x ↦ smoothShiftPow_nonneg hδ _ _
  have htest := hu.test_mul_comp hη hηc hηΩ hη0 hG hG_bdd hG'_bdd hG_nn
  have hgrad_η : ∀ x, ∇ η x = ((m : ℝ) * ψ x ^ (m - 1)) • ∇ ψ x := by
    intro x
    have hfd := ((hψ.differentiable (by simp) x).hasFDerivAt).pow m
    rw [gradient, hfd.fderiv, map_smul, ← gradient, nsmul_eq_mul]
  obtain ⟨ha_int, hg_int, hrhs_int⟩ :=
    negPow_caccioppoli_integrableOn hu hu_nn hγ hδ m hψ hψc hψΩ hψ01
  have hL_meas : MeasurableSet L := hψc.isCompact.measurableSet
  have hL_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * (η x * G (u x)) ∂volume) =
      ∫ x in L, a x * (ψ x ^ m * (u x + δ) ^ (-γ)) ∂volume := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    have h1 : Set.indicator (Ω : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ a x * (η x * G (u x))) =
        Set.indicator L (fun x ↦ a x * (η x * G (u x))) := by
      ext x
      by_cases hxL : x ∈ L
      · simp [indicator_of_mem hxL, indicator_of_mem (hψΩ hxL)]
      · simp [indicator_of_notMem hxL, hη_supp x hxL]
    rw [h1, integral_indicator hL_meas]
    refine setIntegral_congr_ae hL_meas ?_
    filter_upwards [(ae_restrict_iff' hL_meas).1
      (ae_restrict_of_ae_restrict_of_subset hψΩ hu_nn)] with x hx hxL
    have hux := hx hxL
    dsimp only [Pi.zero_apply] at hux
    simp only [η, G, smoothShiftPow_eq_add_rpow hδ hux (-γ)]
  have hR_le : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪A x (gradU x), (η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x⟫_ℝ ∂volume) ≤
      -(C₁ * γ) * (∫ x in L, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume) +
        (C₁ * γ / 2) * (∫ x in L, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume) +
        (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
          ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ) ∂volume := by
    have hR_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪A x (gradU x), (η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x⟫_ℝ ∂volume) =
        ∫ x in L,
          ⟪A x (gradU x), (η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x⟫_ℝ ∂volume := by
      rw [← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator hL_meas]
      congr 1; ext x
      by_cases hxL : x ∈ L
      · simp [indicator_of_mem hxL, indicator_of_mem (hψΩ hxL)]
      · by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        · rw [indicator_of_mem hxΩ, indicator_of_notMem hxL, hη_supp x hxL, hgrad_η,
            gradient_of_notMem_tsupport hxL]
          simp
        · simp [indicator_of_notMem hxΩ, indicator_of_notMem hxL]
    rw [hR_eq]
    have hgL_mem := (hu.w1pLoc.memLp_of_isCompact hψc.isCompact hψΩ).2
    have hAA_int := hu.elliptic.integrableOn_inner hgL_mem hgL_mem
    have hgradψ_mem : MemLp (∇ ψ) (ENNReal.ofReal p) (volume.restrict L) :=
      ((hasWeakW1pLoc_of_contDiffOn (p := p) (Ω := ⊤)
        (hψ.of_le (by simp)).contDiffOn).memLp_of_isCompact hψc.isCompact (fun _ _ ↦ trivial)).2
    have hAgradψ_int := hu.elliptic.integrableOn_inner hgL_mem hgradψ_mem
    have huL_sm : AEStronglyMeasurable u (volume.restrict L) :=
      hu.w1pLoc.aestronglyMeasurable_val.mono_measure (Measure.restrict_mono hψΩ le_rfl)
    have hG_sm : AEStronglyMeasurable (fun x ↦ G (u x)) (volume.restrict L) :=
      (hG.continuous.comp_aestronglyMeasurable huL_sm)
    have hGd_sm : AEStronglyMeasurable (fun x ↦ deriv G (u x)) (volume.restrict L) :=
      ((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable huL_sm)
    have hη_sm : AEStronglyMeasurable η (volume.restrict L) := hη.continuous.aestronglyMeasurable
    have hgrad_η_sm : AEStronglyMeasurable (∇ η) (volume.restrict L) :=
      (hη.continuous_gradient (by simp)).aestronglyMeasurable
    have hLHS_int : IntegrableOn
        (fun x ↦ ⟪A x (gradU x), (η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x⟫_ℝ)
        L volume := by
      have h1 : IntegrableOn
          (fun x ↦ (η x * deriv G (u x)) * ⟪A x (gradU x), gradU x⟫_ℝ) L volume := by
        refine (hAA_int.norm.const_mul M₁).mono'
          ((hη_sm.mul hGd_sm).mul hAA_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
        have hηx : |η x| ≤ 1 := by
          rw [abs_of_nonneg (hη0 x)]
          exact pow_le_one₀ (hψ01 x).1 (hψ01 x).2
        calc ‖η x * deriv G (u x) * ⟪A x (gradU x), gradU x⟫_ℝ‖
            = (|η x| * |deriv G (u x)|) * ‖⟪A x (gradU x), gradU x⟫_ℝ‖ := by
              simp only [Real.norm_eq_abs, abs_mul]
          _ ≤ (1 * M₁) * ‖⟪A x (gradU x), gradU x⟫_ℝ‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hηx (hG'_bdd (u x)) (abs_nonneg _) zero_le_one)
                (norm_nonneg _)
          _ = M₁ * ‖⟪A x (gradU x), gradU x⟫_ℝ‖ := by rw [one_mul]
      have h2 : IntegrableOn (fun x ↦ G (u x) * ⟪A x (gradU x), ∇ η x⟫_ℝ) L volume := by
        have h2a : IntegrableOn (fun x ↦ ⟪A x (gradU x), ∇ η x⟫_ℝ) L volume := by
          refine (hAgradψ_int.norm.const_mul (m : ℝ)).mono'
            ((hu.elliptic.aestronglyMeasurable_comp hgL_mem.aestronglyMeasurable).inner hgrad_η_sm)
            (ae_of_all _ fun x ↦ ?_)
          have hpow : (m : ℝ) * ψ x ^ (m - 1) ≤ (m : ℝ) := by
            calc (m : ℝ) * ψ x ^ (m - 1) ≤ (m : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (hψ01 x).1 (hψ01 x).2) (Nat.cast_nonneg m)
              _ = (m : ℝ) := mul_one _
          calc ‖⟪A x (gradU x), ∇ η x⟫_ℝ‖
              = ((m : ℝ) * ψ x ^ (m - 1)) * ‖⟪A x (gradU x), ∇ ψ x⟫_ℝ‖ := by
                rw [hgrad_η, real_inner_smul_right, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hψ01 x).1 _)),
                  Real.norm_eq_abs]
            _ ≤ (m : ℝ) * ‖⟪A x (gradU x), ∇ ψ x⟫_ℝ‖ :=
                mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        refine (h2a.norm.const_mul ((δ / 2) ^ (-γ))).mono'
          (hG_sm.mul h2a.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
        calc ‖G (u x) * ⟪A x (gradU x), ∇ η x⟫_ℝ‖
            = |G (u x)| * ‖⟪A x (gradU x), ∇ η x⟫_ℝ‖ := by
              simp only [Real.norm_eq_abs, abs_mul]
          _ ≤ (δ / 2) ^ (-γ) * ‖⟪A x (gradU x), ∇ η x⟫_ℝ‖ :=
              mul_le_mul_of_nonneg_right (hG_bdd (u x)) (norm_nonneg _)
      refine (h1.add h2).congr_fun_ae (ae_of_all _ fun x ↦ ?_)
      simp [inner_add_right, real_inner_smul_right]
    have hRHS_int : IntegrableOn
        (fun x ↦ -(C₁ * γ) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) +
          (C₁ * γ / 2) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) +
          (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
            (‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ))) L volume :=
      ((hg_int.const_mul (-(C₁ * γ))).add (hg_int.const_mul (C₁ * γ / 2))).add
        (hrhs_int.const_mul _)
    have hpt : ∀ᵐ x ∂volume.restrict L,
        ⟪A x (gradU x), (η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x⟫_ℝ ≤
          -(C₁ * γ) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) +
            (C₁ * γ / 2) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) +
            (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
              (‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hψΩ hu_nn,
        ae_restrict_of_ae hu.elliptic.elliptic, ae_restrict_of_ae hu.elliptic.growth]
        with x hux hell hgrw
      dsimp only [Pi.zero_apply] at hux
      have hud_pos : 0 < u x + δ := by linarith
      have hGx : G (u x) = (u x + δ) ^ (-γ) := smoothShiftPow_eq_add_rpow hδ hux (-γ)
      have hGdx : deriv G (u x) = (-γ) * (u x + δ) ^ (-γ - 1) :=
        deriv_smoothShiftPow_of_nonneg hδ hux (-γ)
      have hterm1 : ⟪A x (gradU x), (η x * deriv G (u x)) • gradU x⟫_ℝ ≤
          -(C₁ * γ) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) := by
        rw [real_inner_smul_right, hGdx]
        have hcoer : C₁ * ‖gradU x‖ ^ p ≤ ⟪A x (gradU x), gradU x⟫_ℝ := by
          rw [real_inner_comm]; exact hell (gradU x)
        have hcoeff : 0 ≤ γ * ψ x ^ m * (u x + δ) ^ (-γ - 1) :=
          mul_nonneg (mul_nonneg hγ.le (pow_nonneg (hψ01 x).1 _))
            (Real.rpow_nonneg hud_pos.le _)
        nlinarith [mul_le_mul_of_nonneg_left hcoer hcoeff]
      have hterm2 : ⟪A x (gradU x), G (u x) • ∇ η x⟫_ℝ ≤
          ((m : ℝ) * C₂) * ψ x ^ (m - 1) * (u x + δ) ^ (-γ) * ‖gradU x‖ ^ (p - 1) * ‖∇ ψ x‖ := by
        rw [real_inner_smul_right, hGx, hgrad_η, real_inner_smul_right]
        have hcs : ⟪A x (gradU x), ∇ ψ x⟫_ℝ ≤ ‖A x (gradU x)‖ * ‖∇ ψ x‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        have hA_le : ‖A x (gradU x)‖ * ‖∇ ψ x‖ ≤ (C₂ * ‖gradU x‖ ^ (p - 1)) * ‖∇ ψ x‖ :=
          mul_le_mul_of_nonneg_right (hgrw (gradU x)) (norm_nonneg _)
        have hcoeff : 0 ≤ (u x + δ) ^ (-γ) * ((m : ℝ) * ψ x ^ (m - 1)) :=
          mul_nonneg (Real.rpow_nonneg hud_pos.le _)
            (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hψ01 x).1 _))
        have hle := mul_le_mul_of_nonneg_left (hcs.trans hA_le) hcoeff
        linarith
      have hqc_pos : 0 < q * C₁ * γ / 2 := by positivity
      have hqc_inv_pos : 0 < 2 / (q * C₁ * γ) := by positivity
      have hmC2_nn : 0 ≤ (m : ℝ) * C₂ := by positivity
      let X : ℝ := (q * C₁ * γ / 2) ^ (1 / q) * ψ x ^ ((m : ℝ) / q) *
        (u x + δ) ^ ((-γ - 1) / q) * ‖gradU x‖ ^ (p - 1)
      let Y : ℝ := (2 / (q * C₁ * γ)) ^ (1 / q) * ((m : ℝ) * C₂) *
        ψ x ^ ((m : ℝ) / p - 1) * (u x + δ) ^ ((p - 1 - γ) / p) * ‖∇ ψ x‖
      have hX_nn : 0 ≤ X := by
        dsimp only [X]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hqc_pos.le _)
          (Real.rpow_nonneg (hψ01 x).1 _)) (Real.rpow_nonneg hud_pos.le _))
          (Real.rpow_nonneg (norm_nonneg _) _)
      have hY_nn : 0 ≤ Y := by
        dsimp only [Y]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hqc_inv_pos.le _)
          hmC2_nn) (Real.rpow_nonneg (hψ01 x).1 _))
          (Real.rpow_nonneg hud_pos.le _)) (norm_nonneg _)
      have hinv_sum : 1 / q + 1 / p = 1 := by
        simpa [one_div] using hpq.inv_add_inv_eq_one
      have hψ_split : ψ x ^ (m - 1) = ψ x ^ ((m : ℝ) / q) * ψ x ^ ((m : ℝ) / p - 1) := by
        have ha_pos : 0 < (m : ℝ) / q := by positivity
        have hexp : (m : ℝ) / q + ((m : ℝ) / p - 1) = (m : ℝ) - 1 := by
          calc (m : ℝ) / q + ((m : ℝ) / p - 1) = (m : ℝ) * (1 / q + 1 / p) - 1 := by ring
            _ = (m : ℝ) - 1 := by rw [hinv_sum, mul_one]
        rcases eq_or_lt_of_le (hψ01 x).1 with hψ0 | hψ_pos
        · have hm1 : m - 1 ≠ 0 := by
            have : (1 : ℝ) < (m : ℝ) := hp1.trans hm
            have : 1 < m := by exact_mod_cast this
            omega
          simp [← hψ0, zero_pow hm1, Real.zero_rpow ha_pos.ne']
        · rw [← Real.rpow_add hψ_pos, hexp, ← Real.rpow_natCast (ψ x) (m - 1), Nat.cast_sub (by
              have : (1 : ℝ) < (m : ℝ) := hp1.trans hm
              exact_mod_cast (by linarith : (1 : ℝ) ≤ m)), Nat.cast_one]
      have hud_split : (u x + δ) ^ (-γ) =
          (u x + δ) ^ ((-γ - 1) / q) * (u x + δ) ^ ((p - 1 - γ) / p) := by
        rw [← Real.rpow_add hud_pos]
        congr 1
        dsimp only [q]
        field_simp [hp_pos.ne', hp1_pos.ne']
        ring
      have hc_cancel : (q * C₁ * γ / 2) ^ (1 / q) * (2 / (q * C₁ * γ)) ^ (1 / q) = 1 := by
        rw [← Real.mul_rpow hqc_pos.le hqc_inv_pos.le]
        have : q * C₁ * γ / 2 * (2 / (q * C₁ * γ)) = 1 := by
          field_simp [hq_pos.ne', hC₁.ne', hγ.ne']
        rw [this, Real.one_rpow]
      have hprod : ((m : ℝ) * C₂) * ψ x ^ (m - 1) * (u x + δ) ^ (-γ) * ‖gradU x‖ ^ (p - 1) *
          ‖∇ ψ x‖ = X * Y := by
        rw [hψ_split, hud_split]
        dsimp only [X, Y]
        calc ((m : ℝ) * C₂) * (ψ x ^ ((m : ℝ) / q) * ψ x ^ ((m : ℝ) / p - 1)) *
              ((u x + δ) ^ ((-γ - 1) / q) * (u x + δ) ^ ((p - 1 - γ) / p)) *
              ‖gradU x‖ ^ (p - 1) * ‖∇ ψ x‖
            = 1 * (((m : ℝ) * C₂) * (ψ x ^ ((m : ℝ) / q) * ψ x ^ ((m : ℝ) / p - 1)) *
                ((u x + δ) ^ ((-γ - 1) / q) * (u x + δ) ^ ((p - 1 - γ) / p)) *
                ‖gradU x‖ ^ (p - 1) * ‖∇ ψ x‖) := (one_mul _).symm
          _ = ((q * C₁ * γ / 2) ^ (1 / q) * (2 / (q * C₁ * γ)) ^ (1 / q)) *
                (((m : ℝ) * C₂) * (ψ x ^ ((m : ℝ) / q) * ψ x ^ ((m : ℝ) / p - 1)) *
                ((u x + δ) ^ ((-γ - 1) / q) * (u x + δ) ^ ((p - 1 - γ) / p)) *
                ‖gradU x‖ ^ (p - 1) * ‖∇ ψ x‖) := by rw [hc_cancel]
          _ = _ := by ring
      have hyoung := Real.young_inequality_of_nonneg hX_nn hY_nn hpq
      have hXq : X ^ q / q =
          (C₁ * γ / 2) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) := by
        dsimp only [X]
        have h1 : 0 ≤ (q * C₁ * γ / 2) ^ (1 / q) := Real.rpow_nonneg hqc_pos.le _
        have h2 : 0 ≤ (q * C₁ * γ / 2) ^ (1 / q) * ψ x ^ ((m : ℝ) / q) :=
          mul_nonneg h1 (Real.rpow_nonneg (hψ01 x).1 _)
        have h3 : 0 ≤ (q * C₁ * γ / 2) ^ (1 / q) * ψ x ^ ((m : ℝ) / q) *
            (u x + δ) ^ ((-γ - 1) / q) := mul_nonneg h2 (Real.rpow_nonneg hud_pos.le _)
        rw [Real.mul_rpow h3 (Real.rpow_nonneg (norm_nonneg _) _),
          Real.mul_rpow h2 (Real.rpow_nonneg hud_pos.le _),
          Real.mul_rpow h1 (Real.rpow_nonneg (hψ01 x).1 _),
          ← Real.rpow_mul hqc_pos.le, ← Real.rpow_mul (hψ01 x).1,
          ← Real.rpow_mul hud_pos.le, ← Real.rpow_mul (norm_nonneg _),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one,
          div_mul_cancel₀ _ hq_pos.ne', div_mul_cancel₀ _ hq_pos.ne',
          Real.rpow_natCast]
        have hqp : (p - 1) * q = p := by dsimp only [q]; field_simp [hp1_pos.ne']
        rw [hqp]
        field_simp [hq_pos.ne']
      have hYp : Y ^ p / p ≤ (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
          (‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ)) := by
        dsimp only [Y]
        have h1 : 0 ≤ (2 / (q * C₁ * γ)) ^ (1 / q) := Real.rpow_nonneg hqc_inv_pos.le _
        have h2 : 0 ≤ (2 / (q * C₁ * γ)) ^ (1 / q) * ((m : ℝ) * C₂) := mul_nonneg h1 hmC2_nn
        have h3 : 0 ≤ (2 / (q * C₁ * γ)) ^ (1 / q) * ((m : ℝ) * C₂) * ψ x ^ ((m : ℝ) / p - 1) :=
          mul_nonneg h2 (Real.rpow_nonneg (hψ01 x).1 _)
        have h4 : 0 ≤ (2 / (q * C₁ * γ)) ^ (1 / q) * ((m : ℝ) * C₂) * ψ x ^ ((m : ℝ) / p - 1) *
            (u x + δ) ^ ((p - 1 - γ) / p) := mul_nonneg h3 (Real.rpow_nonneg hud_pos.le _)
        rw [Real.mul_rpow h4 (norm_nonneg _),
          Real.mul_rpow h3 (Real.rpow_nonneg hud_pos.le _),
          Real.mul_rpow h2 (Real.rpow_nonneg (hψ01 x).1 _),
          Real.mul_rpow h1 hmC2_nn,
          ← Real.rpow_mul hqc_inv_pos.le, ← Real.rpow_mul (hψ01 x).1,
          ← Real.rpow_mul hud_pos.le, div_mul_cancel₀ _ hp_pos.ne']
        have hqp1 : (1 / q) * p = p - 1 := by
          dsimp only [q]; field_simp [hp_pos.ne', hp1_pos.ne']
        have hmp : ((m : ℝ) / p - 1) * p = (m : ℝ) - p := by
          field_simp [hp_pos.ne']
        rw [hqp1, hmp]
        have hψ_le1 : ψ x ^ ((m : ℝ) - p) ≤ 1 :=
          Real.rpow_le_one (hψ01 x).1 (hψ01 x).2 (by linarith)
        have hbound : (2 / (q * C₁ * γ)) ^ (p - 1) * ((m : ℝ) * C₂) ^ p *
            ψ x ^ ((m : ℝ) - p) * (u x + δ) ^ (p - 1 - γ) * ‖∇ ψ x‖ ^ p ≤
            (2 / (q * C₁ * γ)) ^ (p - 1) * ((m : ℝ) * C₂) ^ p * 1 *
            (u x + δ) ^ (p - 1 - γ) * ‖∇ ψ x‖ ^ p := by
          gcongr
        calc _ = ((2 / (q * C₁ * γ)) ^ (p - 1) * ((m : ℝ) * C₂) ^ p * ψ x ^ ((m : ℝ) - p) *
                (u x + δ) ^ (p - 1 - γ) * ‖∇ ψ x‖ ^ p) / p := by ring
          _ ≤ ((2 / (q * C₁ * γ)) ^ (p - 1) * ((m : ℝ) * C₂) ^ p * 1 *
                (u x + δ) ^ (p - 1 - γ) * ‖∇ ψ x‖ ^ p) / p := by gcongr
          _ = _ := by ring
      rw [inner_add_right]
      linarith
    calc ∫ x in L, ⟪A x (gradU x), (η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x⟫_ℝ ∂volume
        ≤ ∫ x in L, (-(C₁ * γ) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) +
            (C₁ * γ / 2) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) +
            (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
              (‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ))) ∂volume :=
          integral_mono_ae hLHS_int hRHS_int hpt
      _ = (∫ x in L, (-(C₁ * γ) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p) +
              (C₁ * γ / 2) * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p)) ∂volume) +
            ∫ x in L, ((1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
              (‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ))) ∂volume :=
          integral_add ((hg_int.const_mul _).add (hg_int.const_mul _)) (hrhs_int.const_mul _)
      _ = _ := by
          rw [integral_add (hg_int.const_mul _) (hg_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hL_eq] at htest
  linarith [htest.trans hR_le]

end NegPowCaccioppoli

/-! ### Euclidean ball volume scaling -/

/-- Scaling law for the Lebesgue `volume.real` of Euclidean balls (`k, r > 0`). -/
theorem volume_real_ball_mul_pos {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    volume.real (Metric.ball x₀ (k * r)) = k ^ n * volume.real (Metric.ball x₀ r) := by
  have h1 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀
    (mul_pos hk hr)
  have h2 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀ hr
  rw [finrank_euclideanSpace_fin] at h1 h2
  simp only [Measure.real, h1, h2, ENNReal.toReal_mul]
  rw [mul_pow, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hk.le n) (pow_nonneg hr.le n)),
    ENNReal.toReal_ofReal (pow_nonneg hr.le n), mul_assoc]

end PDE

