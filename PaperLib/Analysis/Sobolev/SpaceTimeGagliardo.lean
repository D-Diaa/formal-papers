/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Subcritical Riesz Bounds, Exponent Reduction, and Space-Time Gagliardo Interpolation

This module develops bounded-domain kernel estimates, mixed order-and-exponent Gagliardo
embeddings, and anisotropic space-time fractional Sobolev interpolation on Euclidean cylinders
`spaceTimeCylinder K T ⊆ WithLp 2 (E × ℝ)`:

  1. **Subcritical Riesz-kernel integral bound**
     (`MeasureTheory.exists_setLIntegral_enorm_sub_rpow_le_diam`) on bounded sets `K : Set E` for
     `1 ≤ Module.finrank ℝ E` and `0 < δ`.
  2. **Hölder order-and-exponent reduction `W^{s,p}(K) ↪ W^{s̄,1}(K)`**
     (`MeasureTheory.exists_gagliardoEnergy_one_le_of_lt_order`,
     `MeasureTheory.exists_gagliardoSeminorm_one_le_of_lt_order`, and
     `MeasureTheory.memWsp_one_of_lt_order`) on bounded measurable sets for `1 ≤ p` and
     `0 < s̄ < s < 1`.
  3. **Canonical Euclidean space-time cylinder**
     (`MeasureTheory.spaceTimeCylinder`) in `WithLp 2 (E × ℝ)` with openness, measurability,
     boundedness, product-measure, and dimension lemmas.
  4. **Anisotropic space-time `W^{s',1}(K_T)` interpolation (slicewise integral form)**
     (`MeasureTheory.exists_gagliardoSeminorm_spaceTimeCylinder_le`) combining slicewise `L¹`
     temporal variation control with `L¹(0, T; W^{s̄,1}(K))` spatial control for
     `0 < s' < s̄ < 1`.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), all results in this
module are proved unconditionally.

## Main declarations

* `MeasureTheory.exists_setLIntegral_enorm_sub_rpow_le_diam`
* `MeasureTheory.exists_gagliardoEnergy_one_le_of_lt_order`
* `MeasureTheory.exists_gagliardoSeminorm_one_le_of_lt_order`
* `MeasureTheory.memWsp_one_of_lt_order`
* `MeasureTheory.spaceTimeCylinder`
* `MeasureTheory.spaceTimeCylinder_def`
* `MeasureTheory.mem_spaceTimeCylinder`
* `MeasureTheory.isOpen_spaceTimeCylinder`
* `MeasureTheory.measurableSet_spaceTimeCylinder`
* `MeasureTheory.isBounded_spaceTimeCylinder`
* `MeasureTheory.volume_spaceTimeCylinder`
* `MeasureTheory.finrank_spaceTime`
* `MeasureTheory.exists_gagliardoSeminorm_spaceTimeCylinder_le`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

section SubcriticalKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Subcritical Riesz-kernel integral bound on bounded sets.**
For `1 ≤ Module.finrank ℝ E` and `0 < δ`, there exists `C > 0` depending only on `E` and `δ` such
that every bounded set `K : Set E` and every point `x ∈ K` satisfy
`∫⁻ y in K, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - δ)) ∂volume ≤
  ENNReal.ofReal (C * Metric.diam K ^ δ)`. -/
theorem exists_setLIntegral_enorm_sub_rpow_le_diam
    (hE : 1 ≤ Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set E}, Bornology.IsBounded K → ∀ x ∈ K,
      ∫⁻ y in K, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - δ)) ∂volume ≤
        ENNReal.ofReal (C * Metric.diam K ^ δ) := by
  have hE_pos : 0 < Module.finrank ℝ E := hE
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE_pos
  have hn_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr hE_pos
  have hvol_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  refine ⟨(Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) / δ,
    div_pos (mul_pos hn_pos hvol_pos) hδ, fun {K} hK x hx ↦ ?_⟩
  have hsub : K ⊆ closedBall x (Metric.diam K) := fun y hy ↦
    mem_closedBall.mpr (dist_le_diam_of_mem hK hy hx)
  have hexp : -(Module.finrank ℝ E : ℝ) < -((Module.finrank ℝ E : ℝ) - δ) := by linarith
  have hsum : (Module.finrank ℝ E : ℝ) + -((Module.finrank ℝ E : ℝ) - δ) = δ := by ring
  calc ∫⁻ y in K, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - δ)) ∂volume
      ≤ ∫⁻ y in closedBall x (Metric.diam K),
          ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - δ)) ∂volume := lintegral_mono_set hsub
    _ = ENNReal.ofReal (((Module.finrank ℝ E : ℝ) *
          (volume : Measure E).real (ball (0 : E) 1) / δ) * Metric.diam K ^ δ) := by
        rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow hexp diam_nonneg x, hsum]
        congr 1
        ring

end SubcriticalKernel

private lemma div_enorm_rpow_eq_mul_ofReal_neg {F : Type*} [SeminormedAddCommGroup F]
    (a : ℝ≥0∞) {w : F} (hw : 0 < ‖w‖) (α : ℝ) :
    a / ‖w‖ₑ ^ α = a * ENNReal.ofReal (‖w‖ ^ (-α)) := by
  rw [div_eq_mul_inv, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hw,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hw α), ← Real.rpow_neg hw.le]

section HolderOrderReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Hölder order-and-exponent reduction (energy form).**
For `1 ≤ Module.finrank ℝ E`, `1 ≤ p`, and `s₀ < s`, there exists `C > 0` depending only on `E`,
`p`, `s₀`, and `s` such that every bounded measurable set `K : Set E` and every `u : E → ℝ` with
`AEMeasurable u (volume.restrict K)` satisfy
`gagliardoEnergy 1 s₀ K u ≤
  ENNReal.ofReal (C * (volume : Measure E).real K ^ ((p - 1) / p) * Metric.diam K ^ (s - s₀)) *
    gagliardoEnergy p s K u ^ (1 / p)`. -/
theorem exists_gagliardoEnergy_one_le_of_lt_order
    (hE : 1 ≤ Module.finrank ℝ E) {p s₀ s : ℝ} (hp : 1 ≤ p) (hs₀s : s₀ < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set E}, MeasurableSet K → Bornology.IsBounded K →
      ∀ {u : E → ℝ}, AEMeasurable u (volume.restrict K) →
        gagliardoEnergy 1 s₀ K u ≤
          ENNReal.ofReal (C * (volume : Measure E).real K ^ ((p - 1) / p) *
            Metric.diam K ^ (s - s₀)) * gagliardoEnergy p s K u ^ (1 / p) := by
  have hE_pos : 0 < Module.finrank ℝ E := hE
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE_pos
  have hss₀ : 0 < s - s₀ := sub_pos.mpr hs₀s
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  rcases hp.eq_or_lt with rfl | hp_lt
  · refine ⟨1, one_pos, fun {K} hK_meas hK_bdd {u} _hu ↦ ?_⟩
    simp only [sub_self, Real.rpow_zero, one_mul, div_one, ENNReal.rpow_one]
    rw [gagliardoEnergy_def, gagliardoEnergy_def,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem hK_meas).mono fun x hx ↦ ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hK_meas,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy hyx
    have hxy : 0 < ‖x - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hyx (mem_singleton_iff.mpr h.symm)))
    have hd_ge : ‖x - y‖ ≤ Metric.diam K := by
      simpa [dist_eq_norm] using dist_le_diam_of_mem hK_bdd hx hy
    rw [ENNReal.rpow_one, div_enorm_rpow_eq_mul_ofReal_neg _ hxy,
      div_enorm_rpow_eq_mul_ofReal_neg _ hxy, ← mul_assoc,
      mul_comm (ENNReal.ofReal (Metric.diam K ^ (s - s₀))), mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg diam_nonneg _)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have hexp : -(n + 1 * s₀) = (s - s₀) + -(n + 1 * s) := by ring
    rw [hexp, Real.rpow_add hxy]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hxy.le hd_ge hss₀.le)
      (Real.rpow_nonneg hxy.le _)
  · have hp0 : 0 < p := zero_lt_one.trans hp_lt
    let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp_lt).mpr rfl
    have hq0 : 0 < q := div_pos hp0 (sub_pos.mpr hp_lt)
    have h1q : 1 / q = (p - 1) / p := by
      dsimp only [q]
      field_simp [hp0.ne', (sub_pos.mpr hp_lt).ne']
    let δ : ℝ := q * (s - s₀)
    have hδ : 0 < δ := mul_pos hq0 hss₀
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_setLIntegral_enorm_sub_rpow_le_diam (E := E) hE hδ
    refine ⟨C₁ ^ (1 / q), Real.rpow_pos_of_pos hC₁_pos _, fun {K} hK_meas hK_bdd {u} hu ↦ ?_⟩
    rw [gagliardoEnergy_congr_ae hu.ae_eq_mk, gagliardoEnergy_congr_ae (p := p) hu.ae_eq_mk]
    set u' : E → ℝ := hu.mk u
    have hu'_m : Measurable u' := hu.measurable_mk
    have hF_prod : Measurable (fun z : E × E ↦
        ‖u' z.1 - u' z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ (n + p * s)) :=
      ((((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).eNorm).pow_const p).div
        (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
    have hH_meas : Measurable (fun x : E ↦
        (∫⁻ y in K, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume) ^ (1 / p)) :=
      (hF_prod.lintegral_prod_right' (ν := volume.restrict K)).pow_const _
    have hslice : ∀ x ∈ K,
        ∫⁻ y in K, ‖u' x - u' y‖ₑ ^ (1 : ℝ) / ‖x - y‖ₑ ^ (n + 1 * s₀) ∂volume ≤
          ENNReal.ofReal (C₁ ^ (1 / q) * Metric.diam K ^ (s - s₀)) *
            (∫⁻ y in K, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume) ^ (1 / p) := by
      intro x hx
      let F : E → ℝ≥0∞ := fun y ↦ ‖u' x - u' y‖ₑ / ‖x - y‖ₑ ^ ((n + p * s) / p)
      let G : E → ℝ≥0∞ := fun y ↦ ‖x - y‖ₑ ^ (-((n - δ) / q))
      have hFm : Measurable F :=
        ((measurable_const.sub hu'_m).eNorm).div
          (((measurable_const.sub measurable_id).eNorm).pow_const _)
      have hGm : Measurable G :=
        (((measurable_const.sub measurable_id).eNorm).pow_const _)
      have hFG_ae : (fun y ↦ ‖u' x - u' y‖ₑ ^ (1 : ℝ) / ‖x - y‖ₑ ^ (n + 1 * s₀)) =ᵐ[
          volume.restrict K] fun y ↦ F y * G y := by
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hyx
        have hxy : 0 < ‖x - y‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hyx (mem_singleton_iff.mpr h.symm)))
        dsimp only [F, G]
        rw [ENNReal.rpow_one, div_enorm_rpow_eq_mul_ofReal_neg _ hxy,
          div_enorm_rpow_eq_mul_ofReal_neg _ hxy, ← ofReal_norm (x - y),
          ENNReal.ofReal_rpow_of_pos hxy, mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hxy.le _), ← Real.rpow_add hxy]
        congr 3
        have hpq_sum : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
        have : -((n + p * s) / p) + -((n - δ) / q) = -(n * (1 / p + 1 / q) + s₀) := by
          dsimp only [δ]
          field_simp [hp0.ne', hq0.ne']
          ring
        rw [this, hpq_sum, mul_one, one_mul]
      have hFp_ae : (fun y ↦ F y ^ p) =ᵐ[volume.restrict K]
          fun y ↦ ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) := by
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hyx
        have hxy : 0 < ‖x - y‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hyx (mem_singleton_iff.mpr h.symm)))
        dsimp only [F]
        rw [div_enorm_rpow_eq_mul_ofReal_neg _ hxy, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxy _), ← Real.rpow_mul hxy.le,
          div_enorm_rpow_eq_mul_ofReal_neg _ hxy]
        congr 3
        field_simp [hp0.ne']
      have hGq : ∀ y : E, G y ^ q = ‖x - y‖ₑ ^ (-(n - δ)) := fun y ↦ by
        dsimp only [G]
        rw [← ENNReal.rpow_mul, show -((n - δ) / q) * q = -(n - δ) by field_simp [hq0.ne']]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K) hpq
        hFm.aemeasurable hGm.aemeasurable
      rw [lintegral_congr_ae hFG_ae]
      refine hhold.trans ?_
      rw [lintegral_congr_ae hFp_ae, lintegral_congr hGq, mul_comm]
      refine mul_le_mul_left (le_trans (ENNReal.rpow_le_rpow (hC₁ hK_bdd x hx)
        (one_div_pos.mpr hq0).le) ?_) _
      rw [ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg hC₁_pos.le (Real.rpow_nonneg diam_nonneg _)) (one_div_pos.mpr hq0).le,
        Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg diam_nonneg _),
        ← Real.rpow_mul diam_nonneg, show δ * (1 / q) = s - s₀ by dsimp [δ]; field_simp [hq0.ne']]
    have hstep1 : gagliardoEnergy 1 s₀ K u' ≤
        ENNReal.ofReal (C₁ ^ (1 / q) * Metric.diam K ^ (s - s₀)) *
          ∫⁻ x in K,
            (∫⁻ y in K, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume) ^ (1 / p)
            ∂volume := by
      rw [gagliardoEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae ((ae_restrict_mem hK_meas).mono hslice)
    have hhold2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K) hpq
      hH_meas.aemeasurable aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul] at hhold2
    have hHp : (fun x : E ↦
        ((∫⁻ y in K, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume) ^ (1 / p)) ^ p) =
        fun x : E ↦ ∫⁻ y in K, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume := by
      ext x
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [hHp, ← gagliardoEnergy_def] at hhold2
    have hvol_eq : ((volume : Measure E) K) ^ (1 / q) =
        ENNReal.ofReal ((volume : Measure E).real K ^ ((p - 1) / p)) := by
      have hK_fin : (volume : Measure E) K ≠ ⊤ := hK_bdd.measure_lt_top.ne
      rw [← ENNReal.ofReal_toReal hK_fin,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_pos.mpr hq0).le,
        measureReal_def, h1q]
    refine hstep1.trans ((mul_le_mul_right hhold2 _).trans_eq ?_)
    rw [hvol_eq, mul_comm (gagliardoEnergy p s K u' ^ (1 / p)), ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC₁_pos.le _)
        (Real.rpow_nonneg diam_nonneg _))]
    congr 2
    ring

/-- **Hölder order-and-exponent reduction (`W^{s,p}(K) ↪ W^{s₀,1}(K)` seminorm form).**
For `1 ≤ Module.finrank ℝ E`, `1 ≤ p`, and `s₀ < s`, there exists `C > 0` depending only on `E`,
`p`, `s₀`, and `s` such that every bounded measurable set `K : Set E` and every `u : E → ℝ` with
`AEMeasurable u (volume.restrict K)` and `gagliardoEnergy p s K u ≠ ⊤` satisfy
`gagliardoEnergy 1 s₀ K u ≠ ⊤` and
`gagliardoSeminorm 1 s₀ K u ≤
  C * (volume : Measure E).real K ^ ((p - 1) / p) * Metric.diam K ^ (s - s₀) *
    gagliardoSeminorm p s K u`. -/
theorem exists_gagliardoSeminorm_one_le_of_lt_order
    (hE : 1 ≤ Module.finrank ℝ E) {p s₀ s : ℝ} (hp : 1 ≤ p) (hs₀s : s₀ < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set E}, MeasurableSet K → Bornology.IsBounded K →
      ∀ {u : E → ℝ}, AEMeasurable u (volume.restrict K) → gagliardoEnergy p s K u ≠ ⊤ →
        gagliardoEnergy 1 s₀ K u ≠ ⊤ ∧
          gagliardoSeminorm 1 s₀ K u ≤
            C * (volume : Measure E).real K ^ ((p - 1) / p) * Metric.diam K ^ (s - s₀) *
              gagliardoSeminorm p s K u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, hC_pos, hC⟩ := exists_gagliardoEnergy_one_le_of_lt_order (E := E) hE hp hs₀s
  refine ⟨C, hC_pos, fun {K} hK_meas hK_bdd {u} hu hfin ↦ ?_⟩
  have hle := hC hK_meas hK_bdd hu
  have hpow_fin : gagliardoEnergy p s K u ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp0).le hfin
  have hrhs_fin : ENNReal.ofReal (C * (volume : Measure E).real K ^ ((p - 1) / p) *
      Metric.diam K ^ (s - s₀)) * gagliardoEnergy p s K u ^ (1 / p) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpow_fin
  have hfin1 : gagliardoEnergy 1 s₀ K u ≠ ⊤ := ne_top_of_le_ne_top hrhs_fin hle
  refine ⟨hfin1, ?_⟩
  have hcoeff_nn : 0 ≤ C * (volume : Measure E).real K ^ ((p - 1) / p) *
      Metric.diam K ^ (s - s₀) :=
    mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg measureReal_nonneg _))
      (Real.rpow_nonneg diam_nonneg _)
  have htr := ENNReal.toReal_mono hrhs_fin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff_nn, ← ENNReal.toReal_rpow] at htr
  simpa [gagliardoSeminorm_def] using htr

/-- **Embedding `W^{s,p}(K) ↪ W^{s₀,1}(K)` on bounded measurable sets.**
If `1 ≤ Module.finrank ℝ E`, `1 ≤ p`, `s₀ < s`, and `K : Set E` is measurable and bounded, then
every `u ∈ W^{s,p}(K)` belongs to `W^{s₀,1}(K)`. -/
theorem memWsp_one_of_lt_order
    (hE : 1 ≤ Module.finrank ℝ E) {p s₀ s : ℝ} (hp : 1 ≤ p) (hs₀s : s₀ < s)
    {K : Set E} (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K)
    {u : E → ℝ} (hu : MemWsp p s K u) :
    MemWsp 1 s₀ K u := by
  have : IsFiniteMeasure ((volume : Measure E).restrict K) :=
    isFiniteMeasure_restrict.mpr hK_bdd.measure_lt_top.ne
  obtain ⟨_, _, hC⟩ := exists_gagliardoSeminorm_one_le_of_lt_order (E := E) hE hp hs₀s
  have hfin := (hC hK_meas hK_bdd hu.memLp.aestronglyMeasurable.aemeasurable
    hu.gagliardoEnergy_ne_top).1
  have hlp1 : MemLp u (ENNReal.ofReal 1) (volume.restrict K) := by
    rw [ENNReal.ofReal_one]
    exact hu.memLp.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)
  exact memWsp_iff _ _ _ _ |>.mpr ⟨hlp1, hfin⟩

end HolderOrderReduction

section SpaceTimeCylinder

/-- The Euclidean space-time cylinder `K × (0, T)` viewed inside `WithLp 2 (E × ℝ)`. -/
def spaceTimeCylinder {E : Type*} (K : Set E) (T : ℝ) : Set (WithLp 2 (E × ℝ)) :=
  WithLp.equiv 2 (E × ℝ) ⁻¹' (K ×ˢ Set.Ioo 0 T)

/-- Unfolding lemma for `MeasureTheory.spaceTimeCylinder`. -/
theorem spaceTimeCylinder_def {E : Type*} (K : Set E) (T : ℝ) :
    spaceTimeCylinder K T = WithLp.equiv 2 (E × ℝ) ⁻¹' (K ×ˢ Set.Ioo 0 T) := by
  rfl

/-- Membership in `MeasureTheory.spaceTimeCylinder` in terms of spatial and temporal coordinates. -/
@[simp, grind =]
theorem mem_spaceTimeCylinder {E : Type*} {K : Set E} {T : ℝ} {z : WithLp 2 (E × ℝ)} :
    z ∈ spaceTimeCylinder K T ↔ z.fst ∈ K ∧ z.snd ∈ Set.Ioo 0 T := by
  rfl

/-- `MeasureTheory.spaceTimeCylinder K T` is open whenever `K` is open. -/
theorem isOpen_spaceTimeCylinder {E : Type*} [SeminormedAddCommGroup E]
    {K : Set E} (hK : IsOpen K) (T : ℝ) :
    IsOpen (spaceTimeCylinder K T) :=
  (hK.prod isOpen_Ioo).preimage (WithLp.prod_continuous_ofLp 2 E ℝ)

/-- `MeasureTheory.spaceTimeCylinder K T` is measurable whenever `K` is measurable. -/
theorem measurableSet_spaceTimeCylinder {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E} (hK : MeasurableSet K) (T : ℝ) :
    MeasurableSet (spaceTimeCylinder K T) :=
  (hK.prod measurableSet_Ioo).preimage (WithLp.prod_continuous_ofLp 2 E ℝ).measurable

/-- `MeasureTheory.spaceTimeCylinder K T` is bounded whenever `K` is bounded. -/
theorem isBounded_spaceTimeCylinder {E : Type*} [SeminormedAddCommGroup E]
    {K : Set E} (hK : Bornology.IsBounded K) (T : ℝ) :
    Bornology.IsBounded (spaceTimeCylinder K T) :=
  (WithLp.prod_antilipschitzWith_ofLp 2 E ℝ).isBounded_preimage (hK.prod (isBounded_Ioo 0 T))

/-- Lebesgue volume of `MeasureTheory.spaceTimeCylinder K T` factors as the product of the spatial
volume of `K` and the length of `(0, T)`. -/
theorem volume_spaceTimeCylinder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : MeasurableSet K) (T : ℝ) :
    (volume : Measure (WithLp 2 (E × ℝ))) (spaceTimeCylinder K T) =
      (volume : Measure E) K * (volume : Measure ℝ) (Set.Ioo 0 T) := by
  rw [spaceTimeCylinder_def]
  change (volume : Measure (WithLp 2 (E × ℝ))) ((@WithLp.ofLp 2 (E × ℝ)) ⁻¹' (K ×ˢ Set.Ioo 0 T)) = _
  rw [(WithLp.volume_preserving_ofLp (U := E) (V := ℝ)).measure_preimage
    (hK.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]

/-- Dimension formula for the Euclidean space-time `WithLp 2 (E × ℝ)`. -/
theorem finrank_spaceTime {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :
    Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

end SpaceTimeCylinder

section SpaceTimeInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma setLIntegral_spaceTimeCylinder_eq {K : Set E} (_hK : MeasurableSet K) (T : ℝ)
    {F : WithLp 2 (E × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in spaceTimeCylinder K T, F z ∂volume =
      ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, F (WithLp.toLp 2 (x, t)) ∂volume ∂volume := by
  let e : WithLp 2 (E × ℝ) ≃ᵐ E × ℝ := (MeasurableEquiv.toLp 2 (E × ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E ℝ
  have h1 : ∫⁻ z in spaceTimeCylinder K T, F z ∂volume =
      ∫⁻ p in K ×ˢ Set.Ioo 0 T, F (WithLp.toLp 2 p) ∂volume :=
    he.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p ↦ F (WithLp.toLp 2 p)) (K ×ˢ Set.Ioo 0 T)
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod (fun p ↦ F (WithLp.toLp 2 p))
    (hF.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable).aemeasurable

private lemma exists_time_kernel_split_bound {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ {T : ℝ}, 0 < T → ∀ {g : ℝ → ℝ≥0∞}, Measurable g →
      ∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T,
        (∫⁻ τ in Set.Ioo (min t t') (max t t'), g τ ∂volume) *
          ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume ≤
        ENNReal.ofReal (C_t * T ^ (1 - s₀)) * ∫⁻ τ in Set.Ioo 0 T, g τ ∂volume := by
  let θ : ℝ := (1 + s₀) / 2
  let δ : ℝ := (1 - s₀) / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hvol1 : 0 < (volume : Measure ℝ).real (ball (0 : ℝ) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℝ) one_pos).ne' measure_ball_lt_top.ne
  let c₁ : ℝ := (volume : Measure ℝ).real (ball (0 : ℝ) 1) / δ
  have hc₁_pos : 0 < c₁ := div_pos hvol1 hδ0
  refine ⟨2 * c₁ ^ 2, by positivity, fun {T} hT {g} hg ↦ ?_⟩
  have h_tau_bound : ∀ τ ∈ Set.Ioo 0 T,
      ∫⁻ t in Set.Ioo 0 τ, ∫⁻ t' in Set.Ioo τ T, ‖t' - t‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume ≤
        ENNReal.ofReal (c₁ ^ 2 * T ^ (1 - s₀)) := by
    intro τ hτ
    have hexp_R : -(Module.finrank ℝ ℝ : ℝ) < -θ := by
      rw [Module.finrank_self]; dsimp [θ]; linarith
    have hsum_R : (Module.finrank ℝ ℝ : ℝ) + -θ = δ := by
      rw [Module.finrank_self]; dsimp [θ, δ]; ring
    have hball_eq : ∫⁻ u in closedBall τ T, ‖τ - u‖ₑ ^ (-θ) ∂volume =
        ENNReal.ofReal (c₁ * T ^ δ) := by
      rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow hexp_R hT.le τ, hsum_R,
        Module.finrank_self, Nat.cast_one, one_mul]
      congr 1; dsimp [c₁]; ring
    have hsub_left : Set.Ioo 0 τ ⊆ closedBall τ T := fun t ht ↦ by
      rw [mem_closedBall, Real.dist_eq, abs_of_neg (by linarith [ht.2])]
      linarith [ht.1, hτ.2]
    have hsub_right : Set.Ioo τ T ⊆ closedBall τ T := fun t' ht' ↦ by
      rw [mem_closedBall, Real.dist_eq, abs_of_pos (by linarith [ht'.1])]
      linarith [hτ.1, ht'.2]
    have hpt : ∀ t ∈ Set.Ioo 0 τ, ∀ t' ∈ Set.Ioo τ T,
        ‖t' - t‖ₑ ^ (-(1 + s₀)) ≤ ‖τ - t‖ₑ ^ (-θ) * ‖τ - t'‖ₑ ^ (-θ) := by
      intro t ht t' ht'
      have htt' : 0 < t' - t := by linarith [ht.2, ht'.1]
      have htτ : 0 < τ - t := by linarith [ht.2]
      have hτt' : 0 < t' - τ := by linarith [ht'.1]
      have hn1 : ‖t' - t‖ = t' - t := Real.norm_of_nonneg htt'.le
      have hn2 : ‖τ - t‖ = τ - t := Real.norm_of_nonneg htτ.le
      have hn3 : ‖τ - t'‖ = t' - τ := by rw [norm_sub_rev, Real.norm_of_nonneg hτt'.le]
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, hn1, hn2, hn3,
        ENNReal.ofReal_rpow_of_pos htt', ENNReal.ofReal_rpow_of_pos htτ,
        ENNReal.ofReal_rpow_of_pos hτt',
        ← ENNReal.ofReal_mul (Real.rpow_nonneg htτ.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show -(1 + s₀) = -θ + -θ by dsimp [θ]; ring, Real.rpow_add htt']
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos htτ (by linarith) (neg_nonpos.mpr hθ0.le))
        (Real.rpow_le_rpow_of_nonpos hτt' (by linarith) (neg_nonpos.mpr hθ0.le))
        (Real.rpow_nonneg htt'.le _) (Real.rpow_nonneg htτ.le _)
    have hm1 : Measurable (fun u : ℝ ↦ ‖τ - u‖ₑ ^ (-θ)) :=
      ((measurable_const.sub measurable_id).eNorm).pow_const _
    calc ∫⁻ t in Set.Ioo 0 τ, ∫⁻ t' in Set.Ioo τ T, ‖t' - t‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume
        ≤ ∫⁻ t in Set.Ioo 0 τ, ∫⁻ t' in Set.Ioo τ T,
            ‖τ - t‖ₑ ^ (-θ) * ‖τ - t'‖ₑ ^ (-θ) ∂volume ∂volume :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t' ht' ↦
              hpt t ht t' ht'))
      _ = (∫⁻ t in Set.Ioo 0 τ, ‖τ - t‖ₑ ^ (-θ) ∂volume) *
            (∫⁻ t' in Set.Ioo τ T, ‖τ - t'‖ₑ ^ (-θ) ∂volume) := by
          simp_rw [lintegral_const_mul _ hm1, lintegral_mul_const _ hm1]
      _ ≤ (∫⁻ t in closedBall τ T, ‖τ - t‖ₑ ^ (-θ) ∂volume) *
            (∫⁻ t' in closedBall τ T, ‖τ - t'‖ₑ ^ (-θ) ∂volume) :=
          mul_le_mul' (lintegral_mono_set hsub_left) (lintegral_mono_set hsub_right)
      _ = ENNReal.ofReal (c₁ ^ 2 * T ^ (1 - s₀)) := by
          rw [hball_eq, ← ENNReal.ofReal_mul (mul_nonneg hc₁_pos.le (Real.rpow_nonneg hT.le _))]
          congr 1
          have hmul_T : T ^ δ * T ^ δ = T ^ (1 - s₀) := by
            rw [← Real.rpow_add hT]; congr 1; dsimp [δ]; ring
          calc c₁ * T ^ δ * (c₁ * T ^ δ) = c₁ ^ 2 * (T ^ δ * T ^ δ) := by ring
            _ = c₁ ^ 2 * T ^ (1 - s₀) := by rw [hmul_T]
  let S₁ : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 < p.2 ∧ p.2 < p.1.2}
  let S₂ : Set ((ℝ × ℝ) × ℝ) := {p | p.1.2 < p.2 ∧ p.2 < p.1.1}
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_lt measurable_fst.fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd)
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.fst)
  let K_fun : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p ↦ g p.2 * ‖p.1.1 - p.1.2‖ₑ ^ (-(1 + s₀))
  have hK_meas : Measurable K_fun :=
    (hg.comp measurable_snd).mul
      (((measurable_fst.fst.sub measurable_fst.snd).eNorm).pow_const _)
  have hK₁_meas : Measurable (S₁.indicator K_fun) := hK_meas.indicator hS₁_meas
  have hK₂_meas : Measurable (S₂.indicator K_fun) := hK_meas.indicator hS₂_meas
  have h_inner_le : ∀ t ∈ Set.Ioo 0 T, ∀ t' ∈ Set.Ioo 0 T,
      (∫⁻ τ in Set.Ioo (min t t') (max t t'), g τ ∂volume) * ‖t - t'‖ₑ ^ (-(1 + s₀)) ≤
        ∫⁻ τ in Set.Ioo 0 T,
          (S₁.indicator K_fun ((t, t'), τ) + S₂.indicator K_fun ((t, t'), τ)) ∂volume := by
    intro t ht t' ht'
    rw [← lintegral_mul_const _ hg, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun τ ↦ ?_
    by_cases hτ_in : τ ∈ Set.Ioo (min t t') (max t t')
    · have hτ0T : τ ∈ Set.Ioo 0 T :=
        ⟨(lt_min ht.1 ht'.1).trans hτ_in.1, hτ_in.2.trans (max_lt ht.2 ht'.2)⟩
      rw [indicator_of_mem hτ_in, indicator_of_mem hτ0T]
      rcases le_total t t' with htt' | htt'
      · have hmem1 : ((t, t'), τ) ∈ S₁ := by
          simpa [S₁, min_eq_left htt', max_eq_right htt'] using hτ_in
        rw [indicator_of_mem hmem1]; exact le_self_add
      · have hmem2 : ((t, t'), τ) ∈ S₂ := by
          simpa [S₂, min_eq_right htt', max_eq_left htt'] using hτ_in
        rw [indicator_of_mem hmem2]; exact le_add_self
    · rw [indicator_of_notMem hτ_in]; exact zero_le
  have h_eval_S₁ :
      ∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T, ∫⁻ τ in Set.Ioo 0 T,
        S₁.indicator K_fun ((t, t'), τ) ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (c₁ ^ 2 * T ^ (1 - s₀)) * ∫⁻ τ in Set.Ioo 0 T, g τ ∂volume := by
    have hswap1 : ∀ t : ℝ,
        ∫⁻ t' in Set.Ioo 0 T, ∫⁻ τ in Set.Ioo 0 T,
          S₁.indicator K_fun ((t, t'), τ) ∂volume ∂volume =
        ∫⁻ τ in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T,
          S₁.indicator K_fun ((t, t'), τ) ∂volume ∂volume := fun t ↦ by
      refine lintegral_lintegral_swap (f := fun t' τ ↦ S₁.indicator K_fun ((t, t'), τ)) ?_
      exact (hK₁_meas.comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd)).aemeasurable
    have h_meas_2d : Measurable (fun p : ℝ × ℝ ↦
        ∫⁻ t' in Set.Ioo 0 T, S₁.indicator K_fun ((p.1, t'), p.2) ∂volume) :=
      (hK₁_meas.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
        measurable_fst.snd)).lintegral_prod_right'
    simp_rw [hswap1]
    rw [lintegral_lintegral_swap
      (f := fun t τ ↦ ∫⁻ t' in Set.Ioo 0 T, S₁.indicator K_fun ((t, t'), τ) ∂volume)
      h_meas_2d.aemeasurable, ← lintegral_const_mul _ hg]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_)
    have hm_ker : Measurable (fun p : ℝ × ℝ ↦ ‖p.2 - p.1‖ₑ ^ (-(1 + s₀))) :=
      ((measurable_snd.sub measurable_fst).eNorm).pow_const _
    have h_le_inner : ∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T,
          S₁.indicator K_fun ((t, t'), τ) ∂volume ∂volume ≤
        g τ * ∫⁻ t in Set.Ioo 0 τ, ∫⁻ t' in Set.Ioo τ T,
          ‖t' - t‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume := by
      rw [← lintegral_const_mul _ hm_ker.lintegral_prod_right',
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht0 : t ∈ Set.Ioo 0 τ
      · have htT : t ∈ Set.Ioo 0 T := ⟨ht0.1, ht0.2.trans hτ.2⟩
        have hm_t' : Measurable (fun t' : ℝ ↦ ‖t' - t‖ₑ ^ (-(1 + s₀))) :=
          ((measurable_id.sub measurable_const).eNorm).pow_const _
        rw [indicator_of_mem htT, indicator_of_mem ht0, ← lintegral_const_mul _ hm_t',
          ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun t' ↦ ?_
        by_cases ht'0 : t' ∈ Set.Ioo τ T
        · have ht'T : t' ∈ Set.Ioo 0 T := ⟨hτ.1.trans ht'0.1, ht'0.2⟩
          have hmem : ((t, t'), τ) ∈ S₁ := ⟨ht0.2, ht'0.1⟩
          rw [indicator_of_mem ht'T, indicator_of_mem ht'0, indicator_of_mem hmem]
          dsimp only [K_fun]
          rw [eNorm_sub_rev]
        · by_cases ht'T : t' ∈ Set.Ioo 0 T
          · have hnot : ((t, t'), τ) ∉ S₁ := fun hm ↦ ht'0 ⟨hm.2, ht'T.2⟩
            rw [indicator_of_mem ht'T, indicator_of_notMem ht'0, indicator_of_notMem hnot]
          · rw [indicator_of_notMem ht'T, indicator_of_notMem ht'0]
      · by_cases htT : t ∈ Set.Ioo 0 T
        · have h_ind_zero : ∀ t' : ℝ, S₁.indicator K_fun ((t, t'), τ) = 0 :=
            fun t' ↦ indicator_of_notMem (fun hm : ((t, t'), τ) ∈ S₁ ↦ ht0 ⟨htT.1, hm.1⟩) K_fun
          simp_rw [indicator_of_mem htT, indicator_of_notMem ht0, h_ind_zero, lintegral_zero]
          exact le_rfl
        · rw [indicator_of_notMem htT, indicator_of_notMem ht0]
    exact h_le_inner.trans ((mul_le_mul_right (h_tau_bound τ hτ) (g τ)).trans_eq (mul_comm _ _))
  have hS₂_eq_S₁ : ∀ t t' τ : ℝ, S₂.indicator K_fun ((t, t'), τ) =
      S₁.indicator K_fun ((t', t), τ) := fun t t' τ ↦ by
    by_cases hm : t' < τ ∧ τ < t
    · have hm1 : ((t, t'), τ) ∈ S₂ := hm
      have hm2 : ((t', t), τ) ∈ S₁ := hm
      rw [indicator_of_mem hm1, indicator_of_mem hm2]
      dsimp only [K_fun]
      rw [eNorm_sub_rev]
    · have hm1 : ((t, t'), τ) ∉ S₂ := hm
      have hm2 : ((t', t), τ) ∉ S₁ := hm
      rw [indicator_of_notMem hm1, indicator_of_notMem hm2]
  have hI₁_meas : Measurable (fun p : ℝ × ℝ ↦
      ∫⁻ τ in Set.Ioo 0 T, S₁.indicator K_fun (p, τ) ∂volume) :=
    hK₁_meas.lintegral_prod_right'
  have h_eval_S₂ :
      ∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T, ∫⁻ τ in Set.Ioo 0 T,
        S₂.indicator K_fun ((t, t'), τ) ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (c₁ ^ 2 * T ^ (1 - s₀)) * ∫⁻ τ in Set.Ioo 0 T, g τ ∂volume := by
    simp_rw [hS₂_eq_S₁]
    rw [lintegral_lintegral_swap
      (f := fun t t' ↦ ∫⁻ τ in Set.Ioo 0 T, S₁.indicator K_fun ((t', t), τ) ∂volume)
      (hI₁_meas.comp (measurable_snd.prodMk measurable_fst)).aemeasurable]
    exact h_eval_S₁
  calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T,
          (∫⁻ τ in Set.Ioo (min t t') (max t t'), g τ ∂volume) *
            ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume
      ≤ ∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T, ∫⁻ τ in Set.Ioo 0 T,
          (S₁.indicator K_fun ((t, t'), τ) + S₂.indicator K_fun ((t, t'), τ))
          ∂volume ∂volume ∂volume :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t' ht' ↦
            h_inner_le t ht t' ht'))
    _ = (∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T, ∫⁻ τ in Set.Ioo 0 T,
          S₁.indicator K_fun ((t, t'), τ) ∂volume ∂volume ∂volume) +
        (∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T, ∫⁻ τ in Set.Ioo 0 T,
          S₂.indicator K_fun ((t, t'), τ) ∂volume ∂volume ∂volume) := by
        have hadd1 : ∀ t t' : ℝ,
            ∫⁻ τ in Set.Ioo 0 T,
              (S₁.indicator K_fun ((t, t'), τ) + S₂.indicator K_fun ((t, t'), τ)) ∂volume =
              (∫⁻ τ in Set.Ioo 0 T, S₁.indicator K_fun ((t, t'), τ) ∂volume) +
                ∫⁻ τ in Set.Ioo 0 T, S₂.indicator K_fun ((t, t'), τ) ∂volume :=
          fun t t' ↦ lintegral_add_left (hK₁_meas.comp (measurable_const.prodMk measurable_id)) _
        simp_rw [hadd1]
        have hadd2 : ∀ t : ℝ,
            ∫⁻ t' in Set.Ioo 0 T,
              ((∫⁻ τ in Set.Ioo 0 T, S₁.indicator K_fun ((t, t'), τ) ∂volume) +
                ∫⁻ τ in Set.Ioo 0 T, S₂.indicator K_fun ((t, t'), τ) ∂volume) ∂volume =
              (∫⁻ t' in Set.Ioo 0 T, ∫⁻ τ in Set.Ioo 0 T,
                S₁.indicator K_fun ((t, t'), τ) ∂volume ∂volume) +
              (∫⁻ t' in Set.Ioo 0 T, ∫⁻ τ in Set.Ioo 0 T,
                S₂.indicator K_fun ((t, t'), τ) ∂volume ∂volume) :=
          fun t ↦ lintegral_add_left (hI₁_meas.comp (measurable_const.prodMk measurable_id)) _
        simp_rw [hadd2]
        exact lintegral_add_left hI₁_meas.lintegral_prod_right' _
    _ ≤ ENNReal.ofReal (c₁ ^ 2 * T ^ (1 - s₀)) * ∫⁻ τ in Set.Ioo 0 T, g τ ∂volume +
          ENNReal.ofReal (c₁ ^ 2 * T ^ (1 - s₀)) * ∫⁻ τ in Set.Ioo 0 T, g τ ∂volume :=
        add_le_add h_eval_S₁ h_eval_S₂
    _ = ENNReal.ofReal (2 * c₁ ^ 2 * T ^ (1 - s₀)) * ∫⁻ τ in Set.Ioo 0 T, g τ ∂volume := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

private lemma spaceTimeCylinder_energy_split
    (hE : 1 ≤ Module.finrank ℝ E) {s' s₀ : ℝ} (hs'0 : 0 < s') (hs's₀ : s' < s₀) (hs₀1 : s₀ < 1)
    {K : Set E} (hK_meas : MeasurableSet K) (T : ℝ)
    {f : WithLp 2 (E × ℝ) → ℝ} (hf_m : Measurable f) :
    gagliardoEnergy 1 s' (spaceTimeCylinder K T) f ≤
      (∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
          ‖x - x'‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - (s₀ - s'))) *
          ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume ∂volume ∂volume) +
      (∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
        (‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ ^ (1 : ℝ) /
          ‖x - x'‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 1 * s₀)) *
          ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ∂volume ∂volume ∂volume) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let N : ℝ := (Module.finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) + 1 * s'
  have hN_eq : N = n + 1 + s' := by
    dsimp only [N, n]; rw [finrank_spaceTime, Nat.cast_add, Nat.cast_one, one_mul]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hE
  have hα₁_pos : 0 < n - (s₀ - s') := by linarith
  have hβ₁_pos : 0 < 1 + s₀ := by linarith
  have hα₂_pos : 0 < n + s₀ := by linarith
  have hβ₂_pos : 0 < 1 - (s₀ - s') := by linarith
  have hf_prod_m : Measurable (fun p : E × ℝ ↦ f (WithLp.toLp 2 p)) :=
    hf_m.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable
  have h_energy_eq : gagliardoEnergy 1 s' (spaceTimeCylinder K T) f =
      ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x', t'))‖ₑ /
          ‖WithLp.toLp 2 (x, t) - WithLp.toLp 2 (x', t')‖ₑ ^ N ∂volume ∂volume ∂volume ∂volume := by
    have h_ker_m : Measurable (fun q : WithLp 2 (E × ℝ) × WithLp 2 (E × ℝ) ↦
        ‖f q.1 - f q.2‖ₑ ^ (1 : ℝ) / ‖q.1 - q.2‖ₑ ^ N) :=
      ((((hf_m.comp measurable_fst).sub (hf_m.comp measurable_snd)).eNorm).pow_const _).div
        (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
    rw [gagliardoEnergy_def]
    change ∫⁻ z in spaceTimeCylinder K T,
        (∫⁻ z' in spaceTimeCylinder K T, ‖f z - f z'‖ₑ ^ (1 : ℝ) / ‖z - z'‖ₑ ^ N ∂volume)
          ∂volume = _
    rw [setLIntegral_spaceTimeCylinder_eq hK_meas T h_ker_m.lintegral_prod_right']
    refine lintegral_congr fun x ↦ lintegral_congr fun t ↦ ?_
    have hm_z' : Measurable (fun z' : WithLp 2 (E × ℝ) ↦
        ‖f (WithLp.toLp 2 (x, t)) - f z'‖ₑ ^ (1 : ℝ) /
          ‖WithLp.toLp 2 (x, t) - z'‖ₑ ^ N) :=
      (((measurable_const.sub hf_m).eNorm).pow_const _).div
        (((measurable_const.sub measurable_id).eNorm).pow_const _)
    rw [setLIntegral_spaceTimeCylinder_eq hK_meas T hm_z']
    exact lintegral_congr fun x' ↦ lintegral_congr fun t' ↦ by rw [ENNReal.rpow_one]
  rw [h_energy_eq]
  have hK₁_m : Measurable (fun q : ((E × ℝ) × E) × ℝ ↦
      ‖f (WithLp.toLp 2 (q.1.1.1, q.1.1.2)) - f (WithLp.toLp 2 (q.1.1.1, q.2))‖ₑ *
        ‖q.1.1.1 - q.1.2‖ₑ ^ (-(n - (s₀ - s'))) * ‖q.1.1.2 - q.2‖ₑ ^ (-(1 + s₀))) := by
    have hm1 : Measurable (fun q : ((E × ℝ) × E) × ℝ ↦
        f (WithLp.toLp 2 (q.1.1.1, q.1.1.2)) - f (WithLp.toLp 2 (q.1.1.1, q.2))) :=
      (hf_prod_m.comp measurable_fst.fst).sub
        (hf_prod_m.comp (measurable_fst.fst.fst.prodMk measurable_snd))
    exact ((hm1.eNorm.mul
      (((measurable_fst.fst.fst.sub measurable_fst.snd).eNorm).pow_const _)).mul
      (((measurable_fst.fst.snd.sub measurable_snd).eNorm).pow_const _))
  have hm1_xt : Measurable (fun p : E × ℝ ↦
      ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
        ‖f (WithLp.toLp 2 (p.1, p.2)) - f (WithLp.toLp 2 (p.1, t'))‖ₑ *
          ‖p.1 - x'‖ₑ ^ (-(n - (s₀ - s'))) * ‖p.2 - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume) :=
    hK₁_m.lintegral_prod_right'.lintegral_prod_right'
  have h_pt_bound : ∀ x t,
      ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x', t'))‖ₑ /
          ‖WithLp.toLp 2 (x, t) - WithLp.toLp 2 (x', t')‖ₑ ^ N ∂volume ∂volume ≤
      (∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
          ‖x - x'‖ₑ ^ (-(n - (s₀ - s'))) * ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume) +
      (∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
        (‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ ^ (1 : ℝ) /
          ‖x - x'‖ₑ ^ (n + 1 * s₀)) * ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ∂volume) := by
    intro x t
    have hm_x't' : Measurable (fun q : E × ℝ ↦
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, q.2))‖ₑ *
          ‖x - q.1‖ₑ ^ (-(n - (s₀ - s'))) * ‖t - q.2‖ₑ ^ (-(1 + s₀))) :=
      ((((measurable_const.sub (hf_prod_m.comp
        (measurable_const.prodMk measurable_snd))).eNorm).mul
        (((measurable_const.sub measurable_fst).eNorm).pow_const _)).mul
        (((measurable_const.sub measurable_snd).eNorm).pow_const _))
    rw [← lintegral_add_left hm_x't'.lintegral_prod_right']
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with x' hx'
    have hm_t' : Measurable (fun t' : ℝ ↦
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
          ‖x - x'‖ₑ ^ (-(n - (s₀ - s'))) * ‖t - t'‖ₑ ^ (-(1 + s₀))) :=
      ((((measurable_const.sub (hf_prod_m.comp
        (measurable_const.prodMk measurable_id))).eNorm).mul measurable_const).mul
        (((measurable_const.sub measurable_id).eNorm).pow_const _))
    rw [← lintegral_add_left hm_t']
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with t' ht'
    have hxx' : 0 < ‖x - x'‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hx' (mem_singleton_iff.mpr h.symm)))
    have htt' : 0 < ‖t - t'‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ ht' (mem_singleton_iff.mpr h.symm)))
    let z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t) - WithLp.toLp 2 (x', t')
    have hz_fst : ‖x - x'‖ ≤ ‖z‖ := by simpa [z] using WithLp.norm_fst_le E z
    have hz_snd : ‖t - t'‖ ≤ ‖z‖ := by simpa [z] using WithLp.norm_snd_le E z
    have hz_pos : 0 < ‖z‖ := hxx'.trans_le hz_fst
    have htri : ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x', t'))‖ₑ ≤
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ +
          ‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ := by
      simpa [sub_add_sub_cancel] using
        eNorm_add_le (f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t')))
          (f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t')))
    have hker1 : ENNReal.ofReal (‖z‖ ^ (-N)) ≤
        ‖x - x'‖ₑ ^ (-(n - (s₀ - s'))) * ‖t - t'‖ₑ ^ (-(1 + s₀)) := by
      rw [← ofReal_norm (x - x'), ← ofReal_norm (t - t'),
        ENNReal.ofReal_rpow_of_pos hxx', ENNReal.ofReal_rpow_of_pos htt',
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hxx'.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show -N = -(n - (s₀ - s')) + -(1 + s₀) by rw [hN_eq]; ring, Real.rpow_add hz_pos]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hxx' hz_fst (neg_nonpos.mpr hα₁_pos.le))
        (Real.rpow_le_rpow_of_nonpos htt' hz_snd (neg_nonpos.mpr hβ₁_pos.le))
        (Real.rpow_nonneg hz_pos.le _) (Real.rpow_nonneg hxx'.le _)
    have hker2 : ENNReal.ofReal (‖z‖ ^ (-N)) ≤
        ENNReal.ofReal (‖x - x'‖ ^ (-(n + 1 * s₀))) * ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) := by
      have ht't : 0 < ‖t' - t‖ := by rwa [norm_sub_rev]
      rw [← ofReal_norm (t' - t), ENNReal.ofReal_rpow_of_pos ht't,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hxx'.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show -N = -(n + 1 * s₀) + -(1 - (s₀ - s')) by rw [hN_eq]; ring,
        Real.rpow_add hz_pos, norm_sub_rev t' t]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hxx' hz_fst
          (neg_nonpos.mpr (by rw [one_mul]; exact hα₂_pos.le)))
        (Real.rpow_le_rpow_of_nonpos htt' hz_snd (neg_nonpos.mpr hβ₂_pos.le))
        (Real.rpow_nonneg hz_pos.le _) (Real.rpow_nonneg hxx'.le _)
    change _ / ‖z‖ₑ ^ N ≤ _
    rw [div_enorm_rpow_eq_mul_ofReal_neg _ hz_pos]
    refine (mul_le_mul_left htri _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]; exact mul_le_mul_right hker1 _
    · rw [ENNReal.rpow_one, div_enorm_rpow_eq_mul_ofReal_neg _ hxx', mul_assoc]
      exact mul_le_mul_right hker2 _
  calc ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
          ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x', t'))‖ₑ /
            ‖WithLp.toLp 2 (x, t) - WithLp.toLp 2 (x', t')‖ₑ ^ N ∂volume ∂volume ∂volume ∂volume
      ≤ ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T,
          ((∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
              ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
                ‖x - x'‖ₑ ^ (-(n - (s₀ - s'))) * ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume) +
            (∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
              (‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ ^ (1 : ℝ) /
                ‖x - x'‖ₑ ^ (n + 1 * s₀)) * ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ∂volume))
          ∂volume ∂volume :=
        lintegral_mono fun x ↦ lintegral_mono fun t ↦ h_pt_bound x t
    _ = _ := by
        have hadd_t : ∀ x : E,
            ∫⁻ t in Set.Ioo 0 T,
              ((∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
                  ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
                    ‖x - x'‖ₑ ^ (-(n - (s₀ - s'))) * ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume) +
                (∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
                  (‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ ^ (1 : ℝ) /
                    ‖x - x'‖ₑ ^ (n + 1 * s₀)) *
                    ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ∂volume)) ∂volume =
            (∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
              ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
                ‖x - x'‖ₑ ^ (-(n - (s₀ - s'))) *
                ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume ∂volume) +
            (∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
              (‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ ^ (1 : ℝ) /
                ‖x - x'‖ₑ ^ (n + 1 * s₀)) *
                ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ∂volume ∂volume) :=
          fun x ↦ lintegral_add_left (hm1_xt.comp (measurable_const.prodMk measurable_id)) _
        simp_rw [hadd_t]
        exact lintegral_add_left hm1_xt.lintegral_prod_right' _

private lemma spaceTimeCylinder_term1_le
    (hE : 1 ≤ Module.finrank ℝ E) {s' s₀ : ℝ} (hs'0 : 0 < s') (hs's₀ : s' < s₀) (hs₀1 : s₀ < 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {K : Set E}, MeasurableSet K → Bornology.IsBounded K →
      ∀ {T : ℝ}, 0 < T → ∀ {f dt_f : WithLp 2 (E × ℝ) → ℝ}, Measurable f → Measurable dt_f →
        IntegrableOn dt_f (spaceTimeCylinder K T) volume →
        (∀ᵐ x ∂volume.restrict K, ∀ t ∈ Set.Ioo 0 T, ∀ t' ∈ Set.Ioo 0 T, t ≤ t' →
          |f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x, t))| ≤
            ∫ τ in Set.Ioo t t', |dt_f (WithLp.toLp 2 (x, τ))|) →
        ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
          ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
            ‖x - x'‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - (s₀ - s'))) *
            ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume ∂volume ∂volume ≤
          ENNReal.ofReal (C₁ * T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') *
            ∫ z in spaceTimeCylinder K T, |dt_f z|) := by
  obtain ⟨C_sp, hC_sp_pos, hC_sp⟩ :=
    exists_setLIntegral_enorm_sub_rpow_le_diam (E := E) hE (sub_pos.mpr hs's₀)
  obtain ⟨C_t, hC_t_pos, hC_t⟩ := exists_time_kernel_split_bound (hs'0.trans hs's₀) hs₀1
  refine ⟨C_sp * C_t, mul_pos hC_sp_pos hC_t_pos,
    fun {K} hK_meas hK_bdd {T} hT {f dt_f} hf_m hdt_m hdt_int hftc ↦ ?_⟩
  have hf_prod_m : Measurable (fun p : E × ℝ ↦ f (WithLp.toLp 2 p)) :=
    hf_m.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable
  have hdt_prod_m : Measurable (fun p : E × ℝ ↦ dt_f (WithLp.toLp 2 p)) :=
    hdt_m.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable
  have hdt_abs_int : IntegrableOn (fun z ↦ |dt_f z|) (spaceTimeCylinder K T) volume := by
    change Integrable (fun z ↦ |dt_f z|) (volume.restrict (spaceTimeCylinder K T))
    simpa only [Real.norm_eq_abs] using hdt_int.norm
  have hdt_prod_int : Integrable (fun p : E × ℝ ↦ |dt_f (WithLp.toLp 2 p)|)
      ((volume.restrict K).prod (volume.restrict (Set.Ioo 0 T))) := by
    let e : WithLp 2 (E × ℝ) ≃ᵐ E × ℝ := (MeasurableEquiv.toLp 2 (E × ℝ)).symm
    have he : MeasurePreserving e volume volume :=
      WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E ℝ
    have hpre : e ⁻¹' (K ×ˢ Set.Ioo 0 T) = spaceTimeCylinder K T := rfl
    have h2 : IntegrableOn (fun p : E × ℝ ↦ |dt_f (WithLp.toLp 2 p)|) (K ×ˢ Set.Ioo 0 T) volume :=
      (he.integrableOn_comp_preimage e.measurableEmbedding).mp
        (by rw [hpre]; exact hdt_abs_int)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  have h_x_bound : ∀ᵐ x ∂volume.restrict K,
      ∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
          ‖x - x'‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - (s₀ - s'))) *
          ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (C_sp * C_t * T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s')) *
        ∫⁻ τ in Set.Ioo 0 T, ‖dt_f (WithLp.toLp 2 (x, τ))‖ₑ ∂volume := by
    filter_upwards [ae_restrict_mem hK_meas, hftc, hdt_prod_int.prod_right_ae] with
      x hx hftc_x hdt_x
    have hswap_x : ∀ t : ℝ,
        ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
          ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
            ‖x - x'‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - (s₀ - s'))) *
            ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume =
          (∫⁻ x' in K, ‖x - x'‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - (s₀ - s'))) ∂volume) *
            ∫⁻ t' in Set.Ioo 0 T,
              ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
                ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume := by
      intro t
      have hm_x' : Measurable (fun x' : E ↦
          ‖x - x'‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - (s₀ - s')))) :=
        ((measurable_const.sub measurable_id).eNorm).pow_const _
      have hm_t' : Measurable (fun t' : ℝ ↦
          ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
            ‖t - t'‖ₑ ^ (-(1 + s₀))) :=
        (((measurable_const.sub (hf_prod_m.comp
          (measurable_const.prodMk measurable_id))).eNorm).mul
          (((measurable_const.sub measurable_id).eNorm).pow_const _))
      have h_eq : ∀ x' t',
          ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
            ‖x - x'‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - (s₀ - s'))) *
            ‖t - t'‖ₑ ^ (-(1 + s₀)) =
          ‖x - x'‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - (s₀ - s'))) *
            (‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
              ‖t - t'‖ₑ ^ (-(1 + s₀))) := fun _ _ ↦ by ring
      simp_rw [h_eq, lintegral_const_mul _ hm_t', lintegral_mul_const _ hm_x']
    simp_rw [hswap_x]
    have hm_inner_t : Measurable (fun t : ℝ ↦
        ∫⁻ t' in Set.Ioo 0 T,
          ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
            ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume) := by
      have hm2d : Measurable (fun p : ℝ × ℝ ↦
          ‖f (WithLp.toLp 2 (x, p.1)) - f (WithLp.toLp 2 (x, p.2))‖ₑ *
            ‖p.1 - p.2‖ₑ ^ (-(1 + s₀))) :=
        ((((hf_prod_m.comp (measurable_const.prodMk measurable_fst)).sub
          (hf_prod_m.comp (measurable_const.prodMk measurable_snd))).eNorm).mul
          (((measurable_fst.sub measurable_snd).eNorm).pow_const _))
      exact hm2d.lintegral_prod_right'
    rw [lintegral_const_mul _ hm_inner_t]
    have h_ftc_enorm : ∀ t ∈ Set.Ioo 0 T, ∀ t' ∈ Set.Ioo 0 T,
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ ≤
          ∫⁻ τ in Set.Ioo (min t t') (max t t'),
            ‖dt_f (WithLp.toLp 2 (x, τ))‖ₑ ∂volume := by
      intro t ht t' ht'
      have hsub : Set.Ioo (min t t') (max t t') ⊆ Set.Ioo 0 T :=
        fun τ hτ ↦ ⟨(lt_min ht.1 ht'.1).trans hτ.1, hτ.2.trans (max_lt ht.2 ht'.2)⟩
      have hint_sub : IntegrableOn (fun τ ↦ |dt_f (WithLp.toLp 2 (x, τ))|)
          (Set.Ioo (min t t') (max t t')) volume :=
        IntegrableOn.mono_set hdt_x hsub
      have hle_real : |f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))| ≤
          ∫ τ in Set.Ioo (min t t') (max t t'), |dt_f (WithLp.toLp 2 (x, τ))| := by
        rcases le_total t t' with htt' | htt'
        · rw [min_eq_left htt', max_eq_right htt', abs_sub_comm]
          exact hftc_x t ht t' ht' htt'
        · rw [min_eq_right htt', max_eq_left htt']
          exact hftc_x t' ht' t ht htt'
      rw [Real.eNorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun τ ↦ (Real.eNorm_eq_ofReal_abs _).symm
    have h_osc_t : ∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T,
          ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
            ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume ≤
        ENNReal.ofReal (C_t * T ^ (1 - s₀)) *
          ∫⁻ τ in Set.Ioo 0 T, ‖dt_f (WithLp.toLp 2 (x, τ))‖ₑ ∂volume :=
      (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t' ht' ↦
          mul_le_mul_left (h_ftc_enorm t ht t' ht') _))).trans
        (hC_t hT ((hdt_prod_m.comp (measurable_const.prodMk measurable_id)).eNorm))
    refine (mul_le_mul' (hC_sp hK_bdd x hx) h_osc_t).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul
      (mul_nonneg hC_sp_pos.le (Real.rpow_nonneg diam_nonneg _))]
    congr 2; ring
  have hdt_int_eq : ∫⁻ x in K, ∫⁻ τ in Set.Ioo 0 T,
        ‖dt_f (WithLp.toLp 2 (x, τ))‖ₑ ∂volume ∂volume =
      ENNReal.ofReal (∫ z in spaceTimeCylinder K T, |dt_f z|) := by
    rw [← setLIntegral_spaceTimeCylinder_eq hK_meas T hdt_m.eNorm,
      ofReal_integral_eq_lintegral_ofReal hdt_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun z ↦ Real.eNorm_eq_ofReal_abs _
  calc ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
          ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (x, t'))‖ₑ *
            ‖x - x'‖ₑ ^ (-((Module.finrank ℝ E : ℝ) - (s₀ - s'))) *
            ‖t - t'‖ₑ ^ (-(1 + s₀)) ∂volume ∂volume ∂volume ∂volume
      ≤ ∫⁻ x in K, ENNReal.ofReal (C_sp * C_t * T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s')) *
          ∫⁻ τ in Set.Ioo 0 T, ‖dt_f (WithLp.toLp 2 (x, τ))‖ₑ ∂volume ∂volume :=
        lintegral_mono_ae h_x_bound
    _ = ENNReal.ofReal (C_sp * C_t * T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s')) *
          ∫⁻ x in K, ∫⁻ τ in Set.Ioo 0 T, ‖dt_f (WithLp.toLp 2 (x, τ))‖ₑ ∂volume ∂volume :=
        lintegral_const_mul _ hdt_prod_m.eNorm.lintegral_prod_right'
    _ = ENNReal.ofReal (C_sp * C_t * T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') *
          ∫ z in spaceTimeCylinder K T, |dt_f z|) := by
        rw [hdt_int_eq, ← ENNReal.ofReal_mul (by positivity)]

private lemma spaceTimeCylinder_term2_le {s' s₀ : ℝ} (hs's₀ : s' < s₀) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {K : Set E}, MeasurableSet K →
      ∀ {T : ℝ}, 0 < T → ∀ {f : WithLp 2 (E × ℝ) → ℝ}, Measurable f →
        IntegrableOn
          (fun t ↦ gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))))
          (Set.Ioo 0 T) volume →
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          gagliardoEnergy 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))) ≠ ⊤) →
        ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
          (‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ ^ (1 : ℝ) /
            ‖x - x'‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 1 * s₀)) *
            ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ∂volume ∂volume ∂volume ≤
          ENNReal.ofReal (C₂ * T ^ (s₀ - s') *
            ∫ t in Set.Ioo 0 T, gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t)))) := by
  have hδ : 0 < s₀ - s' := sub_pos.mpr hs's₀
  obtain ⟨C_1d, hC_1d_pos, hC_1d⟩ :=
    exists_setLIntegral_enorm_sub_rpow_le_diam (E := ℝ) (by simp) hδ
  refine ⟨C_1d, hC_1d_pos, fun {K} _hK_meas {T} hT {f} hf_m hsp_int hsp_fin ↦ ?_⟩
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hf_prod_m : Measurable (fun p : E × ℝ ↦ f (WithLp.toLp 2 p)) :=
    hf_m.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable
  let sp_slice : E × ℝ → ℝ≥0∞ := fun p ↦
    ∫⁻ x' in K,
      ‖f (WithLp.toLp 2 (p.1, p.2)) - f (WithLp.toLp 2 (x', p.2))‖ₑ ^ (1 : ℝ) /
        ‖p.1 - x'‖ₑ ^ (n + 1 * s₀) ∂volume
  have hswap_inner : ∀ x t,
      ∫⁻ x' in K, ∫⁻ t' in Set.Ioo 0 T,
        (‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ ^ (1 : ℝ) /
          ‖x - x'‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 1 * s₀)) *
          ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ∂volume =
      ∫⁻ t' in Set.Ioo 0 T, sp_slice (x, t') * ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume := by
    intro x t
    have hm_xt2 : Measurable (fun p : E × ℝ ↦
        (‖f (WithLp.toLp 2 (x, p.2)) - f (WithLp.toLp 2 (p.1, p.2))‖ₑ ^ (1 : ℝ) /
          ‖x - p.1‖ₑ ^ (n + 1 * s₀)) * ‖p.2 - t‖ₑ ^ (-(1 - (s₀ - s')))) :=
      (((((hf_prod_m.comp (measurable_const.prodMk measurable_snd)).sub hf_prod_m).eNorm.pow_const
        _).div (((measurable_const.sub measurable_fst).eNorm).pow_const _)).mul
        (((measurable_snd.sub measurable_const).eNorm).pow_const _))
    rw [lintegral_lintegral_swap
      (f := fun x' t' ↦
        (‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ ^ (1 : ℝ) /
          ‖x - x'‖ₑ ^ (n + 1 * s₀)) * ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))))
      hm_xt2.aemeasurable]
    refine lintegral_congr fun t' ↦ ?_
    have hm_sp : Measurable (fun x' : E ↦
        ‖f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x', t'))‖ₑ ^ (1 : ℝ) /
          ‖x - x'‖ₑ ^ (n + 1 * s₀)) :=
      ((((measurable_const.sub (hf_prod_m.comp
        (measurable_id.prodMk measurable_const))).eNorm).pow_const _).div
        (((measurable_const.sub measurable_id).eNorm).pow_const _))
    exact lintegral_mul_const _ hm_sp
  simp_rw [hswap_inner]
  have hsp_slice_m : Measurable sp_slice := by
    have hm3 : Measurable (fun q : (E × ℝ) × E ↦
        ‖f (WithLp.toLp 2 (q.1.1, q.1.2)) - f (WithLp.toLp 2 (q.2, q.1.2))‖ₑ ^ (1 : ℝ) /
          ‖q.1.1 - q.2‖ₑ ^ (n + 1 * s₀)) :=
      ((((hf_prod_m.comp measurable_fst).sub
        (hf_prod_m.comp (measurable_snd.prodMk measurable_fst.snd))).eNorm).pow_const _).div
        (((measurable_fst.fst.sub measurable_snd).eNorm).pow_const _)
    exact hm3.lintegral_prod_right'
  have hswap_t : ∀ x : E,
      ∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T,
        sp_slice (x, t') * ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ∂volume =
      ∫⁻ t' in Set.Ioo 0 T, sp_slice (x, t') *
        (∫⁻ t in Set.Ioo 0 T, ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume) ∂volume := by
    intro x
    have hm_xt : Measurable (fun q : ℝ × ℝ ↦
        sp_slice (x, q.2) * ‖q.2 - q.1‖ₑ ^ (-(1 - (s₀ - s')))) :=
      (hsp_slice_m.comp (measurable_const.prodMk measurable_snd)).mul
        (((measurable_snd.sub measurable_fst).eNorm).pow_const _)
    rw [lintegral_lintegral_swap
      (f := fun t t' ↦ sp_slice (x, t') * ‖t' - t‖ₑ ^ (-(1 - (s₀ - s')))) hm_xt.aemeasurable]
    exact lintegral_congr fun t' ↦
      lintegral_const_mul _ (((measurable_const.sub measurable_id).eNorm).pow_const _)
  change ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, ∫⁻ t' in Set.Ioo 0 T,
      sp_slice (x, t') * ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ∂volume ∂volume ≤ _
  simp_rw [hswap_t]
  have hm_t'_int : Measurable (fun t' : ℝ ↦
      ∫⁻ t in Set.Ioo 0 T, ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume) :=
    (((measurable_fst.sub measurable_snd).eNorm).pow_const _).lintegral_prod_right'
  rw [lintegral_lintegral_swap
    (f := fun x t' ↦ sp_slice (x, t') *
      ∫⁻ t in Set.Ioo 0 T, ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume)
    (hsp_slice_m.mul (hm_t'_int.comp measurable_snd)).aemeasurable]
  have hdiam_Ioo : Metric.diam (Set.Ioo 0 T) ≤ T :=
    Metric.diam_le_of_forall_dist_le hT.le fun a ha b hb ↦ by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have h_t'_bound : ∀ᵐ t' ∂volume.restrict (Set.Ioo 0 T),
      ∫⁻ x in K, sp_slice (x, t') *
        (∫⁻ t in Set.Ioo 0 T, ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume) ∂volume ≤
      ENNReal.ofReal (C_1d * T ^ (s₀ - s')) *
        ENNReal.ofReal (gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t')))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsp_fin] with t' ht' hfin_t'
    have hm_sp_x : Measurable (fun x : E ↦ sp_slice (x, t')) :=
      hsp_slice_m.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const (f := fun x ↦ sp_slice (x, t')) _ hm_sp_x, mul_comm]
    have h1d_le : ∫⁻ t in Set.Ioo 0 T, ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume ≤
        ENNReal.ofReal (C_1d * T ^ (s₀ - s')) := by
      have h1 := hC_1d (isBounded_Ioo 0 T) t' ht'
      rw [Module.finrank_self, Nat.cast_one] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow diam_nonneg hdiam_Ioo hδ.le) hC_1d_pos.le))
    have hsp_eq : ∫⁻ x in K, sp_slice (x, t') ∂volume =
        ENNReal.ofReal (gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t')))) := by
      have hgag : ∫⁻ x in K, sp_slice (x, t') ∂volume =
          gagliardoEnergy 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t'))) := by
        rw [gagliardoEnergy_def]
      rw [hgag, gagliardoSeminorm_def, div_one, Real.rpow_one, ENNReal.ofReal_toReal hfin_t']
    rw [hsp_eq]
    exact mul_le_mul_left h1d_le _
  calc ∫⁻ t' in Set.Ioo 0 T, ∫⁻ x in K, sp_slice (x, t') *
          (∫⁻ t in Set.Ioo 0 T, ‖t' - t‖ₑ ^ (-(1 - (s₀ - s'))) ∂volume) ∂volume ∂volume
      ≤ ∫⁻ t' in Set.Ioo 0 T, ENNReal.ofReal (C_1d * T ^ (s₀ - s')) *
          ENNReal.ofReal (gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t')))) ∂volume :=
        lintegral_mono_ae h_t'_bound
    _ = ENNReal.ofReal (C_1d * T ^ (s₀ - s')) *
          ∫⁻ t' in Set.Ioo 0 T,
            ENNReal.ofReal
              (gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t')))) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (C_1d * T ^ (s₀ - s') *
          ∫ t in Set.Ioo 0 T, gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t)))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hsp_int
          (ae_of_all _ fun _ ↦ gagliardoSeminorm_nonneg _ _ _ _),
          ← ENNReal.ofReal_mul (mul_nonneg hC_1d_pos.le (Real.rpow_nonneg hT.le _))]

/-- **Anisotropic space-time `W^{s',1}(K_T)` interpolation (slicewise integral form).**
Assume `1 ≤ Module.finrank ℝ E` and `0 < s' < s₀ < 1`. There exists `C > 0` depending only on
`E`, `s'`, and `s₀` such that for every measurable bounded set `K : Set E`, every `T > 0`, and
every measurable pair `f, dt_f : WithLp 2 (E × ℝ) → ℝ` satisfying:
  * `IntegrableOn dt_f (spaceTimeCylinder K T) volume`,
  * `IntegrableOn (fun t ↦ gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))))
    (Set.Ioo 0 T) volume` with a.e. finite spatial Gagliardo energy, and
  * the slicewise fundamental-theorem-of-calculus bound
    `|f(x, t') - f(x, t)| ≤ ∫ τ in Set.Ioo t t', |dt_f(x, τ)|` for a.e. `x ∈ K` and all
    `0 < t ≤ t' < T`,
the space-time Gagliardo energy `gagliardoEnergy 1 s' (spaceTimeCylinder K T) f` is finite and
`gagliardoSeminorm 1 s' (spaceTimeCylinder K T) f ≤
  C * (T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') * (∫ z in spaceTimeCylinder K T, |dt_f z|) +
    T ^ (s₀ - s') *
      ∫ t in Set.Ioo 0 T, gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))))`. -/
theorem exists_gagliardoSeminorm_spaceTimeCylinder_le
    (hE : 1 ≤ Module.finrank ℝ E) {s' s₀ : ℝ} (hs'0 : 0 < s') (hs's₀ : s' < s₀) (hs₀1 : s₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set E}, MeasurableSet K → Bornology.IsBounded K →
      ∀ {T : ℝ}, 0 < T → ∀ {f dt_f : WithLp 2 (E × ℝ) → ℝ}, Measurable f → Measurable dt_f →
        IntegrableOn dt_f (spaceTimeCylinder K T) volume →
        IntegrableOn
          (fun t ↦ gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))))
          (Set.Ioo 0 T) volume →
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          gagliardoEnergy 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))) ≠ ⊤) →
        (∀ᵐ x ∂volume.restrict K, ∀ t ∈ Set.Ioo 0 T, ∀ t' ∈ Set.Ioo 0 T, t ≤ t' →
          |f (WithLp.toLp 2 (x, t')) - f (WithLp.toLp 2 (x, t))| ≤
            ∫ τ in Set.Ioo t t', |dt_f (WithLp.toLp 2 (x, τ))|) →
        gagliardoEnergy 1 s' (spaceTimeCylinder K T) f ≠ ⊤ ∧
          gagliardoSeminorm 1 s' (spaceTimeCylinder K T) f ≤
            C * (T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') *
                (∫ z in spaceTimeCylinder K T, |dt_f z|) +
              T ^ (s₀ - s') *
                ∫ t in Set.Ioo 0 T,
                  gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t)))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := spaceTimeCylinder_term1_le (E := E) hE hs'0 hs's₀ hs₀1
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := spaceTimeCylinder_term2_le (E := E) hs's₀
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁_pos
  refine ⟨C, hC_pos, fun {K} hK_meas hK_bdd {T} hT {f dt_f} hf_m hdt_m
      hdt_int hsp_int hsp_fin hftc ↦ ?_⟩
  have hsplit := spaceTimeCylinder_energy_split hE hs'0 hs's₀ hs₀1 hK_meas T hf_m
  have h1 := hC₁ hK_meas hK_bdd hT hf_m hdt_m hdt_int hftc
  have h2 := hC₂ hK_meas hT hf_m hsp_int hsp_fin
  have hdt_nn : 0 ≤ ∫ z in spaceTimeCylinder K T, |dt_f z| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hsp_nn : 0 ≤ ∫ t in Set.Ioo 0 T,
      gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))) :=
    integral_nonneg fun _ ↦ gagliardoSeminorm_nonneg _ _ _ _
  have hA_nn : 0 ≤ T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') *
      ∫ z in spaceTimeCylinder K T, |dt_f z| :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg diam_nonneg _)) hdt_nn
  have hB_nn : 0 ≤ T ^ (s₀ - s') *
      ∫ t in Set.Ioo 0 T, gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))) :=
    mul_nonneg (Real.rpow_nonneg hT.le _) hsp_nn
  have h_energy_le : gagliardoEnergy 1 s' (spaceTimeCylinder K T) f ≤
      ENNReal.ofReal (C * (T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') *
          (∫ z in spaceTimeCylinder K T, |dt_f z|) +
        T ^ (s₀ - s') *
          ∫ t in Set.Ioo 0 T, gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))))) := by
    refine hsplit.trans ((add_le_add h1 h2).trans ?_)
    have h1_nn : 0 ≤ C₁ * T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') *
        ∫ z in spaceTimeCylinder K T, |dt_f z| := by
      rw [mul_assoc, mul_assoc]; exact mul_nonneg hC₁_pos.le (by rw [← mul_assoc]; exact hA_nn)
    have h2_nn : 0 ≤ C₂ * T ^ (s₀ - s') *
        ∫ t in Set.Ioo 0 T, gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))) := by
      rw [mul_assoc]; exact mul_nonneg hC₂_pos.le hB_nn
    rw [← ENNReal.ofReal_add h1_nn h2_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle1 : C₁ * (T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') *
        ∫ z in spaceTimeCylinder K T, |dt_f z|) ≤
        C * (T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') *
          ∫ z in spaceTimeCylinder K T, |dt_f z|) :=
      mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hA_nn
    have hle2 : C₂ * (T ^ (s₀ - s') *
        ∫ t in Set.Ioo 0 T, gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t)))) ≤
        C * (T ^ (s₀ - s') *
          ∫ t in Set.Ioo 0 T, gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t)))) :=
      mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hB_nn
    linarith
  have hfin : gagliardoEnergy 1 s' (spaceTimeCylinder K T) f ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_energy_le
  refine ⟨hfin, ?_⟩
  rw [gagliardoSeminorm_def, div_one, Real.rpow_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_energy_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC_pos.le (add_nonneg hA_nn hB_nn)))

end SpaceTimeInterpolation

end MeasureTheory
