/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ScreenedFractional.Defs

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Screening-Radius Monotonicity, Euclidean Slicing Kernels, and Separation Benchmarks

This module develops screening-radius monotonicity and constant-factor radius scaling for
`Sobolev.closeScreenedEnergy` and `Sobolev.farScreenedEnergy`, Euclidean slicing kernel estimates
over finite intervals and hyperplanes, and separation benchmarks distinguishing
`Sobolev.MemHomWsp`, `TauCeti.MemWsp`, and `Sobolev.MemCloseScreenedWsp`.

## Main declarations

* `Sobolev.closeScreenedEnergy_mono_radius`, `Sobolev.closeScreenedEnergy_mono_radius_of_le`,
  `Sobolev.farScreenedEnergy_le_of_le_of_lipschitz`,
  `Sobolev.memCloseScreenedWsp_and_memFarScreenedWsp_of_le_of_lipschitz`:
  screening-radius monotonicity for close- and far-screened energies and spaces.
* `Sobolev.closeScreenedEnergy_smul_radius_le`, `Sobolev.farScreenedEnergy_smul_radius_le`,
  `Sobolev.farScreenedEnergy_smul_radius_le_of_one_le`,
  `Sobolev.closeScreenedEnergy_smul_radius_le_add`: constant-factor scaling of the screening
  radius.
* `Sobolev.setLIntegral_Ioo_inv_rpow_add_rpow_bounds`,
  `Sobolev.setLIntegral_Ioo_inv_withLp_norm_rpow_bounds`,
  `Sobolev.lintegral_inv_prod_norm_rpow_eq`, `Sobolev.lintegral_inv_prod_norm_rpow_bounds`:
  finite-interval and hyperplane Euclidean slicing kernel bounds.
* `Sobolev.memHomWsp_and_not_memWsp_const_univ`, `Sobolev.memCloseScreenedWsp_indicator_Ici`,
  `Sobolev.not_memHomWsp_indicator_Ici`: separation benchmarks for homogeneous and screened spaces.
-/

public section

noncomputable section

namespace Sobolev

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Screening-radius monotonicity and constant-factor scaling -/

section RadiusMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem enorm_sq_mul_div_add_two_div {p σ : ℝ} (hp : 0 < p) (d : ℕ) {x y : E}
    (hxy : x ≠ y) (a : ℝ≥0∞) :
    ‖x - y‖ₑ ^ (2 : ℝ) * (a / ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p))) =
      a / ‖x - y‖ₑ ^ ((d : ℝ) + p * σ) := by
  have hexp : (d : ℝ) + p * (σ + 2 / p) = ((d : ℝ) + p * σ) + 2 := by
    field_simp [hp.ne']; ring
  have hden : ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p)) =
      ‖x - y‖ₑ ^ ((d : ℝ) + p * σ) * ‖x - y‖ₑ ^ (2 : ℝ) := by
    rw [hexp, ENNReal.rpow_add _ _ (eNorm_ne_zero.mpr (sub_ne_zero.mpr hxy)) eNorm_lt_top.ne]
  have hc0 : ‖x - y‖ₑ ^ (2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (eNorm_pos.mpr (sub_ne_zero.mpr hxy)) eNorm_lt_top.ne).ne'
  have hc_top : ‖x - y‖ₑ ^ (2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_lt_top.ne
  rw [hden, div_eq_mul_inv, ENNReal.mul_inv (Or.inr hc_top) (Or.inr hc0),
    ← mul_assoc, mul_comm (‖x - y‖ₑ ^ (2 : ℝ)) a, mul_assoc a,
    mul_left_comm (‖x - y‖ₑ ^ (2 : ℝ)), ENNReal.mul_inv_cancel hc0 hc_top, mul_one,
    div_eq_mul_inv]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem farScreened_kernel_pointwise_le {p σ L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (d : ℕ)
    {η : E → ℝ} {x y : E} (hy_nn : 0 ≤ η y) (hxy_ball : y ∉ Metric.ball x (η x))
    (hlip : |η x - η y| ≤ L * ‖x - y‖) (g : E → ℝ) :
    ENNReal.ofReal (η x * η y) *
        (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p))) ≤
      ENNReal.ofReal (1 + L) * (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * σ)) := by
  by_cases hxy : x = y
  · subst hxy; simp [ENNReal.zero_rpow_of_pos hp]
  have hηx_le : η x ≤ ‖x - y‖ := by
    have hnot : ¬ dist y x < η x := by simpa [Metric.mem_ball] using hxy_ball
    simpa [dist_eq_norm, norm_sub_rev] using not_lt.mp hnot
  have hηy_le : η y ≤ (1 + L) * ‖x - y‖ := by
    have h1 : η y - η x ≤ L * ‖x - y‖ := (le_abs_self _).trans (by simpa [abs_sub_comm] using hlip)
    linarith
  have hprod : η x * η y ≤ (1 + L) * ‖x - y‖ ^ 2 := by
    calc η x * η y ≤ ‖x - y‖ * ((1 + L) * ‖x - y‖) :=
          mul_le_mul hηx_le hηy_le hy_nn (norm_nonneg _)
      _ = (1 + L) * ‖x - y‖ ^ 2 := by ring
  have hofReal : ENNReal.ofReal (η x * η y) ≤ ENNReal.ofReal (1 + L) * ‖x - y‖ₑ ^ (2 : ℝ) := by
    calc ENNReal.ofReal (η x * η y) ≤ ENNReal.ofReal ((1 + L) * ‖x - y‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hprod
      _ = ENNReal.ofReal (1 + L) * ‖x - y‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_mul (by linarith), ← Real.rpow_two, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
  calc ENNReal.ofReal (η x * η y) *
        (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p)))
      ≤ (ENNReal.ofReal (1 + L) * ‖x - y‖ₑ ^ (2 : ℝ)) *
          (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p))) := by gcongr
    _ = ENNReal.ofReal (1 + L) * (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * σ)) := by
        rw [mul_assoc, enorm_sq_mul_div_add_two_div hp d hxy]

private theorem measurable_close_outer {p σ : ℝ} {η : E → ℝ} (hη : Measurable η) (U : Set E)
    {g : E → ℝ} (hg : Measurable g) :
    Measurable (fun x : E ↦ ∫⁻ y in U ∩ Metric.ball x (η x),
      ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume) := by
  have hrew : (fun x : E ↦ ∫⁻ y in U ∩ Metric.ball x (η x),
        ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume) =
      fun x : E ↦ ∫⁻ y in U, (if dist y x < η x then
        ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) else 0) ∂volume := by
    ext x
    rw [Set.inter_comm, ← Measure.restrict_restrict isOpen_ball.measurableSet,
      ← lintegral_indicator isOpen_ball.measurableSet]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : dist y x < η x <;> simp [Metric.mem_ball, hy]
  rw [hrew]
  have hjoint : Measurable (fun z : E × E ↦ if dist z.2 z.1 < η z.1 then
      ‖g z.1 - g z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) else 0) :=
    Measurable.ite
      (measurableSet_lt (continuous_dist.measurable.comp measurable_swap) (hη.comp measurable_fst))
      (((((hg.comp measurable_fst).sub (hg.comp measurable_snd)).eNorm).pow_const p).div
        (((measurable_fst.sub measurable_snd).eNorm).pow_const _))
      measurable_const
  exact hjoint.lintegral_prod_right' (ν := volume.restrict U)

private theorem measurable_far_outer {p τ : ℝ} {η : E → ℝ} (hη : Measurable η) (U : Set E)
    {g : E → ℝ} (hg : Measurable g) :
    Measurable (fun x : E ↦ ∫⁻ y in U \ Metric.ball x (η x), ENNReal.ofReal (η x * η y) *
      (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * τ)) ∂volume) := by
  have hrew : (fun x : E ↦ ∫⁻ y in U \ Metric.ball x (η x), ENNReal.ofReal (η x * η y) *
        (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * τ)) ∂volume) =
      fun x : E ↦ ∫⁻ y in U, (if η x ≤ dist y x then ENNReal.ofReal (η x * η y) *
        (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * τ)) else 0) ∂volume := by
    ext x
    rw [Set.sdiff_eq_compl_inter, ← Measure.restrict_restrict isOpen_ball.measurableSet.compl,
      ← lintegral_indicator isOpen_ball.measurableSet.compl]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : η x ≤ dist y x <;> simp [Metric.mem_ball, hy]
  rw [hrew]
  have hjoint : Measurable (fun z : E × E ↦ if η z.1 ≤ dist z.2 z.1 then
      ENNReal.ofReal (η z.1 * η z.2) *
        (‖g z.1 - g z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * τ)) else 0) :=
    Measurable.ite
      (measurableSet_le (hη.comp measurable_fst) (continuous_dist.measurable.comp measurable_swap))
      ((((hη.comp measurable_fst).mul (hη.comp measurable_snd)).ennreal_ofReal).mul
        (((((hg.comp measurable_fst).sub (hg.comp measurable_snd)).eNorm).pow_const p).div
          (((measurable_fst.sub measurable_snd).eNorm).pow_const _)))
      measurable_const
  exact hjoint.lintegral_prod_right' (ν := volume.restrict U)

/-- Global-hypothesis variant of `Sobolev.closeScreenedEnergy_mono_radius`. -/
theorem closeScreenedEnergy_mono_radius_of_le (p σ : ℝ) {η₁ η₂ : E → ℝ} (hη : ∀ x, η₂ x ≤ η₁ x)
    (U : Set E) (g : E → ℝ) :
    closeScreenedEnergy p σ η₂ U g ≤ closeScreenedEnergy p σ η₁ U g := by
  rw [closeScreenedEnergy_def, closeScreenedEnergy_def]
  exact lintegral_mono fun x ↦
    lintegral_mono_set (Set.inter_subset_inter_right U (Metric.ball_subset_ball (hη x)))

/-- Monotonicity of close-screened energy in the screening radius on a null-measurable set `U`:
decreasing the radius decreases `closeScreenedEnergy`. -/
theorem closeScreenedEnergy_mono_radius (p σ : ℝ) {η₁ η₂ : E → ℝ} {U : Set E}
    (hU : NullMeasurableSet U volume) (hη : ∀ x ∈ U, η₂ x ≤ η₁ x) (g : E → ℝ) :
    closeScreenedEnergy p σ η₂ U g ≤ closeScreenedEnergy p σ η₁ U g := by
  rw [closeScreenedEnergy_def, closeScreenedEnergy_def]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem₀ hU] with x hx
  exact lintegral_mono_set (Set.inter_subset_inter_right U (Metric.ball_subset_ball (hη x hx)))

/-- Decreasing the screening radius from `η₁` to `η₂` (`0 ≤ η₂ ≤ η₁` on `U`, with `η₂`
`L`-Lipschitz on `U`, `η₁` measurable, and `g` a.e. measurable on `U`) bounds the far-screened
energy of order `σ + 2 / p` at `η₂` by the far-screened energy plus `(1 + L)` times the
close-screened energy of order `σ` at `η₁` (`\label{lem:screened-radius-decrease}`). -/
theorem farScreenedEnergy_le_of_le_of_lipschitz {p : ℝ} (hp : 0 < p) (σ : ℝ) {L : ℝ}
    (hL : 0 ≤ L) {η₁ η₂ : E → ℝ} (hη₁ : Measurable η₁) {U : Set E}
    (hU : NullMeasurableSet U volume) (hη₂_nn : ∀ x ∈ U, 0 ≤ η₂ x)
    (hη_le : ∀ x ∈ U, η₂ x ≤ η₁ x) (hη₂_lip : ∀ x ∈ U, ∀ y ∈ U, |η₂ x - η₂ y| ≤ L * ‖x - y‖)
    {g : E → ℝ} (hg : AEMeasurable g (volume.restrict U)) :
    farScreenedEnergy p (σ + 2 / p) η₂ U g ≤
      farScreenedEnergy p (σ + 2 / p) η₁ U g +
        ENNReal.ofReal (1 + L) * closeScreenedEnergy p σ η₁ U g := by
  have hg_eq : g =ᵐ[volume.restrict U] hg.mk g := hg.ae_eq_mk
  rw [farScreenedEnergy_congr_ae hg_eq, farScreenedEnergy_congr_ae hg_eq,
    closeScreenedEnergy_congr_ae hg_eq]
  generalize hg' : hg.mk g = g'
  have hg'_m : Measurable g' := hg' ▸ hg.measurable_mk
  have houter_le : ∀ x ∈ U,
      (∫⁻ y in U \ Metric.ball x (η₂ x), ENNReal.ofReal (η₂ x * η₂ y) *
          (‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p)))
          ∂volume) ≤
        (∫⁻ y in U \ Metric.ball x (η₁ x), ENNReal.ofReal (η₁ x * η₁ y) *
            (‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p)))
            ∂volume) +
          ENNReal.ofReal (1 + L) *
            ∫⁻ y in U ∩ Metric.ball x (η₁ x),
              ‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume := by
    intro x hx
    set A : Set E := U \ Metric.ball x (η₁ x)
    set B : Set E := (U ∩ Metric.ball x (η₁ x)) \ Metric.ball x (η₂ x)
    have hsplit : U \ Metric.ball x (η₂ x) ⊆ A ∪ B := fun y hy ↦ by
      by_cases hy₁ : y ∈ Metric.ball x (η₁ x)
      · exact Or.inr ⟨⟨hy.1, hy₁⟩, hy.2⟩
      · exact Or.inl ⟨hy.1, hy₁⟩
    have h1 : ∫⁻ y in A, ENNReal.ofReal (η₂ x * η₂ y) *
          (‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p)))
          ∂volume ≤
        ∫⁻ y in A, ENNReal.ofReal (η₁ x * η₁ y) *
          (‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p)))
          ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem₀ (hU.diff isOpen_ball.measurableSet.nullMeasurableSet)]
        with y hy
      have hprod : η₂ x * η₂ y ≤ η₁ x * η₁ y :=
        mul_le_mul (hη_le x hx) (hη_le y hy.1) (hη₂_nn y hy.1)
          ((hη₂_nn x hx).trans (hη_le x hx))
      gcongr
    have h2 : ∫⁻ y in B, ENNReal.ofReal (η₂ x * η₂ y) *
          (‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p)))
          ∂volume ≤
        ENNReal.ofReal (1 + L) * ∫⁻ y in U ∩ Metric.ball x (η₁ x),
          ‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono_ae ?_).trans (lintegral_mono_set Set.sdiff_subset)
      filter_upwards [ae_restrict_mem₀ ((hU.inter isOpen_ball.measurableSet.nullMeasurableSet).diff
        isOpen_ball.measurableSet.nullMeasurableSet)] with y hy
      exact farScreened_kernel_pointwise_le hp hL (Module.finrank ℝ E)
        (hη₂_nn y hy.1.1) hy.2 (hη₂_lip x hx y hy.1.1) g'
    calc _ ≤ ∫⁻ y in A ∪ B, ENNReal.ofReal (η₂ x * η₂ y) *
            (‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p)))
            ∂volume := lintegral_mono_set hsplit
      _ ≤ (∫⁻ y in A, _) + ∫⁻ y in B, _ := by
          rw [← lintegral_add_measure]
          exact lintegral_mono' (Measure.restrict_union_le A B) fun _ ↦ le_rfl
      _ ≤ _ := add_le_add h1 h2
  rw [farScreenedEnergy_def, farScreenedEnergy_def, closeScreenedEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae ((ae_restrict_mem₀ hU).mono fun x hx ↦ houter_le x hx)).trans_eq ?_
  exact lintegral_add_right _ (measurable_const.mul (measurable_close_outer hη₁ U hg'_m))

/-- Membership form of `\label{lem:screened-radius-decrease}`: for `0 < p` and `0 ≤ η₂ ≤ η₁`
on a null-measurable set `U` with `η₂` `L`-Lipschitz on `U` and `η₁` measurable, simultaneous
membership in `\tilde{W}^{s - 1/p, p}_{\le \eta₁}(U)` and `\tilde{W}^{s + 1/p, p}_{\ge \eta₁}(U)`
passes to `\eta₂`. -/
theorem memCloseScreenedWsp_and_memFarScreenedWsp_of_le_of_lipschitz {p : ℝ} (hp : 0 < p)
    (s : ℝ) {L : ℝ} (hL : 0 ≤ L) {η₁ η₂ : E → ℝ} (hη₁ : Measurable η₁) {U : Set E}
    (hU : NullMeasurableSet U volume) (hη₂_nn : ∀ x ∈ U, 0 ≤ η₂ x)
    (hη_le : ∀ x ∈ U, η₂ x ≤ η₁ x) (hη₂_lip : ∀ x ∈ U, ∀ y ∈ U, |η₂ x - η₂ y| ≤ L * ‖x - y‖)
    {g : E → ℝ} (hg_close : MemCloseScreenedWsp p (s - 1 / p) η₁ U g)
    (hg_far : MemFarScreenedWsp p (s + 1 / p) η₁ U g) :
    MemCloseScreenedWsp p (s - 1 / p) η₂ U g ∧ MemFarScreenedWsp p (s + 1 / p) η₂ U g := by
  refine ⟨(memCloseScreenedWsp_iff p (s - 1 / p) η₂ U g).mpr ⟨hg_close.memLpLoc,
      ne_top_of_le_ne_top hg_close.closeScreenedEnergy_ne_top
        (closeScreenedEnergy_mono_radius p (s - 1 / p) hU hη_le g)⟩,
    (memFarScreenedWsp_iff p (s + 1 / p) η₂ U g).mpr ⟨hg_close.memLpLoc, ?_⟩⟩
  have heq : s - 1 / p + 2 / p = s + 1 / p := by ring
  have hle := farScreenedEnergy_le_of_le_of_lipschitz hp (s - 1 / p) hL hη₁ hU hη₂_nn hη_le
    hη₂_lip hg_close.memLpLoc.aemeasurable
  rw [heq] at hle
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hg_far.farScreenedEnergy_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_close.closeScreenedEnergy_ne_top⟩) hle

/-- Scaling down the screening radius by `0 ≤ c ≤ 1` does not increase `closeScreenedEnergy`. -/
theorem closeScreenedEnergy_smul_radius_le (p σ : ℝ) {c : ℝ} (hc1 : c ≤ 1) {η : E → ℝ}
    {U : Set E} (hU : NullMeasurableSet U volume) (hη_nn : ∀ x ∈ U, 0 ≤ η x) (g : E → ℝ) :
    closeScreenedEnergy p σ (c • η) U g ≤ closeScreenedEnergy p σ η U g :=
  closeScreenedEnergy_mono_radius p σ hU
    (fun x hx ↦ mul_le_of_le_one_left (hη_nn x hx) hc1) g

/-- Scaling down the screening radius by `0 ≤ c ≤ 1` bounds `farScreenedEnergy` via
`\label{lem:screened-radius-decrease}` when `η` is `L`-Lipschitz and nonnegative on `U`. -/
theorem farScreenedEnergy_smul_radius_le {p : ℝ} (hp : 0 < p) (σ : ℝ) {c L : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hL : 0 ≤ L) {η : E → ℝ} (hη : Measurable η) {U : Set E}
    (hU : NullMeasurableSet U volume) (hη_nn : ∀ x ∈ U, 0 ≤ η x)
    (hη_lip : ∀ x ∈ U, ∀ y ∈ U, |η x - η y| ≤ L * ‖x - y‖)
    {g : E → ℝ} (hg : AEMeasurable g (volume.restrict U)) :
    farScreenedEnergy p (σ + 2 / p) (c • η) U g ≤
      farScreenedEnergy p (σ + 2 / p) η U g +
        ENNReal.ofReal (1 + c * L) * closeScreenedEnergy p σ η U g :=
  farScreenedEnergy_le_of_le_of_lipschitz hp σ (mul_nonneg hc0 hL) hη hU
    (fun x hx ↦ mul_nonneg hc0 (hη_nn x hx)) (fun x hx ↦ mul_le_of_le_one_left (hη_nn x hx) hc1)
    (fun x hx y hy ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hc0, mul_assoc]
        using mul_le_mul_of_nonneg_left (hη_lip x hx y hy) hc0)
    hg

/-- Scaling up the screening radius by `1 ≤ c` multiplies `farScreenedEnergy` by at most `c ^ 2`.
-/
theorem farScreenedEnergy_smul_radius_le_of_one_le (p τ : ℝ) {c : ℝ} (hc1 : 1 ≤ c) {η : E → ℝ}
    {U : Set E} (hU : NullMeasurableSet U volume) (hη_nn : ∀ x ∈ U, 0 ≤ η x) (g : E → ℝ) :
    farScreenedEnergy p τ (c • η) U g ≤ ENNReal.ofReal (c ^ 2) * farScreenedEnergy p τ η U g := by
  rw [farScreenedEnergy_def, farScreenedEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem₀ hU] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsub : U \ Metric.ball x ((c • η) x) ⊆ U \ Metric.ball x (η x) :=
    Set.sdiff_subset_sdiff_right (Metric.ball_subset_ball (le_mul_of_one_le_left (hη_nn x hx) hc1))
  refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hsub)
  filter_upwards [ae_restrict_mem₀ (hU.diff isOpen_ball.measurableSet.nullMeasurableSet)]
    with y _
  have hwt : (c • η) x * (c • η) y = c ^ 2 * (η x * η y) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hwt, ENNReal.ofReal_mul (sq_nonneg c), mul_assoc]

/-- Scaling up the screening radius by `1 ≤ c` with `c * L < 1` bounds `closeScreenedEnergy` by
`closeScreenedEnergy` plus a multiple of `farScreenedEnergy`. -/
theorem closeScreenedEnergy_smul_radius_le_add {p : ℝ} (hp : 0 < p) (σ : ℝ) {c L : ℝ}
    (hc1 : 1 ≤ c) (hcL : c * L < 1) {η : E → ℝ} (hη : Measurable η) {U : Set E}
    (hU : NullMeasurableSet U volume) (hη_nn : ∀ x ∈ U, 0 ≤ η x)
    (hη_lip : ∀ x ∈ U, ∀ y ∈ U, |η x - η y| ≤ L * ‖x - y‖)
    {g : E → ℝ} (hg : AEMeasurable g (volume.restrict U)) :
    closeScreenedEnergy p σ (c • η) U g ≤
      closeScreenedEnergy p σ η U g +
        ENNReal.ofReal (c ^ 2 / (1 - c * L)) * farScreenedEnergy p (σ + 2 / p) η U g := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have h1cL : 0 < 1 - c * L := sub_pos.mpr hcL
  have hg_eq : g =ᵐ[volume.restrict U] hg.mk g := hg.ae_eq_mk
  rw [closeScreenedEnergy_congr_ae hg_eq, closeScreenedEnergy_congr_ae hg_eq,
    farScreenedEnergy_congr_ae hg_eq]
  generalize hg' : hg.mk g = g'
  have hg'_m : Measurable g' := hg' ▸ hg.measurable_mk
  have houter_le : ∀ x ∈ U,
      (∫⁻ y in U ∩ Metric.ball x ((c • η) x),
          ‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume) ≤
        (∫⁻ y in U ∩ Metric.ball x (η x),
            ‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume) +
          ENNReal.ofReal (c ^ 2 / (1 - c * L)) *
            ∫⁻ y in U \ Metric.ball x (η x), ENNReal.ofReal (η x * η y) *
              (‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p)))
              ∂volume := by
    intro x hx
    set A : Set E := U ∩ Metric.ball x (η x)
    set B : Set E := (U ∩ Metric.ball x ((c • η) x)) \ Metric.ball x (η x)
    have hsplit : U ∩ Metric.ball x ((c • η) x) ⊆ A ∪ B := fun y hy ↦ by
      by_cases hy₁ : y ∈ Metric.ball x (η x)
      · exact Or.inl ⟨hy.1, hy₁⟩
      · exact Or.inr ⟨hy, hy₁⟩
    have h2 : ∫⁻ y in B,
          ‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume ≤
        ENNReal.ofReal (c ^ 2 / (1 - c * L)) *
          ∫⁻ y in U \ Metric.ball x (η x), ENNReal.ofReal (η x * η y) *
            (‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p)))
            ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (fun y hy ↦ ⟨hy.1.1, hy.2⟩))
      filter_upwards [ae_restrict_mem₀ ((hU.inter isOpen_ball.measurableSet.nullMeasurableSet).diff
        isOpen_ball.measurableSet.nullMeasurableSet)] with y hy
      by_cases hxy : x = y
      · subst hxy; simp [ENNReal.zero_rpow_of_pos hp]
      have hlt_c : ‖x - y‖ < c * η x := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, Pi.smul_apply, smul_eq_mul] using hy.1.2
      have hηx_pos : ‖x - y‖ / c ≤ η x := (div_le_iff₀ hc0).mpr (hlt_c.le.trans_eq (mul_comm _ _))
      have hηy_lb : ((1 - c * L) / c) * ‖x - y‖ ≤ η y := by
        have h1 : η x - η y ≤ L * ‖x - y‖ := (le_abs_self _).trans (hη_lip x hx y hy.1.1)
        calc ((1 - c * L) / c) * ‖x - y‖ = ‖x - y‖ / c - L * ‖x - y‖ := by
              field_simp [hc0.ne']
          _ ≤ η x - L * ‖x - y‖ := sub_le_sub_right hηx_pos _
          _ ≤ η y := by linarith
      have hsq_le : ‖x - y‖ ^ 2 ≤ (c ^ 2 / (1 - c * L)) * (η x * η y) := by
        rw [mul_comm (c ^ 2 / (1 - c * L)), ← div_le_iff₀ (by positivity)]
        calc ‖x - y‖ ^ 2 / (c ^ 2 / (1 - c * L))
            = (‖x - y‖ / c) * (((1 - c * L) / c) * ‖x - y‖) := by
              field_simp [hc0.ne', h1cL.ne']
          _ ≤ η x * η y := mul_le_mul hηx_pos hηy_lb (by positivity) (hη_nn x hx)
      have hofReal : ‖x - y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (c ^ 2 / (1 - c * L)) * ENNReal.ofReal (η x * η y) := by
        calc ‖x - y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x - y‖ ^ 2) := by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
                Real.rpow_two]
          _ ≤ ENNReal.ofReal ((c ^ 2 / (1 - c * L)) * (η x * η y)) :=
              ENNReal.ofReal_le_ofReal hsq_le
          _ = _ := ENNReal.ofReal_mul (by positivity)
      calc ‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ)
          = ‖x - y‖ₑ ^ (2 : ℝ) * (‖g' x - g' y‖ₑ ^ p /
              ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p))) :=
            (enorm_sq_mul_div_add_two_div hp (Module.finrank ℝ E) hxy _).symm
        _ ≤ (ENNReal.ofReal (c ^ 2 / (1 - c * L)) * ENNReal.ofReal (η x * η y)) *
              (‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * (σ + 2 / p))) := by
            gcongr
        _ = _ := mul_assoc _ _ _
    calc _ ≤ ∫⁻ y in A ∪ B,
            ‖g' x - g' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume :=
          lintegral_mono_set hsplit
      _ ≤ (∫⁻ y in A, _) + ∫⁻ y in B, _ := by
          rw [← lintegral_add_measure]
          exact lintegral_mono' (Measure.restrict_union_le A B) fun _ ↦ le_rfl
      _ ≤ _ := add_le_add le_rfl h2
  rw [closeScreenedEnergy_def, closeScreenedEnergy_def, farScreenedEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae ((ae_restrict_mem₀ hU).mono fun x hx ↦ houter_le x hx)).trans_eq ?_
  exact lintegral_add_right _ (measurable_const.mul (measurable_far_outer hη U hg'_m))

end RadiusMonotonicity

/-! ### Euclidean slicing kernel estimates (`\label{lem:slicing-kernels}`) -/

section SlicingLemmas

private theorem intervalIntegral_one_div_one_add_rpow_le {lam b : ℝ} (hlam : 1 < lam)
    (hb : 0 ≤ b) : ∫ u in (0 : ℝ)..b, 1 / (1 + u ^ lam) ≤ 1 + 1 / (lam - 1) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / (1 + u ^ lam)) (Set.Icc 0 (max b 1)) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.rpow_const fun _ hu ↦
      Or.inr (by linarith))) fun u hu ↦ by linarith [Real.rpow_nonneg hu.1 lam]
  by_cases hb1 : b ≤ 1
  · calc ∫ u in (0 : ℝ)..b, 1 / (1 + u ^ lam)
        ≤ ∫ _ in (0 : ℝ)..b, (1 : ℝ) := intervalIntegral.integral_mono_on hb
          ((hcont.mono (Set.Icc_subset_Icc_right (le_max_left b 1))).intervalIntegrable_of_Icc hb)
          intervalIntegrable_const fun u hu ↦ div_le_one_of_le₀
            (by linarith [Real.rpow_nonneg hu.1 lam]) (by linarith [Real.rpow_nonneg hu.1 lam])
      _ = b := by simp
      _ ≤ 1 + 1 / (lam - 1) := by linarith [div_nonneg zero_le_one (sub_pos.mpr hlam).le]
  · have hb_gt : 1 < b := not_le.mp hb1
    have hi01 : IntervalIntegrable (fun u : ℝ ↦ 1 / (1 + u ^ lam)) volume 0 1 :=
      (hcont.mono (Set.Icc_subset_Icc_right (le_max_right b 1))).intervalIntegrable_of_Icc
        zero_le_one
    have hi1b : IntervalIntegrable (fun u : ℝ ↦ 1 / (1 + u ^ lam)) volume 1 b :=
      (hcont.mono (Set.Icc_subset_Icc zero_le_one (le_max_left b 1))).intervalIntegrable_of_Icc
        hb_gt.le
    have h1 : ∫ u in (0 : ℝ)..1, 1 / (1 + u ^ lam) ≤ 1 := by
      calc ∫ u in (0 : ℝ)..1, 1 / (1 + u ^ lam)
          ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on zero_le_one hi01
            intervalIntegrable_const fun u hu ↦ div_le_one_of_le₀
              (by linarith [Real.rpow_nonneg hu.1 lam]) (by linarith [Real.rpow_nonneg hu.1 lam])
        _ = 1 := by simp
    have h2 : ∫ u in (1 : ℝ)..b, 1 / (1 + u ^ lam) ≤ 1 / (lam - 1) := by
      have hi_pow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-lam)) volume 1 b :=
        ContinuousOn.intervalIntegrable_of_Icc hb_gt.le
          (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by simp only [id_eq]; linarith [hu.1]))
      calc ∫ u in (1 : ℝ)..b, 1 / (1 + u ^ lam)
          ≤ ∫ u in (1 : ℝ)..b, u ^ (-lam) := intervalIntegral.integral_mono_on hb_gt.le hi1b
            hi_pow fun u hu ↦ by
              have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
              rw [Real.rpow_neg hu0.le, one_div]
              exact inv_anti₀ (Real.rpow_pos_of_pos hu0 _)
                (le_add_of_nonneg_left zero_le_one)
        _ = (b ^ (-lam + 1) - 1 ^ (-lam + 1)) / (-lam + 1) :=
            integral_rpow (Or.inr ⟨by linarith, by
              rw [Set.uIcc_of_le hb_gt.le]; intro h0; linarith [h0.1]⟩)
        _ ≤ 1 / (lam - 1) := by
            have hb_nn : 0 ≤ b ^ (-lam + 1) := Real.rpow_nonneg (zero_le_one.trans hb_gt.le) _
            have hne : lam - 1 ≠ 0 := (sub_pos.mpr hlam).ne'
            have hne2 : -lam + 1 ≠ 0 := by linarith
            rw [Real.one_rpow, show (b ^ (-lam + 1) - 1) / (-lam + 1) =
              (1 - b ^ (-lam + 1)) / (lam - 1) by field_simp [hne, hne2]; ring]
            exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hlam).le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi1b]
    exact add_le_add h1 h2

/-- **Finite-interval Euclidean slicing estimate (`\label{lem:slicing-kernels}`):**
For `0 < k` and `1 < lam`, there exist `C₁ > 0` and `C₂ > 0` depending only on `k` and `lam`
such that for all `0 < r`, `0 < ρ`, `ρ ≤ k * r`, and `y ∈ Set.Ioo 0 r`,
`C₁ / ρ ^ (lam - 1) ≤ ∫ x in (0, r), 1 / (ρ ^ lam + |x - y| ^ lam) ≤ C₂ / ρ ^ (lam - 1)`. -/
theorem setLIntegral_Ioo_inv_rpow_add_rpow_bounds {k lam : ℝ} (hk : 0 < k) (hlam : 1 < lam) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ {r ρ y : ℝ}, 0 < r → 0 < ρ → ρ ≤ k * r → y ∈ Set.Ioo 0 r →
        ENNReal.ofReal (C₁ / ρ ^ (lam - 1)) ≤
          ∫⁻ x in Set.Ioo 0 r, ENNReal.ofReal (1 / (ρ ^ lam + |x - y| ^ lam)) ∂volume ∧
        ∫⁻ x in Set.Ioo 0 r, ENNReal.ofReal (1 / (ρ ^ lam + |x - y| ^ lam)) ∂volume ≤
          ENNReal.ofReal (C₂ / ρ ^ (lam - 1)) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  set c : ℝ := 1 / (2 * k)
  have hc_pos : 0 < c := by positivity
  set C₁ : ℝ := c / (1 + c ^ lam)
  set C₂ : ℝ := 2 * (1 + 1 / (lam - 1))
  have hC₁_pos : 0 < C₁ := div_pos hc_pos (by positivity)
  have hC₂_pos : 0 < C₂ := by
    have hinv : 0 < 1 / (lam - 1) := div_pos zero_lt_one (sub_pos.mpr hlam)
    positivity
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun {r ρ y} hr hρ hρkr hy ↦ ?_⟩
  have hcont : Continuous (fun x : ℝ ↦ 1 / (ρ ^ lam + |x - y| ^ lam)) :=
    continuous_const.div (continuous_const.add
      ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr hlam0.le))
      fun x ↦ by linarith [Real.rpow_pos_of_pos hρ lam, Real.rpow_nonneg (abs_nonneg (x - y)) lam]
  have hIoo_eq : ∫⁻ x in Set.Ioo 0 r, ENNReal.ofReal (1 / (ρ ^ lam + |x - y| ^ lam)) ∂volume =
      ENNReal.ofReal (∫ x in (0 : ℝ)..r, 1 / (ρ ^ lam + |x - y| ^ lam)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (hcont.continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (ae_of_all _ fun x ↦ by
          have : 0 < ρ ^ lam := Real.rpow_pos_of_pos hρ lam
          have : 0 ≤ |x - y| ^ lam := Real.rpow_nonneg (abs_nonneg _) lam
          positivity),
      ← intervalIntegral.integral_of_le hr.le]
  have hscale : ∀ a : ℝ, 0 ≤ a →
      ∫ t in (0 : ℝ)..a, 1 / (ρ ^ lam + t ^ lam) =
        (1 / ρ ^ (lam - 1)) * ∫ u in (0 : ℝ)..(a / ρ), 1 / (1 + u ^ lam) := fun a ha ↦ by
    have hcomp : ∫ u in (0 : ℝ)..(a / ρ), 1 / (ρ ^ lam + (ρ * u) ^ lam) =
        ρ⁻¹ * ∫ t in (0 : ℝ)..a, 1 / (ρ ^ lam + t ^ lam) := by
      simpa [mul_zero, mul_div_cancel₀ _ hρ.ne'] using
        intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ 1 / (ρ ^ lam + t ^ lam)) hρ.ne'
          (a := 0) (b := a / ρ)
    have hfac : ∫ u in (0 : ℝ)..(a / ρ), 1 / (ρ ^ lam + (ρ * u) ^ lam) =
        (1 / ρ ^ lam) * ∫ u in (0 : ℝ)..(a / ρ), 1 / (1 + u ^ lam) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (div_nonneg ha hρ.le)] at hu
      have hρlam : ρ ^ lam ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
      have hu1 : 1 + u ^ lam ≠ 0 := by linarith [Real.rpow_nonneg hu.1 lam]
      rw [Real.mul_rpow hρ.le hu.1]
      field_simp [hρlam, hu1]
    have hρlam : ρ ^ lam ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    rw [show ∫ t in (0 : ℝ)..a, 1 / (ρ ^ lam + t ^ lam) =
        ρ * ((1 / ρ ^ lam) * ∫ u in (0 : ℝ)..(a / ρ), 1 / (1 + u ^ lam)) by
      rw [← hfac, hcomp, mul_inv_cancel_left₀ hρ.ne'], ← mul_assoc]
    congr 1; rw [Real.rpow_sub hρ, Real.rpow_one]; field_simp [hρ.ne', hρlam]
  have hleft_eq : ∫ x in (0 : ℝ)..y, 1 / (ρ ^ lam + |x - y| ^ lam) =
      (1 / ρ ^ (lam - 1)) * ∫ u in (0 : ℝ)..(y / ρ), 1 / (1 + u ^ lam) := by
    have h1 : ∫ x in (0 : ℝ)..y, 1 / (ρ ^ lam + |x - y| ^ lam) =
        ∫ x in (0 : ℝ)..y, 1 / (ρ ^ lam + (y - x) ^ lam) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hy.1.le] at hx
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    rw [h1, show ∫ x in (0 : ℝ)..y, 1 / (ρ ^ lam + (y - x) ^ lam) =
        ∫ t in (0 : ℝ)..y, 1 / (ρ ^ lam + t ^ lam) by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ 1 / (ρ ^ lam + t ^ lam)) y (a := 0) (b := y), hscale y hy.1.le]
  have hright_eq : ∫ x in y..r, 1 / (ρ ^ lam + |x - y| ^ lam) =
      (1 / ρ ^ (lam - 1)) * ∫ u in (0 : ℝ)..((r - y) / ρ), 1 / (1 + u ^ lam) := by
    have h1 : ∫ x in y..r, 1 / (ρ ^ lam + |x - y| ^ lam) =
        ∫ x in y..r, 1 / (ρ ^ lam + (x - y) ^ lam) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hy.2.le] at hx
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    rw [h1, show ∫ x in y..r, 1 / (ρ ^ lam + (x - y) ^ lam) =
        ∫ t in (0 : ℝ)..(r - y), 1 / (ρ ^ lam + t ^ lam) by
      simpa using intervalIntegral.integral_comp_sub_right
        (fun t : ℝ ↦ 1 / (ρ ^ lam + t ^ lam)) y (a := y) (b := r),
      hscale (r - y) (sub_nonneg.mpr hy.2.le)]
  have htotal : ∫ x in (0 : ℝ)..r, 1 / (ρ ^ lam + |x - y| ^ lam) =
      (1 / ρ ^ (lam - 1)) * ((∫ u in (0 : ℝ)..(y / ρ), 1 / (1 + u ^ lam)) +
        ∫ u in (0 : ℝ)..((r - y) / ρ), 1 / (1 + u ^ lam)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 y)
      (hcont.intervalIntegrable y r), hleft_eq, hright_eq, mul_add]
  have hρ_pow_pos : 0 < ρ ^ (lam - 1) := Real.rpow_pos_of_pos hρ _
  have hnn_int : ∀ a : ℝ, 0 ≤ a → 0 ≤ ∫ u in (0 : ℝ)..a, 1 / (1 + u ^ lam) := fun a ha ↦
    intervalIntegral.integral_nonneg ha fun u hu ↦ by
      have : 0 ≤ u ^ lam := Real.rpow_nonneg hu.1 _; positivity
  have hc_le : ∀ a : ℝ, c ≤ a → C₁ ≤ ∫ u in (0 : ℝ)..a, 1 / (1 + u ^ lam) := fun a ha ↦ by
    have hcont_u : ContinuousOn (fun u : ℝ ↦ 1 / (1 + u ^ lam)) (Set.Icc 0 a) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦
        Or.inr hlam0.le)) fun u hu ↦ by linarith [Real.rpow_nonneg hu.1 lam]
    have hi0c : IntervalIntegrable (fun u : ℝ ↦ 1 / (1 + u ^ lam)) volume 0 c :=
      (hcont_u.mono (Set.Icc_subset_Icc_right ha)).intervalIntegrable_of_Icc hc_pos.le
    have hic_a : IntervalIntegrable (fun u : ℝ ↦ 1 / (1 + u ^ lam)) volume c a :=
      (hcont_u.mono (Set.Icc_subset_Icc_left hc_pos.le)).intervalIntegrable_of_Icc ha
    have hlow : C₁ ≤ ∫ u in (0 : ℝ)..c, 1 / (1 + u ^ lam) := by
      calc C₁ = ∫ _ in (0 : ℝ)..c, 1 / (1 + c ^ lam) := by simp [C₁]; ring
        _ ≤ ∫ u in (0 : ℝ)..c, 1 / (1 + u ^ lam) := intervalIntegral.integral_mono_on hc_pos.le
            intervalIntegrable_const hi0c fun u hu ↦ by
              have hu_nn : 0 ≤ u ^ lam := Real.rpow_nonneg hu.1 lam
              exact one_div_le_one_div_of_le (by linarith)
                (add_le_add_right (Real.rpow_le_rpow hu.1 hu.2 hlam0.le) 1)
    refine hlow.trans ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals hi0c hic_a]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ha fun u hu ↦ by
      have : 0 ≤ u ^ lam := Real.rpow_nonneg (hc_pos.le.trans hu.1) _; positivity)
  have hcr : c ≤ r / (2 * ρ) := by
    dsimp only [c]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rw [hIoo_eq, htotal]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · rw [show C₁ / ρ ^ (lam - 1) = (1 / ρ ^ (lam - 1)) * C₁ by ring]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hρ_pow_pos.le)
    rcases le_total (r / 2) y with hy_hi | hy_lo
    · exact (hc_le (y / ρ) (hcr.trans (by
          rw [div_le_div_iff₀ (by positivity) hρ]; nlinarith))).trans
        (le_add_of_nonneg_right (hnn_int _ (div_nonneg (sub_nonneg.mpr hy.2.le) hρ.le)))
    · exact (hc_le ((r - y) / ρ) (hcr.trans (by
        rw [div_le_div_iff₀ (by positivity) hρ]; nlinarith))).trans
        (le_add_of_nonneg_left (hnn_int _ (div_nonneg hy.1.le hρ.le)))
  · rw [show C₂ / ρ ^ (lam - 1) = (1 / ρ ^ (lam - 1)) * C₂ by ring]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hρ_pow_pos.le)
    linarith [intervalIntegral_one_div_one_add_rpow_le hlam (div_nonneg hy.1.le hρ.le),
      intervalIntegral_one_div_one_add_rpow_le hlam (div_nonneg (sub_nonneg.mpr hy.2.le) hρ.le)]

/-- `WithLp 2 (E × ℝ)` form of the finite-interval Euclidean slicing estimate
(`\label{lem:slicing-kernels}`) for `z ∈ E` with `z ≠ 0` and `‖z‖ ≤ k * r`. -/
theorem setLIntegral_Ioo_inv_withLp_norm_rpow_bounds {E : Type*} [NormedAddCommGroup E]
    {k lam : ℝ} (hk : 0 < k) (hlam : 1 < lam) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ {r y : ℝ} {z : E}, 0 < r → z ≠ 0 → ‖z‖ ≤ k * r → y ∈ Set.Ioo 0 r →
        ENNReal.ofReal (C₁ / ‖z‖ ^ (lam - 1)) ≤
          ∫⁻ x in Set.Ioo 0 r, (‖WithLp.toLp 2 (z, x - y)‖ₑ ^ lam)⁻¹ ∂volume ∧
        ∫⁻ x in Set.Ioo 0 r, (‖WithLp.toLp 2 (z, x - y)‖ₑ ^ lam)⁻¹ ∂volume ≤
          ENNReal.ofReal (C₂ / ‖z‖ ^ (lam - 1)) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := setLIntegral_Ioo_inv_rpow_add_rpow_bounds hk hlam
  refine ⟨2 ^ (-lam) * c₁, mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hc₁,
    2 * c₂, mul_pos zero_lt_two hc₂, fun {r y z} hr hz hzk hy ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨hlo, hhi⟩ := hbd hr hz_pos hzk hy
  have hpt : ∀ x : ℝ,
      ENNReal.ofReal (2 ^ (-lam)) * ENNReal.ofReal (1 / (‖z‖ ^ lam + |x - y| ^ lam)) ≤
        (‖WithLp.toLp 2 (z, x - y)‖ₑ ^ lam)⁻¹ ∧
      (‖WithLp.toLp 2 (z, x - y)‖ₑ ^ lam)⁻¹ ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (1 / (‖z‖ ^ lam + |x - y| ^ lam)) := fun x ↦ by
    set w : WithLp 2 (E × ℝ) := WithLp.toLp 2 (z, x - y)
    have hw_sq : ‖w‖ ^ 2 = ‖z‖ ^ 2 + |x - y| ^ 2 := by
      simpa [w, Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 w
    have hz_le_w : ‖z‖ ≤ ‖w‖ := by
      rw [← sq_le_sq₀ hz_pos.le (norm_nonneg w), hw_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hxy_le_w : |x - y| ≤ ‖w‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg w), hw_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hw_pos : 0 < ‖w‖ := hz_pos.trans_le hz_le_w
    have hw_enorm : (‖w‖ₑ ^ lam)⁻¹ = ENNReal.ofReal (1 / ‖w‖ ^ lam) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hw_pos,
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hw_pos _), one_div]
    have hw_le_sum : ‖w‖ ^ lam ≤ 2 ^ lam * (‖z‖ ^ lam + |x - y| ^ lam) := by
      have hw_le_2max : ‖w‖ ≤ 2 * max ‖z‖ |x - y| := by
        have h1 : ‖w‖ ≤ ‖z‖ + |x - y| := by
          rw [← sq_le_sq₀ (norm_nonneg w) (by positivity), hw_sq]
          nlinarith [norm_nonneg z, abs_nonneg (x - y)]
        linarith [le_max_left ‖z‖ |x - y|, le_max_right ‖z‖ |x - y|]
      calc ‖w‖ ^ lam ≤ (2 * max ‖z‖ |x - y|) ^ lam :=
            Real.rpow_le_rpow hw_pos.le hw_le_2max hlam0.le
        _ = 2 ^ lam * (max ‖z‖ |x - y|) ^ lam :=
            Real.mul_rpow zero_le_two (le_max_of_le_left hz_pos.le)
        _ ≤ 2 ^ lam * (‖z‖ ^ lam + |x - y| ^ lam) := mul_le_mul_of_nonneg_left (by
            rcases le_total ‖z‖ |x - y| with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg hz_pos.le lam]
            · rw [max_eq_left h]
              linarith [Real.rpow_nonneg (abs_nonneg (x - y)) lam]) (by positivity)
    have hsum_le_2w : ‖z‖ ^ lam + |x - y| ^ lam ≤ 2 * ‖w‖ ^ lam := by
      linarith [Real.rpow_le_rpow hz_pos.le hz_le_w hlam0.le,
        Real.rpow_le_rpow (abs_nonneg _) hxy_le_w hlam0.le]
    have hden_pos : 0 < ‖z‖ ^ lam + |x - y| ^ lam := by
      linarith [Real.rpow_pos_of_pos hz_pos lam, Real.rpow_nonneg (abs_nonneg (x - y)) lam]
    rw [hw_enorm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two]
    refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
    · rw [Real.rpow_neg zero_le_two, mul_one_div, div_eq_mul_inv, mul_comm (2 ^ lam)⁻¹,
        ← mul_inv, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hw_pos _) (by linarith)
    · rw [mul_one_div]
      exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hw_pos _) hden_pos).mpr (by linarith)
  have hI_lo : ENNReal.ofReal (2 ^ (-lam)) *
      ∫⁻ x in Set.Ioo 0 r, ENNReal.ofReal (1 / (‖z‖ ^ lam + |x - y| ^ lam)) ∂volume ≤
      ∫⁻ x in Set.Ioo 0 r, (‖WithLp.toLp 2 (z, x - y)‖ₑ ^ lam)⁻¹ ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x ↦ (hpt x).1
  have hI_hi : ∫⁻ x in Set.Ioo 0 r, (‖WithLp.toLp 2 (z, x - y)‖ₑ ^ lam)⁻¹ ∂volume ≤
      ENNReal.ofReal 2 *
        ∫⁻ x in Set.Ioo 0 r, ENNReal.ofReal (1 / (‖z‖ ^ lam + |x - y| ^ lam)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x ↦ (hpt x).2
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal ((2 ^ (-lam) * c₁) / ‖z‖ ^ (lam - 1))
        = ENNReal.ofReal (2 ^ (-lam)) * ENNReal.ofReal (c₁ / ‖z‖ ^ (lam - 1)) := by
          rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := (mul_le_mul_right hlo _).trans hI_lo
  · calc _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (c₂ / ‖z‖ ^ (lam - 1)) :=
          hI_hi.trans (mul_le_mul_right hhi _)
      _ = ENNReal.ofReal ((2 * c₂) / ‖z‖ ^ (lam - 1)) := by
          rw [mul_div_assoc, ENNReal.ofReal_mul zero_le_two]

/-- **Exact hyperplane slicing identity:** for `(Module.finrank ℝ E : ℝ) < lam`, there exists a
positive constant `C > 0` depending only on `E` and `lam` such that for every `y' : E` and
`t ≠ 0`, `∫⁻ x' : E, (‖WithLp.toLp 2 (x' - y', t)‖ₑ ^ lam)⁻¹ = C / |t| ^ (lam - dim E)`. -/
theorem lintegral_inv_prod_norm_rpow_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {lam : ℝ} (hlam : (Module.finrank ℝ E : ℝ) < lam) :
    ∃ C > (0 : ℝ), ∀ (y' : E) {t : ℝ}, t ≠ 0 →
      ∫⁻ x' : E, (‖WithLp.toLp 2 (x' - y', t)‖ₑ ^ lam)⁻¹ ∂volume =
        ENNReal.ofReal (C / |t| ^ (lam - (Module.finrank ℝ E : ℝ))) := by
  set d : ℕ := Module.finrank ℝ E
  have hlam0 : 0 < lam := lt_of_le_of_lt (Nat.cast_nonneg d) hlam
  set I₀ : ℝ≥0∞ := ∫⁻ u : E, (‖WithLp.toLp 2 (u, (1 : ℝ))‖ₑ ^ lam)⁻¹ ∂volume
  have hI₀_pos : 0 < I₀ := by
    have hball_le : ∀ u ∈ Metric.ball (0 : E) 1,
        ENNReal.ofReal ((Real.sqrt 2) ^ (-lam)) ≤ (‖WithLp.toLp 2 (u, (1 : ℝ))‖ₑ ^ lam)⁻¹ := by
      intro u hu
      set w : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u, (1 : ℝ))
      have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + 1 := by simpa [w] using WithLp.prod_norm_sq_eq_of_L2 w
      have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hw_le : ‖w‖ ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg w)]
        exact Real.sqrt_le_sqrt (by rw [hw_sq]; nlinarith [norm_nonneg u])
      have hw_pos : 0 < ‖w‖ := by
        have h1 : 1 ≤ ‖w‖ ^ 2 := by rw [hw_sq]; nlinarith [sq_nonneg ‖u‖]
        nlinarith [norm_nonneg w]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hw_pos,
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hw_pos _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg (Real.sqrt_nonneg 2), inv_le_inv₀ (Real.rpow_pos_of_pos
        (Real.sqrt_pos.mpr zero_lt_two) _) (Real.rpow_pos_of_pos hw_pos _)]
      exact Real.rpow_le_rpow (norm_nonneg w) hw_le hlam0.le
    have h1 : ENNReal.ofReal ((Real.sqrt 2) ^ (-lam)) * volume (Metric.ball (0 : E) 1) ≤ I₀ := by
      calc ENNReal.ofReal ((Real.sqrt 2) ^ (-lam)) * volume (Metric.ball (0 : E) 1)
          = ∫⁻ _ in Metric.ball (0 : E) 1, ENNReal.ofReal ((Real.sqrt 2) ^ (-lam)) ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u in Metric.ball (0 : E) 1, (‖WithLp.toLp 2 (u, (1 : ℝ))‖ₑ ^ lam)⁻¹ ∂volume :=
            setLIntegral_mono' measurableSet_ball hball_le
        _ ≤ I₀ := setLIntegral_le_lintegral _ _
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr zero_lt_two) _)).ne'
      (measure_ball_pos volume (0 : E) zero_lt_one).ne') h1
  have hI₀_lt_top : I₀ < ⊤ := by
    have hnear : ∫⁻ u in Metric.closedBall (0 : E) 1,
        (‖WithLp.toLp 2 (u, (1 : ℝ))‖ₑ ^ lam)⁻¹ ∂volume < ⊤ := by
      have hle1 : ∫⁻ u in Metric.closedBall (0 : E) 1,
          (‖WithLp.toLp 2 (u, (1 : ℝ))‖ₑ ^ lam)⁻¹ ∂volume ≤
          ∫⁻ _ in Metric.closedBall (0 : E) 1, (1 : ℝ≥0∞) ∂volume := by
        refine lintegral_mono fun u ↦ ENNReal.inv_le_one.mpr ?_
        set w : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u, (1 : ℝ))
        have hw1 : 1 ≤ ‖w‖ := by
          have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + 1 := by simpa [w] using WithLp.prod_norm_sq_eq_of_L2 w
          nlinarith [norm_nonneg w, sq_nonneg ‖u‖]
        have hw1_e : (1 : ℝ≥0∞) ≤ ‖w‖ₑ := by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hw1
        simpa using ENNReal.rpow_le_rpow hw1_e hlam0.le
      rw [setLIntegral_const, one_mul] at hle1
      exact hle1.trans_lt measure_closedBall_lt_top
    have hfar : ∫⁻ u in (Metric.closedBall (0 : E) 1)ᶜ,
        (‖WithLp.toLp 2 (u, (1 : ℝ))‖ₑ ^ lam)⁻¹ ∂volume < ⊤ := by
      rcases subsingleton_or_nontrivial E with hE | hE
      · have hempty : (Metric.closedBall (0 : E) 1)ᶜ = ∅ := by
          ext u; simp [Subsingleton.elim u 0]
        simp [hempty]
      · have hint : IntegrableOn (fun u : E ↦ ‖u‖ ^ (-lam)) (Metric.closedBall (0 : E) 1)ᶜ
            (volume : Measure E) :=
          (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) zero_lt_one).mpr
            (by linarith)
        have hlt : ∫⁻ u in (Metric.closedBall (0 : E) 1)ᶜ,
            ENNReal.ofReal (‖u‖ ^ (-lam)) ∂volume < ⊤ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun u ↦ Real.rpow_nonneg (norm_nonneg u) _)]
          exact ENNReal.ofReal_lt_top
        refine (setLIntegral_mono' isClosed_closedBall.measurableSet.compl fun u hu ↦ ?_).trans_lt
          hlt
        have hu1 : 1 < ‖u‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        have hu_pos : 0 < ‖u‖ := zero_lt_one.trans hu1
        set w : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u, (1 : ℝ))
        have huw : ‖u‖ ≤ ‖w‖ := by
          have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + 1 := by simpa [w] using WithLp.prod_norm_sq_eq_of_L2 w
          nlinarith [norm_nonneg w, norm_nonneg u]
        have hw_pos : 0 < ‖w‖ := hu_pos.trans_le huw
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hw_pos,
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hw_pos _), ← Real.rpow_neg hw_pos.le]
        exact ENNReal.ofReal_le_ofReal (by
          rw [Real.rpow_neg hw_pos.le, Real.rpow_neg hu_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _)
            (Real.rpow_le_rpow hu_pos.le huw hlam0.le))
    dsimp only [I₀]
    rw [← lintegral_add_compl _ (isClosed_closedBall (x := (0 : E)) (ε := 1)).measurableSet]
    exact ENNReal.add_lt_top.mpr ⟨hnear, hfar⟩
  set C : ℝ := I₀.toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos hI₀_pos.ne' hI₀_lt_top.ne
  have hI₀_eq : I₀ = ENNReal.ofReal C := (ENNReal.ofReal_toReal hI₀_lt_top.ne).symm
  refine ⟨C, hC_pos, fun y' {t} ht ↦ ?_⟩
  have htrans : ∫⁻ x' : E, (‖WithLp.toLp 2 (x' - y', t)‖ₑ ^ lam)⁻¹ ∂volume =
      ∫⁻ w : E, (‖WithLp.toLp 2 (w, t)‖ₑ ^ lam)⁻¹ ∂volume := by
    rw [← lintegral_add_right_eq_self (fun w : E ↦ (‖WithLp.toLp 2 (w, t)‖ₑ ^ lam)⁻¹) (-y')]
    exact lintegral_congr fun x' ↦ by simp [sub_eq_add_neg]
  have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 |t| ht_abs)).toMeasurableEquiv
  have hmap : Measure.map (fun u : E ↦ |t| • u) (volume : Measure E) =
      ENNReal.ofReal ((|t| ^ d)⁻¹) • (volume : Measure E) := by
    rw [Measure.map_addHaar_smul volume ht_abs]
    simp [d, abs_of_nonneg (pow_nonneg (abs_nonneg t) _)]
  have hscale_m : ∫⁻ w : E, (‖WithLp.toLp 2 (w, t)‖ₑ ^ lam)⁻¹ ∂volume =
      ENNReal.ofReal (|t| ^ d) * ∫⁻ u : E, (‖WithLp.toLp 2 (|t| • u, t)‖ₑ ^ lam)⁻¹ ∂volume := by
    have heq : ∫⁻ u : E, (‖WithLp.toLp 2 (|t| • u, t)‖ₑ ^ lam)⁻¹ ∂volume =
        ENNReal.ofReal ((|t| ^ d)⁻¹) * ∫⁻ w : E, (‖WithLp.toLp 2 (w, t)‖ₑ ^ lam)⁻¹ ∂volume := by
      calc ∫⁻ u : E, (‖WithLp.toLp 2 (|t| • u, t)‖ₑ ^ lam)⁻¹ ∂volume
          = ∫⁻ w : E, (‖WithLp.toLp 2 (w, t)‖ₑ ^ lam)⁻¹
              ∂Measure.map (fun u : E ↦ |t| • u) (volume : Measure E) :=
            (lintegral_map_equiv (fun w : E ↦ (‖WithLp.toLp 2 (w, t)‖ₑ ^ lam)⁻¹) e).symm
        _ = ENNReal.ofReal ((|t| ^ d)⁻¹) * ∫⁻ w : E, (‖WithLp.toLp 2 (w, t)‖ₑ ^ lam)⁻¹ ∂volume := by
            rw [hmap, lintegral_smul_measure, smul_eq_mul]
    have hpow_pos : 0 < |t| ^ d := pow_pos (abs_pos.mpr ht) d
    rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ hpow_pos.ne',
      ENNReal.ofReal_one, one_mul]
  have hhom : ∀ u : E, (‖WithLp.toLp 2 (|t| • u, t)‖ₑ ^ lam)⁻¹ =
      ENNReal.ofReal (|t| ^ (-lam)) * (‖WithLp.toLp 2 (u, (1 : ℝ))‖ₑ ^ lam)⁻¹ := fun u ↦ by
    set w₁ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (|t| • u, t)
    set w₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u, (1 : ℝ))
    have hnorm : ‖w₁‖ = |t| * ‖w₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg w₁),
        ← Real.sqrt_sq (mul_nonneg (abs_nonneg t) (norm_nonneg w₀))]
      congr 1
      have h1 : ‖w₁‖ ^ 2 = ‖|t| • u‖ ^ 2 + t ^ 2 := by
        simpa [w₁, Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 w₁
      have h0 : ‖w₀‖ ^ 2 = ‖u‖ ^ 2 + 1 := by simpa [w₀] using WithLp.prod_norm_sq_eq_of_L2 w₀
      rw [h1, norm_smul, Real.norm_eq_abs, abs_abs, mul_pow, sq_abs, mul_pow, h0, sq_abs]; ring
    have hw₀_pos : 0 < ‖w₀‖ := by
      have h0 : ‖w₀‖ ^ 2 = ‖u‖ ^ 2 + 1 := by simpa [w₀] using WithLp.prod_norm_sq_eq_of_L2 w₀
      nlinarith [norm_nonneg w₀, sq_nonneg ‖u‖]
    have h_enorm : ‖w₁‖ₑ = ‖t‖ₑ * ‖w₀‖ₑ := by
      rw [← ofReal_norm, hnorm, ENNReal.ofReal_mul (abs_nonneg t), ← Real.norm_eq_abs t,
        ofReal_norm, ofReal_norm]
    have ht_ne0 : ‖t‖ₑ ^ lam ≠ 0 := (ENNReal.rpow_pos (eNorm_pos.mpr ht) eNorm_lt_top.ne).ne'
    have ht_top : ‖t‖ₑ ^ lam ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hlam0.le eNorm_lt_top.ne
    rw [h_enorm, ENNReal.mul_rpow_of_nonneg _ _ hlam0.le,
      ENNReal.mul_inv (Or.inl ht_ne0) (Or.inl ht_top)]
    congr 1
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr ht),
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht) _),
      ← Real.rpow_neg (abs_nonneg t)]
  calc ∫⁻ x' : E, (‖WithLp.toLp 2 (x' - y', t)‖ₑ ^ lam)⁻¹ ∂volume
      = ENNReal.ofReal (|t| ^ d) * ∫⁻ u : E, (‖WithLp.toLp 2 (|t| • u, t)‖ₑ ^ lam)⁻¹ ∂volume := by
        rw [htrans, hscale_m]
    _ = ENNReal.ofReal (|t| ^ d) * (ENNReal.ofReal (|t| ^ (-lam)) * I₀) := by
        congr 1; simp_rw [hhom]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (C / |t| ^ (lam - (d : ℝ))) := by
        rw [hI₀_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg t), mul_comm C]
        congr 1; rw [← Real.rpow_natCast |t| d, ← Real.rpow_add (abs_pos.mpr ht)]
        congr 1; ring

/-- **Hyperplane Euclidean slicing estimate (`\label{lem:slicing-kernels}`):**
For `(Module.finrank ℝ E : ℝ) < lam`, there exist `C₁ > 0` and `C₂ > 0` depending only on `E` and
`lam` such that for all `y' : E` and `t ≠ 0`,
`C₁ / |t| ^ (lam - dim E) ≤ ∫⁻ x' : E, (‖WithLp.toLp 2 (x' - y', t)‖ₑ ^ lam)⁻¹ ≤ ...`. -/
theorem lintegral_inv_prod_norm_rpow_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {lam : ℝ} (hlam : (Module.finrank ℝ E : ℝ) < lam) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ (y' : E) {t : ℝ}, t ≠ 0 →
      ENNReal.ofReal (C₁ / |t| ^ (lam - (Module.finrank ℝ E : ℝ))) ≤
        ∫⁻ x' : E, (‖WithLp.toLp 2 (x' - y', t)‖ₑ ^ lam)⁻¹ ∂volume ∧
      ∫⁻ x' : E, (‖WithLp.toLp 2 (x' - y', t)‖ₑ ^ lam)⁻¹ ∂volume ≤
        ENNReal.ofReal (C₂ / |t| ^ (lam - (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨C, hC, hEq⟩ := lintegral_inv_prod_norm_rpow_eq (E := E) hlam
  exact ⟨C, hC, C, hC, fun y' {t} ht ↦ ⟨(hEq y' ht).ge, (hEq y' ht).le⟩⟩

end SlicingLemmas

/-! ### Domain-authentic separation benchmarks -/

section Benchmarks

/-- Separation between `\dot{W}^{s,p}(\mathbb{R}^d)` and `W^{s,p}(\mathbb{R}^d)`: a nonzero
constant function belongs to `Sobolev.MemHomWsp` on `Set.univ` for every `0 < p`, yet fails
`TauCeti.MemWsp`. -/
theorem memHomWsp_and_not_memWsp_const_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {p s c : ℝ} (hp : 0 < p) (hc : c ≠ 0) :
    MemHomWsp p s (Set.univ : Set E) (fun _ ↦ c) ∧
      ¬ MemWsp p s (Set.univ : Set E) (fun _ ↦ c) :=
  ⟨memHomWsp_const hp s Set.univ c, not_memWsp_const_univ hp hc⟩

private theorem gagliardoEnergy_indicator_Ici_eq_swap (p α : ℝ) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ‖((Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) x -
          ((Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume ∂volume =
      ∫⁻ h : ℝ, (‖h‖ₑ ^ α)⁻¹ *
        ∫⁻ x : ℝ, ‖((Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) x -
          ((Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) (x + h)‖ₑ ^ p ∂volume ∂volume := by
  let u : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  have hu_m : Measurable u := measurable_const.indicator measurableSet_Ici
  change ∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume ∂volume =
    ∫⁻ h : ℝ, (‖h‖ₑ ^ α)⁻¹ * ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume ∂volume
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume =
        ∫⁻ h : ℝ, ‖u x - u (x + h)‖ₑ ^ p / ‖h‖ₑ ^ α ∂volume := fun x ↦ by
    rw [← lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ ↦ ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α) x]
    exact lintegral_congr fun h ↦ by rw [sub_add_eq_sub_sub, sub_self, zero_sub, eNorm_neg]
  simp_rw [hinner]
  have hjoint : Measurable (fun z : ℝ × ℝ ↦ ‖u z.1 - u (z.1 + z.2)‖ₑ ^ p / ‖z.2‖ₑ ^ α) :=
    ((((hu_m.comp measurable_fst).sub
      (hu_m.comp (measurable_fst.add measurable_snd))).eNorm).pow_const p).div
      ((measurable_snd.eNorm).pow_const α)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine lintegral_congr fun h ↦ ?_
  have hm_x : Measurable (fun x : ℝ ↦ ‖u x - u (x + h)‖ₑ ^ p) :=
    (((hu_m.sub (hu_m.comp (measurable_id.add measurable_const))).eNorm).pow_const p)
  rw [← lintegral_const_mul _ hm_x]
  exact lintegral_congr fun x ↦ by rw [div_eq_mul_inv, mul_comm]

private theorem indicator_Ici_sub_lintegral_le {p : ℝ} (hp : 0 < p) {h : ℝ} :
    ∫⁻ x : ℝ, ‖((Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) x -
        ((Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) (x + h)‖ₑ ^ p ∂volume ≤
      volume (Metric.ball (0 : ℝ) (2 * |h|)) := by
  let u : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [add_zero, sub_self, ENNReal.zero_rpow_of_pos hp]
  have hsupp : ∀ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ≤
      (Metric.ball (0 : ℝ) (2 * |h|)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : ℝ) (2 * |h|)
    · rw [Set.indicator_of_mem hx]
      have h1 : ‖u x - u (x + h)‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.mpr (by
          by_cases ha : 0 ≤ x <;> by_cases hb : 0 ≤ x + h <;> simp [u, ha, hb])
      calc ‖u x - u (x + h)‖ₑ ^ p ≤ (1 : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow h1 hp.le
        _ = 1 := ENNReal.one_rpow p
    · rw [Set.indicator_of_notMem hx]
      have hge : 2 * |h| ≤ |x| := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
      have habs : |h| < |x| := lt_of_lt_of_le (by linarith [abs_pos.mpr hh0]) hge
      have heq : u x = u (x + h) := by
        rcases le_total 0 x with hx0 | hx0
        · have hx_gt : |h| < x := by rwa [abs_of_nonneg hx0] at habs
          have h2 : 0 ≤ x + h := by linarith [neg_le_abs h]
          simp [u, hx0, h2]
        · have hx_lt : x < -|h| := by linarith [abs_of_nonpos hx0]
          have h1 : ¬ 0 ≤ x := by linarith [abs_pos.mpr hh0]
          have h2 : ¬ 0 ≤ x + h := by linarith [le_abs_self h]
          simp [u, h1, h2]
      simp [heq, ENNReal.zero_rpow_of_pos hp]
  calc _ ≤ ∫⁻ x : ℝ, (Metric.ball (0 : ℝ) (2 * |h|)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume :=
        lintegral_mono hsupp
    _ = volume (Metric.ball (0 : ℝ) (2 * |h|)) := by
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul]

/-- Positive step-function benchmark: the indicator `1_{[0, ∞)}` on `ℝ` belongs to the
unit-radius close-screened space `\tilde{W}^{\sigma,p}_{\le 1}(\mathbb{R})` whenever `0 < p` and
`p * σ < 1`. -/
theorem memCloseScreenedWsp_indicator_Ici {p σ : ℝ} (hp : 0 < p) (hσ : p * σ < 1) :
    MemCloseScreenedWsp p σ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ
      ((Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) := by
  let u : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  have hu_m : Measurable u := measurable_const.indicator measurableSet_Ici
  have hu_memLp : MemLpLoc (ENNReal.ofReal p) Set.univ u := by
    refine (memLpLoc_iff (ENNReal.ofReal p) Set.univ u).mpr
      ⟨hu_m.aestronglyMeasurable, fun K _ hKc ↦ ?_⟩
    have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    exact MemLp.of_bound hu_m.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      by_cases hx : 0 ≤ x <;> simp [u, hx])
  refine (memCloseScreenedWsp_iff p σ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ u).mpr ⟨hu_memLp, ?_⟩
  rw [closeScreenedEnergy_def]
  have hd : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hle_ball : ∫⁻ x in (Set.univ : Set ℝ), ∫⁻ y in Set.univ ∩ Metric.ball x 1,
        ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + p * σ) ∂volume ∂volume ≤
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, (if dist y x < 1 then 1 else 0) *
        (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * σ)) ∂volume ∂volume := by
    simp_rw [Set.univ_inter, Measure.restrict_univ, hd]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_indicator measurableSet_ball]
    refine le_of_eq (lintegral_congr fun y ↦ ?_)
    by_cases hy : dist y x < 1
    · rw [Set.indicator_of_mem (Metric.mem_ball.mpr hy)]; split_ifs; simp
    · rw [Set.indicator_of_notMem (by simpa [Metric.mem_ball] using hy)]; split_ifs; simp
  have hswap_ball : ∫⁻ x : ℝ, ∫⁻ y : ℝ, (if dist y x < 1 then 1 else 0) *
        (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * σ)) ∂volume ∂volume =
      ∫⁻ h in Metric.ball (0 : ℝ) 1, (‖h‖ₑ ^ (1 + p * σ))⁻¹ *
        ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume ∂volume := by
    have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, (if dist y x < 1 then 1 else 0) *
          (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * σ)) ∂volume =
        ∫⁻ h : ℝ, (Metric.ball (0 : ℝ) 1).indicator (fun h ↦
          ‖u x - u (x + h)‖ₑ ^ p / ‖h‖ₑ ^ (1 + p * σ)) h ∂volume := fun x ↦ by
      rw [← lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun y : ℝ ↦ (if dist y x < 1 then 1 else 0) *
          (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * σ))) x]
      refine lintegral_congr fun h ↦ ?_
      by_cases hh : dist h 0 < 1
      · have hh_ball : h ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball.mpr hh
        have hdist : dist (x + h) x < 1 := by simpa using hh
        rw [Set.indicator_of_mem hh_ball]
        split_ifs with hn
        · rw [one_mul, sub_add_eq_sub_sub, sub_self, zero_sub, eNorm_neg]
        · exact absurd hdist hn
      · have hh_nball : h ∉ Metric.ball (0 : ℝ) 1 := by simpa [Metric.mem_ball] using hh
        have hdist : ¬ dist (x + h) x < 1 := by simpa using hh
        rw [Set.indicator_of_notMem hh_nball]
        split_ifs with hp'
        · exact absurd hp' hdist
        · simp
    simp_rw [hinner]
    have hjoint : Measurable (fun z : ℝ × ℝ ↦ (Metric.ball (0 : ℝ) 1).indicator
        (fun h ↦ ‖u z.1 - u (z.1 + h)‖ₑ ^ p / ‖h‖ₑ ^ (1 + p * σ)) z.2) :=
      Measurable.ite (measurableSet_ball.preimage measurable_snd)
        (((((hu_m.comp measurable_fst).sub
          (hu_m.comp (measurable_fst.add measurable_snd))).eNorm).pow_const p).div
          ((measurable_snd.eNorm).pow_const _)) measurable_const
    rw [lintegral_lintegral_swap hjoint.aemeasurable, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun h ↦ ?_
    by_cases hh : h ∈ Metric.ball (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hh]
      have hm_x : Measurable (fun x : ℝ ↦ ‖u x - u (x + h)‖ₑ ^ p) :=
        ((hu_m.sub (hu_m.comp (measurable_id.add measurable_const))).eNorm).pow_const p
      rw [← lintegral_const_mul _ hm_x]
      exact lintegral_congr fun x ↦ by rw [div_eq_mul_inv, mul_comm]
    · simp [Set.indicator_of_notMem hh]
  set v₁ : ℝ≥0∞ := volume (Metric.ball (0 : ℝ) 1)
  have hbound : ∫⁻ h in Metric.ball (0 : ℝ) 1,
        (‖h‖ₑ ^ (1 + p * σ))⁻¹ * ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume ∂volume ≤
      2 * v₁ * ∫⁻ h in Metric.closedBall (0 : ℝ) 1, ‖(0 : ℝ) - h‖ₑ ^ (-p * σ) ∂volume := by
    have h1 : ∫⁻ h in Metric.ball (0 : ℝ) 1,
          (‖h‖ₑ ^ (1 + p * σ))⁻¹ * ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume ∂volume ≤
        ∫⁻ h in Metric.ball (0 : ℝ) 1, (2 * v₁) * ‖(0 : ℝ) - h‖ₑ ^ (-p * σ) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
        with h hh0
      have hh_pos : 0 < |h| := abs_pos.mpr hh0
      have hvol : volume (Metric.ball (0 : ℝ) (2 * |h|)) = ENNReal.ofReal (2 * |h|) * v₁ := by
        rw [Measure.addHaar_ball_of_pos volume (0 : ℝ) (by positivity), Module.finrank_self,
          pow_one]
      have hle := mul_le_mul_right ((indicator_Ici_sub_lintegral_le hp).trans_eq hvol)
        (‖h‖ₑ ^ (1 + p * σ))⁻¹
      refine hle.trans_eq ?_
      have h2abs : ENNReal.ofReal (2 * |h|) = 2 * ‖h‖ₑ := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Real.eNorm_eq_ofReal_abs]
      have hne0 : ‖h‖ₑ ≠ 0 := eNorm_ne_zero.mpr hh0
      have hrpow : (‖h‖ₑ ^ (1 + p * σ))⁻¹ * ‖h‖ₑ = ‖(0 : ℝ) - h‖ₑ ^ (-p * σ) := by
        rw [← ENNReal.rpow_neg]
        nth_rw 2 [← ENNReal.rpow_one ‖h‖ₑ]
        rw [← ENNReal.rpow_add _ _ hne0 eNorm_lt_top.ne]
        simp only [zero_sub, eNorm_neg]; congr 1; ring
      calc (‖h‖ₑ ^ (1 + p * σ))⁻¹ * (ENNReal.ofReal (2 * |h|) * v₁)
          = (2 * v₁) * ((‖h‖ₑ ^ (1 + p * σ))⁻¹ * ‖h‖ₑ) := by rw [h2abs]; ring
        _ = (2 * v₁) * ‖(0 : ℝ) - h‖ₑ ^ (-p * σ) := by rw [hrpow]
    refine h1.trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    exact mul_le_mul_right (lintegral_mono_set Metric.ball_subset_closedBall) _
  have hlt : 2 * v₁ * ∫⁻ h in Metric.closedBall (0 : ℝ) 1,
      ‖(0 : ℝ) - h‖ₑ ^ (-p * σ) ∂volume < ⊤ := by
    have hlt2 : ∫⁻ h in Metric.closedBall (0 : ℝ) 1, ‖(0 : ℝ) - h‖ₑ ^ (-p * σ) ∂volume < ⊤ := by
      have hexp : -(Module.finrank ℝ ℝ : ℝ) < -p * σ := by simp; linarith
      rw [setLIntegral_closedBall_enorm_sub_rpow (E := ℝ) (mu := volume) hexp zero_le_one 0]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top) hlt2
  exact ((hle_ball.trans_eq hswap_ball).trans hbound).trans_lt hlt |>.ne

/-- Negative step-function benchmark: the indicator `1_{[0, ∞)}` on `ℝ` fails to belong to the
homogeneous fractional Sobolev space `\dot{W}^{\sigma,p}(\mathbb{R})` whenever `0 < p * σ` and
`p * σ ≤ 1`. -/
theorem not_memHomWsp_indicator_Ici {p σ : ℝ} (hσ0 : 0 < p * σ) (hσ1 : p * σ ≤ 1) :
    ¬ MemHomWsp p σ Set.univ ((Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) := by
  intro hmem
  apply hmem.gagliardoEnergy_ne_top
  rw [gagliardoEnergy_def, Measure.restrict_univ, show (Module.finrank ℝ ℝ : ℝ) = 1 by simp,
    gagliardoEnergy_indicator_Ici_eq_swap]
  let u : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  let B : ℕ → Set ℝ := fun k ↦ Metric.ball (-(3 * (2 : ℝ) ^ k)) ((2 : ℝ) ^ k)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun _ ↦ measurableSet_ball
  have hB_disj_lt : ∀ {a b : ℕ}, a < b → Disjoint (B a) (B b) := by
    intro a b hab
    rw [Set.disjoint_iff]
    intro x ⟨hxa, hxb⟩
    have ha : -(4 * (2 : ℝ) ^ a) < x ∧ x < -(2 * (2 : ℝ) ^ a) := by
      have := Metric.mem_ball.mp hxa; rw [Real.dist_eq, abs_lt] at this; constructor <;> linarith
    have hb : -(4 * (2 : ℝ) ^ b) < x ∧ x < -(2 * (2 : ℝ) ^ b) := by
      have := Metric.mem_ball.mp hxb; rw [Real.dist_eq, abs_lt] at this; constructor <;> linarith
    have hpow : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hab)
    rw [pow_succ'] at hpow
    linarith [ha.1, hb.2]
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hB_disj_lt hlt
    · exact absurd rfl hij
    · exact (hB_disj_lt hgt).symm
  set v₁ : ℝ≥0∞ := volume (Metric.ball (0 : ℝ) 1)
  have hv₁_pos : 0 < v₁ := measure_ball_pos volume (0 : ℝ) zero_lt_one
  set c : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ (-(1 + p * σ))) * v₁ * v₁
  have hc_pos : 0 < c :=
    ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hv₁_pos.ne').ne'
      hv₁_pos.ne'
  have hstep : ∀ k : ℕ, c ≤ ∫⁻ h in B k, (‖h‖ₑ ^ (1 + p * σ))⁻¹ *
      ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume ∂volume := fun k ↦ by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hvolB : volume (B k) = ENNReal.ofReal ((2 : ℝ) ^ k) * v₁ := by
      rw [Measure.addHaar_ball_of_pos volume _ h2k_pos, Module.finrank_self, pow_one]
    have hpt : ∀ h ∈ B k,
        ENNReal.ofReal ((4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ)) * (2 : ℝ) ^ k) * v₁ ≤
          (‖h‖ₑ ^ (1 + p * σ))⁻¹ * ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume := fun h hh ↦ by
      have hh_lt : -(4 * (2 : ℝ) ^ k) < h ∧ h < -(2 * (2 : ℝ) ^ k) := by
        have := Metric.mem_ball.mp hh; rw [Real.dist_eq, abs_lt] at this; constructor <;> linarith
      have hnorm_le : ‖h‖ ≤ 4 * (2 : ℝ) ^ k := by
        rw [Real.norm_eq_abs, abs_of_neg (by linarith [hh_lt.2])]; linarith [hh_lt.1]
      have hker_ge : ENNReal.ofReal ((4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ))) ≤
          (‖h‖ₑ ^ (1 + p * σ))⁻¹ := by
        have hpos1 : 0 < 1 + p * σ := by linarith
        have hpow_le : ‖h‖ₑ ^ (1 + p * σ) ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ k) ^ (1 + p * σ)) := by
          calc ‖h‖ₑ ^ (1 + p * σ) ≤ (ENNReal.ofReal (4 * (2 : ℝ) ^ k)) ^ (1 + p * σ) :=
                ENNReal.rpow_le_rpow (by simpa [← ofReal_norm] using
                  ENNReal.ofReal_le_ofReal hnorm_le) hpos1.le
            _ = ENNReal.ofReal ((4 * (2 : ℝ) ^ k) ^ (1 + p * σ)) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpos1.le]
        rw [Real.rpow_neg (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
        exact ENNReal.inv_le_inv.mpr hpow_le
      have hinner_ge : ENNReal.ofReal ((2 : ℝ) ^ k) * v₁ ≤
          ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume := by
        set S : Set ℝ := Metric.ball ((2 : ℝ) ^ k) ((2 : ℝ) ^ k)
        have hS_vol : volume S = ENNReal.ofReal ((2 : ℝ) ^ k) * v₁ := by
          rw [Measure.addHaar_ball_of_pos volume _ h2k_pos, Module.finrank_self, pow_one]
        calc ENNReal.ofReal ((2 : ℝ) ^ k) * v₁ = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂volume := by
              rw [setLIntegral_const, one_mul, hS_vol]
          _ ≤ ∫⁻ x in S, ‖u x - u (x + h)‖ₑ ^ p ∂volume := by
              refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
              have hx_bounds : 0 < x ∧ x < 2 * (2 : ℝ) ^ k := by
                have := Metric.mem_ball.mp hx
                rw [Real.dist_eq, abs_lt] at this; constructor <;> linarith
              have hx0 : 0 ≤ x := hx_bounds.1.le
              have hxh : ¬ 0 ≤ x + h := by linarith [hx_bounds.2, hh_lt.2]
              simp [u, hx0, hxh]
          _ ≤ _ := setLIntegral_le_lintegral _ _
      calc ENNReal.ofReal ((4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ)) * (2 : ℝ) ^ k) * v₁
          = ENNReal.ofReal ((4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ))) *
              (ENNReal.ofReal ((2 : ℝ) ^ k) * v₁) := by
            rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ ≤ _ := mul_le_mul' hker_ge hinner_ge
    calc c ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ)) * (2 : ℝ) ^ k) * v₁ *
            (ENNReal.ofReal ((2 : ℝ) ^ k) * v₁) := by
          have h1 : 1 ≤ ((2 : ℝ) ^ k) ^ (1 - p * σ) :=
            Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith)
          have hrhs : ((4 : ℝ) ^ (-(1 + p * σ))) ≤
              (4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ)) * (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
            have hpow_mul : (4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ)) =
                (4 : ℝ) ^ (-(1 + p * σ)) * ((2 : ℝ) ^ k) ^ (-(1 + p * σ)) :=
              Real.mul_rpow (by norm_num) h2k_pos.le
            have hpow_comb : ((2 : ℝ) ^ k) ^ (-(1 + p * σ)) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) =
                ((2 : ℝ) ^ k) ^ (1 - p * σ) := by
              nth_rw 2 [← Real.rpow_one ((2 : ℝ) ^ k)]
              nth_rw 3 [← Real.rpow_one ((2 : ℝ) ^ k)]
              rw [← Real.rpow_add h2k_pos, ← Real.rpow_add h2k_pos]
              congr 1; ring
            calc (4 : ℝ) ^ (-(1 + p * σ))
                ≤ (4 : ℝ) ^ (-(1 + p * σ)) * ((2 : ℝ) ^ k) ^ (1 - p * σ) :=
                  le_mul_of_one_le_right (by positivity) h1
              _ = (4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ)) * (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
                  rw [← hpow_comb, hpow_mul]; ring
          calc c = ENNReal.ofReal ((4 : ℝ) ^ (-(1 + p * σ))) * v₁ * v₁ := rfl
            _ ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ)) * (2 : ℝ) ^ k *
                  (2 : ℝ) ^ k) * v₁ * v₁ := by gcongr
            _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
      _ = ∫⁻ _ in B k, ENNReal.ofReal ((4 * (2 : ℝ) ^ k) ^ (-(1 + p * σ)) *
            (2 : ℝ) ^ k) * v₁ ∂volume := by
          rw [setLIntegral_const, hvolB]
      _ ≤ _ := setLIntegral_mono' measurableSet_ball hpt
  have hsum : (∑' _ : ℕ, c) ≤ ∫⁻ h : ℝ, (‖h‖ₑ ^ (1 + p * σ))⁻¹ *
      ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume ∂volume := by
    calc (∑' _ : ℕ, c) ≤ ∑' k : ℕ, ∫⁻ h in B k, (‖h‖ₑ ^ (1 + p * σ))⁻¹ *
          ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume ∂volume :=
            tsum_le_tsum hstep
      _ = ∫⁻ h in ⋃ k : ℕ, B k, (‖h‖ₑ ^ (1 + p * σ))⁻¹ *
            ∫⁻ x : ℝ, ‖u x - u (x + h)‖ₑ ^ p ∂volume ∂volume :=
          (lintegral_iUnion hB_meas hB_disj _).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have htop : (∑' _ : ℕ, c) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hc_pos.ne'
  rw [htop, top_le_iff] at hsum
  exact hsum

end Benchmarks

end Sobolev
